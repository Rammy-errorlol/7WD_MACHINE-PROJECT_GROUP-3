import pandas as pd
import hashlib
import struct
import re
from typing import List, Dict, Tuple, Any

RESOURCE_KEYS = ["WOOD", "ORE", "CLAY", "STONE", "GLASS", "PAPYRUS", "TEXTILE"]
MFG_RESOURCES = ("GLASS", "PAPYRUS", "TEXTILE")

def sha256_hash(data: bytes) -> bytes:
    return hashlib.sha256(data).digest()

def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()

def card_shields(card: Dict[str, Any]) -> int:
    """Shield count printed on a RED card, parsed from its effect text ('1 Military Shield', '2 Military Shields', ...)."""
    if str(card.get("color", "")).upper() != "RED":
        return 0
    m = re.search(r"(\d+)\s+(?:Military\s+)?Shield", str(card.get("effect", "")), re.IGNORECASE)
    return int(m.group(1)) if m else 0

def compute_tableau_shields(tab: Dict[str, Any]) -> int:
    total = sum(card_shields(c) for c in tab.get("built_cards", []))
    stages_done = int(tab.get("wonder_stages_built", 0))
    for st in tab.get("wonder_board", {}).get("stages", [])[:stages_done]:
        m = re.search(r"(\d+)\s+(?:Military\s+)?Shield", str(st.get("effect", "")), re.IGNORECASE)
        if m:
            total += int(m.group(1))
    return total

def card_science_symbol(card: Dict[str, Any]):
    eff = str(card.get("effect", ""))
    if "Science symbol" not in eff:
        return None
    low = eff.lower()
    if "player's choice" in low or "any one symbol" in low or "choose" in low:
        return "WILDCARD"
    for sym in ("TABLET", "COMPASS", "GEAR"):
        if sym.capitalize() in eff:
            return sym
    return None

def parse_victory_points(effect: str) -> int:
    m = re.search(r"(\d+)\s+Victory\s+Points?", str(effect), re.IGNORECASE)
    return int(m.group(1)) if m else 0

class CardDatabaseEngine:
    def __init__(self, excel_path: str = "Card Database 7WD.xlsx"):
        self.excel_path = excel_path
        self.age1_df = self._read_sheet("Age I Cards")
        self.age2_df = self._read_sheet("Age II Cards")
        self.age3_df = self._read_sheet("Age III Cards")
        self.guilds_df = self._read_guilds("Guild Cards (Age III)")
        self.wonders_df = self._read_wonders("Wonder Boards")
        self._card_index = self._build_card_index()

    def _build_card_index(self) -> Dict[str, Dict[str, Any]]:
        """card_id (exact 'Card Name', RFC 8.2) -> card definition, across all Ages and the Guilds."""
        index: Dict[str, Dict[str, Any]] = {}
        for df in (self.age1_df, self.age2_df, self.age3_df, self.guilds_df):
            for _, row in df.iterrows():
                cname = str(row["Card Name"]).strip()
                if cname in index:
                    continue
                index[cname] = {
                    "card_id": cname,
                    "name": cname,
                    "color": str(row.get("Color", "PURPLE")).strip().upper() if "Color" in df.columns else "PURPLE",
                    "cost": str(row.get("Cost to Build", "Free")).strip(),
                    "effect": str(row.get("Effect", "")).strip(),
                    "chain_from": str(row.get("Free-Build After (Chain From)", "\u2014")).strip(),
                    "chain_to": str(row.get("Enables Free Build Of (Chain To)", "\u2014")).strip(),
                }
        return index

    def lookup_card(self, card_id: str):
        """Return a fresh copy of the card named card_id, or None if it is not in the database."""
        base = self._card_index.get(str(card_id).strip())
        return dict(base) if base is not None else None

    def _read_sheet(self, sheet_name: str) -> pd.DataFrame:
        df = pd.read_excel(self.excel_path, sheet_name=sheet_name, skiprows=2)
        df.columns = [str(col).strip() for col in df.iloc[0]]
        return df.iloc[1:].reset_index(drop=True)

    def _read_guilds(self, sheet_name: str) -> pd.DataFrame:
        df = pd.read_excel(self.excel_path, sheet_name=sheet_name, skiprows=2)
        df.columns = [str(col).strip() for col in df.iloc[0]]
        return df.iloc[1:].reset_index(drop=True)

    def _read_wonders(self, sheet_name: str) -> pd.DataFrame:
        df = pd.read_excel(self.excel_path, sheet_name=sheet_name, skiprows=2)
        df.columns = [str(col).strip() for col in df.iloc[0]]
        return df.iloc[1:].reset_index(drop=True)

    def derive_ring_seating(self, seed: bytes, live_peer_ids: List[int]) -> List[int]:
        scored = []
        for pid in live_peer_ids:
            key = sha256_hash(seed + struct.pack("!B", pid))
            scored.append((key, pid))
        scored.sort(key=lambda x: x[0])
        return [pid for _, pid in scored]

    def assign_wonders(self, seed: bytes, seating: List[int]) -> Dict[int, Dict[str, Any]]:
        unique_boards = sorted(list(self.wonders_df["Board"].unique()))
        scored_boards = []
        for bname in unique_boards:
            key = sha256_hash(seed + bname.encode("utf-8"))
            scored_boards.append((key, bname))
        scored_boards.sort(key=lambda x: x[0])

        assignments = {}
        for seat_idx, pid in enumerate(seating):
            board_name = scored_boards[seat_idx % len(scored_boards)][1]
            side_key = sha256_hash(seed + board_name.encode("utf-8") + b"side")
            side = "B" if (side_key[-1] & 1) == 1 else "A"

            sub = self.wonders_df[(self.wonders_df["Board"] == board_name) & (self.wonders_df["Side"] == side)]
            stages = []
            for _, row in sub.iterrows():
                stages.append({
                    "stage": int(row["Stage"]),
                    "cost": str(row["Cost to Build"]).strip(),
                    "effect": str(row["Effect"]).strip()
                })
            assignments[pid] = {
                "seat": seat_idx,
                "board": board_name,
                "side": side,
                "starting_resource": str(sub.iloc[0]["Starting Resource"]).strip().upper(),
                "stages": stages
            }
        return assignments

    def select_guild_cards(self, seed: bytes, num_players: int) -> List[Dict[str, Any]]:
        scored_guilds = []
        for _, row in self.guilds_df.iterrows():
            cname = str(row["Card Name"]).strip()
            key = sha256_hash(seed + cname.encode("utf-8"))
            card_obj = {
                "card_id": cname,
                "name": cname,
                "color": "PURPLE",
                "cost": str(row.get("Cost to Build", "Free")).strip(),
                "effect": str(row.get("Effect", "")).strip(),
                "chain_from": "—",
                "chain_to": "—"
            }
            scored_guilds.append((key, card_obj))
        scored_guilds.sort(key=lambda x: x[0])
        return [c for _, c in scored_guilds[:(num_players + 2)]]

    def build_age_deck(self, seed: bytes, age: int, num_players: int) -> List[Dict[str, Any]]:
        df_map = {1: self.age1_df, 2: self.age2_df, 3: self.age3_df}
        df = df_map[age]
        count_col = f"Count @{num_players}p"

        deck = []
        for _, row in df.iterrows():
            qty = int(row.get(count_col, 0))
            cname = str(row["Card Name"]).strip()
            color = str(row["Color"]).strip().upper()
            cost = str(row.get("Cost to Build", "Free")).strip()
            effect = str(row.get("Effect", "")).strip()
            chain_from = str(row.get("Free-Build After (Chain From)", "—")).strip()
            chain_to = str(row.get("Enables Free Build Of (Chain To)", "—")).strip()

            for i in range(qty):
                deck.append({
                    "card_id": cname,
                    "name": cname,
                    "color": color,
                    "cost": cost,
                    "effect": effect,
                    "chain_from": chain_from,
                    "chain_to": chain_to,
                    "instance_id": f"{cname}_{i}"
                })

        if age == 3:
            guilds = self.select_guild_cards(seed, num_players)
            for idx, g in enumerate(guilds):
                g_copy = dict(g)
                g_copy["instance_id"] = f"{g['card_id']}_{idx}"
                deck.append(g_copy)

        scored = []
        for card in deck:
            key = sha256_hash(seed + struct.pack("!B", age) + card["instance_id"].encode("utf-8"))
            scored.append((key, card))
        scored.sort(key=lambda x: x[0])
        return [c for _, c in scored]

def parse_card_cost(cost_str: str) -> Tuple[int, Dict[str, int]]:
    coins = 0
    resources = {r: 0 for r in RESOURCE_KEYS}
    if not cost_str or cost_str in ("Free", "—"):
        return coins, resources

    parts = [p.strip() for p in cost_str.split(",")]
    for p in parts:
        tokens = p.split()
        if len(tokens) >= 2:
            try:
                amt = int(tokens[0])
                name = tokens[1].upper()
                if "COIN" in name:
                    coins += amt
                elif name in resources:
                    resources[name] += amt
            except ValueError:
                pass
    return coins, resources

def verify_chaining(card: Dict[str, Any], built_cards: List[Dict[str, Any]]) -> bool:
    chain_from = str(card.get("chain_from", "—")).strip()
    if chain_from and chain_from not in ("—", "-", "None"):
        built_names = {c["card_id"] for c in built_cards}
        for parent in chain_from.split(","):
            if parent.strip() in built_names:
                return True
    return False

def _parse_production_effect(effect: str) -> Tuple[Dict[str, int], List[Tuple[str, ...]]]:
    """Parse 'Produces N Resource' or 'Produces 1 of: A, B...' into (fixed_dict, choice_tuples)."""
    fixed = {r: 0 for r in RESOURCE_KEYS}
    choices: List[Tuple[str, ...]] = []
    eff = str(effect or "")
    m_choice = re.search(r"Produces\s+1\s+of:\s*([A-Za-z,\s/]+)", eff, re.IGNORECASE)
    if m_choice:
        opts = tuple(r for r in RESOURCE_KEYS if re.search(rf"\b{r}\b", m_choice.group(1), re.IGNORECASE))
        if opts:
            choices.append(opts)
        return fixed, choices
    for m in re.finditer(r"Produces\s+(\d+)\s+([A-Za-z]+)", eff, re.IGNORECASE):
        amt, rname = int(m.group(1)), m.group(2).upper()
        if rname in fixed:
            fixed[rname] += amt
    return fixed, choices

def extract_production(tab: Dict[str, Any]) -> Tuple[Dict[str, int], List[Tuple[str, ...]], List[Tuple[str, ...]]]:
    """Return (sellable_fixed, sellable_choices, non_sellable_choices) for a tableau."""
    fixed = {r: 0 for r in RESOURCE_KEYS}
    c_sell: List[Tuple[str, ...]] = []
    c_priv: List[Tuple[str, ...]] = []
    wb = tab.get("wonder_board") or {}
    start_res = str(wb.get("starting_resource", "")).upper()
    if start_res in fixed:
        fixed[start_res] += 1
    for card in tab.get("built_cards", []):
        color = str(card.get("color", "")).upper()
        eff = str(card.get("effect", ""))
        f, ch = _parse_production_effect(eff)
        if color in ("BROWN", "GREY"):
            for r, v in f.items():
                fixed[r] += v
            c_sell.extend(ch)
        elif color == "YELLOW" and ch:
            c_priv.extend(ch)
    stages_done = int(tab.get("wonder_stages_built", 0))
    for st in wb.get("stages", [])[:stages_done]:
        _, ch = _parse_production_effect(str(st.get("effect", "")))
        c_priv.extend(ch)
    return fixed, c_sell, c_priv

def sellable_quantity(tab: Dict[str, Any], resource: str) -> int:
    """RFC 7.9: only starting Wonder resource + BROWN/GREY cards can be sold to neighbors."""
    res = resource.upper()
    fixed, c_sell, _ = extract_production(tab)
    return fixed.get(res, 0) + sum(1 for opts in c_sell if res in opts)

def buyer_trade_price(buyer_tab: Dict[str, Any], resource: str, seller_side: str) -> int:
    """RFC 7.9: 1 coin with matching Trading Post / Marketplace / Olympia B1; else 2 coins."""
    res = resource.upper()
    built = {c["card_id"] for c in buyer_tab.get("built_cards", [])}
    if res in MFG_RESOURCES:
        return 1 if "Marketplace" in built else 2
    if seller_side == "left" and "West Trading Post" in built:
        return 1
    if seller_side == "right" and "East Trading Post" in built:
        return 1
    wb = buyer_tab.get("wonder_board") or {}
    if wb.get("board") == "Olympia" and wb.get("side") == "B" and int(buyer_tab.get("wonder_stages_built", 0)) >= 1:
        return 1
    return 2

def _can_cover_choices(deficit: Dict[str, int], choices: List[Tuple[str, ...]]) -> bool:
    rem = {r: v for r, v in deficit.items() if v > 0}
    if not rem:
        return True
    relevant = [tuple(r for r in opts if r in rem) for opts in choices]
    relevant = [o for o in relevant if o]
    def dfs(i: int) -> bool:
        if all(v <= 0 for v in rem.values()):
            return True
        if i == len(relevant):
            return False
        if len(relevant) - i < sum(v for v in rem.values() if v > 0):
            return False
        for r in relevant[i]:
            if rem.get(r, 0) > 0:
                rem[r] -= 1
                if dfs(i + 1):
                    return True
                rem[r] += 1
        return dfs(i + 1)
    return dfs(0)

def can_satisfy_own_resources(tab: Dict[str, Any], res_req: Dict[str, int]) -> bool:
    fixed, c_sell, c_priv = extract_production(tab)
    deficit = {r: max(0, amt - fixed.get(r, 0)) for r, amt in res_req.items() if amt > 0}
    return _can_cover_choices(deficit, c_sell + c_priv)

def compute_cheapest_trade_plan(
    own_tab: Dict[str, Any],
    left_tab,
    right_tab,
    coins_req: int,
    res_req: Dict[str, int],
    coins_avail: int,
    allow_left: bool = True,
    allow_right: bool = True,
) -> Tuple[bool, int, List[Tuple[str, str, int, int]]]:
    if coins_avail < coins_req:
        return False, 0, []
    own_fixed, own_cs, own_cp = extract_production(own_tab)
    need_list: List[str] = []
    for r, amt in res_req.items():
        short = max(0, amt - own_fixed.get(r, 0))
        need_list.extend([r] * short)
    if not need_list:
        return True, coins_req, []

    slots = []
    for opts in own_cs + own_cp:
        slots.append((opts, 0, None))
    for side, ntab, allowed in (("left", left_tab, allow_left), ("right", right_tab, allow_right)):
        if not allowed or not ntab:
            continue
        nf, ncs, _ = extract_production(ntab)
        for r, cnt in nf.items():
            if cnt > 0 and r in need_list:
                p = buyer_trade_price(own_tab, r, side)
                for _ in range(min(cnt, need_list.count(r))):
                    slots.append(((r,), p, side))
        for opts in ncs:
            rel = tuple(r for r in opts if r in need_list)
            if rel:
                slots.append((rel, -1, side))

    budget = coins_avail - coins_req
    best_cost = budget + 1
    best_buys = None
    used = [False] * len(slots)

    def backtrack(idx: int, cur_cost: int, cur_buys: List[Tuple[str, str, int]]):
        nonlocal best_cost, best_buys
        if cur_cost >= best_cost:
            return
        if idx == len(need_list):
            best_cost = cur_cost
            best_buys = list(cur_buys)
            return
        r = need_list[idx]
        seen_keys = set()
        candidates = []
        for si, (opts, scost, side) in enumerate(slots):
            if used[si] or r not in opts:
                continue
            price = 0 if side is None else (buyer_trade_price(own_tab, r, side) if scost < 0 else scost)
            key = (side, opts, price)
            if key in seen_keys:
                continue
            seen_keys.add(key)
            candidates.append((price, si, side))
        candidates.sort(key=lambda x: x[0])
        for price, si, side in candidates:
            if cur_cost + price >= best_cost:
                break
            used[si] = True
            if side is not None:
                cur_buys.append((side, r, price))
            backtrack(idx + 1, cur_cost + price, cur_buys)
            if side is not None:
                cur_buys.pop()
            used[si] = False

    backtrack(0, 0, [])
    if best_buys is None:
        return False, 0, []
    grouped: Dict[Tuple[str, str, int], int] = {}
    for side, r, price in best_buys:
        grouped[(side, r, price)] = grouped.get((side, r, price), 0) + 1
    plan = [(side, r, qty, price) for (side, r, price), qty in grouped.items()]
    return True, coins_req + best_cost, plan

def immediate_card_coins(card: Dict[str, Any], own_tab: Dict[str, Any], left_tab, right_tab) -> int:
    """Immediate coins granted when building a YELLOW card."""
    if str(card.get("color", "")).upper() != "YELLOW":
        return 0
    cid = card.get("card_id", "")
    own_cards = own_tab.get("built_cards", [])
    l_cards = (left_tab or {}).get("built_cards", [])
    r_cards = (right_tab or {}).get("built_cards", [])
    if cid == "Tavern":
        return 5
    if cid == "Vineyard":
        return sum(1 for c in own_cards + l_cards + r_cards if c.get("color") == "BROWN")
    if cid == "Bazar":
        return 2 * sum(1 for c in own_cards + l_cards + r_cards if c.get("color") == "GREY")
    if cid == "Haven":
        return sum(1 for c in own_cards if c.get("color") == "BROWN")
    if cid == "Lighthouse":
        return sum(1 for c in own_cards if c.get("color") == "YELLOW")
    if cid == "Chamber of Commerce":
        return 2 * sum(1 for c in own_cards if c.get("color") == "GREY")
    if cid == "Arena":
        return 3 * int(own_tab.get("wonder_stages_built", 0))
    return 0

def immediate_wonder_stage_coins(stage: Dict[str, Any]) -> int:
    m = re.search(r"(?:Gain|Take)\s+(\d+)\s+coins?", str(stage.get("effect", "")), re.IGNORECASE)
    return int(m.group(1)) if m else 0

def optimize_science(symbols: List[str]) -> int:
    base_t = symbols.count("TABLET")
    base_c = symbols.count("COMPASS")
    base_g = symbols.count("GEAR")
    wildcards = symbols.count("WILDCARD")

    best_score = 0
    for wt in range(wildcards + 1):
        for wc in range(wildcards + 1 - wt):
            wg = wildcards - wt - wc
            t = base_t + wt
            c = base_c + wc
            g = base_g + wg
            score = (t * t) + (c * c) + (g * g) + (7 * min(t, c, g))
            if score > best_score:
                best_score = score
    return best_score

def _score_single_guild(gname: str, tab: Dict[str, Any], left_tab: Dict[str, Any], right_tab: Dict[str, Any]) -> int:
    stages_done = int(tab.get("wonder_stages_built", 0))
    if gname == "Workers Guild":
        return sum(1 for c in left_tab.get("built_cards", []) + right_tab.get("built_cards", []) if c.get("color") == "BROWN")
    if gname == "Builders Guild":
        return left_tab.get("wonder_stages_built", 0) + stages_done + right_tab.get("wonder_stages_built", 0)
    if gname == "Craftsmens Guild":
        return 2 * sum(1 for c in left_tab.get("built_cards", []) + right_tab.get("built_cards", []) if c.get("color") == "GREY")
    if gname == "Magistrates Guild":
        return sum(1 for c in left_tab.get("built_cards", []) + right_tab.get("built_cards", []) if c.get("color") == "BLUE")
    if gname == "Philosophers Guild":
        return sum(1 for c in left_tab.get("built_cards", []) + right_tab.get("built_cards", []) if c.get("color") == "GREEN")
    if gname == "Spies Guild":
        return sum(1 for c in left_tab.get("built_cards", []) + right_tab.get("built_cards", []) if c.get("color") == "RED")
    if gname == "Traders Guild":
        return sum(1 for c in left_tab.get("built_cards", []) + right_tab.get("built_cards", []) if c.get("color") == "YELLOW")
    if gname == "Shipowners Guild":
        return sum(1 for c in tab.get("built_cards", []) if c.get("color") in ("BROWN", "GREY", "PURPLE"))
    if gname == "Strategists Guild":
        return sum(1 for tok in left_tab.get("military_tokens", []) + right_tab.get("military_tokens", []) if tok == -1)
    return 0

def compute_all_scores(seating_order: List[int], tableaus: Dict[int, Dict[str, Any]]) -> Dict[int, Dict[str, int]]:
    final_scores = {}
    k = len(seating_order)

    for seat_idx, pid in enumerate(seating_order):
        tab = tableaus[pid]
        left_pid = seating_order[(seat_idx - 1) % k]
        right_pid = seating_order[(seat_idx + 1) % k]
        left_tab = tableaus[left_pid]
        right_tab = tableaus[right_pid]

        mil_score = sum(tab.get("military_tokens", []))
        coins = tab.get("coins", 0)
        treasury_score = coins // 3

        wonder_score = 0
        stages_done = tab.get("wonder_stages_built", 0)
        wb = tab.get("wonder_board", {})
        for st in wb.get("stages", [])[:stages_done]:
            wonder_score += parse_victory_points(st.get("effect", ""))

        civilian_score = 0
        for card in tab.get("built_cards", []):
            if card.get("color") == "BLUE":
                civilian_score += parse_victory_points(card.get("effect", ""))

        # Derive science symbols deterministically from built cards + Wonder stages
        science_symbols: List[str] = []
        for card in tab.get("built_cards", []):
            sym = card_science_symbol(card)
            if sym:
                science_symbols.append(sym)
        for st in wb.get("stages", [])[:stages_done]:
            sym = card_science_symbol(st)
            if sym:
                science_symbols.append(sym)
        scientific_score = optimize_science(science_symbols)

        commercial_score = 0
        for card in tab.get("built_cards", []):
            if card.get("color") == "YELLOW":
                cname = card.get("card_id", "")
                if cname == "Haven":
                    commercial_score += sum(1 for c in tab.get("built_cards", []) if c.get("color") == "BROWN")
                elif cname == "Lighthouse":
                    commercial_score += sum(1 for c in tab.get("built_cards", []) if c.get("color") == "YELLOW")
                elif cname == "Chamber of Commerce":
                    commercial_score += 2 * sum(1 for c in tab.get("built_cards", []) if c.get("color") == "GREY")
                elif cname == "Arena":
                    commercial_score += 1 * stages_done

        guild_score = 0
        for card in tab.get("built_cards", []):
            if card.get("color") == "PURPLE":
                guild_score += _score_single_guild(card.get("card_id", ""), tab, left_tab, right_tab)

        # Olympia Side B Stage 3: copy one neighbor's PURPLE guild card for maximum VP
        if wb.get("board") == "Olympia" and wb.get("side") == "B" and stages_done >= 3:
            best_extra_sci, best_extra_guild, best_gain = 0, 0, 0
            for ncard in left_tab.get("built_cards", []) + right_tab.get("built_cards", []):
                if ncard.get("color") != "PURPLE":
                    continue
                gname = ncard.get("card_id", "")
                if gname == "Scientists Guild":
                    gain = optimize_science(science_symbols + ["WILDCARD"]) - scientific_score
                    if gain > best_gain:
                        best_gain, best_extra_sci, best_extra_guild = gain, gain, 0
                else:
                    gain = _score_single_guild(gname, tab, left_tab, right_tab)
                    if gain > best_gain:
                        best_gain, best_extra_sci, best_extra_guild = gain, 0, gain
            scientific_score += best_extra_sci
            guild_score += best_extra_guild

        total = mil_score + treasury_score + wonder_score + civilian_score + scientific_score + commercial_score + guild_score
        final_scores[pid] = {
            "military": mil_score,
            "treasury": treasury_score,
            "wonder": wonder_score,
            "civilian": civilian_score,
            "scientific": scientific_score,
            "commercial": commercial_score,
            "guilds": guild_score,
            "total": total
        }

    return final_scores
