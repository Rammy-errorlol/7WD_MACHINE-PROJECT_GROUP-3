@echo off
start "A" cmd /k py peer_7wd.py --name A --port 9001 --room demo --verbose
start "B" cmd /k py peer_7wd.py --name B --port 9002 --room demo --verbose
start "C" cmd /k py peer_7wd.py --name C --port 9003 --room demo --verbose
start "D" cmd /k py peer_7wd.py --name D --port 9004 --room demo --verbose