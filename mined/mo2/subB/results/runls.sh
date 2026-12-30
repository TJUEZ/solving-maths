#!/bin/bash
# sequential local-search runs, one thread
for cfg in "7 240 21" "8 240 31" "10 240 41" "12 240 51"; do set -- $cfg; nice -n 10 ./ls $1 $2 $3 15 6 > ls_$1_s$3.txt 2>&1; done
echo DONE > ls_done.txt
