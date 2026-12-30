#!/bin/bash
# usage: run343742.sh first last threads logfile
for n in $(seq $1 $2); do nice -n 10 ./cs $n $3 dump2/c_$n.txt; done >> $4 2>&1
echo DONE >> $4
