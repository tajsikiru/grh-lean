#!/bin/bash
# two workers in parallel
run(){ id=$1; read p q r < <(python3 -c "import json;f=[x for x in json.load(open('fields.json')) if x['id']==$id][0];print(f['p'],f['q'],f['r'])")
  ./race8 $p $q $r 1000000000 tab$id.txt race_$id.csv 2>>err.log; echo "$id done" >> progress.log; }
export -f run
seq 1 24 | xargs -P 2 -I{} bash -c 'run {}'
echo ALLDONE >> progress.log
