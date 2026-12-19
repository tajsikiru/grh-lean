#!/bin/bash
run(){ id=$1
  args=$(python3 -c "import json;f=[x for x in json.load(open('fields2.json')) if x['id']==$id][0];print(f['d1'],f['d2'],f['k'],f['den'],' '.join(f['theta_num']))")
  ./race8g $args 1000000000 tab$id.txt race_$id.csv 2>>err.log; echo "$id done $(date -u +%H:%M:%S)" >> progress.log; }
export -f run
seq 1 24 | xargs -P 2 -I{} bash -c 'run {}'
echo ALLDONE >> progress.log
