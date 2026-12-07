#!/usr/bin/env bash
# Run one testcase through unify.py and write what it generates to testcases/<name>/out/.
#   scripts/testcase.sh FSCD
# Given:     testcases/<name>/model.maude, testcases/<name>/request.json
# Generated: testcases/<name>/out/{reply.json, footprint.txt, cert.udf}  (out/ is recreated each run)
set -euo pipefail

NAME=$1
ROOT=/home/byhoson/workspace/conPanna
DIR=$ROOT/testcases/$NAME

cd "$DIR"
rm -rf out
mkdir out
CONPANNA_DUMP=out python3 "$ROOT/producer/tools/unify.py" request.json > out/reply.json
ls out
