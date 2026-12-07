#!/usr/bin/env bash
# Run one testcase through unify.py and write what it generates to testcases/<name>/out/.
# Usage:     scripts/testcase.sh FSCD
# Given:     testcases/<name>/model.maude, testcases/<name>/request.json
# Generated: testcases/<name>/out/{reply.json, footprint.txt, cert.udf} (+ rebuilt.udf, step 2)
#            (out/ is recreated each run)
set -euo pipefail

NAME=$1
ROOT=$(cd "$(dirname "$0")/.." && pwd)
DIR=$ROOT/testcases/$NAME

cd "$DIR"
rm -rf out
mkdir out

# unify.py: generates `footprint.txt` & `cert.udf` from `request.json` & `model.maude`
CONPANNA_DUMP=out python3 "$ROOT/producer/tools/unify.py" request.json > out/reply.json

# (optional) uncomment below to reproduce `cert.udf`` from `footprint.txt``
# python3 "$ROOT/producer/tools/footprint_to_udf.py" request.json out/footprint.txt > out/rebuilt.udf
# diff out/rebuilt.udf out/cert.udf && echo "cert.udf = rebuilt from footprint.txt"

ls out
