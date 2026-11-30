#!/bin/bash
# parse-level verdict from SANY only (semantic errors ignored)
f=$1
out=$(java -cp /home/claude/tla2tools.jar tla2sany.SANY $f 2>&1)
if echo "$out" | grep -qE "Parse Error|Lexical error|Fatal errors while parsing"; then echo "$f reject"; else echo "$f accept"; fi
