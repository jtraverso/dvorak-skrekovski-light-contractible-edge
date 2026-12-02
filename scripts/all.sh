#!/bin/bash
cd /c/lean/dvorak_skrekovski
bash scripts/depc.sh /c/lean/dvorak_skrekovski "$@" 2>&1 | grep -v "warning\|linter\|omit\|consider\|^  \[\|^$\|Note:\|push_neg\|macro\|open Lean\|\`\`\`\|If you'd rather" > .tmp/all.log
echo DONE >> .tmp/all.log
