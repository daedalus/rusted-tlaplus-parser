---- MODULE MCOpsD ----
EXTENDS PrattRanges
MCAlpha == {"a","=>","=","\\cdot","\\cup","..","+","%","-","\\X","\\wr","*","^","~","SUBSET","DOMAIN","ENABLED","'"}
Dump == status # "run" => PrintT(<<toks, status, IF status = "ok" THEN ret ELSE "-">>)
====
