---- MODULE MCParenD ----
EXTENDS PrattRanges
MCAlpha == {"a","(",")","+","*","-","~","DOMAIN","ENABLED","'"}
Dump == status # "run" => PrintT(<<toks, status, IF status = "ok" THEN ret ELSE "-">>)
====
