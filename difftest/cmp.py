import os
import json,re,subprocess,sys
cases=json.load(open(sys.argv[1])); sf=sys.argv[2]; d=sys.argv[3]
s={int(re.findall(r'\d+',k)[0]):v for k,v in (l.split() for l in open(sf) if l.strip())}
bad=[]
for i,(k,t) in enumerate(cases):
    o='accept' if subprocess.run([os.environ.get('TLA_BIN','target/debug/rusted-tlaplus-parser'),f'{d}/M{i}.tla'],capture_output=True).returncode==0 else 'reject'
    if o!=s[i]: bad.append((i,k,t,s[i],o))
print(len(cases),'cases;',len(bad),'mismatches; SANY accepts',sum(v=='accept' for v in s.values()))
for i,k,t,a,b in bad: print(f"[{k}] SANY={a} ours={b} :: {t!r}")
