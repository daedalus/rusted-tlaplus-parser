#!/usr/bin/env python3
"""Compare accept/reject of rusted-tlaplus-parser with SANY on a tree of real .tla files.

usage: corpus_cmp.py ROOT [ROOT...]    env: TLA_BIN (parser), SANY_CP (classpath with PV and SANY),
                                            TLA_FLAGS (extra parser flags, e.g. --sany-2024)

Modules that SANY cannot find (community modules, TLAPS libraries, ...) are replaced by empty stub
modules in a scratch copy, which cannot change syntax.
"""
import os, re, shutil, subprocess, sys, tempfile, collections

BIN = os.environ.get('TLA_BIN', 'target/debug/rusted-tlaplus-parser')
CP = os.environ['SANY_CP']                      # e.g. /tmp/pv/head:/tmp/sanyhead:tla2tools.jar
FLAGS = os.environ.get('TLA_FLAGS', '').split()

def stubs(root):
    std = set(re.findall(r'StandardModules/(\w+)\.tla',
                         subprocess.run(['unzip', '-l', CP.split(':')[-1]], capture_output=True, text=True).stdout))
    for d, _, fs in os.walk(root):
        have = {f[:-4] for f in fs if f.endswith('.tla')}
        for f in list(fs):
            if not f.endswith('.tla'):
                continue
            t = open(os.path.join(d, f), encoding='utf-8', errors='replace').read()
            names = set(re.findall(r'\bINSTANCE\s+(\w+)', t))
            for m in re.finditer(r'^\s*EXTENDS\s+([\w,\s]+?)(?=\n\s*\n|\n[A-Za-z\\\-=(])', t, re.M | re.S):
                names |= {x.strip() for x in m.group(1).split(',') if x.strip()}
            for n in names - have - std:
                open(os.path.join(d, n + '.tla'), 'w').write(f'---- MODULE {n} ----\n====\n')
                have.add(n)

def main(roots):
    work = tempfile.mkdtemp()
    files = []
    for r in roots:
        dst = os.path.join(work, os.path.basename(os.path.abspath(r)))
        shutil.copytree(r, dst)
        files += [os.path.join(d, f) for d, _, fs in os.walk(dst) for f in fs if f.endswith('.tla')]
    orig = set(files)
    stubs(work)
    by_dir = collections.defaultdict(list)
    for f in orig:
        by_dir[os.path.dirname(f)].append(f)
    sany = {}
    for d, fs in by_dir.items():
        out = subprocess.run(['java', '-cp', CP, 'PV'], input='\n'.join(fs) + '\n', capture_output=True,
                             text=True, cwd=d).stdout
        for l in out.splitlines():
            m = re.match(r'^(/\S+\.tla) (accept|reject)$', l)
            if m:
                sany[m.group(1)] = m.group(2)
    bad = 0
    for f in sorted(orig):
        r = subprocess.run([BIN] + FLAGS + [f], capture_output=True, text=True)
        mine = 'accept' if r.returncode == 0 else 'reject'
        if sany.get(f) != mine:
            bad += 1
            print(f'MISMATCH sany={sany.get(f)} ours={mine} {os.path.relpath(f, work)} {r.stderr.strip()[:120]}')
    print(f'{len(orig)} files, SANY accepts {sum(v == "accept" for v in sany.values())}, mismatches {bad}')
    shutil.rmtree(work)

if __name__ == '__main__':
    main(sys.argv[1:])
