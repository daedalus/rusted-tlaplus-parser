#!/usr/bin/env python3
"""Differential test: TLC verdicts/trees (PrintT dump) vs the real parser.

usage: difftest.py <ops|par> <maxlen> <current|legacy>

Reads the TLC stdout log  <kind><maxlen>_<cur|leg>.log  from this directory and runs the
`tlc_diff` example binary (see README.md) on every token string of length <= maxlen.
Set TLC_DIFF to the binary if it is not at ../target/release/examples/tlc_diff.
"""
import itertools, json, os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.environ.get('TLC_DIFF', os.path.join(HERE, '..', 'target', 'release', 'examples', 'tlc_diff'))

ALPHABETS = {
    'ops': ["a", "=>", "=", "\\cdot", "\\cup", "..", "+", "%", "-", "\\X", "\\wr", "*", "^",
            "~", "SUBSET", "DOMAIN", "ENABLED", "'"],
    'par': ["a", "(", ")", "+", "*", "-", "~", "DOMAIN", "ENABLED", "'"],
}


def conv(s):
    return json.loads(s.replace('<<', '[').replace('>>', ']'))


def load(path):
    """TLC pretty-prints long records over several lines: re-join until brackets balance."""
    out, buf = {}, ''
    for line in open(path):
        if not buf and not line.startswith('<<'):
            continue
        buf += line.rstrip('\n') + ' '
        if buf.count('<<') == buf.count('>>'):
            toks, st, tree = conv(buf)
            out[tuple(toks)] = (st, tree if st == 'ok' else None)
            buf = ''
    return out


def run(dumpfile, alpha, n, dialect):
    d = load(dumpfile)
    allseq = [t for k in range(n + 1) for t in itertools.product(alpha, repeat=k)]
    missing = [t for t in allseq if t not in d]
    print(dumpfile, '| TLC results:', len(d), '| inputs:', len(allseq), '| missing:', len(missing))
    if missing:
        sys.exit('TLC log incomplete')
    inp = '\n'.join(' '.join(t) for t in allseq) + '\n'
    r = subprocess.run([BIN, dialect], input=inp, capture_output=True, text=True, check=True)
    lines = r.stdout.split('\n')[:len(allseq)]
    assert len(lines) == len(allseq), (len(lines), len(allseq))
    stats, bad = {'ok': 0, 'err': 0}, []
    for t, ln in zip(allseq, lines):
        st, js = ln.split('\t')
        rust = (st, json.loads(js) if st == 'ok' else None)
        stats[d[t][0]] += 1
        if rust != d[t]:
            bad.append((t, d[t], rust))
    print('TLC ok/err:', stats, '| mismatches vs Rust:', len(bad))
    for t, tl, ru in bad[:15]:
        print('  ', ' '.join(t), '\n     TLC :', tl, '\n     Rust:', ru)
    return bad


if __name__ == '__main__':
    kind, n, dia = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    bad = run(os.path.join(HERE, f'{kind}{n}_{dia[:3]}.log'), ALPHABETS[kind], n,
              'sany2024' if dia == 'legacy' else 'current')
    sys.exit(1 if bad else 0)
