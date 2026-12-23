"""names_cmp.py [--levels] NAMES_BIN CLASSPATH DIR [LIBDIR...]: compare name resolution with SANY.

With --levels, compare level checking too.

CLASSPATH holds tla2tools.jar and the compiled SemV. Checks every DIR/*.tla whose name does not
start with "Lib". Prints modules that only one side accepts ("verdict"), and modules both reject for
different reasons ("codes"). One mistake often makes either side report follow-up errors, so sharing
one code is enough; modules with exactly the same codes are counted as "same".
"""
import collections
import glob
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

# Generic codes: "internal" (4003), "suspected unreachable" (4004) and "unsupported" (4005).
VAGUE = {"4003", "4004", "4005"}


def run(cmd, files):
    out = subprocess.run(cmd, input="\n".join(files), text=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL).stdout
    return dict(line.rsplit(" ", 1) for line in out.splitlines() if line.startswith("/") and ".tla " in line)


def main():
    levels = [a for a in sys.argv[1:] if a == "--levels"]
    binary, classpath, root, *libs = [a for a in sys.argv[1:] if a not in levels]
    root = os.path.abspath(root)
    files = [f for f in sorted(glob.glob(root + "/*.tla")) if not os.path.basename(f).startswith("Lib")]
    jobs = os.cpu_count() or 1
    java = ["java", "-XX:+UseSerialGC", "-DTLA-Library=" + os.pathsep.join([root] + libs), "-cp", classpath, "SemV"] + levels
    sany = {}
    with ThreadPoolExecutor(jobs) as pool:
        for part in pool.map(lambda i: run(java, files[i::jobs]), range(jobs)):
            sany.update(part)
    ours = run([binary] + levels + libs, files)
    count = collections.Counter()
    for f in files:
        s, o = sany.get(f, "missing"), ours.get(f, "missing")
        theirs, mine = set(s.split(",")), set(o.split(","))
        if "missing" in (s, o):
            kind = "missing"
        elif (s == "ok") != (o == "ok"):
            kind = "verdict"
        elif theirs - VAGUE and not theirs & mine:
            kind = "codes"
        else:
            kind = "same" if theirs == mine else "similar"
        count[kind, "ok" if s == "ok" else "rejected"] += 1
        if kind not in ("same", "similar"):
            print(kind, f, "SANY", s, "ours", o)
    print(dict(count))


main()
