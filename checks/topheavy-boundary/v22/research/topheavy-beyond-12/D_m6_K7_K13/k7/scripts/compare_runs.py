#!/usr/bin/env python3
"""Compare a full reproduction search run with the saved exact run,
ignoring only the timing field time=<digits>.<digits> printed by the C++
binary.  Every other byte of the PROG/RESULT/GRAND lines must match exactly.
All arithmetic/assertions are exact integer/string operations."""
import os, re, sys, hashlib

def canon(path):
    out = []
    time_re = re.compile(rb" time=[0-9]+\.[0-9]+")
    with open(path, "rb") as f:
        for line in f:
            out.append(time_re.sub(b" time=<ignored>", line))
    return b"".join(out)

def sha(b):
    return hashlib.sha256(b).hexdigest()

saved_stderr, full_stderr, saved_out, full_out, saved_stdout, full_stdout = sys.argv[1:7]
for a,b in ((saved_stderr,full_stderr),(saved_out,full_out),(saved_stdout,full_stdout)):
    ca, cb = canon(a), canon(b)
    assert ca == cb, (a,b,sha(ca),sha(cb))
    assert len(ca) > 0
print("REPRO_CANONICAL_MATCH stderr_sha=%s out_sha=%s stdout_sha=%s" % (
    sha(canon(full_stderr)), sha(canon(full_out)), sha(canon(full_stdout))))
