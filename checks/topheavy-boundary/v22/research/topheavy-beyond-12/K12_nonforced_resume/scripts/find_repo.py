import os
def find_repo(start):
    d=os.path.abspath(start)
    while True:
        if os.path.isdir(os.path.join(d,'research','topheavy-beyond-9','D10')) and os.path.isdir(os.path.join(d,'results')):
            return d
        nd=os.path.dirname(d)
        if nd==d: raise RuntimeError('repo root not found from '+start)
        d=nd
