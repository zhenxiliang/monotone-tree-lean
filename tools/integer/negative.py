#!/usr/bin/env python3
"""Negative controls on in-memory copies of the verified archive inputs."""
import tempfile
from pathlib import Path
import audit
import finite

def main():
    if not __debug__: raise RuntimeError('Do not disable Python assertions')
    sources = audit.checkout()
    with tempfile.TemporaryDirectory(prefix='tree-negative-') as tmp:
        run_controls(sources, Path(tmp))

def run_controls(sources, out):
    s={k[10:]:v for k,v in sources.items() if k.startswith('TreeAudit.')}
    th,_,batch,_=audit.thresholds(s,out)
    tests=[
        ('Exhaustion','[60, 63,','[61, 63,',lambda z:audit.thresholds(z,out)),
        ('T16Checks','chunk 22 16 raw 5 =','chunk 22 16 raw 4 =',lambda z:audit.block_table(z,16,22)),
        ('Numbers60','def jUpper : ℕ := 121','def jUpper : ℕ := 001',lambda z:finite.fixed(z,60,th)),
        ('BatchPeak289','⟨⟨377,288','⟨⟨378,288',lambda z:finite.run_batch(z,th,batch)),
    ]
    for name,orig,repl,fn in tests:
        z=dict(s); z[name]=z[name].replace(orig,repl)
        assert z[name]!=s[name]
        try: fn(z)
        except (ValueError,AssertionError): print('Rejected modified input:',name)
        else: raise RuntimeError('Unexpected acceptance: '+name)
if __name__=='__main__': main()
