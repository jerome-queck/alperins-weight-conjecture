import json, pathlib, subprocess, sys, time
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
from check import inspect_export, AXIOMS
d = Path(sys.argv[1])
targets = ['AWC.Cyclic.'+x for x in (
    'normal_equivariant','action_equivariant','outer_equivariant',
    'Over.orbit_iff','Over.conjecture73','Over.conjecture73_characters',
    'Over.extension_iff','Over.local_values_eq','Over.ebr_card','Over.bq_iff','Over.mrr73','Over.normal_mrr73','Over.projective_defect','Over.zero_eq')]
proof = d/'proof.jsonl'
def run(*args, **kw):
    print(time.strftime('%H:%M:%S'), *args,flush=True)
    return subprocess.run(args,**kw)
with proof.open('xb') as f:
    run('leanexport','MRRDefect','--',*targets,stdout=f,check=True)
inspect_export(proof,set(targets))
for mode in ['deny-propext','allow']:
    config=d/(mode+'.json')
    config.write_text(json.dumps(dict(use_stdin=False,export_file_path=str(proof),
        permitted_axioms=sorted(AXIOMS-({'propext'} if mode=='deny-propext' else set())),
        unpermitted_axiom_hard_error=True,num_threads=2,nat_extension=True,string_extension=True)))
    r=run('nanoda_bin',str(config),text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(r.stdout,flush=True)
    if mode=='deny-propext':
        if r.returncode!=1 or 'unpermitted axiom "propext"' not in r.stdout:
            raise RuntimeError('invalid control')
        print('PASS deny-propext',flush=True)
    else:
        r.check_returncode()
        print('PASS Nanoda',flush=True)
run('leanchecker','--from-export',str(proof),check=True)
print(time.strftime('%H:%M:%S'),'PASS empty Lean kernel',flush=True)
