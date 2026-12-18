"""Check generated statements and proof sources, then audit the compared declarations.

Run after building Solution. The optional --no-axioms mode checks source files only.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = ['propext','Quot.sound','Classical.choice']
PREFIX = 'SpatialRelaxation.'
MARK = 'namespace SpatialRelaxation\n'
FORBIDDEN = re.compile(r'\b(?:sorry|admit|native_decide|unsafe|axiom|implemented_by|extern|run_tac)\b')
STMT = re.compile(r'(?ms)^theorem (\w+)\b(.*?) := by\n  (.+?)(?=\n\n|\nend SpatialRelaxation)')


def require(ok, message):
    if not ok:
        raise SystemExit('FAIL: '+message)


def source(p):
    return p.read_text(encoding='utf8')


def strip_comments(s):
    return re.sub(r'--[^\n]*','',re.sub(r'/-.*?-/','',s,flags=re.S))


def check():
    c = source(ROOT/'Challenge.lean')
    s = source(ROOT/'Solution.lean')
    require(len(c.encode())<=100*1024 and len(c.splitlines())<=1000,'statement size')
    require(re.findall(r'(?m)^public import (.+)$',c)==['Mathlib'],'statement imports')
    require(MARK in c and MARK in s,'missing namespace')
    cs,ss = c[c.index(MARK):],s[s.index(MARK):]
    xs,ys = STMT.findall(cs),STMT.findall(ss)
    require(xs and all(body=='sorry' for _,_,body in xs),'unexpected Challenge proof')
    require(len(xs)==len(re.findall(r'(?m)^theorem ',cs)),'unrecognized statement')
    require(all('SpatialRDAttractor.Entry.' in body for _,_,body in ys),
            'unexpected Solution proof')
    require(STMT.sub(r'theorem \1\2 := by\n',cs)==STMT.sub(r'theorem \1\2 := by\n',ss),
            'comparison text differs')
    names=[PREFIX+x[0] for x in xs]
    require(len(names)==len(set(names)),'duplicate declaration')
    require(json.loads(source(ROOT/'comparator.json'))==dict(challenge_module='Challenge',
        solution_module='Solution',theorem_names=names,permitted_axioms=ALLOWED),'comparator mismatch')
    print(len(names),'identical statement texts in comparator order (hosted comparison checks elaboration)')
    files=sorted((ROOT/'SpatialRelaxation').rglob('*.lean'))
    expected=sorted('SpatialRelaxation.'+f.stem for f in files)
    require(re.findall(r'(?m)^public import (.+)$',source(ROOT/'SpatialRelaxation.lean'))==expected,
            'library root does not cover the source tree')
    for p in files+[ROOT/'Solution.lean',ROOT/'SpatialRelaxation.lean',ROOT/'Challenge.lean']:
        text=source(p)
        if p.name=='Challenge.lean':
            text=text.replace(' := by\n  sorry\n',' := by\n')
        bad=FORBIDDEN.search(strip_comments(text))
        if bad: raise SystemExit(f'FAIL: {p.name} contains {bad.group()}')
    print(len(files),'proof modules checked')
    if '--no-axioms' in sys.argv:
        print('Source checks passed. Axiom check skipped.')
        return
    with tempfile.TemporaryDirectory() as tmp:
        audit=Path(tmp)/'Audit.lean'
        audit.write_text('import Solution\n'+''.join('#print axioms '+n+'\n' for n in names),
                         encoding='utf8')
        if os.environ.get('SPATIAL_LEAN'):
            cmd=[os.environ['SPATIAL_LEAN'],'-j2','-DwarningAsError=true',str(audit)]
            cwd=Path.cwd()
        else:
            cmd=['lake','env','lean',str(audit)]
            cwd=ROOT
        out=subprocess.run(cmd,cwd=cwd,capture_output=True,text=True,encoding='utf8')
        require(out.returncode==0,out.stdout+out.stderr)
    reports=dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",out.stdout))
    require(set(reports)==set(names),'missing axiom reports')
    for name,used in reports.items():
        require(set(map(str.strip,used.split(',')))<=set(ALLOWED),'unexpected axiom for '+name)
        print(name,used)
    print('PASS')


if __name__=='__main__':
    check()

