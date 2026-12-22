"""Adversarial smoke tests. Uses Python stdlib only. Optional C# check on Windows."""
import csv
from ast import literal_eval
from pathlib import Path
from runpy import run_path
from fractions import Fraction as F
from math import isqrt
import sys, tempfile, subprocess, os

home = Path(__file__).resolve().parent

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def csv_test():
    a = run_path(str(home/'audit.py'))
    with (home.parent/'certificates'/'cases.csv').open(encoding='utf8',newline='') as stream:
        rows = list(csv.DictReader(stream))
    def test(r):
        a['schema'](r)
        require(a['coverage'](r)==95, 'starting boxes')
        a['check_row'](r[0])
    test(rows)
    first = rows[0]
    roots = literal_eval(first['root_lower_endpoints'])
    roots[0] += 1
    attacks = [
        {'node':'40'}, {'shape':'cycle'}, {'target_lo':'-1'},
        {'target_hi':str(int(first['target_hi'])+1)},
        {'root_lower_endpoints':str(roots)}, {'result':'split'},
        {'intervals':'[(1, 1, 0), (1.0, 1, 1)]'},
        {'intervals':'[(1, 1, 0), (2, 1, 1)]'},
        {'intervals':rows[1]['intervals']},
        {'intervals':'[(1, 1, 0), (7, 7, 1)]'},
        {'edges':'[(0, 1), (1, 0)]'},
        {'energy_hi':str(int(first['energy_hi'])+1)}
    ]
    for change in attacks:
        try:
            test([dict(first,**change)] + rows[1:])
        except (ValueError, KeyError):
            continue
        raise ValueError(('invalid certificate accepted', change))
    print('Unmodified control accepted. Rejected',len(attacks),'corrupted certificates.')

def reference(d):
    # L=4, n=2d. Enclose 2 - sqrt(2) + sqrt(4 - 2hv + 4 sqrt(v)).
    scale = 10**65
    def floor(x):
        return F(isqrt(int(x*scale**2)),scale)
    h = d-1
    v = F(1,(1+h//2)*(1+h-h//2))
    e = F(1,scale)
    rad = 4-2*h*v+4*floor(v)
    return 2-floor(2)-e+floor(rad), 2-floor(2)+floor(rad+4*e)+e

def csharp(src):
    # Exercise the same private/internal routine as VerifyConstants in either version.
    csc = Path(os.environ['WINDIR'])/'Microsoft.NET/Framework64/v4.0.30319/csc.exe'
    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        test = td/'Test.cs'
        exe = td/'Test.exe'
        test.write_text("""
using System;
using System.Reflection;
using RandicExactVerify;
class Test {
  static void Main(){
    var m=typeof(Program).GetMethod("BenchmarkBounds",BindingFlags.Static|BindingFlags.NonPublic);
    for(int d=3;d<=5;d++){
      object[] args={4,2*d,null,null};
      m.Invoke(null,args);
      Rat a=(Rat)args[2], b=(Rat)args[3];
      Console.WriteLine("{0} {1}/{2} {3}/{4}",d,a.Num,a.Den,b.Num,b.Den);
    }
  }
}
""",encoding='ascii')
        subprocess.run([str(csc),'/nologo','/r:System.Numerics.dll','/main:Test','/out:'+str(exe),str(src),str(test)], check=True)
        lines = subprocess.check_output([str(exe)],text=True).splitlines()
    require(len(lines)==3,'missing benchmark outputs')
    passed = 0
    for i,line in enumerate(lines,3):
        d,lo,hi = line.split()
        require(int(d)==i, 'wrong order')
        l,h = reference(i)
        a,b = F(lo), F(hi)
        ok = a<=l<=h<=b
        print('n =',2*i,'encloses reference:',ok,'lower too high:',a>h,'upper too low:',b<l,'reversed:',a>b)
        passed += ok
    require(passed==3, 'incorrect C# small-case bounds')

if __name__=='__main__':
    csv_test()
    if len(sys.argv)>1:
        csharp(home/'VerifyRandic.cs' if sys.argv[1]=='--csharp' else Path(sys.argv[1]).resolve())
