"""Rebuild two side-2 counters. Requires Python 3.9+ and Clang or GCC with C++17."""
from pathlib import Path
import csv, os, re, subprocess as sp, tempfile

ROOT = Path(__file__).resolve().parent

def run(*args):
    p = sp.run(args, cwd=ROOT, text=True, stdout=sp.PIPE, check=True)
    print(p.stdout, end='', flush=True)
    return p.stdout

def read_values(path):
    with path.open(newline='') as f:
        return [tuple(map(int, row)) for row in list(csv.reader(f))[1:]]

def main():
    cxx = os.environ.get('CXX', 'c++')
    with tempfile.TemporaryDirectory() as t:
        for name in ('recount', 'distribution', 'check_completion'):
            run(cxx, '-std=c++17', '-pthread', '-O3', '-Wall', '-Wextra', '-pedantic', name+'.cpp', '-o', str(Path(t)/name))
        a = run(str(Path(t)/'recount'), '1', '0', '600')
        b = run(str(Path(t)/'distribution'), '600')
        c = run(str(Path(t)/'check_completion'))
        if 'tested 79626240, magic 90576' not in c:
            raise ValueError('Wrong size-four restricted count or incomplete search')
    # Read the historical reported numbers only after both computations finish.
    reference = read_values(ROOT/'Gazette-2006-p239-Table2.csv')
    bins = [tuple(map(int, line.split(','))) for line in b.splitlines()[1:]]
    if len(reference)!=12 or bins!=reference+[(i,0) for i in range(13,25)]:
        raise ValueError('Computed distribution differs from Table 2')
    count = sum(j for i,j in reference)
    m = re.search(r'labelled=(\d+) D6=(\d+) remainder=0', a)
    if not m or tuple(map(int,m.groups()))!=(12*count,count):
        raise ValueError('Two counts disagree')
    if f'canonical={count} ' not in b or count != 59674527:
        raise ValueError('Inconsistent published total')
    print('PASS. Both exhaustive counts agree. All twelve published bins agree.', flush=True)
if __name__=='__main__':
    main()
