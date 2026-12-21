"""Cross-check the paper's density table and the integer solver's overlap trace.
This is a consistency test. The C++ program supplies the local inequalities.
"""
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
def check(ok, text):
    if not ok:
        raise ArithmeticError(text)

paper = (here / "Erdos451-supplement.tex").read_text()
cpp = (here / "verify451.cpp").read_text()
data = {}
for row in paper.split(r"\label{parameters}",1)[1].split(r"\bottomrule",1)[0].splitlines():
    if not re.match(r'^\d+ &',row):
        continue
    digits = [int(x) for x in re.findall(r"-?\d+",row)]
    check(len(digits)%4==0,"table columns")
    for j in range(0,len(digits),4):
        index = digits[j]
        check(index not in data,"duplicate index")
        data[index] = digits[j+1:j+4]
check(sorted(data)==list(range(2,100)),"missing rows")
code = re.findall(r"^    \{(\d+),(-?\d+),(\d+)\}, // (\d+)$", cpp, re.M)
check(len(code)==98,"C++ table length")
for m,n,a,i in code:
    check(data[int(i)]==list(map(int,(m,n,a))),"table differs from executable")
print("PASS  All 98 parameter triples in the paper match the source")

# Read the sample counts and endpoints directly from the printed table.
table = re.findall(
    r"^(Existence|Counting|Mean square) & \$0\.(\d{4})\$ & (\d+) & (\d+) & (\d+)\\\\$",
    paper, re.M)
check(len(table)==3, "missing or repeated sample rows")
expected = [("Existence",4002,11), ("Counting",3650,11), ("Mean square",4650,4)]
lines = iter(Path(sys.argv[1] if len(sys.argv)>1 else here / "trace.txt").read_text().splitlines())
for mode,(label,target,limit) in enumerate(expected):
    row=table[mode]
    check(row[0]==label and int(row[1])==target, "case or target mismatch")
    first,count,end=map(int,row[2:])
    check(count>0, "empty sample list")
    check(next(lines)==f"mode {mode}  target {target}/10000","trace header")
    through = 0
    for i in range(count):
        j,total,radius,last = map(int,next(lines).split())
        check(j>0 and radius>0 and last==j+radius,"endpoint")
        check(10*total-9800*radius>=target*(j+radius),"gain")
        if i==0:
            check(j==first,"first grid point")
        else:
            check(j-radius<=through,"gap")
        through=max(through,last)
    check(through==end and end>=limit*20001,"incomplete range")
    check(next(lines)==f"PASS mode {mode}  {count} sample points","trace trailer")
    print(f"PASS  Mode {mode} covers [0,{limit}] with {count} samples")
check(next(lines,None) is None,"trailing data")
