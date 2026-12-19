# Functional check (no timing): structure of the captured 11x11 r0 product's coefficient fractions.
import sys
from fractions import Fraction
from sympy import Poly, QQ, symbols, gcd
e = symbols('e')
def poly(t):
    cs = [Fraction(*map(int, c.split('/'))) for c in t.split()] if t.strip() else []
    return Poly(list(reversed(cs)) or [0], e, domain=QQ)
def operand(line):
    out = []
    for c in line.split(';'):
        n, d = c.split('|')
        out.append((poly(n), poly(d)))
    return out
lines = open(sys.argv[1]).read().split('\n')
A, B = operand(lines[0]), operand(lines[1])
print('A==B', [(a[0]-b[0]).is_zero and (a[1]-b[1]).is_zero for a, b in zip(A, B)].count(True), 'of', len(A))
L = A[0][1]
print('common den', all((d - L).is_zero for _, d in A + B), 'deg', L.degree())
fl = L.factor_list()
print('den factor degrees', [(f.degree(), m) for f, m in fl[1]])
D = L * L
for k in range(len(A) + len(B) - 1):
    c = Poly(0, e, domain=QQ)
    for i in range(len(A)):
        j = k - i
        if 0 <= j < len(B):
            c = c + A[i][0] * B[j][0]
    g = gcd(c, D)
    print('k', k, 'numDeg', c.degree(), 'gcdDeg', g.degree(), 'maxbits', max(max(abs(q.p).bit_length(), q.q.bit_length()) for q in c.all_coeffs()))
