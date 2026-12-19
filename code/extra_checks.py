# Extra checks for the chip-firing paper (evidence only; the proofs do not use them).
# (1) For every M in [2, MMAX]: build F^(M) from the recurrence F(x,y)=floor(F(x-1,y)/2)+floor(F(x,y-1)/2),
#     and check Theorem 1.2: steps +-1, l_0=1, l_1=2, l_{N-1}=2, no down-down-up, and the bottom triangle
#     (Definition 2.1) is rows s..N-1 with s the last index of a longest row, and J = L-1.
# (2) For 1 <= n <= 7: play the chip-firing game with firings in a random order and compare the total number of
#     chips received at each vertex with the recurrence.
# (3) The row (2,4,8,10,10,8,4,2) of Remark 6.1: print the lengths of it and the rows that follow.
import random, sys
MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3000

def rows(M):
    a = [M]; out = []
    while any(a):
        out.append(a)
        b = [0] * (len(a) + 1)
        for x, v in enumerate(a):          # a[x] = F(x, r-x)
            b[x] += v // 2                 # to (x, r-x+1)
            b[x + 1] += v // 2             # to (x+1, r-x)
        a = b
    return out

def lengths(rs): return [sum(1 for v in r if v) for r in rs]

bad = 0
for M in range(2, MMAX + 1):
    l = lengths(rows(M)); N = len(l); L = max(l)
    s = max(i for i in range(N) if l[i] == L)
    J = 1
    while J < N and l[N - J - 1] == l[N - J] + 1: J += 1
    ok = (l[0] == 1 and l[1] == 2 and l[-1] == 2
          and all(abs(l[i + 1] - l[i]) == 1 for i in range(N - 1))
          and not any(l[i+1] == l[i]-1 and l[i+2] == l[i]-2 and l[i+3] == l[i]-1 for i in range(N - 3))
          and J == N - s and J == L - 1)
    if not ok:
        bad += 1; print("FAIL M =", M)
print(f"(1) M = 2..{MMAX}: failures = {bad}")

def game(n, seed):
    rnd = random.Random(seed)
    chips = {(0, 0): 2 ** n}; recv = {(0, 0): 2 ** n}
    while True:
        cand = [p for p, c in chips.items() if c >= 2]
        if not cand: break
        p = rnd.choice(cand); chips[p] -= 2
        for q in ((p[0] + 1, p[1]), (p[0], p[1] + 1)):
            chips[q] = chips.get(q, 0) + 1; recv[q] = recv.get(q, 0) + 1
    return recv
for n in range(1, 8):
    rec = game(n, 1000 + n)
    F = {(x, r - x): v for r, row in enumerate(rows(2 ** n)) for x, v in enumerate(row) if v}
    print(f"(2) n = {n}: random-order game agrees with the recurrence: {rec == F}")

a = [2, 4, 8, 10, 10, 8, 4, 2]; ls = []
while any(a):
    ls.append(sum(1 for v in a if v))
    b = [0] * (len(a) + 1)
    for x, v in enumerate(a): b[x] += v // 2; b[x + 1] += v // 2
    a = b
print("(3) lengths from the row (2,4,8,10,10,8,4,2):", ls)
