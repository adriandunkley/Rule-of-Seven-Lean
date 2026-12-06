"""Independent symbolic and high-precision checks of the identities proved in Lean.

Nothing here uses Lean. Run: python validation/symbolic_check.py
"""
import json, sys
import mpmath as mp
import sympy as sp

mp.mp.dps = 40
results = []

def check(name, ok, detail=""):
    results.append({"name": name, "pass": bool(ok), "detail": str(detail)})
    print(("PASS " if ok else "FAIL ") + name + (f"  [{detail}]" if detail else ""))

# --- 1. sums over roots of unity (Roots.lean) ---------------------------------
err_inv = err_T = err_C = mp.mpf(0)
for N in range(2, 25):
    w = mp.e ** (2j * mp.pi / N)
    for z in (w, 1 / w):
        s = sum(1 / (1 - z ** m) for m in range(1, N))
        err_inv = max(err_inv, abs(s - mp.mpf(N - 1) / 2))
        for i in range(1, N + 1):
            t = sum((z ** m) ** i / (1 - z ** m) for m in range(1, N))
            err_T = max(err_T, abs(t - (i - mp.mpf(N + 1) / 2)))
        for j in range(1, N + 2):
            c = sum((1 - (z ** m) ** j) / (1 - z ** m) ** 2 for m in range(1, N))
            err_C = max(err_C, abs(c - (mp.mpf(N - 1) - (j - 1) * (N - j + 1)) / 2))
check("sum_inv: sum 1/(1-w^m) = (N-1)/2, N = 2..24", err_inv < 1e-30, mp.nstr(err_inv, 3))
check("sumT: sum (w^m)^i/(1-w^m) = i-(N+1)/2", err_T < 1e-30, mp.nstr(err_T, 3))
check("sumC: Havelock's sum", err_C < 1e-28, mp.nstr(err_C, 3))

# --- 2. the mode block and g(N,k) (Polygon.lean, Rule.lean) -------------------
l, P, c, X, Y = sp.symbols("l P c X Y")
I = sp.I
M = sp.Matrix([[-I * P, -2 * I * c], [2 * I * c, I * P]])
check("mode block squares to (4c^2 - P^2) Id", sp.simplify(M * M - (4 * c ** 2 - P ** 2) * sp.eye(2)) == sp.zeros(2))
Ns, k = sp.symbols("N k")
cm = ((Ns - 1) - k * (Ns - k)) / 2
check("4 c_k^2 - (N-1)^2 = k(N-k)(k(N-k) - 2(N-1))",
      sp.expand(4 * cm ** 2 - (Ns - 1) ** 2 - k * (Ns - k) * (k * (Ns - k) - 2 * (Ns - 1))) == 0)
g = lambda N, k: k * (N - k) * (k * (N - k) - 2 * (N - 1))
check("g(N,k) <= 0 for all k when N <= 7", all(g(N, k) <= 0 for N in range(2, 8) for k in range(N)))
check("g(N,k) < 0 for 0 < k < N when N <= 6", all(g(N, k) < 0 for N in range(2, 7) for k in range(1, N)))
check("g(N, N//2) > 0 for 8 <= N <= 2000", all(g(N, N // 2) > 0 for N in range(8, 2001)))
zeros = [(N, k) for N in range(2, 400) for k in range(1, N) if g(N, k) == 0]
check("g(N,k) = 0 with 0 < k < N only for (7,3), (7,4)", zeros == [(7, 3), (7, 4)], zeros)
M7 = sp.Matrix([[-I * 6, -2 * I * (-3)], [2 * I * (-3), I * 6]])
check("heptagon block (k = 3) is nilpotent and non-zero", M7 * M7 == sp.zeros(2) and M7 != sp.zeros(2))
check("heptagon Jordan chain", M7 * sp.Matrix([1, 1]) == sp.zeros(2, 1)
      and M7 * sp.Matrix([0, -I / 6]) == sp.Matrix([1, 1]))

# --- 3. exact splitting 1/(A+d) (field_split) ----------------------------------
A, d = sp.symbols("A d")
check("1/(A+d) = 1/A - d/A^2 + d^2/(A^2 (A+d))",
      sp.simplify(1 / (A + d) - (1 / A - d / A ** 2 + d ** 2 / (A ** 2 * (A + d)))) == 0)

# --- 4. the ring potential (Ring.lean) ------------------------------------------
th = sp.symbols("theta", positive=True)
U = 1 / (2 * sp.sin(th / 2)) + 2 * sp.sin(th / 2) ** 2          # 1/r + r^2/2, r = 2 sin(theta/2)
Upp = (1 + sp.cos(th / 2) ** 2) / (8 * sp.sin(th / 2) ** 3) + sp.cos(th)
vals = [abs(sp.N((sp.diff(U, th, 2) - Upp).subs(th, sp.Rational(v, 10)), 40)) for v in (3, 11, 29, 44, 60)]
check("U'' = (1 + cos^2(theta/2)) / (8 sin^3(theta/2)) + cos(theta)", max(vals) < 1e-25, max(vals))

def upp(t):
    return (1 + mp.cos(t / 2) ** 2) / (8 * mp.sin(t / 2) ** 3) + mp.cos(t)
def hring(n, l):
    return sum((1 - mp.cos(2 * mp.pi * l * k / n)) * upp(2 * mp.pi * k / n) for k in range(1, n))
def sring(n):
    return sum(2 / mp.sin(mp.pi * k / n) - mp.sin(mp.pi * k / n) for k in range(1, n))

e1 = max(abs(hring(n, 1) - (sring(n) / 4 - mp.mpf(n) / 2)) for n in range(3, 61))
check("hring n 1 = sring n / 4 - n / 2, n = 3..60", e1 < 1e-30, mp.nstr(e1, 3))
e2 = max(abs(sum(mp.sin(mp.pi * k / n) for k in range(1, n)) - mp.cot(mp.pi / (2 * n))) for n in range(1, 61))
check("sum sin(pi k / n) = cot(pi / 2n)", e2 < 1e-30, mp.nstr(e2, 3))
check("hring n l > 0 for 2 <= l <= n-2, n = 4..60",
      all(hring(n, l) > 0 for n in range(4, 61) for l in range(2, n - 1)))
e3 = max(abs(hring(n, n - l) - hring(n, l)) for n in range(2, 30) for l in range(0, n + 1))
check("hring n (n - l) = hring n l", e3 < 1e-30, mp.nstr(e3, 3))
check("hring 2 1 = -7/4", abs(hring(2, 1) + mp.mpf(7) / 4) < 1e-35)
check("sring n <= 2n for n = 3..6", all(sring(n) <= 2 * n for n in range(3, 7)),
      [mp.nstr(sring(n) - 2 * n, 6) for n in range(3, 7)])
check("sring n > 2n for n = 7..400", all(sring(n) > 2 * n for n in range(7, 401)))
check("sring 7 - 14 = 0.0568...", abs(sring(7) - 14 - mp.mpf("0.05683270")) < 1e-7, mp.nstr(sring(7) - 14, 10))
c7 = mp.cos(mp.pi / 7)
check("cos(pi/7) solves 8c^3 - 4c^2 - 4c + 1 = 0 and lies in (0.9009, 0.901)",
      abs(8 * c7 ** 3 - 4 * c7 ** 2 - 4 * c7 + 1) < 1e-35 and mp.mpf("0.9009") < c7 < mp.mpf("0.901"))
lower = lambda n: 2 * (3 * n / mp.pi + n - 5) - 2 * n / mp.pi
check("the bound used for n >= 8 exceeds 2n", all(lower(n) > 2 * n for n in range(8, 2000)), mp.nstr(lower(8) - 16, 5))
S1 = mp.mpf(43403) / 100000; S2 = 2 * S1 * mp.mpf(901) / 1000; S3 = S1 * (4 * (mp.mpf(901) / 1000) ** 2 - 1)
num7 = 2 * (2 / S1 + 2 / S2 + 2 / S3 - S1 - S2 - S3)
check("the rational bound used for n = 7 exceeds 14", num7 > 14, mp.nstr(num7, 8))

ok = all(r["pass"] for r in results)
print(f"\n{sum(r['pass'] for r in results)}/{len(results)} checks passed")
json.dump(results, open(__file__.replace("symbolic_check.py", "symbolic_results.json"), "w"), indent=1)
sys.exit(0 if ok else 1)
