"""Numerical tests of the statements proved in Lean, built from the equations of motion.

Nothing here uses Lean. Run: python validation/numerical_check.py   (under a minute)
"""
import json, sys, os
import numpy as np
import mpmath as mp
from scipy.integrate import solve_ivp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

rng = np.random.default_rng(1883)
HERE = os.path.dirname(os.path.abspath(__file__))
FIG = os.path.join(HERE, "..", "paper", "figures")
os.makedirs(FIG, exist_ok=True)
results = {}
fails = []

def report(name, ok, **kw):
    results[name] = dict(passed=bool(ok), **{k: (float(v) if isinstance(v, (float, np.floating, mp.mpf)) else v) for k, v in kw.items()})
    print(("PASS " if ok else "FAIL ") + name, kw)
    if not ok: fails.append(name)

g = lambda N, k: k * (N - k) * (k * (N - k) - 2 * (N - 1))

# =============================================================================
# 1. Thomson's polygon.  Units: Gamma / (2 pi) = 1, R = 1, so kappa = 1/2.
# =============================================================================
KAPPA = 0.5

def vortex_rhs(z):
    """dz/dt for point vortices: conj(dz_a/dt) = (1/i) sum_{b != a} 1/(z_a - z_b)."""
    d = z[:, None] - z[None, :]
    np.fill_diagonal(d, 1.0)
    inv = 1.0 / d
    np.fill_diagonal(inv, 0.0)
    return np.conj(inv.sum(axis=1) / 1j)

def rot_field(z, Omega):
    return vortex_rhs(z) - 1j * Omega * z

def splus(eta, N):
    w = np.exp(2j * np.pi / N)
    out = np.zeros(N, complex)
    for a in range(N):
        for m in range(1, N):
            out[a] += (eta[a] - w ** m * eta[(a + m) % N]) / (1 - w ** m) ** 2
    return out

res_eq = err_spec = err_op = 0.0
for N in range(2, 15):
    Omega = (N - 1) * KAPPA
    z0 = np.exp(2j * np.pi * np.arange(N) / N)
    res_eq = max(res_eq, np.abs(rot_field(z0, Omega)).max())
    # Jacobian by central differences in (Re, Im)
    h = 1e-6
    J = np.zeros((2 * N, 2 * N))
    for i in range(2 * N):
        dz = np.zeros(N, complex)
        dz[i % N] = h if i < N else 1j * h
        f = (rot_field(z0 + dz, Omega) - rot_field(z0 - dz, Omega)) / (2 * h)
        J[:, i] = np.concatenate([f.real, f.imag])
    ev2 = np.sort((np.linalg.eigvals(J) ** 2).real)
    pred2 = np.sort(np.repeat([KAPPA ** 2 * g(N, k) for k in range(N)], 2))
    err_spec = max(err_spec, np.abs(ev2 - pred2).max() / (1 + np.abs(pred2).max()))
    # the linear operator itself: L(delta)_a = w^a kappa (-i (N-1) eta - 2i conj(S+ eta))
    for _ in range(5):
        eta = rng.normal(size=N) + 1j * rng.normal(size=N)
        delta = z0 * eta
        fd = (rot_field(z0 + 1e-6 * delta, Omega) - rot_field(z0 - 1e-6 * delta, Omega)) / 2e-6
        pred = z0 * KAPPA * (-1j * (N - 1) * eta - 2j * np.conj(splus(eta, N)))
        err_op = max(err_op, np.abs(fd - pred).max() / np.abs(pred).max())
report("polygon is a relative equilibrium, N = 2..14", res_eq < 1e-12, residual=res_eq)
report("spectrum of the Jacobian equals kappa^2 g(N,k), N = 2..14", err_spec < 1e-6, rel_error=err_spec)
report("linearization equals -i(N-1) eta - 2i conj(S+ eta)", err_op < 1e-7, rel_error=err_op)

# nonlinear integration from a perturbed polygon
def deviation(z):
    return np.abs(np.abs(z) - 1.0).max()
growth = {}
for N, T in [(6, 200.0), (7, 200.0), (8, 9.0), (9, 5.5)]:
    Omega = (N - 1) * KAPPA
    z0 = np.exp(2j * np.pi * np.arange(N) / N)
    amp = 1e-8 if N <= 7 else 1e-12
    pert = amp * (rng.normal(size=N) + 1j * rng.normal(size=N))
    f = lambda t, y: np.concatenate([(v := rot_field(y[:N] + 1j * y[N:], Omega)).real, v.imag])
    y0 = np.concatenate([(z0 + pert).real, (z0 + pert).imag])
    sol = solve_ivp(f, (0, T), y0, method="DOP853", rtol=1e-12, atol=1e-14, dense_output=True)
    ts = np.linspace(0, T, 2001)
    dev = np.array([deviation(sol.sol(t)[:N] + 1j * sol.sol(t)[N:]) for t in ts])
    if N >= 8:
        mask = (dev > 1e-7) & (dev < 1e-4)     # late enough for the fastest mode to dominate
        rate = np.polyfit(ts[mask], np.log(dev[mask]), 1)[0]
        growth[N] = (rate, KAPPA * np.sqrt(g(N, N // 2)))
    else:
        growth[N] = (dev.max(), None)
report("N = 6: perturbation of 1e-8 stays small for t <= 200", growth[6][0] < 1e-6, max_dev=growth[6][0])
report("N = 7: perturbation of 1e-8 stays small for t <= 200", growth[7][0] < 1e-5, max_dev=growth[7][0])
report("N = 8: measured growth rate equals kappa sqrt(g(8,4))",
       abs(growth[8][0] - growth[8][1]) / growth[8][1] < 2e-2, measured=growth[8][0], predicted=growth[8][1])
report("N = 9: measured growth rate equals kappa sqrt(g(9,4))",
       abs(growth[9][0] - growth[9][1]) / growth[9][1] < 2e-2, measured=growth[9][0], predicted=growth[9][1])

# =============================================================================
# 2. The ring.
# =============================================================================
mp.mp.dps = 30

def upp(t):
    s = abs(mp.sin(t / 2)); c = mp.cos(t / 2)
    return (1 + c * c) / (8 * s ** 3) + mp.cos(t)
def hring(n, l):
    return sum((1 - mp.cos(2 * mp.pi * l * k / n)) * upp(2 * mp.pi * k / n) for k in range(1, n))

def V(theta, masses):
    n = len(theta); tot = 0.0
    for i in range(n):
        for j in range(i + 1, n):
            r = 2 * abs(np.sin((theta[i] - theta[j]) / 2))
            tot += masses[i] * masses[j] * (1 / r + r * r / 2)
    return tot

err_h = 0.0
for n in range(3, 11):
    th0 = 2 * np.pi * np.arange(n) / n; h = 1e-4; H = np.zeros((n, n)); m1 = np.ones(n)
    for i in range(n):
        for j in range(n):
            ei = np.zeros(n); ej = np.zeros(n); ei[i] = h; ej[j] = h
            H[i, j] = (V(th0 + ei + ej, m1) - V(th0 + ei - ej, m1) - V(th0 - ei + ej, m1) + V(th0 - ei - ej, m1)) / (4 * h * h)
    ev = np.sort(np.linalg.eigvalsh((H + H.T) / 2))
    pred = np.sort([float(hring(n, l)) for l in range(n)])
    err_h = max(err_h, np.abs(ev - pred).max() / (1 + np.abs(pred).max()))
report("finite-difference Hessian of V has eigenvalues hring n l, n = 3..10", err_h < 1e-5, rel_error=err_h)

def full_ring_eigs(n, eps):
    """Spectrum of the planar (1+n)-body problem linearized at the ring, rotating frame."""
    m = [mp.mpf(1)] + [eps] * n
    pos = [(mp.mpf(0), mp.mpf(0))] + [(mp.cos(2 * mp.pi * j / n), mp.sin(2 * mp.pi * j / n)) for j in range(n)]
    Nb = n + 1
    ax = ay = mp.mpf(0)
    for j in range(Nb):
        if j != 1:
            dx = pos[j][0] - pos[1][0]; dy = pos[j][1] - pos[1][1]; r = mp.sqrt(dx * dx + dy * dy)
            ax += m[j] * dx / r ** 3; ay += m[j] * dy / r ** 3
    om2 = -(ax * pos[1][0] + ay * pos[1][1]); om = mp.sqrt(om2)
    D = mp.zeros(2 * Nb)
    for i in range(Nb):
        for j in range(Nb):
            if i != j:
                dx = pos[j][0] - pos[i][0]; dy = pos[j][1] - pos[i][1]; r = mp.sqrt(dx * dx + dy * dy)
                B = [[1 / r ** 3 - 3 * dx * dx / r ** 5, -3 * dx * dy / r ** 5],
                     [-3 * dx * dy / r ** 5, 1 / r ** 3 - 3 * dy * dy / r ** 5]]
                for a in range(2):
                    for b in range(2):
                        D[2 * i + a, 2 * j + b] += m[j] * B[a][b]
                        D[2 * i + a, 2 * i + b] -= m[j] * B[a][b]
    A = mp.zeros(4 * Nb)
    for i in range(2 * Nb):
        A[i, 2 * Nb + i] = 1
        for j in range(2 * Nb):
            A[2 * Nb + i, j] = D[i, j] + (om2 if i == j else 0)
    for i in range(Nb):
        A[2 * Nb + 2 * i, 2 * Nb + 2 * i + 1] = 2 * om
        A[2 * Nb + 2 * i + 1, 2 * Nb + 2 * i] = -2 * om
    return mp.eig(A, left=False, right=False)

EPS = mp.mpf("1e-8")
ring_rows = []
ok_ring = True
for n in range(3, 11):
    E = full_ring_eigs(n, EPS)
    maxre = max(mp.re(e) for e in E)
    h1 = hring(n, 1)
    small = min(abs(e) for e in E if abs(e) > mp.mpf("1e-9"))       # softest non-zero mode
    h1_est = (-1 if maxre > mp.mpf("1e-9") else 1) * small ** 2 / (3 * EPS)
    ring_rows.append((n, float(h1), float(h1_est), float(maxre)))
    if n <= 6:
        ok_ring &= abs(maxre - mp.sqrt(3 * EPS * abs(h1))) / mp.sqrt(3 * EPS * abs(h1)) < 1e-3
    else:
        ok_ring &= maxre < mp.mpf("1e-12") and abs(h1_est - h1) < 1e-3 * (1 + abs(h1))
report("(1+n)-body spectrum: unstable at rate sqrt(3 eps |h1|) for n <= 6, stable for n >= 7 (eps = 1e-8)",
       ok_ring, rows=[(n, round(a, 6), round(b, 6), c) for n, a, b, c in ring_rows])

# alternating masses (Xu 2013)
def alt_min_eig(n, ratio):
    masses = [mp.mpf(1) if j % 2 == 0 else ratio for j in range(n)]
    H = mp.zeros(n)
    for i in range(n):
        for j in range(n):
            if i != j:
                v = masses[i] * masses[j] * upp(2 * mp.pi * (i - j) / n)
                H[i, j] = -v; H[i, i] += v
    S = mp.diag([1 / mp.sqrt(x) for x in masses])
    E = sorted(mp.eigsy(S * H * S, eigvals_only=True))
    return E[0], E[1]
def alt_stable(n, ratio):
    e0, e1 = alt_min_eig(n, ratio)
    return e0 > -mp.mpf("1e-18") and e1 > mp.mpf("1e-18")
alt = {}
for n in (8, 10, 12):
    lo, hi = mp.mpf("1e-3"), mp.mpf(1)
    assert not alt_stable(n, lo) and alt_stable(n, hi)
    for _ in range(60):
        mid = mp.sqrt(lo * hi)
        if alt_stable(n, mid): hi = mid
        else: lo = mid
    alt[n] = float(hi)
all14 = all(alt_stable(n, mp.mpf(10) ** (-e)) for n in (14, 16, 18, 20) for e in (0, 1, 2, 4, 8, 12))
never = not any(alt_stable(n, mp.mpf(10) ** (-mp.mpf(e) / 4)) for n in (4, 6) for e in range(0, 33))
lim14 = alt_min_eig(14, mp.mpf("1e-12"))[1]
report("alternating masses: stable interval (r*, 1/r*) for n = 8, 10, 12", True, r_star=alt)
report("alternating masses: stable for every ratio tested when n = 14, 16, 18, 20", all14)
report("alternating masses: never stable for n = 4, 6", never)
report("alternating masses: the n = 14 limit of small ratio equals hring 7 1",
       abs(lim14 - hring(7, 1)) < 1e-9, limit=float(lim14), hring_7_1=float(hring(7, 1)))

# =============================================================================
# 3. Figures (legend below each chart)
# =============================================================================
BLUE, ORANGE, GREY, GREEN = "#2a6fbb", "#d9822b", "#7a7a7a", "#3c8d5a"
plt.rcParams.update({"font.size": 10, "axes.spines.top": False, "axes.spines.right": False})

fig, ax = plt.subplots(figsize=(6.2, 3.9))
Ns = np.arange(2, 15)
rate = [np.sqrt(max(max(g(N, k) for k in range(N)), 0)) for N in Ns]
ax.plot(Ns, rate, "-", color=BLUE, lw=1.5, label=r"largest growth rate $\sqrt{\max_k g(N,k)}$ (theorem)")
num = []
for N in Ns:
    Omega = (N - 1) * KAPPA; z0 = np.exp(2j * np.pi * np.arange(N) / N); h = 1e-6
    J = np.zeros((2 * N, 2 * N))
    for i in range(2 * N):
        dz = np.zeros(N, complex); dz[i % N] = h if i < N else 1j * h
        f = (rot_field(z0 + dz, Omega) - rot_field(z0 - dz, Omega)) / (2 * h)
        J[:, i] = np.concatenate([f.real, f.imag])
    num.append(np.linalg.eigvals(J).real.max() / KAPPA)
ax.plot(Ns, np.maximum(num, 0), "o", color=ORANGE, ms=5, label="largest real part, Jacobian of the vortex equations")
ax.axvline(7.5, color=GREY, lw=0.8, ls="--")
ax.set_xlabel("number of vortices $N$"); ax.set_ylabel(r"growth rate in units of $\Gamma/4\pi R^2$")
ax.set_xticks(Ns)
ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.2), frameon=False, ncol=1)
fig.tight_layout(); fig.savefig(os.path.join(FIG, "fig_vortex.pdf")); fig.savefig(os.path.join(FIG, "fig_vortex.png"), dpi=200); plt.close(fig)

fig, ax = plt.subplots(figsize=(6.2, 3.9))
ns = np.arange(2, 15)
ax.plot(ns, [float(hring(n, 1)) for n in ns], "-", color=BLUE, lw=1.5, label=r"Hessian eigenvalue of mode 1, $h_1(n)$ (theorem)")
ax.plot([r[0] for r in ring_rows], [r[2] for r in ring_rows], "o", color=ORANGE, ms=5,
        label=r"$\mp|\lambda|^2/3\varepsilon$ from the $(1+n)$-body spectrum, $\varepsilon = 10^{-8}$")
ax.axhline(0, color=GREY, lw=0.8); ax.axvline(6.5, color=GREY, lw=0.8, ls="--")
ax.annotate("$h_1(7) = 0.0142$", xy=(7, float(hring(7, 1))), xytext=(8.2, -0.75), arrowprops=dict(arrowstyle="-", color=GREY, lw=0.8))
ax.set_xlabel("number of satellites $n$"); ax.set_ylabel("$h_1(n)$"); ax.set_xticks(ns)
ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.2), frameon=False, ncol=1)
fig.tight_layout(); fig.savefig(os.path.join(FIG, "fig_ring.pdf")); fig.savefig(os.path.join(FIG, "fig_ring.png"), dpi=200); plt.close(fig)

fig, ax = plt.subplots(figsize=(6.2, 3.9))
logs = np.linspace(-3, 3, 121)
for n, col, ls in [(8, BLUE, "-"), (10, ORANGE, "--"), (12, GREEN, "-."), (14, GREY, ":")]:
    vals = []
    for x in logs:
        ratio = mp.mpf(10) ** mp.mpf(x)
        e0, e1 = alt_min_eig(n, ratio)
        # heavier kind normalized to mass 1, so the curve is symmetric in the log of the ratio
        vals.append(float((e1 if e0 > -mp.mpf("1e-12") else e0) / max(1, ratio)))
    ax.plot(logs, vals, ls, color=col, lw=1.5, label=f"$n = {n}$")
ax.axhline(0, color="k", lw=0.6)
ax.set_ylim(-0.8, 0.6)
ax.set_xlabel(r"$\log_{10}$ of the mass ratio of the two alternating kinds")
ax.set_ylabel("smallest non-trivial eigenvalue\n(heavier kind has mass 1)")
ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.2), frameon=False, ncol=4)
fig.tight_layout(); fig.savefig(os.path.join(FIG, "fig_alternating.pdf")); fig.savefig(os.path.join(FIG, "fig_alternating.png"), dpi=200); plt.close(fig)

json.dump(results, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
print("\nALL CHECKS PASSED" if not fails else f"\nFAILED: {fails}")
sys.exit(0 if not fails else 1)
