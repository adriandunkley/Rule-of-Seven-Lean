# Rule-of-Seven-Lean

Lean 4 proofs, with Mathlib, of the two classical stability results in which the number seven
is the boundary:

* **Thomson's vortex polygon.** `N` equal point vortices at the corners of a regular polygon
  rotate rigidly. The linearization about that motion has eigenvalues `ℓ` with
  `ℓ² = κ² g(N, k)`, `g(N, k) = k(N - k)(k(N - k) - 2(N - 1))`, `κ = Γ/4πR²`, and they are all
  imaginary if and only if `N ≤ 7` (J. J. Thomson 1883, Havelock 1931).
* **Maxwell's ring.** `n` equal small satellites round a heavy planet. The Hessian of
  Moeckel's reduced potential at the regular `n`-gon is positive, apart from the rotation
  mode, if and only if `n ≥ 7` (Maxwell 1859, Moeckel 1994).

There are 78 theorems in 1,612 lines. A source audit found no unproved placeholders (`sorry` does not occur) and no
axiom is added. Seventy-six theorems depend on Lean's three standard axioms and two, proved by
`decide`, on `propext` alone.

Paper: [`paper/main.pdf`](paper/main.pdf) (source in `paper/main.tex`).

![Research overview](figures/repository-banner.svg)

**Status:** Research preprint and reproducibility package. Original builds are reported by the author; a fresh CI kernel check is not yet confirmed.

## Main results

```lean
theorem polygon_solves (hN : 2 ≤ N) {R : ℝ} (hR : R ≠ 0) (Γ : ℝ) {a : ℕ} (ha : a < N) (t : ℝ) :
    HasDerivAt (fun s => polygon N R Γ s a) (velocity N Γ (polygon N R Γ t) a) t

theorem isEigenvalue_iff (hN : 2 ≤ N) (ℓ : ℂ) :
    IsEigenvalue N ℓ ↔ ∃ k < N, ℓ ^ 2 = (gmode N k : ℂ)

theorem spectrallyStable_iff (hN : 2 ≤ N) : SpectrallyStable N ↔ N ≤ 7

theorem gmode_eq_zero_iff {k : ℕ} (hk0 : 0 < k) (hk : k < N) :
    gmode N k = 0 ↔ N = 7 ∧ (k = 3 ∨ k = 4)

theorem ring_iff (hn : 2 ≤ n) : (∀ ℓ, 1 ≤ ℓ → ℓ < n → 0 < hring n ℓ) ↔ 7 ≤ n
```

The heptagon is the only polygon with an extra zero mode; its Jordan chain (`heptagon_jordan`) gives linear growth despite spectral stability. Nonlinear stability is a separate cited result. Physical spectral conclusions assume nonzero circulation.
The ring at `n = 7` passes with a margin of `0.057` in `14.057`; the proof brackets
`cos(π/7)` between `0.9009` and `0.901` from its minimal cubic.

## What is proved

| Result | Lean name | File |
|---|---|---|
| Three sums over roots of unity, cosine sums | `sum_inv`, `sumT`, `sumC`, `sum_cos` | `Roots` |
| The polygon solves the point-vortex equations | `polygon_solves` | `Polygon` |
| Exact splitting of the vortex sum into value, linear term and quadratic remainder | `field_split` | `Polygon` |
| Spectrum of the linearization | `Lop_mode`, `isEigenvalue_iff` | `Polygon` |
| Stable spectrum iff `N ≤ 7`; a growing mode for `N ≥ 8` | `spectrallyStable_iff`, `exists_growing` | `Rule` |
| The heptagon: unique zero mode, Jordan block | `gmode_eq_zero_iff`, `heptagon_jordan` | `Rule` |
| Spectrum of the ring Hessian | `ring_eigen_iff`, `hring_symm` | `Ring` |
| Middle modes positive; formula for the mode `ℓ = 1` | `hring_pos`, `hring_one` | `Ring` |
| All modes positive iff `n ≥ 7` | `ring_iff`, `hring_one_nonpos` | `Ring` |

All names live in the namespace `Seven`.

## What is not proved

* The step from the vortex equations to the linear operator is done on paper. Lean proves the
  algebraic identity it rests on (`field_split`), and the operator is tested against a
  finite-difference Jacobian.
* Moeckel's theorem, which turns the sign of the Hessian into linear stability of the
  `(1+n)`-body problem for small satellite masses, is cited. Its small-mass predictions are tested against the linearized `(1+n)`-body problem at mass ratio `1e-8`; this does not prove the theorem.
* The closed form of `U''` is a definition in Lean; that it is the second derivative of
  `U = 1/r + r²/2` is checked with SymPy.
* Nonlinear stability of the heptagon (Kurakin and Yudovich 2002) and the finite-mass
  threshold for the ring (Roberts 2000) are outside the scope.
* The remark on rings of alternating masses in the paper is numerical.

## Verification status

The original development reports successful Lean builds and kernel replay. The editorial review reran the symbolic suite and audited the source; a fresh Lean build is still required. See `REVIEW.md` for the exact review scope.

## Build and check

Requires [elan](https://github.com/leanprover/elan). The Lean version and the Mathlib
revision are pinned in `lean-toolchain` and `lake-manifest.json`.

```bash
lake exe cache get   # download prebuilt Mathlib
lake build           # builds the proofs and runs the axiom audit
```

`lake build` also compiles `Audit.lean`, which asks Lean for the axioms behind all 78
theorems and fails if any answer changes.

To re-verify the compiled proofs with the kernel alone:

```bash
for m in Seven.Roots Seven.Polygon Seven.Rule Seven.Ring Seven; do
  lake env leanchecker $m
done
```

## Independent tests

These do not use Lean. They exist to catch a theorem whose statement is not the intended one.

```bash
pip install -r validation/requirements.txt
python validation/symbolic_check.py    # 24 checks with SymPy and mpmath
python validation/numerical_check.py   # vortex equations, (1+n)-body problem, figures
```

`validation/results.json` and `validation/symbolic_results.json` hold the output of the last
run.

## Layout

```
Seven/Roots.lean     sums over roots of unity
Seven/Polygon.lean   Thomson's polygon, the linearization and its spectrum
Seven/Rule.lean      the rule of seven for vortices, the heptagon
Seven/Ring.lean      the ring Hessian and the rule of seven for satellites
Audit.lean           axiom audit
validation/          SymPy, mpmath and SciPy tests
paper/               LaTeX source, figures and PDF
```

## Use of AI

Claude (Anthropic; model identified in the original research notes as Claude Fable 5.2) generated the Lean code, validation scripts and manuscript draft. ChatGPT assisted with literature verification, editorial revision and supplementary mathematical checks. Adrian Dunkley is responsible for the final research.

## Citation

See `CITATION.cff`.

## Licence

Apache 2.0. See `LICENSE`.
