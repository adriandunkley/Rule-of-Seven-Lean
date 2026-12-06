/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Dunkley
-/
module

public import Seven.Roots
public import Seven.Polygon
public import Seven.Rule
public import Seven.Ring

/-!
# Seven

Two classical stability thresholds that both fall at seven, machine-checked.

* `Seven.polygon_solves`: Thomson's polygon of `N` equal point vortices rotates rigidly.
* `Seven.isEigenvalue_iff`: the spectrum of its linearization (Havelock 1931).
* `Seven.spectrallyStable_iff`: it is spectrally stable if and only if `N ≤ 7`.
* `Seven.heptagon_jordan`, `Seven.gmode_eq_zero_iff`: the heptagon alone has a Jordan block.
* `Seven.ring_eigen_iff`, `Seven.ring_iff`: a ring of `n` small equal satellites around a
  dominant mass is a nondegenerate minimum of the ring potential if and only if `n ≥ 7`.
-/
