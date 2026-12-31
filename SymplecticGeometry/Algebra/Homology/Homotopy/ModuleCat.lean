/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Homology.Homotopy

/-!
# Correcting a bounding chain by a chain homotopy

Let `h` be a chain homotopy from `e` to `e'`, maps of `ℕ`-graded chain complexes of modules
`P ⟶ Q`, and let `x` be an `n`-cycle of `P`. If an `(n + 1)`-chain `y` of `Q` bounds `e x`, then
`-h(x) + y` bounds `e' x` (`Homotopy.d_neg_hom_add_apply`). This is Tau Ceti's homotopy formula
at a cycle, `Homotopy.d_hom_apply_of_d_eq_zero`, which says that $d\,h(x) = e(x) - e'(x)$.

The typical use is with `y` the image of a chain `y₀` under a map `s`, where `e` factors as
`p ≫ s` and $d y_0 = p(x)$: then `-h(x) + s(y₀)` is a chain whose boundary is `e' x`. This is how
the singular chains of a homotopy give explicit bounding chains, for absolute and for relative
chains (`TopCat.Homotopy.d_neg_hom_add_singularChainComplexFunctor_map_f` and
`TopPair.Homotopy.d_neg_hom_add_singularChainComplexMap_f`, in
`SymplecticGeometry/AlgebraicTopology/Singular/PairHomotopy.lean`).

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], §2.1 (chain homotopies)
-/

public section

open CategoryTheory

namespace Homotopy

variable {R : Type*} [Ring R] {P Q : ChainComplex (ModuleCat R) ℕ} {e e' : P ⟶ Q}

/-- If `h` is a chain homotopy from `e` to `e'`, `x` an `n`-cycle and `y` an `(n + 1)`-chain whose
boundary is `e x`, then the boundary of `-h(x) + y` is `e' x`. -/
theorem d_neg_hom_add_apply (h : Homotopy e e') {n : ℕ} (x : P.X n) (y : Q.X (n + 1))
    (hx : P.d n (n - 1) x = 0) (hy : Q.d (n + 1) n y = e.f n x) :
    Q.d (n + 1) n (-h.hom n (n + 1) x + y) = e'.f n x := by
  rw [map_add, map_neg, h.d_hom_apply_of_d_eq_zero x hx, hy, neg_sub, sub_add_cancel]

end Homotopy

end
