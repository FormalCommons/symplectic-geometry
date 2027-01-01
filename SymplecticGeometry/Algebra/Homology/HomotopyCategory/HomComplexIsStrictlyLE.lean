/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# Components of cochains at a strictly bounded above complex

Let `K` and `L` be cochain complexes indexed by `ℤ`. If `K` is strictly bounded above by `a`
(`CochainComplex.IsStrictlyLE`), then every component of a cochain `γ : Cochain K F n` out of a
degree `p > a` is zero (`CochainComplex.HomComplex.Cochain.v_eq_zero_of_isStrictlyLE_src`), and
likewise, if `L` is strictly bounded above by `a`, every component of a cochain into `L` into a
degree `q > a` is zero (`CochainComplex.HomComplex.Cochain.v_eq_zero_of_isStrictlyLE_tgt`).
Both follow from `CochainComplex.isZero_of_isStrictlyLE`.
-/

public section

open CategoryTheory Limits

namespace CochainComplex.HomComplex.Cochain

variable {C : Type*} [Category* C] [Preadditive C]

/-- The components of a cochain out of a complex that is strictly bounded above by `a` vanish from
the degrees `p > a`. -/
lemma v_eq_zero_of_isStrictlyLE_src {K F : CochainComplex C ℤ} {a n : ℤ} [K.IsStrictlyLE a]
    (γ : Cochain K F n) {p q : ℤ} (hpq : p + n = q) (hp : a < p) : γ.v p q hpq = 0 :=
  (K.isZero_of_isStrictlyLE a p hp).eq_of_src _ _

/-- The components of a cochain into a complex that is strictly bounded above by `a` vanish into
the degrees `q > a`. -/
lemma v_eq_zero_of_isStrictlyLE_tgt {E L : CochainComplex C ℤ} {a n : ℤ} [L.IsStrictlyLE a]
    (γ : Cochain E L n) {p q : ℤ} (hpq : p + n = q) (hq : a < q) : γ.v p q hpq = 0 :=
  (L.isZero_of_isStrictlyLE a q hq).eq_of_tgt _ _

end CochainComplex.HomComplex.Cochain

end
