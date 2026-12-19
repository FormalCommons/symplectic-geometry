/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.QuadraticForm.PosDef
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Splitting a quadratic form into a positive and a negative definite part

Except for the first three results below, `K` is a linearly ordered field and `Q` a quadratic
form on a `K`-vector space `V`. We say informally that `Q` is *adapted* to a pair of subspaces
`(U, W)` if `U` and `W` are complementary, `Q` is positive definite on `U` and `Q` is negative
definite on `W`. As in Mathlib's `exists_finrank_eq_sigNeg_and_negDef`, the last two conditions
are written `(Q.restrict U).PosDef` and `((-Q).restrict W).PosDef`; no new predicate is introduced.

This file shows that, in finite dimension, a quadratic form is nondegenerate exactly when it is
adapted to some pair, and that the second subspace of such a pair can be taken of dimension
`sigNeg Q`. It also shows that, given complementary subspaces `U` and `W` and a third subspace
`U'` meeting `W` only in `0`, some quadratic form is adapted to `(U, W)` and is also positive
definite on `U'`.

For the last statement, choose a complement `G` of `W` that contains `U'`, a positive definite
form `N`, the projection `p` onto `U` along `W` and the projection `q` onto `W` along `G`, and
take `P = N ∘ p + N ∘ (q ∘ p) - N ∘ q`. On `U` it is `N`, on `W` it is `-N`, and on `G` it is at
least `N ∘ p`, which is positive away from `W`.

## Main results

* `QuadraticForm.exists_isCompl_posDef_negDef`: a nondegenerate form is adapted to some pair
  `(U, W)` with `finrank W = sigNeg Q`.
* `QuadraticForm.disjoint_of_posDef_negDef`: a subspace on which a form is positive definite
  and one on which it is negative definite meet only in `0`.
* `QuadraticForm.radical_eq_bot_of_codisjoint`,
  `QuadraticForm.nondegenerate_associated_of_codisjoint`: a form that is positive definite on `U`
  and negative definite on a subspace `W` with `U ⊔ W = ⊤` has trivial radical, so it is
  nondegenerate. These two, and the previous one, hold over any linearly ordered commutative ring
  (with `2` invertible for nondegeneracy).
* `QuadraticForm.exists_posDef_negDef_posDef`: for complementary `U`, `W` and `U'` disjoint
  from `W`, some form is adapted to `(U, W)` and positive definite on `U'`.
* `QuadraticForm.exists_posDef_negDef_negDef`: the same with the roles of the two signs swapped.
-/

public section

namespace QuadraticForm

open Module

section CommRing

variable {R V : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup V] [Module R V]

/-- A subspace on which a quadratic form is positive definite meets a subspace on which it is
negative definite only in `0`. -/
theorem disjoint_of_posDef_negDef {Q : QuadraticForm R V} {U W : Submodule R V}
    (hU : (Q.restrict U).PosDef) (hW : ((-Q).restrict W).PosDef) : Disjoint U W := by
  rw [Submodule.disjoint_def]
  intro x hxU hxW
  by_contra hx
  have hpos := hU ⟨x, hxU⟩ (by simpa using hx)
  have hneg := hW ⟨x, hxW⟩ (by simpa using hx)
  simp only [QuadraticMap.restrict_apply, neg_apply] at hpos hneg
  linarith

/-- A quadratic form that is positive definite on a subspace `U` and negative definite on a
subspace `W` with `U ⊔ W = ⊤` has trivial radical. -/
theorem radical_eq_bot_of_codisjoint {Q : QuadraticForm R V} {U W : Submodule R V}
    (hUW : Codisjoint U W) (hU : (Q.restrict U).PosDef) (hW : ((-Q).restrict W).PosDef) :
    Q.radical = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp (hUW.eq_top ▸ Submodule.mem_top (x := x))
  -- Adding the radical vector `u + w` to `-w` does not change the value of `Q`.
  have hQ : Q u = Q w := by
    have := (QuadraticMap.mem_radical_iff'.mp hx).2 (-w)
    rwa [add_neg_cancel_right, QuadraticMap.map_neg] at this
  have hu0 : 0 ≤ Q u := by simpa using hU.nonneg ⟨u, hu⟩
  have hw0 : 0 ≤ -Q w := by simpa using hW.nonneg ⟨w, hw⟩
  have hu' : u = 0 := by
    simpa using hU.anisotropic ⟨u, hu⟩ (by simp only [QuadraticMap.restrict_apply]; linarith)
  have hw' : w = 0 := by
    simpa using hW.anisotropic ⟨w, hw⟩
      (by simp only [QuadraticMap.restrict_apply, neg_apply]; linarith)
  rw [hu', hw', add_zero]

/-- A quadratic form that is positive definite on a subspace `U` and negative definite on a
subspace `W` with `U ⊔ W = ⊤` is nondegenerate: its associated bilinear form is
nondegenerate. -/
theorem nondegenerate_associated_of_codisjoint [Invertible (2 : R)] {Q : QuadraticForm R V}
    {U W : Submodule R V} (hUW : Codisjoint U W) (hU : (Q.restrict U).PosDef)
    (hW : ((-Q).restrict W).PosDef) :
    (QuadraticMap.associated Q).Nondegenerate :=
  QuadraticMap.nondegenerate_associated_iff.mpr
    (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr (radical_eq_bot_of_codisjoint hUW hU hW))

end CommRing

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V]

/-- A nondegenerate quadratic form on a finite-dimensional space is positive definite on some
subspace `U` and negative definite on a complement `W` of `U` of dimension `sigNeg Q`. -/
theorem exists_isCompl_posDef_negDef {Q : QuadraticForm K V}
    (hQ : (QuadraticMap.associated Q).Nondegenerate) :
    ∃ U W : Submodule K V, IsCompl U W ∧ (Q.restrict U).PosDef ∧ ((-Q).restrict W).PosDef ∧
      finrank K W = sigNeg Q := by
  obtain ⟨U, hUdim, hU⟩ := exists_finrank_eq_sigPos_and_posDef Q
  obtain ⟨W, hWdim, hW⟩ := exists_finrank_eq_sigNeg_and_negDef Q
  have hsum := sigPos_add_sigNeg_of_nondegenerate Q
    (QuadraticMap.nondegenerate_associated_iff.mp hQ)
  refine ⟨U, W, (Submodule.isCompl_iff_disjoint U W (by omega)).mpr
    (disjoint_of_posDef_negDef hU hW), hU, hW, hWdim⟩

/-- Let `U` and `W` be complementary subspaces of a finite-dimensional space, and `U'` a
subspace meeting `W` only in `0`. Some quadratic form is positive definite on `U` and on `U'`,
and negative definite on `W`. -/
theorem exists_posDef_negDef_posDef {U W U' : Submodule K V} (hUW : IsCompl U W)
    (hU' : Disjoint U' W) :
    ∃ P : QuadraticForm K V, (P.restrict U).PosDef ∧ ((-P).restrict W).PosDef ∧
      (P.restrict U').PosDef := by
  obtain ⟨N, hN⟩ := TauCeti.exists_posDef_quadraticForm K V
  obtain ⟨G, hU'G, hGW⟩ := hU'.exists_isCompl
  let p := U.projection W hUW
  let q := W.projection G hGW.symm
  refine ⟨N.comp p + N.comp (q ∘ₗ p) - N.comp q, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hp : p x = x := Submodule.projection_apply_left hUW x
    simpa [hp] using hN x (by simpa using hx)
  · have hp : p x = 0 := Submodule.projection_apply_right hUW x
    have hq : q x = x := Submodule.projection_apply_left hGW.symm x
    simpa [hp, hq] using hN x (by simpa using hx)
  · have hq : q x = 0 := Submodule.projection_apply_of_mem_right hGW.symm (hU'G x.property)
    have hp : p x ≠ 0 := fun h ↦ hx <| Subtype.ext <|
      (Submodule.disjoint_def.mp hU') x x.property
        ((Submodule.projection_apply_eq_zero_iff hUW).mp h)
    simpa [hq] using add_pos_of_pos_of_nonneg (hN _ hp) (hN.nonneg (q (p x)))

/-- Let `U` and `W` be complementary subspaces of a finite-dimensional space, and `W'` a
subspace meeting `U` only in `0`. Some quadratic form is positive definite on `U`, and negative
definite on `W` and on `W'`. -/
theorem exists_posDef_negDef_negDef {U W W' : Submodule K V} (hUW : IsCompl U W)
    (hW' : Disjoint W' U) :
    ∃ P : QuadraticForm K V, (P.restrict U).PosDef ∧ ((-P).restrict W).PosDef ∧
      ((-P).restrict W').PosDef := by
  obtain ⟨P, hW, hU, hW'⟩ := exists_posDef_negDef_posDef hUW.symm hW'
  exact ⟨-P, hU, by rwa [neg_neg], by rwa [neg_neg]⟩

end QuadraticForm

end
