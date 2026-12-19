/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
import SymplecticGeometry.Geometry.Manifold.Morse.LinearGradientLike
import SymplecticGeometry.LinearAlgebra.QuadraticForm.DefiniteSplitting
import TauCeti.LinearAlgebra.Submodule.CommonComplement

/-!
# Nondegenerate quadratic forms of one index are joined by a gradient-like chain

Let `E` be a finite-dimensional real normed space. Two nondegenerate quadratic forms `Q₀` and
`Q₁` on `E` with the same negative index `sigNeg` are joined by a finite chain of nondegenerate
quadratic forms in which any two consecutive forms have a common linear field `A` satisfying the
gradient-like inequality `c * (‖A z‖ ^ 2 + ‖dP_z‖ ^ 2) ≤ dP_z (A z)` at every point `z`, for
some `c > 0`, for both of them. This is the inequality of
`SymplecticGeometry.IsGradientLikeAt.exists_pos_eventually_mul_le`, here at every point.

A local change of a function along a fixed gradient-like field
(`Morse/LocalFunctionChange.lean`, after Cieliebak–Eliashberg, Proposition 9.23 (a)) can then
move a function from one nondegenerate quadratic model to any other of the same index in
finitely many steps.

## Main results

* `SymplecticGeometry.exists_gradientLike_chain_of_sigNeg_eq`: the chain.

## Implementation notes

Choose splittings `E = U₀ ⊕ W₀` and `E = U₁ ⊕ W₁` with `Q₀` positive definite on `U₀` and
negative definite on `W₀`, and likewise for `Q₁`, with `W₀` and `W₁` of dimension `sigNeg`
(`QuadraticForm.exists_isCompl_posDef_negDef`). Since `W₀` and `W₁` have the same dimension they
have a common complement `C` (Tau Ceti's `Submodule.exists_isCompl_isCompl_of_finrank_eq`). The
chain is `Q₀, P₁, P₂, P₃, Q₁`, where `P₁` is adapted to `(U₀, W₀)` and to `(C, W₀)`, `P₂` to
`(C, W₀)` and to `(C, W₁)`, and `P₃` to `(C, W₁)` and to `(U₁, W₁)`
(`QuadraticForm.exists_posDef_negDef_posDef`, `QuadraticForm.exists_posDef_negDef_negDef`).
Consecutive forms are adapted to a common splitting, whose linear field (identity on the first
summand, minus the identity on the second) is gradient-like for both
(`SymplecticGeometry.exists_pos_mul_le_fderiv_apply_projection_sub_projection_pair`). No case
distinction on the index or on the dimension of `E` is needed.
-/

public section

namespace SymplecticGeometry

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Nondegenerate quadratic forms of one index are joined by a gradient-like chain.** Let
`Q₀` and `Q₁` be nondegenerate quadratic forms on a finite-dimensional real normed space `E`
with `sigNeg Q₀ = sigNeg Q₁`. There is a chain `Q₀ = P 0, P 1, …, P m = Q₁` of nondegenerate
quadratic forms such that, for each `j < m`, some continuous linear field `A` and some `c > 0`
satisfy `c * (‖A z‖ ^ 2 + ‖dP_z‖ ^ 2) ≤ dP_z (A z)` at every point `z` both for `P = P j` and for
`P = P (j + 1)`. -/
theorem exists_gradientLike_chain_of_sigNeg_eq {Q₀ Q₁ : QuadraticForm ℝ E}
    (hQ₀ : (QuadraticMap.associated Q₀).Nondegenerate)
    (hQ₁ : (QuadraticMap.associated Q₁).Nondegenerate) (h : sigNeg Q₀ = sigNeg Q₁) :
    ∃ (m : ℕ) (P : ℕ → QuadraticForm ℝ E), P 0 = Q₀ ∧ P m = Q₁ ∧
      (∀ j ≤ m, (QuadraticMap.associated (P j)).Nondegenerate) ∧
      ∀ j < m, ∃ A : E →L[ℝ] E, ∃ c > 0, ∀ z,
        c * (‖A z‖ ^ 2 + ‖fderiv ℝ (P j) z‖ ^ 2) ≤ fderiv ℝ (P j) z (A z) ∧
        c * (‖A z‖ ^ 2 + ‖fderiv ℝ (P (j + 1)) z‖ ^ 2) ≤ fderiv ℝ (P (j + 1)) z (A z) := by
  obtain ⟨U₀, W₀, h₀, hU₀, hW₀, hd₀⟩ := QuadraticForm.exists_isCompl_posDef_negDef hQ₀
  obtain ⟨U₁, W₁, h₁, hU₁, hW₁, hd₁⟩ := QuadraticForm.exists_isCompl_posDef_negDef hQ₁
  obtain ⟨C, hC₀, hC₁⟩ := Submodule.exists_isCompl_isCompl_of_finrank_eq W₀ W₁ (by omega)
  obtain ⟨P₁, hP₁U₀, hP₁W₀, hP₁C⟩ :=
    QuadraticForm.exists_posDef_negDef_posDef h₀ hC₀.symm.disjoint
  obtain ⟨P₂, hP₂C, hP₂W₀, hP₂W₁⟩ :=
    QuadraticForm.exists_posDef_negDef_negDef hC₀.symm hC₁.disjoint
  obtain ⟨P₃, hP₃U₁, hP₃W₁, hP₃C⟩ :=
    QuadraticForm.exists_posDef_negDef_posDef h₁ hC₁.symm.disjoint
  refine ⟨4, ![Q₀, P₁, P₂, P₃, Q₁] ∘ (Fin.ofNat 5), rfl, rfl, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · interval_cases j
    · exact hQ₀
    · exact QuadraticForm.nondegenerate_associated_of_codisjoint h₀.codisjoint hP₁U₀ hP₁W₀
    · exact QuadraticForm.nondegenerate_associated_of_codisjoint hC₀.symm.codisjoint hP₂C hP₂W₀
    · exact QuadraticForm.nondegenerate_associated_of_codisjoint h₁.codisjoint hP₃U₁ hP₃W₁
    · exact hQ₁
  · interval_cases j
    · exact ⟨_, exists_pos_mul_le_fderiv_apply_projection_sub_projection_pair h₀ hU₀ hW₀
        hP₁U₀ hP₁W₀⟩
    · exact ⟨_, exists_pos_mul_le_fderiv_apply_projection_sub_projection_pair hC₀.symm hP₁C hP₁W₀
        hP₂C hP₂W₀⟩
    · exact ⟨_, exists_pos_mul_le_fderiv_apply_projection_sub_projection_pair hC₁.symm hP₂C hP₂W₁
        hP₃C hP₃W₁⟩
    · exact ⟨_, exists_pos_mul_le_fderiv_apply_projection_sub_projection_pair h₁ hP₃U₁ hP₃W₁
        hU₁ hW₁⟩

end SymplecticGeometry

end
