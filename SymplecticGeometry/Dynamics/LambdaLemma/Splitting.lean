/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.Complement
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange

/-!
# A map at a hyperbolic fixed point, read on the factors of a projection

Tau Ceti's `C¹` λ-lemma,
`ContDiffAt.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn`
(`TauCeti.Dynamics.LambdaLemma.ContDiff`), is stated for a map `F` of a product `Eₛ × Eᵤ` that
fixes `0`, is `C¹` there with derivative `S × T`, keeps both axes near `0`, and has
`‖S‖₊ < 1 < ‖T⁻¹‖₊⁻¹`; it also asks that `Eᵤ` be a proper space. This file derives the other
hypotheses for a map `Φ` of a real normed space `V` with derivative `L` at `0`, given an
idempotent `P` commuting with `L` whose range and kernel `Φ` keeps near `0`, with `L` contracting
the range of `P` and `L⁻¹` its kernel.
The product is that of the range and the kernel of `P`, with the norm of `V` on each, through the
splitting `Submodule.prodEquivOfIsTopCompl`. Both results are stated on the submodules `P.range`
and `P.ker` themselves, so a caller whose subspaces are given otherwise identifies them with
these first. The remaining hypothesis, that `P.ker` is a proper space, holds when `V` is
finite-dimensional.

The exponentials of an operator commuting with `P` restrict to the range and the kernel of `P`,
by the same invariance that gives the restrictions of `L` here.

## Main results

* `ContDiffAt.exists_hasFDerivAt_prodMap_of_isIdempotentElem`: the map `Φ`, read on the range and
  the kernel of `P`, satisfies the hypotheses of the `C¹` λ-lemma other than
  `ProperSpace P.ker`, which holds when `V` is finite-dimensional.
* `ContinuousLinearMap.exists_continuousLinearEquiv_coe_apply_eq_exp_smul`: for `A` commuting
  with `P`, `exp (t • A)` restricts to automorphisms of the range and the kernel of `P`.

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Filter Function Set Topology
open scoped NNReal

/-- **The restrictions of `exp (t • A)` to the range and the kernel of a commuting idempotent.**
Let `A` and `P` be commuting operators of a Banach space `V`, with `P` idempotent. Then for every
`t`, `exp (t • A)` restricts to continuous linear automorphisms `Sₜ` of the range of `P` and `Tₜ`
of the kernel of `P`, whose inverses are the restrictions of `exp (-(t • A))`. -/
theorem ContinuousLinearMap.exists_continuousLinearEquiv_coe_apply_eq_exp_smul {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {A P : V →L[ℝ] V}
    (hP : IsIdempotentElem P) (hAP : Commute A P) (t : ℝ) :
    ∃ (Sₜ : P.range ≃L[ℝ] P.range) (Tₜ : P.ker ≃L[ℝ] P.ker),
      (∀ x : P.range, (Sₜ x : V) = NormedSpace.exp (t • A) x) ∧
      (∀ x : P.range, (Sₜ.symm x : V) = NormedSpace.exp (-(t • A)) x) ∧
      (∀ y : P.ker, (Tₜ y : V) = NormedSpace.exp (t • A) y) ∧
      (∀ y : P.ker, (Tₜ.symm y : V) = NormedSpace.exp (-(t • A)) y) := by
  let : NormedAlgebra ℚ (V →L[ℝ] V) := NormedAlgebra.restrictScalars ℚ ℝ _
  -- `exp (t • A)` keeps the range and the kernel of `P`, since it commutes with `P`.
  obtain ⟨hr, hk⟩ := (ContinuousLinearMap.IsIdempotentElem.commute_iff_of_isUnit
    (NormedSpace.isUnit_exp (t • A)) hP).1 ((hAP.smul_left t).exp_left).symm
  let e := (t • A).expEquiv
  have he : ((e : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) = (NormedSpace.exp (t • A) : V →L[ℝ] V) :=
    LinearMap.ext (ContinuousLinearMap.expEquiv_apply _)
  refine ⟨e.ofSubmodules _ _ (by rw [he]; exact hr), e.ofSubmodules _ _ (by rw [he]; exact hk),
    fun x ↦ ?_, fun x ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [ContinuousLinearEquiv.ofSubmodules_apply, ContinuousLinearMap.expEquiv_apply]
  · rw [ContinuousLinearEquiv.ofSubmodules_symm_apply, ContinuousLinearMap.expEquiv_symm_apply]
  · rw [ContinuousLinearEquiv.ofSubmodules_apply, ContinuousLinearMap.expEquiv_apply]
  · rw [ContinuousLinearEquiv.ofSubmodules_symm_apply, ContinuousLinearMap.expEquiv_symm_apply]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A map at a hyperbolic fixed point, read on the factors of a projection.** Let `V` be a real
normed space, `Φ : V → V` a map that is `C¹` at `0` with derivative `L` there, and `P` a
continuous idempotent commuting with `L`. Suppose that near `0`, `Φ` maps the range of `P` into
itself and the kernel of `P` into itself, that `L` contracts the range of `P` and `L⁻¹` the kernel
of `P` by a factor `k < 1`, and that the kernel of `P` is nonzero. Write `Eₛ` and `Eᵤ` for the
range and the kernel of `P`. Then the map `F : Eₛ × Eᵤ → Eₛ × Eᵤ` with
`(F (x, y)).1 + (F (x, y)).2 = Φ (x + y)` is `C¹` at `0`, has derivative `S × T` there, where `S`
and `T` are the restrictions of `L` to `Eₛ` and `Eᵤ`, keeps both axes near `0`, and has
`‖S‖₊ < 1` and `1 < ‖T⁻¹‖₊⁻¹`: these are the hypotheses of the `C¹` λ-lemma
`ContDiffAt.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn`, except that it
also needs `Eᵤ` to be a proper space, which holds when `V` is finite-dimensional. -/
theorem ContDiffAt.exists_hasFDerivAt_prodMap_of_isIdempotentElem {Φ : V → V}
    (hΦ : ContDiffAt ℝ 1 Φ 0) {L : V ≃L[ℝ] V} (hΦ' : HasFDerivAt Φ (L : V →L[ℝ] V) 0)
    {P : V →L[ℝ] V} (hP : IsIdempotentElem P) (hLP : Commute (L : V →L[ℝ] V) P)
    (hΦs : ∀ᶠ z in 𝓝 0, z ∈ range P → Φ z ∈ range P)
    (hΦu : ∀ᶠ z in 𝓝 0, P z = 0 → P (Φ z) = 0) {k : ℝ} (hk : k < 1)
    (hLs : ∀ v, ‖L (P v)‖ ≤ k * ‖P v‖) (hLu : ∀ v, ‖L.symm (v - P v)‖ ≤ k * ‖v - P v‖)
    (hP0 : P.ker ≠ ⊥) :
    ∃ F : P.range × P.ker → P.range × P.ker,
      (∀ x : P.range, ∀ y : P.ker, ((F (x, y)).1 : V) + (F (x, y)).2 = Φ (x + y)) ∧
      ContDiffAt ℝ 1 F 0 ∧
      ∃ (S : P.range →L[ℝ] P.range) (T : P.ker ≃L[ℝ] P.ker),
        (∀ x : P.range, (S x : V) = L x) ∧ (∀ y : P.ker, (T y : V) = L y) ∧
        HasFDerivAt F (S.prodMap (T : P.ker →L[ℝ] P.ker)) 0 ∧
        (∀ᶠ y in 𝓝 (0 : P.ker), (F (0, y)).1 = 0) ∧
        (∀ᶠ x in 𝓝 (0 : P.range), (F (x, 0)).2 = 0) ∧
        ‖S‖₊ < 1 ∧ 1 < ‖(T.symm : P.ker →L[ℝ] P.ker)‖₊⁻¹ := by
  have hPᵤ (y : P.ker) : P y = 0 := y.property
  -- The splitting of `V` into the range and the kernel of `P`.
  let j := Submodule.prodEquivOfIsTopCompl _ _ (ContinuousLinearMap.IsIdempotentElem.isTopCompl hP)
  have hj (p : P.range × P.ker) : j p = (p.1 : V) + p.2 :=
    Submodule.prodEquivOfIsTopCompl_apply _ p
  have hjs (w : V) : j.symm w =
      (⟨P w, ⟨w, rfl⟩⟩, ⟨w - P w, ContinuousLinearMap.IsIdempotentElem.sub_apply_mem_ker hP w⟩) :=
    j.symm_apply_eq.2 (by rw [hj, add_sub_cancel])
  have hjs₁ (w : V) : ((j.symm w).1 : V) = P w := by rw [hjs]
  have hjs₂ (w : V) : ((j.symm w).2 : V) = w - P w := by rw [hjs]
  -- The restrictions of `L` to the two factors.
  obtain ⟨hLr, hLk⟩ := (ContinuousLinearMap.IsIdempotentElem.commute_iff_of_isUnit
    ((ContinuousLinearEquiv.unitsEquiv ℝ V).symm L).isUnit hP).1 hLP.symm
  let S : P.range →L[ℝ] P.range :=
    (L : V →L[ℝ] V).restrict fun x hx ↦ hLr ▸ Submodule.mem_map_of_mem hx
  let T : P.ker ≃L[ℝ] P.ker := ContinuousLinearEquiv.ofSubmodules L _ _ hLk
  have hS (x : P.range) : (S x : V) = L x := ContinuousLinearMap.coe_restrict_apply _ x
  have hT (y : P.ker) : (T y : V) = L y := ContinuousLinearEquiv.ofSubmodules_apply _ _ y
  have hT' (y : P.ker) : (T.symm y : V) = L.symm y :=
    ContinuousLinearEquiv.ofSubmodules_symm_apply _ _ y
  -- An operator of a subspace that `k`-contracts each vector has norm less than `1`.
  have hlt {W : Submodule ℝ V} (A : W →L[ℝ] W) (hA : ∀ w, ‖(A w : V)‖ ≤ k * ‖(w : V)‖) :
      ‖A‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]
    refine (A.opNorm_le_bound (le_max_right k 0) fun w ↦ (hA w).trans ?_).trans_lt
      (max_lt hk one_pos)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  refine ⟨fun p ↦ j.symm (Φ (j p)), fun x y ↦ ?_, ?_, S, T, hS, hT, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hj, j.apply_symm_apply, hj]
  · rw [← map_zero j] at hΦ
    exact j.symm.contDiff.contDiffAt.comp _ (hΦ.comp _ j.contDiff.contDiffAt)
  · have hLP' (v : V) : P (L v) = L (P v) := congr($(hLP.eq) v).symm
    have hD : (j.symm : V →L[ℝ] P.range × P.ker).comp
        ((L : V →L[ℝ] V).comp (j : P.range × P.ker →L[ℝ] V)) =
          S.prodMap (T : P.ker →L[ℝ] P.ker) := by
      refine ContinuousLinearMap.ext fun p ↦ Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · simp [hjs₁, hj, hS, hLP', hPᵤ, ContinuousLinearMap.IsIdempotentElem.apply_coe_range hP]
      · simp [hjs₂, hj, hT, hLP', hPᵤ, ContinuousLinearMap.IsIdempotentElem.apply_coe_range hP]
    rw [← hD]
    rw [← map_zero j] at hΦ'
    exact (j.symm : V →L[ℝ] P.range × P.ker).hasFDerivAt.comp _ (hΦ'.comp _ j.hasFDerivAt)
  · have : Tendsto (fun y : P.ker ↦ j (0, y)) (𝓝 0) (𝓝 0) := by
      have := (j.continuous.comp (continuous_const.prodMk continuous_id :
        Continuous fun y : P.ker ↦ ((0 : P.range), y))).tendsto 0
      rwa [comp_apply, Prod.mk_zero_zero, map_zero] at this
    filter_upwards [this.eventually hΦu] with y hy
    ext
    rw [hjs₁, Submodule.coe_zero]
    exact hy (by rw [hj, Submodule.coe_zero, zero_add, hPᵤ])
  · have : Tendsto (fun x : P.range ↦ j (x, 0)) (𝓝 0) (𝓝 0) := by
      have := (j.continuous.comp (continuous_id.prodMk continuous_const :
        Continuous fun x : P.range ↦ (x, (0 : P.ker)))).tendsto 0
      rwa [comp_apply, id, Prod.mk_zero_zero, map_zero] at this
    filter_upwards [this.eventually hΦs] with x hx
    ext
    obtain ⟨w, hw⟩ := hx ⟨x, by
      rw [hj, Submodule.coe_zero, add_zero,
        ContinuousLinearMap.IsIdempotentElem.apply_coe_range hP]⟩
    rw [hjs₂, Submodule.coe_zero, ← hw, ContinuousLinearMap.IsIdempotentElem.apply_apply hP,
      sub_self]
  · exact hlt S fun x ↦ by
      simpa [hS, ContinuousLinearMap.IsIdempotentElem.apply_coe_range hP] using hLs x
  · have : Nontrivial P.ker := Submodule.nontrivial_iff_ne_bot.2 hP0
    rw [one_lt_inv₀ T.nnNorm_symm_pos]
    exact hlt (T.symm : P.ker →L[ℝ] P.ker) fun y ↦ by simpa [hT', hPᵤ] using hLu y

end
