/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.LinearAlgebra.Projection
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-!
# A map at a hyperbolic fixed point, read on the factors of a projection

Tau Ceti's `C¹` λ-lemma,
`ContDiffAt.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn`
(`TauCeti.Dynamics.LambdaLemma.ContDiff`), is stated for a map `F` of a product `Eₛ × Eᵤ` that
fixes `0`, is `C¹` there with derivative `S × T`, keeps both axes near `0`, and has
`‖S‖₊ < 1 < ‖T⁻¹‖₊⁻¹`. This file derives these hypotheses for a map `Φ` of a finite-dimensional
normed space `V` with derivative `L` at `0`, given an idempotent `P` commuting with `L` whose
range and kernel `Φ` keeps near `0`, with `L` contracting the range of `P` and `L⁻¹` its kernel.
The product is that of the range and the kernel of `P`, with the norm of `V` on each, through the
splitting `Submodule.prodEquivOfIsCompl`.

Read on two complementary subspaces in the same way, a map of `V` whose derivative stays close to
an operator that keeps both subspaces approximates the product of its restrictions, as the box
estimates of `SymplecticGeometry.exists_boxEstimates_of_approximatesLinearOn_prodMap` ask for.

## Main results

* `ContDiffAt.exists_hasFDerivAt_prodMap_of_isIdempotentElem`: the map `Φ`, read on the range and
  the kernel of `P`, satisfies the hypotheses of the `C¹` λ-lemma.
* `ContinuousLinearMap.IsIdempotentElem.isCompl_of_coe_eq`: subspaces whose underlying sets are
  the range and the zeros of an idempotent are complements.
* `Convex.approximatesLinearOn_prodMap_of_nnnorm_fderiv_sub_le`: on a convex set of `Eₛ × Eᵤ`, a
  map of `V` whose derivative is within `δ` of an operator `L`, read through the splitting `j`,
  approximates the product of the restrictions of `L` with constant `‖j⁻¹‖₊ * ‖j‖₊ * δ`.

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Filter Function Set Topology
open scoped NNReal

/-- **The range and the kernel of an idempotent are complements**, for subspaces given by their
underlying sets: if `P` is idempotent, and `Eₛ` and `Eᵤ` have as underlying sets the range of `P`
and the zeros of `P`, then `Eₛ` and `Eᵤ` are complements. -/
theorem ContinuousLinearMap.IsIdempotentElem.isCompl_of_coe_eq {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] {P : M →L[R] M} (hP : IsIdempotentElem P)
    {Eₛ Eᵤ : Submodule R M} (hEₛ : (Eₛ : Set M) = range P) (hEᵤ : (Eᵤ : Set M) = {v | P v = 0}) :
    IsCompl Eₛ Eᵤ := by
  obtain rfl : Eₛ = P.range := SetLike.coe_injective (by
    rw [hEₛ, LinearMap.coe_range, ContinuousLinearMap.coe_coe])
  obtain rfl : Eᵤ = P.ker := SetLike.coe_injective (by rw [hEᵤ]; ext; simp)
  exact LinearMap.IsIdempotentElem.isCompl
    (ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.2 hP)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **A map close to an operator, read on two complementary subspaces.** Let `Eₛ` and `Eᵤ` be
complementary subspaces of a finite-dimensional real normed space `V`, with the norm of `V`, and
`j : Eₛ × Eᵤ ≃L[ℝ] V` the splitting `(x, y) ↦ x + y`. Let `L` be an operator of `V`, and `S` and
`T` operators of `Eₛ` and `Eᵤ` that agree with `L`. Let `s` be a convex set of `Eₛ × Eᵤ` and
`G : V → V` a map that is differentiable at `x + y`, with `‖fderiv ℝ G (x + y) - L‖₊ ≤ δ`, for
every `(x, y) ∈ s`. Then every `F : Eₛ × Eᵤ → Eₛ × Eᵤ` with `(F p).1 + (F p).2 = G (p.1 + p.2)`
on `s` approximates `S × T` on `s` with constant `‖j⁻¹‖₊ * ‖j‖₊ * δ`. -/
theorem Convex.approximatesLinearOn_prodMap_of_nnnorm_fderiv_sub_le {Eₛ Eᵤ : Submodule ℝ V}
    (hE : IsCompl Eₛ Eᵤ) {L : V →L[ℝ] V} {S : Eₛ →L[ℝ] Eₛ} {T : Eᵤ →L[ℝ] Eᵤ}
    (hS : ∀ x : Eₛ, (S x : V) = L x) (hT : ∀ y : Eᵤ, (T y : V) = L y) {s : Set (Eₛ × Eᵤ)}
    (hs : Convex ℝ s) {G : V → V} {δ : ℝ≥0}
    (hG : ∀ p ∈ s, DifferentiableAt ℝ G ((p.1 : V) + p.2) ∧
      ‖fderiv ℝ G ((p.1 : V) + p.2) - L‖₊ ≤ δ)
    {F : Eₛ × Eᵤ → Eₛ × Eᵤ} (hF : ∀ p ∈ s, ((F p).1 : V) + (F p).2 = G ((p.1 : V) + p.2)) :
    ApproximatesLinearOn F (S.prodMap T) s
      (‖((Submodule.prodEquivOfIsCompl Eₛ Eᵤ hE).toContinuousLinearEquiv.symm :
          V →L[ℝ] Eₛ × Eᵤ)‖₊ *
        ‖((Submodule.prodEquivOfIsCompl Eₛ Eᵤ hE).toContinuousLinearEquiv :
          Eₛ × Eᵤ →L[ℝ] V)‖₊ * δ) := by
  set j := (Submodule.prodEquivOfIsCompl Eₛ Eᵤ hE).toContinuousLinearEquiv
  have hj (p : Eₛ × Eᵤ) : j p = (p.1 : V) + p.2 := by
    rw [LinearEquiv.coe_toContinuousLinearEquiv', Submodule.coe_prodEquivOfIsCompl']
  -- On `s`, `F` is `j⁻¹ ∘ G ∘ j`, and `S × T` is `j⁻¹ ∘ L ∘ j`.
  have hFj : ∀ p ∈ s, F p = j.symm (G (j p)) := fun p hp ↦ by
    rw [j.eq_symm_apply, hj, hj, hF p hp]
  have hL : S.prodMap T = (j.symm : V →L[ℝ] Eₛ × Eᵤ).comp (L.comp (j : Eₛ × Eᵤ →L[ℝ] V)) :=
    ContinuousLinearMap.ext fun p ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, j.eq_symm_apply, hj, hj,
        ContinuousLinearMap.coe_prodMap', Prod.map_fst, Prod.map_snd, hS, hT, map_add]
  have hd : ∀ p ∈ s, HasFDerivAt (fun p ↦ j.symm (G (j p)))
      ((j.symm : V →L[ℝ] Eₛ × Eᵤ).comp ((fderiv ℝ G (j p)).comp (j : Eₛ × Eᵤ →L[ℝ] V))) p :=
    fun p hp ↦ j.symm.hasFDerivAt.comp p
      (((hj p).symm ▸ (hG p hp).1).hasFDerivAt.comp p j.hasFDerivAt)
  have hb : ∀ p ∈ s, ‖fderiv ℝ (fun p ↦ j.symm (G (j p))) p - S.prodMap T‖₊ ≤
      ‖(j.symm : V →L[ℝ] Eₛ × Eᵤ)‖₊ * ‖(j : Eₛ × Eᵤ →L[ℝ] V)‖₊ * δ := fun p hp ↦ by
    rw [(hd p hp).fderiv, hL, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
    calc _ ≤ ‖(j.symm : V →L[ℝ] Eₛ × Eᵤ)‖₊ *
          (‖fderiv ℝ G (j p) - L‖₊ * ‖(j : Eₛ × Eᵤ →L[ℝ] V)‖₊) :=
          (ContinuousLinearMap.opNNNorm_comp_le _ _).trans
            (mul_le_mul_right (ContinuousLinearMap.opNNNorm_comp_le _ _) _)
      _ ≤ ‖(j.symm : V →L[ℝ] Eₛ × Eᵤ)‖₊ * (δ * ‖(j : Eₛ × Eᵤ →L[ℝ] V)‖₊) := by
          rw [hj]
          gcongr
          exact (hG p hp).2
      _ = _ := by ring
  have happ := hs.approximatesLinearOn_of_nnnorm_fderiv_sub_le
    (fun p hp ↦ (hd p hp).differentiableAt) hb
  exact fun x hx y hy ↦ by
    rw [hFj x hx, hFj y hy]
    exact happ x hx y hy

/-- **A map at a hyperbolic fixed point, read on the factors of a projection.** Let `V` be a real
normed space of finite dimension, `Φ : V → V` a map that is `C¹` at `0` with derivative `L` there,
and `P` an idempotent commuting with `L`. Suppose that near `0`, `Φ` maps the range of `P` into
itself and the kernel of `P` into itself, that `L` contracts the range of `P` and `L⁻¹` the kernel
of `P` by a factor `k < 1`, and that the kernel of `P` is nonzero. Write `Eₛ` and `Eᵤ` for the
range and the kernel of `P`. Then the map `F : Eₛ × Eᵤ → Eₛ × Eᵤ` with
`(F (x, y)).1 + (F (x, y)).2 = Φ (x + y)` is `C¹` at `0`, has derivative `S × T` there, where `S`
and `T` are the restrictions of `L` to `Eₛ` and `Eᵤ`, keeps both axes near `0`, and has
`‖S‖₊ < 1` and `1 < ‖T⁻¹‖₊⁻¹`: these are the hypotheses of the `C¹` λ-lemma
`ContDiffAt.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn`. -/
theorem ContDiffAt.exists_hasFDerivAt_prodMap_of_isIdempotentElem {Φ : V → V}
    (hΦ : ContDiffAt ℝ 1 Φ 0) {L : V ≃L[ℝ] V} (hΦ' : HasFDerivAt Φ (L : V →L[ℝ] V) 0)
    {P : V →L[ℝ] V} (hP : IsIdempotentElem P) (hLP : Commute (L : V →L[ℝ] V) P)
    (hΦs : ∀ᶠ z in 𝓝 0, z ∈ range P → Φ z ∈ range P)
    (hΦu : ∀ᶠ z in 𝓝 0, P z = 0 → P (Φ z) = 0) {k : ℝ} (hk : k < 1)
    (hLs : ∀ v, ‖L (P v)‖ ≤ k * ‖P v‖) (hLu : ∀ v, ‖L.symm (v - P v)‖ ≤ k * ‖v - P v‖)
    {Eₛ Eᵤ : Submodule ℝ V} (hEₛ : (Eₛ : Set V) = range P) (hEᵤ : (Eᵤ : Set V) = {v | P v = 0})
    (hEᵤ0 : Eᵤ ≠ ⊥) :
    ∃ F : Eₛ × Eᵤ → Eₛ × Eᵤ,
      (∀ x : Eₛ, ∀ y : Eᵤ, ((F (x, y)).1 : V) + (F (x, y)).2 = Φ (x + y)) ∧
      ContDiffAt ℝ 1 F 0 ∧
      ∃ (S : Eₛ →L[ℝ] Eₛ) (T : Eᵤ ≃L[ℝ] Eᵤ),
        (∀ x : Eₛ, (S x : V) = L x) ∧ (∀ y : Eᵤ, (T y : V) = L y) ∧
        HasFDerivAt F (S.prodMap (T : Eᵤ →L[ℝ] Eᵤ)) 0 ∧
        (∀ᶠ y in 𝓝 (0 : Eᵤ), (F (0, y)).1 = 0) ∧ (∀ᶠ x in 𝓝 (0 : Eₛ), (F (x, 0)).2 = 0) ∧
        ‖S‖₊ < 1 ∧ 1 < ‖(T.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ := by
  -- Pass from `Eₛ` and `Eᵤ` to the range and the kernel of `P`.
  obtain rfl : Eₛ = P.range := SetLike.coe_injective (by
    rw [hEₛ, LinearMap.coe_range, ContinuousLinearMap.coe_coe])
  obtain rfl : Eᵤ = P.ker := SetLike.coe_injective (by rw [hEᵤ]; ext; simp)
  have hP' : IsIdempotentElem (P : V →ₗ[ℝ] V) :=
    ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.2 hP
  have hPₛ (x : P.range) : P x = x := (LinearMap.IsIdempotentElem.mem_range_iff hP').1 x.property
  have hPᵤ (y : P.ker) : P y = 0 := y.property
  have hPP (v : V) : P (P v) = P v := congr($(hP.eq) v)
  -- The splitting of `V` into the range and the kernel of `P`.
  let j :=
    (Submodule.prodEquivOfIsCompl _ _
      (LinearMap.IsIdempotentElem.isCompl hP')).toContinuousLinearEquiv
  have hj (p : P.range × P.ker) : j p = (p.1 : V) + p.2 := rfl
  have hjs (w : V) : j.symm w = (⟨P w, ⟨w, rfl⟩⟩, ⟨w - P w, by simp [hPP]⟩) :=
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
      · simp [hjs₁, hj, hS, hLP', hPₛ, hPᵤ]
      · simp [hjs₂, hj, hT, hLP', hPₛ, hPᵤ]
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
    obtain ⟨w, hw⟩ := hx ⟨x, by rw [hj, Submodule.coe_zero, add_zero, hPₛ]⟩
    rw [hjs₂, Submodule.coe_zero, ← hw, hPP, sub_self]
  · exact hlt S fun x ↦ by simpa [hS, hPₛ] using hLs x
  · have : Nontrivial P.ker := Submodule.nontrivial_iff_ne_bot.2 hEᵤ0
    rw [one_lt_inv₀ T.nnNorm_symm_pos]
    exact hlt (T.symm : P.ker →L[ℝ] P.ker) fun y ↦ by simpa [hT', hPᵤ] using hLu y

end
