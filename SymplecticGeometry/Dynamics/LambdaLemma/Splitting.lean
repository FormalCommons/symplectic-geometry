/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent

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

## Main results

* `ContDiffAt.exists_hasFDerivAt_prodMap_of_isIdempotentElem`: the map `Φ`, read on the range and
  the kernel of `P`, satisfies the hypotheses of the `C¹` λ-lemma.

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Filter Function Set Topology
open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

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
  have hmₛ (v : V) : v ∈ Eₛ ↔ v ∈ range P := Iff.of_eq (congrArg (v ∈ ·) hEₛ)
  have hmᵤ (v : V) : v ∈ Eᵤ ↔ P v = 0 := Iff.of_eq (congrArg (v ∈ ·) hEᵤ)
  have hPP (v : V) : P (P v) = P v := congr($(hP.eq) v)
  have hPₛ (x : Eₛ) : P x = x := by
    obtain ⟨w, hw⟩ := (hmₛ x).1 x.property
    rw [← hw, hPP]
  have hPᵤ (y : Eᵤ) : P y = 0 := (hmᵤ y).1 y.property
  have hLP' (v : V) : P (L v) = L (P v) := congr($(hLP.eq) v).symm
  have hLP'' (v : V) : P (L.symm v) = L.symm (P v) := by
    apply L.injective
    rw [← hLP', L.apply_symm_apply, L.apply_symm_apply]
  -- The splitting of `V` into the range and the kernel of `P`.
  have hc : IsCompl Eₛ Eᵤ := by
    have h := LinearMap.IsIdempotentElem.isCompl
      (ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.2 hP)
    convert h using 1 <;> refine SetLike.coe_injective ?_
    · rw [hEₛ, LinearMap.coe_range, ContinuousLinearMap.coe_coe]
    · rw [hEᵤ]
      ext
      simp
  let j := (Submodule.prodEquivOfIsCompl Eₛ Eᵤ hc).toContinuousLinearEquiv
  have hj (p : Eₛ × Eᵤ) : j p = (p.1 : V) + p.2 := rfl
  have hjs (w : V) : j.symm w = (⟨P w, (hmₛ _).2 ⟨w, rfl⟩⟩, ⟨w - P w, (hmᵤ _).2 (by simp [hPP])⟩) :=
    j.symm_apply_eq.2 (by rw [hj, add_sub_cancel])
  have hjs₁ (w : V) : ((j.symm w).1 : V) = P w := by rw [hjs]
  have hjs₂ (w : V) : ((j.symm w).2 : V) = w - P w := by rw [hjs]
  -- The restrictions of `L` to the two factors.
  have hLₛ : ∀ x ∈ Eₛ, L x ∈ Eₛ := fun x hx ↦ (hmₛ _).2 ⟨L x, by rw [hLP', hPₛ ⟨x, hx⟩]⟩
  have hLᵤ : ∀ y ∈ Eᵤ, L y ∈ Eᵤ := fun y hy ↦ (hmᵤ _).2 (by rw [hLP', (hmᵤ y).1 hy, map_zero])
  have hLᵤ' : ∀ y ∈ Eᵤ, L.symm y ∈ Eᵤ := fun y hy ↦
    (hmᵤ _).2 (by rw [hLP'', (hmᵤ y).1 hy, map_zero])
  let S : Eₛ →L[ℝ] Eₛ := ((L : V →ₗ[ℝ] V).restrict hLₛ).toContinuousLinearMap
  let T : Eᵤ ≃L[ℝ] Eᵤ := (LinearEquiv.ofLinearMap ((L : V →ₗ[ℝ] V).restrict hLᵤ)
    ((L.symm : V →ₗ[ℝ] V).restrict hLᵤ') (LinearMap.ext fun y ↦ by ext; simp)
    (LinearMap.ext fun y ↦ by ext; simp)).toContinuousLinearEquiv
  have hS (x : Eₛ) : (S x : V) = L x := rfl
  have hT (y : Eᵤ) : (T y : V) = L y := rfl
  refine ⟨fun p ↦ j.symm (Φ (j p)), fun x y ↦ ?_, ?_, S, T, hS, hT, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hj, j.apply_symm_apply, hj]
  · rw [← map_zero j] at hΦ
    exact j.symm.contDiff.contDiffAt.comp _ (hΦ.comp _ j.contDiff.contDiffAt)
  · have hD : (j.symm : V →L[ℝ] Eₛ × Eᵤ).comp ((L : V →L[ℝ] V).comp (j : Eₛ × Eᵤ →L[ℝ] V)) =
        S.prodMap (T : Eᵤ →L[ℝ] Eᵤ) := by
      refine ContinuousLinearMap.ext fun p ↦ Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · simp [hjs₁, hj, hS, hLP', hPₛ, hPᵤ]
      · simp [hjs₂, hj, hT, hLP', hPₛ, hPᵤ]
    rw [← hD]
    rw [← map_zero j] at hΦ'
    exact (j.symm : V →L[ℝ] Eₛ × Eᵤ).hasFDerivAt.comp _ (hΦ'.comp _ j.hasFDerivAt)
  · have : Tendsto (fun y : Eᵤ ↦ j (0, y)) (𝓝 0) (𝓝 0) := by
      have := (j.continuous.comp (continuous_const.prodMk continuous_id :
        Continuous fun y : Eᵤ ↦ ((0 : Eₛ), y))).tendsto 0
      rwa [comp_apply, Prod.mk_zero_zero, map_zero] at this
    filter_upwards [this.eventually hΦu] with y hy
    ext
    rw [hjs₁, Submodule.coe_zero]
    exact hy (by rw [hj, Submodule.coe_zero, zero_add, hPᵤ])
  · have : Tendsto (fun x : Eₛ ↦ j (x, 0)) (𝓝 0) (𝓝 0) := by
      have := (j.continuous.comp (continuous_id.prodMk continuous_const :
        Continuous fun x : Eₛ ↦ (x, (0 : Eᵤ)))).tendsto 0
      rwa [comp_apply, id, Prod.mk_zero_zero, map_zero] at this
    filter_upwards [this.eventually hΦs] with x hx
    ext
    obtain ⟨w, hw⟩ := hx ⟨x, by rw [hj, Submodule.coe_zero, add_zero, hPₛ]⟩
    rw [hjs₂, Submodule.coe_zero, ← hw, hPP, sub_self]
  · have h : ‖S‖ ≤ max k 0 := S.opNorm_le_bound (le_max_right _ _) fun x ↦ by
      -- The norm of `S x` is that of `L x` in `V`.
      have := hLs x
      rw [hPₛ] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    rw [← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]
    exact h.trans_lt (max_lt hk one_pos)
  · obtain ⟨y₀, hy₀, hy₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hEᵤ0
    have h : ‖(T.symm : Eᵤ →L[ℝ] Eᵤ)‖ ≤ max k 0 :=
      ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun y ↦ by
        -- The norm of `T⁻¹ y` is that of `L⁻¹ y` in `V`.
        have := hLu y
        rw [hPᵤ, sub_zero] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hpos : 0 < ‖(T.symm : Eᵤ →L[ℝ] Eᵤ)‖ := by
      have h₁ : 0 < ‖T.symm ⟨y₀, hy₀⟩‖ := by
        refine norm_pos_iff.2 fun h0 ↦ hy₀0 ?_
        simpa using congrArg Subtype.val (T.symm.injective (h0.trans (map_zero _).symm))
      have h₂ := (T.symm : Eᵤ →L[ℝ] Eᵤ).le_opNorm ⟨y₀, hy₀⟩
      rw [ContinuousLinearEquiv.coe_coe] at h₂
      by_contra! h₃
      nlinarith [norm_nonneg (⟨y₀, hy₀⟩ : Eᵤ)]
    rw [one_lt_inv₀ (by rwa [← NNReal.coe_pos, coe_nnNorm]), ← NNReal.coe_lt_coe, coe_nnNorm,
      NNReal.coe_one]
    exact h.trans_lt (max_lt hk one_pos)

end
