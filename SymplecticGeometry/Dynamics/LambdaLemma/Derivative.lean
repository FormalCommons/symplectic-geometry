/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.LambdaLemma.GraphTransform
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The box estimates for derivatives

Let `F` be a map of `Eₛ × Eᵤ` with the box estimates `SymplecticGeometry.BoxEstimates F r k ε B`
of the λ-lemma. This file shows that at a point of the open box where `F` is differentiable, its
derivative `D` satisfies the same Lipschitz estimates as linear bounds. So, under the conditions
`m + ε (1 + S) ≤ ‖B⁻¹‖⁻¹` and `k S + ε ≤ m S` of `SymplecticGeometry.FlowBoxEstimates`, `D` keeps
the cone of vectors `v` with `‖v.1‖ ≤ S ‖v.2‖`. When `Eᵤ` is finite-dimensional, `D` therefore
maps the graph `{(τ u, u)}` of a linear map `τ : Eᵤ →L[ℝ] Eₛ` with `‖τ‖₊ ≤ S` onto the graph of
another such linear map. This is the step of the λ-lemma that follows the tangent spaces of a disc.

## Main results

* `SymplecticGeometry.BoxEstimates.norm_fst_apply_le_and_norm_snd_apply_sub_le_of_hasFDerivAt`:
  the derivative at a point of the open box satisfies `‖(D v).1‖ ≤ k ‖v.1‖ + ε ‖v.2‖` and
  `‖(D v).2 - B v.2‖ ≤ ε (‖v.1‖ + ‖v.2‖)`.
* `SymplecticGeometry.BoxEstimates.mul_norm_snd_le_and_norm_fst_le_of_hasFDerivAt`: under the
  conditions `m + ε (1 + S) ≤ ‖B⁻¹‖⁻¹` and `k S + ε ≤ m S`, the derivative keeps the cone
  `‖v.1‖ ≤ S ‖v.2‖` and multiplies the norm of the unstable part of its vectors by at least `m`.
* `SymplecticGeometry.exists_nnnorm_le_and_map_range_prod_eq`: a linear map of `Eₛ × Eᵤ`, with `Eᵤ`
  finite-dimensional, that keeps that cone and is injective on the unstable parts of its vectors
  maps the graph of a linear map of norm at most `S` onto the graph of another.
* `SymplecticGeometry.BoxEstimates.exists_nnnorm_le_and_map_range_prod_eq_of_hasFDerivAt`: the
  derivative of `F` at a point of the open box does so, when moreover `0 < m`.

## Implementation notes

The estimates on the derivative follow from those of `F` along the line `t ↦ p + t v`, by Mathlib's
`HasFDerivAt.hasLineDerivAt` and `HasDerivAt.le_of_lipschitzOn`. The cone step for vectors
`SymplecticGeometry.mul_norm_snd_le_and_norm_fst_le` then gives the cone estimate. Tau Ceti's
cone step `TauCeti.hadamardPerron_cone_step` (`TauCeti/Dynamics/HadamardPerron/Cone.lean`) bounds
the error of both components by the same multiple of `‖v.1‖ + ‖v.2‖` and asks for another
smallness condition, so it does not give the conditions of `SymplecticGeometry.FlowBoxEstimates`.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace SymplecticGeometry

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedSpace ℝ Eₛ] [NormedAddCommGroup Eᵤ]
  [NormedSpace ℝ Eᵤ] {F : Eₛ × Eᵤ → Eₛ × Eᵤ} {B : Eᵤ ≃L[ℝ] Eᵤ} {r : ℝ} {k ε : ℝ≥0}
  {D : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ} {p : Eₛ × Eᵤ}

/-- At a point `p` of the open box where `F` has derivative `D`, the box estimates of `F` give
`‖(D v).1‖ ≤ k ‖v.1‖ + ε ‖v.2‖` and `‖(D v).2 - B v.2‖ ≤ ε (‖v.1‖ + ‖v.2‖)` for every vector
`v`. -/
theorem BoxEstimates.norm_fst_apply_le_and_norm_snd_apply_sub_le_of_hasFDerivAt
    (hF : BoxEstimates F r k ε B) (hp : p ∈ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r)
    (hD : HasFDerivAt F D p) (v : Eₛ × Eᵤ) :
    ‖(D v).1‖ ≤ k * ‖v.1‖ + ε * ‖v.2‖ ∧ ‖(D v).2 - B v.2‖ ≤ ε * (‖v.1‖ + ‖v.2‖) := by
  -- The times at which the line `t ↦ p + t v` lies in the box form a neighbourhood of `0`.
  have hs : {t : ℝ | p + t • v ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r} ∈ 𝓝 0 :=
    (Continuous.tendsto' (by fun_prop) 0 p (by simp)).eventually
      (prod_mem_nhds (closedBall_mem_nhds_of_mem hp.1) (closedBall_mem_nhds_of_mem hp.2))
  -- `HasLineDerivAt` is by definition the derivative of `t ↦ F (p + t v)` at `0`.
  have hl : HasDerivAt (fun t : ℝ ↦ F (p + t • v)) (D v) 0 := hD.hasLineDerivAt v
  constructor
  · have hd : HasDerivAt (fun t : ℝ ↦ (F (p + t • v)).1) (D v).1 0 :=
      (ContinuousLinearMap.fst ℝ Eₛ Eᵤ).hasFDerivAt.comp_hasDerivAt _ hl
    have hlip : LipschitzOnWith (k * ‖v.1‖₊ + ε * ‖v.2‖₊) (fun t : ℝ ↦ (F (p + t • v)).1)
        {t : ℝ | p + t • v ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r} := by
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
      have h := hF.norm_fst_sub_le _ ha _ hb
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs] at h
      simp only [dist_eq_norm, NNReal.coe_add, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]
      linarith
    simpa using hd.le_of_lipschitzOn hs hlip
  · have hd : HasDerivAt (fun t : ℝ ↦ (F (p + t • v)).2 - t • B v.2) ((D v).2 - B v.2) 0 := by
      refine HasDerivAt.sub ?_ (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (B v.2))
      exact (ContinuousLinearMap.snd ℝ Eₛ Eᵤ).hasFDerivAt.comp_hasDerivAt _ hl
    have hlip : LipschitzOnWith (ε * (‖v.1‖₊ + ‖v.2‖₊))
        (fun t : ℝ ↦ (F (p + t • v)).2 - t • B v.2)
        {t : ℝ | p + t • v ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r} := by
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
      have h := hF.norm_snd_sub_sub_le _ ha _ hb
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, map_smul] at h
      have he : (F (p + a • v)).2 - a • B v.2 - ((F (p + b • v)).2 - b • B v.2) =
          (F (p + a • v)).2 - (F (p + b • v)).2 - (a - b) • B v.2 := by
        rw [sub_smul]; abel
      rw [dist_eq_norm, he]
      simp only [NNReal.coe_mul, NNReal.coe_add, coe_nnNorm, Real.dist_eq]
      linarith
    simpa using hd.le_of_lipschitzOn hs hlip

/-- **The cone step for derivatives.** Let `F` satisfy the box estimates with
`m + ε (1 + S) ≤ ‖B⁻¹‖⁻¹` and `k S + ε ≤ m S`, and let `D` be its derivative at a point of the
open box. Then `D` maps every vector `v` of the unstable cone `‖v.1‖ ≤ S ‖v.2‖` to a vector of that
cone, and `m ‖v.2‖ ≤ ‖(D v).2‖`. -/
theorem BoxEstimates.mul_norm_snd_le_and_norm_fst_le_of_hasFDerivAt (hF : BoxEstimates F r k ε B)
    (hp : p ∈ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r) (hD : HasFDerivAt F D p) {m S : ℝ≥0}
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {v : Eₛ × Eᵤ} (hv : ‖v.1‖ ≤ S * ‖v.2‖) :
    m * ‖v.2‖ ≤ ‖(D v).2‖ ∧ ‖(D v).1‖ ≤ S * ‖(D v).2‖ :=
  have h := hF.norm_fst_apply_le_and_norm_snd_apply_sub_le_of_hasFDerivAt hp hD v
  mul_norm_snd_le_and_norm_fst_le hmS hS h.1 h.2 hv

/-- Let `Eᵤ` be finite-dimensional, and let `D` be a linear map of `Eₛ × Eᵤ` that maps the cone
`‖v.1‖ ≤ S ‖v.2‖` into itself and sends no vector of that cone with `v.2 ≠ 0` to one with
`(D v).2 = 0`. Then `D` maps the graph `{(τ u, u)}` of a linear map `τ : Eᵤ →L[ℝ] Eₛ` with
`‖τ‖₊ ≤ S` onto the graph of a linear map `τ'` with `‖τ'‖₊ ≤ S`. -/
theorem exists_nnnorm_le_and_map_range_prod_eq [FiniteDimensional ℝ Eᵤ] {S : ℝ≥0}
    (D : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ)
    (hD₁ : ∀ v : Eₛ × Eᵤ, ‖v.1‖ ≤ S * ‖v.2‖ → ‖(D v).1‖ ≤ S * ‖(D v).2‖)
    (hD₂ : ∀ v : Eₛ × Eᵤ, ‖v.1‖ ≤ S * ‖v.2‖ → (D v).2 = 0 → v.2 = 0)
    {τ : Eᵤ →L[ℝ] Eₛ} (hτ : ‖τ‖₊ ≤ S) :
    ∃ τ' : Eᵤ →L[ℝ] Eₛ, ‖τ'‖₊ ≤ S ∧
      Submodule.map (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)
        (LinearMap.range (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) =
          LinearMap.range (τ'.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) := by
  set L := D ∘L τ.prod (.id ℝ Eᵤ)
  have hcone (u : Eᵤ) : ‖(τ.prod (.id ℝ Eᵤ) u).1‖ ≤ S * ‖(τ.prod (.id ℝ Eᵤ) u).2‖ := by
    simpa using τ.le_of_opNorm_le (by exact_mod_cast hτ) u
  -- The unstable part `A` of `L` is injective, hence a linear equivalence `e` of `Eᵤ`.
  set A := ContinuousLinearMap.snd ℝ Eₛ Eᵤ ∘L L
  have hA : Function.Injective A := (injective_iff_map_eq_zero A).2 fun u hu ↦ by
    simpa [A, L] using hD₂ _ (hcone u) (by simpa [A, L] using hu)
  set e : Eᵤ ≃L[ℝ] Eᵤ := (LinearEquiv.ofInjectiveEndo (A : Eᵤ →ₗ[ℝ] Eᵤ) hA).toContinuousLinearEquiv
  have he (u : Eᵤ) : e u = (L u).2 := by simp [e, A]
  set τ' := (ContinuousLinearMap.fst ℝ Eₛ Eᵤ ∘L L) ∘L (e.symm : Eᵤ →L[ℝ] Eᵤ)
  refine ⟨τ', ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, coe_nnNorm]
    refine τ'.opNorm_le_bound S.coe_nonneg fun w ↦ ?_
    calc ‖τ' w‖ = ‖(L (e.symm w)).1‖ := by simp [τ']
      _ ≤ S * ‖(L (e.symm w)).2‖ := hD₁ _ (hcone (e.symm w))
      _ = S * ‖w‖ := by rw [← he, e.apply_symm_apply]
  · have hL : (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) ∘ₗ (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) =
        (τ'.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) ∘ₗ (e : Eᵤ →ₗ[ℝ] Eᵤ) := by
      ext u
      · simp [τ', L]
      · simp [he, L]
    rw [← LinearMap.range_comp, hL,
      LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e.toLinearEquiv)]

/-- **The derivative keeps graphs of slope at most `S`.** Let `Eᵤ` be finite-dimensional, let `F`
satisfy the box estimates with `0 < m`, `m + ε (1 + S) ≤ ‖B⁻¹‖⁻¹` and `k S + ε ≤ m S`, and let `D`
be its derivative at a point of the open box. Then `D` maps the graph `{(τ u, u)}` of a linear map
`τ : Eᵤ →L[ℝ] Eₛ` with `‖τ‖₊ ≤ S` onto the graph of a linear map `τ'` with `‖τ'‖₊ ≤ S`. -/
theorem BoxEstimates.exists_nnnorm_le_and_map_range_prod_eq_of_hasFDerivAt [FiniteDimensional ℝ Eᵤ]
    (hF : BoxEstimates F r k ε B) (hp : p ∈ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r)
    (hD : HasFDerivAt F D p) {m S : ℝ≥0} (hm : 0 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {τ : Eᵤ →L[ℝ] Eₛ} (hτ : ‖τ‖₊ ≤ S) :
    ∃ τ' : Eᵤ →L[ℝ] Eₛ, ‖τ'‖₊ ≤ S ∧
      Submodule.map (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)
        (LinearMap.range (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) =
          LinearMap.range (τ'.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) := by
  refine exists_nnnorm_le_and_map_range_prod_eq D
    (fun v hv ↦ (hF.mul_norm_snd_le_and_norm_fst_le_of_hasFDerivAt hp hD hmS hS hv).2)
    (fun v hv h0 ↦ ?_) hτ
  have h := (hF.mul_norm_snd_le_and_norm_fst_le_of_hasFDerivAt hp hD hmS hS hv).1
  rw [h0, norm_zero] at h
  exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h (by exact_mod_cast hm))
    (norm_nonneg _))

end SymplecticGeometry

end
