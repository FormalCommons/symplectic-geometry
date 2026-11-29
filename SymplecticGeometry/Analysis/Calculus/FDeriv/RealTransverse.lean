/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Quantitative real transversality to zero

For real normed spaces `E` and `F`, a map `u : E → F` and `η : ℝ`, the predicate
`IsRealTransverseOn η u K` says that at every point `z` of `K` where `u` is `η`-small,
`‖u z‖ ≤ η`, the real derivative of `u` is bounded below by `η`:
`η * ‖v‖ ≤ ‖fderiv ℝ u z v‖` for every `v`.

This is the quantitative transversality of Donaldson [Donaldson1996], in the real form that
Giroux uses for the `(1,0)`-derivative of sections [Giroux2017]: there the condition bears on
the whole real derivative. A lower bound on the derivative makes it injective; it amounts to
transversality to `0`, that is to a surjective derivative with a right inverse of norm at
most `η⁻¹`, only when `E` and `F` have the same finite real dimension, which is the case in
which it is used.

## Main definitions

* `SymplecticGeometry.IsRealTransverseOn η u K`: the derivative of `u` is bounded below by `η`
  at the points of `K` where `‖u‖ ≤ η`.

## Main results

* `SymplecticGeometry.IsRealTransverseOn.mono`, `SymplecticGeometry.IsRealTransverseOn.of_le`:
  the predicate passes to smaller sets and to smaller constants.
* `SymplecticGeometry.IsRealTransverseOn.of_forall_lt_norm`: it holds when `u` has no
  `η`-small value on `K`; `SymplecticGeometry.IsRealTransverseOn.of_forall_le_norm_fderiv`:
  it holds when the derivative is bounded below by `η` on all of `K`;
  `SymplecticGeometry.IsRealTransverseOn.of_forall_norm_eq_one`: it suffices to bound it on unit
  vectors; `SymplecticGeometry.IsRealTransverseOn.of_subsingleton`: it holds on a trivial space.
* `SymplecticGeometry.IsRealTransverseOn.comp_linearIsometryEquiv`: the predicate is invariant
  under a linear isometry equivalence of the source, the set being pulled back.
* `SymplecticGeometry.IsRealTransverseOn.smul_of_le_abs`: multiplying `u` by a real function
  `g` with `m ≤ |g|` and `‖fderiv ℝ g‖ ≤ L` on `K` keeps the predicate, with the constant
  `m ^ 2 / (m + L) * η`.
* `SymplecticGeometry.IsRealTransverseOn.add_of_norm_le`: adding to `u` a map `t` with
  `‖t‖ ≤ η / 4` and `‖fderiv ℝ t‖ ≤ η / 4` on `K` keeps the predicate, with the constant `η / 2`.
* `ContinuousLinearMap.isRealTransverseOn`: a continuous linear map that is bounded below by
  `η` satisfies it on every set.

## References

* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017]
-/

public section

open Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace SymplecticGeometry

/-- `u : E → F` is real transverse to `0` with constant `η` on `K`: at every `z ∈ K` with
`‖u z‖ ≤ η`, the real derivative of `u` at `z` is bounded below by `η`, that is
`η * ‖v‖ ≤ ‖fderiv ℝ u z v‖` for every `v`.

The bound makes the derivative injective; it is transversality to `0` (a surjective derivative
with a right inverse of norm at most `η⁻¹`) only when `E` and `F` have the same finite real
dimension. Where `u` is not differentiable, `fderiv ℝ u z` is `0`, so for `0 < η` the predicate
asks that `u` be differentiable at the `η`-small points of `K`, unless `E` is trivial. -/
def IsRealTransverseOn (η : ℝ) (u : E → F) (K : Set E) : Prop :=
  ∀ z ∈ K, ‖u z‖ ≤ η → ∀ v, η * ‖v‖ ≤ ‖fderiv ℝ u z v‖

variable {η η' : ℝ} {u u' : E → F} {K K' : Set E}

theorem isRealTransverseOn_iff :
    IsRealTransverseOn η u K ↔ ∀ z ∈ K, ‖u z‖ ≤ η → ∀ v, η * ‖v‖ ≤ ‖fderiv ℝ u z v‖ :=
  Iff.rfl

/-- The predicate on a smaller set. -/
theorem IsRealTransverseOn.mono (h : IsRealTransverseOn η u K) (hK : K' ⊆ K) :
    IsRealTransverseOn η u K' :=
  fun z hz ↦ h z (hK hz)

/-- The predicate with a smaller constant: fewer points are `η'`-small, and the lower bound
asked there is weaker. -/
theorem IsRealTransverseOn.of_le (h : IsRealTransverseOn η u K) (hη : η' ≤ η) :
    IsRealTransverseOn η' u K := fun z hz hu v ↦
  (mul_le_mul_of_nonneg_right hη (norm_nonneg v)).trans (h z hz (hu.trans hη) v)

/-- The predicate holds when the derivative is bounded below by `η` at every point of `K`. -/
theorem IsRealTransverseOn.of_forall_le_norm_fderiv
    (h : ∀ z ∈ K, ∀ v, η * ‖v‖ ≤ ‖fderiv ℝ u z v‖) : IsRealTransverseOn η u K :=
  fun z hz _ ↦ h z hz

/-- The predicate holds when, at the `η`-small points of `K`, the derivative is at least `η` on
unit vectors. -/
theorem IsRealTransverseOn.of_forall_norm_eq_one
    (h : ∀ z ∈ K, ‖u z‖ ≤ η → ∀ v, ‖v‖ = 1 → η ≤ ‖fderiv ℝ u z v‖) :
    IsRealTransverseOn η u K := fun z hz hu v ↦ by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have := h z hz hu ((‖v‖⁻¹ : ℝ) • v) (norm_smul_inv_norm hv)
  rwa [map_smul, norm_smul, norm_inv, norm_norm, le_inv_mul_iff₀ hv0,
    mul_comm] at this

/-- The predicate holds when `u` has no `η`-small value on `K`. -/
theorem IsRealTransverseOn.of_forall_lt_norm (h : ∀ z ∈ K, η < ‖u z‖) :
    IsRealTransverseOn η u K :=
  fun z hz hu ↦ absurd hu (h z hz).not_ge

/-- The predicate holds on a trivial space, where every vector is `0`. -/
theorem IsRealTransverseOn.of_subsingleton [Subsingleton E] : IsRealTransverseOn η u K :=
  fun _ _ _ v ↦ by simp [Subsingleton.elim v 0]

/-- The predicate holds for every nonpositive constant. -/
theorem IsRealTransverseOn.of_nonpos (hη : η ≤ 0) : IsRealTransverseOn η u K :=
  fun _ _ _ v ↦ (mul_nonpos_of_nonpos_of_nonneg hη (norm_nonneg v)).trans (norm_nonneg _)

@[simp]
theorem isRealTransverseOn_empty : IsRealTransverseOn η u ∅ := fun _ h ↦ h.elim

theorem isRealTransverseOn_singleton_iff {z : E} :
    IsRealTransverseOn η u {z} ↔ (‖u z‖ ≤ η → ∀ v, η * ‖v‖ ≤ ‖fderiv ℝ u z v‖) := by
  simp [isRealTransverseOn_iff]

theorem isRealTransverseOn_union_iff :
    IsRealTransverseOn η u (K ∪ K') ↔ IsRealTransverseOn η u K ∧ IsRealTransverseOn η u K' := by
  simp only [isRealTransverseOn_iff, Set.mem_union, or_imp, forall_and]

/-- The predicate depends only on the germs of `u` at the points of `K`. -/
theorem IsRealTransverseOn.congr (h : IsRealTransverseOn η u K)
    (hu : ∀ z ∈ K, u' =ᶠ[𝓝 z] u) : IsRealTransverseOn η u' K := fun z hz hu' v ↦ by
  rw [(hu z hz).fderiv_eq]
  exact h z hz (by rwa [← (hu z hz).eq_of_nhds]) v

theorem isRealTransverseOn_congr (hu : ∀ z ∈ K, u' =ᶠ[𝓝 z] u) :
    IsRealTransverseOn η u' K ↔ IsRealTransverseOn η u K :=
  ⟨fun h ↦ h.congr fun z hz ↦ (hu z hz).symm, fun h ↦ h.congr hu⟩

/-- The predicate is invariant under a linear isometry equivalence `e` of the source: if `u` is
real transverse to `0` on `K`, then so is `u ∘ e` on `e ⁻¹' K`. -/
theorem IsRealTransverseOn.comp_linearIsometryEquiv {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (h : IsRealTransverseOn η u K) (e : E' ≃ₗᵢ[ℝ] E) :
    IsRealTransverseOn η (u ∘ e) (e ⁻¹' K) := fun z hz hu v ↦ by
  have := h (e z) hz hu (e v)
  rw [LinearIsometryEquiv.norm_map] at this
  rwa [← e.coe_toContinuousLinearEquiv, e.toContinuousLinearEquiv.comp_right_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

/-- Multiplication by a real function bounded below. If `g : E → ℝ` satisfies `m ≤ |g z|` and
`‖fderiv ℝ g z‖ ≤ L` at the points `z` of `K`, where `g` and `u` are differentiable, and `u` is
real transverse to `0` on `K` with constant `η ≥ 0`, then `fun z ↦ g z • u z` is real transverse
to `0` on `K` with constant `m ^ 2 / (m + L) * η`. -/
theorem IsRealTransverseOn.smul_of_le_abs {g : E → ℝ} {m L : ℝ} (h : IsRealTransverseOn η u K)
    (hη : 0 ≤ η) (hm : 0 < m) (hg : ∀ z ∈ K, DifferentiableAt ℝ g z)
    (hu : ∀ z ∈ K, DifferentiableAt ℝ u z) (hgm : ∀ z ∈ K, m ≤ |g z|)
    (hgL : ∀ z ∈ K, ‖fderiv ℝ g z‖ ≤ L) :
    IsRealTransverseOn (m ^ 2 / (m + L) * η) (fun z ↦ g z • u z) K := fun z hz hz' v ↦ by
  set η' := m ^ 2 / (m + L) * η
  have hL : 0 ≤ L := (norm_nonneg _).trans (hgL z hz)
  have hmL : 0 < m + L := by positivity
  have hη' : η' * (m + L) = m ^ 2 * η := by
    simp only [η']
    field_simp
  rw [norm_smul, Real.norm_eq_abs] at hz'
  -- `m * ‖u z‖ ≤ η' ≤ m * η`, so `u z` is `η`-small
  have hum : m * ‖u z‖ ≤ η' :=
    (mul_le_mul_of_nonneg_right (hgm z hz) (norm_nonneg _)).trans hz'
  have hu' : ‖u z‖ ≤ η := by
    refine le_of_mul_le_mul_left (hum.trans ?_) hm
    nlinarith [mul_nonneg hη hL]
  have hDu : m * (η * ‖v‖) ≤ |g z| * ‖fderiv ℝ u z v‖ :=
    mul_le_mul (hgm z hz) (h z hz hu' v) (by positivity) (abs_nonneg _)
  have hDg : |fderiv ℝ g z v| * ‖u z‖ ≤ L * ‖v‖ * ‖u z‖ := by
    rw [← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hgL z hz) (norm_nonneg _))) (norm_nonneg _)
  have hLu : L * ‖v‖ * (m * ‖u z‖) ≤ L * ‖v‖ * η' :=
    mul_le_mul_of_nonneg_left hum (by positivity)
  rw [fderiv_fun_smul (hg z hz) (hu z hz), add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply]
  have hab := norm_sub_le_norm_add (g z • fderiv ℝ u z v) (fderiv ℝ g z v • u z)
  simp only [norm_smul, Real.norm_eq_abs] at hab
  refine le_trans (le_of_mul_le_mul_left ?_ hm) hab
  have h1 := mul_le_mul_of_nonneg_left hDu hm.le
  have h2 := mul_le_mul_of_nonneg_left hDg hm.le
  have h3 : η' * (m + L) * ‖v‖ = m ^ 2 * η * ‖v‖ := by rw [hη']
  linarith

/-- Small `C¹` perturbations. If `u` is real transverse to `0` on `K` with constant `η`, and at
every point `z` of `K` the maps `u` and `t` are differentiable with `‖t z‖ ≤ η / 4` and
`‖fderiv ℝ t z‖ ≤ η / 4`, then `u + t` is real transverse to `0` on `K` with constant `η / 2`. -/
theorem IsRealTransverseOn.add_of_norm_le {t : E → F} (h : IsRealTransverseOn η u K)
    (hu : ∀ z ∈ K, DifferentiableAt ℝ u z) (ht : ∀ z ∈ K, DifferentiableAt ℝ t z)
    (ht₀ : ∀ z ∈ K, ‖t z‖ ≤ η / 4) (ht₁ : ∀ z ∈ K, ‖fderiv ℝ t z‖ ≤ η / 4) :
    IsRealTransverseOn (η / 2) (u + t) K := fun z hz hz' v ↦ by
  have hη : 0 ≤ η := by linarith [(norm_nonneg _).trans (ht₀ z hz)]
  rw [Pi.add_apply] at hz'
  have hu' : ‖u z‖ ≤ η := by linarith [ht₀ z hz, norm_sub_le_norm_add (u z) (t z)]
  have hDu := h z hz hu' v
  have hDt : ‖fderiv ℝ t z v‖ ≤ η / 4 * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ht₁ z hz) (norm_nonneg _))
  rw [fderiv_add (hu z hz) (ht z hz), add_apply]
  nlinarith [norm_nonneg v, norm_sub_le_norm_add (fderiv ℝ u z v) (fderiv ℝ t z v)]

end SymplecticGeometry

open SymplecticGeometry

/-- A continuous linear map bounded below by `η` is real transverse to `0` with constant `η` on
every set, since it is its own derivative. -/
theorem ContinuousLinearMap.isRealTransverseOn {L : E →L[ℝ] F} {η : ℝ}
    (hL : ∀ v, η * ‖v‖ ≤ ‖L v‖) (K : Set E) : IsRealTransverseOn η L K :=
  .of_forall_le_norm_fderiv fun z _ v ↦ by rw [L.fderiv]; exact hL v

/-- The identity is real transverse to `0` with every constant `η ≤ 1`. -/
theorem SymplecticGeometry.isRealTransverseOn_id {η : ℝ} (hη : η ≤ 1) (K : Set E) :
    IsRealTransverseOn η (id : E → E) K := by
  simpa using (ContinuousLinearMap.id ℝ E).isRealTransverseOn
    (fun v ↦ mul_le_of_le_one_left (norm_nonneg v) hη) K

end
