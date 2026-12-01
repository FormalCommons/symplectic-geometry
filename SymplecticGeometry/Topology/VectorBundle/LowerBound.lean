/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Uniform lower bounds for injective fibre maps out of a Riemannian bundle

Let `E₁ → X` be a continuous Riemannian bundle with finite-dimensional model fibre, let
`E₂ → Y` be a family of real normed spaces whose norm is continuous on the total space
(`TauCeti.ContinuousFiberNorm`), and let `L x : E₁ x →L[ℝ] E₂ (g x)` be a family of linear
maps over a map `g : X → Y`, continuous over a compact set `K ⊆ X` as a map of total spaces. If
each `L x`, `x ∈ K`, is injective, then one constant bounds all of them below:
`‖v‖ ≤ C * ‖L x v‖` for every `x ∈ K` and every `v : E₁ x`. This is the bundle version of
`IsCompact.exists_norm_le_mul_norm_apply_of_continuousOn`, which treats a family of maps between
fixed spaces.

## Main results

* `IsCompact.exists_norm_le_mul_norm_apply_bundle`: the uniform lower bound.

## Implementation notes

The proof follows that of `ContMDiffOn.exists_pos_mul_norm_le_norm_mfderiv`, which treats
the differentials of a map from a vector space: the unit vectors of `E₁` over `K` form a compact
subset of the total space (Tau Ceti's `IsCompact.norm_le_bundle`), on which the inverse of
`‖L x v‖` is continuous and hence bounded, and the bound on unit vectors gives the bound on all
vectors by `antilipschitz_of_bound_of_norm_one`. No trivialization appears in the proof.
-/

public section

open Bundle

variable {X Y : Type*} [TopologicalSpace X]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {E₁ : X → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℝ (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  [IsContinuousRiemannianBundle F₁ E₁]
  {F₂ : Type*} {E₂ : Y → Type*} [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ y, NormedAddCommGroup (E₂ y)] [∀ y, NormedSpace ℝ (E₂ y)] [TauCeti.ContinuousFiberNorm F₂ E₂]

/-- **Injective fibre maps over a compact set are uniformly bounded below.** Let `E₁` be a
continuous Riemannian bundle with finite-dimensional model fibre, let the fibre norm of `E₂` be
continuous on its total space, and let `L x : E₁ x →L[ℝ] E₂ (g x)` be linear maps over a map `g`
of the bases, such that `v ↦ L v.proj v.snd` is continuous, as a map of total spaces, over a
compact set `K`. If every `L x` with `x ∈ K` is injective, there is `C > 0` with
`‖v‖ ≤ C * ‖L x v‖` for every `x ∈ K` and every `v : E₁ x`. -/
theorem IsCompact.exists_norm_le_mul_norm_apply_bundle {K : Set X} (hK : IsCompact K)
    {g : X → Y} {L : ∀ x, E₁ x →L[ℝ] E₂ (g x)}
    (hL : ContinuousOn (fun v : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ (g v.proj) (L v.proj v.snd))
      (TotalSpace.proj ⁻¹' K))
    (hinj : ∀ x ∈ K, Function.Injective (L x)) :
    ∃ C > 0, ∀ x ∈ K, ∀ v : E₁ x, ‖v‖ ≤ C * ‖L x v‖ := by
  -- The unit vectors over `K`, written as a compact set of vectors of norm at most one minus an
  -- open set.
  set S := {z : TotalSpace F₁ E₁ | z.proj ∈ K ∧ ‖z.snd‖ ≤ 1} ∩ {z | 1 ≤ ‖z.snd‖}
  have hS : IsCompact S := (hK.norm_le_bundle 1).inter_right
    (isClosed_le continuous_const (TauCeti.continuous_norm_bundle F₁ E₁))
  have hcont : ContinuousOn (fun z : TotalSpace F₁ E₁ ↦ ‖L z.proj z.snd‖⁻¹) S := by
    refine ((TauCeti.ContinuousFiberNorm.continuous_norm (F := F₂) (E := E₂)).comp_continuousOn
      (hL.mono fun z (hz : z ∈ S) ↦ hz.1.1)).inv₀ ?_
    rintro z ⟨⟨hzK, -⟩, hz : 1 ≤ ‖z.snd‖⟩ h
    have h0 : z.snd = 0 :=
      (injective_iff_map_eq_zero (L z.proj)).1 (hinj _ hzK) _ (norm_eq_zero.1 h)
    rw [h0, norm_zero] at hz
    exact not_le.2 zero_lt_one hz
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hcont
  set C' := max C 1
  have hC' : 0 < C' := lt_max_of_lt_right one_pos
  refine ⟨C', hC', fun x hx v ↦ ?_⟩
  have hA : AntilipschitzWith C'.toNNReal (L x) :=
    antilipschitz_of_bound_of_norm_one (𝕜 := ℝ) (L x) fun u hu ↦ by
      have hu' : (⟨x, u⟩ : TotalSpace F₁ E₁) ∈ S := ⟨⟨hx, hu.le⟩, hu.ge⟩
      have hpos : 0 < ‖L x u‖ := norm_pos_iff.2 fun h ↦ by
        rw [(injective_iff_map_eq_zero (L x)).1 (hinj x hx) u h, norm_zero] at hu
        exact zero_ne_one hu
      have h := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hC _ hu'))
      rw [Real.coe_toNNReal _ hC'.le]
      calc (1 : ℝ) = ‖L x u‖⁻¹ * ‖L x u‖ := (inv_mul_cancel₀ hpos.ne').symm
        _ ≤ C' * ‖L x u‖ := by gcongr; exact h.trans (le_max_left _ _)
  simpa [Real.coe_toNNReal _ hC'.le] using hA.le_mul_norm (map_zero _) v
