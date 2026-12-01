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
import SymplecticGeometry.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform bounds for injective and for surjective fibre maps

Let `E₁ → X` be a continuous Riemannian bundle with finite-dimensional model fibre, let
`E₂ → Y` be a family of real normed spaces whose norm is continuous on the total space
(`TauCeti.ContinuousFiberNorm`), and let `L x : E₁ x →L[ℝ] E₂ (g x)` be a family of linear
maps over a map `g : X → Y`, continuous over a compact set `K ⊆ X` as a map of total spaces. If
each `L x`, `x ∈ K`, is injective, then one constant bounds all of them below:
`‖v‖ ≤ C * ‖L x v‖` for every `x ∈ K` and every `v : E₁ x`. This is the bundle version of
`IsCompact.exists_norm_le_mul_norm_apply_of_continuousOn`, which treats a family of maps between
fixed spaces.

Dually, if both `E₁` and `E₂` are real vector bundles with finite-dimensional model fibres and
continuous fibre norms, and each `L x`, `x ∈ K`, is onto, then one constant bounds the duals:
`‖ℓ‖ ≤ C * ‖ℓ.comp (L x)‖` for every `x ∈ K` and every linear form `ℓ` on `E₂ (g x)`.

## Main results

* `IsCompact.exists_norm_le_mul_norm_apply_bundle`: the uniform lower bound for injective maps.
* `IsCompact.exists_norm_le_mul_norm_comp_bundle`: the uniform bound on the duals of surjective
  maps.
* `Bundle.Trivialization.exists_eventually_norm_symm_le_mul_norm`: near a point of the base set
  of a linear trivialization, `‖e.symm x v‖ ≤ C * ‖v‖`; the companion of Tau Ceti's
  `Bundle.Trivialization.exists_eventually_norm_le_mul_norm_symm`, whose proof it follows.

## Implementation notes

The proof of the injective case follows that of `ContMDiffOn.exists_pos_mul_norm_le_norm_mfderiv`,
which treats the differentials of a map from a vector space: the unit vectors of `E₁` over `K` form
a compact subset of the total space (Tau Ceti's `IsCompact.norm_le_bundle`), on which the inverse
of `‖L x v‖` is continuous and hence bounded, and the bound on unit vectors gives the bound on all
vectors by `antilipschitz_of_bound_of_norm_one`. No trivialization appears in that proof.

The surjective case is local. Near a point `x₀ ∈ K`, reading `L` in trivializations of `E₁` at
`x₀` and of `E₂` at `g x₀` gives a family of maps between the model fibres, continuous at `x₀`
and onto there, to which `ContinuousWithinAt.exists_eventually_norm_le_mul_norm_comp` applies.
The fibre norms are comparable to the model norm near `x₀`, and compactness of `K` makes the
constant uniform, as in Tau Ceti's `IsCompact.exists_forall_norm_le_mul_norm_apply`.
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

section Surjective

open Filter Set
open scoped Topology

namespace Bundle.Trivialization

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)] [FiberBundle F E]
  [TauCeti.ContinuousFiberNorm F E]

/-- **Local upper bound of the fibre norms.** For a linear trivialization `e` of a vector bundle
with finite-dimensional model fibre `F` and continuous fibre norm, near each point `x₀` of the base
set the fibre norm is bounded by a fixed multiple of the norm of `F`: `‖e.symm x v‖ ≤ C * ‖v‖`
for all `v : F` and all `x` near `x₀`. -/
theorem exists_eventually_norm_symm_le_mul_norm (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {x₀ : B} (hx₀ : x₀ ∈ e.baseSet) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 x₀, ∀ v : F, ‖e.symm x v‖ ≤ C * ‖v‖ := by
  -- At `x₀` itself, the comparison on the compact set `{x₀}` gives `‖e.symm x₀ v‖ ≤ C' ‖v‖`.
  obtain ⟨C', _, hC'⟩ := e.exists_norm_symm_le_and_norm_le_of_isCompact ℝ isCompact_singleton
    (singleton_subset_iff.2 hx₀)
  refine ⟨C' + 1, ?_⟩
  have hφ : ContinuousOn (fun z : B × F ↦ ‖e.symm z.1 z.2‖) (e.baseSet ×ˢ univ) :=
    e.continuousOn_symm.norm_bundle_of_continuousFiberNorm
  -- On the compact unit sphere, the strict upper bound at `x₀` persists near `x₀`.
  have hsphere : ∀ᶠ x in 𝓝 x₀, ∀ u ∈ Metric.sphere (0 : F) 1, ‖e.symm x u‖ < C' + 1 := by
    refine (isCompact_sphere (0 : F) 1).eventually_forall_of_forall_eventually fun u hu ↦ ?_
    have hcont : ContinuousAt (fun z : B × F ↦ ‖e.symm z.1 z.2‖) (x₀, u) :=
      hφ.continuousAt (prod_mem_nhds (e.open_baseSet.mem_nhds hx₀) univ_mem)
    have h₀ : ‖e.symm x₀ u‖ < C' + 1 := by
      have h₁ := (hC' x₀ rfl u).1
      rw [mem_sphere_zero_iff_norm.1 hu, mul_one] at h₁
      linarith
    exact hcont.eventually (gt_mem_nhds h₀)
  filter_upwards [hsphere, e.open_baseSet.mem_nhds hx₀] with x hx hxe v
  rw [← e.symmL_apply (R := ℝ) hxe]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  -- Writing `v = ‖v‖ • u` with `‖u‖ = 1`, linearity of `e.symmL ℝ x` reduces the bound to `u`.
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : F) 1 := by simp [norm_smul, hv']
  have h := hx _ hu
  rw [← e.symmL_apply (R := ℝ) hxe, map_smul, norm_smul, norm_inv, norm_norm] at h
  calc ‖e.symmL ℝ x v‖ = ‖v‖ * (‖v‖⁻¹ * ‖e.symmL ℝ x v‖) := by field_simp
    _ ≤ ‖v‖ * (C' + 1) := by gcongr
    _ = (C' + 1) * ‖v‖ := mul_comm _ _

end Bundle.Trivialization

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {E₁ : X → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, NormedSpace ℝ (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  [TauCeti.ContinuousFiberNorm F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {E₂ : Y → Type*} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ y, NormedAddCommGroup (E₂ y)]
  [∀ y, NormedSpace ℝ (E₂ y)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
  [TauCeti.ContinuousFiberNorm F₂ E₂]

/-- **Surjective fibre maps over a compact set have uniformly bounded duals.** Let `E₁ → X` and
`E₂ → Y` be real vector bundles with finite-dimensional model fibres and fibre norms continuous on
their total spaces, and let `L x : E₁ x →L[ℝ] E₂ (g x)` be linear maps over a map `g` of the
bases, such that `v ↦ L v.proj v.snd` is continuous, as a map of total spaces, over a compact set
`K`. If every `L x` with `x ∈ K` is onto, there is `C > 0` with `‖ℓ‖ ≤ C * ‖ℓ.comp (L x)‖` for
every `x ∈ K` and every continuous linear form `ℓ` on `E₂ (g x)`. -/
theorem IsCompact.exists_norm_le_mul_norm_comp_bundle {K : Set X} (hK : IsCompact K)
    {g : X → Y} {L : ∀ x, E₁ x →L[ℝ] E₂ (g x)}
    (hL : ContinuousOn (fun v : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ (g v.proj) (L v.proj v.snd))
      (TotalSpace.proj ⁻¹' K))
    (hsurj : ∀ x ∈ K, Function.Surjective (L x)) :
    ∃ C > 0, ∀ x ∈ K, ∀ ℓ : StrongDual ℝ (E₂ (g x)), ‖ℓ‖ ≤ C * ‖ℓ.comp (L x)‖ := by
  -- `g` is continuous on `K`: it is the projection of `L` along the zero section.
  have hg : ContinuousOn g K := by
    have h := hL.comp
      (Trivialization.continuous_zeroSection (R := ℝ) (F := F₁) (E := E₁)).continuousOn
      fun x hx ↦ hx
    exact (FiberBundle.continuous_proj F₂ E₂).comp_continuousOn h
  -- The bound near each point of `K`, read in local trivializations.
  have hloc (x₀ : X) (hx₀ : x₀ ∈ K) : ∃ C, ∀ᶠ x in 𝓝[K] x₀,
      ∀ ℓ : StrongDual ℝ (E₂ (g x)), ‖ℓ‖ ≤ C * ‖ℓ.comp (L x)‖ := by
    set e₁ := trivializationAt F₁ E₁ x₀
    set e₂ := trivializationAt F₂ E₂ (g x₀)
    have he₁ : x₀ ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    have he₂ : g x₀ ∈ e₂.baseSet := FiberBundle.mem_baseSet_trivializationAt' (g x₀)
    set t := e₁.baseSet ∩ g ⁻¹' e₂.baseSet
    have ht : t ∈ 𝓝[K] x₀ := inter_mem (mem_nhdsWithin_of_mem_nhds
      (e₁.open_baseSet.mem_nhds he₁)) (hg x₀ hx₀ (e₂.open_baseSet.mem_nhds he₂))
    -- `L` read in the trivializations, as a family of maps `F₁ →L[ℝ] F₂`.
    set M : X → F₁ →L[ℝ] F₂ := fun x ↦
      (e₂.continuousLinearMapAt ℝ (g x)).comp ((L x).comp (e₁.symmL ℝ x)) with hM
    have hMc : ContinuousWithinAt M K x₀ := by
      rw [← continuousWithinAt_inter' ht]
      refine continuousWithinAt_clm_apply.2 fun u ↦ ?_
      have hsec : ContinuousOn (fun x ↦ TotalSpace.mk' F₁ x (e₁.symm x u)) e₁.baseSet :=
        e₁.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x hx ↦ ⟨hx, mem_univ _⟩
      have hLsec : ContinuousWithinAt
          (fun x ↦ TotalSpace.mk' F₂ (g x) (L x (e₁.symm x u))) (K ∩ t) x₀ :=
        (hL.comp (hsec.mono fun x (hx : x ∈ K ∩ t) ↦ hx.2.1) fun x (hx : x ∈ K ∩ t) ↦ hx.1) x₀
          ⟨hx₀, he₁, he₂⟩
      have he : ContinuousWithinAt (fun x ↦ (e₂ ⟨g x, L x (e₁.symm x u)⟩).2) (K ∩ t) x₀ :=
        continuous_snd.continuousAt.comp_continuousWithinAt
          ((e₂.continuousOn.continuousWithinAt (e₂.mem_source.2 he₂)).comp hLsec
            fun x hx ↦ e₂.mem_source.2 hx.2.2)
      refine he.congr (fun x hx ↦ ?_) ?_
      · simp only [hM, ContinuousLinearMap.comp_apply, e₁.symmL_apply hx.2.1]
        exact e₂.continuousLinearMapAt_apply_of_mem ℝ hx.2.2 _
      · simp only [hM, ContinuousLinearMap.comp_apply, e₁.symmL_apply he₁]
        exact e₂.continuousLinearMapAt_apply_of_mem ℝ he₂ _
    have hMs : Function.Surjective (M x₀) := fun y ↦ by
      obtain ⟨v, hv⟩ := hsurj x₀ hx₀ (e₂.symmL ℝ (g x₀) y)
      exact ⟨e₁.continuousLinearMapAt ℝ x₀ v, by
        simp only [hM, ContinuousLinearMap.comp_apply]
        rw [e₁.symmL_continuousLinearMapAt he₁, hv, e₂.continuousLinearMapAt_symmL he₂]⟩
    obtain ⟨C, hC⟩ := hMc.exists_eventually_norm_le_mul_norm_comp hMs
    obtain ⟨C₁, hC₁⟩ := e₁.exists_eventually_norm_symm_le_mul_norm he₁
    obtain ⟨C₂, hC₂⟩ := e₂.exists_eventually_norm_le_mul_norm_symm ℝ he₂
    refine ⟨max C₂ 0 * max C 0 * max C₁ 0, ?_⟩
    filter_upwards [hC, ht, mem_nhdsWithin_of_mem_nhds hC₁,
      (hg x₀ hx₀).tendsto.eventually hC₂] with x hCx hxt hC₁x hC₂x ℓ
    -- Pull `ℓ` back to `F₂` along the trivialization.
    set ℓ' := ℓ.comp (e₂.symmL ℝ (g x))
    have h₂ : ‖ℓ‖ ≤ max C₂ 0 * ‖ℓ'‖ := by
      refine ℓ.opNorm_le_bound (by positivity) fun w ↦ ?_
      have hw := hC₂x (e₂.continuousLinearMapAt ℝ (g x) w)
      rw [← e₂.symmL_apply (R := ℝ) hxt.2, e₂.symmL_continuousLinearMapAt hxt.2] at hw
      calc ‖ℓ w‖ = ‖ℓ' (e₂.continuousLinearMapAt ℝ (g x) w)‖ := by
            simp only [ℓ', ContinuousLinearMap.comp_apply, e₂.symmL_continuousLinearMapAt hxt.2]
        _ ≤ ‖ℓ'‖ * ‖e₂.continuousLinearMapAt ℝ (g x) w‖ := ℓ'.le_opNorm _
        _ ≤ ‖ℓ'‖ * (max C₂ 0 * ‖w‖) := by
            gcongr; exact hw.trans (by gcongr; exact le_max_left _ _)
        _ = max C₂ 0 * ‖ℓ'‖ * ‖w‖ := by ring
    have hcomp : ℓ'.comp (M x) = (ℓ.comp (L x)).comp (e₁.symmL ℝ x) := by
      ext u
      simp only [ℓ', hM, ContinuousLinearMap.comp_apply, e₂.symmL_continuousLinearMapAt hxt.2]
    have h₁ : ‖(ℓ.comp (L x)).comp (e₁.symmL ℝ x)‖ ≤ max C₁ 0 * ‖ℓ.comp (L x)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      calc ‖(ℓ.comp (L x)) (e₁.symmL ℝ x u)‖ ≤ ‖ℓ.comp (L x)‖ * ‖e₁.symmL ℝ x u‖ :=
            (ℓ.comp (L x)).le_opNorm _
        _ ≤ ‖ℓ.comp (L x)‖ * (max C₁ 0 * ‖u‖) := by
            rw [e₁.symmL_apply hxt.1]
            gcongr; exact (hC₁x u).trans (by gcongr; exact le_max_left _ _)
        _ = max C₁ 0 * ‖ℓ.comp (L x)‖ * ‖u‖ := by ring
    have hℓ' : ‖ℓ'‖ ≤ max C 0 * ‖ℓ'.comp (M x)‖ :=
      (hCx ℓ').trans (by gcongr; exact le_max_left _ _)
    rw [hcomp] at hℓ'
    calc ‖ℓ‖ ≤ max C₂ 0 * ‖ℓ'‖ := h₂
      _ ≤ max C₂ 0 * (max C 0 * (max C₁ 0 * ‖ℓ.comp (L x)‖)) := by
          gcongr; exact hℓ'.trans (by gcongr)
      _ = _ := by ring
  -- Finitely many of these neighbourhoods cover `K`.
  obtain ⟨C, hC⟩ : ∃ C, ∀ x ∈ K, ∀ ℓ : StrongDual ℝ (E₂ (g x)),
      ‖ℓ‖ ≤ C * ‖ℓ.comp (L x)‖ := by
    refine hK.induction_on (p := fun s ↦ ∃ C, ∀ x ∈ s, ∀ ℓ : StrongDual ℝ (E₂ (g x)),
        ‖ℓ‖ ≤ C * ‖ℓ.comp (L x)‖)
      ⟨0, fun _ h ↦ h.elim⟩ (fun s t hst ⟨C, hC⟩ ↦ ⟨C, fun x hx ↦ hC x (hst hx)⟩)
      (fun s t ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ ⟨max C₁ C₂, fun x hx ℓ ↦ hx.elim
        (fun hx ↦ (h₁ x hx ℓ).trans (by gcongr; exact le_max_left _ _))
        (fun hx ↦ (h₂ x hx ℓ).trans (by gcongr; exact le_max_right _ _))⟩) fun x₀ hx₀ ↦ ?_
    obtain ⟨C, hC⟩ := hloc x₀ hx₀
    exact ⟨_, hC, C, fun x hx ↦ hx⟩
  exact ⟨max C 1, by positivity, fun x hx ℓ ↦
    (hC x hx ℓ).trans (by gcongr; exact le_max_left _ _)⟩

end Surjective
