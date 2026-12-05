/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Topology.FiberBundle.Trivialization
import SymplecticGeometry.Topology.Semicontinuity.Basic
import TauCeti.Topology.VectorBundle.Radius

/-!
# The operator norm of a section of a hom bundle

Let `E₁` and `E₂` be vector bundles over `B`, over a densely normed field `𝕜`, whose fibres
are normed spaces and whose fibre norms are continuous on the total spaces
(`TauCeti.ContinuousFiberNorm`). For linear maps `ϕ x : E₁ (b x) →L[𝕜] E₂ (b x)` over a map
`b : X → B`, continuous at `x₀` as a map into the total space of the hom bundle, the operator
norm `x ↦ ‖ϕ x‖` is lower semicontinuous at `x₀`. The operator norm is the supremum of
`‖ϕ x v‖` over the vectors `v` of norm less than one; a vector `v₀` over `b x₀` extends,
through the trivialization of `E₁` at `b x₀`, to a continuous family of vectors `v x` over
`b x` (`Bundle.Trivialization.continuousAt_totalSpaceMk_symm`), and `‖ϕ x (v x)‖` and `‖v x‖`
are continuous at `x₀` by `ContinuousAt.clm_bundle_apply` and the continuity of the fibre norms.

When `E₁` is moreover a continuous real Riemannian bundle, the operator norm of a continuous
section of the hom bundle is bounded on every compact subset of the base. The vectors that the
section sends into the open unit ball make up an open set that meets each fibre in a set
containing `0`. Over a compact set, such an open set contains every vector of norm at most some
`r > 0`, by Tau Ceti's `IsCompact.exists_pos_forall_norm_le_subset_bundle`; the operator norm
is then at most `1 / r`.

## Main results

* `ContinuousAt.lowerSemicontinuousAt_norm_bundle`: the operator norm of a family of fibre maps
  continuous at a point is lower semicontinuous there.
* `Continuous.lowerSemicontinuous_norm_bundle`: the global version.
* `IsCompact.exists_mem_nhdsSet_forall_le_norm_bundle`: if no `ϕ x` vanishes on a compact set
  `K`, there is `m > 0` with `m ≤ ‖ϕ x‖` on a neighbourhood of `K`, by
  `IsCompact.exists_mem_nhdsSet_forall_lt_of_lowerSemicontinuous`.
* `IsCompact.exists_forall_norm_le_bundle`: on a compact set, the operator norm of a continuous
  section of the hom bundle out of a continuous Riemannian bundle is bounded.
-/

public section

open Bundle Filter Topology Set

variable {𝕜 B X : Type*} [DenselyNormedField 𝕜] [TopologicalSpace B] [TopologicalSpace X]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {E₁ : B → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, NormedSpace 𝕜 (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [TauCeti.ContinuousFiberNorm F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₂ : B → Type*} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, NormedSpace 𝕜 (E₂ x)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [TauCeti.ContinuousFiberNorm F₂ E₂]
  {b : X → B} {ϕ : ∀ x, E₁ (b x) →L[𝕜] E₂ (b x)}

/-- For vector bundles with continuous fibre norms, the operator norm `‖ϕ x‖` of a family of
fibre maps `ϕ x : E₁ (b x) →L[𝕜] E₂ (b x)` over `b : X → B`, continuous at `x₀` as a map into the
total space of the hom bundle, is lower semicontinuous at `x₀`. -/
theorem ContinuousAt.lowerSemicontinuousAt_norm_bundle {x₀ : X}
    (hϕ : ContinuousAt (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (b x) (ϕ x)) x₀) :
    LowerSemicontinuousAt (fun x ↦ ‖ϕ x‖) x₀ := by
  intro r hr
  obtain ⟨v₀, hv₀, hr₀⟩ := (ϕ x₀).exists_lt_apply_of_lt_opNorm hr
  have hb : ContinuousAt b x₀ := (FiberBundle.continuous_proj _ _).continuousAt.comp hϕ
  -- The vectors `v x` over `b x` read in the trivialization of `E₁` at `b x₀` as `v₀` is.
  set e := trivializationAt F₁ E₁ (b x₀)
  have hx₀ : b x₀ ∈ e.baseSet := mem_baseSet_trivializationAt F₁ E₁ (b x₀)
  set c := (e ⟨b x₀, v₀⟩).2
  have hv : ContinuousAt (fun x ↦ TotalSpace.mk' F₁ (b x) (e.symm (b x) c)) x₀ :=
    (e.continuousAt_totalSpaceMk_symm hx₀ c).comp hb
  have hc : e.symm (b x₀) c = v₀ := e.symm_apply_apply_mk hx₀ v₀
  have h₁ : ContinuousAt (fun x ↦ ‖e.symm (b x) c‖) x₀ :=
    hv.norm_bundle_of_continuousFiberNorm
  have h₂ : ContinuousAt (fun x ↦ ‖ϕ x (e.symm (b x) c)‖) x₀ :=
    (hϕ.clm_bundle_apply hv).norm_bundle_of_continuousFiberNorm
  have hlt₁ : ∀ᶠ x in 𝓝 x₀, ‖e.symm (b x) c‖ < 1 :=
    h₁.eventually (gt_mem_nhds (by simpa only [hc] using hv₀))
  have hlt₂ : ∀ᶠ x in 𝓝 x₀, r < ‖ϕ x (e.symm (b x) c)‖ :=
    h₂.eventually (lt_mem_nhds (by simpa only [hc] using hr₀))
  filter_upwards [hlt₁, hlt₂] with x h₁ h₂
  exact h₂.trans_le ((ϕ x).le_of_opNorm_le_of_le le_rfl h₁.le |>.trans_eq (mul_one _))

/-- For vector bundles with continuous fibre norms, the operator norm `‖ϕ x‖` of a continuous
family of fibre maps `ϕ x : E₁ (b x) →L[𝕜] E₂ (b x)` over `b : X → B` is lower
semicontinuous. -/
theorem Continuous.lowerSemicontinuous_norm_bundle
    (hϕ : Continuous fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (b x) (ϕ x)) :
    LowerSemicontinuous fun x ↦ ‖ϕ x‖ :=
  fun _ ↦ hϕ.continuousAt.lowerSemicontinuousAt_norm_bundle

/-- For vector bundles with continuous fibre norms and a continuous family of fibre maps
`ϕ x : E₁ (b x) →L[𝕜] E₂ (b x)` over `b : X → B`, none of which vanishes on a compact set `K`,
there are a neighbourhood `U` of `K` and `m > 0` with `m ≤ ‖ϕ x‖` for every `x ∈ U`. -/
theorem IsCompact.exists_mem_nhdsSet_forall_le_norm_bundle {K : Set X} (hK : IsCompact K)
    (hϕ : Continuous fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (b x) (ϕ x))
    (h0 : ∀ x ∈ K, ϕ x ≠ 0) :
    ∃ U ∈ 𝓝ˢ K, ∃ m > 0, ∀ x ∈ U, m ≤ ‖ϕ x‖ :=
  let ⟨U, hU, m, hm, hmU⟩ := hK.exists_mem_nhdsSet_forall_lt_of_lowerSemicontinuous
    hϕ.lowerSemicontinuous_norm_bundle fun x hx ↦ norm_pos_iff.2 (h0 x hx)
  ⟨U, hU, m, hm, fun x hx ↦ (hmU x hx).le⟩

section Bound

variable {B : Type*} [TopologicalSpace B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {E₁ : B → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℝ (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  [IsContinuousRiemannianBundle F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₂ : B → Type*} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, NormedSpace ℝ (E₂ x)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
  [TauCeti.ContinuousFiberNorm F₂ E₂]

/-- For a continuous Riemannian bundle `E₁` and a bundle `E₂` with continuous fibre norms, the
operator norm `‖ϕ x‖` of a continuous section `ϕ` of the hom bundle is bounded on a compact
subset `K` of the base: there is `C ≥ 0` with `‖ϕ x‖ ≤ C` for every `x ∈ K`. -/
theorem IsCompact.exists_forall_norm_le_bundle {K : Set B} (hK : IsCompact K)
    {ϕ : ∀ x, E₁ x →L[ℝ] E₂ x}
    (hϕ : Continuous fun x ↦ TotalSpace.mk' (F₁ →L[ℝ] F₂)
      (E := fun y ↦ E₁ y →L[ℝ] E₂ y) x (ϕ x)) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ‖ϕ x‖ ≤ C := by
  -- The vectors that `ϕ` sends into the open unit ball make up an open set containing the zero
  -- vector of each fibre; over `K` it contains the vectors of norm at most some `r > 0`.
  have hcont : Continuous fun p : TotalSpace F₁ E₁ ↦ ‖ϕ p.proj p.snd‖ :=
    ((hϕ.comp (FiberBundle.continuous_proj F₁ E₁)).clm_bundle_apply
      (continuous_id.congr fun p ↦ (TotalSpace.eta p).symm)).norm_bundle_of_continuousFiberNorm
  obtain ⟨r, hr, hU⟩ := hK.exists_pos_forall_norm_le_subset_bundle
    (U := {p | ‖ϕ p.proj p.snd‖ < 1}) (isOpen_lt hcont continuous_const) fun x _ ↦ by
      simp [zeroSection]
  refine ⟨r⁻¹, by positivity, fun x hx ↦ (ϕ x).opNorm_le_of_unit_norm (by positivity) ?_⟩
  intro u hu
  have h := hU x hx (r • u) (by rw [norm_smul, hu, Real.norm_of_nonneg hr.le, mul_one])
  rw [Set.mem_ofPred_eq, map_smul, norm_smul, Real.norm_of_nonneg hr.le] at h
  rw [show ‖ϕ x u‖ = r⁻¹ * (r * ‖ϕ x u‖) by field_simp]
  exact mul_le_of_le_one_right (by positivity) h.le

end Bound
