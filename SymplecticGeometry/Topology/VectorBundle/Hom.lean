/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# Lower semicontinuity of the operator norm of a section of a hom bundle

Let `E₁` and `E₂` be vector bundles over `B`, over `𝕜 = ℝ` or `ℂ`, whose fibres are normed
spaces and whose fibre norms are continuous on the total spaces (`TauCeti.ContinuousFiberNorm`).
For linear maps `ϕ x : E₁ (b x) →L[𝕜] E₂ (b x)` over a map `b : X → B`, continuous at `x₀` as a
map into the total space of the hom bundle, the operator norm `x ↦ ‖ϕ x‖` is lower
semicontinuous at `x₀`. The operator norm is the supremum of `‖ϕ x v‖` over the vectors `v` of
norm less than one; a vector `v₀` over `b x₀` extends, through the trivialization of `E₁` at
`b x₀`, to a continuous family of vectors `v x` over `b x`, and `‖ϕ x (v x)‖` and `‖v x‖` are
continuous at `x₀` by `ContinuousAt.clm_bundle_apply` and the continuity of the fibre norms.

## Main results

* `ContinuousAt.lowerSemicontinuousAt_norm_bundle`: the operator norm of a family of fibre maps
  continuous at a point is lower semicontinuous there.
* `Continuous.lowerSemicontinuous_norm_bundle`: the global version.
* `IsCompact.exists_forall_le_norm_bundle`: if no `ϕ x` vanishes on a compact set `K`, there is
  `m > 0` with `m ≤ ‖ϕ x‖` on a neighbourhood of `K`.
-/

public section

open Bundle Filter Topology Set

variable {𝕜 B X : Type*} [RCLike 𝕜] [TopologicalSpace B] [TopologicalSpace X]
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
    (e.continuousOn_symm.continuousAt (prod_mem_nhds (e.open_baseSet.mem_nhds hx₀)
      univ_mem)).comp (f := fun x ↦ (b x, c)) (hb.prodMk continuousAt_const)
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
theorem IsCompact.exists_forall_le_norm_bundle {K : Set X} (hK : IsCompact K)
    (hϕ : Continuous fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (b x) (ϕ x))
    (h0 : ∀ x ∈ K, ϕ x ≠ 0) :
    ∃ U ∈ 𝓝ˢ K, ∃ m > 0, ∀ x ∈ U, m ≤ ‖ϕ x‖ := by
  have hlsc := hϕ.lowerSemicontinuous_norm_bundle
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, 1, one_pos, by simp⟩
  obtain ⟨x₁, hx₁, hmin⟩ := (hlsc.lowerSemicontinuousOn K).exists_isMinOn hne hK
  have hpos : 0 < ‖ϕ x₁‖ := norm_pos_iff.2 (h0 x₁ hx₁)
  refine ⟨{x | ‖ϕ x₁‖ / 2 < ‖ϕ x‖}, (hlsc.isOpen_preimage _).mem_nhdsSet.2 fun x hx ↦ ?_,
    ‖ϕ x₁‖ / 2, by positivity, fun x hx ↦ le_of_lt hx⟩
  exact (half_lt_self hpos).trans_le (hmin hx)
