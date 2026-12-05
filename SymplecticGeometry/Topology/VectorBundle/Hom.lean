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
import TauCeti.Topology.Compactness.Compact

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

When `E₁` is moreover a continuous real Riemannian bundle, such a family is locally bounded:
if it is continuous within `s` at `x₀`, then `‖ϕ x‖` is bounded for `x` near `x₀` in `s`. Read
the vectors over `b x` through their coordinates `w` in the trivialization of `E₁` at `b x₀`;
then `‖ϕ x v‖` depends continuously on `(x, w)`, so it is less than one for `x` near `x₀` and
`‖w‖ < δ`. Mathlib's `eventually_norm_trivializationAt_lt` bounds `‖w‖` by a fixed multiple of
`‖v‖` near `b x₀`, which bounds `‖ϕ x‖`. This is the argument of Tau Ceti's
`IsOpen.exists_pos_forall_norm_le_subset_bundle`, read in coordinates over `X`. On a compact set
the local bounds give one bound, as in Tau Ceti's
`IsCompact.exists_bound_of_continuousOn_bilinear_bundle`, the bilinear form of that result for
two Riemannian bundles.

## Main results

* `ContinuousAt.lowerSemicontinuousAt_norm_bundle`: the operator norm of a family of fibre maps
  continuous at a point is lower semicontinuous there.
* `Continuous.lowerSemicontinuous_norm_bundle`: the global version.
* `IsCompact.exists_mem_nhdsSet_forall_le_norm_bundle`: if no `ϕ x` vanishes on a compact set
  `K`, there is `m > 0` with `m ≤ ‖ϕ x‖` on a neighbourhood of `K`, by
  `IsCompact.exists_mem_nhdsSet_forall_lt_of_lowerSemicontinuous`.
* `ContinuousWithinAt.exists_eventually_norm_le_bundle`: for `E₁` a continuous Riemannian bundle,
  the operator norm of a family of fibre maps continuous within `s` at `x₀` is bounded near
  `x₀` within `s`.
* `IsCompact.exists_bound_of_continuousOn_bundle`: for `E₁` a continuous Riemannian bundle,
  the operator norm of a family of fibre maps continuous on a compact set is bounded there.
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

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {E₁ : B → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℝ (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  [IsContinuousRiemannianBundle F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₂ : B → Type*} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, NormedSpace ℝ (E₂ x)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
  [TauCeti.ContinuousFiberNorm F₂ E₂]
  {b : X → B} {ϕ : ∀ x, E₁ (b x) →L[ℝ] E₂ (b x)}

/-- For a continuous Riemannian bundle `E₁` and a bundle `E₂` with continuous fibre norms, the
operator norm `‖ϕ x‖` of a family of fibre maps `ϕ x : E₁ (b x) →L[ℝ] E₂ (b x)` over
`b : X → B`, continuous within `s` at `x₀` as a map into the total space of the hom bundle, is
bounded on a neighbourhood of `x₀` within `s`. -/
theorem ContinuousWithinAt.exists_eventually_norm_le_bundle {s : Set X} {x₀ : X}
    (hϕ : ContinuousWithinAt (fun x ↦ TotalSpace.mk' (F₁ →L[ℝ] F₂)
      (E := fun y ↦ E₁ y →L[ℝ] E₂ y) (b x) (ϕ x)) s x₀) :
    ∃ C, ∀ᶠ x in 𝓝[s] x₀, ‖ϕ x‖ ≤ C := by
  set e := trivializationAt F₁ E₁ (b x₀)
  have hx₀ : b x₀ ∈ e.baseSet := mem_baseSet_trivializationAt F₁ E₁ (b x₀)
  have hb : ContinuousWithinAt b s x₀ :=
    (FiberBundle.continuous_proj _ _).continuousAt.comp_continuousWithinAt hϕ
  -- The vector over `b x` with coordinate `w` in `e` depends continuously on `(x, w)`.
  have hv : ContinuousWithinAt (fun p : X × F₁ ↦ TotalSpace.mk' F₁ (b p.1) (e.symm (b p.1) p.2))
      (s ×ˢ univ) (x₀, 0) := by
    have he : ContinuousAt (fun z : B × F₁ ↦ TotalSpace.mk' F₁ z.1 (e.symm z.1 z.2))
        (b x₀, 0) :=
      e.continuousOn_symm.continuousAt (prod_mem_nhds (e.open_baseSet.mem_nhds hx₀) univ_mem)
    have hfst : ContinuousWithinAt (fun p : X × F₁ ↦ (b p.1, p.2)) (s ×ˢ univ) (x₀, 0) :=
      (hb.comp continuousWithinAt_fst mapsTo_fst_prod).prodMk
        continuousWithinAt_snd
    exact ContinuousAt.comp_continuousWithinAt (f := fun p : X × F₁ ↦ (b p.1, p.2)) he hfst
  have hϕ' : ContinuousWithinAt (fun p : X × F₁ ↦ TotalSpace.mk' (F₁ →L[ℝ] F₂)
      (E := fun y ↦ E₁ y →L[ℝ] E₂ y) (b p.1) (ϕ p.1)) (s ×ˢ univ) (x₀, 0) :=
    hϕ.comp (continuousWithinAt_fst (s := s ×ˢ univ) (p := (x₀, 0))) mapsTo_fst_prod
  have hnorm := (hϕ'.clm_bundle_apply hv).norm_bundle_of_continuousFiberNorm
  -- Some `δ > 0` bounds the coordinates of the vectors sent into the open unit ball.
  have h0 : ‖ϕ x₀ (e.symm (b x₀) 0)‖ < 1 := by
    rw [← e.symmL_apply (R := ℝ) hx₀, map_zero, map_zero, norm_zero]
    exact one_pos
  have hev := hnorm.eventually (gt_mem_nhds h0)
  rw [nhdsWithin_prod_eq, nhdsWithin_univ] at hev
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 hev
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 hpb
  obtain ⟨C, hC, hCe⟩ := eventually_norm_trivializationAt_lt F₁ E₁ (b x₀)
  set t := δ / (2 * C)
  have ht : 0 < t := by positivity
  refine ⟨t⁻¹, ?_⟩
  filter_upwards [hpa, hb.eventually hCe, hb.eventually_mem (e.open_baseSet.mem_nhds hx₀)]
    with x hxa hxC hxe
  refine (ϕ x).opNorm_le_of_unit_norm (inv_nonneg.2 ht.le) fun u hu ↦ ?_
  -- The coordinate of `t • u` has norm less than `δ`.
  have hw : dist (e.continuousLinearMapAt ℝ (b x) (t • u)) 0 < δ := by
    rw [dist_zero_right]
    calc ‖e.continuousLinearMapAt ℝ (b x) (t • u)‖
        ≤ ‖e.continuousLinearMapAt ℝ (b x)‖ * ‖t • u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * t := by
          rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ht.le]
          gcongr
      _ = δ / 2 := by simp only [t]; field_simp
      _ < δ := half_lt_self hδ
  have h := hp hxa (hδb hw)
  dsimp only at h
  rw [← e.symmL_apply (R := ℝ) hxe, e.symmL_continuousLinearMapAt hxe, (ϕ x).map_smul,
    norm_smul, Real.norm_of_nonneg ht.le] at h
  rw [← inv_mul_cancel_left₀ ht.ne' ‖ϕ x u‖]
  exact mul_le_of_le_one_right (inv_nonneg.2 ht.le) h.le

/-- For a continuous Riemannian bundle `E₁` and a bundle `E₂` with continuous fibre norms, the
operator norm `‖ϕ x‖` of a family of fibre maps `ϕ x : E₁ (b x) →L[ℝ] E₂ (b x)` over
`b : X → B`, continuous on a compact set `K` as a map into the total space of the hom bundle, is
bounded on `K`. -/
theorem IsCompact.exists_bound_of_continuousOn_bundle {K : Set X} (hK : IsCompact K)
    (hϕ : ContinuousOn (fun x ↦ TotalSpace.mk' (F₁ →L[ℝ] F₂)
      (E := fun y ↦ E₁ y →L[ℝ] E₂ y) (b x) (ϕ x)) K) :
    ∃ C, ∀ x ∈ K, ‖ϕ x‖ ≤ C :=
  hK.exists_forall_of_forall_exists_eventually (r := (· ≤ ·)) (p := fun C x ↦ ‖ϕ x‖ ≤ C)
    (fun _ _ hab _ h ↦ h.trans hab) fun x hx ↦ (hϕ x hx).exists_eventually_norm_le_bundle

end Bound
