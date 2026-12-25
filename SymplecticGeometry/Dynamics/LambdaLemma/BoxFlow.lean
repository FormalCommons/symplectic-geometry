/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.LambdaLemma.Flow
import SymplecticGeometry.Algebra.Order.Floor.Semiring

/-!
# A flow on a box, forward and backward in time

The gluing of Morse trajectories through a box around a hyperbolic critical point uses, besides
the box estimates `SymplecticGeometry.FlowBoxEstimates` of the forward flow, a few properties of
the flow `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` read on the box `‖x‖ ≤ r`, `‖y‖ ≤ r` at negative times:
the group law for all real times at points kept in the box, joint continuity backward in time
over `[0, 1]`, and that the time-`(-s)` maps keep both axes. These are all consequences of
`Φ` being a flow on the box over the times `[-1, 1]` (`SymplecticGeometry.IsBoxLocalFlow`), and
this file bundles that structure with the box estimates.

## Main definitions

* `SymplecticGeometry.IsBoxFlow Φ r`: `Φ` is a flow on the box over the times `[-1, 1]` and its
  time-`s` maps, `0 < s ≤ 1`, have the box estimates for some slope bound.

## Main results

* `SymplecticGeometry.IsBoxLocalFlow.mapsTo_closure`: a time-`t` map, `t ∈ [-1, 1]`, that maps a
  subset of the box into a closed set maps its closure there too.
* `SymplecticGeometry.IsBoxLocalFlow.forall_apply_neg_mem_of_forall_mem_ball`: a backward orbit
  over `[0, v]`, `v ≤ 1`, that is in the open box at each time it is in the box stays in the box.
* `SymplecticGeometry.IsBoxFlow.snd_apply_eq_zero`,
  `SymplecticGeometry.IsBoxFlow.fst_apply_eq_zero`,
  `SymplecticGeometry.IsBoxFlow.norm_snd_le_norm_snd_apply`,
  `SymplecticGeometry.IsBoxFlow.norm_snd_lt_norm_snd_apply`: the time-`s` maps, `0 < s ≤ 1`, keep
  both axes, do not decrease the unstable coordinate, and strictly increase it where it is
  nonzero, from the box estimates.
* `SymplecticGeometry.IsBoxFlow.apply_neg_mem_and_norm_snd_lt`: a short backward orbit from a
  nonzero point of the unstable axis in the box, its boundary included, stays in the box on that
  axis, with a strictly shorter unstable coordinate.
* `SymplecticGeometry.IsBoxFlow.eventually_forall_apply_neg_mem`: near a point of the unstable
  axis in the box, its boundary included, the backward orbits over `[0, v]`, `v ≤ 1`, of the
  points of the box stay in the box.
* `SymplecticGeometry.IsBoxFlow.forall_apply_neg_mem_and_eventually_apply_neg_mem`: over a fixed
  time `T ≥ 0`, the backward orbits of the points of the box near a point `(0, v₁)` of the unstable
  axis stay in the box and end near `Φ (-T) (0, v₁)`.
* `SymplecticGeometry.IsBoxFlow.mono`: a flow on a box is a flow on every smaller box.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace SymplecticGeometry

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedAddCommGroup Eᵤ]
  {Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ} {r : ℝ}

namespace IsBoxLocalFlow

/-- **The image of a closure under a time-`t` map of a flow on the box.** Let `Φ` be a flow on the
box of radius `r` over the times `[-1, 1]` and `t ∈ [-1, 1]`. If `Φ t` maps a subset `A` of the
box into a closed set `C`, it maps the closure of `A` into `C`, since `Φ t` is continuous on the
box. -/
theorem mapsTo_closure (hΦ : IsBoxLocalFlow Φ r) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    {A C : Set (Eₛ × Eᵤ)} (hA : A ⊆ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hC : IsClosed C) (h : MapsTo (Φ t) A C) : MapsTo (Φ t) (closure A) C := by
  have hsub : closure A ⊆ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    (isClosed_closedBall.prod isClosed_closedBall).closure_subset_iff.2 hA
  have hcont : ContinuousOn (Φ t) (closure A) :=
    hΦ.continuousOn.comp (by fun_prop) fun x hx ↦ mk_mem_prod ht (hsub hx)
  simpa only [hC.closure_eq] using h.closure_of_continuousOn hcont

/-- **A backward orbit that is in the open box whenever it is in the box stays in the box.** Let
`Φ` be a flow on the box of radius `r` over the times `[-1, 1]`, `z` a point of the box and
`v ≤ 1`. If, for every `s ∈ [0, v]`, `Φ (-s) z` lies in the open box `‖x‖ < r`, `‖y‖ < r` as soon
as it lies in the closed box, then `Φ (-s) z` lies in the closed box for every `s ∈ [0, v]`. -/
theorem forall_apply_neg_mem_of_forall_mem_ball (hΦ : IsBoxLocalFlow Φ r) {z : Eₛ × Eᵤ}
    (hz : z ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) {v : ℝ} (hv : v ≤ 1)
    (hopen : ∀ s ∈ Icc 0 v, Φ (-s) z ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r →
      Φ (-s) z ∈ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r) :
    ∀ s ∈ Icc 0 v, Φ (-s) z ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := by
  set K := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  have hv1 : Icc 0 v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hv
  have hcl : IsClosed ((fun s ↦ Φ (-s) z) ⁻¹' K ∩ Icc 0 v) := by
    rw [inter_comm]
    exact ((hΦ.continuousOn_apply_neg hz).mono hv1).preimage_isClosed_of_isClosed
      isClosed_Icc (isClosed_closedBall.prod isClosed_closedBall)
  intro s hs
  refine mem_preimage.1 (hcl.Icc_subset_of_forall_mem_nhdsWithin
    (by simpa [hΦ.map_zero z hz] using hz) (fun u ⟨huK, hu0, huv⟩ ↦ ?_) hs)
  -- Near a time at which the orbit is in the box, it stays in the open box.
  have hev := (hΦ.continuousOn_apply_neg hz u ⟨hu0, huv.le.trans hv⟩).preimage_mem_nhdsWithin
    ((isOpen_ball.prod isOpen_ball).mem_nhds (hopen u ⟨hu0, huv.le⟩ huK))
  rw [← nhdsWithin_Ioo_eq_nhdsGT huv]
  filter_upwards [nhdsWithin_mono _ (Ioo_subset_Icc_self.trans (Icc_subset_Icc hu0 hv)) hev]
    with w hw
  exact ⟨ball_subset_closedBall hw.1, ball_subset_closedBall hw.2⟩

end IsBoxLocalFlow

variable [NormedSpace ℝ Eᵤ]

/-- **A flow on the box, forward and backward in time.** `Φ` is a flow on the box `‖x‖ ≤ r`,
`‖y‖ ≤ r` over the times `[-1, 1]` (`SymplecticGeometry.IsBoxLocalFlow`), and its time-`s` maps,
`0 < s ≤ 1`, have the box estimates for some slope bound (`SymplecticGeometry.FlowBoxEstimates`).
-/
structure IsBoxFlow (Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ) (r : ℝ) : Prop extends IsBoxLocalFlow Φ r where
  /-- The time-`s` maps, `0 < s ≤ 1`, have the box estimates for some slope bound. -/
  exists_flowBoxEstimates : ∃ S : ℝ≥0, FlowBoxEstimates Φ r S

namespace IsBoxFlow

/-- The time-`s` maps of a flow on the box, `0 < s ≤ 1`, keep the stable axis `y = 0`. -/
theorem snd_apply_eq_zero (hΦ : IsBoxFlow Φ r) :
    ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      q.2 = 0 → (Φ s q).2 = 0 :=
  hΦ.exists_flowBoxEstimates.choose_spec.flowConeEstimates.snd_apply_eq_zero

/-- The time-`s` maps of a flow on the box, `0 < s ≤ 1`, keep the unstable axis `x = 0`. -/
theorem fst_apply_eq_zero (hΦ : IsBoxFlow Φ r) :
    ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      q.1 = 0 → (Φ s q).1 = 0 :=
  hΦ.exists_flowBoxEstimates.choose_spec.flowConeEstimates.fst_apply_eq_zero

/-- The time-`s` maps of a flow on the box, `0 < s ≤ 1`, do not decrease the norm of the
unstable coordinate. -/
theorem norm_snd_le_norm_snd_apply [CompleteSpace Eᵤ] (hΦ : IsBoxFlow Φ r) :
    ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ‖q.2‖ ≤ ‖(Φ s q).2‖ :=
  hΦ.exists_flowBoxEstimates.choose_spec.flowConeEstimates.norm_snd_le_norm_snd_apply

/-- The time-`s` maps of a flow on the box, `0 < s ≤ 1`, strictly increase the norm of a nonzero
unstable coordinate. -/
theorem norm_snd_lt_norm_snd_apply [CompleteSpace Eᵤ] (hΦ : IsBoxFlow Φ r) :
    ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      q.2 ≠ 0 → ‖q.2‖ < ‖(Φ s q).2‖ :=
  hΦ.exists_flowBoxEstimates.choose_spec.norm_snd_lt_norm_snd_apply

/-- A flow on a box is a flow on every smaller box. -/
theorem mono {r' : ℝ} (hΦ : IsBoxFlow Φ r) (hr : r' ≤ r) : IsBoxFlow Φ r' :=
  ⟨hΦ.toIsBoxLocalFlow.mono hr, hΦ.exists_flowBoxEstimates.imp fun _ h ↦ h.mono hr⟩

/-- **Backward from the unstable axis, the unstable coordinate gets shorter.** Let `Φ` be a flow
on the box of radius `r` (`SymplecticGeometry.IsBoxFlow`), and let `y ≠ 0` with `‖y‖ ≤ r`, so
that `(0, y)` may lie on the boundary of the box. For `0 < s ≤ 1`, the point `Φ (-s) (0, y)` lies
in the box, on the unstable axis, and its unstable coordinate has norm `< ‖y‖`. -/
theorem apply_neg_mem_and_norm_snd_lt [CompleteSpace Eᵤ] (hΦ : IsBoxFlow Φ r) {y : Eᵤ}
    (hy : ‖y‖ ≤ r) (hy0 : y ≠ 0) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    Φ (-s) (0, y) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r ∧
      (Φ (-s) (0, y)).1 = 0 ∧ ‖(Φ (-s) (0, y)).2‖ < ‖y‖ := by
  have hy' : ((0 : Eₛ), y) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    ⟨mem_closedBall_self ((norm_nonneg y).trans hy), mem_closedBall_zero_iff.2 hy⟩
  obtain ⟨hK, hfst, -⟩ := forall_flow_neg_mem_of_fst_eq_zero hΦ.toIsBoxLocalFlow
    (fun v hv x hx _ ↦ hΦ.norm_snd_le_norm_snd_apply v hv x hx) (x := (0, y)) rfl hy s hs.1.le
  refine ⟨hK, hfst, ?_⟩
  -- The time-`s` map carries `Φ (-s) (0, y)` back to `(0, y)`, and strictly expands its
  -- unstable coordinate, which is nonzero since the time-`s` map keeps the stable axis.
  have hback := hΦ.apply_apply_neg s hy' hK
  have h0 : (Φ (-s) (0, y)).2 ≠ 0 := fun h0 ↦ hy0 (by
    simpa [hback] using hΦ.snd_apply_eq_zero s hs _ hK h0)
  simpa [hback] using hΦ.norm_snd_lt_norm_snd_apply s hs _ hK h0

/-- **Short backward orbits near the unstable axis stay in the box.** Let `Φ` be a flow on the
box of radius `r` (`SymplecticGeometry.IsBoxFlow`), let `p` be a point of the box on the unstable
axis, its boundary `‖p.2‖ = r` allowed, and let `0 ≤ v ≤ 1`. Then every point `z` of the box near
enough to `p` has its backward orbit `Φ (-s) z`, `s ∈ [0, v]`, in the box. -/
theorem eventually_forall_apply_neg_mem [CompleteSpace Eᵤ] (hΦ : IsBoxFlow Φ r)
    {p : Eₛ × Eᵤ} (hp : p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) (hp0 : p.1 = 0)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ z in 𝓝 p, z ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r →
      ∀ s ∈ Icc 0 v, Φ (-s) z ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := by
  set K := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  have hKc : IsClosed K := isClosed_closedBall.prod isClosed_closedBall
  have hexp : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, x.1 = 0 → ‖x.2‖ ≤ ‖(Φ s x).2‖ :=
    fun s hs x hx _ ↦ hΦ.norm_snd_le_norm_snd_apply s hs x hx
  rcases le_or_gt r 0 with hr | hr
  · -- On a box of radius `r ≤ 0`, every point lies on the unstable axis.
    refine Eventually.of_forall fun z hz s hs ↦
      (forall_flow_neg_mem_of_fst_eq_zero hΦ.toIsBoxLocalFlow hexp ?_ ?_ s hs.1).1
    · exact norm_le_zero_iff.1 ((mem_closedBall_zero_iff.1 hz.1).trans hr)
    · exact mem_closedBall_zero_iff.1 hz.2
  have hv1 : Icc 0 v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hv.2
  -- The backward orbit of `p` stays on the unstable axis; by continuity and compactness of
  -- `[0, v]`, the backward orbits of the points of the box near `p` keep a stable coordinate of
  -- norm `< r` over `[0, v]`.
  have hloc : ∀ s ∈ Icc 0 v, ∀ᶠ q : (Eₛ × Eᵤ) × ℝ in 𝓝 (p, s),
      q.2 ∈ Icc (0 : ℝ) 1 → q.1 ∈ K → ‖(Φ (-q.2) q.1).1‖ < r := by
    intro s hs
    have h0 : (Φ (-s) p).1 = 0 :=
      (forall_flow_neg_mem_of_fst_eq_zero hΦ.toIsBoxLocalFlow hexp hp0
        (mem_closedBall_zero_iff.1 hp.2) s hs.1).2.1
    have hmem : {q : Eₛ × Eᵤ | ‖q.1‖ < r} ∈ 𝓝 (Φ (-s) p) :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds
        (by simpa [h0] using hr)
    have h := mem_nhdsWithin_iff_eventually.1
      (hΦ.continuousOn_neg (s, p) ⟨hv1 hs, hp⟩ hmem)
    exact ((continuous_swap.tendsto (p, s)).eventually h).mono
      fun q hq h1 h2 ↦ hq ⟨h1, h2⟩
  obtain ⟨N, hN, hNo, hpN⟩ := _root_.eventually_nhds_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := v)).eventually_forall_of_forall_eventually
      (P := fun z s ↦ s ∈ Icc (0 : ℝ) 1 → z ∈ K → ‖(Φ (-s) z).1‖ < r) hloc)
  refine _root_.eventually_nhds_iff.2 ⟨N, fun z hz hzK ↦ ?_, hNo, hpN⟩
  -- First the points `z` of `N` with `‖z.2‖ < r`: along their backward orbit in the box the
  -- unstable coordinate does not grow, so the orbit stays in the open box over `[0, v]`.
  have hint : ∀ z ∈ N ∩ closedBall (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r,
      ∀ s ∈ Icc 0 v, Φ (-s) z ∈ K := by
    rintro z ⟨hzN, hz1, hz2⟩
    have hzK : z ∈ K := ⟨hz1, ball_subset_closedBall hz2⟩
    refine hΦ.forall_apply_neg_mem_of_forall_mem_ball hzK hv.2 fun s hs hsK ↦
      ⟨mem_ball_zero_iff.2 (hN z hzN s hs (hv1 hs) hzK), mem_ball_zero_iff.2 ?_⟩
    refine lt_of_le_of_lt ?_ (mem_ball_zero_iff.1 hz2)
    rcases hs.1.eq_or_lt with h | h
    · simp [← h, hΦ.map_zero z hzK]
    · simpa [hΦ.apply_apply_neg s hzK hsK] using
        hΦ.norm_snd_le_norm_snd_apply s ⟨h, (hv1 hs).2⟩ _ hsK
  -- Then the boundary `‖z.2‖ = r`: `z` lies in the closure of the points of `N` treated above.
  intro s hs
  have hclos : closure (closedBall (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r) = K := by
    rw [closure_prod_eq, closure_closedBall, closure_ball 0 hr.ne']
  exact hΦ.mapsTo_closure ⟨by linarith [hs.2, hv.2], by linarith [hs.1]⟩
    (inter_subset_right.trans (prod_mono subset_rfl ball_subset_closedBall)) hKc
    (fun x hx ↦ hint x hx s hs) (hNo.inter_closure ⟨hz, hclos ▸ hzK⟩)

/-- **Backward orbits from near a point of the unstable axis follow its backward orbit.** Let `Φ`
be a flow on the box of radius `r` (`SymplecticGeometry.IsBoxFlow`), let `‖v₁‖ ≤ r`, so that
`(0, v₁)` may lie on the boundary of the box, let `T ≥ 0`, and let `U` be a neighbourhood of
`Φ (-T) (0, v₁)`. Then
* the backward orbit `Φ (-u) (0, v₁)`, `u ∈ [0, T]`, lies in the box, on the unstable axis;
* every point `z` of the box near enough to `(0, v₁)` has its backward orbit `Φ (-u) z`,
  `u ∈ [0, T]`, in the box and `Φ (-T) z ∈ U`; the forward orbit of `Φ (-T) z` over `[0, T]`
  lies in the box, and `Φ T (Φ (-T) z) = z`. -/
theorem forall_apply_neg_mem_and_eventually_apply_neg_mem [CompleteSpace Eᵤ]
    (hΦ : IsBoxFlow Φ r) {v₁ : Eᵤ} (hv₁ : ‖v₁‖ ≤ r) {T : ℝ} (hT : 0 ≤ T)
    {U : Set (Eₛ × Eᵤ)} (hU : U ∈ 𝓝 (Φ (-T) (0, v₁))) :
    (∀ u ∈ Icc 0 T, Φ (-u) (0, v₁) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r ∧
      (Φ (-u) (0, v₁)).1 = 0) ∧
    ∀ᶠ z in 𝓝 ((0 : Eₛ), v₁), z ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r →
      (∀ u ∈ Icc 0 T, Φ (-u) z ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      Φ (-T) z ∈ U ∧
      (∀ u ∈ Icc 0 T, Φ u (Φ (-T) z) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      Φ T (Φ (-T) z) = z := by
  set K := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  have hx : ((0 : Eₛ), v₁) ∈ K :=
    ⟨mem_closedBall_self ((norm_nonneg v₁).trans hv₁), mem_closedBall_zero_iff.2 hv₁⟩
  have haxis := forall_flow_neg_mem_of_fst_eq_zero hΦ.toIsBoxLocalFlow
    (fun s hs x hx _ ↦ hΦ.norm_snd_le_norm_snd_apply s hs x hx) (x := (0, v₁)) rfl hv₁
  refine ⟨fun u hu ↦ ⟨(haxis u hu.1).1, (haxis u hu.1).2.1⟩, ?_⟩
  have : (𝓝[K] ((0 : Eₛ), v₁)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hx)
  -- Once the backward segments over `[0, u]` from near `(0, v₁)` lie in the box, `Φ (-u)` is
  -- continuous within the box at `(0, v₁)`.
  have htend : ∀ u, 0 ≤ u → (∀ᶠ z in 𝓝[K] ((0 : Eₛ), v₁), ∀ u' ∈ Icc 0 u, Φ (-u') z ∈ K) →
      Tendsto (Φ (-u)) (𝓝[K] ((0 : Eₛ), v₁)) (𝓝 (Φ (-u) (0, v₁))) := fun u hu hP ↦
    (hΦ.toIsBoxLocalFlow.isBoxSemiflow_neg.tendsto_flow_of_forall_flow_mem hΦ.continuousOn_neg
      (U := 𝓝[K] ((0 : Eₛ), v₁)) (τ := fun _ ↦ u) (x := id) tendsto_const_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds)
      self_mem_nhdsWithin (hP.mono fun _ hz ↦ ⟨hu, hz⟩)).2
  -- By steps of length at most one: for every `u ∈ [0, T]`, the points of the box near
  -- `(0, v₁)` have their backward orbit over `[0, u]` in the box.
  have key : ∀ u ∈ Icc 0 T, ∀ᶠ z in 𝓝[K] ((0 : Eₛ), v₁), ∀ u' ∈ Icc 0 u, Φ (-u') z ∈ K := by
    refine SymplecticGeometry.forall_mem_Icc_of_step one_pos ?_ fun u hu v hv _ hP ↦ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hzK u' hu'
      rw [le_antisymm hu'.2 hu'.1, neg_zero, hΦ.map_zero z hzK]
      exact hzK
    -- One more step of length `v ≤ 1` backward from `Φ (-u) (0, v₁)`.
    filter_upwards [self_mem_nhdsWithin, hP, (htend u hu hP).eventually
      (hΦ.eventually_forall_apply_neg_mem (haxis u hu).1 (haxis u hu).2.1 ⟨hv.1.le, hv.2⟩)]
      with z hzK hzu hzs u' hu'
    have huK := hzu u ⟨hu, le_rfl⟩
    rcases le_total u' u with h | h
    · exact hzu u' ⟨hu'.1, h⟩
    · rw [show u' = (u' - u) + u by ring, neg_add, hΦ.map_add _ (-u) z hzK huK]
      exact hzs huK _ ⟨by linarith, by linarith [hu'.2]⟩
  have hTT := key T ⟨hT, le_rfl⟩
  filter_upwards [eventually_nhdsWithin_iff.1 (hTT.and ((htend T hT hTT).eventually hU))]
    with z hz hzK
  obtain ⟨hback, hzU⟩ := hz hzK
  obtain ⟨hseg, hret, -⟩ := forall_flow_mem_and_flow_neg_flow_eq_of_forall_flow_mem
    (hΦ.map_zero z hzK) (fun a b ↦ hΦ.map_add a b z hzK) (neg_nonpos.2 hT)
    fun u hu ↦ by simpa only [neg_neg] using hback (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [neg_neg] at hseg hret
  exact ⟨hback, hzU, hseg, hret⟩

end IsBoxFlow

end SymplecticGeometry

end
