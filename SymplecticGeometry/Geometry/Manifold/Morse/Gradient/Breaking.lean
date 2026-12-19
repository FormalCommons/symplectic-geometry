/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientMorseSmale
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Dynamics.Flow.Breaking
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike.Flow

/-!
# Breaking and sequential compactness of negative gradient trajectories

Let `M` be a compact boundaryless manifold, `g` any smooth Riemannian metric on `M` and `f` a `C²`
function, with its negative gradient flow `SymplecticGeometry.negGradientFlow g hf`. This file
shows that trajectories of this flow converge, up to time shifts and a subsequence, to broken
trajectories. No adaptedness of `g` to Morse charts and no Morse–Smale condition is assumed: the
function `f` is a Lyapunov function for the flow, and the critical points at which trajectories
break are assumed isolated (for sequential compactness, `f` has finitely many critical points).

The breaking step is Tau Ceti's `Flow.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet`,
for any flow on a pseudometric space, applied in a metric compatible with the topology of `M` on a
closed ball about the critical point that contains no other critical point. Its trapping
hypotheses hold since a negative gradient trajectory trapped in a compact set with finitely many
critical points converges to one of them
(`TauCeti.exists_tendsto_maximalIntegralCurve_neg_mgradient`).

## Main declarations

* `SymplecticGeometry.exists_mem_stableSet_negGradientFlow_of_forall_mem` and
  `SymplecticGeometry.exists_mem_unstableSet_negGradientFlow_of_forall_mem`: a trajectory trapped,
  in forward (respectively backward) time, in a closed set with finitely many critical points
  converges to one of them.
* `SymplecticGeometry.mem_criticalPoints_of_forall_apply_negGradientFlow_eq`: a point along whose
  orbit `f` is constant is critical.
* `SymplecticGeometry.lt_of_mem_unstableSet_inter_stableSet_negGradientFlow`: along a trajectory
  between two distinct points, `f` drops strictly.
* `SymplecticGeometry.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet_negGradientFlow` and
  its time reversal
  `SymplecticGeometry.exists_tendsto_mem_stableSet_of_tendsto_mem_unstableSet_negGradientFlow`:
  a sequence converging into the stable set of an isolated critical point `x` from outside it has
  orbit points, at times tending to `+∞`, converging to a point of the unstable set of `x` other
  than `x`, and dually.
* `SymplecticGeometry.exists_subseq_tendsto_broken_negGradientFlow`: when `f` has finitely many
  critical points (for instance a Morse function, `TauCeti.IsMorse.finite_criticalPoints`), every
  sequence of points on trajectories from `p` to `r` converges, after a subsequence and ordered
  time shifts, to a broken trajectory from `p` to `r` along critical points of strictly decreasing
  value of `f`.

The proofs of the breaking theorems and of the sequential compactness adapt those of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet`,
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_subseq_tendsto_broken_of_tendsto_mem_stableSet`
and `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_subseq_tendsto_broken` from an adapted
pseudo-gradient to the negative gradient for any metric. Where those take the strict decrease of
the Morse index along trajectories from the Morse–Smale condition, the chains here are ordered by
the strict decrease of `f`, which needs no transversality, and the induction runs over the number
of critical points below a given value.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3
  (compactness of spaces of trajectories).
-/

public section

open Bundle Filter Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-! ### Trapped trajectories and the strict decrease of `f` -/

/-- **A trapped forward trajectory converges to a critical point.** If the forward orbit of `w`
under the negative gradient flow stays in a closed set `K` containing only finitely many critical
points of `f`, it converges to one of them. -/
theorem exists_mem_stableSet_negGradientFlow_of_forall_mem (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {K : Set M} (hK : IsClosed K) (hfin : (criticalPoints 𝓘(ℝ, E) f ∩ K).Finite) {w : M}
    (hw : ∀ t, 0 ≤ t → negGradientFlow g hf t w ∈ K) :
    ∃ p ∈ criticalPoints 𝓘(ℝ, E) f ∩ K, w ∈ (negGradientFlow g hf).stableSet p := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hmem : MapsTo (maximalIntegralCurve (-mgradient 𝓘(ℝ, E) f) w)
      (maximalIntegralCurveInterval (-mgradient 𝓘(ℝ, E) f) w ∩ Ici 0) K := fun t ht ↦ by
    simpa only [negGradientFlow_apply] using hw t ht.2
  obtain ⟨p, hp, hlim⟩ :=
    exists_tendsto_maximalIntegralCurve_neg_mgradient hK.isCompact hmem hf hfin
  exact ⟨p, hp, Flow.mem_stableSet.2 (by simpa only [negGradientFlow_apply] using hlim)⟩

/-- **A trapped backward trajectory converges to a critical point.** If the backward orbit of `w`
under the negative gradient flow stays in a closed set `K` containing only finitely many critical
points of `f`, it converges in backward time to one of them. -/
theorem exists_mem_unstableSet_negGradientFlow_of_forall_mem (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {K : Set M} (hK : IsClosed K) (hfin : (criticalPoints 𝓘(ℝ, E) f ∩ K).Finite) {w : M}
    (hw : ∀ t, t ≤ 0 → negGradientFlow g hf t w ∈ K) :
    ∃ p ∈ criticalPoints 𝓘(ℝ, E) f ∩ K, w ∈ (negGradientFlow g hf).unstableSet p := by
  -- The flow of `-f` is the flow of `f` run backwards.
  have hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (-f) := hf.neg
  have hrev := negGradientFlow_neg (g := g) hf hf'
  obtain ⟨p, hp, hpw⟩ := exists_mem_stableSet_negGradientFlow_of_forall_mem g hf' hK
    (by rwa [criticalPoints_neg]) (w := w) fun t ht ↦ by
      simpa only [hrev, Flow.reverse_apply] using hw (-t) (neg_nonpos.2 ht)
  rw [criticalPoints_neg] at hp
  rw [hrev, Flow.stableSet_reverse] at hpw
  exact ⟨p, hp, hpw⟩

/-- **A point along whose orbit `f` is constant is critical**, since `-∇f` is gradient-like for
`-f` (`SymplecticGeometry.isGradientLike_mgradient`). -/
theorem mem_criticalPoints_of_forall_apply_negGradientFlow_eq (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {y : M} (hy : ∀ t, f (negGradientFlow g hf t y) = f y) : y ∈ criticalPoints 𝓘(ℝ, E) f := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hX : IsGradientLike (-f) (-mgradient 𝓘(ℝ, E) f) :=
    (funext fun _ ↦ mgradient_neg : mgradient 𝓘(ℝ, E) (-f) = -mgradient 𝓘(ℝ, E) f) ▸
      isGradientLike_mgradient g (-f)
  rw [← criticalPoints_neg]
  exact hX.mem_criticalPoints_of_forall_flow_apply_eq (isMIntegralCurve_negGradientFlow g hf y)
    (hf.neg.mdifferentiableAt (by norm_num)) fun t ↦ by simp only [Pi.neg_apply, hy t]

/-- **A trajectory from a point back to itself is constant.** If the orbit of `y` converges to the
same point `x` in backward and in forward time, then `y = x`. -/
theorem eq_of_mem_unstableSet_inter_stableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x y : M}
    (hy : y ∈ (negGradientFlow g hf).unstableSet x ∩ (negGradientFlow g hf).stableSet x) :
    y = x := by
  set φ := negGradientFlow g hf
  have hc : Continuous f := hf.continuous
  have hval (t : ℝ) : f (φ t y) = f x :=
    le_antisymm
      (Flow.le_of_mem_unstableSet_of_antitone ((Flow.apply_mem_unstableSet_iff φ t).2 hy.1)
        hc.continuousAt (antitone_negGradientFlow g hf _))
      (Flow.le_of_mem_stableSet_of_antitone ((Flow.apply_mem_stableSet_iff φ t).2 hy.2)
        hc.continuousAt (antitone_negGradientFlow g hf _))
  have hcrit := mem_criticalPoints_of_forall_apply_negGradientFlow_eq g hf (y := y) fun t ↦ by
    rw [hval t, ← hval 0, Flow.map_zero_apply]
  have hlim := Flow.mem_stableSet.1 hy.2
  simp only [φ, negGradientFlow_eq_self g hf hcrit] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- **The function drops strictly along a trajectory between distinct points.** If the orbit of
`y` converges to `a` in backward time and to `b ≠ a` in forward time, then `f b < f a`. -/
theorem lt_of_mem_unstableSet_inter_stableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {a b y : M} (hab : a ≠ b)
    (hy : y ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) :
    f b < f a := by
  set φ := negGradientFlow g hf
  have hc : Continuous f := hf.continuous
  have hle_a (t : ℝ) : f (φ t y) ≤ f a :=
    Flow.le_of_mem_unstableSet_of_antitone ((Flow.apply_mem_unstableSet_iff φ t).2 hy.1)
      hc.continuousAt (antitone_negGradientFlow g hf _)
  have hle_b (t : ℝ) : f b ≤ f (φ t y) :=
    Flow.le_of_mem_stableSet_of_antitone ((Flow.apply_mem_stableSet_iff φ t).2 hy.2)
      hc.continuousAt (antitone_negGradientFlow g hf _)
  refine ((hle_b 0).trans (hle_a 0)).lt_of_ne fun hba ↦ ?_
  -- Otherwise `f` is constant along the orbit of `y`, so `y` is a rest point, and `a = y = b`.
  have hval (t : ℝ) : f (φ t y) = f a := le_antisymm (hle_a t) (hba ▸ hle_b t)
  have hcrit := mem_criticalPoints_of_forall_apply_negGradientFlow_eq g hf (y := y) fun t ↦ by
    rw [hval t, ← hval 0, Flow.map_zero_apply]
  have hfix (t : ℝ) : φ t y = y := negGradientFlow_eq_self g hf hcrit t
  have ha := Flow.mem_unstableSet.1 hy.1
  have hb := Flow.mem_stableSet.1 hy.2
  simp only [hfix] at ha hb
  exact hab ((tendsto_nhds_unique tendsto_const_nhds ha).symm.trans
    (tendsto_nhds_unique tendsto_const_nhds hb))

/-! ### Breaking at an isolated critical point -/

/-- For a metric compatible with the topology of `M`, an isolated critical point `x` is the centre
of a ball of positive radius `r` whose closed ball traps forward and backward orbits only in the
stable and the unstable set of `x`. -/
private theorem exists_trapping_radius (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x : M}
    (hx : ∀ᶠ y in 𝓝 x, y ∈ criticalPoints 𝓘(ℝ, E) f → y = x) :
    haveI := Manifold.metrizableSpace 𝓘(ℝ, E) M
    letI : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
    ∃ r > 0, (∀ w, (∀ t, 0 ≤ t → negGradientFlow g hf t w ∈ closedBall x r) →
        w ∈ (negGradientFlow g hf).stableSet x) ∧
      ∀ w, (∀ t, t ≤ 0 → negGradientFlow g hf t w ∈ closedBall x r) →
        w ∈ (negGradientFlow g hf).unstableSet x := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hx
  have hK : criticalPoints 𝓘(ℝ, E) f ∩ closedBall x (ε / 2) ⊆ {x} := fun y hy ↦
    hball (mem_ball.1 (closedBall_subset_ball (half_lt_self hε) hy.2)) hy.1
  refine ⟨ε / 2, half_pos hε, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨p, hp, hpw⟩ := exists_mem_stableSet_negGradientFlow_of_forall_mem g hf
      isClosed_closedBall ((finite_singleton x).subset hK) hw
    rwa [hK hp] at hpw
  · obtain ⟨p, hp, hpw⟩ := exists_mem_unstableSet_negGradientFlow_of_forall_mem g hf
      isClosed_closedBall ((finite_singleton x).subset hK) hw
    rwa [hK hp] at hpw

/-- **Sequences converging into a stable set break at its critical point.** Let `x` be an
isolated critical point of `f` (the critical points of a Morse function all are), and `u` a
sequence converging to a point `y` of the stable set of `x` for the negative gradient flow, with
infinitely many terms off that stable set. Then along indices `n k → ∞` and times `t k → +∞` the
points of the orbits of the `u (n k)` at times `t k` converge to a point of the unstable set of
`x` other than `x`. -/
theorem exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x : M}
    (hx : ∀ᶠ y in 𝓝 x, y ∈ criticalPoints 𝓘(ℝ, E) f → y = x) {y : M}
    (hy : y ∈ (negGradientFlow g hf).stableSet x) {u : ℕ → M} (hu : Tendsto u atTop (𝓝 y))
    (hux : ∃ᶠ n in atTop, u n ∉ (negGradientFlow g hf).stableSet x) :
    ∃ z ∈ (negGradientFlow g hf).unstableSet x, z ≠ x ∧ ∃ (n : ℕ → ℕ) (t : ℕ → ℝ),
      Tendsto n atTop atTop ∧ Tendsto t atTop atTop ∧
        Tendsto (fun k ↦ negGradientFlow g hf (t k) (u (n k))) atTop (𝓝 z) := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨r, hr, hfwd, hbwd⟩ := exists_trapping_radius g hf hx
  obtain ⟨z, hz, hzr, n, t, hn, ht, hlim⟩ :=
    Flow.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet hr isClosed_sphere.isCompact
      hfwd hbwd hy hu hux
  refine ⟨z, hz, fun h ↦ ?_, n, t, hn, ht, hlim⟩
  rw [h, dist_self] at hzr
  exact hr.ne hzr

/-- **Sequences converging into an unstable set break at its critical point.** The time reversal
of `SymplecticGeometry.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet_negGradientFlow`:
if `u` converges to a point of the unstable set of an isolated critical point `x`, with infinitely
many terms off it, then along indices `n k → ∞` and times `t k → -∞` the points of the orbits of
the `u (n k)` at times `t k` converge to a point of the stable set of `x` other than `x`. -/
theorem exists_tendsto_mem_stableSet_of_tendsto_mem_unstableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x : M}
    (hx : ∀ᶠ y in 𝓝 x, y ∈ criticalPoints 𝓘(ℝ, E) f → y = x) {y : M}
    (hy : y ∈ (negGradientFlow g hf).unstableSet x) {u : ℕ → M} (hu : Tendsto u atTop (𝓝 y))
    (hux : ∃ᶠ n in atTop, u n ∉ (negGradientFlow g hf).unstableSet x) :
    ∃ z ∈ (negGradientFlow g hf).stableSet x, z ≠ x ∧ ∃ (n : ℕ → ℕ) (t : ℕ → ℝ),
      Tendsto n atTop atTop ∧ Tendsto t atTop atBot ∧
        Tendsto (fun k ↦ negGradientFlow g hf (t k) (u (n k))) atTop (𝓝 z) := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨r, hr, hfwd, hbwd⟩ := exists_trapping_radius g hf hx
  obtain ⟨z, hz, hzr, n, t, hn, ht, hlim⟩ :=
    Flow.exists_tendsto_mem_stableSet_of_tendsto_mem_unstableSet hr isClosed_sphere.isCompact
      hfwd hbwd hy hu hux
  refine ⟨z, hz, fun h ↦ ?_, n, t, hn, ht, hlim⟩
  rw [h, dist_self] at hzr
  exact hr.ne hzr

/-! ### Sequential compactness -/

/-- **Forward broken limits.** Let `f` have finitely many critical points, and let `v` be a
sequence of points of the stable set of `r` for the negative gradient flow, converging to a point
`y` of the stable set of a critical point `b`. Then a subsequence of `v` converges, after time
shifts tending to `+∞`, to a trajectory broken along a chain of critical points
`b = x 0, x 1, …, x k = r` with strictly decreasing values of `f`. The component from `x i` to
`x (i + 1)` passes through `z i`, the limit of the points of the orbits of the subsequence at the
times `s i`, and `s i' - s i` tends to `+∞` whenever `i < i'`. -/
theorem exists_subseq_tendsto_broken_of_tendsto_mem_stableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hfin : (criticalPoints 𝓘(ℝ, E) f).Finite) {b r y : M}
    (hb : b ∈ criticalPoints 𝓘(ℝ, E) f) (hy : y ∈ (negGradientFlow g hf).stableSet b)
    {v : ℕ → M} (hv : Tendsto v atTop (𝓝 y))
    (hvr : ∀ j, v j ∈ (negGradientFlow g hf).stableSet r) :
    ∃ (k : ℕ) (x : Fin (k + 1) → M) (z : Fin k → M) (s : Fin k → ℕ → ℝ) (n : ℕ → ℕ),
      StrictMono n ∧ x 0 = b ∧ x (Fin.last k) = r ∧
      (∀ i, x i ∈ criticalPoints 𝓘(ℝ, E) f) ∧ StrictAnti (fun i ↦ f (x i)) ∧
      (∀ i, z i ∈ (negGradientFlow g hf).unstableSet (x i.castSucc) ∩
        (negGradientFlow g hf).stableSet (x i.succ)) ∧
      (∀ i, Tendsto (s i) atTop atTop) ∧
      (∀ i i', i < i' → Tendsto (fun j ↦ s i' j - s i j) atTop atTop) ∧
      ∀ i, Tendsto (fun j ↦ negGradientFlow g hf (s i j) (v (n j))) atTop (𝓝 (z i)) := by
  -- Break the limit at `b`, follow the outgoing orbit to the next critical point `b'`, with
  -- `f b' < f b`, and continue from there, by induction on the number of critical points below
  -- `f b`.
  induction hm : (criticalPoints 𝓘(ℝ, E) f ∩ {c | f c < f b}).ncard using Nat.strong_induction_on
    generalizing b y v with
  | _ m ih =>
    -- The critical points other than `b` form a closed set, so `b` is isolated.
    have hiso : ∀ᶠ y in 𝓝 b, y ∈ criticalPoints 𝓘(ℝ, E) f → y = b := by
      filter_upwards [(hfin.sdiff (t := {b})).isClosed.isOpen_compl.mem_nhds (by simp)]
        with y hy hyc
      by_contra hyb
      exact hy ⟨hyc, hyb⟩
    by_cases hbr : b = r
    · subst hbr
      exact ⟨0, fun _ ↦ b, Fin.elim0, Fin.elim0, id, strictMono_id, rfl, rfl, fun _ ↦ hb,
        fun i j hij ↦ (hij.ne (Subsingleton.elim (α := Fin 1) i j)).elim, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    obtain ⟨w, hwU, hwb, n₁, t, hn₁, ht, hlim⟩ :=
      exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet_negGradientFlow g hf
        hiso hy hv
        (Frequently.of_forall fun j ↦ (Flow.disjoint_stableSet hbr).notMem_of_mem_right (hvr j))
    obtain ⟨ψ, hψ, hn₁ψ⟩ := strictMono_subseq_of_tendsto_atTop hn₁
    obtain ⟨b', ⟨hb', -⟩, hwb'⟩ := exists_mem_stableSet_negGradientFlow_of_forall_mem g hf
      isClosed_univ (by simpa using hfin) (w := w) fun _ _ ↦ mem_univ _
    have hbb' : b ≠ b' := by
      rintro rfl
      exact hwb (eq_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf ⟨hwU, hwb'⟩)
    have hlt := lt_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hbb' ⟨hwU, hwb'⟩
    have hcard : (criticalPoints 𝓘(ℝ, E) f ∩ {c | f c < f b'}).ncard < m := by
      rw [← hm]
      refine ncard_lt_ncard ⟨fun c hc ↦ ⟨hc.1, hc.2.trans hlt⟩, fun h ↦ ?_⟩
        (hfin.subset inter_subset_left)
      exact lt_irrefl (f b') (by simpa using (h ⟨hb', hlt⟩).2)
    obtain ⟨k, x, z, s, n, hn, hx0, hxk, hxc, hxi, hz, hs, hss, hzlim⟩ :=
      ih _ hcard hb' hwb' (hlim.comp hψ.tendsto_atTop)
        (fun j ↦ Flow.isInvariant_stableSet _ r _ (hvr _)) rfl
    have hT : Tendsto (fun j ↦ t (ψ (n j))) atTop atTop :=
      ht.comp (hψ.tendsto_atTop.comp hn.tendsto_atTop)
    refine ⟨k + 1, Fin.cons b x, Fin.cons w z,
      Fin.cons (fun j ↦ t (ψ (n j))) (fun i j ↦ s i j + t (ψ (n j))), n₁ ∘ ψ ∘ n,
      hn₁ψ.comp hn, rfl, by rw [← Fin.succ_last, Fin.cons_succ, hxk],
      Fin.forall_fin_succ.2 ⟨hb, hxc⟩,
      ?_, Fin.forall_fin_succ.2 ⟨?_, fun i ↦ ?_⟩,
      Fin.forall_fin_succ.2 ⟨hT, fun i ↦ (hs i).atTop_add_atTop hT⟩, ?_,
      Fin.forall_fin_succ.2 ⟨(hlim.comp hψ.tendsto_atTop).comp hn.tendsto_atTop, fun i ↦ ?_⟩⟩
    · rw [Fin.strictAnti_iff_succ_lt] at hxi ⊢
      refine Fin.forall_fin_succ.2 ⟨by simpa [hx0] using hlt, fun i ↦ ?_⟩
      simpa [← Fin.succ_castSucc] using hxi i
    · simpa [hx0] using And.intro hwU hwb'
    · simpa [← Fin.succ_castSucc] using hz i
    · intro i i' hii'
      induction i' using Fin.cases with
      | zero => exact absurd hii' (Fin.not_lt_zero i)
      | succ i' =>
        induction i using Fin.cases with
        | zero => simpa using hs i'
        | succ i => simpa using hss i i' (Fin.succ_lt_succ_iff.1 hii')
    · simpa [Flow.map_add] using hzlim i

/-- **Sequential compactness of negative gradient trajectories, with broken limits.** Let `f` have
finitely many critical points (for instance, a Morse function on the compact manifold `M`), `p`
and `r` critical points and `u` a sequence of points on trajectories of the negative gradient flow
from `p` to `r`, for any metric `g`. Then a subsequence of `u` converges, after time shifts, to a
trajectory broken along a chain of critical points `p = x 0, x 1, …, x k = r` with strictly
decreasing values of `f`. The component from `x i` to `x (i + 1)` passes through `z i`, the limit
of the points of the orbits of the subsequence at the times `s i`, and `s i' - s i` tends to `+∞`
whenever `i < i'`.

Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_subseq_tendsto_broken` proves this
for an adapted Morse–Smale pseudo-gradient, with the Morse index strictly decreasing along the
chain; here neither adaptedness nor the Morse–Smale condition is assumed, and the chain is ordered
by the values of `f`. -/
theorem exists_subseq_tendsto_broken_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hfin : (criticalPoints 𝓘(ℝ, E) f).Finite) {p r : M} (hp : p ∈ criticalPoints 𝓘(ℝ, E) f)
    (u : ℕ → M)
    (hu : ∀ j, u j ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r) :
    ∃ (k : ℕ) (x : Fin (k + 1) → M) (z : Fin k → M) (s : Fin k → ℕ → ℝ) (n : ℕ → ℕ),
      StrictMono n ∧ x 0 = p ∧ x (Fin.last k) = r ∧
      (∀ i, x i ∈ criticalPoints 𝓘(ℝ, E) f) ∧ StrictAnti (fun i ↦ f (x i)) ∧
      (∀ i, z i ∈ (negGradientFlow g hf).unstableSet (x i.castSucc) ∩
        (negGradientFlow g hf).stableSet (x i.succ)) ∧
      (∀ i i', i < i' → Tendsto (fun j ↦ s i' j - s i j) atTop atTop) ∧
      ∀ i, Tendsto (fun j ↦ negGradientFlow g hf (s i j) (u (n j))) atTop (𝓝 (z i)) := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  -- Flow each `u j` backward until it lies in the `j`-th set of a countable basis at `p`. The
  -- resulting points converge to `p`, a point of the stable set of `p`, and break forward.
  obtain ⟨B, hB⟩ := (𝓝 p).exists_antitone_basis
  choose τ hτ using fun j ↦ ((Flow.mem_unstableSet.1 (hu j).1).eventually_mem (hB.mem j)).exists
  have hpp : p ∈ (negGradientFlow g hf).stableSet p := by
    simp only [Flow.mem_stableSet, negGradientFlow_eq_self g hf hp]
    exact tendsto_const_nhds
  obtain ⟨k, x, z, s, n, hn, hx0, hxk, hxc, hxi, hz, -, hss, hzlim⟩ :=
    exists_subseq_tendsto_broken_of_tendsto_mem_stableSet_negGradientFlow g hf hfin hp hpp
      (hB.tendsto hτ) fun j ↦ Flow.isInvariant_stableSet _ r _ (hu j).2
  refine ⟨k, x, z, fun i j ↦ s i j + τ (n j), n, hn, hx0, hxk, hxc, hxi, hz,
    fun i i' hii' ↦ ?_, fun i ↦ ?_⟩
  · simpa only [add_sub_add_right_eq_sub] using hss i i' hii'
  · simpa only [Flow.map_add] using hzlim i

end SymplecticGeometry

end
