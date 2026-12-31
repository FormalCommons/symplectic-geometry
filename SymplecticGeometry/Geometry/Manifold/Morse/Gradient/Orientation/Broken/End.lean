/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Level
import SymplecticGeometry.Dynamics.Flow.Stable

/-!
# Level points and transit times near a once-broken trajectory

Let `M` be a compact boundaryless manifold, `g` a smooth Riemannian metric on `M`, `f` a `C²`
function with isolated critical points, and `w₀` a point of the space
`Flow.brokenTrajectorySpace f c x y` of broken trajectories of the negative gradient flow from `x`
to `y`, on levels `c` dense in `Ioo (f y) (f x)`, that breaks once, at a critical point `r`: its
point on the level `f r` is `r`, and it passes through no other critical point with its value in
`Ioo (f y) (f x)`. Fix levels `b < f r < a` in `Ioo (f y) (f x)`.

This file brings the records of unbroken trajectories near `w₀` into the setting of
`Orientation/Broken/Level.lean` and `Orientation/Broken/Direction.lean`: points `yₙ` of
`W^u(x) ∩ W^s(y)` tending to a point `y₀` of `W^u(x) ∩ W^s(r)`, and times `Tₙ → ∞` along which the
flow carries `yₙ` to points `zₙ` tending to a point `z₀` of `W^u(r) ∩ W^s(y)`. Here `yₙ`, `zₙ`
are the points of the unbroken records on the levels `a` and `b`, `y₀`, `z₀` those of `w₀`, and
`Tₙ` the transit times from `a` to `b` (`Flow.brokenTrajectoryTransitTime`), which are finite,
while that of `w₀` is `∞`.

The results are stated along any filter `l` on which records `w n` of unbroken trajectories tend
to `w₀`, as Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.exists_tendsto_atTop_tendsto_flow_of_tendsto_morseTrajectoryPairs`
(`TauCeti/Geometry/Manifold/Morse/Boundary/Broken/End.lean`) states its counterpart for the pairs
of points on two levels of the trajectories of an adapted pseudo-gradient; sequences
(`l = atTop`) and the neighbourhood filter of `w₀` within the unbroken records are the two
cases of use. The proof here does not follow Tau Ceti's: the transit times are those of the
records themselves, and they tend to `∞` because the transit time is continuous as a function to
`[0, ∞]` (`SymplecticGeometry.continuousOn_brokenTrajectoryTransitTime_negGradientFlow`) and is
`∞` at `w₀`.

## Main results

In the namespace `SymplecticGeometry`:

* `brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet_inter_stableSet_of_lt`,
  `brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet_inter_stableSet_of_gt`: a broken
  trajectory through `r`, and through no other critical point with its value between `f r` and
  `f x`, resp. between `f y` and `f r`, has its point on a level above `f r` in
  `W^u(x) ∩ W^s(r)`, resp. on a level below `f r` in `W^u(r) ∩ W^s(y)`.
* `brokenTrajectoryTransitTime_negGradientFlow_ne_top_of_mem_trajectoryRecords`: the transit time
  of an unbroken trajectory between two levels in `Ioo (f y) (f x)` is finite.
* `tendsto_toReal_brokenTrajectoryTransitTime_negGradientFlow_atTop`: the transit times of
  unbroken trajectories tending to a broken trajectory through `r` tend to `∞`.
* `tendsto_brokenTrajectoryLevelPoint_negGradientFlow_and_transitTime`: the whole statement
  above, for unbroken trajectories tending to a once-broken trajectory.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
-/

public section

open Filter Set TauCeti Topology
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {ι : Type*} {c : ι → ℝ} {x y r : M}
  {w : c ⁻¹' Ioo (f y) (f x) → M} {a b : ℝ}

/-- **Above its break at `r`, a broken trajectory of the negative gradient flow runs from its start
into `r`.** Let `w` be in the space of broken trajectories from `x` to `y` on levels `c` dense
between `f y` and `f x`, with point `r` on the level `f r`, where `r` is a critical point of `f`,
and passing through no critical point with its value in `Ioo (f r) (f x)`. Then the point of `w`
on a level `a ∈ (f r, f x)` lies in `W^u(x) ∩ W^s(r)`. -/
theorem brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet_inter_stableSet_of_lt
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
    (hwr : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f r) = r)
    (hrc : r ∈ criticalPoints 𝓘(ℝ, E) f) (hry : f y ≤ f r) (ha : a ∈ Ioo (f r) (f x))
    (hnone : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q) = q → f q ∉ Ioo (f r) (f x)) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a ∈
      (negGradientFlow g hf).unstableSet x ∩ (negGradientFlow g hf).stableSet r := by
  have ha' : a ∈ Icc (f y) (f x) := ⟨hry.trans ha.1.le, ha.2.le⟩
  refine ⟨brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet g hf hdense hw
    (Flow.brokenTrajectoryLevelPoint_of_apply_le le_rfl)
    (mem_criticalPoints_left_of_mem_brokenTrajectoryRecords_negGradientFlow g hf
      (Flow.mem_brokenTrajectorySpace.1 hw).2) ha' ha.2 fun q hq hwq hqa ↦
      hnone q hq hwq ⟨ha.1.trans_le hqa.1, hqa.2⟩,
    brokenTrajectoryLevelPoint_negGradientFlow_mem_stableSet g hf hdense hw hwr hrc ha' ha.1
      fun q hq hwq hqa ↦ hnone q hq hwq ⟨hqa.1, hqa.2.trans_lt ha.2⟩⟩

/-- **Below its break at `r`, a broken trajectory of the negative gradient flow runs from `r` to its
end.** Let `w` be in the space of broken trajectories from `x` to `y` on levels `c` dense between
`f y` and `f x`, with point `r` on the level `f r`, where `r` is a critical point of `f`, and
passing through no critical point with its value in `Ioo (f y) (f r)`. Then the point of `w` on a
level `b ∈ (f y, f r)` lies in `W^u(r) ∩ W^s(y)`. -/
theorem brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet_inter_stableSet_of_gt
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
    (hwr : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f r) = r)
    (hrc : r ∈ criticalPoints 𝓘(ℝ, E) f) (hrx : f r ≤ f x) (hb : b ∈ Ioo (f y) (f r))
    (hnone : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q) = q → f q ∉ Ioo (f y) (f r)) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w b ∈
      (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet y := by
  have hw' := (Flow.mem_brokenTrajectorySpace.1 hw).2
  have hb' : b ∈ Icc (f y) (f x) := ⟨hb.1.le, hb.2.le.trans hrx⟩
  refine ⟨brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet g hf hdense hw hwr hrc hb'
      hb.2 fun q hq hwq hqb ↦ hnone q hq hwq ⟨hb.1.trans_le hqb.1, hqb.2⟩,
    brokenTrajectoryLevelPoint_negGradientFlow_mem_stableSet g hf hdense hw
      (Flow.brokenTrajectoryLevelPoint_of_le_apply (hf.continuous (n := 2))
        (fun _ ↦ strictAnti_negGradientFlow g hf) hw' le_rfl)
      (mem_criticalPoints_right_of_mem_brokenTrajectoryRecords_negGradientFlow g hf hw') hb' hb.1
      fun q hq hwq hqb ↦ hnone q hq hwq ⟨hqb.1, hqb.2.trans_lt hb.2⟩⟩

/-- **The transit time of an unbroken trajectory of the negative gradient flow is finite.** Let `w`
record a trajectory of the negative gradient flow from `x` to `y ≠ x` on levels `c` dense between
`f y` and `f x`. For levels `b < a` in `Ioo (f y) (f x)`, the transit time of `w` from the level
`a` to the level `b` is finite. -/
theorem brokenTrajectoryTransitTime_negGradientFlow_ne_top_of_mem_trajectoryRecords
    (hdense : Ioo (f y) (f x) ⊆ closure (range c)) (hxy : x ≠ y)
    (hw : w ∈ (negGradientFlow g hf).trajectoryRecords f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c))
    (ha : a ∈ Ioo (f y) (f x)) (hb : b ∈ Ioo (f y) (f x)) (hba : b < a) :
    (negGradientFlow g hf).brokenTrajectoryTransitTime f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a b ≠ ⊤ := by
  refine brokenTrajectoryTransitTime_negGradientFlow_ne_top g hf hdense
    (trajectoryRecords_negGradientFlow_subset_brokenTrajectorySpace g hf hxy hw)
    (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hba fun q hq hwq hqba ↦ ?_
  -- A critical point on the trajectory from `x` to `y` would be a rest point in
  -- `W^u(x) ∩ W^s(y)`, which forces `x = y`.
  have hm := brokenTrajectoryLevelPoint_negGradientFlow_mem_of_mem_trajectoryRecords g hf hdense
    hxy hw ⟨hb.1.trans_le hqba.1, hqba.2.trans_lt ha.2⟩
  rw [hwq] at hm
  exact hxy (Flow.eq_of_mem_unstableSet_inter_stableSet_of_forall_eq
    ((forall_negGradientFlow_eq_self_iff g hf).2 hq) hm)

/-- **Near a broken trajectory of the negative gradient flow through a critical point, the transit
times of unbroken trajectories tend to `∞`.** Let the critical points of `f` be isolated, `w₀` in
the space of broken trajectories from `x` to `y` on levels `c` dense between `f y` and `f x`, `r`
a critical point of `f` such that the point of `w₀` on the level `f r` is `r`, and `b < f r < a`
levels in `Ioo (f y) (f x)` such that every critical point through which `w₀` passes with its
value in `[b, a]` has the value `f r`. If records `w n` of unbroken trajectories from `x` to `y`
tend to `w₀` along a filter `l`, then their transit times from the level `a` to the level `b`,
which are finite, tend to `∞` as real numbers. -/
theorem tendsto_toReal_brokenTrajectoryTransitTime_negGradientFlow_atTop
    {w₀ : c ⁻¹' Ioo (f y) (f x) → M}
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw₀ : w₀ ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
    (hr₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f r) = r)
    (hrc : r ∈ criticalPoints 𝓘(ℝ, E) f) (ha : a ∈ Ioo (f y) (f x)) (hb : b ∈ Ioo (f y) (f x))
    (hr : f r ∈ Ioo b a)
    (honly : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f q) = q →
        f q ∈ Icc b a → f q = f r)
    {α : Type*} {l : Filter α} {w : α → c ⁻¹' Ioo (f y) (f x) → M} (hw : Tendsto w l (𝓝 w₀))
    (hwR : ∀ᶠ n in l, w n ∈ (negGradientFlow g hf).trajectoryRecords f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c)) :
    Tendsto (fun n ↦ ((negGradientFlow g hf).brokenTrajectoryTransitTime f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) (w n) a b).toReal) l atTop := by
  have hxy : x ≠ y := (Flow.mem_brokenTrajectorySpace.1 hw₀).1
  have hba : b < a := hr.1.trans hr.2
  have hwS : Tendsto w l (𝓝[(negGradientFlow g hf).brokenTrajectorySpace f c x y] w₀) :=
    tendsto_nhdsWithin_iff.2
      ⟨hw, hwR.mono fun _ ↦
        (trajectoryRecords_negGradientFlow_subset_brokenTrajectorySpace g hf hxy ·)⟩
  -- The transit time is continuous to `[0, ∞]` and is `∞` at `w₀`.
  have htop := (brokenTrajectoryTransitTime_negGradientFlow_eq_top_iff g hf hdense hw₀
    (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hr honly).2 (hr₀.symm ▸ hrc)
  have hT := (continuousOn_brokenTrajectoryTransitTime_negGradientFlow g hf hisol hdense
    (Ioo_subset_Icc_self ha) hba w₀ hw₀).tendsto.comp hwS
  rw [htop] at hT
  -- Off `∞`, the real transit times are read back through `ENNReal.ofReal`.
  refine ENNReal.tendsto_ofReal_nhds_top.1 (hT.congr' (hwR.mono fun n hn ↦ ?_))
  exact (ENNReal.ofReal_toReal
    (brokenTrajectoryTransitTime_negGradientFlow_ne_top_of_mem_trajectoryRecords g hf hdense hxy
      hn ha hb hba)).symm

/-- **Unbroken trajectories of the negative gradient flow near a once-broken trajectory.** Let the
critical points of `f` be isolated, and `w₀` in the space of broken trajectories from `x` to `y`
on levels `c` dense between `f y` and `f x`, broken once, at a critical point `r`: the point of
`w₀` on the level `f r` is `r`, and every critical point through which `w₀` passes with its value
in `Ioo (f y) (f x)` is `r`. Let `b < f r < a` be levels with `f y < b` and `a < f x`, and let
records `w n` of unbroken trajectories from `x` to `y` tend to `w₀` along a filter `l`. Write
`y n`, `z n` for the points of `w n` on the levels `a` and `b`, `y₀`, `z₀` for those of `w₀`, and
`T n` for the transit time of `w n` from the level `a` to the level `b`. Then

* `y₀ ∈ W^u(x) ∩ W^s(r)`, `z₀ ∈ W^u(r) ∩ W^s(y)`, and the transit time of `w₀` from the level
  `a` to the level `b` is `∞`;
* `y n → y₀`, `z n → z₀` and `T n → ∞` (as a real number);
* eventually, `y n ∈ W^u(x) ∩ W^s(y)`, `T n` is finite and the flow carries `y n` in the time
  `T n` to `z n`. -/
theorem tendsto_brokenTrajectoryLevelPoint_negGradientFlow_and_transitTime
    {w₀ : c ⁻¹' Ioo (f y) (f x) → M}
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (hw₀ : w₀ ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y)
    (hr₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f r) = r)
    (hrc : r ∈ criticalPoints 𝓘(ℝ, E) f)
    (honce : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f q) = q →
        f q ∈ Ioo (f y) (f x) → q = r)
    (ha : a ∈ Ioo (f r) (f x)) (hb : b ∈ Ioo (f y) (f r))
    {α : Type*} {l : Filter α} {w : α → c ⁻¹' Ioo (f y) (f x) → M} (hw : Tendsto w l (𝓝 w₀))
    (hwR : ∀ᶠ n in l, w n ∈ (negGradientFlow g hf).trajectoryRecords f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c)) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ a ∈
      (negGradientFlow g hf).unstableSet x ∩ (negGradientFlow g hf).stableSet r ∧
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ b ∈
      (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet y ∧
    (negGradientFlow g hf).brokenTrajectoryTransitTime f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ a b = ⊤ ∧
    Tendsto (fun n ↦ (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) (w n) a) l
        (𝓝 ((negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ a)) ∧
      Tendsto (fun n ↦ (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) (w n) b) l
        (𝓝 ((negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ b)) ∧
      Tendsto (fun n ↦ ((negGradientFlow g hf).brokenTrajectoryTransitTime f x y
        ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) (w n) a b).toReal) l atTop ∧
      ∀ᶠ n in l, (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) (w n) a ∈
            (negGradientFlow g hf).unstableSet x ∩ (negGradientFlow g hf).stableSet y ∧
        (negGradientFlow g hf).brokenTrajectoryTransitTime f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) (w n) a b ≠ ⊤ ∧
        negGradientFlow g hf ((negGradientFlow g hf).brokenTrajectoryTransitTime f x y
            ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) (w n) a b).toReal
          ((negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
            ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) (w n) a) =
          (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
            ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) (w n) b := by
  have hxy : x ≠ y := (Flow.mem_brokenTrajectorySpace.1 hw₀).1
  have ha' : a ∈ Ioo (f y) (f x) := ⟨hb.1.trans (hb.2.trans ha.1), ha.2⟩
  have hb' : b ∈ Ioo (f y) (f x) := ⟨hb.1, hb.2.trans (ha.1.trans ha.2)⟩
  have hwS : Tendsto w l (𝓝[(negGradientFlow g hf).brokenTrajectorySpace f c x y] w₀) :=
    tendsto_nhdsWithin_iff.2
      ⟨hw, hwR.mono fun _ ↦
        (trajectoryRecords_negGradientFlow_subset_brokenTrajectorySpace g hf hxy ·)⟩
  have hP (d : ℝ) := (continuousOn_brokenTrajectoryLevelPoint_negGradientFlow_level g hf hisol
    hdense (b := d) w₀ hw₀).tendsto.comp hwS
  have honly : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f q) = q → f q ∈ Icc b a → f q = f r :=
    fun q hq hwq hqba ↦
      congrArg f (honce q hq hwq ⟨hb.1.trans_le hqba.1, hqba.2.trans_lt ha.2⟩)
  -- Off `r`, the critical points of `w₀` have their values at `f x` or `f y`.
  have hnone (s : Set ℝ) (hs : s ⊆ Ioo (f y) (f x)) (hrs : f r ∉ s) :
      ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
        f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₀ (f q) = q → f q ∉ s :=
    fun q hq hwq hqs ↦ hrs (honce q hq hwq (hs hqs) ▸ hqs)
  refine ⟨brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet_inter_stableSet_of_lt g hf
      hdense hw₀ hr₀ hrc (hb.1.trans hb.2).le ha
      (hnone _ (Ioo_subset_Ioo_left (hb.1.trans hb.2).le) (lt_irrefl _ ·.1)),
    brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet_inter_stableSet_of_gt g hf
      hdense hw₀ hr₀ hrc (ha.1.trans ha.2).le hb
      (hnone _ (Ioo_subset_Ioo_right (ha.1.trans ha.2).le) (lt_irrefl _ ·.2)),
    (brokenTrajectoryTransitTime_negGradientFlow_eq_top_iff g hf hdense hw₀
      (Ioo_subset_Icc_self ha') (Ioo_subset_Icc_self hb') ⟨hb.2, ha.1⟩ honly).2 (hr₀.symm ▸ hrc),
    hP a, hP b, tendsto_toReal_brokenTrajectoryTransitTime_negGradientFlow_atTop g hf hisol
    hdense hw₀ hr₀ hrc ha' hb' ⟨hb.2, ha.1⟩ honly hw hwR, ?_⟩
  filter_upwards [hwR] with n hn
  have hT := brokenTrajectoryTransitTime_negGradientFlow_ne_top_of_mem_trajectoryRecords g hf
    hdense hxy hn ha' hb' (hb.2.trans ha.1)
  exact ⟨brokenTrajectoryLevelPoint_negGradientFlow_mem_of_mem_trajectoryRecords g hf hdense hxy
      hn ha', hT,
    (brokenTrajectoryLevelPoint_negGradientFlow_eq_flow_transitTime g hf hdense
      (trajectoryRecords_negGradientFlow_subset_brokenTrajectorySpace g hf hxy hn)
      (Ioo_subset_Icc_self ha') (hb.2.trans ha.1).le hT).symm⟩

end SymplecticGeometry

end
