/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Level
public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Space
public import TauCeti.Dynamics.Flow.LevelCrossing
import SymplecticGeometry.Dynamics.Flow.LevelCrossing
import SymplecticGeometry.Dynamics.Flow.Stable
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import TauCeti.Data.Fin.Basic
import TauCeti.Topology.Closure

/-!
# The broken trajectory through given points of the strata

Let `φ` be a flow of `ℝ` and `f` a continuous function that decreases strictly along the orbit of
each point that `φ` moves. Let `x 0, …, x (k + 1)` be rest points of `φ`, consecutive ones
distinct, and let `z s` lie on a trajectory from `x s` to `x (s + 1)` for each `s`. These data are
a broken trajectory from `x 0` to `x (k + 1)`, and `Flow.brokenRecordThrough φ f c x z` is its
record on the levels of `c`: on a level strictly between `f (x (s + 1))` and `f (x s)`, it is the
point where the orbit of `z s` crosses that level (`Flow.levelCrossingTime`).

When no level of `c` between the ends is a value `f (x j)`, this record lies in the space of
broken trajectories from `x 0` to `x (k + 1)`
(`Flow.brokenRecordThrough_mem_brokenTrajectorySpace`); on levels dense
between the ends, its point on the level of `z s` is `z s` and its point on the level of `x j` is
`x j`. It depends continuously on `z` on the product of the sets `Wᵘ(x s) ∩ Wˢ(x (s + 1))`
(`Flow.continuousOn_brokenRecordThrough`), and a point of the space whose points on some levels
`b s` lie in these sets is the record through those points
(`Flow.eq_brokenRecordThrough_of_brokenTrajectoryLevelPoint_mem`): through each of them, the
broken trajectory follows a trajectory from `x s` to `x (s + 1)` all the way between their levels.
Taking for the `z s` the points of the chain that a point of the space comes with, every point of
the space is such a record
(`Flow.exists_eq_brokenRecordThrough_of_mem_brokenTrajectorySpace`).

The record is the concatenation, as in `Flow.brokenTrajectorySpaceConcat`, of the records of the
`k + 1` unbroken trajectories through the `z s`, written at once rather than by iterating the
concatenation. For the flow of an adapted pseudo-gradient, Tau Ceti has the case of one piece:
`TauCeti.IsAdaptedPseudoGradient.levelPoint` is the point where an orbit crosses a level, and the
inverse of `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseBrokenTrajectorySpaceEquivSlice`,
for index difference one, and that of
`TauCeti.IsAdaptedPseudoGradient.exists_homeomorph_morseTrajectoryRecords` record the trajectory
through a point of a level slice, as `Flow.brokenRecordThrough` does for `k = 0`. The continuity
in the points follows the proof of the latter.

The file also reads the level points of a concatenation. Let `w₁` record a broken trajectory from
`p` to `q` and `w₂` one from `q` to `r`, on levels `c` dense between `f r` and `f p`, none of them
equal to `f q`. The chain of their concatenation at `q` (`Flow.chain_concatLevelRecords`) runs
through the chains of both, so on a level `a ≥ f q` the concatenation has the point of `w₁`, and on
a level `a ≤ f q` the point of `w₂` (`Flow.brokenTrajectoryLevelPoint_concatLevelRecords_of_le`,
`Flow.brokenTrajectoryLevelPoint_concatLevelRecords_of_ge`). These adapt the proofs of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint_concatLevelRecords_of_le` and
`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint_concatLevelRecords_of_ge`
(`TauCeti/Geometry/Manifold/Morse/Stable/LevelPath.lean`) from the flow of an adapted
pseudo-gradient of a Morse function to any flow with a continuous strict Lyapunov function; they
ask for density of the levels on the whole interval only, from which that on the intervals of the
two factors follows.

## Main declarations

In the namespace `Flow`:

* `brokenRecordThrough`: the record of the broken trajectory through the points `z s`.
* `brokenRecordThrough_apply_of_mem_Ioo`: its value on a level crossed by the orbit of `z s`.
* `brokenRecordThrough_mem_brokenTrajectorySpace`: it lies in the space of broken trajectories.
* `brokenTrajectoryLevelPoint_brokenRecordThrough`,
  `brokenTrajectoryLevelPoint_brokenRecordThrough_value_point`,
  `brokenTrajectoryLevelPoint_brokenRecordThrough_value_rest`: its points on the levels of the
  points of the broken trajectory.
* `exists_eq_of_brokenTrajectoryLevelPoint_brokenRecordThrough_eq`: the only rest points through
  which it passes are those of the chain.
* `continuousOn_brokenRecordThrough`: it is continuous in the points `z s`.
* `eq_brokenRecordThrough_of_brokenTrajectoryLevelPoint_mem`: a point of the space whose points on
  levels `b s` lie on trajectories from `x s` to `x (s + 1)` is the record through them.
* `exists_eq_brokenRecordThrough_of_mem_brokenTrajectorySpace`: every point of the space of
  broken trajectories is the record through a chain.
* `image_brokenTrajectoryLevelPoint_mem_nhdsWithin_pi_of_isEmbedding`: for an embedding into the
  space of broken trajectories whose range is a neighbourhood of a point there, the points on the
  levels `b s` of the broken trajectories near it that pass through the chain cover a
  neighbourhood in the product of the strata.
* `brokenTrajectoryLevelPoint_concatLevelRecords_of_le`,
  `brokenTrajectoryLevelPoint_concatLevelRecords_of_ge`,
  `brokenTrajectoryLevelPoint_brokenTrajectorySpaceConcat_of_le`,
  `brokenTrajectoryLevelPoint_brokenTrajectorySpaceConcat_of_ge`: a concatenation at `q` has the
  level points of its first factor on the levels `≥ f q`, and those of its second factor on the
  levels `≤ f q`.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1 (broken trajectories).
-/

public section

open Set

namespace Flow

variable {M : Type*} [TopologicalSpace M] {φ : Flow ℝ M} {f : M → ℝ} {ι : Type*} {c : ι → ℝ}
  {k : ℕ} {x : Fin (k + 2) → M} {z : Fin (k + 1) → M}

open Classical in
variable (φ f c) in
/-- **The record of the broken trajectory through the points `z s`** of the chain `x`, on the
levels of `c` strictly between `f (x (k + 1))` and `f (x 0)`: on a level strictly between
`f (x (s + 1))` and `f (x s)` it is the point where the orbit of `z s` crosses that level, and on
the other levels, which no broken trajectory through `x` records, it is `x 0`. -/
noncomputable def brokenRecordThrough (x : Fin (k + 2) → M) (z : Fin (k + 1) → M) :
    c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0)) → M := fun i ↦
  if h : ∃ s : Fin (k + 1), c i ∈ Ioo (f (x s.succ)) (f (x s.castSucc)) then
    φ (levelCrossingTime φ f (c i) (z h.choose)) (z h.choose)
  else x 0

open Classical in
/-- The value of the record through the points `z s` on a level, by its definition. -/
theorem brokenRecordThrough_def (i : c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0))) :
    brokenRecordThrough φ f c x z i =
      if h : ∃ s : Fin (k + 1), c i ∈ Ioo (f (x s.succ)) (f (x s.castSucc)) then
        φ (levelCrossingTime φ f (c i) (z h.choose)) (z h.choose)
      else x 0 :=
  (rfl)

/-- **The record through the points `z s` on a level crossed by the orbit of `z s`**: when
`j ↦ f (x j)` is antitone, its value on a level strictly between `f (x (s + 1))` and `f (x s)` is
the point where the orbit of `z s` crosses that level. -/
theorem brokenRecordThrough_apply_of_mem_Ioo (hx : Antitone fun j ↦ f (x j))
    {i : c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0))} {s : Fin (k + 1)}
    (hs : c i ∈ Ioo (f (x s.succ)) (f (x s.castSucc))) :
    brokenRecordThrough φ f c x z i = φ (levelCrossingTime φ f (c i) (z s)) (z s) := by
  have h : ∃ s : Fin (k + 1), c i ∈ Ioo (f (x s.succ)) (f (x s.castSucc)) := ⟨s, hs⟩
  obtain rfl : h.choose = s :=
    hx.eq_of_mem_Ioo_of_mem_Icc_fin h.choose_spec (Ioo_subset_Icc_self hs)
  simp only [brokenRecordThrough_def, h, ↓reduceDIte]

section Chain

variable [T1Space M] (hf : Continuous f)
  (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
  (hxne : ∀ s : Fin (k + 1), x s.castSucc ≠ x s.succ)
include hf hstrict hxne

omit [T1Space M] hxne in
/-- **The points of the record through the points `z s` lie on their orbits.** If no level of `c`
strictly between `f (x (k + 1))` and `f (x 0)` is a value `f (x j)`, the value of the record on
each level lies on that level and on the orbit of some `z s`. -/
theorem apply_brokenRecordThrough_and_exists
    (hz : ∀ s, z s ∈ φ.unstableSet (x s.castSucc) ∩ φ.stableSet (x s.succ))
    (hc : ∀ i : c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0)), ∀ j, c i ≠ f (x j))
    (i : c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0))) :
    f (brokenRecordThrough φ f c x z i) = c i ∧
      ∃ s t, φ t (z s) = brokenRecordThrough φ f c x z i := by
  have hx := antitone_apply_of_chain hf (fun y ↦ antitone_apply_of_strictAnti (hstrict y)) hz
  obtain ⟨s, hs⟩ := Fin.exists_succ_lt_lt_castSucc (g := fun j ↦ f (x j))
    (fun j ↦ (hc i j).symm) i.property.2 i.property.1
  rw [brokenRecordThrough_apply_of_mem_Ioo hx hs]
  exact ⟨hf.apply_flow_levelCrossingTime_of_mem_unstableSet_inter_stableSet (hz s) ⟨hs.1, hs.2⟩,
    s, _, rfl⟩

/-- **The record through points of the strata lies in the space of broken trajectories.** Let
`x 0, …, x (k + 1)` be rest points, consecutive ones distinct, and `z s` a point of a trajectory
from `x s` to `x (s + 1)` for each `s`. If no level of `c` between the ends is a value `f (x j)`,
the record through the points `z s` lies in the space of broken trajectories from `x 0` to
`x (k + 1)` on the levels of `c`. -/
theorem brokenRecordThrough_mem_brokenTrajectorySpace (hxc : ∀ j t, φ t (x j) = x j)
    (hz : ∀ s, z s ∈ φ.unstableSet (x s.castSucc) ∩ φ.stableSet (x s.succ))
    (hc : ∀ i : c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0)), ∀ j, c i ≠ f (x j)) :
    brokenRecordThrough φ f c x z ∈ φ.brokenTrajectorySpace f c (x 0) (x (Fin.last (k + 1))) := by
  refine mem_brokenTrajectorySpace.2 ⟨fun h ↦ ?_, mem_brokenTrajectoryRecords.2
    ⟨k + 1, x, z, rfl, rfl, hxc, hxne, hz,
      apply_brokenRecordThrough_and_exists hf hstrict hz hc⟩⟩
  have hlt := strictAnti_apply_of_chain_of_strictAnti hf hstrict hxne hz
    (Fin.last_pos (n := k))
  exact hlt.ne (congrArg f h).symm

omit [T1Space M] in
/-- **The points of the record through points of the strata on the levels of its points.** On
levels `c` dense between `f (x (k + 1))` and `f (x 0)`, none of which is a value `f (x j)`, the
point of the record through the points `z s` on the level of a rest point `x j`, or of a point of
the orbit of some `z s`, is that point. -/
theorem brokenTrajectoryLevelPoint_brokenRecordThrough [T2Space M]
    (hdense : Ioo (f (x (Fin.last (k + 1)))) (f (x 0)) ⊆ closure (range c))
    (hxc : ∀ j t, φ t (x j) = x j)
    (hz : ∀ s, z s ∈ φ.unstableSet (x s.castSucc) ∩ φ.stableSet (x s.succ))
    (hc : ∀ i : c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0)), ∀ j, c i ≠ f (x j))
    {m : M} (hm : (∃ l, x l = m) ∨ ∃ s t, φ t (z s) = m) :
    φ.brokenTrajectoryLevelPoint f (x 0) (x (Fin.last (k + 1)))
      ((c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0))).domRestrict c)
      (brokenRecordThrough φ f c x z) (f m) = m :=
  brokenTrajectoryLevelPoint_eq hf hstrict
    (TauCeti.subset_closure_range_domRestrict_preimage isOpen_Ioo hdense) rfl rfl hxc hxne hz
    (apply_brokenRecordThrough_and_exists hf hstrict hz hc) hm

omit [T1Space M] in
/-- The point of the record through the points `z s` on the level of `z s` is `z s`, for levels
dense between the ends none of which is a value `f (x j)`. -/
theorem brokenTrajectoryLevelPoint_brokenRecordThrough_value_point [T2Space M]
    (hdense : Ioo (f (x (Fin.last (k + 1)))) (f (x 0)) ⊆ closure (range c))
    (hxc : ∀ j t, φ t (x j) = x j)
    (hz : ∀ s, z s ∈ φ.unstableSet (x s.castSucc) ∩ φ.stableSet (x s.succ))
    (hc : ∀ i : c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0)), ∀ j, c i ≠ f (x j))
    (s : Fin (k + 1)) :
    φ.brokenTrajectoryLevelPoint f (x 0) (x (Fin.last (k + 1)))
      ((c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0))).domRestrict c)
      (brokenRecordThrough φ f c x z) (f (z s)) = z s :=
  brokenTrajectoryLevelPoint_brokenRecordThrough hf hstrict hxne hdense hxc hz hc
    (Or.inr ⟨s, 0, φ.map_zero_apply _⟩)

omit [T1Space M] in
/-- The point of the record through the points `z s` on the level of a rest point `x j` of the
chain is `x j`, for levels dense between the ends none of which is a value `f (x j)`. -/
theorem brokenTrajectoryLevelPoint_brokenRecordThrough_value_rest [T2Space M]
    (hdense : Ioo (f (x (Fin.last (k + 1)))) (f (x 0)) ⊆ closure (range c))
    (hxc : ∀ j t, φ t (x j) = x j)
    (hz : ∀ s, z s ∈ φ.unstableSet (x s.castSucc) ∩ φ.stableSet (x s.succ))
    (hc : ∀ i : c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0)), ∀ j, c i ≠ f (x j))
    (j : Fin (k + 2)) :
    φ.brokenTrajectoryLevelPoint f (x 0) (x (Fin.last (k + 1)))
      ((c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0))).domRestrict c)
      (brokenRecordThrough φ f c x z) (f (x j)) = x j :=
  brokenTrajectoryLevelPoint_brokenRecordThrough hf hstrict hxne hdense hxc hz hc
    (Or.inl ⟨j, rfl⟩)

omit [T1Space M] in
/-- **The record through points of the strata passes only through the rest points of its chain.**
On levels `c` dense between `f (x (k + 1))` and `f (x 0)`, none of which is a value `f (x j)`, if
the point of the record through the points `z s` on the level of a rest point `q` is `q`, then `q`
is one of the `x j`. -/
theorem exists_eq_of_brokenTrajectoryLevelPoint_brokenRecordThrough_eq [T2Space M]
    (hdense : Ioo (f (x (Fin.last (k + 1)))) (f (x 0)) ⊆ closure (range c))
    (hxc : ∀ j t, φ t (x j) = x j)
    (hz : ∀ s, z s ∈ φ.unstableSet (x s.castSucc) ∩ φ.stableSet (x s.succ))
    (hc : ∀ i : c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0)), ∀ j, c i ≠ f (x j))
    {q : M} (hq : ∀ t, φ t q = q)
    (h : φ.brokenTrajectoryLevelPoint f (x 0) (x (Fin.last (k + 1)))
      ((c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0))).domRestrict c)
      (brokenRecordThrough φ f c x z) (f q) = q) :
    ∃ j, x j = q := by
  have hW := brokenRecordThrough_mem_brokenTrajectorySpace hf hstrict hxne hxc hz hc
  rcases le_or_gt (f (x 0)) (f q) with hp | hp
  · exact ⟨0, (brokenTrajectoryLevelPoint_of_apply_le hp).symm.trans h⟩
  rcases le_or_gt (f q) (f (x (Fin.last (k + 1)))) with hr | hr
  · exact ⟨_, (brokenTrajectoryLevelPoint_of_le_apply hf hstrict
      (mem_brokenTrajectorySpace.1 hW).2 hr).symm.trans h⟩
  -- The record meets the level `f q` at a rest point of the chain or on the orbit of some `z s`.
  obtain ⟨m, hm, hfm⟩ := exists_value_eq_of_chain hf hz (a := f q) ⟨hr.le, hp.le⟩
  rw [← hfm, brokenTrajectoryLevelPoint_brokenRecordThrough hf hstrict hxne hdense hxc hz hc hm]
    at h
  rcases hm with ⟨j, hj⟩ | ⟨s, t, hst⟩
  · exact ⟨j, hj.trans h⟩
  -- A point of the orbit of `z s` that is a rest point would be both ends of that trajectory.
  have hu := (apply_mem_unstableSet_iff φ t).2 (hz s).1
  have hs' := (apply_mem_stableSet_iff φ t).2 (hz s).2
  rw [hst, h] at hu hs'
  exact absurd (eq_of_mem_unstableSet_inter_stableSet_of_forall_eq hq ⟨hu, hs'⟩) (hxne s)

/-- **The record through points of the strata is continuous in the points.** For a continuous
`f` that decreases strictly along each orbit that `φ` moves, and a chain `x` whose consecutive
points are distinct, the record through the points `z s` is a continuous function of `z` on the
product of the sets `Wᵘ(x s) ∩ Wˢ(x (s + 1))`. -/
theorem continuousOn_brokenRecordThrough :
    ContinuousOn (brokenRecordThrough φ f c x)
      (univ.pi fun s ↦ φ.unstableSet (x s.castSucc) ∩ φ.stableSet (x s.succ)) := by
  refine continuousOn_pi.2 fun i ↦ ?_
  by_cases h : ∃ s : Fin (k + 1), c i ∈ Ioo (f (x s.succ)) (f (x s.castSucc))
  swap
  · simp only [brokenRecordThrough_def, h, ↓reduceDIte]
    exact continuousOn_const
  obtain ⟨s, hs⟩ := h
  -- On the product, the value is the point where the orbit of `z s` crosses the level `c i`.
  refine (ContinuousOn.congr (f := fun z : Fin (k + 1) → M ↦
    φ (levelCrossingTime φ f (c i) (z s)) (z s)) ?_ fun z hz ↦
      brokenRecordThrough_apply_of_mem_Ioo (antitone_apply_of_chain hf
        (fun y ↦ antitone_apply_of_strictAnti (hstrict y)) fun s ↦ hz s (mem_univ s)) hs)
  have hmaps : MapsTo (fun z : Fin (k + 1) → M ↦ z s)
      (univ.pi fun s ↦ φ.unstableSet (x s.castSucc) ∩ φ.stableSet (x s.succ))
      (φ.unstableSet (x s.castSucc) ∩ φ.stableSet (x s.succ)) := fun z hz ↦ hz s (mem_univ s)
  have hτ : ContinuousOn (levelCrossingTime φ f (c i))
      (φ.unstableSet (x s.castSucc) ∩ φ.stableSet (x s.succ)) :=
    continuousOn_levelCrossingTime (isInvariant_unstableSet_inter_stableSet φ _ _)
      hf.continuousOn
      (fun _ hy ↦ strictAnti_apply_flow_of_mem_unstableSet_inter_stableSet hstrict (hxne s) hy)
      fun _ hy ↦ hf.exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet hy ⟨hs.1, hs.2⟩
  have hev : ContinuousOn (fun z : Fin (k + 1) → M ↦ z s)
      (univ.pi fun s ↦ φ.unstableSet (x s.castSucc) ∩ φ.stableSet (x s.succ)) :=
    (continuous_apply s).continuousOn
  exact φ.cont'.comp_continuousOn ((hτ.comp hev hmaps).prodMk hev)

omit [T1Space M] in
/-- **A broken trajectory through points of the strata is the record through them.** Let `w` be
a point of the space of broken trajectories from `x 0` to `x (k + 1)` on levels `c` dense between
`f (x (k + 1))` and `f (x 0)`, none of which is a value `f (x j)`, and let its point on the level
`b s` lie on a trajectory from `x s` to `x (s + 1)` for each `s`. Then `w` is the record through
these points: between the levels of `x (s + 1)` and `x s`, the broken trajectory follows the
trajectory through its point on the level `b s`. -/
theorem eq_brokenRecordThrough_of_brokenTrajectoryLevelPoint_mem [T2Space M]
    (hdense : Ioo (f (x (Fin.last (k + 1)))) (f (x 0)) ⊆ closure (range c))
    (hc : ∀ i : c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0)), ∀ j, c i ≠ f (x j))
    {w : c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0)) → M}
    (hw : w ∈ φ.brokenTrajectorySpace f c (x 0) (x (Fin.last (k + 1)))) {b : Fin (k + 1) → ℝ}
    (hb : ∀ s, φ.brokenTrajectoryLevelPoint f (x 0) (x (Fin.last (k + 1)))
      ((c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0))).domRestrict c) w (b s) ∈
        φ.unstableSet (x s.castSucc) ∩ φ.stableSet (x s.succ)) :
    w = brokenRecordThrough φ f c x fun s ↦ φ.brokenTrajectoryLevelPoint f (x 0)
      (x (Fin.last (k + 1))) ((c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0))).domRestrict c) w
        (b s) := by
  set L := φ.brokenTrajectoryLevelPoint f (x 0) (x (Fin.last (k + 1)))
    ((c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0))).domRestrict c) w
  have hdense' := TauCeti.subset_closure_range_domRestrict_preimage isOpen_Ioo hdense
  have hx := antitone_apply_of_chain hf (fun y ↦ antitone_apply_of_strictAnti (hstrict y)) hb
  have hw' := (mem_brokenTrajectorySpace.1 hw).2
  funext i
  obtain ⟨s, hs⟩ := Fin.exists_succ_lt_lt_castSucc (g := fun j ↦ f (x j))
    (fun j ↦ (hc i j).symm) i.property.2 i.property.1
  rw [brokenRecordThrough_apply_of_mem_Ioo hx hs]
  -- The broken trajectory contains the orbit of its point on the level `b s`, which crosses
  -- the level `c i`.
  have h := brokenTrajectoryLevelPoint_apply_flow hf hstrict hdense' hw'
    (exists_apply_ne_of_mem_unstableSet_inter_stableSet_of_ne (hb s) (hxne s))
    (levelCrossingTime φ f (c i) (L (b s)))
  rw [hf.apply_flow_levelCrossingTime_of_mem_unstableSet_inter_stableSet (hb s) ⟨hs.1, hs.2⟩] at h
  exact (brokenTrajectoryLevelPoint_apply_level hf hstrict hdense' hw' i).symm.trans h

omit [T1Space M] in
open Filter Topology in
/-- **The level points of the broken trajectories near a record cover a neighbourhood in the
product of the strata.** Let `x` be a chain from `p` to `q` with consecutive points distinct, and
`c` levels dense between `f q` and `f p`, none of them a value of `f` at a rest point. Let `L` be
an embedding of a space `Q` into the space of broken trajectories from `p` to `q` on the levels of
`c`, whose range is a neighbourhood of `L q₀` in that space, and let `Z q' s` be the point of
`L q'` on the level `b s`, with `Z q₀ s ∈ Wᵘ(x s) ∩ Wˢ(x (s + 1)) ∩ f ⁻¹' {b s}` for each `s`.
Then for every neighbourhood `V` of `q₀`, the families `Z q'`, over the `q' ∈ V` such that the
point of `L q'` on the level `f (x j)` is `x j` for every `j`, form a neighbourhood of `Z q₀`
within the product over `s` of the sets `Wᵘ(x s) ∩ Wˢ(x (s + 1)) ∩ f ⁻¹' {b s}`. -/
theorem image_brokenTrajectoryLevelPoint_mem_nhdsWithin_pi_of_isEmbedding [T2Space M] {p q : M}
    (hx₀ : x 0 = p) (hxl : x (Fin.last (k + 1)) = q)
    (hdense : Ioo (f q) (f p) ⊆ closure (range c))
    (hc : ∀ i : c ⁻¹' Ioo (f q) (f p), ∀ y, (∀ t, φ t y = y) → c i ≠ f y)
    {Q : Type*} [TopologicalSpace Q] {L : Q → c ⁻¹' Ioo (f q) (f p) → M}
    (hL : Topology.IsEmbedding L) (hsub : ∀ q', L q' ∈ φ.brokenTrajectorySpace f c p q)
    {q₀ : Q} (hrange : range L ∈ 𝓝[φ.brokenTrajectorySpace f c p q] L q₀)
    {b : Fin (k + 1) → ℝ} {Z : Q → Fin (k + 1) → M}
    (hZ : ∀ q' s, φ.brokenTrajectoryLevelPoint f p q ((c ⁻¹' Ioo (f q) (f p)).domRestrict c)
      (L q') (b s) = Z q' s)
    (hZ₀ : ∀ s, Z q₀ s ∈ φ.unstableSet (x s.castSucc) ∩ φ.stableSet (x s.succ) ∩ f ⁻¹' {b s})
    {V : Set Q} (hV : V ∈ 𝓝 q₀) :
    Z '' {q' ∈ V | ∀ j, φ.brokenTrajectoryLevelPoint f p q
        ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (L q') (f (x j)) = x j} ∈
      𝓝[univ.pi fun s ↦ φ.unstableSet (x s.castSucc) ∩ φ.stableSet (x s.succ) ∩ f ⁻¹' {b s}]
        Z q₀ := by
  subst hx₀ hxl
  -- The points of the chain are rest points, as ends of the trajectories through the `Z q₀ s`.
  have hxc := fixed_of_chain fun s ↦ (hZ₀ s).1
  have hc' : ∀ (i : c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0))) j, c i ≠ f (x j) :=
    fun i j ↦ hc i _ (hxc j)
  have hzS : Z q₀ ∈ univ.pi fun s ↦ φ.unstableSet (x s.castSucc) ∩ φ.stableSet (x s.succ) :=
    mem_univ_pi.2 fun s ↦ (hZ₀ s).1
  -- The record through `Z q₀` is `L q₀`.
  have hR₀ : brokenRecordThrough φ f c x (Z q₀) = L q₀ := by
    have h := eq_brokenRecordThrough_of_brokenTrajectoryLevelPoint_mem hf hstrict hxne
      hdense hc' (hsub q₀) (b := b) fun s ↦ (hZ q₀ s).symm ▸ (hZ₀ s).1
    simp only [hZ] at h
    exact h.symm
  -- The image of `V` is a neighbourhood of `L q₀` among the broken trajectories.
  have hW : L '' V ∈ 𝓝[φ.brokenTrajectorySpace f c (x 0) (x (Fin.last (k + 1)))] L q₀ := by
    have h : L '' V ∈ 𝓝[range L] L q₀ := hL.map_nhds_eq q₀ ▸ image_mem_map hV
    rw [← nhdsWithin_inter_of_mem hrange]
    exact nhdsWithin_mono _ inter_subset_left h
  -- So the records through the points near `Z q₀` lie in it.
  have hpre : brokenRecordThrough φ f c x ⁻¹' (L '' V) ∈
      𝓝[univ.pi fun s ↦ φ.unstableSet (x s.castSucc) ∩ φ.stableSet (x s.succ)] Z q₀ := by
    refine (continuousOn_brokenRecordThrough hf hstrict hxne _ hzS).preimage_mem_nhdsWithin'
      (nhdsWithin_mono _ ?_ (hR₀ ▸ hW))
    rintro _ ⟨z, hz, rfl⟩
    exact brokenRecordThrough_mem_brokenTrajectorySpace hf hstrict hxne hxc
      (fun s ↦ hz s (mem_univ s)) hc'
  filter_upwards [nhdsWithin_mono _ (pi_mono fun s _ ↦ inter_subset_left) hpre,
    self_mem_nhdsWithin] with z ⟨q', hq'V, hq'⟩ hz
  have hz' : ∀ s, z s ∈ φ.unstableSet (x s.castSucc) ∩ φ.stableSet (x s.succ) :=
    fun s ↦ (hz s (mem_univ s)).1
  -- The broken trajectory `L q'` is the record through `z`, which passes through the points of
  -- the chain and has `z s` as its point on the level `b s = f (z s)`.
  refine ⟨q', ⟨hq'V, fun j ↦ ?_⟩, funext fun s ↦ ?_⟩
  · rw [hq']
    exact brokenTrajectoryLevelPoint_brokenRecordThrough_value_rest hf hstrict hxne hdense
      hxc hz' hc' j
  · have hfz : f (z s) = b s := (hz s (mem_univ s)).2
    rw [← hZ, hq', ← hfz]
    exact brokenTrajectoryLevelPoint_brokenRecordThrough_value_point hf hstrict hxne hdense
      hxc hz' hc' s

omit [T1Space M] hxne in
/-- **Every broken trajectory is the record through a chain.** Let `c` be levels dense between
`f q` and `f p`, none of them a value of `f` at a rest point. Every point `w` of the space of
broken trajectories from `p` to `q` on the levels of `c` is the record through a chain: there are
rest points `x 0 = p, …, x (k + 1) = q`, consecutive ones distinct, and points
`z s ∈ Wᵘ(x s) ∩ Wˢ(x (s + 1))` such that `w` is `Flow.brokenRecordThrough φ f c x z`, whose
domain is that of `w` through `x 0 = p` and `x (k + 1) = q`.

The broken trajectory has `k + 1` pieces and `k` breaks; the chain is the one that
`Flow.mem_brokenTrajectoryRecords` gives, whose own count is the number `k + 1` of pieces. -/
theorem exists_eq_brokenRecordThrough_of_mem_brokenTrajectorySpace [T2Space M] {p q : M}
    (hdense : Ioo (f q) (f p) ⊆ closure (range c))
    (hc : ∀ i : c ⁻¹' Ioo (f q) (f p), ∀ y, (∀ t, φ t y = y) → c i ≠ f y)
    {w : c ⁻¹' Ioo (f q) (f p) → M} (hw : w ∈ φ.brokenTrajectorySpace f c p q) :
    ∃ (k : ℕ) (x : Fin (k + 2) → M) (z : Fin (k + 1) → M) (hx₀ : x 0 = p)
      (hxl : x (Fin.last (k + 1)) = q), (∀ j t, φ t (x j) = x j) ∧
      (∀ s : Fin (k + 1), x s.castSucc ≠ x s.succ) ∧
      (∀ s, z s ∈ φ.unstableSet (x s.castSucc) ∩ φ.stableSet (x s.succ)) ∧
      w = hx₀ ▸ hxl ▸ brokenRecordThrough φ f c x z := by
  obtain ⟨hpq, hw'⟩ := mem_brokenTrajectorySpace.1 hw
  obtain ⟨k', x, z, hx₀, hxl, hxc, hxne, hz, hrec⟩ := mem_brokenTrajectoryRecords.1 hw'
  obtain _ | k := k'
  · exact absurd (hx₀.symm.trans hxl) hpq
  subst hx₀ hxl
  refine ⟨k, x, z, rfl, rfl, hxc, hxne, hz, ?_⟩
  -- The point of `w` on the level of `z s` is `z s`, so `w` is the record through the `z s`.
  have hL : ∀ s, φ.brokenTrajectoryLevelPoint f (x 0) (x (Fin.last (k + 1)))
      ((c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0))).domRestrict c) w (f (z s)) = z s :=
    fun s ↦ brokenTrajectoryLevelPoint_eq hf hstrict
      (TauCeti.subset_closure_range_domRestrict_preimage isOpen_Ioo hdense) rfl rfl hxc hxne hz
      hrec (Or.inr ⟨s, 0, φ.map_zero_apply _⟩)
  have h := eq_brokenRecordThrough_of_brokenTrajectoryLevelPoint_mem hf hstrict hxne hdense
    (fun i j ↦ hc i _ (hxc j)) hw (b := fun s ↦ f (z s)) fun s ↦ (hL s).symm ▸ hz s
  simpa only [hL] using h

end Chain

/-! ### The level points of a concatenation -/

section LevelPoint

variable [T2Space M] (hf : Continuous f)
  (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
include hf hstrict

section Concat

variable {p q r : M} (hq : ∀ i, c i ≠ f q) (hdense : Ioo (f r) (f p) ⊆ closure (range c))
  {w₁ : c ⁻¹' Ioo (f q) (f p) → M} {w₂ : c ⁻¹' Ioo (f r) (f q) → M}
  (hw₁ : w₁ ∈ φ.brokenTrajectoryRecords f p q ((c ⁻¹' Ioo (f q) (f p)).domRestrict c))
  (hw₂ : w₂ ∈ φ.brokenTrajectoryRecords f q r ((c ⁻¹' Ioo (f r) (f q)).domRestrict c))
  {a : ℝ}
include hdense hw₁ hw₂

/-- **The level points of a concatenation above the junction are those of the first factor.**
Let `w₁` record a broken trajectory from `p` to `q` and `w₂` one from `q` to `r`, on levels `c`
dense between `f r` and `f p`, none of which is `f q`. On a level `a ≥ f q`, the point of the
concatenation of `w₁` and `w₂` at `q` is the point of `w₁`. -/
theorem brokenTrajectoryLevelPoint_concatLevelRecords_of_le (ha : f q ≤ a) :
    φ.brokenTrajectoryLevelPoint f p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c)
        (TauCeti.concatLevelRecords c hq w₁ w₂) a =
      φ.brokenTrajectoryLevelPoint f p q ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₁ a := by
  by_cases hp : f p ≤ a
  · rw [brokenTrajectoryLevelPoint_of_apply_le hp, brokenTrajectoryLevelPoint_of_apply_le hp]
  push Not at hp
  have hrq := value_le_of_mem_brokenTrajectoryRecords hf
    (fun y ↦ antitone_apply_of_strictAnti (hstrict y)) hw₂
  obtain ⟨k₁, x₁, z₁, hx0₁, hxk₁, hxc₁, hxne₁, hz₁, hrec₁⟩ := mem_brokenTrajectoryRecords.1 hw₁
  obtain ⟨k₂, x₂, z₂, hx0₂, hxk₂, hxc₂, hxne₂, hz₂, hrec₂⟩ := mem_brokenTrajectoryRecords.1 hw₂
  obtain ⟨h0, hk, hxc, hxne, hz, hrec⟩ :=
    chain_concatLevelRecords hq hx0₁ hxk₁ hxc₁ hxne₁ hz₁ hrec₁ hx0₂ hxk₂ hxc₂ hxne₂ hz₂ hrec₂
  -- The point of `w₁` on the level `a` lies on its chain, a part of the glued chain.
  have hm := exists_brokenTrajectoryLevelPoint_eq hf hstrict (a := a)
    (TauCeti.subset_closure_range_domRestrict_preimage isOpen_Ioo
      ((Ioo_subset_Ioo_left hrq).trans hdense)) hx0₁ hxk₁ hxc₁ hxne₁ hz₁ hrec₁
  have hfa := apply_brokenTrajectoryLevelPoint hf hstrict hw₁ ⟨ha, hp.le⟩
  nth_rw 1 [← hfa]
  refine brokenTrajectoryLevelPoint_eq hf hstrict
    (TauCeti.subset_closure_range_domRestrict_preimage isOpen_Ioo hdense) h0 hk hxc hxne hz
    hrec ?_
  rcases hm with ⟨l, hl⟩ | ⟨j, t, ht⟩
  · exact Or.inl ⟨_, (Fin.append_init_castLE (hxk₁.trans hx0₂.symm) l).trans hl⟩
  · exact Or.inr ⟨Fin.castAdd k₂ j, t, by rw [Fin.append_left, ht]⟩

/-- **The level points of a concatenation below the junction are those of the second factor.**
Let `w₁` record a broken trajectory from `p` to `q` and `w₂` one from `q` to `r`, on levels `c`
dense between `f r` and `f p`, none of which is `f q`. On a level `a ≤ f q`, the point of the
concatenation of `w₁` and `w₂` at `q` is the point of `w₂`. -/
theorem brokenTrajectoryLevelPoint_concatLevelRecords_of_ge (ha : a ≤ f q) :
    φ.brokenTrajectoryLevelPoint f p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c)
        (TauCeti.concatLevelRecords c hq w₁ w₂) a =
      φ.brokenTrajectoryLevelPoint f q r ((c ⁻¹' Ioo (f r) (f q)).domRestrict c) w₂ a := by
  by_cases hr : a ≤ f r
  · rw [brokenTrajectoryLevelPoint_of_le_apply hf hstrict
      (concatLevelRecords_mem_brokenTrajectoryRecords hq hw₁ hw₂) hr,
      brokenTrajectoryLevelPoint_of_le_apply hf hstrict hw₂ hr]
  push Not at hr
  have hqp := value_le_of_mem_brokenTrajectoryRecords hf
    (fun y ↦ antitone_apply_of_strictAnti (hstrict y)) hw₁
  obtain ⟨k₁, x₁, z₁, hx0₁, hxk₁, hxc₁, hxne₁, hz₁, hrec₁⟩ := mem_brokenTrajectoryRecords.1 hw₁
  obtain ⟨k₂, x₂, z₂, hx0₂, hxk₂, hxc₂, hxne₂, hz₂, hrec₂⟩ := mem_brokenTrajectoryRecords.1 hw₂
  obtain ⟨h0, hk, hxc, hxne, hz, hrec⟩ :=
    chain_concatLevelRecords hq hx0₁ hxk₁ hxc₁ hxne₁ hz₁ hrec₁ hx0₂ hxk₂ hxc₂ hxne₂ hz₂ hrec₂
  -- The point of `w₂` on the level `a` lies on its chain, a part of the glued chain.
  have hm := exists_brokenTrajectoryLevelPoint_eq hf hstrict (a := a)
    (TauCeti.subset_closure_range_domRestrict_preimage isOpen_Ioo
      ((Ioo_subset_Ioo_right hqp).trans hdense)) hx0₂ hxk₂ hxc₂ hxne₂ hz₂ hrec₂
  have hfa := apply_brokenTrajectoryLevelPoint hf hstrict hw₂ ⟨hr.le, ha⟩
  nth_rw 1 [← hfa]
  refine brokenTrajectoryLevelPoint_eq hf hstrict
    (TauCeti.subset_closure_range_domRestrict_preimage isOpen_Ioo hdense) h0 hk hxc hxne hz
    hrec ?_
  rcases hm with ⟨l, hl⟩ | ⟨j, t, ht⟩
  · exact Or.inl ⟨Fin.natAdd k₁ l, by rw [Fin.append_right, hl]⟩
  · exact Or.inr ⟨Fin.natAdd k₁ j, t, by rw [Fin.append_right, ht]⟩

end Concat

section ConcatSpace

variable {p q r : M} (hanti : ∀ y, Antitone fun t ↦ f (φ t y))
  (hrest : ∀ y, (∀ t, f (φ t y) = f y) → ∀ t, φ t y = y) (hq : ∀ i, c i ≠ f q)
  (hdense : Ioo (f r) (f p) ⊆ closure (range c))
  (w : φ.brokenTrajectorySpace f c p q × φ.brokenTrajectorySpace f c q r) {a : ℝ}
include hdense

/-- **The level points of a concatenation of broken trajectories above the junction** are those
of the first factor, on levels dense between the ends none of which is the level of the
junction. -/
theorem brokenTrajectoryLevelPoint_brokenTrajectorySpaceConcat_of_le (ha : f q ≤ a) :
    φ.brokenTrajectoryLevelPoint f p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c)
        (brokenTrajectorySpaceConcat hf hanti hrest hq w) a =
      φ.brokenTrajectoryLevelPoint f p q ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w.1 a := by
  rw [coe_brokenTrajectorySpaceConcat_apply]
  exact brokenTrajectoryLevelPoint_concatLevelRecords_of_le hf hstrict hq hdense
    (mem_brokenTrajectorySpace.1 w.1.property).2 (mem_brokenTrajectorySpace.1 w.2.property).2 ha

/-- **The level points of a concatenation of broken trajectories below the junction** are those
of the second factor, on levels dense between the ends none of which is the level of the
junction. -/
theorem brokenTrajectoryLevelPoint_brokenTrajectorySpaceConcat_of_ge (ha : a ≤ f q) :
    φ.brokenTrajectoryLevelPoint f p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c)
        (brokenTrajectorySpaceConcat hf hanti hrest hq w) a =
      φ.brokenTrajectoryLevelPoint f q r ((c ⁻¹' Ioo (f r) (f q)).domRestrict c) w.2 a := by
  rw [coe_brokenTrajectorySpaceConcat_apply]
  exact brokenTrajectoryLevelPoint_concatLevelRecords_of_ge hf hstrict hq hdense
    (mem_brokenTrajectorySpace.1 w.1.property).2 (mem_brokenTrajectorySpace.1 w.2.property).2 ha

end ConcatSpace

end LevelPoint

end Flow

end
