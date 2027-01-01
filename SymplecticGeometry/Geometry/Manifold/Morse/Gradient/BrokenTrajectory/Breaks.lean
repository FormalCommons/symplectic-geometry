/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Through
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Level
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Through

/-!
# The breaks of a broken trajectory of a negative gradient flow

Let `M` be a compact boundaryless manifold, `g` a smooth Riemannian metric on `M` and `f` a `C²`
function. A point `w` of the space `Flow.brokenTrajectorySpace f c x y` of broken trajectories of
the negative gradient flow `SymplecticGeometry.negGradientFlow g hf` from `x` to `y` records a
broken trajectory on the levels of `c`. Its breaks are the critical points of `f` other than `x`
and `y` through which it passes, that is, whose level point `Flow.brokenTrajectoryLevelPoint` on
their own level is themselves. This file defines the set of breaks and their number.

The broken trajectory `Flow.brokenRecordThrough` through a chain `x 0, …, x (k + 1)` of critical
points, consecutive ones distinct, and points `z s` on trajectories from `x s` to `x (s + 1)`,
has the `k` breaks `x 1, …, x k`. When the critical points of `f` are isolated, every broken
trajectory near it breaks only at some of these points
(`SymplecticGeometry.eventually_brokenTrajectoryLevelPoint_negGradientFlow_eq_imp`), so its number
of breaks is the number of the `x (j + 1)`, `j < k`, through which it passes. These are the
breaks at which the corner coordinates of the level charts
`SymplecticGeometry.IsMorseSmaleGradient.exists_levelChart` vanish.

The number `k` of `Flow.brokenTrajectoryRecords` counts the trajectories of a broken trajectory,
which is one more than its number of breaks: the record through a chain `x : Fin (k + 2) → M` has
`k + 1` trajectories and `k` breaks.

## Main definitions

* `SymplecticGeometry.negGradientBrokenTrajectoryBreaks`: the breaks of a broken trajectory.
* `SymplecticGeometry.negGradientBrokenTrajectoryNumBreaks`: their number.

## Main results

* `SymplecticGeometry.negGradientBrokenTrajectoryBreaks_brokenRecordThrough`,
  `SymplecticGeometry.negGradientBrokenTrajectoryNumBreaks_brokenRecordThrough`: the record through
  a chain `x : Fin (k + 2) → M` breaks at the `k` points `x (j + 1)`, `j < k`.
* `SymplecticGeometry.eventually_negGradientBrokenTrajectoryBreaks_eq`,
  `SymplecticGeometry.eventually_negGradientBrokenTrajectoryNumBreaks_eq`: near that record, the
  breaks of a broken trajectory are those of the `x (j + 1)` through which it passes.
* `SymplecticGeometry.negGradientBrokenTrajectoryNumBreaks_pos_iff`: when the critical points are
  isolated, the number of breaks is positive exactly when there is a break.
* `SymplecticGeometry.mem_trajectoryRecords_of_negGradientBrokenTrajectoryNumBreaks_eq_zero`: a
  broken trajectory without breaks is the record of an unbroken trajectory.
* `SymplecticGeometry.negGradientBrokenTrajectoryBreaks_eq_empty_of_mem_trajectoryRecords`: an
  unbroken trajectory has no breaks.
* `SymplecticGeometry.isOpen_preimage_val_trajectoryRecords_negGradientFlow`: when the critical
  points are isolated, the unbroken trajectories form an open subset of the space of broken
  trajectories.
* `SymplecticGeometry.mem_Ioo_of_mem_negGradientBrokenTrajectoryBreaks`: the breaks have their
  values strictly between those of the ends;
  `SymplecticGeometry.eq_of_negGradientBrokenTrajectoryBreaks_eq_singleton`: a trajectory with a
  single break passes through no other critical point at such a value.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1 (broken trajectories).
-/

public section

open Set TauCeti Topology
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {ι : Type*} {c : ι → ℝ} {x y : M}

/-- **The breaks of a broken trajectory of the negative gradient flow**: the critical points `q`
of `f` other than `x` and `y` through which the broken trajectory from `x` to `y` recorded by `w`
on the levels of `c` passes, that is, whose point on the level `f q` is `q`. -/
noncomputable def negGradientBrokenTrajectoryBreaks (c : ι → ℝ) (x y : M)
    (w : c ⁻¹' Ioo (f y) (f x) → M) : Set M :=
  {q | q ∈ criticalPoints 𝓘(ℝ, E) f ∧ q ≠ x ∧ q ≠ y ∧
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q) = q}

/-- Membership in the set of breaks of a broken trajectory of the negative gradient flow. -/
@[simp]
theorem mem_negGradientBrokenTrajectoryBreaks {w : c ⁻¹' Ioo (f y) (f x) → M} {q : M} :
    q ∈ negGradientBrokenTrajectoryBreaks g hf c x y w ↔
      q ∈ criticalPoints 𝓘(ℝ, E) f ∧ q ≠ x ∧ q ≠ y ∧
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
          ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q) = q :=
  Iff.rfl

/-- **The number of breaks of a broken trajectory of the negative gradient flow**: the number of
critical points of `f` other than `x` and `y` through which it passes. It is `0` if there are
infinitely many of them, which does not happen when the critical points of `f` are isolated.
On levels dense between its ends, none of them a value of `f` at a point of the chain, the
record through a chain `x : Fin (k + 2) → M` has `k + 1` trajectories and `k` breaks
(`negGradientBrokenTrajectoryNumBreaks_brokenRecordThrough`). -/
noncomputable def negGradientBrokenTrajectoryNumBreaks (c : ι → ℝ) (x y : M)
    (w : c ⁻¹' Ioo (f y) (f x) → M) : ℕ :=
  (negGradientBrokenTrajectoryBreaks g hf c x y w).ncard

/-- The number of breaks is the cardinality of the set of breaks. -/
theorem negGradientBrokenTrajectoryNumBreaks_def (w : c ⁻¹' Ioo (f y) (f x) → M) :
    negGradientBrokenTrajectoryNumBreaks g hf c x y w =
      (negGradientBrokenTrajectoryBreaks g hf c x y w).ncard :=
  (rfl)

/-- **A broken trajectory has a positive number of breaks exactly when it has a break**, when the
critical points of `f` are isolated, so that its set of breaks is finite. -/
theorem negGradientBrokenTrajectoryNumBreaks_pos_iff
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (w : c ⁻¹' Ioo (f y) (f x) → M) :
    0 < negGradientBrokenTrajectoryNumBreaks g hf c x y w ↔
      (negGradientBrokenTrajectoryBreaks g hf c x y w).Nonempty := by
  rw [negGradientBrokenTrajectoryNumBreaks_def]
  exact Set.ncard_pos ((finite_setOf_forall_negGradientFlow_eq_self g hf hisol).subset
    fun q hq ↦ (forall_negGradientFlow_eq_self_iff g hf).2
      ((mem_negGradientBrokenTrajectoryBreaks g hf).1 hq).1)

/-! ### The breaks of the record through a chain -/

section Through

variable {k : ℕ} {x : Fin (k + 2) → M} {z : Fin (k + 1) → M}
  (hxc : ∀ j, x j ∈ criticalPoints 𝓘(ℝ, E) f) (hxne : ∀ s : Fin (k + 1), x s.castSucc ≠ x s.succ)
  (hz : ∀ s, z s ∈ (negGradientFlow g hf).unstableSet (x s.castSucc) ∩
    (negGradientFlow g hf).stableSet (x s.succ))
  (hdense : Ioo (f (x (Fin.last (k + 1)))) (f (x 0)) ⊆ closure (range c))
  (hc : ∀ i : c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0)), ∀ j, c i ≠ f (x j))
include hxc hxne hz hdense hc

/-- **The breaks of the record through a chain** `x : Fin (k + 2) → M` of critical points of `f`,
consecutive ones distinct, and points `z s` on trajectories from `x s` to `x (s + 1)`, on levels
`c` dense between the ends none of which is a value `f (x j)`, are the `k` points `x (j + 1)`,
`j < k`. -/
theorem negGradientBrokenTrajectoryBreaks_brokenRecordThrough :
    negGradientBrokenTrajectoryBreaks g hf c (x 0) (x (Fin.last (k + 1)))
        (Flow.brokenRecordThrough (negGradientFlow g hf) f c x z) =
      range fun j : Fin k ↦ x j.succ.castSucc := by
  have hinj := (Flow.strictAnti_apply_of_chain_of_strictAnti (hf.continuous (n := 2))
    (fun y ↦ strictAnti_negGradientFlow g hf (x := y)) hxne hz).injective.of_comp
  ext q
  rw [mem_negGradientBrokenTrajectoryBreaks]
  constructor
  · rintro ⟨hq, h0, hl, h⟩
    obtain ⟨j, rfl⟩ := Flow.exists_eq_of_brokenTrajectoryLevelPoint_brokenRecordThrough_eq
      (hf.continuous (n := 2)) (fun y ↦ strictAnti_negGradientFlow g hf (x := y)) hxne hdense
      (fun j ↦ negGradientFlow_eq_self g hf (hxc j)) hz hc (negGradientFlow_eq_self g hf hq) h
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (ne_of_apply_ne x h0)
    have hi : i ≠ Fin.last k := fun hi ↦ hl (by rw [hi, Fin.succ_last])
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    exact ⟨j, by rw [Fin.succ_castSucc]⟩
  · rintro ⟨j, rfl⟩
    refine ⟨hxc _, fun h ↦ absurd (hinj h) (by simp), fun h ↦ (Fin.castSucc_lt_last _).ne (hinj h),
      Flow.brokenTrajectoryLevelPoint_brokenRecordThrough_value_rest (hf.continuous (n := 2))
        (fun y ↦ strictAnti_negGradientFlow g hf (x := y)) hxne hdense
        (fun j ↦ negGradientFlow_eq_self g hf (hxc j)) hz hc _⟩

/-- **The record through a chain `x : Fin (k + 2) → M` has `k` breaks**, under the hypotheses of
`SymplecticGeometry.negGradientBrokenTrajectoryBreaks_brokenRecordThrough`. -/
theorem negGradientBrokenTrajectoryNumBreaks_brokenRecordThrough :
    negGradientBrokenTrajectoryNumBreaks g hf c (x 0) (x (Fin.last (k + 1)))
      (Flow.brokenRecordThrough (negGradientFlow g hf) f c x z) = k := by
  have hinj := (Flow.strictAnti_apply_of_chain_of_strictAnti (hf.continuous (n := 2))
    (fun y ↦ strictAnti_negGradientFlow g hf (x := y)) hxne hz).injective.of_comp
  rw [negGradientBrokenTrajectoryNumBreaks_def,
    negGradientBrokenTrajectoryBreaks_brokenRecordThrough g hf hxc hxne hz hdense hc,
    Set.ncard_range_of_injective (fun i j h ↦ Fin.succ_injective _ (Fin.castSucc_injective _
      (hinj h))), Nat.card_eq_fintype_card, Fintype.card_fin]

variable (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
include hisol

/-- **Near the record through a chain, broken trajectories break only at points of the chain.**
Let the critical points of `f` be isolated. Under the hypotheses of
`SymplecticGeometry.negGradientBrokenTrajectoryBreaks_brokenRecordThrough`, the breaks of every
broken trajectory `w` near the record through the chain `x : Fin (k + 2) → M` are those of the
points `x (j + 1)`, `j < k`, through which `w` passes. -/
theorem eventually_negGradientBrokenTrajectoryBreaks_eq :
    ∀ᶠ w in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f c (x 0) (x (Fin.last (k + 1)))]
        Flow.brokenRecordThrough (negGradientFlow g hf) f c x z,
      negGradientBrokenTrajectoryBreaks g hf c (x 0) (x (Fin.last (k + 1))) w =
        (fun j : Fin k ↦ x j.succ.castSucc) ''
          {j | (negGradientFlow g hf).brokenTrajectoryLevelPoint f (x 0) (x (Fin.last (k + 1)))
            ((c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0))).domRestrict c) w
              (f (x j.succ.castSucc)) = x j.succ.castSucc} := by
  have hW := Flow.brokenRecordThrough_mem_brokenTrajectorySpace (hf.continuous (n := 2))
    (fun y ↦ strictAnti_negGradientFlow g hf (x := y)) hxne
    (fun j ↦ negGradientFlow_eq_self g hf (hxc j)) hz hc
  have hB := negGradientBrokenTrajectoryBreaks_brokenRecordThrough g hf hxc hxne hz hdense hc
  filter_upwards [eventually_brokenTrajectoryLevelPoint_negGradientFlow_eq_imp g hf hisol hdense
    hW] with w himp
  ext q
  rw [mem_negGradientBrokenTrajectoryBreaks]
  constructor
  · rintro ⟨hq, h0, hl, h⟩
    have hmem : q ∈ negGradientBrokenTrajectoryBreaks g hf c (x 0) (x (Fin.last (k + 1)))
        (Flow.brokenRecordThrough (negGradientFlow g hf) f c x z) := ⟨hq, h0, hl, himp q hq h⟩
    rw [hB] at hmem
    obtain ⟨j, rfl⟩ := hmem
    exact ⟨j, h, rfl⟩
  · rintro ⟨j, h, rfl⟩
    have hmem : x j.succ.castSucc ∈ negGradientBrokenTrajectoryBreaks g hf c (x 0)
        (x (Fin.last (k + 1))) (Flow.brokenRecordThrough (negGradientFlow g hf) f c x z) :=
      hB ▸ ⟨j, rfl⟩
    exact ⟨hmem.1, hmem.2.1, hmem.2.2.1, h⟩

/-- **Near the record through a chain, the number of breaks of a broken trajectory is the number of
points of the chain through which it passes.** Under the hypotheses of
`SymplecticGeometry.eventually_negGradientBrokenTrajectoryBreaks_eq`, every broken trajectory `w`
near the record through the chain `x : Fin (k + 2) → M` has as many breaks as there are `j < k`
such that its point on the level `f (x (j + 1))` is `x (j + 1)`: the condition under which the
corner coordinate of `x (j + 1)` in `SymplecticGeometry.IsMorseSmaleGradient.exists_levelChart`
vanishes. -/
theorem eventually_negGradientBrokenTrajectoryNumBreaks_eq :
    ∀ᶠ w in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f c (x 0) (x (Fin.last (k + 1)))]
        Flow.brokenRecordThrough (negGradientFlow g hf) f c x z,
      negGradientBrokenTrajectoryNumBreaks g hf c (x 0) (x (Fin.last (k + 1))) w =
        {j : Fin k | (negGradientFlow g hf).brokenTrajectoryLevelPoint f (x 0)
          (x (Fin.last (k + 1))) ((c ⁻¹' Ioo (f (x (Fin.last (k + 1)))) (f (x 0))).domRestrict c)
            w (f (x j.succ.castSucc)) = x j.succ.castSucc}.ncard := by
  have hinj := (Flow.strictAnti_apply_of_chain_of_strictAnti (hf.continuous (n := 2))
    (fun y ↦ strictAnti_negGradientFlow g hf (x := y)) hxne hz).injective.of_comp
  filter_upwards [eventually_negGradientBrokenTrajectoryBreaks_eq g hf hxc hxne hz hdense hc hisol]
    with w hw
  rw [negGradientBrokenTrajectoryNumBreaks_def, hw, Set.ncard_image_of_injective _
    fun i j h ↦ Fin.succ_injective _ (Fin.castSucc_injective _ (hinj h))]

end Through

/-- **A broken trajectory without breaks is unbroken.** Let `lv` be levels dense between `f y` and
`f x`, none of those strictly between `f y` and `f x` a critical value. A point of the space of
broken trajectories from `x` to `y` on the levels of `lv` that has no breaks is the record of a
trajectory from `x` to `y`. -/
theorem mem_trajectoryRecords_of_negGradientBrokenTrajectoryNumBreaks_eq_zero {I : Type*}
    {lv : I → ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f y) (f x), ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i)
    {w : lv ⁻¹' Ioo (f y) (f x) → M}
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f lv x y)
    (h0 : negGradientBrokenTrajectoryNumBreaks g hf lv x y w = 0) :
    w ∈ (negGradientFlow g hf).trajectoryRecords f x y
      ((lv ⁻¹' Ioo (f y) (f x)).domRestrict lv) := by
  obtain ⟨k, p, z, rfl, rfl, hpc, hpne, hz, rfl⟩ :=
    exists_eq_brokenRecordThrough_negGradientFlow g hf hdense hlv hw
  have hc : ∀ i : lv ⁻¹' Ioo (f (p (Fin.last (k + 1)))) (f (p 0)), ∀ j, lv i ≠ f (p j) :=
    fun i j ↦ (hlv i _ (hpc j)).symm
  rw [negGradientBrokenTrajectoryNumBreaks_brokenRecordThrough g hf hpc hpne hz hdense hc] at h0
  subst h0
  exact Flow.mem_trajectoryRecords_of_chain_one rfl rfl hz
    (Flow.apply_brokenRecordThrough_and_exists (hf.continuous (n := 2))
      (fun _ ↦ strictAnti_negGradientFlow g hf) hz hc)

/-- **An unbroken trajectory has no breaks.** For `x ≠ y` and levels `c` dense between `f y` and
`f x`, the record of a trajectory of the negative gradient flow from `x` to `y` passes through no
critical point other than `x` and `y`. -/
theorem negGradientBrokenTrajectoryBreaks_eq_empty_of_mem_trajectoryRecords
    (hdense : Ioo (f y) (f x) ⊆ closure (range c)) (hxy : x ≠ y) {w : c ⁻¹' Ioo (f y) (f x) → M}
    (hw : w ∈ (negGradientFlow g hf).trajectoryRecords f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c)) :
    negGradientBrokenTrajectoryBreaks g hf c x y w = ∅ := by
  refine eq_empty_of_forall_notMem fun q ⟨hq, hqx, hqy, h⟩ ↦ ?_
  by_cases hxq : f x ≤ f q
  · exact hqx (h.symm.trans (Flow.brokenTrajectoryLevelPoint_of_apply_le hxq))
  by_cases hqy' : f q ≤ f y
  · exact hqy (h.symm.trans (Flow.brokenTrajectoryLevelPoint_of_le_apply (hf.continuous (n := 2))
      (fun _ ↦ strictAnti_negGradientFlow g hf)
      (trajectoryRecords_negGradientFlow_subset_brokenTrajectoryRecords g hf hxy _ hw) hqy'))
  have hm := brokenTrajectoryLevelPoint_negGradientFlow_mem_of_mem_trajectoryRecords g hf hdense
    hw ⟨not_le.1 hqy', not_le.1 hxq⟩
  rw [h] at hm
  exact hqx (Flow.eq_of_mem_unstableSet (negGradientFlow_eq_self g hf hq) hm.1)

/-- **The unbroken trajectories form an open set.** Let the critical points of `f` be isolated,
and `lv` be levels dense between `f y` and `f x`, none of those strictly between `f y` and `f x` a
critical value. In the space of broken trajectories of the negative gradient flow from `x` to `y`
on the levels of `lv`, the records of trajectories from `x` to `y` form an open set. Tau Ceti's
analogue for pairs of points on two levels is the private `isOpen_setOf_fst_mem`
(`TauCeti/Geometry/Manifold/Morse/Boundary/SignedDifferential.lean`). -/
theorem isOpen_preimage_val_trajectoryRecords_negGradientFlow
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    {I : Type*} {lv : I → ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f y) (f x), ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i) :
    IsOpen (((↑) : (negGradientFlow g hf).brokenTrajectorySpace f lv x y →
        (lv ⁻¹' Ioo (f y) (f x) → M)) ⁻¹'
      (negGradientFlow g hf).trajectoryRecords f x y
        ((lv ⁻¹' Ioo (f y) (f x)).domRestrict lv)) := by
  refine isOpen_iff_mem_nhds.2 fun ⟨w₀, hw₀⟩ h₀ ↦ preimage_coe_mem_nhds_subtype.2 ?_
  have hE := negGradientBrokenTrajectoryBreaks_eq_empty_of_mem_trajectoryRecords g hf hdense
    (Flow.mem_brokenTrajectorySpace.1 hw₀).1 h₀
  filter_upwards [self_mem_nhdsWithin,
    eventually_brokenTrajectoryLevelPoint_negGradientFlow_eq_imp g hf hisol hdense hw₀]
    with w hw himp
  refine mem_trajectoryRecords_of_negGradientBrokenTrajectoryNumBreaks_eq_zero g hf hdense hlv hw ?_
  have hE' : negGradientBrokenTrajectoryBreaks g hf lv x y w = ∅ :=
    eq_empty_of_forall_notMem fun q ⟨hq, hqx, hqy, h⟩ ↦
      (eq_empty_iff_forall_notMem.1 hE) q ⟨hq, hqx, hqy, himp q hq h⟩
  rw [negGradientBrokenTrajectoryNumBreaks_def, hE', ncard_empty]

/-- **The breaks lie strictly between the ends.** A break `q` of a broken trajectory of the
negative gradient flow from `x` to `y` on the levels of `c` has its value in `(f y, f x)`. -/
theorem mem_Ioo_of_mem_negGradientBrokenTrajectoryBreaks {w : c ⁻¹' Ioo (f y) (f x) → M}
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectoryRecords f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c)) {q : M}
    (hq : q ∈ negGradientBrokenTrajectoryBreaks g hf c x y w) : f q ∈ Ioo (f y) (f x) := by
  obtain ⟨-, hqx, hqy, hq₀⟩ := hq
  refine ⟨lt_of_not_ge fun hle ↦ hqy ?_, lt_of_not_ge fun hle ↦ hqx ?_⟩
  · rw [← hq₀]
    exact Flow.brokenTrajectoryLevelPoint_of_le_apply (hf.continuous (n := 2))
      (fun _ ↦ strictAnti_negGradientFlow g hf) hw hle
  · rw [← hq₀]
    exact Flow.brokenTrajectoryLevelPoint_of_apply_le hle

/-- **A trajectory broken once passes through no other critical point between its ends.** If a
broken trajectory of the negative gradient flow from `x` to `y` has the single break `r`, then
every critical point `s` with its value in `(f y, f x)` through which it passes is `r`. -/
theorem eq_of_negGradientBrokenTrajectoryBreaks_eq_singleton {w : c ⁻¹' Ioo (f y) (f x) → M}
    {r : M} (hwr : negGradientBrokenTrajectoryBreaks g hf c x y w = {r}) {s : M}
    (hs : s ∈ criticalPoints 𝓘(ℝ, E) f)
    (hs₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f s) = s)
    (hsI : f s ∈ Ioo (f y) (f x)) : s = r := by
  have : s ∈ negGradientBrokenTrajectoryBreaks g hf c x y w :=
    (mem_negGradientBrokenTrajectoryBreaks g hf).2
      ⟨hs, fun h ↦ hsI.2.ne (by rw [h]), fun h ↦ hsI.1.ne' (by rw [h]), hs₀⟩
  rwa [hwr, mem_singleton_iff] at this

end SymplecticGeometry

end
