/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.Concatenation
import TauCeti.Data.Fin.Basic

/-!
# Spaces of broken trajectories of a flow with a strict Lyapunov function

Let `φ` be a flow of `ℝ` on a `T₁` space `M` and `f : M → ℝ` a continuous strict Lyapunov function
of `φ`, and let `c : ι → ℝ` be levels. The **space of broken trajectories** from `x` to `y`
(`Flow.brokenTrajectorySpace`) is empty for `x = y`, and otherwise the set of records of broken
trajectories from `x` to `y` (`Flow.brokenTrajectoryRecords`) on the levels of `c` strictly
between `f y` and `f x`. Its **boundary** (`Flow.brokenTrajectorySpaceBoundary`) is the set of
records that come from a broken trajectory with at least two components. Records from `x` to `z`
and from `z` to `y` are **concatenated** at `z` by Tau Ceti's `TauCeti.concatLevelRecords`, when
no level of `c` is `f z`; this is a continuous map between the spaces
(`Flow.brokenTrajectorySpaceConcat`), it is associative and injective, and it lands in the
boundary. When no level of `c` is the value of a rest point, the boundary is the union, over the
rest points `z` with `f y < f z < f x`, of the images of the concatenations at `z`
(`Flow.brokenTrajectorySpaceBoundary_eq_iUnion_range`): a broken trajectory with at least two
components is the concatenation at its first breaking point of its first component and of the
broken trajectory formed by the others.

The definitions and the proofs follow Tau Ceti's, for the flow of an adapted pseudo-gradient, in
`TauCeti/Geometry/Manifold/Morse/Stable/Broken/TrajectorySpace.lean` and
`TauCeti/Geometry/Manifold/Morse/Stable/Concatenation.lean`, with rest points of the flow in place
of critical points of `f`: `Flow.chain_append`, `Flow.chain_concatLevelRecords` and
`Flow.concatLevelRecords_mem_brokenTrajectoryRecords` adapt
`TauCeti.IsAdaptedPseudoGradient.chain_append`,
`TauCeti.IsAdaptedPseudoGradient.chain_concatLevelRecords` and
`TauCeti.IsAdaptedPseudoGradient.concatLevelRecords_mem`;
`Flow.chain_append_of_domRestrict` glues any record whose parts above and below the level of
`q` lie on the two broken trajectories, by the argument of
`TauCeti.IsAdaptedPseudoGradient.exists_flow_append_eq_concatLevelRecords`, and
`Flow.chain_concatLevelRecords` and `Flow.mem_brokenTrajectoryRecords_of_domRestrict` are
deduced from it. The spaces, their concatenation
and its lemmas adapt `TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`,
`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceConcat` and their lemmas. The boundary
differs from Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary`, the
records that are not unbroken, which is contained in it; see `Flow.brokenTrajectorySpaceBoundary`.
The splitting of a point of the boundary, in
`Flow.brokenTrajectorySpaceBoundary_eq_iUnion_range`, follows the proof of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectoryRecords_eq_union` (in the file
`TauCeti/Geometry/Manifold/Morse/Stable/Concatenation.lean`, section `Split`), with rest points
in place of critical points and the boundary in place of the records that are not unbroken.
The injectivity of the concatenation and the description of the boundary adapt Tau Ceti's
`TauCeti/Geometry/Manifold/Morse/Stable/Broken/Boundary/Basic.lean`:
`Flow.brokenTrajectorySpaceConcat_injective` adapts
`TauCeti.IsAdaptedPseudoGradient.injective_morseBrokenTrajectorySpaceConcat`, and
`Flow.brokenTrajectorySpaceBoundary_eq_iUnion_range` adapts
`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary_eq_iUnion_range`, with rest
points in place of critical points.

## Main declarations

In the namespace `Flow`:

* `chain_append_of_domRestrict`: a record whose parts above and below `f q` lie on broken
  trajectories that meet at `q` lies on the glued broken trajectory.
* `chain_concatLevelRecords`, `concatLevelRecords_mem_brokenTrajectoryRecords`: the
  concatenation of records of broken trajectories records the glued broken trajectory.
* `mem_brokenTrajectoryRecords_of_domRestrict`: gluing at a rest point `q`, for a record whose
  restrictions to the levels above and below `f q` are records of broken trajectories that meet
  at `q`.
* `brokenTrajectorySpace`, `brokenTrajectorySpaceBoundary`: the space of broken trajectories and
  its boundary.
* `mem_brokenTrajectorySpaceBoundary_of_notMem_trajectoryRecords`: records that are not unbroken
  lie in the boundary.
* `brokenTrajectorySpaceConcat`: concatenation at a point, as a continuous map, with
  `brokenTrajectorySpaceConcat_assoc` and
  `brokenTrajectorySpaceConcat_mem_brokenTrajectorySpaceBoundary`.
* `brokenTrajectorySpaceConcat_injective`: concatenation is injective.
* `brokenTrajectorySpaceBoundary_eq_iUnion_range`: the boundary is the union of the images of the
  concatenations.

In the namespace `TauCeti`:

* `concatLevelRecords_injective`, `concatLevelRecords_inj`: concatenation of records is injective
  in both arguments.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1 (broken trajectories and their concatenation).
-/

public section

open Set TauCeti

namespace TauCeti

variable {M : Type*} {f : M → ℝ} {ι : Type*} {p q r : M} {c : ι → ℝ}

/-- **Concatenation of records is injective in both arguments** when `f r ≤ f q ≤ f p`: the first
record is the concatenation on the levels above `f q`, and the second one is the concatenation on
the levels below `f q`. -/
theorem concatLevelRecords_injective (hq : ∀ i, c i ≠ f q) (hrq : f r ≤ f q) (hqp : f q ≤ f p) :
    Function.Injective2 (concatLevelRecords (p := p) (r := r) c hq) := by
  intro a a' b b' h
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · have h' := congrFun h ⟨i, hrq.trans_lt i.property.1, i.property.2⟩
    rwa [concatLevelRecords_of_lt (i := ⟨i, _⟩) hq a b i.property.1,
      concatLevelRecords_of_lt (i := ⟨i, _⟩) hq a' b' i.property.1] at h'
  · have h' := congrFun h ⟨i, i.property.1, i.property.2.trans_le hqp⟩
    rwa [concatLevelRecords_of_gt (i := ⟨i, _⟩) hq a b i.property.2,
      concatLevelRecords_of_gt (i := ⟨i, _⟩) hq a' b' i.property.2] at h'

/-- When `f r ≤ f q ≤ f p`, two concatenations of records at `q` are equal if and only if their
first records are equal and their second records are equal. -/
theorem concatLevelRecords_inj (hq : ∀ i, c i ≠ f q) (hrq : f r ≤ f q) (hqp : f q ≤ f p)
    {a b : c ⁻¹' Ioo (f q) (f p) → M} {a' b' : c ⁻¹' Ioo (f r) (f q) → M} :
    concatLevelRecords c hq a a' = concatLevelRecords c hq b b' ↔ a = b ∧ a' = b' :=
  (concatLevelRecords_injective hq hrq hqp).eq_iff

end TauCeti

namespace Flow

variable {M : Type*} [TopologicalSpace M] {φ : Flow ℝ M} {f : M → ℝ} {ι : Type*}

/-! ### Concatenation of broken trajectories -/

section Concat

variable {p q r : M} {c : ι → ℝ} (hq : ∀ i, c i ≠ f q) {w₁ : c ⁻¹' Ioo (f q) (f p) → M}
  {w₂ : c ⁻¹' Ioo (f r) (f q) → M}

/-- **Two chains of rest points joined by trajectories, put end to end, form such a chain.** If
the chain `x₁` is joined by the orbits of the points `z₁ j`, the chain `x₂` by the orbits of the
points `z₂ j`, and `x₁` ends where `x₂` starts, then the chain `Fin.append (Fin.init x₁) x₂`
starts at `x₁ 0`, consists of rest points, has distinct neighbours, and is joined by the orbits
of the points `Fin.append z₁ z₂ j`. -/
theorem chain_append {k₁ : ℕ} {x₁ : Fin (k₁ + 1) → M}
    {z₁ : Fin k₁ → M} {k₂ : ℕ} {x₂ : Fin (k₂ + 1) → M} {z₂ : Fin k₂ → M}
    (h₁₂ : x₁ (Fin.last k₁) = x₂ 0) (hxc₁ : ∀ j t, φ t (x₁ j) = x₁ j)
    (hxne₁ : ∀ j : Fin k₁, x₁ j.castSucc ≠ x₁ j.succ)
    (hz₁ : ∀ j : Fin k₁, z₁ j ∈ φ.unstableSet (x₁ j.castSucc) ∩ φ.stableSet (x₁ j.succ))
    (hxc₂ : ∀ j t, φ t (x₂ j) = x₂ j) (hxne₂ : ∀ j : Fin k₂, x₂ j.castSucc ≠ x₂ j.succ)
    (hz₂ : ∀ j : Fin k₂, z₂ j ∈ φ.unstableSet (x₂ j.castSucc) ∩ φ.stableSet (x₂ j.succ)) :
    Fin.append (Fin.init x₁) x₂ (0 : Fin (k₁ + k₂ + 1)) = x₁ 0 ∧
      (∀ (j : Fin (k₁ + k₂ + 1)) t,
        φ t (Fin.append (Fin.init x₁) x₂ j) = Fin.append (Fin.init x₁) x₂ j) ∧
      (∀ j : Fin (k₁ + k₂),
        Fin.append (Fin.init x₁) x₂ j.castSucc ≠ Fin.append (Fin.init x₁) x₂ j.succ) ∧
      ∀ j : Fin (k₁ + k₂), Fin.append z₁ z₂ j ∈
        φ.unstableSet (Fin.append (Fin.init x₁) x₂ j.castSucc) ∩
          φ.stableSet (Fin.append (Fin.init x₁) x₂ j.succ) := by
  refine ⟨Fin.append_init_zero h₁₂, fun l ↦ ?_,
    Fin.forall_append_init_castSucc_succ (z₁ := z₁) (z₂ := z₂) (P := fun a b _ ↦ a ≠ b) h₁₂
      hxne₁ hxne₂,
    Fin.forall_append_init_castSucc_succ
      (P := fun a b y ↦ y ∈ φ.unstableSet a ∩ φ.stableSet b) h₁₂ hz₁ hz₂⟩
  rcases Fin.append_init_eq_or_eq l with ⟨l₁, h⟩ | ⟨l₂, h⟩
  · exact h ▸ hxc₁ l₁
  · exact h ▸ hxc₂ l₂

include hq in
/-- **Gluing two broken trajectories along a record.** Let no level of `c` be `f q`. If the
points of `w` on the levels above `f q` are recorded along the chain `x₁` of rest points from `p`
to `q`, joined by the orbits of the points `z₁ j`, and those on the levels below `f q` along the
chain `x₂` from `q` to `r`, joined by the orbits of the points `z₂ j`, then `w` is recorded
along the chain `Fin.append (Fin.init x₁) x₂` from `p` to `r`, joined by the orbits of the
points `Fin.append z₁ z₂ j`. -/
theorem chain_append_of_domRestrict {w : ι → M} {k₁ : ℕ} {x₁ : Fin (k₁ + 1) → M}
    {z₁ : Fin k₁ → M} (hx0₁ : x₁ 0 = p) (hxk₁ : x₁ (Fin.last k₁) = q)
    (hxc₁ : ∀ j t, φ t (x₁ j) = x₁ j) (hxne₁ : ∀ j : Fin k₁, x₁ j.castSucc ≠ x₁ j.succ)
    (hz₁ : ∀ j : Fin k₁, z₁ j ∈ φ.unstableSet (x₁ j.castSucc) ∩ φ.stableSet (x₁ j.succ))
    (hw₁ : ∀ i : c ⁻¹' Ioi (f q), f (w i) = c i ∧ ∃ j t, φ t (z₁ j) = w i)
    {k₂ : ℕ} {x₂ : Fin (k₂ + 1) → M} {z₂ : Fin k₂ → M} (hx0₂ : x₂ 0 = q)
    (hxk₂ : x₂ (Fin.last k₂) = r) (hxc₂ : ∀ j t, φ t (x₂ j) = x₂ j)
    (hxne₂ : ∀ j : Fin k₂, x₂ j.castSucc ≠ x₂ j.succ)
    (hz₂ : ∀ j : Fin k₂, z₂ j ∈ φ.unstableSet (x₂ j.castSucc) ∩ φ.stableSet (x₂ j.succ))
    (hw₂ : ∀ i : c ⁻¹' Iio (f q), f (w i) = c i ∧ ∃ j t, φ t (z₂ j) = w i) :
    Fin.append (Fin.init x₁) x₂ (0 : Fin (k₁ + k₂ + 1)) = p ∧
      Fin.append (Fin.init x₁) x₂ (Fin.last (k₁ + k₂)) = r ∧
      (∀ (j : Fin (k₁ + k₂ + 1)) t,
        φ t (Fin.append (Fin.init x₁) x₂ j) = Fin.append (Fin.init x₁) x₂ j) ∧
      (∀ j : Fin (k₁ + k₂),
        Fin.append (Fin.init x₁) x₂ j.castSucc ≠ Fin.append (Fin.init x₁) x₂ j.succ) ∧
      (∀ j : Fin (k₁ + k₂), Fin.append z₁ z₂ j ∈
        φ.unstableSet (Fin.append (Fin.init x₁) x₂ j.castSucc) ∩
          φ.stableSet (Fin.append (Fin.init x₁) x₂ j.succ)) ∧
      ∀ i, f (w i) = c i ∧ ∃ j t, φ t (Fin.append z₁ z₂ j) = w i := by
  -- The broken trajectory runs through the first one up to `q`, and then through the second one.
  obtain ⟨h0, hxc, hxne, hz⟩ :=
    chain_append (hxk₁.trans hx0₂.symm) hxc₁ hxne₁ hz₁ hxc₂ hxne₂ hz₂
  refine ⟨h0.trans hx0₁, Fin.append_init_last.trans hxk₂, hxc, hxne, hz, fun i ↦ ?_⟩
  rcases (hq i).lt_or_gt with h | h
  · obtain ⟨hwc, j, t, ht⟩ := hw₂ ⟨i, h⟩
    exact ⟨hwc, Fin.natAdd k₁ j, t, by rwa [Fin.append_right]⟩
  · obtain ⟨hwc, j, t, ht⟩ := hw₁ ⟨i, h⟩
    exact ⟨hwc, Fin.castAdd k₂ j, t, by rwa [Fin.append_left]⟩

/-- **The glued chain of two broken trajectories records their concatenation.** If `w₁` is
recorded along the chain `x₁` of rest points from `p` to `q`, joined by the orbits of the points
`z₁ j`, and `w₂` along the chain `x₂` from `q` to `r`, joined by the orbits of the points `z₂ j`,
then the concatenation of `w₁` and `w₂` at `q` is recorded along the chain
`Fin.append (Fin.init x₁) x₂` from `p` to `r`, joined by the orbits of the points
`Fin.append z₁ z₂ j`. -/
theorem chain_concatLevelRecords {k₁ : ℕ} {x₁ : Fin (k₁ + 1) → M} {z₁ : Fin k₁ → M}
    (hx0₁ : x₁ 0 = p) (hxk₁ : x₁ (Fin.last k₁) = q) (hxc₁ : ∀ j t, φ t (x₁ j) = x₁ j)
    (hxne₁ : ∀ j : Fin k₁, x₁ j.castSucc ≠ x₁ j.succ)
    (hz₁ : ∀ j : Fin k₁, z₁ j ∈ φ.unstableSet (x₁ j.castSucc) ∩ φ.stableSet (x₁ j.succ))
    (hw₁ : ∀ i, f (w₁ i) = c i ∧ ∃ j t, φ t (z₁ j) = w₁ i)
    {k₂ : ℕ} {x₂ : Fin (k₂ + 1) → M} {z₂ : Fin k₂ → M} (hx0₂ : x₂ 0 = q)
    (hxk₂ : x₂ (Fin.last k₂) = r) (hxc₂ : ∀ j t, φ t (x₂ j) = x₂ j)
    (hxne₂ : ∀ j : Fin k₂, x₂ j.castSucc ≠ x₂ j.succ)
    (hz₂ : ∀ j : Fin k₂, z₂ j ∈ φ.unstableSet (x₂ j.castSucc) ∩ φ.stableSet (x₂ j.succ))
    (hw₂ : ∀ i, f (w₂ i) = c i ∧ ∃ j t, φ t (z₂ j) = w₂ i) :
    Fin.append (Fin.init x₁) x₂ (0 : Fin (k₁ + k₂ + 1)) = p ∧
      Fin.append (Fin.init x₁) x₂ (Fin.last (k₁ + k₂)) = r ∧
      (∀ (j : Fin (k₁ + k₂ + 1)) t,
        φ t (Fin.append (Fin.init x₁) x₂ j) = Fin.append (Fin.init x₁) x₂ j) ∧
      (∀ j : Fin (k₁ + k₂),
        Fin.append (Fin.init x₁) x₂ j.castSucc ≠ Fin.append (Fin.init x₁) x₂ j.succ) ∧
      (∀ j : Fin (k₁ + k₂), Fin.append z₁ z₂ j ∈
        φ.unstableSet (Fin.append (Fin.init x₁) x₂ j.castSucc) ∩
          φ.stableSet (Fin.append (Fin.init x₁) x₂ j.succ)) ∧
      ∀ i, f (concatLevelRecords c hq w₁ w₂ i) = c i ∧
        ∃ j t, φ t (Fin.append z₁ z₂ j) = concatLevelRecords c hq w₁ w₂ i := by
  refine chain_append_of_domRestrict (c := (c ⁻¹' Ioo (f r) (f p)).domRestrict c)
    (fun i ↦ hq i) hx0₁ hxk₁ hxc₁ hxne₁ hz₁ (fun i ↦ ?_) hx0₂ hxk₂ hxc₂ hxne₂ hz₂ fun i ↦ ?_
  · rw [concatLevelRecords_of_lt hq w₁ w₂ i.property]
    exact hw₁ _
  · rw [concatLevelRecords_of_gt hq w₁ w₂ i.property]
    exact hw₂ _

/-- **The concatenation of records of broken trajectories records a broken trajectory**, through
the two chains of rest points put end to end. -/
theorem concatLevelRecords_mem_brokenTrajectoryRecords
    (hw₁ : w₁ ∈ φ.brokenTrajectoryRecords f p q ((c ⁻¹' Ioo (f q) (f p)).domRestrict c))
    (hw₂ : w₂ ∈ φ.brokenTrajectoryRecords f q r ((c ⁻¹' Ioo (f r) (f q)).domRestrict c)) :
    concatLevelRecords c hq w₁ w₂ ∈
      φ.brokenTrajectoryRecords f p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) := by
  obtain ⟨k₁, x₁, z₁, hx0₁, hxk₁, hxc₁, hxne₁, hz₁, hrec₁⟩ := mem_brokenTrajectoryRecords.1 hw₁
  obtain ⟨k₂, x₂, z₂, hx0₂, hxk₂, hxc₂, hxne₂, hz₂, hrec₂⟩ := mem_brokenTrajectoryRecords.1 hw₂
  exact mem_brokenTrajectoryRecords.2 ⟨k₁ + k₂, (Fin.append (Fin.init x₁) x₂ :), _,
    chain_concatLevelRecords hq hx0₁ hxk₁ hxc₁ hxne₁ hz₁ hrec₁ hx0₂ hxk₂ hxc₂ hxne₂ hz₂ hrec₂⟩

include hq in
/-- **Gluing records of broken trajectories at a rest point.** Let no level of `c` be `f q`. If
the restriction of `w` to the levels above `f q` records a broken trajectory from `p` to `q`, and
its restriction to the levels below `f q` records a broken trajectory from `q` to `r`, then `w`
records a broken trajectory from `p` to `r`, through the two chains put end to end. -/
theorem mem_brokenTrajectoryRecords_of_domRestrict {w : ι → M}
    (h₁ : (c ⁻¹' Ioi (f q)).domRestrict w ∈
      φ.brokenTrajectoryRecords f p q ((c ⁻¹' Ioi (f q)).domRestrict c))
    (h₂ : (c ⁻¹' Iio (f q)).domRestrict w ∈
      φ.brokenTrajectoryRecords f q r ((c ⁻¹' Iio (f q)).domRestrict c)) :
    w ∈ φ.brokenTrajectoryRecords f p r c := by
  obtain ⟨k₁, x₁, z₁, hx0₁, hxk₁, hxc₁, hxne₁, hz₁, hrec₁⟩ := mem_brokenTrajectoryRecords.1 h₁
  obtain ⟨k₂, x₂, z₂, hx0₂, hxk₂, hxc₂, hxne₂, hz₂, hrec₂⟩ := mem_brokenTrajectoryRecords.1 h₂
  exact mem_brokenTrajectoryRecords.2 ⟨k₁ + k₂, _, _, chain_append_of_domRestrict hq hx0₁ hxk₁
    hxc₁ hxne₁ hz₁ hrec₁ hx0₂ hxk₂ hxc₂ hxne₂ hz₂ hrec₂⟩

end Concat

/-! ### The spaces of broken trajectories -/

section Spaces

variable (φ f) (c : ι → ℝ)

/-- **The space of broken trajectories from `x` to `y`**: empty if `x = y`, and otherwise the
records of the broken trajectories from `x` to `y` on the levels of `c` strictly between `f y` and
`f x`. -/
def brokenTrajectorySpace (x y : M) : Set (c ⁻¹' Ioo (f y) (f x) → M) :=
  {w | x ≠ y ∧ w ∈ φ.brokenTrajectoryRecords f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c)}

/-- **The boundary of the space of broken trajectories from `x` to `y`**: the records that come
from a broken trajectory with at least two components, that is a chain of rest points
`x = x' 0, …, x' k = y` with `2 ≤ k`.

Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary` is instead the
set of records that are not records of an unbroken trajectory. That set is contained in this one
(`Flow.mem_brokenTrajectorySpaceBoundary_of_notMem_trajectoryRecords`), but the two can differ:
when no level of `c` lies strictly between `f y` and `f x`, the only record is the empty family,
which records every unbroken trajectory from `x` to `y`, and it lies in this boundary as soon as
a broken trajectory with two components runs from `x` to `y`. This choice makes every
concatenation lie in the boundary
(`Flow.brokenTrajectorySpaceConcat_mem_brokenTrajectorySpaceBoundary`), whatever the levels. -/
def brokenTrajectorySpaceBoundary (x y : M) : Set (φ.brokenTrajectorySpace f c x y) :=
  {w | ∃ k, 2 ≤ k ∧ ∃ (x' : Fin (k + 1) → M) (z : Fin k → M), x' 0 = x ∧ x' (Fin.last k) = y ∧
    (∀ j t, φ t (x' j) = x' j) ∧ (∀ j : Fin k, x' j.castSucc ≠ x' j.succ) ∧
    (∀ j : Fin k, z j ∈ φ.unstableSet (x' j.castSucc) ∩ φ.stableSet (x' j.succ)) ∧
    ∀ i, f ((w : c ⁻¹' Ioo (f y) (f x) → M) i) = (c ⁻¹' Ioo (f y) (f x)).domRestrict c i ∧
      ∃ j t, φ t (z j) = (w : c ⁻¹' Ioo (f y) (f x) → M) i}

variable {φ f c} {x y : M}

/-- Membership in a space of broken trajectories. -/
@[simp]
theorem mem_brokenTrajectorySpace {w : c ⁻¹' Ioo (f y) (f x) → M} :
    w ∈ φ.brokenTrajectorySpace f c x y ↔
      x ≠ y ∧ w ∈ φ.brokenTrajectoryRecords f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) :=
  Iff.rfl

/-- Membership in the boundary of a space of broken trajectories. -/
theorem mem_brokenTrajectorySpaceBoundary {w : φ.brokenTrajectorySpace f c x y} :
    w ∈ φ.brokenTrajectorySpaceBoundary f c x y ↔
      ∃ k, 2 ≤ k ∧ ∃ (x' : Fin (k + 1) → M) (z : Fin k → M), x' 0 = x ∧ x' (Fin.last k) = y ∧
        (∀ j t, φ t (x' j) = x' j) ∧ (∀ j : Fin k, x' j.castSucc ≠ x' j.succ) ∧
        (∀ j : Fin k, z j ∈ φ.unstableSet (x' j.castSucc) ∩ φ.stableSet (x' j.succ)) ∧
        ∀ i, f ((w : c ⁻¹' Ioo (f y) (f x) → M) i) = (c ⁻¹' Ioo (f y) (f x)).domRestrict c i ∧
          ∃ j t, φ t (z j) = (w : c ⁻¹' Ioo (f y) (f x) → M) i :=
  Iff.rfl

/-- The space of broken trajectories from a point to itself is empty. -/
@[simp]
theorem brokenTrajectorySpace_self (x : M) : φ.brokenTrajectorySpace f c x x = ∅ :=
  eq_empty_of_forall_notMem fun _ hw ↦ hw.1 rfl

/-- The space of broken trajectories from `x` to `y` is contained in the records of broken
trajectories from `x` to `y`. -/
theorem brokenTrajectorySpace_subset (x y : M) :
    φ.brokenTrajectorySpace f c x y ⊆
      φ.brokenTrajectoryRecords f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) :=
  fun _ hw ↦ hw.2

/-- **The records that are not unbroken lie in the boundary.** A point of the space of broken
trajectories from `x` to `y` that is not the record of an unbroken trajectory from `x` to `y`
comes from a broken trajectory with at least two components. -/
theorem mem_brokenTrajectorySpaceBoundary_of_notMem_trajectoryRecords
    {w : φ.brokenTrajectorySpace f c x y}
    (hw : (w : c ⁻¹' Ioo (f y) (f x) → M) ∉
      φ.trajectoryRecords f x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c)) :
    w ∈ φ.brokenTrajectorySpaceBoundary f c x y := by
  obtain ⟨hxy, hw'⟩ := w.property
  obtain ⟨k, x', z, hx0, hxk, hxc, hxne, hz, hrec⟩ :=
    (mem_trajectoryRecords_or_exists_chain hxy hw').resolve_left hw
  exact ⟨k + 2, by omega, x', z, hx0, hxk, hxc, hxne, hz, hrec⟩

variable [T1Space M] (hf : Continuous f) (hanti : ∀ y, Antitone fun t ↦ f (φ t y))
  (hrest : ∀ y, (∀ t, f (φ t y) = f y) → ∀ t, φ t y = y)
include hf hanti hrest

/-- Along a space of broken trajectories, `f` decreases strictly from the source to the target. -/
theorem value_lt_of_mem_brokenTrajectorySpace {w : c ⁻¹' Ioo (f y) (f x) → M}
    (hw : w ∈ φ.brokenTrajectorySpace f c x y) : f y < f x :=
  value_lt_of_mem_brokenTrajectoryRecords hf hanti hrest hw.1 hw.2

/-- The space of broken trajectories from `x` to `y` is empty when `f x ≤ f y`, since `f`
decreases strictly along it. -/
theorem brokenTrajectorySpace_eq_empty_of_value_le (hxy : f x ≤ f y) :
    φ.brokenTrajectorySpace f c x y = ∅ :=
  eq_empty_of_forall_notMem fun _ hw ↦
    (value_lt_of_mem_brokenTrajectorySpace hf hanti hrest hw).not_ge hxy

/-- **Without an intermediate value of a rest point the boundary is empty.** If no rest point of
`φ` takes a value strictly between `f y` and `f x`, no broken trajectory from `x` to `y` has two
components: `f` decreases strictly along its chain, so the rest point after the first step would
take such a value. -/
theorem brokenTrajectorySpaceBoundary_eq_empty_of_forall_notMem
    (hval : ∀ z, (∀ t, φ t z = z) → f z ∉ Ioo (f y) (f x)) :
    φ.brokenTrajectorySpaceBoundary f c x y = ∅ := by
  refine eq_empty_of_forall_notMem fun w hw ↦ ?_
  obtain ⟨k, hk, x', z, hx0, hxk, hxc, hxne, hz, -⟩ := hw
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine hval (x' 1) (hxc 1) ?_
  rw [← hx0, ← hxk]
  exact value_apply_one_mem_Ioo_of_chain hf hanti hrest hxne hz

variable {z : M}

/-- **Concatenation of broken trajectories at `z`** on the spaces of broken trajectories. It
requires that no level of `c` is the level `f z`, which holds when `z` is a rest point and no
level of `c` is the value of a rest point. -/
noncomputable def brokenTrajectorySpaceConcat (hz : ∀ i, c i ≠ f z) :
    C(φ.brokenTrajectorySpace f c x z × φ.brokenTrajectorySpace f c z y,
      φ.brokenTrajectorySpace f c x y) where
  toFun w := ⟨concatLevelRecords c hz w.1.val w.2.val,
    fun h ↦ ((value_lt_of_mem_brokenTrajectorySpace hf hanti hrest w.2.property).trans
      (value_lt_of_mem_brokenTrajectorySpace hf hanti hrest w.1.property)).ne' (congrArg f h),
    concatLevelRecords_mem_brokenTrajectoryRecords hz w.1.property.2 w.2.property.2⟩
  continuous_toFun := ((continuous_concatLevelRecords hz).comp
    (continuous_subtypeVal.prodMap continuous_subtypeVal)).subtype_mk _

/-- The record underlying a concatenation is the concatenation of the records. -/
@[simp]
theorem coe_brokenTrajectorySpaceConcat_apply (hz : ∀ i, c i ≠ f z)
    (w : φ.brokenTrajectorySpace f c x z × φ.brokenTrajectorySpace f c z y) :
    (brokenTrajectorySpaceConcat hf hanti hrest hz w : c ⁻¹' Ioo (f y) (f x) → M) =
      concatLevelRecords c hz w.1.val w.2.val :=
  (rfl)

/-- **Concatenation of broken trajectories is associative.** -/
theorem brokenTrajectorySpaceConcat_assoc {s : M} (hz : ∀ i, c i ≠ f z) (hs : ∀ i, c i ≠ f s)
    (a : φ.brokenTrajectorySpace f c x z) (b : φ.brokenTrajectorySpace f c z s)
    (d : φ.brokenTrajectorySpace f c s y) :
    brokenTrajectorySpaceConcat hf hanti hrest hs
        (brokenTrajectorySpaceConcat hf hanti hrest hz (a, b), d) =
      brokenTrajectorySpaceConcat hf hanti hrest hz
        (a, brokenTrajectorySpaceConcat hf hanti hrest hs (b, d)) :=
  Subtype.ext <| by
    simpa only [coe_brokenTrajectorySpaceConcat_apply] using
      concatLevelRecords_assoc hz hs
        (value_lt_of_mem_brokenTrajectorySpace hf hanti hrest b.property).le _ _ _

/-- **Concatenations lie in the boundary.** A concatenation at `z` of broken trajectories from `x`
to `z` and from `z` to `y` comes from a broken trajectory with at least two components: each
factor has at least one, since `x ≠ z` and `z ≠ y`. -/
theorem brokenTrajectorySpaceConcat_mem_brokenTrajectorySpaceBoundary (hz : ∀ i, c i ≠ f z)
    (w : φ.brokenTrajectorySpace f c x z × φ.brokenTrajectorySpace f c z y) :
    brokenTrajectorySpaceConcat hf hanti hrest hz w ∈ φ.brokenTrajectorySpaceBoundary f c x y := by
  obtain ⟨⟨w₁, hxz, hw₁⟩, ⟨w₂, hzy, hw₂⟩⟩ := w
  obtain ⟨k₁, x₁, z₁, hx0₁, hxk₁, hxc₁, hxne₁, hz₁, hrec₁⟩ := mem_brokenTrajectoryRecords.1 hw₁
  obtain ⟨k₂, x₂, z₂, hx0₂, hxk₂, hxc₂, hxne₂, hz₂, hrec₂⟩ := mem_brokenTrajectoryRecords.1 hw₂
  -- A chain from a point to a different one has at least one step.
  have hk₁ : k₁ ≠ 0 := by rintro rfl; exact hxz (hx0₁.symm.trans hxk₁)
  have hk₂ : k₂ ≠ 0 := by rintro rfl; exact hzy (hx0₂.symm.trans hxk₂)
  refine mem_brokenTrajectorySpaceBoundary.2 ⟨k₁ + k₂, by omega, (Fin.append (Fin.init x₁) x₂ :),
    Fin.append z₁ z₂, ?_⟩
  simp only [coe_brokenTrajectorySpaceConcat_apply]
  exact chain_concatLevelRecords hz hx0₁ hxk₁ hxc₁ hxne₁ hz₁ hrec₁ hx0₂ hxk₂ hxc₂ hxne₂ hz₂ hrec₂

/-- **Concatenation of broken trajectories is injective**: a concatenation at `z` is its first
factor on the levels above `f z` and its second factor on the levels below `f z`. -/
theorem brokenTrajectorySpaceConcat_injective (hz : ∀ i, c i ≠ f z) :
    Function.Injective (brokenTrajectorySpaceConcat (x := x) (y := y) hf hanti hrest hz) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h' := congrArg Subtype.val h
  simp only [coe_brokenTrajectorySpaceConcat_apply] at h'
  obtain ⟨h₁, h₂⟩ := (concatLevelRecords_inj hz
    (value_lt_of_mem_brokenTrajectorySpace hf hanti hrest b.property).le
    (value_lt_of_mem_brokenTrajectorySpace hf hanti hrest a.property).le).1 h'
  exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)

/-- **Splitting a broken trajectory with at least two components at its first breaking point.**
Let no level of `c` be the value of a rest point. A point of the boundary of the space of broken
trajectories from `x` to `y`, through the chain `x = x' 0, x' 1, …, x' (k + 2) = y`, is the
concatenation at the rest point `x' 1` of the trajectory from `x` to `x' 1` formed by its first
component and of the broken trajectory from `x' 1` to `y` formed by the others. -/
private theorem mem_iUnion_range_brokenTrajectorySpaceConcat_of_chain
    (hc : ∀ z, (∀ t, φ t z = z) → ∀ i, c i ≠ f z) {w : φ.brokenTrajectorySpace f c x y} {k : ℕ}
    {x' : Fin (k + 2 + 1) → M} {z : Fin (k + 2) → M} (hx0 : x' 0 = x)
    (hxk : x' (Fin.last (k + 2)) = y) (hxc : ∀ j t, φ t (x' j) = x' j)
    (hxne : ∀ j : Fin (k + 2), x' j.castSucc ≠ x' j.succ)
    (hz : ∀ j : Fin (k + 2), z j ∈ φ.unstableSet (x' j.castSucc) ∩ φ.stableSet (x' j.succ))
    (hw : ∀ i, f ((w : c ⁻¹' Ioo (f y) (f x) → M) i) = (c ⁻¹' Ioo (f y) (f x)).domRestrict c i ∧
      ∃ j t, φ t (z j) = (w : c ⁻¹' Ioo (f y) (f x) → M) i) :
    w ∈ ⋃ (q : M) (hq : (∀ t, φ t q = q) ∧ f q ∈ Ioo (f y) (f x)),
      range (brokenTrajectorySpaceConcat hf hanti hrest (hc q hq.1)) := by
  set q := x' 1
  have hfq : f q ∈ Ioo (f y) (f x) := by
    rw [← hx0, ← hxk]
    exact value_apply_one_mem_Ioo_of_chain hf hanti hrest hxne hz
  have hxq : x ≠ q := fun h ↦ hfq.2.ne (congrArg f h).symm
  have hqy : q ≠ y := fun h ↦ hfq.1.ne' (congrArg f h)
  -- The part of the record above `f q` and the part below it.
  have h₁ : (fun i : c ⁻¹' Ioo (f q) (f x) ↦ (w : c ⁻¹' Ioo (f y) (f x) → M)
      ⟨i, hfq.1.trans i.property.1, i.property.2⟩) ∈ φ.brokenTrajectorySpace f c x q := by
    refine ⟨hxq, trajectoryRecords_subset_brokenTrajectoryRecords (hx0 ▸ hxc 0) (hxc 1) hxq _ ?_⟩
    exact mem_trajectoryRecords_of_chain hf hanti hx0 rfl hz (fun _ ↦ hw _) fun i ↦ i.property
  have h₂ : (fun i : c ⁻¹' Ioo (f y) (f q) ↦ (w : c ⁻¹' Ioo (f y) (f x) → M)
      ⟨i, i.property.1, i.property.2.trans hfq.2⟩) ∈ φ.brokenTrajectorySpace f c q y :=
    ⟨hqy, mem_brokenTrajectoryRecords_of_chain hf hanti rfl hxk hxc hxne hz (fun _ ↦ hw _)
      fun i ↦ i.property.2⟩
  refine mem_iUnion₂.2 ⟨q, ⟨hxc 1, hfq⟩, (⟨_, h₁⟩, ⟨_, h₂⟩), Subtype.ext (funext fun i ↦ ?_)⟩
  -- The two parts concatenate to the record, since no level is `f q`.
  rw [coe_brokenTrajectorySpaceConcat_apply]
  rcases lt_or_gt_of_ne (hc q (hxc 1) i) with h | h
  · rw [concatLevelRecords_of_gt _ _ _ h]
  · rw [concatLevelRecords_of_lt _ _ _ h]

/-- **The boundary of a space of broken trajectories is the union of the images of the
concatenations.** Let no level of `c` be the value of a rest point. The boundary of the space of
broken trajectories from `x` to `y` is the union, over the rest points `z` with
`f y < f z < f x`, of the images of the concatenation maps at `z`. -/
theorem brokenTrajectorySpaceBoundary_eq_iUnion_range
    (hc : ∀ z, (∀ t, φ t z = z) → ∀ i, c i ≠ f z) :
    φ.brokenTrajectorySpaceBoundary f c x y =
      ⋃ (z : M) (hz : (∀ t, φ t z = z) ∧ f z ∈ Ioo (f y) (f x)),
        range (brokenTrajectorySpaceConcat hf hanti hrest (hc z hz.1)) := by
  refine subset_antisymm (fun w hw ↦ ?_) (iUnion₂_subset fun z hz ↦ range_subset_iff.2
    (brokenTrajectorySpaceConcat_mem_brokenTrajectorySpaceBoundary hf hanti hrest (hc z hz.1)))
  obtain ⟨k, hk, x', z, hx0, hxk, hxc, hxne, hz, hrec⟩ := hw
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact mem_iUnion_range_brokenTrajectorySpaceConcat_of_chain hf hanti hrest hc hx0 hxk hxc hxne
    hz hrec

end Spaces

end Flow

end
