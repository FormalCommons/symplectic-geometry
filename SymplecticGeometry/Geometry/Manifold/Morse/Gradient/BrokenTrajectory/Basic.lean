/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory
public import SymplecticGeometry.Geometry.Manifold.Morse.GradientMorseSmale
public import TauCeti.Geometry.Manifold.Morse.Stable.Concatenation
import TauCeti.Data.Fin.Basic

/-!
# Spaces of broken trajectories of a negative gradient flow

Let `M` be a compact boundaryless manifold, `g` a smooth Riemannian metric on `M` and `f` a `C²`
function. The function `f` is a continuous strict Lyapunov function of the negative gradient flow
`SymplecticGeometry.negGradientFlow g hf` (`SymplecticGeometry.strictAnti_negGradientFlow`), and the
rest points of that flow are the critical points of `f`
(`SymplecticGeometry.forall_negGradientFlow_eq_self_iff`). So the records of trajectories and of
broken trajectories `Flow.trajectoryRecords` and `Flow.brokenTrajectoryRecords` of that flow on
levels `c : ι → ℝ` have the properties proved in `SymplecticGeometry.Dynamics.Flow.BrokenTrajectory`
for any such flow: `f` decreases strictly along the chain of a broken trajectory, and the points
and levels of a record from `p` to `r` lie in `Ioo (f r) (f p)`. This file states in terms of
critical points the facts that involve the rest points of the flow, as Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectoryRecords` does for the flow of an adapted
pseudo-gradient (`TauCeti/Geometry/Manifold/Morse/Stable/Compactification.lean`). No Morse
charts, adaptedness or transversality are assumed.

It then builds the spaces of broken trajectories and their concatenation, first for any flow `φ`
of `ℝ` with a continuous strict Lyapunov function `f` on a `T₁` space, in the namespace `Flow`,
and then for the negative gradient flow. The **space of broken trajectories** from `x` to `y`
(`Flow.brokenTrajectorySpace`) is empty for `x = y`, and otherwise the set of records of broken
trajectories from `x` to `y` on the levels of `c` strictly between `f y` and `f x`. Its
**boundary** (`Flow.brokenTrajectorySpaceBoundary`) is the set of records that come from a broken
trajectory with at least two components. Records from `x` to `z` and from `z` to `y` are
**concatenated** at `z` by Tau Ceti's `TauCeti.concatLevelRecords`, when no level of `c` is
`f z`; this is a continuous map between the spaces (`Flow.brokenTrajectorySpaceConcat`), it is
associative, and it lands in the boundary. Indexed by the critical points of `f`, these are the
composition maps `SymplecticGeometry.negGradientBrokenTrajectorySpaceComp` of the negative
gradient flow.

The definitions and the proofs of this part follow Tau Ceti's, for the flow of an adapted
pseudo-gradient, in `TauCeti/Geometry/Manifold/Morse/Stable/Broken/TrajectorySpace.lean` and
`TauCeti/Geometry/Manifold/Morse/Stable/Concatenation.lean`, with rest points of the flow in place
of critical points of `f`: `Flow.exists_apply_append_eq_concatLevelRecords`,
`Flow.chain_append`, `Flow.chain_concatLevelRecords` and
`Flow.concatLevelRecords_mem_brokenTrajectoryRecords` adapt
`TauCeti.IsAdaptedPseudoGradient.exists_flow_append_eq_concatLevelRecords`,
`TauCeti.IsAdaptedPseudoGradient.chain_append`,
`TauCeti.IsAdaptedPseudoGradient.chain_concatLevelRecords` and
`TauCeti.IsAdaptedPseudoGradient.concatLevelRecords_mem`, and the spaces, their concatenation
and its lemmas adapt `TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`,
`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceConcat` and
`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceComp` and their lemmas. The boundary
differs from Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary`, the
records that are not unbroken, which is contained in it; see `Flow.brokenTrajectorySpaceBoundary`.

## Main declarations

* `SymplecticGeometry.mem_criticalPoints_of_mem_brokenTrajectoryRecords_negGradientFlow`: the end
  of a broken trajectory is a critical point.
* `SymplecticGeometry.trajectoryRecords_negGradientFlow_subset_brokenTrajectoryRecords`:
  trajectories between distinct critical points are broken trajectories with one component.
* `SymplecticGeometry.brokenTrajectoryRecords_negGradientFlow_eq_trajectoryRecords`: without a
  critical value strictly between `f r` and `f p`, broken trajectories from `p` to `r` are
  unbroken.
* `Flow.brokenTrajectorySpace`, `Flow.brokenTrajectorySpaceBoundary`: the space of broken
  trajectories and its boundary.
* `Flow.brokenTrajectorySpaceConcat`: concatenation at a point, as a continuous map, with
  `Flow.brokenTrajectorySpaceConcat_assoc` and
  `Flow.brokenTrajectorySpaceConcat_mem_brokenTrajectorySpaceBoundary`.
* `Flow.mem_brokenTrajectorySpaceBoundary_of_notMem_trajectoryRecords`: records that are not
  unbroken lie in the boundary.
* `SymplecticGeometry.negGradientBrokenTrajectorySpaceComp`: the composition maps of the negative
  gradient flow, indexed by critical points, with
  `SymplecticGeometry.negGradientBrokenTrajectorySpaceComp_assoc` and
  `SymplecticGeometry.negGradientBrokenTrajectorySpaceComp_mem_brokenTrajectorySpaceBoundary`.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1 (broken trajectories and their concatenation).
-/

public section

open Set TauCeti
open scoped ContDiff Manifold

namespace Flow

variable {M : Type*} [TopologicalSpace M] {φ : Flow ℝ M} {f : M → ℝ} {ι : Type*}

/-! ### Concatenation of broken trajectories -/

section Concat

variable {p q r : M} {c : ι → ℝ} (hq : ∀ i, c i ≠ f q) {w₁ : c ⁻¹' Ioo (f q) (f p) → M}
  {w₂ : c ⁻¹' Ioo (f r) (f q) → M}

/-- **The concatenation of records lies on the glued broken trajectory.** If the points of `w₁`
lie on the orbits of the points `z₁ j` and those of `w₂` on the orbits of the points `z₂ j`, the
points of their concatenation at `q` lie on the orbits of the points `Fin.append z₁ z₂ j`. -/
theorem exists_apply_append_eq_concatLevelRecords {k₁ k₂ : ℕ} {z₁ : Fin k₁ → M} {z₂ : Fin k₂ → M}
    (h₁ : ∀ i, ∃ j t, φ t (z₁ j) = w₁ i) (h₂ : ∀ i, ∃ j t, φ t (z₂ j) = w₂ i)
    (i : c ⁻¹' Ioo (f r) (f p)) :
    ∃ j t, φ t (Fin.append z₁ z₂ j) = concatLevelRecords c hq w₁ w₂ i :=
  concatLevelRecords_induction (P := fun _ m ↦ ∃ j t, φ t (Fin.append z₁ z₂ j) = m) hq w₁ w₂
    (fun i ↦ (h₁ i).elim fun j h ↦ ⟨Fin.castAdd k₂ j, by rwa [Fin.append_left]⟩)
    (fun i ↦ (h₂ i).elim fun j h ↦ ⟨Fin.natAdd k₁ j, by rwa [Fin.append_right]⟩) i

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
  -- The broken trajectory runs through the first one up to `q`, and then through the second one.
  obtain ⟨h0, hxc, hxne, hz⟩ :=
    chain_append (hxk₁.trans hx0₂.symm) hxc₁ hxne₁ hz₁ hxc₂ hxne₂ hz₂
  exact ⟨h0.trans hx0₁, Fin.append_init_last.trans hxk₂, hxc, hxne, hz,
    fun i ↦ ⟨concatLevelRecords_induction (P := fun i m ↦ f m = c i) hq w₁ w₂
      (fun i ↦ (hw₁ i).1) (fun i ↦ (hw₂ i).1) i,
      exists_apply_append_eq_concatLevelRecords hq (fun i ↦ (hw₁ i).2) (fun i ↦ (hw₂ i).2) i⟩⟩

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
  obtain ⟨k, x', z, hx0, hxk, hxc, hxne, hz, hrec⟩ := mem_brokenTrajectoryRecords.1 hw'
  obtain _ | _ | k := k
  · exact absurd (hx0.symm.trans hxk) hxy
  · exact absurd (mem_trajectoryRecords_of_chain_one hx0 hxk hz hrec) hw
  · exact ⟨k + 2, by omega, x', z, hx0, hxk, hxc, hxne, hz, hrec⟩

variable [T1Space M] (hf : Continuous f)
  (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
include hf hstrict

/-- Along a space of broken trajectories, `f` decreases strictly from the source to the target. -/
theorem value_lt_of_mem_brokenTrajectorySpace {w : c ⁻¹' Ioo (f y) (f x) → M}
    (hw : w ∈ φ.brokenTrajectorySpace f c x y) : f y < f x :=
  value_lt_of_mem_brokenTrajectoryRecords hf hstrict hw.1 hw.2

/-- The space of broken trajectories from `x` to `y` is empty when `f x ≤ f y`, since `f`
decreases strictly along it. -/
theorem brokenTrajectorySpace_eq_empty_of_value_le (hxy : f x ≤ f y) :
    φ.brokenTrajectorySpace f c x y = ∅ :=
  eq_empty_of_forall_notMem fun _ hw ↦
    (value_lt_of_mem_brokenTrajectorySpace hf hstrict hw).not_ge hxy

/-- **Without an intermediate value of a rest point the boundary is empty.** If no rest point of
`φ` takes a value strictly between `f y` and `f x`, no broken trajectory from `x` to `y` has two
components: `f` decreases strictly along its chain, so the rest point after the first step would
take such a value. -/
theorem brokenTrajectorySpaceBoundary_eq_empty_of_forall_notMem
    (hrest : ∀ z, (∀ t, φ t z = z) → f z ∉ Ioo (f y) (f x)) :
    φ.brokenTrajectorySpaceBoundary f c x y = ∅ := by
  refine eq_empty_of_forall_notMem fun w hw ↦ ?_
  obtain ⟨k, hk, x', z, hx0, hxk, hxc, hxne, hz, -⟩ := hw
  have hanti := strictAnti_apply_of_chain hf hstrict hxne hz
  obtain _ | _ | k := k
  · omega
  · omega
  · refine hrest (x' 1) (hxc 1) ⟨?_, ?_⟩
    · rw [← hxk]
      exact hanti (Fin.lt_last_iff_ne_last.2 (by simp [Fin.ext_iff]))
    · rw [← hx0]
      exact hanti Fin.zero_lt_one

variable {z : M}

/-- **Concatenation of broken trajectories at `z`** on the spaces of broken trajectories. It
requires that no level of `c` is the level `f z`, which holds when `z` is a rest point and no
level of `c` is the value of a rest point. -/
noncomputable def brokenTrajectorySpaceConcat (hz : ∀ i, c i ≠ f z) :
    C(φ.brokenTrajectorySpace f c x z × φ.brokenTrajectorySpace f c z y,
      φ.brokenTrajectorySpace f c x y) where
  toFun w := ⟨concatLevelRecords c hz w.1.val w.2.val,
    fun h ↦ ((value_lt_of_mem_brokenTrajectorySpace hf hstrict w.2.property).trans
      (value_lt_of_mem_brokenTrajectorySpace hf hstrict w.1.property)).ne' (congrArg f h),
    concatLevelRecords_mem_brokenTrajectoryRecords hz w.1.property.2 w.2.property.2⟩
  continuous_toFun := ((continuous_concatLevelRecords hz).comp
    (continuous_subtypeVal.prodMap continuous_subtypeVal)).subtype_mk _

/-- The record underlying a concatenation is the concatenation of the records. -/
@[simp]
theorem coe_brokenTrajectorySpaceConcat_apply (hz : ∀ i, c i ≠ f z)
    (w : φ.brokenTrajectorySpace f c x z × φ.brokenTrajectorySpace f c z y) :
    (brokenTrajectorySpaceConcat hf hstrict hz w : c ⁻¹' Ioo (f y) (f x) → M) =
      concatLevelRecords c hz w.1.val w.2.val :=
  (rfl)

/-- **Concatenation of broken trajectories is associative.** -/
theorem brokenTrajectorySpaceConcat_assoc {s : M} (hz : ∀ i, c i ≠ f z) (hs : ∀ i, c i ≠ f s)
    (a : φ.brokenTrajectorySpace f c x z) (b : φ.brokenTrajectorySpace f c z s)
    (d : φ.brokenTrajectorySpace f c s y) :
    brokenTrajectorySpaceConcat hf hstrict hs
        (brokenTrajectorySpaceConcat hf hstrict hz (a, b), d) =
      brokenTrajectorySpaceConcat hf hstrict hz
        (a, brokenTrajectorySpaceConcat hf hstrict hs (b, d)) :=
  Subtype.ext <| by
    simpa only [coe_brokenTrajectorySpaceConcat_apply] using
      concatLevelRecords_assoc hz hs
        (value_lt_of_mem_brokenTrajectorySpace hf hstrict b.property).le _ _ _

/-- **Concatenations lie in the boundary.** A concatenation at `z` of broken trajectories from `x`
to `z` and from `z` to `y` comes from a broken trajectory with at least two components: each
factor has at least one, since `x ≠ z` and `z ≠ y`. -/
theorem brokenTrajectorySpaceConcat_mem_brokenTrajectorySpaceBoundary (hz : ∀ i, c i ≠ f z)
    (w : φ.brokenTrajectorySpace f c x z × φ.brokenTrajectorySpace f c z y) :
    brokenTrajectorySpaceConcat hf hstrict hz w ∈ φ.brokenTrajectorySpaceBoundary f c x y := by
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

end Spaces

end Flow

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} {ι : Type*} {p r : M} {c : ι → ℝ}

/-- **The end of a broken trajectory of the negative gradient flow is a critical point** of `f`,
whatever the levels of the record. -/
theorem mem_criticalPoints_of_mem_brokenTrajectoryRecords_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {w : ι → M}
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectoryRecords f p r c) :
    r ∈ criticalPoints 𝓘(ℝ, E) f :=
  (forall_negGradientFlow_eq_self_iff g hf).1 (Flow.apply_eq_of_mem_brokenTrajectoryRecords hw)

/-- **Trajectories of the negative gradient flow are broken trajectories with one component**,
between distinct critical points `p` and `r` of `f`. -/
theorem trajectoryRecords_negGradientFlow_subset_brokenTrajectoryRecords
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hp : p ∈ criticalPoints 𝓘(ℝ, E) f)
    (hr : r ∈ criticalPoints 𝓘(ℝ, E) f) (hpr : p ≠ r) (c : ι → ℝ) :
    (negGradientFlow g hf).trajectoryRecords f p r c ⊆
      (negGradientFlow g hf).brokenTrajectoryRecords f p r c :=
  Flow.trajectoryRecords_subset_brokenTrajectoryRecords (negGradientFlow_eq_self g hf hp)
    (negGradientFlow_eq_self g hf hr) hpr c

/-- **Without an intermediate critical value, broken trajectories of the negative gradient flow
are unbroken.** If `p ≠ r` are critical points of `f` and no critical point of `f` takes a value
strictly between `f r` and `f p`, the records of broken trajectories from `p` to `r` are those of
the trajectories from `p` to `r`. -/
theorem brokenTrajectoryRecords_negGradientFlow_eq_trajectoryRecords
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hp : p ∈ criticalPoints 𝓘(ℝ, E) f)
    (hr : r ∈ criticalPoints 𝓘(ℝ, E) f) (hpr : p ≠ r)
    (hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∉ Ioo (f r) (f p)) (c : ι → ℝ) :
    (negGradientFlow g hf).brokenTrajectoryRecords f p r c =
      (negGradientFlow g hf).trajectoryRecords f p r c :=
  Flow.brokenTrajectoryRecords_eq_trajectoryRecords_of_forall_notMem
    (hf.continuous (n := 2)) (fun _ ↦ strictAnti_negGradientFlow g hf)
    (negGradientFlow_eq_self g hf hp) (negGradientFlow_eq_self g hf hr) hpr
    (fun y hy ↦ hcrit y ((forall_negGradientFlow_eq_self_iff g hf).1 hy)) c

/-! ### The spaces of broken trajectories of the negative gradient flow -/

section Spaces

variable {x y : M}

/-- Along a space of broken trajectories of the negative gradient flow, `f` decreases strictly
from the source to the target. -/
theorem value_lt_of_mem_brokenTrajectorySpace_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {w : c ⁻¹' Ioo (f y) (f x) → M}
    (hw : w ∈ (negGradientFlow g hf).brokenTrajectorySpace f c x y) :
    f y < f x :=
  Flow.value_lt_of_mem_brokenTrajectorySpace (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf) hw

/-- The space of broken trajectories of the negative gradient flow from `x` to `y` is empty when
`f x ≤ f y`. -/
theorem brokenTrajectorySpace_negGradientFlow_eq_empty_of_value_le
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hxy : f x ≤ f y) :
    (negGradientFlow g hf).brokenTrajectorySpace f c x y = ∅ :=
  Flow.brokenTrajectorySpace_eq_empty_of_value_le (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf) hxy

/-- **Without an intermediate critical value the boundary is empty.** If no critical point of `f`
takes a value strictly between `f y` and `f x`, the boundary of the space of broken trajectories
of the negative gradient flow from `x` to `y` is empty. -/
theorem brokenTrajectorySpaceBoundary_negGradientFlow_eq_empty_of_forall_notMem
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hcrit : ∀ z ∈ criticalPoints 𝓘(ℝ, E) f, f z ∉ Ioo (f y) (f x)) :
    (negGradientFlow g hf).brokenTrajectorySpaceBoundary f c x y = ∅ :=
  Flow.brokenTrajectorySpaceBoundary_eq_empty_of_forall_notMem (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    fun z hz ↦ hcrit z ((forall_negGradientFlow_eq_self_iff g hf).1 hz)

end Spaces

/-! ### The composition maps -/

section Comp

variable (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)

/-- **The composition maps of the spaces of broken trajectories of the negative gradient flow**,
indexed by the critical points of `f`: concatenation at the middle critical point. No level of `c`
is a critical value. -/
noncomputable def negGradientBrokenTrajectorySpaceComp (x y z : criticalPoints 𝓘(ℝ, E) f) :
    C((negGradientFlow g hf).brokenTrajectorySpace f c x y ×
        (negGradientFlow g hf).brokenTrajectorySpace f c y z,
      (negGradientFlow g hf).brokenTrajectorySpace f c x z) :=
  Flow.brokenTrajectorySpaceConcat (hf.continuous (n := 2))
    (fun _ ↦ strictAnti_negGradientFlow g hf) fun i ↦ hc i y

/-- The record underlying a composite is the concatenation of the records. -/
@[simp]
theorem coe_negGradientBrokenTrajectorySpaceComp_apply (x y z : criticalPoints 𝓘(ℝ, E) f)
    (w : (negGradientFlow g hf).brokenTrajectorySpace f c x y ×
      (negGradientFlow g hf).brokenTrajectorySpace f c y z) :
    (negGradientBrokenTrajectorySpaceComp g hf hc x y z w : c ⁻¹' Ioo (f z) (f x) → M) =
      concatLevelRecords c (fun i ↦ hc i y) w.1.val w.2.val :=
  Flow.coe_brokenTrajectorySpaceConcat_apply _ _ _ w

/-- **The composition maps are associative.** -/
theorem negGradientBrokenTrajectorySpaceComp_assoc (x w z y : criticalPoints 𝓘(ℝ, E) f)
    (a : (negGradientFlow g hf).brokenTrajectorySpace f c x w)
    (b : (negGradientFlow g hf).brokenTrajectorySpace f c w z)
    (d : (negGradientFlow g hf).brokenTrajectorySpace f c z y) :
    negGradientBrokenTrajectorySpaceComp g hf hc x z y
        (negGradientBrokenTrajectorySpaceComp g hf hc x w z (a, b), d) =
      negGradientBrokenTrajectorySpaceComp g hf hc x w y
        (a, negGradientBrokenTrajectorySpaceComp g hf hc w z y (b, d)) :=
  Flow.brokenTrajectorySpaceConcat_assoc _ _ _ _ a b d

/-- **The composition maps take values in the boundary.** -/
theorem negGradientBrokenTrajectorySpaceComp_mem_brokenTrajectorySpaceBoundary
    (x z y : criticalPoints 𝓘(ℝ, E) f)
    (w : (negGradientFlow g hf).brokenTrajectorySpace f c x z ×
      (negGradientFlow g hf).brokenTrajectorySpace f c z y) :
    negGradientBrokenTrajectorySpaceComp g hf hc x z y w ∈
      (negGradientFlow g hf).brokenTrajectorySpaceBoundary f c x y :=
  Flow.brokenTrajectorySpaceConcat_mem_brokenTrajectorySpaceBoundary _ _ _ w

end Comp

end SymplecticGeometry

end
