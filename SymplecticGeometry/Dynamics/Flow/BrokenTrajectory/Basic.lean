/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable
import SymplecticGeometry.Dynamics.Flow.LevelCrossing
import SymplecticGeometry.Dynamics.Flow.Stable
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import TauCeti.Data.Fin.Basic
import TauCeti.Dynamics.Flow.Lyapunov
import SymplecticGeometry.Order.Fin.Basic

/-!
# Records of broken trajectories of a flow with a strict Lyapunov function

Let `φ` be a flow of `ℝ` on a topological space `M` and `f : M → ℝ` a continuous *strict Lyapunov
function*, in the convention of `SymplecticGeometry/Dynamics/Flow/StrictLyapunov/Basic.lean`:
`f` never increases along the orbits, and is constant only along the orbits of rest points. That
file bounds `f` along trajectories. Along a trajectory from a point `a` to a point `b`, that is
a point `y` of `W^u(a) ∩ W^s(b)`, the value `f y` lies in `[f b, f a]`
(`Flow.mem_Icc_of_mem_unstableSet_inter_stableSet_of_antitone`), and `f b < f a` when `a ≠ b`
and `M` is `T₁` (`Flow.lt_of_mem_unstableSet_inter_stableSet_of_antitone`). If `f` moreover
decreases strictly along the orbit of each point that `φ` moves, `f y` lies in `(f b, f a)`
(`Flow.mem_Ioo_of_mem_unstableSet_inter_stableSet`).

A *broken trajectory* from `p` to `r` is a chain of rest points `p = x 0, …, x k = r` of `φ`,
consecutive ones distinct, with a point `z j` of a trajectory from `x j` to `x (j + 1)` for each
`j`. Given levels `c : ι → ℝ`, it is recorded by families `w : ι → M` with `f (w i) = c i` and each
`w i` on the orbit of some `z j` (`Flow.brokenTrajectoryRecords`); a trajectory from `p` to `r` is
recorded in the same way by the points of its orbit (`Flow.trajectoryRecords`). Along the chain `f`
decreases strictly, so, for `f` that decreases strictly along the orbits of the points that `φ`
moves, the points and levels of a record of a broken trajectory from `p` to `r` lie in
`Ioo (f r) (f p)`.

These are the definitions and elementary lemmas of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.morseTrajectoryRecords` and
`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectoryRecords`
(`TauCeti/Geometry/Manifold/Morse/Stable/Compactification.lean`), stated for any flow with a
continuous strict Lyapunov function in place of the flow of an adapted pseudo-gradient, and with
rest points of the flow in place of critical points of `f`. The record lemmas are proved as Tau
Ceti's declarations in the namespace `TauCeti.IsAdaptedPseudoGradient` of the same names, with
`morse` inserted where they name records: `comp_mem_morseBrokenTrajectoryRecords_comp_iff`,
`antitone_apply_of_chain`, `chain_snoc`, `value_le_of_mem_morseBrokenTrajectoryRecords`,
`value_apply_mem_Ioo_of_mem_morseBrokenTrajectoryRecords`,
`morseTrajectoryRecords_subset_morseBrokenTrajectoryRecords`,
`mem_morseTrajectoryRecords_of_chain_one`,
`morseBrokenTrajectoryRecords_eq_morseTrajectoryRecords_of_forall_notMem`,
`mem_morseTrajectoryRecords_of_chain` and `mem_morseBrokenTrajectoryRecords_of_chain`, and
`Flow.exists_apply_eq_of_mem_Ioo` as Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.exists_flow_eq_of_mem_Ioo` (the last three in
`TauCeti/Geometry/Manifold/Morse/Stable/Stratum.lean`), with the bounds
above in place of `TauCeti.IsAdaptedPseudoGradient.mem_Icc_of_mem_unstableSet_inter_stableSet`
and `TauCeti.IsAdaptedPseudoGradient.mem_Ioo_of_mem_unstableSet_inter_stableSet`.
`Flow.mem_trajectoryRecords_or_exists_chain` is the case analysis on the length of the chain in
the proof of Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectoryRecords_eq_union`
(`TauCeti/Geometry/Manifold/Morse/Stable/Concatenation.lean`).
`Flow.value_apply_flow_mem_Ioo_of_chain`, `Flow.value_apply_flow_mem_Ioo_ends_of_chain`,
`Flow.value_notMem_Ioo_of_chain`, `Flow.value_mem_Icc_of_chain`, `Flow.eq_of_value_eq_of_chain`,
`Flow.mem_of_forall_apply_flow_mem_of_chain` and `Flow.exists_value_eq_of_chain` are proved as the
private lemmas `apply_flow_mem_Ioo`, `apply_flow_mem_Ioo_ends`, `apply_notMem_Ioo`,
`apply_mem_Icc_of_onChain`, `eq_of_onChain`, `apply_mem_of_mem_Icc` and `exists_onChain` of Tau
Ceti's
`TauCeti/Geometry/Manifold/Morse/Stable/LevelPath.lean`, with the explicit disjunction in place
of its predicate `OnChain`.
`Flow.exists_chain_snoc_or_eq` follows the private lemma `exists_chain_of_mem_unstableSet` of
Tau Ceti's `TauCeti/Geometry/Manifold/Morse/Stable/CellPath.lean`, for any flow whose only
trajectory from a point back to itself is that point, with rest points of the flow in place of
critical points of `f`, and with the end `r` of the last trajectory given rather than obtained as
its limit.

## Main declarations

In the namespace `Flow`:

* `trajectoryRecords φ f p r c`, `brokenTrajectoryRecords φ f p r c`: the trajectories and the
  broken trajectories from `p` to `r`, recorded on the levels `c`.
* `antitone_apply_of_chain`, `strictAnti_apply_of_chain`,
  `strictAnti_apply_of_chain_of_strictAnti`, `value_apply_one_mem_Ioo_of_chain`,
  `value_apply_flow_mem_Ioo_of_chain`, `value_apply_flow_mem_Icc_of_chain`,
  `eq_of_value_apply_flow_mem_Ioo_of_chain`, `value_notMem_Ioo_of_chain`, `value_mem_Icc_of_chain`,
  `chain_snoc`, `exists_chain_snoc_or_eq`: chains joined by trajectories.
* `mem_orbit_of_chain_of_orbit_eq`: on two broken trajectories with the same rest points and
  components on the same orbits, two points with the same limits lie on one orbit.
* `eq_of_value_eq_of_chain`, `exists_value_eq_of_chain`: a broken trajectory meets each level
  between the levels of its ends in exactly one point.
* `eq_of_value_eq_of_chain_of_mem_stableSet_of_mem_unstableSet`: a broken trajectory, with a
  half-orbit into its first point and one out of its last point, meets each level other than the
  levels of the points of the chain at most once.
* `value_apply_flow_mem_Ioo_ends_of_chain`, `mem_of_forall_apply_flow_mem_of_chain`: the orbits of
  a broken trajectory lie strictly between the levels of its ends, and the recorded points on the
  levels that a piece of an orbit crosses lie on that piece.
* `apply_eq_of_mem_brokenTrajectoryRecords_left`, `apply_eq_of_mem_brokenTrajectoryRecords_right`:
  the start and the end of a broken trajectory are rest points.
* `value_lt_of_mem_brokenTrajectoryRecords`, `value_apply_mem_Ioo_of_mem_brokenTrajectoryRecords`,
  `level_mem_Ioo_of_mem_brokenTrajectoryRecords`: the values along a broken trajectory.
* `trajectoryRecords_subset_brokenTrajectoryRecords`,
  `trajectoryRecords_subset_brokenTrajectoryRecords_of_ne`, `mem_trajectoryRecords_of_chain_one`,
  `brokenTrajectoryRecords_eq_trajectoryRecords_of_forall_notMem`: unbroken trajectories are the
  broken trajectories with one component.
* `mem_trajectoryRecords_or_exists_chain`, `exists_apply_eq_of_mem_Ioo`,
  `mem_trajectoryRecords_of_chain`, `mem_brokenTrajectoryRecords_of_chain`: a broken trajectory
  between distinct points is unbroken, or splits at its first breaking point into its first
  component and the broken trajectory formed by the others.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1 (broken trajectories).
-/

public section

open Filter Set Topology

namespace Flow

variable {M : Type*} [TopologicalSpace M] {φ : Flow ℝ M} {f : M → ℝ} {ι : Type*}

variable (φ f) in
/-- The trajectories from `p` to `r` recorded on the levels `c`: the families `w` of points with
`f (w i) = c i` that all lie on the orbit of one point of `W^u(p) ∩ W^s(r)`. -/
def trajectoryRecords (p r : M) (c : ι → ℝ) : Set (ι → M) :=
  {w | ∃ y ∈ φ.unstableSet p ∩ φ.stableSet r, ∀ i, f (w i) = c i ∧ ∃ t, φ t y = w i}

variable (φ f) in
/-- The broken trajectories from `p` to `r` recorded on the levels `c`: the families `w` of points
with `f (w i) = c i` that each lie on a component of one broken trajectory. A broken trajectory is
a chain of rest points `p = x 0, …, x k = r` of `φ`, consecutive ones distinct, with a point `z j`
of a trajectory from `x j` to `x (j + 1)` for each `j`. -/
def brokenTrajectoryRecords (p r : M) (c : ι → ℝ) : Set (ι → M) :=
  {w | ∃ (k : ℕ) (x : Fin (k + 1) → M) (z : Fin k → M), x 0 = p ∧ x (Fin.last k) = r ∧
    (∀ j t, φ t (x j) = x j) ∧ (∀ j : Fin k, x j.castSucc ≠ x j.succ) ∧
    (∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ)) ∧
    ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i}

variable {p r : M} {c : ι → ℝ} {w : ι → M}

/-- Membership in the records of trajectories. -/
@[simp]
theorem mem_trajectoryRecords :
    w ∈ φ.trajectoryRecords f p r c ↔
      ∃ y ∈ φ.unstableSet p ∩ φ.stableSet r, ∀ i, f (w i) = c i ∧ ∃ t, φ t y = w i :=
  Iff.rfl

/-- Membership in the records of broken trajectories. -/
@[simp]
theorem mem_brokenTrajectoryRecords :
    w ∈ φ.brokenTrajectoryRecords f p r c ↔
      ∃ (k : ℕ) (x : Fin (k + 1) → M) (z : Fin k → M), x 0 = p ∧ x (Fin.last k) = r ∧
        (∀ j t, φ t (x j) = x j) ∧ (∀ j : Fin k, x j.castSucc ≠ x j.succ) ∧
        (∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ)) ∧
        ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i :=
  Iff.rfl

/-- **Records along a reindexing of the levels.** For a surjective map `σ : κ → ι`, a family `w`
records a broken trajectory on the levels `c` exactly when `w ∘ σ` records it on the levels
`c ∘ σ`. -/
theorem comp_mem_brokenTrajectoryRecords_comp_iff {κ : Type*} {σ : κ → ι}
    (hσ : Function.Surjective σ) :
    w ∘ σ ∈ φ.brokenTrajectoryRecords f p r (c ∘ σ) ↔ w ∈ φ.brokenTrajectoryRecords f p r c := by
  simp only [mem_brokenTrajectoryRecords, Function.comp_apply, hσ.forall]

/-- The points of a record of a trajectory from `p` to `r` lie on a trajectory from `p` to `r`. -/
theorem apply_mem_unstableSet_inter_stableSet_of_mem_trajectoryRecords
    (hw : w ∈ φ.trajectoryRecords f p r c) (i : ι) :
    w i ∈ φ.unstableSet p ∩ φ.stableSet r := by
  obtain ⟨y, hy, hwy⟩ := hw
  obtain ⟨-, t, ht⟩ := hwy i
  exact ht ▸ isInvariant_unstableSet_inter_stableSet φ p r t hy

/-- **`f` decreases along a chain joined by trajectories.** If `f` is continuous and antitone
along the orbits, and each `x j` is joined to `x (j + 1)` by a trajectory, then `j ↦ f (x j)` is
antitone. -/
theorem antitone_apply_of_chain (hf : Continuous f) (hanti : ∀ x, Antitone fun t ↦ f (φ t x))
    {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M}
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ)) :
    Antitone fun j ↦ f (x j) :=
  Fin.antitone_iff_succ_le.2 fun j ↦
    have h := mem_Icc_of_mem_unstableSet_inter_stableSet_of_antitone (hz j) hf.continuousAt
      hf.continuousAt (hanti (z j))
    h.1.trans h.2

/-- **`f` decreases strictly along a chain joined by trajectories.** For a continuous function on
a `T₁` space, antitone along the orbits and constant only along the orbits of rest points, if
consecutive points `x j ≠ x (j + 1)` of a chain are joined by trajectories, then `j ↦ f (x j)` is
strictly antitone. -/
theorem strictAnti_apply_of_chain [T1Space M] (hf : Continuous f)
    (hanti : ∀ y, Antitone fun t ↦ f (φ t y))
    (hrest : ∀ y, (∀ t, f (φ t y) = f y) → ∀ t, φ t y = y) {k : ℕ} {x : Fin (k + 1) → M}
    {z : Fin k → M} (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ)) :
    StrictAnti fun j ↦ f (x j) :=
  Fin.strictAnti_iff_succ_lt.2 fun j ↦
    lt_of_mem_unstableSet_inter_stableSet_of_antitone (hxne j) hf.continuousAt hf.continuousAt
      hanti hrest (hz j)

/-- **`f` decreases strictly along a chain joined by trajectories**, for a strict Lyapunov
function. For a continuous function on a `T₁` space that decreases strictly along the orbit of
each point that `φ` moves, if consecutive points `x j ≠ x (j + 1)` of a chain are joined by
trajectories, then `j ↦ f (x j)` is strictly antitone. -/
theorem strictAnti_apply_of_chain_of_strictAnti [T1Space M] (hf : Continuous f)
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y)) {k : ℕ}
    {x : Fin (k + 1) → M} {z : Fin k → M} (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ)) :
    StrictAnti fun j ↦ f (x j) :=
  strictAnti_apply_of_chain hf (fun y ↦ antitone_apply_of_strictAnti (hstrict y))
    (fun y hy t ↦ apply_eq_self_of_forall_apply_eq_of_strictAnti (hstrict y) hy t) hxne hz

/-- **Points with the same limits on two broken trajectories along the same orbits lie on one
orbit.** Let `f` be continuous on a Hausdorff space and decrease strictly along the orbit of each
point that `φ` moves. Let `x 0, …, x k` be a chain of points, consecutive ones distinct, and let
the points `z j` and `z' j` both join `x j` to `x (j + 1)`, with `φ.orbit (z j) = φ.orbit (z' j)`.
If `y` is a rest point or lies on the orbit of some `z j`, `y'` is a rest point or lies on the orbit
of some `z' j`, and both lie in `Wᵘ(a) ∩ Wˢ(b)`, then `y'` lies on the orbit of `y`. -/
theorem mem_orbit_of_chain_of_orbit_eq [T2Space M] (hf : Continuous f)
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y)) {k : ℕ}
    {x : Fin (k + 1) → M} {z z' : Fin k → M} (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    (hz' : ∀ j : Fin k, z' j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    (horb : ∀ j, φ.orbit (z j) = φ.orbit (z' j)) {a b y y' : M}
    (hy : (∀ t, φ t y = y) ∨ ∃ j t, φ t (z j) = y)
    (hy' : (∀ t, φ t y' = y') ∨ ∃ j t, φ t (z' j) = y')
    (hyab : y ∈ φ.unstableSet a ∩ φ.stableSet b) (hy'ab : y' ∈ φ.unstableSet a ∩ φ.stableSet b) :
    y' ∈ φ.orbit y := by
  -- A point on the orbit of a component has the ends of that component as its limits.
  have hlim : ∀ {w : Fin k → M},
      (∀ j : Fin k, w j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ)) →
      ∀ {u : M}, u ∈ φ.unstableSet a ∩ φ.stableSet b → ∀ j t, φ t (w j) = u →
        a = x j.castSucc ∧ b = x j.succ := by
    rintro w hw u hu j t rfl
    exact ⟨by_contra fun h ↦ disjoint_left.1 (disjoint_unstableSet h) hu.1
      ((apply_mem_unstableSet_iff φ t).2 (hw j).1),
      eq_of_mem_stableSet_of_mem_stableSet hu.2 ((apply_mem_stableSet_iff φ t).2 (hw j).2)⟩
  rcases hy with hy | ⟨j, t, rfl⟩
  · -- A rest point is both limits, and the only point of `Wᵘ(y) ∩ Wˢ(y)`.
    obtain rfl := eq_of_mem_unstableSet hy hyab.1
    obtain rfl := eq_of_mem_stableSet hy hyab.2
    rw [eq_of_mem_unstableSet_inter_stableSet_of_antitone hf.continuousAt
      (fun y ↦ antitone_apply_of_strictAnti (hstrict y))
      (fun y hy t ↦ apply_eq_self_of_forall_apply_eq_of_strictAnti (hstrict y) hy t) hy'ab]
    exact φ.mem_orbit_self _
  obtain ⟨rfl, rfl⟩ := hlim hz hyab j t rfl
  rcases hy' with hy' | ⟨j', t', rfl⟩
  · exact absurd (eq_of_mem_unstableSet_inter_stableSet_of_forall_eq hy' hy'ab) (hxne j)
  -- The two components start at the same rest point, so they are the same component.
  obtain ⟨h1, -⟩ := hlim hz' hy'ab j' t' rfl
  obtain rfl : j = j' := Fin.castSucc_injective _
    ((strictAnti_apply_of_chain_of_strictAnti hf hstrict hxne hz).injective (congrArg f h1))
  rw [orbit_apply, horb j]
  exact φ.mem_orbit _ _

/-- **The second point of a chain of at least two steps lies strictly between its ends.** For a
continuous function on a `T₁` space, antitone along the orbits and constant only along the orbits
of rest points, if consecutive points `x j ≠ x (j + 1)` of a chain `x 0, …, x (k + 2)` are joined
by trajectories, then `f (x 1) ∈ Ioo (f (x (k + 2))) (f (x 0))`. -/
theorem value_apply_one_mem_Ioo_of_chain [T1Space M] (hf : Continuous f)
    (hanti : ∀ y, Antitone fun t ↦ f (φ t y))
    (hrest : ∀ y, (∀ t, f (φ t y) = f y) → ∀ t, φ t y = y) {k : ℕ}
    {x : Fin (k + 2 + 1) → M} {z : Fin (k + 2) → M}
    (hxne : ∀ j : Fin (k + 2), x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin (k + 2), z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ)) :
    f (x 1) ∈ Ioo (f (x (Fin.last (k + 2)))) (f (x 0)) :=
  have hdec := strictAnti_apply_of_chain hf hanti hrest hxne hz
  ⟨hdec (Fin.lt_last_iff_ne_last.2 (by simp [Fin.ext_iff])), hdec Fin.zero_lt_one⟩

/-- **The trajectories of a chain lie strictly between the levels of their ends.** For a
continuous function on a `T₁` space that decreases strictly along the orbit of each point that `φ`
moves, if consecutive points `x j ≠ x (j + 1)` of a chain are joined by the orbits of the points
`z j`, then `f` takes values in `Ioo (f (x (j + 1))) (f (x j))` along the orbit of `z j`. -/
theorem value_apply_flow_mem_Ioo_of_chain [T1Space M] (hf : Continuous f)
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y)) {k : ℕ}
    {x : Fin (k + 1) → M} {z : Fin k → M} (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ)) (j : Fin k)
    (t : ℝ) : f (φ t (z j)) ∈ Ioo (f (x j.succ)) (f (x j.castSucc)) :=
  mem_Ioo_of_mem_unstableSet_inter_stableSet hstrict hf.continuousAt hf.continuousAt (hxne j)
    (isInvariant_unstableSet_inter_stableSet φ _ _ t (hz j))

/-- **The orbits of a broken trajectory lie strictly between the levels of its ends.** For a
continuous function on a `T₁` space that decreases strictly along the orbit of each point that `φ`
moves, if consecutive points `x j ≠ x (j + 1)` of a chain from `p` to `r` are joined by the orbits
of the points `z j`, then `f` takes values in `Ioo (f r) (f p)` along these orbits. -/
theorem value_apply_flow_mem_Ioo_ends_of_chain [T1Space M] (hf : Continuous f)
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y)) {k : ℕ}
    {x : Fin (k + 1) → M} {z : Fin k → M} (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ)) {p r : M}
    (hx0 : x 0 = p) (hxk : x (Fin.last k) = r) (j : Fin k) (t : ℝ) :
    f (φ t (z j)) ∈ Ioo (f r) (f p) := by
  rw [← hx0, ← hxk]
  exact (antitone_apply_of_chain hf (fun y ↦ antitone_apply_of_strictAnti (hstrict y))
    hz).Ioo_succ_castSucc_subset j
      (value_apply_flow_mem_Ioo_of_chain hf hstrict hxne hz j t)

/-- **The trajectory of a step lies between the levels of its ends.** If `f` is continuous and
antitone along the orbits, and each `x j` is joined to `x (j + 1)` by the orbit of `z j`, then `f`
takes values in `Icc (f (x (j + 1))) (f (x j))` along the orbit of `z j`. -/
theorem value_apply_flow_mem_Icc_of_chain (hf : Continuous f)
    (hanti : ∀ y, Antitone fun t ↦ f (φ t y)) {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M}
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ)) (j : Fin k)
    (t : ℝ) : f (φ t (z j)) ∈ Icc (f (x j.succ)) (f (x j.castSucc)) :=
  mem_Icc_of_mem_unstableSet_inter_stableSet_of_antitone
    (isInvariant_unstableSet_inter_stableSet φ _ _ t (hz j)) hf.continuousAt hf.continuousAt
    (hanti _)

/-- **A point of the orbit of a step on a level strictly between the ends of a step `j` lies on
the step `j`.** If `f` is continuous and antitone along the orbits, each `x j` is joined to
`x (j + 1)` by the orbit of `z j`, and `f (φ t (z j'))` lies in `Ioo (f (x (j + 1))) (f (x j))`,
then `j = j'`. -/
theorem eq_of_value_apply_flow_mem_Ioo_of_chain (hf : Continuous f)
    (hanti : ∀ y, Antitone fun t ↦ f (φ t y)) {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M}
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    {j j' : Fin k} {t : ℝ} (h : f (φ t (z j')) ∈ Ioo (f (x j.succ)) (f (x j.castSucc))) :
    j = j' :=
  (antitone_apply_of_chain hf hanti hz).eq_of_mem_Ioo_of_mem_Icc_fin h
    (value_apply_flow_mem_Icc_of_chain hf hanti hz j' t)

/-- **No point of a chain lies strictly between the levels of the ends of a step.** If `f` is
continuous and antitone along the orbits, and each `x j` is joined to `x (j + 1)` by a trajectory,
then no `f (x l)` lies in `Ioo (f (x (j + 1))) (f (x j))`. -/
theorem value_notMem_Ioo_of_chain (hf : Continuous f) (hanti : ∀ y, Antitone fun t ↦ f (φ t y))
    {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M}
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    (l : Fin (k + 1)) (j : Fin k) : f (x l) ∉ Ioo (f (x j.succ)) (f (x j.castSucc)) := by
  rintro ⟨h₁, h₂⟩
  have hanti' := antitone_apply_of_chain hf hanti hz
  rcases le_or_gt l j.castSucc with h | h
  · exact (hanti' h).not_gt h₂
  · exact (hanti' (Fin.castSucc_lt_iff_succ_le.1 h)).not_gt h₁

/-- **The points of a broken trajectory lie between the levels of its ends.** If `f` is
continuous and antitone along the orbits, and each `x j` is joined to `x (j + 1)` by the orbit of
`z j`, then `f m ∈ Icc (f (x k)) (f (x 0))` for each point `m` of the chain or of the orbit of a
`z j`. -/
theorem value_mem_Icc_of_chain (hf : Continuous f) (hanti : ∀ y, Antitone fun t ↦ f (φ t y))
    {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M}
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ)) {m : M}
    (hm : (∃ l, x l = m) ∨ ∃ j t, φ t (z j) = m) :
    f m ∈ Icc (f (x (Fin.last k))) (f (x 0)) := by
  have hanti' := antitone_apply_of_chain hf hanti hz
  rcases hm with ⟨l, rfl⟩ | ⟨j, t, rfl⟩
  · exact ⟨hanti' (Fin.le_last l), hanti' (Fin.zero_le l)⟩
  · exact hanti'.Icc_succ_castSucc_subset j (value_apply_flow_mem_Icc_of_chain hf hanti hz j t)

/-- **A broken trajectory meets each level at most once.** For a continuous function on a `T₁`
space that decreases strictly along the orbit of each point that `φ` moves, if consecutive points
`x j ≠ x (j + 1)` of a chain are joined by the orbits of the points `z j`, then two points of the
chain or of these orbits on the same level are equal. -/
theorem eq_of_value_eq_of_chain [T1Space M] (hf : Continuous f)
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y)) {k : ℕ}
    {x : Fin (k + 1) → M} {z : Fin k → M} (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ)) {m m' : M}
    (hm : (∃ l, x l = m) ∨ ∃ j t, φ t (z j) = m) (hm' : (∃ l, x l = m') ∨ ∃ j t, φ t (z j) = m')
    (h : f m = f m') : m = m' := by
  have hanti := fun y ↦ antitone_apply_of_strictAnti (hstrict y)
  rcases hm with ⟨l, rfl⟩ | ⟨j, t, rfl⟩ <;> rcases hm' with ⟨l', rfl⟩ | ⟨j', t', rfl⟩
  · rw [(strictAnti_apply_of_chain_of_strictAnti hf hstrict hxne hz).injective h]
  · exact absurd (h ▸ value_apply_flow_mem_Ioo_of_chain hf hstrict hxne hz j' t')
      (value_notMem_Ioo_of_chain hf hanti hz l j')
  · exact absurd (h ▸ value_apply_flow_mem_Ioo_of_chain hf hstrict hxne hz j t)
      (value_notMem_Ioo_of_chain hf hanti hz l' j)
  · obtain rfl : j = j' := eq_of_value_apply_flow_mem_Ioo_of_chain hf hanti hz
      (h ▸ value_apply_flow_mem_Ioo_of_chain hf hstrict hxne hz j t)
    rw [(strictAnti_apply_flow_of_mem_unstableSet_inter_stableSet hstrict (hxne j)
      (hz j)).injective h]

/-- **A broken trajectory with a half-orbit at each end meets a level at most once.** Let `f` be
continuous on a `T₁` space and decrease strictly along the orbit of each point that `φ` moves.
Let consecutive points `x j ≠ x (j + 1)` of a chain be joined by the orbits of the points `z j`,
let `z₀` tend to `x 0` in forward time, and let `zₙ` come from `x k` in backward time. Then two
points on the orbit of `z₀`, on the chain or one of the orbits of the `z j`, or on the orbit of
`zₙ`, with the same value of `f`, are equal, if that value is none of the values `f (x l)`. -/
theorem eq_of_value_eq_of_chain_of_mem_stableSet_of_mem_unstableSet [T1Space M]
    (hf : Continuous f) (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y)) {k : ℕ}
    {x : Fin (k + 1) → M} {z : Fin k → M} (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    {z₀ zₙ : M} (hz₀ : z₀ ∈ φ.stableSet (x 0)) (hzₙ : zₙ ∈ φ.unstableSet (x (Fin.last k)))
    {m m' : M}
    (hm : m ∈ φ.orbit z₀ ∨ ((∃ l, x l = m) ∨ ∃ j t, φ t (z j) = m) ∨ m ∈ φ.orbit zₙ)
    (hm' : m' ∈ φ.orbit z₀ ∨ ((∃ l, x l = m') ∨ ∃ j t, φ t (z j) = m') ∨ m' ∈ φ.orbit zₙ)
    (hx : ∀ l, f (x l) ≠ f m) (h : f m = f m') : m = m' := by
  have hanti := fun y ↦ antitone_apply_of_strictAnti (hstrict y)
  have hlow : f (x (Fin.last k)) ≤ f (x 0) := antitone_apply_of_chain hf hanti hz (Fin.zero_le _)
  -- Each of the three kinds of points meets the level `f m` in its own range of values.
  have hband : ∀ p, f p = f m →
      (p ∈ φ.orbit z₀ → f (x 0) < f m) ∧
      (((∃ l, x l = p) ∨ ∃ j t, φ t (z j) = p) → f m ∈ Icc (f (x (Fin.last k))) (f (x 0))) ∧
      (p ∈ φ.orbit zₙ → f m < f (x (Fin.last k))) := by
    intro p hp
    refine ⟨fun h ↦ ?_, fun h ↦ hp ▸ value_mem_Icc_of_chain hf hanti hz h, fun h ↦ ?_⟩
    · obtain ⟨t, rfl⟩ := (mem_orbit_iff _).1 h
      rw [← hp]
      exact (le_of_mem_stableSet_of_antitone ((apply_mem_stableSet_iff φ t).2 hz₀)
        hf.continuousAt (hanti _)).lt_of_ne fun e ↦ hx 0 (e.trans hp)
    · obtain ⟨t, rfl⟩ := (mem_orbit_iff _).1 h
      rw [← hp]
      exact (le_of_mem_unstableSet_of_antitone ((apply_mem_unstableSet_iff φ t).2 hzₙ)
        hf.continuousAt (hanti _)).lt_of_ne fun e ↦ hx _ (hp ▸ e).symm
  obtain ⟨hA, hB, hC⟩ := hband m rfl
  obtain ⟨hA', hB', hC'⟩ := hband m' h.symm
  rcases hm with hm | hm | hm <;> rcases hm' with hm' | hm' | hm'
  · exact eq_of_mem_orbit_of_apply_eq_of_strictAnti (hstrict z₀) hm hm' h
  · exact ((hA hm).trans_le (hB' hm').2).false.elim
  · exact ((hA hm).trans ((hC' hm').trans_le hlow)).false.elim
  · exact ((hA' hm').trans_le (hB hm).2).false.elim
  · exact eq_of_value_eq_of_chain hf hstrict hxne hz hm hm' h
  · exact ((hC' hm').trans_le (hB hm).1).false.elim
  · exact ((hA' hm').trans ((hC hm).trans_le hlow)).false.elim
  · exact ((hC hm).trans_le (hB' hm').1).false.elim
  · exact eq_of_mem_orbit_of_apply_eq_of_strictAnti (hstrict zₙ) hm hm' h

/-- **The recorded points on the levels that an orbit crosses during a time interval lie on that
piece of the orbit.** Let `w` record the broken trajectory through the chain `x` of rest points,
`x j ≠ x (j + 1)`, made of the orbits of the points `z j`, for `f` continuous on a `T₁` space and
strictly decreasing along the orbit of each point that `φ` moves. If the orbit of `z j` stays in
`V` for times in `[t₁, t₂]`, then so do the recorded points on the levels it crosses during that
time. -/
theorem mem_of_forall_apply_flow_mem_of_chain [T1Space M] (hf : Continuous f)
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y)) {k : ℕ}
    {x : Fin (k + 1) → M} {z : Fin k → M} (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    {c : ι → ℝ} {w : ι → M} (hw : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i) {j : Fin k}
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {V : Set M} (hV : ∀ s ∈ Icc t₁ t₂, φ s (z j) ∈ V) {i : ι}
    (hi : c i ∈ Icc (f (φ t₂ (z j))) (f (φ t₁ (z j)))) : w i ∈ V := by
  have hg : Continuous fun t ↦ f (φ t (z j)) :=
    hf.comp (φ.continuous_eval_const _)
  obtain ⟨s, hs, hsi⟩ := intermediate_value_Icc' ht hg.continuousOn hi
  obtain ⟨hwc, hwz⟩ := hw i
  rw [eq_of_value_eq_of_chain hf hstrict hxne hz (m := w i) (m' := φ s (z j)) (Or.inr hwz)
    (Or.inr ⟨j, s, rfl⟩) (hwc.trans hsi.symm)]
  exact hV s hs

/-- **A broken trajectory meets each level between the levels of its ends.** If `f` is
continuous and each `x j` is joined to `x (j + 1)` by the orbit of `z j`, then each level
`a ∈ Icc (f (x k)) (f (x 0))` contains a point of the chain or of one of these orbits. -/
theorem exists_value_eq_of_chain (hf : Continuous f) {k : ℕ} {x : Fin (k + 1) → M}
    {z : Fin k → M}
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ)) {a : ℝ}
    (ha : a ∈ Icc (f (x (Fin.last k))) (f (x 0))) :
    ∃ m, ((∃ l, x l = m) ∨ ∃ j t, φ t (z j) = m) ∧ f m = a := by
  by_cases hrest : ∃ l, f (x l) = a
  · obtain ⟨l, hl⟩ := hrest
    exact ⟨x l, Or.inl ⟨l, rfl⟩, hl⟩
  push Not at hrest
  obtain ⟨j, hj₁, hj₂⟩ := Fin.exists_succ_lt_lt_castSucc (g := fun l ↦ f (x l)) hrest
    (lt_of_le_of_ne ha.2 (hrest 0).symm) (lt_of_le_of_ne ha.1 (hrest _))
  obtain ⟨t, ht⟩ := hf.exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet
    (hz j) ⟨hj₁, hj₂⟩
  exact ⟨_, Or.inr ⟨j, t, rfl⟩, ht⟩

/-- **Prolonging a broken trajectory by one trajectory.** A chain `x` joined by trajectories
through the components `z j`, followed by a trajectory through `y` from its last point `x k` to a
point `r ≠ x k`, is the chain `Fin.snoc x r` joined by the components `Fin.snoc z y`. -/
theorem chain_snoc {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M} {y : M}
    (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    (hxr : x (Fin.last k) ≠ r) (hyr : y ∈ φ.unstableSet (x (Fin.last k)) ∩ φ.stableSet r) :
    (∀ j : Fin (k + 1), (Fin.snoc x r : Fin (k + 2) → M) j.castSucc ≠
      (Fin.snoc x r : Fin (k + 2) → M) j.succ) ∧
      ∀ j : Fin (k + 1), (Fin.snoc z y : Fin (k + 1) → M) j ∈
        φ.unstableSet ((Fin.snoc x r : Fin (k + 2) → M) j.castSucc) ∩
          φ.stableSet ((Fin.snoc x r : Fin (k + 2) → M) j.succ) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> induction j using Fin.lastCases with
  | last => simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
  | cast j =>
    simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
    first | exact hxne j | exact hz j

/-- **Ending a broken trajectory at a rest point.** Let `φ` be a flow on a Hausdorff space whose
only trajectory from a point back to itself is that point. Given a chain of rest points `x`
joined by trajectories through the points `z j`, and a point `y` on a trajectory from its last
point `x k` to a point `r`, there is a chain of rest points from `x 0` to `r`, consecutive ones
distinct, joined by trajectories through points of `insert y (range z)`, such that every point on
the orbit of some `z j` or of `y` is a rest point or on the orbit of one of the new components.
If `x k = r`, then `y = r` and the chain is unchanged; otherwise `r` is added by
`Flow.chain_snoc`. -/
theorem exists_chain_snoc_or_eq [T2Space M]
    (hhom : ∀ {a b : M}, b ∈ φ.unstableSet a ∩ φ.stableSet a → b = a) {k : ℕ}
    {x : Fin (k + 1) → M} {z : Fin k → M} {y : M} (hxrest : ∀ j t, φ t (x j) = x j)
    (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    (hy : y ∈ φ.unstableSet (x (Fin.last k)) ∩ φ.stableSet r) :
    ∃ (k' : ℕ) (x' : Fin (k' + 1) → M) (z' : Fin k' → M), x' 0 = x 0 ∧ x' (Fin.last k') = r ∧
      (∀ j t, φ t (x' j) = x' j) ∧ (∀ j : Fin k', x' j.castSucc ≠ x' j.succ) ∧
      (∀ j : Fin k', z' j ∈ φ.unstableSet (x' j.castSucc) ∩ φ.stableSet (x' j.succ)) ∧
      range z' ⊆ insert y (range z) ∧
      ∀ m, ((∃ j t, φ t (z j) = m) ∨ ∃ t, φ t y = m) →
        (∀ t, φ t m = m) ∨ ∃ j t, φ t (z' j) = m := by
  have hr := fixed_of_mem_stableSet hy.2
  by_cases hxr : x (Fin.last k) = r
  · -- `y` joins `r` to itself, so it is `r`.
    have hyr : y = r := hhom ⟨hxr ▸ hy.1, hy.2⟩
    refine ⟨k, x, z, rfl, hxr, hxrest, hxne, hz, subset_insert _ _, fun m hm ↦ ?_⟩
    rcases hm with h | ⟨t, rfl⟩
    · exact Or.inr h
    · exact Or.inl fun t' ↦ by rw [hyr, hr, hr]
  · obtain ⟨hxne', hz'⟩ := chain_snoc hxne hz hxr hy
    refine ⟨k + 1, Fin.snoc x r, Fin.snoc z y, Fin.snoc_apply_zero .., Fin.snoc_last _ _,
      fun j ↦ ?_, hxne', hz', (Fin.range_snoc z y).subset, fun m hm ↦ Or.inr ?_⟩
    · induction j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hr
      | cast j => simpa only [Fin.snoc_castSucc] using hxrest j
    rcases hm with ⟨j, h⟩ | h
    · exact ⟨j.castSucc, by simpa only [Fin.snoc_castSucc] using h⟩
    · exact ⟨Fin.last k, by simpa only [Fin.snoc_last] using h⟩

/-- **The function decreases along a broken trajectory.** If `f` is continuous and antitone along
the orbits, and there is a broken trajectory from `p` to `r`, recorded on any levels, then
`f r ≤ f p`. -/
theorem value_le_of_mem_brokenTrajectoryRecords (hf : Continuous f)
    (hanti : ∀ x, Antitone fun t ↦ f (φ t x)) (hw : w ∈ φ.brokenTrajectoryRecords f p r c) :
    f r ≤ f p := by
  obtain ⟨k, x, z, rfl, rfl, -, -, hz, -⟩ := hw
  exact antitone_apply_of_chain hf hanti hz (Fin.zero_le _)

/-- **The function decreases strictly along a broken trajectory between distinct points.** For a
continuous function on a `T₁` space, antitone along the orbits and constant only along the orbits
of rest points, if there is a broken trajectory from `p` to `r ≠ p`, recorded on any levels, then
`f r < f p`. -/
theorem value_lt_of_mem_brokenTrajectoryRecords [T1Space M] (hf : Continuous f)
    (hanti : ∀ y, Antitone fun t ↦ f (φ t y))
    (hrest : ∀ y, (∀ t, f (φ t y) = f y) → ∀ t, φ t y = y) (hpr : p ≠ r)
    (hw : w ∈ φ.brokenTrajectoryRecords f p r c) : f r < f p := by
  obtain ⟨k, x, z, rfl, rfl, -, hxne, hz, -⟩ := hw
  refine strictAnti_apply_of_chain hf hanti hrest hxne hz (Fin.pos_iff_ne_zero.2 fun h ↦ hpr ?_)
  rw [h]

/-- **The start of a broken trajectory is a rest point**, whatever the levels of the record. -/
theorem apply_eq_of_mem_brokenTrajectoryRecords_left
    (hw : w ∈ φ.brokenTrajectoryRecords f p r c) (t : ℝ) : φ t p = p := by
  obtain ⟨k, x, -, rfl, -, hxc, -⟩ := hw
  exact hxc _ t

/-- **The end of a broken trajectory is a rest point**, whatever the levels of the record. -/
theorem apply_eq_of_mem_brokenTrajectoryRecords_right
    (hw : w ∈ φ.brokenTrajectoryRecords f p r c) (t : ℝ) : φ t r = r := by
  obtain ⟨k, x, -, -, rfl, hxc, -⟩ := hw
  exact hxc _ t

/-- The points of a record of broken trajectories lie on their levels. -/
theorem value_apply_eq_of_mem_brokenTrajectoryRecords (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    (i : ι) : f (w i) = c i := by
  obtain ⟨_, _, _, -, -, -, -, -, hrec⟩ := hw
  exact (hrec i).1

/-- The points of a record of a broken trajectory from `p` to `r`, for a continuous function on a
`T₁` space that decreases strictly along the orbit of each point that `φ` moves, lie strictly
between the values of `f` at `r` and at `p`: each lies on a component of the broken trajectory. -/
theorem value_apply_mem_Ioo_of_mem_brokenTrajectoryRecords [T1Space M] (hf : Continuous f)
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
    (hw : w ∈ φ.brokenTrajectoryRecords f p r c) (i : ι) : f (w i) ∈ Ioo (f r) (f p) := by
  obtain ⟨k, x, z, rfl, rfl, -, hxne, hz, hrec⟩ := hw
  obtain ⟨-, j, t, ht⟩ := hrec i
  exact ht ▸ value_apply_flow_mem_Ioo_ends_of_chain hf hstrict hxne hz rfl rfl j t

/-- The levels of a record of a broken trajectory from `p` to `r`, for a continuous function on a
`T₁` space that decreases strictly along the orbit of each point that `φ` moves, lie strictly
between the values of `f` at `r` and at `p`. -/
theorem level_mem_Ioo_of_mem_brokenTrajectoryRecords [T1Space M] (hf : Continuous f)
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
    (hw : w ∈ φ.brokenTrajectoryRecords f p r c) (i : ι) : c i ∈ Ioo (f r) (f p) :=
  value_apply_eq_of_mem_brokenTrajectoryRecords hw i ▸
    value_apply_mem_Ioo_of_mem_brokenTrajectoryRecords hf hstrict hw i

/-- **Unbroken trajectories are broken trajectories with one component.** -/
theorem trajectoryRecords_subset_brokenTrajectoryRecords (hp : ∀ t, φ t p = p)
    (hr : ∀ t, φ t r = r) (hpr : p ≠ r) (c : ι → ℝ) :
    φ.trajectoryRecords f p r c ⊆ φ.brokenTrajectoryRecords f p r c := by
  rintro w ⟨y, hy, hw⟩
  refine ⟨1, ![p, r], ![y], rfl, rfl, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun i ↦
    ⟨(hw i).1, 0, (hw i).2⟩⟩ <;> fin_cases j
  exacts [hp, hr, hpr, hy]

/-- **Unbroken trajectories between distinct points are broken trajectories with one component.**
On a Hausdorff space the ends of a trajectory are rest points of the flow, so they need not be
assumed fixed. -/
theorem trajectoryRecords_subset_brokenTrajectoryRecords_of_ne [T2Space M] (hpr : p ≠ r)
    (c : ι → ℝ) : φ.trajectoryRecords f p r c ⊆ φ.brokenTrajectoryRecords f p r c := fun w hw ↦ by
  obtain ⟨y, hy, -⟩ := mem_trajectoryRecords.1 hw
  exact trajectoryRecords_subset_brokenTrajectoryRecords (fixed_of_mem_unstableSet hy.1)
    (fixed_of_mem_stableSet hy.2) hpr c hw

/-- **A broken trajectory with one component is unbroken.** The record of a broken trajectory from
`p` to `r` whose chain of rest points is `p, r` is the record of the trajectory from `p` to `r`
through its single component. -/
theorem mem_trajectoryRecords_of_chain_one {x : Fin 2 → M} {z : Fin 1 → M} (hx0 : x 0 = p)
    (hx1 : x (Fin.last 1) = r)
    (hz : ∀ j : Fin 1, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    (hw : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i) :
    w ∈ φ.trajectoryRecords f p r c := by
  refine ⟨z 0, ?_, fun i ↦ ⟨(hw i).1, ?_⟩⟩
  · rw [← hx0, ← hx1]
    exact hz 0
  · obtain ⟨-, j, t, ht⟩ := hw i
    exact ⟨t, by rwa [Fin.fin_one_eq_zero j] at ht⟩

/-- **A broken trajectory between distinct points is unbroken or has two components or more.**
A record of a broken trajectory from `p` to `r ≠ p` is the record of a trajectory from `p` to `r`,
or it is recorded along a chain of rest points `p = x 0, x 1, …, x (k + 2) = r` with at least two
steps. In the second case `mem_trajectoryRecords_of_chain` and
`mem_brokenTrajectoryRecords_of_chain` split it at its first breaking point `x 1`. -/
theorem mem_trajectoryRecords_or_exists_chain (hpr : p ≠ r)
    (hw : w ∈ φ.brokenTrajectoryRecords f p r c) :
    w ∈ φ.trajectoryRecords f p r c ∨
      ∃ (k : ℕ) (x : Fin (k + 2 + 1) → M) (z : Fin (k + 2) → M), x 0 = p ∧
        x (Fin.last (k + 2)) = r ∧ (∀ j t, φ t (x j) = x j) ∧
        (∀ j : Fin (k + 2), x j.castSucc ≠ x j.succ) ∧
        (∀ j : Fin (k + 2), z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ)) ∧
        ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i := by
  obtain ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hrec⟩ := hw
  obtain _ | _ | k := k
  · exact absurd (hx0.symm.trans hxk) hpr
  · exact Or.inl (mem_trajectoryRecords_of_chain_one hx0 hxk hz hrec)
  · exact Or.inr ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hrec⟩

/-- **Without an intermediate value of a rest point broken trajectories are unbroken.** Let `f`
be a continuous function on a `T₁` space, antitone along the orbits and constant only along the
orbits of rest points. If no rest point of `φ` takes a value strictly between `f r` and `f p`,
every broken trajectory from `p` to `r` has a single component: `f` decreases strictly along its
chain of rest points, so the rest point after a first step would take such a value. Its records
are those of the unbroken trajectories from `p` to `r`. -/
theorem brokenTrajectoryRecords_eq_trajectoryRecords_of_forall_notMem [T1Space M]
    (hf : Continuous f) (hanti : ∀ y, Antitone fun t ↦ f (φ t y))
    (hrest : ∀ y, (∀ t, f (φ t y) = f y) → ∀ t, φ t y = y)
    (hp : ∀ t, φ t p = p) (hr : ∀ t, φ t r = r) (hpr : p ≠ r)
    (hval : ∀ y, (∀ t, φ t y = y) → f y ∉ Ioo (f r) (f p)) (c : ι → ℝ) :
    φ.brokenTrajectoryRecords f p r c = φ.trajectoryRecords f p r c := by
  refine Subset.antisymm
    (fun w hw ↦ (mem_trajectoryRecords_or_exists_chain hpr hw).resolve_right ?_)
    (trajectoryRecords_subset_brokenTrajectoryRecords hp hr hpr c)
  -- The rest point `x 1` would take a value strictly between `f r` and `f p`.
  rintro ⟨k, x, z, rfl, rfl, hxc, hxne, hz, -⟩
  exact hval (x 1) (hxc 1) (value_apply_one_mem_Ioo_of_chain hf hanti hrest hxne hz)

/-- **The points of a record on the levels of a step lie on the trajectory of that step.** If `f`
is continuous and antitone along the orbits, the point of a record of a broken trajectory through
the chain `x`, made of the points `z j`, on a level strictly between `f (x (j + 1))` and `f (x j)`
lies on the orbit of `z j`. -/
theorem exists_apply_eq_of_mem_Ioo (hf : Continuous f) (hanti : ∀ y, Antitone fun t ↦ f (φ t y))
    {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M}
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    (hw : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i) {i : ι} {j : Fin k}
    (hij : c i ∈ Ioo (f (x j.succ)) (f (x j.castSucc))) : ∃ t, φ t (z j) = w i := by
  obtain ⟨hwc, j', t, ht⟩ := hw i
  -- The point `w i` lies on the trajectory of a step `j'`, which can only be the step `j`.
  obtain rfl : j = j' := eq_of_value_apply_flow_mem_Ioo_of_chain hf hanti hz (by rwa [ht, hwc])
  exact ⟨t, ht⟩

/-- **The first component of a broken trajectory.** If `f` is continuous and antitone along the
orbits, a record of a broken trajectory through the chain `p = x 0, q = x 1, …`, on levels
strictly between `f q` and `f p`, is the record of the trajectory from `p` to `q` formed by its
first component. -/
theorem mem_trajectoryRecords_of_chain (hf : Continuous f)
    (hanti : ∀ y, Antitone fun t ↦ f (φ t y)) {k : ℕ} {x : Fin (k + 1 + 1) → M}
    {z : Fin (k + 1) → M} {q : M} (hx0 : x 0 = p) (hx1 : x 1 = q)
    (hz : ∀ j : Fin (k + 1), z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    (hw : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i) (hc : ∀ i, c i ∈ Ioo (f q) (f p)) :
    w ∈ φ.trajectoryRecords f p q c := by
  subst hx0 hx1
  exact ⟨z 0, by simpa using hz 0, fun i ↦ ⟨(hw i).1,
    exists_apply_eq_of_mem_Ioo hf hanti hz hw (j := 0) (by simpa using hc i)⟩⟩

/-- **The other components of a broken trajectory.** If `f` is continuous and antitone along the
orbits, a record of a broken trajectory through the chain `x 0, q = x 1, …, x (k + 1) = r`, on
levels below `f q`, is the record of the broken trajectory from `q` to `r` formed by its other
components: no point on such a level lies on the first component, whose values are at least
`f q`. -/
theorem mem_brokenTrajectoryRecords_of_chain (hf : Continuous f)
    (hanti : ∀ y, Antitone fun t ↦ f (φ t y)) {k : ℕ} {x : Fin (k + 1 + 1) → M}
    {z : Fin (k + 1) → M} {q : M} (hx1 : x 1 = q) (hxk : x (Fin.last (k + 1)) = r)
    (hxc : ∀ j t, φ t (x j) = x j) (hxne : ∀ j : Fin (k + 1), x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin (k + 1), z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    (hw : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i) (hc : ∀ i, c i < f q) :
    w ∈ φ.brokenTrajectoryRecords f q r c := by
  subst hx1 hxk
  refine ⟨k, Fin.tail x, Fin.tail z, rfl, by simp [Fin.tail], fun j ↦ hxc _, fun j ↦ ?_,
    fun j ↦ ?_, fun i ↦ ?_⟩
  · simpa [Fin.tail, ← Fin.succ_castSucc] using hxne j.succ
  · simpa [Fin.tail, ← Fin.succ_castSucc] using hz j.succ
  obtain ⟨hwc, j, t, ht⟩ := hw i
  induction j using Fin.cases with
  | zero =>
    have h := value_apply_flow_mem_Icc_of_chain hf hanti hz 0 t
    rw [ht, hwc] at h
    exact absurd (hc i) (not_lt.2 (by simpa using h.1))
  | succ j => exact ⟨hwc, j, t, ht⟩

end Flow

end
