/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Basic
import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Level
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import SymplecticGeometry.Order.Fin.StrictMono
import TauCeti.Dynamics.Flow.ConnectingOrbit

/-!
# A record on dense levels determines a broken trajectory

Let `φ` be a flow of `ℝ` on a Hausdorff space `M` and `f : M → ℝ` a continuous function that
decreases strictly along the orbit of each point that `φ` moves. Let one family `w` record two
broken trajectories from `p` to `r` (in the sense of `Flow.brokenTrajectoryRecords`), one through
the chain `x 0, …, x k` of rest points with components through the points `z j`, the other through
`x' 0, …, x' k'` with components through the points `z' j`, on levels dense in `Ioo (f r) (f p)`.
Then the two broken trajectories are the same, up to the choice of a point on each component:

* `Flow.range_eq_of_chain_of_chain`: their chains have the same points;
* `Flow.length_eq_of_chain_of_chain`: they have the same number of components, `k = k'`;
* `Flow.eq_of_chain_of_chain`: for `k = k'`, they have the same rest points, `x = x'`;
* `Flow.orbit_eq_of_chain_of_chain`: for `k = k'`, the components agree,
  `φ.orbit (z j) = φ.orbit (z' j)`.

On two broken trajectories with the same rest points and components on the same orbits, two
points with the same limits lie on one orbit (`Flow.mem_orbit_of_chain_of_orbit_eq`).

Every point of one of them lies on the other (`Flow.mem_chain_of_mem_chain`). A rest point of one
is fixed by `φ`, while no point of a component is, so the rest points of the two chains are the
same points. Along each chain `f` decreases strictly (`Flow.strictAnti_apply_of_chain`), which
orders them, and two strictly antitone maps out of `Fin (k + 1)` and `Fin (k' + 1)` with the same
range have `k = k'` and agree (`Fin.exists_eq_cast_of_strictMono_of_range_eq`). The component
`j` is the part of the broken trajectory with values in `Ioo (f (x (j + 1))) (f (x j))`, so the
components agree as well.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1 (broken trajectories).
-/

public section

open Set

namespace Flow

variable {M : Type*} [TopologicalSpace M] [T2Space M] {φ : Flow ℝ M} {f : M → ℝ} {ι : Type*}
  {p r : M} {c : ι → ℝ} {w : ι → M}

variable {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M}
  (hf : Continuous f) (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y))
  (hdense : Ioo (f r) (f p) ⊆ closure (range c))
  (hx0 : x 0 = p) (hxk : x (Fin.last k) = r) (hxc : ∀ j t, φ t (x j) = x j)
  (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
  (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
  (hw : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i)
include hf hstrict hdense hx0 hxk hxc hxne hz hw

/-- The rest points of a broken trajectory are rest points of every other broken trajectory with
the same record on dense levels: they lie on it, and no point of a component is fixed by `φ`. -/
private theorem range_subset_of_chain_of_chain {k' : ℕ} {x' : Fin (k' + 1) → M}
    {z' : Fin k' → M} (hx'0 : x' 0 = p) (hx'c : ∀ j t, φ t (x' j) = x' j)
    (hx'ne : ∀ j : Fin k', x' j.castSucc ≠ x' j.succ)
    (hz' : ∀ j : Fin k', z' j ∈ φ.unstableSet (x' j.castSucc) ∩ φ.stableSet (x' j.succ))
    (hw' : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z' j) = w i) : range x ⊆ range x' := by
  rintro _ ⟨l, rfl⟩
  rcases mem_chain_of_mem_chain hf hstrict hdense hx0 hxk hxne hz hw hx'0 hx'c hz' hw'
    (Or.inl ⟨l, rfl⟩) with ⟨l', hl'⟩ | ⟨j, t, h⟩
  · exact ⟨l', hl'⟩
  · -- `x l` is fixed by `φ`, while `t ↦ φ t (z' j)` is injective.
    have h1 : φ (1 + t) (z' j) = φ t (z' j) := by rw [map_add, h, hxc]
    exact absurd (orbit_injective_of_ne_of_mem_unstableSet_inter_stableSet (hx'ne j) (hz' j) h1)
      (by simp)

/-- **Two broken trajectories with the same record on dense levels have the same rest points.**
Let `f` be continuous on a Hausdorff space and decrease strictly along the orbit of each point that
`φ` moves. If one family `w` records, on levels dense in `Ioo (f r) (f p)`, both the broken
trajectory from `p` to `r` through the rest points `x 0, …, x k` and the one through
`x' 0, …, x' k'`, then the two chains have the same points. -/
theorem range_eq_of_chain_of_chain {k' : ℕ} {x' : Fin (k' + 1) → M} {z' : Fin k' → M}
    (hx'0 : x' 0 = p) (hx'k : x' (Fin.last k') = r) (hx'c : ∀ j t, φ t (x' j) = x' j)
    (hx'ne : ∀ j : Fin k', x' j.castSucc ≠ x' j.succ)
    (hz' : ∀ j : Fin k', z' j ∈ φ.unstableSet (x' j.castSucc) ∩ φ.stableSet (x' j.succ))
    (hw' : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z' j) = w i) :
    range x = range x' :=
  (range_subset_of_chain_of_chain hf hstrict hdense hx0 hxk hxc hxne hz hw hx'0 hx'c hx'ne hz'
    hw').antisymm
    (range_subset_of_chain_of_chain hf hstrict hdense hx'0 hx'k hx'c hx'ne hz' hw' hx0 hxc hxne hz
      hw)

/-- **Two broken trajectories with the same record on dense levels have the same number of
components.** Let `f` be continuous on a Hausdorff space and decrease strictly along the orbit of
each point that `φ` moves. If one family `w` records, on levels dense in `Ioo (f r) (f p)`, both
the broken trajectory from `p` to `r` through the rest points `x 0, …, x k` and the one through
`x' 0, …, x' k'`, then `k = k'`. -/
theorem length_eq_of_chain_of_chain {k' : ℕ} {x' : Fin (k' + 1) → M} {z' : Fin k' → M}
    (hx'0 : x' 0 = p) (hx'k : x' (Fin.last k') = r) (hx'c : ∀ j t, φ t (x' j) = x' j)
    (hx'ne : ∀ j : Fin k', x' j.castSucc ≠ x' j.succ)
    (hz' : ∀ j : Fin k', z' j ∈ φ.unstableSet (x' j.castSucc) ∩ φ.stableSet (x' j.succ))
    (hw' : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z' j) = w i) :
    k = k' := by
  -- `l ↦ f (x l)` and `l ↦ f (x' l)` are strictly antitone, with the same range.
  obtain ⟨h, -⟩ := Fin.exists_eq_cast_of_strictMono_of_range_eq
    (strictAnti_apply_of_chain_of_strictAnti hf hstrict hxne hz).dual_right
    (strictAnti_apply_of_chain_of_strictAnti hf hstrict hx'ne hz').dual_right (by
      rw [range_comp, range_comp, range_comp' f x, range_comp' f x',
        range_eq_of_chain_of_chain hf hstrict hdense hx0 hxk hxc hxne hz hw hx'0 hx'k hx'c hx'ne
          hz' hw'])
  exact Nat.succ_injective h

/-- **Two broken trajectories with the same record on dense levels have the same chain of rest
points.** Let `f` be continuous on a Hausdorff space and decrease strictly along the orbit of each
point that `φ` moves. If one family `w` records, on levels dense in `Ioo (f r) (f p)`, both the
broken trajectory from `p` to `r` through the rest points `x 0, …, x k` and the one through
`x' 0, …, x' k`, then `x = x'`. Any two such broken trajectories have the same number of
components (`Flow.length_eq_of_chain_of_chain`). -/
theorem eq_of_chain_of_chain {x' : Fin (k + 1) → M} {z' : Fin k → M}
    (hx'0 : x' 0 = p) (hx'k : x' (Fin.last k) = r) (hx'c : ∀ j t, φ t (x' j) = x' j)
    (hx'ne : ∀ j : Fin k, x' j.castSucc ≠ x' j.succ)
    (hz' : ∀ j : Fin k, z' j ∈ φ.unstableSet (x' j.castSucc) ∩ φ.stableSet (x' j.succ))
    (hw' : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z' j) = w i) :
    x = x' := by
  -- `l ↦ f (x l)` and `l ↦ f (x' l)` are strictly antitone, with the same range.
  obtain ⟨_, h⟩ := Fin.exists_eq_cast_of_strictMono_of_range_eq
    (strictAnti_apply_of_chain_of_strictAnti hf hstrict hxne hz).dual_right
    (strictAnti_apply_of_chain_of_strictAnti hf hstrict hx'ne hz').dual_right (by
      rw [range_comp, range_comp, range_comp' f x, range_comp' f x',
        range_eq_of_chain_of_chain hf hstrict hdense hx0 hxk hxc hxne hz hw hx'0 hx'k hx'c hx'ne
          hz' hw'])
  -- Two points of the second broken trajectory on the same level are equal.
  funext l
  exact eq_of_value_eq_of_chain hf hstrict hx'ne hz'
    (mem_chain_of_mem_chain hf hstrict hdense hx0 hxk hxne hz hw hx'0 hx'c hz' hw'
      (Or.inl ⟨l, rfl⟩)) (Or.inl ⟨l, rfl⟩) (by simpa using h l)

/-- **Two broken trajectories with the same record on dense levels have the same components.**
Let `f` be continuous on a Hausdorff space and decrease strictly along the orbit of each point that
`φ` moves. If one family `w` records, on levels dense in `Ioo (f r) (f p)`, both the broken
trajectory from `p` to `r` through the rest points `x 0, …, x k` with components through the
points `z j`, and the one through `x' 0, …, x' k` with components through the points `z' j`, then
`z j` and `z' j` lie on the same orbit for each `j`. -/
theorem orbit_eq_of_chain_of_chain {x' : Fin (k + 1) → M} {z' : Fin k → M}
    (hx'0 : x' 0 = p) (hx'k : x' (Fin.last k) = r) (hx'c : ∀ j t, φ t (x' j) = x' j)
    (hx'ne : ∀ j : Fin k, x' j.castSucc ≠ x' j.succ)
    (hz' : ∀ j : Fin k, z' j ∈ φ.unstableSet (x' j.castSucc) ∩ φ.stableSet (x' j.succ))
    (hw' : ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z' j) = w i) (j : Fin k) :
    φ.orbit (z j) = φ.orbit (z' j) := by
  have hanti := fun y ↦ antitone_apply_of_strictAnti (hstrict y)
  obtain rfl := eq_of_chain_of_chain hf hstrict hdense hx0 hxk hxc hxne hz hw hx'0 hx'k hx'c hx'ne
    hz' hw'
  have hj := value_apply_flow_mem_Ioo_of_chain hf hstrict hxne hz j 0
  rw [map_zero_apply] at hj
  rcases mem_chain_of_mem_chain hf hstrict hdense hx0 hxk hxne hz hw hx'0 hx'c hz' hw'
    (Or.inr ⟨j, 0, map_zero_apply φ (z j)⟩) with ⟨l, hl⟩ | ⟨j', t, h⟩
  · -- No rest point lies strictly between the levels of the ends of the component `j`.
    exact (value_notMem_Ioo_of_chain hf hanti hz l j (hl ▸ hj)).elim
  -- The component of the second broken trajectory through `z j` is the one between the same rest
  -- points.
  obtain rfl : j = j' := eq_of_value_apply_flow_mem_Ioo_of_chain hf hanti hz' (h ▸ hj)
  rw [← h, orbit_apply]

omit hdense hx0 hxk hxc hw in
/-- **Points with the same limits on two broken trajectories along the same orbits lie on one
orbit.** Let `f` be continuous on a Hausdorff space and decrease strictly along the orbit of each
point that `φ` moves. Let `x 0, …, x k` be a chain of points, consecutive ones distinct, and let
the points `z j` and `z' j` both join `x j` to `x (j + 1)`, with `φ.orbit (z j) = φ.orbit (z' j)`.
If `y` is a rest point or lies on the orbit of some `z j`, `y'` is a rest point or lies on the orbit
of some `z' j`, and both lie in `Wᵘ(a) ∩ Wˢ(b)`, then `y'` lies on the orbit of `y`. -/
theorem mem_orbit_of_chain_of_orbit_eq {z' : Fin k → M}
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
      ((apply_mem_unstableSet_iff φ t).2 (hw j).1), by_contra fun h ↦
        disjoint_left.1 (disjoint_stableSet h) hu.2 ((apply_mem_stableSet_iff φ t).2 (hw j).2)⟩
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
  · exact absurd ((eq_of_mem_unstableSet hy' hy'ab.1).symm.trans
      (eq_of_mem_stableSet hy' hy'ab.2)) (hxne j)
  -- The two components start at the same rest point, so they are the same component.
  obtain ⟨h1, -⟩ := hlim hz' hy'ab j' t' rfl
  obtain rfl : j = j' := Fin.castSucc_injective _
    ((strictAnti_apply_of_chain_of_strictAnti hf hstrict hxne hz).injective (congrArg f h1))
  rw [orbit_apply, horb j]
  exact φ.mem_orbit _ _

end Flow

end
