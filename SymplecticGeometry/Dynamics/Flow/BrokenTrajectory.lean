/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# Records of broken trajectories of a flow with a strict Lyapunov function

Let `φ` be a flow of `ℝ` on a topological space `M` and `f : M → ℝ` a continuous *strict Lyapunov
function*: `f (φ t x) < f x` whenever `t > 0` and `φ t x ≠ x`. Then `f` never increases along the
orbits (`Flow.antitone_apply_of_lt`), and along a trajectory from a point `a` to a point `b`, that
is a point `y` of `W^u(a) ∩ W^s(b)`, the value `f y` lies in `[f b, f a]`, and in `(f b, f a)` when
`a ≠ b` (`Flow.mem_Icc_of_mem_unstableSet_inter_stableSet_of_antitone`,
`Flow.mem_Ioo_of_mem_unstableSet_inter_stableSet_of_lt`): if `f y` were `f a`, say, `f` would be
constant on the orbit of `y` between the times `-1` and `0`, so `φ (-1) y` would be fixed by `φ 1`,
the orbit of `y` would be periodic, and a periodic orbit with a limit is the limit.

A *broken trajectory* from `p` to `r` is a chain of rest points `p = x 0, …, x k = r` of `φ`,
consecutive ones distinct, with a point `z j` of a trajectory from `x j` to `x (j + 1)` for each
`j`. Given levels `c : ι → ℝ`, it is recorded by families `w : ι → M` with `f (w i) = c i` and each
`w i` on the orbit of some `z j` (`Flow.brokenTrajectoryRecords`); a trajectory from `p` to `r` is
recorded in the same way by the points of its orbit (`Flow.trajectoryRecords`). Along the chain `f`
decreases strictly, so the points and levels of a record of a broken trajectory from `p` to `r` lie
in `Ioo (f r) (f p)`.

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
`mem_morseTrajectoryRecords_of_chain_one` and
`morseBrokenTrajectoryRecords_eq_morseTrajectoryRecords_of_forall_notMem`, with the bounds
above in place of `TauCeti.IsAdaptedPseudoGradient.mem_Icc_of_mem_unstableSet_inter_stableSet`
and `TauCeti.IsAdaptedPseudoGradient.mem_Ioo_of_mem_unstableSet_inter_stableSet`.

## Main declarations

In the namespace `Flow`:

* `trajectoryRecords φ f p r c`, `brokenTrajectoryRecords φ f p r c`: the trajectories and the
  broken trajectories from `p` to `r`, recorded on the levels `c`.
* `mem_Ioo_of_mem_unstableSet_inter_stableSet_of_lt`: a trajectory between distinct points lies
  strictly between their values.
* `antitone_apply_of_chain`, `strictAnti_apply_of_chain`, `chain_snoc`: chains joined by
  trajectories.
* `value_lt_of_mem_brokenTrajectoryRecords`, `value_apply_mem_Ioo_of_mem_brokenTrajectoryRecords`,
  `level_mem_Ioo_of_mem_brokenTrajectoryRecords`: the values along a broken trajectory.
* `trajectoryRecords_subset_brokenTrajectoryRecords`, `mem_trajectoryRecords_of_chain_one`,
  `brokenTrajectoryRecords_eq_trajectoryRecords_of_forall_notMem`: unbroken trajectories are the
  broken trajectories with one component.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.1 (broken trajectories).
-/

public section

open Filter Set Topology

namespace Flow

variable {M : Type*} [TopologicalSpace M] {φ : Flow ℝ M} {f : M → ℝ} {ι : Type*}

section Lyapunov

variable {a b y : M}

/-- **Trajectories lie between the values of their ends.** If `f` is antitone along the orbit of a
point `y` of `W^u(a) ∩ W^s(b)` and continuous at `a` and `b`, then `f b ≤ f y ≤ f a`. -/
theorem mem_Icc_of_mem_unstableSet_inter_stableSet_of_antitone
    (hy : y ∈ φ.unstableSet a ∩ φ.stableSet b) (ha : ContinuousAt f a) (hb : ContinuousAt f b)
    (hanti : Antitone fun t ↦ f (φ t y)) : f y ∈ Icc (f b) (f a) :=
  ⟨le_of_mem_stableSet_of_antitone hy.2 hb hanti, le_of_mem_unstableSet_of_antitone hy.1 ha hanti⟩

/-- **Trajectories between distinct points lie strictly between their values.** For a strict
Lyapunov function `f` of a flow on a `T₁` space, continuous at `a` and `b`, a point `y` of
`W^u(a) ∩ W^s(b)` with `a ≠ b` satisfies `f b < f y < f a`. -/
theorem mem_Ioo_of_mem_unstableSet_inter_stableSet_of_lt [T1Space M] (ha : ContinuousAt f a)
    (hb : ContinuousAt f b)
    (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x) (hab : a ≠ b)
    (hy : y ∈ φ.unstableSet a ∩ φ.stableSet b) : f y ∈ Ioo (f b) (f a) := by
  have hanti := antitone_apply_of_lt hlt
  have hIcc : ∀ s, f (φ s y) ∈ Icc (f b) (f a) := fun s ↦
    mem_Icc_of_mem_unstableSet_inter_stableSet_of_antitone
      (isInvariant_unstableSet_inter_stableSet φ a b s hy) ha hb (hanti _)
  -- If `f` does not drop between `φ s y` and `φ 1 (φ s y)`, then `φ s y` is fixed by `φ 1`, so
  -- the orbit of `y` is periodic, and `y` is both `a` and `b`.
  have hper : ∀ s, f (φ 1 (φ s y)) ≠ f (φ s y) := fun s hs ↦ by
    have hfix : φ 1 (φ s y) = φ s y := by_contra fun h ↦ (hlt _ 1 one_pos h).ne hs
    have hp : Function.Periodic (fun t ↦ φ t y) 1 := fun t ↦
      calc φ (t + 1) y = φ (t - s) (φ 1 (φ s y)) := by
            rw [← map_add, ← map_add]; congr 1; ring
        _ = φ t y := by rw [hfix, ← map_add]; congr 1; ring
    exact hab ((eq_of_mem_unstableSet_of_periodic hy.1 one_ne_zero hp).symm.trans
      (eq_of_mem_stableSet_of_periodic hy.2 one_ne_zero hp))
  have h0 := hIcc 0
  rw [map_zero_apply] at h0
  refine ⟨h0.1.lt_of_ne fun h ↦ hper 0 ?_, h0.2.lt_of_ne fun h ↦ hper (-1) ?_⟩
  · rw [map_zero_apply]
    exact le_antisymm (by simpa only [map_zero_apply] using hanti y zero_le_one)
      (h.symm.le.trans (hIcc 1).1)
  · have h1 : φ 1 (φ (-1) y) = y := by rw [← map_add, add_neg_cancel, map_zero_apply]
    rw [h1]
    exact le_antisymm (by simpa only [h1, map_zero_apply] using hanti (φ (-1) y) zero_le_one)
      ((hIcc (-1)).2.trans h.ge)

end Lyapunov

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

/-- **`f` decreases strictly along a chain joined by trajectories.** For a continuous strict
Lyapunov function on a `T₁` space, if consecutive points `x j ≠ x (j + 1)` of a chain are joined
by trajectories, then `j ↦ f (x j)` is strictly antitone. -/
theorem strictAnti_apply_of_chain [T1Space M] (hf : Continuous f)
    (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x) {k : ℕ} {x : Fin (k + 1) → M}
    {z : Fin k → M} (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ)) :
    StrictAnti fun j ↦ f (x j) :=
  Fin.strictAnti_iff_succ_lt.2 fun j ↦
    have h := mem_Ioo_of_mem_unstableSet_inter_stableSet_of_lt hf.continuousAt hf.continuousAt
      hlt (hxne j) (hz j)
    h.1.trans h.2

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

/-- **The function decreases along a broken trajectory.** If `f` is continuous and antitone along
the orbits, and there is a broken trajectory from `p` to `r`, recorded on any levels, then
`f r ≤ f p`. -/
theorem value_le_of_mem_brokenTrajectoryRecords (hf : Continuous f)
    (hanti : ∀ x, Antitone fun t ↦ f (φ t x)) (hw : w ∈ φ.brokenTrajectoryRecords f p r c) :
    f r ≤ f p := by
  obtain ⟨k, x, z, rfl, rfl, -, -, hz, -⟩ := hw
  exact antitone_apply_of_chain hf hanti hz (Fin.zero_le _)

/-- **The function decreases strictly along a broken trajectory between distinct points.** For a
continuous strict Lyapunov function on a `T₁` space, if there is a broken trajectory from `p` to
`r ≠ p`, recorded on any levels, then `f r < f p`. -/
theorem value_lt_of_mem_brokenTrajectoryRecords [T1Space M] (hf : Continuous f)
    (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x) (hpr : p ≠ r)
    (hw : w ∈ φ.brokenTrajectoryRecords f p r c) : f r < f p := by
  obtain ⟨k, x, z, rfl, rfl, -, hxne, hz, -⟩ := hw
  refine strictAnti_apply_of_chain hf hlt hxne hz (Fin.pos_iff_ne_zero.2 fun h ↦ hpr ?_)
  rw [h]

/-- **The end of a broken trajectory is a rest point**, whatever the levels of the record. -/
theorem apply_eq_of_mem_brokenTrajectoryRecords (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    (t : ℝ) : φ t r = r := by
  obtain ⟨k, x, -, -, rfl, hxc, -⟩ := hw
  exact hxc _ t

/-- The points of a record of broken trajectories lie on their levels. -/
theorem value_apply_eq_of_mem_brokenTrajectoryRecords (hw : w ∈ φ.brokenTrajectoryRecords f p r c)
    (i : ι) : f (w i) = c i := by
  obtain ⟨_, _, _, -, -, -, -, -, hrec⟩ := hw
  exact (hrec i).1

/-- The points of a record of a broken trajectory from `p` to `r`, for a continuous strict
Lyapunov function on a `T₁` space, lie strictly between the values of `f` at `r` and at `p`: each
lies on a component of the broken trajectory. -/
theorem value_apply_mem_Ioo_of_mem_brokenTrajectoryRecords [T1Space M] (hf : Continuous f)
    (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x)
    (hw : w ∈ φ.brokenTrajectoryRecords f p r c) (i : ι) : f (w i) ∈ Ioo (f r) (f p) := by
  obtain ⟨k, x, z, rfl, rfl, -, hxne, hz, hrec⟩ := hw
  obtain ⟨-, j, t, ht⟩ := hrec i
  have hj := mem_Ioo_of_mem_unstableSet_inter_stableSet_of_lt hf.continuousAt hf.continuousAt hlt
    (hxne j)
    (ht ▸ isInvariant_unstableSet_inter_stableSet φ _ _ t (hz j))
  have hanti := antitone_apply_of_chain hf (antitone_apply_of_lt hlt) hz
  exact ⟨(hanti (Fin.le_last _)).trans_lt hj.1, hj.2.trans_le (hanti (Fin.zero_le _))⟩

/-- The levels of a record of a broken trajectory from `p` to `r`, for a continuous strict
Lyapunov function on a `T₁` space, lie strictly between the values of `f` at `r` and at `p`. -/
theorem level_mem_Ioo_of_mem_brokenTrajectoryRecords [T1Space M] (hf : Continuous f)
    (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x)
    (hw : w ∈ φ.brokenTrajectoryRecords f p r c) (i : ι) : c i ∈ Ioo (f r) (f p) :=
  value_apply_eq_of_mem_brokenTrajectoryRecords hw i ▸
    value_apply_mem_Ioo_of_mem_brokenTrajectoryRecords hf hlt hw i

/-- **Unbroken trajectories are broken trajectories with one component.** -/
theorem trajectoryRecords_subset_brokenTrajectoryRecords (hp : ∀ t, φ t p = p)
    (hr : ∀ t, φ t r = r) (hpr : p ≠ r) (c : ι → ℝ) :
    φ.trajectoryRecords f p r c ⊆ φ.brokenTrajectoryRecords f p r c := by
  rintro w ⟨y, hy, hw⟩
  refine ⟨1, ![p, r], ![y], rfl, rfl, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun i ↦
    ⟨(hw i).1, 0, (hw i).2⟩⟩ <;> fin_cases j
  exacts [hp, hr, hpr, hy]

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

/-- **Without an intermediate value of a rest point broken trajectories are unbroken.** Let `f`
be a continuous strict Lyapunov function on a `T₁` space. If no rest point of `φ` takes a value
strictly between `f r` and `f p`, every broken trajectory from `p` to `r` has a single component:
`f` decreases strictly along its chain of rest points, so the rest point after a first step would
take such a value. Its records are those of the unbroken trajectories from `p` to `r`. -/
theorem brokenTrajectoryRecords_eq_trajectoryRecords_of_forall_notMem [T1Space M]
    (hf : Continuous f) (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x)
    (hp : ∀ t, φ t p = p) (hr : ∀ t, φ t r = r) (hpr : p ≠ r)
    (hrest : ∀ y, (∀ t, φ t y = y) → f y ∉ Ioo (f r) (f p)) (c : ι → ℝ) :
    φ.brokenTrajectoryRecords f p r c = φ.trajectoryRecords f p r c := by
  refine Subset.antisymm ?_ (trajectoryRecords_subset_brokenTrajectoryRecords hp hr hpr c)
  rintro w ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hw⟩
  have hanti := strictAnti_apply_of_chain hf hlt hxne hz
  obtain _ | _ | k := k
  · exact absurd (hx0.symm.trans hxk) hpr
  · exact mem_trajectoryRecords_of_chain_one hx0 hxk hz hw
  · -- The rest point `x 1` would take a value strictly between `f r` and `f p`.
    refine absurd ⟨?_, ?_⟩ (hrest (x 1) (hxc 1))
    · rw [← hxk]
      exact hanti (Fin.lt_last_iff_ne_last.2 (by simp [Fin.ext_iff]))
    · rw [← hx0]
      exact hanti Fin.zero_lt_one

end Flow

end
