/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.RingTheory.NovikovModule.Residue

/-!
# The Novikov completion of a graded set

Let `T` be a type with a grading `gr : T → ℤ` and an action `a : T → ℝ`. Its Novikov completion
`R[[T]]` consists of the formal sums `∑ t, c t • t` with coefficients in `R` that meet only
finitely many degrees and that have, for every `M`, only finitely many nonzero coefficients at
generators of action below `M`.

Tau Ceti's completed module `TauCeti.NovikovModule R F` allows, for every level `C`, only finitely
many nonzero coefficients at generators of potential above `C`. Taking the potential `F = -a`
turns this into the finiteness below every action level, so we define
`SymplecticGeometry.novikovCompletion R gr a` as the submodule of `TauCeti.NovikovModule R (-a)`
spanned by the homogeneous pieces `TauCeti.NovikovModule.gradeBy R (-a) gr k`.

## Main definitions and results

* `SymplecticGeometry.novikovCompletion R gr a`: the Novikov completion of `T`.
* `SymplecticGeometry.mem_novikovCompletion_iff`: an element of `NovikovModule R (-a)` lies in
  the completion exactly when its support meets finitely many degrees.
* `SymplecticGeometry.mem_map_subtype_novikovCompletion_iff`: a coefficient function
  `c : T → R` is an element of the completion exactly when it satisfies both finiteness
  conditions, finitely many degrees and finitely many nonzero coefficients below each action
  level.
* `SymplecticGeometry.novikovCompletion.sum_homogeneousComponent`: every element of the
  completion is the finite sum of its homogeneous components.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], the definition of Novikov rings in §7.
-/

public section

noncomputable section

open TauCeti

namespace SymplecticGeometry

variable (R : Type*) [Semiring R] {T : Type*}

/-- The **Novikov completion** `R[[T]]` of a type `T` with a grading `gr : T → ℤ` and an action
`a : T → ℝ`: the elements of Tau Ceti's completed module `NovikovModule R (-a)` that are finite
sums of homogeneous elements, that is, whose support meets only finitely many degrees
(`mem_novikovCompletion_iff`). The potential is `-a`: Tau Ceti's module allows finitely many
nonzero coefficients above every potential level, so with `-a` it allows finitely many nonzero
coefficients below every action level `M`, as `R[[T]]` does
(`mem_map_subtype_novikovCompletion_iff`).

Milestone: *Homology groups of a flow category diagram* (`N2992`, `HMKGQ@1`), the Novikov
completion of a graded set. -/
def novikovCompletion (gr : T → ℤ) (a : T → ℝ) : Submodule R (NovikovModule R (-a)) :=
  ⨆ k, NovikovModule.gradeBy R (-a) gr k

variable {R} {gr : T → ℤ} {a : T → ℝ}

/-- The Novikov completion is the supremum of the homogeneous pieces. -/
theorem novikovCompletion_def :
    novikovCompletion R gr a = ⨆ k, NovikovModule.gradeBy R (-a) gr k :=
  (rfl)

/-- An element of `NovikovModule R (-a)` lies in the Novikov completion exactly when its nonzero
coefficients occur at generators of only finitely many degrees. -/
theorem mem_novikovCompletion_iff {x : NovikovModule R (-a)} :
    x ∈ novikovCompletion R gr a ↔ (gr '' Function.support x.val).Finite := by
  rw [novikovCompletion_def]
  exact NovikovModule.mem_iSup_gradeBy_iff_finite

/-- A coefficient function `c : T → R` is an element of the Novikov completion exactly when its
nonzero coefficients occur in only finitely many degrees and, for every `M`, at only finitely
many generators of action below `M`. -/
theorem mem_map_subtype_novikovCompletion_iff {c : T → R} :
    c ∈ (novikovCompletion R gr a).map (NovikovModule R (-a)).subtype ↔
      (gr '' Function.support c).Finite ∧ ∀ M : ℝ, {t | c t ≠ 0 ∧ a t < M}.Finite := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨mem_novikovCompletion_iff.1 hx, fun M =>
      (NovikovModule.finite_gt x (-M)).subset fun t ht =>
        ⟨ht.1, by simpa only [Pi.neg_apply, neg_lt_neg_iff] using ht.2⟩⟩
  · rintro ⟨hgr, ha⟩
    have hc : c ∈ NovikovModule R (-a) := NovikovModule.mem_iff.2 fun C =>
      (ha (-C)).subset fun t ht => ⟨ht.1, lt_neg.1 (by simpa only [Pi.neg_apply] using ht.2)⟩
    exact ⟨⟨c, hc⟩, mem_novikovCompletion_iff.2 hgr, rfl⟩

/-- Each homogeneous piece lies in the Novikov completion. -/
@[simp]
theorem gradeBy_le_novikovCompletion (k : ℤ) :
    NovikovModule.gradeBy R (-a) gr k ≤ novikovCompletion R gr a :=
  le_iSup (fun k => NovikovModule.gradeBy R (-a) gr k) k

/-- The homogeneous components of an element of `NovikovModule R (-a)` lie in the Novikov
completion. -/
@[simp]
theorem homogeneousComponent_mem_novikovCompletion (k : ℤ) (x : NovikovModule R (-a)) :
    NovikovModule.homogeneousComponent R (-a) gr k x ∈ novikovCompletion R gr a :=
  gradeBy_le_novikovCompletion k (NovikovModule.homogeneousComponent_mem_gradeBy gr k x)

/-- A point mass at a generator lies in the Novikov completion. -/
@[simp]
theorem single_mem_novikovCompletion [DecidableEq T] (t : T) (r : R) :
    (NovikovModule.single t r : NovikovModule R (-a)) ∈ novikovCompletion R gr a :=
  gradeBy_le_novikovCompletion (gr t) (NovikovModule.single_mem_gradeBy gr t r)

namespace novikovCompletion

/-- Every element of the Novikov completion is the sum of its homogeneous components over the
finitely many degrees in which it has nonzero coefficients. -/
theorem sum_homogeneousComponent {x : NovikovModule R (-a)} (hx : x ∈ novikovCompletion R gr a) :
    ∑ k ∈ (mem_novikovCompletion_iff.1 hx).toFinset,
      NovikovModule.homogeneousComponent R (-a) gr k x = x :=
  NovikovModule.sum_homogeneousComponent fun t ht =>
    (mem_novikovCompletion_iff.1 hx).mem_toFinset.2 ⟨t, ht, rfl⟩

end novikovCompletion

end SymplecticGeometry

end
