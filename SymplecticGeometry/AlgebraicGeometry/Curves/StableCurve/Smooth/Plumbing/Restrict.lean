/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Restrict
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Neck
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Centered
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Between

/-!
# The plumbing data of a tree of spheres restricted to a convex set of components

For a tree of spheres `C`, a convex nonempty set `S` of its components and marks `m` on the
restricted gluing data, the branches of the Serre graph of `C.restrict S hS hne m` are the
branches `(f, b)` of `C` over the nodes `f` with both ends in `S`; `TreeCurve.restrictBranch`
sends such a branch to the same branch of `C`. It keeps sources, targets and reversal.

This file shows that the data that the plumbing construction of `Smoothing/Basic.lean` takes pass
to the restriction, read through `TreeCurve.restrictBranch`:

* the transition matrices of the restriction between components of `S` are those of `C`, since
  `S` is convex and so the paths between its components are those of `C`
  (`TauCeti.NodalGluing.crosses_serreGraph_restrict_iff`); so are the branch matrices;
* radii that fit coordinate matrices, vectors of the special points and gluing parameters on `C`
  fit their restrictions, provided that each mark of `m` sits at a special point of `C` and gets
  the vector of that point; the same holds for the hypothesis of `TreeCurve.smoothing` that
  dependent vectors on one component belong to equal special points;
* the coordinates centred at the flag points and the homogeneous coordinates of the special
  points of the restriction are those of `C`, and at a mark the homogeneous coordinates of its
  position.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.restrictBranch`: the map from the branches of the
  restriction to those of `C`.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.transitionMatrix_restrict`,
  `SymplecticGeometry.StableCurve.TreeCurve.branchMatrix_restrict`: transition and branch
  matrices of the restriction.
* `SymplecticGeometry.StableCurve.TreeCurve.NeckDiscs.restrict`: radii for `C` fit the
  restriction.
* `SymplecticGeometry.StableCurve.TreeCurve.eq_of_det_eq_zero_restrict`: the hypothesis on the
  vectors of the special points of `TreeCurve.smoothing` passes to the restriction.
* `SymplecticGeometry.StableCurve.TreeCurve.centeredCoord_restrict`,
  `SymplecticGeometry.StableCurve.TreeCurve.specialVector_restrict_inl`,
  `SymplecticGeometry.StableCurve.TreeCurve.specialVector_restrict_inr`: centred coordinates and
  homogeneous coordinates of the special points of the restriction.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L L' : Type*} (C : TreeCurve L) (S : Set C.V)

/-! ### The branches of the restriction -/

/-- **The branches of the restriction as branches of `C`.** A branch `(f, b)` of the Serre graph
of the restricted gluing data, over a node `f` of `C` with both ends in `S`, is the branch
`(f, b)` of `C`. -/
def restrictBranch (e : (serreGraph (C.data.restrict S)).E) : (serreGraph C.data).E :=
  (e.1.val, e.2)

/-- A branch of the restriction is sent to the branch of `C` over the same node and side. -/
@[simp]
theorem restrictBranch_apply (e : (serreGraph (C.data.restrict S)).E) :
    C.restrictBranch S e = (e.1.val, e.2) :=
  (rfl)

/-- The map from the branches of the restriction to those of `C` is injective. -/
theorem injective_restrictBranch : Function.Injective (C.restrictBranch S) := by
  rintro ⟨f, b⟩ ⟨f', b'⟩ h
  rw [restrictBranch_apply, restrictBranch_apply, Prod.mk.injEq] at h
  exact Prod.ext (Subtype.ext h.1) h.2

/-- The source of a branch of the restriction is the source of its branch of `C`. -/
theorem src_restrictBranch (e : (serreGraph (C.data.restrict S)).E) :
    (serreGraph C.data).src (C.restrictBranch S e) =
      ((serreGraph (C.data.restrict S)).src e).val := by
  rw [serreGraph_src, serreGraph_src, restrictBranch_apply, ← restrictIncl_flagPoint,
    fst_restrictIncl]

/-- Reversing a branch of the restriction reverses its branch of `C`. -/
theorem rev_restrictBranch (e : (serreGraph (C.data.restrict S)).E) :
    (serreGraph C.data).rev (C.restrictBranch S e) =
      C.restrictBranch S ((serreGraph (C.data.restrict S)).rev e) := by
  rw [serreGraph_rev, serreGraph_rev, restrictBranch_apply, restrictBranch_apply]

/-- The target of a branch of the restriction is the target of its branch of `C`. -/
theorem tgt_restrictBranch (e : (serreGraph (C.data.restrict S)).E) :
    (serreGraph C.data).tgt (C.restrictBranch S e) =
      ((serreGraph (C.data.restrict S)).tgt e).val := by
  rw [← SerreGraph.src_rev, rev_restrictBranch, src_restrictBranch, SerreGraph.src_rev]

/-! ### Transition and branch matrices -/

section Matrix

variable {S} [DecidablePred (· ∈ S)] (hS : (serreGraph C.data).IsConvex S) (hne : S.Nonempty)
  (m : Marking (C.data.restrict S) L') {R : Type*} [CommRing R]

/-- **The transition matrices of the restriction.** For a family `M` of matrices on the branches
of `C`, the transition matrix of the restriction for `M` read on its branches, between two
components `u` and `v` of `S`, is the transition matrix of `C` between them. Since `S` is
convex, the path from `u` to `v` in `C` stays in `S`. -/
theorem transitionMatrix_restrict (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (u v : S) :
    (C.restrict S hS hne m).transitionMatrix (M ∘ C.restrictBranch S) u v =
      C.transitionMatrix M u v := by
  refine SerreGraph.crosses_induction (motive := fun x : S ↦
      (C.restrict S hS hne m).transitionMatrix (M ∘ C.restrictBranch S) x v =
        C.transitionMatrix M x v)
    ((C.restrict S hS hne m).isTree.nonempty_path u v) (by simp) ?_
  intro e he ih
  replace he := he.crosses_src
  have hC : (serreGraph C.data).Crosses ((serreGraph C.data).src (C.restrictBranch S e)) v
      (C.restrictBranch S e) := by
    rw [src_restrictBranch]
    exact (crosses_serreGraph_restrict_iff hS).1 he
  have hT := C.transitionMatrix_eq_mul_of_crosses M hC
  rw [src_restrictBranch, tgt_restrictBranch] at hT
  rw [(C.restrict S hS hne m).transitionMatrix_eq_mul_of_crosses _ he, ih, hT,
    Function.comp_apply]

/-- **The branch matrices of the restriction.** For coordinate matrices `Z` on the branches of
`C` and gluing parameters `τ` on its nodes, the branch matrices of the restriction for `Z` read
on its branches and `τ` on the nodes kept are those of `C`, read on its branches. -/
theorem branchMatrix_restrict (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (τ : C.Flag → R) :
    (C.restrict S hS hne m).branchMatrix (Z ∘ C.restrictBranch S) (τ ∘ Subtype.val) =
      C.branchMatrix Z τ ∘ C.restrictBranch S := by
  funext e
  simp only [branchMatrix_def, Function.comp_apply]
  rw [rev_restrictBranch, restrictBranch_apply]

end Matrix

/-! ### Special points and neck discs -/

section Neck

variable {S} [DecidablePred (· ∈ S)] (hS : (serreGraph C.data).IsConvex S) (hne : S.Nonempty)
  (m : Marking (C.data.restrict S) L')

/-- The special point of a branch of the restriction is, in `C`, the special point of its
branch. -/
theorem restrictIncl_specialPoint_restrict_inl (e : (serreGraph (C.data.restrict S)).E) :
    C.restrictIncl S ((C.restrict S hS hne m).marking.specialPoint (.inl e)) =
      C.marking.specialPoint (.inl (C.restrictBranch S e)) := by
  rw [Marking.specialPoint_inl, Marking.specialPoint_inl]
  exact C.restrictIncl_flagPoint e

variable {C hS hne m}

/-- A special point of the restriction that sits, in `C`, at a special point `q` of `C`, is the
flag point of a branch `e` exactly when `q` is the flag point of the branch of `C` of `e`. -/
private theorem eq_inl_iff_of_restrictIncl_eq {p : (C.restrict S hS hne m).Flag × Bool ⊕ L'}
    {q : C.Flag × Bool ⊕ L}
    (hpq : C.restrictIncl S ((C.restrict S hS hne m).marking.specialPoint p) =
      C.marking.specialPoint q)
    (e : (serreGraph (C.data.restrict S)).E) : q = .inl (C.restrictBranch S e) ↔ p = .inl e := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h
    rw [← C.restrictIncl_specialPoint_restrict_inl hS hne m] at hpq
    exact (C.restrict S hS hne m).marking.specialPoint_injective
      (C.injective_restrictIncl S hpq)
  · subst h
    exact C.marking.specialPoint_injective
      (hpq.symm.trans (C.restrictIncl_specialPoint_restrict_inl hS hne m e))

variable {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ}
  {y' : (C.restrict S hS hne m).Flag × Bool ⊕ L' → Fin 2 → ℂ}

/-- Under the hypotheses on `y'` of `TreeCurve.NeckDiscs.restrict`, each special point of the
restriction sits, in `C`, at a special point of `C` with the same vector. -/
theorem exists_restrictIncl_specialPoint_eq
    (hinl : ∀ e, y' (.inl e) = y (.inl (C.restrictBranch S e)))
    (hinr : ∀ l, ∃ q, C.restrictIncl S (m.point l) = C.marking.specialPoint q ∧
      y' (.inr l) = y q)
    (p : (C.restrict S hS hne m).Flag × Bool ⊕ L') :
    ∃ q, C.restrictIncl S ((C.restrict S hS hne m).marking.specialPoint p) =
      C.marking.specialPoint q ∧ y' p = y q := by
  rcases p with e | l
  · exact ⟨.inl (C.restrictBranch S e), C.restrictIncl_specialPoint_restrict_inl hS hne m e,
      hinl e⟩
  · rw [Marking.specialPoint_inr]
    exact hinr l

/-- **Radii for `C` fit the restriction.** Let radii `r` fit coordinate matrices `Z`, vectors
`y` of the special points and gluing parameters `τ` on `C`. Let `y'` be vectors of the special
points of the restriction that agree with `y` at the flag points of the nodes kept, and such that
each mark `l` of `m` sits, in `C`, at a special point `q` of `C` (a mark of `C` or a flag point of
a node that leaves `S`) with `y' (.inr l) = y q`. Then the radii of the nodes kept fit `Z` read on
the branches of the restriction, `y'` and the gluing parameters of the nodes kept.

The marks of `m` must lie at special points of `C`: a disc of `C` around a node misses the special
points of `C` other than the flag point of its branch, but nothing keeps it from containing
another point of its component, which as a mark of the restriction would then lie in a disc of
the restriction. -/
theorem NeckDiscs.restrict {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
    {τ : C.Flag → ℂ} {r : C.Flag → ℝ} (h : C.NeckDiscs Z y τ r)
    (hinl : ∀ e, y' (.inl e) = y (.inl (C.restrictBranch S e)))
    (hinr : ∀ l, ∃ q, C.restrictIncl S (m.point l) = C.marking.specialPoint q ∧
      y' (.inr l) = y q) :
    (C.restrict S hS hne m).NeckDiscs (Z ∘ C.restrictBranch S) y' (τ ∘ Subtype.val)
      (r ∘ Subtype.val) where
  det_ne_zero e := h.det_ne_zero _
  pos f := h.pos _
  norm_lt_sq f := h.norm_lt_sq _
  lt_norm e p hp hpe := by
    obtain ⟨q, hq, hyq⟩ := exists_restrictIncl_specialPoint_eq hinl hinr p
    have hc : (C.marking.specialPoint q).1 =
        (C.marking.specialPoint (.inl (C.restrictBranch S e))).1 := by
      rw [← hq, ← C.restrictIncl_specialPoint_restrict_inl hS hne m, fst_restrictIncl,
        fst_restrictIncl, hp]
    simpa only [hyq, Function.comp_apply, restrictBranch_apply] using
      h.lt_norm (C.restrictBranch S e) q hc (mt (eq_inl_iff_of_restrictIncl_eq hq e).1 hpe)
  lt_norm_of_norm_le e e' hee' hc := by
    have hc' : (C.marking.specialPoint (.inl (C.restrictBranch S e))).1 =
        (C.marking.specialPoint (.inl (C.restrictBranch S e'))).1 := by
      rw [← C.restrictIncl_specialPoint_restrict_inl hS hne m,
        ← C.restrictIncl_specialPoint_restrict_inl hS hne m, fst_restrictIncl,
        fst_restrictIncl, hc]
    have hee'' : (C.restrictBranch S e).1 ≠ (C.restrictBranch S e').1 := by
      rw [restrictBranch_apply, restrictBranch_apply]
      exact fun h' ↦ hee' (Subtype.ext h')
    simpa only [Function.comp_apply, restrictBranch_apply] using
      h.lt_norm_of_norm_le (C.restrictBranch S e) (C.restrictBranch S e') hee'' hc'

/-- **Dependent vectors of the restriction.** If two special points of one component of `C` with
dependent vectors `y` are equal, and `y'` is as in `TreeCurve.NeckDiscs.restrict`, then two
special points of one component of the restriction with dependent vectors `y'` are equal. -/
theorem eq_of_det_eq_zero_restrict
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hinl : ∀ e, y' (.inl e) = y (.inl (C.restrictBranch S e)))
    (hinr : ∀ l, ∃ q, C.restrictIncl S (m.point l) = C.marking.specialPoint q ∧
      y' (.inr l) = y q)
    (p p' : (C.restrict S hS hne m).Flag × Bool ⊕ L')
    (hc : ((C.restrict S hS hne m).marking.specialPoint p).1 =
      ((C.restrict S hS hne m).marking.specialPoint p').1)
    (hdet : (Matrix.of ![y' p, y' p']).det = 0) : p = p' := by
  obtain ⟨q, hq, hyq⟩ := exists_restrictIncl_specialPoint_eq hinl hinr p
  obtain ⟨q', hq', hyq'⟩ := exists_restrictIncl_specialPoint_eq hinl hinr p'
  rw [hyq, hyq'] at hdet
  have hqq' := hy q q' (by rw [← hq, ← hq', fst_restrictIncl, fst_restrictIncl, hc]) hdet
  subst hqq'
  exact (C.restrict S hS hne m).marking.specialPoint_injective
    (C.injective_restrictIncl S (hq.trans hq'.symm))

end Neck

/-! ### Centred coordinates -/

section Centered

variable {S} [DecidablePred (· ∈ S)] (hS : (serreGraph C.data).IsConvex S) (hne : S.Nonempty)
  (m : Marking (C.data.restrict S) L')

/-- **The centred coordinates of the restriction** are those of `C`, read on its branches. -/
theorem centeredCoord_restrict :
    (C.restrict S hS hne m).centeredCoord = C.centeredCoord ∘ C.restrictBranch S := by
  funext e
  rw [centeredCoord_def, Function.comp_apply, centeredCoord_def,
    restrictBranch_apply, ← restrictIncl_flagPoint, snd_restrictIncl]

/-- The homogeneous coordinates of the flag point of a branch of the restriction are those of
the flag point of its branch of `C`. -/
@[simp]
theorem specialVector_restrict_inl (e : (serreGraph (C.data.restrict S)).E) :
    (C.restrict S hS hne m).specialVector (.inl e) =
      C.specialVector (.inl (C.restrictBranch S e)) := by
  rw [specialVector_def, specialVector_def,
    ← C.restrictIncl_specialPoint_restrict_inl hS hne m, snd_restrictIncl]

/-- The homogeneous coordinates of a mark of the restriction are those of its position. -/
@[simp]
theorem specialVector_restrict_inr (l : L') :
    (C.restrict S hS hne m).specialVector (.inr l) = OnePoint.toHomogeneous (m.point l).2 := by
  rw [specialVector_def, Marking.specialPoint_inr, marking_restrict]

/-- The homogeneous coordinates of a mark of the restriction that sits, in `C`, at a special
point `q` of `C` are those of `q`. -/
theorem specialVector_restrict_inr_of_restrictIncl_eq {l : L'} {q : C.Flag × Bool ⊕ L}
    (h : C.restrictIncl S (m.point l) = C.marking.specialPoint q) :
    (C.restrict S hS hne m).specialVector (.inr l) = C.specialVector q := by
  rw [specialVector_restrict_inr, specialVector_def, ← h, snd_restrictIncl]

end Centered

end TreeCurve

end SymplecticGeometry.StableCurve

end
