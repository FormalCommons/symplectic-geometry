/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.PointToward
public import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import TauCeti.Geometry.Manifold.Instances.OnePoint.ContinuousSMul
import TauCeti.Topology.Constructions.Pi

/-!
# Moving the special points of a tree of spheres along its stratum

The plumbing of a tree of spheres `C : TreeCurve L` near its point of the space of stable
curves has two kinds of parameters, as in McDuff–Salamon's Appendix D: parameters that move the
special points of each component, keeping the combinatorics of the tree, and one gluing
parameter for each node. This file builds the first kind. The gluing is written in the
coordinates that it gives in `Smooth/Plumbing/Matrix.lean`, and the plumbing is defined in
`Smooth/Plumbing/CrossRatio.lean`.

The special points of `C` are indexed by `C.Flag × Bool ⊕ L`, the branches of its nodes and its
labels, through `TauCeti.NodalGluing.Marking.specialPoint C.marking`. Each component carries as
special points the positions of the indices on it, and two indices on one component at the same
position are equal (`TauCeti.NodalGluing.Marking.specialPoints_eq_image` and
`TauCeti.NodalGluing.Marking.eq_of_specialPoint_snd_eq`, in `NodalGluing/Basic.lean`).

Moving every special point within its component to new positions that stay pairwise distinct on
each component gives a tree of spheres `TreeCurve.moveSpecialPoints C x hx` with the same
components, nodes, and incidences of marks and nodes. It is stable exactly when `C` is
(`TreeCurve.isStable_moveSpecialPoints_iff`), since each component carries as many special points
as before. Its dual tree is that of `C`: sources of branches, distances, betweenness, crossings
and convex sets are unchanged (`TreeCurve.isBetween_serreGraph_moveSpecialPoints_iff` and its
neighbours).

For each component `v`, `TreeCurve.stratumChart C v` is a Möbius transformation that sends no
special point of `v` to `∞`, and `TreeCurve.stratumCoord C p` is the position of the special
point `p` in the coordinate of its component that it defines. For `s : C.Flag × Bool ⊕ L → ℂ`,
the point `TreeCurve.stratumPoint C s p` is the point at position `stratumCoord C p + s p` in that
coordinate, affine in `s` (`TreeCurve.stratumChart_smul_stratumPoint`), so continuous in `s`
(`TreeCurve.continuous_stratumPoint`). The parameters `s` for
which these points stay pairwise distinct on each component form an open neighbourhood
`TreeCurve.stratumParams C` of `0` (`TreeCurve.stratumParams_mem_nhds`), and on it the moved tree
is `TreeCurve.stratumDeform C s hs`. At `s = 0` it is `C` (`TreeCurve.stratumDeform_zero`), and
it is stable when `C` is (`TreeCurve.isStable_stratumDeform_iff`). A special point at the
projection of a mark onto `v` is the mark, if it lies on `v`, and otherwise the flag point of the
branch out of `v` toward it
(`TreeCurve.eq_inr_or_exists_crosses_of_specialPoint_eq_pointToward`). In the moved tree the
projection of a mark onto a component is the moved special point at its projection in `C`
(`TreeCurve.pointToward_moveSpecialPoints`, `TreeCurve.pointToward_stratumDeform`), so two marks
share a projection there exactly when they do in `C`
(`TreeCurve.pointToward_moveSpecialPoints_eq_iff`). Where the
flag points stay, the gluing data is that of `C`
(`TreeCurve.data_moveSpecialPoints_of_flagPoint`), a mark projects onto every component other
than its own at the same flag point
as in `C` (`TreeCurve.pointToward_moveSpecialPoints_of_flagPoint`), and the moved marks are not
flag points of `C` (`TreeCurve.notMem_flagPointSet_of_moveSpecialPoints`). Taking `s p = 0` for
some special points keeps them in place, so a chart can fix three special points on each
component and use the positions of the others as coordinates along the stratum.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.moveSpecialPoints`: the tree of spheres with the
  special points moved to given distinct positions.
* `SymplecticGeometry.StableCurve.TreeCurve.stratumParams`: the parameters along the stratum.
* `SymplecticGeometry.StableCurve.TreeCurve.stratumDeform`: the deformation of a tree of spheres
  along its stratum.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.stratumParams_mem_nhds`: the parameters along the
  stratum form a neighbourhood of `0`.
* `SymplecticGeometry.StableCurve.TreeCurve.stratumDeform_zero`: the deformation at `0` is the
  tree itself.
* `SymplecticGeometry.StableCurve.TreeCurve.isStable_stratumDeform_iff`: the deformation is
  stable exactly when the tree is.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set Filter Topology TauCeti NodalGluing OnePoint
open scoped MatrixGroups

namespace SymplecticGeometry.StableCurve

universe u

namespace TreeCurve

variable {L : Type u} (C : TreeCurve L)

/-! ### Moving the special points -/

section Move

variable {C} {x : C.Flag × Bool ⊕ L → OnePoint ℂ}

variable (C x) in
/-- **Moving the special points of a tree of spheres.** For positions `x p` of the special points
that are pairwise distinct on each component, the tree of spheres with the same components, nodes,
and incidences of marks and nodes, in which the special point `p` lies at `x p` on its
component.

Its body is exposed, so that other files see that its components and nodes are those of `C`. -/
@[expose]
def moveSpecialPoints
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      x p = x q → p = q) :
    TreeCurve L where
  V := C.V
  Flag := C.Flag
  data :=
    { fst := C.data.fst
      snd := C.data.snd
      fstPt f := x (.inl (f, false))
      sndPt f := x (.inl (f, true))
      flagPointOf_injective' p q h := by
        have key (p : C.Flag × Bool) : flagPointOf C.data.fst C.data.snd
            (fun f ↦ x (.inl (f, false))) (fun f ↦ x (.inl (f, true))) p =
            (⟨(C.marking.specialPoint (.inl p)).1, x (.inl p)⟩ : Σ _ : C.V, OnePoint ℂ) := by
          obtain ⟨f, _ | _⟩ := p <;> simp [fstPoint_def, sndPoint_def]
        rw [key, key] at h
        exact Sum.inl_injective (hx _ _ (Sigma.ext_iff.1 h).1 (eq_of_heq (Sigma.ext_iff.1 h).2)) }
  marking :=
    { point l := ⟨(C.marking.point l).1, x (.inr l)⟩
      point_injective l l' h := by
        refine Sum.inr_injective (hx _ _ ?_ (eq_of_heq (Sigma.ext_iff.1 h).2))
        simpa only [Marking.specialPoint_inr] using congrArg Sigma.fst h
      point_notMem_flagPointSet l h := by
        rw [flagPointSet_eq_range] at h
        obtain ⟨⟨f, b⟩, hp⟩ := h
        refine Sum.inl_ne_inr (hx (.inl (f, b)) (.inr l) ?_ ?_) <;> cases b <;>
          simp only [flagPoint_false, flagPoint_true, fstPoint_def, sndPoint_def,
            Sigma.mk.injEq] at hp <;>
          simp [fstPoint_def, sndPoint_def, hp.1, eq_of_heq hp.2] }
  isTree := by
    convert C.isTree using 1
    exact FlagPairData.serreGraph_congr (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- The components of the moved tree are those of `C`. `TreeCurve.moveSpecialPoints` is not
reducible, so without this hint `(C.moveSpecialPoints x hx).V` and `C.V` do not unify at reducible
transparency: instance search would not see decidability of membership in a set of components of
`C` as decidability in the moved tree, which `TreeCurve.restrict` of the moved tree needs, and
`simp` would not rewrite with a lemma about points of such a restriction at a point over a set of
components of `C`. -/
unif_hint moveSpecialPoints_V (C : TreeCurve L) (x : C.Flag × Bool ⊕ L → OnePoint ℂ)
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 → x p = x q → p = q)
    where
  ⊢ (C.moveSpecialPoints x hx).V =?= C.V

variable (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
  x p = x q → p = q)

/-- The flag points of the tree with moved special points. -/
@[simp]
theorem flagPoint_data_moveSpecialPoints (e : C.Flag × Bool) :
    flagPoint (C.moveSpecialPoints x hx).data e = ⟨(flagPoint C.data e).1, x (.inl e)⟩ := by
  obtain ⟨f, _ | _⟩ := e <;> simp [fstPoint_def, sndPoint_def, moveSpecialPoints]

/-- The marks of the tree with moved special points. -/
@[simp]
theorem marking_point_moveSpecialPoints (l : L) :
    (C.moveSpecialPoints x hx).marking.point l = ⟨(C.marking.point l).1, x (.inr l)⟩ :=
  (rfl)

/-- **The special points of the tree with moved special points**: each lies on the same
component as before, at its new position. -/
@[simp]
theorem specialPoint_moveSpecialPoints (p : C.Flag × Bool ⊕ L) :
    (C.moveSpecialPoints x hx).marking.specialPoint p = ⟨(C.marking.specialPoint p).1, x p⟩ := by
  cases p with
  | inl e => exact (Marking.specialPoint_inl _ e).trans <|
      (flagPoint_data_moveSpecialPoints hx e).trans (by rw [Marking.specialPoint_inl])
  | inr l => exact (Marking.specialPoint_inr _ l).trans <|
      (marking_point_moveSpecialPoints hx l).trans (by rw [Marking.specialPoint_inr])

/-- The special point of a flag of the tree with moved special points, with the flag written
as one of the original tree, as later files write it. -/
@[simp]
theorem specialPoint_inl_moveSpecialPoints (e : C.Flag × Bool) :
    (C.moveSpecialPoints x hx).marking.specialPoint (.inl e) =
      ⟨(flagPoint C.data e).1, x (.inl e)⟩ :=
  (specialPoint_moveSpecialPoints hx (.inl e)).trans (by rw [Marking.specialPoint_inl])

/-- **Keeping the flag points keeps the gluing data.** If every flag point stays where it is in
`C`, the tree with moved special points has the gluing data of `C`: only its marks have moved. -/
theorem data_moveSpecialPoints_of_flagPoint (hf : ∀ e, x (.inl e) = (flagPoint C.data e).2) :
    (C.moveSpecialPoints x hx).data = C.data :=
  FlagPairData.ext fun e ↦
    (flagPoint_data_moveSpecialPoints hx e).trans (congrArg (Sigma.mk _) (hf e))

/-- Leaving every special point in place gives the tree back. -/
theorem moveSpecialPoints_self :
    C.moveSpecialPoints (fun p ↦ (C.marking.specialPoint p).2)
      (fun _ _ ↦ C.marking.eq_of_specialPoint_snd_eq) = C := by
  have hd := data_moveSpecialPoints_of_flagPoint (fun _ _ ↦ C.marking.eq_of_specialPoint_snd_eq)
    fun e ↦ congrArg (fun z : Σ _ : C.V, OnePoint ℂ ↦ z.2) (C.marking.specialPoint_inl e)
  have hm {d d' : FlagPairData C.V C.Flag fun _ ↦ OnePoint ℂ} (hd : d = d') (m : Marking d L)
      (m' : Marking d' L) (h : ∀ l, m.point l = m'.point l) : m ≍ m' := by
    subst hd
    exact heq_of_eq (Marking.ext h)
  cases C
  dsimp only [moveSpecialPoints] at hd hm ⊢
  congr 1
  · exact hm hd _ _ fun l ↦ by simp
  · exact proof_irrel_heq _ _

/-- The special points of a component of the tree with moved special points are the new
positions of the special points on it. -/
theorem specialPoints_moveSpecialPoints (v : C.V) :
    (C.moveSpecialPoints x hx).marking.specialPoints v =
      x '' {p | (C.marking.specialPoint p).1 = v} := by
  ext z
  rw [(C.moveSpecialPoints x hx).marking.mem_specialPoints_iff_exists_specialPoint (v := v)]
  exact exists_congr fun p ↦ by rw [specialPoint_moveSpecialPoints hx p]; exact Iff.rfl

/-- **The Serre graph after moving the special points**: the identity of components and branches
is an isomorphism of Serre graphs, since each flag point stays on its component. -/
private def serreGraphMoveSpecialPointsIso :
    (serreGraph C.data).Iso (serreGraph (C.moveSpecialPoints x hx).data) where
  equivV := Equiv.refl _
  equivE := Equiv.refl _
  -- The source of a branch is the component of its flag point, read through `serreGraph_src`.
  map_src e := (congrArg Sigma.fst (flagPoint_data_moveSpecialPoints hx e) :)
  map_rev _ := rfl

/-- The source of a branch is the same after moving the special points. -/
@[simp]
theorem src_serreGraph_moveSpecialPoints (e : C.Flag × Bool) :
    (serreGraph (C.moveSpecialPoints x hx).data).src e = (serreGraph C.data).src e :=
  (serreGraphMoveSpecialPointsIso hx).map_src e

/-- Distances in the dual tree are the same after moving the special points. -/
@[simp]
theorem dist_serreGraph_moveSpecialPoints (u w : C.V) :
    (serreGraph (C.moveSpecialPoints x hx).data).dist u w = (serreGraph C.data).dist u w :=
  (serreGraphMoveSpecialPointsIso hx).dist_equivV u w

/-- Betweenness in the dual tree is the same after moving the special points. -/
@[simp]
theorem isBetween_serreGraph_moveSpecialPoints_iff {u v w : C.V} :
    (serreGraph (C.moveSpecialPoints x hx).data).IsBetween u v w ↔
      (serreGraph C.data).IsBetween u v w :=
  (serreGraphMoveSpecialPointsIso hx).isBetween_equivV_iff

/-- A branch is crossed on the way between two components after moving the special points
exactly when it was before. -/
@[simp]
theorem crosses_serreGraph_moveSpecialPoints_iff {u w : C.V} {e : C.Flag × Bool} :
    (serreGraph (C.moveSpecialPoints x hx).data).Crosses u w e ↔
      (serreGraph C.data).Crosses u w e :=
  (serreGraphMoveSpecialPointsIso hx).crosses_equivV_iff

/-- **Moving the special points keeps the Serre graph**: it depends only on the ends of the
nodes, which do not move. -/
theorem serreGraph_moveSpecialPoints :
    serreGraph (C.moveSpecialPoints x hx).data = serreGraph C.data :=
  FlagPairData.serreGraph_congr (fun _ ↦ rfl) fun _ ↦ rfl

/-- A set of components is convex in the dual tree after moving the special points exactly when
it was before. -/
@[simp]
theorem isConvex_serreGraph_moveSpecialPoints_iff {S : Set C.V} :
    (serreGraph (C.moveSpecialPoints x hx).data).IsConvex S ↔ (serreGraph C.data).IsConvex S :=
  (serreGraphMoveSpecialPointsIso hx).isConvex_preimage_equivV_iff.symm

/-- **The special point at the projection of a mark.** If the special point `q` sits at the
projection of the mark of `i` onto `v`, then either the mark lies on `v` and `q` is the mark, or
`q` is the flag point of a branch `e` out of `v` on the path in the tree from `v` to the component
of the mark. -/
theorem eq_inr_or_exists_crosses_of_specialPoint_eq_pointToward {v : C.V} {i : L}
    {q : C.Flag × Bool ⊕ L} (hq : C.marking.specialPoint q = ⟨v, C.pointToward v i⟩) :
    ((C.marking.point i).1 = v ∧ q = .inr i) ∨
      ∃ e, (serreGraph C.data).src e = v ∧
        (serreGraph C.data).Crosses v (C.marking.point i).1 e ∧ q = .inl e := by
  by_cases hi : (C.marking.point i).1 = v
  · exact .inl ⟨hi, C.marking.eq_of_specialPoint_snd_eq
      (by rw [hq, Marking.specialPoint_inr, hi])
      (by rw [hq, Marking.specialPoint_inr, pointToward_of_fst_eq hi])⟩
  obtain ⟨e, hs, he⟩ := exists_crosses_of_ne (Ne.symm hi)
  exact .inr ⟨e, hs, he, C.marking.eq_of_specialPoint_snd_eq
    ((congrArg Sigma.fst hq).trans (hs.symm.trans (C.marking.fst_specialPoint_inl e).symm))
    (((congrArg Sigma.snd hq).trans (pointToward_eq_flagPoint hs he)).trans
      (congrArg Sigma.snd (C.marking.specialPoint_inl e).symm))⟩

/-- **The projections of the marks after moving the special points.** If the projection of the
mark of `i` onto `v` is the special point `q` of `v`, then after moving the special points it is
the new position `x q`. -/
theorem pointToward_moveSpecialPoints {v : C.V} {i : L} {q : C.Flag × Bool ⊕ L}
    (hq : C.marking.specialPoint q = ⟨v, C.pointToward v i⟩) :
    (C.moveSpecialPoints x hx).pointToward v i = x q := by
  rcases eq_inr_or_exists_crosses_of_specialPoint_eq_pointToward hq with
    ⟨hi, rfl⟩ | ⟨e, hs, he, rfl⟩
  · exact pointToward_of_fst_eq (C := C.moveSpecialPoints x hx) hi
  have hs' : (serreGraph (C.moveSpecialPoints x hx).data).src e = v :=
    ((serreGraphMoveSpecialPointsIso hx).map_src e).trans hs
  have he' : (serreGraph (C.moveSpecialPoints x hx).data).Crosses v
      ((C.moveSpecialPoints x hx).marking.point i).1 e :=
    (serreGraphMoveSpecialPointsIso hx).crosses_equivV_iff.2 he
  rw [pointToward_eq_flagPoint hs' he']
  exact congrArg Sigma.snd (flagPoint_data_moveSpecialPoints hx e)

/-- **Moving the special points keeps which marks share a projection.** The marks of `i` and
`j` project onto `v` to the same point of the tree with moved special points exactly when they do
in `C`. -/
theorem pointToward_moveSpecialPoints_eq_iff {v : C.V} {i j : L} :
    (C.moveSpecialPoints x hx).pointToward v i = (C.moveSpecialPoints x hx).pointToward v j ↔
      C.pointToward v i = C.pointToward v j := by
  obtain ⟨p, hpv, hp⟩ := C.marking.mem_specialPoints_iff_exists_specialPoint.1
    (C.pointToward_mem_specialPoints v i)
  obtain ⟨q, hqv, hq⟩ := C.marking.mem_specialPoints_iff_exists_specialPoint.1
    (C.pointToward_mem_specialPoints v j)
  rw [pointToward_moveSpecialPoints hx (q := p) (Sigma.ext hpv (heq_of_eq hp)),
    pointToward_moveSpecialPoints hx (q := q) (Sigma.ext hqv (heq_of_eq hq)), ← hp, ← hq]
  exact ⟨fun h ↦ by rw [hx p q (hpv.trans hqv.symm) h],
    fun h ↦ by rw [C.marking.eq_of_specialPoint_snd_eq (hpv.trans hqv.symm) h]⟩

/-- **Projections of the marks when the flag points stay.** If every flag point keeps its
position, the projection onto `v` of the mark of `l` in the tree with moved special points is its
new position `x (inr l)` when the mark lies on `v`, and otherwise the flag point on `v` toward the
component of the mark in `C`. -/
theorem pointToward_moveSpecialPoints_of_flagPoint (hf : ∀ e, x (.inl e) = (flagPoint C.data e).2)
    (v : C.V) (l : L) :
    (C.moveSpecialPoints x hx).pointToward v l =
      if (C.marking.point l).1 = v then x (.inr l)
      else C.flagPointToward v (C.marking.point l).1 := by
  by_cases h : (C.marking.point l).1 = v
  · simp only [h, ↓reduceIte]
    refine pointToward_moveSpecialPoints hx ?_
    rw [Marking.specialPoint_inr, pointToward_of_fst_eq h]
    subst h
    rfl
  · simp only [h, ↓reduceIte]
    have h' : v ≠ (C.marking.point l).1 := Ne.symm h
    refine (pointToward_moveSpecialPoints hx (q := .inl (C.dartToward h')) ?_).trans
      ((hf _).trans (flagPoint_dartToward h'))
    exact (C.marking.specialPoint_inl _).trans
      ((flagPoint_dartToward_eq_mk h').trans (by rw [pointToward_of_fst_ne h]))

include hx in
/-- **Moved marks stay off the flag points.** If every flag point keeps its position, the new
position of the mark of `l`, on the component of that mark, is not a flag point of `C`. -/
theorem notMem_flagPointSet_of_moveSpecialPoints (hf : ∀ e, x (.inl e) = (flagPoint C.data e).2)
    (l : L) :
    (⟨(C.marking.point l).1, x (.inr l)⟩ : Σ _ : C.V, OnePoint ℂ) ∉ flagPointSet C.data := by
  rw [flagPointSet_eq_range]
  rintro ⟨e, he⟩
  refine Sum.inl_ne_inr (hx (.inl e) (.inr l) ?_ ?_)
  · rw [Marking.specialPoint_inl, Marking.specialPoint_inr, he]
  · rw [hf, he]

/-- **Moving the special points keeps stability**: every component carries as many special
points as before. -/
theorem isStable_moveSpecialPoints_iff [Fintype L] :
    (C.moveSpecialPoints x hx).IsStable ↔ C.IsStable := by
  rw [isStable_iff_forall_two_lt_encard, isStable_iff_forall_two_lt_encard]
  refine forall_congr' fun (v : C.V) ↦ ?_
  rw [specialPoints_moveSpecialPoints, Marking.specialPoints_eq_image, InjOn.encard_image,
    InjOn.encard_image]
  · exact fun p hp q hq h ↦ C.marking.eq_of_specialPoint_snd_eq (hp.trans hq.symm) h
  · exact fun p hp q hq h ↦ hx p q (hp.trans hq.symm) h

end Move

/-! ### The deformation along the stratum -/

section Stratum

variable [Finite L]

/-- A Möbius transformation of the sphere of the component `v` that sends none of its special
points to `∞`: the coordinate on `v` in which the special points are moved. -/
def stratumChart (v : C.V) : PSL(2, ℂ) :=
  (exists_psl_smul_ne_infty (C.marking.finite_specialPoints v).toFinset).choose

/-- The coordinate of a component sends none of its special points to `∞`. -/
theorem stratumChart_smul_ne_infty (p : C.Flag × Bool ⊕ L) :
    C.stratumChart (C.marking.specialPoint p).1 • (C.marking.specialPoint p).2 ≠ ∞ :=
  (exists_psl_smul_ne_infty _).choose_spec _ <|
    (Finite.mem_toFinset _).2 (C.marking.specialPoint_snd_mem_specialPoints p)

/-- The position of the special point `p` in the coordinate `stratumChart` of its component. -/
def stratumCoord (p : C.Flag × Bool ⊕ L) : ℂ :=
  (ne_infty_iff_exists.1 (C.stratumChart_smul_ne_infty p)).choose

/-- The position of a special point is its image under the coordinate of its component. -/
theorem coe_stratumCoord (p : C.Flag × Bool ⊕ L) :
    (C.stratumCoord p : OnePoint ℂ) =
      C.stratumChart (C.marking.specialPoint p).1 • (C.marking.specialPoint p).2 :=
  (ne_infty_iff_exists.1 (C.stratumChart_smul_ne_infty p)).choose_spec

/-- **The moved special points.** For `s : C.Flag × Bool ⊕ L → ℂ`, the point of the component of
the special point `p` at position `stratumCoord C p + s p` in the coordinate `stratumChart` of
that component. -/
def stratumPoint (s : C.Flag × Bool ⊕ L → ℂ) (p : C.Flag × Bool ⊕ L) : OnePoint ℂ :=
  (C.stratumChart (C.marking.specialPoint p).1)⁻¹ • ((C.stratumCoord p + s p : ℂ) : OnePoint ℂ)

/-- The definition of the moved special points. -/
theorem stratumPoint_def (s : C.Flag × Bool ⊕ L → ℂ) (p : C.Flag × Bool ⊕ L) :
    C.stratumPoint s p = (C.stratumChart (C.marking.specialPoint p).1)⁻¹ •
      ((C.stratumCoord p + s p : ℂ) : OnePoint ℂ) :=
  (rfl)

/-- **The positions of the moved special points are affine in the parameters**: in the
coordinate of its component, the moved special point `p` is at `stratumCoord C p + s p`. -/
theorem stratumChart_smul_stratumPoint (s : C.Flag × Bool ⊕ L → ℂ) (p : C.Flag × Bool ⊕ L) :
    C.stratumChart (C.marking.specialPoint p).1 • C.stratumPoint s p =
      ((C.stratumCoord p + s p : ℂ) : OnePoint ℂ) := by
  rw [stratumPoint_def, smul_inv_smul]

/-- A special point whose parameter vanishes stays in place. -/
theorem stratumPoint_of_eq_zero {s : C.Flag × Bool ⊕ L → ℂ} {p : C.Flag × Bool ⊕ L}
    (hp : s p = 0) : C.stratumPoint s p = (C.marking.specialPoint p).2 := by
  rw [stratumPoint_def, hp, add_zero, coe_stratumCoord, inv_smul_smul]

/-- At the parameter `0` no special point moves. -/
@[simp]
theorem stratumPoint_zero (p : C.Flag × Bool ⊕ L) :
    C.stratumPoint 0 p = (C.marking.specialPoint p).2 :=
  C.stratumPoint_of_eq_zero (Pi.zero_apply p)

/-- Each moved special point depends continuously on the parameters. -/
theorem continuous_stratumPoint (p : C.Flag × Bool ⊕ L) :
    Continuous fun s : C.Flag × Bool ⊕ L → ℂ ↦ C.stratumPoint s p := by
  simp only [stratumPoint_def]
  exact (continuous_const_smul _).comp
    (OnePoint.continuous_coe.comp (continuous_const.add (continuous_apply _)))

/-- As the parameters tend to `0`, each moved special point tends to its position in `C`. -/
theorem tendsto_stratumPoint_zero (p : C.Flag × Bool ⊕ L) :
    Tendsto (C.stratumPoint · p) (𝓝 0) (𝓝 (C.marking.specialPoint p).2) := by
  simpa only [stratumPoint_zero] using (C.continuous_stratumPoint p).tendsto 0

/-- **The parameters along the stratum**: those `s` for which the moved special points
`stratumCoord C p + s p` of each component are pairwise distinct. -/
def stratumParams : Set (C.Flag × Bool ⊕ L → ℂ) :=
  {s | ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    C.stratumCoord p + s p = C.stratumCoord q + s q → p = q}

/-- A parameter lies along the stratum when the moved positions on each component are
pairwise distinct. -/
theorem mem_stratumParams_iff {s : C.Flag × Bool ⊕ L → ℂ} :
    s ∈ C.stratumParams ↔ ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      C.stratumCoord p + s p = C.stratumCoord q + s q → p = q :=
  Iff.rfl

/-- On the parameters along the stratum, the moved special points of each component are
pairwise distinct. -/
theorem eq_of_stratumPoint_eq {s : C.Flag × Bool ⊕ L → ℂ} (hs : s ∈ C.stratumParams)
    {p q : C.Flag × Bool ⊕ L} (h₁ : (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1)
    (h₂ : C.stratumPoint s p = C.stratumPoint s q) : p = q := by
  refine hs p q h₁ (OnePoint.coe_injective ?_)
  rw [← stratumChart_smul_stratumPoint, ← stratumChart_smul_stratumPoint, h₁, h₂]

/-- The parameter `0` lies along the stratum. -/
theorem zero_mem_stratumParams : 0 ∈ C.stratumParams := fun p q h₁ h₂ ↦ by
  refine C.marking.eq_of_specialPoint_snd_eq h₁ ?_
  rw [Pi.zero_apply, Pi.zero_apply, add_zero, add_zero] at h₂
  have h := congrArg
    (fun z : ℂ ↦ (C.stratumChart (C.marking.specialPoint p).1)⁻¹ • (z : OnePoint ℂ)) h₂
  simpa only [coe_stratumCoord, h₁, inv_smul_smul] using h

/-- Two special points of one component at the same position `stratumCoord` are equal. -/
theorem eq_of_stratumCoord_eq {p q : C.Flag × Bool ⊕ L}
    (h₁ : (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1)
    (h₂ : C.stratumCoord p = C.stratumCoord q) : p = q :=
  C.zero_mem_stratumParams p q h₁ (by simpa using h₂)

/-- The parameters along the stratum are those for which, on each component `v`, the moved
positions of the special points on `v` form an injective family. -/
theorem stratumParams_eq_iInter_preimage :
    C.stratumParams = ⋂ v : C.V,
      (fun s (p : {p // (C.marking.specialPoint p).1 = v}) ↦ C.stratumCoord p + s p) ⁻¹'
        {t | Function.Injective t} := by
  ext s
  simp only [mem_stratumParams_iff, mem_iInter, mem_preimage, mem_ofPred_eq, Function.Injective,
    Subtype.forall, Subtype.mk.injEq]
  exact ⟨fun h _ p hp q hq ↦ h p q (hp.trans hq.symm), fun h p q hpq ↦ h _ p rfl q hpq.symm⟩

/-- The parameters along the stratum form an open set. -/
theorem isOpen_stratumParams : IsOpen C.stratumParams := by
  rw [stratumParams_eq_iInter_preimage]
  exact isOpen_iInter_of_finite fun _ ↦ isOpen_setOf_injective.preimage (by fun_prop)

/-- **The parameters along the stratum form a neighbourhood of `0`**: for small parameters the
moved special points of each component stay pairwise distinct. -/
theorem stratumParams_mem_nhds : C.stratumParams ∈ 𝓝 0 :=
  C.isOpen_stratumParams.mem_nhds C.zero_mem_stratumParams

/-- **The deformation of a tree of spheres along its stratum.** For a parameter `s` along the
stratum, the tree of spheres with the same components, nodes, and incidences of marks and nodes
as `C`, in which each special point `p` is moved to `stratumPoint C s p`, at position
`stratumCoord C p + s p` in the coordinate `stratumChart` of its component.

Its body is exposed, so that other files see that its components and nodes are those of `C`. -/
@[expose]
def stratumDeform (s : C.Flag × Bool ⊕ L → ℂ) (hs : s ∈ C.stratumParams) : TreeCurve L :=
  C.moveSpecialPoints (C.stratumPoint s) fun _ _ h₁ h₂ ↦ C.eq_of_stratumPoint_eq hs h₁ h₂

variable {C}

/-- The definition of the deformation along the stratum. -/
theorem stratumDeform_def (s : C.Flag × Bool ⊕ L → ℂ) (hs : s ∈ C.stratumParams) :
    C.stratumDeform s hs = C.moveSpecialPoints (C.stratumPoint s)
      (fun _ _ h₁ h₂ ↦ C.eq_of_stratumPoint_eq hs h₁ h₂) :=
  (rfl)

/- The next lemmas are those of `moveSpecialPoints`, applied through `stratumDeform_def` by
unification: rewriting with `stratumDeform_def` fails, since their statements use an index or a
component of `C` as one of the deformed tree. -/

/-- **The special points of the deformation along the stratum**: the special point `p` lies on
the same component as before, at `stratumPoint C s p`. -/
@[simp]
theorem specialPoint_stratumDeform (s : C.Flag × Bool ⊕ L → ℂ) (hs : s ∈ C.stratumParams)
    (p : C.Flag × Bool ⊕ L) :
    (C.stratumDeform s hs).marking.specialPoint p =
      ⟨(C.marking.specialPoint p).1, C.stratumPoint s p⟩ :=
  specialPoint_moveSpecialPoints _ p

/-- The special point of a flag of the deformation along the stratum, with the flag written as
one of the original tree, as later files write it. -/
@[simp]
theorem specialPoint_inl_stratumDeform (s : C.Flag × Bool ⊕ L → ℂ) (hs : s ∈ C.stratumParams)
    (e : C.Flag × Bool) :
    (C.stratumDeform s hs).marking.specialPoint (.inl e) =
      ⟨(flagPoint C.data e).1, C.stratumPoint s (.inl e)⟩ :=
  (specialPoint_stratumDeform s hs (.inl e)).trans (by rw [Marking.specialPoint_inl])

/-- The flag points of the deformation along the stratum. -/
@[simp]
theorem flagPoint_data_stratumDeform (s : C.Flag × Bool ⊕ L → ℂ) (hs : s ∈ C.stratumParams)
    (e : C.Flag × Bool) :
    flagPoint (C.stratumDeform s hs).data e =
      ⟨(flagPoint C.data e).1, C.stratumPoint s (.inl e)⟩ :=
  flagPoint_data_moveSpecialPoints _ e

/-- The marks of the deformation along the stratum. -/
@[simp]
theorem marking_point_stratumDeform (s : C.Flag × Bool ⊕ L → ℂ) (hs : s ∈ C.stratumParams)
    (l : L) :
    (C.stratumDeform s hs).marking.point l =
      ⟨(C.marking.point l).1, C.stratumPoint s (.inr l)⟩ :=
  marking_point_moveSpecialPoints _ l

/-- The special points of a component of the deformation along the stratum are the moved
positions of the special points on it. -/
theorem specialPoints_stratumDeform (s : C.Flag × Bool ⊕ L → ℂ) (hs : s ∈ C.stratumParams)
    (v : C.V) :
    (C.stratumDeform s hs).marking.specialPoints v =
      C.stratumPoint s '' {p | (C.marking.specialPoint p).1 = v} :=
  specialPoints_moveSpecialPoints _ v

/-- **The projections of the marks in the deformation along the stratum.** If the projection of
the mark of `i` onto `v` is the special point `q` of `v`, then in the deformation along the
stratum it is the moved special point `stratumPoint C s q`. -/
theorem pointToward_stratumDeform (s : C.Flag × Bool ⊕ L → ℂ) (hs : s ∈ C.stratumParams)
    {v : C.V} {i : L} {q : C.Flag × Bool ⊕ L}
    (hq : C.marking.specialPoint q = ⟨v, C.pointToward v i⟩) :
    (C.stratumDeform s hs).pointToward v i = C.stratumPoint s q :=
  pointToward_moveSpecialPoints _ hq

variable (C) in
/-- **The deformation along the stratum at `0` is the tree itself.** -/
theorem stratumDeform_zero : C.stratumDeform 0 C.zero_mem_stratumParams = C := by
  rw [stratumDeform_def]
  convert moveSpecialPoints_self (C := C) using 2
  exact funext C.stratumPoint_zero

/-- **The deformation along the stratum keeps stability**: it is stable exactly when the tree
is. -/
theorem isStable_stratumDeform_iff [Fintype L] (s : C.Flag × Bool ⊕ L → ℂ)
    (hs : s ∈ C.stratumParams) : (C.stratumDeform s hs).IsStable ↔ C.IsStable := by
  rw [stratumDeform_def, isStable_moveSpecialPoints_iff]

end Stratum

end TreeCurve

end SymplecticGeometry.StableCurve

end
