/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree
public import TauCeti.Topology.Compactification.OnePoint.Division
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Algebra.MvPolynomial
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Combinatorics.Quiver.Path.Weight
import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.Combinatorics.Quiver.Path.Weight
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.Coincidence
import SymplecticGeometry.Topology.Compactification.OnePoint.CrossRatio
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo
import TauCeti.LinearAlgebra.Projectivization.OnePoint
import TauCeti.Topology.Constructions.Pi

/-!
# Plumbing a tree of spheres with independent gluing parameters

The plumbing of a tree of spheres `C : TreeCurve L` near its point of the space of stable
curves has two kinds of parameters, as in McDuff–Salamon's Appendix D: parameters that move the
special points of each component, keeping the combinatorics of the tree, and one gluing
parameter for each node. This file builds the first kind, writes the gluing in the coordinates
that it gives by matrices polynomial in all the parameters, and defines the plumbing.

The special points of `C` are indexed by `C.Flag × Bool ⊕ L`, the branches of its nodes and its
labels, through `TauCeti.NodalGluing.Marking.specialPoint C.marking`. Each component carries as
special points the positions of the indices on it, and two indices on one component at the same
position are equal (`TauCeti.NodalGluing.Marking.specialPoints_eq_image` and
`TauCeti.NodalGluing.Marking.eq_of_specialPoint_snd_eq`, in `NodalGluing/Basic.lean`).

Moving every special point within its component to new positions that stay pairwise distinct on
each component gives a tree of spheres `TreeCurve.moveSpecialPoints C x hx` with the same
components, nodes, and incidences of marks and nodes. It is stable exactly when `C` is
(`TreeCurve.isStable_moveSpecialPoints_iff`), since each component carries as many special points
as before.

For each component `v`, `TreeCurve.stratumChart C v` is a Möbius transformation that sends no
special point of `v` to `∞`, and `TreeCurve.stratumCoord C p` is the position of the special
point `p` in the coordinate of its component that it defines. For `s : C.Flag × Bool ⊕ L → ℂ`,
the point `TreeCurve.stratumPoint C s p` is the point at position `stratumCoord C p + s p` in that
coordinate, affine in `s` (`TreeCurve.stratumChart_smul_stratumPoint`). The parameters `s` for
which these points stay pairwise distinct on each component form an open neighbourhood
`TreeCurve.stratumParams C` of `0` (`TreeCurve.stratumParams_mem_nhds`), and on it the moved tree
is `TreeCurve.stratumDeform C s hs`. At `s = 0` it is `C` (`TreeCurve.stratumDeform_zero`), and
it is stable when `C` is (`TreeCurve.isStable_stratumDeform_iff`). In the moved tree the
projection of a mark onto a component is the moved special point at its projection in `C`
(`TreeCurve.pointToward_moveSpecialPoints`, `TreeCurve.pointToward_stratumDeform`). Taking
`s p = 0` for some special points keeps them in place, so a chart can fix three special points
on each component and use the positions of the others as coordinates along the stratum.

The gluing is written in these coordinates by 2×2 matrices, over any commutative ring, for
positions `x p` of the special points and gluing parameters `t f`, one for each node. The
plumbing matrix `TreeCurve.plumbingMatrix C x t e` of a branch `e` over the node `f` is
`!![a, t f - a * b; 1, -b]`, with `a` the position of the flag point of `e` and `b` that of its
reverse: the matrix of `z ↦ a + t f / (z - b)`, of determinant `-t f`
(`TreeCurve.det_plumbingMatrix`), whose product with the matrix of the reverse branch is
`t f • 1` (`TreeCurve.plumbingMatrix_mul_plumbingMatrix_rev`). The transition matrix
`TreeCurve.transitionMatrix C x t v w` is the weight of the path in the tree from `v` to `w` for
these matrices, and the
vector `TreeCurve.markVector C x t v i` of the mark of `i` on `v` is the transition matrix from
the component of the mark applied to `![x i, 1]`. All three commute with ring homomorphisms
(`TreeCurve.map_transitionMatrix` and its siblings). So for the positions
`stratumCoord C p + s p` they are polynomial in `(s, t)`: the evaluations at `(s, t)` of the same
matrices over `MvPolynomial ((C.Flag × Bool ⊕ L) ⊕ C.Flag) ℂ` with the parameters as variables
(`TreeCurve.transitionMatrix_eq_map_eval`), at every `t`, `t f = 0` included. The vector of a mark
on `v` involves only the gluing parameters of the nodes on the path in the tree from `v` to the
mark (`TreeCurve.markVector_congr_of_crosses`).

Over a field, where every `t f` is nonzero, the transition matrices are invertible
(`TreeCurve.det_transitionMatrix_ne_zero`). They compose along the tree only up to a nonzero
scalar (`TreeCurve.exists_transitionMatrix_mul_transitionMatrix`), since a branch and its reverse
give `t f • 1`: rescaling the matrices of the branches `(f, true)` by `(t f)⁻¹` makes them
invertible matrices inverse on reversed branches, to which Tau Ceti's
`TauCeti.SerreGraph.SpanningTree.weight_path_mul_weight_path` applies. The vectors of one mark on
two components differ by the transition matrix between them, up to a nonzero scalar
(`TreeCurve.exists_markVector_eq_smul_mulVec`).

At gluing parameters `0` the plumbing matrix of a branch has rank one: it sends `![y, 1]` to
`(y - b) • ![a, 1]` (`TreeCurve.plumbingMatrix_zero_mulVec`). When the positions are distinct on
each component, induction along the path in the tree from `v` to the component of a mark shows
that the vector of the mark on `v` is
then a nonzero multiple of `![x q, 1]`, for the special point `q` of `v` at the projection
`C.pointToward v i` of the mark (`TreeCurve.exists_markVector_zero_eq_smul`): each step goes
through the first branch `e` of the path (`TreeCurve.transitionMatrix_eq_mul_of_crosses`), and
`y - b` is nonzero since the projection onto the target of `e` is not the flag point of the
reverse of `e`. So at `(s, t) = (0, 0)` the vector spans the line of
`stratumChart C v • C.pointToward v i` (`TreeCurve.mk_markVector_stratumCoord_zero`), and, its
entries being polynomial, it stays nonzero near `(0, 0)`
(`TreeCurve.eventually_markVector_ne_zero`). There the vectors of two marks with distinct
projections onto `v` are independent (`TreeCurve.det_markVector_stratumCoord_zero_ne_zero`).

A plumbing matrix already has rank one when only the gluing parameter of its own node vanishes
(`TreeCurve.plumbingMatrix_mulVec_of_eq_zero`), and a transition matrix splits at every component
on its path (`TreeCurve.transitionMatrix_eq_mul_of_isBetween`). So if `t f = 0` and a branch over
`f` lies on the paths from `v` to the components of two marks, their vectors on `v` are multiples
of one vector (`TreeCurve.exists_markVector_eq_smul_of_crosses`), and their determinant vanishes
(`TreeCurve.det_markVector_eq_zero_of_crosses`).

For a quadruple `q` of labels, `TreeCurve.plumbComponent C q` is a component onto which the
projections of the marks of `q 0`, `q 1`, `q 2` are distinct. With `v k` the vectors of the marks
of `q k` on it, over the polynomial ring of the parameters, and `[u, w]` the determinant of the
matrix with rows `u` and `w`, the cross ratio `TreeCurve.plumbCrossRatios C s t q` is the
quotient of `TreeCurve.plumbNum C q = [v₂, v₁] [v₀, v₃]` by `TreeCurve.plumbDen C q =
[v₀, v₁] [v₂, v₃]` at `(s, t)`, taken in `OnePoint ℂ` by Tau Ceti's `OnePoint.projDiv`. Where
the first three vectors span distinct lines, which holds near `(0, 0)`, this is the cross ratio
of the points `OnePoint.ofHomogeneous` of the four vectors (`OnePoint.crossRatio_eq_det`),
and no power of the `t f` has to be divided out. At `(0, 0)` it is `C.crossRatios`
(`TreeCurve.plumbCrossRatios_zero`), so where the cross ratio of the tree is finite the
denominator does not vanish near `(0, 0)` (`TreeCurve.eventually_eval_plumbDen_ne_zero`). Where
moreover no `t f` vanishes, the vectors of
the marks on any one component span pairwise distinct points, related to those on any other
component by an invertible matrix, so the cross ratios are those of a configuration. Since such
parameters are dense and the cross ratios are continuous near `(0, 0)`, they lie in the closed set
`moduliSet L` near `(0, 0)` (`TreeCurve.eventually_plumbCrossRatios_mem_moduliSet`). At `(0, 0)`
this says that the cross ratios of a stable tree lie in `moduliSet L`
(`TreeCurve.crossRatios_mem_moduliSet`), so a stable tree `C` defines a point
`TreeCurve.toModuli C hC` of `Moduli L`. It depends only on the isomorphism class of `C`
(`TreeCurve.toModuli_eq_of_iso`), and for the curve with one component it is the cross-ratio
vector of the configuration (`TreeCurve.toModuli_ofConfig`). The plumbing
`TreeCurve.plumb C hC s t` of a stable tree is the point with the cross ratios
`TreeCurve.plumbCrossRatios C s t`, so near `(0, 0)` its cross ratios are quotients of polynomials
in `(s, t)` that do not vanish together (`TreeCurve.crossRatios_plumb`), and at `(0, 0)` it is
`C.toModuli hC` (`TreeCurve.plumb_zero`). More generally, at gluing parameters `0` and any `s`
along the stratum, the vectors of the marks span the projections in the deformation along the
stratum, so the cross ratios of the plumbing are those of `TreeCurve.stratumDeform C s hs`
(`TreeCurve.plumbCrossRatios_eq_crossRatios_stratumDeform`) and the plumbing is the point of that
stable tree (`TreeCurve.plumb_eq_toModuli_stratumDeform`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.moveSpecialPoints`: the tree of spheres with the
  special points moved to given distinct positions.
* `SymplecticGeometry.StableCurve.TreeCurve.stratumParams`: the parameters along the stratum.
* `SymplecticGeometry.StableCurve.TreeCurve.stratumDeform`: the deformation of a tree of spheres
  along its stratum.
* `SymplecticGeometry.StableCurve.TreeCurve.plumbingMatrix`,
  `SymplecticGeometry.StableCurve.TreeCurve.transitionMatrix`,
  `SymplecticGeometry.StableCurve.TreeCurve.markVector`: the plumbing matrices, the transition
  matrices and the vectors of the marks.
* `SymplecticGeometry.StableCurve.TreeCurve.stratumCoordPoly`: the positions of the moved special
  points as polynomials in the parameters.
* `SymplecticGeometry.StableCurve.TreeCurve.plumbCrossRatios`: the cross ratios of the plumbing,
  quotients of the polynomials `SymplecticGeometry.StableCurve.TreeCurve.plumbNum` and
  `SymplecticGeometry.StableCurve.TreeCurve.plumbDen`.
* `SymplecticGeometry.StableCurve.TreeCurve.toModuli`: the point of the space of stable curves of
  a stable tree of spheres.
* `SymplecticGeometry.StableCurve.TreeCurve.plumb`: the plumbing of a stable tree of spheres.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.stratumParams_mem_nhds`: the parameters along the
  stratum form a neighbourhood of `0`.
* `SymplecticGeometry.StableCurve.TreeCurve.stratumDeform_zero`: the deformation at `0` is the
  tree itself.
* `SymplecticGeometry.StableCurve.TreeCurve.isStable_stratumDeform_iff`: the deformation is
  stable exactly when the tree is.
* `SymplecticGeometry.StableCurve.TreeCurve.plumbingMatrix_eq_map_eval`,
  `SymplecticGeometry.StableCurve.TreeCurve.transitionMatrix_eq_map_eval`,
  `SymplecticGeometry.StableCurve.TreeCurve.markVector_eq_eval_comp`: the three are polynomial
  in the parameters.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_transitionMatrix_mul_transitionMatrix`,
  `SymplecticGeometry.StableCurve.TreeCurve.exists_markVector_eq_smul_mulVec`: for nonzero gluing
  parameters, the transition matrices compose, and the vectors of a mark on two components
  correspond, up to nonzero scalars.
* `SymplecticGeometry.StableCurve.TreeCurve.mk_markVector_stratumCoord_zero`,
  `SymplecticGeometry.StableCurve.TreeCurve.eventually_markVector_ne_zero`: at `(s, t) = (0, 0)`
  the vector of a mark spans the line of its projection, and near `(0, 0)` it does not vanish.
* `SymplecticGeometry.StableCurve.TreeCurve.det_markVector_eq_zero_of_crosses`: the vectors of
  two marks beyond a branch whose gluing parameter vanishes are dependent.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_plumbCrossRatios_mem_moduliSet`: near
  `(0, 0)` the cross ratios of the plumbing lie in the space of stable curves.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_mem_moduliSet`: the cross ratios of a
  stable tree of spheres lie in the space of stable curves.
* `SymplecticGeometry.StableCurve.TreeCurve.toModuli_eq_of_iso`: isomorphic stable trees give the
  same point.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_plumb`: near `(0, 0)` the cross ratios of
  the plumbing are quotients of polynomials in the parameters.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_continuousAt_plumb`: the plumbing is
  continuous near `(0, 0)`.
* `SymplecticGeometry.StableCurve.TreeCurve.plumb_zero`: the plumbing of a stable tree at
  parameters `(0, 0)` is its point.
* `SymplecticGeometry.StableCurve.TreeCurve.plumbCrossRatios_eq_crossRatios_stratumDeform`,
  `SymplecticGeometry.StableCurve.TreeCurve.plumb_eq_toModuli_stratumDeform`: at gluing
  parameters `0` the plumbing is the point of the deformation along the stratum.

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
    simp only [serreGraph]
    congr 1
    funext p
    obtain ⟨f, _ | _⟩ := p <;> simp [fstPoint_def, sndPoint_def]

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

/-- Leaving every special point in place gives the tree back. -/
theorem moveSpecialPoints_self :
    C.moveSpecialPoints (fun p ↦ (C.marking.specialPoint p).2)
      (fun _ _ ↦ C.marking.eq_of_specialPoint_snd_eq) = C := by
  have hd : (C.moveSpecialPoints _ fun _ _ ↦ C.marking.eq_of_specialPoint_snd_eq).data = C.data :=
    FlagPairData.ext fun e ↦
      (flagPoint_data_moveSpecialPoints (C := C)
        (fun _ _ ↦ C.marking.eq_of_specialPoint_snd_eq) e).trans
        (congrArg (Sigma.mk _) (congrArg (fun z : Σ _ : C.V, OnePoint ℂ ↦ z.2)
          (C.marking.specialPoint_inl e)))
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
  rw [(C.moveSpecialPoints x hx).marking.specialPoints_eq_image v]
  ext z
  simp only [mem_image, mem_ofPred_eq]
  refine exists_congr fun p ↦ ?_
  rw [specialPoint_moveSpecialPoints hx p]
  exact Iff.rfl

/-- **The Serre graph after moving the special points**: the identity of components and branches
is an isomorphism of Serre graphs, since each flag point stays on its component. -/
private def serreGraphMoveSpecialPointsIso :
    (serreGraph C.data).Iso (serreGraph (C.moveSpecialPoints x hx).data) where
  equivV := Equiv.refl _
  equivE := Equiv.refl _
  -- The source of a branch is the component of its flag point, read through `serreGraph_src`.
  map_src e := (congrArg Sigma.fst (flagPoint_data_moveSpecialPoints hx e) :)
  map_rev _ := rfl

/-- **The projections of the marks after moving the special points.** If the projection of the
mark of `i` onto `v` is the special point `q` of `v`, then after moving the special points it is
the new position `x q`. -/
theorem pointToward_moveSpecialPoints {v : C.V} {i : L} {q : C.Flag × Bool ⊕ L}
    (hq : C.marking.specialPoint q = ⟨v, C.pointToward v i⟩) :
    (C.moveSpecialPoints x hx).pointToward v i = x q := by
  by_cases hi : (C.marking.point i).1 = v
  · obtain rfl : q = .inr i := C.marking.eq_of_specialPoint_snd_eq
      (by rw [hq, Marking.specialPoint_inr, hi])
      (by rw [hq, Marking.specialPoint_inr, pointToward_of_fst_eq hi])
    exact pointToward_of_fst_eq (C := C.moveSpecialPoints x hx) hi
  obtain ⟨e, hs, he⟩ := exists_crosses_of_fst_ne hi
  have he₀ := C.marking.specialPoint_inl e
  obtain rfl : q = .inl e := C.marking.eq_of_specialPoint_snd_eq
    ((congrArg Sigma.fst hq).trans (hs.symm.trans ((serreGraph_src e).trans
      (congrArg Sigma.fst he₀.symm))))
    (((congrArg Sigma.snd hq).trans (pointToward_eq_flagPoint hs he)).trans
      (congrArg Sigma.snd he₀.symm))
  have hs' : (serreGraph (C.moveSpecialPoints x hx).data).src e = v :=
    ((serreGraphMoveSpecialPointsIso hx).map_src e).trans hs
  have he' : (serreGraph (C.moveSpecialPoints x hx).data).Crosses v
      ((C.moveSpecialPoints x hx).marking.point i).1 e :=
    (serreGraphMoveSpecialPointsIso hx).crosses_equivV_iff.2 he
  rw [pointToward_eq_flagPoint hs' he']
  exact congrArg Sigma.snd (flagPoint_data_moveSpecialPoints hx e)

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
  (exists_psl_smul_ne_infty _).choose_spec _ <| by
    rw [Finite.mem_toFinset, Marking.specialPoints_eq_image]
    exact ⟨p, rfl, rfl⟩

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

/-! ### Plumbing matrices -/

section Matrix

open scoped Matrix

variable {R S : Type*} [CommRing R] [CommRing S]

/-- **The plumbing matrix of a branch.** For positions `x p` of the special points, in the
coordinates of their components, and gluing parameters `t f`, one for each node, the matrix
`!![a, t f - a * b; 1, -b]` of the branch `e` over the node `f`, where `a` is the position of the
flag point of `e` and `b` that of its reverse. It is the matrix of the Möbius map
`z ↦ a + t f / (z - b)`, from the coordinate of the target of `e` to that of its source. -/
def plumbingMatrix (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R) (e : (serreGraph C.data).E) :
    Matrix (Fin 2) (Fin 2) R :=
  !![x (.inl e), t e.1 - x (.inl e) * x (.inl ((serreGraph C.data).rev e));
    1, -x (.inl ((serreGraph C.data).rev e))]

/-- The definition of the plumbing matrix. -/
theorem plumbingMatrix_def (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R)
    (e : (serreGraph C.data).E) :
    C.plumbingMatrix x t e =
      !![x (.inl e), t e.1 - x (.inl e) * x (.inl ((serreGraph C.data).rev e));
        1, -x (.inl ((serreGraph C.data).rev e))] :=
  (rfl)

/-- The determinant of the plumbing matrix of a branch is minus the gluing parameter of its
node. -/
@[simp]
theorem det_plumbingMatrix (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R)
    (e : (serreGraph C.data).E) : (C.plumbingMatrix x t e).det = -t e.1 := by
  rw [plumbingMatrix_def, Matrix.det_fin_two_of]
  ring

/-- **The plumbing matrices of a branch and of its reverse** multiply to the gluing parameter of
their node times the identity. -/
theorem plumbingMatrix_mul_plumbingMatrix_rev (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R)
    (e : (serreGraph C.data).E) :
    C.plumbingMatrix x t e * C.plumbingMatrix x t ((serreGraph C.data).rev e) = t e.1 • 1 := by
  rw [plumbingMatrix_def, plumbingMatrix_def, SerreGraph.rev_rev, serreGraph_rev_fst]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  ring

/-- **A plumbing matrix whose gluing parameter vanishes has rank one**: it sends every vector `u`
to `(u 0 - b * u 1) • ![a, 1]`, with `a` the position of the flag point of the branch and `b`
that of its reverse. -/
theorem plumbingMatrix_mulVec_of_eq_zero (x : C.Flag × Bool ⊕ L → R) {t : C.Flag → R}
    {e : (serreGraph C.data).E} (ht : t e.1 = 0) (u : Fin 2 → R) :
    C.plumbingMatrix x t e *ᵥ u =
      (u 0 - x (.inl ((serreGraph C.data).rev e)) * u 1) • ![x (.inl e), 1] := by
  ext k
  fin_cases k <;> simp [plumbingMatrix_def, ht, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- **At gluing parameter `0` the plumbing matrix has rank one**: it sends `![y, 1]` to
`(y - b) • ![a, 1]`, with `a` the position of the flag point of the branch and `b` that of its
reverse. -/
theorem plumbingMatrix_zero_mulVec (x : C.Flag × Bool ⊕ L → R) (e : (serreGraph C.data).E)
    (y : R) : C.plumbingMatrix x 0 e *ᵥ ![y, 1] =
      (y - x (.inl ((serreGraph C.data).rev e))) • ![x (.inl e), 1] := by
  simp [C.plumbingMatrix_mulVec_of_eq_zero x (t := 0) (Pi.zero_apply _)]

/-- A ring homomorphism carries the plumbing matrix to the plumbing matrix of the images of the
positions and of the gluing parameters. -/
theorem map_plumbingMatrix (φ : R →+* S) (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R)
    (e : (serreGraph C.data).E) :
    φ.mapMatrix (C.plumbingMatrix x t e) = C.plumbingMatrix (φ ∘ x) (φ ∘ t) e := by
  rw [plumbingMatrix_def, plumbingMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **The transition matrix between two components.** The weight of the path in the tree from
`v` to `w` for the plumbing matrices of its branches: the matrix of the composite of the plumbing
maps, from the coordinate of `w` to that of `v`. -/
def transitionMatrix (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R) (v w : C.V) :
    Matrix (Fin 2) (Fin 2) R :=
  (C.isTree.spanningTree.path v w).weight
    fun {a b : (serreGraph C.data).V} (e : a ⟶ b) ↦ C.plumbingMatrix x t e.val

/-- The definition of the transition matrix. -/
theorem transitionMatrix_def (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R) (v w : C.V) :
    C.transitionMatrix x t v w = (C.isTree.spanningTree.path v w).weight
      fun {a b : (serreGraph C.data).V} (e : a ⟶ b) ↦ C.plumbingMatrix x t e.val :=
  (rfl)

/-- The transition matrix from a component to itself is the identity. -/
@[simp]
theorem transitionMatrix_self (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R) (v : C.V) :
    C.transitionMatrix x t v v = 1 := by
  rw [transitionMatrix_def]
  exact (congrArg _ (SerreGraph.SpanningTree.path_self _ _)).trans (Quiver.Path.weight_nil _ _)

/-- The transition matrix across one branch, from the coordinate of its target to that of its
source, is the plumbing matrix of that branch. -/
theorem transitionMatrix_src_tgt (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R)
    (e : (serreGraph C.data).E) :
    C.transitionMatrix x t ((serreGraph C.data).src e) ((serreGraph C.data).tgt e) =
      C.plumbingMatrix x t e := by
  refine (C.transitionMatrix_def x t _ _).trans ?_
  rw [SerreGraph.SpanningTree.path_src_tgt _ (by simp), Quiver.Path.weight_toPath,
    SerreGraph.dart_val]

/-- **The transition matrix starts with a branch on the path.** If the branch `e` is crossed from
its source to `w`, the transition matrix from the source of `e` to `w` is the plumbing matrix of
`e` times the transition matrix from the target of `e` to `w`. -/
theorem transitionMatrix_eq_mul_of_crosses (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R)
    {w : C.V} {e : (serreGraph C.data).E}
    (he : (serreGraph C.data).Crosses ((serreGraph C.data).src e) w e) :
    C.transitionMatrix x t ((serreGraph C.data).src e) w =
      C.plumbingMatrix x t e * C.transitionMatrix x t ((serreGraph C.data).tgt e) w := by
  refine (C.transitionMatrix_def x t _ _).trans ((congrArg _ (C.isTree.path_eq_comp_of_crosses
    ((serreGraph C.data).dart e) (by simpa using he))).trans ?_)
  refine (Quiver.Path.weight_comp _ _ _).trans
    (congrArg₂ (· * ·) ?_ (C.transitionMatrix_def x t _ _).symm)
  exact (Quiver.Path.weight_toPath _ _).trans (by rw [SerreGraph.dart_val])

/-- **The transition matrix splits at a component on the path.** If `u` lies between `v` and `w`
in the tree, the transition matrix from `v` to `w` is the transition matrix from `v` to `u` times
that from `u` to `w`. -/
theorem transitionMatrix_eq_mul_of_isBetween (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R)
    {u v w : C.V} (h : (serreGraph C.data).IsBetween v u w) :
    C.transitionMatrix x t v w = C.transitionMatrix x t v u * C.transitionMatrix x t u w := by
  refine (C.transitionMatrix_def x t _ _).trans ((congrArg _
    (C.isTree.path_eq_comp_of_isBetween h)).trans ((Quiver.Path.weight_comp _ _ _).trans ?_))
  rw [transitionMatrix_def, transitionMatrix_def]

/-- A ring homomorphism carries the transition matrix to the transition matrix of the images of
the positions and of the gluing parameters. -/
theorem map_transitionMatrix (φ : R →+* S) (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R)
    (v w : C.V) :
    φ.mapMatrix (C.transitionMatrix x t v w) = C.transitionMatrix (φ ∘ x) (φ ∘ t) v w := by
  rw [transitionMatrix_def, transitionMatrix_def]
  exact (Quiver.Path.map_weight φ.mapMatrix _ _).trans (by simp only [map_plumbingMatrix])

/-- The determinant of the transition matrix is the product, along the path in the tree, of
minus the gluing parameters of its branches. -/
theorem det_transitionMatrix (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R) (v w : C.V) :
    (C.transitionMatrix x t v w).det = (C.isTree.spanningTree.path v w).weight
      fun {a b : (serreGraph C.data).V} (e : a ⟶ b) ↦ -t e.val.1 := by
  rw [transitionMatrix_def, ← Matrix.coe_detMonoidHom]
  exact (Quiver.Path.map_weight _ _ _).trans
    (by simp only [Matrix.coe_detMonoidHom, det_plumbingMatrix])

/-- **The vector of a mark on a component.** The homogeneous coordinates `![x i, 1]` of the
mark of `i` in the coordinate of its own component, carried to the coordinate of the component
`v` by the transition matrix. -/
def markVector (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R) (v : C.V) (i : L) : Fin 2 → R :=
  C.transitionMatrix x t v (C.marking.point i).1 *ᵥ ![x (.inr i), 1]

/-- The definition of the vector of a mark. -/
theorem markVector_def (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R) (v : C.V) (i : L) :
    C.markVector x t v i = C.transitionMatrix x t v (C.marking.point i).1 *ᵥ ![x (.inr i), 1] :=
  (rfl)

/-- On the component of the mark, its vector is `![x i, 1]`. -/
@[simp]
theorem markVector_fst (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R) (i : L) :
    C.markVector x t (C.marking.point i).1 i = ![x (.inr i), 1] := by
  rw [markVector_def, transitionMatrix_self, Matrix.one_mulVec]

/-- If the branch `e` is crossed from its source to the component of the mark of `i`, the vector
of the mark on the source of `e` is the plumbing matrix of `e` applied to its vector on the target
of `e`. -/
theorem markVector_eq_mulVec_of_crosses (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R) {i : L}
    {e : (serreGraph C.data).E}
    (he : (serreGraph C.data).Crosses ((serreGraph C.data).src e) (C.marking.point i).1 e) :
    C.markVector x t ((serreGraph C.data).src e) i =
      C.plumbingMatrix x t e *ᵥ C.markVector x t ((serreGraph C.data).tgt e) i := by
  refine (C.markVector_def x t _ i).trans ?_
  rw [C.transitionMatrix_eq_mul_of_crosses x t he, ← Matrix.mulVec_mulVec]
  exact congrArg _ (C.markVector_def x t _ i).symm

/-- **The vector of a mark beyond a branch whose gluing parameter vanishes.** If `t` vanishes at
the node of `e` and `e` lies on the path in the tree from `v` to the component of the mark of
`i`, the vector of that mark on `v` is a multiple of the image of `![a, 1]` under the transition
matrix from `v` to the source of `e`, `a` being the position of the flag point of `e`. -/
theorem exists_markVector_eq_smul_of_crosses (x : C.Flag × Bool ⊕ L → R) {t : C.Flag → R}
    {v : C.V} {i : L} {e : (serreGraph C.data).E} (ht : t e.1 = 0)
    (he : (serreGraph C.data).Crosses v (C.marking.point i).1 e) :
    ∃ c : R, C.markVector x t v i =
      c • (C.transitionMatrix x t v ((serreGraph C.data).src e) *ᵥ ![x (.inl e), 1]) := by
  rw [markVector_def, C.transitionMatrix_eq_mul_of_isBetween x t he.isBetween_src,
    C.transitionMatrix_eq_mul_of_crosses x t he.crosses_src, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, C.plumbingMatrix_mulVec_of_eq_zero x ht, Matrix.mulVec_smul]
  exact ⟨_, rfl⟩

/-- **Two marks beyond a branch whose gluing parameter vanishes have dependent vectors.** If `t`
vanishes at the node of `e` and `e` lies on the paths in the tree from `v` to the components of the
marks of `i` and `j`, the vectors of the two marks on `v` have determinant `0`. -/
theorem det_markVector_eq_zero_of_crosses (x : C.Flag × Bool ⊕ L → R) {t : C.Flag → R}
    {v : C.V} {i j : L} {e : (serreGraph C.data).E} (ht : t e.1 = 0)
    (hi : (serreGraph C.data).Crosses v (C.marking.point i).1 e)
    (hj : (serreGraph C.data).Crosses v (C.marking.point j).1 e) :
    (Matrix.of ![C.markVector x t v i, C.markVector x t v j]).det = 0 := by
  obtain ⟨a, ha⟩ := C.exists_markVector_eq_smul_of_crosses x ht hi
  obtain ⟨b, hb⟩ := C.exists_markVector_eq_smul_of_crosses x ht hj
  rw [ha, hb, Matrix.det_of_smul_smul,
    Matrix.det_zero_of_row_eq zero_ne_one (funext fun _ ↦ by simp), mul_zero]

/-- **The vector of a mark depends only on the gluing parameters along its path.** If `t` and
`t'` agree at the node of every branch on the path in the tree from `v` to the component of the
mark of `i`, the vectors of that mark on `v` for `t` and for `t'` are equal. -/
theorem markVector_congr_of_crosses (x : C.Flag × Bool ⊕ L → R) {t t' : C.Flag → R} {v : C.V}
    {i : L} (h : ∀ e, (serreGraph C.data).Crosses v (C.marking.point i).1 e → t e.1 = t' e.1) :
    C.markVector x t v i = C.markVector x t' v i := by
  induction hn : (serreGraph C.data).dist v (C.marking.point i).1
    using Nat.strong_induction_on generalizing v with
  | _ n ih =>
  by_cases hv : (C.marking.point i).1 = v
  · subst hv
    rw [markVector_fst, markVector_fst]
  obtain ⟨e, rfl, he⟩ := exists_crosses_of_fst_ne hv
  -- The path from the source of `e` to the mark starts with `e`; its target is closer to the mark.
  have hdist :
      (serreGraph C.data).dist ((serreGraph C.data).tgt e) (C.marking.point i).1 < n := by
    rw [← hn, he.dist_src_eq]
    lia
  have ih' := ih _ hdist (v := (serreGraph C.data).tgt e)
    (fun e' he' ↦ h e' (he.isBetween_tgt.crosses_of_crosses_right he')) rfl
  rw [C.markVector_eq_mulVec_of_crosses x t he, C.markVector_eq_mulVec_of_crosses x t' he,
    plumbingMatrix_def, plumbingMatrix_def, h e he, ih']

/-- A ring homomorphism carries the vector of a mark to the vector of the mark for the images of
the positions and of the gluing parameters. -/
theorem map_markVector (φ : R →+* S) (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R) (v : C.V)
    (i : L) : φ ∘ C.markVector x t v i = C.markVector (φ ∘ x) (φ ∘ t) v i := by
  ext j
  rw [Function.comp_apply, markVector_def, RingHom.map_mulVec, markVector_def,
    ← RingHom.mapMatrix_apply, map_transitionMatrix]
  congr 2
  ext k
  fin_cases k <;> simp

end Matrix

/-! ### Nonzero gluing parameters -/

section Field

open scoped Matrix

variable {K : Type*} [Field K] {x : C.Flag × Bool ⊕ L → K} {t : C.Flag → K}

/-- For nonzero gluing parameters, the transition matrices have nonzero determinant. -/
theorem det_transitionMatrix_ne_zero (ht : ∀ f, t f ≠ 0) (v w : C.V) :
    (C.transitionMatrix x t v w).det ≠ 0 := by
  rw [det_transitionMatrix]
  exact Quiver.Path.weight_ne_zero (fun e ↦ neg_ne_zero.2 (ht _)) _

/-- The scalar by which the plumbing matrix of a branch is rescaled so that the matrices of a
branch and of its reverse are inverse: `(t f)⁻¹` on the branch `(f, true)` and `1` on
`(f, false)`. -/
private def rescale (t : C.Flag → K) (e : (serreGraph C.data).E) : K :=
  if e.2 then (t e.1)⁻¹ else 1

private theorem rescale_ne_zero (ht : ∀ f, t f ≠ 0) (e : (serreGraph C.data).E) :
    rescale C t e ≠ 0 := by
  unfold rescale
  split_ifs
  · exact inv_ne_zero (ht _)
  · exact one_ne_zero

private theorem rescale_mul_rescale_rev (ht : ∀ f, t f ≠ 0) (e : (serreGraph C.data).E) :
    rescale C t e * rescale C t ((serreGraph C.data).rev e) * t e.1 = 1 := by
  obtain ⟨f, _ | _⟩ := e <;> simp [rescale, serreGraph, ht f]

/-- The rescaled plumbing matrix, as an invertible matrix. -/
private def rescaledPlumbing (ht : ∀ f, t f ≠ 0) (e : (serreGraph C.data).E) :
    GL (Fin 2) K where
  val := rescale C t e • C.plumbingMatrix x t e
  inv := rescale C t ((serreGraph C.data).rev e) •
    C.plumbingMatrix x t ((serreGraph C.data).rev e)
  val_inv := by
    rw [smul_mul_smul_comm, plumbingMatrix_mul_plumbingMatrix_rev, smul_smul,
      rescale_mul_rescale_rev C ht, one_smul]
  inv_val := by
    have h := C.plumbingMatrix_mul_plumbingMatrix_rev x t ((serreGraph C.data).rev e)
    have h' := rescale_mul_rescale_rev C ht ((serreGraph C.data).rev e)
    rw [SerreGraph.rev_rev, serreGraph_rev_fst] at h h'
    rw [smul_mul_smul_comm, h, smul_smul, h', one_smul]

private theorem rescaledPlumbing_rev (ht : ∀ f, t f ≠ 0) (e : (serreGraph C.data).E) :
    rescaledPlumbing C (x := x) ht ((serreGraph C.data).rev e) =
      (rescaledPlumbing C (x := x) ht e)⁻¹ := by
  refine Units.ext ?_
  simp only [rescaledPlumbing, Units.inv_mk]

/-- The weight along the path from `v` to `w` of the rescaled plumbing matrices is the weight of
the scalars times the transition matrix. -/
private theorem weight_rescaledPlumbing (ht : ∀ f, t f ≠ 0) (v w : C.V) :
    (((C.isTree.spanningTree.path v w).weight fun {a b : (serreGraph C.data).V} (e : a ⟶ b) ↦
      rescaledPlumbing C (x := x) ht e.val : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      ((C.isTree.spanningTree.path v w).weight fun {a b : (serreGraph C.data).V} (e : a ⟶ b) ↦
        rescale C t e.val) • C.transitionMatrix x t v w := by
  rw [← Units.coeHom_apply, transitionMatrix_def]
  exact (Quiver.Path.map_weight _ _ _).trans (Quiver.Path.weight_smul _ _ _)

/-- **The transition matrices compose along the tree up to a nonzero scalar**, for nonzero
gluing parameters. The scalar cannot be dropped: the plumbing matrices of a branch and of its
reverse multiply to `t f • 1`. -/
theorem exists_transitionMatrix_mul_transitionMatrix (ht : ∀ f, t f ≠ 0) (u v w : C.V) :
    ∃ c : K, c ≠ 0 ∧
      C.transitionMatrix x t u v * C.transitionMatrix x t v w = c • C.transitionMatrix x t u w := by
  set W : C.V → C.V → K := fun a b ↦ (C.isTree.spanningTree.path a b).weight
    fun {c d : (serreGraph C.data).V} (e : c ⟶ d) ↦ rescale C t e.val
  have hW0 (a b : C.V) : W a b ≠ 0 :=
    Quiver.Path.weight_ne_zero
      (fun {c d : (serreGraph C.data).V} (e : c ⟶ d) ↦ rescale_ne_zero C ht e.val) _
  have h := congrArg (fun g : GL (Fin 2) K ↦ (g : Matrix (Fin 2) (Fin 2) K))
    (C.isTree.spanningTree.weight_path_mul_weight_path (wt := rescaledPlumbing C (x := x) ht)
      (fun e _ ↦ rescaledPlumbing_rev C ht e) u v w)
  simp only [Units.val_mul, weight_rescaledPlumbing, smul_mul_smul_comm] at h
  refine ⟨W u w / (W u v * W v w), div_ne_zero (hW0 u w) (mul_ne_zero (hW0 u v) (hW0 v w)), ?_⟩
  rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ (mul_ne_zero (hW0 u v) (hW0 v w)),
    one_smul]

/-- **The vectors of a mark on two components differ by the transition matrix** between them, up
to a nonzero scalar, for nonzero gluing parameters. -/
theorem exists_markVector_eq_smul_mulVec (ht : ∀ f, t f ≠ 0) (v w : C.V) (i : L) :
    ∃ c : K, c ≠ 0 ∧
      C.markVector x t v i = c • (C.transitionMatrix x t v w *ᵥ C.markVector x t w i) := by
  obtain ⟨c, hc, h⟩ := C.exists_transitionMatrix_mul_transitionMatrix (x := x) ht v w
    (C.marking.point i).1
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  rw [markVector_def, markVector_def, Matrix.mulVec_mulVec, h, Matrix.smul_mulVec,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

end Field

/-! ### Gluing parameters zero -/

section Zero

variable {K : Type*} [Field K]

/-- **The vectors of the marks at gluing parameters zero.** For positions `x` of the special
points that are pairwise distinct on each component and all gluing parameters `0`, the vector of
the mark of `i` on `v` is a nonzero multiple of `![x q, 1]`, where `q` is the special point of `v`
at the projection `C.pointToward v i` of that mark onto `v`: the mark itself when it lies on `v`,
otherwise the flag point of the first branch of the path in the tree from `v` to it. -/
theorem exists_markVector_zero_eq_smul (x : C.Flag × Bool ⊕ L → K)
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 → x p = x q → p = q)
    (v : C.V) (i : L) :
    ∃ q, C.marking.specialPoint q = ⟨v, C.pointToward v i⟩ ∧
      ∃ c : K, c ≠ 0 ∧ C.markVector x 0 v i = c • ![x q, 1] := by
  induction hn : (serreGraph C.data).dist v (C.marking.point i).1
    using Nat.strong_induction_on generalizing v with
  | _ n ih =>
  by_cases hv : (C.marking.point i).1 = v
  · subst hv
    exact ⟨.inr i, by rw [Marking.specialPoint_inr, pointToward_fst], 1, one_ne_zero,
      by rw [markVector_fst, one_smul]⟩
  obtain ⟨e, rfl, he⟩ := exists_crosses_of_fst_ne hv
  -- The path from the source of `e` to the mark starts with `e`; its target is closer to the mark.
  have hdist :
      (serreGraph C.data).dist ((serreGraph C.data).tgt e) (C.marking.point i).1 < n := by
    rw [← hn, he.dist_src_eq]
    lia
  obtain ⟨q, hq, c, hc, hm⟩ := ih _ hdist _ rfl
  -- The projection onto the target of `e` is not the flag point of the reverse of `e`, so their
  -- positions differ.
  have hne : x q - x (.inl ((serreGraph C.data).rev e)) ≠ 0 := by
    refine sub_ne_zero.2 fun h ↦ pointToward_tgt_ne_flagPoint_rev he ?_
    have hq' := hx _ _ ((congrArg Sigma.fst hq).trans <|
      ((SerreGraph.src_rev _ e).symm.trans (serreGraph_src _)).trans
        (congrArg Sigma.fst (C.marking.specialPoint_inl _).symm)) h
    rw [hq'] at hq
    exact (congrArg Sigma.snd hq).symm.trans (congrArg Sigma.snd (C.marking.specialPoint_inl _))
  refine ⟨.inl e, ?_, c * (x q - x (.inl ((serreGraph C.data).rev e))), mul_ne_zero hc hne, ?_⟩
  · exact (C.marking.specialPoint_inl e).trans
      (Sigma.ext (serreGraph_src e).symm (heq_of_eq (pointToward_eq_flagPoint rfl he).symm))
  · refine (C.markVector_eq_mulVec_of_crosses x 0 he).trans ?_
    rw [hm, Matrix.mulVec_smul, plumbingMatrix_zero_mulVec, smul_smul]

/-- **The vectors of the marks do not vanish at gluing parameters zero**, for positions of the
special points that are pairwise distinct on each component. -/
theorem markVector_zero_ne_zero (x : C.Flag × Bool ⊕ L → K)
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 → x p = x q → p = q)
    (v : C.V) (i : L) : C.markVector x 0 v i ≠ 0 := by
  obtain ⟨q, -, c, hc, h⟩ := C.exists_markVector_zero_eq_smul x hx v i
  rw [h, Ne, smul_eq_zero, not_or]
  exact ⟨hc, fun h ↦ one_ne_zero (congrFun h 1)⟩

end Zero

/-! ### Polynomial dependence on the parameters -/

section Polynomial

variable [Finite L]

open MvPolynomial

/-- The positions of the moved special points as polynomials in the parameters: the special
point `p` at `stratumCoord C p` plus the variable of `p`. The variables `Sum.inl p` are the
parameters along the stratum, the variables `Sum.inr f` the gluing parameters. -/
def stratumCoordPoly (p : C.Flag × Bool ⊕ L) : MvPolynomial ((C.Flag × Bool ⊕ L) ⊕ C.Flag) ℂ :=
  MvPolynomial.C (C.stratumCoord p) + X (.inl p)

/-- The definition of the polynomial positions. -/
theorem stratumCoordPoly_def (p : C.Flag × Bool ⊕ L) :
    C.stratumCoordPoly p = MvPolynomial.C (C.stratumCoord p) + X (.inl p) :=
  (rfl)

/-- Evaluated at `(s, t)`, the polynomial position of the special point `p` is
`stratumCoord C p + s p`. -/
@[simp]
theorem eval_stratumCoordPoly (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ)
    (p : C.Flag × Bool ⊕ L) :
    eval (Sum.elim s t) (C.stratumCoordPoly p) = C.stratumCoord p + s p := by
  simp [stratumCoordPoly_def]

/-- **The plumbing matrices are polynomial in the parameters**: for the positions
`stratumCoord C p + s p`, the plumbing matrix at `(s, t)` is the evaluation at `(s, t)` of the
plumbing matrix over the polynomial ring whose variables are the parameters, for every `t`,
`t f = 0` included. -/
theorem plumbingMatrix_eq_map_eval (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ)
    (e : (serreGraph C.data).E) :
    C.plumbingMatrix (fun p ↦ C.stratumCoord p + s p) t e =
      (eval (Sum.elim s t)).mapMatrix
        (C.plumbingMatrix C.stratumCoordPoly (fun f ↦ X (.inr f)) e) := by
  rw [map_plumbingMatrix]
  congr 1 <;> ext <;> simp

/-- **The transition matrices are polynomial in the parameters**, as the plumbing matrices are
(`TreeCurve.plumbingMatrix_eq_map_eval`). -/
theorem transitionMatrix_eq_map_eval (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (v w : C.V) :
    C.transitionMatrix (fun p ↦ C.stratumCoord p + s p) t v w =
      (eval (Sum.elim s t)).mapMatrix
        (C.transitionMatrix C.stratumCoordPoly (fun f ↦ X (.inr f)) v w) := by
  rw [map_transitionMatrix]
  congr 1 <;> ext <;> simp

/-- **The vectors of the marks are polynomial in the parameters**, as the plumbing matrices are
(`TreeCurve.plumbingMatrix_eq_map_eval`). -/
theorem markVector_eq_eval_comp (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (v : C.V) (i : L) :
    C.markVector (fun p ↦ C.stratumCoord p + s p) t v i =
      eval (Sum.elim s t) ∘ C.markVector C.stratumCoordPoly (fun f ↦ X (.inr f)) v i := by
  rw [map_markVector]
  congr 1 <;> ext <;> simp

/-- **The vectors of the marks at `(s, t) = (0, 0)` span the projections.** For the positions
`stratumCoord C p` of the special points and all gluing parameters `0`, the line spanned by the
vector of the mark of `i` on `v` is the point `stratumChart C v • C.pointToward v i` of the
projective line: the projection of the mark onto `v`, in the coordinate of `v`. -/
theorem mk_markVector_stratumCoord_zero (v : C.V) (i : L) :
    Projectivization.mk ℂ (C.markVector C.stratumCoord 0 v i)
        (C.markVector_zero_ne_zero _ (fun _ _ ↦ C.eq_of_stratumCoord_eq) v i) =
      equivProjectivization ℂ (C.stratumChart v • C.pointToward v i) := by
  obtain ⟨q, hq, c, -, h⟩ :=
    C.exists_markVector_zero_eq_smul _ (fun _ _ ↦ C.eq_of_stratumCoord_eq) v i
  have hcoe := C.coe_stratumCoord q
  rw [hq] at hcoe
  rw [← hcoe, equivProjectivization_apply_coe, Projectivization.mk_eq_mk_iff']
  exact ⟨c, h.symm⟩

/-- **At `(s, t) = (0, 0)` the vectors of two marks with distinct projections are
independent**: for the positions `stratumCoord C p` and all gluing parameters `0`, if the marks of
`i` and `j` project to distinct points of `v`, their vectors on `v` are the rows of a matrix of
nonzero determinant. -/
theorem det_markVector_stratumCoord_zero_ne_zero {v : C.V} {i j : L}
    (h : C.pointToward v i ≠ C.pointToward v j) :
    (Matrix.of ![C.markVector C.stratumCoord 0 v i, C.markVector C.stratumCoord 0 v j]).det ≠
      0 := by
  rw [Ne, ← eq_iff_det_eq_zero (C.mk_markVector_stratumCoord_zero v i).symm
    (C.mk_markVector_stratumCoord_zero v j).symm]
  exact (MulAction.injective _).ne h

/-- **The vectors of the marks are continuous in the parameters**, their entries being
polynomials in `(s, t)` (`TreeCurve.markVector_eq_eval_comp`). -/
theorem continuous_markVector (v : C.V) (i : L) :
    Continuous fun st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) ↦
      C.markVector (fun p ↦ C.stratumCoord p + st.1 p) st.2 v i := by
  simp only [markVector_eq_eval_comp]
  exact continuous_pi fun j ↦
    (MvPolynomial.continuous_eval _).comp Homeomorph.sumArrowHomeomorphProdArrow.symm.continuous

/-- **The vectors of the marks do not vanish near `(s, t) = (0, 0)`**: for the positions
`stratumCoord C p + s p` and the gluing parameters `t`, the vector of the mark of `i` on `v` is
nonzero for all `(s, t)` in a neighbourhood of `0`. -/
theorem eventually_markVector_ne_zero (v : C.V) (i : L) :
    ∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0,
      C.markVector (fun p ↦ C.stratumCoord p + st.1 p) st.2 v i ≠ 0 := by
  refine (C.continuous_markVector v i).continuousAt.eventually_ne ?_
  simpa using C.markVector_zero_ne_zero _ (fun _ _ ↦ C.eq_of_stratumCoord_eq) v i

end Polynomial

/-! ### The plumbing -/

section Plumb

variable [Fintype L]

open MvPolynomial Matrix

/-- **The component on which the cross ratio of a quadruple is computed**: a component onto
which the projections of the marks of `q 0`, `q 1`, `q 2` are pairwise distinct. -/
def plumbComponent (q : Fin 4 ↪ L) : C.V :=
  (C.exists_pairwise_ne_pointToward q).choose

omit [Fintype L] in
/-- The projections of the marks of `q 0`, `q 1`, `q 2` onto `plumbComponent C q` are pairwise
distinct. -/
theorem pairwise_ne_pointToward_plumbComponent (q : Fin 4 ↪ L) :
    C.pointToward (C.plumbComponent q) (q 0) ≠ C.pointToward (C.plumbComponent q) (q 1) ∧
      C.pointToward (C.plumbComponent q) (q 0) ≠ C.pointToward (C.plumbComponent q) (q 2) ∧
      C.pointToward (C.plumbComponent q) (q 1) ≠ C.pointToward (C.plumbComponent q) (q 2) :=
  (C.exists_pairwise_ne_pointToward q).choose_spec

/-- The vector of the mark of `q k` on `plumbComponent C q`, over the polynomial ring whose
variables are the parameters `(s, t)`. -/
def plumbVector (q : Fin 4 ↪ L) (k : Fin 4) :
    Fin 2 → MvPolynomial ((C.Flag × Bool ⊕ L) ⊕ C.Flag) ℂ :=
  C.markVector C.stratumCoordPoly (fun f ↦ X (.inr f)) (C.plumbComponent q) (q k)

/-- The definition of the polynomial vectors of a quadruple. -/
theorem plumbVector_def (q : Fin 4 ↪ L) (k : Fin 4) :
    C.plumbVector q k =
      C.markVector C.stratumCoordPoly (fun f ↦ X (.inr f)) (C.plumbComponent q) (q k) :=
  (rfl)

/-- The numerator `[v₂, v₁] [v₀, v₃]` of the cross ratio of the quadruple `q` in the plumbing,
for the polynomial vectors `v k` of its marks, writing `[u, w]` for the determinant of the matrix
with rows `u` and `w`. -/
def plumbNum (q : Fin 4 ↪ L) : MvPolynomial ((C.Flag × Bool ⊕ L) ⊕ C.Flag) ℂ :=
  (of ![C.plumbVector q 2, C.plumbVector q 1]).det *
    (of ![C.plumbVector q 0, C.plumbVector q 3]).det

/-- The definition of the numerator. -/
theorem plumbNum_def (q : Fin 4 ↪ L) :
    C.plumbNum q = (of ![C.plumbVector q 2, C.plumbVector q 1]).det *
      (of ![C.plumbVector q 0, C.plumbVector q 3]).det :=
  (rfl)

/-- The denominator `[v₀, v₁] [v₂, v₃]` of the cross ratio of the quadruple `q` in the plumbing,
for the polynomial vectors `v k` of its marks. -/
def plumbDen (q : Fin 4 ↪ L) : MvPolynomial ((C.Flag × Bool ⊕ L) ⊕ C.Flag) ℂ :=
  (of ![C.plumbVector q 0, C.plumbVector q 1]).det *
    (of ![C.plumbVector q 2, C.plumbVector q 3]).det

/-- The definition of the denominator. -/
theorem plumbDen_def (q : Fin 4 ↪ L) :
    C.plumbDen q = (of ![C.plumbVector q 0, C.plumbVector q 1]).det *
      (of ![C.plumbVector q 2, C.plumbVector q 3]).det :=
  (rfl)

/-- Evaluated at `(s, t)`, a determinant of two polynomial vectors of a quadruple is the
determinant of the vectors of the marks for the positions `stratumCoord C p + s p`. -/
theorem eval_det_plumbVector (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (q : Fin 4 ↪ L)
    (k l : Fin 4) :
    eval (Sum.elim s t) (of ![C.plumbVector q k, C.plumbVector q l]).det =
      (of ![C.markVector (fun p ↦ C.stratumCoord p + s p) t (C.plumbComponent q) (q k),
        C.markVector (fun p ↦ C.stratumCoord p + s p) t (C.plumbComponent q) (q l)]).det := by
  simp [det_fin_two, plumbVector_def, markVector_eq_eval_comp]

/-- **The cross ratios of the plumbing.** At the parameters `(s, t)`, the value at the quadruple
`q` is the quotient `projDiv` in `OnePoint ℂ` of the numerator `TreeCurve.plumbNum C q` by the
denominator `TreeCurve.plumbDen C q`, evaluated at `(s, t)`: `∞` where the denominator
vanishes. -/
def plumbCrossRatios (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (q : Fin 4 ↪ L) :
    OnePoint ℂ :=
  projDiv ↑(eval (Sum.elim s t) (C.plumbNum q)) ↑(eval (Sum.elim s t) (C.plumbDen q))

/-- The definition of the cross ratios of the plumbing. -/
theorem plumbCrossRatios_def (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (q : Fin 4 ↪ L) :
    C.plumbCrossRatios s t q =
      projDiv ↑(eval (Sum.elim s t) (C.plumbNum q)) ↑(eval (Sum.elim s t) (C.plumbDen q)) :=
  (rfl)

/-- **At gluing parameters `0` the cross ratios of the plumbing are those of the deformation
along the stratum**: for a parameter `s` along the stratum, the vectors of the marks on a
component span their projections onto it in the deformation, in the coordinate of the
component. -/
theorem plumbCrossRatios_eq_crossRatios_stratumDeform (s : C.Flag × Bool ⊕ L → ℂ)
    (hs : s ∈ C.stratumParams) : C.plumbCrossRatios s 0 = (C.stratumDeform s hs).crossRatios := by
  ext q
  obtain ⟨h01, h02, h12⟩ := C.pairwise_ne_pointToward_plumbComponent q
  set w := C.plumbComponent q
  set x : C.Flag × Bool ⊕ L → ℂ := fun p ↦ C.stratumCoord p + s p
  choose r hr c _ hm using fun k ↦ C.exists_markVector_zero_eq_smul x hs w (q k)
  have hfst (k : Fin 4) : (C.marking.specialPoint (r k)).1 = w := congrArg Sigma.fst (hr k)
  -- In the coordinate of `w`, the projection of the mark of `q k` in the deformation is at
  -- `x (r k)`.
  have hpt (k : Fin 4) :
      C.stratumChart w • (C.stratumDeform s hs).pointToward w (q k) = (x (r k) : OnePoint ℂ) := by
    rw [pointToward_stratumDeform s hs (hr k), ← hfst k, stratumChart_smul_stratumPoint]
  have hv (k : Fin 4) : C.markVector x 0 w (q k) ≠ 0 := C.markVector_zero_ne_zero x hs w (q k)
  have hmk (k : Fin 4) : equivProjectivization ℂ (x (r k) : OnePoint ℂ) =
      Projectivization.mk ℂ (C.markVector x 0 w (q k)) (hv k) := by
    rw [equivProjectivization_apply_coe, eq_comm, Projectivization.mk_eq_mk_iff']
    exact ⟨c k, (hm k).symm⟩
  have hne {k l : Fin 4} (h : C.pointToward w (q k) ≠ C.pointToward w (q l)) :
      (x (r k) : OnePoint ℂ) ≠ x (r l) := fun he ↦ h <| by
    have hrl := hs _ _ ((hfst k).trans (hfst l).symm) (OnePoint.coe_injective he)
    exact (congrArg Sigma.snd (hr k)).symm.trans
      (congrArg Sigma.snd ((congrArg _ hrl).trans (hr l)))
  have hA := crossRatio_eq_det (p := fun k ↦ (x (r k) : OnePoint ℂ)) hv hmk (hne h01) (hne h02)
    (hne h12)
  have hD (k l : Fin 4) (h : C.pointToward w (q k) ≠ C.pointToward w (q l)) :
      (C.stratumDeform s hs).pointToward w (q k) ≠ (C.stratumDeform s hs).pointToward w (q l) :=
    fun he ↦ hne h (by rw [← hpt, ← hpt, he])
  rw [crossRatios_eq_crossRatio (hD 0 1 h01) (hD 0 2 h02) (hD 1 2 h12),
    ← crossRatio_psl_smul (C.stratumChart w), hpt, hpt, hpt, hpt, hA, plumbCrossRatios_def,
    plumbNum_def, plumbDen_def, map_mul, map_mul]
  simp only [eval_det_plumbVector]
  -- The two sides differ only by the local abbreviations `w` and `x`.
  rfl

/-- **At `(0, 0)` the cross ratios of the plumbing are those of the tree**: there the vectors of
the marks on a component span their projections onto it, in the coordinate of the component. -/
theorem plumbCrossRatios_zero : C.plumbCrossRatios 0 0 = C.crossRatios := by
  simpa only [stratumDeform_zero] using
    C.plumbCrossRatios_eq_crossRatios_stratumDeform 0 C.zero_mem_stratumParams

/-- **The denominator of a finite cross ratio does not vanish near `(0, 0)`.** If the cross ratio
of the tree at the quadruple `q` is finite, the denominator `TreeCurve.plumbDen C q` of the
plumbing cross ratio does not vanish at `(0, 0)`, where the plumbing cross ratio is that of the
tree, so it does not vanish near `(0, 0)`. -/
theorem eventually_eval_plumbDen_ne_zero {q : Fin 4 ↪ L} (hq : C.crossRatios q ≠ ∞) :
    ∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0,
      eval (Sum.elim st.1 st.2) (C.plumbDen q) ≠ 0 := by
  have hc : Continuous fun st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) ↦
      eval (Sum.elim st.1 st.2) (C.plumbDen q) :=
    (MvPolynomial.continuous_eval _).comp Homeomorph.sumArrowHomeomorphProdArrow.symm.continuous
  refine hc.continuousAt.eventually_ne fun h0 ↦ hq ?_
  rw [Prod.fst_zero, Prod.snd_zero] at h0
  rw [← congrFun C.plumbCrossRatios_zero q, plumbCrossRatios_def, h0, coe_projDiv_coe_zero]

/-- The vectors of the marks at the parameters `st`. -/
private abbrev mv (st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ)) (v : C.V) (i : L) :
    Fin 2 → ℂ :=
  C.markVector (fun p ↦ C.stratumCoord p + st.1 p) st.2 v i

private theorem continuous_det_mv (v : C.V) (i j : L) :
    Continuous fun st ↦ (of ![C.mv st v i, C.mv st v j]).det := by
  have h (k : L) (a : Fin 2) : Continuous fun st ↦ C.mv st v k a :=
    (continuous_apply a).comp (C.continuous_markVector v k)
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
  exact ((h i 0).mul (h j 1)).sub ((h i 1).mul (h j 0))

private theorem mv_zero (v : C.V) (i : L) :
    C.mv 0 v i = C.markVector C.stratumCoord 0 v i := by
  simp only [mv, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, add_zero]

/-- Near `(0, 0)`, the vectors of the marks of `i` and `j` on `v` are independent where the
projections of the two marks onto `v` are distinct. -/
private theorem eventually_det_mv_ne_zero {v : C.V} {i j : L}
    (h : C.pointToward v i ≠ C.pointToward v j) :
    ∀ᶠ st in 𝓝 0, (of ![C.mv st v i, C.mv st v j]).det ≠ 0 := by
  refine (C.continuous_det_mv v i j).continuousAt.eventually_ne ?_
  rw [mv_zero, mv_zero]
  exact C.det_markVector_stratumCoord_zero_ne_zero h

/-- The conditions on the parameters under which the plumbing is computed. -/
private def Good (st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ)) : Prop :=
  st.1 ∈ C.stratumParams ∧ (∀ v i, C.mv st v i ≠ 0) ∧
    (∀ q : Fin 4 ↪ L, (of ![C.mv st (C.plumbComponent q) (q 0),
        C.mv st (C.plumbComponent q) (q 1)]).det ≠ 0 ∧
      (of ![C.mv st (C.plumbComponent q) (q 0), C.mv st (C.plumbComponent q) (q 2)]).det ≠ 0 ∧
      (of ![C.mv st (C.plumbComponent q) (q 1), C.mv st (C.plumbComponent q) (q 2)]).det ≠ 0) ∧
    ∀ i j, i ≠ j → (of ![C.mv st (C.marking.point i).1 i, C.mv st (C.marking.point i).1 j]).det ≠ 0

private theorem eventually_good : ∀ᶠ st in 𝓝 0, C.Good st := by
  have h1 : ∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0, st.1 ∈ C.stratumParams :=
    continuous_fst.tendsto (0 : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ))
      (by simpa using C.stratumParams_mem_nhds)
  refine h1.and
    ((eventually_all.2 fun v ↦ eventually_all.2 fun i ↦ C.eventually_markVector_ne_zero v i).and
    ((eventually_all.2 fun q ↦ ?_).and (eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_)))
  · obtain ⟨h01, h02, h12⟩ := C.pairwise_ne_pointToward_plumbComponent q
    exact (C.eventually_det_mv_ne_zero h01).and
      ((C.eventually_det_mv_ne_zero h02).and (C.eventually_det_mv_ne_zero h12))
  · by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ absurd hij h
    have hne := pointToward_ne_of_isBetween hij
      (SerreGraph.isBetween_left (C.isTree.nonempty_path (C.marking.point i).1
        (C.marking.point j).1))
    exact (C.eventually_det_mv_ne_zero hne).mono fun _ h _ ↦ h

/-- On good parameters, the points of the marks of `q 0`, `q 1`, `q 2` on `plumbComponent C q`
are pairwise distinct. -/
private theorem ofHomogeneous_mv_ne {st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ)}
    (h : C.Good st) (q : Fin 4 ↪ L) :
    ofHomogeneous (C.mv st (C.plumbComponent q) (q 0)) ≠
        ofHomogeneous (C.mv st (C.plumbComponent q) (q 1)) ∧
      ofHomogeneous (C.mv st (C.plumbComponent q) (q 0)) ≠
        ofHomogeneous (C.mv st (C.plumbComponent q) (q 2)) ∧
      ofHomogeneous (C.mv st (C.plumbComponent q) (q 1)) ≠
        ofHomogeneous (C.mv st (C.plumbComponent q) (q 2)) := by
  obtain ⟨-, hv, hq, -⟩ := h
  obtain ⟨h01, h02, h12⟩ := hq q
  exact ⟨(ofHomogeneous_eq_ofHomogeneous_iff (hv _ _) (hv _ _)).not.2 h01,
    (ofHomogeneous_eq_ofHomogeneous_iff (hv _ _) (hv _ _)).not.2 h02,
    (ofHomogeneous_eq_ofHomogeneous_iff (hv _ _) (hv _ _)).not.2 h12⟩

/-- On good parameters the plumbing cross ratio is the cross ratio of the points of the marks on
`plumbComponent`. -/
private theorem plumbCrossRatios_eq_crossRatio {st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ)}
    (h : C.Good st) (q : Fin 4 ↪ L) :
    C.plumbCrossRatios st.1 st.2 q =
      crossRatio (ofHomogeneous (C.mv st (C.plumbComponent q) (q 0)))
        (ofHomogeneous (C.mv st (C.plumbComponent q) (q 1)))
        (ofHomogeneous (C.mv st (C.plumbComponent q) (q 2)))
        (ofHomogeneous (C.mv st (C.plumbComponent q) (q 3))) := by
  obtain ⟨h01, h02, h12⟩ := C.ofHomogeneous_mv_ne h q
  rw [crossRatio_eq_det (p := fun k ↦ ofHomogeneous (C.mv st (C.plumbComponent q) (q k))) _
    (fun k ↦ equivProjectivization_ofHomogeneous (h.2.1 _ (q k))) h01 h02 h12,
    plumbCrossRatios_def, plumbNum_def, plumbDen_def, map_mul, map_mul]
  simp only [eval_det_plumbVector]

/-- Near good parameters, the plumbing cross ratios are continuous. -/
private theorem continuousAt_plumbCrossRatios {st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ)}
    (h : ∀ᶠ st' in 𝓝 st, C.Good st') (q : Fin 4 ↪ L) :
    ContinuousAt (fun st' : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) ↦
      C.plumbCrossRatios st'.1 st'.2 q) st := by
  have hst := h.self_of_nhds
  obtain ⟨h01, h02, h12⟩ := C.ofHomogeneous_mv_ne hst q
  set w := C.plumbComponent q
  have hpt : ContinuousAt (fun st' k ↦ ofHomogeneous (C.mv st' w (q k))) st :=
    continuousAt_pi.2 fun k ↦
      ContinuousAt.comp (f := fun st' ↦ C.mv st' w (q k))
        (continuousAt_ofHomogeneous (hst.2.1 w (q k)))
        (C.continuous_markVector w (q k)).continuousAt
  have hc := (continuousAt_crossRatio_of_pairwise_ne
    (p := fun k ↦ ofHomogeneous (C.mv st w (q k))) h01 h02 h12).comp hpt
  refine hc.congr ?_
  filter_upwards [h] with st' h'
  exact (C.plumbCrossRatios_eq_crossRatio h' q).symm

/-- Where the parameters are good and no gluing parameter vanishes, the plumbing cross ratios
are the cross ratios of a configuration. -/
private theorem plumbCrossRatios_mem_range {st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ)}
    (h : C.Good st) (ht : ∀ f, st.2 f ≠ 0) :
    C.plumbCrossRatios st.1 st.2 ∈ range (StableCurve.crossRatios (L := L)) := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty C.V)
  obtain ⟨-, hv, -, hij⟩ := id h
  -- The vectors of a mark on two components correspond under the transition matrix.
  have hT (v w : C.V) (i : L) := C.exists_markVector_eq_smul_mulVec
    (x := fun p ↦ C.stratumCoord p + st.1 p) ht v w i
  have hdetT (v w : C.V) := C.det_transitionMatrix_ne_zero
    (x := fun p ↦ C.stratumCoord p + st.1 p) ht v w
  have hinj : Function.Injective fun i ↦ ofHomogeneous (C.mv st w₀ i) := by
    intro i j hpij
    by_contra hne
    refine absurd ((ofHomogeneous_eq_ofHomogeneous_iff (hv w₀ i) (hv w₀ j)).1 hpij) ?_
    obtain ⟨a, ha, hai⟩ := hT w₀ (C.marking.point i).1 i
    obtain ⟨b, hb, hbj⟩ := hT w₀ (C.marking.point i).1 j
    simp only [mv]
    rw [hai, hbj, Matrix.det_of_smul_smul, Matrix.det_of_mulVec_mulVec, ← mul_assoc]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (hdetT _ _)) (hij i j hne)
  refine ⟨⟨_, hinj⟩, funext fun q ↦ ?_⟩
  rw [StableCurve.crossRatios_apply, C.plumbCrossRatios_eq_crossRatio h q]
  -- The points of the marks on `plumbComponent q` are the images of those on `w₀` under the
  -- transition matrix.
  set w := C.plumbComponent q
  obtain ⟨g, hgT⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (hdetT w w₀).isUnit
  have hg (i : L) : ofHomogeneous (C.mv st w i) = g • ofHomogeneous (C.mv st w₀ i) := by
    obtain ⟨c, hc, hci⟩ := hT w w₀ i
    rw [← ofHomogeneous_gl_smul g (hv w₀ i), Units.smul_def, hgT, Matrix.smul_eq_mulVec,
      show C.mv st w i = _ from hci, ofHomogeneous_smul_of_ne_zero hc]
  simp only [hg, crossRatio_gl_smul, Function.Embedding.coeFn_mk]

/-- **The plumbing cross ratios lie in the space of stable curves** near `(0, 0)`, for a stable
tree: they are limits of the cross ratios of configurations. -/
theorem eventually_plumbCrossRatios_mem_moduliSet (hC : C.IsStable) :
    ∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0,
      C.plumbCrossRatios st.1 st.2 ∈ moduliSet L := by
  filter_upwards [C.eventually_good.eventually_nhds] with st hst
  rw [moduliSet_def, mem_ofPred_eq]
  refine ⟨C.three_le_card_of_isStable hC, ?_⟩
  -- Approximate by parameters with no gluing parameter zero.
  have hD : Dense {st' : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) | ∀ f, st'.2 f ≠ 0} := by
    have h := (dense_univ (X := C.Flag × Bool ⊕ L → ℂ)).prod
      (dense_pi (ι := C.Flag) univ fun _ _ ↦ dense_compl_singleton (0 : ℂ))
    convert h using 1
    ext st'
    simp
  have : (𝓝[{st' : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) | ∀ f, st'.2 f ≠ 0}] st).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (hD st)
  have hlim : Tendsto (fun st' : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) ↦
      C.plumbCrossRatios st'.1 st'.2) (𝓝 st) (𝓝 (C.plumbCrossRatios st.1 st.2)) :=
    tendsto_pi_nhds.2 fun q ↦ (C.continuousAt_plumbCrossRatios hst q).tendsto
  refine mem_closure_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s :=
    {st' : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) | ∀ f, st'.2 f ≠ 0}))) ?_
  filter_upwards [nhdsWithin_le_nhds hst, self_mem_nhdsWithin] with st' hg hD'
  exact C.plumbCrossRatios_mem_range hg hD'

/-- **The cross ratios of a stable tree of spheres lie in the space of stable curves**: they are
the plumbing cross ratios at `(0, 0)`. -/
theorem crossRatios_mem_moduliSet (hC : C.IsStable) : C.crossRatios ∈ moduliSet L := by
  have h := (C.eventually_plumbCrossRatios_mem_moduliSet hC).self_of_nhds
  rwa [Prod.fst_zero, Prod.snd_zero, plumbCrossRatios_zero] at h

/-- **The point of the space of stable curves of a stable tree of spheres**: its cross
ratios. -/
def toModuli (hC : C.IsStable) : Moduli L :=
  ⟨C.crossRatios, C.crossRatios_mem_moduliSet hC⟩

/-- The coordinates of the point of a stable tree of spheres are its cross ratios. -/
@[simp]
theorem coe_toModuli (hC : C.IsStable) :
    (C.toModuli hC : (Fin 4 ↪ L) → OnePoint ℂ) = C.crossRatios :=
  (rfl)

/-- Isomorphic stable trees of spheres give the same point of the space of stable curves. -/
theorem toModuli_eq_of_iso {C' : TreeCurve L} (e : C.Iso C') (hC : C.IsStable)
    (hC' : C'.IsStable) : C.toModuli hC = C'.toModuli hC' :=
  Subtype.ext (crossRatios_eq_of_iso e)

/-- The point of the space of stable curves of the curve of a configuration is the cross-ratio
vector of the configuration. -/
@[simp]
theorem toModuli_ofConfig (p : L ↪ OnePoint ℂ) (hC : (ofConfig p).IsStable) :
    (ofConfig p).toModuli hC =
      ⟨StableCurve.crossRatios p,
        StableCurve.crossRatios_mem_moduliSet ((isStable_ofConfig_iff p).1 hC) p⟩ :=
  Subtype.ext (crossRatios_ofConfig p)

open scoped Classical in
/-- **The plumbing of a stable tree of spheres** with stratum parameters `s` and gluing
parameters `t`, one for each node: the point of the space of stable curves whose cross ratios
are `TreeCurve.plumbCrossRatios C s t`, for `(s, t)` near `0`
(`TreeCurve.eventually_coe_plumb`), and the point `C.toModuli hC` of the tree where
`TreeCurve.plumbCrossRatios C s t` is not in `moduliSet L`. -/
def plumb (hC : C.IsStable) (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) : Moduli L :=
  if h : C.plumbCrossRatios s t ∈ moduliSet L then ⟨_, h⟩
  else C.toModuli hC

open scoped Classical in
/-- The definition of the plumbing of a stable tree of spheres. -/
theorem plumb_def (hC : C.IsStable) (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) :
    C.plumb hC s t =
      if h : C.plumbCrossRatios s t ∈ moduliSet L then ⟨_, h⟩
      else C.toModuli hC :=
  (rfl)

/-- Near `(0, 0)` the cross ratios of the plumbing are `TreeCurve.plumbCrossRatios`. -/
theorem eventually_coe_plumb (hC : C.IsStable) :
    ∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0,
      (C.plumb hC st.1 st.2 : (Fin 4 ↪ L) → OnePoint ℂ) = C.plumbCrossRatios st.1 st.2 := by
  filter_upwards [C.eventually_plumbCrossRatios_mem_moduliSet hC] with st h
  simp [plumb_def, h]

/-- **At gluing parameters `0` the plumbing of a stable tree is the point of its deformation
along the stratum**, for every parameter `s` along the stratum. -/
theorem plumb_eq_toModuli_stratumDeform (hC : C.IsStable) (s : C.Flag × Bool ⊕ L → ℂ)
    (hs : s ∈ C.stratumParams) :
    C.plumb hC s 0 = (C.stratumDeform s hs).toModuli ((isStable_stratumDeform_iff s hs).2 hC) := by
  have h : C.plumbCrossRatios s 0 ∈ moduliSet L := by
    rw [C.plumbCrossRatios_eq_crossRatios_stratumDeform s hs]
    exact crossRatios_mem_moduliSet _ ((isStable_stratumDeform_iff s hs).2 hC)
  refine Subtype.ext ?_
  rw [plumb_def, dite_eq_left h, coe_toModuli]
  exact C.plumbCrossRatios_eq_crossRatios_stratumDeform s hs
/-- **The plumbing is continuous near `(0, 0)`**: on a neighbourhood of `0`, its cross ratios
are the quotients `TreeCurve.plumbCrossRatios` of polynomials in the parameters, which are
continuous there. -/
theorem eventually_continuousAt_plumb (hC : C.IsStable) :
    ∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0,
      ContinuousAt (fun st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) ↦ C.plumb hC st.1 st.2)
        st := by
  filter_upwards [C.eventually_good.eventually_nhds, (C.eventually_coe_plumb hC).eventually_nhds]
    with st hg hcoe
  refine IsInducing.subtypeVal.continuousAt_iff.2 (continuousAt_pi.2 fun q ↦ ?_)
  refine (C.continuousAt_plumbCrossRatios hg q).congr ?_
  filter_upwards [hcoe] with st' h
  exact (congrFun h q).symm

/-- **At `(0, 0)` the plumbing of a stable tree is its point** of the space of stable curves. -/
theorem plumb_zero (hC : C.IsStable) : C.plumb hC 0 0 = C.toModuli hC := by
  rw [C.plumb_eq_toModuli_stratumDeform hC 0 C.zero_mem_stratumParams]
  congr 1
  simp [stratumDeform_zero]

/-- **The cross ratios of the plumbing are rational in the parameters.** For each quadruple `q`
of labels there are polynomials `P` and `Q` in the parameters `(s, t)` such that, on a
neighbourhood of `0`, they do not vanish together and the cross ratio of `plumb C hC s t` at `q`
is their quotient `projDiv` in `OnePoint ℂ`, which is `∞` where `Q` vanishes; at `(0, 0)` this
quotient is `C.crossRatios q`. -/
theorem crossRatios_plumb (hC : C.IsStable) (q : Fin 4 ↪ L) :
    ∃ P Q : MvPolynomial ((C.Flag × Bool ⊕ L) ⊕ C.Flag) ℂ,
      (∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0,
        (eval (Sum.elim st.1 st.2) P ≠ 0 ∨ eval (Sum.elim st.1 st.2) Q ≠ 0) ∧
        (C.plumb hC st.1 st.2 : (Fin 4 ↪ L) → OnePoint ℂ) q =
          projDiv ↑(eval (Sum.elim st.1 st.2) P) ↑(eval (Sum.elim st.1 st.2) Q)) ∧
      projDiv ↑(eval (Sum.elim 0 0) P) ↑(eval (Sum.elim 0 0) Q) = C.crossRatios q := by
  refine ⟨C.plumbNum q, C.plumbDen q, ?_, by
    rw [← plumbCrossRatios_def, plumbCrossRatios_zero]⟩
  filter_upwards [C.eventually_coe_plumb hC, C.eventually_good] with st hcoe hg
  refine ⟨?_, by rw [hcoe, plumbCrossRatios_def]⟩
  -- If both vanished, the fourth point would be both the third and the first.
  obtain ⟨-, h02, h12⟩ := C.ofHomogeneous_mv_ne hg q
  obtain ⟨-, hv, hq, -⟩ := hg
  obtain ⟨h01, -, -⟩ := hq q
  set w := C.plumbComponent q
  have heq {k l : Fin 4} (h : (of ![C.mv st w (q k), C.mv st w (q l)]).det = 0) :
      ofHomogeneous (C.mv st w (q k)) = ofHomogeneous (C.mv st w (q l)) :=
    (ofHomogeneous_eq_ofHomogeneous_iff (hv w (q k)) (hv w (q l))).2 h
  simp only [plumbNum_def, plumbDen_def, map_mul, eval_det_plumbVector]
  by_contra! h
  obtain ⟨hP, hQ⟩ := h
  have h23 := heq ((mul_eq_zero.1 hQ).resolve_left h01)
  have h21 : (of ![C.mv st w (q 2), C.mv st w (q 1)]).det ≠ 0 := fun h ↦ h12 (heq h).symm
  exact h02 ((heq ((mul_eq_zero.1 hP).resolve_left h21)).trans h23.symm)

end Plumb

end TreeCurve

end SymplecticGeometry.StableCurve

end
