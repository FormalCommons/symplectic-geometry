/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Stratum
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Combinatorics.Quiver.Path.Weight
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Matrix.ContDiff
import TauCeti.Combinatorics.Quiver.Path.Weight
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo

/-!
# The plumbing matrices of a tree of spheres

This file writes the gluing of a tree of spheres `C : TreeCurve L` at its nodes by matrices, in
the coordinates along the stratum of `Smooth/Plumbing/Stratum.lean`, as in McDuff–Salamon's
Appendix D, and shows that these matrices are polynomial in all the parameters. The plumbing
itself, whose cross ratios are built from these matrices, is in
`Smooth/Plumbing/CrossRatio.lean`.

The first part works for any family `M` of 2×2 matrices on the branches of the Serre graph of
`C`, over a commutative ring, `M e` standing for a map from the coordinate of the target of `e`
to that of its source. The transition matrix `TreeCurve.transitionMatrix C M v w` is the weight
of the path in the tree from `v` to `w` for these matrices, and the vector
`TreeCurve.markVector C M m v i` of the mark of `i` on `v` is the transition matrix from the
component of the mark applied to homogeneous coordinates `m i` of the mark, so that a mark may sit
at `∞`. Both commute with ring homomorphisms (`TreeCurve.map_transitionMatrix`,
`TreeCurve.map_markVector`), a transition matrix splits at every component on its path
(`TreeCurve.transitionMatrix_eq_mul_of_isBetween`), and the vector of a mark on `v` involves only
the matrices of the branches on the path in the tree from `v` to the mark
(`TreeCurve.markVector_congr_of_crosses`). If the matrix of one branch on the paths to two marks
has rank one, their vectors are dependent (`TreeCurve.det_markVector_eq_zero_of_crosses`).
From a component `u` on the side of the source of a branch `e`, the transition matrix to the
target of `e` ends with `M e` (`TreeCurve.transitionMatrix_tgt_eq_mul_of_crosses`); from one on
the side of its target, the transition matrix to the source of `e` ends with the matrix of the
reverse of `e` (`TreeCurve.transitionMatrix_src_eq_mul_of_crosses`).
A morphism of Serre graphs into another tree of spheres that is injective on the branches leaving
each component carries the path in the tree between two components to the path between their
images (`TauCeti.SerreGraph.SpanningTree.mapPath_path_of_injective`), so the transition matrices
of the target between images are those of the source for the matrices read through the map
(`TreeCurve.transitionMatrix_mapV`), since pushing a path forward pulls its weight back
(`Prefunctor.weight_mapPath`).
When the branch matrices `M p` and the coordinates `m p` of the marks depend continuously on a
parameter `p`, so do the transition matrices and the vectors of the marks
(`TreeCurve.continuous_transitionMatrix`, `TreeCurve.continuous_markVector`); a vector of a
mark, or a determinant of two of them, that is nonzero at `p₀` stays nonzero near `p₀`
(`TreeCurve.eventually_markVector_ne_zero`, `TreeCurve.eventually_det_markVector_ne_zero`).
For fixed complex branch matrices, the vectors of the marks and their determinants are `C^n` in
a `C^n` family of coordinates of the marks (`TreeCurve.contDiff_markVector`,
`TreeCurve.contDiff_det_markVector`).

Over a field, a transition matrix has nonzero determinant as soon as the matrix of every branch
on its path does (`TreeCurve.det_transitionMatrix_ne_zero_of_crosses`), since its determinant is
the product of their determinants. When the matrices of a branch and of its reverse multiply to
a nonzero scalar `c f • 1` at their node `f`, the transition matrices compose along the tree up
to a nonzero scalar (`TreeCurve.exists_transitionMatrix_mul_transitionMatrix`). This is a case
of what holds path by path: it is enough that the product is a nonzero scalar for the branches
crossed by the path from `u` to `v`, with a scalar for each, for the transition matrices from
`u` to `v` and back to multiply to a nonzero scalar
(`TreeCurve.exists_transitionMatrix_mul_transitionMatrix_rev_of_crosses`, by induction along the
path), and for the transition matrix from `u` to `v` times that from `v` to any `w` to be a
nonzero multiple of that from `u` to `w`
(`TreeCurve.exists_transitionMatrix_mul_transitionMatrix_of_crosses`, splitting the three at the
median of `u`, `v` and `w`, `TauCeti.SerreGraph.IsTree.existsUnique_isBetween`). The
vectors of one mark on two components then differ by the transition matrix between them, up to a
nonzero scalar (`TreeCurve.exists_markVector_eq_smul_mulVec`). Across one branch `e` such
that `M e` times the matrix of its reverse is a nonzero scalar, vectors `w` and `w'` with
`M e *ᵥ w'` a nonzero multiple of `w` stay related, up to a nonzero scalar, after the
transition matrices from any component to the two ends of `e`
(`TreeCurve.exists_transitionMatrix_tgt_mulVec_eq_smul`), and
the transition matrix from the target of `e` to any component is, up to a nonzero scalar, the
matrix of the reverse of `e` times that from its source
(`TreeCurve.exists_transitionMatrix_tgt_eq_smul_mul`). When instead every branch matrix
has rank one, sending `u` to a nonzero multiple of `[u, y b] • y a`, for homogeneous coordinates
`y` of the special points with `a` the flag point of the branch and `b` that of its reverse,
induction along the path in the tree from `v` to the component of a mark
(`TauCeti.SerreGraph.crosses_induction`) shows that the vector of the mark on `v` is a nonzero
multiple of `y q`, for the special point `q` of `v` at the projection `C.pointToward v i` of the
mark (`TreeCurve.exists_markVector_eq_smul_pointToward`): each step
goes through the first branch `e` of the path (`TreeCurve.transitionMatrix_eq_mul_of_crosses`),
and `[y q, y b]` is nonzero since the projection onto the target of `e` is not the flag point of
the reverse of `e`.

The branch matrices of Möbius coordinates are one such family. For a 2×2 matrix `Z e` at each
branch `e` over the node `f`, the matrix of a coordinate of the source of `e` in which the node
sits at `0`, and gluing parameters `τ f`, the branch matrix
`TreeCurve.branchMatrix C Z τ e = Z e * !![0, τ f; 1, 0] * adjugate (Z e.rev)` is the matrix of
the Möbius map that identifies the points of coordinates `u` and `u'` with `u * u' = τ f`. Its
determinant is `-τ f * (det (Z e) * det (Z e.rev))` (`TreeCurve.det_branchMatrix`), its product
with the matrix of the reverse branch is `τ f * (det (Z e) * det (Z e.rev))` times the identity
(`TreeCurve.branchMatrix_mul_branchMatrix_rev`), a scalar that depends only on the node
(`TreeCurve.branchMatrix_mul_branchMatrix_rev_eq_smul_node`). For invertible `Z`, the branch
matrices thus tell which gluing parameters vanish
(`TreeCurve.setOf_ne_zero_eq_of_branchMatrix_eq`). The branch matrix does not change when
every `Z e` is composed with the dilation `!![c, 0; 0, 1]` and every `τ f` divided by `c ^ 2`
(`TreeCurve.branchMatrix_mul_dilation`). At `τ f = 0` it has rank one,
with image the line of `Z e *ᵥ ![0, 1]` (`TreeCurve.branchMatrix_mulVec_of_eq_zero`), so that the
rank-one induction above applies (`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`); it
needs only that the coordinates of each flag point be independent of those of the other special
points of its component, so two marks of one component may have dependent coordinates. There the
vectors of two marks with distinct projections onto a component are independent where the
special points at the projections have independent coordinates
(`TreeCurve.det_markVector_branchMatrix_zero_ne_zero`), so each is nonzero where all distinct
special points of a component have independent coordinates
(`TreeCurve.markVector_branchMatrix_zero_ne_zero`), a condition that is open in continuous
families of coordinates (`TreeCurve.eventually_eq_of_det_eq_zero`). Independence of the vectors
of two marks does not depend on the component when the matrices of a branch and of its reverse
multiply to a nonzero scalar (`TreeCurve.det_markVector_ne_zero_of_det_markVector_ne_zero`).
The branch matrices depend continuously on `(Z, τ)` (`TreeCurve.continuous_branchMatrix`). In
the coordinates `adjugate (Z e) *ᵥ v` at the two ends of its branch, the branch matrix of `e` is
`u' ↦ τ f / u'` (`TreeCurve.adjugate_mulVec_branchMatrix_mulVec`). So over a field, for
`τ f ≠ 0`, it sends `w'` to a nonzero multiple of `w` whenever the affine coordinates of `w` at
`e` and of `w'` at the reverse of `e` multiply to `τ f`
(`TreeCurve.exists_branchMatrix_mulVec_eq_smul`), the gluing `u * u' = τ f` of a node as in
Pardon's Appendix C.

The plumbing matrices are the case of affine coordinates `Z e = !![1, x (.inl e); 0, 1]`
(`TreeCurve.branchMatrix_eq_plumbingMatrix`, and
`TreeCurve.branchMatrix_affine_eq_plumbingMatrix` for the whole family), in which a vector `v`
has the coordinates `![v 0 - x a * v 1, v 1]` at a flag point `a`
(`Matrix.adjugate_affine_mulVec`), for positions `x p` of the special points and gluing
parameters `t f`, one for each node, with the marks at `![x i, 1]`. The plumbing matrix
`TreeCurve.plumbingMatrix C x t e` of a branch `e` over the node `f` is
`!![a, t f - a * b; 1, -b]`, with `a` the position of the flag point of `e` and `b` that of its
reverse: over a field, the matrix of `z ↦ a + t f / (z - b)`
(`TreeCurve.plumbingMatrix_mulVec_eq_smul`), of determinant `-t f`
(`TreeCurve.det_plumbingMatrix`), whose product with the matrix of the reverse branch is
`t f • 1` (`TreeCurve.plumbingMatrix_mul_plumbingMatrix_rev`); these, and the facts at `t f = 0`
below, follow from those of the branch matrices. So for nonzero gluing parameters
the general composition applies with `c = t`. For the positions `stratumCoord C p + s p` the
plumbing matrices, their transition matrices and the vectors of the marks are polynomial in
`(s, t)`: the evaluations at `(s, t)` of the same objects over
`MvPolynomial ((C.Flag × Bool ⊕ L) ⊕ C.Flag) ℂ` with the parameters as variables
(`TreeCurve.transitionMatrix_eq_map_eval`), at every `t`, `t f = 0` included.

A plumbing matrix has rank one when the gluing parameter of its node vanishes: it sends `u` to
`(u 0 - b * u 1) • ![a, 1]` (`TreeCurve.plumbingMatrix_mulVec_of_eq_zero`). So at gluing
parameters `0`, for positions distinct on each component, the vector of a mark on `v` is a nonzero
multiple of `![x q, 1]` (`TreeCurve.exists_markVector_zero_eq_smul`), and the vectors of two marks
with distinct projections onto `v` are independent (`TreeCurve.det_markVector_zero_ne_zero`), the
case of the branch matrices. At `(s, t) = (0, 0)` it
spans the line of `stratumChart C v • C.pointToward v i`
(`TreeCurve.mk_markVector_stratumCoord_zero`), and, the plumbing matrices being continuous in
`(s, t)` (`TreeCurve.continuous_plumbingMatrix`), it stays nonzero near `(0, 0)`
(`TreeCurve.eventually_markVector_plumbingMatrix_ne_zero`). There the vectors of two marks with
distinct projections onto `v` are independent
(`TreeCurve.det_markVector_stratumCoord_zero_ne_zero`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.transitionMatrix`,
  `SymplecticGeometry.StableCurve.TreeCurve.markVector`: the transition matrices and the vectors
  of the marks for any family of branch matrices.
* `SymplecticGeometry.StableCurve.TreeCurve.branchMatrix`: the branch matrices of Möbius
  coordinates.
* `SymplecticGeometry.StableCurve.TreeCurve.plumbingMatrix`: the plumbing matrices.
* `SymplecticGeometry.StableCurve.TreeCurve.stratumCoordPoly`: the positions of the moved special
  points as polynomials in the parameters.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.exists_transitionMatrix_mul_transitionMatrix`,
  `SymplecticGeometry.StableCurve.TreeCurve.exists_markVector_eq_smul_mulVec`: when a branch
  matrix times that of the reverse branch is a nonzero scalar, the transition matrices compose,
  and the vectors of a mark on two components correspond, up to nonzero scalars.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_markVector_eq_smul_pointToward`: for branch
  matrices of rank one, the vector of a mark spans the line of its projection.
* `SymplecticGeometry.StableCurve.TreeCurve.det_markVector_eq_zero_of_crosses`: the vectors of
  two marks beyond a branch of rank one are dependent.
* `SymplecticGeometry.StableCurve.TreeCurve.plumbingMatrix_eq_map_eval`,
  `SymplecticGeometry.StableCurve.TreeCurve.transitionMatrix_eq_map_eval`,
  `SymplecticGeometry.StableCurve.TreeCurve.markVector_eq_eval_comp`: for the plumbing matrices,
  the three are polynomial in the parameters.
* `SymplecticGeometry.StableCurve.TreeCurve.mk_markVector_stratumCoord_zero`,
  `SymplecticGeometry.StableCurve.TreeCurve.eventually_markVector_plumbingMatrix_ne_zero`: at
  `(s, t) = (0, 0)` the vector of a mark spans the line of its projection, and near `(0, 0)` it
  does not vanish.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], Appendix C,
  §C.1.
-/

public noncomputable section

open Set Filter Topology TauCeti NodalGluing OnePoint
open scoped MatrixGroups

namespace SymplecticGeometry.StableCurve

universe u

namespace TreeCurve

variable {L : Type u} (C : TreeCurve L)

/-! ### Transition matrices and vectors of the marks for any branch matrices -/

section Branch

open scoped Matrix

variable {R S : Type*} [CommRing R] [CommRing S]

/-- **The transition matrix between two components** for a family `M` of 2×2 matrices on the
branches of the Serre graph of `C`: the weight of the path in the tree from `v` to `w`, the
product of the matrices `M e` of its branches in order. When `M e` is the matrix of a map from
the coordinate of the target of `e` to that of its source, it is the matrix of the composite map,
from the coordinate of `w` to that of `v`. -/
def transitionMatrix (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) (v w : C.V) :
    Matrix (Fin 2) (Fin 2) R :=
  (C.isTree.spanningTree.path v w).weight
    fun {a b : (serreGraph C.data).V} (e : a ⟶ b) ↦ M e.val

/-- The definition of the transition matrix. -/
theorem transitionMatrix_def (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (v w : C.V) :
    C.transitionMatrix M v w = (C.isTree.spanningTree.path v w).weight
      fun {a b : (serreGraph C.data).V} (e : a ⟶ b) ↦ M e.val :=
  (rfl)

/-- The transition matrix from a component to itself is the identity. -/
@[simp]
theorem transitionMatrix_self (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (v : C.V) : C.transitionMatrix M v v = 1 := by
  rw [transitionMatrix_def]
  exact (congrArg _ (SerreGraph.SpanningTree.path_self _ _)).trans (Quiver.Path.weight_nil _ _)

/-- The transition matrix across one branch, from its target to its source, is the matrix of
that branch. -/
theorem transitionMatrix_src_tgt (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (e : (serreGraph C.data).E) :
    C.transitionMatrix M ((serreGraph C.data).src e) ((serreGraph C.data).tgt e) = M e := by
  refine (C.transitionMatrix_def M _ _).trans ?_
  rw [SerreGraph.SpanningTree.path_src_tgt _ (by simp), Quiver.Path.weight_toPath,
    SerreGraph.dart_val]

/-- The transition matrix across one branch, from its source to its target, is the matrix of the
reverse branch. -/
theorem transitionMatrix_tgt_src (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (e : (serreGraph C.data).E) :
    C.transitionMatrix M ((serreGraph C.data).tgt e) ((serreGraph C.data).src e) =
      M ((serreGraph C.data).rev e) := by
  simpa using C.transitionMatrix_src_tgt M ((serreGraph C.data).rev e)

/-- **The transition matrix starts with a branch on the path.** If the branch `e` is crossed from
its source to `w`, the transition matrix from the source of `e` to `w` is the matrix of `e` times
the transition matrix from the target of `e` to `w`. -/
theorem transitionMatrix_eq_mul_of_crosses
    (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) {w : C.V}
    {e : (serreGraph C.data).E}
    (he : (serreGraph C.data).Crosses ((serreGraph C.data).src e) w e) :
    C.transitionMatrix M ((serreGraph C.data).src e) w =
      M e * C.transitionMatrix M ((serreGraph C.data).tgt e) w := by
  refine (C.transitionMatrix_def M _ _).trans ((congrArg _ (C.isTree.path_eq_comp_of_crosses
    ((serreGraph C.data).dart e) (by simpa using he))).trans ?_)
  refine (Quiver.Path.weight_comp _ _ _).trans
    (congrArg₂ (· * ·) ?_ (C.transitionMatrix_def M _ _).symm)
  exact (Quiver.Path.weight_toPath _ _).trans (by rw [SerreGraph.dart_val])

/-- **The transition matrix splits at a component on the path.** If `u` lies between `v` and `w`
in the tree, the transition matrix from `v` to `w` is the transition matrix from `v` to `u` times
that from `u` to `w`. -/
theorem transitionMatrix_eq_mul_of_isBetween
    (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) {u v w : C.V}
    (h : (serreGraph C.data).IsBetween v u w) :
    C.transitionMatrix M v w = C.transitionMatrix M v u * C.transitionMatrix M u w := by
  refine (C.transitionMatrix_def M _ _).trans ((congrArg _
    (C.isTree.path_eq_comp_of_isBetween h)).trans ((Quiver.Path.weight_comp _ _ _).trans ?_))
  rw [transitionMatrix_def, transitionMatrix_def]

/-- **The transition matrix to the far end of a branch.** If the branch `e` is crossed from `u`
to its target, the transition matrix from `u` to the target of `e` is that from `u` to the source
of `e` times the matrix of `e`. -/
theorem transitionMatrix_tgt_eq_mul_of_crosses
    (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) {u : C.V}
    {e : (serreGraph C.data).E}
    (he : (serreGraph C.data).Crosses u ((serreGraph C.data).tgt e) e) :
    C.transitionMatrix M u ((serreGraph C.data).tgt e) =
      C.transitionMatrix M u ((serreGraph C.data).src e) * M e := by
  rw [C.transitionMatrix_eq_mul_of_isBetween M he.isBetween_src, transitionMatrix_src_tgt]

/-- **The transition matrix to the source of a branch, from the side of its target.** If the
branch `e` is crossed from its source to `u`, the transition matrix from `u` to the source of
`e` is that from `u` to the target of `e` times the matrix of the reverse of `e`. -/
theorem transitionMatrix_src_eq_mul_of_crosses
    (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) {u : C.V}
    {e : (serreGraph C.data).E}
    (he : (serreGraph C.data).Crosses ((serreGraph C.data).src e) u e) :
    C.transitionMatrix M u ((serreGraph C.data).src e) =
      C.transitionMatrix M u ((serreGraph C.data).tgt e) * M ((serreGraph C.data).rev e) := by
  rw [C.transitionMatrix_eq_mul_of_isBetween M he.isBetween_tgt.symm, transitionMatrix_tgt_src]

/-- **The transition matrices along a map of trees.** Let `f` be a
morphism from the Serre graph of `C` to that of another tree of spheres `C'`, injective on the
branches with a common source, and `M'` matrices on the branches of `C'`. For all components `u`
and `w` of `C`, the transition matrix of `C'` for `M'` from `f u` to `f w` is the transition
matrix of `C` from `u` to `w` for the matrices `M' (f p)` on the branches `p` of `C`: the path
from `f u` to `f w` is the image of the path from `u` to `w`. -/
theorem transitionMatrix_mapV {L' : Type*} {C' : TreeCurve L'}
    (f : (serreGraph C.data).Hom (serreGraph C'.data))
    (hf : ∀ e e' : (serreGraph C.data).E, (serreGraph C.data).src e = (serreGraph C.data).src e' →
      f.mapE e = f.mapE e' → e = e')
    (M' : (serreGraph C'.data).E → Matrix (Fin 2) (Fin 2) R) (u w : C.V) :
    C'.transitionMatrix M' (f.mapV u) (f.mapV w) = C.transitionMatrix (M' ∘ f.mapE) u w := by
  rw [transitionMatrix_def, transitionMatrix_def, ← SerreGraph.Hom.toPrefunctor_obj,
    ← SerreGraph.Hom.toPrefunctor_obj,
    ← SerreGraph.SpanningTree.mapPath_path_of_injective C.isTree.spanningTree f
      C'.isTree.spanningTree (by simp) hf,
    Prefunctor.weight_mapPath]
  simp only [SerreGraph.Hom.toPrefunctor_map_val, Function.comp_apply]

/-- A ring homomorphism carries the transition matrix to the transition matrix of the images of
the branch matrices. -/
theorem map_transitionMatrix (φ : R →+* S) (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (v w : C.V) :
    φ.mapMatrix (C.transitionMatrix M v w) =
      C.transitionMatrix (fun e ↦ φ.mapMatrix (M e)) v w := by
  rw [transitionMatrix_def, transitionMatrix_def]
  exact Quiver.Path.map_weight φ.mapMatrix _ _

/-- The determinant of the transition matrix is the product, along the path in the tree, of the
determinants of the matrices of its branches. -/
theorem det_transitionMatrix (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (v w : C.V) :
    (C.transitionMatrix M v w).det = (C.isTree.spanningTree.path v w).weight
      fun {a b : (serreGraph C.data).V} (e : a ⟶ b) ↦ (M e.val).det := by
  rw [transitionMatrix_def, ← Matrix.coe_detMonoidHom]
  exact Quiver.Path.map_weight _ _ _

/-- **The vector of a mark on a component** for branch matrices `M` and homogeneous coordinates
`m i` of each mark in the coordinate of its own component: `m i` carried to the coordinate of the
component `v` by the transition matrix. -/
def markVector (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) (m : L → Fin 2 → R)
    (v : C.V) (i : L) : Fin 2 → R :=
  C.transitionMatrix M v (C.marking.point i).1 *ᵥ m i

/-- The definition of the vector of a mark. -/
theorem markVector_def (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (m : L → Fin 2 → R) (v : C.V) (i : L) :
    C.markVector M m v i = C.transitionMatrix M v (C.marking.point i).1 *ᵥ m i :=
  (rfl)

/-- The vectors of the marks of a tree with other marks on the components of `C` are computed
with the transition matrices of `C`. -/
theorem markVector_withMarking {L' : Type*} (mk : Marking C.data L')
    (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) (m : L' → Fin 2 → R) (v : C.V)
    (i : L') :
    (C.withMarking mk).markVector M m v i = C.transitionMatrix M v (mk.point i).1 *ᵥ m i :=
  (rfl)

/-- On the component of the mark, its vector is its homogeneous coordinates `m i`. -/
@[simp]
theorem markVector_fst (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (m : L → Fin 2 → R) (i : L) : C.markVector M m (C.marking.point i).1 i = m i := by
  rw [markVector_def, transitionMatrix_self, Matrix.one_mulVec]

/-- If the branch `e` is crossed from its source to the component of the mark of `i`, the vector
of the mark on the source of `e` is the matrix of `e` applied to its vector on the target of
`e`. -/
theorem markVector_eq_mulVec_of_crosses (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (m : L → Fin 2 → R) {i : L} {e : (serreGraph C.data).E}
    (he : (serreGraph C.data).Crosses ((serreGraph C.data).src e) (C.marking.point i).1 e) :
    C.markVector M m ((serreGraph C.data).src e) i =
      M e *ᵥ C.markVector M m ((serreGraph C.data).tgt e) i := by
  refine (C.markVector_def M m _ i).trans ?_
  rw [C.transitionMatrix_eq_mul_of_crosses M he, ← Matrix.mulVec_mulVec]
  exact congrArg _ (C.markVector_def M m _ i).symm

/-- **The vector of a mark beyond a branch of rank one.** If the matrix of `e` sends every vector
to a multiple of `a`, and `e` lies on the path in the tree from `v` to the component of the mark
of `i`, the vector of that mark on `v` is a multiple of the image of `a` under the transition
matrix from `v` to the source of `e`. -/
theorem exists_markVector_eq_smul_of_crosses
    {M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R} (m : L → Fin 2 → R) {v : C.V} {i : L}
    {e : (serreGraph C.data).E} {a : Fin 2 → R} (hM : ∀ u, ∃ c : R, M e *ᵥ u = c • a)
    (he : (serreGraph C.data).Crosses v (C.marking.point i).1 e) :
    ∃ c : R, C.markVector M m v i =
      c • (C.transitionMatrix M v ((serreGraph C.data).src e) *ᵥ a) := by
  rw [markVector_def, C.transitionMatrix_eq_mul_of_isBetween M he.isBetween_src,
    C.transitionMatrix_eq_mul_of_crosses M he.crosses_src, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  obtain ⟨c, hc⟩ := hM (C.transitionMatrix M ((serreGraph C.data).tgt e) (C.marking.point i).1 *ᵥ
    m i)
  exact ⟨c, by rw [hc, Matrix.mulVec_smul]⟩

/-- **Two marks beyond a branch of rank one have dependent vectors.** If the matrix of `e` sends
every vector to a multiple of one vector, and `e` lies on the paths in the tree from `v` to the
components of the marks of `i` and `j`, the vectors of the two marks on `v` have determinant
`0`. -/
theorem det_markVector_eq_zero_of_crosses
    {M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R} (m : L → Fin 2 → R) {v : C.V}
    {i j : L} {e : (serreGraph C.data).E} {a : Fin 2 → R} (hM : ∀ u, ∃ c : R, M e *ᵥ u = c • a)
    (hi : (serreGraph C.data).Crosses v (C.marking.point i).1 e)
    (hj : (serreGraph C.data).Crosses v (C.marking.point j).1 e) :
    (Matrix.of ![C.markVector M m v i, C.markVector M m v j]).det = 0 := by
  obtain ⟨a, ha⟩ := C.exists_markVector_eq_smul_of_crosses m hM hi
  obtain ⟨b, hb⟩ := C.exists_markVector_eq_smul_of_crosses m hM hj
  rw [ha, hb, Matrix.det_of_smul_smul, Matrix.det_of_self, mul_zero]

/-- **The vector of a mark depends only on the matrices of the branches along its path.** If `M`
and `M'` agree at every branch on the path in the tree from `v` to the component of the mark of
`i`, the vectors of that mark on `v` for `M` and for `M'` are equal. -/
theorem markVector_congr_of_crosses {M M' : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R}
    (m : L → Fin 2 → R) {v : C.V} {i : L}
    (h : ∀ e, (serreGraph C.data).Crosses v (C.marking.point i).1 e → M e = M' e) :
    C.markVector M m v i = C.markVector M' m v i := by
  refine SerreGraph.crosses_induction (C.isTree.nonempty_path v (C.marking.point i).1)
    (by rw [markVector_fst, markVector_fst]) fun e he ih ↦ ?_
  rw [C.markVector_eq_mulVec_of_crosses M m he.crosses_src,
    C.markVector_eq_mulVec_of_crosses M' m he.crosses_src, h e he, ih]

/-- A ring homomorphism carries the vector of a mark to the vector of the mark for the images of
the branch matrices and of the homogeneous coordinates of the marks. -/
theorem map_markVector (φ : R →+* S) (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (m : L → Fin 2 → R) (v : C.V) (i : L) :
    φ ∘ C.markVector M m v i = C.markVector (fun e ↦ φ.mapMatrix (M e)) (fun j ↦ φ ∘ m j) v i := by
  ext j
  rw [Function.comp_apply, markVector_def, RingHom.map_mulVec, markVector_def,
    ← RingHom.mapMatrix_apply, map_transitionMatrix]

end Branch

/-! ### Continuous families of branch matrices -/

section Continuity

open scoped Matrix

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {P : Type*}
  [TopologicalSpace P] {M : P → (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R}
  {m : P → L → Fin 2 → R}

/-- **Transition matrices depend continuously on continuous branch matrices.** -/
theorem continuous_transitionMatrix (hM : Continuous M) (v w : C.V) :
    Continuous fun p ↦ C.transitionMatrix (M p) v w := by
  simp only [transitionMatrix_def]
  exact Quiver.Path.continuous_weight
    (fun {a b : (serreGraph C.data).V} (e : a ⟶ b) ↦ (continuous_apply e.val).comp hM) _

/-- **The vectors of the marks depend continuously on continuous branch matrices and homogeneous
coordinates of the marks.** -/
theorem continuous_markVector (hM : Continuous M) (hm : Continuous m) (v : C.V) (i : L) :
    Continuous fun p ↦ C.markVector (M p) (m p) v i := by
  simp only [markVector_def]
  exact (C.continuous_transitionMatrix hM v _).matrix_mulVec ((continuous_apply i).comp hm)

/-- The determinant of the vectors of two marks depends continuously on continuous branch
matrices and homogeneous coordinates of the marks. -/
theorem continuous_det_markVector (hM : Continuous M) (hm : Continuous m) (v : C.V) (i j : L) :
    Continuous fun p ↦
      (Matrix.of ![C.markVector (M p) (m p) v i, C.markVector (M p) (m p) v j]).det := by
  refine Continuous.matrix_det (continuous_matrix fun a b ↦ ?_)
  fin_cases a <;> exact (continuous_apply b).comp (C.continuous_markVector hM hm v _)

/-- Where the determinant of the vectors of two marks is nonzero at `p₀`, it is nonzero near
`p₀`, for continuous branch matrices and homogeneous coordinates of the marks. -/
theorem eventually_det_markVector_ne_zero [T1Space R] (hM : Continuous M) (hm : Continuous m)
    {v : C.V} {i j : L} {p₀ : P}
    (h : (Matrix.of ![C.markVector (M p₀) (m p₀) v i, C.markVector (M p₀) (m p₀) v j]).det ≠ 0) :
    ∀ᶠ p in 𝓝 p₀,
      (Matrix.of ![C.markVector (M p) (m p) v i, C.markVector (M p) (m p) v j]).det ≠ 0 :=
  (C.continuous_det_markVector hM hm v i j).continuousAt.eventually_ne h

/-- Where the vector of a mark is nonzero at `p₀`, it is nonzero near `p₀`, for continuous
branch matrices and homogeneous coordinates of the marks. -/
theorem eventually_markVector_ne_zero [T1Space R] (hM : Continuous M) (hm : Continuous m)
    {v : C.V} {i : L} {p₀ : P} (h : C.markVector (M p₀) (m p₀) v i ≠ 0) :
    ∀ᶠ p in 𝓝 p₀, C.markVector (M p) (m p) v i ≠ 0 :=
  (C.continuous_markVector hM hm v i).continuousAt.eventually_ne h

end Continuity

/-! ### Smooth families of homogeneous coordinates of the marks -/

section ContDiff

-- `Matrix.mulVec` is smooth for the elementwise norm on matrices.
open scoped Matrix.Norms.Elementwise

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {n : WithTop ℕ∞}
  (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) {m : E → L → Fin 2 → ℂ}

/-- **The vectors of the marks are smooth in their coordinates.** For fixed branch matrices `M`,
the vector of a mark on a component is `C^n` in a family `m` of homogeneous coordinates of the
marks that is `C^n` at every mark. -/
theorem contDiff_markVector (hm : ∀ i, ContDiff 𝕜 n fun x ↦ m x i) (v : C.V) (i : L) :
    ContDiff 𝕜 n fun x ↦ C.markVector M (m x) v i := by
  simp only [markVector_def]
  exact contDiff_const.matrix_mulVec (hm _)

/-- For fixed branch matrices `M`, the determinant of the vectors of two marks on a component is
`C^n` in a family `m` of homogeneous coordinates of the marks that is `C^n` at every mark. -/
theorem contDiff_det_markVector (hm : ∀ i, ContDiff 𝕜 n fun x ↦ m x i) (v : C.V) (i j : L) :
    ContDiff 𝕜 n fun x ↦
      (Matrix.of ![C.markVector M (m x) v i, C.markVector M (m x) v j]).det := by
  have hi := C.contDiff_markVector M hm v i
  have hj := C.contDiff_markVector M hm v j
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  fun_prop

end ContDiff

/-! ### Branch matrices that compose up to scalars -/

section Field

open scoped Matrix

variable {K : Type*} [Field K] {M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K}
  {c : C.Flag → K}

/-- **The determinant along a path.** If the matrix of every branch on the path in the tree from
`v` to `w` has nonzero determinant, so does the transition matrix from `v` to `w`. -/
theorem det_transitionMatrix_ne_zero_of_crosses {v w : C.V}
    (hM : ∀ e, (serreGraph C.data).Crosses v w e → (M e).det ≠ 0) :
    (C.transitionMatrix M v w).det ≠ 0 := by
  -- The determinant is the product over the darts of the path in the tree, which are the
  -- branches crossed from `v` to `w`.
  rw [det_transitionMatrix]
  refine (SerreGraph.Path.weight_eq_prod_map_darts _ (fun e ↦ (M e).det) _).trans_ne
    (List.prod_ne_zero fun h ↦ ?_)
  obtain ⟨e, he, h0⟩ := List.mem_map.1 h
  exact hM e ((C.isTree.isAcyclic.crosses_iff_mem_darts
    (C.isTree.spanningTree.isReduced_path v w)).2 he) h0

/-- If every branch matrix has nonzero determinant, so do the transition matrices. -/
theorem det_transitionMatrix_ne_zero (hM : ∀ e, (M e).det ≠ 0) (v w : C.V) :
    (C.transitionMatrix M v w).det ≠ 0 :=
  C.det_transitionMatrix_ne_zero_of_crosses fun e _ ↦ hM e

/-- **The transition matrices there and back along a path.** If, for every branch `e` crossed by
the path in the tree from `u` to `w`, the matrices of `e` and of its reverse multiply to a nonzero
multiple of the identity, then so do the transition matrices from `u` to `w` and from `w` to
`u`. -/
theorem exists_transitionMatrix_mul_transitionMatrix_rev_of_crosses {u w : C.V}
    (hM : ∀ e, (serreGraph C.data).Crosses u w e →
      ∃ a : K, a ≠ 0 ∧ M e * M ((serreGraph C.data).rev e) = a • 1) :
    ∃ a : K, a ≠ 0 ∧ C.transitionMatrix M u w * C.transitionMatrix M w u = a • 1 := by
  refine SerreGraph.crosses_induction (motive := fun v ↦ ∃ a : K, a ≠ 0 ∧
      C.transitionMatrix M v w * C.transitionMatrix M w v = a • 1)
    (C.isTree.nonempty_path u w) ⟨1, one_ne_zero, by simp⟩ ?_
  rintro e he ⟨a, ha, hae⟩
  have hew : (serreGraph C.data).Crosses ((serreGraph C.data).src e) w e := he.crosses_src
  obtain ⟨b, hb, hbe⟩ := hM e he
  refine ⟨b * a, mul_ne_zero hb ha, ?_⟩
  rw [C.transitionMatrix_eq_mul_of_crosses _ hew, C.transitionMatrix_src_eq_mul_of_crosses _ hew]
  calc _ = M e * (C.transitionMatrix M ((serreGraph C.data).tgt e) w *
          C.transitionMatrix M w ((serreGraph C.data).tgt e)) * M ((serreGraph C.data).rev e) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hae, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hbe, smul_smul, mul_comm]

/-- **The transition matrices compose up to a nonzero scalar past a path.** If, for every branch
`e` crossed by the path in the tree from `u` to `v`, the matrices of `e` and of its reverse
multiply to a nonzero multiple of the identity, then for every component `w` the transition
matrix from `u` to `v` times that from `v` to `w` is a nonzero multiple of that from `u` to
`w`. -/
theorem exists_transitionMatrix_mul_transitionMatrix_of_crosses {u v : C.V}
    (hM : ∀ e, (serreGraph C.data).Crosses u v e →
      ∃ a : K, a ≠ 0 ∧ M e * M ((serreGraph C.data).rev e) = a • 1) (w : C.V) :
    ∃ a : K, a ≠ 0 ∧
      C.transitionMatrix M u v * C.transitionMatrix M v w = a • C.transitionMatrix M u w := by
  -- Split all three at the median `m` of `u`, `v` and `w`, which lies on the path from `u` to
  -- `v`.
  obtain ⟨m, ⟨hum, hvm, huw⟩, -⟩ := C.isTree.existsUnique_isBetween u v w
  obtain ⟨a, ha, hmv⟩ := C.exists_transitionMatrix_mul_transitionMatrix_rev_of_crosses
    (u := m) (w := v) fun e he ↦ hM e (hum.crosses_of_crosses_right he)
  refine ⟨a, ha, ?_⟩
  rw [C.transitionMatrix_eq_mul_of_isBetween _ hum, C.transitionMatrix_eq_mul_of_isBetween _ hvm,
    C.transitionMatrix_eq_mul_of_isBetween _ huw, Matrix.mul_assoc, ← Matrix.mul_assoc
    (C.transitionMatrix M m v), hmv, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

/-- If the matrices of a branch and of its reverse multiply to a nonzero scalar `c f` at their
node `f`, every branch matrix has nonzero determinant. -/
theorem det_ne_zero_of_mul_rev_eq_smul (hc : ∀ f, c f ≠ 0)
    (hM : ∀ e, M e * M ((serreGraph C.data).rev e) = c e.1 • 1) (e : (serreGraph C.data).E) :
    (M e).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (hM e)
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
  exact pow_ne_zero _ (hc e.1) this.symm

/-- **The transition matrices compose along the tree up to a nonzero scalar**, when the matrices
of a branch and of its reverse multiply to a nonzero scalar `c f` at their node `f`. The scalar
cannot be dropped in general: for the plumbing matrices, `c f` is the gluing parameter. -/
theorem exists_transitionMatrix_mul_transitionMatrix (hc : ∀ f, c f ≠ 0)
    (hM : ∀ e, M e * M ((serreGraph C.data).rev e) = c e.1 • 1) (u v w : C.V) :
    ∃ a : K, a ≠ 0 ∧
      C.transitionMatrix M u v * C.transitionMatrix M v w = a • C.transitionMatrix M u w :=
  C.exists_transitionMatrix_mul_transitionMatrix_of_crosses (fun e _ ↦ ⟨c e.1, hc e.1, hM e⟩) w

/-- **The vectors of a mark on two components differ by the transition matrix** between them, up
to a nonzero scalar, when the matrices of a branch and of its reverse multiply to a nonzero scalar
at their node. -/
theorem exists_markVector_eq_smul_mulVec (hc : ∀ f, c f ≠ 0)
    (hM : ∀ e, M e * M ((serreGraph C.data).rev e) = c e.1 • 1) (m : L → Fin 2 → K)
    (v w : C.V) (i : L) :
    ∃ a : K, a ≠ 0 ∧
      C.markVector M m v i = a • (C.transitionMatrix M v w *ᵥ C.markVector M m w i) := by
  obtain ⟨a, ha, h⟩ := C.exists_transitionMatrix_mul_transitionMatrix hc hM v w
    (C.marking.point i).1
  refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
  rw [markVector_def, markVector_def, Matrix.mulVec_mulVec, h, Matrix.smul_mulVec,
    smul_smul, inv_mul_cancel₀ ha, one_smul]

/-- **Independence of the vectors of two marks does not depend on the component**, when the
matrices of a branch and of its reverse multiply to a nonzero scalar at their node: if the
vectors of the marks of `i` and `j` on `w` are independent, so are their vectors on `v`. -/
theorem det_markVector_ne_zero_of_det_markVector_ne_zero (hc : ∀ f, c f ≠ 0)
    (hM : ∀ e, M e * M ((serreGraph C.data).rev e) = c e.1 • 1) (m : L → Fin 2 → K)
    (v : C.V) {w : C.V} {i j : L}
    (h : (Matrix.of ![C.markVector M m w i, C.markVector M m w j]).det ≠ 0) :
    (Matrix.of ![C.markVector M m v i, C.markVector M m v j]).det ≠ 0 := by
  obtain ⟨a, ha, hai⟩ := C.exists_markVector_eq_smul_mulVec hc hM m v w i
  obtain ⟨b, hb, hbj⟩ := C.exists_markVector_eq_smul_mulVec hc hM m v w j
  rw [hai, hbj, Matrix.det_of_smul_smul, Matrix.det_of_mulVec_mulVec, ← mul_assoc]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb)
    (C.det_transitionMatrix_ne_zero (C.det_ne_zero_of_mul_rev_eq_smul hc hM) v w)) h

/-- **Vectors related across a branch stay related after transition.** Let `e` be a branch,
`M e *ᵥ w' = c • w` with `c ≠ 0`, and let the matrix of `e` times that of its reverse be `k • 1`
with `k ≠ 0`. Then for every component `u`, the transition matrix from `u` to the target
of `e` applied to `w'` is a nonzero multiple of the transition matrix from `u` to the source of
`e` applied to `w`. -/
theorem exists_transitionMatrix_tgt_mulVec_eq_smul {e : (serreGraph C.data).E}
    {w w' : Fin 2 → K} {c k : K} (hc : c ≠ 0) (hk : k ≠ 0) (hw : M e *ᵥ w' = c • w)
    (hM : M e * M ((serreGraph C.data).rev e) = k • 1) (u : C.V) :
    ∃ d : K, d ≠ 0 ∧ C.transitionMatrix M u ((serreGraph C.data).tgt e) *ᵥ w' =
      d • (C.transitionMatrix M u ((serreGraph C.data).src e) *ᵥ w) := by
  replace hM := (Matrix.mul_eq_smul_one_comm (mem_nonZeroDivisors_of_ne_zero hk)).1 hM
  rcases C.isTree.crosses_src_or_crosses_tgt e u with he | he
  · -- `u` is on the side of the target of `e`: go back across `e` by its reverse.
    have hw' : w = c⁻¹ • (M e *ᵥ w') := by rw [hw, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hck : c⁻¹ * k ≠ 0 := mul_ne_zero (inv_ne_zero hc) hk
    refine ⟨(c⁻¹ * k)⁻¹, inv_ne_zero hck, ?_⟩
    rw [C.transitionMatrix_src_eq_mul_of_crosses M he, hw', Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, hM, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mulVec, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hck, one_smul]
  · -- `u` is on the side of the source of `e`: go on across `e`.
    refine ⟨c, hc, ?_⟩
    rw [C.transitionMatrix_tgt_eq_mul_of_crosses M he, ← Matrix.mulVec_mulVec, hw,
      Matrix.mulVec_smul]

/-- **Transition matrices from the two ends of a branch.** If the matrix of the branch `e` times
that of its reverse is `k • 1` with `k ≠ 0`, then for every component `p` the transition
matrix from the target of `e` to `p` is a nonzero multiple of the matrix of the reverse of `e`
times the transition matrix from the source of `e` to `p`. -/
theorem exists_transitionMatrix_tgt_eq_smul_mul {e : (serreGraph C.data).E} {k : K}
    (hk : k ≠ 0) (hM : M e * M ((serreGraph C.data).rev e) = k • 1) (p : C.V) :
    ∃ d : K, d ≠ 0 ∧ C.transitionMatrix M ((serreGraph C.data).tgt e) p =
      d • (M ((serreGraph C.data).rev e) * C.transitionMatrix M ((serreGraph C.data).src e) p) := by
  replace hM := (Matrix.mul_eq_smul_one_comm (mem_nonZeroDivisors_of_ne_zero hk)).1 hM
  rcases C.isTree.crosses_src_or_crosses_tgt e p with he | he
  · -- `p` is on the side of the target of `e`.
    refine ⟨k⁻¹, inv_ne_zero hk, ?_⟩
    rw [C.transitionMatrix_eq_mul_of_crosses M he, ← Matrix.mul_assoc, hM, Matrix.smul_mul,
      Matrix.one_mul, smul_smul, inv_mul_cancel₀ hk, one_smul]
  · -- `p` is on the side of the source of `e`.
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul, C.transitionMatrix_eq_mul_of_isBetween M he.isBetween_src.symm,
      transitionMatrix_tgt_src]

end Field

/-! ### Branch matrices of rank one -/

section RankOne

variable {K : Type*} [Field K]

/-- **The vectors of the marks for branch matrices of rank one.** Let `y p` be homogeneous
coordinates of each special point `p` in the coordinate of its component, such that the
coordinates of a flag point are independent of those of every other special point of its
component. Suppose that the matrix of each
branch `e` sends every vector `u` to `(c * [u, y b]) • y a`, for one nonzero `c`, where `a` is
the flag point of `e`, `b` that of its reverse, and `[u, w]` is the determinant of the matrix
with rows `u` and `w`. Then the vector of the mark of `i` on `v`, for the coordinates `y` of the
marks, is a nonzero multiple of `y q`, where `q` is the special point of `v` at the projection
`C.pointToward v i` of that mark onto `v`: the mark itself when it lies on `v`, otherwise the
flag point of the first branch of the path in the tree from `v` to it. -/
theorem exists_markVector_eq_smul_pointToward {M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K}
    (y : C.Flag × Bool ⊕ L → Fin 2 → K)
    (hy : ∀ p e, (C.marking.specialPoint p).1 = (C.marking.specialPoint (.inl e)).1 →
      (Matrix.of ![y p, y (.inl e)]).det = 0 → p = .inl e)
    (hM : ∀ e, ∃ c : K, c ≠ 0 ∧ ∀ u, Matrix.mulVec (M e) u =
      (c * (Matrix.of ![u, y (.inl ((serreGraph C.data).rev e))]).det) • y (.inl e))
    (v : C.V) (i : L) :
    ∃ q, C.marking.specialPoint q = ⟨v, C.pointToward v i⟩ ∧
      ∃ c : K, c ≠ 0 ∧ C.markVector M (fun j ↦ y (.inr j)) v i = c • y q := by
  refine SerreGraph.crosses_induction (C.isTree.nonempty_path v (C.marking.point i).1)
    ⟨.inr i, by rw [Marking.specialPoint_inr, pointToward_fst], 1, one_ne_zero,
      by rw [markVector_fst, one_smul]⟩ fun e he ih ↦ ?_
  -- The path in the tree from the source of `e` to the mark starts with `e`.
  replace he := he.crosses_src
  obtain ⟨q, hq, c, hc, hm⟩ := ih
  obtain ⟨d, hd, hMe⟩ := hM e
  -- The projection onto the target of `e` is not the flag point of the reverse of `e`, so their
  -- coordinates are independent.
  have hne : (Matrix.of ![y q, y (.inl ((serreGraph C.data).rev e))]).det ≠ 0 := by
    refine fun h ↦ pointToward_tgt_ne_flagPoint_rev he ?_
    have hq' := hy _ _ (by
      rw [congrArg Sigma.fst hq, Marking.fst_specialPoint_inl, SerreGraph.src_rev]) h
    rw [hq'] at hq
    exact (congrArg Sigma.snd hq).symm.trans (congrArg Sigma.snd (C.marking.specialPoint_inl _))
  refine ⟨.inl e, ?_, c * (d * (Matrix.of ![y q, y (.inl ((serreGraph C.data).rev e))]).det),
    mul_ne_zero hc (mul_ne_zero hd hne), ?_⟩
  · exact (C.marking.specialPoint_inl e).trans ((flagPoint_eq_mk_of_serreGraph_src_eq rfl).trans
      (congrArg _ (pointToward_eq_flagPoint rfl he).symm))
  · refine (C.markVector_eq_mulVec_of_crosses M _ he).trans ?_
    rw [hm, Matrix.mulVec_smul, hMe, smul_smul]

end RankOne

/-! ### Branch matrices of Möbius coordinates -/

section BranchMatrix

open scoped Matrix

variable {R S : Type*} [CommRing R] [CommRing S]

/-- **The branch matrix of a branch.** For matrices `Z e` of coordinates at the branches and
gluing parameters `τ f`, one for each node, the matrix `Z e * !![0, τ f; 1, 0] * adjugate (Z e')`
of the branch `e` over the node `f`, with `e'` the reverse of `e`. When `Z e` and `Z e'` are the
matrices of Möbius coordinates centred at the two points of the node, it is the matrix of the map
that identifies the points of coordinates `u` and `u'` with `u * u' = τ f`, from the coordinate of
the target of `e` to that of its source. -/
def branchMatrix (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) (τ : C.Flag → R)
    (e : (serreGraph C.data).E) : Matrix (Fin 2) (Fin 2) R :=
  Z e * !![0, τ e.1; 1, 0] * (Z ((serreGraph C.data).rev e)).adjugate

/-- The definition of the branch matrix. -/
theorem branchMatrix_def (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (τ : C.Flag → R) (e : (serreGraph C.data).E) :
    C.branchMatrix Z τ e =
      Z e * !![0, τ e.1; 1, 0] * (Z ((serreGraph C.data).rev e)).adjugate :=
  (rfl)

/-- The branch matrices of a tree with other marks on the gluing data of `C` are those of
`C`. -/
@[simp]
theorem branchMatrix_withMarking {L' : Type*} (mk : Marking C.data L')
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) (τ : C.Flag → R) :
    (C.withMarking mk).branchMatrix Z τ = C.branchMatrix Z τ :=
  (rfl)

/-- The determinant of a branch matrix is `-τ f * (det (Z e) * det (Z e'))`, with `e'` the reverse
of `e`. -/
@[simp]
theorem det_branchMatrix (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (τ : C.Flag → R) (e : (serreGraph C.data).E) :
    (C.branchMatrix Z τ e).det =
      -τ e.1 * ((Z e).det * (Z ((serreGraph C.data).rev e)).det) := by
  rw [branchMatrix_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_fin_two_of,
    Matrix.det_adjugate, Fintype.card_fin, pow_one]
  ring

/-- The branch matrix of `e` has nonzero determinant when the gluing parameter of its node and
the determinants of the coordinate matrices at both ends of `e` are nonzero. -/
theorem det_branchMatrix_ne_zero [NoZeroDivisors R]
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R} {τ : C.Flag → R}
    {e : (serreGraph C.data).E} (hτ : τ e.1 ≠ 0) (he : (Z e).det ≠ 0)
    (he' : (Z ((serreGraph C.data).rev e)).det ≠ 0) :
    (C.branchMatrix Z τ e).det ≠ 0 := by
  rw [det_branchMatrix]
  exact mul_ne_zero (neg_ne_zero.2 hτ) (mul_ne_zero he he')

/-- If the coordinate matrices `Z` and `Z'` are invertible, equal branch matrices of `(Z, τ)` and
`(Z', τ')` have the same nodes with nonzero gluing parameter, since the determinant of a branch
matrix vanishes exactly when the gluing parameter of its node does. -/
theorem setOf_ne_zero_eq_of_branchMatrix_eq [NoZeroDivisors R]
    {Z Z' : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R} {τ τ' : C.Flag → R}
    (hB : C.branchMatrix Z τ = C.branchMatrix Z' τ') (hZ : ∀ e, (Z e).det ≠ 0)
    (hZ' : ∀ e, (Z' e).det ≠ 0) :
    {f | τ f ≠ 0} = {f | τ' f ≠ 0} := by
  ext f
  have := congrArg Matrix.det (congrFun hB (f, false))
  rw [det_branchMatrix, det_branchMatrix, neg_mul, neg_mul, neg_inj] at this
  simp only [Set.mem_ofPred_eq, not_iff_not]
  constructor <;> intro h0
  · simpa [h0, hZ'] using this.symm
  · simpa [h0, hZ] using this

/-- **The branch matrix in the coordinates at the two ends of its branch.** If a vector `v` has
the coordinates `adjugate (Z e') *ᵥ v = ![a, b]` at the reverse `e'` of the branch `e` over the
node `f`, its image under the branch matrix of `e` has the coordinates
`det (Z e) • ![τ f * b, a]` at `e`: in the affine coordinate `u' = a / b` at `e'` and `u` at `e`,
the branch matrix is `u' ↦ τ f / u'`. -/
theorem adjugate_mulVec_branchMatrix_mulVec (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (τ : C.Flag → R) (e : (serreGraph C.data).E) (v : Fin 2 → R) :
    (Z e).adjugate *ᵥ (C.branchMatrix Z τ e *ᵥ v) =
      (Z e).det • ![τ e.1 * ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ v) 1,
        ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ v) 0] := by
  rw [branchMatrix_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec]
  congr 1
  ext k
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **The branch matrices of a branch and of its reverse** multiply to the scalar
`τ f * (det (Z e) * det (Z e'))`, with `e'` the reverse of `e` and `f` their node. -/
theorem branchMatrix_mul_branchMatrix_rev (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (τ : C.Flag → R) (e : (serreGraph C.data).E) :
    C.branchMatrix Z τ e * C.branchMatrix Z τ ((serreGraph C.data).rev e) =
      (τ e.1 * ((Z e).det * (Z ((serreGraph C.data).rev e)).det)) • 1 := by
  have hJ : !![0, τ e.1; 1, 0] * !![0, τ e.1; 1, 0] = τ e.1 • (1 : Matrix (Fin 2) (Fin 2) R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [branchMatrix_def, branchMatrix_def, SerreGraph.rev_rev, serreGraph_rev_fst]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.adjugate _), Matrix.adjugate_mul]
  simp only [← Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hJ,
    Matrix.mul_adjugate, smul_smul]
  ring_nf

/-- The product of the branch matrices of a branch and of its reverse is the scalar
`τ f * ((Z (f, false)).det * (Z (f, true)).det)` of their node `f`, the same for both
orientations of the node (`TreeCurve.branchMatrix_mul_branchMatrix_rev`). -/
theorem branchMatrix_mul_branchMatrix_rev_eq_smul_node
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) (τ : C.Flag → R)
    (e : (serreGraph C.data).E) :
    C.branchMatrix Z τ e * C.branchMatrix Z τ ((serreGraph C.data).rev e) =
      (τ e.1 * ((Z (e.1, false)).det * (Z (e.1, true)).det)) • 1 := by
  rw [C.branchMatrix_mul_branchMatrix_rev]
  obtain ⟨f, b⟩ := e
  rw [serreGraph_rev]
  cases b
  · rw [Bool.not_false]
  · rw [Bool.not_true, mul_comm (Z (f, true)).det]

/-- The branch matrices of the coordinate matrices `Z e * !![1, 0; 0, 1]` are those of `Z`. -/
@[simp]
theorem branchMatrix_mul_one_fin_two (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (τ : C.Flag → R) :
    C.branchMatrix (fun e ↦ Z e * !![1, 0; 0, 1]) τ = C.branchMatrix Z τ := by
  simp only [← Matrix.one_fin_two, Matrix.mul_one]

/-- **Branch matrices under a dilation of the coordinates.** Composing every coordinate matrix
with the dilation `!![c, 0; 0, 1]`, for a nonzero `c` in a field, and dividing every gluing
parameter by `c ^ 2` leaves the branch matrices unchanged: the new coordinates `w` and `w'` at
the two points of a node are those with `u = c * w` and `u' = c * w'`, so the relation
`u * u' = τ f` becomes `w * w' = τ f / c ^ 2`. -/
theorem branchMatrix_mul_dilation {K : Type*} [Field K]
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K) (τ : C.Flag → K) {c : K}
    (hc : c ≠ 0) :
    C.branchMatrix (fun e ↦ Z e * !![c, 0; 0, 1]) ((c ^ 2)⁻¹ • τ) = C.branchMatrix Z τ := by
  funext e
  have hD : !![c, 0; 0, 1] * !![0, ((c ^ 2)⁻¹ • τ) e.1; 1, 0] * (!![c, 0; 0, 1]).adjugate =
      !![0, τ e.1; 1, 0] := by
    rw [Matrix.adjugate_fin_two_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    field_simp
  rw [branchMatrix_def, branchMatrix_def, Matrix.adjugate_mul_distrib, ← hD]
  simp only [Matrix.mul_assoc]

/-- **At gluing parameter `0` a branch matrix has rank one**: it sends every vector `u` to
`(adjugate (Z e') *ᵥ u) 0 • (Z e *ᵥ ![0, 1])`, a multiple of the coordinates `Z e *ᵥ ![0, 1]` of
the point where the node sits, with `e'` the reverse of `e`. -/
theorem branchMatrix_mulVec_of_eq_zero (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    {τ : C.Flag → R} {e : (serreGraph C.data).E} (hτ : τ e.1 = 0) (u : Fin 2 → R) :
    C.branchMatrix Z τ e *ᵥ u =
      ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ u) 0 • (Z e *ᵥ ![0, 1]) := by
  rw [branchMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  congr 1
  ext k
  fin_cases k <;> simp [hτ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **At gluing parameter `0` a branch matrix is the rank-one map of the special points**: it
sends `u` to `[u, Z e' *ᵥ ![0, 1]] • (Z e *ᵥ ![0, 1])`, with `e'` the reverse of `e` and `[u, w]`
the determinant of the matrix with rows `u` and `w`. -/
theorem branchMatrix_mulVec_eq_det_smul_of_eq_zero
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    {τ : C.Flag → R} {e : (serreGraph C.data).E} (hτ : τ e.1 = 0) (u : Fin 2 → R) :
    C.branchMatrix Z τ e *ᵥ u =
      (Matrix.of ![u, Z ((serreGraph C.data).rev e) *ᵥ ![0, 1]]).det • (Z e *ᵥ ![0, 1]) := by
  rw [C.branchMatrix_mulVec_of_eq_zero Z hτ]
  congr 1
  simp [Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  ring

/-- **For moved coordinates, the image at gluing parameter `0` is the moved point.** For the
matrices `Z e * !![1, σ e; 0, 1]` of the coordinates `u ↦ Z e • (σ e + u)`, the branch matrix of
`e` with `τ f = 0` sends every vector to a multiple of `Z e *ᵥ ![σ e, 1]`, the coordinates of the
point where the moved node sits. -/
theorem exists_branchMatrix_shift_mulVec_eq_smul_of_eq_zero
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) (σ : (serreGraph C.data).E → R)
    {τ : C.Flag → R} {e : (serreGraph C.data).E} (hτ : τ e.1 = 0) (u : Fin 2 → R) :
    ∃ c : R, C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ e *ᵥ u = c • (Z e *ᵥ ![σ e, 1]) := by
  refine ⟨_, (C.branchMatrix_mulVec_of_eq_zero _ hτ u).trans (congrArg _ ?_)⟩
  rw [← Matrix.mulVec_mulVec]
  congr 1
  ext k
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- A ring homomorphism carries a branch matrix to the branch matrix of the images of the
coordinate matrices and of the gluing parameters. -/
theorem map_branchMatrix (φ : R →+* S) (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (τ : C.Flag → R) (e : (serreGraph C.data).E) :
    φ.mapMatrix (C.branchMatrix Z τ e) = C.branchMatrix (fun e ↦ φ.mapMatrix (Z e)) (φ ∘ τ) e := by
  rw [branchMatrix_def, branchMatrix_def, map_mul, map_mul, RingHom.map_adjugate]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end BranchMatrix

/-! ### Branch matrices over a field -/

section BranchMatrixField

open scoped Matrix

variable {K : Type*} [Field K]

/-- **The branch matrix identifies points whose coordinates multiply to the gluing parameter.**
Let `e` be a branch over the node `f`, `e'` its reverse, `τ f ≠ 0` and `det (Z e) ≠ 0`. If the
coordinates `a = adjugate (Z e) *ᵥ w` and `a' = adjugate (Z e') *ᵥ w'` have `a 1 ≠ 0`,
`a' 1 ≠ 0` and `(a 0 / a 1) * (a' 0 / a' 1) = τ f`, then the branch matrix of `e` sends `w'` to a
nonzero multiple of `w`. -/
theorem exists_branchMatrix_mulVec_eq_smul (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K)
    {τ : C.Flag → K} {e : (serreGraph C.data).E} (hτ : τ e.1 ≠ 0) (hZ : (Z e).det ≠ 0)
    {w w' : Fin 2 → K} (h1 : ((Z e).adjugate *ᵥ w) 1 ≠ 0)
    (h1' : ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ w') 1 ≠ 0)
    (h : ((Z e).adjugate *ᵥ w) 0 / ((Z e).adjugate *ᵥ w) 1 *
      (((Z ((serreGraph C.data).rev e)).adjugate *ᵥ w') 0 /
        ((Z ((serreGraph C.data).rev e)).adjugate *ᵥ w') 1) = τ e.1) :
    ∃ c : K, c ≠ 0 ∧ C.branchMatrix Z τ e *ᵥ w' = c • w := by
  set a := (Z e).adjugate *ᵥ w with ha
  set a' := (Z ((serreGraph C.data).rev e)).adjugate *ᵥ w' with ha'
  have h0' : a' 0 ≠ 0 := fun h0 ↦ hτ (by rw [← h, h0, zero_div, mul_zero])
  refine ⟨(Z e).det * a' 0 / a 1, div_ne_zero (mul_ne_zero hZ h0') h1, ?_⟩
  -- Both sides have the same coordinates `adjugate (Z e) *ᵥ ·` (by
  -- `adjugate_mulVec_branchMatrix_mulVec`), and `adjugate (Z e)` has nonzero determinant.
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h1 h1')] at h
  have key : (Z e).adjugate *ᵥ (C.branchMatrix Z τ e *ᵥ w') =
      (Z e).adjugate *ᵥ (((Z e).det * a' 0 / a 1) • w) := by
    rw [adjugate_mulVec_branchMatrix_mulVec, Matrix.mulVec_smul, ← ha, ← ha']
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
      field_simp
      linear_combination -h
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul]
      field_simp
  exact Matrix.mulVec_injective_of_det_ne_zero (Matrix.det_adjugate_ne_zero hZ) key

end BranchMatrixField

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

/-- **Affine coordinates give the plumbing matrices.** For `Z e = !![1, x a; 0, 1]`, the matrix
of the coordinate `u ↦ x a + u` with `a` the flag point of `e`, the branch matrix is the plumbing
matrix `TreeCurve.plumbingMatrix C x τ e`. -/
theorem branchMatrix_eq_plumbingMatrix (x : C.Flag × Bool ⊕ L → R) (τ : C.Flag → R)
    (e : (serreGraph C.data).E) :
    C.branchMatrix (fun e ↦ !![1, x (.inl e); 0, 1]) τ e = C.plumbingMatrix x τ e := by
  rw [branchMatrix_def, plumbingMatrix_def, Matrix.adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **Affine coordinates give the plumbing matrices**, as families over the branches: the branch
matrices of the coordinates `Z e = !![1, x a; 0, 1]` are the plumbing matrices. -/
theorem branchMatrix_affine_eq_plumbingMatrix (x : C.Flag × Bool ⊕ L → R) (τ : C.Flag → R) :
    C.branchMatrix (fun e ↦ !![1, x (.inl e); 0, 1]) τ = C.plumbingMatrix x τ :=
  funext (C.branchMatrix_eq_plumbingMatrix x τ)

/-- The determinant of the plumbing matrix of a branch is minus the gluing parameter of its
node. -/
@[simp]
theorem det_plumbingMatrix (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R)
    (e : (serreGraph C.data).E) : (C.plumbingMatrix x t e).det = -t e.1 := by
  simp [← branchMatrix_eq_plumbingMatrix, Matrix.det_fin_two_of]

/-- **The plumbing matrices of a branch and of its reverse** multiply to the gluing parameter of
their node times the identity. -/
theorem plumbingMatrix_mul_plumbingMatrix_rev (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R)
    (e : (serreGraph C.data).E) :
    C.plumbingMatrix x t e * C.plumbingMatrix x t ((serreGraph C.data).rev e) = t e.1 • 1 := by
  rw [← branchMatrix_eq_plumbingMatrix, ← branchMatrix_eq_plumbingMatrix,
    branchMatrix_mul_branchMatrix_rev]
  simp [Matrix.det_fin_two_of]

/-- **A plumbing matrix whose gluing parameter vanishes has rank one**: it sends every vector `u`
to `(u 0 - b * u 1) • ![a, 1]`, with `a` the position of the flag point of the branch and `b`
that of its reverse. -/
theorem plumbingMatrix_mulVec_of_eq_zero (x : C.Flag × Bool ⊕ L → R) {t : C.Flag → R}
    {e : (serreGraph C.data).E} (ht : t e.1 = 0) (u : Fin 2 → R) :
    C.plumbingMatrix x t e *ᵥ u =
      (u 0 - x (.inl ((serreGraph C.data).rev e)) * u 1) • ![x (.inl e), 1] := by
  rw [← branchMatrix_eq_plumbingMatrix, C.branchMatrix_mulVec_of_eq_zero _ ht,
    Matrix.adjugate_affine_mulVec]
  ext k
  fin_cases k <;> simp

/-- The plumbing matrix sends `![z, 1]` to `![a * (z - b) + t f, z - b]`, with `a` the position
of the flag point of the branch `e` over the node `f` and `b` that of its reverse. -/
theorem plumbingMatrix_mulVec_vecCons_one (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R)
    (e : (serreGraph C.data).E) (z : R) :
    C.plumbingMatrix x t e *ᵥ ![z, 1] =
      ![x (.inl e) * (z - x (.inl ((serreGraph C.data).rev e))) + t e.1,
        z - x (.inl ((serreGraph C.data).rev e))] := by
  ext k
  fin_cases k <;> simp [plumbingMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- **At gluing parameter `0` the plumbing matrix has rank one**: it sends `![y, 1]` to
`(y - b) • ![a, 1]`, with `a` the position of the flag point of the branch and `b` that of its
reverse. -/
theorem plumbingMatrix_zero_mulVec (x : C.Flag × Bool ⊕ L → R) (e : (serreGraph C.data).E)
    (y : R) : C.plumbingMatrix x 0 e *ᵥ ![y, 1] =
      (y - x (.inl ((serreGraph C.data).rev e))) • ![x (.inl e), 1] := by
  simp [C.plumbingMatrix_mulVec_vecCons_one, mul_comm]

/-- The plumbing matrix sends `![1, 0]`, the homogeneous coordinates of `∞`, to `![a, 1]`, with
`a` the position of the flag point of the branch. -/
theorem plumbingMatrix_mulVec_one_zero (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R)
    (e : (serreGraph C.data).E) : C.plumbingMatrix x t e *ᵥ ![1, 0] = ![x (.inl e), 1] := by
  ext k
  fin_cases k <;> simp [plumbingMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **The plumbing matrix as a Möbius map.** Over a field, the plumbing matrix sends `![z, 1]` to
`(z - b) • ![a + t f / (z - b), 1]` for `z ≠ b`, with `a` the position of the flag point of the
branch `e` over the node `f` and `b` that of its reverse. -/
theorem plumbingMatrix_mulVec_eq_smul {K : Type*} [Field K] (x : C.Flag × Bool ⊕ L → K)
    (t : C.Flag → K) (e : (serreGraph C.data).E) {z : K}
    (hz : z ≠ x (.inl ((serreGraph C.data).rev e))) :
    C.plumbingMatrix x t e *ᵥ ![z, 1] = (z - x (.inl ((serreGraph C.data).rev e))) •
      ![x (.inl e) + t e.1 / (z - x (.inl ((serreGraph C.data).rev e))), 1] := by
  have hz' := sub_ne_zero.2 hz
  rw [serreGraph_rev] at hz'
  rw [C.plumbingMatrix_mulVec_vecCons_one]
  ext k
  fin_cases k <;> simp
  field_simp

/-- A ring homomorphism carries the plumbing matrix to the plumbing matrix of the images of the
positions and of the gluing parameters. -/
theorem map_plumbingMatrix (φ : R →+* S) (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R)
    (e : (serreGraph C.data).E) :
    φ.mapMatrix (C.plumbingMatrix x t e) = C.plumbingMatrix (φ ∘ x) (φ ∘ t) e := by
  rw [← branchMatrix_eq_plumbingMatrix, map_branchMatrix, ← branchMatrix_eq_plumbingMatrix]
  congr 1
  funext e
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- A ring homomorphism carries the vector of a mark for the plumbing matrices to the vector of
the mark for the images of the positions and of the gluing parameters. -/
theorem map_markVector_plumbingMatrix (φ : R →+* S) (x : C.Flag × Bool ⊕ L → R)
    (t : C.Flag → R) (v : C.V) (i : L) :
    φ ∘ C.markVector (C.plumbingMatrix x t) (fun j ↦ ![x (.inr j), 1]) v i =
      C.markVector (C.plumbingMatrix (φ ∘ x) (φ ∘ t)) (fun j ↦ ![(φ ∘ x) (.inr j), 1]) v i := by
  rw [map_markVector]
  simp only [map_plumbingMatrix]
  congr 1
  ext j k
  fin_cases k <;> simp

/-- **The plumbing matrices depend continuously on the positions and the gluing parameters.** -/
theorem continuous_plumbingMatrix {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] :
    Continuous fun xt : (C.Flag × Bool ⊕ L → R) × (C.Flag → R) ↦ C.plumbingMatrix xt.1 xt.2 := by
  refine continuous_pi fun e ↦ ?_
  simp only [plumbingMatrix_def]
  fun_prop

/-- **The branch matrices depend continuously on the coordinate matrices and the gluing
parameters.** -/
theorem continuous_branchMatrix {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] :
    Continuous fun Zτ : ((serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) × (C.Flag → R) ↦
      C.branchMatrix Zτ.1 Zτ.2 := by
  refine continuous_pi fun e ↦ ?_
  simp only [branchMatrix_def]
  fun_prop

end Matrix

/-! ### Nonzero gluing parameters -/

section PlumbingField

variable {K : Type*} [Field K] {x : C.Flag × Bool ⊕ L → K} {t : C.Flag → K}

/-- For nonzero gluing parameters, the transition matrices of the plumbing matrices have nonzero
determinant. -/
theorem det_transitionMatrix_plumbingMatrix_ne_zero (ht : ∀ f, t f ≠ 0) (v w : C.V) :
    (C.transitionMatrix (C.plumbingMatrix x t) v w).det ≠ 0 :=
  C.det_transitionMatrix_ne_zero (fun e ↦ by simpa using ht e.1) v w

end PlumbingField

/-! ### Gluing parameters zero -/

section Zero

open scoped Matrix

variable {K : Type*} [Field K]

/-- **The vectors of the marks for the branch matrices at gluing parameters `0`.** Let `y p` be
homogeneous coordinates of each special point `p` in the coordinate of its component, such that
the coordinates of a flag point are independent of those of every other special point of its
component, and such that the coordinates of each flag point `e` are `Z e *ᵥ ![0, 1]`; two marks
of one component may have dependent coordinates. Then for all gluing parameters `0` the
vector of the mark of `i` on `v` is a nonzero multiple of `y q`, where `q` is the special point of
`v` at the projection `C.pointToward v i` of that mark onto `v`. -/
theorem exists_markVector_branchMatrix_zero_eq_smul
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K} (y : C.Flag × Bool ⊕ L → Fin 2 → K)
    (hy : ∀ p e, (C.marking.specialPoint p).1 = (C.marking.specialPoint (.inl e)).1 →
      (Matrix.of ![y p, y (.inl e)]).det = 0 → p = .inl e)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) (v : C.V) (i : L) :
    ∃ q, C.marking.specialPoint q = ⟨v, C.pointToward v i⟩ ∧
      ∃ c : K, c ≠ 0 ∧ C.markVector (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) v i = c • y q :=
  C.exists_markVector_eq_smul_pointToward y hy
    (fun e ↦ ⟨1, one_ne_zero, fun u ↦ by
      rw [C.branchMatrix_mulVec_eq_det_smul_of_eq_zero Z (τ := 0) (Pi.zero_apply _), one_mul,
        hZ, hZ]⟩) v i

/-- **The hypothesis `hy` of `TreeCurve.markVector_branchMatrix_zero_ne_zero` is open.**
Let `Y x` be homogeneous coordinates of the special points, continuous in `x` at `x₀`, such that
two special points of one component with dependent coordinates `Y x₀` are equal. Then the same
holds for the coordinates `Y x` for all `x` near `x₀`. -/
theorem eventually_eq_of_det_eq_zero [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    [Finite L] {X : Type*} [TopologicalSpace X] {Y : X → C.Flag × Bool ⊕ L → Fin 2 → K} {x₀ : X}
    (hY : ContinuousAt Y x₀)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![Y x₀ p, Y x₀ q]).det = 0 → p = q) :
    ∀ᶠ x in 𝓝 x₀, ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![Y x p, Y x q]).det = 0 → p = q := by
  refine eventually_all.2 fun p ↦ eventually_all.2 fun q ↦ ?_
  by_cases hpq : p = q
  · exact Eventually.of_forall fun _ _ _ ↦ hpq
  by_cases hv : (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1
  · have hdet : ContinuousAt (fun x ↦ (Matrix.of ![Y x p, Y x q]).det) x₀ :=
      continuous_id.matrix_det.continuousAt.comp
        (((continuous_apply p).continuousAt.comp hY).matrixVecCons
          (((continuous_apply q).continuousAt.comp hY).matrixVecCons continuousAt_const))
    filter_upwards [hdet.eventually_ne fun h ↦ hpq (hy p q hv h)] with x hx _ h
    exact absurd h hx
  · exact Eventually.of_forall fun _ h ↦ absurd h hv

/-- **At gluing parameters `0`, marks with distinct projections have independent vectors.** Let
`y` be homogeneous coordinates of the special points as in
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`. If the projections of the marks of `i`
and `j` onto `v` are distinct, and the special points of `v` there have independent coordinates,
the vectors of these marks on `v`, for the branch matrices with all gluing parameters `0`, span
distinct lines. -/
theorem det_markVector_branchMatrix_zero_ne_zero
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K} (y : C.Flag × Bool ⊕ L → Fin 2 → K)
    (hy : ∀ p e, (C.marking.specialPoint p).1 = (C.marking.specialPoint (.inl e)).1 →
      (Matrix.of ![y p, y (.inl e)]).det = 0 → p = .inl e)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) {v : C.V} {i j : L}
    (h : C.pointToward v i ≠ C.pointToward v j)
    (hij : ∀ a b, C.marking.specialPoint a = ⟨v, C.pointToward v i⟩ →
      C.marking.specialPoint b = ⟨v, C.pointToward v j⟩ → (Matrix.of ![y a, y b]).det = 0 →
        a = b) :
    (Matrix.of ![C.markVector (C.branchMatrix Z 0) (fun k ↦ y (.inr k)) v i,
      C.markVector (C.branchMatrix Z 0) (fun k ↦ y (.inr k)) v j]).det ≠ 0 := by
  -- Each vector is a nonzero multiple of the coordinates of the projection of its mark.
  obtain ⟨a, ha, c, hc, hi⟩ := C.exists_markVector_branchMatrix_zero_eq_smul y hy hZ v i
  obtain ⟨b, hb, d, hd, hj⟩ := C.exists_markVector_branchMatrix_zero_eq_smul y hy hZ v j
  rw [hi, hj, Matrix.det_of_smul_smul]
  refine mul_ne_zero (mul_ne_zero hc hd) fun hab ↦ h ?_
  have hab := hij a b ha hb hab
  subst hab
  exact eq_of_heq (Sigma.mk.inj (ha.symm.trans hb)).2

/-- **At gluing parameters `0`, marks with distinct projections have independent vectors**, for
homogeneous coordinates `y` of the special points such that two special points of one component
with dependent coordinates are equal, and with `y (.inl e) = Z e *ᵥ ![0, 1]`: if the projections
of the marks of `i` and `j` onto `v` are distinct, the vectors of these marks on `v`, for the
branch matrices with all gluing parameters `0`, are the rows of a matrix of nonzero determinant. -/
theorem det_markVector_branchMatrix_zero_ne_zero'
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K} (y : C.Flag × Bool ⊕ L → Fin 2 → K)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) {v : C.V} {i j : L}
    (h : C.pointToward v i ≠ C.pointToward v j) :
    (Matrix.of ![C.markVector (C.branchMatrix Z 0) (fun k ↦ y (.inr k)) v i,
      C.markVector (C.branchMatrix Z 0) (fun k ↦ y (.inr k)) v j]).det ≠ 0 :=
  C.det_markVector_branchMatrix_zero_ne_zero y (fun p e ↦ hy p (.inl e)) hZ h
    fun a b ha hb ↦ hy a b (by rw [ha, hb])

/-- **At gluing parameters `0`, the vector of a mark is nonzero where another mark projects
elsewhere.** Let `y` be homogeneous coordinates of the special points, with
`y (.inl e) = Z e *ᵥ ![0, 1]`, such that two special points of one component with dependent
coordinates are equal. If the projections of the marks of `i` and `j` onto `v` are distinct, the
vector of the mark of `i` on `v`, for the branch matrices with all gluing parameters `0`, is
nonzero. -/
theorem markVector_branchMatrix_zero_ne_zero
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K} (y : C.Flag × Bool ⊕ L → Fin 2 → K)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) {v : C.V} {i j : L}
    (h : C.pointToward v i ≠ C.pointToward v j) :
    C.markVector (C.branchMatrix Z 0) (fun k ↦ y (.inr k)) v i ≠ 0 :=
  Matrix.left_ne_zero_of_det_ne_zero (C.det_markVector_branchMatrix_zero_ne_zero' y hy hZ h)

/-- **The vectors of the marks at gluing parameters zero.** For positions `x` of the special
points that are pairwise distinct on each component and all gluing parameters `0`, the vector of
the mark of `i` on `v` for the plumbing matrices is a nonzero multiple of `![x q, 1]`, where `q` is
the special point of `v` at the projection `C.pointToward v i` of that mark onto `v`: the mark
itself when it lies on `v`, otherwise the flag point of the first branch of the path in the tree
from `v` to it. -/
theorem exists_markVector_zero_eq_smul (x : C.Flag × Bool ⊕ L → K)
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 → x p = x q → p = q)
    (v : C.V) (i : L) :
    ∃ q, C.marking.specialPoint q = ⟨v, C.pointToward v i⟩ ∧
      ∃ c : K, c ≠ 0 ∧
        C.markVector (C.plumbingMatrix x 0) (fun j ↦ ![x (.inr j), 1]) v i = c • ![x q, 1] := by
  rw [← C.branchMatrix_affine_eq_plumbingMatrix x 0]
  exact C.exists_markVector_branchMatrix_zero_eq_smul (fun p ↦ ![x p, 1])
    (fun p e h hd ↦ hx p (.inl e) h (by simpa [Matrix.det_fin_two, sub_eq_zero] using hd))
    (fun e ↦ by ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct]) v i

/-- **The vectors of the marks do not vanish at gluing parameters zero**, for positions of the
special points that are pairwise distinct on each component. -/
theorem markVector_zero_ne_zero (x : C.Flag × Bool ⊕ L → K)
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 → x p = x q → p = q)
    (v : C.V) (i : L) :
    C.markVector (C.plumbingMatrix x 0) (fun j ↦ ![x (.inr j), 1]) v i ≠ 0 := by
  obtain ⟨q, -, c, hc, h⟩ := C.exists_markVector_zero_eq_smul x hx v i
  rw [h, Ne, smul_eq_zero, not_or]
  exact ⟨hc, fun h ↦ one_ne_zero (congrFun h 1)⟩

/-- **At gluing parameters zero, marks with distinct projections have independent vectors.** For
positions `x` of the special points that are pairwise distinct on each component and all gluing
parameters `0`, if the marks of `i` and `j` project to distinct points of `v`, their vectors on `v`
for the plumbing matrices are the rows of a matrix of nonzero determinant. -/
theorem det_markVector_zero_ne_zero (x : C.Flag × Bool ⊕ L → K)
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 → x p = x q → p = q)
    {v : C.V} {i j : L} (h : C.pointToward v i ≠ C.pointToward v j) :
    (Matrix.of ![C.markVector (C.plumbingMatrix x 0) (fun k ↦ ![x (.inr k), 1]) v i,
      C.markVector (C.plumbingMatrix x 0) (fun k ↦ ![x (.inr k), 1]) v j]).det ≠ 0 := by
  rw [← C.branchMatrix_affine_eq_plumbingMatrix x 0]
  exact C.det_markVector_branchMatrix_zero_ne_zero' (fun p ↦ ![x p, 1])
    (fun p q hpq hd ↦ hx p q hpq (by simpa [Matrix.det_fin_two, sub_eq_zero] using hd))
    (fun e ↦ by ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct]) h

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

/-- **The transition matrices of the plumbing matrices are polynomial in the parameters**, as the
plumbing matrices are (`TreeCurve.plumbingMatrix_eq_map_eval`). -/
theorem transitionMatrix_eq_map_eval (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (v w : C.V) :
    C.transitionMatrix (C.plumbingMatrix (fun p ↦ C.stratumCoord p + s p) t) v w =
      (eval (Sum.elim s t)).mapMatrix
        (C.transitionMatrix (C.plumbingMatrix C.stratumCoordPoly (fun f ↦ X (.inr f))) v w) := by
  rw [map_transitionMatrix]
  exact congrArg (C.transitionMatrix · v w) (funext (C.plumbingMatrix_eq_map_eval s t))

/-- **The vectors of the marks for the plumbing matrices are polynomial in the parameters**, as
the plumbing matrices are (`TreeCurve.plumbingMatrix_eq_map_eval`). -/
theorem markVector_eq_eval_comp (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (v : C.V) (i : L) :
    C.markVector (C.plumbingMatrix (fun p ↦ C.stratumCoord p + s p) t)
        (fun j ↦ ![C.stratumCoord (.inr j) + s (.inr j), 1]) v i =
      eval (Sum.elim s t) ∘ C.markVector (C.plumbingMatrix C.stratumCoordPoly
        (fun f ↦ X (.inr f))) (fun j ↦ ![C.stratumCoordPoly (.inr j), 1]) v i := by
  have hx : eval (Sum.elim s t) ∘ C.stratumCoordPoly = fun p ↦ C.stratumCoord p + s p := by
    ext
    simp
  have ht : (eval (Sum.elim s t) ∘ fun f ↦ X (.inr f)) = t := by
    ext
    simp
  rw [map_markVector_plumbingMatrix, hx, ht]

/-- **The vectors of the marks at `(s, t) = (0, 0)` span the projections.** For the positions
`stratumCoord C p` of the special points and all gluing parameters `0`, the line spanned by the
vector of the mark of `i` on `v` is the point `stratumChart C v • C.pointToward v i` of the
projective line: the projection of the mark onto `v`, in the coordinate of `v`. -/
theorem mk_markVector_stratumCoord_zero (v : C.V) (i : L) :
    Projectivization.mk ℂ
        (C.markVector (C.plumbingMatrix C.stratumCoord 0) (fun j ↦ ![C.stratumCoord (.inr j), 1])
          v i)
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
    (Matrix.of ![C.markVector (C.plumbingMatrix C.stratumCoord 0)
        (fun k ↦ ![C.stratumCoord (.inr k), 1]) v i,
      C.markVector (C.plumbingMatrix C.stratumCoord 0)
        (fun k ↦ ![C.stratumCoord (.inr k), 1]) v j]).det ≠ 0 :=
  C.det_markVector_zero_ne_zero _ (fun _ _ ↦ C.eq_of_stratumCoord_eq) h

/-- The plumbing matrices at the positions `stratumCoord C p + s p` depend continuously on the
parameters `(s, t)`. -/
theorem continuous_plumbingMatrix_stratumCoord_add :
    Continuous fun st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) ↦
      C.plumbingMatrix (fun p ↦ C.stratumCoord p + st.1 p) st.2 :=
  C.continuous_plumbingMatrix.comp (f := fun st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) ↦
    ((fun p ↦ C.stratumCoord p + st.1 p), st.2)) (by fun_prop)

/-- **The vectors of the marks for the plumbing matrices do not vanish near `(s, t) = (0, 0)`**:
for the positions `stratumCoord C p + s p` and the gluing parameters `t`, the vector of the mark
of `i` on `v` is nonzero for all `(s, t)` in a neighbourhood of `0`. -/
theorem eventually_markVector_plumbingMatrix_ne_zero (v : C.V) (i : L) :
    ∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0,
      C.markVector (C.plumbingMatrix (fun p ↦ C.stratumCoord p + st.1 p) st.2)
        (fun j ↦ ![C.stratumCoord (.inr j) + st.1 (.inr j), 1]) v i ≠ 0 :=
  C.eventually_markVector_ne_zero C.continuous_plumbingMatrix_stratumCoord_add
    (m := fun st j ↦ ![C.stratumCoord (.inr j) + st.1 (.inr j), 1]) (by fun_prop) (p₀ := 0)
    (by simpa using C.markVector_zero_ne_zero _ (fun _ _ ↦ C.eq_of_stratumCoord_eq) v i)

end Polynomial

end TreeCurve

end SymplecticGeometry.StableCurve

end
