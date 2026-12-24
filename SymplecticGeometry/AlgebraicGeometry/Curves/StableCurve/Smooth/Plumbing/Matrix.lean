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
import TauCeti.Combinatorics.Quiver.Path.Weight
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo

/-!
# The plumbing matrices of a tree of spheres

This file writes the gluing of a tree of spheres `C : TreeCurve L` at its nodes by matrices, in
the coordinates along the stratum of `Smooth/Plumbing/Stratum.lean`, as in McDuff–Salamon's
Appendix D, and shows that these matrices are polynomial in all the parameters. The plumbing
itself, whose cross ratios are built from these matrices, is in
`Smooth/Plumbing/CrossRatio.lean`.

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

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.plumbingMatrix`,
  `SymplecticGeometry.StableCurve.TreeCurve.transitionMatrix`,
  `SymplecticGeometry.StableCurve.TreeCurve.markVector`: the plumbing matrices, the transition
  matrices and the vectors of the marks.
* `SymplecticGeometry.StableCurve.TreeCurve.stratumCoordPoly`: the positions of the moved special
  points as polynomials in the parameters.

## Main results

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
  obtain ⟨e, rfl, he⟩ := exists_crosses_of_ne (Ne.symm hv)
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
  obtain ⟨e, rfl, he⟩ := exists_crosses_of_ne (Ne.symm hv)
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
  · exact (C.marking.specialPoint_inl e).trans ((flagPoint_eq_mk_of_serreGraph_src_eq rfl).trans
      (congrArg _ (pointToward_eq_flagPoint rfl he).symm))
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

end TreeCurve

end SymplecticGeometry.StableCurve

end
