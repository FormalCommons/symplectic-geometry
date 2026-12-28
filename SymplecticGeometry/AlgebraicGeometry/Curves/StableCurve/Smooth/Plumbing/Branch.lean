/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.BubbleNode
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.CrossRatio
public import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.StableTree
import SymplecticGeometry.Analysis.Matrix.DenseDet
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic
import SymplecticGeometry.Topology.Constructions.Pi
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo

/-!
# The branch matrices of Möbius coordinates at the nodes

On a tree of spheres `C : TreeCurve L`, the branch matrices
`TreeCurve.branchMatrix C Z τ e = Z e * !![0, τ f; 1, 0] * adjugate (Z e.rev)` of Möbius
coordinates `Z e` at the branches and gluing parameters `τ f` are defined in
`Smooth/Plumbing/Matrix.lean`, with their facts about a single branch: the product with the
reverse branch (`TreeCurve.branchMatrix_mul_branchMatrix_rev`), the rank-one statement at
`τ f = 0` (`TreeCurve.branchMatrix_mulVec_of_eq_zero`,
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`), the independence there of the vectors
of marks with distinct projections (`TreeCurve.det_markVector_branchMatrix_zero_ne_zero`), the
behaviour under ring homomorphisms (`TreeCurve.map_branchMatrix`), and the plumbing matrices as
the case of affine coordinates (`TreeCurve.branchMatrix_eq_plumbingMatrix`).
This file goes on from there:

* for the matrices `Z e * !![1, σ e; 0, 1]` of the coordinates moved by node positions `σ e`,
  the branch matrices, their transition matrices, the vectors of the marks and the denominators
  of their cross ratios are polynomial in `σ`, `τ` and the entries of `Z`
  (`TreeCurve.branchMatrix_eq_map_eval`, `TreeCurve.transitionMatrix_branchMatrix_eq_map_eval`,
  `TreeCurve.markVector_branchMatrix_eq_eval_comp`,
  `TreeCurve.crossRatioDen_branchMatrix_eq_eval`);
* for nonzero gluing parameters and invertible `Z` the branch matrices of a branch and of its
  reverse multiply to a nonzero scalar
  (`TreeCurve.exists_branchMatrix_mul_branchMatrix_rev_eq_smul`), so the vectors of a mark on two
  components correspond up to a nonzero scalar
  (`TreeCurve.exists_markVector_branchMatrix_eq_smul_mulVec`);
* at gluing parameters `0`, by `TreeCurve.exists_markVector_branchMatrix_zero_eq_smul` of
  `Smooth/Plumbing/Matrix.lean`, the vector of a mark gives the point of the coordinates of its
  projection (`TreeCurve.exists_equivProjectivization_ofHomogeneous_eq_mk_markVector`), so the
  cross ratios of the vectors of the marks are those of the points of the coordinates of the
  special points
  (`TreeCurve.projDiv_crossRatioNum_branchMatrix_zero`): over `ℂ`, those of the tree with its
  special points moved there (`TreeCurve.projDiv_crossRatioNum_branchMatrix_zero_eq_crossRatios`,
  and for all quadruples at once `TreeCurve.branchCrossRatios_zero_eq_crossRatios`), as
  `TreeCurve.plumbCrossRatios_eq_crossRatios_stratumDeform` shows for the plumbing matrices;
* where the cross ratio of the tree at a quadruple `q` is finite, the denominator of the cross
  ratio of the vectors of the marks for the branch matrices does not vanish at gluing parameters
  `0` (`TreeCurve.crossRatioDen_branchMatrix_zero_ne_zero`), so it does not vanish for `(σ, τ)`
  near `0` (`TreeCurve.eventually_crossRatioDen_branchMatrix_ne_zero`), as
  `TreeCurve.eventually_eval_plumbDen_ne_zero` shows for the plumbing matrices;
* the moved branch matrices are continuous in `(σ, τ)`
  (`TreeCurve.continuous_branchMatrix_moved`, by `TreeCurve.continuous_branchMatrix` of
  `Smooth/Plumbing/Matrix.lean`), so the general statements of
  `Smooth/Plumbing/CrossRatio.lean` apply to them with the parameters `((σ, τ), m)`, `m` being
  homogeneous coordinates of the marks: near `((0, 0), m₀)`, for `m₀` the coordinates of the marks
  in `y`, the cross ratios of the marks on the components `crossRatioComponent C q`
  (`TreeCurve.branchCrossRatios`) lie, for a stable tree and invertible `Z`, in
  `moduliSet L` (`TreeCurve.eventually_branchCrossRatios_mem_moduliSet`), the
  parameters with every `τ f ≠ 0` being dense, where the matrices of a branch and of its reverse
  multiply to a nonzero scalar (`TreeCurve.branchMatrix_mul_branchMatrix_rev_eq_smul_node` of
  `Smooth/Plumbing/Matrix.lean`);
* the same holds when the coordinates `y` of the marks of two labels `i₀` and `j₀` of one
  component may be dependent: over any field, at gluing parameters `0` two marks then have
  dependent vectors only if they have the same projection or are those two marks
  (`TreeCurve.pointToward_eq_or_of_det_markVector_branchMatrix_zero_eq_zero`), so the vector of a
  mark of a quadruple is dependent on that of at most one other mark of it
  (`TreeCurve.det_markVector_branchMatrix_zero_ne_zero_of_det_eq_zero`) and the numerator and the
  denominator of a cross ratio do not vanish together
  (`TreeCurve.crossRatioNum_ne_zero_or_crossRatioDen_ne_zero_branchMatrix_zero`); at gluing
  parameters `0` the cross ratios are the extended cross ratios `OnePoint.crossRatioExtend` of the
  points of the coordinates of the special points, of which no three coincide
  (`TreeCurve.projDiv_crossRatioNum_branchMatrix_zero_eq_crossRatioExtend`, which with `i₀ = j₀`
  gives `TreeCurve.projDiv_crossRatioNum_branchMatrix_zero`); and over `ℂ` the cross ratios are
  continuous near `((0, 0), m₀)`
  (`TreeCurve.eventually_continuousAt_branchCrossRatios_of_pair`, which with `i₀ = j₀` is the
  continuity under the hypothesis of the previous item) and lie in `moduliSet L`
  (`TreeCurve.eventually_branchCrossRatios_mem_moduliSet_of_pair`), the parameters with every
  `τ f ≠ 0` and with `m i₀`, `m j₀` independent being dense (`Matrix.dense_setOf_det_ne_zero`).
  A map to `Moduli L` whose values have, near a point, the cross ratios at a parameter map
  continuous there is then continuous there, as the cross ratios are, within a set
  (`TreeCurve.continuousWithinAt_of_eventually_coe_eq_branchCrossRatios`) or not
  (`TreeCurve.continuousAt_of_eventually_coe_eq_branchCrossRatios`), since `Moduli L` has the
  topology of a subspace.
* on the tree `C.bubbleNode f` with a new sphere at the node `f` (`BubbleNode.lean`), extend `Z`
  by `1` and `!![0, 1; 1, 0]` and the node positions by `0` at the two branches on the new
  sphere, keep the gluing parameters of the other nodes, and give the two nodes of the new sphere
  gluing parameters with product `τ f`. Then the moved branch matrices of `C.bubbleNode f` agree
  with those of `C` at the other nodes (`TreeCurve.branchMatrix_bubbleNode_some_of_ne`), and
  across the subdivided edge of `f` they multiply to the moved branch matrix of `C` at
  `(f, false)`, and to minus that at `(f, true)`
  (`TreeCurve.branchMatrix_bubbleNode_some_false_mul_none_false`,
  `TreeCurve.branchMatrix_bubbleNode_none_true_mul_some_true`). For any branch matrices `M` of
  `C` and `M'` of `C.bubbleNode f` related in this way, by induction along the path in the tree,
  the transition matrices of `C.bubbleNode f` between old components are those of `C`, up to the
  sign of `(f, true)` when the path crosses it
  (`TreeCurve.transitionMatrix_bubbleNode_some_some_of_crosses`,
  `TreeCurve.transitionMatrix_bubbleNode_some_some_of_not_crosses`), and those to and from the
  new sphere go through `C.data.fst f` or `C.data.snd f`, whichever lies on the path
  (`TreeCurve.transitionMatrix_bubbleNode_some_none_of_crosses_false` and its three companions);
  the induction and the transitions from the new sphere share their first step out of it
  (`TreeCurve.transitionMatrix_bubbleNode_none_some_eq_mul_of_crosses_true`,
  `TreeCurve.transitionMatrix_bubbleNode_none_some_eq_mul_of_crosses_false`).
* for an end `v` of a node `f` and a point `z` of `v` that is not special, the components on
  which the cross ratios are computed in the tree `C.markAt v z hz` with a new mark at `z` and in
  the tree `C.bubbleNode f` with a new sphere at `f` correspond: where it is the old component
  `some w` in `C.bubbleNode f`, it is `w` in `C.markAt v z hz`
  (`TreeCurve.crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_some`), and where
  it is the new sphere, it is `v`
  (`TreeCurve.crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_none`).
  Away from `v` the two trees project their marks alike
  (`TreeCurve.pointToward_markAt_eq_pointToward_bubbleNode_of_ne`), and two marks that meet on a
  component `w` of `C.markAt v z hz` meet on `some w` in `C.bubbleNode f`, and on the new sphere
  if `w = v`, since `z` is no special point. Hence, for a branch `e` from `v` to `v'`, the
  components of a quadruple for the new mark on `v` and on `v'` are equal, or they are `v` and
  `v'` (`TreeCurve.crossRatioComponent_markAt_eq_or`).

The matrices `Z e` are parameters here: plain matrices, which are invertible exactly where the
coordinates are Möbius maps.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.branchCoordPoly`: the moved coordinate matrices over
  the polynomial ring of the parameters.
* `SymplecticGeometry.StableCurve.TreeCurve.branchCrossRatios`: the cross ratios of the marks on
  the components `crossRatioComponent C q`, for the moved branch matrices.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open Set Filter Topology TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

universe u

namespace TreeCurve

variable {L : Type u} (C : TreeCurve L)

/-! ### Polynomial dependence on the parameters -/

section Polynomial

open OnePoint

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- **The moved coordinate matrices over the polynomial ring of the parameters.** The variables
`.inl (.inl e)` are the node positions `σ e`, the variables `.inl (.inr f)` the gluing parameters
`τ f`, and the variables `.inr (e, i, j)` the entries of the matrices `Z e`; the matrix of the
branch `e` is `Z e * !![1, σ e; 0, 1]` with these variables. -/
def branchCoordPoly (e : (serreGraph C.data).E) :
    Matrix (Fin 2) (Fin 2)
      (MvPolynomial (((serreGraph C.data).E ⊕ C.Flag) ⊕ (serreGraph C.data).E × Fin 2 × Fin 2) R) :=
  Matrix.of (fun i j ↦ X (.inr (e, i, j))) * !![1, X (.inl (.inl e)); 0, 1]

/-- The definition of the polynomial coordinate matrices. -/
theorem branchCoordPoly_def (e : (serreGraph C.data).E) :
    C.branchCoordPoly (R := R) e =
      Matrix.of (fun i j ↦ X (.inr (e, i, j))) * !![1, X (.inl (.inl e)); 0, 1] :=
  (rfl)

/-- Evaluated at `(σ, τ, Z)`, the polynomial coordinate matrix of `e` is
`Z e * !![1, σ e; 0, 1]`. -/
@[simp]
theorem map_eval_branchCoordPoly (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (σ : (serreGraph C.data).E → R) (τ : C.Flag → R) (e : (serreGraph C.data).E) :
    (C.branchCoordPoly e).map (eval (Sum.elim (Sum.elim σ τ) fun p ↦ Z p.1 p.2.1 p.2.2)) =
      Z e * !![1, σ e; 0, 1] := by
  rw [← RingHom.mapMatrix_apply, branchCoordPoly_def, map_mul]
  congr 1
  · ext i j
    simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- **The branch matrices are polynomial in the parameters**: for the moved coordinate matrices
`Z e * !![1, σ e; 0, 1]`, the branch matrix at `(σ, τ, Z)` is the evaluation there of the branch
matrix of the polynomial coordinate matrices, for every `τ`, `τ f = 0` included. -/
theorem branchMatrix_eq_map_eval (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (σ : (serreGraph C.data).E → R) (τ : C.Flag → R) (e : (serreGraph C.data).E) :
    C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ e =
      (eval (Sum.elim (Sum.elim σ τ) fun p ↦ Z p.1 p.2.1 p.2.2)).mapMatrix
        (C.branchMatrix C.branchCoordPoly (fun f ↦ X (.inl (.inr f))) e) := by
  rw [map_branchMatrix]
  congr 1
  · ext e : 1
    rw [RingHom.mapMatrix_apply, map_eval_branchCoordPoly]
  · ext f
    simp

/-- **The transition matrices of the branch matrices are polynomial in the parameters**, as the
branch matrices are (`TreeCurve.branchMatrix_eq_map_eval`). -/
theorem transitionMatrix_branchMatrix_eq_map_eval
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) (σ : (serreGraph C.data).E → R)
    (τ : C.Flag → R) (v w : C.V) :
    C.transitionMatrix (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) v w =
      (eval (Sum.elim (Sum.elim σ τ) fun p ↦ Z p.1 p.2.1 p.2.2)).mapMatrix
        (C.transitionMatrix (C.branchMatrix C.branchCoordPoly (fun f ↦ X (.inl (.inr f)))) v
          w) := by
  rw [map_transitionMatrix]
  exact congrArg (C.transitionMatrix · v w) (funext (C.branchMatrix_eq_map_eval Z σ τ))

/-- **The vectors of the marks for the branch matrices are polynomial in the parameters**: for
homogeneous coordinates `m j` of the marks given as polynomials in the parameters, the vector of a
mark at `(σ, τ, Z)` is the evaluation there of its vector for the polynomial branch matrices. -/
theorem markVector_branchMatrix_eq_eval_comp
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) (σ : (serreGraph C.data).E → R)
    (τ : C.Flag → R)
    (m : L → Fin 2 →
      MvPolynomial (((serreGraph C.data).E ⊕ C.Flag) ⊕ (serreGraph C.data).E × Fin 2 × Fin 2) R)
    (v : C.V) (i : L) :
    C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ)
        (fun j ↦ eval (Sum.elim (Sum.elim σ τ) fun p ↦ Z p.1 p.2.1 p.2.2) ∘ m j) v i =
      eval (Sum.elim (Sum.elim σ τ) fun p ↦ Z p.1 p.2.1 p.2.2) ∘
        C.markVector (C.branchMatrix C.branchCoordPoly (fun f ↦ X (.inl (.inr f)))) m v i := by
  rw [map_markVector]
  exact congrArg (C.markVector · _ v i) (funext (C.branchMatrix_eq_map_eval Z σ τ))

/-- **The denominators of the cross ratios for the branch matrices are polynomial in the
parameters**: for homogeneous coordinates `m j` of the marks given as polynomials in the
parameters, the denominator `TreeCurve.crossRatioDen` at `(σ, τ, Z)` is the evaluation there of
the denominator for the polynomial branch matrices. -/
theorem crossRatioDen_branchMatrix_eq_eval
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) (σ : (serreGraph C.data).E → R)
    (τ : C.Flag → R)
    (m : L → Fin 2 →
      MvPolynomial (((serreGraph C.data).E ⊕ C.Flag) ⊕ (serreGraph C.data).E × Fin 2 × Fin 2) R)
    (w : C.V) (q : Fin 4 ↪ L) :
    C.crossRatioDen (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ)
        (fun j ↦ eval (Sum.elim (Sum.elim σ τ) fun p ↦ Z p.1 p.2.1 p.2.2) ∘ m j) w q =
      eval (Sum.elim (Sum.elim σ τ) fun p ↦ Z p.1 p.2.1 p.2.2)
        (C.crossRatioDen (C.branchMatrix C.branchCoordPoly (fun f ↦ X (.inl (.inr f)))) m w q) := by
  rw [map_crossRatioDen]
  exact congrArg (C.crossRatioDen · _ w q) (funext (C.branchMatrix_eq_map_eval Z σ τ))

end Polynomial

/-! ### Nonzero gluing parameters -/

section Field

open OnePoint

variable {K : Type*} [Field K]

/-- **The branch matrices of a branch and of its reverse multiply to a nonzero scalar.** If the
matrices `Z e` are invertible and no gluing parameter `τ f` vanishes, the product of the branch
matrices of a branch `e` and of its reverse is `c e.1` times the identity, for some `c` with every
`c f ≠ 0`; by `TreeCurve.branchMatrix_mul_branchMatrix_rev_eq_smul_node`, one can take
`c f = τ f * ((Z (f, false)).det * (Z (f, true)).det)`. -/
theorem exists_branchMatrix_mul_branchMatrix_rev_eq_smul
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K} {τ : C.Flag → K}
    (hτ : ∀ f, τ f ≠ 0) (hZ : ∀ e, (Z e).det ≠ 0) :
    ∃ c : C.Flag → K, (∀ f, c f ≠ 0) ∧ ∀ e,
      C.branchMatrix Z τ e * C.branchMatrix Z τ ((serreGraph C.data).rev e) = c e.1 • 1 :=
  ⟨fun f ↦ τ f * ((Z (f, false)).det * (Z (f, true)).det),
    fun f ↦ mul_ne_zero (hτ f) (mul_ne_zero (hZ _) (hZ _)),
    C.branchMatrix_mul_branchMatrix_rev_eq_smul_node Z τ⟩

/-- **For nonzero gluing parameters and invertible coordinate matrices, the vectors of a mark on
two components correspond**: the vector of the mark of `i` on `v` for the branch matrices is a
nonzero multiple of the transition matrix from `v` to `w` applied to its vector on `w`. -/
theorem exists_markVector_branchMatrix_eq_smul_mulVec
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K} {τ : C.Flag → K}
    (hτ : ∀ f, τ f ≠ 0) (hZ : ∀ e, (Z e).det ≠ 0) (m : L → Fin 2 → K) (v w : C.V) (i : L) :
    ∃ a : K, a ≠ 0 ∧ C.markVector (C.branchMatrix Z τ) m v i =
      a • (C.transitionMatrix (C.branchMatrix Z τ) v w *ᵥ
        C.markVector (C.branchMatrix Z τ) m w i) :=
  have ⟨_, hc, hM⟩ := C.exists_branchMatrix_mul_branchMatrix_rev_eq_smul hτ hZ
  C.exists_markVector_eq_smul_mulVec hc hM m v w i

/-- **The denominator of a finite cross ratio does not vanish at gluing parameters `0`.** Let `y`
be homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero`. If the cross ratio of the tree at the
quadruple `q` is finite, the denominator of the cross ratio of the vectors of the marks of `q` on
`crossRatioComponent C q`, for the branch matrices with all gluing parameters `0`, is nonzero. -/
theorem crossRatioDen_branchMatrix_zero_ne_zero
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K} (y : C.Flag × Bool ⊕ L → Fin 2 → K)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) {q : Fin 4 ↪ L}
    (hq : C.crossRatios q ≠ ∞) :
    C.crossRatioDen (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.crossRatioComponent q) q ≠ 0 := by
  obtain ⟨h01, h23⟩ := C.pointToward_crossRatioComponent_ne_of_crossRatios_ne hq
  rw [crossRatioDen_def]
  exact mul_ne_zero (C.det_markVector_branchMatrix_zero_ne_zero' y hy hZ h01)
    (C.det_markVector_branchMatrix_zero_ne_zero' y hy hZ h23)

/-- **Special points of one component at the same point are equal.** Let `y p` be vectors, one
for each special point `p`, such that two special points of one component whose vectors are
linearly dependent are equal. Then two special points of one component whose vectors give the same
point `OnePoint.ofHomogeneous` of the projective line are equal. (A zero vector is dependent on
every vector, so its special point is the only one of its component.) -/
theorem eq_of_ofHomogeneous_eq (y : C.Flag × Bool ⊕ L → Fin 2 → K)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    {p q : C.Flag × Bool ⊕ L} (hpq : (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1)
    (h : ofHomogeneous (y p) = ofHomogeneous (y q)) : p = q :=
  hy p q hpq (det_eq_zero_of_ofHomogeneous_eq h)

/-- **On a stable tree the vectors of the special points are nonzero.** With `y` as in
`TreeCurve.eq_of_ofHomogeneous_eq`, on a stable tree every component has a second special point,
whose vector is independent of `y p`, so `y p ≠ 0`. -/
theorem ne_zero_of_det_eq_zero_imp_eq [Fintype L] {C : TreeCurve L} (hC : C.IsStable)
    (y : C.Flag × Bool ⊕ L → Fin 2 → K)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q) (p : C.Flag × Bool ⊕ L) : y p ≠ 0 := by
  obtain ⟨z, hz, hne⟩ := exists_ne_of_one_lt_encard
    (Nat.one_lt_ofNat.trans (C.isStable_iff_forall_two_lt_encard.1 hC (C.marking.specialPoint p).1))
    (C.marking.specialPoint p).2
  obtain ⟨q, hq, rfl⟩ := (C.marking.mem_specialPoints_iff_exists_specialPoint).1 hz
  exact Matrix.left_ne_zero_of_det_ne_zero fun h ↦ hne (by rw [hy p q hq.symm h])

/-- **The special points with vectors dependent on a vector of the point of a mark.** With `y` as
in `TreeCurve.eq_of_ofHomogeneous_eq` on a stable tree, let `w ≠ 0` give the same point
`OnePoint.ofHomogeneous` as the vector of the mark `l`. Then the mark `l` is the only special point
of its component whose vector is dependent on `w`. -/
theorem eq_inr_of_det_eq_zero_of_ofHomogeneous_eq [Fintype L] {C : TreeCurve L}
    (hC : C.IsStable) (y : C.Flag × Bool ⊕ L → Fin 2 → K)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    {l : L} {w : Fin 2 → K} (hw : w ≠ 0) (hwl : ofHomogeneous w = ofHomogeneous (y (.inr l)))
    {p : C.Flag × Bool ⊕ L} (hp : (C.marking.specialPoint p).1 = (C.marking.point l).1)
    (h : (Matrix.of ![y p, w]).det = 0) : p = .inr l := by
  refine C.eq_of_ofHomogeneous_eq y hy (by rw [hp, Marking.specialPoint_inr]) ?_
  rw [(ofHomogeneous_eq_ofHomogeneous_iff (C.ne_zero_of_det_eq_zero_imp_eq hC y hy p) hw).2 h,
    hwl]

/-- **Special points at distinct projections have distinct points.** With `y` as in
`TreeCurve.eq_of_ofHomogeneous_eq`, let `p` and `p'` be the special points of a component `w` at
the projections of the marks `i` and `j` onto `w`. If these projections differ, then the vectors
of `p` and `p'` give distinct points `OnePoint.ofHomogeneous` of the projective line. -/
theorem ofHomogeneous_ne_of_pointToward_ne (y : C.Flag × Bool ⊕ L → Fin 2 → K)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    {w : C.V} {i j : L} {p p' : C.Flag × Bool ⊕ L}
    (hp : C.marking.specialPoint p = ⟨w, C.pointToward w i⟩)
    (hp' : C.marking.specialPoint p' = ⟨w, C.pointToward w j⟩)
    (h : C.pointToward w i ≠ C.pointToward w j) :
    ofHomogeneous (y p) ≠ ofHomogeneous (y p') := by
  intro he
  obtain rfl := C.eq_of_ofHomogeneous_eq y hy (by rw [hp, hp']) he
  exact h (eq_of_heq (Sigma.mk.inj (hp.symm.trans hp')).2)

/-- **At gluing parameters `0` the vector of a mark gives the point of its projection.** Let `y`
be homogeneous coordinates of the special points as in
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`, and let `p` be the special point of `v` at
the projection of the mark of `i` onto `v`. If `y p ≠ 0`, then the vector of the mark of `i` on
`v`, for the branch matrices with all gluing parameters `0`, is nonzero, and it is homogeneous
coordinates of the point `OnePoint.ofHomogeneous (y p)` of the projective line. -/
theorem exists_equivProjectivization_ofHomogeneous_eq_mk_markVector [DecidableEq K]
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K} (y : C.Flag × Bool ⊕ L → Fin 2 → K)
    (hy : ∀ p e, (C.marking.specialPoint p).1 = (C.marking.specialPoint (.inl e)).1 →
      (Matrix.of ![y p, y (.inl e)]).det = 0 → p = .inl e)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) {v : C.V} {i : L}
    {p : C.Flag × Bool ⊕ L} (hp : C.marking.specialPoint p = ⟨v, C.pointToward v i⟩)
    (hp0 : y p ≠ 0) :
    ∃ h : C.markVector (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) v i ≠ 0,
      equivProjectivization K (ofHomogeneous (y p)) = Projectivization.mk K _ h := by
  obtain ⟨r, hr, c, hc, hm⟩ := C.exists_markVector_branchMatrix_zero_eq_smul y hy hZ v i
  obtain rfl : r = p := C.marking.specialPoint_injective (hr.trans hp.symm)
  have h0 : C.markVector (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) v i ≠ 0 := by
    rw [hm]
    exact smul_ne_zero hc hp0
  refine ⟨h0, ?_⟩
  rw [← equivProjectivization_ofHomogeneous h0, hm, ofHomogeneous_smul_of_ne_zero hc]

/-! ### One pair of marks with dependent coordinates -/

section Pair

open Matrix

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K}
  (y : C.Flag × Bool ⊕ L → Fin 2 → K) {i₀ j₀ : L}
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 →
      p = q ∨ p = .inr i₀ ∧ q = .inr j₀ ∨ p = .inr j₀ ∧ q = .inr i₀)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy in
/-- Under `hy`, the coordinates of a flag point are independent of those of every other special
point of its component. -/
private theorem eq_inl_of_det_eq_zero_of_pair (p : C.Flag × Bool ⊕ L)
    (e : (serreGraph C.data).E)
    (h : (C.marking.specialPoint p).1 = (C.marking.specialPoint (.inl e)).1)
    (hd : (Matrix.of ![y p, y (.inl e)]).det = 0) : p = .inl e := by
  rcases hy p _ h hd with h | ⟨-, h⟩ | ⟨-, h⟩
  · exact h
  all_goals cases h

include hy hZ in
/-- **At gluing parameters `0`, dependent vectors of marks have the same projection or are those
of `i₀` and `j₀`.** Let `y` be homogeneous coordinates of the special points with
`y (.inl e) = Z e *ᵥ ![0, 1]`, such that two distinct special points of one component have
independent coordinates unless they are the marks of `i₀` and `j₀`. If the vectors of the marks of
`i` and `j` on `v`, for the branch matrices with all gluing parameters `0`, are dependent, then
the two marks have the same projection onto `v`, or they are the marks of `i₀` and `j₀` and both
lie on `v`. -/
theorem pointToward_eq_or_of_det_markVector_branchMatrix_zero_eq_zero {v : C.V} {i j : L}
    (hd : (of ![C.markVector (C.branchMatrix Z 0) (fun k ↦ y (.inr k)) v i,
      C.markVector (C.branchMatrix Z 0) (fun k ↦ y (.inr k)) v j]).det = 0) :
    C.pointToward v i = C.pointToward v j ∨ (i = i₀ ∧ j = j₀ ∨ i = j₀ ∧ j = i₀) ∧
      (C.marking.point i).1 = v ∧ (C.marking.point j).1 = v := by
  obtain ⟨a, ha, c, hc, hi⟩ := C.exists_markVector_branchMatrix_zero_eq_smul y
    (C.eq_inl_of_det_eq_zero_of_pair y hy) hZ v i
  obtain ⟨b, hb, d, hd', hj⟩ := C.exists_markVector_branchMatrix_zero_eq_smul y
    (C.eq_inl_of_det_eq_zero_of_pair y hy) hZ v j
  rw [hi, hj, det_of_smul_smul] at hd
  have hab := (mul_eq_zero.1 hd).resolve_left (mul_ne_zero hc hd')
  have hfst (r : L) (h : C.marking.specialPoint (.inr r) = ⟨v, C.pointToward v i⟩ ∨
      C.marking.specialPoint (.inr r) = ⟨v, C.pointToward v j⟩) : (C.marking.point r).1 = v := by
    rw [← Marking.specialPoint_inr]
    rcases h with h | h <;> exact congrArg Sigma.fst h
  rcases hy a b ((congrArg Sigma.fst ha).trans (congrArg Sigma.fst hb).symm) hab with
    rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (congrArg Sigma.snd (ha.symm.trans hb))
  all_goals
    obtain rfl := C.eq_of_point_eq_pointToward ((C.marking.specialPoint_inr _).symm.trans ha)
    obtain rfl := C.eq_of_point_eq_pointToward ((C.marking.specialPoint_inr _).symm.trans hb)
    simp [hfst _ (Or.inl ha), hfst _ (Or.inr hb)]

include hy hZ in
/-- **At gluing parameters `0`, the vector of a mark of a quadruple is dependent on that of at most
one other.** Let `y` be homogeneous coordinates of the special points with
`y (.inl e) = Z e *ᵥ ![0, 1]`, such that two distinct special points of one component have
independent coordinates unless they are the marks of `i₀` and `j₀`. For the branch matrices with
all gluing parameters `0`, let `a`, `b`, `d` be pairwise distinct. If the vectors of the marks of
`q a` and `q b` on `crossRatioComponent C q` are dependent, then those of `q b` and `q d` are
independent. -/
theorem det_markVector_branchMatrix_zero_ne_zero_of_det_eq_zero (q : Fin 4 ↪ L) {a b d : Fin 4}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (h : (of ![C.markVector (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.crossRatioComponent q)
        (q a),
      C.markVector (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.crossRatioComponent q)
        (q b)]).det = 0) :
    (of ![C.markVector (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.crossRatioComponent q) (q b),
      C.markVector (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.crossRatioComponent q)
        (q d)]).det ≠
        0 := by
  obtain ⟨h01, h02, h12⟩ := C.pairwise_ne_pointToward_crossRatioComponent q
  set w := C.crossRatioComponent q
  -- Dependent vectors of marks have equal projections or are those of the marks `i₀` and `j₀`
  -- on `w`, and a mark of `q` on `w` is the only one of `q` that projects to its point.
  have hO (k l : Fin 4) (hk : (C.marking.point (q k)).1 = w)
      (h : C.pointToward w (q k) = C.pointToward w (q l)) : k = l :=
    q.injective (eq_of_pointToward_eq_of_fst_eq hk h)
  have hq (k l : Fin 4) : q k = q l ↔ k = l := q.injective.eq_iff
  intro h'
  rcases C.pointToward_eq_or_of_det_markVector_branchMatrix_zero_eq_zero y hy hZ h with
    h | ⟨h, -, hl⟩ <;>
    rcases C.pointToward_eq_or_of_det_markVector_branchMatrix_zero_eq_zero y hy hZ h' with
      h' | ⟨h', hk', -⟩
  all_goals grind

include hy hZ in
/-- **At gluing parameters `0`, the numerator and the denominator of a cross ratio do not vanish
together.** Let `y` be homogeneous coordinates of the special points with
`y (.inl e) = Z e *ᵥ ![0, 1]`, such that two distinct special points of one component have
independent coordinates unless they are the marks of `i₀` and `j₀`. Then for the branch matrices
with all gluing parameters `0`, the numerator or the denominator of the cross ratio of the vectors
of the marks of a quadruple `q` on `crossRatioComponent C q` is nonzero. -/
theorem crossRatioNum_ne_zero_or_crossRatioDen_ne_zero_branchMatrix_zero (q : Fin 4 ↪ L) :
    C.crossRatioNum (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.crossRatioComponent q) q ≠ 0 ∨
      C.crossRatioDen (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.crossRatioComponent q) q ≠
        0 := by
  have H (a b d : Fin 4) :=
    C.det_markVector_branchMatrix_zero_ne_zero_of_det_eq_zero y hy hZ q (a := a) (b := b) (d := d)
  have hs {u u' : Fin 2 → K} (h : (of ![u, u']).det = 0) : (of ![u', u]).det = 0 := by
    rw [det_of_swap, h, neg_zero]
  rw [crossRatioNum_def, crossRatioDen_def]
  by_contra! h
  obtain ⟨hN, hN'⟩ := h
  rcases mul_eq_zero.1 hN with hN | hN <;> rcases mul_eq_zero.1 hN' with hN' | hN'
  · exact H 2 1 0 (by decide) (by decide) (by decide) hN (hs hN')
  · exact H 1 2 3 (by decide) (by decide) (by decide) (hs hN) hN'
  · exact H 3 0 1 (by decide) (by decide) (by decide) (hs hN) hN'
  · exact H 0 3 2 (by decide) (by decide) (by decide) hN (hs hN')

include hy in
/-- Under `hy`, the coordinates of the special points of `crossRatioComponent C q` at the
projections of the marks of `q` are nonzero: a zero vector would be dependent on the coordinates of
the three distinct special points at the projections of `q 0`, `q 1`, `q 2`, and `hy` allows at most
one such partner besides the point itself. -/
theorem ne_zero_of_specialPoint_eq_pointToward_crossRatioComponent (q : Fin 4 ↪ L)
    {p : Fin 4 → C.Flag × Bool ⊕ L}
    (hp : ∀ k, C.marking.specialPoint (p k) =
      ⟨C.crossRatioComponent q, C.pointToward (C.crossRatioComponent q) (q k)⟩) (k : Fin 4) :
    y (p k) ≠ 0 := by
  obtain ⟨h01, h02, h12⟩ := C.pairwise_ne_pointToward_crossRatioComponent q
  intro hz
  have hd (l : Fin 4) := hy (p k) (p l) (by rw [hp k, hp l]) (by simp [hz, det_fin_two])
  have := hd 0
  have := hd 1
  have := hd 2
  grind

include hy in
/-- **At gluing parameters `0`, no three of the points of the special points at the projections
of a quadruple coincide.** Let `y` be homogeneous coordinates of the special points such that two
distinct special points of one component have independent coordinates unless they are the marks
of `i₀` and `j₀`, and let `p k` be the special point of `crossRatioComponent C q` at the projection
of the mark of `q k` onto it. For pairwise distinct `a`, `b`, `d`, if the points
`OnePoint.ofHomogeneous (y (p a))` and `OnePoint.ofHomogeneous (y (p b))` agree, then
`OnePoint.ofHomogeneous (y (p d))` is not that point. -/
theorem ofHomogeneous_ne_of_ofHomogeneous_eq_of_pair (q : Fin 4 ↪ L)
    {p : Fin 4 → C.Flag × Bool ⊕ L}
    (hp : ∀ k, C.marking.specialPoint (p k) =
      ⟨C.crossRatioComponent q, C.pointToward (C.crossRatioComponent q) (q k)⟩) {a b d : Fin 4}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (h : ofHomogeneous (y (p a)) = ofHomogeneous (y (p b))) :
    ofHomogeneous (y (p b)) ≠ ofHomogeneous (y (p d)) := by
  obtain ⟨h01, h02, h12⟩ := C.pairwise_ne_pointToward_crossRatioComponent q
  -- A mark of `q` is the only mark at its special point, and equal special points have equal
  -- projections.
  have hm (k : Fin 4) (r : L) (h : p k = .inr r) : r = q k :=
    C.eq_of_point_eq_pointToward ((C.marking.specialPoint_inr r).symm.trans (h ▸ hp k))
  have hpt (k l : Fin 4) (h : p k = p l) :
      C.pointToward (C.crossRatioComponent q) (q k) =
        C.pointToward (C.crossRatioComponent q) (q l) := by
    have hl := hp l
    rw [← h, hp k] at hl
    exact eq_of_heq (Sigma.mk.inj hl).2
  have hq (k l : Fin 4) : q k = q l ↔ k = l := q.injective.eq_iff
  intro h'
  rcases hy (p a) (p b) (by rw [hp a, hp b]) (det_eq_zero_of_ofHomogeneous_eq h) with
    h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases hy (p b) (p d) (by rw [hp b, hp d]) (det_eq_zero_of_ofHomogeneous_eq h') with
    h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have := hpt a b h1
    have := hpt b d h3
    grind
  all_goals
    have := hm a
    have := hm b
    have := hm d
    grind

include hy hZ in
/-- **At gluing parameters `0` the cross ratios for the branch matrices are the extended cross
ratios of the special points, when two marks of one component may share their coordinates.** Let
`y` be homogeneous coordinates of the special points with `y (.inl e) = Z e *ᵥ ![0, 1]`, such that
two distinct special points of one component have independent coordinates unless they are the
marks of `i₀` and `j₀`, and let `p k` be the special point of `crossRatioComponent C q` at the
projection of the mark of `q k` onto it. Then the quotient `projDiv` of the numerator by the
denominator of the cross ratio of the vectors of the marks of `q` on `crossRatioComponent C q`, for
the branch matrices with all gluing parameters `0`, is the extended cross ratio
`OnePoint.crossRatioExtend` of the points `OnePoint.ofHomogeneous (y (p k))`, of which no three
coincide. With `i₀ = j₀`, where the first three of these points are pairwise distinct, this gives
`TreeCurve.projDiv_crossRatioNum_branchMatrix_zero`. -/
theorem projDiv_crossRatioNum_branchMatrix_zero_eq_crossRatioExtend [DecidableEq K]
    (q : Fin 4 ↪ L) {p : Fin 4 → C.Flag × Bool ⊕ L}
    (hp : ∀ k, C.marking.specialPoint (p k) =
      ⟨C.crossRatioComponent q, C.pointToward (C.crossRatioComponent q) (q k)⟩) :
    projDiv ↑(C.crossRatioNum (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.crossRatioComponent q) q)
        ↑(C.crossRatioDen (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.crossRatioComponent q) q) =
      crossRatioExtend fun k ↦ ofHomogeneous (y (p k)) := by
  set v : Fin 4 → Fin 2 → K := fun k ↦
    C.markVector (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.crossRatioComponent q) (q k)
  choose hv0 hmk using fun k ↦ C.exists_equivProjectivization_ofHomogeneous_eq_mk_markVector y
    (C.eq_inl_of_det_eq_zero_of_pair y hy) hZ (hp k)
    (C.ne_zero_of_specialPoint_eq_pointToward_crossRatioComponent y hy q hp k)
  rw [crossRatioExtend_eq_det (v := v) hv0 hmk <|
    Function.noThreeCoincide_iff.2 fun a b d hab had hbd hpab ↦
      C.ofHomogeneous_ne_of_ofHomogeneous_eq_of_pair y hy q hp hab had hbd hpab,
    crossRatioNum_def,
    crossRatioDen_def]

end Pair

/-- **The cross ratios for the branch matrices at gluing parameters `0` are those of the special
points.** Let `y` be homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero`, and let `p k` be the special point of
`crossRatioComponent C q` at the projection of the mark of `q k` onto it. Then the quotient
`projDiv` of the numerator by the denominator of the cross ratio of the vectors of the marks of `q`
on `crossRatioComponent C q`, for the branch matrices with all gluing parameters `0`, is the cross
ratio of the points `OnePoint.ofHomogeneous (y (p k))`. -/
theorem projDiv_crossRatioNum_branchMatrix_zero [DecidableEq K]
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K} (y : C.Flag × Bool ⊕ L → Fin 2 → K)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) (q : Fin 4 ↪ L)
    {p : Fin 4 → C.Flag × Bool ⊕ L}
    (hp : ∀ k, C.marking.specialPoint (p k) =
      ⟨C.crossRatioComponent q, C.pointToward (C.crossRatioComponent q) (q k)⟩) :
    projDiv ↑(C.crossRatioNum (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.crossRatioComponent q) q)
        ↑(C.crossRatioDen (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.crossRatioComponent q) q) =
      crossRatio (ofHomogeneous (y (p 0))) (ofHomogeneous (y (p 1))) (ofHomogeneous (y (p 2)))
        (ofHomogeneous (y (p 3))) := by
  obtain ⟨h01, h02, h12⟩ := C.pairwise_ne_pointToward_crossRatioComponent q
  have hpt {k l : Fin 4}
      (h : C.pointToward (C.crossRatioComponent q) (q k) ≠
        C.pointToward (C.crossRatioComponent q) (q l)) :
      ofHomogeneous (y (p k)) ≠ ofHomogeneous (y (p l)) :=
    C.ofHomogeneous_ne_of_pointToward_ne y hy (hp k) (hp l) h
  -- This is the case `i₀ = j₀` of the statement for one pair of dependent marks.
  rw [C.projDiv_crossRatioNum_branchMatrix_zero_eq_crossRatioExtend y (i₀ := q 0) (j₀ := q 0)
    (fun a b hab hd ↦ .inl (hy a b hab hd)) hZ q hp]
  exact crossRatioExtend_of_pairwise_ne (x := fun k ↦ ofHomogeneous (y (p k))) (hpt h01) (hpt h02)
    (hpt h12)

/-- **At gluing parameters `0` the cross ratios for the branch matrices are those of the tree
with the special points at the points of their coordinates.** Let `y` be homogeneous coordinates
of the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero`. Then the
quotient `projDiv` of the numerator by the denominator of the cross ratio of the vectors of the
marks of a quadruple `q` on `crossRatioComponent C q`, for the branch matrices with all gluing
parameters `0`, is the cross ratio at `q` of the tree of spheres in which each special point `p`
is moved to `OnePoint.ofHomogeneous (y p)`; for the plumbing matrices this is
`TreeCurve.plumbCrossRatios_eq_crossRatios_stratumDeform`. -/
theorem projDiv_crossRatioNum_branchMatrix_zero_eq_crossRatios
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} (y : C.Flag × Bool ⊕ L → Fin 2 → ℂ)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) (q : Fin 4 ↪ L) :
    projDiv ↑(C.crossRatioNum (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.crossRatioComponent q) q)
        ↑(C.crossRatioDen (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.crossRatioComponent q) q) =
      (C.moveSpecialPoints (fun p ↦ ofHomogeneous (y p))
        fun _ _ ↦ C.eq_of_ofHomogeneous_eq y hy).crossRatios q := by
  obtain ⟨h01, h02, h12⟩ := C.pairwise_ne_pointToward_crossRatioComponent q
  set w := C.crossRatioComponent q
  have hx : ∀ p p', (C.marking.specialPoint p).1 = (C.marking.specialPoint p').1 →
      ofHomogeneous (y p) = ofHomogeneous (y p') → p = p' :=
    fun _ _ ↦ C.eq_of_ofHomogeneous_eq y hy
  choose p hp _ _ _ using fun k ↦ C.exists_markVector_branchMatrix_zero_eq_smul y
      (fun p e ↦ hy p (.inl e)) hZ w (q k)
  -- In the moved tree, the projection of the mark of `q k` onto `w` is the point of `y (p k)`.
  have hpt (k : Fin 4) : (C.moveSpecialPoints _ hx).pointToward w (q k) = ofHomogeneous (y (p k)) :=
    pointToward_moveSpecialPoints hx (hp k)
  have hD {k l : Fin 4} (h : C.pointToward w (q k) ≠ C.pointToward w (q l)) :
      (C.moveSpecialPoints _ hx).pointToward w (q k) ≠
        (C.moveSpecialPoints _ hx).pointToward w (q l) := by
    rw [hpt, hpt]
    exact C.ofHomogeneous_ne_of_pointToward_ne y hy (hp k) (hp l) h
  rw [C.projDiv_crossRatioNum_branchMatrix_zero y hy hZ q hp,
    crossRatios_eq_crossRatio (hD h01) (hD h02) (hD h12), hpt, hpt, hpt, hpt]

end Field

/-! ### The denominators of the cross ratios near gluing parameters `0` -/

section CrossRatio

open OnePoint

open Matrix

/-- **The moved branch matrices are continuous in the parameters**: for fixed coordinate
matrices `Z`, the branch matrices of the moved coordinate matrices `Z e * !![1, σ e; 0, 1]` and
the gluing parameters `τ` depend continuously on `(σ, τ)`. -/
theorem continuous_branchMatrix_moved {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) :
    Continuous fun στ : ((serreGraph C.data).E → R) × (C.Flag → R) ↦
      C.branchMatrix (fun e ↦ Z e * !![1, στ.1 e; 0, 1]) στ.2 :=
  C.continuous_branchMatrix.comp (f := fun στ : ((serreGraph C.data).E → R) × (C.Flag → R) ↦
    ((fun e ↦ Z e * !![1, στ.1 e; 0, 1]), στ.2)) (by fun_prop)

/-- **The denominators of the cross ratios for the branch matrices do not vanish near `0`.** For
coordinate matrices `Z` and homogeneous coordinates `m` of the marks, if the denominator of the
cross ratio of the quadruple `q` on `w` for the branch matrices of `Z` at gluing parameters `0`
is nonzero, then so is the denominator for the moved coordinate matrices
`Z e * !![1, σ e; 0, 1]` and the gluing parameters `τ`, for all `(σ, τ)` near `0`. -/
theorem eventually_crossRatioDen_branchMatrix_ne_zero
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (m : L → Fin 2 → ℂ) {w : C.V}
    {q : Fin 4 ↪ L} (h0 : C.crossRatioDen (C.branchMatrix Z 0) m w q ≠ 0) :
    ∀ᶠ στ : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ) in 𝓝 0,
      C.crossRatioDen (C.branchMatrix (fun e ↦ Z e * !![1, στ.1 e; 0, 1]) στ.2) m w q ≠ 0 := by
  have hM := C.continuous_branchMatrix_moved Z
  have hc : Continuous fun στ : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ) ↦
      C.crossRatioDen (C.branchMatrix (fun e ↦ Z e * !![1, στ.1 e; 0, 1]) στ.2) m w q := by
    simp only [crossRatioDen_def]
    exact (C.continuous_det_markVector hM continuous_const w _ _).mul
      (C.continuous_det_markVector hM continuous_const w _ _)
  refine hc.continuousAt.eventually_ne ?_
  simpa only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, branchMatrix_mul_one_fin_two] using h0

/-- **Near `(σ, τ) = (0, 0)` the denominators of finite cross ratios do not vanish.** Let `y` be
homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero`. If the cross ratio of the tree at the
quadruple `q` is finite, the denominator of the cross ratio of the vectors of the marks of `q` on
`crossRatioComponent C q`, for the moved coordinate matrices `Z e * !![1, σ e; 0, 1]` and the gluing
parameters `τ`, is nonzero for all `(σ, τ)` near `0`; for the plumbing matrices this is
`TreeCurve.eventually_eval_plumbDen_ne_zero`. -/
theorem eventually_crossRatioDen_branchMatrix_ne_zero_of_crossRatios_ne
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} (y : C.Flag × Bool ⊕ L → Fin 2 → ℂ)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) {q : Fin 4 ↪ L}
    (hq : C.crossRatios q ≠ ∞) :
    ∀ᶠ στ : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ) in 𝓝 0,
      C.crossRatioDen (C.branchMatrix (fun e ↦ Z e * !![1, στ.1 e; 0, 1]) στ.2)
        (fun j ↦ y (.inr j)) (C.crossRatioComponent q) q ≠ 0 :=
  C.eventually_crossRatioDen_branchMatrix_ne_zero Z _
    (C.crossRatioDen_branchMatrix_zero_ne_zero y hy hZ hq)

end CrossRatio

/-! ### Continuity and moduli-set membership of the cross ratios near `(0, 0, m₀)` -/

section Moved

open OnePoint

open Matrix

/-- **The cross ratios of the marks for the moved branch matrices**: at a quadruple `q`, the cross
ratio of the vectors of the marks on `crossRatioComponent C q`, for the branch matrices of the moved
coordinate matrices `Z e * !![1, σ e; 0, 1]` and the gluing parameters `τ`, the marks having the
homogeneous coordinates `m`. -/
def branchCrossRatios (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ)
    (σ : (serreGraph C.data).E → ℂ) (τ : C.Flag → ℂ) (m : L → Fin 2 → ℂ) :
    (Fin 4 ↪ L) → OnePoint ℂ :=
  fun q ↦ projDiv
    (C.crossRatioNum (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) m
      (C.crossRatioComponent q) q : ℂ)
    (C.crossRatioDen (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) m
      (C.crossRatioComponent q) q : ℂ)

/-- The definition of the cross ratios of the marks for the moved branch matrices. -/
theorem branchCrossRatios_def (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ)
    (σ : (serreGraph C.data).E → ℂ) (τ : C.Flag → ℂ) (m : L → Fin 2 → ℂ) :
    C.branchCrossRatios Z σ τ m = fun q ↦ projDiv
      (C.crossRatioNum (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) m
        (C.crossRatioComponent q) q : ℂ)
      (C.crossRatioDen (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) m
        (C.crossRatioComponent q) q : ℂ) :=
  (rfl)

/-- **The moved branch matrices of a branch and of its reverse multiply to a nonzero scalar.**
If the matrices `Z e` are invertible and no gluing parameter `τ f` vanishes, then for the moved
coordinate matrices `Z e * !![1, σ e; 0, 1]` the product of the branch matrices of a branch `e`
and of its reverse is `c e.1` times the identity, for some `c` with every `c f ≠ 0`. -/
theorem exists_branchMatrix_moved_mul_branchMatrix_rev_eq_smul
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} (hdet : ∀ e, (Z e).det ≠ 0)
    (σ : (serreGraph C.data).E → ℂ) {τ : C.Flag → ℂ} (hτ : ∀ f, τ f ≠ 0) :
    ∃ c : C.Flag → ℂ, (∀ f, c f ≠ 0) ∧ ∀ e,
      C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ e *
        C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ ((serreGraph C.data).rev e) =
          c e.1 • 1 :=
  C.exists_branchMatrix_mul_branchMatrix_rev_eq_smul hτ fun e ↦ by
    simpa [Matrix.det_mul, Matrix.det_fin_two_of] using hdet e

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ L → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hZ in
/-- **At `σ = 0`, `τ = 0` the cross ratios for the moved branch matrices are those of the tree
with the special points at the points of their coordinates.** Let `y` be homogeneous coordinates
of the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero`. Then the
cross ratios `TreeCurve.branchCrossRatios C Z 0 0 m` of the marks with the coordinates
`m j = y (.inr j)` are those of the tree in which each special point `p` is moved to
`OnePoint.ofHomogeneous (y p)`; pointwise, this is
`TreeCurve.projDiv_crossRatioNum_branchMatrix_zero_eq_crossRatios`. -/
theorem branchCrossRatios_zero_eq_crossRatios :
    C.branchCrossRatios Z 0 0 (fun j ↦ y (.inr j)) =
      (C.moveSpecialPoints (fun p ↦ ofHomogeneous (y p))
        fun _ _ ↦ C.eq_of_ofHomogeneous_eq y hy).crossRatios := by
  funext q
  rw [branchCrossRatios_def]
  simp only [Pi.zero_apply, branchMatrix_mul_one_fin_two]
  exact C.projDiv_crossRatioNum_branchMatrix_zero_eq_crossRatios y hy hZ q

include hy hZ in
/-- **The cross ratios for the moved branch matrices lie in the space of stable curves near
`(0, 0, m₀)`.** Let `C` be stable, let the matrices `Z e` be invertible, and let `y` be
homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero`. Then the cross ratios
`TreeCurve.branchCrossRatios C Z σ τ m` of the marks with homogeneous coordinates `m`, for the
moved coordinate matrices `Z e * !![1, σ e; 0, 1]` and the gluing parameters `τ`, lie in
`moduliSet L` for all `((σ, τ), m)` near `((0, 0), m₀)`, where `m₀ j = y (.inr j)`: they are
limits of the cross ratios at parameters where no gluing parameter vanishes, which are those of
configurations. -/
theorem eventually_branchCrossRatios_mem_moduliSet [Fintype L] (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr j)),
      C.branchCrossRatios Z p.1.1 p.1.2 p.2 ∈ moduliSet L := by
  simp only [branchCrossRatios_def]
  -- Parameters with no gluing parameter zero are dense.
  have hD : Dense {p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (L → Fin 2 → ℂ) |
      ∀ f, p.1.2 f ≠ 0} := by
    simpa using ((dense_setOf_forall_ne (0 : C.Flag → ℂ)).preimage isOpenMap_snd).preimage
      isOpenMap_fst
  -- There the branch matrices of a branch and of its reverse multiply to a nonzero scalar.
  have hM (p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (L → Fin 2 → ℂ)) : p ∈ closure
      {p' : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (L → Fin 2 → ℂ) |
        ∃ c : C.Flag → ℂ, (∀ f, c f ≠ 0) ∧ ∀ e,
          C.branchMatrix (fun e ↦ Z e * !![1, p'.1.1 e; 0, 1]) p'.1.2 e *
            C.branchMatrix (fun e ↦ Z e * !![1, p'.1.1 e; 0, 1]) p'.1.2
              ((serreGraph C.data).rev e) = c e.1 • 1} := by
    exact closure_mono (fun p' h ↦ C.exists_branchMatrix_moved_mul_branchMatrix_rev_eq_smul hdet
      p'.1.1 h) (hD p)
  refine C.eventually_projDiv_crossRatioNum_mem_moduliSet (C.three_le_card_of_isStable hC)
    ((C.continuous_branchMatrix_moved Z).comp continuous_fst) continuous_snd C.crossRatioComponent
    (fun v i ↦ ?_) (fun q ↦ ?_) (fun i j hij ↦ ?_) (Eventually.of_forall hM)
  all_goals simp only [Function.comp_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    branchMatrix_mul_one_fin_two]
  · obtain ⟨j, -, -, hj, -⟩ := exists_pointToward_ne_ne hC v (C.pointToward v i)
    exact C.markVector_branchMatrix_zero_ne_zero y hy hZ (Ne.symm hj)
  · obtain ⟨h01, h02, h12⟩ := C.pairwise_ne_pointToward_crossRatioComponent q
    exact ⟨C.det_markVector_branchMatrix_zero_ne_zero' y hy hZ h01,
      C.det_markVector_branchMatrix_zero_ne_zero' y hy hZ h02,
      C.det_markVector_branchMatrix_zero_ne_zero' y hy hZ h12⟩
  · exact C.det_markVector_branchMatrix_zero_ne_zero' y hy hZ (pointToward_fst_ne hij)

end Moved

/-! ### Continuity and moduli-set membership for one pair of dependent marks -/

section PairMoved

open Matrix

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ L → Fin 2 → ℂ) {i₀ j₀ : L}
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 →
      p = q ∨ p = .inr i₀ ∧ q = .inr j₀ ∨ p = .inr j₀ ∧ q = .inr i₀)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy hZ in
/-- **The cross ratios for the moved branch matrices are continuous near `(0, 0, m₀)` when two
marks of one component may share their coordinates.** Let `y` be homogeneous coordinates of the
special points with `y (.inl e) = Z e *ᵥ ![0, 1]`, such that two distinct special points of one
component have independent coordinates unless they are the marks of `i₀` and `j₀`. Then the cross
ratios `TreeCurve.branchCrossRatios C Z σ τ m` are continuous in `((σ, τ), m)` at every point
near `((0, 0), m₀)`, where `m₀ j = y (.inr j)`. -/
theorem eventually_continuousAt_branchCrossRatios_of_pair [Finite L] :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr j)),
      ContinuousAt (fun p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (L → Fin 2 → ℂ) ↦
        C.branchCrossRatios Z p.1.1 p.1.2 p.2) p := by
  simp only [branchCrossRatios_def]
  refine C.eventually_continuousAt_projDiv_crossRatioNum_of_ne_zero
    ((C.continuous_branchMatrix_moved Z).comp continuous_fst) continuous_snd C.crossRatioComponent
    fun q ↦ ?_
  simp only [Function.comp_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    branchMatrix_mul_one_fin_two]
  exact C.crossRatioNum_ne_zero_or_crossRatioDen_ne_zero_branchMatrix_zero y hy hZ q

include hy hZ in
/-- **The cross ratios for the moved branch matrices lie in the space of stable curves near
`(0, 0, m₀)` when two marks of one component may share their coordinates.** Let `C` be stable,
let the matrices `Z e` be invertible, let `i₀ ≠ j₀` be marks of one component, and let `y` be
homogeneous coordinates of the special points with `y (.inl e) = Z e *ᵥ ![0, 1]`, such that two
distinct special points of one component have independent coordinates unless they are the marks
of `i₀` and `j₀`. Then the cross ratios `TreeCurve.branchCrossRatios C Z σ τ m` lie in
`moduliSet L` for all `((σ, τ), m)` near `((0, 0), m₀)`, where `m₀ j = y (.inr j)`: they are
limits of the cross ratios at parameters where no gluing parameter vanishes and `m i₀`, `m j₀`
are independent, which are those of configurations. -/
theorem eventually_branchCrossRatios_mem_moduliSet_of_pair [Fintype L] (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) (hij₀ : i₀ ≠ j₀)
    (hv₀ : (C.marking.point i₀).1 = (C.marking.point j₀).1) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr j)),
      C.branchCrossRatios Z p.1.1 p.1.2 p.2 ∈ moduliSet L := by
  simp only [branchCrossRatios_def]
  have hM := (C.continuous_branchMatrix_moved Z).comp
    (continuous_fst (X := ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) (Y := L → Fin 2 → ℂ))
  have hm := continuous_snd (X := ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ))
    (Y := L → Fin 2 → ℂ)
  -- Near `p₀`, the vectors of two marks on a component are independent where they are at `p₀`.
  have hA : ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr j)),
      ∀ v i j, (of ![C.markVector (C.branchMatrix Z 0) (fun k ↦ y (.inr k)) v i,
        C.markVector (C.branchMatrix Z 0) (fun k ↦ y (.inr k)) v j]).det ≠ 0 →
      (of ![C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2 v i,
        C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2 v j]).det ≠
          0 := by
    refine eventually_all.2 fun v ↦ eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    by_cases h : (of ![C.markVector (C.branchMatrix Z 0) (fun k ↦ y (.inr k)) v i,
        C.markVector (C.branchMatrix Z 0) (fun k ↦ y (.inr k)) v j]).det = 0
    · exact Eventually.of_forall fun _ h' ↦ absurd h h'
    refine (C.eventually_det_markVector_ne_zero hM hm ?_).mono fun _ h' _ ↦ h'
    simpa only [Function.comp_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
      branchMatrix_mul_one_fin_two] using h
  -- Parameters with no gluing parameter zero and `m i₀`, `m j₀` independent are dense.
  have hG : Dense ({p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (L → Fin 2 → ℂ) |
      ∀ f, p.1.2 f ≠ 0} ∩
        {p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (L → Fin 2 → ℂ) |
          (of ![p.2 i₀, p.2 j₀]).det ≠ 0}) := by
    refine Dense.inter_of_isOpen_right ?_ ?_ ?_
    · simpa using ((dense_setOf_forall_ne (0 : C.Flag → ℂ)).preimage isOpenMap_snd).preimage
        isOpenMap_fst
    · exact (Matrix.dense_setOf_det_ne_zero hij₀).preimage isOpenMap_snd
    · refine isOpen_ne_fun ?_ continuous_const
      simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
      fun_prop
  -- There the conditions of `TreeCurve.projDiv_crossRatioNum_mem_range` hold near `p₀`.
  have hgood : ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr j)),
      p ∈ ({p | ∀ f, p.1.2 f ≠ 0} ∩ {p | (of ![p.2 i₀, p.2 j₀]).det ≠ 0}) →
      (∃ c : C.Flag → ℂ, (∀ f, c f ≠ 0) ∧ ∀ e,
        C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2 e *
          C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2
            ((serreGraph C.data).rev e) = c e.1 • 1) ∧
      ∀ v i j, i ≠ j →
        (of ![C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2 v i,
          C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2 v
            j]).det ≠ 0 := by
    filter_upwards [hA] with p hp ⟨hτ, hm₀⟩
    obtain ⟨c, hc, hMc⟩ := C.exists_branchMatrix_moved_mul_branchMatrix_rev_eq_smul hdet p.1.1 hτ
    refine ⟨⟨c, hc, hMc⟩, fun v i j hij ↦
      C.det_markVector_ne_zero_of_det_markVector_ne_zero hc hMc _ v (w := (C.marking.point i).1)
        ?_⟩
    by_cases hex : i = i₀ ∧ j = j₀ ∨ i = j₀ ∧ j = i₀
    · rcases hex with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [markVector_fst, hv₀, markVector_fst]
        exact hm₀
      · rw [markVector_fst, ← hv₀, markVector_fst, det_of_swap, neg_ne_zero]
        exact hm₀
    refine hp _ _ _ fun h ↦ ?_
    rcases C.pointToward_eq_or_of_det_markVector_branchMatrix_zero_eq_zero y hy hZ h with
      h | ⟨h, -⟩
    exacts [pointToward_fst_ne hij h, hex h]
  have hv (p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (L → Fin 2 → ℂ))
      (h : ∀ v i j, i ≠ j →
        (of ![C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2 v i,
          C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2 v
            j]).det ≠ 0) (v : C.V) (i : L) :
      C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2 v i ≠ 0 := by
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card
      (lt_of_lt_of_le (by norm_num) (C.three_le_card_of_isStable hC)) i
    exact left_ne_zero_of_det_ne_zero (h v i j hj.symm)
  refine C.eventually_projDiv_crossRatioNum_mem_moduliSet_of_ne_zero
    (C.three_le_card_of_isStable hC) hM hm C.crossRatioComponent (fun q ↦ ?_) ?_
  · simp only [Function.comp_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
      branchMatrix_mul_one_fin_two]
    exact C.crossRatioNum_ne_zero_or_crossRatioDen_ne_zero_branchMatrix_zero y hy hZ q
  -- Near `p₀` the conditions hold near every dense parameter, so every parameter is a limit of
  -- such parameters.
  filter_upwards [hgood.eventually_nhds] with p hp
  refine mem_closure_iff_nhds.2 fun t ht ↦ ?_
  obtain ⟨x, hxG, hxt⟩ := hG.inter_nhds_nonempty (inter_mem ht hp)
  obtain ⟨⟨c, hc, hMc⟩, hx⟩ := hxt.2 hxG
  refine ⟨x, hxt.1, ⟨c, hc, hMc⟩, hv x hx, fun q ↦ ⟨?_, ?_, ?_⟩, fun i j hij ↦ hx _ i j hij⟩
  all_goals exact hx _ _ _ (q.injective.ne (by decide))

end PairMoved

/-! ### Maps to the moduli space given by the cross ratios -/

section ToModuli

variable [Fintype L] {X : Type*} [TopologicalSpace X]
  {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}

/-- **A map to the moduli space given near a point by the cross ratios of `C` is continuous
there, within a set.** Let `Φ : X → ((σ, τ), m)` be a map to the parameters of `C`, continuous at
`x` within `s`, with `x ∈ s`, such that the cross ratios `TreeCurve.branchCrossRatios C Z σ τ m`
are continuous in `((σ, τ), m)` at `Φ x`. Then a map `g : X → Moduli L` whose cross ratios are
those at `Φ y` for `y` near `x` in `s` is continuous at `x` within `s`. -/
theorem continuousWithinAt_of_eventually_coe_eq_branchCrossRatios
    {Φ : X → (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (L → Fin 2 → ℂ)}
    {g : X → Moduli L} {s : Set X} {x : X}
    (hc : ContinuousAt (fun p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
      (L → Fin 2 → ℂ) ↦ C.branchCrossRatios Z p.1.1 p.1.2 p.2) (Φ x))
    (hΦ : ContinuousWithinAt Φ s x)
    (hg : ∀ᶠ y in 𝓝[s] x, (g y : (Fin 4 ↪ L) → OnePoint ℂ) =
      C.branchCrossRatios Z (Φ y).1.1 (Φ y).1.2 (Φ y).2)
    (hx : x ∈ s) : ContinuousWithinAt g s x :=
  IsInducing.subtypeVal.continuousWithinAt_iff.2
    ((hc.comp_continuousWithinAt hΦ).congr_of_eventuallyEq_of_mem hg hx)

/-- **A map to the moduli space given near a point by the cross ratios of `C` is continuous
there.** Let `Φ : X → ((σ, τ), m)` be a map to the parameters of `C`, continuous at `x`, such
that the cross ratios `TreeCurve.branchCrossRatios C Z σ τ m` are continuous in `((σ, τ), m)` at
`Φ x`. Then a map `g : X → Moduli L` whose cross ratios are those at `Φ y` for `y` near `x` is
continuous at `x`. -/
theorem continuousAt_of_eventually_coe_eq_branchCrossRatios
    {Φ : X → (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (L → Fin 2 → ℂ)}
    {g : X → Moduli L} {x : X}
    (hc : ContinuousAt (fun p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
      (L → Fin 2 → ℂ) ↦ C.branchCrossRatios Z p.1.1 p.1.2 p.2) (Φ x))
    (hΦ : ContinuousAt Φ x)
    (hg : ∀ᶠ y in 𝓝 x, (g y : (Fin 4 ↪ L) → OnePoint ℂ) =
      C.branchCrossRatios Z (Φ y).1.1 (Φ y).1.2 (Φ y).2) : ContinuousAt g x :=
  (continuousWithinAt_univ g x).1 <| C.continuousWithinAt_of_eventually_coe_eq_branchCrossRatios
    hc hΦ.continuousWithinAt (by rwa [nhdsWithin_univ]) (mem_univ x)

end ToModuli

/-! ### The branch matrices of the tree with a new sphere at a node -/

section BubbleNodeMatrix

open Matrix SerreGraph

variable {R : Type*} [CommRing R] {f : C.Flag}

variable {M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R}
  {M' : (serreGraph (C.bubbleNodeData f)).E → Matrix (Fin 2) (Fin 2) R}
  (hM : ∀ g, g ≠ f → ∀ b, M' (some g, b) = M (g, b))
  (hfalse : M' (some f, false) * M' (none, false) = M (f, false))
  (htrue : M' (none, true) * M' (some f, true) = -M (f, true))

/-- **The first step from the new sphere toward `C.data.fst f`.** If the path from
`C.data.snd f` to `u` crosses the branch `(f, true)` of `C`, the transition matrix of
`C.bubbleNode f` from the new sphere to `some u` is `M' (some f, true)` times its transition
matrix from `some (C.data.fst f)` to `some u`. -/
theorem transitionMatrix_bubbleNode_none_some_eq_mul_of_crosses_true {u : C.V}
    (h : (serreGraph C.data).Crosses (C.data.snd f) u (f, true)) :
    (C.bubbleNode f).transitionMatrix M' none (some u) =
      M' (some f, true) * (C.bubbleNode f).transitionMatrix M' (some (C.data.fst f)) (some u) := by
  have hT := (C.bubbleNode f).transitionMatrix_eq_mul_of_crosses M'
    (crosses_bubbleNodeData_none_some_some_self_true_iff.2 h).crosses_src
  rwa [serreGraph_src_true, serreGraph_tgt_true, bubbleNodeData_snd_some_self,
    bubbleNodeData_fst_some] at hT

/-- **The first step from the new sphere toward `C.data.snd f`.** If the path from
`C.data.fst f` to `u` crosses the branch `(f, false)` of `C`, the transition matrix of
`C.bubbleNode f` from the new sphere to `some u` is `M' (none, false)` times its transition matrix
from `some (C.data.snd f)` to `some u`. -/
theorem transitionMatrix_bubbleNode_none_some_eq_mul_of_crosses_false {u : C.V}
    (h : (serreGraph C.data).Crosses (C.data.fst f) u (f, false)) :
    (C.bubbleNode f).transitionMatrix M' none (some u) =
      M' (none, false) * (C.bubbleNode f).transitionMatrix M' (some (C.data.snd f)) (some u) := by
  have hT := (C.bubbleNode f).transitionMatrix_eq_mul_of_crosses M'
    (crosses_bubbleNodeData_none_some_none_false_iff.2 h).crosses_src
  rwa [serreGraph_src_false, serreGraph_tgt_false, bubbleNodeData_fst_none,
    bubbleNodeData_snd_none] at hT

include hM hfalse htrue in
/-- Both cases of the transition matrices of `C.bubbleNode f` between old components, by
induction along the path from `u` to `w`. -/
private theorem transitionMatrix_bubbleNode_some_some_aux (u w : C.V) :
    ((serreGraph C.data).Crosses u w (f, true) →
      (C.bubbleNode f).transitionMatrix M' (some u) (some w) = -C.transitionMatrix M u w) ∧
    (¬(serreGraph C.data).Crosses u w (f, true) →
      (C.bubbleNode f).transitionMatrix M' (some u) (some w) = C.transitionMatrix M u w) := by
  refine crosses_induction (motive := fun x ↦ ((serreGraph C.data).Crosses x w (f, true) →
      (C.bubbleNode f).transitionMatrix M' (some x) (some w) = -C.transitionMatrix M x w) ∧
    (¬(serreGraph C.data).Crosses x w (f, true) →
      (C.bubbleNode f).transitionMatrix M' (some x) (some w) = C.transitionMatrix M x w))
    (C.isTree.nonempty_path u w)
    ⟨fun h ↦ absurd h (not_crosses_self _ _), fun _ ↦ by simp⟩ ?_
  rintro e he ⟨ih₁, ih₂⟩
  replace he := he.crosses_src
  -- The darts crossed from the source of `e` are `e` and those crossed from its target.
  have hiff : (serreGraph C.data).Crosses ((serreGraph C.data).src e) w (f, true) ↔
      (f, true) = e ∨ (serreGraph C.data).Crosses ((serreGraph C.data).tgt e) w (f, true) :=
    (C.isTree.isAcyclic.crosses_iff_crosses_or_crosses he.isBetween_tgt).trans
      (or_congr_left (C.isTree.isAcyclic.crosses_src_tgt_iff _))
  have hT := C.transitionMatrix_eq_mul_of_crosses M he
  obtain ⟨g, b⟩ := e
  by_cases hg : g = f
  · subst hg
    cases b
    · -- The branch `(g, false)` is subdivided into `(some g, false)` and `(none, false)`.
      simp only [serreGraph_src_false, serreGraph_tgt_false] at he hT hiff ih₂ ⊢
      have hn := serreGraph_not_crosses_tgt_true (d := C.data) g w
      have hn': ¬(serreGraph C.data).Crosses (C.data.snd g) w (g, true) :=
        fun h ↦ hn (hiff.2 (.inr h))
      have h₁ := crosses_bubbleNodeData_some_some_iff (f := g) |>.2 he
      rw [C.bubbleNodeDartEquiv_symm_inl_of_ne g g false (by simp)] at h₁
      have hT₁ := (C.bubbleNode g).transitionMatrix_eq_mul_of_crosses M' h₁.crosses_src
      simp only [serreGraph_src_false, serreGraph_tgt_false, bubbleNodeData_fst_some,
        bubbleNodeData_snd_some_self] at hT₁
      refine ⟨fun h ↦ absurd h hn, fun _ ↦ ?_⟩
      rw [hT₁, C.transitionMatrix_bubbleNode_none_some_eq_mul_of_crosses_false he,
        ← Matrix.mul_assoc, hfalse, ih₂ hn', hT]
    · -- The branch `(g, true)` is subdivided into `(none, true)` and `(some g, true)`.
      simp only [serreGraph_src_true, serreGraph_tgt_true] at he hT ih₂ ⊢
      have h₁ := crosses_bubbleNodeData_some_some_iff (f := g) |>.2 he
      rw [C.bubbleNodeDartEquiv_symm_inl_self_true g] at h₁
      have hT₁ := (C.bubbleNode g).transitionMatrix_eq_mul_of_crosses M' h₁.crosses_src
      simp only [serreGraph_src_true, serreGraph_tgt_true, bubbleNodeData_fst_none,
        bubbleNodeData_snd_none] at hT₁
      refine ⟨fun _ ↦ ?_, fun h ↦ absurd he h⟩
      rw [hT₁, C.transitionMatrix_bubbleNode_none_some_eq_mul_of_crosses_true he,
        ← Matrix.mul_assoc, htrue, ih₂ (serreGraph_not_crosses_tgt_true _ _), hT, Matrix.neg_mul]
  · -- Every other branch is a branch of `C.bubbleNode f` with the same matrix.
    have hne : (f, true) ≠ (g, b) := fun h ↦ hg (congrArg Prod.fst h).symm
    have h₁ := crosses_bubbleNodeData_some_some_iff (f := f) |>.2 he
    rw [C.bubbleNodeDartEquiv_symm_inl_of_ne f g b hne.symm] at h₁
    have hT₁ := (C.bubbleNode f).transitionMatrix_eq_mul_of_crosses M' h₁.crosses_src
    rw [serreGraph_src_bubbleNodeData_some_of_ne hg, serreGraph_tgt_bubbleNodeData_some_of_ne hg,
      hM g hg] at hT₁
    simp only [hne, false_or] at hiff
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    -- `rw` cannot rewrite under `M (g, b)`, whose argument has the type `C.Flag × Bool` and not
    -- the type of the branches, so the steps are composed as terms.
    · exact hT₁.trans ((congrArg (M (g, b) * ·) (ih₁ (hiff.1 h))).trans
        ((Matrix.mul_neg _ _).trans (congrArg Neg.neg hT.symm)))
    · exact hT₁.trans ((congrArg (M (g, b) * ·) (ih₂ (mt hiff.2 h))).trans hT.symm)

include hM hfalse htrue in
/-- **The transition matrices between old components that cross the node backwards.** Let `M'`
be branch matrices of `C.bubbleNode f` that agree with the branch matrices `M` of `C` at the
branches `(some g, b)` with `g ≠ f`, and whose products across the subdivided edge of `f` are
`M' (some f, false) * M' (none, false) = M (f, false)` and
`M' (none, true) * M' (some f, true) = -M (f, true)`. If the path from `u` to `w` crosses the
branch `(f, true)`, the transition matrix of `C.bubbleNode f` from `some u` to `some w` is minus
that of `C` from `u` to `w`. -/
theorem transitionMatrix_bubbleNode_some_some_of_crosses {u w : C.V}
    (h : (serreGraph C.data).Crosses u w (f, true)) :
    (C.bubbleNode f).transitionMatrix M' (some u) (some w) = -C.transitionMatrix M u w :=
  (C.transitionMatrix_bubbleNode_some_some_aux hM hfalse htrue u w).1 h

include hM hfalse htrue in
/-- **The transition matrices between old components that do not cross the node backwards.**
For `M` and `M'` as in `TreeCurve.transitionMatrix_bubbleNode_some_some_of_crosses`, if the path
from `u` to `w` does not cross the branch `(f, true)`, the transition matrix of `C.bubbleNode f`
from `some u` to `some w` is that of `C` from `u` to `w`. -/
theorem transitionMatrix_bubbleNode_some_some_of_not_crosses {u w : C.V}
    (h : ¬(serreGraph C.data).Crosses u w (f, true)) :
    (C.bubbleNode f).transitionMatrix M' (some u) (some w) = C.transitionMatrix M u w :=
  (C.transitionMatrix_bubbleNode_some_some_aux hM hfalse htrue u w).2 h

include hM hfalse htrue in
/-- **The transition matrix to the new sphere from the side of `C.data.fst f`.** For `M` and `M'`
as in `TreeCurve.transitionMatrix_bubbleNode_some_some_of_crosses`, if the path from `u` to
`C.data.snd f` crosses the branch `(f, false)`, the transition matrix of `C.bubbleNode f` from
`some u` to the new sphere is that of `C` from `u` to `C.data.fst f` times
`M' (some f, false)`. -/
theorem transitionMatrix_bubbleNode_some_none_of_crosses_false {u : C.V}
    (h : (serreGraph C.data).Crosses u (C.data.snd f) (f, false)) :
    (C.bubbleNode f).transitionMatrix M' (some u) none =
      C.transitionMatrix M u (C.data.fst f) * M' (some f, false) := by
  have hd := crosses_bubbleNodeData_some_none_iff (f := f) |>.2 (.inr h)
  rw [C.bubbleNodeDartEquiv_symm_inl_of_ne f f false (by simp)] at hd
  have hb := hd.isBetween_src
  have hst := (C.bubbleNode f).transitionMatrix_src_tgt M' (some f, false)
  simp only [serreGraph_src_false, serreGraph_tgt_false, bubbleNodeData_fst_some,
    bubbleNodeData_snd_some_self] at hb hst
  -- The path from `u` to `C.data.fst f` does not cross `(f, true)`, the reverse of `(f, false)`.
  have hn : ¬(serreGraph C.data).Crosses u (C.data.fst f) (f, true) := by
    simpa using h.not_crosses_rev (c := C.data.fst f)
  rw [(C.bubbleNode f).transitionMatrix_eq_mul_of_isBetween M' hb, hst,
    C.transitionMatrix_bubbleNode_some_some_of_not_crosses hM hfalse htrue hn]

include hM hfalse htrue in
/-- **The transition matrix to the new sphere from the side of `C.data.snd f`.** For `M` and `M'`
as in `TreeCurve.transitionMatrix_bubbleNode_some_some_of_crosses`, if the path from `u` to
`C.data.fst f` crosses the branch `(f, true)`, the transition matrix of `C.bubbleNode f` from
`some u` to the new sphere is that of `C` from `u` to `C.data.snd f` times `M' (none, true)`. -/
theorem transitionMatrix_bubbleNode_some_none_of_crosses_true {u : C.V}
    (h : (serreGraph C.data).Crosses u (C.data.fst f) (f, true)) :
    (C.bubbleNode f).transitionMatrix M' (some u) none =
      C.transitionMatrix M u (C.data.snd f) * M' (none, true) := by
  have hd := crosses_bubbleNodeData_some_none_iff (f := f) |>.2 (.inl h)
  rw [C.bubbleNodeDartEquiv_symm_inl_self_true f] at hd
  have hb := hd.isBetween_src
  have hst := (C.bubbleNode f).transitionMatrix_src_tgt M' (none, true)
  simp only [serreGraph_src_true, serreGraph_tgt_true, bubbleNodeData_snd_none,
    bubbleNodeData_fst_none] at hb hst
  rw [(C.bubbleNode f).transitionMatrix_eq_mul_of_isBetween M' hb, hst,
    C.transitionMatrix_bubbleNode_some_some_of_not_crosses hM hfalse htrue
      (serreGraph_not_crosses_src_true u f)]

include hM hfalse htrue in
/-- **The transition matrix from the new sphere to the side of `C.data.fst f`.** For `M` and `M'`
as in `TreeCurve.transitionMatrix_bubbleNode_some_some_of_crosses`, if the path from
`C.data.snd f` to `u` crosses the branch `(f, true)`, the transition matrix of `C.bubbleNode f`
from the new sphere to `some u` is `M' (some f, true)` times that of `C` from `C.data.fst f` to
`u`. -/
theorem transitionMatrix_bubbleNode_none_some_of_crosses_true {u : C.V}
    (h : (serreGraph C.data).Crosses (C.data.snd f) u (f, true)) :
    (C.bubbleNode f).transitionMatrix M' none (some u) =
      M' (some f, true) * C.transitionMatrix M (C.data.fst f) u := by
  rw [C.transitionMatrix_bubbleNode_none_some_eq_mul_of_crosses_true h,
    C.transitionMatrix_bubbleNode_some_some_of_not_crosses hM hfalse htrue
      (serreGraph_not_crosses_tgt_true f u)]

include hM hfalse htrue in
/-- **The transition matrix from the new sphere to the side of `C.data.snd f`.** For `M` and `M'`
as in `TreeCurve.transitionMatrix_bubbleNode_some_some_of_crosses`, if the path from
`C.data.fst f` to `u` crosses the branch `(f, false)`, the transition matrix of `C.bubbleNode f`
from the new sphere to `some u` is `M' (none, false)` times that of `C` from `C.data.snd f` to
`u`. -/
theorem transitionMatrix_bubbleNode_none_some_of_crosses_false {u : C.V}
    (h : (serreGraph C.data).Crosses (C.data.fst f) u (f, false)) :
    (C.bubbleNode f).transitionMatrix M' none (some u) =
      M' (none, false) * C.transitionMatrix M (C.data.snd f) u := by
  -- The path from `C.data.snd f` to `u` does not cross `(f, true)`, the reverse of `(f, false)`.
  have hn : ¬(serreGraph C.data).Crosses (C.data.snd f) u (f, true) := by
    simpa using h.not_crosses_rev_left (c := C.data.snd f)
  rw [C.transitionMatrix_bubbleNode_none_some_eq_mul_of_crosses_false h,
    C.transitionMatrix_bubbleNode_some_some_of_not_crosses hM hfalse htrue hn]

omit hM hfalse htrue

variable (f) (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
  (σ : (serreGraph C.data).E → R) (τ : C.Flag → R) (τ' : Option C.Flag → R)

/-- **The moved branch matrices of `C.bubbleNode f` at the old nodes.** Extend the coordinate
matrices `Z` and the node positions `σ` to `C.bubbleNode f` by the matrices `1` and
`!![0, 1; 1, 0]` and the positions `0` at the two branches on the new sphere. If the gluing
parameter of the node `some g`, for `g ≠ f`, is `τ g`, the moved branch matrix of `C.bubbleNode f`
at the branch `(some g, b)` is that of `C` at `(g, b)`. -/
theorem branchMatrix_bubbleNode_some_of_ne {g : C.Flag} (hg : g ≠ f) (hτ : τ' (some g) = τ g)
    (b : Bool) :
    (C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) τ' (some g, b) =
      C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ (g, b) := by
  -- `rw` fails: the darts `(some g, b)` and `(none, b)` have the type `Option C.Flag × Bool`,
  -- which is the type of the branches only once `serreGraph` is unfolded.
  erw [branchMatrix_def, branchMatrix_def]
  simp only [serreGraph_rev, extendBubbleNode_some_of_ne hg, hτ]

/-- **The moved branch matrices across the subdivided edge, from `C.data.fst f`.** With `Z` and
`σ` extended to `C.bubbleNode f` as in `TreeCurve.branchMatrix_bubbleNode_some_of_ne`, if the
gluing parameters of the two nodes of the new sphere multiply to `τ f`, the moved branch matrices
of `C.bubbleNode f` at `(some f, false)` and `(none, false)` multiply to that of `C` at
`(f, false)`. -/
theorem branchMatrix_bubbleNode_some_false_mul_none_false (hτ : τ' (some f) * τ' none = τ f) :
    (C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) τ' (some f, false) *
      (C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) τ' (none, false) =
      C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ (f, false) := by
  -- `rw` fails: the darts `(some g, b)` and `(none, b)` have the type `Option C.Flag × Bool`,
  -- which is the type of the branches only once `serreGraph` is unfolded.
  erw [branchMatrix_def, branchMatrix_def, branchMatrix_def]
  simp only [serreGraph_rev, Bool.not_false, extendBubbleNode_some_false,
    extendBubbleNode_some_self_true, extendBubbleNode_none_false, extendBubbleNode_none_true,
    ← one_fin_two, Matrix.mul_one, adjugate_one]
  rw [← hτ, show !![0, τ' (some f) * τ' none; 1, 0] = !![0, τ' (some f); 1, 0] * !![0, 1; 1, 0] *
    !![0, τ' none; 1, 0] by simp]
  simp only [Matrix.mul_assoc]

/-- **The moved branch matrices across the subdivided edge, from `C.data.snd f`.** With `Z` and
`σ` extended to `C.bubbleNode f` as in `TreeCurve.branchMatrix_bubbleNode_some_of_ne`, if the
gluing parameters of the two nodes of the new sphere multiply to `τ f`, the moved branch matrices
of `C.bubbleNode f` at `(none, true)` and `(some f, true)` multiply to minus that of `C` at
`(f, true)`: the sign comes from `adjugate !![0, 1; 1, 0] = -!![0, 1; 1, 0]`. -/
theorem branchMatrix_bubbleNode_none_true_mul_some_true (hτ : τ' (some f) * τ' none = τ f) :
    (C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) τ' (none, true) *
      (C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) τ' (some f, true) =
      -C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ (f, true) := by
  -- `rw` fails: the darts `(some g, b)` and `(none, b)` have the type `Option C.Flag × Bool`,
  -- which is the type of the branches only once `serreGraph` is unfolded.
  erw [branchMatrix_def, branchMatrix_def, branchMatrix_def]
  simp only [serreGraph_rev, Bool.not_true, extendBubbleNode_some_false,
    extendBubbleNode_some_self_true, extendBubbleNode_none_false, extendBubbleNode_none_true,
    ← one_fin_two, Matrix.mul_one, Matrix.one_mul]
  have key : !![0, τ f; 1, 0] =
      -(!![0, τ' none; 1, 0] * adjugate !![0, 1; 1, 0] * !![0, τ' (some f); 1, 0]) := by
    rw [← hτ]
    simp [adjugate_fin_two_of, mul_comm]
  rw [key]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_neg]

end BubbleNodeMatrix

/-! ### A new mark at a point of an end of a node, and a new sphere at the node -/

section BubbleNode

variable {C} {f : C.Flag} {v : C.V} {z : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)
include hz

/-- **Away from the new mark, a new mark and a new sphere project alike.** Let `v` be an end of
the node `f`. On a component `w ≠ v`, the projection of a mark of `C.markAt v z hz` is that of
the same mark of `C.bubbleNode f` onto `some w`. -/
theorem pointToward_markAt_eq_pointToward_bubbleNode_of_ne
    (hv : v = C.data.fst f ∨ v = C.data.snd f) {w : C.V} (hw : w ≠ v) (a : Option L) :
    (C.markAt v z hz).pointToward w a = (C.bubbleNode f).pointToward (Option.some w) a := by
  rcases a with _ | j
  · rw [C.pointToward_markAt_none_of_ne v z hz hw]
    rcases hv with rfl | rfl
    · rw [pointToward_bubbleNode_some_none_of_ne hw]
    · rw [pointToward_bubbleNode_some_none_of_ne_snd hw]
  · rw [pointToward_markAt_some, pointToward_bubbleNode_some_some]

/-- **Marks that meet in the tree with a new mark meet in the tree with a new sphere.** Let `v`
be an end of the node `f`. If two marks of `C.markAt v z hz` project onto a component `w` to the
same point, then the same marks of `C.bubbleNode f` project onto `some w` to the same point. -/
theorem pointToward_bubbleNode_eq_of_pointToward_markAt_eq
    (hv : v = C.data.fst f ∨ v = C.data.snd f) {w : C.V} {a b : Option L}
    (h : (C.markAt v z hz).pointToward w a = (C.markAt v z hz).pointToward w b) :
    (C.bubbleNode f).pointToward (Option.some w) a =
      (C.bubbleNode f).pointToward (Option.some w) b := by
  obtain rfl | hw := eq_or_ne w v
  · -- On `w = v` the new mark projects to `z`, which no old mark projects to.
    rcases a with _ | j <;> rcases b with _ | k
    · rfl
    · rw [pointToward_markAt_none_self, pointToward_markAt_some] at h
      exact absurd (h ▸ C.pointToward_mem_specialPoints w k) hz
    · rw [pointToward_markAt_none_self, pointToward_markAt_some] at h
      exact absurd (h ▸ C.pointToward_mem_specialPoints w j) hz
    · rwa [pointToward_markAt_some, pointToward_markAt_some, ← pointToward_bubbleNode_some_some f,
        ← pointToward_bubbleNode_some_some f] at h
  · rwa [← pointToward_markAt_eq_pointToward_bubbleNode_of_ne hz hv hw,
      ← pointToward_markAt_eq_pointToward_bubbleNode_of_ne hz hv hw]

/-- **Marks that meet on `v` meet on the new sphere.** Let `v` be an end of the node `f`. If two
marks of `C.markAt v z hz` project onto `v` to the same point, then the same marks of
`C.bubbleNode f` project onto the new sphere to the same point: the new mark is the only mark at
`z`, and two old marks with the same projection onto `v` lie on the same side of `f`. -/
theorem pointToward_bubbleNode_none_eq_of_pointToward_markAt_eq
    (hv : v = C.data.fst f ∨ v = C.data.snd f) {a b : Option L}
    (h : (C.markAt v z hz).pointToward v a = (C.markAt v z hz).pointToward v b) :
    (C.bubbleNode f).pointToward none a = (C.bubbleNode f).pointToward none b := by
  rcases a with _ | j <;> rcases b with _ | k
  · rfl
  · rw [pointToward_markAt_none_self, pointToward_markAt_some] at h
    exact absurd (h ▸ C.pointToward_mem_specialPoints v k) hz
  · rw [pointToward_markAt_none_self, pointToward_markAt_some] at h
    exact absurd (h ▸ C.pointToward_mem_specialPoints v j) hz
  rw [pointToward_markAt_some, pointToward_markAt_some] at h
  -- The marks of `j` and `k` lie on the same side of `f`.
  have hjk : C.pointToward (C.data.snd f) j = (sndPoint C.data f).2 ↔
      C.pointToward (C.data.snd f) k = (sndPoint C.data f).2 := by
    rcases hv with rfl | rfl
    · have hside (i : L) : C.pointToward (C.data.snd f) i = (sndPoint C.data f).2 ↔
          C.pointToward (C.data.fst f) i ≠ (fstPoint C.data f).2 :=
        ⟨fun hs hf ↦ C.not_pointToward_fst_eq_and_pointToward_snd_eq f i ⟨hf, hs⟩,
          pointToward_data_snd_eq_sndPoint_of_ne⟩
      rw [hside, hside, h]
    · rw [h]
  rw [pointToward_bubbleNode_none_some, pointToward_bubbleNode_none_some]
  classical exact if_congr hjk rfl rfl

/-- **The component of a quadruple does not move from an old component.** Let `v` be an end of
the node `f` and `q` a quadruple of labels. If the cross ratio of `q` in `C.bubbleNode f` is
computed on the old component `some w`, then in `C.markAt v z hz` it is computed on `w`. -/
theorem crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_some
    (hv : v = C.data.fst f ∨ v = C.data.snd f) {q : Fin 4 ↪ Option L} {w : C.V}
    (hw : (C.bubbleNode f).crossRatioComponent q = Option.some w) :
    (C.markAt v z hz).crossRatioComponent q = w := by
  obtain ⟨h01, h02, h12⟩ := (C.bubbleNode f).pairwise_ne_pointToward_crossRatioComponent q
  rw [hw] at h01 h02 h12
  exact ((C.markAt v z hz).eq_crossRatioComponent_iff.2
    ⟨fun h ↦ h01 (pointToward_bubbleNode_eq_of_pointToward_markAt_eq hz hv h),
      fun h ↦ h02 (pointToward_bubbleNode_eq_of_pointToward_markAt_eq hz hv h),
      fun h ↦ h12 (pointToward_bubbleNode_eq_of_pointToward_markAt_eq hz hv h)⟩).symm

/-- **The component of a quadruple on the new sphere becomes `v`.** Let `v` be an end of the node
`f` and `q` a quadruple of labels. If the cross ratio of `q` in `C.bubbleNode f` is computed on
the new sphere, then in `C.markAt v z hz` it is computed on `v`. -/
theorem crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_none
    (hv : v = C.data.fst f ∨ v = C.data.snd f) {q : Fin 4 ↪ Option L}
    (hw : (C.bubbleNode f).crossRatioComponent q = none) :
    (C.markAt v z hz).crossRatioComponent q = v := by
  obtain ⟨h01, h02, h12⟩ := (C.bubbleNode f).pairwise_ne_pointToward_crossRatioComponent q
  rw [hw] at h01 h02 h12
  exact ((C.markAt v z hz).eq_crossRatioComponent_iff.2
    ⟨fun h ↦ h01 (pointToward_bubbleNode_none_eq_of_pointToward_markAt_eq hz hv h),
      fun h ↦ h02 (pointToward_bubbleNode_none_eq_of_pointToward_markAt_eq hz hv h),
      fun h ↦ h12 (pointToward_bubbleNode_none_eq_of_pointToward_markAt_eq hz hv h)⟩).symm

end BubbleNode

/-! ### Moving the new mark across a branch -/

section MarkAtBranch

variable {C} {e : (serreGraph C.data).E} {v v' : C.V} {z z' : OnePoint ℂ}

/-- **Moving the new mark across a branch keeps `crossRatioComponent`, except on the ends of the
branch.** Let the branch `e` join `v` to `v'`. For every quadruple `q`, the components on which
its cross ratio is computed for the new mark on `v` and for the new mark on `v'` are equal, or
they are `v` and `v'`. -/
theorem crossRatioComponent_markAt_eq_or (hv : (serreGraph C.data).src e = v)
    (hv' : (serreGraph C.data).tgt e = v') (hz : z ∉ C.marking.specialPoints v)
    (hz' : z' ∉ C.marking.specialPoints v') (q : Fin 4 ↪ Option L) :
    (C.markAt v z hz).crossRatioComponent q = (C.markAt v' z' hz').crossRatioComponent q ∨
      (C.markAt v z hz).crossRatioComponent q = v ∧
        (C.markAt v' z' hz').crossRatioComponent q = v' := by
  obtain ⟨f, b⟩ := e
  have hends :
      (v = C.data.fst f ∨ v = C.data.snd f) ∧ (v' = C.data.fst f ∨ v' = C.data.snd f) := by
    subst hv hv'
    cases b
    · exact ⟨.inl (serreGraph_src_false f), .inr (serreGraph_tgt_false f)⟩
    · exact ⟨.inr (serreGraph_src_true f), .inl (serreGraph_tgt_true f)⟩
  rcases hw : (C.bubbleNode f).crossRatioComponent q with _ | w
  · exact .inr
      ⟨crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_none hz hends.1 hw,
        crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_none hz' hends.2 hw⟩
  · exact .inl
      ((crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_some hz hends.1 hw).trans
        (crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_some hz' hends.2
          hw).symm)

end MarkAtBranch

end TreeCurve

end SymplecticGeometry.StableCurve

end
