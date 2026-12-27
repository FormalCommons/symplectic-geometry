/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.CrossRatio
public import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Topology.Algebra.MvPolynomial
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import SymplecticGeometry.Topology.Compactification.OnePoint.CrossRatio
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo

/-!
# The branch matrices of Möbius coordinates at the nodes

On a tree of spheres `C : TreeCurve L`, the branch matrices
`TreeCurve.branchMatrix C Z τ e = Z e * !![0, τ f; 1, 0] * adjugate (Z e.rev)` of Möbius
coordinates `Z e` at the branches and gluing parameters `τ f` are defined in
`Smooth/Plumbing/Matrix.lean`, with their facts about a single branch: the product with the
reverse branch (`TreeCurve.branchMatrix_mul_branchMatrix_rev`), the rank-one statement at
`τ f = 0` (`TreeCurve.branchMatrix_mulVec_of_eq_zero`,
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`), the behaviour under ring
homomorphisms (`TreeCurve.map_branchMatrix`), and the plumbing matrices as the case of affine
coordinates (`TreeCurve.branchMatrix_eq_plumbingMatrix`). This file goes on from there:

* for the matrices `Z e * !![1, σ e; 0, 1]` of the coordinates moved by node positions `σ e`,
  the branch matrices, their transition matrices, the vectors of the marks and the denominators
  of their cross ratios are polynomial in `σ`, `τ` and the entries of `Z`
  (`TreeCurve.branchMatrix_eq_map_eval`, `TreeCurve.transitionMatrix_branchMatrix_eq_map_eval`,
  `TreeCurve.markVector_branchMatrix_eq_eval_comp`,
  `TreeCurve.crossRatioDen_branchMatrix_eq_eval`);
* for nonzero gluing parameters and invertible `Z` the vectors of a mark on two components
  correspond up to a nonzero scalar (`TreeCurve.exists_markVector_branchMatrix_eq_smul_mulVec`);
* at gluing parameters `0`, marks with distinct projections onto a component have independent
  vectors (`TreeCurve.det_markVector_branchMatrix_zero_ne_zero`);
* at gluing parameters `0`, by `TreeCurve.exists_markVector_branchMatrix_zero_eq_smul` of
  `Smooth/Plumbing/Matrix.lean`, the cross ratios of the vectors of the marks are those of the
  points of the coordinates of the special points
  (`TreeCurve.projDiv_crossRatioNum_branchMatrix_zero`): over `ℂ`, those of the tree with its
  special points moved there (`TreeCurve.projDiv_crossRatioNum_branchMatrix_zero_eq_crossRatios`),
  as `TreeCurve.plumbCrossRatios_eq_crossRatios_stratumDeform` shows for the plumbing matrices;
* where the cross ratio of the tree at a quadruple `q` is finite, the denominator of the cross
  ratio of the vectors of the marks for the branch matrices does not vanish at gluing parameters
  `0` (`TreeCurve.crossRatioDen_branchMatrix_zero_ne_zero`), so it does not vanish for `(σ, τ)`
  near `0` (`TreeCurve.eventually_crossRatioDen_branchMatrix_ne_zero`), as
  `TreeCurve.eventually_eval_plumbDen_ne_zero` shows for the plumbing matrices;
* the moved branch matrices are continuous in `(σ, τ)`
  (`TreeCurve.continuous_branchMatrix_moved`), so the general statements of
  `Smooth/Plumbing/CrossRatio.lean` apply to them with the parameters `((σ, τ), m)`, `m` being
  homogeneous coordinates of the marks: near `((0, 0), m₀)`, for `m₀` the coordinates of the marks
  in `y`, the cross ratios of the marks on the components `plumbComponent C q` are continuous
  (`TreeCurve.eventually_continuousAt_projDiv_crossRatioNum_branchMatrix`), and for a stable tree
  and invertible `Z` they lie in `moduliSet L`
  (`TreeCurve.eventually_projDiv_crossRatioNum_branchMatrix_mem_moduliSet`), the parameters with
  every `τ f ≠ 0` being dense, where the matrices of a branch and of its reverse multiply to a
  nonzero scalar (`TreeCurve.branchMatrix_mul_branchMatrix_rev_eq_smul_node`).

The matrices `Z e` are parameters here: plain matrices, which are invertible exactly where the
coordinates are Möbius maps.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.branchCoordPoly`: the moved coordinate matrices over
  the polynomial ring of the parameters.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open Set Filter Topology TauCeti NodalGluing OnePoint
open scoped Matrix

namespace SymplecticGeometry.StableCurve

universe u

namespace TreeCurve

variable {L : Type u} (C : TreeCurve L)

/-! ### Polynomial dependence on the parameters -/

section Polynomial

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

variable {K : Type*} [Field K]

/-- The product of the branch matrices of a branch and of its reverse is the scalar
`τ f * ((Z (f, false)).det * (Z (f, true)).det)` of their node `f`, the same for both
orientations of the node (`TreeCurve.branchMatrix_mul_branchMatrix_rev`). -/
theorem branchMatrix_mul_branchMatrix_rev_eq_smul_node {R : Type*} [CommRing R]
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

/-- **For nonzero gluing parameters and invertible coordinate matrices, the vectors of a mark on
two components correspond**: the vector of the mark of `i` on `v` for the branch matrices is a
nonzero multiple of the transition matrix from `v` to `w` applied to its vector on `w`. -/
theorem exists_markVector_branchMatrix_eq_smul_mulVec
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K} {τ : C.Flag → K}
    (hτ : ∀ f, τ f ≠ 0) (hZ : ∀ e, (Z e).det ≠ 0) (m : L → Fin 2 → K) (v w : C.V) (i : L) :
    ∃ a : K, a ≠ 0 ∧ C.markVector (C.branchMatrix Z τ) m v i =
      a • (C.transitionMatrix (C.branchMatrix Z τ) v w *ᵥ
        C.markVector (C.branchMatrix Z τ) m w i) :=
  C.exists_markVector_eq_smul_mulVec
    (c := fun f ↦ τ f * ((Z (f, false)).det * (Z (f, true)).det))
    (fun f ↦ mul_ne_zero (hτ f) (mul_ne_zero (hZ _) (hZ _)))
    (C.branchMatrix_mul_branchMatrix_rev_eq_smul_node Z τ) m v w i

/-- **At gluing parameters `0`, marks with distinct projections have independent vectors.** Let
`y` be homogeneous coordinates of the special points as in
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`. If the projections of the marks of `i`
and `j` onto `v` are distinct, the vectors of these marks on `v`, for the branch matrices with all
gluing parameters `0`, span distinct lines. -/
theorem det_markVector_branchMatrix_zero_ne_zero
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K} (y : C.Flag × Bool ⊕ L → Fin 2 → K)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) {v : C.V} {i j : L}
    (h : C.pointToward v i ≠ C.pointToward v j) :
    (Matrix.of ![C.markVector (C.branchMatrix Z 0) (fun k ↦ y (.inr k)) v i,
      C.markVector (C.branchMatrix Z 0) (fun k ↦ y (.inr k)) v j]).det ≠ 0 := by
  -- Each vector is a nonzero multiple of the coordinates of the projection of its mark.
  obtain ⟨a, ha, c, hc, hi⟩ := C.exists_markVector_branchMatrix_zero_eq_smul y hy hZ v i
  obtain ⟨b, hb, d, hd, hj⟩ := C.exists_markVector_branchMatrix_zero_eq_smul y hy hZ v j
  rw [hi, hj, Matrix.det_of_smul_smul]
  refine mul_ne_zero (mul_ne_zero hc hd) fun hab ↦ h ?_
  have hab := hy a b ((congrArg Sigma.fst ha).trans (congrArg Sigma.fst hb).symm) hab
  subst hab
  exact eq_of_heq (Sigma.mk.inj (ha.symm.trans hb)).2

/-- **At gluing parameters `0`, the vector of a mark is nonzero where another mark projects
elsewhere.** With `y` as in `TreeCurve.det_markVector_branchMatrix_zero_ne_zero`, if the
projections of the marks of `i` and `j` onto `v` are distinct, the vector of the mark of `i` on
`v`, for the branch matrices with all gluing parameters `0`, is nonzero. -/
theorem markVector_branchMatrix_zero_ne_zero
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K} (y : C.Flag × Bool ⊕ L → Fin 2 → K)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) {v : C.V} {i j : L}
    (h : C.pointToward v i ≠ C.pointToward v j) :
    C.markVector (C.branchMatrix Z 0) (fun k ↦ y (.inr k)) v i ≠ 0 := fun h0 ↦
  C.det_markVector_branchMatrix_zero_ne_zero y hy hZ h
    (Matrix.det_eq_zero_of_row_eq_zero 0 fun k ↦ by simp [h0])

/-- **The denominator of a finite cross ratio does not vanish at gluing parameters `0`.** Let `y`
be homogeneous coordinates of the special points as in
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`. If the cross ratio of the tree at the
quadruple `q` is finite, the denominator of the cross ratio of the vectors of the marks of `q` on
`plumbComponent C q`, for the branch matrices with all gluing parameters `0`, is nonzero. -/
theorem crossRatioDen_branchMatrix_zero_ne_zero
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K} (y : C.Flag × Bool ⊕ L → Fin 2 → K)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) {q : Fin 4 ↪ L}
    (hq : C.crossRatios q ≠ ∞) :
    C.crossRatioDen (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.plumbComponent q) q ≠ 0 := by
  obtain ⟨h01, h23⟩ := C.pointToward_plumbComponent_ne_of_crossRatios_ne hq
  rw [crossRatioDen_def]
  exact mul_ne_zero (C.det_markVector_branchMatrix_zero_ne_zero y hy hZ h01)
    (C.det_markVector_branchMatrix_zero_ne_zero y hy hZ h23)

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

/-- **The cross ratios for the branch matrices at gluing parameters `0` are those of the special
points.** Let `y` be homogeneous coordinates of the special points as in
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`, and let `p k` be the special point of
`plumbComponent C q` at the projection of the mark of `q k` onto it. Then the quotient `projDiv`
of the numerator by the denominator of the cross ratio of the vectors of the marks of `q` on
`plumbComponent C q`, for the branch matrices with all gluing parameters `0`, is the cross ratio
of the points `OnePoint.ofHomogeneous (y (p k))`. -/
theorem projDiv_crossRatioNum_branchMatrix_zero [DecidableEq K]
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K} (y : C.Flag × Bool ⊕ L → Fin 2 → K)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) (q : Fin 4 ↪ L)
    {p : Fin 4 → C.Flag × Bool ⊕ L}
    (hp : ∀ k, C.marking.specialPoint (p k) =
      ⟨C.plumbComponent q, C.pointToward (C.plumbComponent q) (q k)⟩) :
    projDiv ↑(C.crossRatioNum (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.plumbComponent q) q)
        ↑(C.crossRatioDen (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.plumbComponent q) q) =
      crossRatio (ofHomogeneous (y (p 0))) (ofHomogeneous (y (p 1))) (ofHomogeneous (y (p 2)))
        (ofHomogeneous (y (p 3))) := by
  obtain ⟨h01, h02, h12⟩ := C.pairwise_ne_pointToward_plumbComponent q
  set w := C.plumbComponent q
  set v : Fin 4 → Fin 2 → K := fun k ↦
    C.markVector (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) w (q k)
  have hpt {k l : Fin 4} (h : C.pointToward w (q k) ≠ C.pointToward w (q l)) :
      ofHomogeneous (y (p k)) ≠ ofHomogeneous (y (p l)) :=
    C.ofHomogeneous_ne_of_pointToward_ne y hy (hp k) (hp l) h
  -- Each vector of a mark is a nonzero multiple of the coordinates of its projection.
  have hv (k : Fin 4) : ∃ c : K, c ≠ 0 ∧ v k = c • y (p k) := by
    obtain ⟨r, hr, c, hc, hm⟩ := C.exists_markVector_branchMatrix_zero_eq_smul y hy hZ w (q k)
    obtain rfl : r = p k := C.marking.specialPoint_injective (hr.trans (hp k).symm)
    exact ⟨c, hc, hm⟩
  -- The coordinates of the projections are nonzero, since `p 0` and `p 1` are distinct special
  -- points of `w`.
  have hy0 (k : Fin 4) : y (p k) ≠ 0 := by
    intro h0
    have hsame (l : Fin 4) : p k = p l := hy _ _ (by rw [hp k, hp l])
      (Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ by simp [h0])
    exact hpt h01 (by rw [← hsame 0, ← hsame 1])
  choose c hc hcv using hv
  have hv0 (k : Fin 4) : v k ≠ 0 := by
    rw [hcv k]
    exact smul_ne_zero (hc k) (hy0 k)
  have hmk (k : Fin 4) : equivProjectivization K (ofHomogeneous (y (p k))) =
      Projectivization.mk K (v k) (hv0 k) := by
    rw [← equivProjectivization_ofHomogeneous (hv0 k), hcv k, ofHomogeneous_smul_of_ne_zero (hc k)]
  rw [crossRatio_eq_det (p := fun k ↦ ofHomogeneous (y (p k))) hv0 hmk (hpt h01) (hpt h02)
    (hpt h12), crossRatioNum_def, crossRatioDen_def]

/-- **At gluing parameters `0` the cross ratios for the branch matrices are those of the tree
with the special points at the points of their coordinates.** Let `y` be homogeneous coordinates
of the special points as in `TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`. Then the
quotient `projDiv` of the numerator by the denominator of the cross ratio of the vectors of the
marks of a quadruple `q` on `plumbComponent C q`, for the branch matrices with all gluing
parameters `0`, is the cross ratio at `q` of the tree of spheres in which each special point `p`
is moved to `OnePoint.ofHomogeneous (y p)`; for the plumbing matrices this is
`TreeCurve.plumbCrossRatios_eq_crossRatios_stratumDeform`. -/
theorem projDiv_crossRatioNum_branchMatrix_zero_eq_crossRatios
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} (y : C.Flag × Bool ⊕ L → Fin 2 → ℂ)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) (q : Fin 4 ↪ L) :
    projDiv ↑(C.crossRatioNum (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.plumbComponent q) q)
        ↑(C.crossRatioDen (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.plumbComponent q) q) =
      (C.moveSpecialPoints (fun p ↦ ofHomogeneous (y p))
        fun _ _ ↦ C.eq_of_ofHomogeneous_eq y hy).crossRatios q := by
  obtain ⟨h01, h02, h12⟩ := C.pairwise_ne_pointToward_plumbComponent q
  set w := C.plumbComponent q
  have hx : ∀ p p', (C.marking.specialPoint p).1 = (C.marking.specialPoint p').1 →
      ofHomogeneous (y p) = ofHomogeneous (y p') → p = p' :=
    fun _ _ ↦ C.eq_of_ofHomogeneous_eq y hy
  choose p hp _ _ _ using fun k ↦ C.exists_markVector_branchMatrix_zero_eq_smul y hy hZ w (q k)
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

open MvPolynomial Matrix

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
  -- The denominator is a polynomial in `(σ, τ)`, the marks entering as constants.
  have h (στ : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) :
      C.crossRatioDen (C.branchMatrix (fun e ↦ Z e * !![1, στ.1 e; 0, 1]) στ.2) m w q =
        eval (Sum.elim (Sum.elim στ.1 στ.2)
          fun p : (serreGraph C.data).E × Fin 2 × Fin 2 ↦ Z p.1 p.2.1 p.2.2)
          (C.crossRatioDen (C.branchMatrix C.branchCoordPoly (fun f ↦ X (.inl (.inr f))))
            (fun j k ↦ MvPolynomial.C (m j k)) w q) := by
    rw [← crossRatioDen_branchMatrix_eq_eval]
    congr 1
    ext j k
    simp
  have hc : Continuous fun στ : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ) ↦
      C.crossRatioDen (C.branchMatrix (fun e ↦ Z e * !![1, στ.1 e; 0, 1]) στ.2) m w q := by
    simp only [h]
    refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun p ↦ ?_)
    rcases p with (e | f) | p
    · exact (continuous_apply e).comp continuous_fst
    · exact (continuous_apply f).comp continuous_snd
    · exact continuous_const
  refine hc.continuousAt.eventually_ne ?_
  have hZ : (fun e ↦ Z e * !![1, (0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)).1 e; 0, 1]) =
      Z := by
    ext e : 1
    rw [Prod.fst_zero, Pi.zero_apply, ← Matrix.one_fin_two, Matrix.mul_one]
  rwa [hZ, Prod.snd_zero]

/-- **Near `(σ, τ) = (0, 0)` the denominators of finite cross ratios do not vanish.** Let `y` be
homogeneous coordinates of the special points as in
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`. If the cross ratio of the tree at the
quadruple `q` is finite, the denominator of the cross ratio of the vectors of the marks of `q` on
`plumbComponent C q`, for the moved coordinate matrices `Z e * !![1, σ e; 0, 1]` and the gluing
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
        (fun j ↦ y (.inr j)) (C.plumbComponent q) q ≠ 0 :=
  C.eventually_crossRatioDen_branchMatrix_ne_zero Z _
    (C.crossRatioDen_branchMatrix_zero_ne_zero y hy hZ hq)

end CrossRatio

/-! ### Continuity and moduli-set membership of the cross ratios near `(0, 0, m₀)` -/

section Moved

open MvPolynomial Matrix

/-- **The moved branch matrices are continuous in the parameters**: for fixed coordinate
matrices `Z`, the branch matrices of the moved coordinate matrices `Z e * !![1, σ e; 0, 1]` and
the gluing parameters `τ` depend continuously on `(σ, τ)`. -/
theorem continuous_branchMatrix_moved {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) :
    Continuous fun στ : ((serreGraph C.data).E → R) × (C.Flag → R) ↦
      C.branchMatrix (fun e ↦ Z e * !![1, στ.1 e; 0, 1]) στ.2 := by
  refine continuous_pi fun e ↦ continuous_matrix fun i j ↦ ?_
  simp only [branchMatrix_eq_map_eval, RingHom.mapMatrix_apply, Matrix.map_apply]
  refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun p ↦ ?_)
  rcases p with (e | f) | p
  · exact (continuous_apply e).comp continuous_fst
  · exact (continuous_apply f).comp continuous_snd
  · exact continuous_const

/-- At `σ = 0`, the moved coordinate matrices are the matrices `Z e`, so their branch matrices
are those of `Z`. -/
theorem branchMatrix_moved_zero {R : Type*} [CommRing R]
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) (τ : C.Flag → R) :
    C.branchMatrix (fun e ↦ Z e * !![1, (0 : (serreGraph C.data).E → R) e; 0, 1]) τ =
      C.branchMatrix Z τ := by
  simp only [Pi.zero_apply, ← Matrix.one_fin_two, Matrix.mul_one]

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ L → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy hZ in
/-- **At gluing parameters `0`, the marks of a quadruple are in general position on its
component.** Let `y` be homogeneous coordinates of the special points as in
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`. For the branch matrices with all gluing
parameters `0`, the vector of the mark of `q 3` on `plumbComponent C q` is nonzero, and those of
`q 0`, `q 1`, `q 2` are pairwise independent. -/
theorem markVector_branchMatrix_zero_plumbComponent (q : Fin 4 ↪ L) :
    C.markVector (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.plumbComponent q) (q 3) ≠ 0 ∧
      (of ![C.markVector (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.plumbComponent q) (q 0),
        C.markVector (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.plumbComponent q)
          (q 1)]).det ≠ 0 ∧
      (of ![C.markVector (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.plumbComponent q) (q 0),
        C.markVector (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.plumbComponent q)
          (q 2)]).det ≠ 0 ∧
      (of ![C.markVector (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.plumbComponent q) (q 1),
        C.markVector (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.plumbComponent q)
          (q 2)]).det ≠ 0 := by
  obtain ⟨h01, h02, h12⟩ := C.pairwise_ne_pointToward_plumbComponent q
  refine ⟨?_, C.det_markVector_branchMatrix_zero_ne_zero y hy hZ h01,
    C.det_markVector_branchMatrix_zero_ne_zero y hy hZ h02,
    C.det_markVector_branchMatrix_zero_ne_zero y hy hZ h12⟩
  by_cases h30 :
      C.pointToward (C.plumbComponent q) (q 3) = C.pointToward (C.plumbComponent q) (q 0)
  · exact C.markVector_branchMatrix_zero_ne_zero y hy hZ (h30.trans_ne h01)
  · exact C.markVector_branchMatrix_zero_ne_zero y hy hZ h30

include hy hZ in
/-- **The cross ratios for the moved branch matrices are continuous near `(0, 0, m₀)`.** Let `y`
be homogeneous coordinates of the special points as in
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`. For the moved coordinate matrices
`Z e * !![1, σ e; 0, 1]`, the gluing parameters `τ` and homogeneous coordinates `m` of the marks,
the cross ratios of the vectors of the marks of the quadruples `q` on `plumbComponent C q` are
continuous in `((σ, τ), m)` at every point near `((0, 0), m₀)`, where `m₀ j = y (.inr j)`. -/
theorem eventually_continuousAt_projDiv_crossRatioNum_branchMatrix [Finite L] :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr j)),
      ContinuousAt (fun p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (L → Fin 2 → ℂ) ↦
        fun q : Fin 4 ↪ L ↦ (projDiv
          ↑(C.crossRatioNum (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2
            (C.plumbComponent q) q)
          ↑(C.crossRatioDen (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2
            (C.plumbComponent q) q) : OnePoint ℂ)) p := by
  have h0 := C.markVector_branchMatrix_zero_plumbComponent y hy hZ
  refine C.eventually_continuousAt_projDiv_crossRatioNum
    ((C.continuous_branchMatrix_moved Z).comp continuous_fst) continuous_snd C.plumbComponent
    (fun q ↦ ?_) (fun q ↦ ?_)
  all_goals simp only [Function.comp_apply, Prod.fst_zero, Prod.snd_zero, branchMatrix_moved_zero]
  exacts [(h0 q).1, (h0 q).2]

include hy hZ in
/-- **The cross ratios for the moved branch matrices lie in the space of stable curves near
`(0, 0, m₀)`.** Let `C` be stable, let the matrices `Z e` be invertible, and let `y` be
homogeneous coordinates of the special points as in
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`. For the moved coordinate matrices
`Z e * !![1, σ e; 0, 1]`, the gluing parameters `τ` and homogeneous coordinates `m` of the marks,
the cross ratios of the vectors of the marks of the quadruples `q` on `plumbComponent C q` lie in
`moduliSet L` for all `((σ, τ), m)` near `((0, 0), m₀)`, where `m₀ j = y (.inr j)`: they are
limits of the cross ratios at parameters where no gluing parameter vanishes, which are those of
configurations. -/
theorem eventually_projDiv_crossRatioNum_branchMatrix_mem_moduliSet [Fintype L]
    (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr j)),
      (fun q : Fin 4 ↪ L ↦ projDiv
        (C.crossRatioNum (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2
          (C.plumbComponent q) q : ℂ)
        (C.crossRatioDen (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2
          (C.plumbComponent q) q : ℂ)) ∈ moduliSet L := by
  have h0 := C.markVector_branchMatrix_zero_plumbComponent y hy hZ
  -- Parameters with no gluing parameter zero are dense.
  have hD : Dense {p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (L → Fin 2 → ℂ) |
      ∀ f, p.1.2 f ≠ 0} := by
    have h := ((dense_univ (X := (serreGraph C.data).E → ℂ)).prod
      (dense_pi (ι := C.Flag) univ fun _ _ ↦ dense_compl_singleton (0 : ℂ))).prod
      (dense_univ (X := L → Fin 2 → ℂ))
    convert h using 1
    ext p
    simp
  -- There the branch matrices of a branch and of its reverse multiply to a nonzero scalar.
  have hM (p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (L → Fin 2 → ℂ)) : p ∈ closure
      {p' : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (L → Fin 2 → ℂ) |
        ∃ c : C.Flag → ℂ, (∀ f, c f ≠ 0) ∧ ∀ e,
          C.branchMatrix (fun e ↦ Z e * !![1, p'.1.1 e; 0, 1]) p'.1.2 e *
            C.branchMatrix (fun e ↦ Z e * !![1, p'.1.1 e; 0, 1]) p'.1.2
              ((serreGraph C.data).rev e) = c e.1 • 1} := by
    refine closure_mono (fun p' h ↦ ?_) (hD p)
    have hdet' (e : (serreGraph C.data).E) : (Z e * !![1, p'.1.1 e; 0, 1]).det ≠ 0 := by
      simpa [Matrix.det_mul, Matrix.det_fin_two_of] using hdet e
    exact ⟨fun f ↦ p'.1.2 f * ((Z (f, false) * !![1, p'.1.1 (f, false); 0, 1]).det *
        (Z (f, true) * !![1, p'.1.1 (f, true); 0, 1]).det),
      fun f ↦ mul_ne_zero (h f) (mul_ne_zero (hdet' _) (hdet' _)),
      C.branchMatrix_mul_branchMatrix_rev_eq_smul_node (fun e ↦ Z e * !![1, p'.1.1 e; 0, 1]) p'.1.2⟩
  refine C.eventually_projDiv_crossRatioNum_mem_moduliSet (C.three_le_card_of_isStable hC)
    ((C.continuous_branchMatrix_moved Z).comp continuous_fst) continuous_snd C.plumbComponent
    (fun v i ↦ ?_) (fun q ↦ ?_) (fun i j hij ↦ ?_) (Eventually.of_forall hM)
  all_goals simp only [Function.comp_apply, Prod.fst_zero, Prod.snd_zero, branchMatrix_moved_zero]
  · obtain ⟨j, -, -, hj, -⟩ := exists_pointToward_ne_ne hC v (C.pointToward v i)
    exact C.markVector_branchMatrix_zero_ne_zero y hy hZ (Ne.symm hj)
  · exact (h0 q).2
  · exact C.det_markVector_branchMatrix_zero_ne_zero y hy hZ (pointToward_ne_of_isBetween hij
      (SerreGraph.isBetween_left
        (C.isTree.nonempty_path (C.marking.point i).1 (C.marking.point j).1)))

end Moved

end TreeCurve

end SymplecticGeometry.StableCurve

end
