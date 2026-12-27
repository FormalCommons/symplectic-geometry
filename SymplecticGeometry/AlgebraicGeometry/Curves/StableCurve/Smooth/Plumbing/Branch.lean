/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.CrossRatio
import Mathlib.Topology.Algebra.MvPolynomial
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo

/-!
# The branch matrices of Möbius coordinates at the nodes

On a tree of spheres `C : TreeCurve L`, let `Z e` be a 2×2 matrix for each branch `e = (f, s)` of
the Serre graph of `C`: the matrix of a Möbius coordinate `u ↦ Z e • u` of the component of the
source of `e`, centred so that `u = 0` is the point where the node of `f` sits on that branch.
For gluing parameters `τ f`, one for each node, the branch matrix
`TreeCurve.branchMatrix C Z τ e = Z e * !![0, τ f; 1, 0] * adjugate (Z e.rev)` is the matrix of
the Möbius map that identifies `Z e.rev • u'` with `Z e • u` when `u * u' = τ f`, from the
coordinate of the target of `e` to that of its source. This file proves the facts about a single
branch that the general transition matrices and vectors of the marks of
`Smooth/Plumbing/Matrix.lean` need, and feeds them to that general theory:

* a ring homomorphism carries branch matrices to branch matrices
  (`TreeCurve.map_branchMatrix`); so, for the matrices `Z e * !![1, σ e; 0, 1]` of the
  coordinates moved by node positions `σ e`, the branch matrices, their transition matrices, the
  vectors of the marks and the denominators of their cross ratios are polynomial in `σ`, `τ` and
  the entries of `Z` (`TreeCurve.branchMatrix_eq_map_eval`,
  `TreeCurve.transitionMatrix_branchMatrix_eq_map_eval`,
  `TreeCurve.markVector_branchMatrix_eq_eval_comp`,
  `TreeCurve.crossRatioDen_branchMatrix_eq_eval`);
* the branch matrices of a branch and of its reverse multiply to the scalar
  `τ f * (det (Z e) * det (Z e.rev))` (`TreeCurve.branchMatrix_mul_branchMatrix_rev`), so for
  nonzero gluing parameters and invertible `Z` the vectors of a mark on two components correspond
  up to a nonzero scalar (`TreeCurve.exists_markVector_branchMatrix_eq_smul_mulVec`);
* at `τ f = 0` the branch matrix has rank one, with image the line of `Z e *ᵥ ![0, 1]`, the
  point where the node sits (`TreeCurve.branchMatrix_mulVec_of_eq_zero`); for the moved
  coordinates that point is `Z e *ᵥ ![σ e, 1]`
  (`TreeCurve.branchMatrix_shift_mulVec_of_eq_zero`). So at gluing parameters `0` the vector of a
  mark is a multiple of the coordinates of its projection
  (`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`);
* for the affine coordinates `Z e = !![1, a; 0, 1]` the branch matrix is the plumbing matrix
  (`TreeCurve.branchMatrix_eq_plumbingMatrix`);
* where the cross ratio of the tree at a quadruple `q` is finite, the denominator of the cross
  ratio of the vectors of the marks for the branch matrices does not vanish at gluing parameters
  `0` (`TreeCurve.crossRatioDen_branchMatrix_zero_ne_zero`), so it does not vanish for `(σ, τ)`
  near `0` (`TreeCurve.eventually_crossRatioDen_branchMatrix_ne_zero`), as
  `TreeCurve.eventually_eval_plumbDen_ne_zero` shows for the plumbing matrices.

The matrices `Z e` are parameters here: plain matrices, which are invertible exactly where the
coordinates are Möbius maps.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.branchMatrix`: the branch matrices.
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

/-! ### The branch matrices over a commutative ring -/

section Ring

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

/-- The determinant of a branch matrix is `-τ f * (det (Z e) * det (Z e'))`, with `e'` the reverse
of `e`. -/
theorem det_branchMatrix (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (τ : C.Flag → R) (e : (serreGraph C.data).E) :
    (C.branchMatrix Z τ e).det =
      -τ e.1 * ((Z e).det * (Z ((serreGraph C.data).rev e)).det) := by
  rw [branchMatrix_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_fin_two_of,
    Matrix.det_adjugate, Fintype.card_fin, pow_one]
  ring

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
  calc Z e * !![0, τ e.1; 1, 0] * (Z ((serreGraph C.data).rev e)).adjugate *
        (Z ((serreGraph C.data).rev e) * !![0, τ e.1; 1, 0] * (Z e).adjugate)
      = Z e * (!![0, τ e.1; 1, 0] * ((Z ((serreGraph C.data).rev e)).adjugate *
          Z ((serreGraph C.data).rev e)) * !![0, τ e.1; 1, 0]) * (Z e).adjugate := by
        simp only [Matrix.mul_assoc]
    _ = ((Z ((serreGraph C.data).rev e)).det * τ e.1) • (Z e * (Z e).adjugate) := by
        rw [Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hJ,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
          smul_smul]
    _ = _ := by
        rw [Matrix.mul_adjugate, smul_smul]
        ring_nf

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
theorem branchMatrix_shift_mulVec_of_eq_zero
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) (σ : (serreGraph C.data).E → R)
    {τ : C.Flag → R} {e : (serreGraph C.data).E} (hτ : τ e.1 = 0) (u : Fin 2 → R) :
    ∃ c : R, C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ e *ᵥ u = c • (Z e *ᵥ ![σ e, 1]) := by
  refine ⟨_, (C.branchMatrix_mulVec_of_eq_zero _ hτ u).trans (congrArg _ ?_)⟩
  rw [← Matrix.mulVec_mulVec]
  congr 1
  ext k
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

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

/-- A ring homomorphism carries a branch matrix to the branch matrix of the images of the
coordinate matrices and of the gluing parameters. -/
theorem map_branchMatrix (φ : R →+* S) (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (τ : C.Flag → R) (e : (serreGraph C.data).E) :
    φ.mapMatrix (C.branchMatrix Z τ e) = C.branchMatrix (fun e ↦ φ.mapMatrix (Z e)) (φ ∘ τ) e := by
  rw [branchMatrix_def, branchMatrix_def, map_mul, map_mul, RingHom.map_adjugate]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Ring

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
theorem map_eval_branchCoordPoly (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (σ : (serreGraph C.data).E → R) (τ : C.Flag → R) (e : (serreGraph C.data).E) :
    (eval (Sum.elim (Sum.elim σ τ) fun p ↦ Z p.1 p.2.1 p.2.2)).mapMatrix (C.branchCoordPoly e) =
      Z e * !![1, σ e; 0, 1] := by
  rw [branchCoordPoly_def, map_mul]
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
    rw [map_eval_branchCoordPoly]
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
    (fun e ↦ by
      rw [C.branchMatrix_mul_branchMatrix_rev]
      obtain ⟨f, b⟩ := e
      rw [serreGraph_rev]
      cases b
      · rw [Bool.not_false]
      · rw [Bool.not_true, mul_comm (Z (f, true)).det])
    m v w i

/-- **The vectors of the marks for the branch matrices at gluing parameters `0`.** Let `y p` be
homogeneous coordinates of each special point `p` in the coordinate of its component, such that
two special points of one component with dependent coordinates are equal, and such that the
coordinates of each flag point `e` are `Z e *ᵥ ![0, 1]`. Then for all gluing parameters `0` the
vector of the mark of `i` on `v` is a nonzero multiple of `y q`, where `q` is the special point of
`v` at the projection `C.pointToward v i` of that mark onto `v`. -/
theorem exists_markVector_branchMatrix_zero_eq_smul
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K} (y : C.Flag × Bool ⊕ L → Fin 2 → K)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) (v : C.V) (i : L) :
    ∃ q, C.marking.specialPoint q = ⟨v, C.pointToward v i⟩ ∧
      ∃ c : K, c ≠ 0 ∧ C.markVector (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) v i = c • y q :=
  C.exists_markVector_eq_smul_pointToward y hy
    (fun e ↦ ⟨1, one_ne_zero, fun u ↦ by
      rw [C.branchMatrix_mulVec_eq_det_smul_of_eq_zero Z (τ := 0) (Pi.zero_apply _), one_mul,
        hZ, hZ]⟩) v i

end Field

/-! ### The denominators of the cross ratios near gluing parameters `0` -/

section CrossRatio

open MvPolynomial Matrix

/-- Where the cross ratio of the tree at a quadruple `q` is finite, the projections of the marks
of `q 0` and `q 1`, and those of `q 2` and `q 3`, onto `plumbComponent C q` are distinct. -/
theorem pointToward_plumbComponent_ne_of_crossRatios_ne [Finite L] {q : Fin 4 ↪ L}
    (hq : C.crossRatios q ≠ ∞) :
    C.pointToward (C.plumbComponent q) (q 0) ≠ C.pointToward (C.plumbComponent q) (q 1) ∧
      C.pointToward (C.plumbComponent q) (q 2) ≠ C.pointToward (C.plumbComponent q) (q 3) := by
  have := Fintype.ofFinite L
  have h0 := (C.eventually_eval_plumbDen_ne_zero hq).self_of_nhds
  rw [Prod.fst_zero, Prod.snd_zero, plumbDen_def, map_mul, eval_det_plumbVector,
    eval_det_plumbVector] at h0
  simp only [Pi.zero_apply, add_zero] at h0
  -- The vectors of two marks with the same projection span the same line, so are dependent.
  have key (k l : Fin 4) (h : (of ![C.markVector (C.plumbingMatrix C.stratumCoord 0)
      (fun j ↦ ![C.stratumCoord (.inr j), 1]) (C.plumbComponent q) (q k),
      C.markVector (C.plumbingMatrix C.stratumCoord 0)
      (fun j ↦ ![C.stratumCoord (.inr j), 1]) (C.plumbComponent q) (q l)]).det ≠ 0) :
      C.pointToward (C.plumbComponent q) (q k) ≠ C.pointToward (C.plumbComponent q) (q l) :=
    fun he ↦ h ((eq_iff_det_eq_zero (C.mk_markVector_stratumCoord_zero _ (q k)).symm
      (C.mk_markVector_stratumCoord_zero _ (q l)).symm).mp (by rw [he]))
  exact ⟨key 0 1 (left_ne_zero_of_mul h0), key 2 3 (right_ne_zero_of_mul h0)⟩

/-- **The denominator of a finite cross ratio does not vanish at gluing parameters `0`.** Let `y`
be homogeneous coordinates of the special points as in
`TreeCurve.exists_markVector_branchMatrix_zero_eq_smul`. If the cross ratio of the tree at the
quadruple `q` is finite, the denominator of the cross ratio of the vectors of the marks of `q` on
`plumbComponent C q`, for the branch matrices with all gluing parameters `0`, is nonzero. -/
theorem crossRatioDen_branchMatrix_zero_ne_zero [Finite L]
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} (y : C.Flag × Bool ⊕ L → Fin 2 → ℂ)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) {q : Fin 4 ↪ L}
    (hq : C.crossRatios q ≠ ∞) :
    C.crossRatioDen (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.plumbComponent q) q ≠ 0 := by
  obtain ⟨h01, h23⟩ := C.pointToward_plumbComponent_ne_of_crossRatios_ne hq
  -- Each vector is a nonzero multiple of the coordinates of the projection of its mark.
  have hdet (k l : Fin 4)
      (hkl : C.pointToward (C.plumbComponent q) (q k) ≠ C.pointToward (C.plumbComponent q) (q l)) :
      (of ![C.markVector (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.plumbComponent q) (q k),
        C.markVector (C.branchMatrix Z 0) (fun j ↦ y (.inr j)) (C.plumbComponent q) (q l)]).det ≠
        0 := by
    obtain ⟨a, ha, c, hc, hk⟩ :=
      C.exists_markVector_branchMatrix_zero_eq_smul y hy hZ (C.plumbComponent q) (q k)
    obtain ⟨b, hb, d, hd, hl⟩ :=
      C.exists_markVector_branchMatrix_zero_eq_smul y hy hZ (C.plumbComponent q) (q l)
    rw [hk, hl, det_of_smul_smul]
    refine mul_ne_zero (mul_ne_zero hc hd) fun h ↦ hkl ?_
    have hab := hy a b ((congrArg Sigma.fst ha).trans (congrArg Sigma.fst hb).symm) h
    subst hab
    exact eq_of_heq (Sigma.mk.inj (ha.symm.trans hb)).2
  rw [crossRatioDen_def]
  exact mul_ne_zero (hdet 0 1 h01) (hdet 2 3 h23)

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
theorem eventually_crossRatioDen_branchMatrix_ne_zero_of_crossRatios_ne [Finite L]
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

end TreeCurve

end SymplecticGeometry.StableCurve

end
