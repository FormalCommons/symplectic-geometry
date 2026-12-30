/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.GroupWithZero
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.CrossRatio
public import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.StableTree
import SymplecticGeometry.Analysis.Matrix.DenseDet
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic
import SymplecticGeometry.LinearAlgebra.Matrix.Notation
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

* the coordinates `TreeCurve.branchCoord C Z σ e w` of `w` at the branch `e`, for the matrices
  `Z e * !![1, σ e; 0, 1]` of the coordinates moved by node positions `σ e`, with their
  homogeneity in `w` and their first entry as a determinant (`TreeCurve.branchCoord_apply_zero`);
* the affine coordinate `TreeCurve.branchAffineCoord C Z σ e w`, the quotient of the two
  coordinates at `e`, with its continuity where the second coordinate is nonzero
  (`TreeCurve.continuousAt_branchAffineCoord`), also as a function of a point `z` of the
  projective line, `∞` included (`TreeCurve.continuousAt_branchAffineCoord_toHomogeneous`), its
  division by `ε` when `Z e` is rescaled to `Z e * !![ε, 0; 0, 1]`
  (`TreeCurve.branchAffineCoord_mul_dilation`), and the coordinates at `e` in terms of it
  (`TreeCurve.branchCoord_eq_smul_branchAffineCoord`), and, where `Z e` is invertible, the point
  `σ e + u` of the coordinate of `e` as the vectors with affine coordinate `u`
  (`TreeCurve.ofHomogeneous_eq_ofHomogeneous_mulVec_iff`);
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
  homogeneous coordinates of the marks: near `((0, 0), m₀)`, vectors of marks that are
  independent at `((0, 0), m₀)` stay independent
  (`TreeCurve.eventually_det_markVector_branchMatrix_moved_ne_zero_of_det_ne_zero`); for `m₀`
  the coordinates of the marks in `y`, so do those of two marks with distinct projections
  (`TreeCurve.eventually_det_markVector_branchMatrix_moved_ne_zero_of_pointToward_ne`), and, for
  finitely many marks, uniformly in them
  (`TreeCurve.eventually_det_markVector_branchMatrix_moved_ne_zero`), and the cross ratios
  of the marks on the components `crossRatioComponent C q`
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
  topology of a subspace. For fixed `Z`, `σ` and `τ`, a finite cross ratio
  `TreeCurve.branchCrossRatios` has an affine reading that is `C^n` in a `C^n` family of
  coordinates of the marks (`TreeCurve.contDiffAt_affineChart_branchCrossRatios`), the quotient
  of `TreeCurve.contDiff_crossRatioNum` by `TreeCurve.contDiff_crossRatioDen` near it.
* in the tree `C.markAt v z hz` with a new mark on `v`, given the homogeneous coordinates of a
  mark `l` of `v`, the vectors of the new mark and of `l` agree on every component while those
  of the other marks of a quadruple stay independent of them near `((0, 0), m₀)`, so the cross
  ratio of a quadruple with the new mark at the position `a` and `l` at the position `b` is
  `OnePoint.crossRatioOfPair ℂ a b` there
  (`TreeCurve.eventually_branchCrossRatios_markAt_eq_crossRatioOfPair`).

The matrices `Z e` are parameters here: plain matrices, which are invertible exactly where the
coordinates are Möbius maps.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.branchCoord`: the coordinates of a vector at a branch,
  for coordinate matrices moved by node positions.
* `SymplecticGeometry.StableCurve.TreeCurve.branchAffineCoord`: the affine coordinate of a vector
  at a branch.
* `SymplecticGeometry.StableCurve.TreeCurve.movedCoordMatrixPoly`: the moved coordinate matrices
  over the polynomial ring of the parameters.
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

/-! ### The coordinates at a branch -/

section BranchCoord

open Matrix

variable {R : Type*} [CommRing R]

/-- **The coordinates of `w` at the branch `e`**, for matrices `Z` of coordinates at the branches
and node positions `σ`: the vector `adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w`. Where `Z e` is
invertible and the entry `a 1` of this vector `a` is nonzero, the point of `w` is the point
`σ e + a 0 / a 1` of the coordinate `u ↦ Z e *ᵥ ![u, 1]` of `e`. -/
def branchCoord (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (σ : (serreGraph C.data).E → R) (e : (serreGraph C.data).E) (w : Fin 2 → R) : Fin 2 → R :=
  adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w

/-- The definition of the coordinates at a branch. -/
theorem branchCoord_def (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (σ : (serreGraph C.data).E → R) (e : (serreGraph C.data).E) (w : Fin 2 → R) :
    C.branchCoord Z σ e w = adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w :=
  (rfl)

variable (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) (σ : (serreGraph C.data).E → R)
  (e : (serreGraph C.data).E)

/-- The coordinates at a branch are homogeneous in `w`: they commute with scalars. -/
@[simp]
theorem branchCoord_smul (c : R) (w : Fin 2 → R) :
    C.branchCoord Z σ e (c • w) = c • C.branchCoord Z σ e w := by
  simp only [branchCoord_def, mulVec_smul]

/-- The coordinates of `0` at a branch are `0`. -/
@[simp]
theorem branchCoord_zero : C.branchCoord Z σ e 0 = 0 := by
  simp only [branchCoord_def, mulVec_zero]

/-- The first coordinate of `w` at the branch `e` is minus the determinant of the matrix with
rows `Z e *ᵥ ![σ e, 1]` and `w`. -/
theorem branchCoord_apply_zero (w : Fin 2 → R) :
    C.branchCoord Z σ e w 0 = -(of ![Z e *ᵥ ![σ e, 1], w]).det := by
  rw [det_of_mulVec_eq_neg_adjugate_mul_mulVec, neg_neg, branchCoord_def]

/-- The first coordinate of `w` at the branch `e` vanishes exactly when the matrix with rows
`Z e *ᵥ ![σ e, 1]` and `w` has determinant zero. -/
theorem branchCoord_apply_zero_eq_zero_iff (w : Fin 2 → R) :
    C.branchCoord Z σ e w 0 = 0 ↔ (of ![Z e *ᵥ ![σ e, 1], w]).det = 0 := by
  rw [branchCoord_def]
  exact adjugate_mul_affine_mulVec_zero_eq_zero_iff (Z e) (σ e) w

/-- Over a ring without zero divisors, where `Z e` is invertible the coordinates at `e` of a
nonzero vector are nonzero. -/
theorem branchCoord_ne_zero [NoZeroDivisors R] {w : Fin 2 → R} (hZ : (Z e).det ≠ 0)
    (hw : w ≠ 0) : C.branchCoord Z σ e w ≠ 0 := by
  rw [branchCoord_def]
  exact adjugate_mulVec_ne_zero ((det_mul_fin_two_of_one_zero_one _ _).trans_ne hZ) hw

/-- Over a ring without zero divisors, where `Z e` is invertible, a nonzero vector `w` whose
determinant with `Z e *ᵥ ![σ e, 1]` vanishes has nonzero second coordinate at `e`: its first
coordinate vanishes, and its coordinates do not all vanish. -/
theorem branchCoord_apply_one_ne_zero_of_det_eq_zero [NoZeroDivisors R] {w : Fin 2 → R}
    (hZ : (Z e).det ≠ 0) (hw : w ≠ 0) (hd : (of ![Z e *ᵥ ![σ e, 1], w]).det = 0) :
    C.branchCoord Z σ e w 1 ≠ 0 := fun h1 ↦
  C.branchCoord_ne_zero Z σ e hZ hw <| funext fun i ↦ by
    fin_cases i
    exacts [(C.branchCoord_apply_zero_eq_zero_iff Z σ e w).2 hd, h1]

/-- The coordinates at a branch are continuous in the node positions and in `w`. -/
@[fun_prop]
theorem continuous_branchCoord [TopologicalSpace R] [IsTopologicalRing R] {X : Type*}
    [TopologicalSpace X] {σ : X → (serreGraph C.data).E → R} {w : X → Fin 2 → R}
    (hσ : Continuous σ) (hw : Continuous w) :
    Continuous fun x ↦ C.branchCoord Z (σ x) e (w x) := by
  simp only [branchCoord_def]
  fun_prop

end BranchCoord

/-! ### The affine coordinate at a branch -/

section BranchAffineCoord

variable {K : Type*} [Field K]

/-- **The affine coordinate of `w` at the branch `e`**: the quotient `a 0 / a 1` of the entries
of `a = C.branchCoord Z σ e w`. Where `a 1 ≠ 0`, the vector `a` is `a 1 • ![u, 1]` for this
affine coordinate `u` (`TreeCurve.branchCoord_eq_smul_branchAffineCoord`); since `branchCoord`
is the adjugate of `Z e * !![1, σ e; 0, 1]` applied to `w`, this means, when `Z e` is invertible,
that the point of `w` is `σ e + u` in the coordinate `u ↦ Z e *ᵥ ![u, 1]` of `e`. Where `a 1 = 0`
it is `0`. -/
def branchAffineCoord (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K)
    (σ : (serreGraph C.data).E → K) (e : (serreGraph C.data).E) (w : Fin 2 → K) : K :=
  C.branchCoord Z σ e w 0 / C.branchCoord Z σ e w 1

/-- The definition of the affine coordinate at a branch. -/
theorem branchAffineCoord_def (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K)
    (σ : (serreGraph C.data).E → K) (e : (serreGraph C.data).E) (w : Fin 2 → K) :
    C.branchAffineCoord Z σ e w = C.branchCoord Z σ e w 0 / C.branchCoord Z σ e w 1 :=
  (rfl)

variable (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K) (σ : (serreGraph C.data).E → K)
  (e : (serreGraph C.data).E)

/-- The affine coordinate at a branch does not change when `w` is scaled by a nonzero number. -/
theorem branchAffineCoord_smul {c : K} (hc : c ≠ 0) (w : Fin 2 → K) :
    C.branchAffineCoord Z σ e (c • w) = C.branchAffineCoord Z σ e w := by
  simp only [branchAffineCoord_def, branchCoord_smul, Pi.smul_apply, smul_eq_mul,
    mul_div_mul_left _ _ hc]

/-- Where the second coordinate at the branch vanishes, the affine coordinate is `0`. -/
theorem branchAffineCoord_of_apply_one_eq_zero {w : Fin 2 → K}
    (h₁ : C.branchCoord Z σ e w 1 = 0) : C.branchAffineCoord Z σ e w = 0 := by
  rw [branchAffineCoord_def, h₁, div_zero]

/-- The affine coordinate at a branch vanishes exactly when one of the two coordinates at the
branch does. -/
theorem branchAffineCoord_eq_zero_iff' {w : Fin 2 → K} :
    C.branchAffineCoord Z σ e w = 0 ↔
      C.branchCoord Z σ e w 0 = 0 ∨ C.branchCoord Z σ e w 1 = 0 := by
  rw [branchAffineCoord_def, div_eq_zero_iff]

/-- Where the second coordinate at the branch is nonzero, the affine coordinate vanishes exactly
when the first coordinate does. -/
theorem branchAffineCoord_eq_zero_iff {w : Fin 2 → K} (h₁ : C.branchCoord Z σ e w 1 ≠ 0) :
    C.branchAffineCoord Z σ e w = 0 ↔ C.branchCoord Z σ e w 0 = 0 := by
  rw [branchAffineCoord_def, div_eq_zero_iff, or_iff_left h₁]

/-- Where the second coordinate at the branch is nonzero, the coordinates at the branch are that
coordinate times `![u, 1]`, for the affine coordinate `u`. -/
theorem branchCoord_eq_smul_branchAffineCoord {w : Fin 2 → K}
    (h₁ : C.branchCoord Z σ e w 1 ≠ 0) :
    C.branchCoord Z σ e w = C.branchCoord Z σ e w 1 • ![C.branchAffineCoord Z σ e w, 1] := by
  rw [branchAffineCoord_def]
  exact Matrix.eq_smul_vec2_div_one h₁

/-- **The point with coordinate `σ e + u` at a branch, in the affine coordinate there.** Where
`Z e` is invertible, a nonzero vector `w` gives the point `σ e + u` of the coordinate
`x ↦ Z e *ᵥ ![x, 1]` of `e` exactly when its second coordinate at `e`
(`TreeCurve.branchCoord`) is nonzero and its affine coordinate at `e`
(`TreeCurve.branchAffineCoord`) is `u`. -/
theorem ofHomogeneous_eq_ofHomogeneous_mulVec_iff {w : Fin 2 → K} (hZ : (Z e).det ≠ 0)
    (hw : w ≠ 0) (u : K) :
    OnePoint.ofHomogeneous w = OnePoint.ofHomogeneous (Z e *ᵥ ![σ e + u, 1]) ↔
      C.branchCoord Z σ e w 1 ≠ 0 ∧ C.branchAffineCoord Z σ e w = u := by
  rw [eq_comm, OnePoint.ofHomogeneous_eq_ofHomogeneous_iff
    (Matrix.mulVec_vecCons_one_ne_zero hZ _) hw,
    Matrix.det_of_mulVec_eq_zero_iff hZ (σ e) (σ e + u) hw, ← branchCoord_def,
    branchAffineCoord_def, add_right_inj, eq_comm]

/-- The affine coordinate at a branch is continuous in the node positions and in `w` at each
point where the second coordinate at the branch is nonzero. -/
theorem continuousAt_branchAffineCoord [TopologicalSpace K] [IsTopologicalRing K]
    [ContinuousInv₀ K] {X : Type*} [TopologicalSpace X] {σ : X → (serreGraph C.data).E → K}
    {w : X → Fin 2 → K} (hσ : Continuous σ) (hw : Continuous w) {x : X}
    (h₁ : C.branchCoord Z (σ x) e (w x) 1 ≠ 0) :
    ContinuousAt (fun x ↦ C.branchAffineCoord Z (σ x) e (w x)) x := by
  simp only [branchAffineCoord_def]
  have ha (i : Fin 2) : Continuous fun x ↦ C.branchCoord Z (σ x) e (w x) i := by fun_prop
  exact (ha 0).continuousAt.div (ha 1).continuousAt h₁

/-- **The affine coordinate in a rescaled coordinate.** Replacing the coordinate `Z e` by
`Z e * !![ε, 0; 0, 1]`, which gives the point of coordinate `ε * u` in `Z e` the coordinate `u`,
divides the affine coordinate by `ε`, the node position `σ e` becoming `ε * σ e` in `Z e`. For
`ε = 0` both sides are `0`. -/
theorem branchAffineCoord_mul_dilation (ε : K) (w : Fin 2 → K) :
    C.branchAffineCoord (fun e ↦ Z e * !![ε, 0; 0, 1]) σ e w =
      ε⁻¹ * C.branchAffineCoord Z (ε • σ) e w := by
  have hm : !![ε, 0; 0, 1] * !![1, σ e; 0, 1] = !![1, (ε • σ) e; 0, 1] * !![ε, 0; 0, 1] := by
    simp
  have hc : C.branchCoord (fun e ↦ Z e * !![ε, 0; 0, 1]) σ e w =
      ![C.branchCoord Z (ε • σ) e w 0, ε * C.branchCoord Z (ε • σ) e w 1] := by
    rw [branchCoord_def, branchCoord_def, Matrix.mul_assoc, hm, ← Matrix.mul_assoc,
      Matrix.adjugate_mul_dilation_mulVec]
  simp only [branchAffineCoord_def, hc, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **The affine coordinate of a point of the projective line is continuous** in the point `z`,
at each `z` whose coordinates `OnePoint.toHomogeneous z` have nonzero second coordinate at the
branch (for invertible `Z e`, each `z` other than the pole `ofHomogeneous (Z e *ᵥ ![1, 0])` of
the coordinate at the branch); `z = ∞` included, although `OnePoint.toHomogeneous` is not
continuous there. -/
theorem continuousAt_branchAffineCoord_toHomogeneous {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [ProperSpace 𝕜] (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) 𝕜)
    (σ : (serreGraph C.data).E → 𝕜) (e : (serreGraph C.data).E) {z : OnePoint 𝕜}
    (h₁ : C.branchCoord Z σ e (OnePoint.toHomogeneous z) 1 ≠ 0) :
    ContinuousAt (fun z ↦ C.branchAffineCoord Z σ e (OnePoint.toHomogeneous z)) z := by
  obtain ⟨u, hu, hev⟩ := OnePoint.exists_contMDiffAt_toHomogeneous_eq_smul 0 z
  refine ContinuousAt.congr (f := fun b ↦ C.branchAffineCoord Z σ e (u b)) ?_
    (hev.mono fun b ⟨c, hc, hb⟩ ↦ ?_)
  · obtain ⟨c, -, hz⟩ := hev.self_of_nhds
    rw [hz, branchCoord_smul, Pi.smul_apply, smul_eq_mul] at h₁
    have ha (i : Fin 2) : ContinuousAt (fun b ↦ C.branchCoord Z σ e (u b) i) z :=
      ((continuous_apply i).comp (C.continuous_branchCoord Z e continuous_const
        continuous_id)).continuousAt.comp hu.continuousAt
    simp only [branchAffineCoord_def]
    exact (ha 0).div (ha 1) (right_ne_zero_of_mul h₁)
  · exact ((congrArg _ hb).trans (C.branchAffineCoord_smul Z σ e hc _)).symm

/-- The norm of the affine coordinate at a branch is the quotient of the norms of the two
coordinates at the branch. -/
theorem norm_branchAffineCoord {K : Type*} [NormedField K]
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K) (σ : (serreGraph C.data).E → K)
    (e : (serreGraph C.data).E) (w : Fin 2 → K) :
    ‖C.branchAffineCoord Z σ e w‖ = ‖C.branchCoord Z σ e w 0‖ / ‖C.branchCoord Z σ e w 1‖ := by
  rw [branchAffineCoord_def, norm_div]

end BranchAffineCoord

/-! ### Polynomial dependence on the parameters -/

section Polynomial

open OnePoint

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- **The moved coordinate matrices over the polynomial ring of the parameters.** The variables
`.inl (.inl e)` are the node positions `σ e`, the variables `.inl (.inr f)` the gluing parameters
`τ f`, and the variables `.inr (e, i, j)` the entries of the matrices `Z e`; the matrix of the
branch `e` is `Z e * !![1, σ e; 0, 1]` with these variables. -/
def movedCoordMatrixPoly (e : (serreGraph C.data).E) :
    Matrix (Fin 2) (Fin 2)
      (MvPolynomial (((serreGraph C.data).E ⊕ C.Flag) ⊕ (serreGraph C.data).E × Fin 2 × Fin 2) R) :=
  Matrix.of (fun i j ↦ X (.inr (e, i, j))) * !![1, X (.inl (.inl e)); 0, 1]

/-- The definition of the polynomial coordinate matrices. -/
theorem movedCoordMatrixPoly_def (e : (serreGraph C.data).E) :
    C.movedCoordMatrixPoly (R := R) e =
      Matrix.of (fun i j ↦ X (.inr (e, i, j))) * !![1, X (.inl (.inl e)); 0, 1] :=
  (rfl)

/-- Evaluated at `(σ, τ, Z)`, the polynomial coordinate matrix of `e` is
`Z e * !![1, σ e; 0, 1]`. -/
@[simp]
theorem map_eval_movedCoordMatrixPoly (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (σ : (serreGraph C.data).E → R) (τ : C.Flag → R) (e : (serreGraph C.data).E) :
    (C.movedCoordMatrixPoly e).map (eval (Sum.elim (Sum.elim σ τ) fun p ↦ Z p.1 p.2.1 p.2.2)) =
      Z e * !![1, σ e; 0, 1] := by
  rw [← RingHom.mapMatrix_apply, movedCoordMatrixPoly_def, map_mul]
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
        (C.branchMatrix C.movedCoordMatrixPoly (fun f ↦ X (.inl (.inr f))) e) := by
  rw [map_branchMatrix]
  congr 1
  · ext e : 1
    rw [RingHom.mapMatrix_apply, map_eval_movedCoordMatrixPoly]
  · ext f
    simp

/-- **The transition matrices of the branch matrices are polynomial in the parameters**, as the
branch matrices are (`TreeCurve.branchMatrix_eq_map_eval`). -/
theorem transitionMatrix_branchMatrix_eq_map_eval
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) (σ : (serreGraph C.data).E → R)
    (τ : C.Flag → R) (v w : C.V) :
    C.transitionMatrix (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) v w =
      (eval (Sum.elim (Sum.elim σ τ) fun p ↦ Z p.1 p.2.1 p.2.2)).mapMatrix
        (C.transitionMatrix (C.branchMatrix C.movedCoordMatrixPoly (fun f ↦ X (.inl (.inr f)))) v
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
        C.markVector (C.branchMatrix C.movedCoordMatrixPoly (fun f ↦ X (.inl (.inr f)))) m v i := by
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
        (C.crossRatioDen (C.branchMatrix C.movedCoordMatrixPoly (fun f ↦ X (.inl (.inr f)))) m w
          q) := by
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

/-- **A nonzero vector is at a flag point, at a mark, or off the special points.** Let `C` be
stable, let `y` be as in `TreeCurve.eq_of_ofHomogeneous_eq`, with `ofHomogeneous (y p)` the point
of the special point `p` (`hyC`), and let `w ≠ 0`. Then on the component `v`, either the vector
`y (inl (f, s))` of the flag point of a branch `(f, s)` on `v` is dependent on `w`, or `w` gives
the point of a mark `l` of `v`, or `w` gives no special point of `v` and no vector of a special
point of `v` is dependent on `w`. -/
theorem exists_flagPoint_or_exists_mark_or_notMem_specialPoints [Fintype L] {C : TreeCurve L}
    (hC : C.IsStable) (y : C.Flag × Bool ⊕ L → Fin 2 → ℂ)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hyC : ∀ p, ofHomogeneous (y p) = (C.marking.specialPoint p).2) (v : C.V) {w : Fin 2 → ℂ}
    (hw : w ≠ 0) :
    (∃ f s, (flagPoint C.data (f, s)).1 = v ∧ (Matrix.of ![y (.inl (f, s)), w]).det = 0) ∨
      (∃ l, (C.marking.point l).1 = v ∧ ofHomogeneous w = ofHomogeneous (y (.inr l))) ∨
      (ofHomogeneous w ∉ C.marking.specialPoints v ∧
        ∀ p, (C.marking.specialPoint p).1 = v → (Matrix.of ![y p, w]).det ≠ 0) := by
  by_cases hsp : ∃ q, (C.marking.specialPoint q).1 = v ∧ (Matrix.of ![y q, w]).det = 0
  · obtain ⟨q, hqv, hd⟩ := hsp
    rcases q with ⟨f, s⟩ | l
    · rw [Marking.specialPoint_inl] at hqv
      exact Or.inl ⟨f, s, hqv, hd⟩
    · rw [Marking.specialPoint_inr] at hqv
      refine Or.inr (Or.inl ⟨l, hqv, ?_⟩)
      rw [ofHomogeneous_eq_ofHomogeneous_iff hw (C.ne_zero_of_det_eq_zero_imp_eq hC y hy _),
        Matrix.det_of_swap, hd, neg_zero]
  · simp only [not_exists, not_and] at hsp
    refine Or.inr (Or.inr ⟨fun hz ↦ ?_, hsp⟩)
    obtain ⟨q, hqv, hqz⟩ := (C.marking.mem_specialPoints_iff_exists_specialPoint).1 hz
    exact hsp q hqv (det_eq_zero_of_ofHomogeneous_eq (by rw [hyC, hqz]))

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
of the mark of `q k` onto it. Then no three of the points `OnePoint.ofHomogeneous (y (p k))`
coincide. -/
theorem noThreeCoincide_ofHomogeneous_of_pair (q : Fin 4 ↪ L)
    {p : Fin 4 → C.Flag × Bool ⊕ L}
    (hp : ∀ k, C.marking.specialPoint (p k) =
      ⟨C.crossRatioComponent q, C.pointToward (C.crossRatioComponent q) (q k)⟩) :
    Function.NoThreeCoincide fun k ↦ ofHomogeneous (y (p k)) := by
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
  refine Function.noThreeCoincide_iff.2 fun a b d hab had hbd h h' ↦ ?_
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
  rw [crossRatioExtend_eq_det (v := v) hv0 hmk (C.noThreeCoincide_ofHomogeneous_of_pair y hy q hp),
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
        (C.moveSpecialPoints _ hx).pointToward w (q l) :=
    (pointToward_moveSpecialPoints_eq_iff hx).not.2 h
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

/-- **Independent vectors of marks stay independent near `((0, 0), m₀)`.** For coordinate
matrices `Z` and homogeneous coordinates `m₀` of the marks, for all `((σ, τ), m)` near
`((0, 0), m₀)` and all `v`, `i`, `j`: if the vectors of the marks of `i` and `j` on `v`, for the
branch matrices of `Z` at gluing parameters `0` and the coordinates `m₀`, are the rows of a
matrix of nonzero determinant, then so are their vectors for the moved coordinate matrices
`Z e * !![1, σ e; 0, 1]`, the gluing parameters `τ` and the coordinates `m`. -/
theorem eventually_det_markVector_branchMatrix_moved_ne_zero_of_det_ne_zero {R : Type*}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T1Space R] [Finite L]
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) (m₀ : L → Fin 2 → R) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → R) × (C.Flag → R)), m₀), ∀ v i j,
      (of ![C.markVector (C.branchMatrix Z 0) m₀ v i,
        C.markVector (C.branchMatrix Z 0) m₀ v j]).det ≠ 0 →
      (of ![C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2 v i,
        C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2 v j]).det ≠
          0 := by
  refine eventually_all.2 fun v ↦ eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
    eventually_imp_distrib_left.2 fun h ↦ C.eventually_det_markVector_ne_zero
      ((C.continuous_branchMatrix_moved Z).comp continuous_fst) continuous_snd ?_
  simpa only [Function.comp_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    branchMatrix_mul_one_fin_two] using h

/-- **Two marks with distinct projections have independent vectors near `((0, 0), m₀)`.** Let
`y` be homogeneous coordinates of the special points with `y (.inl e) = Z e *ᵥ ![0, 1]`, such
that two special points of one component with dependent coordinates are equal, and let
`m₀ j = y (.inr j)`. If the marks of `i` and `j` project to distinct points of `v`, then for all
`((σ, τ), m)` near `((0, 0), m₀)` their vectors on `v`, for the moved coordinate matrices
`Z e * !![1, σ e; 0, 1]`, the gluing parameters `τ` and the coordinates `m`, are the rows of a
matrix of nonzero determinant. -/
theorem eventually_det_markVector_branchMatrix_moved_ne_zero_of_pointToward_ne {K : Type*}
    [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K} (y : C.Flag × Bool ⊕ L → Fin 2 → K)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) {v : C.V} {i j : L}
    (h : C.pointToward v i ≠ C.pointToward v j) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → K) × (C.Flag → K)), fun j ↦ y (.inr j)),
      (of ![C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2 v i,
        C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2 v j]).det ≠
          0 := by
  refine C.eventually_det_markVector_ne_zero
    ((C.continuous_branchMatrix_moved Z).comp continuous_fst) continuous_snd ?_
  simpa only [Function.comp_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    branchMatrix_mul_one_fin_two] using C.det_markVector_branchMatrix_zero_ne_zero' y hy hZ h

/-- **Marks with distinct projections have independent vectors near `((0, 0), m₀)`.** Let `y`
be homogeneous coordinates of the special points with `y (.inl e) = Z e *ᵥ ![0, 1]`, such that
two special points of one component with dependent coordinates are equal, and let
`m₀ j = y (.inr j)`. For all `((σ, τ), m)` near `((0, 0), m₀)` and all `v`, `i`, `j`: if the
marks of `i` and `j` project to distinct points of `v`, their vectors on `v`, for the moved
coordinate matrices `Z e * !![1, σ e; 0, 1]`, the gluing parameters `τ` and the coordinates `m`,
are the rows of a matrix of nonzero determinant. -/
theorem eventually_det_markVector_branchMatrix_moved_ne_zero {K : Type*} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] [Finite L]
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K} (y : C.Flag × Bool ⊕ L → Fin 2 → K)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → K) × (C.Flag → K)), fun j ↦ y (.inr j)),
      ∀ v i j, C.pointToward v i ≠ C.pointToward v j →
      (of ![C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2 v i,
        C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2 v j]).det ≠
          0 :=
  eventually_all.2 fun _ ↦ eventually_all.2 fun _ ↦ eventually_all.2 fun _ ↦
    eventually_imp_distrib_left.2
      (C.eventually_det_markVector_branchMatrix_moved_ne_zero_of_pointToward_ne y hy hZ)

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

/-- **The cross ratio of the marks on a component seen by three of them.** If the marks of
`q 0`, `q 1`, `q 2` project onto the component `v` at pairwise distinct points, then the cross
ratio `C.branchCrossRatios Z σ τ m q` is `projDiv` of `TreeCurve.crossRatioNum` by
`TreeCurve.crossRatioDen` on `v`, since `v` is then `C.crossRatioComponent q`
(`eq_crossRatioComponent_iff`). -/
theorem branchCrossRatios_eq_projDiv (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ)
    (σ : (serreGraph C.data).E → ℂ) (τ : C.Flag → ℂ) (m : L → Fin 2 → ℂ) {q : Fin 4 ↪ L}
    {v : C.V}
    (hv : C.pointToward v (q 0) ≠ C.pointToward v (q 1) ∧
      C.pointToward v (q 0) ≠ C.pointToward v (q 2) ∧
      C.pointToward v (q 1) ≠ C.pointToward v (q 2)) :
    C.branchCrossRatios Z σ τ m q = projDiv
      (C.crossRatioNum (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) m v q : ℂ)
      (C.crossRatioDen (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) m v q : ℂ) := by
  rw [branchCrossRatios_def]
  beta_reduce
  rw [← C.eq_crossRatioComponent_iff.2 hv]

/-- **Where the cross ratio of the marks is `∞`.** If the marks of `q 0`, `q 1`, `q 2` project
onto the component `v` at pairwise distinct points, then the cross ratio
`C.branchCrossRatios Z σ τ m q` is `∞` exactly when its denominator `TreeCurve.crossRatioDen` on
`v`, for the moved branch matrices, vanishes. -/
theorem branchCrossRatios_eq_infty_iff_of_pairwise_ne
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (m : L → Fin 2 → ℂ) {q : Fin 4 ↪ L} {v : C.V}
    (hv : C.pointToward v (q 0) ≠ C.pointToward v (q 1) ∧
      C.pointToward v (q 0) ≠ C.pointToward v (q 2) ∧
      C.pointToward v (q 1) ≠ C.pointToward v (q 2)) :
    C.branchCrossRatios Z σ τ m q = ∞ ↔
      C.crossRatioDen (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) m v q = 0 := by
  rw [C.branchCrossRatios_eq_projDiv Z σ τ m hv, coe_projDiv_coe_eq_infty_iff]

/-- **The cross ratio of the marks is `∞` when the last two vectors are dependent.** If the marks
of `q 0`, `q 1`, `q 2` project onto the component `v` at pairwise distinct points, and the vectors
of the marks of `q 2` and `q 3` on `v`, for the moved branch matrices, are dependent, then the
cross ratio `C.branchCrossRatios Z σ τ m q` is `∞`: its denominator vanishes. -/
theorem branchCrossRatios_eq_infty_of_det_eq_zero
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (m : L → Fin 2 → ℂ) {q : Fin 4 ↪ L} {v : C.V}
    (hv : C.pointToward v (q 0) ≠ C.pointToward v (q 1) ∧
      C.pointToward v (q 0) ≠ C.pointToward v (q 2) ∧
      C.pointToward v (q 1) ≠ C.pointToward v (q 2))
    (h23 : (of ![C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) m v (q 2),
      C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) m v (q 3)]).det = 0) :
    C.branchCrossRatios Z σ τ m q = ∞ := by
  rw [C.branchCrossRatios_eq_infty_iff_of_pairwise_ne Z σ τ m hv, crossRatioDen_def, h23,
    mul_zero]

/-- **A new mark keeps the cross ratios of the old marks for the moved branch matrices.** In the
tree `C.markAt v z hz` with a new mark, the cross ratio of a quadruple of old marks `some ∘ q`, the
marks having the coordinates `m`, is the cross ratio of `q` in `C`, the mark `l` having the
coordinates `m (some l)`. -/
@[simp]
theorem branchCrossRatios_markAt_some {v : C.V} {z : OnePoint ℂ}
    (hz : z ∉ C.marking.specialPoints v) (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ)
    (σ : (serreGraph C.data).E → ℂ) (τ : C.Flag → ℂ) (m : Option L → Fin 2 → ℂ)
    (q : Fin 4 ↪ L) :
    (C.markAt v z hz).branchCrossRatios Z σ τ m (q.trans Function.Embedding.some) =
      C.branchCrossRatios Z σ τ (fun l ↦ m (.some l)) q := by
  simp only [branchCrossRatios_def, branchMatrix_withMarking, crossRatioComponent_markAt_some,
    crossRatioNum_markAt_some, crossRatioDen_markAt_some]

/-- **A new mark with the coordinates of a mark `l` on its component stands in for `l` in the
cross ratios for the moved branch matrices.** Let the mark `l` of `C` lie on the component `v`
that carries the new mark, and let the coordinates `m` give the new mark those of `some l`. For a
quadruple `q` of marks of `C.markAt v z hz` on which `fun k ↦ (q k).getD l` is injective, that
is, which does not contain both the new mark and `some l`, the cross ratio of `q` is that of the
quadruple `fun k ↦ (q k).getD l` in `C`, the mark `i` having the coordinates `m (some i)`. -/
theorem branchCrossRatios_markAt_eq_getD {v : C.V} {z : OnePoint ℂ}
    (hz : z ∉ C.marking.specialPoints v) {l : L} (hl : (C.marking.point l).1 = v)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) {m : Option L → Fin 2 → ℂ} (hm : m none = m (.some l))
    (q : Fin 4 ↪ Option L) (hq : Function.Injective fun k ↦ (q k).getD l) :
    (C.markAt v z hz).branchCrossRatios Z σ τ m q =
      C.branchCrossRatios Z σ τ (fun i ↦ m (.some i)) ⟨fun k ↦ (q k).getD l, hq⟩ := by
  rw [branchCrossRatios_def, branchCrossRatios_def]
  beta_reduce
  rw [branchMatrix_withMarking, C.crossRatioComponent_markAt_eq_getD v z hz hl q hq,
    C.crossRatioNum_markAt_getD hz _ hl hm _ q hq, C.crossRatioDen_markAt_getD hz _ hl hm _ q hq]

/-- **A finite cross ratio of the marks for the moved branch matrices is smooth in the marks.**
For fixed `Z`, node positions `σ` and gluing parameters `τ`, and homogeneous coordinates `m x` of
the marks that are `C^n` in `x` at every mark, if the cross ratio
`C.branchCrossRatios Z σ τ (m x₁) q` is finite, then its affine reading is `C^n` in `x` at `x₁`:
near `x₁` it is the quotient of the numerator by the denominator of the cross ratio, and the
denominator does not vanish at `x₁`. -/
theorem contDiffAt_affineChart_branchCrossRatios {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {n : WithTop ℕ∞}
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ)
    (σ : (serreGraph C.data).E → ℂ) (τ : C.Flag → ℂ) {m : E → L → Fin 2 → ℂ}
    (hm : ∀ i, ContDiff 𝕜 n fun x ↦ m x i) {x₁ : E} (q : Fin 4 ↪ L)
    (hq : C.branchCrossRatios Z σ τ (m x₁) q ≠ ∞) :
    ContDiffAt 𝕜 n (fun x ↦ affineChart (C.branchCrossRatios Z σ τ (m x) q)) x₁ := by
  simp only [branchCrossRatios_def] at hq ⊢
  set B := C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ
  have hN : ContDiff 𝕜 n fun x ↦ C.crossRatioNum B (m x) (C.crossRatioComponent q) q :=
    C.contDiff_crossRatioNum B hm _ q
  have hD : ContDiff 𝕜 n fun x ↦ C.crossRatioDen B (m x) (C.crossRatioComponent q) q :=
    C.contDiff_crossRatioDen B hm _ q
  refine (hN.contDiffAt.mul (hD.contDiffAt.inv
    (ne_zero_of_coe_projDiv_coe_ne_infty hq))).congr_of_eventuallyEq ?_
  filter_upwards [eventuallyEq_affineChart_coe_projDiv_coe
    (f := fun x ↦ C.crossRatioNum B (m x) (C.crossRatioComponent q) q)
    hD.continuous.continuousAt hq] with x hx
  rw [hx, Pi.div_apply, div_eq_mul_inv, Pi.inv_apply]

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
  C.exists_branchMatrix_mul_branchMatrix_rev_eq_smul hτ fun e ↦
    (Matrix.det_mul_fin_two_of_one_zero_one _ _).trans_ne (hdet e)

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

include hy hZ in
/-- **The cross ratios of a quadruple with the new mark and a mark of its component, where the
two share their coordinates.** Let `y` be homogeneous coordinates of the special points as in
`TreeCurve.eventually_det_markVector_branchMatrix_moved_ne_zero`, let `z` be a point of the
component `v` that is not special, and let `l` be a mark of `v`. Give the new mark of
`C.markAt v z hz` the coordinates `m l` of `l`, and the old marks the coordinates `m`. Then for
all `((σ, τ), m)` near `((0, 0), m₀)`, where `m₀ j = y (.inr j)`, the cross ratio of every
quadruple `q` with the new mark at the position `a` and `l` at the position `b` is
`OnePoint.crossRatioOfPair ℂ a b`: the vectors of the new mark and of `l` are equal on every
component, and those of the two other marks of `q` are independent of them. -/
theorem eventually_branchCrossRatios_markAt_eq_crossRatioOfPair [Finite L] {v : C.V}
    {z : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v) {l : L}
    (hl : (C.marking.point l).1 = v) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr j)),
      ∀ (q : Fin 4 ↪ Option L) (a b : Fin 4), q a = none → q b = Option.some l →
        (C.markAt v z hz).branchCrossRatios Z p.1.1 p.1.2 (fun o ↦ o.elim (p.2 l) p.2) q =
          crossRatioOfPair ℂ a b := by
  filter_upwards [C.eventually_det_markVector_branchMatrix_moved_ne_zero y hy hZ] with p hp
  intro q a b ha hb
  set M := C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2
  set w := (C.markAt v z hz).crossRatioComponent q
  set V : Fin 4 → Fin 2 → ℂ := fun k ↦
    (C.markAt v z hz).markVector M (fun o ↦ o.elim (p.2 l) p.2) w (q k)
  have hab : a ≠ b := fun h ↦ by simp [h, hb] at ha
  -- The new mark and the mark `l` have the same vector.
  have hVab : V a = V b := by
    simp only [V, ha, hb, markVector_markAt_none, markVector_markAt_some]
    rw [markVector_def, hl, Option.elim_none, Option.elim_some]
  -- Every other mark of `q` projects onto `w`, in `C`, to a point other than that of `l`.
  have hpt (c : Fin 4) (hca : c ≠ a) (hcb : c ≠ b) {j : L} (hj : q c = Option.some j) :
      C.pointToward w j ≠ C.pointToward w l := by
    have hjl : j ≠ l := fun h ↦ hcb (q.injective (by rw [hj, hb, h]))
    by_cases hw : w = v
    · rw [hw, ← hl]
      exact (pointToward_fst_ne hjl.symm).symm
    intro h
    -- Off `v`, the new mark and `l` project onto `w` to the flag point toward `v`.
    have hnl : (C.markAt v z hz).pointToward w (q a) =
        (C.markAt v z hz).pointToward w (q b) := by
      rw [ha, hb, pointToward_markAt_none_of_ne C v z hz hw, pointToward_markAt_some,
        pointToward_of_fst_ne (by rwa [hl, ne_comm]), hl]
    have hca' : (C.markAt v z hz).pointToward w (q c) =
        (C.markAt v z hz).pointToward w (q a) := by
      rw [hnl, hj, hb, pointToward_markAt_some, pointToward_markAt_some, h]
    -- But the projections of `q 0`, `q 1`, `q 2` are pairwise distinct, so no three of the four
    -- projections coincide.
    have hinj : Set.InjOn (fun k ↦ (C.markAt v z hz).pointToward w (q k)) {3}ᶜ :=
      Fin.injOn_compl_singleton_three_iff.2
        ((C.markAt v z hz).pairwise_ne_pointToward_crossRatioComponent q)
    exact hinj.noThreeCoincide.apply_ne hab hca.symm hcb.symm hnl (hnl ▸ hca'.symm)
  -- So the vectors of the other marks of `q` are independent of that of `l`.
  have hdet (c : Fin 4) (hca : c ≠ a) (hcb : c ≠ b) : (Matrix.of ![V c, V b]).det ≠ 0 := by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 fun h ↦ hca (q.injective (h.trans ha.symm))
    simp only [V, hj, hb, markVector_markAt_some]
    exact hp w j l (hpt c hca hcb hj)
  obtain ⟨c, hca, hcb⟩ := Fin.exists_ne_and_ne_of_two_lt a b (by decide)
  have hV0 (k : Fin 4) : V k ≠ 0 := by
    by_cases hka : k = a
    · exact hka ▸ hVab ▸ right_ne_zero_of_det_ne_zero (hdet c hca hcb)
    by_cases hkb : k = b
    · exact hkb ▸ right_ne_zero_of_det_ne_zero (hdet c hca hcb)
    exact left_ne_zero_of_det_ne_zero (hdet k hka hkb)
  -- No three of the points of the vectors coincide.
  have h3 : Function.NoThreeCoincide fun k ↦ ofHomogeneous (V k) := by
    have hne (k : Fin 4) (hka : k ≠ a) (hkb : k ≠ b) :
        ofHomogeneous (V k) ≠ ofHomogeneous (V b) :=
      fun h ↦ hdet k hka hkb (det_eq_zero_of_ofHomogeneous_eq h)
    have hab' : ofHomogeneous (V a) = ofHomogeneous (V b) := by rw [hVab]
    refine Function.noThreeCoincide_iff.2 fun i j k hij hik hjk h h' ↦ ?_
    by_cases hi : i = a ∨ i = b <;> by_cases hj : j = a ∨ j = b <;> by_cases hk : k = a ∨ k = b
    all_goals grind
  classical
  simp only [branchCrossRatios_def, crossRatioNum_def, crossRatioDen_def, branchMatrix_withMarking]
  rw [← crossRatioExtend_eq_det (p := fun k ↦ ofHomogeneous (V k)) hV0
      (fun k ↦ equivProjectivization_ofHomogeneous (hV0 k)) h3,
    crossRatioExtend_eq_crossRatioOfPair hab (by simp only [hVab]) h3]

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
  have hA := C.eventually_det_markVector_branchMatrix_moved_ne_zero_of_det_ne_zero Z
    fun k ↦ y (.inr k)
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

end TreeCurve

end SymplecticGeometry.StableCurve

end
