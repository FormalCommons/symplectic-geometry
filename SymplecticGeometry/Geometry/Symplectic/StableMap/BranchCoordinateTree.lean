/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GluingChart
public import SymplecticGeometry.Geometry.Symplectic.StableMap.TreeCurve
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Neck
public import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Centered
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism

/-!
# The curve over a point of a genus-zero chart as a tree of spheres with Möbius coordinates

A chart `c : CurveChart 0 n r` of stable curves of genus `0` has curves `c.fibre b₀` that are
only marked nodal curves, with components that need not be the Riemann sphere. This file reads
the curve over `b₀`, with Möbius coordinates `ζ : c.BranchCoordinates b₀` at the branches of its
nodes, as a stable tree of spheres with a matrix at each branch, the language of
`Smooth/Plumbing/` and `Smooth/Reglue/` (`TreeCurve.smoothing`, `TreeCurve.NeckDiscs`,
`TreeCurve.RadiusTwoDiscs`):

* the curve over `b₀` is a stable curve of genus `0`, so it is isomorphic, fixing every mark, to
  the curve of a stable tree of spheres `c.fibreTree b₀`
  (`StableCurve.TreeCurve.exists_treeCurve_iso_of_isStableDomainCurve`); the arrow
  `c.fibreTreeIso b₀` is one such isomorphism;
* through an arrow `φ` from the curve over `b₀` to the curve of a tree of spheres `T`, such
  as `c.fibreTreeIso b₀`, the coordinate of `ζ` at a branch is a biholomorphism of the Riemann
  sphere, hence the action of an invertible matrix (Tau Ceti's `Diffeomorph.exists_coe_eq_smul`),
  `ζ.mobiusMatrix φ e` at the branch `e` of `T`;
* the point with coordinate `u` at the branch `e` is carried to `ofHomogeneous (Z e *ᵥ ![u, 1])`
  on the component of `e` (`CurveChart.BranchCoordinates.apply_pt`), the vectors
  `ζ.specialVector φ`, with `Z e *ᵥ ![0, 1]` at the flag points, are homogeneous coordinates of
  the special points of the tree, so two special points of one component with dependent vectors
  are equal (`CurveChart.BranchCoordinates.eq_of_det_specialVector_eq_zero`), and the discs of
  radius `2` of `ζ` satisfy `TreeCurve.RadiusTwoDiscs`
  (`CurveChart.BranchCoordinates.radiusTwoDiscs_mobiusMatrix`).

These definitions and results take the tree `T` and the arrow `φ` as parameters, and hold for a
chart of any genus; nothing in them depends on how `c.fibreTree b₀` was chosen.

For the genus-zero chart `genusZeroChart r`, whose curve over `b₀` is the curve of the tree
`genusZeroTree b₀` by construction, the arrow is the identity `𝟙 _`
(`StableCurve.genusZeroChart_pt_eq` in `GenusZeroChart/MobiusMatrix.lean`).

## Main definitions

* `SymplecticGeometry.CurveChart.fibreTree`: a stable tree of spheres isomorphic to the curve
  over `b₀`, and `SymplecticGeometry.CurveChart.fibreTreeIso`, an arrow from that curve to it
  that fixes every mark.
* `SymplecticGeometry.CurveChart.BranchCoordinates.mobiusMatrix`: the Möbius matrix of the
  coordinate of `ζ` at a branch of the tree, read through an arrow `φ`.
* `SymplecticGeometry.CurveChart.BranchCoordinates.specialVector`: homogeneous coordinates of the
  special points of the tree.

## Main results

* `SymplecticGeometry.CurveChart.BranchCoordinates.apply_pt`: the point dictionary.
* `SymplecticGeometry.CurveChart.BranchCoordinates.eq_of_det_specialVector_eq_zero`: special
  points of one component with dependent vectors are equal.
* `SymplecticGeometry.CurveChart.BranchCoordinates.radiusTwoDiscs_mobiusMatrix`: the discs of
  radius `2` of `ζ` satisfy `TreeCurve.RadiusTwoDiscs`.

## References

* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  AMS (2012)][McDuffSalamon2012], Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.NodalGluing Matrix
open OnePoint (ofHomogeneous toHomogeneous toHomogeneous_coe ofHomogeneous_mulVec_toHomogeneous
  toHomogeneous_ne_zero ofHomogeneous_toHomogeneous ofHomogeneous_eq_ofHomogeneous_iff)
open scoped Manifold ContDiff

namespace SymplecticGeometry

/-- **Points with dependent images under an arrow to a tree are equal.** If an arrow `φ` from a
marked nodal curve to the curve of a tree of spheres `T` carries `P` and `Q` to points of one
component `a` of `T` with nonzero homogeneous coordinates `v` and `w`, and `v` and `w` are
dependent, then `P = Q`. -/
theorem StableCurve.TreeCurve.eq_of_apply_eq_of_det_eq_zero {N R : Type}
    {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ N R} {T : StableCurve.TreeCurve (N ⊕ R)}
    (φ : C ⟶ T.toAuxiliaryMarkedCurve) {P Q : Σ i, C.X i} {a : T.V} {v w : Fin 2 → ℂ}
    (hv : v ≠ 0) (hw : w ≠ 0) (hP : φ.toIso P = ⟨a, ofHomogeneous v⟩)
    (hQ : φ.toIso Q = ⟨a, ofHomogeneous w⟩) (h : (of ![v, w]).det = 0) : P = Q :=
  EquivLike.injective φ.toIso <| by
    rw [hP, hQ, (ofHomogeneous_eq_ofHomogeneous_iff hv hw).2 h]

namespace CurveChart

variable {g n r : ℕ}

variable (c : CurveChart 0 n r) (b₀ : c.B)

/-- **The curve over `b₀` as a tree of spheres.** A stable tree of spheres whose curve is
isomorphic to the curve over `b₀`, by an arrow that fixes every mark (`CurveChart.fibreTreeIso`).
It exists since the curve over `b₀` is a stable curve of genus `0`
(`StableCurve.TreeCurve.exists_treeCurve_iso_of_isStableDomainCurve`). -/
def fibreTree : StableCurve.TreeCurve (Fin n ⊕ Fin r) :=
  (StableCurve.TreeCurve.exists_treeCurve_iso_of_isStableDomainCurve
    (c.isStableDomainCurve_fibre b₀)).choose

/-- The tree `c.fibreTree b₀` is stable. -/
theorem isStable_fibreTree : (c.fibreTree b₀).IsStable :=
  (StableCurve.TreeCurve.exists_treeCurve_iso_of_isStableDomainCurve
    (c.isStableDomainCurve_fibre b₀)).choose_spec.1

/-- **The arrow from the curve over `b₀` to its tree of spheres** `c.fibreTree b₀`; it fixes
every mark (`CurveChart.perm_fibreTreeIso`, `CurveChart.fibreTreeIso_point`). -/
def fibreTreeIso : c.fibre b₀ ⟶ (c.fibreTree b₀).toAuxiliaryMarkedCurve :=
  (StableCurve.TreeCurve.exists_treeCurve_iso_of_isStableDomainCurve
    (c.isStableDomainCurve_fibre b₀)).choose_spec.2.choose

/-- The arrow `c.fibreTreeIso b₀` permutes no auxiliary mark. -/
@[simp]
theorem perm_fibreTreeIso : (c.fibreTreeIso b₀).perm = 1 :=
  (StableCurve.TreeCurve.exists_treeCurve_iso_of_isStableDomainCurve
    (c.isStableDomainCurve_fibre b₀)).choose_spec.2.choose_spec

-- The arrows `C ⟶ C'` have no coercion to functions of their own, so the statement names the type
-- `AuxiliaryIso` of the coercion, which is the normal form of `simp` (`AuxiliaryIso.coe_toIso`).
/-- The arrow `c.fibreTreeIso b₀` carries the mark of each label to the mark of that label. -/
@[simp]
theorem fibreTreeIso_point (k : Fin n ⊕ Fin r) :
    DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ (c.fibre b₀).marking (c.fibreTree b₀).marking)
      (c.fibreTreeIso b₀) ((c.fibre b₀).marking.point k) =
      (c.fibreTree b₀).marking.point k := by
  simpa using AuxiliaryIso.apply_point (c.fibreTreeIso b₀) k

-- The arrows `C ⟶ C'` have no coercion to functions of their own; the statement uses that of
-- the underlying isomorphism `toIso`, as `BranchCoordinates.apply_pt` does.
/-- The arrow `c.fibreTreeIso b₀` carries a point of the component of the mark `k` of the curve
over `b₀` to the component of the mark `k` of the tree `c.fibreTree b₀`. -/
theorem fst_fibreTreeIso_apply {z : Σ i, (c.fibre b₀).X i}
    {k : Fin n ⊕ Fin r} (h : z.1 = ((c.fibre b₀).marking.point k).1) :
    ((c.fibreTreeIso b₀).toIso z).1 = ((c.fibreTree b₀).marking.point k).1 := by
  rw [Iso.fst_apply, h, ← Iso.fst_apply, AuxiliaryIso.coe_toIso, fibreTreeIso_point]

namespace BranchCoordinates

/-! ### Matrices of branch coordinates through an arrow to a tree of spheres

Everything below holds for any arrow `φ` from the curve over `b₀` to the curve of a tree of
spheres `T`, for a chart of any genus; the case of `fibreTree` is `φ := c.fibreTreeIso b₀`. -/

variable {c : CurveChart g n r} {b₀ : c.B} (ζ : c.BranchCoordinates b₀)
  {T : StableCurve.TreeCurve (Fin n ⊕ Fin r)} (φ : c.fibre b₀ ⟶ T.toAuxiliaryMarkedCurve)

/-- The coordinate of `ζ` at the branch `e` of the curve over `b₀`, followed by the arrow
`φ` on the component of `e`: a biholomorphism of the Riemann sphere. -/
def treeCoord (e : (c.fibre b₀).Flag × Bool) :
    OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
  (ζ.coord e).trans (φ.toIso.componentDiffeomorph _)

theorem treeCoord_def (e : (c.fibre b₀).Flag × Bool) :
    ζ.treeCoord φ e = (ζ.coord e).trans (φ.toIso.componentDiffeomorph _) :=
  (rfl)

/-- The point `ζ.treeCoord φ e x` is the image under `φ` of the point with
coordinate `x` at the branch `e`. -/
theorem mk_treeCoord (e : (c.fibre b₀).Flag × Bool) (x : OnePoint ℂ) :
    (⟨(flagPoint T.data (φ.toIso.branchEquiv e)).1,
      ζ.treeCoord φ e x⟩ : Σ _ : T.V, OnePoint ℂ) =
      φ.toIso ⟨_, ζ.coord e x⟩ := by
  rw [← Iso.mk_componentDiffeomorph_apply, treeCoord_def, Diffeomorph.coe_trans,
    Function.comp_apply]
  exact Sigma.ext (Iso.fst_flagPoint_branchEquiv _ e) HEq.rfl

/-- **The Möbius matrix of a branch coordinate.** At the branch `e` of the tree
`T`, the coordinate of `ζ` at the corresponding branch of the curve over `b₀`,
read through the arrow `φ`, is a biholomorphism of the Riemann sphere, hence the
action of an element of `GL (Fin 2) ℂ` (`Diffeomorph.exists_coe_eq_smul`); this is one such
element. It is determined up to a nonzero scalar. -/
def mobiusMatrix (e : T.Flag × Bool) : GL (Fin 2) ℂ :=
  (Diffeomorph.exists_coe_eq_smul
    (ζ.treeCoord φ (φ.toIso.branchEquiv.symm e)) (by simp)).choose

/-- The coordinate at the branch `e`, read through `φ`, is the action of the
matrix `ζ.mobiusMatrix φ` at the corresponding branch of the tree. -/
@[simp]
theorem treeCoord_apply (e : (c.fibre b₀).Flag × Bool) (x : OnePoint ℂ) :
    ζ.treeCoord φ e x = ζ.mobiusMatrix φ (φ.toIso.branchEquiv e) • x := by
  have h : ζ.treeCoord φ
      (φ.toIso.branchEquiv.symm (φ.toIso.branchEquiv e)) x =
        ζ.mobiusMatrix φ (φ.toIso.branchEquiv e) • x :=
    congrFun (Diffeomorph.exists_coe_eq_smul _ (by simp)).choose_spec x
  rwa [Equiv.symm_apply_apply] at h

/-- **The point dictionary.** The arrow `φ` carries the point with coordinate `u`
at the branch `e` of the curve over `b₀` to the point `ofHomogeneous (Z e' *ᵥ ![u, 1])` of the
component of the corresponding branch `e'` of the tree, where `Z = ζ.mobiusMatrix φ`. -/
theorem apply_pt (e : (c.fibre b₀).Flag × Bool) (u : ℂ) :
    φ.toIso (ζ.pt e u) =
      ⟨(flagPoint T.data (φ.toIso.branchEquiv e)).1,
        ofHomogeneous ((ζ.mobiusMatrix φ (φ.toIso.branchEquiv e) :
          Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![u, 1])⟩ := by
  rw [← toHomogeneous_coe, ofHomogeneous_mulVec_toHomogeneous, ← treeCoord_apply,
    mk_treeCoord, pt_def]

/-- The vector `Z e *ᵥ ![u, 1]` of a point with coordinate `u` at a branch is nonzero. -/
theorem mobiusMatrix_mulVec_ne_zero (e : T.Flag × Bool) (u : ℂ) :
    (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![u, 1] ≠ 0 :=
  Matrix.mulVec_vecCons_one_ne_zero (ζ.mobiusMatrix φ e).det_ne_zero u

/-- **Homogeneous coordinates of the special points** of the tree `T`: at the flag
point of a branch `e`, the vector `Z e *ᵥ ![0, 1]` of the point with coordinate `0`, where
`Z = ζ.mobiusMatrix φ`; at a mark, its standard homogeneous coordinates. -/
def specialVector : T.Flag × Bool ⊕ (Fin n ⊕ Fin r) → Fin 2 → ℂ :=
  Sum.elim (fun e ↦ (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![0, 1])
    fun k ↦ toHomogeneous (T.marking.point k).2

theorem specialVector_def :
    ζ.specialVector φ =
      Sum.elim (fun e ↦ (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![0, 1])
        fun k ↦ toHomogeneous (T.marking.point k).2 :=
  (rfl)

@[simp]
theorem specialVector_inl (e : T.Flag × Bool) :
    ζ.specialVector φ (.inl e) = (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![0, 1] :=
  (rfl)

@[simp]
theorem specialVector_inr (k : Fin n ⊕ Fin r) :
    ζ.specialVector φ (.inr k) = toHomogeneous (T.marking.point k).2 :=
  (rfl)

/-- The homogeneous coordinates of a special point are nonzero. -/
theorem specialVector_ne_zero (p : T.Flag × Bool ⊕ (Fin n ⊕ Fin r)) :
    ζ.specialVector φ p ≠ 0 := by
  rcases p with e | k
  · exact ζ.mobiusMatrix_mulVec_ne_zero φ e 0
  · exact toHomogeneous_ne_zero _

/-- The vector `ζ.specialVector φ p` gives the special point `p` on its component. -/
theorem mk_ofHomogeneous_specialVector (p : T.Flag × Bool ⊕ (Fin n ⊕ Fin r)) :
    (⟨(T.marking.specialPoint p).1, ofHomogeneous (ζ.specialVector φ p)⟩ :
      Σ _ : T.V, OnePoint ℂ) = T.marking.specialPoint p := by
  rcases p with e | k
  · obtain ⟨e, rfl⟩ := φ.toIso.branchEquiv.surjective e
    rw [specialVector_inl, Marking.specialPoint_inl, ← apply_pt, pt_zero,
      Iso.flagPoint_branchEquiv]
  · rw [specialVector_inr, ofHomogeneous_toHomogeneous, Marking.specialPoint_inr]

/-- The position of a special point is given by its vector `ζ.specialVector φ p`. -/
@[simp]
theorem ofHomogeneous_specialVector (p : T.Flag × Bool ⊕ (Fin n ⊕ Fin r)) :
    ofHomogeneous (ζ.specialVector φ p) = (T.marking.specialPoint p).2 :=
  congrArg Sigma.snd (ζ.mk_ofHomogeneous_specialVector φ p)

/-- **The vectors `ζ.specialVector φ` are coordinates of the special points**: two special points
of one component of the tree with dependent vectors are equal. This is the hypothesis `hy` of
`TreeCurve.smoothing`. -/
theorem eq_of_det_specialVector_eq_zero (p q : T.Flag × Bool ⊕ (Fin n ⊕ Fin r))
    (hpq : (T.marking.specialPoint p).1 =
      (T.marking.specialPoint q).1)
    (h : (Matrix.of ![ζ.specialVector φ p, ζ.specialVector φ q]).det = 0) :
    p = q :=
  T.eq_of_det_eq_zero_of_ofHomogeneous_eq (ζ.specialVector_ne_zero φ)
    (ζ.ofHomogeneous_specialVector φ) p q hpq h

/-- **The discs of radius `2` of the branch coordinates, in matrices.** In the Möbius matrices
`ζ.mobiusMatrix φ` and the homogeneous coordinates `ζ.specialVector φ`, the closed discs of
radius `2` of `ζ` at different branches of one component of the tree are disjoint and miss the
marks of their component (`TreeCurve.RadiusTwoDiscs`). This is the reading of the fields
`pairwise_disjoint` and `point_notMem` of `ζ` through `apply_pt`; it holds for every arrow `φ`,
since an arrow carries marks exactly to marks, whatever its permutation of the auxiliary marks. -/
theorem radiusTwoDiscs_mobiusMatrix :
    T.RadiusTwoDiscs (fun e ↦ (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ))
      (ζ.specialVector φ) where
  pairwise_disjoint e e' hee' hc u u' hu hu' h := by
    obtain ⟨e, rfl⟩ := φ.toIso.branchEquiv.surjective e
    obtain ⟨e', rfl⟩ := φ.toIso.branchEquiv.surjective e'
    rw [Marking.specialPoint_inl, Marking.specialPoint_inl] at hc
    have heq : ζ.pt e u = ζ.pt e' u' :=
      StableCurve.TreeCurve.eq_of_apply_eq_of_det_eq_zero φ (ζ.mobiusMatrix_mulVec_ne_zero φ _ u)
        (ζ.mobiusMatrix_mulVec_ne_zero φ _ u') (ζ.apply_pt φ e u) (by rw [apply_pt, ← hc]) h
    exact Set.disjoint_left.1 (ζ.disjoint_disc (ne_of_apply_ne _ hee')) (ζ.pt_mem_disc hu)
      (heq ▸ ζ.pt_mem_disc hu')
  mark_notMem e k hc u hu h := by
    obtain ⟨e, rfl⟩ := φ.toIso.branchEquiv.surjective e
    rw [Marking.specialPoint_inl] at hc
    have heq : φ.toIso (ζ.pt e u) = T.marking.point k := by
      rw [StableCurve.TreeCurve.eq_of_apply_eq_of_det_eq_zero φ
        (ζ.mobiusMatrix_mulVec_ne_zero φ _ u) (ζ.specialVector_ne_zero φ (.inr k))
        (ζ.apply_pt φ e u) (Q := φ.toIso.symm (T.marking.point k)) (by
          rw [Iso.apply_symm_apply, ← Marking.specialPoint_inr,
            ← ζ.mk_ofHomogeneous_specialVector φ (.inr k), hc]) h, Iso.apply_symm_apply]
    obtain ⟨k', hk'⟩ := (AuxiliaryIso.apply_mem_range_point_iff φ (ζ.pt e u)).1 <| by
      rw [← AuxiliaryIso.coe_toIso, heq]
      exact Set.mem_range_self k
    exact ζ.point_notMem_disc k' e (hk' ▸ ζ.pt_mem_disc hu)

-- The vectors `ζ.specialVector φ` and the matrices `ζ.mobiusMatrix φ` meet the hypotheses of
-- `TreeCurve.markVector_branchMatrix_zero_ne_zero`.
example {v : T.V} {i j : Fin n ⊕ Fin r}
    (h : T.pointToward v i ≠ T.pointToward v j) :
    T.markVector
      (T.branchMatrix
        (fun e ↦ (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ)) 0)
      (fun k ↦ ζ.specialVector φ (.inr k)) v i ≠ 0 :=
  T.markVector_branchMatrix_zero_ne_zero _
    (ζ.eq_of_det_specialVector_eq_zero φ) (ζ.specialVector_inl φ) h

-- The case of the tree `c.fibreTree b₀` of a chart of genus `0`.
example {c : CurveChart 0 n r} {b₀ : c.B} (ζ : c.BranchCoordinates b₀) :
    (c.fibreTree b₀).RadiusTwoDiscs
      (fun e ↦ (ζ.mobiusMatrix (c.fibreTreeIso b₀) e : Matrix (Fin 2) (Fin 2) ℂ))
      (ζ.specialVector (c.fibreTreeIso b₀)) :=
  ζ.radiusTwoDiscs_mobiusMatrix _

end BranchCoordinates

end CurveChart

end SymplecticGeometry

end
