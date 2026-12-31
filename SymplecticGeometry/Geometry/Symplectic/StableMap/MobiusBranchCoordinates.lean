/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GluingChart
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Neck
public import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Centered
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
public import SymplecticGeometry.Geometry.Symplectic.StableMap.BranchCoordinateTree
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.ComponentMatrix

/-!
# Branch coordinates of a curve of a chart from Möbius matrices on a tree of spheres

Let `c` be a chart of stable curves, `b₀` a point of its base, and `C` a tree of spheres whose
marks have the labels of the marks of the curve over `b₀`, with an isomorphism of marked curves
`φ` from `C` onto the curve over `b₀` (an `AuxiliaryIso`, which may permute the auxiliary marks).
In the language of `Smooth/Plumbing/` and `Smooth/Reglue/`, coordinates at the branches of the
nodes of `C` are invertible matrices `Z e`, acting on the Riemann sphere by Möbius
transformations. This file carries such matrices to Möbius coordinates at the branches of the
nodes of the curve over `b₀` (`CurveChart.BranchCoordinates`):

* the coordinate at a branch `e` of the curve over `b₀` is the Möbius transformation
  `w ↦ Z e' • w` followed by `φ` on the component of `e'`, where `e'` is the branch of `C` that
  the branch map `φ.toIso.branchEquiv` sends to `e` (`CurveChart.mobiusCoord`);
* if `Z e *ᵥ ![0, 1]` is the flag point of each branch `e` of `C`, and the matrices have disjoint
  discs of radius `2` free of marks in the sense of `TreeCurve.RadiusTwoDiscs` (with the special
  points at `TreeCurve.specialVector C`), these coordinates are branch coordinates
  (`CurveChart.BranchCoordinates.ofMobiusMatrix`): a disc of `C` stays on its component, so it
  meets no mark and no flag point of another component, and on its own component the conditions
  are those of `TreeCurve.RadiusTwoDiscs`.

The point with coordinate `w` at the image of a branch `e` of `C` is then the image under `φ` of
the point `ofHomogeneous (Z e *ᵥ ![w, 1])` of the component of `e`
(`CurveChart.BranchCoordinates.pt_ofMobiusMatrix_branchEquiv`). Read back through an arrow `ψ`
from the curve over `b₀` to a tree of spheres, the Möbius matrix of these coordinates at the image
of `e` is a nonzero multiple of the matrix of `φ` followed by `ψ` on the component of `e`, times
`Z e` (`CurveChart.BranchCoordinates.exists_mobiusMatrix_ofMobiusMatrix_eq_smul`).

This is the converse of `CurveChart.BranchCoordinates.mobiusMatrix` (`BranchCoordinateTree.lean`),
which reads branch coordinates as matrices through an arrow to a tree of spheres; the proofs of
the fields of the branch coordinates follow
`CurveChart.BranchCoordinates.radiusTwoDiscs_mobiusMatrix` read backwards.
The rescaled centred coordinates of a tree of spheres are such matrices
(`TreeCurve.eventually_radiusTwoDiscs_centeredCoord_mul_dilation`).

## Main definitions

* `SymplecticGeometry.CurveChart.mobiusCoord`: the coordinate at a branch of the curve over `b₀`
  given by a matrix at the corresponding branch of `C`.
* `SymplecticGeometry.CurveChart.BranchCoordinates.ofMobiusMatrix`: these coordinates, as branch
  coordinates, when the matrices have disjoint discs of radius `2` free of marks.

## Main results

* `SymplecticGeometry.CurveChart.BranchCoordinates.pt_ofMobiusMatrix_branchEquiv`: the point with
  coordinate `w` at a branch.
* `SymplecticGeometry.CurveChart.BranchCoordinates.exists_mobiusMatrix_ofMobiusMatrix_eq_smul`:
  the Möbius matrices of these coordinates through an arrow to a tree of spheres, up to nonzero
  scalars.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
-/

public section

noncomputable section

open TauCeti TauCeti.NodalGluing Matrix
open OnePoint (ofHomogeneous toHomogeneous_coe ofHomogeneous_mulVec_toHomogeneous)
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace CurveChart

variable {g n r : ℕ} {c : CurveChart g n r} {b₀ : c.B}
  {C : StableCurve.TreeCurve (Fin n ⊕ Fin r)}

/-- **The coordinate at a branch given by a Möbius matrix on a tree of spheres.** For an
isomorphism `φ` from the tree of spheres `C` onto the curve over `b₀` and a matrix `Z e'` at each
branch `e'` of `C`, the coordinate at the branch `e` of the curve over `b₀` is the Möbius
transformation `w ↦ Z e' • w`, followed by `φ` on the component of `e'`, where `e'` is the branch
of `C` that `φ` sends to `e`. -/
def mobiusCoord (φ : AuxiliaryIso 𝓘(ℂ) ∞ C.marking (c.fibre b₀).marking)
    (Z : C.Flag × Bool → GL (Fin 2) ℂ) (e : (c.fibre b₀).Flag × Bool) :
    OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ (c.fibre b₀).X (flagPoint (c.fibre b₀).data e).1 :=
  (Diffeomorph.constSmul 𝓘(ℂ) ∞ (Z (φ.toIso.branchEquiv.symm e))).trans
    (φ.toIso.symm.componentDiffeomorph _).symm

variable (φ : AuxiliaryIso 𝓘(ℂ) ∞ C.marking (c.fibre b₀).marking)
  (Z : C.Flag × Bool → GL (Fin 2) ℂ)

theorem mobiusCoord_def (e : (c.fibre b₀).Flag × Bool) :
    mobiusCoord φ Z e =
      (Diffeomorph.constSmul 𝓘(ℂ) ∞ (Z (φ.toIso.branchEquiv.symm e))).trans
      (φ.toIso.symm.componentDiffeomorph _).symm :=
  (rfl)

/-- The point with coordinate `w` at the branch `e` of the curve over `b₀` is the image under `φ`
of the point `Z e' • w` of the component of `e'`, the branch of `C` that `φ` sends to `e`. -/
theorem mk_mobiusCoord (e : (c.fibre b₀).Flag × Bool) (w : OnePoint ℂ) :
    (⟨_, mobiusCoord φ Z e w⟩ : Σ i, (c.fibre b₀).X i) =
      φ ⟨(flagPoint C.data (φ.toIso.branchEquiv.symm e)).1,
        Z (φ.toIso.branchEquiv.symm e) • w⟩ := by
  rw [mobiusCoord_def, Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.constSmul_apply, Iso.mk_componentDiffeomorph_symm_apply, Iso.symm_symm,
    AuxiliaryIso.coe_toIso, ← Iso.branchEquiv_symm, Iso.fst_flagPoint_branchEquiv]

/-- The point with coordinate `w` at the image of the branch `e` of `C` is the image under `φ` of
the point `Z e • w` of the component of `e`. -/
theorem mk_mobiusCoord_branchEquiv (e : C.Flag × Bool) (w : OnePoint ℂ) :
    (⟨_, mobiusCoord φ Z (φ.toIso.branchEquiv e) w⟩ : Σ i, (c.fibre b₀).X i) =
      φ ⟨(flagPoint C.data e).1, Z e • w⟩ := by
  rw [mk_mobiusCoord, Equiv.symm_apply_apply]

/-- The point with coordinate `w ∈ ℂ` at the image of the branch `e` of `C` is the image under
`φ` of the point `ofHomogeneous (Z e *ᵥ ![w, 1])` of the component of `e`. -/
theorem mk_mobiusCoord_branchEquiv_coe (e : C.Flag × Bool) (w : ℂ) :
    (⟨_, mobiusCoord φ Z (φ.toIso.branchEquiv e) w⟩ : Σ i, (c.fibre b₀).X i) =
      φ ⟨(flagPoint C.data e).1, ofHomogeneous ((Z e : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![w, 1])⟩ := by
  rw [mk_mobiusCoord_branchEquiv, ← toHomogeneous_coe, ofHomogeneous_mulVec_toHomogeneous]

namespace BranchCoordinates

variable {Z} (hZ₀ : ∀ e, ofHomogeneous ((Z e : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![0, 1]) =
    (flagPoint C.data e).2)
  (hZ : C.RadiusTwoDiscs (fun e ↦ (Z e : Matrix (Fin 2) (Fin 2) ℂ)) C.specialVector)

include hZ in
/-- The closed discs of radius `2` of the coordinates `mobiusCoord φ Z` at different branches are
disjoint. -/
private theorem pairwise_disjoint_mobiusCoord : Pairwise fun e e' ↦
    Disjoint ((fun w : ℂ ↦ (⟨_, mobiusCoord φ Z e w⟩ : Σ i, (c.fibre b₀).X i)) ''
        Metric.closedBall 0 2)
      ((fun w : ℂ ↦ (⟨_, mobiusCoord φ Z e' w⟩ : Σ i, (c.fibre b₀).X i)) ''
        Metric.closedBall 0 2) := by
  intro e₁ e₂ h
  obtain ⟨e₁, rfl⟩ := φ.toIso.branchEquiv.surjective e₁
  obtain ⟨e₂, rfl⟩ := φ.toIso.branchEquiv.surjective e₂
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', hx⟩
  dsimp only at hx
  rw [mk_mobiusCoord_branchEquiv_coe, mk_mobiusCoord_branchEquiv_coe] at hx
  obtain ⟨hc, hx⟩ := Sigma.mk.inj_iff.1 (EquivLike.injective φ hx)
  exact hZ.pairwise_disjoint e₂ e₁ (fun h' ↦ h (by rw [h']))
    (by rw [Marking.specialPoint_inl, Marking.specialPoint_inl]; exact hc) u' u
    (mem_closedBall_zero_iff.1 hu') (mem_closedBall_zero_iff.1 hu)
    (OnePoint.det_eq_zero_of_ofHomogeneous_eq (eq_of_heq hx))

include hZ₀ in
/-- The coordinate `mobiusCoord φ Z` at a branch sends `0` to its flag point. -/
private theorem mk_mobiusCoord_zero (e : (c.fibre b₀).Flag × Bool) :
    (⟨_, mobiusCoord φ Z e ((0 : ℂ) : OnePoint ℂ)⟩ : Σ i, (c.fibre b₀).X i) =
      flagPoint (c.fibre b₀).data e := by
  obtain ⟨e, rfl⟩ := φ.toIso.branchEquiv.surjective e
  rw [mk_mobiusCoord_branchEquiv_coe, hZ₀, Iso.flagPoint_branchEquiv, AuxiliaryIso.coe_toIso]

/-- **Branch coordinates from Möbius matrices on a tree of spheres.** Let `φ` be an isomorphism
of marked curves from the tree of spheres `C` onto the curve over `b₀`, and `Z e` an invertible
matrix at each branch `e` of `C`, such that `Z e *ᵥ ![0, 1]` gives the flag point of `e` and the
closed discs `{Z e *ᵥ ![u, 1] | ‖u‖ ≤ 2}` at different branches of one component are disjoint and
miss the marks of their component (`TreeCurve.RadiusTwoDiscs`). Then the coordinates
`mobiusCoord φ Z`, the Möbius transformations `w ↦ Z e • w` carried to the curve over `b₀` by
`φ`, are branch coordinates at `b₀`. -/
def ofMobiusMatrix : c.BranchCoordinates b₀ where
  coord := mobiusCoord φ Z
  mk_coord_zero := mk_mobiusCoord_zero φ hZ₀
  pairwise_disjoint := pairwise_disjoint_mobiusCoord φ hZ
  point_notMem k e := by
    obtain ⟨e, rfl⟩ := φ.toIso.branchEquiv.surjective e
    obtain ⟨l, rfl⟩ : ∃ l, Sum.map id φ.perm l = k :=
      ⟨Sum.map id φ.perm.symm k, by cases k <;> simp⟩
    rintro ⟨u, hu, hx⟩
    dsimp only at hx
    rw [mk_mobiusCoord_branchEquiv_coe, ← AuxiliaryIso.apply_point, ← Marking.specialPoint_inr,
      ← Sigma.eta (C.marking.specialPoint (.inr l)), ← C.ofHomogeneous_specialVector (.inr l)]
      at hx
    obtain ⟨hc, hx⟩ := Sigma.mk.inj_iff.1 (EquivLike.injective φ hx)
    exact hZ.mark_notMem e l (by rw [Marking.specialPoint_inl]; exact hc.symm) u
      (mem_closedBall_zero_iff.1 hu) (OnePoint.det_eq_zero_of_ofHomogeneous_eq (eq_of_heq hx))
  flagPoint_notMem e e' h hx := by
    rw [← mk_mobiusCoord_zero φ hZ₀ e'] at hx
    exact Set.disjoint_left.1 (pairwise_disjoint_mobiusCoord φ hZ h.symm) hx
      ⟨0, Metric.mem_closedBall_self zero_le_two, rfl⟩

/-- The coordinates of `ofMobiusMatrix φ hZ₀ hZ` are `mobiusCoord φ Z`. -/
@[simp]
theorem coord_ofMobiusMatrix : (ofMobiusMatrix φ hZ₀ hZ).coord = mobiusCoord φ Z :=
  (rfl)

/-- **The point with coordinate `w` at a branch.** The point with coordinate `w` at the image
under `φ` of the branch `e` of `C` is the image under `φ` of the point
`ofHomogeneous (Z e *ᵥ ![w, 1])` of the component of `e`. -/
theorem pt_ofMobiusMatrix_branchEquiv (e : C.Flag × Bool) (w : ℂ) :
    (ofMobiusMatrix φ hZ₀ hZ).pt (φ.toIso.branchEquiv e) w =
      φ ⟨(flagPoint C.data e).1, ofHomogeneous ((Z e : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![w, 1])⟩ := by
  rw [pt_def, coord_ofMobiusMatrix, mk_mobiusCoord_branchEquiv_coe]

/-- **The point with coordinate `w` at a branch**, at any branch `e` of the curve over `b₀`: it
is the image under `φ` of the point `ofHomogeneous (Z e' *ᵥ ![w, 1])` of the component of `e'`,
the branch of `C` that `φ` sends to `e`. -/
theorem pt_ofMobiusMatrix (e : (c.fibre b₀).Flag × Bool) (w : ℂ) :
    (ofMobiusMatrix φ hZ₀ hZ).pt e w =
      φ ⟨(flagPoint C.data (φ.toIso.branchEquiv.symm e)).1,
        ofHomogeneous ((Z (φ.toIso.branchEquiv.symm e) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          ![w, 1])⟩ := by
  rw [← pt_ofMobiusMatrix_branchEquiv, Equiv.apply_symm_apply]

/-- **The Möbius matrices of `ofMobiusMatrix φ hZ₀ hZ` through an arrow to a tree of spheres.**
For an arrow `ψ` from the curve over `b₀` to the curve of a tree of spheres `T` and a branch `e`
of `C`, the Möbius matrix of `ofMobiusMatrix φ hZ₀ hZ` read through `ψ` at the image of `e` is a
nonzero multiple of `TreeCurve.componentMatrix (φ.trans ψ).toIso v * Z e`, for `v` the component
of `e`: both matrices give the same Möbius transformation
(`Matrix.GeneralLinearGroup.forall_smul_onePoint_eq_iff`). -/
theorem exists_mobiusMatrix_ofMobiusMatrix_eq_smul {T : StableCurve.TreeCurve (Fin n ⊕ Fin r)}
    (ψ : c.fibre b₀ ⟶ T.toAuxiliaryMarkedCurve) (e : C.Flag × Bool) :
    ∃ k : ℂ, k ≠ 0 ∧
      ((ofMobiusMatrix φ hZ₀ hZ).mobiusMatrix ψ ((φ.trans ψ).toIso.branchEquiv e) :
          Matrix (Fin 2) (Fin 2) ℂ) =
        k • ((StableCurve.TreeCurve.componentMatrix (φ.trans ψ).toIso
            (flagPoint C.data e).1 : Matrix (Fin 2) (Fin 2) ℂ) *
          (Z e : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hact (w : OnePoint ℂ) :
      (StableCurve.TreeCurve.componentMatrix (φ.trans ψ).toIso (flagPoint C.data e).1 * Z e) •
          w =
        (ofMobiusMatrix φ hZ₀ hZ).mobiusMatrix ψ ((φ.trans ψ).toIso.branchEquiv e) • w := by
    -- Both sides are the coordinate at the image of `e`, read through `ψ`.
    have h1 := (ofMobiusMatrix φ hZ₀ hZ).mk_treeCoord ψ (φ.toIso.branchEquiv e) w
    rw [coord_ofMobiusMatrix] at h1
    have h3 := mk_mobiusCoord_branchEquiv φ Z e w
    have h5 := StableCurve.TreeCurve.apply_mk_eq_componentMatrix_smul (φ.trans ψ).toIso
      (flagPoint C.data e).1 (Z e • w)
    rw [AuxiliaryIso.toIso_trans, Iso.trans_apply, AuxiliaryIso.coe_toIso] at h5
    have h4 := congrArg Sigma.snd (h1.trans ((congrArg ψ.toIso h3).trans h5))
    rw [mul_smul, AuxiliaryIso.toIso_trans, Iso.branchEquiv_trans, Equiv.trans_apply,
      ← treeCoord_apply]
    exact h4.symm
  obtain ⟨k, hk, hkeq⟩ := GeneralLinearGroup.forall_smul_onePoint_eq_iff.1 hact
  exact ⟨k, hk, by rw [hkeq, Units.val_mul]⟩

end BranchCoordinates

end CurveChart

end SymplecticGeometry

end
