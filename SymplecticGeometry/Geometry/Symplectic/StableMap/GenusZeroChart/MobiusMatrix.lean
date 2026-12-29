/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.GluingChart
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Neck
public import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Centered
import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism

/-!
# Möbius matrices of the branch coordinates of the genus-zero chart

The curve of the genus-zero chart `genusZeroChart r` over `b₀` is the stable tree of spheres
`genusZeroTree b₀`, so every component is the Riemann sphere `OnePoint ℂ`. Möbius coordinates
`ζ : (genusZeroChart r).BranchCoordinates b₀` at the branches of its nodes are then
biholomorphisms of the Riemann sphere, and each is the action of an invertible matrix, by Tau
Ceti's `Diffeomorph.exists_coe_eq_smul`. This file chooses these matrices and reads the
coordinates `ζ` in the language of `Smooth/Plumbing/` and `Smooth/Reglue/`, where a tree of
spheres comes with a matrix `Z e` at each branch `e` and homogeneous coordinates `y` of its
special points:

* the point with coordinate `u` at the branch `e` is `ofHomogeneous (Z e *ᵥ ![u, 1])` on the
  component of `e` (`StableCurve.genusZeroChart_pt_eq`);
* the vectors `y`, with `y (inl e) = Z e *ᵥ ![0, 1]` at the flag points and the standard
  homogeneous coordinates `toHomogeneous` at the marks, give the positions of the special points
  (`StableCurve.ofHomogeneous_genusZeroSpecialVector`), so two special points of one component
  with dependent vectors are equal (`StableCurve.eq_of_det_genusZeroSpecialVector_eq_zero`, from
  `TreeCurve.eq_of_det_eq_zero_of_ofHomogeneous_eq`). With
  `StableCurve.genusZeroSpecialVector_inl`, these are the hypotheses of
  `TreeCurve.markVector_branchMatrix_zero_ne_zero`;
* the condition on the closed discs of radius `2` of `ζ`, its fields `pairwise_disjoint` and
  `point_notMem`, is `TreeCurve.RadiusTwoDiscs` in these matrices and vectors
  (`StableCurve.radiusTwoDiscs_genusZeroMobiusMatrix`).

## Main definitions

* `SymplecticGeometry.StableCurve.genusZeroMobiusMatrix ζ e`: an element of `GL (Fin 2) ℂ`
  whose action on `OnePoint ℂ` is the coordinate `ζ.coord e`.
* `SymplecticGeometry.StableCurve.genusZeroSpecialVector ζ`: homogeneous coordinates of the
  special points of `genusZeroTree b₀`.

## Main results

* `SymplecticGeometry.StableCurve.genusZeroChart_pt_eq`: the point dictionary.
* `SymplecticGeometry.StableCurve.eq_of_det_genusZeroSpecialVector_eq_zero`: special points of
  one component with dependent vectors are equal.
* `SymplecticGeometry.StableCurve.radiusTwoDiscs_genusZeroMobiusMatrix`: the discs of radius `2`
  of `ζ` satisfy `TreeCurve.RadiusTwoDiscs`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], Section 5.
-/

public section

noncomputable section

open TauCeti TauCeti.NodalGluing Matrix
open OnePoint (ofHomogeneous toHomogeneous toHomogeneous_coe ofHomogeneous_mulVec_toHomogeneous
  toHomogeneous_ne_zero ofHomogeneous_toHomogeneous ofHomogeneous_eq_ofHomogeneous_iff)
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace StableCurve

variable {r : ℕ} [Fact (1 ≤ r)] {b₀ : (genusZeroChart r).B}

/-- **The Möbius matrix of a branch coordinate.** The coordinate `ζ.coord e` at the branch `e` of
a node of `genusZeroTree b₀` is a biholomorphism of the Riemann sphere, hence the action of an
element of `GL (Fin 2) ℂ` (`Diffeomorph.exists_coe_eq_smul`); this is one such element. It is
determined up to a nonzero scalar; its determinant is nonzero by
`Matrix.GeneralLinearGroup.det_ne_zero`. -/
def genusZeroMobiusMatrix (ζ : (genusZeroChart r).BranchCoordinates b₀)
    (e : (genusZeroTree b₀).Flag × Bool) : GL (Fin 2) ℂ :=
  (Diffeomorph.exists_coe_eq_smul
    (ζ.coord e : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) (by simp)).choose

variable (ζ : (genusZeroChart r).BranchCoordinates b₀)

/-- The coordinate at the branch `e` is the action of `genusZeroMobiusMatrix ζ e`. -/
theorem genusZeroMobiusMatrix_smul (e : (genusZeroTree b₀).Flag × Bool) (x : OnePoint ℂ) :
    (ζ.coord e x : OnePoint ℂ) = genusZeroMobiusMatrix ζ e • x :=
  congrFun (Diffeomorph.exists_coe_eq_smul
    (ζ.coord e : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) (by simp)).choose_spec x

/-- **The point dictionary.** The point with coordinate `u` at the branch `e` is the point
`ofHomogeneous (Z e *ᵥ ![u, 1])` of the component of `e`, where `Z e = genusZeroMobiusMatrix ζ e`.
-/
theorem genusZeroChart_pt_eq (e : (genusZeroTree b₀).Flag × Bool) (u : ℂ) :
    ζ.pt e u = ⟨(flagPoint (genusZeroTree b₀).data e).1,
      ofHomogeneous ((genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![u, 1])⟩ := by
  rw [← toHomogeneous_coe, ofHomogeneous_mulVec_toHomogeneous, ← genusZeroMobiusMatrix_smul]
  -- `exact`, not `rw`: the flags and components of `(genusZeroChart r).fibre b₀` are those of
  -- `genusZeroTree b₀` only by `genusZeroChart_fibre`, which `rw` cannot apply inside types.
  exact ζ.pt_def e u

/-- The vector `Z e *ᵥ ![u, 1]` of a point with coordinate `u` at a branch is nonzero. -/
theorem genusZeroMobiusMatrix_mulVec_ne_zero (e : (genusZeroTree b₀).Flag × Bool) (u : ℂ) :
    (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![u, 1] ≠ 0 := by
  have h := (smul_ne_zero_iff_ne (genusZeroMobiusMatrix ζ e)).2
    (toHomogeneous_ne_zero (u : OnePoint ℂ))
  rwa [Units.smul_def, Matrix.smul_eq_mulVec, toHomogeneous_coe] at h

/-- **Homogeneous coordinates of the special points** of `genusZeroTree b₀`: at the flag point of
a branch `e`, the vector `Z e *ᵥ ![0, 1]` of the point with coordinate `0`, where
`Z e = genusZeroMobiusMatrix ζ e`; at a mark, its standard homogeneous coordinates. -/
def genusZeroSpecialVector (ζ : (genusZeroChart r).BranchCoordinates b₀) :
    (genusZeroTree b₀).Flag × Bool ⊕ (Fin 2 ⊕ Fin r) → Fin 2 → ℂ :=
  Sum.elim (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![0, 1])
    fun k ↦ toHomogeneous ((genusZeroTree b₀).marking.point k).2

theorem genusZeroSpecialVector_def :
    genusZeroSpecialVector ζ =
      Sum.elim (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![0, 1])
        fun k ↦ toHomogeneous ((genusZeroTree b₀).marking.point k).2 :=
  (rfl)

@[simp]
theorem genusZeroSpecialVector_inl (e : (genusZeroTree b₀).Flag × Bool) :
    genusZeroSpecialVector ζ (.inl e) =
      (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![0, 1] :=
  (rfl)

@[simp]
theorem genusZeroSpecialVector_inr (k : Fin 2 ⊕ Fin r) :
    genusZeroSpecialVector ζ (.inr k) = toHomogeneous ((genusZeroTree b₀).marking.point k).2 :=
  (rfl)

/-- The homogeneous coordinates of a special point are nonzero. -/
theorem genusZeroSpecialVector_ne_zero (p : (genusZeroTree b₀).Flag × Bool ⊕ (Fin 2 ⊕ Fin r)) :
    genusZeroSpecialVector ζ p ≠ 0 := by
  rcases p with e | k
  · exact genusZeroMobiusMatrix_mulVec_ne_zero ζ e 0
  · exact toHomogeneous_ne_zero _

/-- The vector `genusZeroSpecialVector ζ p` gives the special point `p` on its component. -/
theorem mk_ofHomogeneous_genusZeroSpecialVector
    (p : (genusZeroTree b₀).Flag × Bool ⊕ (Fin 2 ⊕ Fin r)) :
    (⟨((genusZeroTree b₀).marking.specialPoint p).1, ofHomogeneous (genusZeroSpecialVector ζ p)⟩ :
      Σ _ : (genusZeroTree b₀).V, OnePoint ℂ) = (genusZeroTree b₀).marking.specialPoint p := by
  rcases p with e | k
  · rw [genusZeroSpecialVector_inl, Marking.specialPoint_inl]
    exact (genusZeroChart_pt_eq ζ e 0).symm.trans (ζ.pt_zero e)
  · rw [genusZeroSpecialVector_inr, ofHomogeneous_toHomogeneous, Marking.specialPoint_inr]

/-- The position of a special point is given by its vector `genusZeroSpecialVector ζ p`. -/
@[simp]
theorem ofHomogeneous_genusZeroSpecialVector
    (p : (genusZeroTree b₀).Flag × Bool ⊕ (Fin 2 ⊕ Fin r)) :
    ofHomogeneous (genusZeroSpecialVector ζ p) = ((genusZeroTree b₀).marking.specialPoint p).2 :=
  congrArg Sigma.snd (mk_ofHomogeneous_genusZeroSpecialVector ζ p)

/-- **The vectors `genusZeroSpecialVector ζ` are coordinates of the special points**: two special
points of one component with dependent vectors are equal. With
`genusZeroSpecialVector_inl`, this is what `TreeCurve.markVector_branchMatrix_zero_ne_zero` asks
of homogeneous coordinates. -/
theorem eq_of_det_genusZeroSpecialVector_eq_zero
    (p q : (genusZeroTree b₀).Flag × Bool ⊕ (Fin 2 ⊕ Fin r))
    (hpq : ((genusZeroTree b₀).marking.specialPoint p).1 =
      ((genusZeroTree b₀).marking.specialPoint q).1)
    (h : (Matrix.of ![genusZeroSpecialVector ζ p, genusZeroSpecialVector ζ q]).det = 0) :
    p = q :=
  (genusZeroTree b₀).eq_of_det_eq_zero_of_ofHomogeneous_eq (genusZeroSpecialVector_ne_zero ζ)
    (ofHomogeneous_genusZeroSpecialVector ζ) p q hpq h

/-- **The discs of radius `2` of the branch coordinates, in matrices.** In the Möbius matrices
`genusZeroMobiusMatrix ζ` and the homogeneous coordinates `genusZeroSpecialVector ζ`, the closed
discs of radius `2` of `ζ` at different branches of one component are disjoint and miss the marks
of their component (`TreeCurve.RadiusTwoDiscs`). This is the reading of the fields
`pairwise_disjoint` and `point_notMem` of `ζ` through `genusZeroChart_pt_eq`. -/
theorem radiusTwoDiscs_genusZeroMobiusMatrix :
    (genusZeroTree b₀).RadiusTwoDiscs
      (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ))
      (genusZeroSpecialVector ζ) where
  pairwise_disjoint e e' hee' hc u u' hu hu' h := by
    rw [Marking.specialPoint_inl, Marking.specialPoint_inl] at hc
    have h' := (ofHomogeneous_eq_ofHomogeneous_iff (genusZeroMobiusMatrix_mulVec_ne_zero ζ e u)
      (genusZeroMobiusMatrix_mulVec_ne_zero ζ e' u')).2 h
    have heq : ζ.pt e u = ζ.pt e' u' := by
      rw [genusZeroChart_pt_eq, genusZeroChart_pt_eq]
      exact Sigma.ext hc (heq_of_eq h')
    exact Set.disjoint_left.1 (ζ.disjoint_disc hee') (ζ.pt_mem_disc hu) (heq ▸ ζ.pt_mem_disc hu')
  mark_notMem e k hc u hu h := by
    rw [Marking.specialPoint_inl] at hc
    have h' := (ofHomogeneous_eq_ofHomogeneous_iff (genusZeroMobiusMatrix_mulVec_ne_zero ζ e u)
      (genusZeroSpecialVector_ne_zero ζ (.inr k))).2 h
    have heq : ζ.pt e u = (genusZeroTree b₀).marking.point k := by
      rw [genusZeroChart_pt_eq, ← Marking.specialPoint_inr,
        ← mk_ofHomogeneous_genusZeroSpecialVector ζ (.inr k)]
      exact Sigma.ext hc.symm (heq_of_eq h')
    exact ζ.point_notMem_disc k e (heq ▸ ζ.pt_mem_disc hu)

-- The vectors `genusZeroSpecialVector ζ` and the matrices `genusZeroMobiusMatrix ζ` meet the
-- hypotheses of `TreeCurve.markVector_branchMatrix_zero_ne_zero`.
example {v : (genusZeroTree b₀).V} {i j : Fin 2 ⊕ Fin r}
    (h : (genusZeroTree b₀).pointToward v i ≠ (genusZeroTree b₀).pointToward v j) :
    (genusZeroTree b₀).markVector
      ((genusZeroTree b₀).branchMatrix
        (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ)) 0)
      (fun k ↦ genusZeroSpecialVector ζ (.inr k)) v i ≠ 0 :=
  (genusZeroTree b₀).markVector_branchMatrix_zero_ne_zero _
    (eq_of_det_genusZeroSpecialVector_eq_zero ζ) (genusZeroSpecialVector_inl ζ) h

end StableCurve

end SymplecticGeometry

end
