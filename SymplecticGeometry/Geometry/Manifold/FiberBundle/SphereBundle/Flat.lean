/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Module.Determinant
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# The flat sphere bundle over the torus

This file builds the flat `S²`-bundle over the torus `Circle × Circle` of McDuff–Salamon,
Exercises 6.2.8 and 6.2.9, as a bundle associated with a finite covering. So far it has the
representation of the deck group. The covering is the square map of the torus, a quotient
covering map for its kernel, the Klein four-group `{±1} × {±1}`
(`Circle.isQuotientCoveringMap_prod_npow`, `Topology/Circle/PowerCover.lean`), and a local
diffeomorphism (`SymplecticGeometry.ClosedConnectedOrientedSurface.isLocalDiffeomorph_npow_torus`,
`Degree/Torus.lean`).

## The representation of the deck group

The Klein four-group `K` of the square map acts on `ℝ³` by
`(k₁, k₂) ↦ diag(Re k₁, Re k₂, Re (k₁ k₂))`, a group of commuting half-turns
(`SymplecticGeometry.kleinFourRep`, `SymplecticGeometry.coe_kleinFourRep`). Its values preserve the
inner product (`SymplecticGeometry.inner_kleinFourRep_apply`), since a diagonal matrix with
entries `±1` is orthogonal, and have determinant one (`SymplecticGeometry.det_kleinFourRep`).

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Exercises 6.2.8 and 6.2.9.
-/

public section

open scoped RealInnerProductSpace

namespace SymplecticGeometry

/-- The kernel `{±1} × {±1}` of the square map of the torus. -/
local notation "K" => MonoidHom.ker (powMonoidHom (α := Circle × Circle) 2)

/-- The coordinates of an element of `K` are real. -/
private theorem im_coe_fst_eq_zero (k : K) : (k.val.1 : ℂ).im = 0 :=
  (Circle.im_coe_eq_zero_iff _).2 ((Circle.sq_eq_one_iff _).1 (congrArg Prod.fst k.property))

private theorem im_coe_snd_eq_zero (k : K) : (k.val.2 : ℂ).im = 0 :=
  (Circle.im_coe_eq_zero_iff _).2 ((Circle.sq_eq_one_iff _).1 (congrArg Prod.snd k.property))

/-- The signs `(Re k₁, Re k₂, Re (k₁ k₂))` of `k = (k₁, k₂) ∈ K`, as a homomorphism. -/
private noncomputable def kleinFourSign : K →* (Fin 3 → ℝ) where
  toFun k := ![(k.val.1 : ℂ).re, (k.val.2 : ℂ).re, ((k.val.1 : ℂ) * k.val.2).re]
  map_one' := by
    funext i
    fin_cases i <;> simp
  map_mul' k l := by
    have h₁ := im_coe_fst_eq_zero k
    have h₂ := im_coe_snd_eq_zero k
    have h₃ := im_coe_fst_eq_zero l
    have h₄ := im_coe_snd_eq_zero l
    funext i
    fin_cases i <;> simp [Complex.mul_re, Complex.mul_im, h₁, h₂, h₃, h₄]; ring

/-- The signs of an element of `K` are `±1`, the unitary elements of `ℝ`. -/
private theorem kleinFourSign_mem_unitary (k : K) (i : Fin 3) :
    ![(k.val.1 : ℂ).re, (k.val.2 : ℂ).re, ((k.val.1 : ℂ) * k.val.2).re] i ∈ unitary ℝ := by
  rw [Unitary.mem_iff_self_mul_star]
  rcases (Circle.sq_eq_one_iff _).1 (congrArg Prod.fst k.property) with h₁ | h₁ <;>
  rcases (Circle.sq_eq_one_iff _).1 (congrArg Prod.snd k.property) with h₂ | h₂ <;>
  fin_cases i <;> simp [h₁, h₂]

/-- The representation of the Klein four-group `K = {±1} × {±1}`, the kernel of the square map of
the torus, on `ℝ³` by the commuting half-turns `(k₁, k₂) ↦ diag(Re k₁, Re k₂, Re (k₁ k₂))`. -/
noncomputable def kleinFourRep :
    K →* (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))ˣ :=
  (Units.map ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)).toRingEquiv.toMonoidHom.comp
    (Matrix.diagonalRingHom (Fin 3) ℝ).toMonoidHom)).comp kleinFourSign.toHomUnits

/-- `kleinFourRep (k₁, k₂)` is the operator of the diagonal matrix
`diag(Re k₁, Re k₂, Re (k₁ k₂))`. -/
theorem coe_kleinFourRep (k : K) :
    (kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal
        ![(k.val.1 : ℂ).re, (k.val.2 : ℂ).re, ((k.val.1 : ℂ) * k.val.2).re]) :=
  (rfl)

/-- `kleinFourRep (k₁, k₂)` multiplies the coordinates by `Re k₁`, `Re k₂` and `Re (k₁ k₂)`. -/
theorem kleinFourRep_apply (k : K) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) v i =
      ![(k.val.1 : ℂ).re, (k.val.2 : ℂ).re, ((k.val.1 : ℂ) * k.val.2).re] i * v i := by
  rw [coe_kleinFourRep]
  exact (congrFun (Matrix.ofLp_toEuclideanCLM _ v) i).trans (Matrix.mulVec_diagonal _ _ i)

/-- The values of `kleinFourRep` preserve the inner product of `ℝ³`. -/
theorem inner_kleinFourRep_apply (k : K) (v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪(kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) v,
      (kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) w⟫ = ⟪v, w⟫ := by
  rw [coe_kleinFourRep]
  exact Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM.1
    (Matrix.diagonal_mem_unitary.2 (Pi.mem_unitary_iff.2 (kleinFourSign_mem_unitary k))) v w

/-- The values of `kleinFourRep` preserve the norm of `ℝ³`. -/
theorem norm_kleinFourRep_apply (k : K) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖(kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, inner_kleinFourRep_apply, ← norm_eq_sqrt_real_inner]

/-- The values of `kleinFourRep` have determinant one. -/
theorem det_kleinFourRep (k : K) :
    (kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det = 1 := by
  rw [coe_kleinFourRep, Matrix.det_toEuclideanCLM_diagonal, Fin.prod_univ_three]
  rcases (Circle.sq_eq_one_iff _).1 (congrArg Prod.fst k.property) with h₁ | h₁ <;>
  rcases (Circle.sq_eq_one_iff _).1 (congrArg Prod.snd k.property) with h₂ | h₂ <;>
  simp [h₁, h₂]

end SymplecticGeometry

end
