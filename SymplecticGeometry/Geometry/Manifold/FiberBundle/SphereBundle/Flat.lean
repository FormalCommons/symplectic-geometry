/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.Covering.Quotient
public import SymplecticGeometry.Geometry.Manifold.Degree.Torus
import all TauCeti.Geometry.Manifold.Instances.Torus
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Circle.Torsion
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Manifold.Instances.AddCircle.Circle
import TauCeti.Geometry.Manifold.Instances.EuclideanProd
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# The flat sphere bundle over the torus

This file builds the flat `S²`-bundle over the torus `Circle × Circle` of McDuff–Salamon,
Exercises 6.2.8 and 6.2.9, as a bundle associated with a finite covering. So far it has the two
ingredients: the covering and the representation of its deck group.

## The square covering

The power map `w ↦ w ^ n` of the group `Circle × Circle`, for `n ≠ 0`, is a quotient covering map
for its kernel (`Circle.isQuotientCoveringMap_prod_npow`): it is a continuous homomorphism of a
compact group onto a Hausdorff one, hence a quotient map, and its kernel is finite (Tau Ceti's
`Circle.finite_setOf_pow_eq_one` on each factor), hence discrete, so Mathlib's
`Topology.IsQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom` applies, as in the
proof of Mathlib's `Circle.isQuotientCoveringMap_zpow`. For `n = 2` the kernel is the Klein
four-group `{±1} × {±1}`.

The power map of `Circle` is a local diffeomorphism (`Circle.isLocalDiffeomorph_npow`): composed
with the local diffeomorphism `t ↦ toCircle t` of `ℝ` onto the circle (Tau Ceti's
`AddCircle.isLocalDiffeomorph_coe` and `AddCircle.diffeomorphCircle`) it is
`t ↦ toCircle (n t)`, the composite of that map with multiplication by `n`. On the torus, charted
by Tau Ceti's `TauCeti.torusChartedSpace`, the power map is the product of two such maps read
through Tau Ceti's `TauCeti.prodEuclideanDiffeomorph`, hence a local diffeomorphism
(`SymplecticGeometry.isLocalDiffeomorph_torus_npow`).

## The representation of the deck group

The Klein four-group `K` of the square map acts on `ℝ³` by
`(k₁, k₂) ↦ diag(Re k₁, Re k₂, Re (k₁ k₂))`, a group of commuting half-turns
(`SymplecticGeometry.kleinFourRep`). Its values preserve the inner product
(`SymplecticGeometry.inner_kleinFourRep_apply`) and have determinant one
(`SymplecticGeometry.det_kleinFourRep`).

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Exercises 6.2.8 and 6.2.9.
-/

public section

open TauCeti
open scoped Manifold ContDiff RealInnerProductSpace

namespace Circle

/-- The power map `w ↦ w ^ n` of the torus `Circle × Circle`, for `n ≠ 0`, is a quotient covering
map for its kernel. -/
theorem isQuotientCoveringMap_prod_npow (n : ℕ) [NeZero n] :
    IsQuotientCoveringMap (· ^ n : Circle × Circle → _)
      (powMonoidHom (α := Circle × Circle) n).ker := by
  refine Topology.IsQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    (f := powMonoidHom (α := Circle × Circle) n) ?_ (Set.Finite.isDiscrete ?_)
  · refine .of_surjective_continuous (fun w ↦ ?_) (continuous_pow n)
    obtain ⟨a, ha⟩ := (Circle.isQuotientCoveringMap_npow n).surjective w.1
    obtain ⟨b, hb⟩ := (Circle.isQuotientCoveringMap_npow n).surjective w.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  · have h := finite_setOf_pow_eq_one (NeZero.ne n)
    refine (h.prod h).subset fun w hw ↦ ?_
    have : w ^ n = 1 := hw
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- The power map `z ↦ z ^ n` of the circle, for `n ≠ 0`, is a `C^m` local diffeomorphism. -/
theorem isLocalDiffeomorph_npow {m : ℕ∞ω} {n : ℕ} (hn : n ≠ 0) :
    IsLocalDiffeomorph (𝓡 1) (𝓡 1) m (· ^ n : Circle → Circle) := by
  -- `q t = toCircle t` parametrizes the circle by local diffeomorphisms.
  let q : ℝ → Circle := AddCircle.diffeomorphCircle 1 m ∘ ((↑) : ℝ → AddCircle (1 : ℝ))
  have hq : IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) m q := fun t ↦
    (AddCircle.isLocalDiffeomorph_coe 1 m t).comp
      (hg := (AddCircle.diffeomorphCircle 1 m).isLocalDiffeomorph _)
  have hmul : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) m (fun t : ℝ ↦ (n : ℝ) * t) := by
    intro t
    let A := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (n : ℝ) (by exact_mod_cast hn))
    have h := (A.toPartialDiffeomorph (n := m)).isLocalDiffeomorphAt _ _ _ (x := t) (by simp)
    convert h using 1
    ext t
    simp [A, mul_comm]
  have hcomp : (· ^ n : Circle → Circle) ∘ q = q ∘ fun t : ℝ ↦ (n : ℝ) * t := by
    funext t
    simp [q, AddCircle.coe_diffeomorphCircle, ← AddCircle.toCircle_nsmul, ← nsmul_eq_mul]
  intro z
  obtain ⟨t, rfl⟩ := ((AddCircle.diffeomorphCircle 1 m).surjective.comp
    QuotientAddGroup.mk_surjective) z
  exact IsLocalDiffeomorphAt.of_comp_right (hcomp ▸ (hmul t).comp (hg := hq _)) (hq t)

end Circle

namespace SymplecticGeometry

open ClosedConnectedOrientedSurface

attribute [local instance] torusChartedSpace

/-- The power map `w ↦ w ^ n` of the torus `Circle × Circle`, for `n ≠ 0`, is a `C^m` local
diffeomorphism for the charts of `ClosedConnectedOrientedSurface.torus`. -/
theorem isLocalDiffeomorph_torus_npow {m : ℕ∞ω} {n : ℕ} (hn : n ≠ 0) :
    IsLocalDiffeomorph (M := torus) (N := torus) (𝓡 2) (𝓡 2) m
      (fun w : Circle × Circle ↦ w ^ n) := by
  -- The identity of `Circle × Circle`, from the charts of the torus to the product charts.
  let D : (Circle × Circle) ≃ₘ^m⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle) :=
    prodEuclideanDiffeomorph (𝕜 := ℝ) (n := 1) (m := 1) (M := Circle) (N := Circle) m
  intro x
  have h := (D.isLocalDiffeomorph x).comp
    (hg := ((Circle.isLocalDiffeomorph_npow hn).prodMap (Circle.isLocalDiffeomorph_npow hn) _))
    |>.comp (hg := D.symm.isLocalDiffeomorph _)
  have heq : (fun w : Circle × Circle ↦ w ^ n) = D.symm ∘ Prod.map (· ^ n) (· ^ n) ∘ D := by
    have h₁ :=
      coe_prodEuclideanDiffeomorph (𝕜 := ℝ) (n := 1) (m := 1) (M := Circle) (N := Circle) m
    have h₂ :=
      coe_prodEuclideanDiffeomorph_symm (𝕜 := ℝ) (n := 1) (m := 1) (M := Circle) (N := Circle) m
    funext w
    simp only [D, Function.comp_apply, h₁, h₂, id, Prod.map, Prod.pow_def]
  rw [heq]
  exact h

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

/-- The signs of an element of `K` square to one. -/
private theorem kleinFourSign_sq (k : K) (i : Fin 3) :
    ![(k.val.1 : ℂ).re, (k.val.2 : ℂ).re, ((k.val.1 : ℂ) * k.val.2).re] i ^ 2 = 1 := by
  rcases (Circle.sq_eq_one_iff _).1 (congrArg Prod.fst k.property) with h₁ | h₁ <;>
  rcases (Circle.sq_eq_one_iff _).1 (congrArg Prod.snd k.property) with h₂ | h₂ <;>
  fin_cases i <;> simp [h₁, h₂]

/-- The representation of the Klein four-group `K = {±1} × {±1}`, the kernel of the square map of
the torus, on `ℝ³` by the commuting half-turns `(k₁, k₂) ↦ diag(Re k₁, Re k₂, Re (k₁ k₂))`. -/
noncomputable def kleinFourRep :
    K →* (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))ˣ :=
  (Units.map ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)).toRingEquiv.toMonoidHom.comp
    (Matrix.diagonalRingHom (Fin 3) ℝ).toMonoidHom)).comp kleinFourSign.toHomUnits

private theorem coe_kleinFourRep (k : K) :
    (kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal (kleinFourSign k)) :=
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
  simp only [PiLp.inner_apply, kleinFourRep_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  linear_combination (w i * v i) * kleinFourSign_sq k i

/-- The values of `kleinFourRep` preserve the norm of `ℝ³`. -/
theorem norm_kleinFourRep_apply (k : K) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖(kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, inner_kleinFourRep_apply, ← norm_eq_sqrt_real_inner]

/-- The values of `kleinFourRep` have determinant one. -/
theorem det_kleinFourRep (k : K) :
    (kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det = 1 := by
  have h₁ := kleinFourSign_sq k 0
  have h₂ := kleinFourSign_sq k 1
  rw [coe_kleinFourRep, Matrix.det_toEuclideanCLM_diagonal, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂
  simp [kleinFourSign, Complex.mul_re, im_coe_fst_eq_zero, im_coe_snd_eq_zero]
  linear_combination h₂ + (k.val.2 : ℂ).re ^ 2 * h₁

end SymplecticGeometry

end
