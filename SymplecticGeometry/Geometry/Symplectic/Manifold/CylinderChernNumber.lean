/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Basic
public import SymplecticGeometry.Geometry.Symplectic.Manifold.FirstChernClass
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Reparam
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Integration.Cylinder

/-!
# The Chern number of the torus glued from two cylinders

Let `w w'` be two cylinders from a loop `x` to a loop `y` of a manifold `M`, which on the unit
square are maps `u u' : ℝ × ℝ → M` with the same initial edge. Tau Ceti glues `u` run backwards
and `u'` into the square `rectangleTrans (u ∘ Prod.map (1 - ·) id) u'`, a map of the torus, and
its cylinder-change law
`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_sub_two_mul_torusClutchingNumber` compares the
Conley–Zehnder indices of a family of symplectic maps through `u` and through `u'` by the torus
clutching number `TauCeti.torusClutchingNumber` of the tangent bundle on that torus.

This file identifies that number with the Chern homomorphism
`TauCeti.SmoothTwoForm.IsNondegenerate.chernHomologyHom` of a nondegenerate two-form `σ` on the
class `ContinuousMap.Homotopy.cylinderHomologyClass w w'` of the two cylinders:

* `IsNondegenerate.torusClutchingNumber_rectangleTrans_eq_chernHomologyHom`: the clutching number
  of the glued torus, for every almost complex structure tamed by `σ` and every complex model, is
  `chernHomologyHom (w'.cylinderHomologyClass w)`, the Chern homomorphism on the class of `w'`
  against `w`.

On the unit square the glued map is the cylinder `w.symm.trans w'` from `y` to itself,
reparametrized in the homotopy parameter by `Path.transReparam id id`
(`ContinuousMap.Homotopy.reparamTime_symm_trans_apply_eq_rectangleTrans`). Read as a loop of
free loops at `y`, that cylinder sweeps out the glued torus with its two coordinates exchanged,
so the clutching number changes sign
(`TauCeti.torusClutchingNumber_comp_squareSwap`), and it is the Chern homomorphism on the torus
class of that loop (`IsNondegenerate.chernHomologyHom_freeLoopTorusClassHom`). That torus class is
minus the class of the cylinder against the constant one
(`ContinuousMap.Homotopy.freeLoopTorusClassHom_homeomorphEquiv_toHomotopyGroup`), which is the
class of `w'` against `w`: a reparametrization does not change the class
(`ContinuousMap.Homotopy.cylinderHomologyClass_reparamTime_left`), and the class of
`w.symm.trans w'` against the constant cylinder is that of `w'` against `w`
(`ContinuousMap.Homotopy.cylinderHomologyClass_symm_trans_refl`).

The identification of the glued square with the reparametrized cylinder `w.symm.trans w'` follows
the proof of Tau Ceti's
`TauCeti.Floer.IsSmoothBasedCap.homotopyClass_vsub_homotopyClass_toMul`, which takes the same step
for two smooth caps of a loop.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1
-/

public section

open Set Module ContinuousMap TauCeti.SingularCube
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {E : Type} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]

/-- **The Chern number of the torus glued from two cylinders.** Let `w w'` be cylinders from the
loop `x` to the loop `y` that are, on the unit square, the maps `u u' : ℝ × ℝ → M`:
`w (s, [t]) = u (s, t)` and `w' (s, [t]) = u' (s, t)` for `s, t ∈ [0, 1]`, with
`u (0, t) = u' (0, t)` for every `t`, as for two of Tau Ceti's smooth cylinders
`TauCeti.IsSmoothCylinder` from the same loop. Let `T` be the square
`rectangleTrans (u ∘ Prod.map (1 - ·) id) u'` glued from `u` run backwards followed by `u'`, with
the homotopy parameter as first coordinate.

Then for every almost complex structure `J` tamed by a nondegenerate two-form `σ`, regarded at any
smoothness level `n`, and every complex model fibre `G'`, the torus clutching number of the
tangent bundle on `T` is `chernHomologyHom (w'.cylinderHomologyClass w)`, the Chern homomorphism
of `σ` on the class of `w'` against `w`. -/
theorem IsNondegenerate.torusClutchingNumber_rectangleTrans_eq_chernHomologyHom
    (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    [Fact (finrank ℝ E = 2 * finrank ℂ G')] {σ : SmoothTwoForm I M} (h : σ.IsNondegenerate)
    {J : SmoothAlmostComplexStructure I M} (hJ : σ.Tames J) (n : ℕ∞)
    {x y : C(AddCircle (1 : ℝ), M)} (w w' : Homotopy x y) {u u' : ℝ × ℝ → M}
    (h₀ : ∀ t : ℝ, u (0, t) = u' (0, t))
    (hw : ∀ (s : unitInterval) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → w (s, t) = u (s, t))
    (hw' : ∀ (s : unitInterval) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → w' (s, t) = u' (s, t))
    {T : C(Fin 2 → unitInterval, M)}
    (hT : ∀ z, T z =
      rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((z 0 : ℝ), (z 1 : ℝ))) :
    torusClutchingNumber G' (J.toContMDiff n).toContinuousComplexStructure.Fiber T =
      h.chernHomologyHom G (w'.cylinderHomologyClass w) := by
  rw [Homotopy.cylinderHomologyClass_swap, map_neg]
  -- On the unit square `T` is the cylinder `w.symm.trans w'` from `y` to itself, reparametrized
  -- by `Path.transReparam id id`.
  let v := (w.symm.trans w').reparamTime (Path.transReparam id id)
    Path.continuous_transReparam_id_id
    (Path.transReparam_zero le_rfl) (Path.transReparam_one le_rfl)
  -- The class of `v` against the constant cylinder is that of `w'` against `w`.
  have hv :
      v.cylinderHomologyClass (ContinuousMap.Homotopy.refl y) = w'.cylinderHomologyClass w := by
    rw [Homotopy.cylinderHomologyClass_reparamTime_left,
      Homotopy.cylinderHomologyClass_symm_trans_refl]
  have hclass : w.cylinderHomologyClass w' = freeLoopTorusClassHom M _ (Additive.ofMul
      (HomotopyGroup.homeomorphEquiv (AddCircle.freeLoopHomeomorphCircle M) y
        v.toHomotopyGroup)) := by
    rw [Homotopy.freeLoopTorusClassHom_homeomorphEquiv_toHomotopyGroup, hv,
      Homotopy.cylinderHomologyClass_swap]
  rw [hclass, h.chernHomologyHom_freeLoopTorusClassHom G G' hJ n,
    HomotopyGroup.homeomorphEquiv_apply, Homotopy.toHomotopyGroup_def, HomotopyGroup.map_mk]
  -- `rw` does not find the base point of `freeLoopClutchingNumberHom_ofMul_mk` here: it is the
  -- image of `y` under the homeomorphism, written in two ways that agree by definition.
  refine Eq.trans ?_ (congrArg Neg.neg (freeLoopClutchingNumberHom_ofMul_mk _).symm)
  rw [← torusClutchingNumber_comp_squareSwap]
  -- The torus swept out by `v` is `T` with its two coordinates exchanged.
  congr 1
  ext z
  simp only [ContinuousMap.comp_apply, squareSwap_apply, freeLoopTorusCube_apply,
    Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    _root_.GenLoop.map_apply, GenLoop.coe_coe,
    ContinuousMap.coe_mk, AddCircle.freeLoopHomeomorphCircle_apply,
    homeomorphCircle_symm_unitToCircle, Homotopy.equivGenLoop_apply, hT]
  exact (Homotopy.reparamTime_symm_trans_apply_eq_rectangleTrans w w' h₀ hw hw' _
    (z 1).property).symm

end TauCeti.SmoothTwoForm

end
