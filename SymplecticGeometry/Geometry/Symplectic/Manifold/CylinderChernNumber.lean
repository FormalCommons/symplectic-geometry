/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Basic
public import SymplecticGeometry.Geometry.Symplectic.Manifold.FirstChernClass
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.Cylinder
import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.Torus
import TauCeti.Topology.Homotopy.TimeReparam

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
* `TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_sub_two_mul_chernHomologyHom`: the
  cylinder-change law in these terms. Two smooth cylinders `u u'` from `x` to `y` that restrict to
  `w w'` on the unit square change the Conley–Zehnder index of a family of symplectic maps along
  `x`, in a symplectic frame along `y`, by `2 * chernHomologyHom (w'.cylinderHomologyClass w)`.
  Its glued torus is built as in the proof of Tau Ceti's
  `TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_of_torusClutchingNumber_eq_zero`.

On the unit square the glued map is the cylinder `w.symm.trans w'` from `y` to itself,
reparametrized in the homotopy parameter by `Path.transReparam id id`
(`TauCeti.rectangleTrans_apply_eq_ite`). Read as a loop of free loops at `y`, that cylinder sweeps
out the glued torus with its two coordinates exchanged, so the clutching number changes sign
(`TauCeti.torusClutchingNumber_comp_squareSwap`), and it is the Chern homomorphism on the torus
class of that loop (`IsNondegenerate.chernHomologyHom_freeLoopTorusClassHom`). That torus class is
minus the class of the cylinder against the constant one
(`ContinuousMap.Homotopy.freeLoopTorusClassHom_homeomorphEquiv_toHomotopyGroup`), which is the
class of `w'` against `w`, since a reparametrization does not change the class (Tau Ceti's
`ContinuousMap.Homotopy.Homotopic.of_reparam`).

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
  set ū := u ∘ Prod.map (fun s ↦ 1 - s) id
  have hglue (t : ℝ) : ū (1, t) = u' (0, t) := by simp [ū, h₀]
  -- On the unit square `T` is the cylinder `w.symm.trans w'` from `y` to itself, reparametrized
  -- by `Path.transReparam id id`.
  let v := (w.symm.trans w').reparamTime (Path.transReparam id id)
    Path.continuous_transReparam_id_id
    (Path.transReparam_zero (by simp)) (Path.transReparam_one (by simp))
  -- The class of `v` against the constant cylinder is that of `w'` against `w`.
  have hv :
      v.cylinderHomologyClass (ContinuousMap.Homotopy.refl y) = w'.cylinderHomologyClass w := by
    have hv₀ : v.cylinderHomologyClass (w.symm.trans w') = 0 :=
      Homotopy.cylinderHomologyClass_eq_zero_of_homotopic
        (Homotopy.Homotopic.of_reparam (Path.transReparam id id)
          Path.continuous_transReparam_id_id
          (Path.transReparam_zero (by simp)) (Path.transReparam_one (by simp))
          fun s t ↦ Homotopy.reparamTime_apply _ _ _ _ (s, t)).symm
    rw [← Homotopy.cylinderHomologyClass_add_cylinderHomologyClass _ (w.symm.trans w'), hv₀,
      zero_add]
    simpa using (Homotopy.cylinderHomologyClass_trans_symm_refl w.symm w'.symm).trans
      (Homotopy.cylinderHomologyClass_symm_symm w w')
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
    homeomorphCircle_symm_unitToCircle, Homotopy.equivGenLoop_apply, v,
    Homotopy.reparamTime_apply, hT, rectangleTrans_apply_eq_ite hglue]
  rw [Homotopy.trans_apply]
  split_ifs with hz
  · rw [Homotopy.symm_apply, hw _ _ (z 1).property]
    simp [ū, unitInterval.symm]
  · rw [hw' _ _ (z 1).property]

end TauCeti.SmoothTwoForm

namespace TauCeti

variable {E : Type} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]

/-- **The cylinder-change law, by the Chern homomorphism.** Let `σ` be a nondegenerate two-form,
`x y` loops of `M`, `φ₀` a symplectic frame of the tangent bundle along `y` with `φ₀ 0 = φ₀ 1`,
and `u u'` smooth cylinders from `x` to `y` that are, on the unit square, the cylinders `w w'`:
`w (s, [t]) = u (s, t)` and `w' (s, [t]) = u' (s, t)` for `t ∈ [0, 1]`. Then for every continuous
family `Φ` of linear maps along `x` preserving `σ`, the Conley–Zehnder index of `Φ` through `u'`
is its index through `u` minus `2 * chernHomologyHom (w'.cylinderHomologyClass w)`, the Chern
homomorphism of `σ`, for any complex model `G`, on the class of `w'` against `w`. -/
theorem IsSmoothCylinder.conleyZehnderIndex_eq_sub_two_mul_chernHomologyHom
    {σ : SmoothTwoForm I M} (h : σ.IsNondegenerate) {x y : C(AddCircle (1 : ℝ), M)}
    {u u' : ℝ × ℝ → M} (hu : IsSmoothCylinder I (fun t : ℝ ↦ x t) (fun t : ℝ ↦ y t) u)
    (hu' : IsSmoothCylinder I (fun t : ℝ ↦ x t) (fun t : ℝ ↦ y t) u')
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {ω₀ : SymplecticForm W} {φ₀ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (y (t : ℝ))}
    (hφ₀ : SmoothTwoForm.IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ y (t : ℝ)) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 0 v = φ₀ 1 v) (w w' : Homotopy x y)
    (hw : ∀ (s : unitInterval) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → w (s, t) = u (s, t))
    (hw' : ∀ (s : unitInterval) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → w' (s, t) = u' (s, t))
    {Φ : ∀ t : unitInterval, TangentSpace I (x (0 : ℝ)) ≃L[ℝ] TangentSpace I (x (t : ℝ))}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (x (0 : ℝ)) ↦
      (⟨x (q.1 : ℝ), Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v,
      σ.eval₂ (x (t : ℝ)) (Φ t u) (Φ t v) = σ.eval₂ (x (0 : ℝ)) u v) :
    hu'.conleyZehnderIndex h hφ₀ hφ₀₁ hΦ hΦσ = hu.conleyZehnderIndex h hφ₀ hφ₀₁ hΦ hΦσ -
      2 * (h.chernHomologyHom G (w'.cylinderHomologyClass w) : ℝ) := by
  obtain ⟨J, hJ⟩ := h.exists_compatible
  let T : C(Fin 2 → unitInterval, M) :=
    ⟨fun z ↦ rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((z 0 : ℝ), (z 1 : ℝ)),
      ((hu.comp_prodMap_one_sub_trans hu').contMDiff.continuous.comp (by fun_prop))⟩
  have hT : ∀ z, T z =
      rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((z 0 : ℝ), (z 1 : ℝ)) := fun _ ↦ rfl
  rw [hu.conleyZehnderIndex_eq_sub_two_mul_torusClutchingNumber h hu' hφ₀ hφ₀₁ hJ.tames G hT,
    h.torusClutchingNumber_rectangleTrans_eq_chernHomologyHom G G hJ.tames 0 w w'
      (fun t ↦ (hu.apply_zero t).trans (hu'.apply_zero t).symm) hw hw' hT]

end TauCeti

end
