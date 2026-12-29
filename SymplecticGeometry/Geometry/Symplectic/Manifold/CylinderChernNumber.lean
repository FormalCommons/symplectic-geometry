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
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Integration.Cylinder
public import SymplecticGeometry.Geometry.Symplectic.Manifold.ConleyZehnder.TorusClutching
import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.Torus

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
* `TauCeti.SmoothTwoForm.IsSymplecticFrame.edgeMaslovIndex_eq_neg_chernHomologyHom`: for maps
  `u u'` that are `w w'` on the unit square and continuous symplectic frames `χ χ'` along them,
  periodic in `t` and equal along `s = 0`, the Maslov index of the change of frame
  `t ↦ χ (1, t)⁻¹ ∘ χ' (1, t)` at the end `y`
  (`TauCeti.SmoothTwoForm.IsSymplecticFrame.edgeMaslovIndex`) is
  `-chernHomologyHom (w'.cylinderHomologyClass w)`. It joins the first result to
  `TauCeti.SmoothTwoForm.IsSymplecticFrame.edgeMaslovIndex_eq_neg_torusClutchingNumber`,
  with the torus read off the cylinder of
  `ContinuousMap.Homotopy.exists_apply_eq_rectangleTrans_and_cylinderHomologyClass_refl_eq`. So
  that index vanishes for two cylinders in one class
  (`TauCeti.SmoothTwoForm.IsSymplecticFrame.edgeMaslovIndex_eq_zero_of_mk_eq_mk`), and then the
  Conley–Zehnder index of a family of symplectic maps along `y` is the same in either frame
  (`TauCeti.SmoothTwoForm.IsSymplecticFrame.frameConleyZehnderIndex_eq_of_mk_eq_mk`).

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
(`ContinuousMap.Homotopy.cylinderHomologyClass_symm_trans_refl`). The glued square and that class
come together from
`ContinuousMap.Homotopy.exists_apply_eq_rectangleTrans_and_cylinderHomologyClass_refl_eq`.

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
  -- On the unit square `T` is a cylinder `v` from `y` to itself whose class against the constant
  -- cylinder is that of `w'` against `w`.
  obtain ⟨v, hvT, hv⟩ :=
    Homotopy.exists_apply_eq_rectangleTrans_and_cylinderHomologyClass_refl_eq w w' h₀ hw hw'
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
  exact (hvT _ _ (z 1).property).symm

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

namespace SmoothTwoForm

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W}

/-- **The change of two symplectic frames at the free end of two cylinders, by the Chern
homomorphism.** Let `σ` be a nondegenerate two-form and `w w'` cylinders from the loop `x` to the
loop `y` that are, on the unit square, the maps `u u' : ℝ × ℝ → M`: `w (s, [t]) = u (s, t)` and
`w' (s, [t]) = u' (s, t)` for `s, t ∈ [0, 1]`, with `u (0, t) = u' (0, t)` for every `t`. Let `χ`
and `χ'` be symplectic frames with model `(W, ω₀)` along `u` and `u'` on the unit square,
periodic in `t` and equal along the edge `s = 0`. Then the Maslov index of the change of frame
`t ↦ χ (1, t)⁻¹ ∘ χ' (1, t)` along the edge `s = 1` (`IsSymplecticFrame.edgeMaslovIndex`), where
both maps run along `y`, is `-chernHomologyHom (w'.cylinderHomologyClass w)`, minus the Chern
homomorphism of `σ`, for any complex model `G`, on the class of `w'` against `w`. -/
theorem IsSymplecticFrame.edgeMaslovIndex_eq_neg_chernHomologyHom
    {σ : SmoothTwoForm I M} (h : σ.IsNondegenerate) {x y : C(AddCircle (1 : ℝ), M)}
    (w w' : Homotopy x y) {u u' : ℝ × ℝ → M} (h₀ : ∀ t : ℝ, u (0, t) = u' (0, t))
    (hw : ∀ (s : unitInterval) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → w (s, t) = u (s, t))
    (hw' : ∀ (s : unitInterval) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → w' (s, t) = u' (s, t))
    {χ : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (u (z.1, z.2))}
    {χ' : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (u' (z.1, z.2))}
    (hχ : IsSymplecticFrame σ ω₀ (fun z : unitInterval × unitInterval ↦ u (z.1, z.2)) χ)
    (hχ' : IsSymplecticFrame σ ω₀ (fun z : unitInterval × unitInterval ↦ u' (z.1, z.2)) χ')
    (hper : ∀ s v, χ (s, 1) v = χ (s, 0) v) (hper' : ∀ s v, χ' (s, 1) v = χ' (s, 0) v)
    (hseamχ : ∀ t v, χ (0, t) v = χ' (0, t) v) :
    hχ.edgeMaslovIndex hχ' hper hper' (Homotopy.apply_one_eq_of_eqOn_square w w' hw hw') =
      -h.chernHomologyHom G (w'.cylinderHomologyClass w) := by
  obtain ⟨J, hJ⟩ := h.exists_compatible
  -- The glued torus, read off the cylinder from `y` to itself that it is on the unit square.
  obtain ⟨v, hvT, -⟩ :=
    Homotopy.exists_apply_eq_rectangleTrans_and_cylinderHomologyClass_refl_eq w w' h₀ hw hw'
  let T : C(Fin 2 → unitInterval, M) :=
    ⟨fun z ↦ v (z 0, ((z 1 : ℝ) : AddCircle (1 : ℝ))), by fun_prop⟩
  have hT : ∀ z, T z =
      rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((z 0 : ℝ), (z 1 : ℝ)) :=
    fun z ↦ hvT (z 0) (z 1) (z 1).property
  exact (hχ.edgeMaslovIndex_eq_neg_torusClutchingNumber hJ.tames G hT
    (Homotopy.apply_one_eq_apply_zero_of_eqOn_square w hw)
    (Homotopy.apply_one_eq_apply_zero_of_eqOn_square w' hw') h₀
    (Homotopy.apply_one_eq_of_eqOn_square w w' hw hw') hχ' hper hper' hseamχ).trans
    (congrArg Neg.neg
      (h.torusClutchingNumber_rectangleTrans_eq_chernHomologyHom G G hJ.tames 0 w w' h₀ hw hw' hT))

/-- **The change of two symplectic frames at the free end of two cylinders in one class.** In the
setting of `IsSymplecticFrame.edgeMaslovIndex_eq_neg_chernHomologyHom`, if the cylinders
`w` and `w'` have one class, `CylinderClass.mk w = CylinderClass.mk w'`, then the Maslov index of
the change of frame `t ↦ χ (1, t)⁻¹ ∘ χ' (1, t)` along the edge `s = 1` is zero. -/
theorem IsSymplecticFrame.edgeMaslovIndex_eq_zero_of_mk_eq_mk
    {σ : SmoothTwoForm I M} (h : σ.IsNondegenerate) {x y : C(AddCircle (1 : ℝ), M)}
    {w w' : Homotopy x y} (hc : SymplecticGeometry.CylinderClass.mk w = .mk w')
    {u u' : ℝ × ℝ → M} (h₀ : ∀ t : ℝ, u (0, t) = u' (0, t))
    (hw : ∀ (s : unitInterval) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → w (s, t) = u (s, t))
    (hw' : ∀ (s : unitInterval) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → w' (s, t) = u' (s, t))
    {χ : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (u (z.1, z.2))}
    {χ' : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (u' (z.1, z.2))}
    (hχ : IsSymplecticFrame σ ω₀ (fun z : unitInterval × unitInterval ↦ u (z.1, z.2)) χ)
    (hχ' : IsSymplecticFrame σ ω₀ (fun z : unitInterval × unitInterval ↦ u' (z.1, z.2)) χ')
    (hper : ∀ s v, χ (s, 1) v = χ (s, 0) v) (hper' : ∀ s v, χ' (s, 1) v = χ' (s, 0) v)
    (hseamχ : ∀ t v, χ (0, t) v = χ' (0, t) v) :
    hχ.edgeMaslovIndex hχ' hper hper' (Homotopy.apply_one_eq_of_eqOn_square w w' hw hw') = 0 := by
  let G₀ := EuclideanSpace ℂ (Fin (finrank ℝ E / 2))
  have : Fact (finrank ℝ E = 2 * finrank ℂ G₀) := ⟨h.two_mul_finrank_euclideanSpace (u (0, 0))⟩
  rw [edgeMaslovIndex_eq_neg_chernHomologyHom G₀ h w w' h₀ hw hw' hχ hχ' hper hper'
    hseamχ, SymplecticGeometry.CylinderClass.mk_eq_mk_iff.1 hc.symm, map_zero, neg_zero]

/-- **The Conley–Zehnder index at the free end of two cylinders in one class.** In the setting of
`IsSymplecticFrame.edgeMaslovIndex_eq_zero_of_mk_eq_mk`, let `γ` be the loop `t ↦ u (1, t)` along
the edge `s = 1`, where `u` and `u'` agree, and `Φ` a family of linear isomorphisms along `γ`
preserving `σ`. Then the Conley–Zehnder index of `Φ` read in the frame `t ↦ χ' (1, t)` equals its
index read in `t ↦ χ (1, t)`. -/
theorem IsSymplecticFrame.frameConleyZehnderIndex_eq_of_mk_eq_mk
    {σ : SmoothTwoForm I M} (h : σ.IsNondegenerate) {x y : C(AddCircle (1 : ℝ), M)}
    {w w' : Homotopy x y} (hc : SymplecticGeometry.CylinderClass.mk w = .mk w')
    {u u' : ℝ × ℝ → M} (h₀ : ∀ t : ℝ, u (0, t) = u' (0, t))
    (hw : ∀ (s : unitInterval) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → w (s, t) = u (s, t))
    (hw' : ∀ (s : unitInterval) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → w' (s, t) = u' (s, t))
    {χ : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (u (z.1, z.2))}
    {χ' : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (u' (z.1, z.2))}
    (hχ : IsSymplecticFrame σ ω₀ (fun z : unitInterval × unitInterval ↦ u (z.1, z.2)) χ)
    (hχ' : IsSymplecticFrame σ ω₀ (fun z : unitInterval × unitInterval ↦ u' (z.1, z.2)) χ')
    (hper : ∀ s v, χ (s, 1) v = χ (s, 0) v) (hper' : ∀ s v, χ' (s, 1) v = χ' (s, 0) v)
    (hseamχ : ∀ t v, χ (0, t) v = χ' (0, t) v) {γ : unitInterval → M}
    (hγ : ∀ t : unitInterval, γ t = u (1, t))
    {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    frameConleyZehnderIndex ω₀ ((hχ'.comp (Continuous.prodMk_right 1)).congr (f' := γ) fun t ↦
        (hγ t).trans (Homotopy.apply_one_eq_of_eqOn_square w w' hw hw' t)) hΦ hΦσ =
      frameConleyZehnderIndex ω₀ ((hχ.comp (Continuous.prodMk_right 1)).congr (f' := γ) hγ)
        hΦ hΦσ := by
  have hm := hχ.edgeMaslovIndex_eq_zero_of_mk_eq_mk h hc h₀ hw hw' hχ' hper hper' hseamχ
  rw [edgeMaslovIndex_def] at hm
  refine (frameConleyZehnderIndex_eq_sub_maslovIndex _ _
    (trans_symm_zero_eq_trans_symm_one (χ := fun t ↦ χ (1, t)) (χ' := fun t ↦ χ' (1, t))
      (fun v ↦ (hper 1 v).symm) fun v ↦ (hper' 1 v).symm) _ _).trans (sub_eq_self.2 ?_)
  rw [(ω₀.maslovIndex_congr _ _ _ fun t ↦ ?_).trans hm, Int.cast_zero, mul_zero]
  -- The two changes of frame are read along `γ` and along `t ↦ u (1, t)`, equal only pointwise,
  -- so `rw` cannot match them; both are `χ (1, t)⁻¹ ∘ χ' (1, t)`.
  ext v
  exact (transitionLoop_apply _ _ _ t v).trans
    (transitionLoop_apply (γ := fun t : unitInterval ↦ u (1, t)) (χ := fun t ↦ χ (1, t))
      (χ' := fun t ↦ χ' (1, t)) _ _ _ t v).symm

end SmoothTwoForm

end TauCeti

end
