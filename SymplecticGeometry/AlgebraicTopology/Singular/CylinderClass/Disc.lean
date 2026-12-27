/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.DoubleDiscClass
public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Torsor

/-!
# Changing a cylinder on discs

Read the cylinder `I × AddCircle 1` through its square `(s, t) ↦ s + t i` of `ℂ`, as
`ContinuousMap.Homotopy.cylinderSquare` and `SymplecticGeometry.complexUnitSquare` do: the
homotopy parameter is the real part and the loop parameter the imaginary part. Let
`w w' : ContinuousMap.Homotopy x y` be two cylinders between loops `x y : C(AddCircle 1, X)` that
agree off finitely many pairwise disjoint closed discs `closedBall (z i) (r i)` of the open unit
square. This file shows that their classes of cylinders differ by the sum of the spherical classes
of the doubled discs: the spheres that are `w'` on a disc and `w` on its image under the inversion
in the boundary circle (`SymplecticGeometry.doubledDisc`).

**Proof.** Off the discs, and so on the boundary of `I²`, the squares of `w` and `w'` agree, and
then the class of the two cylinders is the class of their pair of squares, by
`ContinuousMap.Homotopy.cylinderHomologyClass_eq_cubePairHomologyClass` in
`SymplecticGeometry/AlgebraicTopology/Singular/CylinderClass/Basic.lean`. The identity is then
`SymplecticGeometry.cubePairHomologyClass_eq_sphericalClass_doubledDisc` for one disc, and
`SymplecticGeometry.cubePairHomologyClass_eq_sum_sphericalClass_doubledDisc` for finitely many.

**Sign.** The sphere of each disc carries `w'` on the disc, with the orientation of `ℂ`, and `w` on
its reflection, so that `mk w = sphericalClass v +ᵥ mk w'` holds without a sign. With `w` on the
disc the identity would need a minus sign; this comes from Tau Ceti's orientation convention for
cubes, as explained in
`SymplecticGeometry/AlgebraicTopology/Homotopy/Hurewicz/DoubleDiscClass.lean`.

## Main results

* `SymplecticGeometry.CylinderClass.coe_mk_vsub_mk_eq_sphericalClass_doubledDisc` and
  `SymplecticGeometry.CylinderClass.mk_eq_sphericalClass_doubledDisc_vadd_mk`: changing a
  cylinder on one disc shifts its class by the spherical class of the doubled disc.
* `SymplecticGeometry.CylinderClass.coe_mk_vsub_mk_eq_sum_sphericalClass_doubledDisc` and
  `SymplecticGeometry.CylinderClass.mk_eq_sum_sphericalClass_doubledDisc_vadd_mk`: changing it on
  finitely many disjoint discs shifts its class by the sum of their spherical classes.
* `SymplecticGeometry.CylinderClass.sphericalClass_doubledDisc_mem_torusClasses` and
  `SymplecticGeometry.CylinderClass.sum_sphericalClass_doubledDisc_mem_torusClasses`: under the
  same hypotheses, these classes are torus classes, so the translations need no membership
  argument.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.3 (fundamental classes).
-/

public section

noncomputable section

open Metric Set TauCeti
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {x y : C(AddCircle (1 : ℝ), X)}

namespace SymplecticGeometry

namespace CylinderClass

/-- **Changing a cylinder on a disc shifts its class by the class of the doubled disc.** Let the
cylinders `w w'` from `x` to `y` agree off a closed disc `closedBall z r`, with `0 < r`, that lies
in the open unit square, where `I²` is read as the unit square of `ℂ` through `(s, t) ↦ s + t i`,
and let `w = f` and `w' = f'` over the disc. Then `mk w -ᵥ mk w'` is the spherical class of the
doubled disc with `f'` on the disc and `f` on its image under the inversion in the circle. -/
theorem coe_mk_vsub_mk_eq_sphericalClass_doubledDisc {w w' : ContinuousMap.Homotopy x y}
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hD : closedBall z r ⊆ openSquare)
    (h : ∀ v, complexUnitSquare v ∉ closedBall z r → w.cylinderSquare v = w'.cylinderSquare v)
    {f f' : ℂ → X} (hf : ContinuousOn f (closedBall z r)) (hf' : ContinuousOn f' (closedBall z r))
    (hff' : EqOn f f' (sphere z r))
    (hw : ∀ v, complexUnitSquare v ∈ closedBall z r →
      w.cylinderSquare v = f (complexUnitSquare v))
    (hw' : ∀ v, complexUnitSquare v ∈ closedBall z r →
      w'.cylinderSquare v = f' (complexUnitSquare v)) :
    ↑(mk w -ᵥ mk w' : torusClasses (ZerothHomotopy.mk x)) =
      ((sphericalClass (doubledDisc z hr f' f hf' hf hff'.symm) : sphericalClasses X 1) :
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) := by
  rw [coe_mk_vsub_mk, ContinuousMap.Homotopy.cylinderHomologyClass_eq_cubePairHomologyClass
    fun v hv ↦ h v fun h' ↦ complexUnitSquare_ne_of_mem_boundary (hD h') hv rfl]
  exact cubePairHomologyClass_eq_sphericalClass_doubledDisc hr hD h hf hf' hff' hw hw'

/-- Under the hypotheses of
`SymplecticGeometry.CylinderClass.coe_mk_vsub_mk_eq_sphericalClass_doubledDisc`, the spherical
class of the doubled disc with `f'` on the disc and `f` on its image under the inversion is a torus
class at `x`: it is the difference of the classes of `w` and `w'`. -/
theorem sphericalClass_doubledDisc_mem_torusClasses {w w' : ContinuousMap.Homotopy x y}
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hD : closedBall z r ⊆ openSquare)
    (h : ∀ v, complexUnitSquare v ∉ closedBall z r → w.cylinderSquare v = w'.cylinderSquare v)
    {f f' : ℂ → X} (hf : ContinuousOn f (closedBall z r)) (hf' : ContinuousOn f' (closedBall z r))
    (hff' : EqOn f f' (sphere z r))
    (hw : ∀ v, complexUnitSquare v ∈ closedBall z r →
      w.cylinderSquare v = f (complexUnitSquare v))
    (hw' : ∀ v, complexUnitSquare v ∈ closedBall z r →
      w'.cylinderSquare v = f' (complexUnitSquare v)) :
    ↑(sphericalClass (doubledDisc z hr f' f hf' hf hff'.symm)) ∈
      torusClasses (ZerothHomotopy.mk x) := by
  rw [← coe_mk_vsub_mk_eq_sphericalClass_doubledDisc hr hD h hf hf' hff' hw hw']
  exact (mk w -ᵥ mk w').property

/-- **Changing a cylinder on a disc shifts its class by the class of the doubled disc**, as a
translation: under the hypotheses of
`SymplecticGeometry.CylinderClass.coe_mk_vsub_mk_eq_sphericalClass_doubledDisc`, the class of `w`
is the translate of the class of `w'` by the spherical class of the doubled disc with `f'` on the
disc and `f` on its image under the inversion, as a torus class
(`SymplecticGeometry.CylinderClass.sphericalClass_doubledDisc_mem_torusClasses`). -/
theorem mk_eq_sphericalClass_doubledDisc_vadd_mk {w w' : ContinuousMap.Homotopy x y}
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hD : closedBall z r ⊆ openSquare)
    (h : ∀ v, complexUnitSquare v ∉ closedBall z r → w.cylinderSquare v = w'.cylinderSquare v)
    {f f' : ℂ → X} (hf : ContinuousOn f (closedBall z r)) (hf' : ContinuousOn f' (closedBall z r))
    (hff' : EqOn f f' (sphere z r))
    (hw : ∀ v, complexUnitSquare v ∈ closedBall z r →
      w.cylinderSquare v = f (complexUnitSquare v))
    (hw' : ∀ v, complexUnitSquare v ∈ closedBall z r →
      w'.cylinderSquare v = f' (complexUnitSquare v)) :
    mk w = (⟨_, sphericalClass_doubledDisc_mem_torusClasses hr hD h hf hf' hff' hw hw'⟩ :
      torusClasses (ZerothHomotopy.mk x)) +ᵥ mk w' := by
  rw [eq_vadd_iff_vsub_eq, Subtype.ext_iff]
  exact coe_mk_vsub_mk_eq_sphericalClass_doubledDisc hr hD h hf hf' hff' hw hw'

/-- **Changing a cylinder on finitely many disjoint discs shifts its class by the sum of the
classes of the doubled discs.** Let the cylinders `w w'` from `x` to `y` agree off a finite family
of pairwise disjoint closed discs `closedBall (z i) (r i)`, with `0 < r i`, that lie in the open
unit square, where `I²` is read as the unit square of `ℂ` through `(s, t) ↦ s + t i`, and let
`w = f i` and `w' = f' i` over the disc `i`. Then `mk w -ᵥ mk w'` is the sum over `i` of the
spherical classes of the doubled discs with `f' i` on the disc and `f i` on its image under the
inversion in the circle. -/
theorem coe_mk_vsub_mk_eq_sum_sphericalClass_doubledDisc {ι : Type*} [Fintype ι]
    {w w' : ContinuousMap.Homotopy x y} {z : ι → ℂ} {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hD : ∀ i, closedBall (z i) (r i) ⊆ openSquare)
    (hdisj : Pairwise fun i j ↦ Disjoint (closedBall (z i) (r i)) (closedBall (z j) (r j)))
    (h : ∀ v, (∀ i, complexUnitSquare v ∉ closedBall (z i) (r i)) →
      w.cylinderSquare v = w'.cylinderSquare v)
    {f f' : ι → ℂ → X} (hf : ∀ i, ContinuousOn (f i) (closedBall (z i) (r i)))
    (hf' : ∀ i, ContinuousOn (f' i) (closedBall (z i) (r i)))
    (hff' : ∀ i, EqOn (f i) (f' i) (sphere (z i) (r i)))
    (hw : ∀ i v, complexUnitSquare v ∈ closedBall (z i) (r i) →
      w.cylinderSquare v = f i (complexUnitSquare v))
    (hw' : ∀ i v, complexUnitSquare v ∈ closedBall (z i) (r i) →
      w'.cylinderSquare v = f' i (complexUnitSquare v)) :
    ↑(mk w -ᵥ mk w' : torusClasses (ZerothHomotopy.mk x)) =
      ((∑ i, sphericalClass
        (doubledDisc (z i) (hr i) (f' i) (f i) (hf' i) (hf i) (hff' i).symm) :
          sphericalClasses X 1) :
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) := by
  rw [coe_mk_vsub_mk, ContinuousMap.Homotopy.cylinderHomologyClass_eq_cubePairHomologyClass
    fun v hv ↦ h v fun i h' ↦ complexUnitSquare_ne_of_mem_boundary (hD i h') hv rfl]
  exact cubePairHomologyClass_eq_sum_sphericalClass_doubledDisc hr hD hdisj h hf hf' hff' hw hw'

/-- Under the hypotheses of
`SymplecticGeometry.CylinderClass.coe_mk_vsub_mk_eq_sum_sphericalClass_doubledDisc`, the sum of
the spherical classes of the doubled discs with `f' i` on the disc `i` and `f i` on its image
under the inversion is a torus class at `x`: it is the difference of the classes of `w` and
`w'`. -/
theorem sum_sphericalClass_doubledDisc_mem_torusClasses {ι : Type*} [Fintype ι]
    {w w' : ContinuousMap.Homotopy x y} {z : ι → ℂ} {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hD : ∀ i, closedBall (z i) (r i) ⊆ openSquare)
    (hdisj : Pairwise fun i j ↦ Disjoint (closedBall (z i) (r i)) (closedBall (z j) (r j)))
    (h : ∀ v, (∀ i, complexUnitSquare v ∉ closedBall (z i) (r i)) →
      w.cylinderSquare v = w'.cylinderSquare v)
    {f f' : ι → ℂ → X} (hf : ∀ i, ContinuousOn (f i) (closedBall (z i) (r i)))
    (hf' : ∀ i, ContinuousOn (f' i) (closedBall (z i) (r i)))
    (hff' : ∀ i, EqOn (f i) (f' i) (sphere (z i) (r i)))
    (hw : ∀ i v, complexUnitSquare v ∈ closedBall (z i) (r i) →
      w.cylinderSquare v = f i (complexUnitSquare v))
    (hw' : ∀ i v, complexUnitSquare v ∈ closedBall (z i) (r i) →
      w'.cylinderSquare v = f' i (complexUnitSquare v)) :
    ↑(∑ i, sphericalClass
      (doubledDisc (z i) (hr i) (f' i) (f i) (hf' i) (hf i) (hff' i).symm)) ∈
        torusClasses (ZerothHomotopy.mk x) := by
  rw [← coe_mk_vsub_mk_eq_sum_sphericalClass_doubledDisc hr hD hdisj h hf hf' hff' hw hw']
  exact (mk w -ᵥ mk w').property

/-- **Changing a cylinder on finitely many disjoint discs shifts its class by the sum of the
classes of the doubled discs**, as a translation: under the hypotheses of
`SymplecticGeometry.CylinderClass.coe_mk_vsub_mk_eq_sum_sphericalClass_doubledDisc`, the class of
`w` is the translate of the class of `w'` by the sum of the spherical classes of the doubled discs
with `f' i` on the disc `i` and `f i` on its image under the inversion, as a torus class
(`SymplecticGeometry.CylinderClass.sum_sphericalClass_doubledDisc_mem_torusClasses`). -/
theorem mk_eq_sum_sphericalClass_doubledDisc_vadd_mk {ι : Type*} [Fintype ι]
    {w w' : ContinuousMap.Homotopy x y} {z : ι → ℂ} {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hD : ∀ i, closedBall (z i) (r i) ⊆ openSquare)
    (hdisj : Pairwise fun i j ↦ Disjoint (closedBall (z i) (r i)) (closedBall (z j) (r j)))
    (h : ∀ v, (∀ i, complexUnitSquare v ∉ closedBall (z i) (r i)) →
      w.cylinderSquare v = w'.cylinderSquare v)
    {f f' : ι → ℂ → X} (hf : ∀ i, ContinuousOn (f i) (closedBall (z i) (r i)))
    (hf' : ∀ i, ContinuousOn (f' i) (closedBall (z i) (r i)))
    (hff' : ∀ i, EqOn (f i) (f' i) (sphere (z i) (r i)))
    (hw : ∀ i v, complexUnitSquare v ∈ closedBall (z i) (r i) →
      w.cylinderSquare v = f i (complexUnitSquare v))
    (hw' : ∀ i v, complexUnitSquare v ∈ closedBall (z i) (r i) →
      w'.cylinderSquare v = f' i (complexUnitSquare v)) :
    mk w = (⟨_, sum_sphericalClass_doubledDisc_mem_torusClasses hr hD hdisj h hf hf' hff' hw hw'⟩ :
      torusClasses (ZerothHomotopy.mk x)) +ᵥ mk w' := by
  rw [eq_vadd_iff_vsub_eq, Subtype.ext_iff]
  exact coe_mk_vsub_mk_eq_sum_sphericalClass_doubledDisc hr hD hdisj h hf hf' hff' hw hw'

end CylinderClass

end SymplecticGeometry

end
