/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Countable
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Sphere
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Geometry.Manifold.SmoothSingular.Period
import SymplecticGeometry.AlgebraicTopology.Homotopy.LoopSpace.DoubleLoop
import SymplecticGeometry.Geometry.Manifold.SmoothSingular.Rectangle
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder.Reflection

/-!
# Periods of closed forms on compact manifolds

This file adds to Tau Ceti's `TauCeti.closedFormHomologyPeriod`, the periods
`H_p(M; ℤ) →+ ℝ` of a closed smooth real `p`-form `φ`, a statement about their size and their
values on the Hurewicz classes of spheres, and the same periods as an additive map on `H_p(M; ℤ)`
written as the group of `AlgebraicTopology.singularHomologyFunctor`, where Tau Ceti's Hurewicz,
spherical and torus classes lie.

## Main definitions

* `TauCeti.closedFormSingularHomologyPeriod`: the period `closedFormHomologyPeriod φ`, as an
  additive map on the group of the singular homology functor, so that `map_zero`, `map_neg` and
  `map_sum` rewrite on classes of that group
  (`TauCeti.closedFormSingularHomologyPeriod_apply`).

## Main results

* `TauCeti.countable_range_closedFormHomologyPeriod`: on a compact boundaryless manifold, the
  periods of a closed form form a countable subset of `ℝ`.
* `TauCeti.closedFormHomologyPeriod_hurewiczIntHom`: on the Hurewicz class of `a ∈ π₂(M, x)`, the
  period of a closed two-form is minus its integral `TauCeti.sphereIntegralHom` over `a`.
* `TauCeti.closedFormSingularHomologyPeriod_hurewiczIntHom` and
  `TauCeti.neg_closedFormSingularHomologyPeriod_hurewiczIntHom`: the same, for
  `closedFormSingularHomologyPeriod φ` and its negative.

The manifold has the homotopy type of a finite CW complex (`TauCeti.FiniteCWType.of_isManifold`),
so `H_p(M; ℤ)` is a finitely generated abelian group
(`TauCeti.finite_singularHomology_of_finiteCWType`), hence countable, and so is the image of the
additive map `closedFormHomologyPeriod φ`. The passage from the finiteness of the singular
homology module to the homology of `singularChains ℤ` follows the proof of the instance
`FiniteDimensional ℝ (deRhamCohomology I M 1)` in Tau Ceti's
`Geometry/Manifold/DeRham/FiniteDimensional.lean`.

For the Hurewicz classes, represent `a` by a smooth sphere `v` (`TauCeti.exists_isSmoothSphere`),
whose integral is `∫_{[0,1]²} v^* φ` (`TauCeti.sphereIntegral_mk`). The Hurewicz class of `a` is
the push-forward of the class of the torus `ℝ / ℤ × ℝ / ℤ` along a map `([t], [s]) ↦ v (s, t)`,
with the coordinates of the square exchanged
(`HomotopyGroup.exists_hurewiczIntHom_ofMul_mk_eq_singularHomologyMap`). So the period is the
rectangle integral of `v ∘ Prod.swap` (`TauCeti.rectangleIntegral_eq_closedFormHomologyPeriod`),
which is minus that of `v` (`TauCeti.rectangleIntegral_comp_prod_swap`).

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017]
-/

public section

open CategoryTheory Set
open scoped Manifold ContDiff Topology Topology.Homotopy

namespace TauCeti

section Singular

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M] {p : ℕ}

/-- The **period of a closed form on integral singular homology**, as an additive map on
`H_p(M; ℤ)` written as the group
`((singularHomologyFunctor (ModuleCat ℤ) p).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)` of the
singular homology functor, in which Tau Ceti's Hurewicz and spherical classes lie. It is
`TauCeti.closedFormHomologyPeriod φ`, whose domain is the homology of `singularChains ℤ`, the
same group, by the definition of the singular homology functor. -/
noncomputable def closedFormSingularHomologyPeriod (φ : closedForms I M p) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of M) →+ ℝ :=
  closedFormHomologyPeriod φ

/-- The period `closedFormSingularHomologyPeriod φ` on a class of the group of the singular
homology functor is `TauCeti.closedFormHomologyPeriod φ` on that class, read in the homology of
`singularChains ℤ`. -/
theorem closedFormSingularHomologyPeriod_apply (φ : closedForms I M p)
    (c : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) :
    closedFormSingularHomologyPeriod φ c = closedFormHomologyPeriod φ c :=
  (rfl)

end Singular

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  {p : ℕ}

/-- On a compact boundaryless manifold, the periods of a closed smooth real form on integral
singular homology `H_p(M; ℤ)` form a countable set. -/
theorem countable_range_closedFormHomologyPeriod (φ : closedForms I M p) :
    (Set.range (closedFormHomologyPeriod φ)).Countable := by
  have := FiniteCWType.of_isManifold (I := I) M
  have h := finite_singularHomology_of_finiteCWType (k := ℤ) M (ModuleCat.of ℤ ℤ) p
  rw [singularHomologyFunctor_obj_obj] at h
  -- `h` uses the `ℤ`-module structure of `ModuleCat ℤ`; the two `ℤ`-module structures agree.
  have : Module.Finite ℤ (((singularChains ℤ).obj (TopCat.of M)).homology p) := by
    convert h
  have := Countable.of_moduleFinite (R := ℤ)
    (M := ((singularChains ℤ).obj (TopCat.of M)).homology p)
  exact Set.countable_range _

/-- **The period of a closed two-form on the Hurewicz class of a sphere.** On a compact
boundaryless manifold, the period of a closed two-form `φ` on the Hurewicz class in `H₂(M; ℤ)` of
`a ∈ π₂(M, x)` is minus the integral `TauCeti.sphereIntegralHom` of `φ` over `a`. The sign comes
from the orientation of the square: the Hurewicz class of a sphere `v` is the class of the torus
`([t], [s]) ↦ v (s, t)`, with the coordinates of the square exchanged. -/
@[simp]
theorem closedFormHomologyPeriod_hurewiczIntHom (φ : closedForms I M 2) (x : M)
    (a : Additive (π_ 2 M x)) :
    closedFormHomologyPeriod φ (HomotopyGroup.hurewiczIntHom M x 1 a) =
      -sphereIntegralHom x (SmoothForm.isSmoothForm_of_leInfty φ.val 1)
        ((mem_closedForms I _).mp φ.property) a := by
  obtain ⟨a, rfl⟩ := Additive.ofMul.surjective a
  obtain ⟨v, hv, ha⟩ := exists_isSmoothSphere (I := I) a
  -- The Hurewicz class of `a` is the class of the torus `([t], [s]) ↦ v (s, t)`.
  obtain ⟨f, hf, h⟩ :=
    HomotopyGroup.exists_hurewiczIntHom_ofMul_mk_eq_singularHomologyMap hv.genLoop
  have hsw := rectangleIntegral_comp_prod_swap (φ.val.isSmoothForm.of_le (by simp))
    (hv.contMDiff.of_le (by simp)) (0, 0) (1, 1)
  rw [Prod.swap_prod_mk, Prod.swap_prod_mk] at hsw
  rw [ha] at h
  rw [h, sphereIntegralHom_apply, toMul_ofMul, ← ha, sphereIntegral_mk
    (SmoothForm.isSmoothForm_of_leInfty φ.val 1) ((mem_closedForms I _).mp φ.property) hv, ← hsw]
  refine (rectangleIntegral_eq_closedFormHomologyPeriod φ
    (hv.contMDiff.comp (contDiff_snd.prodMk contDiff_fst).contMDiff) f fun t ht s hs ↦ ?_).symm
  lift t to unitInterval using ht
  lift s to unitInterval using hs
  rw [hf, IsSmoothSphere.genLoop_apply, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- **The period of a closed two-form on the Hurewicz class of a sphere**, for the period
`TauCeti.closedFormSingularHomologyPeriod` on the group of the singular homology functor, where
the Hurewicz classes lie: it is minus the integral `TauCeti.sphereIntegralHom` of the form over
`a ∈ π₂(M, x)`. -/
@[simp]
theorem closedFormSingularHomologyPeriod_hurewiczIntHom (φ : closedForms I M 2) (x : M)
    (a : Additive (π_ 2 M x)) :
    closedFormSingularHomologyPeriod φ (HomotopyGroup.hurewiczIntHom M x 1 a) =
      -sphereIntegralHom x (SmoothForm.isSmoothForm_of_leInfty φ.val 1)
        ((mem_closedForms I _).mp φ.property) a := by
  rw [closedFormSingularHomologyPeriod_apply, closedFormHomologyPeriod_hurewiczIntHom]

/-- **Minus the period of a closed two-form on the Hurewicz class of a sphere** is the integral of
the form over the sphere: `-closedFormSingularHomologyPeriod φ` sends the Hurewicz class of
`a ∈ π₂(M, x)` to `TauCeti.sphereIntegralHom` of `φ` on `a`. -/
theorem neg_closedFormSingularHomologyPeriod_hurewiczIntHom (φ : closedForms I M 2) (x : M)
    (a : Additive (π_ 2 M x)) :
    (-closedFormSingularHomologyPeriod φ) (HomotopyGroup.hurewiczIntHom M x 1 a) =
      sphereIntegralHom x (SmoothForm.isSmoothForm_of_leInfty φ.val 1)
        ((mem_closedForms I _).mp φ.property) a := by
  rw [AddMonoidHom.neg_apply, closedFormSingularHomologyPeriod_hurewiczIntHom, neg_neg]

end TauCeti

end
