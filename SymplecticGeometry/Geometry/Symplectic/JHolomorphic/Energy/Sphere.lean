/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.RiemannSphere
public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
public import SymplecticGeometry.Geometry.Manifold.Complex.Orientation

/-!
# The energy of a pseudoholomorphic sphere is the area of its class

Let `M` be a closed manifold with a closed two-form `ω`, and let `area` be a homomorphism on the
integral homology `H₂(M; ℤ)` whose value on the Hurewicz class of each element of `π₂(M, y)` is
the integral of `ω` over it. This is the hypothesis under which the library measures the area of
spherical classes, as in `SymplecticGeometry.Floer.DiscCappedOrbit.action`. Then every smooth
`u : C(OnePoint ℂ, M)` that is pseudoholomorphic for an almost complex structure `J` has energy
`area` of its spherical class `SymplecticGeometry.sphericalClass u`. This restates Tau Ceti's
`TauCeti.SmoothTwoForm.energy_eq_sphereIntegral` through `area`.

## Main results

* `TauCeti.SmoothTwoForm.energy_eq_area_sphericalClass`: the energy of a pseudoholomorphic
  sphere is the area of its spherical class.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Lemma 2.2.1.
-/

public section

open AlgebraicTopology HomotopyGroup TauCeti
open scoped Manifold TauCeti.ComplexManifold

namespace TauCeti

namespace SmoothTwoForm

attribute [local instance] Complex.finrank_real_complex_fact

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M]

/-- **The energy of a pseudoholomorphic sphere is the area of its class.** On a closed manifold,
let `area` be a homomorphism on `H₂(M; ℤ)` whose value on the Hurewicz class of every element of
`π₂(M, y)` is the integral of the closed two-form `ω` over it (`harea`). Then a smooth map `u`
from the Riemann sphere that is pseudoholomorphic for `J` has energy `area` of its spherical class,
the energy being taken for the complex structure and orientation of the Riemann sphere. -/
theorem energy_eq_area_sphericalClass {ω : SmoothTwoForm I M}
    (hσ : IsSmoothForm I 1 ω.val) (hdσ : mextDeriv ω.val = 0)
    {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℝ}
    (harea : ∀ y a, area (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)
    {J : SmoothAlmostComplexStructure I M} {u : C(OnePoint ℂ, M)}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u)
    (hhol : IsPseudoholomorphic OnePoint.almostComplexStructure
      J u) :
    ω.energy J OnePoint.almostComplexStructure
        (SymplecticGeometry.complexCurveOrientation ℂ (OnePoint ℂ)) u =
      area (SymplecticGeometry.sphericalClass u) := by
  -- Unfold: Tau Ceti's `energy_eq_sphereIntegral` is stated with
  -- `complexManifoldOrientation ℂ (OnePoint ℂ)` reindexed to `Fin 2`, which is
  -- `complexCurveOrientation` by definition.
  rw [SymplecticGeometry.complexCurveOrientation_def, SymplecticGeometry.coe_sphericalClass, harea,
    sphereIntegralHom_apply, toMul_ofMul]
  exact ω.energy_eq_sphereIntegral ((SmoothForm.isClosed_def ω).2 hdσ) hu hhol

end SmoothTwoForm

end TauCeti

end
