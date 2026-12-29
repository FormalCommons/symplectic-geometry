/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.RiemannSphere
public import SymplecticGeometry.Geometry.Symplectic.Manifold.FirstChernClass
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ChernNumber.RiemannSphere
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.PullbackFiber
import SymplecticGeometry.Topology.ContinuousMap.Defs
import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.ComplexStructure

/-!
# The Chern homomorphism on the spherical class of a map of the Riemann sphere

Let `σ` be a nondegenerate smooth two-form on a manifold `M`, `J` an almost complex structure
tamed by `σ`, and `v : OnePoint ℂ → M` a continuous map, an element of any type of continuous
maps, such as a smooth map. This file computes the Chern homomorphism
`TauCeti.SmoothTwoForm.IsNondegenerate.chernHomologyHom` of `σ` on the spherical class
`SymplecticGeometry.sphericalClass (ContinuousMap.ofClass v)` as a first Chern number over the
Riemann sphere:

* `IsNondegenerate.chernHomologyHom_sphericalClass`: it is minus the first Chern number
  `SymplecticGeometry.Bundle.chernNumber`, for the complex orientation of `OnePoint ℂ`, of the
  complex bundle `v^*(TM, J)`, Tau Ceti's
  `TauCeti.SmoothAlmostComplexStructure.pullbackComplexStructure`, the bundle on which the
  linearized Cauchy–Riemann operators of a sphere act.

The sign is that of `IsNondegenerate.chernHomologyHom_hurewiczIntHom`: on Hurewicz classes the
Chern homomorphism is minus Tau Ceti's first Chern number `IsNondegenerate.firstChernHom`, a
clutching number on the standard sphere `TauCeti.riemannSphereSquare`. That clutching number is
the first Chern number of the pull-back over the Riemann sphere by
`SymplecticGeometry.Bundle.chernNumber_pullback_eq_clutchingNumberHom`, and the pull-back of the
complex bundle `(TM, J)` along `v` has the same first Chern class as the bundle of the
pulled-back structure (`TauCeti.Bundle.ContinuousComplexStructure.firstChernClass_pullback_fiber`).

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (Chern classes of complex vector bundles).
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.7.
-/

public section

open _root_.Bundle Module SymplecticGeometry
open scoped Manifold ContDiff Topology.Homotopy

namespace TauCeti.SmoothTwoForm

variable {E : Type} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]

/-- **The Chern homomorphism on the spherical class of a map of the Riemann sphere.** For a
nondegenerate two-form `σ`, an almost complex structure `J` tamed by `σ` and a continuous map
`v : OnePoint ℂ → M`, an element of any type `K` of continuous maps, the Chern homomorphism of
`σ` on the spherical class of `v` is minus the first Chern number of `v^*(TM, J)`, as a complex
bundle over the Riemann sphere with its complex orientation.

The minus sign is that of `IsNondegenerate.chernHomologyHom_hurewiczIntHom`: the Chern
homomorphism is minus Tau Ceti's first Chern number on Hurewicz classes. -/
theorem IsNondegenerate.chernHomologyHom_sphericalClass {σ : SmoothTwoForm I M}
    (h : σ.IsNondegenerate) {J : SmoothAlmostComplexStructure I M} (hJ : σ.Tames J)
    {K : Type*} [FunLike K (OnePoint ℂ) M] [ContinuousMapClass K (OnePoint ℂ) M] (v : K) :
    h.chernHomologyHom G (sphericalClass (ContinuousMap.ofClass v) : _) =
      -Bundle.chernNumber (complexHomologicalOrientation (OnePoint ℂ))
        Complex.finrank_real_complex G (J.pullbackComplexStructure v).Fiber := by
  rw [coe_sphericalClass, h.chernHomologyHom_hurewiczIntHom G,
    h.firstChernHom_eq_clutchingNumberHom G hJ ⊤,
    ← Bundle.chernNumber_pullback_eq_clutchingNumberHom, Bundle.chernNumber_def,
    Bundle.chernNumber_def, SmoothAlmostComplexStructure.pullbackComplexStructure_def,
    Bundle.ContinuousComplexStructure.firstChernClass_pullback_fiber G G,
    ← ContinuousMap.ofClass_def,
    Bundle.firstChernClass_pullback_coe, ContinuousMap.ofClass_eq_self]

end TauCeti.SmoothTwoForm

end
