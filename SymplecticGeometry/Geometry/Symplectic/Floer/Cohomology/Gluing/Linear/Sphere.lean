/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted
public import SymplecticGeometry.Geometry.Symplectic.Manifold.FirstChernClass
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.RiemannSphere
import SymplecticGeometry.Geometry.Symplectic.Manifold.SphereChernNumber
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Fredholm
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SphereIndex

/-!
# The index of the elliptic part on a sphere of a thickened Floer trajectory

Let `x` be a thickened Floer trajectory and `a` a sphere of its domain. The elliptic part of the
weighted realization of the linearization on `a`, `ThickenedTrajectory.sphereSobolevSuccL`, is the
realization `W^{k+1,r} → W^{k,r}` of a smooth real Cauchy–Riemann operator on the complex bundle
`f^*(TM, J_a)` over the Riemann sphere, where `f` is the map of `a` and `J_a` the almost complex
structure of the flow line at the point where `a` is attached. This file computes its index by
the Riemann–Roch theorem: it is `dim M + 2 c₁(A_a)`, with `c₁(A_a)` the first Chern number of
`(TM, J_a)` on the class of the sphere with its complex orientation.

## Main results

* `ThickenedTrajectory.index_sphereSobolevSuccL`: for `1 < r < ∞` and every order `k`, the index
  of `sphereSobolevSuccL hf 𝒜 r k` is
  `finrank ℝ E - 2 * hω.isNondegenerate.chernHomologyHom G (sphericalClass (x.sphereMap ha))`.

## Signs

The spherical class `sphericalClass (x.sphereMap ha)` is the class of the sphere for the complex
orientation of `OnePoint ℂ`, but the Chern homomorphism `chernHomologyHom` is minus Tau Ceti's
first Chern number on Hurewicz classes (`IsNondegenerate.chernHomologyHom_hurewiczIntHom`). So
the first Chern number `c₁(A_a)` of `(TM, J_a)` on the sphere is
`-chernHomologyHom G (sphericalClass (x.sphereMap ha))`
(`TauCeti.SmoothTwoForm.IsNondegenerate.chernHomologyHom_sphericalClass`, applied to `J_a`, which
`ω` tames), and the formula `dim M + 2 c₁(A_a)` reads `finrank ℝ E - 2 * chernHomologyHom …`.

## Proof

Tau Ceti's Riemann–Roch theorem over a surface of Euler characteristic two,
`TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_eq_two_mul_finrank_add_of_eulerChar_eq_two`,
gives the index of the realization from `W^{1,r}` as `2 finrank ℂ G + 2 c₁`, with `c₁` the
first Chern number of the bundle for the complex orientation of `OnePoint ℂ`, whose Euler
characteristic is `2` (`TauCeti.eulerChar_onePoint`). The realization from `W^{k+1,r}` has the
same index (`TauCeti.IsRealCauchyRiemannOperator.index_sobolevSuccL`), and
`finrank ℝ E = 2 finrank ℂ G`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  Theorem C.1.10 (the Riemann–Roch theorem).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10.
-/

public section

open Set TauCeti
open scoped ENNReal Manifold

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

open scoped ContDiff

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  {a : x.domain.V} {ha : a ∉ range x.domain.cylinders}
  {f : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯} (hf : ∀ y, f y = x.u (x.domain.spherePoint ha y))
  (𝒜 : FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure f).Fiber)
  {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- **The index of the elliptic part on a sphere**, by the Riemann–Roch theorem. For a sphere `a`
of the domain of `x`, `1 < r < ∞` and every order `k`, the realization
`sphereSobolevSuccL hf 𝒜 r k : W^{k+1,r} → W^{k,r}` of the linearized Cauchy–Riemann operator on
`a` has index `dim M + 2 c₁(A_a)`, where `c₁(A_a)` is the first Chern number of `(TM, J)` on the
sphere `x.sphereMap ha` with the complex orientation of the Riemann sphere.

The statement writes `c₁(A_a)` as `-chernHomologyHom G (sphericalClass (x.sphereMap ha))`: the
spherical class is the class of the sphere for the complex orientation, and on Hurewicz classes
the Chern homomorphism of `ω` is minus Tau Ceti's first Chern number
(`IsNondegenerate.chernHomologyHom_sphericalClass`). -/
theorem index_sphereSobolevSuccL (hr : 1 < r) (hrt : r ≠ ⊤) (k : ℕ) :
    ((sphereSobolevSuccL hf 𝒜 r k).index : ℤ) = Module.finrank ℝ E -
      2 * hω.isNondegenerate.chernHomologyHom G (sphericalClass (x.sphereMap ha) : _) := by
  -- The sphere `x.sphereMap ha` and the smooth map `f` are the same map, so the bundles that
  -- they pull back have the same first Chern class (`firstChernClass_pullback`).
  have hc : Bundle.chernNumber (complexHomologicalOrientation (OnePoint ℂ))
      Complex.finrank_real_complex G
        ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure
            (x.sphereMap ha)).Fiber =
      Bundle.chernNumber (complexHomologicalOrientation (OnePoint ℂ))
        Complex.finrank_real_complex G
        ((σ.J ((x.flowLine (x.domain.attachedIndex a)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a)).1)).pullbackComplexStructure
            f).Fiber := by
    have hf' : ContinuousMap.ofClass (x.sphereMap ha) = ContinuousMap.ofClass f :=
      ContinuousMap.ext fun y ↦ by
        rw [ContinuousMap.coe_ofClass, ContinuousMap.coe_ofClass, PreTrajectory.sphereMap_apply,
          hf]
    rw [Bundle.chernNumber_def, Bundle.chernNumber_def,
      SmoothAlmostComplexStructure.pullbackComplexStructure_def,
      SmoothAlmostComplexStructure.pullbackComplexStructure_def,
      Bundle.ContinuousComplexStructure.firstChernClass_pullback,
      Bundle.ContinuousComplexStructure.firstChernClass_pullback, hf']
  have hχ : eulerChar (OnePoint ℂ) = 2 := by
    rw [eulerChar_onePoint, Complex.finrank_real_complex]
    norm_num
  rw [sphereSobolevSuccL_def, IsRealCauchyRiemannOperator.index_sobolevSuccL 𝒜 _ _ hr hrt,
    IsRealCauchyRiemannOperator.index_sobolevL_eq_two_mul_finrank_add_of_eulerChar_eq_two 𝒜 _ _
      hχ hr hrt, hω.isNondegenerate.chernHomologyHom_sphericalClass G (σ.tames _), hc,
    Bundle.chernNumber_def, (Fact.out : Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  push_cast
  ring

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
