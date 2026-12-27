/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ChernNumber.ClutchingNumber
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Clutching
import SymplecticGeometry.Topology.ContinuousMap.Defs
import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.EulerClass

/-!
# First Chern numbers over the Riemann sphere and clutching numbers

Tau Ceti's standard sphere `TauCeti.riemannSphereSquare : Ω^ (Fin 2) (OnePoint ℂ) ∞` induces,
through the collapse of the square, a map `GenLoop.toSphere riemannSphereSquare : S² → OnePoint ℂ`.
This file shows that it has degree `1` from the orientation `cubeToSphereOrientation` of `S²` to
the complex orientation `TauCeti.complexHomologicalOrientation (OnePoint ℂ)`, and deduces that for
a map `v : OnePoint ℂ → X` and a complex vector bundle `E` over `X`, the first Chern number of
`v* E` over the Riemann sphere, with its complex orientation, is Tau Ceti's clutching number of
`E` on the sphere `v_*[riemannSphereSquare] ∈ π₂(X, v ∞)`.

The degree is found without computing any homology: both sides of the formula of
`SymplecticGeometry.Bundle.chernNumber_pullback` are known for the holomorphic tangent bundle `T`
of `OnePoint ℂ`. Its clutching number on the standard sphere is `2`
(`TauCeti.clutchingNumber_tangentSpace_riemannSphereSquare`), which is the first Chern number of
its pull-back to `S²` (`SymplecticGeometry.Bundle.clutchingNumber_eq_chernNumber`); and its first
Chern number for the complex orientation is its Euler characteristic `2`
(`TauCeti.evalFundamentalClass_lineFirstChernClass_tangentSpace_onePoint`). So the degree times
`2` is `2`.

## Main results

* `SymplecticGeometry.degree_toSphere_riemannSphereSquare`: the map `S² → OnePoint ℂ` of the
  standard sphere has degree `1` for `cubeToSphereOrientation` and the complex orientation.
* `SymplecticGeometry.Bundle.chernNumber_pullback_eq_clutchingNumberHom`: the first Chern number
  of `v* E` over the Riemann sphere is the clutching number of `E` on `v_*[riemannSphereSquare]`.

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (Chern classes of complex vector bundles, and clutching).
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.7.
-/

public section

open Bundle TauCeti OnePoint

open scoped Manifold Topology.Homotopy

namespace SymplecticGeometry

/-- **The standard sphere has degree one.** The map `S² → OnePoint ℂ` that Tau Ceti's standard
sphere `TauCeti.riemannSphereSquare` induces through the collapse of the square has degree `1`
from the orientation `cubeToSphereOrientation` of `S²` to the complex orientation of the Riemann
sphere. -/
theorem degree_toSphere_riemannSphereSquare :
    cubeToSphereOrientation.degree (complexHomologicalOrientation (OnePoint ℂ))
      finrank_euclideanSpace_fin (GenLoop.toSphere riemannSphereSquare) = 1 := by
  have h := clutchingNumber_tangentSpace_riemannSphereSquare
  rw [Bundle.clutchingNumber_eq_chernNumber,
    Bundle.chernNumber_pullback (complexHomologicalOrientation (OnePoint ℂ))
      Complex.finrank_real_complex ℂ (TangentSpace 𝓘(ℂ, ℂ) : OnePoint ℂ → Type),
    ContinuousMap.ofClass_eq_self, Bundle.chernNumber_def,
    firstChernClass_eq_lineFirstChernClass (Module.finrank_self ℂ),
    evalFundamentalClass_lineFirstChernClass_tangentSpace_onePoint] at h
  omega

namespace Bundle

variable {X : Type} [TopologicalSpace X]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)]
  [TopologicalSpace (TotalSpace G E)] [FiberBundle G E] [VectorBundle ℂ G E]

/-- **First Chern numbers over the Riemann sphere are clutching numbers.** For a map
`v : OnePoint ℂ → X` and a complex vector bundle `E` over `X` with finite-dimensional model `G`,
the first Chern number of the pull-back `v* E` over the Riemann sphere, oriented by its complex
structure, is Tau Ceti's clutching number of `E` on the sphere `v_*[riemannSphereSquare]` of
`π₂(X, v ∞)`. -/
theorem chernNumber_pullback_eq_clutchingNumberHom (v : C(OnePoint ℂ, X)) :
    chernNumber (complexHomologicalOrientation (OnePoint ℂ)) Complex.finrank_real_complex G
        (⇑v *ᵖ E) =
      clutchingNumberHom G E (v ∞)
        (Additive.ofMul (HomotopyGroup.map v rfl ⟦riemannSphereSquare⟧)) := by
  rw [HomotopyGroup.map_mk, clutchingNumberHom_apply_mk, clutchingNumber_eq_chernNumber]
  have h := GenLoop.toSphere_map v rfl riemannSphereSquare
  generalize GenLoop.toSphere (GenLoop.map v rfl riemannSphereSquare) = f at h ⊢
  subst h
  -- The pull-back along `v ∘ g` is the pull-back along `g` of the pull-back along `v`.
  rw [chernNumber_congr cubeToSphereOrientation finrank_euclideanSpace_fin (G' := G)
      (E' := ⇑(GenLoop.toSphere riemannSphereSquare) *ᵖ (⇑v *ᵖ E))
      (E := ⇑(v.comp (GenLoop.toSphere riemannSphereSquare)) *ᵖ E)
      (fun _ ↦ ContinuousLinearEquiv.refl ℂ _) ?_,
    chernNumber_pullback (complexHomologicalOrientation (OnePoint ℂ)) Complex.finrank_real_complex,
    ContinuousMap.ofClass_eq_self, degree_toSphere_riemannSphereSquare, one_mul]
  refine Pullback.continuous_iff.2 ⟨Pullback.continuous_proj G E _,
    Pullback.continuous_iff.2 ⟨?_, Pullback.continuous_lift G E _⟩⟩
  exact (GenLoop.toSphere riemannSphereSquare).continuous.comp (Pullback.continuous_proj G E _)

end Bundle

end SymplecticGeometry

end
