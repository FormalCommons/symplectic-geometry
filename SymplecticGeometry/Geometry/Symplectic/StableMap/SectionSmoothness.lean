/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Pullback

/-!
# Smoothness of sections along a map on the normalization of a nodal curve

Let `C : ι → Type*` be the components of the normalization `Σ i, C i` of a nodal curve, read as
real surfaces, and let `u₀ : (Σ i, C i) → M` be a map to a manifold. A section along `u₀` is a
family `s z : T_z C →L[ℝ] T_{u₀ z} M` of real-linear maps.
`SymplecticGeometry.StableMap.IsRegularAt` calls such a section smooth on the component `C i`
when the map of total spaces
`v ↦ (u₀ ⟨i, v.proj⟩, s ⟨i, v.proj⟩ v.snd)` from `TC i` to `TM` is smooth.

This file shows that, when `u₀` is smooth on `C i`, this is the usual smoothness of `s` on `C i`
as a section of the bundle `Hom(TC i, u₀^* TM)` of linear maps from the tangent bundle of `C i`
to the pull-back of `TM` along `u₀`
(`SymplecticGeometry.StableMap.contMDiff_hom_section_iff_contMDiff_totalSpace`). It is the case of
the tangent bundles of the general statement
`Bundle.Pullback.contMDiff_hom_section_iff_totalSpace`
(`SymplecticGeometry.Geometry.Manifold.VectorBundle.Pullback`), which follows from Tau Ceti's
`TauCeti.contMDiff_hom_bundle_iff` and `Bundle.Pullback.contMDiffAt_iff`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 3.1, where the linearized operator acts on smooth sections of `Λ^{0,1} ⊗ u^* TM`.
-/

public section

open Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace StableMap

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)]

/-- Let `u₀ : (Σ i, C i) → M` be smooth on the component `C i`, and let
`s z : T_z C →L[ℝ] T_{u₀ z} M` be a section along `u₀`. Then `s` is a smooth section on `C i` of
the bundle of linear maps from `TC i` to the pull-back of `TM` along `u₀` exactly when the map of
total spaces `v ↦ (u₀ ⟨i, v.proj⟩, s ⟨i, v.proj⟩ v.snd)` from `TC i` to `TM` is smooth, which is
how `SymplecticGeometry.StableMap.IsRegularAt` reads the smoothness of `s`. -/
theorem contMDiff_hom_section_iff_contMDiff_totalSpace {u₀ : (Σ i, C i) → M} {i : ι}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩)
    (s : ∀ z : Σ i, C i, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u₀ z)) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] E')) ∞
        (fun y : C i ↦ TotalSpace.mk' (ℂ →L[ℝ] E')
          (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ]
            (⇑(ContinuousMap.mk (fun y ↦ u₀ ⟨i, y⟩) hu.continuous) *ᵖ (TangentSpace I)) y)
          y (s ⟨i, y⟩)) ↔
      ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞ fun v : TangentBundle 𝓘(ℝ, ℂ) (C i) ↦
        (⟨u₀ ⟨i, v.proj⟩, s ⟨i, v.proj⟩ v.snd⟩ : TangentBundle I M) :=
  Bundle.Pullback.contMDiff_hom_section_iff_totalSpace (V := TangentSpace 𝓘(ℝ, ℂ))
    (W := TangentSpace I) (ContinuousMap.mk (fun y ↦ u₀ ⟨i, y⟩) hu.continuous) hu
    (fun y ↦ s ⟨i, y⟩)

end StableMap

end SymplecticGeometry

end
