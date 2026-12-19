/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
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

It also shows that this smoothness is carried along an isomorphism of nodal curves
`e : TauCeti.NodalGluing.Iso 𝓘(ℂ) ∞ d d'`: if `s` is a section along `v : (Σ j, C' j) → M` that
is smooth on every component, then `z ↦ s (e z) ∘ de_z`, a section along `v ∘ e`, is smooth on
every component (`SymplecticGeometry.StableMap.contMDiff_totalSpace_comp_iso`). Since `e` may
send one component `C i` into several components `C' j`, this applies
`TauCeti.contMDiff_comp_mfderiv_into_sigma` (`SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma`),
which handles a smooth map into a disjoint union, to the restriction of `e` to `C i`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 3.1, where the linearized operator acts on smooth sections of `Λ^{0,1} ⊗ u^* TM`.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.5: an isomorphism of the domain curves
  acts on the smooth sections along the map.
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

variable {ι' Flag Flag' : Type*} {C' : ι' → Type*} [∀ j, TopologicalSpace (C' j)]
  [∀ j, ChartedSpace ℂ (C' j)] [∀ j, IsManifold 𝓘(ℂ) ∞ (C' j)]
  {d : TauCeti.NodalGluing.FlagPairData ι Flag C}
  {d' : TauCeti.NodalGluing.FlagPairData ι' Flag' C'}

/-- **Smooth sections along a map under an isomorphism of nodal curves.** Let
`e : Σ i, C i ≃ Σ j, C' j` be an isomorphism of nodal curves, let `v : (Σ j, C' j) → M` be a map
and `u₀ = v ∘ e`, and let `s w : T_w C' →L[ℝ] T_{v w} M` be a section along `v`. If `s` is smooth
on every component `C' j`, in the sense of `SymplecticGeometry.StableMap.IsRegularAt`, then the
section `z ↦ s (e z) ∘ de_z` along `u₀` is smooth on every component `C i` in the same sense.

Applied to `e.symm`, it gives the converse. -/
theorem contMDiff_totalSpace_comp_iso (e : TauCeti.NodalGluing.Iso 𝓘(ℂ) ∞ d d')
    {v : (Σ j, C' j) → M} {u₀ : (Σ i, C i) → M} (huv : ∀ z, u₀ z = v (e z))
    (s : ∀ w : Σ j, C' j, TangentSpace 𝓘(ℝ, ℂ) w.2 →L[ℝ] TangentSpace I (v w))
    (hs : ∀ j, ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞ fun p : TangentBundle 𝓘(ℝ, ℂ) (C' j) ↦
      (⟨v ⟨j, p.proj⟩, s ⟨j, p.proj⟩ p.snd⟩ : TangentBundle I M)) (i : ι) :
    ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞ fun p : TangentBundle 𝓘(ℝ, ℂ) (C i) ↦
      (⟨u₀ ⟨i, p.proj⟩, s (e ⟨i, p.proj⟩) (e.realMFDeriv ⟨i, p.proj⟩ p.snd)⟩ :
        TangentBundle I M) := by
  obtain rfl : u₀ = v ∘ e := funext huv
  have he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e := by
    simpa using (e.toDiffeomorph.restrictScalars' ℝ).contMDiff
  simp only [TauCeti.NodalGluing.Iso.realMFDeriv_def, TauCeti.mfderiv_sigma]
  exact TauCeti.contMDiff_comp_mfderiv_into_sigma (he.comp (TauCeti.contMDiff_sigmaMk i))
    (Φ := fun w : TangentBundle 𝓘(ℝ, ℂ) (Σ j, C' j) ↦
      (⟨v w.proj, s w.proj w.snd⟩ : TangentBundle I M)) hs (by simp)

end StableMap

end SymplecticGeometry

end
