/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
public import TauCeti.Geometry.Manifold.Complex.Orientation
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorField.Constant
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma

/-!
# Smoothness of sections along a map on the normalization of a nodal curve

Let `C : ι → Type*` be the components of the normalization `Σ i, C i` of a nodal curve, read as
real surfaces, and let `u₀ : (Σ i, C i) → M` be a map to a manifold. A section along `u₀` is a
family `s z : T_z C →L[ℝ] T_{u₀ z} M` of real-linear maps.
`SymplecticGeometry.StableMap.IsRegularAt` calls such a section smooth on the component `C i`
when the map of total spaces
`v ↦ (u₀ ⟨i, v.proj⟩, s ⟨i, v.proj⟩ v.snd)` from `TC i` to `TM` is smooth. When `u₀` is smooth
on `C i`, this is the usual smoothness of `s` on `C i` as a section of the bundle
`Hom(TC i, u₀^* TM)`: apply `Bundle.Pullback.contMDiff_hom_section_iff_totalSpace`
(`SymplecticGeometry.Geometry.Manifold.VectorBundle.Pullback`) to the tangent bundles and to the
restriction of `u₀` to `C i`.

This file shows that this smoothness is carried along an isomorphism of nodal curves
`e : TauCeti.NodalGluing.Iso 𝓘(ℂ) ∞ d d'`: if `s` is a section along `v : (Σ j, C' j) → M` that
is smooth on every component, then `z ↦ s (e z) ∘ de_z`, a section along `v ∘ e`, is smooth on
every component (`SymplecticGeometry.StableMap.contMDiff_totalSpace_comp_iso`). Since `e` may
send one component `C i` into several components `C' j`, this applies
`TauCeti.contMDiff_comp_mfderiv_into_sigma` (`SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma`),
which handles a smooth map into a disjoint union, to the restriction of `e` to `C i`.

It also reads such a section in coordinates. If `f` is a map from a finite-dimensional normed
space into the normalization, smooth on an open set `U`, and `Φ₀` is a trivialization in the
atlas of `TM`, then `w ↦ Φ₀_{u₀ (f w)} ∘ s (f w) ∘ df_w` is smooth on the part of `U` where
`u₀ ∘ f` stays in the base set of `Φ₀`
(`SymplecticGeometry.StableMap.contMDiffOn_continuousLinearMapAt_comp_mfderiv`). This applies
`TauCeti.contMDiffOn_comp_mfderiv_into_sigma` to `f`, restricts the resulting map of total spaces
to the constant vector fields of the normed space, and reads it in `Φ₀`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 3.1, where the linearized operator acts on smooth sections of `Λ^{0,1} ⊗ u^* TM`.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.5: an isomorphism of the domain curves
  acts on the smooth sections along the map.
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace StableMap

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)]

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
  simp only [TauCeti.NodalGluing.Iso.realMFDeriv_def, TauCeti.mfderiv_sigma]
  exact TauCeti.contMDiff_comp_mfderiv_into_sigma
    (e.contMDiff_real.comp (TauCeti.contMDiff_sigmaMk i))
    (Φ := fun w : TangentBundle 𝓘(ℝ, ℂ) (Σ j, C' j) ↦
      (⟨v w.proj, s w.proj w.snd⟩ : TangentBundle I M)) hs (by simp)

section Trivialization

variable {F EC HC : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC] {J : ModelWithCorners ℝ EC HC}
  {κ : Type*} {D : κ → Type*} [∀ i, TopologicalSpace (D i)] [∀ i, ChartedSpace HC (D i)]
  [∀ i, IsManifold J 1 (D i)]

/-- **A smooth section along a map, pulled back to an open set of a normed space and read in a
trivialization.** Let `D : κ → Type*` be a family of manifolds, `u : (Σ i, D i) → M` a map, and
`s z : T_z D →L[ℝ] T_{u z} M` a section along `u` that is smooth on every component `D i`, in the
sense that the map of total spaces `v ↦ (u ⟨i, v.proj⟩, s ⟨i, v.proj⟩ v.snd)` from `TD i` to
`TM` is smooth (as in `SymplecticGeometry.StableMap.IsRegularAt`). Let `f` be a map from a
finite-dimensional real normed space `F` to `Σ i, D i` that is smooth on an open set `U`, and
let `Φ₀` be a trivialization in the atlas of the tangent bundle of `M`, such as the one at a
point. Then the family of linear maps `w ↦ Φ₀_{u (f w)} ∘ s (f w) ∘ df_w : F →L[ℝ] E'` is smooth
on the set of `w ∈ U` with `u (f w)` in the base set of `Φ₀`. -/
theorem contMDiffOn_continuousLinearMapAt_comp_mfderiv {U : Set F} (hU : IsOpen U)
    {f : F → Σ i, D i} (hf : ContMDiffOn 𝓘(ℝ, F) J ∞ f U) {u : (Σ i, D i) → M}
    (s : ∀ z : Σ i, D i, TangentSpace J z →L[ℝ] TangentSpace I (u z))
    (hs : ∀ i, ContMDiff J.tangent I.tangent ∞ fun p : TangentBundle J (D i) ↦
      (⟨u ⟨i, p.proj⟩, s ⟨i, p.proj⟩ p.snd⟩ : TangentBundle I M))
    (Φ₀ : Bundle.Trivialization E' (Bundle.TotalSpace.proj : TangentBundle I M → M))
    [MemTrivializationAtlas Φ₀] :
    ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F →L[ℝ] E') ∞
      (fun w : F ↦ (Φ₀.continuousLinearMapAt ℝ (u (f w)) ∘L s (f w) ∘L mfderiv 𝓘(ℝ, F) J f w :
        F →L[ℝ] E'))
      (U ∩ {w | u (f w) ∈ Φ₀.baseSet}) := by
  -- The map of total spaces `(w, ξ) ↦ (u (f w), s (f w) (df_w ξ))` is smooth over `U`.
  have hΘ := TauCeti.contMDiffOn_comp_mfderiv_into_sigma (I := 𝓘(ℝ, F)) hU hf
    (Φ := fun v : TangentBundle J (Σ i, D i) ↦ (⟨u v.proj, s v.proj v.snd⟩ : TangentBundle I M))
    hs le_rfl
  rw [contMDiffOn_iff_contDiffOn]
  refine contDiffOn_clm_apply.2 fun ξ ↦ ?_
  rw [← contMDiffOn_iff_contDiffOn]
  -- Restrict it to the constant vector field `ξ`, and read it in `Φ₀`.
  have h1 := hΘ.comp (TauCeti.contMDiff_tangentBundle_mk_const ξ).contMDiffOn
    (fun w hw ↦ hw.1 : Set.MapsTo _ (U ∩ {w | u (f w) ∈ Φ₀.baseSet}) _)
  have h2 := Φ₀.contMDiffOn.comp h1 fun w hw ↦ Φ₀.mem_source.2 hw.2
  refine (contMDiff_snd.comp_contMDiffOn h2).congr fun w hw ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  exact Φ₀.continuousLinearMapAt_apply_of_mem ℝ hw.2 _

end Trivialization

end StableMap

end SymplecticGeometry

end
