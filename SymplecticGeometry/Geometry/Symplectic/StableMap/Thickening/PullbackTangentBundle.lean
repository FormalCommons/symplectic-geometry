/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Datum
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
import SymplecticGeometry.Geometry.Symplectic.StableMap.NormalizationLift
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Smoothness of the pullback along a fixed isomorphism in the point and the target point

Let `c` be a chart of stable curves and `η` a relative form of its family that is smooth and
vanishes near the nodes. For an isomorphism `φ` from a marked curve to the fibre of `c` over `b`,
the pullback `c.pullback η φ (fun _ ↦ q) z` (`SymplecticGeometry.CurveChart.pullback`) is a real
linear map from the tangent space at `z` to that of `M` at `q`. This file shows that it depends
smoothly on the tangent vector and on `q` together.

* `SymplecticGeometry.CurveChart.contMDiff_pullback_tangentBundle`: on each component `X i` of
  the source of `φ`, the map `(v, q) ↦ (q, c.pullback η φ (fun _ ↦ q) z v)` from `TX_i × M` to
  `TM`, with `z` the base point of `v`, is smooth.

Off the flag points the lift of the normalization after `φ` is smooth
(`SymplecticGeometry.CurveChart.contMDiffAt_normalizationLift`), so its differential is smooth
by Mathlib's `ContMDiffAt.mfderiv`. Near each point `η` is the restriction of a smooth section
of `Hom(TY, TM)` over `Y × M` (`NodalCurveFamily.mem_smoothRelativeForms_iff`), and the
composite of such a section with that differential is smooth by Tau Ceti's
`TauCeti.DomainDependentHomSection.contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp`.
Near a flag point the pullback vanishes (`CurveChart.eventually_pullback_eq_zero`). The proof
follows the one in the target point alone,
`SymplecticGeometry.CurveChart.contMDiffOn_continuousLinearMapAt_comp_pullback`.

The perturbations of [Pardon2016], Definitions 9.2.1 and 9.2.3, are such forms: smooth sections
over the universal curve times `M` that vanish near the nodes and the marks.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.1 and 9.2.3.
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold Topology

namespace SymplecticGeometry

open TauCeti TauCeti.NodalGluing

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n r : ℕ}

namespace CurveChart

section TangentBundle

open Bundle

variable {c : CurveChart g n r} {η : c.family.RelativeForms I M}
  {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)]
  [∀ i, IsManifold 𝓘(ℂ) ∞ (X i)] {d : FlagPairData ι Flag X} {m : Marking d (Fin n ⊕ Fin r)}
  {b : c.B}

/-- **The pullback is smooth jointly in the point of the curve and the target point.** Let `η`
be smooth and vanish near the nodes. For an isomorphism `φ` from a marked curve to the fibre over
`b`, on each component `X i` of the curve the map that sends a tangent vector `v` at `z` and a
point `q` of `M` to the value on `v` of the pullback of `η` along `φ` at `⟨i, z⟩`, for the
constant map with value `q`, as a tangent vector at `q`, is smooth from `TX_i × M` to `TM`. -/
theorem contMDiff_pullback_tangentBundle (hη : η ∈ c.family.smoothRelativeForms I M)
    (hη' : η ∈ c.family.relativeFormsVanishingNear I M c.family.nodes)
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (i : ι) :
    ContMDiff (𝓘(ℝ, ℂ).tangent.prod I) I.tangent ∞
      fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦
        (⟨p.2, c.pullback η φ (fun _ ↦ p.2) ⟨i, p.1.proj⟩ p.1.snd⟩ : TangentBundle I M) := by
  rintro ⟨v₀, q₀⟩
  have hproj : Continuous fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ p.1.proj :=
    (FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℝ, ℂ))).comp continuous_fst
  by_cases hz : φ ⟨i, v₀.proj⟩ ∈ flagPointSet (c.fibre b).data
  · -- Near a flag point the pullback vanishes, since `η` vanishes near the nodes.
    have hN : (c.fibreHomeomorph b (Quotient.mk _ (φ ⟨i, v₀.proj⟩)) : c.X) ∈
        c.family.nodes :=
      (c.fibreHomeomorph_mk_mem_nodes_iff b _).2 hz
    have h0 := CurveChart.eventually_pullback_eq_zero (c := c)
      (η := η) (φ := φ)
      (NodalCurveFamily.eventually_nhds_of_mem_relativeFormsVanishingNear
        hη' hN)
    have hc : Continuous fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ (⟨i, p.1.proj⟩ : Σ i, X i) :=
      continuous_sigmaMk.comp hproj
    refine ((contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_snd).contMDiffAt
      |>.congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.preimage_mem_nhds h0] with p hp
    simp only [Function.comp_apply, zeroSection]
    rw [hp, LinearMap.zero_apply]
  -- Off the flag points, the lift `L` of the normalization after `φ` is smooth, and so is its
  -- differential in tangent coordinates.
  set z₀ := v₀.proj
  set L : X i → c.Y := fun z ↦ c.normalizationLift b (φ ⟨i, z⟩)
  have hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : X i ↦ φ ⟨i, z⟩ :=
    φ.contMDiff_real.comp (contMDiff_sigmaMk i)
  have hL : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞ L z₀ :=
    (c.contMDiffAt_normalizationLift b hz).comp z₀ (hφ z₀)
  have hDL := ContMDiffAt.mfderiv (m := ∞) (n := ∞) (fun _ : X i ↦ L) id
    (hL.comp (z₀, z₀) contMDiffAt_snd) contMDiffAt_id (by simp)
  set T := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀
  -- Near `(L z₀, q₀)` the perturbation is the restriction of a smooth section `A`.
  obtain ⟨A, hA⟩ :=
    NodalCurveFamily.mem_smoothRelativeForms_iff.mp
      (hη)
      (L z₀, q₀)
  have hpr : ContMDiffAt (𝓘(ℝ, ℂ).tangent.prod I) 𝓘(ℝ, ℂ) ∞
      (fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ p.1.proj) (v₀, q₀) :=
    (contMDiff_proj (TangentSpace 𝓘(ℝ, ℂ))).contMDiffAt.comp _ contMDiffAt_fst
  have hR := DomainDependentHomSection.contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp A
    (IQ := 𝓘(ℝ, ℂ)) (zf := fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ p.1.proj) (q₀ := q₀)
    (b := fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ (L p.1.proj, p.2))
    (D := fun p ↦ mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) L p.1.proj)
    ((hL.comp _ hpr).prodMk contMDiffAt_snd) (hDL.comp _ hpr) (mem_chart_source H q₀)
  -- The coordinate of the tangent vector in the trivialization at `z₀`.
  have hv : ContMDiffAt (𝓘(ℝ, ℂ).tangent.prod I) 𝓘(ℝ, ℂ) ∞
      (fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ (T p.1).2) (v₀, q₀) :=
    contMDiffAt_snd.comp _
      ((T.contMDiffAt FiberBundle.mem_trivializationAt_proj_source).comp _ contMDiffAt_fst)
  refine contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_snd, (hR.clm_apply hv).congr_of_eventuallyEq ?_⟩
  have hLc : ContinuousAt (fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ (L p.1.proj, p.2))
      (v₀, q₀) :=
    (ContMDiffAt.comp (g := L) _ hL hpr).continuousAt.prodMk continuousAt_snd
  have hflag : IsOpen ((fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ φ ⟨i, p.1.proj⟩) ⁻¹'
      (flagPointSet (c.fibre b).data)ᶜ) :=
    (complFlagPointSet (c.fibre b).data).isOpen.preimage
      (hφ.continuous.comp hproj)
  have hT : IsOpen ((fun p : TangentBundle 𝓘(ℝ, ℂ) (X i) × M ↦ p.1.proj) ⁻¹' T.baseSet) :=
    T.open_baseSet.preimage hproj
  filter_upwards [hLc.preimage_mem_nhds hA, hflag.mem_nhds hz,
    hT.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' z₀),
    continuousAt_snd.preimage_mem_nhds ((chartAt H q₀).open_source.mem_nhds
      (mem_chart_source H q₀))] with ⟨v, q⟩ hy hzv hTv hq
  -- The differential of `L` at `z`, on the vector read back from the trivialization at `z₀`.
  have hvec : (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) L v.proj ∘L
      T.symmL ℝ v.proj) ((T v).2) =
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) L v.proj v.snd := by
    rw [ContinuousLinearMap.comp_apply, ← T.continuousLinearMapAt_apply_of_mem (R := ℝ) hTv,
      T.symmL_continuousLinearMapAt hTv]
  -- The vertical differential of the lift after `φ` is the differential of `L`.
  have hV : (c.verticalDeriv b (φ ⟨i, v.proj⟩)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ ⟨i, v.proj⟩ v.snd) :
        TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (L v.proj)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) L v.proj v.snd := by
    rw [c.coe_verticalDeriv_mfderiv_apply b (φ.mdifferentiableAt_real _) hzv v.snd,
      mfderiv_sigma]
    -- `L` is the composite `(normalizationLift b ∘ φ) ∘ Sigma.mk i`, by its definition.
    rfl
  have hq' : q ∈ (trivializationAt F (TangentSpace I) q₀).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hq']
  exact congrArg _ ((CurveChart.pullback_apply ..).trans
    ((hy _).trans (congrArg _ (hV.trans hvec.symm))))

end TangentBundle

end CurveChart

end SymplecticGeometry

end
