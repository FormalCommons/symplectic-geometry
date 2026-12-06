/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.CoordFrameForm
public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.CoordFrameSystem
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.CoordFrameFormalAdjoint
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Smooth
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.WeakFormalAdjoint
import SymplecticGeometry.Geometry.Manifold.Riemannian.VolumeChart
import TauCeti.Geometry.Manifold.ExtChartAt.Image

/-!
# The chart system on the form built from smooth chart coefficients

Let `M` be a complex manifold with a smooth Riemannian metric and its volume, `Ω ⊆ M` open,
`φ = extChartAt 𝓘(ℝ, E) p`, `U = unitaryCoframeDomain E p`, `b` a complex and `b'` a real basis
of `E`, `w = Complex.basisOneI.smulTower b` the real directions, and `ψ₁`, `ψ₃` weights continuous
on `Ω` and `ψ₂` a weight smooth on `Ω`. Write `T = weakDbar E Ω ψ₁ ψ₂`,
`S = weakDbarOne E Ω ψ₂ ψ₃`, and `a = weakDbarChartCoeff b p b' ψ₂`,
`b₀ = weakDbarChartZeroCoeff b p b' ψ₂` for the coefficients of the chart system of
`Dbar/CoordFrameSystem.lean`.

Given a smooth coefficient vector `g : E → ι → ℂ` with compact support in `φ '' (U ∩ Ω)`, the
smooth `(0,1)`-form `f = SymplecticGeometry.coordFrameForm b p g` of `Dbar/CoordFrameForm.lean`
has readings `g` on the coordinate vectors. This file shows that its class `F` lies in the
domains of `T†` and of `S`, and that the right side `weakDbarChartRhs b p b' ψ₁ (T† F) (S F)'`
of the chart system is, at almost every point `z` of `φ '' (U ∩ Ω)`, the left side
`∑ j, a j z (∂_{w j} g z) + b₀ z (g z)` applied to `g`.

The first component follows from `SymplecticGeometry.adjoint_weakDbar_apply`, which gives
`T† F = e^{ψ₁ - ψ₂} ϑ_{ψ₂} f`, and from
`SymplecticGeometry.fst_sum_weakDbarChartCoeff_add_eq_dbarFormalAdjointFun`; the second from
`SymplecticGeometry.mem_graph_weakDbarOne_ofSmoothForm_delBar`, which gives `S F = ∂̄ f`, and from
`SymplecticGeometry.snd_sum_weakDbarChartCoeff_add_eq_coordFrameReading₂_delBar`. Both identities
hold almost everywhere on `M` and are carried to the chart by
`SymplecticGeometry.ae_restrict_riemannianVolume_iff_forall_ae_restrict_extChartAt_symm`.

## Main results

* `SymplecticGeometry.tsupport_coordFrameForm_subset_unitaryCoframeDomain_inter`: the support of
  `coordFrameForm b p g` lies in `U ∩ Ω`.
* `SymplecticGeometry.exists_ae_eq_coordFrameForm_mem_domain`: `coordFrameForm b p g` represents a
  class of square-integrable `(0,1)`-forms in the domains of `T†` and of `S`.
* `SymplecticGeometry.ae_weakDbarChartRhs_eq_sum_weakDbarChartCoeff_add`: for such a class `F`,
  the right side of the chart system for `T† F` and `S F` is the left side of the system applied
  to `g`, almost everywhere on `φ '' (U ∩ Ω)`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §4.1 and §5.2.
-/

public section

noncomputable section

open Bundle Complex MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ E) (p : M) {g : E → ι → ℂ}
  (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
  (hgs : tsupport g ⊆ (extChartAt 𝓘(ℝ, E) p).target) {Ω : Set M}

/-- If the coefficients `g` are supported in the chart image `φ '' (U ∩ Ω)` of
`U ∩ Ω`, where `φ` is the extended chart at `p` and `U = unitaryCoframeDomain E p`, then the form
`coordFrameForm b p g` is supported in `U ∩ Ω`. -/
theorem tsupport_coordFrameForm_subset_unitaryCoframeDomain_inter
    (hgD : tsupport g ⊆ extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)) :
    tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) (coordFrameForm b p g hg hgc hgs).val ⊆
      unitaryCoframeDomain E p ∩ Ω :=
  (tsupport_coordFrameForm_subset b p hg hgc hgs).trans <| (image_mono hgD).trans
    (mapsTo_extChartAt_symm_image_unitaryCoframeDomain_inter p Ω).image_subset

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

-- An instance rather than `attribute [local instance]`, as in `Dbar/AdjointDomain.lean`.
local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E]
  [BorelSpace E] {ψ₁ ψ₂ ψ₃ : M → ℝ}

/-- Let `Ω` be open, `ψ₁`, `ψ₃` weights continuous on `Ω` and `ψ₂` a weight smooth on `Ω`. If the
smooth coefficients `g` have compact support in `φ '' (U ∩ Ω)`, where `φ` is the extended chart at
`p` and `U = unitaryCoframeDomain E p`, then the form `coordFrameForm b p g` represents a class of
square-integrable `(0,1)`-forms of weight `ψ₂` that lies in the domain of the Hilbert adjoint of
`weakDbar E Ω ψ₁ ψ₂` and in the domain of `weakDbarOne E Ω ψ₂ ψ₃`. -/
theorem exists_ae_eq_coordFrameForm_mem_domain (hΩ : IsOpen Ω) (hψ₁ : ContinuousOn ψ₁ Ω)
    (hψ₂ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ₂ Ω) (hψ₃ : ContinuousOn ψ₃ Ω)
    (hgD : tsupport g ⊆ extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)) :
    ∃ F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
        ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂),
      (∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
        F.val x = WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
          ((coordFrameForm b p g hg hgc hgs).val x)) ∧
      F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain ∧
      F ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain := by
  have hfc := hasCompactSupport_coordFrameForm b p hg hgc hgs
  have hfΩ := (tsupport_coordFrameForm_subset_unitaryCoframeDomain_inter b p hg hgc hgs
    hgD).trans inter_subset_right
  have hfJ := isOfType_coordFrameForm b p hg hgc hgs
  have hKμ := (weightedRestrict_lt_top_of_isCompact hΩ hψ₂.continuousOn hfc hfΩ
    (μ := riemannianVolume 𝓘(ℝ, E) M)).ne
  have hF : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
      ComplexL2Form.ofSmoothForm (k := 0 + 1) _ hfc hKμ
        (fun _ ↦ image_eq_zero_of_notMem_tsupport) x =
        WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
          ((coordFrameForm b p g hg hgc hgs).val x) :=
    ComplexL2Form.coeFn_ofSmoothForm hfc hKμ _
  exact ⟨⟨_, ComplexL2Form.ofSmoothForm_mem_ofType (p := 0) (q := 1) _ _ _ hfJ⟩, hF,
    mem_domain_adjoint_weakDbar hΩ hψ₁ hψ₂ hfc hfΩ hF,
    mem_domain_weakDbarOne_of_isOfType hΩ (hψ₂.continuousOn.aemeasurable hΩ.measurableSet) hψ₃
      hF hfJ hfc hfΩ⟩

variable [LinearOrder ι] [LocallyFiniteOrderBot ι] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  (b' : Module.Basis ι' ℝ E)

/-- **The chart system on the form built from smooth chart coefficients.** Let `Ω` be open,
`ψ₁`, `ψ₃` weights continuous on `Ω` and `ψ₂` a weight smooth on `Ω`, `φ` the extended chart at
`p` and `U = unitaryCoframeDomain E p`. Let `g : E → ι → ℂ` be smooth with compact support in
`φ '' (U ∩ Ω)`, and `F` a class of square-integrable `(0,1)`-forms of weight `ψ₂` represented by
`coordFrameForm b p g` and lying in the domains of the Hilbert adjoint `T†` of
`T = weakDbar E Ω ψ₁ ψ₂` and of `S = weakDbarOne E Ω ψ₂ ψ₃`. Then for almost every `z` in
`φ '' (U ∩ Ω)`, for the Haar measure of `b'`,
`weakDbarChartRhs b p b' ψ₁ (T† F) (S F)' z = ∑ j, a j z (∂_{w j} g z) + b₀ z (g z)`, where
`(S F)'` is a representative of `S F`, `w = Complex.basisOneI.smulTower b`,
`a = weakDbarChartCoeff b p b' ψ₂` and `b₀ = weakDbarChartZeroCoeff b p b' ψ₂`. -/
theorem ae_weakDbarChartRhs_eq_sum_weakDbarChartCoeff_add (hΩ : IsOpen Ω)
    (hψ₁ : ContinuousOn ψ₁ Ω) (hψ₂ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ₂ Ω) (hψ₃ : ContinuousOn ψ₃ Ω)
    (hgD : tsupport g ⊆ extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω))
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)}
    (hF : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
      F.val x = WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x
        ((coordFrameForm b p g hg hgc hgs).val x))
    (hFT : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain)
    (hFS : F ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain) :
    ∀ᵐ z ∂b'.addHaar, z ∈ extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω) →
      weakDbarChartRhs b p b' ψ₁
          ((LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hFT⟩ :
            Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₁)))
          (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x).symm
            ((weakDbarOne E Ω ψ₂ ψ₃ ⟨F, hFS⟩).val x)) z =
        ∑ j, weakDbarChartCoeff b p b' ψ₂ j z (fderiv ℝ g z (Complex.basisOneI.smulTower b j)) +
          weakDbarChartZeroCoeff b p b' ψ₂ z (g z) := by
  set S' := (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω
  set f := coordFrameForm b p g hg hgc hgs
  have hfc := hasCompactSupport_coordFrameForm b p hg hgc hgs
  have hfU := tsupport_coordFrameForm_subset_unitaryCoframeDomain_inter b p hg hgc hgs hgD
  have hfΩ := hfU.trans inter_subset_right
  have hfJ := isOfType_coordFrameForm b p hg hgc hgs
  have hS'm : MeasurableSet S' := (isOpen_extChartAt_target_inter_preimage hΩ p).measurableSet
  have hDS : extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω) ⊆ S' :=
    image_extChartAt_unitaryCoframeDomain_inter_subset_target_inter_preimage p Ω
  -- A property of almost every point of `Ω` holds at `φ.symm y`, `φ` the chart, for almost every
  -- `y ∈ S'`.
  have hchart {ψ : M → ℝ} (hψ : ContinuousOn ψ Ω) {P : M → Prop}
      (h : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ, P x) :
      ∀ᵐ y ∂b'.addHaar, y ∈ S' → P ((extChartAt 𝓘(ℝ, E) p).symm y) :=
    (ae_restrict_iff' hS'm).1
      ((ae_restrict_riemannianVolume_iff_forall_ae_restrict_extChartAt_symm (I := 𝓘(ℝ, E))
        b'.addHaar hΩ).1 ((ae_weightedRestrict_iff (hψ.aemeasurable hΩ.measurableSet)).1 h) p)
  -- `T† F` is the class of `e^{ψ₁ - ψ₂} ϑ_{ψ₂} f`.
  have hT : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₁,
      ((LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hFT⟩ :
        Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₁)) x) =
        (Real.exp (ψ₁ x - ψ₂ x) : ℂ) *
          (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFormalAdjointFun ψ₂ f x := by
    rw [adjoint_weakDbar_apply hΩ hψ₁ hψ₂ hfc hfΩ hF]
    exact (memLp_exp_sub_mul_dbarFormalAdjointFun hΩ hψ₁ hψ₂ hfc hfΩ).coeFn_toLp
  -- `S F` is the class of `∂̄ f`.
  have hKμ := (weightedRestrict_lt_top_of_isCompact hΩ hψ₃ hfc hfΩ
    (μ := riemannianVolume 𝓘(ℝ, E) M)).ne
  have hS : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₃,
      (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x).symm
        ((weakDbarOne E Ω ψ₂ ψ₃ ⟨F, hFS⟩).val x) =
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar f).val x := by
    rw [← (LinearPMap.image_iff hFS).2 (mem_graph_weakDbarOne_ofSmoothForm_delBar hΩ
      (hψ₂.continuousOn.aemeasurable hΩ.measurableSet)
      (hψ₃.aemeasurable hΩ.measurableSet) hF hfJ hfc hKμ)]
    exact ComplexL2Form.coeFn_symm_ofSmoothForm hfc hKμ _
  filter_upwards [hchart hψ₁ hT, hchart hψ₃ hS] with z hzT hzS hzD
  have hzt : z ∈ (extChartAt 𝓘(ℝ, E) p).target := (hDS hzD).1
  -- Near `z`, the readings of `f` are `g`.
  have hGg : RoughForm.coordFrameReading b p f.val =ᶠ[𝓝 z] g :=
    Filter.eventually_of_mem ((isOpen_extChartAt_target p).mem_nhds hzt) fun y hy ↦
      coordFrameReading_coordFrameForm b p hg hgc hgs hy
  rw [← hGg.fderiv_eq, ← hGg.eq_of_nhds]
  refine Prod.ext ?_ ?_
  · rw [fst_sum_weakDbarChartCoeff_add_eq_dbarFormalAdjointFun b p b' hΩ hψ₂ hfJ hfU hzD,
      fst_weakDbarChartRhs, hzT (hDS hzD)]
    have he (x : M) : (Real.exp (ψ₁ x - ψ₂ x) : ℂ) * Real.exp (-ψ₁ x) = Real.exp (-ψ₂ x) := by
      rw [← ofReal_mul, ← Real.exp_add]
      ring_nf
    congr 1
    rw [mul_right_comm, he, mul_comm]
  · rw [snd_weakDbarChartRhs, snd_sum_weakDbarChartCoeff_add_eq_coordFrameReading₂_delBar b p b'
      ψ₂ f hzt]
    ext i l
    rw [RoughForm.coordFrameReading₂_apply_eq_apply_mfderivWithin,
      RoughForm.coordFrameReading₂_apply_eq_apply_mfderivWithin]
    rw [hzS (hDS hzD)]

end SymplecticGeometry

end
