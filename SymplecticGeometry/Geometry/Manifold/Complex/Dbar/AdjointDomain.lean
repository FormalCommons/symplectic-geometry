/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.UnitaryCoframe
public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weak
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import SymplecticGeometry.Geometry.Manifold.Riemannian.VolumeChart
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic

/-!
# The adjoint of the weak `∂̄` on rough forms, against test functions

Let `M` be a complex manifold with a smooth Riemannian metric and its volume `μ`, `Ω ⊆ M` open,
`ψ₁` and `ψ₂` weights continuous on `Ω`, and `T = SymplecticGeometry.weakDbar E Ω ψ₁ ψ₂` the weak
`∂̄` from functions of weight `ψ₁` to `(0,1)`-forms of weight `ψ₂`. For a square-integrable
`(0,1)`-form `F` in the domain of the Hilbert adjoint `T†`, this file writes the identity
`⟪T† F, g⟫ = ⟪F, ∂̄g⟫` for smooth test functions `g` with compact support in `Ω` as an identity
of integrals over `Ω` against `μ`, and then reads it in a chart. No regularity of `F` is used,
and neither is a boundary condition that the domain of `T†` may encode: only the interior
identity is stated. For smooth compactly supported `F`, the file `Dbar/WeakFormalAdjoint.lean`
computes `T† F` itself (`SymplecticGeometry.adjoint_weakDbar_apply`).

A smooth `g` with compact support in `Ω` is in the domain of `T`, with `T g` the class of the
classical `∂̄g` (`SymplecticGeometry.mem_graph_weakDbar_ofSmoothForm_delBar`), so Mathlib's
`LinearPMap.adjoint_isFormalAdjoint` gives `⟪T† F, g⟫ = ⟪F, T g⟫`; both weighted inner products
are integrals over `Ω` (`SymplecticGeometry.integral_weightedRestrict`).

In the extended chart `φ = extChartAt 𝓘(ℝ, E) x` at any point `x`, write
`D = φ.target ∩ φ.symm ⁻¹' Ω`. A smooth `θ : E → ℂ` with compact support in `D` is `g ∘ φ.symm`
on `φ.target` for a smooth `g` with compact support in `Ω` (Tau Ceti's
`TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq`), and both integrals over `Ω` become
integrals over `D` for the Haar measure of a real basis of `E`, with the Riemannian Jacobian of
`φ.symm` as density (`TauCeti.setIntegral_riemannianVolume_eq_setIntegral_extChartAt_symm`).
The `∂̄` that appears there is that of `θ ∘ φ` at points of the chart's source.

To read it through `θ` itself, take `p : M`, `U = unitaryCoframeDomain E p`, the cut-off unitary
coframe `ω j = unitaryCoframeCutoffForm b p j` of `Dbar/UnitaryCoframe.lean` for a complex basis
`b` of `E`, and `X j z = unitaryCoframeDualAt b p j z` its dual frame read in the chart `φ` at `p`.
For a smooth `θ` supported in `φ '' (U ∩ Ω)`, the conjugated identity of the first theorem reads
`∫ κ ∑ j conj (∂̄_{X j z} θ) Fⱼ e^{-ψ₂ ∘ φ.symm} = ∫ κ (T† F ∘ φ.symm) conj θ e^{-ψ₁ ∘ φ.symm}`
over `φ '' (U ∩ Ω)`, where `κ` is the Riemannian Jacobian of `φ.symm`,
`Fⱼ z = ⟪ω j, F⟫ (φ.symm z)` and `∂̄_v` is the conjugate Wirtinger derivative in the direction
`v`. Its proof expands `⟪∂̄g, F⟫` in the coframe on `M`
(`SymplecticGeometry.complexAlternatingFormInner_dbarFunction_eq_sum_unitaryCoframeCutoffForm`),
at almost every point of `Ω`, where `F` has type `(0,1)`, before the change of variables
`TauCeti.setIntegral_riemannianVolume_eq_setIntegral_extChartAt_image_inter`, as
`SymplecticGeometry.setIntegral_complexAlternatingFormInner_dbarFunction_mul_exp_eq_extChartAt`
does for smooth forms. So, in the sense of distributions on `φ '' (U ∩ Ω)`, the function
`κ e^{-ψ₁ ∘ φ.symm} (T† F ∘ φ.symm)` is a first-order operator, with the vector fields `X j` as
coefficients, applied to the functions `κ e^{-ψ₂ ∘ φ.symm} Fⱼ`.

## Main results

* `SymplecticGeometry.setIntegral_conj_adjoint_weakDbar_mul_exp`: for `F` in the domain of `T†`
  and `g` smooth with compact support in `Ω`,
  `∫_Ω conj (T† F) g e^{-ψ₁} dμ = ∫_Ω ⟪F, ∂̄g⟫ e^{-ψ₂} dμ`.
* `SymplecticGeometry.setIntegral_riemannianJacobian_smul_conj_adjoint_weakDbar_mul_exp`: the same
  identity in the chart at `x`, for a smooth `θ` with compact support in `D`.
* `SymplecticGeometry.setIntegral_sum_conj_conjWirtingerDeriv_mul_exp_eq_adjoint_weakDbar`: the
  identity in the unitary coframe of the chart at `p`, for a smooth `θ` supported in
  `φ '' (U ∩ Ω)`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §4.1 and §5.2.
-/

public section

noncomputable section

open Bundle Complex ComplexConjugate MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

-- An instance rather than `attribute [local instance]`, as in `Dbar/WeakFormalAdjoint.lean`: with
-- the attribute, elaborating the statements below runs out of heartbeats.
local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace

variable {Ω : Set M} {ψ₁ ψ₂ : M → ℝ}

/-- **The adjoint of the weak `∂̄` against a test function.** Let `Ω` be open, `ψ₁`, `ψ₂`
weights continuous on `Ω`, and `F` a square-integrable `(0,1)`-form of weight `ψ₂` in the domain
of the Hilbert adjoint `T†` of `T = weakDbar E Ω ψ₁ ψ₂`. Then for every smooth `g : M → ℂ` with
compact support inside `Ω`,
`∫_Ω conj (T† F) g e^{-ψ₁} dμ = ∫_Ω ⟪F, ∂̄g⟫ e^{-ψ₂} dμ`,
where `⟪·, ·⟫` is the Hermitian product of `1`-forms given by the metric, conjugate linear in
the first slot. -/
theorem setIntegral_conj_adjoint_weakDbar_mul_exp (hΩ : IsOpen Ω) (hψ₁ : ContinuousOn ψ₁ Ω)
    (hψ₂ : ContinuousOn ψ₂ Ω)
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hF : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain)
    {g : M → ℂ} (hgc : HasCompactSupport g) (hgΩ : tsupport g ⊆ Ω)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) :
    ∫ x in Ω, conj ((LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hF⟩ :
        Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)) x) * g x *
        Real.exp (-ψ₁ x) ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ x in Ω, complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1
          ((WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (F.val x))
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℂ (0 : Fin 1)
            ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction g x)) *
        Real.exp (-ψ₂ x) ∂riemannianVolume 𝓘(ℝ, E) M := by
  have hψ₁m : AEMeasurable ψ₁ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) :=
    hψ₁.aemeasurable hΩ.measurableSet
  have hψ₂m : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω) :=
    hψ₂.aemeasurable hΩ.measurableSet
  obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hgc
  have hgm : MemLp g 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁) :=
    memLp_of_norm_le_of_measure_support_ne_top hg.continuous.aestronglyMeasurable
      (ae_of_all _ hC) (weightedRestrict_lt_top_of_isCompact hΩ hψ₁ hgc hgΩ).ne
      (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx) 2
  have hgμ := (weightedRestrict_lt_top_of_isCompact (μ := riemannianVolume 𝓘(ℝ, E) M) hΩ hψ₂
    hgc hgΩ).ne
  have hgraph := mem_graph_weakDbar_ofSmoothForm_delBar hΩ hψ₁m hψ₂m hgm.coeFn_toLp hgc hg hgμ
  have hu := LinearPMap.mem_domain_of_mem_graph hgraph
  -- The spaces are given explicitly: otherwise unifying them runs out of heartbeats.
  have key := LinearPMap.adjoint_isFormalAdjoint (𝕜 := ℂ)
    (E := Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁))
    (F := ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)) (T := weakDbar E Ω ψ₁ ψ₂)
    (dense_domain_weakDbar hΩ hψ₁ hψ₂) ⟨F, hF⟩ ⟨_, hu⟩
  rw [← (LinearPMap.image_iff hu).2 hgraph, L2.inner_def, integral_weightedRestrict hψ₁m,
    Submodule.coe_inner, LpSection.inner_def, integral_weightedRestrict hψ₂m] at key
  convert key using 1
  · refine integral_congr_ae ?_
    filter_upwards [(ae_weightedRestrict_iff hψ₁m).1 hgm.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, real_smul]
    ring
  · refine integral_congr_ae ?_
    filter_upwards [(ae_weightedRestrict_iff hψ₂m).1
      (ComplexL2Form.coeFn_ofSmoothForm_delBar_ofFunction
        (J := .ofComplexManifold E M) hgc hg hgμ)] with x hx
    have hw : (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
        (ComplexL2Form.ofSmoothForm _ hgc hgμ (fun _ ↦
          SmoothAlmostComplexStructure.delBar_ofFunction_eq_zero_of_notMem_tsupport
            (SmoothAlmostComplexStructure.ofComplexManifold E M) ⟨g, hg⟩) x) =
        ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℂ (0 : Fin 1)
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction g x) :=
      ContinuousAlternatingMap.ext_fin_one fun v ↦ by simpa using hx v
    rw [real_smul, mul_comm, ← hw, ← WithHermitianGram.inner_toWithHermitianGram,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- **The adjoint of the weak `∂̄` against a test function, read in a chart.** Let `Ω` be open,
`ψ₁`, `ψ₂` weights continuous on `Ω`, `F` a square-integrable `(0,1)`-form of weight `ψ₂` in the
domain of the Hilbert adjoint `T†` of `T = weakDbar E Ω ψ₁ ψ₂`, `φ` the extended chart at `x`,
`D = φ.target ∩ φ.symm ⁻¹' Ω`, `b` a real basis of `E` and `κ` the Riemannian Jacobian of
`φ.symm` for `b`. Then for every smooth `θ : E → ℂ` with compact support inside `D`, the
integral over `D` for the Haar measure of `b` of `κ · conj (T† F ∘ φ.symm) θ e^{-ψ₁ ∘ φ.symm}`
equals that of `κ · ⟪F, ∂̄(θ ∘ φ)⟫ e^{-ψ₂}`, the last two factors taken at `φ.symm z`. -/
theorem setIntegral_riemannianJacobian_smul_conj_adjoint_weakDbar_mul_exp {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (hΩ : IsOpen Ω) (hψ₁ : ContinuousOn ψ₁ Ω) (hψ₂ : ContinuousOn ψ₂ Ω)
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hF : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain) (x : M)
    (b : Module.Basis ι ℝ E) {θ : E → ℂ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθD : tsupport θ ⊆ (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω) :
    ∫ z in (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω,
        riemannianJacobian (I := 𝓘(ℝ, E)) b (extChartAt 𝓘(ℝ, E) x).symm z •
          (conj ((LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hF⟩ :
              Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁))
                ((extChartAt 𝓘(ℝ, E) x).symm z)) * θ z *
            Real.exp (-ψ₁ ((extChartAt 𝓘(ℝ, E) x).symm z))) ∂b.addHaar =
      ∫ z in (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω,
        riemannianJacobian (I := 𝓘(ℝ, E)) b (extChartAt 𝓘(ℝ, E) x).symm z •
          (complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x).symm z)) 1
              ((WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1)
                ((extChartAt 𝓘(ℝ, E) x).symm z)).symm (F.val ((extChartAt 𝓘(ℝ, E) x).symm z)))
              (ContinuousAlternatingMap.ofSubsingleton ℝ
                (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x).symm z)) ℂ (0 : Fin 1)
                ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction
                  (θ ∘ extChartAt 𝓘(ℝ, E) x) ((extChartAt 𝓘(ℝ, E) x).symm z))) *
            Real.exp (-ψ₂ ((extChartAt 𝓘(ℝ, E) x).symm z))) ∂b.addHaar := by
  obtain ⟨g, hg, hgc, hgs, hgφ⟩ := Manifold.exists_contMDiff_comp_extChartAt_symm_eq
    (I := 𝓘(ℝ, E)) (c := x) hθ hθc (hθD.trans inter_subset_left)
  -- The support of `g` lies in `Ω` and in the source of the chart.
  have hgS : tsupport g ⊆ Ω ∩ (extChartAt 𝓘(ℝ, E) x).source := fun y hy ↦ by
    obtain ⟨z, hz, hzy⟩ := hgs hy
    rw [← hzy]
    exact ⟨(hθD hz).2, (extChartAt 𝓘(ℝ, E) x).map_target (hθD hz).1⟩
  have hg0 {y : M} (hy : y ∉ (extChartAt 𝓘(ℝ, E) x).source) : y ∉ tsupport g :=
    fun h ↦ hy (hgS h).2
  have h := setIntegral_conj_adjoint_weakDbar_mul_exp hΩ hψ₁ hψ₂ hF hgc
    (hgS.trans inter_subset_left) hg
  rw [setIntegral_riemannianVolume_eq_setIntegral_extChartAt_symm hΩ b x fun y _ hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport (hg0 hy), mul_zero, zero_mul],
    setIntegral_riemannianVolume_eq_setIntegral_extChartAt_symm hΩ b x fun y _ hy ↦ by
      rw [SmoothAlmostComplexStructure.dbarFunction_of_notMem_tsupport _ (hg0 hy),
        ContinuousAlternatingMap.ofSubsingleton_zero, map_zero, zero_mul]] at h
  convert h using 1
  · refine setIntegral_congr_fun (isOpen_extChartAt_target_inter_preimage hΩ x).measurableSet
      fun z hz ↦ ?_
    rw [hgφ z hz.1]
  · refine setIntegral_congr_fun (isOpen_extChartAt_target_inter_preimage hΩ x).measurableSet
      fun z hz ↦ ?_
    -- Near `φ.symm z`, which lies in the open source of the chart `φ`, `g = θ ∘ φ`.
    have hev : θ ∘ extChartAt 𝓘(ℝ, E) x =ᶠ[𝓝 ((extChartAt 𝓘(ℝ, E) x).symm z)] g := by
      filter_upwards [(isOpen_extChartAt_source x).mem_nhds
        ((extChartAt 𝓘(ℝ, E) x).map_target hz.1)] with y hy
      rw [Function.comp_apply, ← hgφ _ ((extChartAt 𝓘(ℝ, E) x).map_source hy),
        (extChartAt 𝓘(ℝ, E) x).left_inv hy]
    rw [SmoothAlmostComplexStructure.dbarFunction_congr_of_eventuallyEq _ hev]

-- The side with `T† F` comes second: with the sides the other way round, elaborating the
-- statement runs out of heartbeats.
/-- **The adjoint of the weak `∂̄` in the unitary coframe of a holomorphic chart.** Let `Ω` be
open, `ψ₁`, `ψ₂` weights continuous on `Ω`, `F` a square-integrable `(0,1)`-form of weight `ψ₂`
in the domain of the Hilbert adjoint `T†` of `T = weakDbar E Ω ψ₁ ψ₂`, `φ` the extended chart at
`p`, `U = unitaryCoframeDomain E p`, `b` a complex basis of `E`, `b'` a real basis of `E` and `κ`
the Riemannian Jacobian of `φ.symm` for `b'`. Then for every smooth `θ : E → ℂ` with support
inside `φ '' (U ∩ Ω)`, the integral over `φ '' (U ∩ Ω)` for the Haar measure of `b'` of
`κ · (∑ j, conj (∂̄_{X j z} θ) Fⱼ) e^{-ψ₂ ∘ φ.symm}` equals that of
`κ · (T† F ∘ φ.symm) conj θ e^{-ψ₁ ∘ φ.symm}`, where `X j z = unitaryCoframeDualAt b p j z`,
`∂̄_v` is the conjugate Wirtinger derivative in the direction `v`, and `Fⱼ z = ⟪ω j, F⟫ (φ.symm z)`
for the cut-off coframe `ω j = unitaryCoframeCutoffForm b p j`. That is, on `φ '' (U ∩ Ω)` and in
the sense of distributions, `κ e^{-ψ₁ ∘ φ.symm} (T† F ∘ φ.symm)` is a first-order operator with
coefficients `X j` applied to the functions `κ e^{-ψ₂ ∘ φ.symm} Fⱼ`. -/
theorem setIntegral_sum_conj_conjWirtingerDeriv_mul_exp_eq_adjoint_weakDbar
    {ι ι' : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι] [Fintype ι']
    [DecidableEq ι'] (hΩ : IsOpen Ω) (hψ₁ : ContinuousOn ψ₁ Ω) (hψ₂ : ContinuousOn ψ₂ Ω)
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    (hF : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain)
    (b : Module.Basis ι ℂ E) (p : M) (b' : Module.Basis ι' ℝ E) {θ : E → ℂ}
    (hθ : ContDiff ℝ ∞ θ)
    (hθU : tsupport θ ⊆ extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)) :
    ∫ z in extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω),
        riemannianJacobian (I := 𝓘(ℝ, E)) b' (extChartAt 𝓘(ℝ, E) p).symm z •
          ((∑ j, conj (conjWirtingerDeriv θ z (unitaryCoframeDualAt b p j z)) *
              complexAlternatingFormInner
                (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z)) 1
                ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm z))
                ((WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1)
                  ((extChartAt 𝓘(ℝ, E) p).symm z)).symm
                    (F.val ((extChartAt 𝓘(ℝ, E) p).symm z)))) *
            Real.exp (-ψ₂ ((extChartAt 𝓘(ℝ, E) p).symm z))) ∂b'.addHaar =
      ∫ z in extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω),
        riemannianJacobian (I := 𝓘(ℝ, E)) b' (extChartAt 𝓘(ℝ, E) p).symm z •
          (((LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hF⟩ :
              Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁))
                ((extChartAt 𝓘(ℝ, E) p).symm z) : ℂ) * conj (θ z) *
            Real.exp (-ψ₁ ((extChartAt 𝓘(ℝ, E) p).symm z))) ∂b'.addHaar := by
  have hsub := unitaryCoframeDomain_subset_extChartAt_source (E := E) p
  have hDt := image_extChartAt_unitaryCoframeDomain_inter_subset_target (E := E) p Ω
  have hθc : HasCompactSupport θ :=
    (isCompact_image_closure_unitaryCoframeDomain (E := E) p).of_isClosed_subset
      (isClosed_tsupport θ) (hθU.trans (image_mono (inter_subset_left.trans subset_closure)))
  obtain ⟨g, hg, hgc, hgs, hgφ⟩ := Manifold.exists_contMDiff_comp_extChartAt_symm_eq
    (I := 𝓘(ℝ, E)) (c := p) hθ hθc (hθU.trans hDt)
  have hgS : tsupport g ⊆ unitaryCoframeDomain E p ∩ Ω := fun y hy ↦ by
    obtain ⟨z, hz, rfl⟩ := hgs hy
    exact mapsTo_extChartAt_symm_image_unitaryCoframeDomain_inter p Ω (hθU hz)
  -- Near a point of the chart target, `g ∘ φ.symm = θ`, so they have the same derivatives.
  have hcw {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) :
      conjWirtingerDeriv (g ∘ (extChartAt 𝓘(ℝ, E) p).symm) z = conjWirtingerDeriv θ z :=
    Filter.EventuallyEq.conjWirtingerDeriv_eq <| Filter.eventually_of_mem
      ((isOpen_extChartAt_target p).mem_nhds hz) fun y hy ↦ hgφ y hy
  -- The identity of `setIntegral_conj_adjoint_weakDbar_mul_exp`, conjugated.
  have h := congrArg conj (setIntegral_conj_adjoint_weakDbar_mul_exp hΩ hψ₁ hψ₂ hF hgc
    (hgS.trans inter_subset_right) hg)
  rw [← integral_conj, ← integral_conj] at h
  simp only [map_mul, conj_conj, conj_ofReal, conj_complexAlternatingFormInner] at h
  -- Almost everywhere on `Ω`, `F` has type `(0,1)`, so the integrand on the right expands in
  -- the unitary coframe on `U`; off `U` it vanishes.
  have hψ₂m := hψ₂.aemeasurable (μ := riemannianVolume 𝓘(ℝ, E) M) hΩ.measurableSet
  have hae : ∀ᵐ y ∂(riemannianVolume 𝓘(ℝ, E) M).restrict Ω,
      complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) y) 1
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) y) ℂ (0 : Fin 1)
            ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction g y))
          ((WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) y).symm (F.val y)) *
        (Real.exp (-ψ₂ y) : ℂ) =
      (unitaryCoframeDomain E p).indicator (fun y ↦
        (∑ j, conj (conjWirtingerDeriv θ (extChartAt 𝓘(ℝ, E) p y)
            (unitaryCoframeDualAt b p j (extChartAt 𝓘(ℝ, E) p y))) *
          complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) y) 1
            ((unitaryCoframeCutoffForm b p j).val y)
            ((WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) y).symm (F.val y))) *
          (Real.exp (-ψ₂ y) : ℂ)) y := by
    filter_upwards [(ae_weightedRestrict_iff hψ₂m).1 (ComplexL2Form.mem_ofType_iff.1 F.property)]
      with y hy
    by_cases hyU : y ∈ unitaryCoframeDomain E p
    · rw [indicator_of_mem hyU]
      beta_reduce
      obtain ⟨z, hz, rfl⟩ : ∃ z ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p,
          (extChartAt 𝓘(ℝ, E) p).symm z = y :=
        ⟨_, mem_image_of_mem _ hyU, (extChartAt 𝓘(ℝ, E) p).left_inv (hsub hyU)⟩
      have hzt : z ∈ (extChartAt 𝓘(ℝ, E) p).target :=
        image_closure_unitaryCoframeDomain_subset_target p (image_mono subset_closure hz)
      rw [(extChartAt 𝓘(ℝ, E) p).right_inv hzt,
        complexAlternatingFormInner_dbarFunction_eq_sum_unitaryCoframeCutoffForm b p hz g hy,
        hcw hzt]
    · rw [indicator_of_notMem hyU,
        SmoothAlmostComplexStructure.dbarFunction_of_notMem_tsupport _ fun h ↦ hyU (hgS h).1,
        ContinuousAlternatingMap.ofSubsingleton_zero, map_zero, LinearMap.zero_apply, zero_mul]
  rw [integral_congr_ae hae] at h
  have hmeas : MeasurableSet (extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)) :=
    (isOpen_image_extChartAt_unitaryCoframeDomain_inter p hΩ).measurableSet
  rw [setIntegral_riemannianVolume_eq_setIntegral_extChartAt_image_inter hΩ b' p hsub
      fun y _ hy ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hgS h).1, map_zero, mul_zero, zero_mul],
    setIntegral_riemannianVolume_eq_setIntegral_extChartAt_image_inter hΩ b' p hsub
      fun y _ hy ↦ indicator_of_notMem hy _] at h
  convert h.symm using 1
  · refine setIntegral_congr_fun hmeas fun z hz ↦ ?_
    rw [indicator_of_mem (mapsTo_extChartAt_symm_image_unitaryCoframeDomain_inter p Ω hz).1]
    beta_reduce
    rw [(extChartAt 𝓘(ℝ, E) p).right_inv (hDt hz)]
  · refine setIntegral_congr_fun hmeas fun z hz ↦ ?_
    rw [hgφ z (hDt hz)]

end SymplecticGeometry

end
