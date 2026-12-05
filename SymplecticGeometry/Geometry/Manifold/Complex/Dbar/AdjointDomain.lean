/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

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
The `∂̄` that appears is that of `θ ∘ φ` at points of the chart's source. On the images of
vectors of `E` under the differential of `φ.symm`, it is given by the conjugate Wirtinger
derivatives of `θ` (`dbarFunction_ofComplexManifold_apply_mfderivWithin_extChartAt_symm`, in
`Dbar/Basic.lean`); in the unitary coframe of `Dbar/UnitaryCoframe.lean`, the pairing with `F`
is expanded by
`SymplecticGeometry.complexAlternatingFormInner_dbarFunction_eq_sum_unitaryCoframeCutoffForm`.
So the chart identity says that `T† F` is, in the sense of distributions on `D`, a first-order
operator applied to `F`.

## Main results

* `SymplecticGeometry.setIntegral_conj_adjoint_weakDbar_mul_exp`: for `F` in the domain of `T†`
  and `g` smooth with compact support in `Ω`,
  `∫_Ω conj (T† F) g e^{-ψ₁} dμ = ∫_Ω ⟪F, ∂̄g⟫ e^{-ψ₂} dμ`.
* `SymplecticGeometry.setIntegral_conj_adjoint_weakDbar_mul_exp_eq_extChartAt`: the same
  identity in the chart at `x`, for a smooth `θ` with compact support in `D`.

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
theorem setIntegral_conj_adjoint_weakDbar_mul_exp_eq_extChartAt {ι : Type*}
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
  -- Off the support of `g`, both `g` and `∂̄g` vanish.
  have hdg0 {y : M} (hy : y ∉ tsupport g) :
      (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction g y = 0 := by
    rw [SmoothAlmostComplexStructure.dbarFunction_congr_of_eventuallyEq _
      (notMem_tsupport_iff_eventuallyEq.1 hy), SmoothAlmostComplexStructure.dbarFunction_zero]
  have h := setIntegral_conj_adjoint_weakDbar_mul_exp hΩ hψ₁ hψ₂ hF hgc
    (hgS.trans inter_subset_left) hg
  have hz0 (y : M) : ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) y) ℂ
      (0 : Fin 1) 0 = 0 :=
    ContinuousAlternatingMap.ext_fin_one fun _ ↦ by
      rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply, zero_apply,
        ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  rw [setIntegral_riemannianVolume_eq_setIntegral_extChartAt_symm hΩ b x fun y _ hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport (hg0 hy), mul_zero, zero_mul],
    setIntegral_riemannianVolume_eq_setIntegral_extChartAt_symm hΩ b x fun y _ hy ↦ by
      rw [hdg0 (hg0 hy), hz0, map_zero, zero_mul]] at h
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

end SymplecticGeometry

end
