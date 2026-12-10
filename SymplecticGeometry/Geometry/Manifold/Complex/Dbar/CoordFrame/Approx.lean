/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.CoordFrame.FormSystem
import SymplecticGeometry.Analysis.Sobolev.Mollification.Local
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.CoordFrame.RhsNorm
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.CoordFrame.L2Norm
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Support
import SymplecticGeometry.Geometry.Manifold.WeightedL2.ChartComparison
import SymplecticGeometry.Geometry.Manifold.WeightedL2.ChartReading
import SymplecticGeometry.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Geometry.Manifold.ExtChartAt.Image

/-!
# Joint approximation of a `(0,1)`-form supported in one chart piece

Let `M` be a complex manifold with a smooth Riemannian metric and its volume, `Ω ⊆ M` open,
`ψ₁`, `ψ₃` weights continuous on `Ω` and `ψ₂` a weight smooth on `Ω`,
`T = SymplecticGeometry.weakDbar E Ω ψ₁ ψ₂` and `S = SymplecticGeometry.weakDbarOne E Ω ψ₂ ψ₃`.
Let `φ = extChartAt 𝓘(ℝ, E) p`, `U = unitaryCoframeDomain E p` and `D = φ '' (U ∩ Ω)`.

For a class `F` of square-integrable `(0,1)`-forms in the domains of the Hilbert adjoint `T†` and
of `S`, vanishing almost everywhere off `φ.symm '' K` for a compact `K ⊆ D`, this file builds
smooth `(0,1)`-forms `fₙ` with compact support in `U ∩ Ω` whose classes `Fₙ` lie in both domains,
with `Fₙ → F`, `T† Fₙ → T† F` and `S Fₙ → S F`.

The proof works in the chart. The readings `G` of `F` on the coordinate vectors of a complex basis
`b` of `E` satisfy the first-order system of `Dbar/CoordFrame/System.lean` on `D`
(`SymplecticGeometry.neg_sum_integral_add_integral_weakDbarChartZeroCoeff_eq`), with right side
`weakDbarChartRhs b p b' ψ₁ (T† F) (S F)`. Friedrichs' lemma on an open set,
`SymplecticGeometry.exists_subset_tendsto_eLpNorm_sum_apply_fderiv_convolution_sub`, applied to
`G` cut off to `K`, gives smooth vectors `gₙ`, supported in a fixed compact `K' ⊆ D`, with
`gₙ → G` and the left side of the system on `gₙ` converging to its right side in `L²(D)`
(`SymplecticGeometry.exists_tendsto_eLpNorm_sum_weakDbarChartCoeff_add_sub`). The forms are
`fₙ = SymplecticGeometry.coordFrameForm b p gₙ`, whose `T†` and `S` are read off the system by
`SymplecticGeometry.ae_weakDbarChartRhs_eq_sum_weakDbarChartCoeff_add`. On the compact set
`K ∪ K'`, convergence in the weighted spaces is equivalent to `L²` convergence of the chart
readings (`Dbar/CoordFrame/L2Norm.lean`, `Dbar/CoordFrame/RhsNorm.lean`); the support lemmas of
`Dbar/Support.lean` show that `T†` and `S` of all these classes vanish off `φ.symm '' (K ∪ K')`.

## Main results

* `SymplecticGeometry.exists_tendsto_eLpNorm_sum_weakDbarChartCoeff_add_sub`: the mollified
  chart readings, in the chart.
* `SymplecticGeometry.exists_smoothForm_tendsto_of_ae_eq_zero_off_extChartAt_symm_image`: the
  joint approximation by smooth `(0,1)`-forms with compact support in `U ∩ Ω`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §4.1 and §5.2.
-/

public section

noncomputable section

open Bundle Complex Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
  (b : Module.Basis ι ℂ E) (p : M) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  (b' : Module.Basis ι' ℝ E) {Ω : Set M}

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

-- An instance rather than `attribute [local instance]`, as in `Dbar/AdjointDomain.lean`.
local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfOne

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E]
  [BorelSpace E] {ψ₁ ψ₂ ψ₃ : M → ℝ}

/-- **The mollified chart readings.** Let `Ω` be open, `ψ₁`, `ψ₃` weights continuous on `Ω` and
`ψ₂` a weight smooth on `Ω`, `φ` the extended chart at `p`, `U = unitaryCoframeDomain E p` and
`D = φ '' (U ∩ Ω)`. Let `F` be a class of square-integrable `(0,1)`-forms of weight `ψ₂`, in the
domains of the Hilbert adjoint `T†` of `T = weakDbar E Ω ψ₁ ψ₂` and of `S = weakDbarOne E Ω ψ₂ ψ₃`,
vanishing almost everywhere off `φ.symm '' K` for a compact `K ⊆ D`, and `G` its readings on the
coordinate vectors of `b`. Then there are a compact `K' ⊆ D` and smooth `gₙ : E → ι → ℂ` supported
in `K'` such that, for the Haar measure of `b'`, `gₙ` tends to `G` cut off to `K` in `L²`, and
`∑ j, a j (∂_{w j} gₙ) + b₀ gₙ` tends in `L²(D)` to the right side
`weakDbarChartRhs b p b' ψ₁ (T† F) (S F)'` of the chart system, where `(S F)'` is a
representative of `S F`, `w = Complex.basisOneI.smulTower b`, `a = weakDbarChartCoeff b p b' ψ₂`
and `b₀ = weakDbarChartZeroCoeff b p b' ψ₂`. -/
theorem exists_tendsto_eLpNorm_sum_weakDbarChartCoeff_add_sub (hΩ : IsOpen Ω)
    (hψ₁ : ContinuousOn ψ₁ Ω) (hψ₂ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ₂ Ω) (hψ₃ : ContinuousOn ψ₃ Ω)
    {K : Set E} (hK : IsCompact K)
    (hKD : K ⊆ extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω))
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)}
    (hFT : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain)
    (hFS : F ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain)
    (hF0 : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
      x ∉ (extChartAt 𝓘(ℝ, E) p).symm '' K → F.val x = 0) :
    ∃ K' : Set E, IsCompact K' ∧ K' ⊆ extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω) ∧
      ∃ g : ℕ → E → ι → ℂ, (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n, tsupport (g n) ⊆ K') ∧
      Tendsto (fun n ↦ eLpNorm (g n - K.indicator (RoughForm.coordFrameReading b p
          (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
            (F.val x)))) 2 b'.addHaar) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm ((fun z ↦ ∑ j, weakDbarChartCoeff b p b' ψ₂ j z
          (fderiv ℝ (g n) z (Complex.basisOneI.smulTower b j)) +
            weakDbarChartZeroCoeff b p b' ψ₂ z (g n z)) -
        weakDbarChartRhs b p b' ψ₁
          ((LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hFT⟩ :
            Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₁)))
          (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x).symm
            ((weakDbarOne E Ω ψ₂ ψ₃ ⟨F, hFS⟩).val x)))
        2 (b'.addHaar.restrict (extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω))))
        atTop (𝓝 0) := by
  set D := extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)
  set S' := (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω
  set G := RoughForm.coordFrameReading b p
    (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (F.val x))
  have hDS : D ⊆ S' := image_extChartAt_unitaryCoframeDomain_inter_subset_target_inter_preimage p Ω
  have hKS : K ⊆ S' := hKD.trans hDS
  -- `T† F` and `S F` vanish off `φ.symm '' K`.
  have hKc := hK.isClosed_extChartAt_symm_image p fun z hz ↦ (hKS hz).1
  have hT0 := adjoint_weakDbar_ae_eq_zero_of_ae_eq_zero hΩ hψ₁ hψ₂.continuousOn hKc.isOpen_compl
    hFT hF0
  have hS0 := weakDbarOne_ae_eq_zero_of_ae_eq_zero hΩ hψ₂.continuousOn hψ₃ hKc.isOpen_compl hFS
    hF0
  -- On the chart image of `Ω`, the readings agree almost everywhere with their cut-off to `K`.
  have hGK : ∀ᵐ z ∂b'.addHaar, z ∈ S' → G z = K.indicator G z :=
    (ae_restrict_iff' (isOpen_extChartAt_target_inter_preimage hΩ p).measurableSet).1
      (ComplexL2Form.coordFrameReading_ae_eq_indicator b p b'.addHaar hΩ
        (hψ₂.continuousOn.aemeasurable hΩ.measurableSet)
        (fun z hz ↦ (hKS hz).1) hF0)
  -- The weak identity of the system for the readings cut off to `K`, from that for `G`.
  have hweak (ψ : E → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
      (hψD : tsupport ψ ⊆ D) :
      -∑ j ∈ Finset.univ, ∫ z, (fderiv ℝ ψ z (Complex.basisOneI.smulTower b j) •
          weakDbarChartCoeff b p b' ψ₂ j z (K.indicator G z) +
        ψ z • fderiv ℝ (weakDbarChartCoeff b p b' ψ₂ j) z (Complex.basisOneI.smulTower b j)
          (K.indicator G z)) ∂b'.addHaar +
        ∫ z, ψ z • weakDbarChartZeroCoeff b p b' ψ₂ z (K.indicator G z) ∂b'.addHaar =
      ∫ z, ψ z • weakDbarChartRhs b p b' ψ₁
        ((LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hFT⟩ :
          Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₁)))
        (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x).symm
          ((weakDbarOne E Ω ψ₂ ψ₃ ⟨F, hFS⟩).val x)) z ∂b'.addHaar := by
    have hae : ∀ᵐ z ∂b'.addHaar, z ∉ tsupport ψ ∨ K.indicator G z = G z := by
      filter_upwards [hGK] with z hz
      by_cases h : z ∈ S'
      · exact Or.inr (hz h).symm
      · exact Or.inl fun h' ↦ h (hDS (hψD h'))
    rw [← neg_sum_integral_add_integral_weakDbarChartZeroCoeff_eq b p b' hΩ hψ₁ hψ₂ hψ₃ hFT hFS
      hψ hψc hψD]
    refine congrArg₂ (· + ·) (congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ ?_)) ?_
    · refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
      rcases hz with hz | hz
      · simp [image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz]
      · beta_reduce; rw [hz]
    · refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
      rcases hz with hz | hz
      · simp [image_eq_zero_of_notMem_tsupport hz]
      · beta_reduce; rw [hz]
  obtain ⟨K', hK', hK'D, hgs, hgK', hg, hLg⟩ :=
    exists_subset_tendsto_eLpNorm_sum_apply_fderiv_convolution_sub (μ := b'.addHaar) (p := 2)
      ENNReal.ofNat_ne_top (isOpen_image_extChartAt_unitaryCoframeDomain_inter p hΩ) hK hKD
      (ComplexL2Form.memLp_indicator_coordFrameReading b p b'.addHaar hΩ hψ₂.continuousOn hK hKS
        F.val)
      (ae_of_all _ fun z hz ↦ indicator_of_notMem hz _) Finset.univ
      (fun j _ ↦ ((contDiffOn_weakDbarChartCoeff b p b' hψ₂ j).mono hDS).of_le (by simp))
      (Complex.basisOneI.smulTower b)
      ((continuousOn_weakDbarChartZeroCoeff b p b' hΩ hψ₂).mono hDS)
      (memLp_restrict_weakDbarChartRhs b p b' hΩ hψ₁ hψ₃ hK hKD hDS (Lp.memLp _) hT0 hS0)
      hweak (ContDiffBump.tendsto_rOut_shrinking (c := (0 : E)) one_pos)
      (R := 2) fun n ↦ by
        rw [ContDiffBump.rOut_shrinking_eq_two_mul_rIn, mul_div_assoc,
          div_self (ContDiffBump.rIn_pos _).ne', mul_one]
  -- Pass to the subsequence on which the supports lie in `K'`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 hgK'
  exact ⟨K', hK', hK'D, fun n ↦ _, fun n ↦ hgs (n + N),
    fun n ↦ hN (n + N) le_add_self, (tendsto_add_atTop_iff_nat N).2 hg,
    (tendsto_add_atTop_iff_nat N).2 hLg⟩

/-- **Joint approximation of a `(0,1)`-form supported in one chart piece.** Let `Ω` be open,
`ψ₁`, `ψ₃` weights continuous on `Ω` and `ψ₂` a weight smooth on `Ω`, `φ` the extended chart at
`p` and `U = unitaryCoframeDomain E p`. Let `F` be a class of square-integrable `(0,1)`-forms of
weight `ψ₂`, in the domains of the Hilbert adjoint `T†` of `T = weakDbar E Ω ψ₁ ψ₂` and of
`S = weakDbarOne E Ω ψ₂ ψ₃`, vanishing almost everywhere off `φ.symm '' K` for a compact
`K ⊆ φ '' (U ∩ Ω)`. Then there are smooth `(0,1)`-forms `fₙ` with compact support in `U ∩ Ω`,
and classes `Fₙ` in the domains of `T†` and of `S` represented by them, such that `Fₙ → F`,
`T† Fₙ → T† F` and `S Fₙ → S F`. -/
theorem exists_smoothForm_tendsto_of_ae_eq_zero_off_extChartAt_symm_image (hΩ : IsOpen Ω)
    (hψ₁ : ContinuousOn ψ₁ Ω) (hψ₂ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ₂ Ω) (hψ₃ : ContinuousOn ψ₃ Ω)
    {K : Set E} (hK : IsCompact K)
    (hKD : K ⊆ extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω))
    {F : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂)}
    (hFT : F ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain)
    (hFS : F ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain)
    (hF0 : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
      x ∉ (extChartAt 𝓘(ℝ, E) p).symm '' K → F.val x = 0) :
    ∃ (f : ℕ → SmoothForm 𝓘(ℝ, E) M ℂ 1)
      (Fₙ : ℕ → ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
        ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂))
      (hFₙT : ∀ n, Fₙ n ∈ (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂)).domain)
      (hFₙS : ∀ n, Fₙ n ∈ (weakDbarOne E Ω ψ₂ ψ₃).domain),
      (∀ n, (f n).IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1) ∧
      (∀ n, HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) (f n).val) ∧
      (∀ n, tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) (f n).val ⊆ unitaryCoframeDomain E p ∩ Ω) ∧
      (∀ n, ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
        (Fₙ n).val x = WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x ((f n).val x)) ∧
      Tendsto Fₙ atTop (𝓝 F) ∧
      Tendsto (fun n ↦ LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨Fₙ n, hFₙT n⟩) atTop
        (𝓝 (LinearPMap.adjoint (𝕜 := ℂ) (weakDbar E Ω ψ₁ ψ₂) ⟨F, hFT⟩)) ∧
      Tendsto (fun n ↦ weakDbarOne E Ω ψ₂ ψ₃ ⟨Fₙ n, hFₙS n⟩) atTop
        (𝓝 (weakDbarOne E Ω ψ₂ ψ₃ ⟨F, hFS⟩)) := by
  -- Any bases will do; take the standard ones indexed by `Fin`.
  let b := Module.finBasis ℂ E
  let b' := Module.finBasis ℝ E
  set D := extChartAt 𝓘(ℝ, E) p '' (unitaryCoframeDomain E p ∩ Ω)
  set S' := (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω
  have hDS : D ⊆ S' := image_extChartAt_unitaryCoframeDomain_inter_subset_target_inter_preimage p Ω
  have hDm : MeasurableSet D :=
    (isOpen_image_extChartAt_unitaryCoframeDomain_inter p hΩ).measurableSet
  obtain ⟨K', hK', hK'D, g, hg, hgK', hgF, hgT⟩ :=
    exists_tendsto_eLpNorm_sum_weakDbarChartCoeff_add_sub b p b' hΩ hψ₁ hψ₂ hψ₃ hK hKD hFT hFS hF0
  have hgc (n : ℕ) : HasCompactSupport (g n) :=
    hK'.of_isClosed_subset (isClosed_tsupport _) (hgK' n)
  have hgD (n : ℕ) : tsupport (g n) ⊆ D := (hgK' n).trans hK'D
  have hgs (n : ℕ) : tsupport (g n) ⊆ (extChartAt 𝓘(ℝ, E) p).target :=
    fun z hz ↦ (hDS (hgD n hz)).1
  choose Fₙ hFₙf hFₙT hFₙS using fun n ↦
    exists_ae_eq_coordFrameForm_mem_domain b p (hg n) (hgc n) (hgs n) hΩ hψ₁ hψ₂ hψ₃ (hgD n)
  -- Everything vanishes off `φ.symm '' L`, `L = K ∪ K'`.
  set L := K ∪ K'
  have hL : IsCompact L := hK.union hK'
  have hLD : L ⊆ D := union_subset hKD hK'D
  have hLS : L ⊆ S' := hLD.trans hDS
  have hLc := hL.isClosed_extChartAt_symm_image p fun z hz ↦ (hLS hz).1
  have hF0L : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
      x ∉ (extChartAt 𝓘(ℝ, E) p).symm '' L → F.val x = 0 :=
    hF0.mono fun x hx hxL ↦ hx fun h ↦ hxL (image_mono subset_union_left h)
  have hFₙ0 (n : ℕ) : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₂,
      x ∉ (extChartAt 𝓘(ℝ, E) p).symm '' L → (Fₙ n).val x = 0 := by
    filter_upwards [hFₙf n] with x hx hxL
    rw [hx, image_eq_zero_of_notMem_tsupport fun h ↦ hxL (image_mono ((hgK' n).trans
      subset_union_right) (tsupport_coordFrameForm_subset b p (hg n) (hgc n) (hgs n) h))]
    exact map_zero _
  -- The readings of `Fₙ` are `gₙ`, and those of `F` its cut-off readings, almost everywhere on `D`.
  have hRₙ (n : ℕ) : RoughForm.coordFrameReading b p (fun x ↦
      (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm ((Fₙ n).val x))
        =ᵐ[b'.addHaar.restrict D] g n := by
    refine (ae_restrict_iff' hDm).2 ((ae_comp_extChartAt_symm_of_ae_weightedRestrict hΩ
      (hψ₂.continuousOn.aemeasurable hΩ.measurableSet) p b'.addHaar (hFₙf n)).mono
        fun z hz hzD ↦ ?_)
    rw [RoughForm.coordFrameReading_congr b p
      (g := (coordFrameForm b p (g n) (hg n) (hgc n) (hgs n)).val)
      (by rw [hz (hDS hzD), ContinuousLinearEquiv.symm_apply_apply]),
      coordFrameReading_coordFrameForm b p (hg n) (hgc n) (hgs n) (hDS hzD).1]
  have hR : RoughForm.coordFrameReading b p (fun x ↦
      (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (F.val x))
        =ᵐ[b'.addHaar.restrict D]
      K.indicator (RoughForm.coordFrameReading b p (fun x ↦
        (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (F.val x))) :=
    ae_restrict_of_ae_restrict_of_subset hDS
      (ComplexL2Form.coordFrameReading_ae_eq_indicator b p b'.addHaar hΩ
        (hψ₂.continuousOn.aemeasurable hΩ.measurableSet)
        (fun z hz ↦ (hDS (hKD hz)).1) hF0)
  -- The right side of the chart system for `Fₙ` is the left side on `gₙ`, almost everywhere on `D`.
  have hrhs (n : ℕ) := (ae_restrict_iff' hDm).2
    (ae_weakDbarChartRhs_eq_sum_weakDbarChartCoeff_add b p (hg n) (hgc n) (hgs n) b' hΩ hψ₁ hψ₂
      hψ₃ (hgD n) (hFₙf n) (hFₙT n) (hFₙS n))
  refine ⟨fun n ↦ coordFrameForm b p (g n) (hg n) (hgc n) (hgs n), Fₙ, hFₙT, hFₙS,
    fun n ↦ isOfType_coordFrameForm b p (hg n) (hgc n) (hgs n),
    fun n ↦ hasCompactSupport_coordFrameForm b p (hg n) (hgc n) (hgs n),
    fun n ↦ tsupport_coordFrameForm_subset_unitaryCoframeDomain_inter b p (hg n) (hgc n) (hgs n)
      (hgD n), hFₙf, ?_, ?_, ?_⟩
  · rw [tendsto_subtype_rng,
      ComplexL2Form.tendsto_iff_tendsto_eLpNorm_indicator_coordFrameReading_sub b p b'.addHaar hΩ
        hψ₂.continuousOn hL hLS (fun n ↦ (Fₙ n).property) F.property hFₙ0 hF0L]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgF (fun _ ↦ bot_le)
      fun n ↦ ?_
    rw [← indicator_sub']
    exact (eLpNorm_indicator_le_eLpNorm_restrict_of_subset hL.measurableSet.nullMeasurableSet
      hLD).trans
      ((eLpNorm_congr_ae ((hRₙ n).sub hR)).trans_le
        (eLpNorm_mono_measure _ Measure.restrict_le_self))
  · rw [tendsto_iff_tendsto_eLpNorm_indicator_fst_weakDbarChartRhs_sub b p b' hΩ hψ₁ hL hLS
      (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x).symm
        ((weakDbarOne E Ω ψ₂ ψ₃ ⟨F, hFS⟩).val x))
      (fun n ↦ adjoint_weakDbar_ae_eq_zero_of_ae_eq_zero hΩ hψ₁ hψ₂.continuousOn
        hLc.isOpen_compl (hFₙT n) (hFₙ0 n))
      (adjoint_weakDbar_ae_eq_zero_of_ae_eq_zero hΩ hψ₁ hψ₂.continuousOn hLc.isOpen_compl hFT
        hF0L)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgT (fun _ ↦ bot_le)
      fun n ↦ ?_
    rw [← indicator_sub']
    refine (eLpNorm_indicator_le_eLpNorm_restrict_of_subset hL.measurableSet.nullMeasurableSet
      hLD).trans (le_of_eq_of_le (eLpNorm_congr_ae ((hrhs n).mono fun z hz ↦ ?_))
        (((ContinuousLinearMap.fst ℂ _ _).eLpNorm_comp_le).trans (mul_le_of_le_one_left' ?_)))
    · rw [ContinuousLinearMap.coe_fst', Pi.sub_apply, Pi.sub_apply, ← hz, Prod.fst_sub,
        fst_weakDbarChartRhs, fst_weakDbarChartRhs, fst_weakDbarChartRhs]
    · simp [eNorm_eq_nnNorm, ← NNReal.coe_le_one]
  · rw [tendsto_subtype_rng,
      ComplexL2Form.tendsto_iff_tendsto_eLpNorm_indicator_coordFrameReading₂_sub b p b'.addHaar hΩ
        hψ₃ hL hLS (fun n ↦ (weakDbarOne E Ω ψ₂ ψ₃ ⟨Fₙ n, hFₙS n⟩).property)
        (weakDbarOne E Ω ψ₂ ψ₃ ⟨F, hFS⟩).property
        (fun n ↦ weakDbarOne_ae_eq_zero_of_ae_eq_zero hΩ hψ₂.continuousOn hψ₃ hLc.isOpen_compl
          (hFₙS n) (hFₙ0 n))
        (weakDbarOne_ae_eq_zero_of_ae_eq_zero hΩ hψ₂.continuousOn hψ₃ hLc.isOpen_compl hFS hF0L)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgT (fun _ ↦ bot_le)
      fun n ↦ ?_
    rw [← indicator_sub']
    refine (eLpNorm_indicator_le_eLpNorm_restrict_of_subset hL.measurableSet.nullMeasurableSet
      hLD).trans (le_of_eq_of_le (eLpNorm_congr_ae ((hrhs n).mono fun z hz ↦ ?_))
        (((ContinuousLinearMap.snd ℂ _ _).eLpNorm_comp_le).trans (mul_le_of_le_one_left' ?_)))
    · rw [ContinuousLinearMap.coe_snd', Pi.sub_apply, Pi.sub_apply, ← hz, Prod.snd_sub,
        snd_weakDbarChartRhs, snd_weakDbarChartRhs]
    · simpa [eNorm_eq_nnNorm, ← NNReal.coe_le_one] using ContinuousLinearMap.norm_snd_le ℂ _ _

end SymplecticGeometry

end
