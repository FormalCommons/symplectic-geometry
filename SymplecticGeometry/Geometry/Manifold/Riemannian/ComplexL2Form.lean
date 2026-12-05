/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Riemannian.ComplexFormMetric
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.CompactSupport
public import SymplecticGeometry.Topology.Algebra.Module.Alternating.Complex
public import TauCeti.MeasureTheory.Function.LpSection.Dense
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import SymplecticGeometry.Geometry.Manifold.Riemannian.VolumeChart
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Topology.FiberBundle.Countable

/-!
# Square-integrable complex-valued differential forms

Let `M` be a manifold with a continuous Riemannian metric and `μ` a measure on `M`. The fibres
of the bundle of complex-valued `k`-forms carry the Hermitian Gram product
`SymplecticGeometry.complexAlternatingFormInner`, as a complex inner product on the copy
`SymplecticGeometry.WithHermitianGram I M k` of the bundle. The Hilbert space of square-integrable
complex-valued `k`-forms for `μ`, `SymplecticGeometry.ComplexL2Form I M k μ`, is the space of
square-integrable sections of this copy (`TauCeti.LpSection ℂ` of exponent `2`). Any measure is
allowed, not only the Riemannian volume, so that weighted measures and measures restricted to an
open set fit. It is complete, so a Hilbert space.

A compactly supported smooth complex-valued form, an element of
`SymplecticGeometry.complexCompactlySupportedForms I M k`
(`SymplecticGeometry/Geometry/Manifold/DifferentialForm/CompactSupport.lean`), read in the copy,
is a compactly supported continuous section, and so has a class in `ComplexL2Form I M k μ` for
every measure finite on compact sets; the `L²` inner product of two classes is the integral of
the pointwise Hermitian Gram product, and the classes determine the forms when `μ` charges every
nonempty open set. For a measure that need not be finite on every compact set, such as a
weighted measure restricted to an open set, a smooth form that vanishes off a compact set of
finite measure still has a class (`SymplecticGeometry.ComplexL2Form.ofSmoothForm`). When both
classes are defined they agree (`SymplecticGeometry.ComplexL2Form.ofSmoothForm_eq_toComplexL2Form`).

The definitions and proofs follow Tau Ceti's `TauCeti.L2Form`,
`TauCeti.compactlySupportedForms.toContinuousSection`,
`TauCeti.compactlySupportedForms.toL2Form`, `TauCeti.compactlySupportedForms.coeFn_toL2Form`,
`TauCeti.compactlySupportedForms.inner_toL2Form` and
`TauCeti.compactlySupportedForms.toL2Form_injective`, which do the same for real forms and the
Riemannian volume. The complex-linearity of the classes follows `ContMDiffSection.toLp`.

## Main definitions

* `SymplecticGeometry.ComplexL2Form I M k μ`: the Hilbert space of square-integrable
  complex-valued `k`-forms for the measure `μ`.
* `SymplecticGeometry.complexCompactlySupportedForms.toContinuousSection`: a compactly
  supported smooth complex-valued form as a compactly supported continuous section of the copy
  carrying the Hermitian Gram product.
* `SymplecticGeometry.complexCompactlySupportedForms.toComplexL2Form`: its class in
  `ComplexL2Form I M k μ`, a complex-linear map.
* `SymplecticGeometry.ComplexL2Form.ofSmoothForm`: the class of a smooth complex-valued form
  that vanishes off a compact set of finite measure.

## Main results

* `SymplecticGeometry.complexCompactlySupportedForms.inner_toComplexL2Form`: the `L²` inner
  product of two classes is `∫ ⟪α x, β x⟫ dμ` for the Hermitian Gram product.
* `SymplecticGeometry.complexCompactlySupportedForms.toComplexL2Form_injective`: for a measure
  positive on open sets, distinct forms have distinct classes.
* `SymplecticGeometry.ComplexL2Form.ofSmoothForm_eq_toComplexL2Form`: for a measure finite on
  compact sets, `ofSmoothForm` and `toComplexL2Form` give a compactly supported form the same
  class.
* `SymplecticGeometry.ComplexL2Form.coeFn_symm_ofSmoothForm`: read back in the fibres of the
  forms, the class `ofSmoothForm` of `β` is `β` at almost every point.
* `SymplecticGeometry.ComplexL2Form.aestronglyMeasurable_mpullbackWithin_extChartAt_symm`: for a
  measure `ν` for which the Riemannian volume restricted to an open set `Ω` is absolutely
  continuous, a class read in a preferred chart, through the pullback by the inverse chart, is
  measurable on the chart image of `Ω`. It is the coordinate of the class in a trivialization of
  the atlas, and Haar measure on the chart image, carried to `M`, has at least the null sets of
  the volume (`TauCeti.map_restrict_extChartAt_symm_absolutelyContinuous`).
* `SymplecticGeometry.WithHermitianGram.aestronglyMeasurableSection_wedgeMul`: the pointwise
  wedge of two measurable sections of complex-valued forms is measurable.

## References

* [P. Griffiths and J. Harris, *Principles of Algebraic Geometry*][GriffithsHarris1978],
  Chapter 0, §6.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped InnerProductSpace Manifold

namespace SymplecticGeometry

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {k : ℕ}

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

section L2

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

variable (I M k) in
/-- The Hilbert space of square-integrable complex-valued `k`-forms on a manifold with a
continuous Riemannian metric, for a measure `μ`: the square-integrable sections of the bundle of
complex-valued `k`-forms, for the Hermitian Gram product on its fibres and the measure `μ`,
modulo equality `μ`-almost everywhere. Its inner product is `⟪α, β⟫ = ∫ ⟪α x, β x⟫ dμ`. -/
abbrev ComplexL2Form (μ : Measure M) : Type _ :=
  TauCeti.LpSection ℂ (E [⋀^Fin k]→L[ℝ] ℂ) (WithHermitianGram I M k) 2 μ

namespace ComplexL2Form

variable {μ : Measure M}

variable (I M k μ) in
/-- The zero class in `ComplexL2Form I M k μ` is represented by the zero form. -/
theorem coeFn_zero : ∀ᵐ x ∂μ, (0 : ComplexL2Form I M k μ) x = 0 :=
  TauCeti.LpSection.coeFn_zero

end ComplexL2Form

namespace WithHermitianGram

/-- The wedge `α ∧ β` of two complex-valued forms, for the multiplication of `ℂ`, taken pointwise
in the fibres carrying the Hermitian Gram product, is an almost everywhere strongly measurable
section when `α` and `β` are. -/
theorem aestronglyMeasurableSection_wedgeMul {l : ℕ} {μ : Measure M}
    {α : ∀ x, WithHermitianGram I M k x} {β : ∀ x, WithHermitianGram I M l x}
    (hα : TauCeti.AEStronglyMeasurableSection ℂ (E [⋀^Fin k]→L[ℝ] ℂ) μ α)
    (hβ : TauCeti.AEStronglyMeasurableSection ℂ (E [⋀^Fin l]→L[ℝ] ℂ) μ β) :
    TauCeti.AEStronglyMeasurableSection ℂ (E [⋀^Fin (k + l)]→L[ℝ] ℂ) μ fun x ↦
      toWithHermitianGram I M (k + l) x
        (((toWithHermitianGram I M k x).symm (α x)).wedgeMul
          ((toWithHermitianGram I M l x).symm (β x))) := by
  cases isEmpty_or_nonempty M
  · exact .of_isEmpty _
  obtain ⟨p, hp⟩ := TauCeti.FiberBundle.exists_iUnion_baseSet_trivializationAt_eq_univ
    (E [⋀^Fin (k + l)]→L[ℝ] ℂ) (WithHermitianGram I M (k + l)) (B := M)
  refine (TauCeti.aestronglyMeasurableSection_iff_of_iUnion_baseSet_eq_univ _ hp).2 fun n ↦ ?_
  have ha := hα.aestronglyMeasurable_coord
    (trivializationAt (E [⋀^Fin k]→L[ℝ] ℂ) (WithHermitianGram I M k) (p n))
  have hb := hβ.aestronglyMeasurable_coord
    (trivializationAt (E [⋀^Fin l]→L[ℝ] ℂ) (WithHermitianGram I M l) (p n))
  simp only [trivializationAt_baseSet] at ha hb ⊢
  -- In the trivialization at `p n`, the coordinates of `α ∧ β` are the wedge of those of `α`
  -- and of `β`, and the wedge is a continuous bilinear map.
  refine ((ContinuousAlternatingMap.pairedWedgeCLM
    (ContinuousLinearMap.mul ℝ ℂ)).aestronglyMeasurable_comp₂ ha hb).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [trivializationAt_apply_snd, trivializationAt_apply_snd, trivializationAt_apply_snd,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousAlternatingMap.pairedWedgeCLM_apply,
    ContinuousAlternatingMap.wedgeMul_def,
    ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap]

end WithHermitianGram

end L2

section ChartReadings

/-! ### Classes read in a chart -/

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] {Ω : Set M}

namespace ComplexL2Form

open Set TauCeti

/-- For a measure `ν` on `M` for which the Riemannian volume restricted to an open set `Ω` is
absolutely continuous, the reading of a class of `ComplexL2Form I M k ν` in the preferred chart at
`x`, the pullback of a representative by the inverse chart evaluated on `v`, is almost everywhere
strongly measurable on the chart image of `Ω` for Haar measure. -/
theorem aestronglyMeasurable_mpullbackWithin_extChartAt_symm (hΩ : IsOpen Ω) {ν : Measure M}
    (hν : (riemannianVolume I M).restrict Ω ≪ ν) (f : ComplexL2Form I M k ν) (x : M)
    (v : Fin k → E) :
    AEStronglyMeasurable (fun y ↦ mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I)
        (fun p ↦ (WithHermitianGram.toWithHermitianGram I M k p).symm (f p)) y v)
      ((Module.finBasis ℝ E).addHaar.restrict
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω)) := by
  set φ := extChartAt I x
  set e := trivializationAt (E [⋀^Fin k]→L[ℝ] ℂ) (WithHermitianGram I M k) x
  have hD := isOpen_extChartAt_target_inter_preimage (I := I) hΩ x
  have hm := aemeasurable_extChartAt_symm_restrict (Module.finBasis ℝ E).addHaar x
    hD.measurableSet inter_subset_left
  have hbase : ∀ y ∈ φ.target, φ.symm y ∈ e.baseSet := fun y hy ↦ by
    rw [WithHermitianGram.trivializationAt_baseSet]
    exact extChartAt_symm_mem_chart_source hy
  -- Haar measure on the chart image, carried to `M`, lives on the base set of `e` and has at
  -- least the null sets of `ν` there.
  have hac : ((Module.finBasis ℝ E).addHaar.restrict (φ.target ∩ φ.symm ⁻¹' Ω)).map φ.symm ≪
      ν.restrict e.baseSet := by
    have hmem : ∀ᵐ p ∂((Module.finBasis ℝ E).addHaar.restrict
        (φ.target ∩ φ.symm ⁻¹' Ω)).map φ.symm, p ∈ e.baseSet := by
      refine (ae_map_iff hm e.open_baseSet.measurableSet).2 ?_
      filter_upwards [ae_restrict_mem hD.measurableSet] with y hy using hbase y hy.1
    rw [← Measure.restrict_eq_self_of_ae_mem hmem]
    exact ((map_restrict_extChartAt_symm_absolutelyContinuous _ hΩ x).trans hν).restrict _
  -- The coordinates of `f` in `e` are measurable on its base set, and are the reading.
  have hg := ((f.aestronglyMeasurableSection.aestronglyMeasurable_coord e).mono_ac
    hac).comp_aemeasurable hm
  refine ((ContinuousAlternatingMap.apply ℝ E ℂ v).continuous.comp_aestronglyMeasurable
    hg).congr ?_
  filter_upwards [ae_restrict_mem hD.measurableSet] with y hy
  exact (WithHermitianGram.trivializationAt_extChartAt_symm_apply_snd_apply x hy.1 _ v).trans
    (mpullbackWithin_apply (I := 𝓘(ℝ, E)) (I' := I) φ.symm (range I)
      (fun p ↦ (WithHermitianGram.toWithHermitianGram I M k p).symm (f p)) y v).symm

end ComplexL2Form

end ChartReadings

namespace complexCompactlySupportedForms

variable (I M k) in
/-- A compactly supported smooth complex-valued `k`-form, read in the fibres carrying the
Hermitian Gram product, as a compactly supported continuous section. -/
def toContinuousSection : complexCompactlySupportedForms I M k →ₗ[ℝ]
    ContMDiffSection.compactlySupported I (E [⋀^Fin k]→L[ℝ] ℂ) 0 (WithHermitianGram I M k) where
  toFun α := ⟨⟨fun x ↦ WithHermitianGram.toWithHermitianGram I M k x (α.val.val x),
    contMDiff_zero_iff.2 (TauCeti.SmoothForm.continuous_toWithHermitianGram α.val)⟩, by
      rw [ContMDiffSection.mem_compactlySupported, ContMDiffSection.tsupport_def]
      convert mem_complexCompactlySupportedForms.1 α.property using 1
      exact TauCeti.SmoothForm.closure_setOf_toWithHermitianGram_ne_zero α.val⟩
  map_add' _ _ := by ext; simp
  map_smul' r α := by
    ext x
    simp only [RingHom.id_apply, ContMDiffSection.coe_smul, Pi.smul_apply,
      ContMDiffSection.coeFn_mk, Submodule.coe_smul_of_tower]
    exact LinearMap.map_smul_of_tower
      (WithHermitianGram.toWithHermitianGram I M k x).toLinearEquiv.toLinearMap r (α.val.val x)

/-- The continuous section of a compactly supported form evaluates to the form, read in the
fibre carrying the Hermitian Gram product. -/
@[simp]
theorem toContinuousSection_apply (α : complexCompactlySupportedForms I M k) (x : M) :
    (toContinuousSection I M k α : Cₛ^0⟮I; E [⋀^Fin k]→L[ℝ] ℂ, WithHermitianGram I M k⟯) x =
      WithHermitianGram.toWithHermitianGram I M k x (α.val.val x) := by
  simp [toContinuousSection]

/-- A compactly supported complex-valued form is determined by its continuous section. -/
theorem toContinuousSection_injective : Function.Injective (toContinuousSection I M k) := by
  intro α β h
  refine Subtype.ext <| Subtype.ext <| funext fun x ↦ ?_
  simpa using congrArg (fun s : ContMDiffSection.compactlySupported I (E [⋀^Fin k]→L[ℝ] ℂ) 0
    (WithHermitianGram I M k) ↦
      (s : Cₛ^0⟮I; E [⋀^Fin k]→L[ℝ] ℂ, WithHermitianGram I M k⟯) x) h

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {μ : Measure M}
  [IsFiniteMeasureOnCompacts μ]

variable (I M k μ) in
/-- The class in `ComplexL2Form I M k μ` of a compactly supported smooth complex-valued
`k`-form: the class of its continuous section. -/
def toComplexL2Form : complexCompactlySupportedForms I M k →ₗ[ℂ] ComplexL2Form I M k μ where
  toFun α := TauCeti.LpSection.ofCompactlySupported ℂ I 2 μ (toContinuousSection I M k α)
  map_add' α β := by rw [map_add, map_add]
  map_smul' c α := by
    rw [TauCeti.LpSection.ext_iff]
    filter_upwards [TauCeti.LpSection.coeFn_ofCompactlySupported (𝕜 := ℂ) (p := 2) (μ := μ)
        (toContinuousSection I M k (c • α)),
      TauCeti.LpSection.coeFn_smul
        (TauCeti.LpSection.ofCompactlySupported ℂ I 2 μ (toContinuousSection I M k α)) c,
      TauCeti.LpSection.coeFn_ofCompactlySupported (𝕜 := ℂ) (p := 2) (μ := μ)
        (toContinuousSection I M k α)] with x h₁ h₂ h₃
    simp [h₁, h₂, h₃]

/-- The class of a compactly supported complex-valued form is the class of its continuous
section. -/
theorem toComplexL2Form_apply (α : complexCompactlySupportedForms I M k) :
    toComplexL2Form I M k μ α =
      TauCeti.LpSection.ofCompactlySupported ℂ I 2 μ (toContinuousSection I M k α) :=
  (rfl)

/-- The class of a compactly supported smooth complex-valued form is represented by the form. -/
theorem coeFn_toComplexL2Form (α : complexCompactlySupportedForms I M k) :
    ∀ᵐ x ∂μ, toComplexL2Form I M k μ α x =
      WithHermitianGram.toWithHermitianGram I M k x (α.val.val x) := by
  filter_upwards [TauCeti.LpSection.coeFn_ofCompactlySupported (𝕜 := ℂ) (p := 2) (μ := μ)
    (toContinuousSection I M k α)] with x hx
  rw [toComplexL2Form_apply, hx, toContinuousSection_apply]

/-- The `L²` inner product of compactly supported smooth complex-valued forms is the integral
against `μ` of their pointwise Hermitian Gram product. -/
theorem inner_toComplexL2Form (α β : complexCompactlySupportedForms I M k) :
    ⟪toComplexL2Form I M k μ α, toComplexL2Form I M k μ β⟫_ℂ =
      ∫ x, complexAlternatingFormInner (TangentSpace I x) k (α.val.val x)
        (β.val.val x) ∂μ := by
  simp [toComplexL2Form_apply, TauCeti.LpSection.inner_ofCompactlySupported,
    WithHermitianGram.inner_toWithHermitianGram]

/-- For a measure positive on nonempty open sets, distinct compactly supported smooth
complex-valued forms have distinct classes in `ComplexL2Form I M k μ`. -/
theorem toComplexL2Form_injective [μ.IsOpenPosMeasure] :
    Function.Injective (toComplexL2Form I M k μ) :=
  TauCeti.LpSection.ofCompactlySupported_injective.comp toContinuousSection_injective

end complexCompactlySupportedForms

namespace ComplexL2Form

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {K : Set M}
  {β : TauCeti.SmoothForm I M ℂ k}

/-- The fibre norm of a smooth complex-valued form that vanishes off a compact set `K` of finite
measure is square integrable. -/
theorem memLp_norm_toWithHermitianGram_of_measure_ne_top (hK : IsCompact K) (hKμ : μ K ≠ ⊤)
    (hβ : ∀ x ∉ K, β.val x = 0) :
    MemLp (fun x ↦ ‖WithHermitianGram.toWithHermitianGram I M k x (β.val x)‖) 2 μ := by
  have hc := (TauCeti.SmoothForm.continuous_toWithHermitianGram β
    ).norm_bundle_of_continuousFiberNorm
  have hz : ∀ x ∉ K, ‖WithHermitianGram.toWithHermitianGram I M k x (β.val x)‖ = 0 :=
    fun x hx ↦ by rw [hβ x hx, map_zero, norm_zero]
  obtain ⟨C, hC⟩ := hK.bddAbove_image hc.continuousOn
  refine memLp_of_norm_le_of_measure_support_ne_top hc.aestronglyMeasurable (c := max C 0)
    (ae_of_all _ fun x ↦ ?_) hKμ hz 2
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  by_cases hx : x ∈ K
  · exact (hC (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)
  · exact (hz x hx).le.trans (le_max_right _ _)

variable [SecondCountableTopology M]

variable (μ) in
/-- The class in `ComplexL2Form I M k μ` of a smooth complex-valued form `β` that vanishes off a
compact set `K` of finite measure. -/
def ofSmoothForm (hK : IsCompact K) (hKμ : μ K ≠ ⊤) (hβ : ∀ x ∉ K, β.val x = 0) :
    ComplexL2Form I M k μ :=
  TauCeti.LpSection.mk _ (.of_continuous (TauCeti.SmoothForm.continuous_toWithHermitianGram β))
    (memLp_norm_toWithHermitianGram_of_measure_ne_top hK hKμ hβ)

/-- `ofSmoothForm` is the class of the continuous section of `β`. -/
theorem ofSmoothForm_def (hK : IsCompact K) (hKμ : μ K ≠ ⊤) (hβ : ∀ x ∉ K, β.val x = 0) :
    ofSmoothForm μ hK hKμ hβ =
      TauCeti.LpSection.mk _
        (.of_continuous (TauCeti.SmoothForm.continuous_toWithHermitianGram β))
        (memLp_norm_toWithHermitianGram_of_measure_ne_top hK hKμ hβ) :=
  (rfl)

/-- The class `ofSmoothForm` of a smooth form `β` is represented by `β`, read in the fibres
carrying the Hermitian Gram product. -/
theorem coeFn_ofSmoothForm (hK : IsCompact K) (hKμ : μ K ≠ ⊤) (hβ : ∀ x ∉ K, β.val x = 0) :
    ∀ᵐ x ∂μ, ofSmoothForm μ hK hKμ hβ x =
      WithHermitianGram.toWithHermitianGram I M k x (β.val x) := by
  filter_upwards [TauCeti.LpSection.coeFn_mk (𝕜 := ℂ) (p := 2) (μ := μ)
    (.of_continuous (TauCeti.SmoothForm.continuous_toWithHermitianGram β))
    (memLp_norm_toWithHermitianGram_of_measure_ne_top hK hKμ hβ)] with x hx
  rw [ofSmoothForm_def, hx]

/-- Read back in the fibres of the forms, the class `ofSmoothForm` of a smooth form `β` is `β`
at almost every point. -/
theorem coeFn_symm_ofSmoothForm (hK : IsCompact K) (hKμ : μ K ≠ ⊤)
    (hβ : ∀ x ∉ K, β.val x = 0) :
    ∀ᵐ x ∂μ, (WithHermitianGram.toWithHermitianGram I M k x).symm
      (ofSmoothForm μ hK hKμ hβ x) = β.val x := by
  filter_upwards [coeFn_ofSmoothForm hK hKμ hβ] with x hx
  rw [hx, ContinuousLinearEquiv.symm_apply_apply]

/-- For a measure finite on compact sets, the class `ofSmoothForm` of a compactly supported
smooth form is its class `complexCompactlySupportedForms.toComplexL2Form`. -/
theorem ofSmoothForm_eq_toComplexL2Form [IsFiniteMeasureOnCompacts μ] (hK : IsCompact K)
    (hβ : ∀ x ∉ K, β.val x = 0) (hβc : β ∈ complexCompactlySupportedForms I M k) :
    ofSmoothForm μ hK hK.measure_lt_top.ne hβ =
      complexCompactlySupportedForms.toComplexL2Form I M k μ ⟨β, hβc⟩ :=
  (TauCeti.LpSection.ext_iff _ _).2 <| by
    filter_upwards [coeFn_ofSmoothForm hK hK.measure_lt_top.ne hβ,
      complexCompactlySupportedForms.coeFn_toComplexL2Form (μ := μ) ⟨β, hβc⟩] with x h₁ h₂
    rw [h₁, h₂]

end ComplexL2Form

end SymplecticGeometry

end
