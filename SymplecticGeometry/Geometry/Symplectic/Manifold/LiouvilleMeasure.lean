/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Integration.Measure
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Opens
import SymplecticGeometry.MeasureTheory.Measure.Haar.InnerProductSpace
import SymplecticGeometry.MeasureTheory.Measure.Lebesgue.HalfSqRadius
import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
import TauCeti.Geometry.Manifold.Measure.Atlas
import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
import SymplecticGeometry.Geometry.Manifold.DeRham.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Opens
import SymplecticGeometry.Geometry.Symplectic.Manifold.Volume
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Wedge.TwoForm

/-!
# Integrating the symplectic volume form

Let `σ` be a fiberwise nondegenerate two-form on a manifold `M` modelled on a space of dimension
`2 * n`, with its symplectic orientation
(`TauCeti.SmoothTwoForm.IsNondegenerate.volumeOrientation`),
the orientation on which the volume form `σⁿ / n!` is positive. This file shows that integrating
the top form `f σⁿ / n!` against the symplectic orientation is integrating `f` against the
Liouville measure `|σⁿ / n!|` (`TauCeti.SmoothTwoForm.liouvilleMeasure`), for every continuous
compactly supported function `f`:

`∫_M f σⁿ / n! = ∫ f dλ_σ`

(`TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_smul_volumeForm`). It is the case of the
symplectic volume form of `TauCeti.integralTopForm_smul_eq_integral_measure`, and holds in every
dimension, including dimension `0`. With `f = 1`, on a compact manifold it says that the integral
of `σⁿ / n!` is the Liouville measure of the whole manifold
(`TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_volumeForm`). So on a compact surface,
two nondegenerate closed two-forms with the same de Rham class and the same symplectic orientation
have the same total Liouville measure (`TauCeti.SmoothTwoForm.liouvilleMeasure_univ_eq_of_mk_eq`).
With Tau Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.isOpenPosMeasure_liouvilleMeasure`, the
case `f = 1` shows that the
symplectic volume of a nonempty compact manifold is positive
(`TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_volumeForm_pos`). In dimension `4`,
where `σ ∧ σ` is twice the volume form, the integral of `σ ∧ σ` against the orientation
`TauCeti.SmoothTwoForm.IsNondegenerate.orientation` is positive too
(`TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_wedge_self_pos`). Together with Tau
Ceti's Stokes theorem `TauCeti.integralTopForm_eq_zero_of_mem_exactForms`, this shows that a
nondegenerate two-form on a nonempty closed manifold of positive dimension is not exact
(`TauCeti.SmoothTwoForm.IsNondegenerate.notMem_exactForms`): otherwise its volume form, a wedge
power of it, would be exact too.

It also computes Liouville integrals in symplectic coordinates. A partial diffeomorphism
`Φ : N → M` that pulls `σ` back to a two-form `τ` on its source carries the Liouville measure of
`τ` on the source to that of `σ` on the target
(`TauCeti.SmoothTwoForm.IsSymplecticMapOn.map_restrict_liouvilleMeasure`). So it sends each
subset of the source onto a set of the same Liouville measure
(`TauCeti.SmoothTwoForm.IsSymplecticMapOn.liouvilleMeasure_image`), and
`∫ f dλ_σ = ∫_{Φ.source} f ∘ Φ dλ_τ` for every `f` vanishing outside the target
(`TauCeti.SmoothTwoForm.IsSymplecticMapOn.integral_liouvilleMeasure`). The manifolds `N` and `M`
may be modelled on different spaces of the same dimension; the proof restricts `Φ` to its open
source and applies `MeasurableEmbedding.map_liouvilleMeasure` there. On the standard
space `StdSpace ι` with the constant form `ω₀ = stdForm ι`, the Liouville measure is Lebesgue
measure (`SymplecticGeometry.liouvilleMeasure_constSmooth_stdForm`), so a symplectic chart from
`StdSpace (Fin n)` turns a Liouville integral into a Lebesgue integral over the chart's source
(`SymplecticGeometry.integral_liouvilleMeasure_of_isSymplecticMapOn_stdForm`). The proof of
`liouvilleMeasure_constSmooth_stdForm` follows that of Tau Ceti's
`TauCeti.SymplecticForm.liouvilleMeasure_constSmooth_stdSymplecticForm`: the Darboux basis
`SymplecticGeometry.stdDarbouxBasisOf` is the coordinate basis, reindexed, and the Haar measure
of an orthonormal basis is `volume`.

One Lebesgue integral over `StdSpace ι` is computed here, the one that the Liouville integral of
a localizing form near a fixed point comes to: for weights `wⱼ > 0` and `F` of class `C^m`
with compact support, `m` the number of elements of `ι`,
`∫ F⁽ᵐ⁾(-∑ⱼ wⱼ (xⱼ² + yⱼ²)) dz = F(0) πᵐ / ∏ⱼ wⱼ`
(`SymplecticGeometry.integral_stdSpace_iteratedDeriv_neg_sum_mul_sq`). It is
`MeasureTheory.integral_iteratedDeriv_neg_sum_mul_sq` read through
`EuclideanSpace.sumEquivProd`, which preserves Lebesgue measure
(`EuclideanSpace.volume_preserving_sumEquivProd`).

Null sets can be read off in charts. On a Lindelöf manifold, every chartwise null set in the sense
of `TauCeti.IsNullSet` is null for the Liouville measure of every two-form
(`TauCeti.IsNullSet.liouvilleMeasure_eq_zero`), the case of the volume form of
`TauCeti.RoughForm.measure_eq_zero_of_isNullSet`. In particular so is a subset of the source of
an extended chart whose image is null for an additive Haar measure on the model
(`TauCeti.SmoothTwoForm.liouvilleMeasure_eq_zero_of_subset`), by
`TauCeti.isNullSet_of_measure_extend_image_eq_zero`.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press (2017), §5.6.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 16.
-/

public section

noncomputable section

open Module MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {n : ℕ} [hn : Fact (finrank ℝ E = 2 * n)] {σ : SmoothTwoForm I M}

/-- **Integrating the symplectic volume form is integrating against the Liouville measure.** For
a fiberwise nondegenerate two-form `σ` on a manifold modelled on a space of dimension `2 * n`,
and a continuous compactly supported function `f`, the integral of the top form `f σⁿ / n!`
against the symplectic orientation is the integral of `f` against the Liouville measure. -/
theorem IsNondegenerate.integralTopForm_smul_volumeForm (h : σ.IsNondegenerate) {f : M → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    integralTopForm (h.volumeOrientation hn.out) (fun x ↦ f x • (σ.volumeForm n).val x) =
      ∫ x, f x ∂σ.liouvilleMeasure n := by
  rw [liouvilleMeasure_def]
  -- The volume form is positive exactly on the bases of the symplectic orientation.
  exact integralTopForm_smul_eq_integral_measure _ ((σ.volumeForm n).isSmoothForm.of_le bot_le)
    (signBasis_orientationAt_mul_nonneg_of_iff _
      fun _ c ↦ h.orientation_eq_orientationAt_volumeOrientation_iff hn.out c) hf hc

/-- **The symplectic volume is the total Liouville measure.** On a compact manifold modelled on a
space of dimension `2 * n`, the integral of the volume form `σⁿ / n!` of a fiberwise
nondegenerate two-form `σ` against its symplectic orientation is the Liouville measure of the
whole manifold. -/
theorem IsNondegenerate.integralTopForm_volumeForm [CompactSpace M] (h : σ.IsNondegenerate) :
    integralTopForm (h.volumeOrientation hn.out) (σ.volumeForm n).val =
      (σ.liouvilleMeasure n).real Set.univ := by
  simpa only [one_smul, integral_const, smul_eq_mul, mul_one] using
    h.integralTopForm_smul_volumeForm (n := n) (f := fun _ ↦ (1 : ℝ)) continuous_const
      (HasCompactSupport.of_compactSpace _)

/-- **Cohomologous nondegenerate forms on a surface have the same area.** On a compact
boundaryless Hausdorff manifold of dimension `2`, two fiberwise nondegenerate closed two-forms
`σ` and `τ` with the same de Rham class and the same symplectic orientation give the whole
manifold the same Liouville measure. -/
theorem liouvilleMeasure_univ_eq_of_mk_eq [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] [hk : Fact (finrank ℝ E = 2 * 1)] {τ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) (hτ : τ.IsNondegenerate) (hσc : σ ∈ closedForms I M 2)
    (hτc : τ ∈ closedForms I M 2) (ho : hσ.volumeOrientation hk.out = hτ.volumeOrientation hk.out)
    (h : deRhamCohomology.mk I 2 ⟨σ, hσc⟩ = deRhamCohomology.mk I 2 ⟨τ, hτc⟩) :
    σ.liouvilleMeasure 1 Set.univ = τ.liouvilleMeasure 1 Set.univ := by
  have harea := congrArg (deRhamCohomology.integral (hσ.volumeOrientation hk.out)) h
  rw [deRhamCohomology.integral_mk, deRhamCohomology.integral_mk] at harea
  have e₁ := hσ.integralTopForm_volumeForm (n := 1)
  have e₂ := hτ.integralTopForm_volumeForm (n := 1)
  rw [volumeForm_one] at e₁ e₂
  rw [e₁, ho, e₂] at harea
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 harea

/-! ### Null sets in charts -/

/-- **A set that is null in a chart is null for the Liouville measure.** A subset of the source
of the extended chart at `α` whose image in the chart is null for an additive Haar measure on the
model has Liouville measure zero. The set need not be measurable. -/
theorem liouvilleMeasure_eq_zero_of_subset [MeasurableSpace E] [BorelSpace E] {α : M}
    {s : Set M} (hsub : s ⊆ (extChartAt I α).source) (μ : Measure E) [μ.IsAddHaarMeasure]
    (hs : μ (extChartAt I α '' s) = 0) : σ.liouvilleMeasure n s = 0 := by
  rw [liouvilleMeasure_def]
  exact RoughForm.measure_eq_zero_of_isNullSet _ (isNullSet_of_measure_extend_image_eq_zero
    (by simpa using hsub) (IsManifold.chart_mem_maximalAtlas α) μ (by simpa using hs))

/-- **A chartwise null set is null for the Liouville measure.** On a Lindelöf manifold, a set
whose images in all extended charts are null for the additive Haar measures on the model has
Liouville measure zero for every two-form. -/
theorem _root_.TauCeti.IsNullSet.liouvilleMeasure_eq_zero [MeasurableSpace E] [BorelSpace E]
    {s : Set M} (hs : IsNullSet I s) (σ : SmoothTwoForm I M) : σ.liouvilleMeasure n s = 0 := by
  rw [liouvilleMeasure_def]
  exact RoughForm.measure_eq_zero_of_isNullSet _ hs

/-! ### Change of variables along a symplectic partial diffeomorphism -/

section PartialDiffeomorph

open Set TopologicalSpace

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [Fact (finrank ℝ E' = 2 * n)] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N]
  [HereditarilyLindelofSpace N] {τ : SmoothTwoForm J N} {Φ : PartialDiffeomorph J I N M ∞}

/-- **Liouville measure through a symplectic partial diffeomorphism.** If a partial
diffeomorphism `Φ : N → M` pulls `σ` back to `τ` on its source, then `Φ`, restricted to its
source, carries the Liouville measure of `τ` on the source to the Liouville measure of `σ` on the
target. The two manifolds may be modelled on different spaces of the same dimension `2 * n`. -/
theorem IsSymplecticMapOn.map_comap_subtypeVal_liouvilleMeasure
    (hΦ : τ.IsSymplecticMapOn σ Φ Φ.source) :
    ((τ.liouvilleMeasure n).comap (Subtype.val : Φ.source → N)).map (Φ.source.domRestrict Φ) =
      (σ.liouvilleMeasure n).restrict Φ.target := by
  -- The source as an open submanifold of `N`; `U` is `Φ.source` by definition.
  set U : Opens N := ⟨Φ.source, Φ.open_source⟩
  set g : U → M := U.carrier.domRestrict Φ
  have hg : MeasurableEmbedding g :=
    Φ.toOpenPartialHomeomorph.isOpenEmbedding_restrict.measurableEmbedding
  have hgs : ContMDiff J I ∞ g := contMDiff_subtype_iff.2 Φ.contMDiffOn
  -- `g` pulls `σ` back to the restriction of `τ` to the source.
  have hpull : SmoothForm.mpullback g hgs σ =
      SmoothForm.mpullback (Subtype.val : U → N) contMDiff_subtypeVal τ :=
    (isSymplecticMap_iff_mpullback_eq hgs).1 <| isSymplecticMapOn_univ.1 <|
      hΦ.comp ((isSymplecticMap_mpullback τ _).isSymplecticMapOn _) (fun x _ ↦ x.property)
        (fun x _ ↦ Φ.mdifferentiableAt (by simp) x.property)
        (fun _ _ ↦ mdifferentiableAt_subtypeVal)
  have h : mpullback J I g σ.val =
      (SmoothForm.mpullback (Subtype.val : U → N) contMDiff_subtypeVal τ).val := by
    rw [← hpull, SmoothForm.coe_mpullback]
  have hmap := hg.map_liouvilleMeasure (n := n) (hgs.mdifferentiable (by simp)) h
  rw [liouvilleMeasure_mpullback_subtypeVal] at hmap
  rwa [show range g = Φ.target from
    (range_domRestrict _ _).trans Φ.toPartialEquiv.image_source_eq_target] at hmap

/-- **Liouville measure through a symplectic partial diffeomorphism.** If a partial
diffeomorphism `Φ : N → M` pulls `σ` back to `τ` on its source, then it carries the Liouville
measure of `τ` restricted to its source to the Liouville measure of `σ` restricted to its
target. -/
theorem IsSymplecticMapOn.map_restrict_liouvilleMeasure (hΦ : τ.IsSymplecticMapOn σ Φ Φ.source) :
    ((τ.liouvilleMeasure n).restrict Φ.source).map Φ =
      (σ.liouvilleMeasure n).restrict Φ.target := by
  have hs := Φ.open_source.measurableSet
  have hΦm : AEMeasurable Φ ((τ.liouvilleMeasure n).restrict Φ.source) :=
    Φ.contMDiffOn.continuousOn.aemeasurable hs
  rw [← map_comap_subtypeVal hs] at hΦm ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hΦm (measurable_subtypeVal.aemeasurable)]
  exact hΦ.map_comap_subtypeVal_liouvilleMeasure

/-- **Liouville measure of an image under a symplectic partial diffeomorphism.** If a partial
diffeomorphism `Φ : N → M` pulls `σ` back to `τ` on its source, then it sends each
subset `s` of its source onto a set whose Liouville measure for `σ` is that of `s` for `τ`. -/
theorem IsSymplecticMapOn.liouvilleMeasure_image (hΦ : τ.IsSymplecticMapOn σ Φ Φ.source)
    {s : Set N} (hsub : s ⊆ Φ.source) :
    σ.liouvilleMeasure n (Φ '' s) = τ.liouvilleMeasure n s := by
  have hg : MeasurableEmbedding (Φ.source.domRestrict Φ) :=
    Φ.toOpenPartialHomeomorph.isOpenEmbedding_restrict.measurableEmbedding
  have himg : Φ '' s = Φ.source.domRestrict Φ '' (Subtype.val ⁻¹' s) := by
    rw [image_domRestrict, inter_eq_left.2 hsub]
  have hval : (Subtype.val : Φ.source → N) '' (Subtype.val ⁻¹' s) = s := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hsub]
  have ht : Φ '' s ⊆ Φ.target :=
    (image_mono hsub).trans Φ.toPartialEquiv.image_source_eq_target.le
  rw [← Measure.restrict_eq_self _ ht, ← hΦ.map_comap_subtypeVal_liouvilleMeasure, himg,
    hg.map_apply, preimage_image_eq _ hg.injective,
    (MeasurableEmbedding.subtypeVal Φ.open_source.measurableSet).comap_apply, hval]

/-- **Integrals against the Liouville measure through a symplectic partial diffeomorphism.** If a
partial diffeomorphism `Φ : N → M` pulls `σ` back to `τ` on its source, then a function `f` that
vanishes outside the target of `Φ` has the same integral against the Liouville measure of `σ` as
`f ∘ Φ` has over the source against the Liouville measure of `τ`. -/
theorem IsSymplecticMapOn.integral_liouvilleMeasure {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hΦ : τ.IsSymplecticMapOn σ Φ Φ.source) {f : M → F}
    (hf : ∀ x ∉ Φ.target, f x = 0) :
    ∫ x, f x ∂σ.liouvilleMeasure n = ∫ z in Φ.source, f (Φ z) ∂τ.liouvilleMeasure n := by
  have hg : MeasurableEmbedding (Φ.source.domRestrict Φ) :=
    Φ.toOpenPartialHomeomorph.isOpenEmbedding_restrict.measurableEmbedding
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf,
    ← hΦ.map_comap_subtypeVal_liouvilleMeasure, hg.integral_map,
    ← integral_subtype_comap Φ.open_source.measurableSet]
  simp only [domRestrict_apply]

end PartialDiffeomorph

section Volume

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {σ : SmoothTwoForm I M}

/-- **The symplectic volume is positive.** On a nonempty compact manifold modelled on a space of
dimension `2 * n`, the integral of the volume form `σⁿ / n!` of a fiberwise nondegenerate
two-form `σ` against its symplectic orientation is positive. This includes `n = 0`, where the
manifold is a nonempty finite set of points. -/
theorem IsNondegenerate.integralTopForm_volumeForm_pos [CompactSpace M] [Nonempty M]
    (h : σ.IsNondegenerate) (hn : finrank ℝ E = 2 * n) :
    0 < integralTopForm (h.volumeOrientation hn) (σ.volumeForm n).val := by
  borelize M
  have : Fact (finrank ℝ E = 2 * n) := ⟨hn⟩
  have := h.isOpenPosMeasure_liouvilleMeasure (n := n)
  rw [h.integralTopForm_volumeForm, measureReal_def]
  exact ENNReal.toReal_pos (isOpen_univ.measure_pos _ Set.univ_nonempty).ne' (measure_ne_top _ _)

/-- **The square of a nondegenerate two-form on a closed four-manifold has positive integral.**
On a nonempty compact manifold modelled on a space of dimension `2 + 2`, the integral of `σ ∧ σ`,
for a fiberwise nondegenerate two-form `σ`, against the symplectic orientation
`IsNondegenerate.orientation` of `σ` is positive, since `σ ∧ σ` is twice the volume form
`σ² / 2!`. -/
theorem IsNondegenerate.integralTopForm_wedge_self_pos [CompactSpace M] [Nonempty M]
    (h : σ.IsNondegenerate) (hE : finrank ℝ E = 2 + 2) :
    0 < integralTopForm (h.orientation hE) (SmoothForm.wedge σ σ).val := by
  have hvol : (SmoothForm.wedge σ σ).val = (2 : ℝ) • (σ.volumeForm 2).val := by
    funext x
    rw [Pi.smul_apply, volumeForm_apply, smul_smul, SmoothForm.coe_wedge, RoughForm.wedge_def,
      RoughForm.wedgeWith_apply', ContinuousAlternatingMap.wedgePow_succ,
      ContinuousAlternatingMap.wedgePow_one]
    norm_num
  have hpos := h.integralTopForm_volumeForm_pos (n := 2) hE
  rw [h.volumeOrientation_eq_orientation] at hpos
  rw [hvol, integralTopForm_smul]
  -- `hpos` is about the orientation indexed by `Fin (2 * 2)` and the goal about the one indexed
  -- by `Fin (2 + 2)`; the two indices are equal by computation.
  exact mul_pos two_pos hpos

/-- **A nondegenerate two-form on a closed manifold is not exact.** On a nonempty compact
Hausdorff boundaryless manifold modelled on a space of dimension `2 * n` with `n ≠ 0`, a fiberwise
nondegenerate two-form `σ` is not the exterior derivative of a one-form. In particular a
symplectic form on such a manifold has a nonzero de Rham class. If `σ` were exact, then so would
be its volume form `σⁿ / n!`, whose integral would then vanish by Stokes' theorem, while it is
positive. The hypothesis `n ≠ 0` is needed: on a manifold of dimension `0`, every two-form is
zero, hence exact, and nondegenerate. -/
theorem IsNondegenerate.notMem_exactForms [CompactSpace M] [Nonempty M] [T2Space M]
    [BoundarylessManifold I M] (h : σ.IsNondegenerate) (hn : finrank ℝ E = 2 * n) (hn₀ : n ≠ 0) :
    σ ∉ exactForms I M 2 := by
  intro hσ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn₀
  have hvol : σ.volumeForm (m + 1) ∈ exactForms I M (2 * (m + 1)) := by
    have hw := Submodule.smul_mem _ ((m + 1).factorial : ℝ)⁻¹
      (SmoothForm.wedgePow_succ_mem_exactForms hσ m)
    rwa [wedgePow_eq_factorial_smul_volumeForm, smul_smul, inv_mul_cancel₀ (by positivity),
      one_smul] at hw
  exact (h.integralTopForm_volumeForm_pos hn).ne'
    (integralTopForm_eq_zero_of_mem_exactForms _ hvol)

end Volume

end SmoothTwoForm

end TauCeti

namespace SymplecticGeometry

open TauCeti

/-! ### The standard symplectic space -/

/-- **The Liouville measure of the standard symplectic space is Lebesgue measure.** On
`StdSpace ι`, of dimension `2 * m`, with the constant standard form `ω₀ = ∑ᵢ dxᵢ ∧ dyᵢ`, the
Liouville measure `|ω₀ᵐ / m!|` is `volume`. -/
theorem liouvilleMeasure_constSmooth_stdForm {ι : Type*} [Fintype ι] {m : ℕ}
    [hm : Fact (finrank ℝ (StdSpace ι) = 2 * m)] :
    (stdForm ι).constSmooth.liouvilleMeasure m = volume := by
  have hι : Fintype.card ι = m := by
    have := hm.out
    rw [finrank_stdSpace] at this
    omega
  rw [SymplecticForm.liouvilleMeasure_constSmooth _
      (isDarbouxBasis_stdDarbouxBasisOf (Fintype.equivFinOfCardEq hι).symm),
    stdDarbouxBasisOf_eq_reindex, Basis.addHaar_reindex, OrthonormalBasis.addHaar_eq_volume]

/-- For weights `wⱼ > 0` and `F` of class `C^m` with compact support, where `m` is the number of
elements of `ι`, the integral over `StdSpace ι` of `F⁽ᵐ⁾(-∑ⱼ wⱼ (xⱼ² + yⱼ²))` is
`F 0 * π ^ m / ∏ⱼ wⱼ`. -/
theorem integral_stdSpace_iteratedDeriv_neg_sum_mul_sq {ι : Type*} [Fintype ι] {F : ℝ → ℝ}
    (hF : ContDiff ℝ (Fintype.card ι) F) (hFc : HasCompactSupport F) {w : ι → ℝ}
    (hw : ∀ j, 0 < w j) :
    ∫ z : StdSpace ι, iteratedDeriv (Fintype.card ι) F (-∑ j, w j * (z.x j ^ 2 + z.y j ^ 2)) =
      F 0 * Real.pi ^ Fintype.card ι / ∏ j, w j := by
  rw [← integral_iteratedDeriv_neg_sum_mul_sq hF hFc hw,
    ← (EuclideanSpace.volume_preserving_sumEquivProd _ _).integral_comp
      EuclideanSpace.sumEquivProd.toHomeomorph.measurableEmbedding]
  simp only [StdSpace.sumEquivProd_apply_fst, StdSpace.sumEquivProd_apply_snd]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {n : ℕ} [Fact (finrank ℝ E = 2 * n)] {σ : SmoothTwoForm I M}

/-- **Integrals against the Liouville measure through a symplectic chart.** If a partial
diffeomorphism `Φ` from `StdSpace (Fin n)` to `M` pulls `σ` back to the standard form on its
source, then a function `f` that vanishes outside the target of `Φ` has the same integral against
the Liouville measure of `σ` as `f ∘ Φ` has over the source against Lebesgue measure. -/
theorem integral_liouvilleMeasure_of_isSymplecticMapOn_stdForm
    {Φ : PartialDiffeomorph 𝓘(ℝ, StdSpace (Fin n)) I (StdSpace (Fin n)) M ∞}
    (hΦ : SmoothTwoForm.IsSymplecticMapOn (stdForm (Fin n)).constSmooth σ Φ Φ.source)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F}
    (hf : ∀ x ∉ Φ.target, f x = 0) :
    ∫ x, f x ∂σ.liouvilleMeasure n = ∫ z in Φ.source, f (Φ z) := by
  have : Fact (finrank ℝ (StdSpace (Fin n)) = 2 * n) := ⟨by rw [finrank_stdSpace, Fintype.card_fin]⟩
  rw [hΦ.integral_liouvilleMeasure hf, liouvilleMeasure_constSmooth_stdForm]

end SymplecticGeometry

end
