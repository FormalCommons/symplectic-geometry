/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Chart.Deriv
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection

/-!
# Sobolev sections of order `k + 1` regarded as sections of order one

Let `C : TauCeti.SectionChartData E F S` be chart data. A Sobolev section of order `k + 1`,
an element of `C.sobolevSections μ p (k + 1)`, is also one of order one, by forgetting its `k`
highest weak derivatives (`TauCeti.SectionChartData.toOrderOne`). This does not change its chart
data (`TauCeti.SectionChartData.chartValueL_toOrderOne`), and the order-one weak derivative
`TauCeti.SectionChartData.chartDerivL` of the section regarded as one of order one is, almost
everywhere, the function assembled from the order-`k` components
`TauCeti.SectionChartData.chartDerivDataL` of its weak derivative
(`TauCeti.SectionChartData.sum_value_chartDerivDataL_ae_eq_chartDerivL_toOrderOne`). This lets a
statement about the weak derivative at order one, such as its transformation on chart overlaps,
be used at every order. Since a Sobolev section is determined by its chart data, the map is
injective (`TauCeti.SectionChartData.toOrderOne_injective`), and for a finite bundle atlas it
sends the Sobolev section of a `C^{k+1}` section to the Sobolev section of order one of the same
section (`TauCeti.SobolevSection.toOrderOne_ofContMDiffSection`).

The definition and the first lemma generalize the private `toOrderOne` and
`chartValueL_toOrderOne` of Tau Ceti's
`Geometry/Manifold/VectorBundle/Sobolev/FirstOrder/HigherOrder.lean` from the Sobolev
sections of a finite bundle atlas to those of any chart data.
`TauCeti.SectionChartData.sum_value_chartDerivDataL_ae_eq_chartDerivL_toOrderOne` is the
order-`k` counterpart of
`TauCeti.SectionChartData.sum_value_chartDerivDataL_zero_ae_eq_chartDerivL`, and is proved in the
same way, by uniqueness of weak derivatives.
`TauCeti.SobolevSection.toOrderOne_ofContMDiffSection` is the counterpart of Tau Ceti's
`TauCeti.SobolevSection.lowerOrdersL_ofContMDiffSection`, and is proved in the same way, by
comparing chart data.

## Main definitions

* `TauCeti.SectionChartData.toOrderOne`: the continuous linear map regarding a Sobolev section of
  order `k + 1` as one of order one.

## Main results

* `TauCeti.SectionChartData.chartValueL_toOrderOne`: the chart data are unchanged.
* `TauCeti.SectionChartData.sum_value_chartDerivDataL_ae_eq_chartDerivL_toOrderOne`: the
  order-one weak derivative is assembled from the order-`k` components `chartDerivDataL`.
* `TauCeti.SectionChartData.toOrderOne_injective`: the map is injective.
* `TauCeti.SobolevSection.toOrderOne_ofContMDiffSection`: the map preserves the underlying
  `C^{k+1}` section.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped ENNReal

universe u

namespace TauCeti

namespace SectionChartData

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {S : Type*} [AddCommGroup S] [Module ℝ S] (C : SectionChartData E F S)
  (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- A Sobolev section of order `k + 1` regarded as one of order one, by forgetting its `k`
highest weak derivatives: `TauCeti.SectionChartData.lowerOrdersL` from order `1 + k`, read on the
sections of order `k + 1`. -/
def toOrderOne : C.sobolevSections μ p (k + 1) →L[ℝ] C.sobolevSections μ p 1 :=
  (Nat.add_comm 1 k).rec (motive := fun n _ ↦ C.sobolevSections μ p n →L[ℝ] C.sobolevSections μ p 1)
    (C.lowerOrdersL μ p 1 k)

theorem toOrderOne_def (w : C.sobolevSections μ p (k + 1)) :
    C.toOrderOne μ p k w = C.lowerOrdersL μ p 1 k ((Nat.add_comm k 1) ▸ w) := by
  -- Transporting a map along an equality of orders precomposes it with the reverse transport.
  have key {a b : ℕ} (h : a = b) (L : C.sobolevSections μ p a →L[ℝ] C.sobolevSections μ p 1)
      (w : C.sobolevSections μ p b) :
      h.rec (motive := fun n _ ↦ C.sobolevSections μ p n →L[ℝ] C.sobolevSections μ p 1) L w =
        L (h.symm ▸ w) := by
    subst h
    rfl
  exact key (Nat.add_comm 1 k) _ w

/-- Regarding a Sobolev section of order `k + 1` as one of order one does not change its reading
in any chart. -/
@[simp]
theorem chartValueL_toOrderOne (w : C.sobolevSections μ p (k + 1)) (i : Fin C.n) :
    C.chartValueL μ p 1 i (C.toOrderOne μ p k w) = C.chartValueL μ p (k + 1) i w := by
  rw [toOrderOne_def, chartValueL_lowerOrdersL, chartValueL_eqRec]

/-- Regarding Sobolev sections of order `k + 1` as sections of order one is injective. -/
theorem toOrderOne_injective : Function.Injective (C.toOrderOne μ p k) := fun w w' h ↦
  eq_of_chartValueL_ae_eq fun i ↦ by
    have := congrArg (fun v : C.sobolevSections μ p 1 ↦ C.chartValueL μ p 1 i v) h
    simp only [chartValueL_toOrderOne] at this
    rw [this]

/-- Almost everywhere on the image of chart `i`, the function assembled from the order-`k`
components `chartDerivDataL` of the weak derivative of a Sobolev section `w` of order `k + 1` is
the order-one weak derivative `chartDerivL` of `w` regarded as a section of order one. -/
theorem sum_value_chartDerivDataL_ae_eq_chartDerivL_toOrderOne (i : Fin C.n)
    (w : C.sobolevSections μ p (k + 1)) :
    (fun y ↦ ∑ a, Wkp.value k (C.chartDerivDataL μ p k i w a) y • finBasis ℝ (E →L[ℝ] F) a)
      =ᵐ[μ.restrict (C.image i)] C.chartDerivL μ p i (C.toOrderOne μ p k w) := by
  have hDu := C.hasWeakFDerivOn_chartValueL_chartDerivDataL μ p k i w
  rw [← chartValueL_toOrderOne] at hDu
  exact hDu.ae_eq (C.hasWeakFDerivOn_chartValueL μ p i (C.toOrderOne μ p k w))

end SectionChartData

namespace SobolevSection

open scoped Manifold ContDiff

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (Bundle.TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas E M F V) (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (k : ℕ)

/-- Regarding the Sobolev section of order `k + 1` of a `C^{k+1}` section `s` as a section of
order one gives the Sobolev section of order one of `s`, regarded as a `C¹` section. -/
theorem toOrderOne_ofContMDiffSection
    [IsManifold 𝓘(ℝ, E) (1 : ℕ) M] [ContMDiffVectorBundle (1 : ℕ) F V 𝓘(ℝ, E)]
    [IsManifold 𝓘(ℝ, E) (k + 1 : ℕ) M] [ContMDiffVectorBundle (k + 1 : ℕ) F V 𝓘(ℝ, E)]
    (s : Cₛ^(k + 1 : ℕ)⟮𝓘(ℝ, E); F, V⟯) :
    A.sectionChartData.toOrderOne μ p k (ofContMDiffSection A μ p (k + 1) s) =
      ofContMDiffSection A μ p 1
        ⟨s, s.contMDiff.of_le (by exact_mod_cast Nat.le_add_left 1 k)⟩ := by
  refine SectionChartData.eq_of_chartValueL_ae_eq fun i ↦ ?_
  have h₁ := chartValueL_ofContMDiffSection_ae A μ p 1
    ⟨s, s.contMDiff.of_le (by exact_mod_cast Nat.le_add_left 1 k)⟩ i
  simp only [ContMDiffSection.coeFn_mk] at h₁
  rw [SectionChartData.chartValueL_toOrderOne]
  exact (chartValueL_ofContMDiffSection_ae A μ p (k + 1) s i).trans h₁.symm

end SobolevSection

end TauCeti

end
