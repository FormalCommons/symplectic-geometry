/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Closed
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Attachment
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Neck.Closed
import TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus.Energy
import TauCeti.Topology.Algebra.Order.Field
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Neck energy in an outer rescaling for Floer data at converging parameters

Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let the Floer data `J_p(z, x)`,
`K_{s,p}`, `K_{t,p}` depend on a parameter `p` of a finite-dimensional real normed space `P`, as in
`SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/Neck/Closed.lean`: jointly `C²` on
`W × (chart target)` for an open set `W ⊆ P × (ℝ × ℝ)`, tamed by `ω`, uniformly tame with respect
to an injective differentiable map `e : M → F`, and with Hamiltonian vector fields bounded through
`e`, over `C × D ⊆ W` for compact windows `C` of parameters and `D` of the domain.

This file proves that no energy is lost in the neck between a bubble and its bubbling point inside
an outer rescaling, for solutions `uₙ` of the Floer equation for the data at parameters `pₙ ∈ C`
that may change with `n`:

* `IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested_parametric`,
  in the namespace `TauCeti.SmoothTwoForm`: there is `δ > 0`, depending only on the data over
  `C × D`, such that if the annuli
  `εₙ / 4 ≤ |w - sₙ| ≤ 2ρ κₙ` eventually carry energy less than `δ` and the inner and outer
  collars of the necks eventually carry little energy, then so do the necks
  `R εₙ ≤ |w - sₙ| ≤ r κₙ`, for large `R` and then small `r > 0`.

This is the form in which the bound applies to the levels of a bubble tree of maps that solve the
Floer equation at parameters converging in `C`, such as the trajectory cylinders of a family of
Floer trajectories.

The proof adapts that of Tau Ceti's
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested`
(in the namespace `TauCeti.SmoothTwoForm` of
`TauCeti/Geometry/Symplectic/Floer/Compactness/Attachment.lean`), which uses the data only
through the collar control in a closed manifold and through bounds for each map. Here the collar
control is the one uniform over `C`,
`IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le_add_sq_parametric`, in the same
namespace, and the bounds for each map are applied with the data at `pₙ`. The step that Tau
Ceti's proof uses as it stands,
`TauCeti.SmoothTwoForm.eventually_eventually_mul_sq_lt_of_annulus_subset`, is
copied from Tau Ceti in `SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/Attachment.lean`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (the energy of the necks in the soft rescaling) and Section 8.1 (the inhomogeneous
  equation).
* [T. H. Parker and J. G. Wolfson, *Pseudo-holomorphic maps and bubble trees*][ParkerWolfson1993]
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ω : SmoothTwoForm I M}
  {Ks Kt : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **No energy is lost in the neck between a bubble and its bubbling point in an outer rescaling,
for Floer data at parameters in a compact window.** Under the hypotheses on the data of
`IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le_add_sq_parametric`, there is
`δ > 0` with the following property. Let `uₙ`, indexed along a filter `l`, be eventually `C³`
solutions, on open sets `Ωₙ ⊆ D`, of the Floer equation for the data at parameters `pₙ`, with
eventually `pₙ ∈ C`, read in the complex coordinate `w`. Let `sₙ` be centres, `κₙ` eventually
positive outer scales and `εₙ` scales with `εₙ / κₙ → 0⁺`, and let `ρ > 0`. Suppose that the
annulus `εₙ / 4 ≤ |w - sₙ| ≤ 2ρ κₙ` eventually lies in `Ωₙ` and carries energy less than `δ`, that
for every `η > 0` and all large `R` the inner collars `R εₙ / 2 ≤ |w - sₙ| ≤ 3 R εₙ / 2` eventually
carry energy less than `η`, and that for every `η > 0` and all small `r > 0` the outer collars
`r κₙ / 2 ≤ |w - sₙ| ≤ 3 r κₙ / 2` eventually carry energy less than `η`. Then for every `η > 0`,
for all large `R` and then all small `r > 0`, the necks `R εₙ ≤ |w - sₙ| ≤ r κₙ` eventually carry
energy less than `η`. The threshold `δ` does not depend on the parameters.

This is Tau Ceti's
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested` for data
that depend on a parameter. Tau Ceti's theorem asks the structures to be tamed on an open
neighbourhood of `D`; here they are asked to be tamed on `C × D` only. -/
theorem
    IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hC : IsCompact C) (hD : IsCompact D) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J p z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ ⦃p : ι → P⦄ ⦃u : ι → ℝ × ℝ → M⦄
      ⦃Ω : ι → Set (ℝ × ℝ)⦄ ⦃s : ι → ℂ⦄ ⦃ε κ : ι → ℝ⦄ ⦃ρ : ℝ⦄,
      Tendsto (fun n ↦ ε n / κ n) l (𝓝[>] 0) → (∀ᶠ n in l, 0 < κ n) → 0 < ρ →
      (∀ᶠ n in l, p n ∈ C) → (∀ᶠ n in l, IsOpen (Ω n)) → (∀ᶠ n in l, Ω n ⊆ D) →
      (∀ᶠ n in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in l, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ᶠ n in l, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * (ρ * κ n)},
        equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ n in l, ∫ w in {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * (ρ * κ n)},
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in l,
        ∫ w in {w : ℂ | R * ε n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (R * ε n) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∫ w in {w : ℂ | r * κ n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η) →
      ∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∫ w in {w : ℂ | R * ε n ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ r * κ n},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η := by
  obtain ⟨δ, hδ, C', hC'⟩ := hω.exists_pos_exists_forall_setIntegral_annulus_le_add_sq_parametric
    he he_inj hW hC hD hCDW hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, fun ι l p u Ω s ε κ ρ hεκ hκ hρ hp hΩ hΩD hu hfl hAΩ hE hin hout η hη ↦ ?_⟩
  -- Collars of energy less than `η'` and `(r κₙ)² < η'` give a neck of energy at most
  -- `3 |C'| η' < η`.
  set η' := η / (3 * (|C'| + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  have hCη : |C'| * (3 * η') < η := by
    have h1 : |C'| + 1 ≠ 0 := by positivity
    have h2 : 3 * η' * (|C'| + 1) = η := by
      rw [hη']
      field_simp
    nlinarith
  filter_upwards [hin η' hη'0, eventually_ge_atTop 1] with R hR hR1
  filter_upwards [hout η' hη'0, Ioo_mem_nhdsGT hρ, eventually_eventually_mul_sq_lt_of_annulus_subset
    hD.isBounded hρ hεκ hκ hΩD hAΩ (lt_min hη'0 hδ)] with r hr hrρ hr2
  filter_upwards [hR, hr, hp, hΩ, hΩD, hu, hfl, hAΩ, hE, hκ, hr2, hεκ self_mem_nhdsWithin,
    eventually_mul_le_mul_of_tendsto_div (tendsto_nhds_of_tendsto_nhdsWithin hεκ) hκ R hrρ.1]
    with n hRn hrn hpn hΩn hΩDn hun hfln hAΩn hEn hκn hb2 (hεκn : 0 < ε n / κ n) hRrn
  have hεn : 0 < ε n := (div_pos_iff_of_pos_right hκn).1 hεκn
  have hR0 : 0 < R * ε n := mul_pos (by linarith) hεn
  have hRε : ε n ≤ R * ε n := le_mul_of_one_le_left hεn.le hR1
  have hrκ : r * κ n ≤ ρ * κ n := mul_le_mul_of_nonneg_right hrρ.2.le hκn.le
  -- The annulus `R εₙ / 4 ≤ |w - sₙ| ≤ 2 r κₙ` around the neck lies in the soft rescaling
  -- annulus, so its energy is at most that of the soft rescaling annulus.
  have hAΩ' : ∀ w ∈ {w : ℂ | R * ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * (r * κ n)},
      equivRealProdCLM w ∈ Ω n :=
    fun w hw ↦ hAΩn w ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hi := integrableOn_floerEnergyDensity_annulus (V := Ω n)
    (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXs α).continuousOn
      fun y hy ↦ ⟨hCDW ⟨hpn, hΩDn hy.1⟩, hy.2⟩)
    (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXt α).continuousOn
      fun y hy ↦ ⟨hCDW ⟨hpn, hΩDn hy.1⟩, hy.2⟩) hΩn subset_rfl (hun.of_le (by norm_num)) hAΩn
  have hJ' (y) (hy : y ∈ Ω n) := hJt (p n) hpn y (hΩDn hy) (u n y)
  have hneck := hC' hpn hR0 hRrn hΩn hΩDn hun hfln hAΩ'
    ((hω.setIntegral_annulus_le_setIntegral_annulus hfln hJ' hAΩn hi
      (setOf_le_norm_sub_le_subset (by linarith) (by linarith))).trans_lt hEn)
    (hb2.trans_le (min_le_right _ _))
  have hin0 := setIntegral_nonneg_of_ae_restrict (hω.ae_nonneg_floerEnergyDensity_annulus
    hfln hJ' (w₀ := s n) (r₁ := R * ε n / 2) (r₂ := 3 * (R * ε n) / 2)
    fun w hw ↦ hAΩ' w ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  have hout0 := setIntegral_nonneg_of_ae_restrict (hω.ae_nonneg_floerEnergyDensity_annulus
    hfln hJ' (w₀ := s n) (r₁ := r * κ n / 2) (r₂ := 3 * (r * κ n) / 2)
    fun w hw ↦ hAΩ' w ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  have hr2' : (r * κ n) ^ 2 < η' := hb2.trans_le (min_le_left _ _)
  refine hneck.trans_lt (lt_of_le_of_lt ?_ hCη)
  nlinarith [le_abs_self C', abs_nonneg C']

end TauCeti.SmoothTwoForm

end
