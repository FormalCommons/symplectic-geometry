/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.UniformData
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Neck.Energy
import TauCeti.Topology.Algebra.Order.Field

/-!
# Vanishing energy of the neck between a bubble level and a child level

Let `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level of a bubble tree (Tau Ceti's
`TauCeti.SmoothTwoForm.IsBubbleLevel`) and
`IsBubbleLevel … u (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z ε'' s'' Z'' v'' q'' m'' a''`
a child level at a bubbling point `z`. Write `κₙ = εₙ ε'ₙ` and `σₙ = sₙ + εₙ s'ₙ + κₙ s''ₙ`. This
file shows that the energy of the maps `uₙ` over the necks `R κₙ ε''ₙ ≤ |w - σₙ| ≤ r κₙ` of `ℂ`
tends to `0`, for large `R` and then small `r > 0`, when the `uₙ` solve the Floer equation for
data at parameters `pₙ` in a compact window, and the three neck bounds `outer`, `annulus` and
`inner` of `TauCeti.SmoothTwoForm.IsBubbleTreeNeck`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck.lean`) hold for the
pair of levels.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_parametric`:
  for Floer data over a parameter, uniformly tame over a window `C × D` with `C` and `D` compact
  (`IsNondegenerate.IsUniformFloerData`), there is a threshold `δ₀ > 0` such that the neck between
  a level and a child level, whose annulus bound holds with a threshold `δ ≤ δ₀`, eventually
  carries arbitrarily little energy.

## Proof

This is the library's
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested_parametric`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/Neck/Energy.lean`), applied about the
centres `σₙ` with the child scales `8 κₙ ε''ₙ` and the outer scales `κₙ`. The ratio of the two is
`8 ε''ₙ`, which tends to `0⁺` since the scales of the child level do. With these scales the
annulus of that theorem is the one of the bound `annulus`, its outer collars are those of the bound
`outer`, and its inner collars at `R` are those of the bound `inner` at `8 R`; its necks at `R`
are the necks above at `8 R`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (the energy of the necks in the soft rescaling) and the proof of Theorem 5.3.1 (the
  bubble tree).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

open Complex (equivRealProdCLM)

namespace TauCeti.SmoothTwoForm

variable {E H M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {Ks Kt : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **No energy is lost in the neck between a bubble level and a child level, for Floer data at
parameters in a compact window.** Let the Floer data `J_p`, `K_{s,p}`, `K_{t,p}` be uniformly tame
over a window `C × D` of parameters and domain points, with `C` and `D` compact
(`IsNondegenerate.IsUniformFloerData`). Then there is `δ₀ > 0`, depending only on the data, with
the following property.

Let `uₙ` be eventually `C³` solutions, on open sets `Ωₙ ⊆ D`, of the Floer equation for the data at
parameters `pₙ`, with eventually `pₙ ∈ C`. Let `κₙ = εₙ ε'ₙ` be eventually positive, and let
`IsBubbleLevel … u (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z ε'' s'' Z'' v'' q'' m'' a''`
be a level for the data `K_{pₙ}`, such as a child at `z` of a level
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a`. Write `σₙ = sₙ + εₙ s'ₙ + κₙ s''ₙ`, and read the
annuli of `ℂ` about `σₙ` through `Complex.equivRealProdCLM`. Suppose that the three neck bounds of
`IsBubbleTreeNeck` hold for this pair, the second with a threshold `δ ≤ δ₀`:

* for every `η' > 0` and small `r > 0`, the annuli `r κₙ / 2 ≤ |w - σₙ| ≤ 3 r κₙ / 2` eventually
  carry energy less than `η'` (the bound `outer`);
* for small `ρ > 0`, the annuli `2 κₙ ε''ₙ ≤ |w - σₙ| ≤ 2 ρ κₙ` eventually lie in `Ωₙ` and carry
  energy less than `δ` (the bound `annulus`, which `IsBubbleTreeNeck` gives when `m' z ≤ a'' + η`);
* for every `η' > 0` and large `R`, the annuli `R κₙ ε''ₙ / 2 ≤ |w - σₙ| ≤ 3 R κₙ ε''ₙ / 2`
  eventually carry energy less than `η'` (the bound `inner`).

Then for every `η' > 0`, for large `R` and then small `r > 0`, the necks
`R κₙ ε''ₙ ≤ |w - σₙ| ≤ r κₙ` eventually carry energy less than `η'`.

These are the soft-rescaling hypotheses of Tau Ceti's neck theorem
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested` at the child
scale `8 κₙ ε''ₙ` and the outer scale `κₙ`. Of the child level, only the convergence `ε''ₙ → 0⁺`
of its scales is used, and the parent level is not used at all. -/
theorem
    IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ₀ > 0, ∀ ⦃G : Type*⦄ [NormedAddCommGroup G] ⦃J₀ : SmoothAlmostComplexStructure I M⦄
      ⦃e₀ : M → G⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃Ω : ℕ → Set (ℝ × ℝ)⦄ ⦃s s' s'' : ℕ → ℝ × ℝ⦄
      ⦃ε ε' ε'' : ℕ → ℝ⦄ ⦃z : ℝ × ℝ⦄ ⦃Z'' : Finset (ℝ × ℝ)⦄ ⦃v'' : ℝ × ℝ → M⦄ ⦃q'' : M⦄
      ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a'' δ : ℝ⦄,
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e₀ u (fun n ↦ s n + ε n • s' n)
        (fun n ↦ ε n * ε' n) z ε'' s'' Z'' v'' q'' m'' a'' →
      (∀ᶠ n in atTop, 0 < ε n * ε' n) → δ ≤ δ₀ →
      (∀ᶠ n in atTop, p n ∈ C) → (∀ᶠ n in atTop, IsOpen (Ω n)) → (∀ᶠ n in atTop, Ω n ⊆ D) →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in atTop, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ η' > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ |
            r * (ε n * ε' n) / 2 ≤
              ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
            ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
              3 * (r * (ε n * ε' n)) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η') →
      (∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop,
        (∀ w ∈ {w : ℂ |
            2 * (ε n * ε' n * ε'' n) ≤
              ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
            ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
              2 * (ρ * (ε n * ε' n))}, equivRealProdCLM w ∈ Ω n) ∧
        ∫ w in {w : ℂ |
            2 * (ε n * ε' n * ε'' n) ≤
              ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
            ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
              2 * (ρ * (ε n * ε' n))},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < δ) →
      (∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ |
            R * (ε n * ε' n * ε'' n) / 2 ≤
              ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
            ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
              3 * (R * (ε n * ε' n * ε'' n)) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η') →
      ∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ |
            R * (ε n * ε' n * ε'' n) ≤
              ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
            ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
              r * (ε n * ε' n)},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η' := by
  obtain ⟨δ₀, hδ₀, hneck⟩ :=
    hω.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested_parametric he he_inj
      hC hD hF
  refine ⟨δ₀, hδ₀, fun G _ J₀ e₀ p u Ω s s' s'' ε ε' ε'' z Z'' v'' q'' m'' a'' δ hc hκ hδ hp hΩ
    hΩD hu hfl hout hann hin η' hη' ↦ ?_⟩
  -- The ratio `8 κₙ ε''ₙ / κₙ = 8 ε''ₙ` of the child scale to the outer scale tends to `0⁺`.
  have hratio : Tendsto (fun n ↦ 8 * (ε n * ε' n * ε'' n) / (ε n * ε' n)) atTop (𝓝[>] 0) := by
    refine ((tendsto_const_mul_nhdsGT_zero (by norm_num : (0 : ℝ) < 8)).comp
      hc.tendsto_scale).congr' ?_
    filter_upwards [hκ] with n hκn
    simp only [comp_apply]
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hκn.ne']
  obtain ⟨ρ, hρn, hρ⟩ := (hann.and self_mem_nhdsWithin).exists
  -- The inner collars at `R` for the child scale `8 κₙ ε''ₙ` are those of `inner` at `8 R`, and
  -- the necks at `R / 8` are the necks of the statement at `R`.
  have h8R := tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 8)
  have hR8 := tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 8)
  have hin' (η : ℝ) (hη : 0 < η) := (h8R.eventually (hin η hη)).mono fun R hR ↦ by
    simpa only [id_eq, show ∀ x : ℝ, 8 * R * x = R * (8 * x) from fun x ↦ by ring] using hR
  refine (hR8.eventually (hneck (p := p) (u := u) (Ω := Ω)
    (s := fun n ↦ equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n))
    (ε := fun n ↦ 8 * (ε n * ε' n * ε'' n)) (κ := fun n ↦ ε n * ε' n) hratio hκ hρ hp hΩ hΩD hu
    hfl ?_ ?_ hin' hout η' hη')).mono fun R hR ↦ ?_
  · filter_upwards [hρn] with n hn w hw
    exact hn.1 w ⟨by linarith [hw.1], hw.2⟩
  · filter_upwards [hρn] with n hn
    simpa only [show 8 * (ε n * ε' n * ε'' n) / 4 = 2 * (ε n * ε' n * ε'' n) by ring] using
      hn.2.trans_le hδ
  · simpa only [id_eq, show ∀ x : ℝ, R / 8 * (8 * x) = R * x from fun x ↦ by field_simp] using hR

end TauCeti.SmoothTwoForm

end
