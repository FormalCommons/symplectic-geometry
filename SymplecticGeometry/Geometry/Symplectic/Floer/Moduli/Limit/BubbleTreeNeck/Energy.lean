/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.UniformData
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import SymplecticGeometry.Analysis.Complex.EquivRealProd
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Neck.Energy
import SymplecticGeometry.Topology.Algebra.Order.Field

/-!
# Vanishing energy of the neck between a bubble level and a child level

Let `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level of a bubble tree (Tau Ceti's
`TauCeti.SmoothTwoForm.IsBubbleLevel`) and
`IsBubbleLevel … u (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z ε'' s'' Z'' v'' q'' m'' a''`
a child level at a bubbling point `z`. Write `κₙ = εₙ ε'ₙ` and `σₙ = sₙ + εₙ s'ₙ + κₙ s''ₙ`. This
file shows that the energy of the maps `uₙ` over the necks `R κₙ ε''ₙ ≤ |w - σₙ| ≤ r κₙ` of `ℂ`
tends to `0`, for large `R` and then small `r > 0`, when the `uₙ` solve the Floer equation for
data at parameters `pₙ` in a compact window, the three neck bounds `outer`, `annulus` and `inner`
of `TauCeti.SmoothTwoForm.IsSmallNeck`, the condition of `IsBubbleTreeNeck` at each pair
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck/Basic.lean`), hold
for the pair of levels, and the annuli of the bound `annulus` lie in the domains of the `uₙ`. The
result is first stated for any centres `σₙ`, outer scales `κₙ` and ratios `ε''ₙ → 0⁺`.

## Main results

In the namespace `SymplecticGeometry`:

* `exists_pos_neck_of_annulus`: the bounds `annulus` and `inner` about centres `σₙ`, with the
  annuli in sets `Ωₙ`, give some `ρ > 0` for which they hold at the inner scale `8 κₙ ε''ₙ`, with
  the threshold `δ₀`.
* `eventually_nhdsGT_eventually_forall_annulus_mem`: about centres `σₙ → z`, the annuli of outer
  radius `2 ρ` eventually lie in a given neighbourhood of `z`, for every small enough `ρ > 0`.

In the namespace `TauCeti.SmoothTwoForm`:

* `IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_floer_nested_parametric`:
  for Floer data over a parameter, uniformly tame over a window `C × D` with `C` and `D` compact
  (`IsNondegenerate.IsUniformFloerData`), there is a threshold `δ₀ > 0` such that, about centres
  `σₙ` and with `ε''ₙ → 0⁺`, the necks `R κₙ ε''ₙ ≤ |w - σₙ| ≤ r κₙ` eventually carry arbitrarily
  little energy, once the collars at both ends do and the annulus between the radii `2 κₙ ε''ₙ`
  and `2 ρ κₙ` lies in the domain and carries energy below a threshold `δ ≤ δ₀`;
* `IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_parametric`:
  the case of the neck between a level and a child level, whose scales give `ε''ₙ → 0⁺`;
* `IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_zero_one`:
  the case of the neck between the identity rescaling and a level of the rescalings at the
  centres `0` and the scales `1`, for solutions on a fixed open set about the root point of the
  level, which eventually holds the annuli.

## Proof

This is the library's
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested_parametric`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/Neck/Energy.lean`), applied about the
centres `σₙ` with the child scales `8 κₙ ε''ₙ` and the outer scales `κₙ`. The ratio of the two is
`8 ε''ₙ`, which tends to `0⁺` (`Filter.Tendsto.const_mul_mul_div_nhdsGT_zero`). With these
scales the annulus of that theorem is the one of the bound `annulus`, its outer collars are those
of the bound `outer`, and its inner collars at `R` are those of the bound `inner` at `8 R`, as
`SymplecticGeometry.exists_pos_neck_of_annulus` says; its necks at `R` are the necks above at
`8 R`.

For a level at the centres `0` and the scales `1`, the outer scales are `1`, the ratios are its
scales, and the annuli eventually lie in a fixed open set about its root point since its centres
converge to that point (`SymplecticGeometry.eventually_nhdsGT_eventually_forall_annulus_mem`, from
`Complex.eventually_nhdsGT_eventually_forall_norm_sub_le_mem` in
`SymplecticGeometry/Analysis/Complex/EquivRealProd.lean`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (the energy of the necks in the soft rescaling) and the proof of Theorem 5.3.1 (the
  bubble tree).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

open Complex (equivRealProdCLM)

namespace SymplecticGeometry

/-- **The bounds of a neck about given centres, read at eight times the inner scale.** Let `gₙ`
be functions on `ℝ × ℝ`, such as the energy densities of maps `uₙ`, let `σₙ` be centres, `κₙ`
outer scales and `ε''ₙ` ratios, let `Ωₙ` be sets and let `δ ≤ δ₀`. Read the annuli of `ℂ` about
`σₙ`, and the integrals of `gₙ` over them, in the complex coordinate `w`. Suppose that for small
`ρ > 0` the annuli `2 κₙ ε''ₙ ≤ |w - σₙ| ≤ 2 ρ κₙ` eventually lie in `Ωₙ` and carry less than
`δ`, and that the inner collars `R κₙ ε''ₙ / 2 ≤ |w - σₙ| ≤ 3 R κₙ ε''ₙ / 2` (for large `R`)
eventually carry arbitrarily little. Then there is `ρ > 0` such that, for the inner scale
`8 κₙ ε''ₙ`, the annulus `8 κₙ ε''ₙ / 4 ≤ |w - σₙ| ≤ 2 ρ κₙ` eventually lies in `Ωₙ` and carries
less than `δ₀`, and the inner collars at the radii `R (8 κₙ ε''ₙ)` eventually carry arbitrarily
little. -/
theorem exists_pos_neck_of_annulus {g : ℕ → ℝ × ℝ → ℝ} {Ω : ℕ → Set (ℝ × ℝ)}
    {σ : ℕ → ℝ × ℝ} {κ ε'' : ℕ → ℝ} {δ δ₀ : ℝ} (hδ : δ ≤ δ₀)
    (hsub : ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop,
      ∀ w ∈ {w : ℂ | 2 * (κ n * ε'' n) ≤ ‖w - equivRealProdCLM.symm (σ n)‖ ∧
          ‖w - equivRealProdCLM.symm (σ n)‖ ≤ 2 * (ρ * κ n)}, equivRealProdCLM w ∈ Ω n)
    (hann : ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ | 2 * (κ n * ε'' n) ≤ ‖w - equivRealProdCLM.symm (σ n)‖ ∧
          ‖w - equivRealProdCLM.symm (σ n)‖ ≤ 2 * (ρ * κ n)}, g n (equivRealProdCLM w) < δ)
    (hin : ∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ | R * (κ n * ε'' n) / 2 ≤ ‖w - equivRealProdCLM.symm (σ n)‖ ∧
          ‖w - equivRealProdCLM.symm (σ n)‖ ≤ 3 * (R * (κ n * ε'' n)) / 2},
        g n (equivRealProdCLM w) < η) :
    ∃ ρ > 0,
      (∀ᶠ n in atTop, ∀ w ∈ {w : ℂ | 8 * (κ n * ε'' n) / 4 ≤
          ‖w - equivRealProdCLM.symm (σ n)‖ ∧ ‖w - equivRealProdCLM.symm (σ n)‖ ≤ 2 * (ρ * κ n)},
        equivRealProdCLM w ∈ Ω n) ∧
      (∀ᶠ n in atTop, ∫ w in {w : ℂ | 8 * (κ n * ε'' n) / 4 ≤
          ‖w - equivRealProdCLM.symm (σ n)‖ ∧ ‖w - equivRealProdCLM.symm (σ n)‖ ≤ 2 * (ρ * κ n)},
        g n (equivRealProdCLM w) < δ₀) ∧
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | R * (8 * (κ n * ε'' n)) / 2 ≤ ‖w - equivRealProdCLM.symm (σ n)‖ ∧
            ‖w - equivRealProdCLM.symm (σ n)‖ ≤ 3 * (R * (8 * (κ n * ε'' n))) / 2},
          g n (equivRealProdCLM w) < η) := by
  obtain ⟨ρ, ⟨hρs, hρa⟩, hρ⟩ := ((hsub.and hann).and self_mem_nhdsWithin).exists
  refine ⟨ρ, hρ, ?_, ?_, fun η hη ↦ ?_⟩
  · filter_upwards [hρs] with n hn
    rwa [show 8 * (κ n * ε'' n) / 4 = 2 * (κ n * ε'' n) by ring]
  · filter_upwards [hρa] with n hn
    rw [show 8 * (κ n * ε'' n) / 4 = 2 * (κ n * ε'' n) by ring]
    exact hn.trans_le hδ
  · -- The inner collars at `R` for the scale `8 κₙ ε''ₙ` are those of `hin` at `8 R`.
    filter_upwards [(tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 8)).eventually
      (hin η hη)] with R hR
    simpa only [fun x : ℝ ↦ show R * (8 * x) = 8 * R * x by ring, id] using hR

/-- **Annuli about converging centres eventually lie in a neighbourhood of the limit.** Let the
centres `σₙ` tend to `z`, let `U` be a neighbourhood of `z` and let `ε''ₙ` be any sequence. Then
for every small enough `ρ > 0`, the annuli `2 ε''ₙ ≤ |w - σₙ| ≤ 2 ρ` of `ℂ`, read in the real
coordinates, eventually lie in `U`. This is the hypothesis `hsub` of `exists_pos_neck_of_annulus`
for the sets `Ωₙ = U` and the outer scales `κₙ = 1`. -/
theorem eventually_nhdsGT_eventually_forall_annulus_mem {σ : ℕ → ℝ × ℝ} {z : ℝ × ℝ}
    {U : Set (ℝ × ℝ)} (hσ : Tendsto σ atTop (𝓝 z)) (hU : U ∈ 𝓝 z) (ε'' : ℕ → ℝ) :
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop,
      ∀ w ∈ {w : ℂ | 2 * (1 * ε'' n) ≤ ‖w - equivRealProdCLM.symm (σ n)‖ ∧
          ‖w - equivRealProdCLM.symm (σ n)‖ ≤ 2 * (ρ * 1)}, equivRealProdCLM w ∈ U := by
  filter_upwards [eventually_nhdsGT_zero_mul_left two_pos
    (Complex.eventually_nhdsGT_eventually_forall_norm_sub_le_mem hσ hU)] with ρ hρ
  filter_upwards [hρ] with n hn w hw
  exact hn w (by simpa only [mul_one] using hw.2)

end SymplecticGeometry

namespace TauCeti.SmoothTwoForm

variable {E H M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {Ks Kt : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **No energy is lost in a neck between two scales, for Floer data at parameters in a compact
window.** Let the Floer data `J_p`, `K_{s,p}`, `K_{t,p}` be uniformly tame over a window `C × D` of
parameters and domain points, with `C` and `D` compact (`IsNondegenerate.IsUniformFloerData`).
Then there is `δ₀ > 0`, depending only on the data, with the following property.

Let `uₙ` be eventually `C³` solutions, on open sets `Ωₙ ⊆ D`, of the Floer equation for the data at
parameters `pₙ`, with eventually `pₙ ∈ C`. Let `σₙ` be centres, and read the annuli of `ℂ` about
them through `Complex.equivRealProdCLM`. Let the outer scales `κₙ` be eventually positive, and let
the ratios `ε''ₙ` tend to `0⁺`. Suppose that, for some `δ ≤ δ₀`:

* for every `η' > 0` and small `r > 0`, the outer collars `r κₙ / 2 ≤ |w - σₙ| ≤ 3 r κₙ / 2`
  eventually carry energy less than `η'`;
* for small `ρ > 0`, the annuli `2 κₙ ε''ₙ ≤ |w - σₙ| ≤ 2 ρ κₙ` eventually lie in `Ωₙ`;
* for small `ρ > 0`, these annuli eventually carry energy less than `δ`;
* for every `η' > 0` and large `R`, the inner collars `R κₙ ε''ₙ / 2 ≤ |w - σₙ| ≤ 3 R κₙ ε''ₙ / 2`
  eventually carry energy less than `η'`.

Then for every `η' > 0`, for large `R` and then small `r > 0`, the necks
`R κₙ ε''ₙ ≤ |w - σₙ| ≤ r κₙ` eventually carry energy less than `η'`.

The first, third and fourth hypotheses have the form of the bounds `outer`, `annulus` and `inner`
of `IsSmallNeck`. With the second, they are the soft-rescaling hypotheses of Tau Ceti's
neck theorem `IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested`
at the child scale `8 κₙ ε''ₙ` and the outer scale `κₙ`. -/
theorem
    IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_floer_nested_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ₀ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃Ω : ℕ → Set (ℝ × ℝ)⦄ ⦃σ : ℕ → ℝ × ℝ⦄
      ⦃κ ε'' : ℕ → ℝ⦄ ⦃δ : ℝ⦄,
      Tendsto ε'' atTop (𝓝[>] 0) → (∀ᶠ n in atTop, 0 < κ n) → δ ≤ δ₀ →
      (∀ᶠ n in atTop, p n ∈ C) → (∀ᶠ n in atTop, IsOpen (Ω n)) → (∀ᶠ n in atTop, Ω n ⊆ D) →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in atTop, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ η' > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ |
            r * κ n / 2 ≤ ‖w - equivRealProdCLM.symm (σ n)‖ ∧
            ‖w - equivRealProdCLM.symm (σ n)‖ ≤ 3 * (r * κ n) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η') →
      (∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∀ w ∈ {w : ℂ |
            2 * (κ n * ε'' n) ≤ ‖w - equivRealProdCLM.symm (σ n)‖ ∧
            ‖w - equivRealProdCLM.symm (σ n)‖ ≤ 2 * (ρ * κ n)}, equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ |
            2 * (κ n * ε'' n) ≤ ‖w - equivRealProdCLM.symm (σ n)‖ ∧
            ‖w - equivRealProdCLM.symm (σ n)‖ ≤ 2 * (ρ * κ n)},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < δ) →
      (∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ |
            R * (κ n * ε'' n) / 2 ≤ ‖w - equivRealProdCLM.symm (σ n)‖ ∧
            ‖w - equivRealProdCLM.symm (σ n)‖ ≤ 3 * (R * (κ n * ε'' n)) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η') →
      ∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ |
            R * (κ n * ε'' n) ≤ ‖w - equivRealProdCLM.symm (σ n)‖ ∧
            ‖w - equivRealProdCLM.symm (σ n)‖ ≤ r * κ n},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η' := by
  obtain ⟨δ₀, hδ₀, hneck⟩ :=
    hω.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested_parametric he he_inj
      hC hD hF
  refine ⟨δ₀, hδ₀, fun p u Ω σ κ ε'' δ hε'' hκ hδ hp hΩ hΩD hu hfl hout hsub hann hin η' hη' ↦ ?_⟩
  -- The ratio `8 κₙ ε''ₙ / κₙ = 8 ε''ₙ` of the child scale to the outer scale tends to `0⁺`.
  have hratio := hε''.const_mul_mul_div_nhdsGT_zero hκ (by norm_num : (0 : ℝ) < 8)
  -- The bounds `annulus` and `inner`, read at the child scale `8 κₙ ε''ₙ` and some radius `ρ`.
  obtain ⟨ρ, hρ, hsub', hann', hin'⟩ :=
    SymplecticGeometry.exists_pos_neck_of_annulus hδ hsub hann hin
  -- The necks at `R / 8` for the child scale are the necks of the statement at `R`.
  refine ((tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 8)).eventually
    (hneck (p := p) (u := u) (Ω := Ω) (s := fun n ↦ equivRealProdCLM.symm (σ n))
      (ε := fun n ↦ 8 * (κ n * ε'' n)) (κ := κ) hratio hκ hρ hp hΩ hΩD hu hfl hsub' hann' hin' hout
      η' hη')).mono fun R hR ↦ ?_
  simpa only [id_eq, show ∀ x : ℝ, R / 8 * (8 * x) = R * x from fun x ↦ by field_simp] using hR

/-- **No energy is lost in the neck between a bubble level and a child level, for Floer data at
parameters in a compact window.** With the Floer data and `δ₀` of
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_floer_nested_parametric`, let
`IsBubbleLevel … u (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z ε'' s'' Z'' v'' q'' m'' a''`
be a level for the data `K_{pₙ}`, such as a child at `z` of a level
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a`, with `κₙ = εₙ ε'ₙ` eventually positive, and write
`σₙ = sₙ + εₙ s'ₙ + κₙ s''ₙ`. Suppose that the bounds `outer` and `inner` of `IsSmallNeck`
hold for this pair, and its bound `annulus` with a threshold `δ ≤ δ₀` (`IsSmallNeck` gives it
when `m' z ≤ a'' + η`). Suppose further, beyond what `IsBubbleTreeNeck` gives, that for small
`ρ > 0` the annuli `2 κₙ ε''ₙ ≤ |w - σₙ| ≤ 2 ρ κₙ` eventually lie in `Ωₙ`. Then for every
`η' > 0`, for large `R` and then small `r > 0`, the necks `R κₙ ε''ₙ ≤ |w - σₙ| ≤ r κₙ` eventually
carry energy less than `η'`. -/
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
        ∀ w ∈ {w : ℂ |
            2 * (ε n * ε' n * ε'' n) ≤
              ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
            ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
              2 * (ρ * (ε n * ε' n))}, equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop,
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
  obtain ⟨δ₀, hδ₀, h⟩ :=
    hω.exists_pos_forall_eventually_setIntegral_neck_lt_of_floer_nested_parametric he he_inj hC hD
      hF
  exact ⟨δ₀, hδ₀, fun _ _ _ _ _ _ _ s s' s'' ε ε' _ _ _ _ _ _ _ _ hc ↦
    h (σ := fun n ↦ s n + ε n • s' n + (ε n * ε' n) • s'' n) (κ := fun n ↦ ε n * ε' n)
      hc.tendsto_scale⟩

/-- **No energy is lost in the neck between the identity rescaling and a level, for Floer data at
parameters in a compact window.** With the Floer data and `δ₀` of
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_floer_nested_parametric`, let
`IsBubbleLevel … u (fun _ ↦ 0) (fun _ ↦ 1) z ε' s' Z' v' q' m' a` be a level for the data `K_{pₙ}`
of the rescalings at the centres `0` and the scales `1`, such as the root level of a bubble tree
whose parent is the sequence `uₙ` itself. Let the `uₙ` be eventually `C³` solutions of the Floer
equation on an open set `U ⊆ D` that contains `z`, with eventually `pₙ ∈ C`. Suppose that, for
annuli of `ℂ` about `s'ₙ`, the outer collars `r / 2 ≤ |w - s'ₙ| ≤ 3 r / 2` (for small `r > 0`)
and the inner collars `R ε'ₙ / 2 ≤ |w - s'ₙ| ≤ 3 R ε'ₙ / 2` (for large `R`) eventually carry
arbitrarily little energy, and that for small `ρ > 0` the annuli `2 ε'ₙ ≤ |w - s'ₙ| ≤ 2 ρ`
eventually carry energy less than some `δ ≤ δ₀`. Then for every `η' > 0`, for large `R` and then
small `r > 0`, the necks `R ε'ₙ ≤ |w - s'ₙ| ≤ r` eventually carry energy less than `η'`.

Unlike in
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_parametric`,
the annuli need not be assumed to lie in the domain: they eventually lie in `U`, since the centres
`s'ₙ` tend to `z ∈ U`. -/
theorem
    IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_zero_one
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ₀ > 0, ∀ ⦃G : Type*⦄ [NormedAddCommGroup G] ⦃J₀ : SmoothAlmostComplexStructure I M⦄
      ⦃e₀ : M → G⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃z : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄
      ⦃s' : ℕ → ℝ × ℝ⦄ ⦃Z' : Finset (ℝ × ℝ)⦄ ⦃v' : ℝ × ℝ → M⦄ ⦃q' : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄
      ⦃a δ : ℝ⦄,
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e₀ u (fun _ ↦ 0) (fun _ ↦ 1) z ε'
        s' Z' v' q' m' a →
      δ ≤ δ₀ → (∀ᶠ n in atTop, p n ∈ C) → IsOpen U → U ⊆ D → z ∈ U →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) U) →
      (∀ᶠ n in atTop, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ η' > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | r / 2 ≤ ‖w - equivRealProdCLM.symm (s' n)‖ ∧
            ‖w - equivRealProdCLM.symm (s' n)‖ ≤ 3 * r / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η') →
      (∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | 2 * ε' n ≤ ‖w - equivRealProdCLM.symm (s' n)‖ ∧
            ‖w - equivRealProdCLM.symm (s' n)‖ ≤ 2 * ρ},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < δ) →
      (∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | R * ε' n / 2 ≤ ‖w - equivRealProdCLM.symm (s' n)‖ ∧
            ‖w - equivRealProdCLM.symm (s' n)‖ ≤ 3 * (R * ε' n) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η') →
      ∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | R * ε' n ≤ ‖w - equivRealProdCLM.symm (s' n)‖ ∧
            ‖w - equivRealProdCLM.symm (s' n)‖ ≤ r},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η' := by
  obtain ⟨δ₀, hδ₀, hneck⟩ :=
    hω.exists_pos_forall_eventually_setIntegral_neck_lt_of_floer_nested_parametric he he_inj hC hD
      hF
  refine ⟨δ₀, hδ₀, fun _ _ _ _ p u U z ε' s' _ _ _ _ _ δ hc hδ hp hU hUD hzU hu hfl hout hann hin
    η' hη' ↦ ?_⟩
  -- For small `ρ`, the annuli `|w - s'ₙ| ≤ 2 ρ` eventually lie in `U`.
  have hsub := SymplecticGeometry.eventually_nhdsGT_eventually_forall_annulus_mem
    hc.tendsto_center (hU.mem_nhds hzU) ε'
  have h := hneck (p := p) (u := u) (Ω := fun _ ↦ U) (σ := s') (κ := fun _ ↦ 1) (ε'' := ε')
    hc.tendsto_scale (.of_forall fun _ ↦ one_pos) hδ hp (.of_forall fun _ ↦ hU)
    (.of_forall fun _ ↦ hUD) hu hfl ?_ hsub ?_ ?_ η' hη'
  · simpa only [one_mul, mul_one] using h
  · simpa only [mul_one] using hout
  · simpa only [one_mul, mul_one] using hann
  · simpa only [one_mul] using hin

end TauCeti.SmoothTwoForm

end
