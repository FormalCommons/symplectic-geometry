/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.UniformData
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeAttachment
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Neck.Attachment
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Neck.Middle
import SymplecticGeometry.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Topology.Algebra.Order.Field

/-!
# Points in the neck between a level of a bubble tree and a bubble inside it

Let `uₙ` solve the Floer equation for data at parameters `pₙ` in a compact window `C`, under the
uniform hypotheses `IsNondegenerate.IsUniformFloerData` over `C × D`. Let a level at a point `z`
of the rescalings `w ↦ uₙ(c'ₙ + κₙ w)` (Tau Ceti's `TauCeti.SmoothTwoForm.IsBubbleLevel`) have
centres `s''ₙ`, scales `ε''ₙ` and limit `q''` at infinity, and write `σₙ = c'ₙ + κₙ s''ₙ`. A point
`yₙ` of the plane lies in the neck between the outer rescaling and this bubble when its distance
from `σₙ` is small against `κₙ` and large against `κₙ ε''ₙ`. This file shows that, under small
energy on the neck, the values `uₙ(yₙ)` at such points tend to `q''`.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsNondegenerate.exists_pos_forall_tendsto_of_isBubbleLevel_parametric`: if
  `κₙ⁻¹ (yₙ - c'ₙ) → z` and `‖(κₙ ε''ₙ)⁻¹ (yₙ - σₙ)‖ → ∞`, then `e (uₙ yₙ) → e q''`, under the
  hypotheses on the neck of
  `IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_parametric`, for a threshold
  that depends only on the data over `C × D`;
* `IsNondegenerate.exists_pos_forall_tendsto_parent_of_isBubbleLevel_parametric`: the case where
  the outer rescaling is a parent level, at the composed centres `sₙ + εₙ s'ₙ` and scales
  `εₙ ε'ₙ`, with sphere `v`: then `e (uₙ yₙ) → e (v z)`;
* `IsNondegenerate.exists_pos_forall_tendsto_of_isBubbleLevel_zero_one`: the case where the outer
  rescaling is the identity (centres `0`, scales `1`), under the root-neck bounds whose annulus
  starts at `2 ε'ₙ`: points `yₙ → z` with `‖ε'ₙ⁻¹ (yₙ - s'ₙ)‖ → ∞` have `e (uₙ yₙ) → e q'`.

## Proof

For every `ε > 0`, for all large `R` and then all small `r > 0`, the middles
`2 R k κₙ ε''ₙ ≤ |w - σₙ| ≤ 3 r κₙ / 4` of the neck eventually have images of diameter less than
`ε` through `e`, by the library's
`IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_floer_nested_parametric`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/Neck/Attachment.lean`). Their inner
ends meet the rescaled level near infinity, so they are mapped close to `q''`
(`SymplecticGeometry.forall_eventually_dist_lt_annulus_of_forall_eventually_dist_lt_rescale`), and
the points `yₙ` eventually lie in them
(`SymplecticGeometry.tendsto_of_forall_eventually_dist_lt_annulus`, which adapts the argument of
Tau Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_of_tendsto_cobounded`
and of its `private` lemma
`TauCeti.SmoothTwoForm.forall_exists_eventually_dist_lt_of_forall_eventually_dist_lt_annulus`
to points in a neck inside a rescaling by `κₙ`, and applies `TauCeti.tendsto_comp_of_neck`).
This is the proof of the
library's
`IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_tendsto_rescale_of_floer_nested_parametric`
and `IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_parametric`, for moving
points in place of the points `c'ₙ + κₙ y` with `y` near `z`, that is the moving-point form of
`SymplecticGeometry.tendsto_nhdsNE_of_forall_eventually_dist_lt_annulus_nested`. The two cases
follow it as `IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel_parametric` and
`IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_zero_one` follow that theorem;
in the first, `q'' = v z` by `IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel_parametric`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (bubbles connect) and the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {Ks Kt : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {J₀ : SmoothAlmostComplexStructure I M}

/-- **Points in the neck between an outer rescaling and a bubble inside it tend to the bubble's
limit at infinity, for data at parameters in a compact window.** Under the hypotheses on the data
of `IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_parametric`, there is
`δ > 0` with the following property. Let `uₙ` be eventually `C³` solutions on open sets `Ωₙ ⊆ D`
of the Floer equation for the data at parameters `pₙ`, eventually in `C`, let `c'ₙ` be outer
centres and `κₙ` eventually positive outer scales, and let a level at a point `z` of the
rescalings `w ↦ uₙ(c'ₙ + κₙ w)` have centres `s''ₙ`, scales `ε''ₙ` and limit `q''` at infinity;
write `σₙ = c'ₙ + κₙ s''ₙ`. Let `k > 0` and `ρ > 0`, and suppose the bounds on the annulus
`k κₙ ε''ₙ / 4 ≤ |w - σₙ| ≤ 2 ρ κₙ` and on the inner and outer collars of
`IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_parametric`. Let `yₙ` be points
with `κₙ⁻¹ (yₙ - c'ₙ) → z` and `‖(κₙ ε''ₙ)⁻¹ (yₙ - σₙ)‖ → ∞`, so that the distance from `yₙ` to
`σₙ` is small against `κₙ` and large against `κₙ ε''ₙ`. Then `e (uₙ yₙ) → e q''`. The threshold
`δ` does not depend on the parameters. -/
theorem IsNondegenerate.exists_pos_forall_tendsto_of_isBubbleLevel_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ > 0, ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Ω : ℕ → Set (ℝ × ℝ)⦄ ⦃c' : ℕ → ℝ × ℝ⦄ ⦃κ : ℕ → ℝ⦄ ⦃z : ℝ × ℝ⦄ ⦃ε'' : ℕ → ℝ⦄
      ⦃s'' : ℕ → ℝ × ℝ⦄ ⦃Z'' : Finset (ℝ × ℝ)⦄ ⦃v'' : ℝ × ℝ → M⦄ ⦃q'' : M⦄
      ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a'' ρ k : ℝ⦄ ⦃y : ℕ → ℝ × ℝ⦄,
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u c' κ z ε'' s'' Z'' v'' q''
        m'' a'' →
      (∀ᶠ n in atTop, 0 < κ n) → 0 < ρ → 0 < k → (∀ᶠ n in atTop, p n ∈ C) →
      (∀ᶠ n in atTop, IsOpen (Ω n)) → (∀ᶠ n in atTop, Ω n ⊆ D) →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in atTop, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ᶠ n in atTop, ∀ w ∈ {w : ℂ | k * (κ n * ε'' n) / 4 ≤
          ‖w - equivRealProdCLM.symm (c' n + κ n • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (c' n + κ n • s'' n)‖ ≤ 2 * (ρ * κ n)},
        equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ n in atTop, ∫ w in {w : ℂ | k * (κ n * ε'' n) / 4 ≤
          ‖w - equivRealProdCLM.symm (c' n + κ n • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (c' n + κ n • s'' n)‖ ≤ 2 * (ρ * κ n)},
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | R * (k * (κ n * ε'' n)) / 2 ≤
          ‖w - equivRealProdCLM.symm (c' n + κ n • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (c' n + κ n • s'' n)‖ ≤ 3 * (R * (k * (κ n * ε'' n))) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop, ∫ w in {w : ℂ | r * κ n / 2 ≤
          ‖w - equivRealProdCLM.symm (c' n + κ n • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (c' n + κ n • s'' n)‖ ≤ 3 * (r * κ n) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η) →
      Tendsto (fun n ↦ (κ n)⁻¹ • (y n - c' n)) atTop (𝓝 z) →
      Tendsto (fun n ↦ ‖(κ n * ε'' n)⁻¹ • (y n - (c' n + κ n • s'' n))‖) atTop atTop →
      Tendsto (fun n ↦ e (u n (y n))) atTop (𝓝 (e q'')) := by
  obtain ⟨δ, hδ, hdiam⟩ :=
    hω.exists_pos_forall_eventually_dist_lt_annulus_of_floer_nested_parametric he he_inj hC hD hF
  refine ⟨δ, hδ, fun J₀ p u Ω c' κ z ε'' s'' Z'' v'' q'' m'' a'' ρ k y hch hκ0 hρ hk hp hΩ hΩD
    hu hfl hAΩ hE hin hout hy hy' ↦ ?_⟩
  -- The ratio of the bubble scale `k κₙ ε''ₙ` to the outer scale `κₙ` tends to `0⁺`.
  have hk' : Tendsto (fun n ↦ k * (κ n * ε'' n) / κ n) atTop (𝓝[>] 0) := by
    have h := TauCeti.tendsto_mul_nhdsGT_zero (.of_forall fun _ ↦ hk) tendsto_const_nhds
      hch.tendsto_scale
    refine h.congr' (hκ0.mono fun n hn ↦ ?_)
    rw [eq_div_iff hn.ne']
    ring
  -- The homothety `w ↦ k w` of `ℂ` followed by the real coordinates is proper.
  have hkcoc : Tendsto (fun w : ℂ ↦ equivRealProdCLM (k • w)) (cocompact ℂ)
      (cocompact (ℝ × ℝ)) :=
    equivRealProdCLM.toHomeomorph.isClosedEmbedding.tendsto_cocompact.comp
      (Homeomorph.smulOfNeZero k hk.ne').isClosedEmbedding.tendsto_cocompact
  -- Near infinity, the level, rescaled by `k`, converges to `w ↦ v''(k w)`.
  have hg : ∀ᶠ w in cocompact ℂ, Tendsto (fun n ↦ e (u n (equivRealProdCLM
      (equivRealProdCLM.symm (c' n + κ n • s'' n) + (k * (κ n * ε'' n)) • w)))) atTop
      (𝓝 (e (v'' (equivRealProdCLM (k • w))))) := by
    filter_upwards [hkcoc Z''.finite_toSet.isCompact.compl_mem_cocompact] with w hw
    refine (hch.tendstoLocallyUniformlyOn.tendsto_at hw).congr fun n ↦ ?_
    simp only [comp_apply, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul]
    ring_nf
  -- The middles of the neck are eventually mapped close to `q''`.
  have hmid :=
    SymplecticGeometry.forall_eventually_dist_lt_annulus_of_forall_eventually_dist_lt_rescale
      (MDifferentiable.continuous he) hk' hκ0
      (hdiam (s := fun n ↦ equivRealProdCLM.symm (c' n + κ n • s'' n)) hk' hκ0 hρ hp hΩ hΩD hu hfl
        hAΩ hE hin hout) hg (hch.tendsto_cocompact.comp hkcoc)
  -- Read in the outer rescaling, the points `yₙ` approach the centres of the level.
  have hy0 : Tendsto (fun n ↦ (κ n)⁻¹ • (equivRealProdCLM.symm (y n) -
      equivRealProdCLM.symm (c' n + κ n • s'' n))) atTop (𝓝 0) := by
    have h := (equivRealProdCLM.symm.continuous.tendsto (z - z)).comp
      (hy.sub hch.tendsto_center)
    rw [sub_self, map_zero] at h
    refine h.congr' (hκ0.mono fun n hn ↦ ?_)
    simp only [comp_apply, ← map_sub, ← map_smul, smul_sub, smul_add, inv_smul_smul₀ hn.ne']
    congr 1
    abel
  -- Read in the level, they tend to infinity; the norm of `ℂ` bounds the sup norm.
  have hyinf : Tendsto (fun n ↦ ‖(k * (κ n * ε'' n))⁻¹ • (equivRealProdCLM.symm (y n) -
      equivRealProdCLM.symm (c' n + κ n • s'' n))‖) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) (hy'.const_mul_atTop (inv_pos.2 hk))
    rw [← map_sub, ← map_smul]
    refine le_trans (le_of_eq ?_) (TauCeti.norm_le_norm_equivRealProdCLM_symm _)
    rw [mul_inv k (κ n * ε'' n), mul_smul, norm_smul k⁻¹, Real.norm_of_nonneg (inv_pos.2 hk).le]
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    SymplecticGeometry.tendsto_of_forall_eventually_dist_lt_annulus
      (hk'.eventually self_mem_nhdsWithin |>.and hκ0 |>.mono fun n hn ↦
        (div_pos_iff_of_pos_right hn.2).1 hn.1) hκ0 hy0 hyinf hmid

/-- **Points in the neck between a level and a child level tend to the parent's value at the
bubbling point, for data at parameters in a compact window.** Under the hypotheses on the data of
`IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel_parametric`, there is `δ > 0` with the
following property. Let a level at `w₀` of the rescalings `w ↦ uₙ(sₙ + εₙ w)`, eventually
`εₙ > 0`, have composed centres `cₙ = sₙ + εₙ s'ₙ`, composed scales `κₙ = εₙ ε'ₙ` and sphere `v`,
and let a level at a point `z` of the rescalings at `cₙ` by `κₙ` have centres `s''ₙ` and scales
`ε''ₙ`; write `σₙ = cₙ + κₙ s''ₙ`. Under the hypotheses on the neck about `σₙ` of
`IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel_parametric`, for `k > 0` and `ρ > 0`, let
`yₙ` be points with `κₙ⁻¹ (yₙ - cₙ) → z` and `‖(κₙ ε''ₙ)⁻¹ (yₙ - σₙ)‖ → ∞`. Then
`e (uₙ yₙ) → e (v z)`. The threshold `δ` does not depend on the parameters. -/
theorem IsNondegenerate.exists_pos_forall_tendsto_parent_of_isBubbleLevel_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃Ω : ℕ → Set (ℝ × ℝ)⦄ ⦃s : ℕ → ℝ × ℝ⦄
      ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄ ⦃Z : Finset (ℝ × ℝ)⦄
      ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄ ⦃z : ℝ × ℝ⦄ ⦃ε'' : ℕ → ℝ⦄
      ⦃s'' : ℕ → ℝ × ℝ⦄ ⦃Z'' : Finset (ℝ × ℝ)⦄ ⦃v'' : ℝ × ℝ → M⦄ ⦃q'' : M⦄
      ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a'' ρ k : ℝ⦄ ⦃y : ℕ → ℝ × ℝ⦄,
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u s ε w₀ ε' s' Z v q m' a →
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u (fun n ↦ s n + ε n • s' n)
        (fun n ↦ ε n * ε' n) z ε'' s'' Z'' v'' q'' m'' a'' →
      (∀ᶠ n in atTop, 0 < ε n) → 0 < ρ → 0 < k → (∀ᶠ n in atTop, p n ∈ C) →
      (∀ᶠ n in atTop, IsOpen (Ω n)) → (∀ᶠ n in atTop, Ω n ⊆ D) →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in atTop, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ᶠ n in atTop, ∀ w ∈ {w : ℂ | k * (ε n * ε' n * ε'' n) / 4 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            2 * (ρ * (ε n * ε' n))},
        equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ n in atTop, ∫ w in {w : ℂ | k * (ε n * ε' n * ε'' n) / 4 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            2 * (ρ * (ε n * ε' n))},
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | R * (k * (ε n * ε' n * ε'' n)) / 2 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            3 * (R * (k * (ε n * ε' n * ε'' n))) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop, ∫ w in {w : ℂ | r * (ε n * ε' n) / 2 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            3 * (r * (ε n * ε' n)) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η) →
      Tendsto (fun n ↦ (ε n * ε' n)⁻¹ • (y n - (s n + ε n • s' n))) atTop (𝓝 z) →
      Tendsto (fun n ↦ ‖(ε n * ε' n * ε'' n)⁻¹ •
        (y n - (s n + ε n • s' n + (ε n * ε' n) • s'' n))‖) atTop atTop →
      Tendsto (fun n ↦ e (u n (y n))) atTop (𝓝 (e (v z))) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    hω.exists_pos_forall_tendsto_of_isBubbleLevel_parametric he he_inj hC hD hF
  obtain ⟨δ₂, hδ₂, h₂⟩ := hω.exists_pos_forall_eq_of_isBubbleLevel_parametric he he_inj hC hD hF
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p u Ω s ε w₀ ε' s' Z v q m' a z ε'' s'' Z'' v'' q'' m''
    a'' ρ k y hpar hch hε hρ hk hp hΩ hΩD hu hfl hAΩ hE hin hout hy hy' ↦ ?_⟩
  -- The child level is attached to the parent at `z`, and the points tend to its limit at `∞`.
  rw [h₂ hpar hch hε hρ hk hp hΩ hΩD hu hfl hAΩ (hE.mono fun n hn ↦ hn.trans_le
    (min_le_right _ _)) hin hout]
  exact h₁ hch (hpar.eventually_mul_pos hε) hρ hk hp hΩ hΩD hu hfl hAΩ
    (hE.mono fun n hn ↦ hn.trans_le (min_le_left _ _)) hin hout hy hy'

/-- **Points in the neck of the root level tend to its limit at infinity, for data at parameters
in a compact window.** With the Floer data and `δ₀` of
`IsNondegenerate.exists_pos_forall_tendsto_of_isBubbleLevel_parametric`, let
`IsBubbleLevel … u (fun _ ↦ 0) (fun _ ↦ 1) z ε' s' Z' v' q' m' a` be a level for the data `K_{pₙ}`
of the rescalings at the centres `0` and the scales `1`. Under the hypotheses of
`IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_zero_one` on the solutions
`uₙ` on an open set `U ⊆ D` that contains `z` and on the root neck about `s'ₙ`, whose annulus
starts at `2 ε'ₙ`, let `yₙ → z` be points whose readings at the level tend to infinity,
`‖ε'ₙ⁻¹ (yₙ - s'ₙ)‖ → ∞`. Then `e (uₙ yₙ) → e q'`.

This is the case `k = 8` of the outer rescaling with centres `0` and scales `1`; the annuli
eventually lie in `U`, since the centres `s'ₙ` tend to `z ∈ U`. -/
theorem IsNondegenerate.exists_pos_forall_tendsto_of_isBubbleLevel_zero_one
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ₀ > 0, ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃U : Set (ℝ × ℝ)⦄ ⦃z : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z' : Finset (ℝ × ℝ)⦄ ⦃v' : ℝ × ℝ → M⦄ ⦃q' : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a δ : ℝ⦄
      ⦃y : ℕ → ℝ × ℝ⦄,
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u (fun _ ↦ 0) (fun _ ↦ 1) z ε'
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
      Tendsto y atTop (𝓝 z) → Tendsto (fun n ↦ ‖(ε' n)⁻¹ • (y n - s' n)‖) atTop atTop →
      Tendsto (fun n ↦ e (u n (y n))) atTop (𝓝 (e q')) := by
  obtain ⟨δ₀, hδ₀, h⟩ :=
    hω.exists_pos_forall_tendsto_of_isBubbleLevel_parametric he he_inj hC hD hF
  refine ⟨δ₀, hδ₀, fun J₀ p u U z ε' s' Z' v' q' m' a δ y hl hδ hp hU hUD hzU hu hfl hout hann
    hin hy hy' ↦ ?_⟩
  -- The neck radius `ρ`, so small that the annuli of radius at most `2 ρ` eventually lie in `U`.
  obtain ⟨ρ, hρE, hρ, hρU⟩ := (hann.and (eventually_mem_nhdsWithin.and
    (eventually_nhdsGT_zero_mul_left two_pos
      (Complex.eventually_nhdsGT_eventually_forall_norm_sub_le_mem hl.tendsto_center
        (hU.mem_nhds hzU))))).exists
  have h8 : ∀ R x : ℝ, R * (8 * x) = 8 * R * x := fun _ _ ↦ by ring
  refine h (Ω := fun _ ↦ U) (k := 8) hl (.of_forall fun _ ↦ one_pos) (mem_Ioi.1 hρ)
    (by norm_num) hp (.of_forall fun _ ↦ hU) (.of_forall fun _ ↦ hUD) hu hfl ?_ ?_
    (fun η' hη' ↦ ?_) (fun η' hη' ↦ ?_) ?_ ?_
  · filter_upwards [hρU] with n hn w hw
    exact hn w (by simpa only [zero_add, one_smul, mul_one] using hw.2)
  · filter_upwards [hρE] with n hn
    simp only [zero_add, one_smul, one_mul, mul_one]
    rw [show 8 * ε' n / 4 = 2 * ε' n by ring]
    exact hn.trans_le hδ
  · filter_upwards [(tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 8)).eventually
      (hin η' hη')] with R hR
    simpa only [zero_add, one_smul, one_mul, h8, id] using hR
  · simpa only [zero_add, one_smul, mul_one] using hout η' hη'
  · simpa only [inv_one, one_smul, sub_zero] using hy
  · simpa only [one_mul, zero_add, one_smul] using hy'

end TauCeti.SmoothTwoForm

end
