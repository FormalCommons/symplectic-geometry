/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Sobolev.Cylinder.Wkp.Basic
import SymplecticGeometry.Analysis.Complex.EquivRealProd
import SymplecticGeometry.Analysis.Sobolev.Cylinder.Embedding
import SymplecticGeometry.Analysis.Sobolev.Cylinder.Window
import SymplecticGeometry.Data.ENNReal.Real
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Sobolev.Local.Norm.ContDiff
import TauCeti.Analysis.Sobolev.Local.SobolevEmbedding
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.Lp.Closed
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The Sobolev embedding of order `k` on the cylinder

Sections of the trivial bundle with fibre `F` over the cylinder `ℝ × ℝ/ℤ` are maps
`ξ : ℝ × ℝ → F` of period one in `t`, and `iteratedJet k ξ z = (D⁰ ξ z, …, Dᵏ ξ z)` is their
iterated jet (`Wkp/Basic.lean`). Write `W_s = [s, s + 1] × [0, 1]` for the unit windows. For
`1 ≤ p ≤ r < ∞` with `1/p - 1/r ≤ k/2` the cylinder, of dimension two, has the local Sobolev
embedding `W^{k,p} ⊂ L^r`. This file proves its window form, with constants independent of the
window, for sections of class `Cᵏ`, sums it over the windows, and extends the result from the
smooth test sections to the inclusions `W^{k+1,p} ⊂ W^{1,r}` and `W^{k,p} ⊂ L^r`.

## Main results

* `SymplecticGeometry.CylinderSobolev.exists_eLpNorm_le_mul_add_eLpNorm_iteratedJet`: there is
  `C` with `‖ξ‖_{L^r(W_s)} ≤ C (‖iteratedJet k ξ‖_{Lᵖ(W_{s - 1})} + ‖iteratedJet k ξ‖_{Lᵖ(W_s)} +
  ‖iteratedJet k ξ‖_{Lᵖ(W_{s + 1})})` for every `s` and every `Cᵏ` map `ξ` of period one in `t`.
* `SymplecticGeometry.CylinderSobolev.exists_eLpNorm_iteratedJet_one_le_mul_add`: the same one
  order up, with the first jet `iteratedJet 1 ξ = (ξ, Dξ)` in `L^r(W_s)` on the left and the
  iterated jet of order `k + 1` in `Lᵖ` on the right, for `Cᵏ⁺¹` maps `ξ`.
* `SymplecticGeometry.CylinderSobolev.exists_eLpNorm_stripMeasure_le_mul_eLpNorm_iteratedJet` and
  `SymplecticGeometry.CylinderSobolev.exists_eLpNorm_iteratedJet_one_stripMeasure_le_mul`: the
  same bounds on the whole strip `ℝ × [0, 1]`, for smooth test sections.
* `SymplecticGeometry.CylinderSobolev.Wkp.inclusionLpL F p r k : Wkp F p k →L[ℝ] Lp F r _`,
  which sends the class of a smooth test section to its class in `L^r` (`inclusionLpL_toWkp`),
  agrees with the value (`inclusionLpL_ae_eq`) and is injective (`inclusionLpL_injective`), for
  `1 ≤ p ≤ r < ∞` with `p⁻¹ - k / 2 ≤ r⁻¹`.
* `SymplecticGeometry.CylinderSobolev.Wkp.inclusionL F p r k : Wkp F p (k + 1) →L[ℝ] W1p F r`,
  the same one order up with values in `W^{1,r}` (`inclusionL_toWkp`): its value is
  `inclusionLpL F p r (k + 1)` (`valueL_inclusionL`), so it agrees with the value
  (`valueL_inclusionL_ae_eq`) and is injective (`inclusionL_injective`).
* `SymplecticGeometry.CylinderSobolev.Wkp.continuousValue_inclusionL_ae_eq`: for `2 < r < ∞`,
  which, for `p < ∞`, is possible exactly when `2 < (k + 1) p`, Tau Ceti's continuous value
  `TauCeti.CylinderSobolev.continuousValue r` of `inclusionL F p r k x` is a continuous
  representative of the value of `x`; for the class of a smooth test section `ξ` it is `ξ`, as
  a bounded continuous function (`continuousValue_inclusionL_toWkp`) and at every point
  (`coe_continuousValue_inclusionL_toWkp`).

## Proof

The local step is Tau Ceti's `TauCeti.exists_eLpNorm_le_mul_eLpNormWkp_of_inv_sub_inv_le_div_two`,
`‖u‖_{L^r(V)} ≤ C ‖u‖_{W^{k,p}(U)}` for maps `u : ℂ → F`. It is applied with `V` the unit square
and `U` the open square of side two with the same centre, both read in `ℂ` through
`Complex.equivRealProdCLM`. For a map of class `Cᵏ`, `‖u‖_{W^{k,p}(U)}` is the sum of the `Lᵖ(U)`
norms of its classical iterated derivatives (`TauCeti.eLpNormWkp_eq_sum_eLpNorm_iteratedFDeriv`).
The translation by `(s, 0)` carries the unit square onto `W_s`, and preserves the measure and the
derivatives, so the constant does not depend on `s`; the change of variables `ℂ ≃ ℝ × ℝ` does not
increase the norms of the derivatives (`ContinuousLinearEquiv.norm_iteratedFDeriv_comp_right_le`).
The open square about `W_s` is the ball of radius one about its centre for the norm of `ℝ × ℝ`,
and `TauCeti.CylinderSobolev.eLpNorm_restrict_ball_le_three_mul_add_of_periodic` bounds the
`Lᵖ` norm of the periodic iterated jet on it by its norms on `W_{s - 1}`, `W_s` and `W_{s + 1}`.
The proof has the shape of that of `TauCeti.CylinderSobolev.exists_eLpNorm_le_mul_add_eLpNorm_jet`
in `Cylinder/Embedding.lean`, which treats order one with `p = 2`.

The bound for the first jet applies the first bound to `ξ` and to `Dξ`; the iterated jet of `Dξ`
of order `k` is bounded by that of `ξ` of order `k + 1` (`norm_iteratedFDeriv_fderiv`).

On the strip, the window bounds are summed over the windows `W_n`, `n ∈ ℤ`
(`MeasureTheory.eLpNorm_stripMeasure_le_three_mul_of_forall_eLpNorm_le`, in
`Cylinder/Window.lean`), by Minkowski's inequality in `ℓ^r` and `ℓᵖ ⊂ ℓ^r`. The inclusions
extend these bounds from the dense classes of the test sections (`Wkp.denseRange_toWkp`) by
`LinearMap.extendOfNorm`, as Tau Ceti's `TauCeti.CylinderSobolev.continuousValue` is built.
For `inclusionLpL`, agreement with the value is a closed condition, by Tau Ceti's
`TauCeti.isClosed_setOf_ae_eq_apply_apply`, that holds on the test sections, and gives
injectivity with `Wkp.toLpL_injective`. The maps `valueL r ∘ inclusionL` and `inclusionLpL` are
continuous and agree on the test sections, so they are equal.

Sobolev embeddings for maps on surfaces are treated in [McDuffSalamon2012, Appendix B.1].

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012]
* [L. C. Evans, *Partial differential equations*][Evans2010], §5.6.3, Theorem 6
-/

public section

open MeasureTheory Metric Set
open TauCeti.StripSobolev (stripMeasure)
open scoped ENNReal NNReal

namespace SymplecticGeometry.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The chart `z ↦ (re z + s, im z)` of `ℝ × ℝ` by `ℂ` preserves the Lebesgue measure. -/
private theorem measurePreserving_chart (s : ℝ) :
    MeasurePreserving (fun z : ℂ ↦ Complex.equivRealProdCLM z + (s, 0)) volume volume :=
  (measurePreserving_add_right (volume.prod volume) ((s, 0) : ℝ × ℝ)).comp
    Complex.measurePreserving_equivRealProdCLM

/-- The chart `z ↦ (re z + s, im z)` of `ℝ × ℝ` by `ℂ` is a measurable embedding. -/
private theorem measurableEmbedding_chart (s : ℝ) :
    MeasurableEmbedding (fun z : ℂ ↦ Complex.equivRealProdCLM z + (s, 0)) :=
  (Complex.equivRealProdCLM.toHomeomorph.trans
    (Homeomorph.addRight ((s, 0) : ℝ × ℝ))).measurableEmbedding

/-- **The Sobolev embedding of order `k` on unit windows of the cylinder.** Let `F` be
finite-dimensional and `1 ≤ p ≤ r < ∞` with `1/p - 1/r ≤ k/2`. There is a constant `C` such that
every `Cᵏ` map `ξ : ℝ × ℝ → F` of period one in `t` satisfies, for every `s`,
`‖ξ‖_{L^r(W_s)} ≤ C (‖iteratedJet k ξ‖_{Lᵖ(W_{s - 1})} + ‖iteratedJet k ξ‖_{Lᵖ(W_s)} +
‖iteratedJet k ξ‖_{Lᵖ(W_{s + 1})})`, where `W_a = [a, a + 1] × [0, 1]`. -/
theorem exists_eLpNorm_le_mul_add_eLpNorm_iteratedJet [FiniteDimensional ℝ F] {p r : ℝ≥0}
    {k : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r) (hk : (p : ℝ)⁻¹ - (r : ℝ)⁻¹ ≤ k / 2) :
    ∃ C : ℝ≥0, ∀ {ξ : ℝ × ℝ → F}, ContDiff ℝ k ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) → ∀ s : ℝ,
      eLpNorm ξ r (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
        C * (eLpNorm (iteratedJet k ξ) p (volume.restrict (Icc (s - 1) s ×ˢ Icc 0 1)) +
          eLpNorm (iteratedJet k ξ) p (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) +
          eLpNorm (iteratedJet k ξ) p (volume.restrict (Icc (s + 1) (s + 2) ×ˢ Icc 0 1))) := by
  set e := Complex.equivRealProdCLM
  -- The unit square, and the open square of side two about it, read in `ℂ`.
  set V : Set ℂ := e ⁻¹' (Icc 0 1 ×ˢ Icc 0 1)
  set W : TopologicalSpace.Opens ℂ :=
    ⟨e ⁻¹' ball ((1 / 2 : ℝ), (1 / 2 : ℝ)) 1, isOpen_ball.preimage e.continuous⟩
  have hVcl : IsClosed V := (isClosed_Icc.prod isClosed_Icc).preimage e.continuous
  have hVc : IsCompact (closure V) := by
    rw [hVcl.closure_eq]
    exact e.toHomeomorph.isCompact_preimage.2 (isCompact_Icc.prod isCompact_Icc)
  have hVW : closure V ⊆ W := by
    rw [hVcl.closure_eq]
    refine preimage_mono fun x hx ↦ ?_
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hx
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)
      (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)
  obtain ⟨C₀, hC₀⟩ :=
    TauCeti.exists_eLpNorm_le_mul_eLpNormWkp_of_inv_sub_inv_le_div_two (F := F) hp hpr hk hVc hVW
  refine ⟨C₀ * (k + 1) * 3, fun {ξ} hξ hper s ↦ ?_⟩
  set T : ℂ → ℝ × ℝ := fun z ↦ e z + (s, 0)
  have hT : MeasurePreserving T volume volume := measurePreserving_chart s
  have hTe : MeasurableEmbedding T := measurableEmbedding_chart s
  have hV : T ⁻¹' (Icc s (s + 1) ×ˢ Icc 0 1) = V := by
    ext z
    simp only [T, V, mem_preimage, mem_prod, mem_Icc, Prod.fst_add, Prod.snd_add, add_zero]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨⟨by linarith, by linarith⟩, h₃⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨⟨by linarith, by linarith⟩, h₃⟩
  have hW : T ⁻¹' ball (s + 1 / 2, 1 / 2) 1 = W := by
    ext z
    have h : ((s + 1 / 2 : ℝ), (1 / 2 : ℝ)) = ((1 / 2 : ℝ), (1 / 2 : ℝ)) + (s, 0) := by
      simp [add_comm]
    simp only [T, W, mem_preimage, TopologicalSpace.Opens.coe_mk, mem_ball, h, dist_add_right]
  -- The derivatives of `ξ` read in the chart are bounded by the iterated jet of `ξ`.
  have hpt : ∀ l ≤ k, ∀ z, ‖iteratedFDeriv ℝ l (ξ ∘ T) z‖ ≤ ‖iteratedJet k ξ (T z)‖ := by
    intro l hl z
    have hcomp : ξ ∘ T = (fun w ↦ ξ (w + (s, 0))) ∘ e := rfl
    rw [hcomp]
    refine (e.norm_iteratedFDeriv_comp_right_le _ z l).trans ?_
    rw [iteratedFDeriv_comp_add_right]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) Complex.equivRealProdCLM_norm.le)).trans ?_
    exact norm_iteratedFDeriv_le_norm_iteratedJet hl (T z)
  have hTd : ContDiff ℝ k T := e.contDiff.add contDiff_const
  calc eLpNorm ξ r (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1))
      = eLpNorm (ξ ∘ T) r (volume.restrict V) := by
        rw [← hV, hT.eLpNorm_comp_restrict_preimage hTe]
    _ ≤ C₀ * TauCeti.eLpNormWkp p W k (ξ ∘ T) := hC₀ _
    _ = C₀ * ∑ l ∈ Finset.range (k + 1),
          eLpNorm (iteratedFDeriv ℝ l (ξ ∘ T)) p (volume.restrict (W : Set ℂ)) := by
        rw [TauCeti.eLpNormWkp_eq_sum_eLpNorm_iteratedFDeriv W.isOpen k
          (hξ.comp hTd).contDiffOn]
    _ ≤ C₀ * ∑ _l ∈ Finset.range (k + 1),
          eLpNorm (iteratedJet k ξ ∘ T) p (volume.restrict (W : Set ℂ)) := by
        gcongr with l hl
        have hl' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
        exact eLpNorm_mono ((hξ.comp hTd).continuous_iteratedFDeriv (by exact_mod_cast hl')
          |>.aestronglyMeasurable) fun z ↦ hpt l hl' z
    _ = C₀ * (((k + 1 : ℕ) : ℝ≥0∞) * eLpNorm (iteratedJet k ξ) p
          (volume.restrict (ball (s + 1 / 2, 1 / 2) 1))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hW,
          hT.eLpNorm_comp_restrict_preimage hTe]
    _ ≤ C₀ * (((k + 1 : ℕ) : ℝ≥0∞) *
          (3 * (eLpNorm (iteratedJet k ξ) p (volume.restrict (Icc (s - 1) s ×ˢ Icc 0 1)) +
            eLpNorm (iteratedJet k ξ) p (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) +
            eLpNorm (iteratedJet k ξ) p
              (volume.restrict (Icc (s + 1) (s + 2) ×ˢ Icc 0 1))))) := by
        gcongr
        exact TauCeti.CylinderSobolev.eLpNorm_restrict_ball_le_three_mul_add_of_periodic
          (continuous_iteratedJet hξ).aestronglyMeasurable (iteratedJet_add_one_of_periodic k hper)
          hp
    _ = _ := by
        push_cast
        ring

/-- **The Sobolev embedding of order `k` on unit windows, for the first jet.** Let `F` be
finite-dimensional and `1 ≤ p ≤ r < ∞` with `1/p - 1/r ≤ k/2`. There is a constant `C` such that
every `Cᵏ⁺¹` map `ξ : ℝ × ℝ → F` of period one in `t` satisfies, for every `s`,
`‖iteratedJet 1 ξ‖_{L^r(W_s)} ≤ C (‖iteratedJet (k + 1) ξ‖_{Lᵖ(W_{s - 1})} +
‖iteratedJet (k + 1) ξ‖_{Lᵖ(W_s)} + ‖iteratedJet (k + 1) ξ‖_{Lᵖ(W_{s + 1})})`, where
`W_a = [a, a + 1] × [0, 1]`. -/
theorem exists_eLpNorm_iteratedJet_one_le_mul_add [FiniteDimensional ℝ F] {p r : ℝ≥0} {k : ℕ}
    (hp : 1 ≤ p) (hpr : p ≤ r) (hk : (p : ℝ)⁻¹ - (r : ℝ)⁻¹ ≤ k / 2) :
    ∃ C : ℝ≥0, ∀ {ξ : ℝ × ℝ → F}, ContDiff ℝ (k + 1) ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ s : ℝ, eLpNorm (iteratedJet 1 ξ) r (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
        C * (eLpNorm (iteratedJet (k + 1) ξ) p (volume.restrict (Icc (s - 1) s ×ˢ Icc 0 1)) +
          eLpNorm (iteratedJet (k + 1) ξ) p (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) +
          eLpNorm (iteratedJet (k + 1) ξ) p
            (volume.restrict (Icc (s + 1) (s + 2) ×ˢ Icc 0 1))) := by
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_le_mul_add_eLpNorm_iteratedJet (F := F) hp hpr hk
  obtain ⟨C₂, hC₂⟩ :=
    exists_eLpNorm_le_mul_add_eLpNorm_iteratedJet (F := ℝ × ℝ →L[ℝ] F) hp hpr hk
  refine ⟨C₁ + C₂, fun {ξ} hξ hper s ↦ ?_⟩
  have hξk : ContDiff ℝ k ξ := hξ.of_le (by exact_mod_cast Nat.le_succ k)
  have hD : ContDiff ℝ k (fderiv ℝ ξ) := hξ.fderiv_right (by norm_cast)
  have hP : Function.Periodic ξ ((0 : ℝ), (1 : ℝ)) := fun ⟨a, b⟩ ↦ by simpa using hper a b
  have hDper : ∀ a b : ℝ, fderiv ℝ ξ (a, b + 1) = fderiv ℝ ξ (a, b) := fun a b ↦ by
    simpa using hP.fderiv (𝕜 := ℝ) (a, b)
  -- The iterated jets of order `k` of `ξ` and of `Dξ` are bounded by that of `ξ` of order `k + 1`.
  have hmono : ∀ μ : Measure (ℝ × ℝ),
      eLpNorm (iteratedJet k ξ) p μ ≤ eLpNorm (iteratedJet (k + 1) ξ) p μ := fun μ ↦
    eLpNorm_mono (continuous_iteratedJet hξk).aestronglyMeasurable
      (norm_iteratedJet_le_norm_iteratedJet_succ k)
  have hmonoD : ∀ μ : Measure (ℝ × ℝ),
      eLpNorm (iteratedJet k (fderiv ℝ ξ)) p μ ≤ eLpNorm (iteratedJet (k + 1) ξ) p μ := fun μ ↦
    -- Without this instance, its search times out for the fibre of the iterated jets of `Dξ`.
    haveI := secondCountableTopologyEither_of_left (ℝ × ℝ) (IteratedJet (ℝ × ℝ →L[ℝ] F) k)
    eLpNorm_mono (continuous_iteratedJet hD).aestronglyMeasurable (norm_iteratedJet_fderiv_le k)
  have hjet : ∀ z, ‖iteratedJet 1 ξ z‖ ≤ ‖‖ξ z‖ + ‖fderiv ℝ ξ z‖‖ := fun z ↦ by
    rw [norm_iteratedJet_one]
    exact (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans (Real.le_norm_self _)
  have hr : (1 : ℝ≥0∞) ≤ r := by exact_mod_cast hp.trans hpr
  set μ := volume.restrict (Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1)
  calc eLpNorm (iteratedJet 1 ξ) r μ
      ≤ eLpNorm (fun z ↦ ‖ξ z‖ + ‖fderiv ℝ ξ z‖) r μ :=
        eLpNorm_mono (continuous_iteratedJet hξ.one_of_succ).aestronglyMeasurable hjet
    _ ≤ eLpNorm (fun z ↦ ‖ξ z‖) r μ + eLpNorm (fun z ↦ ‖fderiv ℝ ξ z‖) r μ :=
        eLpNorm_add_le (f := fun z ↦ ‖ξ z‖) (g := fun z ↦ ‖fderiv ℝ ξ z‖) hr
    _ = eLpNorm ξ r μ + eLpNorm (fderiv ℝ ξ) r μ := by
        rw [eLpNorm_norm _ hξk.continuous.aestronglyMeasurable,
          eLpNorm_norm _ hD.continuous.aestronglyMeasurable]
    _ ≤ _ := add_le_add (hC₁ hξk hper s) (hC₂ hD hDper s)
    _ ≤ C₁ * (eLpNorm (iteratedJet (k + 1) ξ) p (volume.restrict (Icc (s - 1) s ×ˢ Icc 0 1)) +
          eLpNorm (iteratedJet (k + 1) ξ) p μ +
          eLpNorm (iteratedJet (k + 1) ξ) p
            (volume.restrict (Icc (s + 1) (s + 2) ×ˢ Icc 0 1))) +
        C₂ * (eLpNorm (iteratedJet (k + 1) ξ) p (volume.restrict (Icc (s - 1) s ×ˢ Icc 0 1)) +
          eLpNorm (iteratedJet (k + 1) ξ) p μ +
          eLpNorm (iteratedJet (k + 1) ξ) p
            (volume.restrict (Icc (s + 1) (s + 2) ×ˢ Icc 0 1))) := by
        gcongr <;> first | exact hmono _ | exact hmonoD _
    _ = _ := by
        push_cast
        ring

/-- **The Sobolev embedding of order `k` on the strip, for smooth test sections.** Let `F` be
finite-dimensional and `1 ≤ p ≤ r < ∞` with `p⁻¹ - k / 2 ≤ r⁻¹`. There is a constant `C` with
`‖ξ‖_{L^r(ℝ × [0, 1])} ≤ C ‖iteratedJet k ξ‖_{Lᵖ(ℝ × [0, 1])}` for every smooth test section
`ξ`. -/
theorem exists_eLpNorm_stripMeasure_le_mul_eLpNorm_iteratedJet [FiniteDimensional ℝ F]
    {p r : ℝ≥0∞} {k : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r) (hr : r ≠ ∞) (hk : p⁻¹ - k / 2 ≤ r⁻¹) :
    ∃ C : ℝ≥0, ∀ ξ ∈ smoothTestSection F,
      eLpNorm ξ r stripMeasure ≤ C * eLpNorm (iteratedJet k ξ) p stripMeasure := by
  have hpt : p ≠ ∞ := ne_top_of_le_ne_top hr hpr
  have hr0 : r ≠ 0 := (one_pos.trans_le (hp.trans hpr)).ne'
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_mul_add_eLpNorm_iteratedJet (F := F) (p := p.toNNReal)
    (r := r.toNNReal) (k := k) (by simpa [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hpt] using hp)
    (ENNReal.toNNReal_mono hr hpr)
    (by simpa [ENNReal.coe_toNNReal_eq_toReal] using
      ENNReal.toReal_inv_sub_toReal_inv_le_of_inv_sub_le hr0 hk)
  refine ⟨3 * C, fun ξ hξ ↦ ?_⟩
  have hξk := contDiff_of_mem_smoothTestSection hξ k
  rw [ENNReal.coe_toNNReal hpt, ENNReal.coe_toNNReal hr] at hC
  push_cast
  exact eLpNorm_stripMeasure_le_three_mul_of_forall_eLpNorm_le hξk.continuous.aestronglyMeasurable
    (continuous_iteratedJet hξk).aestronglyMeasurable hp hpr hr
    fun n ↦ hC hξk (mem_smoothTestSection_iff.1 hξ).2.1 n

/-- **The Sobolev embedding of order `k` on the strip, for the first jet.** Let `F` be
finite-dimensional and `1 ≤ p ≤ r < ∞` with `p⁻¹ - k / 2 ≤ r⁻¹`. There is a constant `C` with
`‖iteratedJet 1 ξ‖_{L^r(ℝ × [0, 1])} ≤ C ‖iteratedJet (k + 1) ξ‖_{Lᵖ(ℝ × [0, 1])}` for every smooth
test section `ξ`. -/
theorem exists_eLpNorm_iteratedJet_one_stripMeasure_le_mul [FiniteDimensional ℝ F]
    {p r : ℝ≥0∞} {k : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r) (hr : r ≠ ∞) (hk : p⁻¹ - k / 2 ≤ r⁻¹) :
    ∃ C : ℝ≥0, ∀ ξ ∈ smoothTestSection F,
      eLpNorm (iteratedJet 1 ξ) r stripMeasure ≤
        C * eLpNorm (iteratedJet (k + 1) ξ) p stripMeasure := by
  have hpt : p ≠ ∞ := ne_top_of_le_ne_top hr hpr
  have hr0 : r ≠ 0 := (one_pos.trans_le (hp.trans hpr)).ne'
  obtain ⟨C, hC⟩ := exists_eLpNorm_iteratedJet_one_le_mul_add (F := F) (p := p.toNNReal)
    (r := r.toNNReal) (k := k) (by simpa [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hpt] using hp)
    (ENNReal.toNNReal_mono hr hpr)
    (by simpa [ENNReal.coe_toNNReal_eq_toReal] using
      ENNReal.toReal_inv_sub_toReal_inv_le_of_inv_sub_le hr0 hk)
  refine ⟨3 * C, fun ξ hξ ↦ ?_⟩
  have hξk := contDiff_of_mem_smoothTestSection hξ (k + 1)
  rw [ENNReal.coe_toNNReal hpt, ENNReal.coe_toNNReal hr] at hC
  push_cast
  -- Without this instance, its search times out for the fibre of the iterated jets.
  have := secondCountableTopologyEither_of_left (ℝ × ℝ) (IteratedJet F (k + 1))
  exact eLpNorm_stripMeasure_le_three_mul_of_forall_eLpNorm_le
    (continuous_iteratedJet
      (hξk.of_le (by exact_mod_cast Nat.le_add_left 1 k))).aestronglyMeasurable
    (continuous_iteratedJet hξk).aestronglyMeasurable hp hpr hr
    fun n ↦ hC hξk (mem_smoothTestSection_iff.1 hξ).2.1 n

/-! ### The inclusions of `W^{k,p}` -/

namespace Wkp

open TauCeti.CylinderSobolev (W1p toW1p valueL valueL_toW1p_ae_eq)

variable [FiniteDimensional ℝ F] {p r : ℝ≥0∞} [hp : Fact (1 ≤ p)] [Fact (1 ≤ r)] {k : ℕ}

private theorem exists_norm_toLpL_toWkp_le (hpr : p ≤ r) (hr : r ≠ ∞) (hk : p⁻¹ - k / 2 ≤ r⁻¹) :
    ∃ C : ℝ, ∀ ξ : smoothTestSection F,
      ‖toLpL F r 0 (toWkp r 0 ξ)‖ ≤ C * ‖toWkp p k ξ‖ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_stripMeasure_le_mul_eLpNorm_iteratedJet (F := F) hp.out hpr hr hk
  refine ⟨C, fun ξ ↦ ?_⟩
  rw [toLpL_toWkp, Lp.norm_toLp, norm_toWkp]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (memLp_iteratedJet ξ.property k p).eLpNorm_ne_top) (hC ξ ξ.property)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal]

private theorem exists_norm_firstOrderL_toWkp_le (hpr : p ≤ r) (hr : r ≠ ∞)
    (hk : p⁻¹ - k / 2 ≤ r⁻¹) :
    ∃ C : ℝ, ∀ ξ : smoothTestSection F,
      ‖firstOrderL F r 0 (toWkp r 1 ξ)‖ ≤ C * ‖toWkp p (k + 1) ξ‖ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_iteratedJet_one_stripMeasure_le_mul (F := F) hp.out hpr hr hk
  refine ⟨‖firstOrderL F r 0‖ * C, fun ξ ↦ ?_⟩
  refine ((firstOrderL F r 0).le_opNorm _).trans ?_
  rw [mul_assoc]
  gcongr
  rw [norm_toWkp, norm_toWkp]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (memLp_iteratedJet ξ.property (k + 1) p).eLpNorm_ne_top) (hC ξ ξ.property)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal]

variable (F p r k) in
/-- **The Sobolev inclusion `W^{k,p} ⊂ L^r` of the cylinder.** For `F` finite-dimensional,
`1 ≤ p ≤ r < ∞` and `p⁻¹ - k / 2 ≤ r⁻¹`, the continuous extension of the map sending the class
in `W^{k,p}` of a smooth test section `ξ` to its class in `L^r(ℝ × [0, 1], F)`
(`inclusionLpL_toWkp`). It agrees with the value (`inclusionLpL_ae_eq`) and is injective
(`inclusionLpL_injective`). The exponent conditions are hypotheses of these lemmas; for exponents
with no bound on the test sections it is `0`, by the convention of `LinearMap.extendOfNorm`. -/
noncomputable def inclusionLpL : Wkp F p k →L[ℝ] Lp F r stripMeasure :=
  ((toLpL F r 0).toLinearMap ∘ₗ toWkp r 0).extendOfNorm (toWkp p k)

variable (F p r k) in
theorem inclusionLpL_def :
    inclusionLpL F p r k = ((toLpL F r 0).toLinearMap ∘ₗ toWkp r 0).extendOfNorm (toWkp p k) :=
  (rfl)

/-- `inclusionLpL` sends the class in `W^{k,p}` of a smooth test section to its class in
`L^r`. -/
theorem inclusionLpL_toWkp (hpr : p ≤ r) (hr : r ≠ ∞) (hk : p⁻¹ - k / 2 ≤ r⁻¹)
    (ξ : smoothTestSection F) :
    inclusionLpL F p r k (toWkp p k ξ) = (memLp_of_mem_smoothTestSection ξ.property r).toLp ξ := by
  rw [inclusionLpL_def, LinearMap.extendOfNorm_eq (denseRange_toWkp F p k)
    (exists_norm_toLpL_toWkp_le hpr hr hk)]
  exact toLpL_toWkp ξ

/-- **`inclusionLpL` agrees with the value**: `inclusionLpL x` in `L^r` and the value `toLpL x`
in `Lᵖ` of `x ∈ W^{k,p}` have almost everywhere equal representatives on the strip. -/
theorem inclusionLpL_ae_eq (hpr : p ≤ r) (hr : r ≠ ∞) (hk : p⁻¹ - k / 2 ≤ r⁻¹) (x : Wkp F p k) :
    inclusionLpL F p r k x =ᵐ[stripMeasure] toLpL F p k x := by
  -- The condition is closed: it is the preimage of Tau Ceti's closed set of triples
  -- `(u, v, w)` with `w = u` almost everywhere, under `x ↦ (toLpL x, 0, inclusionLpL x)`.
  refine Wkp.induction ((TauCeti.isClosed_setOf_ae_eq_apply_apply (ν := stripMeasure)
    (F₂ := F) p p r (B := fun u _ ↦ u) continuous_fst).preimage
    ((toLpL F p k).continuous.prodMk
      ((continuous_const (y := (0 : Lp F p stripMeasure))).prodMk
        (inclusionLpL F p r k).continuous)))
    (fun ξ ↦ ?_) x
  rw [inclusionLpL_toWkp hpr hr hk, toLpL_toWkp]
  exact (memLp_of_mem_smoothTestSection ξ.property r).coeFn_toLp.trans
    (memLp_of_mem_smoothTestSection ξ.property p).coeFn_toLp.symm

/-- `inclusionLpL` is injective. -/
theorem inclusionLpL_injective (hpr : p ≤ r) (hr : r ≠ ∞) (hk : p⁻¹ - k / 2 ≤ r⁻¹) :
    Function.Injective (inclusionLpL F p r k) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ toLpL_injective ?_
  have h := inclusionLpL_ae_eq hpr hr hk x
  rw [hx] at h
  rw [map_zero]
  refine Lp.ext ?_
  filter_upwards [h, Lp.coeFn_zero F r stripMeasure, Lp.coeFn_zero F p stripMeasure]
    with z h₁ h₂ h₃
  rw [← h₁, h₂, h₃]

variable (F p r k) in
/-- **The Sobolev inclusion `W^{k+1,p} ⊂ W^{1,r}` of the cylinder.** For `F` finite-dimensional,
`1 ≤ p ≤ r < ∞` and `p⁻¹ - k / 2 ≤ r⁻¹`, the continuous extension of the map sending the class
in `W^{k+1,p}` of a smooth test section `ξ` to its class `toW1p r ξ` in `W1p F r`
(`inclusionL_toWkp`). Its value is `inclusionLpL F p r (k + 1)` (`valueL_inclusionL`), so it
agrees with the value (`valueL_inclusionL_ae_eq`) and is injective (`inclusionL_injective`). The
exponent conditions are hypotheses of these lemmas; for exponents with no bound on the test
sections it is `0`, by the convention of `LinearMap.extendOfNorm`. -/
noncomputable def inclusionL : Wkp F p (k + 1) →L[ℝ] W1p F r :=
  ((firstOrderL F r 0).toLinearMap ∘ₗ toWkp r 1).extendOfNorm (toWkp p (k + 1))

variable (F p r k) in
theorem inclusionL_def :
    inclusionL F p r k =
      ((firstOrderL F r 0).toLinearMap ∘ₗ toWkp r 1).extendOfNorm (toWkp p (k + 1)) :=
  (rfl)

/-- `inclusionL` sends the class in `W^{k+1,p}` of a smooth test section to its class in
`W^{1,r}`. -/
theorem inclusionL_toWkp (hpr : p ≤ r) (hr : r ≠ ∞) (hk : p⁻¹ - k / 2 ≤ r⁻¹)
    (ξ : smoothTestSection F) :
    inclusionL F p r k (toWkp p (k + 1) ξ) =
      toW1p r (Submodule.inclusion smoothTestSection_le_testSection ξ) := by
  rw [inclusionL_def, LinearMap.extendOfNorm_eq (denseRange_toWkp F p (k + 1))
    (exists_norm_firstOrderL_toWkp_le hpr hr hk)]
  exact firstOrderL_toWkp ξ

/-- **The value of `inclusionL`** is the inclusion `inclusionLpL` of `W^{k+1,p}` in `L^r`. -/
theorem valueL_inclusionL (hpr : p ≤ r) (hr : r ≠ ∞) (hk : p⁻¹ - k / 2 ≤ r⁻¹)
    (x : Wkp F p (k + 1)) :
    valueL r (inclusionL F p r k x) = inclusionLpL F p r (k + 1) x := by
  refine Wkp.induction (isClosed_eq ((valueL r).continuous.comp (inclusionL F p r k).continuous)
    (inclusionLpL F p r (k + 1)).continuous) (fun ξ ↦ ?_) x
  rw [inclusionL_toWkp hpr hr hk,
    inclusionLpL_toWkp hpr hr (ENNReal.inv_sub_natCast_div_two_le_of_le k.le_succ hk)]
  exact Lp.ext ((valueL_toW1p_ae_eq _).trans
    (memLp_of_mem_smoothTestSection ξ.property r).coeFn_toLp.symm)

/-- **`inclusionL` agrees with the value**: the value in `L^r` of `inclusionL x` and the value
`toLpL x` in `Lᵖ` of `x ∈ W^{k+1,p}` have almost everywhere equal representatives on the strip. -/
theorem valueL_inclusionL_ae_eq (hpr : p ≤ r) (hr : r ≠ ∞) (hk : p⁻¹ - k / 2 ≤ r⁻¹)
    (x : Wkp F p (k + 1)) :
    valueL r (inclusionL F p r k x) =ᵐ[stripMeasure] toLpL F p (k + 1) x := by
  rw [valueL_inclusionL hpr hr hk]
  exact inclusionLpL_ae_eq hpr hr (ENNReal.inv_sub_natCast_div_two_le_of_le k.le_succ hk) x

/-- `inclusionL` is injective. -/
theorem inclusionL_injective (hpr : p ≤ r) (hr : r ≠ ∞) (hk : p⁻¹ - k / 2 ≤ r⁻¹) :
    Function.Injective (inclusionL F p r k) := fun x y hxy ↦
  inclusionLpL_injective hpr hr (ENNReal.inv_sub_natCast_div_two_le_of_le k.le_succ hk) <| by
    rw [← valueL_inclusionL hpr hr hk, ← valueL_inclusionL hpr hr hk, hxy]

/-! ### The continuous value of `inclusionL`

For `2 < r < ∞`, Tau Ceti's Sobolev embedding `continuousValue r : W1p F r →L[ℝ] (ℝ × ℝ →ᵇ F)`
composed with `inclusionL F p r k` sends each element of `W^{k+1,p}` to a bounded continuous
representative of its value. Such an exponent `r`, with `p ≤ r`, `2 < r` and
`p⁻¹ - k / 2 ≤ r⁻¹`, exists for `p < ∞` exactly when `2 < (k + 1) p`. -/

open TauCeti.CylinderSobolev (continuousValue testSectionToBCF)

/-- For `2 < r < ∞`, the continuous value of the image under `inclusionL` of the class of a smooth
test section `ξ` is `ξ`, as a bounded continuous function. -/
theorem continuousValue_inclusionL_toWkp (hpr : p ≤ r) (hr : 2 < r) (hrt : r ≠ ∞)
    (hk : p⁻¹ - k / 2 ≤ r⁻¹) (ξ : smoothTestSection F) :
    continuousValue r (inclusionL F p r k (toWkp p (k + 1) ξ)) =
      testSectionToBCF (Submodule.inclusion smoothTestSection_le_testSection ξ) := by
  rw [inclusionL_toWkp hpr hrt hk, TauCeti.CylinderSobolev.continuousValue_toW1p hr hrt]

/-- For `2 < r < ∞`, the continuous value of the image under `inclusionL` of the class of a smooth
test section `ξ` is `ξ` at every point. -/
theorem coe_continuousValue_inclusionL_toWkp (hpr : p ≤ r) (hr : 2 < r) (hrt : r ≠ ∞)
    (hk : p⁻¹ - k / 2 ≤ r⁻¹) (ξ : smoothTestSection F) :
    ⇑(continuousValue r (inclusionL F p r k (toWkp p (k + 1) ξ))) = (ξ : ℝ × ℝ → F) := by
  rw [inclusionL_toWkp hpr hrt hk, TauCeti.CylinderSobolev.coe_continuousValue_toW1p hr hrt,
    Submodule.coe_inclusion]

/-- **The continuous representative of an element of `W^{k+1,p}`.** For `2 < r < ∞`, the
continuous value of `inclusionL x` agrees almost everywhere on the strip with the value
`toLpL x` of `x ∈ W^{k+1,p}`. -/
theorem continuousValue_inclusionL_ae_eq (hpr : p ≤ r) (hr : 2 < r) (hrt : r ≠ ∞)
    (hk : p⁻¹ - k / 2 ≤ r⁻¹) (x : Wkp F p (k + 1)) :
    ⇑(continuousValue r (inclusionL F p r k x)) =ᵐ[stripMeasure] toLpL F p (k + 1) x :=
  (TauCeti.CylinderSobolev.valueL_ae_eq_continuousValue hr hrt _).symm.trans
    (valueL_inclusionL_ae_eq hpr hrt hk x)

end Wkp

end SymplecticGeometry.CylinderSobolev

end
