/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Sobolev.Cylinder.Wkp.Basic
import SymplecticGeometry.Analysis.Complex.EquivRealProd
import SymplecticGeometry.Analysis.Sobolev.Cylinder.Embedding
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Sobolev.Local.Norm.ContDiff
import TauCeti.Analysis.Sobolev.Local.SobolevEmbedding
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The Sobolev embedding of order `k` on unit windows of the cylinder

Sections of the trivial bundle with fibre `F` over the cylinder `ℝ × ℝ/ℤ` are maps
`ξ : ℝ × ℝ → F` of period one in `t`, and `iteratedJet k ξ z = (D⁰ ξ z, …, Dᵏ ξ z)` is their
iterated jet (`Wkp/Basic.lean`). Write `W_s = [s, s + 1] × [0, 1]` for the unit windows. For
`1 ≤ p ≤ r < ∞` with `1/p - 1/r ≤ k/2` the cylinder, of dimension two, has the local Sobolev
embedding `W^{k,p} ⊂ L^r`; this file proves its window form, with constants independent of the
window, for sections of class `Cᵏ`.

## Main results

* `SymplecticGeometry.CylinderSobolev.exists_eLpNorm_le_mul_add_eLpNorm_iteratedJet`: there is
  `C` with `‖ξ‖_{L^r(W_s)} ≤ C (‖iteratedJet k ξ‖_{Lᵖ(W_{s - 1})} + ‖iteratedJet k ξ‖_{Lᵖ(W_s)} +
  ‖iteratedJet k ξ‖_{Lᵖ(W_{s + 1})})` for every `s` and every `Cᵏ` map `ξ` of period one in `t`.
* `SymplecticGeometry.CylinderSobolev.exists_eLpNorm_iteratedJet_one_le_mul_add`: the same one
  order up, with the first jet `iteratedJet 1 ξ = (ξ, Dξ)` in `L^r(W_s)` on the left and the
  iterated jet of order `k + 1` in `Lᵖ` on the right, for `Cᵏ⁺¹` maps `ξ`.

## Proof

The local step is Tau Ceti's `TauCeti.exists_eLpNorm_le_mul_eLpNormWkp_of_inv_sub_inv_le_div_two`,
`‖u‖_{L^r(V)} ≤ C ‖u‖_{W^{k,p}(U)}` for maps `u : ℂ → F`. It is applied with `V` the unit square
and `U` the open square of side two with the same centre, both read in `ℂ` through
`Complex.equivRealProdCLM`. For a map of class `Cᵏ`, `‖u‖_{W^{k,p}(U)}` is the sum of the `Lᵖ(U)`
norms of its classical iterated derivatives (`TauCeti.eLpNormWkp_eq_sum_eLpNorm_iteratedFDeriv`).
The translation by `(s, 0)` carries the unit square onto `W_s`, and preserves the measure and the
derivatives, so the constant does not depend on `s`; the change of variables `ℂ ≃ ℝ × ℝ` does not
increase the norms of the derivatives (`ContinuousLinearEquiv.norm_iteratedFDeriv_comp_right_le`).
The open square about `W_s` is the ball of radius one about its centre for the norm of `ℝ × ℝ`.
It lies in three periods of a window of width two
(`TauCeti.CylinderSobolev.eLpNorm_restrict_ball_le_three_mul_of_periodic`), and the unit windows
`W_{s - 1}`, `W_s`, `W_{s + 1}` cover that window. This passage from the disc to the windows
follows the proof of `TauCeti.CylinderSobolev.exists_eLpNorm_le_mul_add_eLpNorm_jet` in
`Cylinder/Embedding.lean`, which treats order one with `p = 2`.

The bound for the first jet applies the first bound to `ξ` and to `Dξ`; the iterated jet of `Dξ`
of order `k` is bounded by that of `ξ` of order `k + 1` (`norm_iteratedFDeriv_fderiv`).

Sobolev embeddings for maps on surfaces are treated in [McDuffSalamon2012, Appendix B.1].

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012]
* [L. C. Evans, *Partial differential equations*][Evans2010], §5.6.3, Theorem 6
-/

public section

open MeasureTheory Metric Set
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
  -- The iterated jet of `ξ` has period one in `t`.
  have hP : Function.Periodic ξ ((0 : ℝ), (1 : ℝ)) := fun ⟨a, b⟩ ↦ by simpa using hper a b
  have hJper : ∀ a b : ℝ, iteratedJet k ξ (a, b + 1) = iteratedJet k ξ (a, b) := fun a b ↦
    funext fun j ↦ by simpa using hP.iteratedFDeriv (𝕜 := ℝ) j (a, b)
  -- The derivatives of `ξ` read in the chart are bounded by the iterated jet of `ξ`.
  have hpt : ∀ l ≤ k, ∀ z, ‖iteratedFDeriv ℝ l (ξ ∘ T) z‖ ≤ ‖iteratedJet k ξ (T z)‖ := by
    intro l hl z
    have hcomp : ξ ∘ T = (fun w ↦ ξ (w + (s, 0))) ∘ e := rfl
    rw [hcomp]
    refine (e.norm_iteratedFDeriv_comp_right_le _ z l).trans ?_
    rw [iteratedFDeriv_comp_add_right]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) Complex.norm_equivRealProdCLM_le_one)).trans ?_
    simpa using norm_le_pi_norm (iteratedJet k ξ (T z)) ⟨l, Nat.lt_succ_of_le hl⟩
  have hTd : ContDiff ℝ k T := e.contDiff.add contDiff_const
  set w : Fin 3 → Set (ℝ × ℝ) :=
    ![Icc (s - 1) s ×ˢ Icc 0 1, Icc s (s + 1) ×ˢ Icc 0 1, Icc (s + 1) (s + 2) ×ˢ Icc 0 1]
  have hcover : Ioo ((s + 1 / 2, (1 / 2 : ℝ)).1 - 1) ((s + 1 / 2, (1 / 2 : ℝ)).1 + 1) ×ˢ
      Icc (0 : ℝ) 1 ⊆ ⋃ i, w i := by
    rintro ⟨a, b⟩ ⟨⟨h₁, h₂⟩, hb⟩
    rw [mem_iUnion]
    rcases le_total a s with h | h
    · exact ⟨0, ⟨by linarith, h⟩, hb⟩
    rcases le_total a (s + 1) with h' | h'
    · exact ⟨1, ⟨h, h'⟩, hb⟩
    · exact ⟨2, ⟨h', by linarith⟩, hb⟩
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
          (3 * ∑ i, eLpNorm (iteratedJet k ξ) p (volume.restrict (w i)))) := by
        gcongr
        exact (TauCeti.CylinderSobolev.eLpNorm_restrict_ball_le_three_mul_of_periodic
          (continuous_iteratedJet hξ).stronglyMeasurable hJper hp _).trans
          (by
            gcongr
            exact eLpNorm_restrict_le_sum_of_subset_iUnion _ (by exact_mod_cast hp) hcover)
    _ = _ := by
        rw [Fin.sum_univ_three]
        push_cast
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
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

end SymplecticGeometry.CylinderSobolev

end
