/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import Mathlib.Data.Finset.Fold
import TauCeti.Order.Filter.AtTopBot

/-!
# Bubble trees with a mass gap as small as asked

Tau Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_isBubbleTree` finds,
for Floer solutions concentrating a mass at a point, a bubble tree
(`TauCeti.SmoothTwoForm.IsBubbleTree`) with *some* mass gap `η > 0`. A tree with gap `η` is not a
tree with a smaller gap, since its unit discs keep all but at most `η` of the mass, a condition
that gets stronger as `η` shrinks. The neck estimates between consecutive levels need the mass left
outside the unit disc of a level, at most `η`, to lie below a threshold that depends only on the
data, so the trees have to be built with a small gap from the start.

This file proves that this can be done: there is `η₁ > 0` such that every `η ∈ (0, η₁]` is the
gap of a bubble tree at every concentration of mass, along a subsequence. Tau Ceti's theorem
follows with `η = η₁`.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_le_exists_isBubbleTree`: a concentration of mass in a rescaled plane carries a
  bubble tree with any mass gap `η ∈ (0, η₁]`, along a subsequence.
* `exists_pos_forall_le_exists_isBubbleTree_of_tendsto_setIntegral_ball`: the same at a bubbling
  point of the solutions themselves.
* `exists_pos_forall_le_exists_strictMono_forall_mem_exists_isBubbleTree_parametric`: for every
  `η ∈ (0, η₁]`, one subsequence of solutions of a family carries bubble trees at all the points
  of a finite set of bubbling points, with the one mass gap `η` for all of them.

## Proof

The proofs adapt those of Tau Ceti's `IsNondegenerate.exists_pos_forall_exists_isBubbleTree`,
`IsNondegenerate.exists_pos_forall_exists_isBubbleTree_of_tendsto_setIntegral_ball` and
`IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree_parametric`, in the namespace
`TauCeti.SmoothTwoForm` (`TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree`). Let `δ` be the
threshold of a level (`IsNondegenerate.exists_pos_forall_exists_isBubbleLevel`) and `η₁ = δ / 2`.
For `η ≤ η₁`, the level at a concentration of a mass `m` is normalised by
`a = m - min η (m / 2)`, in place of Tau Ceti's `m - min (δ / 2) (m / 2)`: then `m - a ≤ η < δ`,
and the masses `m' z` of the level satisfy `δ ≤ m' z ≤ a`, hence `η ≤ m' z` and `m' z + η ≤ m`.
The induction on `⌈m / η⌉` then goes through as in Tau Ceti. For finitely many bubbling points,
the thresholds of the discs about the points are chosen first, before any gap or subsequence, and
the common threshold is the least of them and `1`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (the soft rescaling) and the proof of Theorem 5.3.1 (the induction on the levels of
  the bubble tree).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {Ks Kt : P → ℝ × ℝ → M → ℝ} {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Bubble trees with a mass gap as small as asked, for a family of data.** Under the hypotheses
of `TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_isBubbleTree`, there is
`η₁ > 0` such that every `η` with `0 < η ≤ η₁` is a mass gap of that theorem: whenever the
rescalings `w ↦ uₙ(sₙ + εₙ w)` of solutions `uₙ` at parameters `pₙ → p₀` concentrate a mass
`m > 0` at `w₀`, along a subsequence `φ` they carry a bubble tree at `w₀` of mass `m` with mass
gap `η` (`TauCeti.SmoothTwoForm.IsBubbleTree`), for the energies of the data at the parameters
`p_{φ n}`.

Tau Ceti's theorem follows with `η = η₁`. -/
theorem exists_pos_forall_le_exists_isBubbleTree
    (hω : ω.IsNondegenerate) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {p₀ : P} {z₀ : ℝ × ℝ} {ρ : ℝ}
    (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hρ : 0 < ρ) (hCW : C ×ˢ closedBall z₀ ρ ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    {J₀ : SmoothAlmostComplexStructure I M}
    (hJ₀ : ∀ x, J p₀ z₀ x = J₀.almostComplexStructureAt x) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η₁ →
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄
      ⦃A m ε₀ ρ₁ : ℝ⦄ ⦃f : ℝ × ℝ → ℝ⦄,
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z₀ ρ)) →
      (∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) (ball z₀ ρ)) →
      (∀ n, ∫ y in ball z₀ ρ, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y ≤ A) →
      Tendsto p atTop (𝓝 p₀) →
      (∀ᶠ n in atTop, 0 < ε n) → Tendsto ε atTop (𝓝 ε₀) →
      Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 z₀) →
      0 < ρ₁ → IntegrableOn f (ball w₀ ρ₁ \ {w₀}) →
      (∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
        (𝓝 (m + ∫ y in ball w₀ r \ {w₀}, f y))) →
      0 < m → ∃ φ : ℕ → ℕ, StrictMono φ ∧
        IsBubbleTree ω (fun n ↦ Ks (p (φ n))) (fun n ↦ Kt (p (φ n))) J₀ e η (u ∘ φ) (s ∘ φ)
          (ε ∘ φ) w₀ m := by
  obtain ⟨δ, hδ, hlevel⟩ := hω.exists_pos_forall_exists_isBubbleLevel he he_inj hW hC hρ hCW hJ
    hXs hXt hJt hc hJc hBs hBt hJ₀
  refine ⟨δ / 2, half_pos hδ, fun η hη hηδ p u s ε w₀ A m ε₀ ρ₁ f hu hfl hint hA hp hε hε₀ hsw
    hρ₁ hf hm hm₀ ↦ ?_⟩
  -- Induction on a bound `N η` of the mass, which drops by `η` from a level to the next.
  obtain ⟨N, hmN⟩ : ∃ N : ℕ, m ≤ N * η := ⟨⌈m / η⌉₊, (div_le_iff₀ hη).1 (Nat.le_ceil _)⟩
  induction N generalizing p u s ε w₀ m ε₀ ρ₁ f with
  | zero => exact (hm₀.not_ge (by simpa using hmN)).elim
  | succ N ih =>
    -- The level at `w₀` keeps the part `m - min η (m / 2)` of the mass in the unit disc.
    obtain ⟨φ, ε', s', Z, v, q, m', hφ, hL, hZm⟩ := hlevel hu hfl hint hA hp hε hε₀ hsw hρ₁ hf hm
      (a := m - min η (m / 2)) (by linarith [min_le_right η (m / 2)])
      (by linarith [lt_min hη (half_pos hm₀)])
      (by linarith [min_le_left η (m / 2)])
    -- Its masses lie between `δ ≥ η` and `m - η`.
    have hmass (z : ℝ × ℝ) (hz : z ∈ Z) : η ≤ m' z ∧ m' z + η ≤ m := by
      obtain ⟨h₁, h₂⟩ := hZm z hz
      refine ⟨by linarith, ?_⟩
      rcases le_total η (m / 2) with h | h
      · rw [min_eq_left h] at h₂
        linarith
      · rw [min_eq_right h] at h₂
        linarith
    -- The concentration at each bubbling point is of the form assumed, for the composed centres
    -- and scales, so the induction hypothesis applies there along every further subsequence.
    rw [Nat.cast_succ, add_mul, one_mul] at hmN
    have hchild (z : ℝ × ℝ) (hz : z ∈ Z) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
        ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ IsBubbleTree ω (fun n ↦ Ks (p (φ ((ψ ∘ ψ') n))))
          (fun n ↦ Kt (p (φ ((ψ ∘ ψ') n)))) J₀ e η (u ∘ φ ∘ (ψ ∘ ψ'))
          ((fun n ↦ s (φ n) + ε (φ n) • s' n) ∘ (ψ ∘ ψ'))
          ((fun n ↦ ε (φ n) * ε' n) ∘ (ψ ∘ ψ')) z (m' z) := by
      have hL' := hL.comp_strictMono hψ
      have hφψ := (hφ.comp hψ).tendsto_atTop
      have hE := hL'.tendsto_mul_scale (hφψ.eventually hε) (hε₀.comp hφψ)
      exact ih (p := p ∘ φ ∘ ψ) (u := u ∘ φ ∘ ψ)
        (s := fun n ↦ s (φ (ψ n)) + ε (φ (ψ n)) • s' (ψ n))
        (ε := fun n ↦ ε (φ (ψ n)) * ε' (ψ n)) (w₀ := z) (m := m' z) (ε₀ := 0)
        (ρ₁ := 1) (f := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (fun _ ↦ hu _)
        (fun _ ↦ hfl _) (fun _ ↦ hint _) (fun _ ↦ hA _) (hp.comp hφψ)
        (hE.eventually self_mem_nhdsWithin) (tendsto_nhds_of_tendsto_nhdsWithin hE)
        (hL'.tendsto_add_smul (hε₀.comp hφψ) (hsw.comp hφψ) z) one_pos
        hL.integrable.integrableOn (hL'.tendsto_setIntegral_ball_sdiff hz)
        (by linarith [hmass z hz]) (by linarith [hmass z hz])
    -- One subsequence carries the trees at all the finitely many bubbling points.
    obtain ⟨χ, hχ, hT⟩ := extraction_forall_mem_finset (s := Z)
      (P := fun z ψ ↦ IsBubbleTree ω (fun n ↦ Ks (p (φ (ψ n)))) (fun n ↦ Kt (p (φ (ψ n)))) J₀ e
        η (u ∘ φ ∘ ψ) ((fun n ↦ s (φ n) + ε (φ n) • s' n) ∘ ψ)
        ((fun n ↦ ε (φ n) * ε' n) ∘ ψ) z (m' z))
      hchild fun z _ ψ ψ' hψ' h ↦ h.comp_strictMono hψ'
    exact ⟨φ ∘ χ, hφ.comp hχ, .intro (ε' ∘ χ) (s' ∘ χ) Z v q m' _ (hL.comp_strictMono hχ)
      ⟨by linarith [min_le_right η (m / 2)], by linarith [min_le_left η (m / 2)]⟩
      hmass hT⟩

/-- **Bubble trees with a mass gap as small as asked, at a bubbling point of solutions of a
family.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_exists_isBubbleTree_of_tendsto_setIntegral_ball`, in the
namespace `TauCeti.SmoothTwoForm`, there is `η₁ > 0` such that every `η` with `0 < η ≤ η₁` is a
mass gap of that theorem: whenever solutions `uₙ` at parameters `pₙ → p₀` concentrate a mass
`m > 0` at `z₀`, along a subsequence `φ` they carry a bubble tree at `z₀` of mass `m` with mass
gap `η`, for the trivial rescaling `w ↦ uₙ(0 + 1 • w)` and the energies of the data at the
parameters `p_{φ n}`. -/
theorem exists_pos_forall_le_exists_isBubbleTree_of_tendsto_setIntegral_ball
    (hω : ω.IsNondegenerate) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {p₀ : P} {z₀ : ℝ × ℝ} {ρ : ℝ}
    (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hρ : 0 < ρ) (hCW : C ×ˢ closedBall z₀ ρ ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    {J₀ : SmoothAlmostComplexStructure I M}
    (hJ₀ : ∀ x, J p₀ z₀ x = J₀.almostComplexStructureAt x) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η₁ →
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A m : ℝ⦄ ⦃f : ℝ × ℝ → ℝ⦄,
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z₀ ρ)) →
      (∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) (ball z₀ ρ)) →
      (∀ n, ∫ y in ball z₀ ρ, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y ≤ A) →
      Tendsto p atTop (𝓝 p₀) →
      IntegrableOn f (ball z₀ ρ \ {z₀}) →
      (∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z₀ r,
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
        (𝓝 (m + ∫ y in ball z₀ r \ {z₀}, f y))) →
      0 < m → ∃ φ : ℕ → ℕ, StrictMono φ ∧
        IsBubbleTree ω (fun n ↦ Ks (p (φ n))) (fun n ↦ Kt (p (φ n))) J₀ e η (u ∘ φ) (fun _ ↦ 0)
          (fun _ ↦ 1) z₀ m := by
  obtain ⟨η₁, hη₁, htree⟩ := hω.exists_pos_forall_le_exists_isBubbleTree he he_inj hW hC hρ hCW
    hJ hXs hXt hJt hc hJc hBs hBt hJ₀
  refine ⟨η₁, hη₁, fun η hη hηη₁ p u A m f hu hfl hint hA hp hf hm hm₀ ↦ ?_⟩
  -- The rescaling `w ↦ 0 + 1 • w` of the solutions themselves, concentrating at `z₀`.
  exact htree hη hηη₁ (s := fun _ ↦ 0) (ε := fun _ ↦ 1) (w₀ := z₀) hu hfl hint hA hp
    (.of_forall fun _ ↦ one_pos) tendsto_const_nhds (by simp) hρ hf
    (by simpa only [zero_add, one_smul, one_mul] using hm) hm₀

/-- **Bubble trees with one small mass gap at all the bubbling points at once, for a family of
data.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree_parametric`,
there is `η₁ > 0` such that for every `η` with `0 < η ≤ η₁` there is one subsequence `φ` along
which every point `z` of the finite set `Z` of bubbling points carries a bubble tree of mass `m z`
with mass gap `η`, for the structure `J₀ = J_{p₀}(z, ·)` frozen at `z` and the energies of the data
at the parameters `p_{φ n}`.

Tau Ceti's theorem gives each point a gap of its own. Here a single gap serves every point of
`Z`, and it may be any `η` with `0 < η ≤ η₁`. -/
theorem exists_pos_forall_le_exists_strictMono_forall_mem_exists_isBubbleTree_parametric
    (hω : ω.IsNondegenerate)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))}
    {C : Set P} {p₀ : P} {U : Set (ℝ × ℝ)} (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hU : IsOpen U)
    (hCU : C ×ˢ U ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D, IsCompact D → D ⊆ U → ∃ c > 0, ∀ p ∈ C, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    (hB : ∀ D, IsCompact D → D ⊆ U → ∃ B, ∀ p ∈ C, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    {p : ℕ → P} (hp : Tendsto p atTop (𝓝 p₀)) {u : ℕ → ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)}
    {m f : ℝ × ℝ → ℝ} (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) U)
    (hfl : ∀ n, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p n) y (u n y))
      (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) U)
    (hZU : ↑Z ⊆ U)
    (hJ₀ : ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p₀ z x v = J₀ x v)
    (hf : IntegrableOn f (U \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r,
      ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z r \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η₁ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ Z,
      ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J p₀ z x v = J₀ x v) ∧
        IsBubbleTree ω (fun n ↦ Ks (p (φ n))) (fun n ↦ Kt (p (φ n))) J₀ e η (u ∘ φ) (fun _ ↦ 0)
          (fun _ ↦ 1) z (m z) := by
  -- At each bubbling point, a threshold below which every gap is that of a tree along a further
  -- subsequence of any subsequence.
  have hpt (z : ℝ × ℝ) : ∃ η₁ > 0, z ∈ Z → ∃ J₀ : SmoothAlmostComplexStructure I M,
      (∀ x v, J p₀ z x v = J₀ x v) ∧ ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η₁ → ∀ ψ : ℕ → ℕ, StrictMono ψ →
        ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ IsBubbleTree ω (fun n ↦ Ks (p ((ψ ∘ ψ') n)))
          (fun n ↦ Kt (p ((ψ ∘ ψ') n))) J₀ e η (u ∘ (ψ ∘ ψ')) (fun _ ↦ 0) (fun _ ↦ 1) z
          (m z) := by
    by_cases hz : z ∈ Z
    swap
    · exact ⟨1, one_pos, fun h ↦ (hz h).elim⟩
    -- An open disc about `z` inside `U`, meeting `Z` only at `z`.
    obtain ⟨ρ', hρ', hρ'U⟩ := Metric.isOpen_iff.1
      (hU.sdiff ((Z.finite_toSet.subset sdiff_subset).isClosed (s := ↑Z \ {z})))
      z ⟨hZU hz, fun h ↦ h.2 rfl⟩
    -- A smaller closed disc, of a radius `ρ` at which the energies converge, on which the data
    -- are uniformly tame and bounded.
    obtain ⟨ρ, hmρ, hρ, hρρ'⟩ := ((hm z hz).and (Ioo_mem_nhdsGT hρ')).exists
    have hDU' : closedBall z ρ ⊆ U \ (↑Z \ {z}) := (closedBall_subset_ball hρρ').trans hρ'U
    have hDU : closedBall z ρ ⊆ U := hDU'.trans sdiff_subset
    have hBU : ball z ρ ⊆ U := ball_subset_closedBall.trans hDU
    have hBZ : ball z ρ \ {z} ⊆ U \ ↑Z := fun y hy ↦
      ⟨hBU hy.1, fun hyZ ↦ (hDU' (ball_subset_closedBall hy.1)).2 ⟨hyZ, hy.2⟩⟩
    obtain ⟨J₀, hJ₀z⟩ := hJ₀ z hz
    obtain ⟨c, hc, hJcD⟩ := hJc _ (isCompact_closedBall z _) hDU
    obtain ⟨B, hBD⟩ := hB _ (isCompact_closedBall z _) hDU
    obtain ⟨η₁, hη₁, htree⟩ :=
      hω.exists_pos_forall_le_exists_isBubbleTree_of_tendsto_setIntegral_ball he he_inj hW hC hρ
        ((prod_mono subset_rfl hDU).trans hCU) hJ hXs hXt
        (fun q hq y hy ↦ hJt q hq y (hDU hy)) hc hJcD (fun q hq y hy x ↦ (hBD q hq y hy x).1)
        (fun q hq y hy x ↦ (hBD q hq y hy x).2) fun x ↦ AlmostComplexStructure.ext fun v ↦ by
          rw [hJ₀z, SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    refine ⟨η₁, hη₁, fun _ ↦ ⟨J₀, hJ₀z, fun η hη hηη₁ ψ hψ ↦ ?_⟩⟩
    -- The energies over the disc converge, so they are bounded.
    obtain ⟨A, hA⟩ := (hmρ.comp hψ.tendsto_atTop).bddAbove_range
    exact htree hη hηη₁ (p := p ∘ ψ) (u := u ∘ ψ) (A := A) (m := m z) (f := f)
      (fun n ↦ (hu (ψ n)).mono hBU) (fun n y hy ↦ hfl (ψ n) y (hBU hy))
      (fun n ↦ (hint (ψ n)).mono_set hBU) (fun n ↦ hA ⟨n, rfl⟩) (hp.comp hψ.tendsto_atTop)
      (hf.mono_set hBZ) ((hm z hz).mono fun r hr ↦ hr.comp hψ.tendsto_atTop) (hm₀ z hz)
  choose η₁ hη₁ hT using hpt
  -- The common threshold: the least of `1` and the thresholds of the points of `Z`.
  refine ⟨Z.fold min 1 η₁, (Finset.lt_fold_min _).2 ⟨one_pos, fun z _ ↦ hη₁ z⟩,
    fun η hη hηle ↦ ?_⟩
  have hηZ (z : ℝ × ℝ) (hz : z ∈ Z) : η ≤ η₁ z := ((Finset.le_fold_min _).1 hηle).2 z hz
  obtain ⟨φ, hφ, hφT⟩ := extraction_forall_mem_finset (s := Z)
    (P := fun z ψ ↦ ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J p₀ z x v = J₀ x v) ∧
      IsBubbleTree ω (fun n ↦ Ks (p (ψ n))) (fun n ↦ Kt (p (ψ n))) J₀ e η (u ∘ ψ) (fun _ ↦ 0)
        (fun _ ↦ 1) z (m z))
    (fun z hz ψ hψ ↦ by
      obtain ⟨J₀, hJ₀z, htree⟩ := hT z hz
      obtain ⟨ψ', hψ', hT'⟩ := htree hη (hηZ z hz) ψ hψ
      exact ⟨ψ', hψ', J₀, hJ₀z, hT'⟩)
    -- Bubble trees pass to subsequences.
    fun z _ ψ ψ' hψ' ⟨J₀, hJ₀z, hT'⟩ ↦ ⟨J₀, hJ₀z, hT'.comp_strictMono hψ'⟩
  exact ⟨φ, hφ, hφT⟩

end TauCeti.SmoothTwoForm.IsNondegenerate

end
