/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.Beltrami.Linear

/-!
# Beltrami coefficients of a `C¹` family of planar complex structures

Let `J : B → ℂ → AlmostComplexStructure ℂ` be a family of fields of almost complex structures on
the plane, parametrized by a real normed space `B`, which is `C¹` jointly in `(b, z)` at a point
`(b₀, w₀)` where `J b₀ w₀` is tamed by the standard area form. This file shows that on a small
disc around `w₀`, and for parameters `b` near `b₀`, the structures `J b` stay tame, their scalar
Beltrami coefficients (`TauCeti.Beltrami.coefficientEquiv`) are Lipschitz with one constant, and
they converge to the coefficient of `J b₀` uniformly on the disc as `b → b₀`.

These are the hypotheses of Tau Ceti's
`TauCeti.Beltrami.exists_isothermal_charts_tendstoUniformlyOn` with Hölder exponent `1`
(a Lipschitz function is `1`-Hölder, `LipschitzOnWith.holderOnWith`), which then gives
isothermal charts for `J b` that converge in `C¹` as `b → b₀`.

## Main results

* `TauCeti.Beltrami.exists_lipschitzOnWith_tendstoUniformlyOn_coefficient`: for a `C¹` family
  tame at `(b₀, w₀)` and parameters `bs m → b₀` along a filter, the coefficients of `J (bs m)` are
  eventually uniformly Lipschitz on a disc around `w₀` and converge uniformly there to that of
  `J b₀`.

## Implementation notes

The proof adapts that of Tau Ceti's private
`TauCeti.Beltrami.exists_isothermal_chart_of_contDiffAt_of_tames`
(`TauCeti/Analysis/Complex/Beltrami/Isothermal.lean`) from one field to a family: the Cayley
coordinate `(b, z) ↦ cayley (J b z) 1` is `C¹` at `(b₀, w₀)`
(`SymplecticForm.Tames.contMDiffAt_cayley`), hence Lipschitz on a neighbourhood of that point
(`ContDiffAt.exists_lipschitzOnWith`), which contains a product of balls on which tameness also
holds (`SymplecticForm.Tames.eventually_of_continuousAt`). There the Cayley coordinate is the
scalar coefficient (`TauCeti.Beltrami.coefficientEquiv_apply`). Its Lipschitz bound in `z` gives
the uniform Lipschitz constant, and its Lipschitz bound in `b` the uniform convergence.
-/

public section

open Filter Metric Topology
open scoped NNReal

namespace TauCeti.Beltrami

/-- Let `J` be a family of fields of almost complex structures on the plane, parametrized by a
real normed space `B`, which is `C¹` in `(b, z)` at `(b₀, w₀)` as a map into `ℂ →L[ℝ] ℂ`, with
`J b₀ w₀` tamed by the standard area form, and let `bs m → b₀` along a filter `l`. Then there are
a radius `ρ > 0`, a constant `K` and a function `μ : B → ℂ → ℂ` such that, on `ball w₀ ρ`:

* `J b₀` is tame, with scalar Beltrami coefficient `μ b₀`;
* eventually in `l`, `J (bs m)` is tame, with scalar Beltrami coefficient `μ (bs m)`;
* eventually in `l`, `μ (bs m)` is `K`-Lipschitz;
* `μ (bs m) → μ b₀` uniformly as `m` tends along `l`. -/
theorem exists_lipschitzOnWith_tendstoUniformlyOn_coefficient {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] {J : B → ℂ → AlmostComplexStructure ℂ} {b₀ : B}
    {w₀ : ℂ}
    (hJ : ContDiffAt ℝ 1
      (fun p : B × ℂ ↦ LinearMap.toContinuousLinearMap (J p.1 p.2).toLinearMap) (b₀, w₀))
    (hJ₀ : stdComplexSymplecticForm.Tames (J b₀ w₀)) {ι : Type*} {l : Filter ι} {bs : ι → B}
    (hbs : Tendsto bs l (𝓝 b₀)) :
    ∃ ρ > 0, ∃ (K : ℝ≥0) (μ : B → ℂ → ℂ)
      (hJρ : ∀ z ∈ ball w₀ ρ, stdComplexSymplecticForm.Tames (J b₀ z)),
      (∀ z (hz : z ∈ ball w₀ ρ), μ b₀ z = (coefficientEquiv ⟨J b₀ z, hJρ z hz⟩).val) ∧
      (∀ᶠ m in l, ∀ z ∈ ball w₀ ρ, ∃ hz : stdComplexSymplecticForm.Tames (J (bs m) z),
        μ (bs m) z = (coefficientEquiv ⟨J (bs m) z, hz⟩).val) ∧
      (∀ᶠ m in l, LipschitzOnWith K (μ (bs m)) (ball w₀ ρ)) ∧
      TendstoUniformlyOn (fun m ↦ μ (bs m)) (μ b₀) l (ball w₀ ρ) := by
  set μ : B → ℂ → ℂ := fun b z ↦ (AlmostComplexStructure.ofComplexModule ℂ).cayley (J b z) 1
  -- The coefficient is `C¹` at `(b₀, w₀)`, hence Lipschitz near `(b₀, w₀)`.
  have hμ : ContDiffAt ℝ 1 (fun p : B × ℂ ↦ μ p.1 p.2) (b₀, w₀) := contMDiffAt_iff_contDiffAt.mp
    ((stdComplexSymplecticForm_tames.contMDiffAt_cayley (J := fun p : B × ℂ ↦ J p.1 p.2) hJ₀
      hJ.contMDiffAt).clm_apply (contMDiffAt_const (c := (1 : ℂ))))
  obtain ⟨K, t, ht, hK⟩ := hμ.exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hρt⟩ := Metric.mem_nhds_iff.mp
    (inter_mem ht (SymplecticForm.Tames.eventually_of_continuousAt hJ.continuousAt hJ₀))
  rw [← ball_prod_same] at hρt
  have hmem {b : B} (hb : b ∈ ball b₀ ρ) {z : ℂ} (hz : z ∈ ball w₀ ρ) :
      (b, z) ∈ t ∧ stdComplexSymplecticForm.Tames (J b z) :=
    hρt (Set.mk_mem_prod hb hz)
  have hcoe {b : B} (hb : b ∈ ball b₀ ρ) {z : ℂ} (hz : z ∈ ball w₀ ρ) :
      μ b z = (coefficientEquiv ⟨J b z, (hmem hb hz).2⟩).val :=
    (coefficientEquiv_apply (J b z) (hmem hb hz).2).symm
  have hb₀ : b₀ ∈ ball b₀ ρ := mem_ball_self hρ
  have hbsρ : ∀ᶠ m in l, bs m ∈ ball b₀ ρ := hbs.eventually (isOpen_ball.mem_nhds hb₀)
  refine ⟨ρ, hρ, K, μ, fun z hz ↦ (hmem hb₀ hz).2, fun z hz ↦ hcoe hb₀ hz, ?_, ?_, ?_⟩
  · filter_upwards [hbsρ] with m hm z hz
    exact ⟨(hmem hm hz).2, hcoe hm hz⟩
  · -- In `z`, the coefficient is the restriction of a `K`-Lipschitz function along `Prod.mk b`.
    filter_upwards [hbsρ] with m hm
    simpa [Function.comp_def] using hK.comp (LipschitzWith.prodMk_left (bs m)).lipschitzOnWith
      fun z hz ↦ (hmem hm hz).1
  · -- In `b`, the same Lipschitz bound gives `dist (μ b₀ z) (μ b z) ≤ K * dist b₀ b`.
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hK1 : (0 : ℝ) < K + 1 := by positivity
    filter_upwards [hbsρ, hbs.eventually (ball_mem_nhds b₀ (div_pos hε hK1))] with m hm hmε z hz
    have hdist := hK.dist_le_mul (b₀, z) (hmem hb₀ hz).1 (bs m, z) (hmem hm hz).1
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at hdist
    rw [dist_comm, lt_div_iff₀ hK1] at hmε
    calc dist (μ b₀ z) (μ (bs m) z) ≤ K * dist b₀ (bs m) := hdist
      _ ≤ (K + 1) * dist b₀ (bs m) := by nlinarith [dist_nonneg (x := b₀) (y := bs m)]
      _ < ε := by linarith

end TauCeti.Beltrami
