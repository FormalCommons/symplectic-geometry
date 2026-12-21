/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
import TauCeti.Analysis.Calculus.Equicontinuity
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Compactness.Uniform
import TauCeti.Analysis.Hofer
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Derivative bounds for converging solutions of the Cauchy–Riemann equation

Let `Ω ⊆ ℂ` be open, write `z = s + i t`, and let `V` be a finite-dimensional real normed space.
Let `u n : ℂ → V` be weak solutions on `Ω`, for an exponent `p > 2`, of the homogeneous equation
`∂ₛu + J n (z, u) ∂ₜu = 0`, where the `J n` are of class `C¹` jointly in `(z, x)`, converge in
`C¹` on compact sets, and square to `-1` along the maps. If the `u n` converge locally uniformly
on `Ω`, then their derivatives are bounded on every compact subset of `Ω`, uniformly in `n`
(`TauCeti.exists_norm_fderiv_le_of_isWeakCauchyRiemannOn_of_tendstoLocallyUniformlyOn`).

The hypothesis `J n (z, u n z)² = -1` cannot be dropped: for `J = 0` the maps
`u n (s + i t) = sin (n² t) / n` solve the equation and tend to `0` uniformly, while their
derivatives blow up.

## The argument

This is the bubbling argument of McDuff–Salamon, Section 4.2. Each `u n` is `C¹`
(`TauCeti.contDiffOn_of_isWeakCauchyRiemannOn`). If the derivatives were unbounded on a compact
`K ⊆ Ω` along a subsequence, then, after passing to a further subsequence, they would blow up
along points `z n → z₀ ∈ K`. Hofer's lemma (`TauCeti.exists_tendsto_norm_fderiv_rescale_le`)
gives centres `c n → z₀` and scales `ε n → 0` for which the rescaled maps
`w ↦ u n (c n + ε n w)` have derivative of norm `1` at `0` and of norm at most `2` on the unit
disc. They solve the equation for the rescaled structures `J n (c n + ε n w, x)`, which converge
in `C¹` on compact sets to the structure `J₀ (z₀, x)` frozen at `z₀`
(`TauCeti.TendstoContDiffAt.comp`), and they converge uniformly on the unit disc to the constant
`v z₀`, where `v` is the limit of the `u n`
(`TendstoLocallyUniformlyOn.tendstoUniformlyOn_comp_add_smul`). The compactness theorem
`TauCeti.exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_norm_fderiv_le`
then gives a subsequence converging in `C¹` on the unit disc, necessarily to that constant, whose
derivative at `0` vanishes; but the derivatives of the rescaled maps at `0` have norm `1`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  Section 4.2 (rescaling where the derivatives blow up) and Theorem 4.1.1.
-/

public section

open Complex Filter Metric MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Opens ℂ}

omit [FiniteDimensional ℝ V] in
/-- The affine maps `(w, x) ↦ (c n + ε n w, x)` converge in `C¹` to `(w, x) ↦ (z₀, x)` when
`c n → z₀` and `ε n → 0`. -/
private theorem tendstoContDiffAt_one_affine {c : ℕ → ℂ} {ε : ℕ → ℝ} {z₀ : ℂ}
    (hc : Tendsto c atTop (𝓝 z₀)) (hε : Tendsto ε atTop (𝓝 0)) (q₀ : ℂ × V) :
    TendstoContDiffAt ℝ 1 (fun n (q : ℂ × V) ↦ (c n + ε n • q.1, q.2))
      (fun q ↦ (z₀, q.2)) atTop q₀ := by
  have hd (a : ℂ) (b : ℝ) (q : ℂ × V) : HasFDerivAt (fun q : ℂ × V ↦ (a + b • q.1, q.2))
      ((b • ContinuousLinearMap.fst ℝ ℂ V).prod (ContinuousLinearMap.snd ℝ ℂ V)) q :=
    ((hasFDerivAt_fst.const_smul b).const_add a).prodMk hasFDerivAt_snd
  have hd₀ (q : ℂ × V) : HasFDerivAt (fun q : ℂ × V ↦ (z₀, q.2))
      ((0 : ℂ × V →L[ℝ] ℂ).prod (ContinuousLinearMap.snd ℝ ℂ V)) q :=
    (hasFDerivAt_const z₀ q).prodMk hasFDerivAt_snd
  rw [tendstoContDiffAt_iff]
  intro k hk
  have hk1 : k ≤ 1 := by exact_mod_cast hk
  interval_cases k
  · simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def]
    refine ((continuousMultilinearCurryFin0 ℝ (ℂ × V) (ℂ × V)).symm.continuous.tendsto _).comp ?_
    have h₁ := (hc.comp tendsto_fst).add ((hε.comp tendsto_fst).smul
      ((continuous_fst.tendsto q₀).comp (tendsto_snd (f := (atTop : Filter ℕ)))))
    rw [zero_smul, add_zero] at h₁
    exact h₁.prodMk_nhds ((continuous_snd.tendsto q₀).comp tendsto_snd)
  · have h₁ (f : ℂ × V → ℂ × V) (x : ℂ × V) : iteratedFDeriv ℝ 1 f x =
        (continuousMultilinearCurryFin1 ℝ (ℂ × V) (ℂ × V)).symm (fderiv ℝ f x) := by
      rw [← continuousMultilinearCurryFin1_iteratedFDeriv_one, LinearIsometryEquiv.symm_apply_apply]
    simp only [h₁, (hd _ _ _).fderiv, (hd₀ _).fderiv]
    refine ((continuousMultilinearCurryFin1 ℝ _ _).symm.continuous.tendsto _).comp ?_
    have hcont : Continuous fun b : ℝ ↦
        (b • ContinuousLinearMap.fst ℝ ℂ V).prod (ContinuousLinearMap.snd ℝ ℂ V) :=
      (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
        ((continuous_id.smul continuous_const).prodMk continuous_const)
    have h₀ := hcont.tendsto 0
    rw [show (0 : ℝ) • ContinuousLinearMap.fst ℝ ℂ V = 0 by ext <;> simp] at h₀
    exact (h₀.comp hε).comp tendsto_fst

/-- **No blow-up of the derivatives along a converging sequence.** For `C¹` solutions `u n` on
`Ω` of `∂ₛu + J n ∂ₜu = 0`, with structures converging in `C¹` and squaring to `-1` along the
maps, converging locally uniformly on `Ω` to a continuous `v`, the derivatives cannot tend to
infinity along points `z n → z₀ ∈ Ω`. -/
private theorem not_tendsto_norm_fderiv_atTop {J : ℕ → ℂ → V → V →L[ℝ] V}
    {J₀ : ℂ → V → V →L[ℝ] V} {u : ℕ → ℂ → V} {v : ℂ → V}
    (hJ : ∀ n, ContDiff ℝ 1 (fun x : ℂ × V ↦ J n x.1 x.2))
    (hJ₀ : ContDiff ℝ 1 (fun x : ℂ × V ↦ J₀ x.1 x.2))
    (hJt : ∀ q, TendstoContDiffAt ℝ 1 (fun n (x : ℂ × V) ↦ J n x.1 x.2)
      (fun x ↦ J₀ x.1 x.2) atTop q)
    (hJ2 : ∀ n, ∀ z ∈ Ω, J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) Ω)
    (hCR : ∀ n, ∀ z ∈ Ω, fderiv ℝ (u n) z 1 + J n z (u n z) (fderiv ℝ (u n) z I) = 0)
    (hv : TendstoLocallyUniformlyOn u v atTop Ω) (hvc : ContinuousOn v Ω)
    {z : ℕ → ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hz : Tendsto z atTop (𝓝 z₀)) :
    ¬ Tendsto (fun n ↦ ‖fderiv ℝ (u n) (z n)‖) atTop atTop := by
  intro hblow
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen z₀ hz₀
  have hcb : closedBall z₀ (r / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hr)).trans hrΩ
  -- Rescale at the points chosen by Hofer's lemma.
  obtain ⟨c, ε, R, -, hc, hε0, hR, -, hev⟩ := exists_tendsto_norm_fderiv_rescale_le
    (half_pos hr) (fun n ↦ ((hu n).continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).mono hcb)
    hz hblow
  have hΩz₀ : (Ω : Set ℂ) ∈ 𝓝 z₀ := Ω.isOpen.mem_nhds hz₀
  -- The rescaled maps converge uniformly on the unit disc to the constant `v z₀`.
  have hU := hv.tendstoUniformlyOn_comp_add_smul hΩz₀ (hvc.continuousAt hΩz₀) hc hε0
    (B := ball (0 : ℂ) 1) isBounded_ball
  -- Eventually the rescaled unit disc lies in `Ω`.
  have hin : ∀ᶠ n in atTop, ∀ w ∈ ball (0 : ℂ) 1, c n + ε n • w ∈ Ω :=
    eventually_prod_principal_iff.1
      ((hc.add_smul_prod_principal hε0 isBounded_ball).eventually hΩz₀)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev.and ((hR.eventually_ge_atTop 1).and
    (hin.and (Metric.tendstoUniformlyOn_iff.1 hU 1 one_pos))))
  -- The shifted rescaled sequence, its structures and its domain, the unit disc.
  obtain ⟨U, hUeq⟩ : ∃ U : ℕ → ℂ → V, ∀ k, U k = fun w ↦ u (k + N) (c (k + N) + ε (k + N) • w) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨J', hJ'eq⟩ : ∃ J' : ℕ → ℂ → V → V →L[ℝ] V,
      ∀ k w x, J' k w x = J (k + N) (c (k + N) + ε (k + N) • w) x :=
    ⟨_, fun _ _ _ ↦ rfl⟩
  set Ω₁ : Opens ℂ := ⟨ball 0 1, isOpen_ball⟩
  have hmaps (k : ℕ) : MapsTo (fun w : ℂ ↦ c (k + N) + ε (k + N) • w) Ω₁ Ω :=
    fun w hw ↦ (hN (k + N) (by omega)).2.2.1 w hw
  have haff (k : ℕ) : ContDiff ℝ 1 (fun w : ℂ ↦ c (k + N) + ε (k + N) • w) :=
    contDiff_const.add (contDiff_id.const_smul _)
  have hU1 (k : ℕ) : ContDiffOn ℝ 1 (U k) Ω₁ :=
    hUeq k ▸ (hu (k + N)).comp (haff k).contDiffOn (hmaps k)
  have hdU (k : ℕ) (w : ℂ) :
      fderiv ℝ (U k) w = ε (k + N) • fderiv ℝ (u (k + N)) (c (k + N) + ε (k + N) • w) :=
    by rw [hUeq]; exact fderiv_comp_add_smul _ _ _ _
  -- The rescaled maps solve the rescaled equation.
  have hweak (k : ℕ) : IsWeakCauchyRiemannOn 3 Ω₁ (J' k) 0 (U k) := by
    refine isWeakCauchyRiemannOn_of_contDiffOn (hU1 k) fun w hw ↦ ?_
    have h := hCR (k + N) _ (hmaps k hw)
    rw [Pi.zero_apply, Pi.zero_apply, hdU, hJ'eq, hUeq k]
    simp only [IsSMulApply.smul_apply, map_smul]
    rw [← smul_add, h, smul_zero]
  have hJ2' (k : ℕ) : ∀ᵐ w ∂volume.restrict Ω₁, J' k w (U k w) * J' k w (U k w) = -1 :=
    (ae_restrict_iff' Ω₁.isOpen.measurableSet).2
      (Eventually.of_forall fun w hw ↦ by rw [hJ'eq, hUeq]; exact hJ2 (k + N) _ (hmaps k hw))
  -- The rescaled structures converge in `C¹` to the structure frozen at `z₀`.
  have hJ'f (k : ℕ) : (fun x : ℂ × V ↦ J' k x.1 x.2) = (fun x : ℂ × V ↦ J (k + N) x.1 x.2) ∘
      fun q ↦ (c (k + N) + ε (k + N) • q.1, q.2) :=
    funext fun x ↦ hJ'eq k x.1 x.2
  have hJ' (k : ℕ) : ContDiff ℝ 1 (fun x : ℂ × V ↦ J' k x.1 x.2) :=
    hJ'f k ▸ (hJ (k + N)).comp ((contDiff_const.add (contDiff_fst.const_smul _)).prodMk
      contDiff_snd)
  have hJ₀' : ContDiff ℝ 1 (fun x : ℂ × V ↦ J₀ z₀ x.2) :=
    hJ₀.comp (contDiff_const.prodMk contDiff_snd)
  have hJt' : ∀ i ≤ 1, TendstoLocallyUniformly
      (fun k ↦ iteratedFDeriv ℝ i (fun x : ℂ × V ↦ J' k x.1 x.2))
      (iteratedFDeriv ℝ i (fun x : ℂ × V ↦ J₀ z₀ x.2)) atTop := by
    simp only [hJ'f]
    have h := (tendstoContDiffAt_iff_tendstoLocallyUniformlyOn isOpen_univ
      (fun k hk ↦ (hJ₀'.continuous_iteratedFDeriv (by exact_mod_cast hk)).continuousOn)).1
      fun q _ ↦ ((hJt _).comp_tendsto (tendsto_add_atTop_nat N)).comp
        ((tendstoContDiffAt_one_affine (hc.comp (tendsto_add_atTop_nat N))
          (hε0.comp (tendsto_add_atTop_nat N)) q))
        (Eventually.of_forall fun _ ↦ (hJ _).contDiffAt)
        (Eventually.of_forall fun _ ↦ (contDiff_const.add
          (contDiff_fst.const_smul _)).prodMk contDiff_snd |>.contDiffAt)
        hJ₀.contDiffAt ((contDiff_const.prodMk contDiff_snd).contDiffAt)
    exact fun i hi ↦ tendstoLocallyUniformlyOn_univ.1 (h i (by exact_mod_cast hi))
  -- The rescaled maps stay in a compact set and have derivatives at most `2`.
  have hK : ∀ K ⊆ (Ω₁ : Set ℂ), IsCompact K →
      ∃ K' : Set V, IsCompact K' ∧ ∀ k, MapsTo (U k) K K' := fun K hKΩ _ ↦
    ⟨closedBall (v z₀) 1, isCompact_closedBall _ _, fun k w hw ↦ by
      rw [hUeq]; exact mem_closedBall'.2 ((hN (k + N) (by omega)).2.2.2 w (hKΩ hw)).le⟩
  have hC : ∀ K ⊆ (Ω₁ : Set ℂ), IsCompact K →
      ∃ C : ℝ, ∀ k, ∀ w ∈ K, ‖fderiv ℝ (U k) w‖ ≤ C := fun K hKΩ _ ↦
    ⟨2, fun k w hw ↦ hUeq k ▸ (hN (k + N) (by omega)).1.2 w
      (((mem_ball_zero_iff.1 (hKΩ hw)).le).trans (hN (k + N) (by omega)).2.1)⟩
  obtain ⟨φ, W, hφ, -, -, hconv⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_norm_fderiv_le
      (p := 3) (J₀ := fun _ ↦ J₀ z₀) (by norm_num) le_rfl hJ' (by simpa using contDiff_const) hJt'
      (fun i _ ↦ tendstoLocallyUniformly_const _) hJ2' hweak hK hC
  -- The limit is the constant `v z₀` on the unit disc, so its derivative at `0` vanishes.
  have hW : ∀ w ∈ (Ω₁ : Set ℂ), W w = v z₀ := fun w hw ↦ by
    have h₁ := (tendstoLocallyUniformlyOn_iteratedFDeriv_zero_iff.1
      (hconv 0 (by omega))).tendsto_at hw
    have h₂ : Tendsto (fun k ↦ U (φ k) w) atTop (𝓝 (v z₀)) := by
      refine (((hU.tendsto_at hw).comp (tendsto_add_atTop_nat N)).comp
        hφ.tendsto_atTop).congr fun k ↦ ?_
      simp [hUeq]
    exact tendsto_nhds_unique h₁ h₂
  have hW0 : fderiv ℝ W 0 = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq (f := fun _ ↦ v z₀) ?_, fderiv_const_apply]
    exact eventually_of_mem (Ω₁.isOpen.mem_nhds (mem_ball_self one_pos)) hW
  -- But the derivatives of the rescaled maps at `0` have norm `1`.
  have h₁ := ((hconv 1 le_rfl).tendsto_at (mem_ball_self one_pos)).norm
  simp only [norm_iteratedFDeriv_one, hW0, norm_zero] at h₁
  refine one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ ?_) h₁)
  rw [hUeq]
  exact ((hN (φ k + N) (by omega)).1.1).symm

/-- **Derivative bounds from locally uniform convergence.** Let `V` be a finite-dimensional real
normed space and `p > 2`, and let `u n` be weak solutions on an open `Ω ⊆ ℂ` of the homogeneous
Cauchy–Riemann equation `∂ₛu + J n (z, u) ∂ₜu = 0`, for structures `J n` of class `C¹` jointly in
`(z, x)` that converge in `C¹`, locally uniformly, to some `J₀` and satisfy `J n (z, u n z)² = -1`
for almost every `z ∈ Ω`. If the `u n` converge locally uniformly on `Ω`, then their derivatives
are bounded on every compact subset of `Ω`, uniformly in `n`. -/
theorem exists_norm_fderiv_le_of_isWeakCauchyRiemannOn_of_tendstoLocallyUniformlyOn
    {p : ℝ≥0∞} (hp : 2 < p) {J : ℕ → ℂ → V → V →L[ℝ] V} {J₀ : ℂ → V → V →L[ℝ] V}
    {u : ℕ → ℂ → V} {v : ℂ → V}
    (hJ : ∀ n, ContDiff ℝ 1 (fun x : ℂ × V ↦ J n x.1 x.2))
    (hJt : ∀ i ≤ 1, TendstoLocallyUniformly
      (fun n ↦ iteratedFDeriv ℝ i (fun x : ℂ × V ↦ J n x.1 x.2))
      (iteratedFDeriv ℝ i (fun x : ℂ × V ↦ J₀ x.1 x.2)) atTop)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict Ω, J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p Ω (J n) 0 (u n))
    (hv : TendstoLocallyUniformlyOn u v atTop Ω) :
    ∀ K ⊆ (Ω : Set ℂ), IsCompact K → ∃ C : ℝ, ∀ n, ∀ z ∈ K, ‖fderiv ℝ (u n) z‖ ≤ C := by
  intro K hKΩ hK
  -- Each `u n` is `C¹` and solves the equation pointwise.
  have hu1 (n : ℕ) : ContDiffOn ℝ 1 (u n) Ω :=
    contDiffOn_of_isWeakCauchyRiemannOn hp isOpen_univ (hJ n).contDiffOn
      (by simpa using contDiffOn_const) (fun _ _ ↦ mem_univ _) (hJ2 n) (hu n)
  have hJu (n : ℕ) : ContinuousOn (fun z ↦ J n z (u n z)) Ω :=
    (hJ n).continuous.comp_continuousOn (continuousOn_id.prodMk (hu1 n).continuousOn)
  have hCR (n : ℕ) : ∀ z ∈ Ω, fderiv ℝ (u n) z 1 + J n z (u n z) (fderiv ℝ (u n) z I) = 0 := by
    simpa using (isWeakCauchyRiemannOn_iff_of_contDiffOn (hu1 n) (hJu n)
      continuousOn_const).1 (hu n)
  have hJ2' (n : ℕ) : ∀ z ∈ Ω, J n z (u n z) * J n z (u n z) = -1 :=
    Measure.eqOn_open_of_ae_eq (hJ2 n) Ω.isOpen ((hJu n).mul (hJu n)) continuousOn_const
  -- The limit structure is `C¹`, and the structures converge to it in `C¹` at every point.
  have hJ₀ : ContDiff ℝ 1 (fun x : ℂ × V ↦ J₀ x.1 x.2) := by
    refine (HasFTaylorSeriesUpTo.of_tendstoLocallyUniformly
      (fun n ↦ (hJ n).ftaylorSeries) (fun m hm ↦ hJt m (by exact_mod_cast hm)) fun x ↦ ?_).contDiff
    exact (tendstoLocallyUniformly_iteratedFDeriv_zero_iff.1 (hJt 0 zero_le_one)).tendsto_at x
  have hJt' (q : ℂ × V) : TendstoContDiffAt ℝ 1 (fun n (x : ℂ × V) ↦ J n x.1 x.2)
      (fun x ↦ J₀ x.1 x.2) atTop q :=
    (tendstoContDiffAt_iff_tendstoLocallyUniformlyOn isOpen_univ
      (fun k hk ↦ (hJ₀.continuous_iteratedFDeriv (by exact_mod_cast hk)).continuousOn)).2
      (fun k hk ↦ tendstoLocallyUniformlyOn_univ.2 (hJt k (by exact_mod_cast hk))) q
      (mem_univ _)
  have hvc : ContinuousOn v Ω :=
    hv.continuousOn (Frequently.of_forall fun n ↦ (hu1 n).continuousOn)
  -- Eventually the derivatives are bounded on `K`: otherwise they blow up along a subsequence
  -- at points converging in `K`.
  have hev : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K, ‖fderiv ℝ (u n) z‖ ≤ C := by
    by_contra! h
    obtain ⟨φ, hφ, hφz⟩ := extraction_forall_of_frequently fun k : ℕ ↦ (h k).mono
      fun n hn ↦ hn
    choose z hzK hz using hφz
    obtain ⟨z₀, hz₀K, ψ, hψ, hzψ⟩ := hK.tendsto_subseq hzK
    have hσ := (hφ.comp hψ).tendsto_atTop
    refine not_tendsto_norm_fderiv_atTop (J := fun k ↦ J (φ (ψ k))) (u := fun k ↦ u (φ (ψ k)))
      (fun k ↦ hJ _) hJ₀ (fun q ↦ (hJt' q).comp_tendsto hσ) (fun k ↦ hJ2' _) (fun k ↦ hu1 _)
      (fun k ↦ hCR _) (hv.comp_tendsto hσ) hvc (hKΩ hz₀K) hzψ ?_
    refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
    exact (Nat.cast_le.2 (hψ.id_le k)).trans (hz (ψ k)).le
  obtain ⟨C, hC⟩ := hev
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  -- Each of the finitely many remaining derivatives is bounded on `K`.
  choose B hB using fun n ↦ hK.exists_bound_of_continuousOn
    (((hu1 n).continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).mono hKΩ)
  refine ⟨max C (∑ n ∈ Finset.range N, |B n|), fun n z hz ↦ ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hB n z hz).trans ((le_abs_self _).trans ((Finset.single_le_sum
      (fun i _ ↦ abs_nonneg (B i)) (Finset.mem_range.2 hn)).trans (le_max_right _ _)))
  · exact (hN n hn z hz).trans (le_max_left _ _)

end TauCeti

end
