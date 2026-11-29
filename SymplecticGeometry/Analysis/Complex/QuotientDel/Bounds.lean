/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.QuotientDel.BadParameters
public import SymplecticGeometry.Analysis.Normed.Operator.ComplexLinearPart
import Mathlib.Analysis.Normed.Operator.Prod
import SymplecticGeometry.Analysis.Complex.QuotientDel.ApproxHolomorphic
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Analysis.Complex.Wirtinger.Coordinates
import SymplecticGeometry.Analysis.Complex.Wirtinger.JetNorm

/-!
# Bounds on the jet of the derivative of a quotient

For complex-valued functions `f` and `h` on `EuclideanSpace ℂ σ`, `quotientDel f h` is the image
of the real derivative of the quotient `q = f / h` under a fixed real-linear map `Φ` that depends
only on `σ`: the complex-linear part of a real-linear form, evaluated on the coordinate vectors.
So the jets of `quotientDel f h` are bounded by `‖Φ‖` times those of `Dq`. The value of
`quotientDelJet f h` at `z` is built from the value and the derivative of `quotientDel f h` at
`z`, and its derivative from the first two derivatives, by maps of norm at most one; so the
value and the derivative of `quotientDelJet f h` are bounded by a constant of `σ` times the
`2`-jet and the `3`-jet of `q`. These jets of `q` are bounded in turn, through
`exists_jetNormAt_div_le`, by those of `f` and `h` where `h` is bounded below. These are the
bounds on the jet that the quantitative transversality argument for the derivative of a quotient
in Donaldson's construction of Lefschetz pencils uses [Donaldson1999],
[Auroux2000, Proposition 2].

## Main results

* `SymplecticGeometry.exists_quotientDel_eq_apply_fderiv`: there is a continuous real-linear map
  `Φ`, depending only on `σ`, with `quotientDel f h y = Φ (D(f / h)(y))` for all `f`, `h`, `y`.
* `SymplecticGeometry.exists_jetNormAt_quotientDel_le`: so the `r`-jet norm of
  `quotientDel f h` is at most a constant of `σ` times the `(r + 1)`-jet norm of `f / h`, where
  `f` and `h` are `C^(r+1)` and `h` does not vanish.
* `SymplecticGeometry.quotientDelJet_eq_prodMk`: `quotientDelJet f h` is the pair of
  `quotientDel f h` and of the complex-linear part of its real derivative.
* `SymplecticGeometry.contDiffAt_quotientDelJet`: where `f` and `h` are `C^(m+2)` and `h` does
  not vanish, `quotientDelJet f h` is `C^m`.
* `SymplecticGeometry.exists_norm_quotientDelJet_le_jetNormAt`,
  `SymplecticGeometry.exists_norm_fderiv_quotientDelJet_le_jetNormAt`: the value of
  `quotientDelJet f h` and its real derivative are at most a constant of `σ` times the `2`-jet
  and the `3`-jet norms of `f / h`.
* `SymplecticGeometry.exists_forall_norm_quotientDelJet_le`: for `1 ≤ A` there is `C` such that,
  for all `g`, `h` and `z` with `g` and `h` of class `C³` at `z` with `3`-jet norms at most `A`
  and `A⁻¹ ≤ ‖h z‖`, `quotientDelJet g h` is real differentiable at `z`, and its value and its
  real derivative there have norm at most `C`.
* `SymplecticGeometry.norm_conjWirtingerDeriv_quotientDelJet_le`: where `f` and `h` are `C³` and
  `h z ≠ 0`, the conjugate Wirtinger derivative of `quotientDelJet f h` at `z` is at most
  `n² (n + 1) δ`, for `n = card σ` and `δ` a bound on the `2`-jet norms at `z` of the functions
  `y ↦ \bar∂(f / h)(y) eₖ`.
* `SymplecticGeometry.exists_forall_norm_conjWirtingerDeriv_quotientDelJet_le`: for `0 < A`
  there is `C` such that, under the hypotheses on `g` and `h` above, if the `2`-jet norms at `z`
  of the functions `y ↦ \bar∂g(y) eⱼ` and `y ↦ \bar∂h(y) eⱼ` are at most `ε`, then the conjugate
  Wirtinger derivative of `quotientDelJet g h` at `z` has norm at most `C * ε`.

For the conjugate Wirtinger derivative, `quotientDelJet f h` is split into its two components
(`TauCeti.norm_conjWirtingerDeriv_prodMk_le`), the first into its coordinates and the second
into the coordinates of its columns, by the bounds of `Wirtinger/Coordinates.lean`. The
coordinates are the first and second Wirtinger derivatives of `q = f / h`, whose conjugate
derivatives `norm_conjWirtingerDeriv_wirtingerDeriv_apply_le` and
`norm_conjWirtingerDeriv_wirtingerDeriv_wirtingerDeriv_apply_le` bound by the jets of the
functions `y ↦ \bar∂q(y) eₖ`, using Tau Ceti's `TauCeti.wirtingerDeriv_conjWirtingerDeriv_comm`.
Those jets are bounded in turn by `exists_jetNormAt_conjWirtingerDeriv_div_le`.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
* [D. Auroux, *Symplectic 4-manifolds as branched coverings of CP²*][Auroux2000], Proposition 2.
-/

public section

open TauCeti Filter Topology

namespace SymplecticGeometry

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **`quotientDel` as a linear image of the derivative of the quotient.** There is a continuous
real-linear map `Φ`, depending only on `σ`, with `quotientDel f h y = Φ (D(f / h)(y))` for all
`f`, `h` and `y`: it takes the complex-linear part of a real-linear form and evaluates it on the
coordinate vectors. -/
theorem exists_quotientDel_eq_apply_fderiv :
    ∃ Φ : (EuclideanSpace ℂ σ →L[ℝ] ℂ) →L[ℝ] EuclideanSpace ℂ σ,
      ∀ f h : EuclideanSpace ℂ σ → ℂ,
        quotientDel f h = fun y ↦ Φ (fderiv ℝ (fun y ↦ f y / h y) y) := by
  refine ⟨((EuclideanSpace.equiv σ ℂ).symm.toContinuousLinearMap.restrictScalars ℝ) ∘L
      ContinuousLinearMap.pi (fun i ↦
        ((ContinuousLinearMap.apply ℂ ℂ (EuclideanSpace.single i (1 : ℂ))).restrictScalars ℝ) ∘L
          ContinuousLinearMap.complexLinearPartCLM), fun f h ↦ funext fun y ↦ ?_⟩
  ext i
  simp [quotientDel_apply, wirtingerDeriv_eq_complexLinearPart]

variable {f h : EuclideanSpace ℂ σ → ℂ} {z : EuclideanSpace ℂ σ}

/-- `quotientDelJet f h` is the pair of `quotientDel f h` and of the complex-linear part of its
real derivative. -/
theorem quotientDelJet_eq_prodMk (f h : EuclideanSpace ℂ σ → ℂ) :
    quotientDelJet f h = fun y ↦ (quotientDel f h y,
      ContinuousLinearMap.complexLinearPartCLM (fderiv ℝ (quotientDel f h) y)) :=
  funext fun y ↦ by
    rw [quotientDelJet_def, wirtingerDeriv_eq_complexLinearPart,
      ContinuousLinearMap.complexLinearPartCLM_apply]

/-- Where `f` and `h` are `C^(m+2)` and `h` does not vanish, `quotientDelJet f h` is `C^m`. -/
theorem contDiffAt_quotientDelJet {m n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f z)
    (hh : ContDiffAt ℝ n h z) (hz : h z ≠ 0) (hmn : m + 2 ≤ n) :
    ContDiffAt ℝ m (quotientDelJet f h) z := by
  rw [show quotientDelJet f h = fun y ↦ (quotientDel f h y, wirtingerDeriv (quotientDel f h) y)
    from funext (quotientDelJet_def f h)]
  have h₁ : m + 1 + 1 ≤ n := by rwa [add_assoc, one_add_one_eq_two]
  exact (contDiffAt_quotientDel hf hh hz (le_trans (by gcongr; simp) hmn)).prodMk
    (ContDiffAt.wirtingerDeriv (contDiffAt_quotientDel hf hh hz h₁) le_rfl)

/-- **The jets of `quotientDel` are bounded by those of the quotient.** There is `C ≥ 0`, depending
only on `σ`, such that where `f` and `h` are `C^(r+1)` and `h z ≠ 0`, the `r`-jet norm of
`quotientDel f h` at `z` is at most `C` times the `(r + 1)`-jet norm of `f / h` at `z`. -/
theorem exists_jetNormAt_quotientDel_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℕ} {f h : EuclideanSpace ℂ σ → ℂ} {z : EuclideanSpace ℂ σ},
      ContDiffAt ℝ (r + 1) f z → ContDiffAt ℝ (r + 1) h z → h z ≠ 0 →
        jetNormAt ℝ r (quotientDel f h) z ≤
          C * jetNormAt ℝ (r + 1) (fun y ↦ f y / h y) z := by
  obtain ⟨Φ, hΦ⟩ := exists_quotientDel_eq_apply_fderiv (σ := σ)
  refine ⟨‖Φ‖, Φ.opNorm_nonneg, fun {r f h z} hf hh hz ↦ ?_⟩
  have hq : ContDiffAt ℝ (r + 1) (fun y ↦ f y / h y) z := by
    simpa only [div_eq_mul_inv] using hf.mul (hh.fun_inv hz)
  have hj := jetNormAt_comp_left_le Φ (hq.fderiv_right (m := r) le_rfl)
  rw [jetNormAt_succ, hΦ f h]
  exact hj.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
    Φ.opNorm_nonneg)

/-- **The value of `quotientDelJet` is bounded by the `2`-jet of the quotient.** There is
`C ≥ 0`, depending only on `σ`, such that where `f` and `h` are `C²` and `h z ≠ 0`, the value of
`quotientDelJet f h` at `z` has norm at most `C` times the `2`-jet norm of `f / h` at `z`. -/
theorem exists_norm_quotientDelJet_le_jetNormAt :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f h : EuclideanSpace ℂ σ → ℂ} {z : EuclideanSpace ℂ σ},
      ContDiffAt ℝ 2 f z → ContDiffAt ℝ 2 h z → h z ≠ 0 →
        ‖quotientDelJet f h z‖ ≤ C * jetNormAt ℝ 2 (fun y ↦ f y / h y) z := by
  obtain ⟨C, hC, hF⟩ := exists_jetNormAt_quotientDel_le (σ := σ)
  refine ⟨C, hC, fun {f h z} hf hh hz ↦ ?_⟩
  refine le_trans ?_ (hF (r := 1) hf hh hz)
  -- The `1`-jet norm of `quotientDel f h` is `‖F z‖ + ‖DF z‖`, for `F = quotientDel f h`.
  rw [jetNormAt_succ, jetNormAt_zero, quotientDelJet_def, Prod.norm_def,
    wirtingerDeriv_eq_complexLinearPart]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _))
    ((ContinuousLinearMap.norm_complexLinearPart_le _).trans
      (le_add_of_nonneg_left (norm_nonneg _)))

/-- **The derivative of `quotientDelJet` is bounded by the `3`-jet of the quotient.** There is
`C ≥ 0`, depending only on `σ`, such that where `f` and `h` are `C³` and `h z ≠ 0`, the real
derivative of `quotientDelJet f h` at `z` has norm at most `C` times the `3`-jet norm of `f / h`
at `z`. -/
theorem exists_norm_fderiv_quotientDelJet_le_jetNormAt :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f h : EuclideanSpace ℂ σ → ℂ} {z : EuclideanSpace ℂ σ},
      ContDiffAt ℝ 3 f z → ContDiffAt ℝ 3 h z → h z ≠ 0 →
        ‖fderiv ℝ (quotientDelJet f h) z‖ ≤ C * jetNormAt ℝ 3 (fun y ↦ f y / h y) z := by
  obtain ⟨C, hC, hF⟩ := exists_jetNormAt_quotientDel_le (σ := σ)
  refine ⟨C, hC, fun {f h z} hf hh hz ↦ ?_⟩
  refine le_trans ?_ (hF (r := 2) hf hh hz)
  set F := quotientDel f h
  have hF₂ : ContDiffAt ℝ 2 F z := contDiffAt_quotientDel hf hh hz (by norm_num)
  have hd₀ : DifferentiableAt ℝ F z := hF₂.differentiableAt (by norm_num)
  have hd₁ : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF₂.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hU : HasFDerivAt (quotientDelJet f h) ((fderiv ℝ F z).prod
      (ContinuousLinearMap.complexLinearPartCLM ∘L fderiv ℝ (fderiv ℝ F) z)) z := by
    rw [quotientDelJet_eq_prodMk]
    exact hd₀.hasFDerivAt.prodMk
      ((ContinuousLinearMap.complexLinearPartCLM (E := EuclideanSpace ℂ σ)
        (F := EuclideanSpace ℂ σ)).hasFDerivAt.comp z hd₁.hasFDerivAt)
  -- The `2`-jet norm of `F` is `‖F z‖ + ‖DF z‖ + ‖D²F z‖`.
  have hJ : jetNormAt ℝ 2 F z = ‖F z‖ + (‖fderiv ℝ F z‖ + ‖fderiv ℝ (fderiv ℝ F) z‖) := by
    rw [jetNormAt_succ, jetNormAt_succ, jetNormAt_zero]
  have h₀ := norm_nonneg (F z)
  have h₁ := norm_nonneg (fderiv ℝ F z)
  have h₂ := norm_nonneg (fderiv ℝ (fderiv ℝ F) z)
  have hP : ‖(ContinuousLinearMap.complexLinearPartCLM :
      (EuclideanSpace ℂ σ →L[ℝ] EuclideanSpace ℂ σ) →L[ℝ] _)‖ ≤ 1 :=
    ContinuousLinearMap.norm_complexLinearPartCLM_le
  have h₃ := (ContinuousLinearMap.complexLinearPartCLM :
      (EuclideanSpace ℂ σ →L[ℝ] EuclideanSpace ℂ σ) →L[ℝ] _).opNorm_comp_le
    (fderiv ℝ (fderiv ℝ F) z)
  rw [hU.fderiv, ContinuousLinearMap.opNorm_prod, Prod.norm_def, hJ]
  refine max_le (by linarith) (h₃.trans ?_)
  nlinarith

/-- **Uniform bounds on `quotientDelJet`.** For `1 ≤ A` there is `C`, depending only on `A` and
`σ`, such that for all `g`, `h` and `z` with `g` and `h` of class `C³` at `z` with `3`-jet norms
at most `A` and `A⁻¹ ≤ ‖h z‖`, the map `quotientDelJet g h` is real differentiable at `z`, and its
value and its real derivative at `z` have norm at most `C`. -/
theorem exists_forall_norm_quotientDelJet_le {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, ∀ {g h : EuclideanSpace ℂ σ → ℂ} {z : EuclideanSpace ℂ σ}, ContDiffAt ℝ 3 g z →
      ContDiffAt ℝ 3 h z → jetNormAt ℝ 3 g z ≤ A → jetNormAt ℝ 3 h z ≤ A → A⁻¹ ≤ ‖h z‖ →
        DifferentiableAt ℝ (quotientDelJet g h) z ∧ ‖quotientDelJet g h z‖ ≤ C ∧
          ‖fderiv ℝ (quotientDelJet g h) z‖ ≤ C := by
  have hA₀ : 0 < A⁻¹ := inv_pos.2 (zero_lt_one.trans_le hA)
  obtain ⟨Cq, hCq⟩ := exists_jetNormAt_div_le (E := EuclideanSpace ℂ σ) (𝕜' := ℂ) 3 hA₀ A
  obtain ⟨C₀, hC₀, hv⟩ := exists_norm_quotientDelJet_le_jetNormAt (σ := σ)
  obtain ⟨C₁, hC₁, hd⟩ := exists_norm_fderiv_quotientDelJet_le_jetNormAt (σ := σ)
  refine ⟨(C₀ + C₁) * Cq, fun {g h z} hg hh hgA hhA hz ↦ ?_⟩
  have hz₀ : h z ≠ 0 := norm_pos_iff.1 (hA₀.trans_le hz)
  have hJ : jetNormAt ℝ 3 (fun y ↦ g y / h y) z ≤ Cq := hCq hg hh hgA hhA hz
  have hJ₂ : jetNormAt ℝ 2 (fun y ↦ g y / h y) z ≤ jetNormAt ℝ 3 (fun y ↦ g y / h y) z :=
    jetNormAt_mono _ z (by norm_num)
  have hJ₀ := jetNormAt_nonneg (𝕜 := ℝ) 2 (fun y ↦ g y / h y) z
  have h32 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  refine ⟨(contDiffAt_quotientDelJet hg hh hz₀ (m := 1) (by norm_num)).differentiableAt
    one_ne_zero, (hv (hg.of_le h32) (hh.of_le h32) hz₀).trans ?_, (hd hg hh hz₀).trans ?_⟩
  · nlinarith
  · nlinarith

open EuclideanSpace in
/-- **The conjugate Wirtinger derivative of `quotientDelJet`.** Where `f` and `h` are `C³` and
`h z ≠ 0`, if the `2`-jet norms at `z` of the functions `y ↦ \bar∂(f / h)(y) eₖ` are at most `δ`,
then the conjugate Wirtinger derivative of `quotientDelJet f h` at `z` has norm at most
`n² (n + 1) δ`, for `n = card σ`. -/
theorem norm_conjWirtingerDeriv_quotientDelJet_le (hf : ContDiffAt ℝ 3 f z)
    (hh : ContDiffAt ℝ 3 h z) (hz : h z ≠ 0) {δ : ℝ}
    (hb : ∀ k, jetNormAt ℝ 2
      (fun y ↦ conjWirtingerDeriv (fun y ↦ f y / h y) y (EuclideanSpace.single k 1)) z ≤ δ) :
    ‖conjWirtingerDeriv (quotientDelJet f h) z‖ ≤
      Fintype.card σ ^ 2 * (Fintype.card σ + 1) * δ := by
  set n : ℝ := (Fintype.card σ : ℝ)
  have hq : ContDiffAt ℝ 3 (fun y ↦ f y / h y) z := by
    simpa only [div_eq_mul_inv] using hf.mul (hh.fun_inv hz)
  have hq₂ : ContDiffAt ℝ 2 (fun y ↦ f y / h y) z := hq.of_le (by norm_num)
  -- The first component: its coordinates are the Wirtinger derivatives `∂ᵢ (f / h)`.
  have h₁ : ‖conjWirtingerDeriv (quotientDel f h) z‖ ≤ n * (n * δ) := by
    refine norm_conjWirtingerDeriv_le_sum_norm_conjWirtingerDeriv_apply.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (n * δ) fun i _ ↦ ?_).trans_eq (by simp [n])
    simp only [quotientDel_apply]
    refine (norm_conjWirtingerDeriv_wirtingerDeriv_apply_le hq₂ _ fun k ↦
      (norm_fderiv_le_jetNormAt (by norm_num) _ z).trans (hb k)).trans_eq ?_
    rw [PiLp.norm_single, norm_one, mul_one]
  -- The second component: the coordinates of its columns are, near `z`, the second Wirtinger
  -- derivatives `∂ₖ ∂ᵢ (f / h)`.
  have h₂ : ‖conjWirtingerDeriv (wirtingerDeriv (quotientDel f h)) z‖ ≤ n * (n * (n * δ)) := by
    refine norm_conjWirtingerDeriv_clm_le_sum_norm_conjWirtingerDeriv_apply_single.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (n * (n * δ)) fun k _ ↦ ?_).trans_eq (by simp [n])
    refine norm_conjWirtingerDeriv_le_sum_norm_conjWirtingerDeriv_apply.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (n * δ) fun i _ ↦ ?_).trans_eq (by simp [n])
    have hev : (fun y ↦ wirtingerDeriv (quotientDel f h) y (EuclideanSpace.single k 1) i) =ᶠ[𝓝 z]
        fun y ↦ wirtingerDeriv (fun y ↦ wirtingerDeriv (fun y ↦ f y / h y) y
          (EuclideanSpace.single i 1)) y (EuclideanSpace.single k 1) := by
      filter_upwards [hf.eventually (by simp), hh.eventually (by simp),
        hh.continuousAt.eventually_ne hz] with y hfy hhy hy
      rw [← quotientDelJet_snd, quotientDelJet_snd_apply_single_apply_eq
        (hfy.of_le (by norm_num)) (hhy.of_le (by norm_num)) hy]
    rw [hev.conjWirtingerDeriv_eq]
    refine (norm_conjWirtingerDeriv_wirtingerDeriv_wirtingerDeriv_apply_le hq _ _ fun k ↦
      (norm_iteratedFDeriv_le_jetNormAt le_rfl _ z).trans (hb k)).trans_eq ?_
    rw [PiLp.norm_single, PiLp.norm_single, norm_one, mul_one, mul_one]
  have hn : 0 ≤ n := Nat.cast_nonneg _
  rw [funext (quotientDelJet_def f h)]
  refine norm_conjWirtingerDeriv_prodMk_le.trans (max_le (h₁.trans ?_) (h₂.trans ?_))
  · rcases isEmpty_or_nonempty σ with hσ | ⟨⟨k⟩⟩
    · simp [n]
    · have hδ : 0 ≤ δ := (jetNormAt_nonneg 2 _ z).trans (hb k)
      nlinarith [mul_nonneg (mul_nonneg hn hn) hδ, mul_nonneg (mul_nonneg (mul_nonneg hn hn) hn) hδ]
  · rcases isEmpty_or_nonempty σ with hσ | ⟨⟨k⟩⟩
    · simp [n]
    · have hδ : 0 ≤ δ := (jetNormAt_nonneg 2 _ z).trans (hb k)
      nlinarith [mul_nonneg (mul_nonneg hn hn) hδ, mul_nonneg (mul_nonneg (mul_nonneg hn hn) hn) hδ]

/-- **Approximate holomorphy of `quotientDelJet`.** For `0 < A` there is `C`, depending only on
`A` and `σ`, such that for all `g`, `h`, `z` and `ε` the following holds. If `g` and `h` are of
class `C³` at `z` with `3`-jet norms at most `A`, `A⁻¹ ≤ ‖h z‖`, and the `2`-jet norms at `z` of
the functions `y ↦ \bar∂g(y) eⱼ` and `y ↦ \bar∂h(y) eⱼ` are at most `ε` for every `j`, then the
conjugate Wirtinger derivative of `quotientDelJet g h` at `z` has norm at most `C * ε`. -/
theorem exists_forall_norm_conjWirtingerDeriv_quotientDelJet_le {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ {g h : EuclideanSpace ℂ σ → ℂ} {z : EuclideanSpace ℂ σ} {ε : ℝ},
      ContDiffAt ℝ 3 g z → ContDiffAt ℝ 3 h z → jetNormAt ℝ 3 g z ≤ A →
        jetNormAt ℝ 3 h z ≤ A → A⁻¹ ≤ ‖h z‖ →
        (∀ j, jetNormAt ℝ 2
          (fun y ↦ conjWirtingerDeriv g y (EuclideanSpace.single j 1)) z ≤ ε) →
        (∀ j, jetNormAt ℝ 2
          (fun y ↦ conjWirtingerDeriv h y (EuclideanSpace.single j 1)) z ≤ ε) →
          ‖conjWirtingerDeriv (quotientDelJet g h) z‖ ≤ C * ε := by
  obtain ⟨Cq, hCq⟩ := exists_jetNormAt_conjWirtingerDeriv_div_le (V := EuclideanSpace ℂ σ) 2 hA
  refine ⟨Fintype.card σ ^ 2 * (Fintype.card σ + 1) * Cq,
    fun {g h z ε} hg hh hgA hhA hz hDg hDh ↦ ?_⟩
  have hz₀ : h z ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hA).trans_le hz)
  have h23 : jetNormAt ℝ 2 g z ≤ jetNormAt ℝ 3 g z := jetNormAt_mono _ z (by norm_num)
  have h23' : jetNormAt ℝ 2 h z ≤ jetNormAt ℝ 3 h z := jetNormAt_mono _ z (by norm_num)
  refine (norm_conjWirtingerDeriv_quotientDelJet_le hg hh hz₀ fun k ↦
    (hCq _ hg hh (h23.trans hgA) (h23'.trans hhA) hz (hDg k) (hDh k)).2).trans_eq ?_
  ring

end SymplecticGeometry

end
