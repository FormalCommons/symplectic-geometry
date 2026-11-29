/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.Avoidance
public import SymplecticGeometry.Analysis.Complex.GaussianDel.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic

/-!
# The polynomial model of the Gaussian `(1,0)`-derivative

This file writes `gaussianDel c f` and its real derivative in terms of the jet
`(f, ∂_i f, ∂_j ∂_i f)` of `f : ℂⁿ → ℂ`, and replaces that jet by holomorphic polynomials on small
polydiscs. This is the polynomial model of the local step of Giroux's Lemma 14
[Giroux2017, Section B], in the form of Donaldson's quantitative Sard argument [Donaldson1996]:
the maps `U` and `L` built from the polynomials are polynomials in `z`, `z̄` (and in `v`, `v̄`
for `L`), so their real and imaginary parts are real polynomials in the real coordinates.

## Main results

* `TauCeti.fderiv_apply_eq_sum_wirtingerDeriv_add_sum_conjWirtingerDeriv`: on
  `EuclideanSpace ℂ σ`, `Dg(z) v = ∑ⱼ vⱼ ∂g/∂zⱼ (z) + ∑ⱼ v̄ⱼ ∂g/∂z̄ⱼ (z)`.
* `SymplecticGeometry.fderiv_gaussianDel_apply_eq_sum`: the `i`-th component of the real
  derivative of `gaussianDel c f` at `z` on `v` is
  `∑ⱼ vⱼ ∂ⱼ∂ᵢf - c (v̄ᵢ f + z̄ᵢ ∑ⱼ vⱼ ∂ⱼf)`, plus the explicit error
  `∑ⱼ v̄ⱼ ∂̄ⱼ∂ᵢf - c z̄ᵢ ∑ⱼ v̄ⱼ ∂̄ⱼf` in the conjugate derivatives. The formula for
  `gaussianDel c f` itself is `SymplecticGeometry.gaussianDel_apply`.
* `SymplecticGeometry.exists_mvPolynomial_norm_sub_eval_ofLp_le`: the scalar case of
  `SymplecticGeometry.exists_mvPolynomial_norm_sub_eval_le`, for a function on
  `EuclideanSpace ℂ σ`.
* `SymplecticGeometry.exists_mvPolynomial_model_gaussianDel`: on a polydisc where the jet of `f`
  is `C¹`, bounded by `M`, with conjugate derivatives bounded by `ε`, there are polynomials
  `P₀`, `P₁ i`, `P₂ i j` of degree at most `d` such that, on the polydisc of a quarter of the
  radius, `gaussianDel c f` and its real derivative are within an explicit bound of the maps `U`
  and `L` that they give.
* `SymplecticGeometry.exists_finset_mvPolynomial_model_gaussianDel`: the same on finitely many
  polydiscs covering a compact set.

The bound is `(n + 1) ^ 2 (1 + |c|) (1 + ‖z‖) (e + ε)` (times `‖v‖` for the derivative), with
`n = card σ` and `e` the error of `exists_mvPolynomial_norm_sub_eval_le`. It contains `ε` itself,
not only `e`: the conjugate terms of the derivative are dropped from `L`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B.
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
-/

public section

open TauCeti ComplexConjugate Metric

namespace TauCeti

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- On `EuclideanSpace ℂ σ`, the real derivative of `g` at `z` on `v` is
`∑ⱼ vⱼ ∂g/∂zⱼ (z) + ∑ⱼ v̄ⱼ ∂g/∂z̄ⱼ (z)`, with the Wirtinger derivatives in the coordinate
directions. -/
theorem fderiv_apply_eq_sum_wirtingerDeriv_add_sum_conjWirtingerDeriv
    (g : EuclideanSpace ℂ σ → F) (z v : EuclideanSpace ℂ σ) :
    fderiv ℝ g z v = ∑ j, v j • wirtingerDeriv g z (EuclideanSpace.single j 1) +
      ∑ j, conj (v j) • conjWirtingerDeriv g z (EuclideanSpace.single j 1) := by
  have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℂ) := by
    simpa using ((EuclideanSpace.basisFun σ ℂ).toBasis.sum_repr v).symm
  rw [← wirtingerDeriv_add_conjWirtingerDeriv]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, map_smulₛₗ]

end TauCeti

namespace SymplecticGeometry

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **The real derivative of `gaussianDel` in terms of the jet.** For `f` of class `C²` at `z`,
the `i`-th component of `D(gaussianDel c f)(z) v` is `∑ⱼ vⱼ ∂ⱼ∂ᵢf - c (v̄ᵢ f + z̄ᵢ ∑ⱼ vⱼ ∂ⱼf)`
plus the term `∑ⱼ v̄ⱼ ∂̄ⱼ∂ᵢf - c z̄ᵢ ∑ⱼ v̄ⱼ ∂̄ⱼf` in the conjugate Wirtinger derivatives, all at
`z`. -/
theorem fderiv_gaussianDel_apply_eq_sum (c : ℝ) {f : EuclideanSpace ℂ σ → ℂ}
    {z : EuclideanSpace ℂ σ} (hf : ContDiffAt ℝ 2 f z) (v : EuclideanSpace ℂ σ) (i : σ) :
    fderiv ℝ (gaussianDel c f) z v i =
      (∑ j, v j * wirtingerDeriv (fun y ↦ wirtingerDeriv f y (EuclideanSpace.single i 1)) z
          (EuclideanSpace.single j 1) -
        c * (conj (v i) * f z +
          conj (z i) * ∑ j, v j * wirtingerDeriv f z (EuclideanSpace.single j 1))) +
      (∑ j, conj (v j) *
          conjWirtingerDeriv (fun y ↦ wirtingerDeriv f y (EuclideanSpace.single i 1)) z
            (EuclideanSpace.single j 1) -
        c * conj (z i) * ∑ j, conj (v j) * conjWirtingerDeriv f z (EuclideanSpace.single j 1)) := by
  rw [fderiv_gaussianDel_apply c hf, fderiv_apply_eq_sum_wirtingerDeriv_add_sum_conjWirtingerDeriv,
    fderiv_apply_eq_sum_wirtingerDeriv_add_sum_conjWirtingerDeriv]
  simp only [smul_eq_mul]
  ring

/-- The scalar case of `exists_mvPolynomial_norm_sub_eval_le` on `EuclideanSpace ℂ σ`: a `C¹`
function `g` with `‖g‖ ≤ M` and conjugate Wirtinger derivatives in the coordinate directions
bounded by `ε` on the polydisc `closedBall a ρ` (read in the coordinates `z.ofLp`) is, on the
polydisc of a quarter of the radius, within `4 * 2 ^ card σ * (ρ ε + (1 + d) (M + ρ ε) / 2 ^ d)`
of a polynomial of degree at most `d` in `z.ofLp - a`. -/
theorem exists_mvPolynomial_norm_sub_eval_ofLp_le {g : EuclideanSpace ℂ σ → ℂ} {a : σ → ℂ}
    {ρ ε M : ℝ} (hε : 0 ≤ ε)
    (hg : ∀ z : EuclideanSpace ℂ σ, z.ofLp ∈ closedBall a ρ → ContDiffAt ℝ 1 g z)
    (hM : ∀ z : EuclideanSpace ℂ σ, z.ofLp ∈ closedBall a ρ → ‖g z‖ ≤ M)
    (hdg : ∀ z : EuclideanSpace ℂ σ, z.ofLp ∈ closedBall a ρ → ∀ j,
      ‖conjWirtingerDeriv g z (EuclideanSpace.single j 1)‖ ≤ ε) (d : ℕ) :
    ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ d ∧
      ∀ z : EuclideanSpace ℂ σ, z.ofLp ∈ closedBall a (ρ / 4) →
        ‖g z - MvPolynomial.eval (z.ofLp - a) P‖ ≤
          4 * 2 ^ Fintype.card σ * (ρ * ε + (1 + d) * (M + ρ * ε) / 2 ^ d) := by
  set e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : σ ↦ ℂ)).symm
  have he (y : σ → ℂ) : e y = WithLp.toLp 2 y := rfl
  -- The function `g ∘ e` as a map into `EuclideanSpace ℂ Unit`.
  set G : (σ → ℂ) → EuclideanSpace ℂ Unit := fun y ↦ WithLp.toLp 2 fun _ ↦ (g ∘ e) y
  have hnorm (x : EuclideanSpace ℂ Unit) : ‖x‖ = ‖x ()‖ := by
    rw [EuclideanSpace.norm_eq, Fintype.sum_unique, Real.sqrt_sq (norm_nonneg _)]
  have hge (y : σ → ℂ) (hy : y ∈ closedBall a ρ) : ContDiffAt ℝ 1 (g ∘ e) y :=
    (hg _ hy).comp y (PiLp.continuousLinearEquiv 2 ℝ (fun _ : σ ↦ ℂ)).symm.contDiff.contDiffAt
  have hG (y : σ → ℂ) (hy : y ∈ closedBall a ρ) : ContDiffAt ℝ 1 G y :=
    (contDiffAt_piLp 2).2 fun _ ↦ hge y hy
  obtain ⟨P, hPd, hP⟩ := exists_mvPolynomial_norm_sub_eval_le hε hG
    (fun y hy ↦ by rw [hnorm]; exact hM _ hy)
    (fun y hy j ↦ by
      rw [hnorm, conjWirtingerDeriv_euclidean_apply ((hG y hy).differentiableAt one_ne_zero)]
      simp only [G]
      rw [conjWirtingerDeriv_comp_continuousLinearEquiv]
      simpa [he, PiLp.toLp_single] using hdg _ hy j) d
  refine ⟨P (), hPd (), fun z hz ↦ ?_⟩
  have := hP z.ofLp hz
  rw [hnorm] at this
  simpa [G, he] using this

omit [DecidableEq σ] in
/-- `‖∑ⱼ wⱼ xⱼ‖ ≤ card σ * (a * b)` when `‖wⱼ‖ ≤ a` and `‖xⱼ‖ ≤ b` for all `j`. -/
private theorem norm_sum_mul_le {w x : σ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hw : ∀ j, ‖w j‖ ≤ a)
    (hx : ∀ j, ‖x j‖ ≤ b) : ‖∑ j, w j * x j‖ ≤ Fintype.card σ * (a * b) := by
  calc ‖∑ j, w j * x j‖ ≤ ∑ j, ‖w j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : σ, a * b := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]; exact mul_le_mul (hw j) (hx j) (norm_nonneg _) ha
    _ = _ := by simp

/-- The comparison of the model with `gaussianDel c f` at one point, from the errors `e` of the
jet and the bound `ε` on its conjugate derivatives. -/
private theorem norm_gaussianDel_sub_model_le (c : ℝ) {f : EuclideanSpace ℂ σ → ℂ}
    {z : EuclideanSpace ℂ σ} (hf : ContDiffAt ℝ 2 f z) {e ε : ℝ} (he : 0 ≤ e) (hε : 0 ≤ ε)
    (q₀ : ℂ) (q₁ : σ → ℂ) (q₂ : σ → σ → ℂ) (h₀ : ‖f z - q₀‖ ≤ e)
    (h₁ : ∀ i, ‖wirtingerDeriv f z (EuclideanSpace.single i 1) - q₁ i‖ ≤ e)
    (h₂ : ∀ i j, ‖wirtingerDeriv (fun y ↦ wirtingerDeriv f y (EuclideanSpace.single i 1)) z
      (EuclideanSpace.single j 1) - q₂ i j‖ ≤ e)
    (hd₁ : ∀ j, ‖conjWirtingerDeriv f z (EuclideanSpace.single j 1)‖ ≤ ε)
    (hd₂ : ∀ i j, ‖conjWirtingerDeriv (fun y ↦ wirtingerDeriv f y (EuclideanSpace.single i 1)) z
      (EuclideanSpace.single j 1)‖ ≤ ε) :
    ‖gaussianDel c f z - WithLp.toLp 2 (fun i ↦ q₁ i - c * conj (z i) * q₀)‖ ≤
        (Fintype.card σ + 1) ^ 2 * (1 + |c|) * (1 + ‖z‖) * (e + ε) ∧
      ∀ v : EuclideanSpace ℂ σ,
        ‖fderiv ℝ (gaussianDel c f) z v - WithLp.toLp 2 (fun i ↦ ∑ j, v j * q₂ i j -
          c * (conj (v i) * q₀ + conj (z i) * ∑ j, v j * q₁ j))‖ ≤
        (Fintype.card σ + 1) ^ 2 * (1 + |c|) * (1 + ‖z‖) * (e + ε) * ‖v‖ := by
  set n : ℝ := (Fintype.card σ : ℝ)
  have hZ : 0 ≤ ‖z‖ := norm_nonneg z
  have hzi (i : σ) : ‖conj (z i)‖ ≤ ‖z‖ := by rw [RCLike.norm_conj]; exact PiLp.norm_apply_le z i
  have hcn : ‖(c : ℂ)‖ = |c| := Complex.norm_real c
  constructor
  · calc _ ≤ ∑ i, ‖(gaussianDel c f z - WithLp.toLp 2 (fun i ↦ q₁ i - c * conj (z i) * q₀)) i‖ :=
          PiLp.norm_le_sum_norm _
      _ ≤ ∑ _i : σ, (e + |c| * ‖z‖ * e) := Finset.sum_le_sum fun i _ ↦ by
          rw [PiLp.sub_apply, gaussianDel_apply,
            show wirtingerDeriv f z (EuclideanSpace.single i 1) - c * conj (z i) * f z -
                (q₁ i - c * conj (z i) * q₀) =
              (wirtingerDeriv f z (EuclideanSpace.single i 1) - q₁ i) -
                c * conj (z i) * (f z - q₀) by ring]
          refine (norm_sub_le _ _).trans (add_le_add (h₁ i) ?_)
          rw [norm_mul, norm_mul, hcn]
          gcongr
          exact hzi i
      _ = n * (e + |c| * ‖z‖ * e) := by
          simp only [n, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ _ := by
          have : 0 ≤ (n + 1) ^ 2 * (1 + |c|) * (1 + ‖z‖) * (e + ε) -
              n * (e + |c| * ‖z‖ * e) := by ring_nf; positivity
          linarith
  · intro v
    have hvj (j : σ) : ‖v j‖ ≤ ‖v‖ := PiLp.norm_apply_le v j
    have hvj' (j : σ) : ‖conj (v j)‖ ≤ ‖v‖ := by rw [RCLike.norm_conj]; exact hvj j
    have hV : 0 ≤ ‖v‖ := norm_nonneg v
    -- The bound on one component.
    have hcomp (i : σ) : ‖(fderiv ℝ (gaussianDel c f) z v - WithLp.toLp 2 (fun i ↦
          ∑ j, v j * q₂ i j - c * (conj (v i) * q₀ + conj (z i) * ∑ j, v j * q₁ j))) i‖ ≤
        n * (‖v‖ * e) + |c| * (‖v‖ * e + ‖z‖ * (n * (‖v‖ * e))) +
          (n * (‖v‖ * ε) + |c| * ‖z‖ * (n * (‖v‖ * ε))) := by
      rw [PiLp.sub_apply, fderiv_gaussianDel_apply_eq_sum c hf]
      set W₂ := fun j ↦ wirtingerDeriv (fun y ↦ wirtingerDeriv f y (EuclideanSpace.single i 1)) z
        (EuclideanSpace.single j 1)
      set W₁ := fun j ↦ wirtingerDeriv f z (EuclideanSpace.single j 1)
      set C₂ := fun j ↦ conjWirtingerDeriv (fun y ↦ wirtingerDeriv f y
        (EuclideanSpace.single i 1)) z (EuclideanSpace.single j 1)
      set C₁ := fun j ↦ conjWirtingerDeriv f z (EuclideanSpace.single j 1)
      have hrw : (∑ j, v j * W₂ j - c * (conj (v i) * f z + conj (z i) * ∑ j, v j * W₁ j)) +
            (∑ j, conj (v j) * C₂ j - c * conj (z i) * ∑ j, conj (v j) * C₁ j) -
            (∑ j, v j * q₂ i j - c * (conj (v i) * q₀ + conj (z i) * ∑ j, v j * q₁ j)) =
          (∑ j, v j * (W₂ j - q₂ i j) - c * (conj (v i) * (f z - q₀) +
            conj (z i) * ∑ j, v j * (W₁ j - q₁ j))) +
          (∑ j, conj (v j) * C₂ j - c * (conj (z i) * ∑ j, conj (v j) * C₁ j)) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      rw [hrw]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        (norm_sum_mul_le hV hvj fun j ↦ h₂ i j) ?_)) ((norm_sub_le _ _).trans (add_le_add
        (norm_sum_mul_le hV hvj' fun j ↦ hd₂ i j) ?_)))
      · rw [norm_mul, hcn]
        gcongr
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]; exact mul_le_mul (hvj' i) h₀ (norm_nonneg _) hV
        · rw [norm_mul]
          exact mul_le_mul (hzi i) (norm_sum_mul_le hV hvj fun j ↦ h₁ j) (norm_nonneg _) hZ
      · rw [norm_mul, hcn, mul_assoc]
        gcongr
        rw [norm_mul]
        exact mul_le_mul (hzi i) (norm_sum_mul_le hV hvj' hd₁) (norm_nonneg _) hZ
    calc _ ≤ ∑ i, ‖(fderiv ℝ (gaussianDel c f) z v - WithLp.toLp 2 (fun i ↦
          ∑ j, v j * q₂ i j - c * (conj (v i) * q₀ + conj (z i) * ∑ j, v j * q₁ j))) i‖ :=
          PiLp.norm_le_sum_norm _
      _ ≤ ∑ _i : σ, (n * (‖v‖ * e) + |c| * (‖v‖ * e + ‖z‖ * (n * (‖v‖ * e))) +
          (n * (‖v‖ * ε) + |c| * ‖z‖ * (n * (‖v‖ * ε)))) := Finset.sum_le_sum fun i _ ↦ hcomp i
      _ = n * (n * (‖v‖ * e) + |c| * (‖v‖ * e + ‖z‖ * (n * (‖v‖ * e))) +
          (n * (‖v‖ * ε) + |c| * ‖z‖ * (n * (‖v‖ * ε)))) := by
          simp only [n, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ _ := by
          have : 0 ≤ (n + 1) ^ 2 * (1 + |c|) * (1 + ‖z‖) * (e + ε) * ‖v‖ -
              n * (n * (‖v‖ * e) + |c| * (‖v‖ * e + ‖z‖ * (n * (‖v‖ * e))) +
                (n * (‖v‖ * ε) + |c| * ‖z‖ * (n * (‖v‖ * ε)))) := by ring_nf; positivity
          linarith

/-- **The polynomial model of `gaussianDel` on a polydisc.** Let `f` be `C³` on the polydisc
`closedBall a ρ` (read in the coordinates `z.ofLp`), with its jet `f`, `∂ᵢf`, `∂ⱼ∂ᵢf` bounded by
`M` and the conjugate Wirtinger derivatives `∂̄ⱼf`, `∂̄ⱼ∂ᵢf`, `∂̄ₖ∂ⱼ∂ᵢf` bounded by `ε` there.
Then for every `d` there are polynomials `P₀`, `P₁ i`, `P₂ i j` of total degree at most `d` such
that, at every `z` of the polydisc `closedBall a (ρ / 4)`, with `q = eval (z.ofLp - a)`:
* `gaussianDel c f z` is within `B z` of `U z = (q (P₁ i) - c z̄ᵢ q P₀)ᵢ`;
* `D(gaussianDel c f)(z) v` is within `B z * ‖v‖` of
  `L z v = (∑ⱼ vⱼ q (P₂ i j) - c (v̄ᵢ q P₀ + z̄ᵢ ∑ⱼ vⱼ q (P₁ j)))ᵢ`,

where `B z = (n + 1) ^ 2 (1 + |c|) (1 + ‖z‖) (e + ε)`, `n = card σ`, and
`e = 4 * 2 ^ n * (ρ ε + (1 + d) (M + ρ ε) / 2 ^ d)` is the error of
`exists_mvPolynomial_norm_sub_eval_le`. -/
theorem exists_mvPolynomial_model_gaussianDel (c : ℝ) {f : EuclideanSpace ℂ σ → ℂ} {a : σ → ℂ}
    {ρ ε M : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ z : EuclideanSpace ℂ σ, z.ofLp ∈ closedBall a ρ → ContDiffAt ℝ 3 f z)
    (hM : ∀ z : EuclideanSpace ℂ σ, z.ofLp ∈ closedBall a ρ →
      ‖f z‖ ≤ M ∧ (∀ i, ‖wirtingerDeriv f z (EuclideanSpace.single i 1)‖ ≤ M) ∧
        ∀ i j, ‖wirtingerDeriv (fun y ↦ wirtingerDeriv f y (EuclideanSpace.single i 1)) z
          (EuclideanSpace.single j 1)‖ ≤ M)
    (hdf : ∀ z : EuclideanSpace ℂ σ, z.ofLp ∈ closedBall a ρ →
      (∀ j, ‖conjWirtingerDeriv f z (EuclideanSpace.single j 1)‖ ≤ ε) ∧
      (∀ i j, ‖conjWirtingerDeriv (fun y ↦ wirtingerDeriv f y (EuclideanSpace.single i 1)) z
        (EuclideanSpace.single j 1)‖ ≤ ε) ∧
      ∀ i j k, ‖conjWirtingerDeriv (fun y ↦ wirtingerDeriv
        (fun y' ↦ wirtingerDeriv f y' (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single j 1)) z (EuclideanSpace.single k 1)‖ ≤ ε)
    (d : ℕ) :
    ∃ (P₀ : MvPolynomial σ ℂ) (P₁ : σ → MvPolynomial σ ℂ) (P₂ : σ → σ → MvPolynomial σ ℂ),
      P₀.totalDegree ≤ d ∧ (∀ i, (P₁ i).totalDegree ≤ d) ∧ (∀ i j, (P₂ i j).totalDegree ≤ d) ∧
      ∀ z : EuclideanSpace ℂ σ, z.ofLp ∈ closedBall a (ρ / 4) →
        ‖gaussianDel c f z - WithLp.toLp 2 (fun i ↦ MvPolynomial.eval (z.ofLp - a) (P₁ i) -
            c * conj (z i) * MvPolynomial.eval (z.ofLp - a) P₀)‖ ≤
          (Fintype.card σ + 1) ^ 2 * (1 + |c|) * (1 + ‖z‖) *
            (4 * 2 ^ Fintype.card σ * (ρ * ε + (1 + d) * (M + ρ * ε) / 2 ^ d) + ε) ∧
        ∀ v : EuclideanSpace ℂ σ,
          ‖fderiv ℝ (gaussianDel c f) z v - WithLp.toLp 2 (fun i ↦
              ∑ j, v j * MvPolynomial.eval (z.ofLp - a) (P₂ i j) -
              c * (conj (v i) * MvPolynomial.eval (z.ofLp - a) P₀ +
                conj (z i) * ∑ j, v j * MvPolynomial.eval (z.ofLp - a) (P₁ j)))‖ ≤
            (Fintype.card σ + 1) ^ 2 * (1 + |c|) * (1 + ‖z‖) *
              (4 * 2 ^ Fintype.card σ * (ρ * ε + (1 + d) * (M + ρ * ε) / 2 ^ d) + ε) *
              ‖v‖ := by
  have hf2 (z : EuclideanSpace ℂ σ) (hz : z.ofLp ∈ closedBall a ρ) (i : σ) :
      ContDiffAt ℝ 2 (fun y ↦ wirtingerDeriv f y (EuclideanSpace.single i 1)) z :=
    (hf z hz).wirtingerDeriv_apply (by norm_num) _
  obtain ⟨P₀, hP₀d, hP₀⟩ := exists_mvPolynomial_norm_sub_eval_ofLp_le hε
    (fun z hz ↦ (hf z hz).of_le (by norm_num)) (fun z hz ↦ (hM z hz).1)
    (fun z hz ↦ (hdf z hz).1) d
  choose P₁ hP₁d hP₁ using fun i ↦ exists_mvPolynomial_norm_sub_eval_ofLp_le
    (g := fun y ↦ wirtingerDeriv f y (EuclideanSpace.single i 1)) (a := a) (ρ := ρ) (M := M) hε
    (fun z hz ↦ (hf2 z hz i).of_le (by norm_num)) (fun z hz ↦ (hM z hz).2.1 i)
    (fun z hz ↦ (hdf z hz).2.1 i) d
  choose P₂ hP₂d hP₂ using fun i j ↦ exists_mvPolynomial_norm_sub_eval_ofLp_le
    (g := fun y ↦ wirtingerDeriv (fun y' ↦ wirtingerDeriv f y' (EuclideanSpace.single i 1)) y
      (EuclideanSpace.single j 1)) (a := a) (ρ := ρ) (M := M) hε
    (fun z hz ↦ (hf2 z hz i).wirtingerDeriv_apply (by norm_num) _)
    (fun z hz ↦ (hM z hz).2.2 i j) (fun z hz ↦ (hdf z hz).2.2 i j) d
  refine ⟨P₀, P₁, P₂, hP₀d, hP₁d, hP₂d, fun z hz ↦ ?_⟩
  have hzρ : z.ofLp ∈ closedBall a ρ := by
    have hρ : 0 ≤ ρ := by
      have := dist_nonneg.trans (mem_closedBall.1 hz); linarith
    exact closedBall_subset_closedBall (by linarith) hz
  have he : 0 ≤ 4 * 2 ^ Fintype.card σ * (ρ * ε + (1 + d) * (M + ρ * ε) / 2 ^ d) :=
    (norm_nonneg _).trans (hP₀ z hz)
  exact norm_gaussianDel_sub_model_le c ((hf z hzρ).of_le (by norm_num)) he hε _ _ _
    (hP₀ z hz) (fun i ↦ hP₁ i z hz) (fun i j ↦ hP₂ i j z hz) (hdf z hzρ).1 (hdf z hzρ).2.1

/-- **The polynomial model of `gaussianDel` on a compact set.** Let `S` be compact, `0 < ρ` and
`card σ * ρ < r`, and let `f` be `C³` on `thickening r S`, with its jet bounded by `M` and
its conjugate derivatives bounded by `ε` there, as in `exists_mvPolynomial_model_gaussianDel`.
Then for every `d` there are finitely many centres `a ∈ T` and, for each, polynomials
`P₀ a`, `P₁ a i`, `P₂ a i j` of total degree at most `d`, such that every `z ∈ S` lies in a
polydisc `closedBall a (ρ / 4)`, `a ∈ T`, on which the maps `U` and `L` built from the
polynomials at `a` approximate `gaussianDel c f` and its real derivative at `z` with the bounds
of `exists_mvPolynomial_model_gaussianDel`. -/
theorem exists_finset_mvPolynomial_model_gaussianDel (c : ℝ) {f : EuclideanSpace ℂ σ → ℂ}
    {S : Set (EuclideanSpace ℂ σ)} (hS : IsCompact S) {r ρ ε M : ℝ} (hρ : 0 < ρ)
    (hρr : Fintype.card σ * ρ < r) (hε : 0 ≤ ε)
    (hf : ∀ z ∈ thickening r S, ContDiffAt ℝ 3 f z)
    (hM : ∀ z ∈ thickening r S,
      ‖f z‖ ≤ M ∧ (∀ i, ‖wirtingerDeriv f z (EuclideanSpace.single i 1)‖ ≤ M) ∧
        ∀ i j, ‖wirtingerDeriv (fun y ↦ wirtingerDeriv f y (EuclideanSpace.single i 1)) z
          (EuclideanSpace.single j 1)‖ ≤ M)
    (hdf : ∀ z ∈ thickening r S,
      (∀ j, ‖conjWirtingerDeriv f z (EuclideanSpace.single j 1)‖ ≤ ε) ∧
      (∀ i j, ‖conjWirtingerDeriv (fun y ↦ wirtingerDeriv f y (EuclideanSpace.single i 1)) z
        (EuclideanSpace.single j 1)‖ ≤ ε) ∧
      ∀ i j k, ‖conjWirtingerDeriv (fun y ↦ wirtingerDeriv
        (fun y' ↦ wirtingerDeriv f y' (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single j 1)) z (EuclideanSpace.single k 1)‖ ≤ ε)
    (d : ℕ) :
    ∃ (T : Finset (σ → ℂ)) (P₀ : (σ → ℂ) → MvPolynomial σ ℂ)
      (P₁ : (σ → ℂ) → σ → MvPolynomial σ ℂ) (P₂ : (σ → ℂ) → σ → σ → MvPolynomial σ ℂ),
      (∀ a ∈ T, (P₀ a).totalDegree ≤ d ∧ (∀ i, (P₁ a i).totalDegree ≤ d) ∧
        ∀ i j, (P₂ a i j).totalDegree ≤ d) ∧
      ∀ z ∈ S, ∃ a ∈ T, z.ofLp ∈ closedBall a (ρ / 4) ∧
        ‖gaussianDel c f z - WithLp.toLp 2 (fun i ↦ MvPolynomial.eval (z.ofLp - a) (P₁ a i) -
            c * conj (z i) * MvPolynomial.eval (z.ofLp - a) (P₀ a))‖ ≤
          (Fintype.card σ + 1) ^ 2 * (1 + |c|) * (1 + ‖z‖) *
            (4 * 2 ^ Fintype.card σ * (ρ * ε + (1 + d) * (M + ρ * ε) / 2 ^ d) + ε) ∧
        ∀ v : EuclideanSpace ℂ σ,
          ‖fderiv ℝ (gaussianDel c f) z v - WithLp.toLp 2 (fun i ↦
              ∑ j, v j * MvPolynomial.eval (z.ofLp - a) (P₂ a i j) -
              c * (conj (v i) * MvPolynomial.eval (z.ofLp - a) (P₀ a) +
                conj (z i) * ∑ j, v j * MvPolynomial.eval (z.ofLp - a) (P₁ a j)))‖ ≤
            (Fintype.card σ + 1) ^ 2 * (1 + |c|) * (1 + ‖z‖) *
              (4 * 2 ^ Fintype.card σ * (ρ * ε + (1 + d) * (M + ρ * ε) / 2 ^ d) + ε) *
              ‖v‖ := by
  obtain ⟨T, hT, hcov⟩ := exists_finset_polydisc_cover hS hρ hρr
  have hmem {a : σ → ℂ} (ha : a ∈ T) {z : EuclideanSpace ℂ σ} (hz : z.ofLp ∈ closedBall a ρ) :
      z ∈ thickening r S := by
    simpa using hT a ha z.ofLp hz
  have h : ∀ a ∈ T, ∃ (P₀ : MvPolynomial σ ℂ) (P₁ : σ → MvPolynomial σ ℂ)
      (P₂ : σ → σ → MvPolynomial σ ℂ), _ := fun a ha ↦
    exists_mvPolynomial_model_gaussianDel c (a := a) hε (fun z hz ↦ hf z (hmem ha hz))
      (fun z hz ↦ hM z (hmem ha hz)) (fun z hz ↦ hdf z (hmem ha hz)) d
  choose! P₀ P₁ P₂ hP using h
  refine ⟨T, P₀, P₁, P₂, fun a ha ↦ ⟨(hP a ha).1, (hP a ha).2.1, (hP a ha).2.2.1⟩,
    fun z hz ↦ ?_⟩
  obtain ⟨a, ha, hza⟩ := hcov z hz
  exact ⟨a, ha, hza, (hP a ha).2.2.2 z hza⟩

end SymplecticGeometry

end
