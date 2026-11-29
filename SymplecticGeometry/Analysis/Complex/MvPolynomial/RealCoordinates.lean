/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import TauCeti.Analysis.Complex.Euclidean.Space
import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.Algebra.MvPolynomial.Complex
import TauCeti.Algebra.MvPolynomial.Degrees
import SymplecticGeometry.Algebra.MvPolynomial.Degrees

/-!
# Complex polynomials in real coordinates

A complex polynomial in complex coordinates `z : σ → ℂ` and their conjugates `conj z` has real
and imaginary parts that are real polynomials, of no larger total degree, in the real coordinates
`TauCeti.complexToRealEuclidean σ z` of `z`: `Sum.inl i` the real part and `Sum.inr i` the
imaginary part of `z i`. Products such as `conj (z i) * P(z)` are themselves polynomials in
`(z, conj z)`, so they are covered by the first statement.

## Main results

* `MvPolynomial.exists_re_im_eval_sumElim_conj`: the real and imaginary parts of `q(z, conj z)`,
  for `q : MvPolynomial (σ ⊕ σ) ℂ`, are evaluations at the real coordinates of `z` of real
  polynomials of total degree at most that of `q`.
* `MvPolynomial.exists_re_im_eval` and `MvPolynomial.exists_re_im_eval_conj`: the same for
  `P(z)` and `P(conj z)`, with `P : MvPolynomial σ ℂ`.
* `MvPolynomial.exists_eval_eq_normSq_eval_ofReal`: at real points `x`, `|Q(x)|²` is the value of
  a real polynomial of total degree at most twice that of `Q : MvPolynomial κ ℂ`.
* `MvPolynomial.exists_re_im_eval_div_eval_ofReal`: at real points, the real and imaginary parts
  of a quotient `P(x) / Q(x)` of complex polynomials are quotients of real polynomials with the
  denominator `|Q(x)|²`, with bounds on the total degrees.
* `MvPolynomial.exists_forall_re_im_eval_div_eval_ofReal`: the same for a family of quotients
  `P i (x) / Q(x)` with a common denominator.
* `MvPolynomial.exists_complexToRealEuclidean_eval_div_eval_ofReal`: the same for the real
  coordinates of a vector of such quotients with a common denominator.

The substitution `z = x + y I`, `conj z = x - y I` follows the proof of Tau Ceti's
`TauCeti.isSemialgebraic_setOf_eval_sumElim_star_eq_zero`; the coefficientwise real and imaginary
parts are those of `MvPolynomial.re_eval_ofReal` and `MvPolynomial.im_eval_ofReal`.
The real polynomial for `|Q(x)|²` is the one that the proof of Tau Ceti's
`MvPolynomial.measure_setOf_eval_ofReal_eq_zero` builds; the quotients then follow from
`Complex.div_re` and `Complex.div_im`.

## References

* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
-/

public section

open ComplexConjugate

namespace MvPolynomial

variable {σ : Type*}

/-- The real and imaginary parts of `q(z, conj z)`, for a complex polynomial `q` in the
coordinates `z : σ → ℂ` and their conjugates, are real polynomials of total degree at most that
of `q` in the real coordinates `TauCeti.complexToRealEuclidean σ z` of `z`. -/
theorem exists_re_im_eval_sumElim_conj [Fintype σ] (q : MvPolynomial (σ ⊕ σ) ℂ) :
    ∃ p₁ p₂ : MvPolynomial (σ ⊕ σ) ℝ,
      p₁.totalDegree ≤ q.totalDegree ∧ p₂.totalDegree ≤ q.totalDegree ∧
      ∀ z : σ → ℂ,
        (eval (Sum.elim z fun i ↦ conj (z i)) q).re =
            eval (TauCeti.complexToRealEuclidean σ z).ofLp p₁ ∧
          (eval (Sum.elim z fun i ↦ conj (z i)) q).im =
            eval (TauCeti.complexToRealEuclidean σ z).ofLp p₂ := by
  -- Substitute `z = x + y I` and `conj z = x - y I`.
  let L : σ ⊕ σ → MvPolynomial (σ ⊕ σ) ℂ :=
    Sum.elim (fun i ↦ X (.inl i) + Complex.I • X (.inr i))
      (fun i ↦ X (.inl i) - Complex.I • X (.inr i))
  have hI (i : σ) : (Complex.I • X (.inr i) : MvPolynomial (σ ⊕ σ) ℂ).totalDegree ≤ 1 :=
    (totalDegree_smul_le _ _).trans (TauCeti.totalDegree_X_le _)
  have hL (t : σ ⊕ σ) : (L t).totalDegree ≤ 1 := by
    cases t with
    | inl i => exact (totalDegree_add _ _).trans (max_le (TauCeti.totalDegree_X_le _) (hI i))
    | inr i => exact (totalDegree_sub _ _).trans (max_le (TauCeti.totalDegree_X_le _) (hI i))
  obtain ⟨Q, hQ_def⟩ : ∃ Q, aeval L q = Q := ⟨_, rfl⟩
  have hQ : Q.totalDegree ≤ q.totalDegree :=
    hQ_def ▸ (totalDegree_aeval_le q fun t _ ↦ hL t).trans_eq (mul_one _)
  have heval (z : σ → ℂ) : eval (Sum.elim z fun i ↦ conj (z i)) q =
      eval (fun s ↦ ((TauCeti.complexToRealEuclidean σ z).ofLp s : ℂ)) Q := by
    have hLz : (fun t ↦ eval (fun s ↦ ((TauCeti.complexToRealEuclidean σ z).ofLp s : ℂ)) (L t)) =
        Sum.elim z fun i ↦ conj (z i) := by
      funext t
      cases t <;> simp [L, TauCeti.complexToRealEuclidean_apply, Complex.ext_iff]
    rw [← hQ_def, ← hLz]
    simp only [← coe_aeval_eq_eval]
    exact (comp_aeval_apply L (aeval _) q).symm
  refine ⟨_, _, totalDegree_sum_monomial_le Q (fun d ↦ (Q.coeff d).re) |>.trans hQ,
    totalDegree_sum_monomial_le Q (fun d ↦ (Q.coeff d).im) |>.trans hQ, fun z ↦ ?_⟩
  rw [heval, re_eval_ofReal, im_eval_ofReal]
  exact ⟨rfl, rfl⟩

/-- The real and imaginary parts of `P(z)`, for a complex polynomial `P` in `z : σ → ℂ`, are real
polynomials of total degree at most that of `P` in the real coordinates
`TauCeti.complexToRealEuclidean σ z` of `z`. -/
theorem exists_re_im_eval [Fintype σ] (P : MvPolynomial σ ℂ) :
    ∃ p₁ p₂ : MvPolynomial (σ ⊕ σ) ℝ,
      p₁.totalDegree ≤ P.totalDegree ∧ p₂.totalDegree ≤ P.totalDegree ∧
      ∀ z : σ → ℂ, (eval z P).re = eval (TauCeti.complexToRealEuclidean σ z).ofLp p₁ ∧
        (eval z P).im = eval (TauCeti.complexToRealEuclidean σ z).ofLp p₂ := by
  obtain ⟨p₁, p₂, h₁, h₂, h⟩ := exists_re_im_eval_sumElim_conj (rename Sum.inl P)
  refine ⟨p₁, p₂, h₁.trans (totalDegree_rename_le _ _), h₂.trans (totalDegree_rename_le _ _),
    fun z ↦ ?_⟩
  simpa [eval_rename, Function.comp_def] using h z

/-- The real and imaginary parts of `P(conj z)`, for a complex polynomial `P` in `z : σ → ℂ`,
are real polynomials of total degree at most that of `P` in the real coordinates
`TauCeti.complexToRealEuclidean σ z` of `z`. -/
theorem exists_re_im_eval_conj [Fintype σ] (P : MvPolynomial σ ℂ) :
    ∃ p₁ p₂ : MvPolynomial (σ ⊕ σ) ℝ,
      p₁.totalDegree ≤ P.totalDegree ∧ p₂.totalDegree ≤ P.totalDegree ∧
      ∀ z : σ → ℂ,
        (eval (fun i ↦ conj (z i)) P).re = eval (TauCeti.complexToRealEuclidean σ z).ofLp p₁ ∧
          (eval (fun i ↦ conj (z i)) P).im =
            eval (TauCeti.complexToRealEuclidean σ z).ofLp p₂ := by
  obtain ⟨p₁, p₂, h₁, h₂, h⟩ := exists_re_im_eval_sumElim_conj (rename Sum.inr P)
  refine ⟨p₁, p₂, h₁.trans (totalDegree_rename_le _ _), h₂.trans (totalDegree_rename_le _ _),
    fun z ↦ ?_⟩
  simpa [eval_rename, Function.comp_def] using h z

/-! ### Quotients of complex polynomials at real points -/

section Quotient

variable {κ : Type*}

/-- At a real point `x`, the squared modulus of the value of a complex polynomial `Q` is the value
of a real polynomial of total degree at most twice that of `Q`. -/
theorem exists_eval_eq_normSq_eval_ofReal (Q : MvPolynomial κ ℂ) :
    ∃ D : MvPolynomial κ ℝ, D.totalDegree ≤ 2 * Q.totalDegree ∧
      ∀ x : κ → ℝ, eval x D = Complex.normSq (eval (fun j ↦ (x j : ℂ)) Q) := by
  refine ⟨(∑ d ∈ Q.support, monomial d (Q.coeff d).re) ^ 2 +
    (∑ d ∈ Q.support, monomial d (Q.coeff d).im) ^ 2, ?_, fun x ↦ ?_⟩
  · exact (totalDegree_add _ _).trans <| max_le
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (totalDegree_sum_monomial_le _ _)))
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (totalDegree_sum_monomial_le _ _)))
  · simp only [map_add, map_pow, Complex.normSq_apply, ← re_eval_ofReal, ← im_eval_ofReal]
    ring

/-- At a real point `x`, the real and imaginary parts of the quotients `P i (x) / Q(x)` of complex
polynomials are quotients of real polynomials with the common denominator `|Q(x)|²`. The
numerators have total degree at most `(P i).totalDegree + Q.totalDegree`, and the denominator at
most `2 * Q.totalDegree`. There is no hypothesis on `Q`: where `Q(x) = 0`, both sides are `0`. -/
theorem exists_forall_re_im_eval_div_eval_ofReal {ι : Type*} (P : ι → MvPolynomial κ ℂ)
    (Q : MvPolynomial κ ℂ) :
    ∃ (N₁ N₂ : ι → MvPolynomial κ ℝ) (D : MvPolynomial κ ℝ),
      (∀ i, (N₁ i).totalDegree ≤ (P i).totalDegree + Q.totalDegree) ∧
      (∀ i, (N₂ i).totalDegree ≤ (P i).totalDegree + Q.totalDegree) ∧
      D.totalDegree ≤ 2 * Q.totalDegree ∧
      ∀ x : κ → ℝ, eval x D = Complex.normSq (eval (fun j ↦ (x j : ℂ)) Q) ∧
        ∀ i, (eval (fun j ↦ (x j : ℂ)) (P i) / eval (fun j ↦ (x j : ℂ)) Q).re =
            eval x (N₁ i) / eval x D ∧
          (eval (fun j ↦ (x j : ℂ)) (P i) / eval (fun j ↦ (x j : ℂ)) Q).im =
            eval x (N₂ i) / eval x D := by
  -- The polynomials of the real and imaginary parts of the coefficients.
  let re' (R : MvPolynomial κ ℂ) : MvPolynomial κ ℝ := ∑ d ∈ R.support, monomial d (R.coeff d).re
  let im' (R : MvPolynomial κ ℂ) : MvPolynomial κ ℝ := ∑ d ∈ R.support, monomial d (R.coeff d).im
  have hmul (R S : MvPolynomial κ ℂ) (a b : (κ →₀ ℕ) → ℝ) :
      ((∑ d ∈ R.support, monomial d (a d)) * ∑ d ∈ S.support, monomial d (b d)).totalDegree ≤
        R.totalDegree + S.totalDegree :=
    (totalDegree_mul _ _).trans
      (add_le_add (totalDegree_sum_monomial_le _ _) (totalDegree_sum_monomial_le _ _))
  obtain ⟨D, hD, hDx⟩ := exists_eval_eq_normSq_eval_ofReal Q
  refine ⟨fun i ↦ re' (P i) * re' Q + im' (P i) * im' Q,
    fun i ↦ im' (P i) * re' Q - re' (P i) * im' Q, D,
    fun i ↦ (totalDegree_add _ _).trans <| max_le (hmul _ _ _ _) (hmul _ _ _ _),
    fun i ↦ (totalDegree_sub _ _).trans <| max_le (hmul _ _ _ _) (hmul _ _ _ _),
    hD, fun x ↦ ⟨hDx x, fun i ↦ ?_⟩⟩
  simp only [re', im', map_add, map_sub, map_mul, ← re_eval_ofReal, ← im_eval_ofReal, hDx,
    Complex.div_re, Complex.div_im, add_div, sub_div, and_self]

/-- At a real point `x`, the real and imaginary parts of the quotient `P(x) / Q(x)` of complex
polynomials are quotients of real polynomials with the denominator `|Q(x)|²`. The numerators have
total degree at most `P.totalDegree + Q.totalDegree`, and the denominator at most
`2 * Q.totalDegree`. -/
theorem exists_re_im_eval_div_eval_ofReal (P Q : MvPolynomial κ ℂ) :
    ∃ N₁ N₂ D : MvPolynomial κ ℝ,
      N₁.totalDegree ≤ P.totalDegree + Q.totalDegree ∧
      N₂.totalDegree ≤ P.totalDegree + Q.totalDegree ∧ D.totalDegree ≤ 2 * Q.totalDegree ∧
      ∀ x : κ → ℝ, eval x D = Complex.normSq (eval (fun j ↦ (x j : ℂ)) Q) ∧
        (eval (fun j ↦ (x j : ℂ)) P / eval (fun j ↦ (x j : ℂ)) Q).re =
            eval x N₁ / eval x D ∧
          (eval (fun j ↦ (x j : ℂ)) P / eval (fun j ↦ (x j : ℂ)) Q).im =
            eval x N₂ / eval x D := by
  obtain ⟨N₁, N₂, D, h₁, h₂, hD, h⟩ := exists_forall_re_im_eval_div_eval_ofReal (fun _ : Unit ↦ P) Q
  exact ⟨N₁ (), N₂ (), D, h₁ (), h₂ (), hD, fun x ↦ ⟨(h x).1, (h x).2 ()⟩⟩

/-- At a real point `x`, the real coordinates `TauCeti.complexToRealEuclidean ι` of the vector of
quotients `P i (x) / Q(x)` of complex polynomials are quotients `N k (x) / D(x)` of real
polynomials with the common denominator `D(x) = |Q(x)|²`. The numerators of the real and the
imaginary part of the `i`-th quotient have total degree at most
`(P i).totalDegree + Q.totalDegree`, and the denominator at most `2 * Q.totalDegree`. -/
theorem exists_complexToRealEuclidean_eval_div_eval_ofReal {ι : Type*} [Fintype ι]
    (P : ι → MvPolynomial κ ℂ) (Q : MvPolynomial κ ℂ) :
    ∃ (N : ι ⊕ ι → MvPolynomial κ ℝ) (D : MvPolynomial κ ℝ),
      (∀ k, (N k).totalDegree ≤ (Sum.elim P P k).totalDegree + Q.totalDegree) ∧
      D.totalDegree ≤ 2 * Q.totalDegree ∧
      ∀ x : κ → ℝ, eval x D = Complex.normSq (eval (fun j ↦ (x j : ℂ)) Q) ∧
        ∀ k, TauCeti.complexToRealEuclidean ι
            (fun i ↦ eval (fun j ↦ (x j : ℂ)) (P i) / eval (fun j ↦ (x j : ℂ)) Q) k =
          eval x (N k) / eval x D := by
  obtain ⟨N₁, N₂, D, h₁, h₂, hD, h⟩ := exists_forall_re_im_eval_div_eval_ofReal P Q
  refine ⟨Sum.elim N₁ N₂, D, fun k ↦ ?_, hD, fun x ↦ ⟨(h x).1, fun k ↦ ?_⟩⟩
  · cases k with
    | inl i => exact h₁ i
    | inr i => exact h₂ i
  · rw [TauCeti.complexToRealEuclidean_apply]
    cases k with
    | inl i => exact ((h x).2 i).1
    | inr i => exact ((h x).2 i).2

end Quotient

end MvPolynomial

end
