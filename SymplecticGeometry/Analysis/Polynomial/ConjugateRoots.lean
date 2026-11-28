/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Complex roots of real polynomials, sorted by a conjugation-stable set

The complex roots of an irreducible real polynomial are a single root `z` and its conjugate
(`Irreducible.eq_or_eq_conj_of_aeval_eq_zero`), since such a polynomial divides
`X ^ 2 - 2 (re z) X + |z| ^ 2`, the quadratic of Mathlib's
`Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero`. Hence, for a set `S ⊆ ℂ` stable
under conjugation, every nonzero real polynomial is the product of one whose complex roots all
lie in `S` and one whose complex roots all lie outside `S`
(`Polynomial.exists_eq_mul_of_forall_conj_mem`): sort its irreducible factors. The two factors
have no common complex root, so they are coprime.

## Main results

* `Irreducible.eq_or_eq_conj_of_aeval_eq_zero`: two complex roots of an irreducible real
  polynomial are equal or conjugate.
* `Polynomial.isCoprime_of_forall_aeval_eq_zero_mem`: polynomials whose roots in an algebraically
  closed field are separated by a set are coprime.
* `Polynomial.exists_eq_mul_of_forall_conj_mem`: the splitting of a real polynomial into coprime
  factors along a conjugation-stable set of complex numbers.
-/

public section

open Polynomial ComplexConjugate

/-- Two complex roots of an irreducible real polynomial are equal or complex conjugate. -/
theorem Irreducible.eq_or_eq_conj_of_aeval_eq_zero {a : ℝ[X]} (ha : Irreducible a) {z w : ℂ}
    (hz : aeval z a = 0) (hw : aeval w a = 0) : w = z ∨ w = conj z := by
  set q : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)
  have hq (u : ℂ) : aeval u q = (u - z) * (u - conj z) := by
    have h₁ : ((2 : ℝ) : ℂ) * (z.re : ℂ) = z + conj z := by
      rw [← Complex.ofReal_mul, Complex.add_conj]
    have h₂ : ((Complex.normSq z : ℝ) : ℂ) = z * conj z := (Complex.mul_conj z).symm
    simp only [q, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
      Complex.coe_algebraMap, h₂]
    linear_combination (-u) * h₁
  obtain ⟨r, hr⟩ := ha.dvd_iff_not_isCoprime.2 fun h =>
    ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℝ) ℂ a q).1 h z).elim (· hz)
      (· (by rw [hq]; ring))
  have := hq w
  rw [hr, map_mul, hw, zero_mul, eq_comm, mul_eq_zero, sub_eq_zero, sub_eq_zero] at this
  exact this

namespace Polynomial

/-- Two polynomials over a field `k` are coprime if, for some set `S` in an algebraically closed
extension `K`, all roots in `K` of the first lie in `S` and no root in `K` of the second does. -/
theorem isCoprime_of_forall_aeval_eq_zero_mem {k K : Type*} [Field k] [Field K] [IsAlgClosed K]
    [Algebra k K] {S : Set K} {p q : k[X]} (hp : ∀ z : K, aeval z p = 0 → z ∈ S)
    (hq : ∀ z : K, aeval z q = 0 → z ∉ S) : IsCoprime p q :=
  (isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := k) K p q).2 fun z =>
    or_iff_not_imp_left.2 fun h hz => hq z hz (hp z (not_not.1 h))

/-- For a set `S` of complex numbers stable under complex conjugation, a nonzero real
polynomial `p` is the product `b * c` of two coprime real polynomials, `b` all of whose complex
roots lie in `S` and `c` none of whose complex roots lies in `S`. -/
theorem exists_eq_mul_of_forall_conj_mem {S : Set ℂ} (hS : ∀ z ∈ S, conj z ∈ S) {p : ℝ[X]}
    (hp : p ≠ 0) :
    ∃ b c : ℝ[X], p = b * c ∧ IsCoprime b c ∧ (∀ z : ℂ, aeval z b = 0 → z ∈ S) ∧
      ∀ z : ℂ, aeval z c = 0 → z ∉ S := by
  suffices ∃ b c : ℝ[X], p = b * c ∧ (∀ z : ℂ, aeval z b = 0 → z ∈ S) ∧
      ∀ z : ℂ, aeval z c = 0 → z ∉ S by
    obtain ⟨b, c, h, hb, hc⟩ := this
    exact ⟨b, c, h, isCoprime_of_forall_aeval_eq_zero_mem hb hc, hb, hc⟩
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hp
  | h₂ u hu =>
    refine ⟨u, 1, (mul_one u).symm, fun z hz => ?_, by simp⟩
    exact absurd hz ((hu.map (aeval z)).ne_zero)
  | h₃ q a hq ha ih =>
    obtain ⟨b, c, rfl, hb, hc⟩ := ih hq
    by_cases haS : ∀ z : ℂ, aeval z a = 0 → z ∈ S
    · refine ⟨a * b, c, (mul_assoc _ _ _).symm, fun z hz => ?_, hc⟩
      rw [map_mul, mul_eq_zero] at hz
      exact hz.elim (haS z) (hb z)
    · push Not at haS
      obtain ⟨z, hz, hzS⟩ := haS
      refine ⟨b, a * c, by ring, hb, fun w hw => ?_⟩
      rw [map_mul, mul_eq_zero] at hw
      refine hw.elim (fun hw => ?_) (hc w)
      rcases ha.irreducible.eq_or_eq_conj_of_aeval_eq_zero hz hw with rfl | rfl
      · exact hzS
      · exact fun h => hzS (by simpa using hS _ h)

end Polynomial
