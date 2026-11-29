/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Images of polynomial and rational maps lie on hypersurfaces

Let `P = (P₀, …, Pₙ)` be `n + 1` polynomials of total degree at most `d ≥ 1` in `n` variables
over a field `K`. Then there is a nonzero polynomial `Q` in `n + 1` variables, of total degree at
most `(n + 1)! * d ^ n`, with `Q(P₀, …, Pₙ) = 0`
(`SymplecticGeometry.exists_mvPolynomial_ne_zero_aeval_eq_zero`). In particular `Q` vanishes on
the image of the polynomial map `Kⁿ → Kⁿ⁺¹` given by `P`
(`SymplecticGeometry.exists_mvPolynomial_ne_zero_eval_eq_zero`).

The proof is a dimension count. Substitution `Q ↦ Q(P)` maps the polynomials of total degree at
most `D` in `n + 1` variables linearly to those of total degree at most `D * d` in `n` variables
(Tau Ceti's `MvPolynomial.totalDegree_aeval_le`). By Tau Ceti's
`TauCeti.finrank_restrictTotalDegree` these spaces have dimensions `(D + n + 1).choose (n + 1)`
and `(D * d + n).choose n`, and for `D = (n + 1)! * d ^ n` the first is the larger
(Mathlib's `Nat.choose_add_le_add_one_pow` and `Nat.pow_succ_le_ascFactorial`), so the map has
a nonzero kernel. The hypothesis `1 ≤ d` is needed: for `n ≥ 1` and constant `P` the bound
would be `0`, but a nonzero constant `Q` does not vanish at `P`.

The same holds for rational maps. If `N₀, …, Nₙ` and `q` have total degree at most `d` (here
`d = 0` is allowed), some nonzero `Q` of total degree at most `(n + 2)! * (d + 1) ^ (n + 1)`
vanishes at `(N₀(x) / q(x), …, Nₙ(x) / q(x))` wherever `q(x) ≠ 0`
(`SymplecticGeometry.exists_mvPolynomial_ne_zero_eval_div_eq_zero`). No assumption on `K` is
needed. The proof homogenizes: the polynomial case, applied to the `n + 2` polynomials
`T * Nᵢ` and `T * q` in `n + 1` variables, gives a relation `Q`; reading it as a polynomial in
`T`, every homogeneous component of `Q` vanishes at `(N, q)`
(`MvPolynomial.coeff_aeval_C_mul_X_eq_aeval`, which extends Tau Ceti's
`MvPolynomial.coeff_aeval_C_mul_X` to values in an algebra, by the argument of the proof of
Tau Ceti's `TauCeti.aeval_eq_zero_of_liesOnCone`). Setting the last variable of a nonzero
component to `1` (Tau Ceti's `TauCeti.dehomogenize`) gives the relation for `N / q`.

This is the algebraic step of Auroux's avoidance estimate [Auroux2000], Proposition 2; the
degree bound is the one that the dimension count gives.

## References

* [D. Auroux, *Symplectic 4-manifolds as branched coverings of ℂℙ²*][Auroux2000]
-/

public section

namespace MvPolynomial

/-- The coefficient of `T ^ k` in `p (v₀ T, …, vₙ T)` is the `k`-th homogeneous component of `p`
at `v`, for `v` with values in any commutative `R`-algebra `A`. -/
theorem coeff_aeval_C_mul_X_eq_aeval {R A ι : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (p : MvPolynomial ι R) (v : ι → A) (k : ℕ) :
    (aeval (fun i ↦ Polynomial.C (v i) * Polynomial.X) p).coeff k =
      aeval v (homogeneousComponent k p) := by
  have h := coeff_aeval_C_mul_X (p.map (algebraMap R A)) v k
  rwa [aeval_map_algebraMap, ← map_homogeneousComponent, eval_map, ← aeval_def] at h

end MvPolynomial

namespace SymplecticGeometry

open MvPolynomial

variable {K σ ι : Type*} [Field K] [Fintype σ] [Fintype ι]

/-- **Images of polynomial maps lie on hypersurfaces.** Let `P` be a family of `n + 1`
polynomials, indexed by `ι`, of total degree at most `d ≥ 1` in `n` variables, indexed by `σ`,
over a field `K`. Then some nonzero polynomial `Q` in the variables `ι`, of total degree at most
`(n + 1)! * d ^ n`, satisfies `Q(P) = 0`. -/
theorem exists_mvPolynomial_ne_zero_aeval_eq_zero
    (hι : Fintype.card ι = Fintype.card σ + 1) {d : ℕ} (hd : 1 ≤ d)
    (P : ι → MvPolynomial σ K) (hP : ∀ i, (P i).totalDegree ≤ d) :
    ∃ Q : MvPolynomial ι K, Q ≠ 0 ∧
      Q.totalDegree ≤ (Fintype.card σ + 1).factorial * d ^ Fintype.card σ ∧ aeval P Q = 0 := by
  set n := Fintype.card σ
  set D := (n + 1).factorial * d ^ n
  -- The dimension count: `(n + 1)! * (D * d + n).choose n` is at most
  -- `(n + 1)! * ((D + 1) * d) ^ n = D * (D + 1) ^ n`, which is less than
  -- `(D + 1) ^ (n + 1) ≤ (n + 1)! * (D + (n + 1)).choose (n + 1)`.
  have hlt : (D * d + n).choose n < (D + (n + 1)).choose (n + 1) := by
    refine Nat.lt_of_mul_lt_mul_left (a := (n + 1).factorial) ?_
    calc (n + 1).factorial * (D * d + n).choose n
        ≤ (n + 1).factorial * (d ^ n * (D + 1) ^ n) := by
          refine Nat.mul_le_mul_left _ ((Nat.choose_add_le_add_one_pow _ _).trans ?_)
          rw [← mul_pow]
          exact Nat.pow_le_pow_left (by nlinarith) n
      _ = D * (D + 1) ^ n := by ring
      _ < (D + 1) ^ (n + 1) := by
          rw [pow_succ']
          exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D) (by positivity)
      _ ≤ (n + 1).factorial * (D + (n + 1)).choose (n + 1) := by
          rw [← Nat.ascFactorial_eq_factorial_mul_choose]
          exact Nat.pow_succ_le_ascFactorial (D + 1) (n + 1)
  let φ : restrictTotalDegree ι K D →ₗ[K] restrictTotalDegree σ K (D * d) :=
    (aeval P).toLinearMap.restrict fun Q hQ ↦ by
      rw [mem_restrictTotalDegree] at hQ ⊢
      exact (totalDegree_aeval_le Q fun i _ ↦ hP i).trans (Nat.mul_le_mul_right d hQ)
  have hφ : LinearMap.ker φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt <| by
    rwa [TauCeti.finrank_restrictTotalDegree, TauCeti.finrank_restrictTotalDegree, hι]
  obtain ⟨⟨Q, hQD⟩, hQ, hQ0⟩ := (Submodule.ne_bot_iff _).1 hφ
  refine ⟨Q, fun h ↦ hQ0 (by simp [h]), (mem_restrictTotalDegree _ _ _).1 hQD, ?_⟩
  simpa [φ, Subtype.ext_iff] using hQ

/-- **Images of polynomial maps lie on hypersurfaces**, pointwise. Let `P` be a family of
`n + 1` polynomials, indexed by `ι`, of total degree at most `d ≥ 1` in `n` variables, indexed by
`σ`, over a field `K`. Then some nonzero polynomial `Q` in the variables `ι`, of total degree at
most `(n + 1)! * d ^ n`, vanishes at `(P i (x))ᵢ` for every point `x : σ → K`, that is, on the
image of the polynomial map `Kⁿ → Kⁿ⁺¹` given by `P`. -/
theorem exists_mvPolynomial_ne_zero_eval_eq_zero
    (hι : Fintype.card ι = Fintype.card σ + 1) {d : ℕ} (hd : 1 ≤ d)
    (P : ι → MvPolynomial σ K) (hP : ∀ i, (P i).totalDegree ≤ d) :
    ∃ Q : MvPolynomial ι K, Q ≠ 0 ∧
      Q.totalDegree ≤ (Fintype.card σ + 1).factorial * d ^ Fintype.card σ ∧
      ∀ x : σ → K, eval (fun i ↦ eval x (P i)) Q = 0 := by
  obtain ⟨Q, hQ0, hQd, hQ⟩ := exists_mvPolynomial_ne_zero_aeval_eq_zero hι hd P hP
  refine ⟨Q, hQ0, hQd, fun x ↦ ?_⟩
  have h : (eval x).comp (algebraMap K (MvPolynomial σ K)) = RingHom.id K := by ext; simp
  simpa [-algebraMap_eq, map_aeval, h] using congrArg (eval x) hQ

/-- **Images of rational maps lie on hypersurfaces.** Let `N` be a family of `n + 1`
polynomials, indexed by `ι`, and `q` one more polynomial, all of total degree at most `d` in `n`
variables, indexed by `σ`, over a field `K`. Then some nonzero polynomial `Q` in the variables
`ι`, of total degree at most `(n + 2)! * (d + 1) ^ (n + 1)`, vanishes at `(N i (x) / q(x))ᵢ` for
every point `x : σ → K` with `q(x) ≠ 0`, that is, on the image of the rational map `N / q`. -/
theorem exists_mvPolynomial_ne_zero_eval_div_eq_zero
    (hι : Fintype.card ι = Fintype.card σ + 1) {d : ℕ}
    (N : ι → MvPolynomial σ K) (q : MvPolynomial σ K) (hN : ∀ i, (N i).totalDegree ≤ d)
    (hq : q.totalDegree ≤ d) :
    ∃ Q : MvPolynomial ι K, Q ≠ 0 ∧
      Q.totalDegree ≤ (Fintype.card σ + 2).factorial * (d + 1) ^ (Fintype.card σ + 1) ∧
      ∀ x : σ → K, eval x q ≠ 0 → eval (fun i ↦ eval x (N i) / eval x q) Q = 0 := by
  set m := Fintype.card ι
  let e : ι ≃ Fin m := Fintype.equivFin ι
  -- The numerators followed by the denominator, as `m + 1` polynomials.
  let y : Fin (m + 1) → MvPolynomial σ K := Fin.snoc (fun j ↦ N (e.symm j)) q
  have hy : ∀ j, (y j).totalDegree ≤ d := Fin.lastCases (by simpa [y] using hq)
    (fun j ↦ by simpa [y] using hN _)
  -- The polynomial relation among the `y j * T`, in the variables `Option σ`, `T = X none`.
  obtain ⟨Q, hQ0, hQd, hQ⟩ := exists_mvPolynomial_ne_zero_aeval_eq_zero
    (σ := Option σ) (ι := Fin (m + 1)) (by simp [m, hι]) (d := d + 1) le_add_self
    (fun j ↦ rename some (y j) * X none) fun j ↦
      (totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans (hy j))
        (totalDegree_X _).le)
  -- Read in `(MvPolynomial σ K)[T]`, the coefficient of `T ^ k` is the `k`-th homogeneous
  -- component of `Q` at `y`, so each of these vanishes.
  have hcomp : ∀ k, aeval y (homogeneousComponent k Q) = 0 := by
    intro k
    have hT : optionEquivLeft K σ (aeval (fun j ↦ rename some (y j) * X none) Q) =
        aeval (fun j ↦ Polynomial.C (y j) * Polynomial.X) Q := by
      rw [← AlgEquiv.coe_toAlgHom, comp_aeval_apply]
      congr 1; ext j : 1
      have h : (optionEquivLeft K σ).toAlgHom.comp (rename some) = Polynomial.CAlgHom := by
        ext i : 1; simp [optionEquivLeft_X_some]
      simpa [optionEquivLeft_X_none] using congrArg (· (y j)) h
    rw [← coeff_aeval_C_mul_X_eq_aeval, ← hT, hQ, map_zero, Polynomial.coeff_zero]
  obtain ⟨k, hk⟩ : ∃ k, homogeneousComponent k Q ≠ 0 := by
    by_contra! h
    exact hQ0 (by rw [← sum_homogeneousComponent Q]; simp [h])
  have hkh := homogeneousComponent_isHomogeneous k Q
  -- Set the last variable of that component to `1`.
  refine ⟨rename e.symm (TauCeti.dehomogenize (Fin.last m) (homogeneousComponent k Q)),
    (rename_injective _ e.symm.injective).ne_iff.2
      (TauCeti.dehomogenize_ne_zero_of_isHomogeneous _ hkh hk), ?_, fun x hx ↦ ?_⟩
  · refine (totalDegree_rename_le _ _).trans <| (TauCeti.totalDegree_dehomogenize_le _ _).trans ?_
    have hkQ : k ≤ Q.totalDegree :=
      le_of_not_gt fun h ↦ hk (homogeneousComponent_eq_zero k Q h)
    refine hkh.totalDegree_le.trans <| hkQ.trans ?_
    simpa [Fintype.card_option] using hQd
  · have hb : eval x (y (Fin.last m)) ≠ 0 := by simpa [y] using hx
    have hfun : (fun i ↦ eval x (N i) / eval x q) ∘ e.symm =
        fun j ↦ eval x (y ((Fin.last m).succAbove j)) / eval x (y (Fin.last m)) := by
      ext j; simp [y]
    have hev : eval (fun j ↦ eval x (y j)) (homogeneousComponent k Q) =
        eval x (aeval y (homogeneousComponent k Q)) := by
      simpa [coe_aeval_eq_eval] using
        (comp_aeval_apply (f := y) (aeval x) (homogeneousComponent k Q)).symm
    rw [eval_rename, hfun,
      TauCeti.eval_dehomogenize_div (Fin.last m) hkh (fun j ↦ eval x (y j)) hb, hev, hcomp,
      map_zero, mul_zero]

end SymplecticGeometry

end
