/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.Algebra.BigOperators.Finprod
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Finite sums against the coefficients of a product of Novikov series

For Novikov series `b` and `c` and a function `f : H → R`, the sum of `(b * c).coeff h * f h`
over all exponents `h` is the iterated sum `∑ᶠ u, b.coeff u * ∑ᶠ v, c.coeff v * f (u + v)`,
provided that only finitely many pairs `(u, v)` have `b.coeff u`, `c.coeff v` and `f (u + v)` all
nonzero. This is the identity behind the associativity of a convolution action of Novikov series,
such as that on Tau Ceti's completed modules.

## Main results

* `TauCeti.NovikovSeries.finsum_coeff_mul_mul`: the sum against the coefficients of `b * c` is the
  iterated sum.
-/

public section

namespace TauCeti

namespace NovikovSeries

variable {R H : Type*} [NonUnitalSemiring R] [AddZeroClass H] {N : H →+ ℝ}

/-- **Sums against a product of Novikov series.** If only finitely many pairs `(u, v)` have
`b.coeff u`, `c.coeff v` and `f (u + v)` all nonzero, then
`∑ᶠ h, (b * c).coeff h * f h = ∑ᶠ u, b.coeff u * ∑ᶠ v, c.coeff v * f (u + v)`. -/
theorem finsum_coeff_mul_mul (b c : NovikovSeries R H N) (f : H → R)
    (hf : {uv : H × H | b.coeff uv.1 ≠ 0 ∧ c.coeff uv.2 ≠ 0 ∧ f (uv.1 + uv.2) ≠ 0}.Finite) :
    ∑ᶠ h, (b * c).coeff h * f h = ∑ᶠ u, b.coeff u * ∑ᶠ v, c.coeff v * f (u + v) := by
  classical
  set g : H × H → R := fun uv => b.coeff uv.1 * (c.coeff uv.2 * f (uv.1 + uv.2))
  have hg : (Function.support g).Finite := hf.subset fun uv huv =>
    ⟨left_ne_zero_of_mul huv, left_ne_zero_of_mul (right_ne_zero_of_mul huv),
      right_ne_zero_of_mul (right_ne_zero_of_mul huv)⟩
  -- The right side is the sum of `g` over all pairs.
  have hR : ∑ᶠ u, b.coeff u * ∑ᶠ v, c.coeff v * f (u + v) = ∑ᶠ uv, g uv := by
    rw [finsum_curry g hg]
    refine finsum_congr fun u => ?_
    by_cases hu : b.coeff u = 0
    · simp [g, hu]
    refine mul_finsum' _ _ (hf.preimage_embedding ⟨fun v => (u, v), fun _ _ h => ?_⟩
      |>.subset fun v hv => ?_)
    · exact (Prod.mk.inj h).2
    · exact ⟨hu, left_ne_zero_of_mul hv, right_ne_zero_of_mul hv⟩
  -- The left side is the same sum, grouped by `u + v`.
  rw [hR, ← finsum_fiberwise (fun uv : H × H => uv.1 + uv.2) g hg]
  refine finsum_congr fun h => ?_
  have hs := finite_setOf_add_eq b c h
  -- `Set.Elem` of a `setOf` is the subtype that `finsum_fiberwise` sums over.
  refine Eq.trans ?_ (finsum_set_coe_eq_finsum_mem (f := g) {uv | uv.1 + uv.2 = h}).symm
  rw [finsum_mem_inter_support_eq' g _ {p | p.1 + p.2 = h ∧ b.coeff p.1 ≠ 0 ∧ c.coeff p.2 ≠ 0}
        fun uv huv =>
        ⟨fun h' => ⟨h', left_ne_zero_of_mul huv, left_ne_zero_of_mul (right_ne_zero_of_mul huv)⟩,
          And.left⟩,
    finsum_mem_eq_finite_toFinset_sum _ hs,
    coeff_mul_eq_sum (fun uv huv => (hs.mem_toFinset.1 huv).1)
      fun u v huv hu hv => hs.mem_toFinset.2 ⟨huv, hu, hv⟩, Finset.sum_mul]
  refine Finset.sum_congr rfl fun uv huv => ?_
  rw [mul_assoc, ← (hs.mem_toFinset.1 huv).1]

end NovikovSeries

end TauCeti

end
