/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.GradedIntegral

/-!
# A sign in each degree of the graded integral Morse boundary

Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryAt` is the graded integral Morse
boundary of a pseudo-gradient `X` adapted to a Morse function `f`, with orientation data
`𝔬 : TauCeti.MorseOrientation f X`. We show that multiplying it in degree `n` by `(-1) ^ n` gives
the graded boundary of other orientation data. These are the data `𝔬.reverse S`, reversed on the
set `S` of critical points `p` with `ind p / 2` odd, that is with `ind p ≡ 2, 3 (mod 4)`
(`TauCeti.IsAdaptedPseudoGradient.neg_one_pow_smul_signedMorseBoundaryAt`). The set `S` does not
depend on the degree. So, with Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryAt_reverse`, a sign that depends only on the
degree does not change the homology of the integral Morse complex.

## References

* [M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*][Hutchings2002], 2002, §2.3.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX : IsAdaptedPseudoGradient f X} (𝔬 : MorseOrientation f X) (hf : IsMorse 𝓘(ℝ, E) f)
  {R : Type*} [Ring R] (n : ℕ)

/-- **A sign in each degree is a change of orientations.** The graded integral Morse boundary of
degree `n`, multiplied by `(-1) ^ n`, is the graded boundary for the orientations reversed at the
critical points `p` with `ind p / 2` odd, that is with `ind p ≡ 2` or `3` modulo `4`. -/
theorem neg_one_pow_smul_signedMorseBoundaryAt :
    ((-1 : ℤ) ^ n) • hX.signedMorseBoundaryAt 𝔬 hf R n =
      hX.signedMorseBoundaryAt
        (𝔬.reverse {p | Odd (manifoldMorseIndex 𝓘(ℝ, E) f (p : M) / 2)}) hf R n := by
  classical
  ext p q
  -- The two reversal signs multiply to `(-1) ^ ((n + 1) / 2 + n / 2) = (-1) ^ n`.
  have hsign : ((if Odd ((n + 1) / 2) then -1 else 1) * (if Odd (n / 2) then -1 else 1) : ℤ) =
      (-1) ^ n := by
    have h : (n + 1) / 2 + n / 2 = n := by omega
    conv_rhs => rw [← h, pow_add]
    congr 1 <;> split_ifs with h' <;>
      simp_all [Odd.neg_one_pow, Nat.not_odd_iff_even]
  simp only [LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    smul_apply,
    signedMorseBoundaryAt_single_apply, signedMorseBoundaryCoeff_reverse,
    mem_ofPred_eq, p.property, q.property, one_mul, zsmul_eq_mul, ← hsign]
  push_cast
  split_ifs <;> simp

end IsAdaptedPseudoGradient

end TauCeti

end
