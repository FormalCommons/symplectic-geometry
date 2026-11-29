/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Lie.InvariantVectorField.Basic
public import TauCeti.Geometry.Lie.Tangent.Differential
import TauCeti.Geometry.Manifold.Algebra.LieGroup

/-!
# The differential at the identity of the power maps of a Lie group

In a Lie group `G`, the derivative at `1` of the power map `g ↦ g ^ k` is multiplication by `k`
on the tangent Lie algebra `GroupLieAlgebra I G`, for every integer `k`; the group need not be
commutative. When it is, `g ↦ g ^ k` is the homomorphism `zpowGroupHom k`, whose differential at
the identity is therefore `(k : 𝕜) • id`.

## Main results

* `GroupLieAlgebra.mfderiv_pow_one_apply`: the derivative at `1` of `g ↦ g ^ n`, for `n : ℕ`, is
  multiplication by `n`.
* `GroupLieAlgebra.mfderiv_zpow_one_apply`: the derivative at `1` of `g ↦ g ^ k`, for `k : ℤ`, is
  multiplication by `k`.
* `MonoidHom.groupLieAlgebraMap_zpowGroupHom`: on a commutative Lie group, the differential at the
  identity of `zpowGroupHom k` is `(k : 𝕜) • id`.

For `n : ℕ` the proof is by induction, writing `g ^ (n + 1)` as multiplication composed with
`g ↦ (g ^ n, g)`; the derivative of multiplication at `(1, 1)` is Tau Ceti's
`mfderiv_mul_apply_one`, used as in Tau Ceti's proof of `GroupLieAlgebra.mfderiv_inv_one_apply`.
Negative powers are inverses of positive ones, and the derivative of inversion at `1` is
`GroupLieAlgebra.mfderiv_inv_one_apply`. On a commutative group this gives the integer form of
Tau Ceti's `ContinuousMonoidHom.lieMap_id_pow`, which treats natural powers on left-invariant
derivations.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 7 (Lie groups).
-/

public section

open ContinuousLinearMap
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}

section Group

variable {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

namespace GroupLieAlgebra

/-- Equal maps `G → G` have equal derivatives at `1`, read in the model space `E`. The tangent
spaces at `f 1` and `f' 1` are both `E`, but only by unfolding, so rewriting `f` into `f'` in a
derivative does not typecheck. -/
private theorem mfderiv_one_apply_congr {f f' : G → G} (h : ∀ g, f g = f' g)
    (v : GroupLieAlgebra I G) : (mfderiv I I f 1 v : E) = mfderiv I I f' 1 v := by
  obtain rfl : f = f' := funext h
  rfl

/-- **The derivative of a natural power map at the identity.** The derivative at `1` of
`g ↦ g ^ n` is multiplication by `n` on the tangent Lie algebra. -/
theorem mfderiv_pow_one_apply [ContMDiffMul I 1 G] (n : ℕ) (v : GroupLieAlgebra I G) :
    mfderiv I I (fun g : G ↦ g ^ n) 1 v = n • v := by
  induction n with
  | zero =>
    refine (mfderiv_one_apply_congr (fun g ↦ pow_zero g) v).trans ?_
    rw [mfderiv_const, zero_smul, zero_apply]
  | succ n ih =>
    -- `g ↦ g ^ n * g` is multiplication composed with `g ↦ (g ^ n, g)`.
    have hmul : MDifferentiableAt (I.prod I) I (fun p : G × G ↦ p.1 * p.2)
        ((1 : G) ^ n, id (1 : G)) :=
      (contMDiff_mul I 1).mdifferentiableAt one_ne_zero
    have h := (hmul.hasMFDerivAt.comp (f := fun g : G ↦ (g ^ n, id g)) (1 : G)
      (((contMDiff_pow n).mdifferentiableAt one_ne_zero).hasMFDerivAt.prodMk
        (hasMFDerivAt_id (I := I) (1 : G)))).mfderiv
    -- The derivative of multiplication is known at `(1, 1)` (`mfderiv_mul_apply_one`), which
    -- `(1 ^ n, id 1)` is only propositionally, so the point is generalized first.
    have hadd : ∀ p : G × G, p = (1, 1) → ∀ v w : GroupLieAlgebra I G,
        mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) p (v, w) = v + w := by
      rintro p rfl v w
      exact mfderiv_mul_apply_one v w
    refine (mfderiv_one_apply_congr (fun g ↦ pow_succ g n) v).trans <|
      (congrArg (· v) h).trans <| (hadd ((1 : G) ^ n, id 1) (Prod.ext (one_pow n) rfl)
        (mfderiv I I (fun g : G ↦ g ^ n) 1 v) v).trans ?_
    rw [ih, succ_nsmul]

/-- **The derivative of an integer power map at the identity.** In a Lie group, the derivative at
`1` of `g ↦ g ^ k` is multiplication by `k` on the tangent Lie algebra. -/
theorem mfderiv_zpow_one_apply [LieGroup I 1 G] (k : ℤ) (v : GroupLieAlgebra I G) :
    mfderiv I I (fun g : G ↦ g ^ k) 1 v = k • v := by
  cases k with
  | ofNat n =>
    refine (mfderiv_one_apply_congr (fun g ↦ zpow_natCast g n) v).trans ?_
    rw [Int.ofNat_eq_natCast, natCast_zsmul]
    exact mfderiv_pow_one_apply n v
  | negSucc n =>
    have h := mfderiv_comp_apply_of_eq 1 ((contMDiff_inv I 1).mdifferentiableAt one_ne_zero)
      ((contMDiff_pow (n + 1)).mdifferentiableAt one_ne_zero) (one_pow _) v
    rw [mfderiv_pow_one_apply, mfderiv_inv_one_apply] at h
    refine (mfderiv_one_apply_congr (fun g ↦ zpow_negSucc g n) v).trans ?_
    rw [negSucc_zsmul]
    exact h

end GroupLieAlgebra

end Group

namespace MonoidHom

variable {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I 1 G]

/-- **The differential of `g ↦ g ^ k` on a commutative Lie group.** The differential at the
identity of the homomorphism `zpowGroupHom k : G →* G` is multiplication by `k`. -/
theorem groupLieAlgebraMap_zpowGroupHom (k : ℤ) :
    (zpowGroupHom k : G →* G).groupLieAlgebraMap I I =
      (k : 𝕜) • ContinuousLinearMap.id 𝕜 (GroupLieAlgebra I G) := by
  ext v
  rw [groupLieAlgebraMap_apply, show ⇑(zpowGroupHom k : G →* G) = fun g ↦ g ^ k from
      funext (zpowGroupHom_apply k), GroupLieAlgebra.mfderiv_zpow_one_apply,
    smul_apply, ContinuousLinearMap.id_apply, Int.cast_smul_eq_zsmul]

end MonoidHom

end
