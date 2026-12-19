/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.LinearMapSign
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# Changing the first component of a map to `K × W`

Let `a.prod n : V → K × W` be a linear map, and let `b : V → K` be another linear form. If some
vector `v` in the kernel of `n` has `a v` and `b v` of the same sign, then `a.prod n` and
`b.prod n` have the same sign `Orientation.linearMapSign` for any orientations of `V` and
`K × W` (`Orientation.linearMapSign_prod_eq_of_mul_pos`). When `a.prod n` is an isomorphism,
`b.prod n` is `a.prod n` followed by an endomorphism of `K × W` that keeps the second component,
whose determinant is `b v / a v`: positive, so that it preserves every orientation. The
determinant is computed as in the proof of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.trajectorySign_flow`, by `LinearMap.det_eq_fst_of_snd_eq`.

This is the linear algebra behind the invariance of the signs of Morse trajectories under a change
of the function that keeps the pseudo-gradient: only the derivative of the function along the
trajectory changes, and it keeps its sign on the velocity.

## Main results

* `Orientation.linearMapSign_prod_eq_of_mul_pos`: the two maps have the same sign.
-/

public section

open Function Module

namespace Orientation

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  {ι : Type*} [Fintype ι] {o : Orientation K V ι} {o' : Orientation K (K × W) ι}
  {a b : V →ₗ[K] K} {n : V →ₗ[K] W} {v : V}

/-- One direction of `Orientation.linearMapSign_prod_eq_of_mul_pos`: if `a.prod n` is bijective,
so is `b.prod n`, with the same sign. -/
private theorem bijective_prod_and_linearMapSign_prod_eq
    (hι : Fintype.card ι = finrank K (K × W)) (h : Bijective (a.prod n)) (hv : n v = 0)
    (hab : 0 < a v * b v) :
    Bijective (b.prod n) ∧ linearMapSign o o' (b.prod n) = linearMapSign o o' (a.prod n) := by
  set A := LinearEquiv.ofBijective (a.prod n) h
  -- `T = (b.prod n) ∘ A⁻¹` keeps the second component.
  set T : (K × W) →ₗ[K] K × W := b.prod n ∘ₗ A.symm.toLinearMap
  have hA : ∀ w, a (A.symm w) = w.1 ∧ n (A.symm w) = w.2 := fun w ↦ by
    have := A.apply_symm_apply w
    rw [LinearEquiv.ofBijective_apply, LinearMap.prod_apply] at this
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have hT2 : ∀ w, (T w).2 = w.2 := fun w ↦ (hA w).2
  -- `v` is a multiple of `u = A⁻¹ (1, 0)`, so `b u > 0`.
  set u := A.symm (1, 0)
  have hvu : v = a v • u := A.injective (by
    rw [map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.ofBijective_apply,
      LinearMap.prod_apply]
    simp [hv])
  have hbu : 0 < b u := by
    have hb : b v = a v * b u := by rw [hvu, map_smul, smul_eq_mul, map_smul, smul_eq_mul,
      (hA (1, 0)).1, mul_one]
    rw [hb, ← mul_assoc] at hab
    exact pos_of_mul_pos_right hab (mul_self_nonneg _)
  have hdet : 0 < LinearMap.det T := by
    rw [LinearMap.det_eq_fst_of_snd_eq T hT2]
    exact hbu
  set TE := T.equivOfDetNeZero hdet.ne'
  have hTE : ∀ w, TE w = T w := fun w ↦ LinearEquiv.ofIsUnitDet_apply _ w
  have hbA : ∀ x, b.prod n x = TE (a.prod n x) := fun x ↦ by
    rw [hTE]
    exact congrArg (b.prod n) (A.symm_apply_apply x).symm
  refine ⟨?_, ?_⟩
  · rw [show ⇑(b.prod n) = TE ∘ a.prod n from funext hbA]
    exact TE.bijective.comp h
  · have hmap := linearMapSign_map_map (o := o) (o' := o') (LinearEquiv.refl K V) TE
      (L := a.prod n) (L' := b.prod n) hbA
    have hTo : Orientation.map ι TE o' = o' := by
      rw [map_eq_iff_det_pos_of_card_eq_finrank o' TE hι]
      convert hdet using 2
      exact LinearMap.ext hTE
    rwa [Orientation.map_refl, hTo] at hmap

/-- **Changing the first component keeps the sign.** Let `a, b : V → K` be linear forms and
`n : V → W` a linear map. If some vector `v` with `n v = 0` has `a v` and `b v` of the same
sign, then `a.prod n` and `b.prod n` have the same sign for orientations `o` of `V` and `o'` of
`K × W`, where `ι` has the dimension of `K × W`: both are `0` unless both are isomorphisms, and
then `b.prod n` is `a.prod n` followed by an endomorphism of `K × W` of positive determinant. -/
theorem linearMapSign_prod_eq_of_mul_pos (hι : Fintype.card ι = finrank K (K × W))
    (hv : n v = 0) (hab : 0 < a v * b v) :
    linearMapSign o o' (a.prod n) = linearMapSign o o' (b.prod n) := by
  by_cases h : Bijective (a.prod n)
  · exact (bijective_prod_and_linearMapSign_prod_eq hι h hv hab).2.symm
  · have h' : ¬Bijective (b.prod n) := fun h' ↦
      h (bijective_prod_and_linearMapSign_prod_eq (o := o) (o' := o') hι h' hv
        (by rwa [mul_comm])).1
    rw [linearMapSign_of_not_bijective h, linearMapSign_of_not_bijective h']

end Orientation

end
