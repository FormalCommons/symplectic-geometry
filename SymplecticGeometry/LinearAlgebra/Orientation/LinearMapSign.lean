/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Determinant
public import SymplecticGeometry.LinearAlgebra.LinearMap.Exact
public import TauCeti.LinearAlgebra.Orientation.LinearMapSign
public import TauCeti.LinearAlgebra.Orientation.ShortExact
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.LinearAlgebra.Orientation.Basis

/-!
# Signs of linear maps: matrices, maps to `K × W`, and short exact sequences

For bases `b` of `V` and `b'` of `W` indexed by the same finite type, the sign
`Orientation.linearMapSign` of a linear map `L : V → W` for the orientations of `b` and `b'` is
the sign of the determinant of the matrix of `L` in these bases
(`Orientation.linearMapSign_orientation_eq_sign_det`). When that determinant is nonzero, `L` is
the equivalence `LinearEquiv.ofIsUnitDet`, which carries `b` to a basis whose determinant in `b'`
is that of the matrix; otherwise `L` is not bijective, by Mathlib's `LinearEquiv.isUnit_det`.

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

In a short exact sequence `0 → U → V → W → 0` with `U = 0`, the map `g : V → W` is an
isomorphism, and the orientation of `U` that orientations of `V` and `W` induce, subspace first
(Tau Ceti's `Orientation.shortExactLeft`), is a sign: it is the positive orientation of the zero
space exactly when `g` has sign `1` for the orientations of `V` and `W`
(`Orientation.shortExactLeft_eq_positiveOrientation_iff`). This is how the orientation of a
zero-dimensional space of trajectories, cut out as a kernel, becomes the sign of a comparison map.

## Main results

* `Orientation.linearMapSign_orientation_eq_sign_det`: the sign of a map for two basis
  orientations is the sign of the determinant of its matrix.
* `Orientation.linearMapSign_prod_eq_of_mul_pos`: `a.prod n` and `b.prod n` have the same sign.
* `Orientation.linearMapSign_units_smul_left`: scaling the source orientation by a unit sign
  scales the sign.
* `Orientation.shortExactLeft_eq_positiveOrientation_iff`,
  `Orientation.shortExactLeft_eq_neg_positiveOrientation_iff`: a zero kernel is oriented by the
  sign of the quotient map.
* `Orientation.shortExact_positiveOrientation_of_finrank_eq_zero`: with a zero kernel, the
  orientation of `V` induced by an orientation `p` of `W` is `p` carried back along `g⁻¹`.
-/

public section

open Function Module

namespace Orientation

section Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The sign of a linear map is the sign of the determinant of its matrix.** For bases `b` of
`V` and `b'` of `W` indexed by the same finite type, the sign of `L : V → W` for the orientations
of `b` and `b'` is the sign of the determinant of the matrix of `L` in the bases `b` and `b'`;
both are `0` when `L` is not bijective. -/
theorem linearMapSign_orientation_eq_sign_det (b : Basis ι K V) (b' : Basis ι K W)
    (L : V →ₗ[K] W) :
    linearMapSign b.orientation b'.orientation L =
      SignType.sign (LinearMap.toMatrix b b' L).det := by
  by_cases h : IsUnit (LinearMap.toMatrix b b' L).det
  · set e := LinearEquiv.ofIsUnitDet h
    have he : ∀ v, e v = L v := fun v ↦ LinearEquiv.ofIsUnitDet_apply h v
    -- `e` carries `b` to a basis whose determinant in `b'` is that of the matrix of `L`.
    have hdet : b'.det (b.map e) = (LinearMap.toMatrix b b' L).det := by
      rw [Basis.det_apply]
      congr 1
      ext i j
      simp [Basis.toMatrix_apply, LinearMap.toMatrix_apply, he]
    rcases h.ne_zero.lt_or_gt with hneg | hpos
    · rw [linearMapSign_eq_of_map_eq e he (u := -1), sign_neg hneg]
      · simp
      · rw [← Basis.orientation_map, (Basis.orientation_eq_neg_iff_det_neg b' _).2
          (hdet ▸ hneg), intCast_units_smul_eq_ite, ite_eq_right (by decide)]
        exact (neg_neg (b.map e).orientation).symm
    · rw [linearMapSign_eq_of_map_eq e he (u := 1), sign_pos hpos]
      · simp
      · rw [← Basis.orientation_map, (Basis.orientation_eq_iff_det_pos b' _).2 (hdet ▸ hpos)]
        simp
  · have hb : ¬Bijective L := fun hb ↦
      h (LinearEquiv.isUnit_det (LinearEquiv.ofBijective L hb) b b')
    rw [linearMapSign_of_not_bijective hb, not_not.1 (mt isUnit_iff_ne_zero.2 h), sign_zero,
      SignType.coe_zero]

end Matrix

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

section UnitsSmul

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {ι : Type*}
  [Fintype ι] {o : Orientation R V ι} {o' : Orientation R W ι} {L : V →ₗ[R] W}

/-- **Scaling the source orientation by a unit sign scales the sign**, when the index type has the
dimension of the target. This is the counterpart for the source of Tau Ceti's
`Orientation.linearMapSign_units_smul_right`. -/
theorem linearMapSign_units_smul_left (hι : Fintype.card ι = finrank R W) (u : ℤˣ) :
    linearMapSign (Units.map (Int.castRingHom R).toMonoidHom u • o) o' L =
      u * linearMapSign o o' L := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [Module.Ray.neg_units_smul, linearMapSign_neg_left hι]

end UnitsSmul

section ShortExact

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {U V W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] [FiniteDimensional K U] [FiniteDimensional K W]
  {f : U →ₗ[K] V} {g : V →ₗ[K] W} {c : ℕ}
  (hf : Injective f) (hfg : Exact f g) (hg : Surjective g) (ha : finrank K U = 0)
  (hc : finrank K W = c)

/-- With a zero kernel, the orientation of `V` induced by the positive orientation of `U` and an
orientation `p` of `W` is the one that `g` carries to `p`. -/
theorem shortExact_positiveOrientation_of_finrank_eq_zero (p : Orientation K W (Fin c)) :
    shortExact hf hfg hg positiveOrientation p ha hc =
      (reindex K V (finCongr (zero_add c))).symm
        ((Orientation.map (Fin c)
          (LinearEquiv.ofBijective g
            ⟨haveI := finrank_zero_iff.1 ha; LinearMap.injective_of_exact_of_subsingleton hfg,
              hg⟩)).symm p) := by
  have : Subsingleton U := finrank_zero_iff.1 ha
  set φ := LinearEquiv.ofBijective g ⟨LinearMap.injective_of_exact_of_subsingleton hfg, hg⟩
  set e := finBasisOfFinrankEq K W hc
  have he : shortExact hf hfg hg positiveOrientation e.orientation ha hc =
      (reindex K V (finCongr (zero_add c))).symm
        ((Orientation.map (Fin c) φ).symm e.orientation) := by
    set b := finBasisOfFinrankEq K U ha
    set B := (e.map φ.symm).reindex (finCongr (zero_add c)).symm
    rw [← Basis.orientation_isEmpty b,
      shortExact_basis_orientation hf hfg hg ha hc b e B (fun i ↦ i.elim0) fun j ↦ ?_]
    · rw [Basis.orientation_reindex, Basis.orientation_map, reindex_symm, map_symm]
    · simpa [B] using LinearEquiv.apply_ofBijective_symm_apply g (e j)
  rcases e.orientation_eq_or_eq_neg p with rfl | rfl
  · exact he
  · rw [shortExact_neg_right, he, map_symm, Orientation.map_neg, reindex_symm,
      Orientation.reindex_neg]

/-- **A zero kernel is positively oriented exactly when the quotient map has sign `1`.** In a short
exact sequence `0 → U → V → W → 0` with `U = 0`, the orientation of `U` induced by orientations
`ov` of `V` and `p` of `W` (`Orientation.shortExactLeft`) is the positive one exactly when the
sign `Orientation.linearMapSign` of `g` for `ov` and `p` is `1`. -/
theorem shortExactLeft_eq_positiveOrientation_iff (ov : Orientation K V (Fin (0 + c)))
    (p : Orientation K W (Fin c)) :
    shortExactLeft hf hfg hg ha hc ov p = positiveOrientation ↔
      linearMapSign (reindex K V (finCongr (zero_add c)) ov) p g = 1 := by
  have : Subsingleton U := finrank_zero_iff.1 ha
  rw [shortExactLeft_eq_iff, shortExact_positiveOrientation_of_finrank_eq_zero,
    linearMapSign_of_bijective ⟨LinearMap.injective_of_exact_of_subsingleton hfg, hg⟩,
    Equiv.symm_apply_eq, Equiv.symm_apply_eq, eq_comm]
  split_ifs with h <;> simp [h]

/-- **A zero kernel is negatively oriented exactly when the quotient map has sign `-1`.** In a
short exact sequence `0 → U → V → W → 0` with `U = 0`, the orientation of `U` induced by
orientations `ov` of `V` and `p` of `W` (`Orientation.shortExactLeft`) is the negative of the
positive one exactly when the sign `Orientation.linearMapSign` of `g` for `ov` and `p` is `-1`. -/
theorem shortExactLeft_eq_neg_positiveOrientation_iff (ov : Orientation K V (Fin (0 + c)))
    (p : Orientation K W (Fin c)) :
    shortExactLeft hf hfg hg ha hc ov p = -positiveOrientation ↔
      linearMapSign (reindex K V (finCongr (zero_add c)) ov) p g = -1 := by
  have h := shortExactLeft_eq_positiveOrientation_iff hf hfg hg ha hc (-ov) p
  rwa [shortExactLeft_neg_left, neg_eq_iff_eq_neg (G := Orientation K U (Fin 0)),
    Orientation.reindex_neg,
    linearMapSign_neg_left (by simp [hc]), neg_eq_iff_eq_neg] at h

end ShortExact

end Orientation

end
