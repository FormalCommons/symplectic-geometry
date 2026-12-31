/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.LinearMapSign
public import TauCeti.LinearAlgebra.Orientation.Prod
public import TauCeti.LinearAlgebra.Orientation.ShortExact
import Mathlib.LinearAlgebra.Determinant
import SymplecticGeometry.LinearAlgebra.Orientation.Basis
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.LinearAlgebra.Basis.Exact
import TauCeti.LinearAlgebra.Basis.Fin
import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.LinearAlgebra.Orientation.Basis

/-!
# The oriented intersection line of two transverse subspaces

Let `U` and `S` be subspaces of a finite-dimensional space `V` over a linearly ordered field `K`,
with `dim U = 1 + k`, `dim V ⧸ S = k` and `dim S = c`, so that `dim V = c + k`. Given
orientations `oU` of `U`, `oQ` of `V ⧸ S` and `oM` of `V`, a linear form `φ` on `U`, and a vector
`w ∈ U ∩ S` with `0 < φ w`, there are two signs:

* the sign (`Orientation.linearMapSign`) of `v ↦ (φ v, [v])` from `U`, oriented by `oU`, to
  `K × V ⧸ S`, oriented by the standard orientation of `K` followed by `oQ`
  (`Orientation.prod`);
* when `U` and `S` span `V`, the sign of `t ↦ t • (w, -w)` from `K` to the kernel of the sum map
  `U × S → V`, `(a, b) ↦ a + b`, where `S` is oriented so that `oM` is the subspace-first
  orientation (Tau Ceti's `Orientation.shortExact`) of `0 → S → V → V ⧸ S → 0` with `oQ`, and the
  kernel so that the product orientation of `U × S` is the subspace-first orientation of
  `0 → ker → U × S → V → 0` with `oM` (Tau Ceti's `Orientation.shortExactLeft`, twice).

The second is `(-1) ^ (k * c)` times the first
(`Orientation.linearMapSign_toSpanSingleton_shortExactLeft_eq_neg_one_pow_mul`). Where `U` and
`S` do not span `V`, the map `v ↦ (φ v, [v])` is not onto
(`Orientation.surjective_coprod_subtype_of_surjective_prod`), so that its sign is `0`
(`Orientation.linearMapSign_prod_mkQ_comp_subtype_of_not_surjective`).

These are the signs of a rigid trajectory of a negative gradient flow at a point `z`, for
`U = T_z W^u(p)`, `S = T_z W^s(q)`, `φ = -df_z` and `w = -∇f z`: the first is Weber's
characteristic sign [Weber2006, Definition 4.2], the second the sign that [Mescher2016,
Appendix A.1] uses. The statement is written so that the definitions
`SymplecticGeometry.weberSign` and `SymplecticGeometry.mescherSign` match it after unfolding.

## Main results

* `Orientation.linearMapSign_toSpanSingleton_shortExactLeft_eq_neg_one_pow_mul`: Mescher's sign
  is `(-1) ^ (k * c)` times Weber's.
* `Orientation.surjective_coprod_subtype_of_surjective_prod`: if Weber's map is onto, then `U`
  and `S` span `V`.
* `Orientation.linearMapSign_prod_mkQ_comp_subtype_of_not_surjective`: where `U` and `S` do not
  span `V`, Weber's sign is `0`.
* `Module.Basis.orientation_eq_neg_one_pow_smul_reindex_prod`: the step of the proof that
  compares a basis of `U × S` adapted to the kernel with the product basis.

## Implementation notes

The proof computes both signs in bases. Lift a basis of `V ⧸ S` to vectors `uⱼ` of `U` with
`φ uⱼ = 0`; then `(w, u)` is a basis of `U` that Weber's map sends to a positive basis of
`K × V ⧸ S`. Extend `w` to a basis `(w, s)` of `S`; then `(w, s, u)` is a basis of `V`
(Tau Ceti's `Module.Basis.ofExactLift`), and `(w, -w)`, `(0, w)`, `(0, s)`, `(u, 0)` a basis of
`U × S` whose orientation is the subspace-first one (Tau Ceti's
`Orientation.shortExact_basis_orientation`). Subtracting `(0, w)` from its first vector, which
keeps the determinant, and moving the `k` vectors `(u, 0)` past the `c` vectors of `S` gives the
product basis, at the cost of `(-1) ^ (k * c)`. The sign of that block move is computed as in the
proof of Tau Ceti's `Orientation.map_prodComm_prod`, by `TauCeti.sign_finAddFlip_trans_finCongr`.
As in the proof of Tau Ceti's `Orientation.transverse_shortExact`, the general case reduces to
the orientations of these bases, since both signs change in the same way when one of `oU`, `oQ`
reverses, and Mescher's sign does not change when `oM` does.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], Definition 4.2.
* [S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures on Morse cochain
  complexes*, arXiv:1611.07916][Mescher2016], Appendix A.1.
-/


public section

open Module

namespace Module.Basis

/-- Let `BU` be a basis of `E` whose first vector is `a`, followed by `k` vectors `uⱼ`, and `BS`
a basis of `F` whose first vector is `b`, followed by `c` vectors `sᵢ`. A basis of `E × F` made
of `(a, -b)`, then `(0, b)`, the `(0, sᵢ)` and the `(uⱼ, 0)`, has as orientation
`(-1) ^ ((c + 1) * k)` times the product of the orientations of `BU` and `BS`: subtracting
`(0, b)` from `(a, -b)` does not change the orientation, and the `k` vectors `(uⱼ, 0)` are then
moved past the `c + 1` vectors of `F`. -/
theorem orientation_eq_neg_one_pow_smul_reindex_prod {K E F : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K F] {c k : ℕ} (hE : finrank K E = 1 + k)
    (hF : finrank K F = c + 1) (BU : Basis (Fin (1 + k)) K E)
    (BS : Basis (Fin (c + 1)) K F) (BX : Basis (Fin (1 + (c + 1 + k))) K (E × F))
    (hidx : 1 + k + (c + 1) = 1 + (c + 1 + k)) {a : E} {b : F} (ha : BU (Fin.castAdd k 0) = a)
    (hb : BS 0 = b) (hX₀ : BX (Fin.castAdd _ 0) = (a, -b))
    (hX₁ : ∀ i, BX (Fin.natAdd 1 (Fin.castAdd k i)) = (0, BS i))
    (hX₂ : ∀ j, BX (Fin.natAdd 1 (Fin.natAdd (c + 1) j)) = (BU (Fin.natAdd 1 j), 0)) :
    BX.orientation = (-1 : Kˣ) ^ ((c + 1) * k) •
      Orientation.reindex K (E × F) (finCongr hidx) (BU.orientation.prod BS.orientation hE hF) := by
  -- The product basis `P` and its reordering `Q = ((a, 0), (0, b), (0, sᵢ), (uⱼ, 0))`.
  set P := ((BU.prod BS).reindex finSumFinEquiv).reindex (finCongr hidx)
  set ρ : Equiv.Perm (Fin (1 + (c + 1 + k))) := (finSumFinEquiv.symm.trans
    (Equiv.sumCongr (Equiv.refl (Fin 1)) (finAddFlip.trans (finCongr (add_comm k (c + 1)))))).trans
    finSumFinEquiv
  have hρ : Equiv.Perm.sign ρ = (-1) ^ ((c + 1) * k) := by
    rw [Equiv.Perm.sign_symm_trans_trans, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, one_mul,
      TauCeti.sign_finAddFlip_trans_finCongr]
  set Q := P.reindex ρ.symm
  have hQρ : ∀ i, Q i = P (ρ i) := fun i ↦ by simp [Q]
  have hP₁ : ∀ a, P (Fin.cast hidx (Fin.castAdd (c + 1) a)) = (BU a, 0) := fun a ↦ by
    simp [P, Basis.prod_apply]
  have hP₂ : ∀ i, P (Fin.cast hidx (Fin.natAdd (1 + k) i)) = (0, BS i) := fun i ↦ by
    simp [P, Basis.prod_apply]
  have hQ₀ : Q (Fin.castAdd _ 0) = (a, 0) := by
    rw [hQρ, show ρ (Fin.castAdd _ 0) = Fin.cast hidx (Fin.castAdd (c + 1) (Fin.castAdd k 0)) from
      Fin.ext (by simp [ρ]), hP₁, ha]
  have hQ₁ : ∀ i, Q (Fin.natAdd 1 (Fin.castAdd k i)) = (0, BS i) := fun i ↦ by
    rw [hQρ, show ρ (Fin.natAdd 1 (Fin.castAdd k i)) = Fin.cast hidx (Fin.natAdd (1 + k) i) from
      Fin.ext (by simp [ρ]; omega), hP₂]
  have hQ₂ : ∀ j, Q (Fin.natAdd 1 (Fin.natAdd (c + 1) j)) = (BU (Fin.natAdd 1 j), 0) := fun j ↦ by
    rw [hQρ, show ρ (Fin.natAdd 1 (Fin.natAdd (c + 1) j)) =
        Fin.cast hidx (Fin.castAdd (c + 1) (Fin.natAdd 1 j)) from Fin.ext (by simp [ρ]), hP₁]
  -- `BX` is `Q` with its first vector `(a, 0)` replaced by `(a, 0) - (0, b)`.
  have hXQ : ⇑BX = Function.update ⇑Q (Fin.castAdd _ 0)
      (Q (Fin.castAdd _ 0) - Q (Fin.natAdd 1 (Fin.castAdd k 0))) := by
    funext i
    refine Fin.addCases (fun a ↦ ?_) (fun l ↦ ?_) i
    · rw [Fin.fin_one_eq_zero a, Function.update_self, hQ₀, hQ₁, hX₀, hb]
      simp
    · rw [Function.update_of_ne (Fin.ext_iff.not.2 (by simp))]
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l
      · rw [hQ₁, hX₁]
      · rw [hQ₂, hX₂]
  have hne : (Fin.castAdd (c + 1 + k) (0 : Fin 1)) ≠ Fin.natAdd 1 (Fin.castAdd k 0) := fun h ↦ by
    simp [Fin.ext_iff] at h
  have hdet : Q.det BX = 1 := by
    rw [hXQ, AlternatingMap.map_update_sub, Function.update_eq_self, Basis.det_self,
      AlternatingMap.map_update_self Q.det _ hne, sub_zero]
  rw [← (Basis.orientation_eq_iff_det_pos _ _).2 (by rw [hdet]; exact one_pos),
    Basis.orientation_reindex, Orientation.reindex_perm, Equiv.Perm.sign_symm, hρ,
    Orientation.prod_basis_orientation,
    Basis.orientation_reindex]
  simp

end Module.Basis

namespace Orientation

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] {U S : Submodule K V}

omit [LinearOrder K] [IsStrictOrderedRing K] [FiniteDimensional K V] in
/-- If the map `v ↦ (φ v, [v])` from `U` to `K × V ⧸ S` is onto, then `U` and `S` span `V`:
the sum map `U × S → V`, `(a, b) ↦ a + b`, is onto. -/
theorem surjective_coprod_subtype_of_surjective_prod {φ : U →ₗ[K] K}
    (h : Function.Surjective (φ.prod (S.mkQ ∘ₗ U.subtype))) :
    Function.Surjective (U.subtype.coprod S.subtype) := by
  intro v
  obtain ⟨a, ha⟩ := h (0, S.mkQ v)
  have hs : S.mkQ (a : V) = S.mkQ v := congrArg Prod.snd ha
  have hva : v - a ∈ S := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    exact sub_eq_zero.2 hs.symm
  exact ⟨(a, ⟨v - a, hva⟩), by simp⟩

omit [FiniteDimensional K V] in
/-- Where `U` and `S` do not span `V`, the map `v ↦ (φ v, [v])` from `U` to `K × V ⧸ S` is not
an isomorphism, so that its sign is `0` for any orientations. -/
theorem linearMapSign_prod_mkQ_comp_subtype_of_not_surjective {ι : Type*} {φ : U →ₗ[K] K}
    (o : Orientation K U ι) (o' : Orientation K (K × V ⧸ S) ι)
    (h : ¬Function.Surjective (U.subtype.coprod S.subtype)) :
    linearMapSign o o' (φ.prod (S.mkQ ∘ₗ U.subtype)) = 0 :=
  linearMapSign_of_not_bijective fun hb ↦ h (surjective_coprod_subtype_of_surjective_prod hb.2)

/-- **Mescher's sign through Weber's, for vector spaces.** Let `U` and `S` be subspaces of `V`
that span it, with `dim U = m = 1 + k`, `dim S = c`, `dim V ⧸ S = k` and `dim V = N = c + k`,
oriented by `oU` on `U`, `oQ` on `V ⧸ S` and `oM` on `V`. Orient `S` so that `oM` is the
subspace-first orientation of `0 → S → V → V ⧸ S → 0` with `oQ`, and the line `L` that is the
kernel of the sum map `U × S → V` so that the product orientation of `U × S` is the
subspace-first orientation of `0 → L → U × S → V → 0` with `oM`. Let `φ` be a linear form on `U`
and `x = (w, -w)` a vector of `L` with `0 < φ w`. Then the sign of `t ↦ t • x` from `K`, with its
standard orientation, to `L` is `(-1) ^ (k * c)` times the sign of `v ↦ (φ v, [v])` from `U` to
`K × V ⧸ S`, oriented by the standard orientation of `K` followed by `oQ`. For `U = T_z W^u(p)`,
`S = T_z W^s(q)`, `φ = -df_z` and `w = -∇f z`, these are Mescher's sign [Mescher2016,
Appendix A.1] and Weber's sign [Weber2006, Definition 4.2] of a rigid trajectory. -/
theorem linearMapSign_toSpanSingleton_shortExactLeft_eq_neg_one_pow_mul {m c k N : ℕ}
    (oU : Orientation K U (Fin m)) (oQ : Orientation K (V ⧸ S) (Fin k))
    (oM : Orientation K V (Fin N)) (φ : U →ₗ[K] K)
    (hsum : Function.Surjective (U.subtype.coprod S.subtype))
    (x : LinearMap.ker (U.subtype.coprod S.subtype)) (hx : 0 < φ (x : U × S).1)
    (hU : finrank K U = m) (hS : finrank K S = c) (hQ : finrank K (V ⧸ S) = k)
    (hN : finrank K V = N) (hL : finrank K (LinearMap.ker (U.subtype.coprod S.subtype)) = 1)
    (hm : m = 1 + k) (hn : N = c + k) (hidx : m + c = 1 + N) :
    linearMapSign (Basis.singleton (Fin 1) K).orientation
        (shortExactLeft (Submodule.injective_subtype _) (LinearMap.exact_subtype_ker_map _) hsum
          hL hN
          (reindex K (U × S) (finCongr hidx)
            (oU.prod
              (shortExactLeft (Submodule.injective_subtype S) (LinearMap.exact_subtype_mkQ S)
                (Submodule.mkQ_surjective S) hS hQ (oM.reindex K V (finCongr hn)) oQ) hU hS))
          oM)
        (LinearMap.toSpanSingleton K _ x) =
      (-1) ^ (k * c) *
        linearMapSign (oU.reindex K U (finCongr hm))
          ((Basis.singleton (Fin 1) K).orientation.prod oQ (finrank_self K) hQ)
          (φ.prod (S.mkQ ∘ₗ U.subtype)) := by
  subst hm hn
  set w' : U := (x : U × S).1 with hw'
  set w : V := (w' : V) with hw
  have hx2 : ((x : U × S).2 : V) = -w := by
    have h := x.property
    simp only [LinearMap.mem_ker, LinearMap.coprod_apply, Submodule.subtype_apply] at h
    exact eq_neg_of_add_eq_zero_right h
  have hwS : w ∈ S := by
    have h := ((x : U × S).2).property
    rw [hx2] at h
    simpa using S.neg_mem h
  have hw0 : w ≠ 0 := by
    intro h
    rw [show w' = 0 from Subtype.ext h, map_zero] at hx
    exact lt_irrefl _ hx
  set wS : S := ⟨w, hwS⟩
  have hwS0 : wS ≠ 0 := fun h ↦ hw0 (congrArg Subtype.val h)
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := Nat.exists_eq_add_one_of_ne_zero (by
    rw [← hS]; exact (Module.finrank_pos_iff_exists_ne_zero.2 ⟨wS, hwS0⟩).ne')
  -- The quotient basis and lifts of it in `U` killed by `φ`.
  set bQ := finBasisOfFinrankEq K (V ⧸ S) hQ
  have hsurjQ : ∀ q : V ⧸ S, ∃ a : U, S.mkQ (a : V) = q := by
    intro q
    obtain ⟨v, rfl⟩ := S.mkQ_surjective q
    obtain ⟨⟨a, b⟩, hab⟩ := hsum v
    refine ⟨a, ?_⟩
    rw [← hab, LinearMap.coprod_apply, map_add]
    simp
  choose u₀ hu₀ using fun j ↦ hsurjQ (bQ j)
  set u : Fin k → U := fun j ↦ u₀ j - (φ (u₀ j) / φ w') • w' with hu
  have hφu : ∀ j, φ (u j) = 0 := fun j ↦ by
    simp [hu, div_mul_cancel₀ _ hx.ne']
  have hQu : ∀ j, S.mkQ (u j : V) = bQ j := fun j ↦ by
    simp [hu, ← hw, ← hu₀ j, (Submodule.Quotient.mk_eq_zero S).2 hwS]
  -- Weber's map sends the basis `(w, u)` of `U` to a positive basis of `K × V ⧸ S`.
  set e₁ := (Basis.singleton (Fin 1) K).unitsSMul fun _ ↦ Units.mk0 (φ w') hx.ne'
  have he₁ : e₁.orientation = (Basis.singleton (Fin 1) K).orientation := by
    rw [Basis.orientation_unitsSMul]
    exact Module.Ray.units_smul_of_pos _ (by simpa using hx) _
  set B' : Basis (Fin (1 + k)) K (K × V ⧸ S) := (e₁.prod bQ).reindex finSumFinEquiv
  have hB' : B'.orientation =
      (Basis.singleton (Fin 1) K).orientation.prod bQ.orientation (finrank_self K) hQ := by
    rw [← he₁, prod_basis_orientation]
  set fU : Fin (1 + k) → U := Fin.append (fun _ ↦ w') u with hfU
  have hWf : ∀ i, φ.prod (S.mkQ ∘ₗ U.subtype) (fU i) = B' i := by
    intro i
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
    · simp [hfU, B', e₁, Basis.unitsSMul_apply, ← hw, (Submodule.Quotient.mk_eq_zero S).2 hwS]
    · simp [hfU, B', hφu, hQu]
  have hliU : LinearIndependent K fU :=
    LinearIndependent.of_comp (φ.prod (S.mkQ ∘ₗ U.subtype))
      (by convert B'.linearIndependent; exact funext hWf)
  set BU := basisOfLinearIndependentOfCardEqFinrank' fU hliU (by simp [hU])
  -- A basis `(w, …)` of `S`.
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (K ∙ wS)
  have hC' : finrank K C = c := by
    have h := Submodule.finrank_add_eq_of_isCompl hC
    rw [finrank_span_singleton hwS0, hS] at h
    omega
  have hwC : wS ∉ C := fun h ↦ hwS0
    ((Submodule.disjoint_def.1 hC.disjoint) wS (Submodule.mem_span_singleton_self _) h)
  set BS := Basis.mkFinConsOfNotMem wS (finBasisOfFinrankEq K C hC') hwC hS
  have hBS0 : BS 0 = wS := by simp [BS, Basis.coe_mkFinConsOfNotMem]
  -- The basis of `V` made of the basis of `S` and the lifts `u` of the basis of `V ⧸ S`.
  set BV := (Basis.ofExactLift (Submodule.injective_subtype S) (LinearMap.exact_subtype_mkQ S)
    BS bQ (fun j ↦ (u j : V)) hQu).reindex finSumFinEquiv
  have hBV₁ : ∀ i, BV (Fin.castAdd k i) = BS i := fun i ↦ by
    simp [BV, Basis.ofExactLift_inl]
  have hBV₂ : ∀ j, BV (Fin.natAdd (c + 1) j) = u j := fun j ↦ by
    simp [BV, Basis.ofExactLift_inr]
  -- The basis of `U × S` made of `x` and lifts of `BV`.
  set s : Fin (c + 1 + k) → U × S := Fin.append (fun i ↦ (0, BS i)) (fun j ↦ (u j, 0)) with hs
  have hsF : ∀ l, U.subtype.coprod S.subtype (s l) = BV l := by
    intro l
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l
    · simp [hs, hBV₁]
    · simp [hs, hBV₂]
  have hx0 : x ≠ 0 := by
    intro h
    exact hw0 (by simp [hw, hw', h])
  set BL := FiniteDimensional.basisSingleton (Fin 1) hL x hx0
  set BX := (Basis.ofExactLift (LinearMap.ker (U.subtype.coprod S.subtype)).injective_subtype
    (LinearMap.exact_subtype_ker_map _) BL BV s hsF).reindex finSumFinEquiv
  have hBX : shortExact (LinearMap.ker (U.subtype.coprod S.subtype)).injective_subtype
      (LinearMap.exact_subtype_ker_map _) hsum BL.orientation BV.orientation hL hN =
      BX.orientation :=
    shortExact_basis_orientation _ _ _ _ _ _ _ _ (fun i ↦ by simp [BX, Basis.ofExactLift_inl])
      (fun j ↦ by simp [BX, Basis.ofExactLift_inr, hsF])
  have hXP := Basis.orientation_eq_neg_one_pow_smul_reindex_prod hU hS BU BS BX hidx
    (show BU (Fin.castAdd k 0) = w' by simp [BU, hfU]) hBS0
    (by
      simp only [BX, Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd,
        Basis.ofExactLift_inl, BL, FiniteDimensional.basisSingleton_apply, Submodule.subtype_apply]
      refine Prod.ext rfl (Subtype.ext ?_)
      rw [hx2]
      rfl)
    (fun i ↦ by simp [BX, Basis.ofExactLift_inr, hs])
    (fun j ↦ by simp [BX, Basis.ofExactLift_inr, hs, BU, hfU])
  -- Mescher's sign for the orientations of the bases.
  have hSo : shortExactLeft (Submodule.injective_subtype S) (LinearMap.exact_subtype_mkQ S)
      (Submodule.mkQ_surjective S) hS hQ BV.orientation bQ.orientation = BS.orientation :=
    (shortExactLeft_eq_iff _ _ _ _ _ _ _ _).2
      (shortExact_basis_orientation _ _ _ _ _ _ _ _ hBV₁ fun j ↦ by rw [hBV₂]; exact hQu j)
  have hLo : shortExactLeft (LinearMap.ker (U.subtype.coprod S.subtype)).injective_subtype
      (LinearMap.exact_subtype_ker_map _) hsum hL hN
      (reindex K (U × S) (finCongr hidx) (BU.orientation.prod BS.orientation hU hS))
      BV.orientation = (-1 : Kˣ) ^ ((c + 1) * k) • BL.orientation := by
    rw [shortExactLeft_eq_iff, shortExact_units_smul_left, hBX, hXP, smul_smul, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_smul]
  have hmes : linearMapSign (Basis.singleton (Fin 1) K).orientation
      (shortExactLeft (LinearMap.ker (U.subtype.coprod S.subtype)).injective_subtype
        (LinearMap.exact_subtype_ker_map _) hsum hL hN
        (reindex K (U × S) (finCongr hidx) (BU.orientation.prod BS.orientation hU hS))
        BV.orientation) (LinearMap.toSpanSingleton K _ x) = (-1) ^ ((c + 1) * k) := by
    rw [hLo, linearMapSign_eq_signBasis_mul_signBasis _ _ (Basis.singleton (Fin 1) K) BL
      (fun i ↦ by simp [BL]), signBasis_orientation, one_mul,
      (signBasis_eq_iff_eq_smul (u := (-1) ^ ((c + 1) * k))).2 (by simp)]
    simp
  -- Weber's sign for the orientations of the bases.
  have hweb : linearMapSign BU.orientation
      ((Basis.singleton (Fin 1) K).orientation.prod bQ.orientation (finrank_self K) hQ)
      (φ.prod (S.mkQ ∘ₗ U.subtype)) = 1 := by
    rw [← hB', linearMapSign_eq_signBasis_mul_signBasis _ _ BU B' (fun i ↦ by simp [BU, hWf]),
      signBasis_orientation, signBasis_orientation]
    rfl
  have hι₁ : Fintype.card (Fin 1) = finrank K (LinearMap.ker (U.subtype.coprod S.subtype)) := by
    simp [hL]
  have hι₂ : Fintype.card (Fin (1 + k)) = finrank K (K × V ⧸ S) := by
    simp [finrank_prod, hQ]
  rcases BU.orientation_eq_or_eq_neg oU with rfl | rfl <;>
    rcases bQ.orientation_eq_or_eq_neg oQ with rfl | rfl <;>
    rcases BV.orientation_eq_or_eq_neg oM with rfl | rfl <;>
    simp only [finCongr_refl, reindex_refl, Equiv.refl_apply, Orientation.reindex_neg,
      prod_neg_left, prod_neg_right, shortExactLeft_neg_left, shortExactLeft_neg_right, neg_neg,
      linearMapSign_neg_left hι₂, linearMapSign_neg_right hι₁, linearMapSign_neg_right hι₂, hSo,
      hmes, hweb] <;>
    ring

end Orientation

end
