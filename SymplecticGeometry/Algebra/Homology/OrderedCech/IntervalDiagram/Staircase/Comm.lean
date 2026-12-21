/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Staircase.Sum
import SymplecticGeometry.Data.Fin.Count
import SymplecticGeometry.GroupTheory.Perm.Shuffle
import SymplecticGeometry.Order.Extension.Linear

/-!
# Graded commutativity of staircase flags and of the signed staircase sum

Let `σ = {s₀ < ⋯ < sₚ}` and `τ = {t₀ < ⋯ < t_q}` be finite sets of `LinearExtension S` and
`LinearExtension T`. The staircase flag of `σ` and `τ` along a `(p, q)`-shuffle `c` is the lattice
path in `σ × τ` that takes its steps in the first factor at the positions of `c`, and those in the
second factor at the positions of `cᶜ`. Read in `T × S`, through `Equiv.prodComm`, the same path
takes its steps in `T` at the positions of `cᶜ`: it is the staircase flag of `τ` and `σ` along the
`(q, p)`-shuffle `cᶜ`, renamed along `p + q = q + p`. After `k` steps both stand at the vertex
whose coordinates are the two counts `staircaseFst c k` and `staircaseSnd c k`, exchanged; the
count of `cᶜ` before `k` is `staircaseSnd c k` (`TauCeti.IntervalDiagram.staircaseFst_compl`).

The shuffle permutations of `c` and of `cᶜ` differ by the exchange of a block of `p` and a block
of `q` positions, of sign `(-1) ^ (p * q)` (`Finset.sign_shufflePerm_compl_mul_sign_shufflePerm`).
So the signed staircase sum `TauCeti.IntervalDiagram.staircaseSum` is graded commutative: carried
to `T × S`, the signed staircase sum of `σ` and `τ` is `(-1) ^ (p * q)` times that of `τ` and `σ`.
This is the graded commutativity of the Eilenberg–Zilber shuffle product of simplices
[EilenbergZilber1953], in the form used for the triangulation of a product of simplices by
lattice paths in Pardon's construction (§8.7.2, Appendix A.7).

## Main results

* `TauCeti.IntervalDiagram.staircaseVertex_prodComm`: the `k`-th vertex of the
  staircase flag of `σ` and `τ` along `c`, carried to `T × S`, is the `k`-th vertex of the
  staircase flag of `τ` and `σ` along `cᶜ`.
* `TauCeti.IntervalDiagram.finsetCongr_staircaseFlag_prodComm`: the same for the flags.
* `TauCeti.IntervalDiagram.staircaseSum_comm`: the graded commutativity of the signed staircase
  sum.

## References

* [S. Eilenberg and J. A. Zilber, *On products of complexes*][EilenbergZilber1953],
  Amer. J. Math. 75 (1953).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §8.7.2 and Appendix A.7.
-/

public section

noncomputable section

open Finset

universe w₁ w₂

namespace TauCeti

namespace IntervalDiagram

variable {S : Type w₁} {T : Type w₂} [PartialOrder S] [PartialOrder T]
  {σ : Finset (LinearExtension S)} {τ : Finset (LinearExtension T)} {p q : ℕ}

/-- The `k`-th vertex of the staircase flag of `σ` and `τ` along the `(p, q)`-shuffle `c`, carried
to `T × S` along `Equiv.prodComm`, is the `k`-th vertex of the staircase flag of `τ` and `σ` along
the `(q, p)`-shuffle `cᶜ`, renamed along `p + q = q + p`. -/
theorem staircaseVertex_prodComm (hσ : #σ = p + 1) (hτ : #τ = q + 1)
    {c : Finset (Fin (p + q))} (hc : #c = p) (k : Fin (p + q + 1)) :
    (linearExtensionEquiv.symm.trans ((Equiv.prodComm S T).trans linearExtensionEquiv))
        (staircaseVertex hσ hτ hc k) =
      staircaseVertex hτ hσ ((card_map (finCongr (Nat.add_comm p q)).toEmbedding).trans
        (card_compl_of_card_eq hc rfl))
        (Fin.cast (by omega) k) := by
  have hk : k.val ≤ p + q := Nat.lt_succ_iff.1 k.isLt
  have h₁ : staircaseFst (cᶜ.map (finCongr (Nat.add_comm p q)).toEmbedding) k =
      staircaseSnd c k := by
    rw [staircaseFst_map_finCongr, staircaseFst_compl c hk]
  have h₂ : staircaseSnd (cᶜ.map (finCongr (Nat.add_comm p q)).toEmbedding) k =
      staircaseFst c k := by
    rw [staircaseSnd_def, h₁]
    have := staircaseFst_add_staircaseSnd c k
    omega
  apply ofLinearExtension_injective
  simp only [Equiv.trans_apply, coe_linearExtensionEquiv, coe_linearExtensionEquiv_symm,
    ofLinearExtension_toLinearExtension]
  refine Prod.ext ?_ ?_
  · simp only [Equiv.prodComm_apply, Prod.fst_swap, ofLinearExtension_staircaseVertex_snd,
      ofLinearExtension_staircaseVertex_fst, Fin.val_cast]
    simp_rw [h₁]
  · simp only [Equiv.prodComm_apply, Prod.snd_swap, ofLinearExtension_staircaseVertex_snd,
      ofLinearExtension_staircaseVertex_fst, Fin.val_cast]
    simp_rw [h₂]

/-- The **graded commutativity of staircase flags**. The staircase flag of `σ` and `τ` along the
`(p, q)`-shuffle `c`, carried to `T × S` along `Equiv.prodComm`, is the staircase flag of `τ`
and `σ` along the `(q, p)`-shuffle `cᶜ`, renamed along `p + q = q + p`. -/
theorem finsetCongr_staircaseFlag_prodComm (hσ : #σ = p + 1) (hτ : #τ = q + 1)
    {c : Finset (Fin (p + q))} (hc : #c = p) :
    Equiv.finsetCongr
        (linearExtensionEquiv.symm.trans ((Equiv.prodComm S T).trans linearExtensionEquiv))
        (staircaseFlag hσ hτ hc) =
      staircaseFlag hτ hσ ((card_map (finCongr (Nat.add_comm p q)).toEmbedding).trans
        (card_compl_of_card_eq hc rfl)) := by
  ext a
  simp only [Equiv.finsetCongr_apply, mem_map_equiv, mem_staircaseFlag]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨Fin.cast (by omega) k, ?_⟩
    rw [← staircaseVertex_prodComm hσ hτ hc, hk, Equiv.apply_symm_apply]
  · rintro ⟨k, hk⟩
    refine ⟨Fin.cast (by omega) k, ?_⟩
    rw [Equiv.eq_symm_apply, staircaseVertex_prodComm hσ hτ hc, ← hk, Fin.cast_cast,
      Fin.cast_eq_self]

/-- The **graded commutativity of the signed staircase sum**. For finite sets `σ` of
`LinearExtension S` and `τ` of `LinearExtension T` with `p + 1` and `q + 1` elements, the signed
staircase sum of `σ` and `τ`, carried to `T × S` along `Equiv.prodComm`, is `(-1) ^ (p * q)`
times the signed staircase sum of `τ` and `σ`.

Both sides are sums over shuffles (`staircaseSum_eq`), matched by taking complements
(`finsetCongr_staircaseFlag_prodComm`); the signs of the shuffle permutations of a set and of its
complement differ by `(-1) ^ (p * q)` (`Finset.sign_shufflePerm_compl_mul_sign_shufflePerm`). -/
theorem staircaseSum_comm (hσ : #σ = p + 1) (hτ : #τ = q + 1) :
    Finsupp.domCongr (Equiv.finsetCongr
        (linearExtensionEquiv.symm.trans ((Equiv.prodComm S T).trans linearExtensionEquiv)))
        (staircaseSum σ τ) =
      (-1 : ℤ) ^ (p * q) • staircaseSum τ σ := by
  rw [staircaseSum_eq hσ hτ, staircaseSum_eq hτ hσ, map_sum, smul_sum]
  -- Match the `(p, q)`-shuffles with the `(q, p)`-shuffles by taking complements.
  let e : {c : Finset (Fin (p + q)) // #c = p} ≃ {c : Finset (Fin (q + p)) // #c = q} :=
    { toFun c := ⟨c.valᶜ.map (finCongr (Nat.add_comm p q)).toEmbedding,
        (card_map _).trans (card_compl_of_card_eq c.property rfl)⟩
      invFun c := ⟨c.valᶜ.map (finCongr (Nat.add_comm q p)).toEmbedding,
        (card_map _).trans (card_compl_of_card_eq c.property rfl)⟩
      left_inv c := Subtype.ext (by ext; simp)
      right_inv c := Subtype.ext (by ext; simp) }
  refine Fintype.sum_equiv e _ _ fun c ↦ ?_
  simp only [e, Equiv.coe_fn_mk]
  rw [map_zsmul, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
    finsetCongr_staircaseFlag_prodComm, smul_smul]
  congr 1
  have h := sign_shufflePerm_compl_mul_sign_shufflePerm c.val
  rw [← sign_shufflePerm_map_finCongr c.valᶜ (Nat.add_comm p q), c.property,
    card_compl_of_card_eq c.property rfl] at h
  rw [show (-1 : ℤ) ^ (p * q) = (((-1 : ℤˣ) ^ (p * q) : ℤˣ) : ℤ) by simp, ← h,
    ← Units.val_mul, mul_right_comm, Int.units_mul_self, one_mul]

end IntervalDiagram

end TauCeti
