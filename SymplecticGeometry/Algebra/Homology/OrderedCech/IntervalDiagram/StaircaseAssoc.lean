/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Staircase
import SymplecticGeometry.Data.Fin.Count
import SymplecticGeometry.Data.Finset.Sort
import SymplecticGeometry.Order.Extension.Linear

/-!
# Associativity of staircase flags

Let `σ = {s₀ < ⋯ < sₚ}`, `τ = {t₀ < ⋯ < t_q}` and `υ = {u₀ < ⋯ < u_r}` be flags of `S`, `T` and
`U`. A lattice path in the grid `σ × τ × υ` from `(s₀, t₀, u₀)` to `(sₚ, t_q, u_r)` with unit
steps is recorded by the splitting of its `p + q + r` steps into the sets `X`, `Y`, `Z` of steps
taken in `S`, `T` and `U`. It can be built in two ways: first a path in `σ × τ` along a
`(p, q)`-shuffle `c`, and then a path in the staircase flag of `σ` and `τ` times `υ` along a
`(p + q, r)`-shuffle `d`; or first a path in `τ × υ` along a `(q, r)`-shuffle `c'`, and then a
path in `σ` times the staircase flag of `τ` and `υ` along a `(p, q + r)`-shuffle `d'`. When the
pairs `(c, d)` and `(c', d')` describe the same splitting, which is how
`Finset.shuffleAssocEquiv` matches them, both give the same flag of `S × T × U`, up to
`Equiv.prodAssoc`. After `k` steps both paths stand at `(sᵢ, tⱼ, uₗ)`, where `i`, `j` and `l`
count the positions of `X`, `Y` and `Z` before `k`; for the nested counts this is
`Finset.card_filter_val_lt_map_orderEmbOfFin`.

This is the combinatorial step of the associativity of Pardon's product of homotopy colimits,
which is built on the triangulation of a product of simplices by lattice paths (Appendix A.7).

## Main results

* `TauCeti.IntervalDiagram.staircaseVertex_shuffleAssocEquiv`: the `k`-th vertices of the two
  iterated staircase flags agree up to `Equiv.prodAssoc`.
* `TauCeti.IntervalDiagram.finsetCongr_staircaseFlag_shuffleAssocEquiv`: the two iterated
  staircase flags agree up to `Equiv.prodAssoc`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.7.
-/

public section

noncomputable section

open Finset

universe w₁ w₂ w₃

namespace TauCeti

namespace IntervalDiagram

variable {S : Type w₁} {T : Type w₂} {U : Type w₃} [PartialOrder S] [PartialOrder T]
  [PartialOrder U] {σ : Finset (LinearExtension S)} {τ : Finset (LinearExtension T)}
  {υ : Finset (LinearExtension U)} {p q r : ℕ}

/-- The count of the first factor of the image of `a` under the increasing enumeration of `s` is
the count of `a` at the count of `s`. -/
private lemma staircaseFst_map_orderEmbOfFin {n m : ℕ} {s : Finset (Fin n)} (h : #s = m)
    (a : Finset (Fin m)) (k : ℕ) :
    staircaseFst (a.map (s.orderEmbOfFin h).toEmbedding) k = staircaseFst a (staircaseFst s k) :=
  by simpa only [staircaseFst_def] using card_filter_val_lt_map_orderEmbOfFin h a k

/-- The `k`-th vertex of the staircase flag of `staircaseFlag σ τ c` and `υ` along `d`, carried
to `S × (T × U)` along `Equiv.prodAssoc`, is the `k`-th vertex of the staircase flag of `σ` and
`staircaseFlag τ υ c'` along `d'`, for the pair `(c', d') = Finset.shuffleAssocEquiv p q r (c, d)`,
with `d'` renamed along `p + q + r = p + (q + r)`. -/
theorem staircaseVertex_shuffleAssocEquiv (hσ' : IsFlag σ) (hτ' : IsFlag τ) (hυ' : IsFlag υ)
    (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hυ : #υ = r + 1)
    (x : {c : Finset (Fin (p + q)) // #c = p} × {d : Finset (Fin (p + q + r)) // #d = p + q})
    (k : Fin (p + q + r + 1)) :
    (linearExtensionEquiv.symm.trans ((Equiv.prodAssoc S T U).trans linearExtensionEquiv))
        (staircaseVertex (card_staircaseFlag hσ hτ x.1.property) hυ x.2.property k) =
      staircaseVertex hσ (card_staircaseFlag hτ hυ (shuffleAssocEquiv p q r x).1.property)
        ((card_map (finCongr (add_assoc p q r)).toEmbedding).trans
          (shuffleAssocEquiv p q r x).2.property)
        (Fin.cast (by omega) k) := by
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := x
  set y := shuffleAssocEquiv p q r (⟨c, hc⟩, ⟨d, hd⟩) with hy
  obtain ⟨⟨c', hc'⟩, ⟨d', hd'⟩⟩ := y
  have hk : k.val ≤ p + q + r := Nat.lt_succ_iff.1 k.isLt
  have hX : d' = c.map (d.orderEmbOfFin hd).toEmbedding := by
    simpa [← hy] using shuffleAssocEquiv_snd (p := p) (q := q) (r := r) (⟨c, hc⟩, ⟨d, hd⟩)
  have hdc : #d'ᶜ = q + r := by simp [card_compl, hd']; omega
  have hY : c'.map (d'ᶜ.orderEmbOfFin hdc).toEmbedding =
      cᶜ.map (d.orderEmbOfFin hd).toEmbedding := by
    have := map_shuffleAssocEquiv_fst (p := p) (q := q) (r := r) (⟨c, hc⟩, ⟨d, hd⟩)
    simp only [← hy] at this
    exact this hdc
  have hZ : c'ᶜ.map (d'ᶜ.orderEmbOfFin hdc).toEmbedding = dᶜ := by
    have := map_compl_shuffleAssocEquiv_fst (p := p) (q := q) (r := r) (⟨c, hc⟩, ⟨d, hd⟩)
    simp only [← hy] at this
    exact this hdc
  -- The three counts of the splitting, read from `(c, d)` and from `(c', d')`.
  have h₁ : staircaseFst c (staircaseFst d k) = staircaseFst d' k := by
    rw [hX, staircaseFst_map_orderEmbOfFin]
  have hd₁ : staircaseFst d k ≤ p + q := (staircaseFst_le_card d k).trans_eq hd
  have hd'₁ : staircaseFst d'ᶜ k ≤ q + r := (staircaseFst_le_card _ k).trans_eq hdc
  have h₂ : staircaseSnd c (staircaseFst d k) = staircaseFst c' (staircaseSnd d' k) := by
    rw [← staircaseFst_compl c hd₁, ← staircaseFst_compl d' hk,
      ← staircaseFst_map_orderEmbOfFin hdc, hY, staircaseFst_map_orderEmbOfFin hd]
  have h₃ : staircaseSnd d k = staircaseSnd c' (staircaseSnd d' k) := by
    rw [← staircaseFst_compl d hk, ← hZ, staircaseFst_map_orderEmbOfFin,
      staircaseFst_compl c' hd'₁, staircaseFst_compl d' hk]
  apply ofLinearExtension_injective
  simp only [Equiv.trans_apply, coe_linearExtensionEquiv, coe_linearExtensionEquiv_symm,
    ofLinearExtension_toLinearExtension]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Equiv.prodAssoc_apply, ofLinearExtension_staircaseVertex_fst,
      orderEmbOfFin_staircaseFlag hσ' hτ', Fin.val_cast, staircaseFst_map_finCongr]
    simp_rw [h₁]
  · simp only [Equiv.prodAssoc_apply, ofLinearExtension_staircaseVertex_fst,
      ofLinearExtension_staircaseVertex_snd, orderEmbOfFin_staircaseFlag hσ' hτ',
      orderEmbOfFin_staircaseFlag hτ' hυ', Fin.val_cast, staircaseSnd_map_finCongr]
    simp_rw [h₂]
  · simp only [Equiv.prodAssoc_apply, ofLinearExtension_staircaseVertex_snd,
      orderEmbOfFin_staircaseFlag hτ' hυ', Fin.val_cast, staircaseSnd_map_finCongr]
    simp_rw [h₃]

/-- The **associativity of staircase flags**. For flags `σ`, `τ`, `υ` with `p + 1`, `q + 1` and
`r + 1` vertices and a pair `(c, d)` of a `(p, q)`-shuffle and a `(p + q, r)`-shuffle, the
staircase flag of `staircaseFlag σ τ c` and `υ` along `d`, carried to `S × (T × U)` along
`Equiv.prodAssoc`, is the staircase flag of `σ` and `staircaseFlag τ υ c'` along `d'`, for the
pair `(c', d') = Finset.shuffleAssocEquiv p q r (c, d)`, with `d'` renamed along
`p + q + r = p + (q + r)`. -/
theorem finsetCongr_staircaseFlag_shuffleAssocEquiv (hσ' : IsFlag σ) (hτ' : IsFlag τ)
    (hυ' : IsFlag υ) (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hυ : #υ = r + 1)
    (x : {c : Finset (Fin (p + q)) // #c = p} × {d : Finset (Fin (p + q + r)) // #d = p + q}) :
    Equiv.finsetCongr
        (linearExtensionEquiv.symm.trans ((Equiv.prodAssoc S T U).trans linearExtensionEquiv))
        (staircaseFlag (card_staircaseFlag hσ hτ x.1.property) hυ x.2.property) =
      staircaseFlag hσ (card_staircaseFlag hτ hυ (shuffleAssocEquiv p q r x).1.property)
        ((card_map (finCongr (add_assoc p q r)).toEmbedding).trans
          (shuffleAssocEquiv p q r x).2.property) := by
  ext a
  simp only [Equiv.finsetCongr_apply, mem_map_equiv, mem_staircaseFlag]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨Fin.cast (by omega) k, ?_⟩
    rw [← staircaseVertex_shuffleAssocEquiv hσ' hτ' hυ', hk, Equiv.apply_symm_apply]
  · rintro ⟨k, hk⟩
    refine ⟨Fin.cast (by omega) k, ?_⟩
    rw [Equiv.eq_symm_apply, staircaseVertex_shuffleAssocEquiv hσ' hτ' hυ', ← hk,
      Fin.cast_cast, Fin.cast_eq_self]

end IntervalDiagram

end TauCeti
