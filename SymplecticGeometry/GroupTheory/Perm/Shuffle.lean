/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.GroupTheory.Perm.Shuffle
import TauCeti.Data.Finset.Card
import SymplecticGeometry.Data.Fin.Finset
import SymplecticGeometry.Data.Finset.Prod
import SymplecticGeometry.Data.Finset.Sort

/-!
# Signs of shuffle permutations

For a set `s` of positions in `Fin n`, Tau Ceti's `Finset.shufflePerm s` lists the positions of
`s` and then those of `sᶜ`, both in increasing order. Read as a `(#s, #sᶜ)`-shuffle, its sign is
the Eilenberg–Zilber sign `(-1) ^ N`, where `N` counts the pairs `b < a` with `a ∈ s` and
`b ∉ s`; this is the sign that Tau Ceti's `SSet.shuffleChain` gives to the lattice path whose
steps in the first factor are the positions of `s`. This file computes how the sign changes when
two adjacent positions, one in `s` and one not, are exchanged, and when a position is inserted.

It also proves the associativity of shuffles and of their signs. A `(p, q)`-shuffle followed by a
`(p + q, r)`-shuffle, and a `(q, r)`-shuffle followed by a `(p, q + r)`-shuffle, both amount to
splitting `Fin (p + q + r)` into three sets of sizes `p`, `q` and `r`; matching the pairs with
the same splitting is the equivalence `Finset.shuffleAssocEquiv`, and the products of the two
signs agree along it. This is the combinatorial content of the associativity of the
Eilenberg–Zilber shuffle map.

## Main results

* `Finset.sign_shufflePerm`: the sign of `s.shufflePerm` as a product over `a ∈ s` of
  `(-1) ^ #{b ∈ sᶜ | b < a}`, from Tau Ceti's `Finset.koszulSign_shufflePerm`.
* `Finset.shufflePerm_map`: for a permutation `e` that is increasing on `s` and on `sᶜ`, the
  shuffle permutation of the image of `s` is `e * s.shufflePerm`.
* `Finset.sign_shufflePerm_map_swap`: exchanging two adjacent positions, exactly one of which is
  in `s`, changes the sign.
* `Finset.sign_shufflePerm_insert_map_succAboveEmb`,
  `Finset.sign_shufflePerm_map_succAboveEmb`: inserting a position `k` into `s`, or into its
  complement, multiplies the sign by `-1` for each position of the other set on the side of `k`
  that it passes.
* `Finset.sign_shufflePerm_map_finCongr`: renaming the positions along `n = m` keeps the sign.
* `Finset.sign_shufflePerm_eq_neg_one_pow`: the sign of `s.shufflePerm` is `(-1) ^ N`, where
  `N` counts the pairs `(a, b) ∈ s × sᶜ` with `b < a`.
* `Finset.sign_shufflePerm_compl_mul_sign_shufflePerm`: the signs of the shuffle permutations of
  `s` and of `sᶜ` differ by `(-1) ^ (#s * #sᶜ)`, from Tau Ceti's
  `Finset.koszulSign_compl_shufflePerm_mul_koszulSign_shufflePerm`.
* `Finset.shuffleCommEquiv`: the equivalence between `(p, q)`- and `(q, p)`-shuffles that takes
  a set of positions to its complement; `Finset.sign_shufflePerm_shuffleCommEquiv`: it
  multiplies the sign by `(-1) ^ (p * q)`.
* `Finset.shuffleAssocEquiv`: the equivalence between pairs of a `(p, q)`- and a
  `(p + q, r)`-shuffle and pairs of a `(q, r)`- and a `(p, q + r)`-shuffle that describe the
  same splitting of `Fin (p + q + r)`; `Finset.shuffleAssocEquiv_snd`,
  `Finset.map_shuffleAssocEquiv_fst` and `Finset.map_compl_shuffleAssocEquiv_fst` give the three
  sets of the splitting, and `Finset.shuffleAssocEquiv_symm_snd` the inverse.
* `Finset.sign_shufflePerm_mul_sign_shufflePerm_shuffleAssocEquiv`: the associativity of the
  shuffle signs.
-/

public section

open Equiv

namespace Finset

variable {n : ℕ}

/-- The sign of the shuffle permutation of `s` is `(-1) ^ N`, where `N` counts the pairs `b < a`
with `a ∈ s` and `b ∉ s`, written as a product over `a ∈ s`. -/
theorem sign_shufflePerm (s : Finset (Fin n)) :
    Perm.sign s.shufflePerm = ∏ a ∈ s, (-1 : ℤˣ) ^ #{b ∈ sᶜ | b < a} := by
  rw [← s.shufflePerm.koszulSign_eq_sign (d := fun _ ↦ (1 : ℤ)) (fun _ ↦ by simp),
    koszulSign_shufflePerm]
  simp

/-- If a permutation `e` is increasing on `s` and on its complement, then the shuffle permutation
of the image of `s` is `e * s.shufflePerm`. -/
theorem shufflePerm_map (s : Finset (Fin n)) {e : Perm (Fin n)} (he : StrictMonoOn e s)
    (he' : StrictMonoOn e (sᶜ : Finset (Fin n))) :
    (s.map e.toEmbedding).shufflePerm = e * s.shufflePerm := by
  have hc : (s.map e.toEmbedding)ᶜ = sᶜ.map e.toEmbedding := by
    ext; simp
  ext k
  rw [Perm.mul_apply]
  by_cases hk : (k : ℕ) < #s
  · rw [shufflePerm_apply_of_lt _ (by rwa [card_map]), shufflePerm_apply_of_lt _ hk,
      orderEmbOfFin_map_of_strictMonoOn (e := e.toEmbedding) he]
    rfl
  · rw [not_lt] at hk
    rw [shufflePerm_apply_of_le _ (by rwa [card_map]), shufflePerm_apply_of_le _ hk]
    have hcast {m : ℕ} (h : #sᶜ = m) (i : Fin m) :
        sᶜ.orderEmbOfFin h i = sᶜ.orderEmbOfFin rfl (Fin.cast h.symm i) := by
      subst h; rfl
    have key (t : Finset (Fin n)) (ht : t = sᶜ.map e.toEmbedding) {m : ℕ} (h : #t = m)
        (i : Fin m) :
        t.orderEmbOfFin h i = e (sᶜ.orderEmbOfFin rfl (Fin.cast (by simp_all) i)) := by
      subst ht
      rw [orderEmbOfFin_map_of_strictMonoOn (e := e.toEmbedding) he' h, hcast]
      rfl
    rw [key _ hc]
    simp [card_map]

/-- Exchanging two adjacent positions `k.castSucc` and `k.succ`, exactly one of which lies in
`s`, changes the sign of the shuffle permutation. -/
theorem sign_shufflePerm_map_swap (s : Finset (Fin (n + 1))) {k : Fin n}
    (hk : k.castSucc ∈ s ↔ k.succ ∉ s) :
    Perm.sign (s.map (swap k.castSucc k.succ).toEmbedding).shufflePerm =
      -Perm.sign s.shufflePerm := by
  rw [shufflePerm_map _ (Fin.strictMonoOn_swap_castSucc_succ fun h ↦ hk.1 h.1 h.2)
    (Fin.strictMonoOn_swap_castSucc_succ fun h ↦ by simp_all), Perm.sign_mul,
    Perm.sign_swap (Fin.castSucc_lt_succ : k.castSucc < k.succ).ne, neg_one_mul]

/-- Inserting the position `k` into `s` multiplies the sign of the shuffle permutation by `-1`
for each position `b < k` of the complement of `s`. -/
theorem sign_shufflePerm_insert_map_succAboveEmb (s : Finset (Fin n)) (k : Fin (n + 1)) :
    Perm.sign (insert k (s.map k.succAboveEmb)).shufflePerm =
      (-1) ^ #{b ∈ sᶜ | b.castSucc < k} * Perm.sign s.shufflePerm := by
  have h : #{b ∈ sᶜ.map k.succAboveEmb | b < k} = #{b ∈ sᶜ | b.castSucc < k} := by
    simp [filter_map, Function.comp_def]
  rw [sign_shufflePerm, sign_shufflePerm, compl_insert_map_succAboveEmb,
    prod_insert (by simp [Fin.succAbove_ne]), h, prod_map]
  simp

/-- Inserting the position `k` into the complement of `s` multiplies the sign of the shuffle
permutation by `-1` for each position `a ≥ k` of `s`. -/
theorem sign_shufflePerm_map_succAboveEmb (s : Finset (Fin n)) (k : Fin (n + 1)) :
    Perm.sign (s.map k.succAboveEmb).shufflePerm =
      (-1) ^ #{a ∈ s | k ≤ a.castSucc} * Perm.sign s.shufflePerm := by
  rw [sign_shufflePerm, sign_shufflePerm, compl_map_succAboveEmb, ← prod_const, prod_filter,
    ← prod_mul_distrib, prod_map]
  refine prod_congr rfl fun a _ ↦ ?_
  rw [Fin.coe_succAboveEmb, filter_insert]
  by_cases h : k ≤ a.castSucc
  · rw [ite_eq_left ((Fin.lt_succAbove_iff_le_castSucc ..).2 h), ite_eq_left h,
      card_insert_of_notMem (by simp [Fin.succAbove_ne]),
      card_filter_lt_succAbove_map_succAboveEmb, pow_succ, mul_comm]
  · rw [ite_eq_right (mt (Fin.lt_succAbove_iff_le_castSucc ..).1 h), ite_eq_right h,
      card_filter_lt_succAbove_map_succAboveEmb, one_mul]

/-- Renaming the positions along an equality `n = m` keeps the sign of the shuffle permutation. -/
theorem sign_shufflePerm_map_finCongr {m : ℕ} (s : Finset (Fin n)) (h : n = m) :
    Perm.sign (s.map (finCongr h).toEmbedding).shufflePerm = Perm.sign s.shufflePerm := by
  subst h
  simp

/-- The sign of the shuffle permutation of `s` is `(-1) ^ N`, where `N` is the number of pairs
`(a, b) ∈ s × sᶜ` with `b < a`. -/
theorem sign_shufflePerm_eq_neg_one_pow (s : Finset (Fin n)) :
    Perm.sign s.shufflePerm = (-1) ^ #{x ∈ s ×ˢ sᶜ | x.2 < x.1} := by
  rw [sign_shufflePerm, prod_pow_eq_pow_sum, card_filter, sum_product]
  congr 1
  exact sum_congr rfl fun a _ ↦ card_filter _ _

/-- **Exchanging the two blocks.** The signs of the shuffle permutations of `s` and of its
complement multiply to `(-1) ^ (#s * #sᶜ)`, the sign of exchanging a block of `#s` positions
with a block of `#sᶜ` positions. -/
theorem sign_shufflePerm_compl_mul_sign_shufflePerm (s : Finset (Fin n)) :
    Perm.sign sᶜ.shufflePerm * Perm.sign s.shufflePerm = (-1) ^ (#s * #sᶜ) := by
  rw [← sᶜ.shufflePerm.koszulSign_eq_sign (d := fun _ ↦ (1 : ℤ)) (fun _ ↦ by simp),
    ← s.shufflePerm.koszulSign_eq_sign (d := fun _ ↦ (1 : ℤ)) (fun _ ↦ by simp),
    koszulSign_compl_shufflePerm_mul_koszulSign_shufflePerm]
  simp [prod_const, ← pow_mul, mul_comm]

section Comm

variable {p q : ℕ}

/-- The **exchange of the two factors of a shuffle**: the equivalence between `(p, q)`-shuffles and
`(q, p)`-shuffles that takes a set `c` of `p` positions of `Fin (p + q)` to its complement,
renamed along `p + q = q + p`. -/
def shuffleCommEquiv (p q : ℕ) :
    {c : Finset (Fin (p + q)) // #c = p} ≃ {c : Finset (Fin (q + p)) // #c = q} where
  toFun c := ⟨c.valᶜ.map (finCongr (Nat.add_comm p q)).toEmbedding,
    (card_map _).trans (card_compl_of_card_eq (by simp) c.property)⟩
  invFun c := ⟨c.valᶜ.map (finCongr (Nat.add_comm q p)).toEmbedding,
    (card_map _).trans (card_compl_of_card_eq (by simp) c.property)⟩
  left_inv c := Subtype.ext (by ext; simp)
  right_inv c := Subtype.ext (by ext; simp)

@[simp]
theorem shuffleCommEquiv_apply_coe (c : {c : Finset (Fin (p + q)) // #c = p}) :
    (shuffleCommEquiv p q c).val = c.valᶜ.map (finCongr (Nat.add_comm p q)).toEmbedding :=
  (rfl)

@[simp]
theorem shuffleCommEquiv_symm (p q : ℕ) : (shuffleCommEquiv p q).symm = shuffleCommEquiv q p :=
  (rfl)

/-- The **graded commutativity of shuffle signs**: exchanging the two factors of a
`(p, q)`-shuffle multiplies the sign of its shuffle permutation by `(-1) ^ (p * q)`. -/
theorem sign_shufflePerm_shuffleCommEquiv (c : {c : Finset (Fin (p + q)) // #c = p}) :
    Perm.sign (shuffleCommEquiv p q c).val.shufflePerm =
      (-1) ^ (p * q) * Perm.sign c.val.shufflePerm := by
  have h := sign_shufflePerm_compl_mul_sign_shufflePerm c.val
  rw [c.property, card_compl_of_card_eq (Fintype.card_fin (p + q)) c.property] at h
  rw [shuffleCommEquiv_apply_coe, sign_shufflePerm_map_finCongr, ← h, mul_assoc,
    Int.units_mul_self, mul_one]

end Comm

section Assoc

variable {p q r : ℕ}

/-- The splittings of `Fin (p + q + r)` into three sets `X`, `Y`, `Z = (X ∪ Y)ᶜ` of sizes `p`,
`q` and `r`, recorded by `(X, Y)`. -/
private abbrev Splitting (p q r : ℕ) :=
  {xy : Finset (Fin (p + q + r)) × Finset (Fin (p + q + r)) //
    Disjoint xy.1 xy.2 ∧ #xy.1 = p ∧ #xy.2 = q}

/-- The splitting of a pair `(c, d)`: `X ∪ Y = d`, and `X` is the image of `c` under the
increasing enumeration of `d`. -/
private def splittingLeft
    (x : {c : Finset (Fin (p + q)) // #c = p} × {d : Finset (Fin (p + q + r)) // #d = p + q}) :
    Splitting p q r :=
  ⟨(x.1.val.map (x.2.val.orderEmbOfFin x.2.property).toEmbedding,
      x.1.valᶜ.map (x.2.val.orderEmbOfFin x.2.property).toEmbedding),
    (disjoint_map _).2 disjoint_compl_right, by simp [x.1.property],
    by simp [card_compl, x.1.property]⟩

private lemma splittingLeft_val
    (x : {c : Finset (Fin (p + q)) // #c = p} × {d : Finset (Fin (p + q + r)) // #d = p + q}) :
    (splittingLeft x).val = (x.1.val.map (x.2.val.orderEmbOfFin x.2.property).toEmbedding,
      x.1.valᶜ.map (x.2.val.orderEmbOfFin x.2.property).toEmbedding) := (rfl)

private lemma union_splittingLeft
    (x : {c : Finset (Fin (p + q)) // #c = p} × {d : Finset (Fin (p + q + r)) // #d = p + q}) :
    (splittingLeft x).val.1 ∪ (splittingLeft x).val.2 = x.2.val := by
  rw [splittingLeft_val, ← map_union, union_compl, map_orderEmbOfFin_univ]

private lemma splittingLeft_injective :
    Function.Injective (splittingLeft (p := p) (q := q) (r := r)) := by
  rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ ⟨⟨c', hc'⟩, ⟨d', hd'⟩⟩ h
  have hdd : d = d' := by
    have h₁ := union_splittingLeft (⟨⟨c, hc⟩, ⟨d, hd⟩⟩ : _ × _)
    rw [h, union_splittingLeft] at h₁
    exact h₁.symm
  subst hdd
  have : c = c' := map_injective _ (congrArg (·.val.1) h)
  subst this
  rfl

/-- The pair `(c, d)` of a splitting: `d = X ∪ Y`, and `c` the positions of `X` in `d`. -/
private noncomputable def splittingLeftInv (s : Splitting p q r) :
    {c : Finset (Fin (p + q)) // #c = p} × {d : Finset (Fin (p + q + r)) // #d = p + q} :=
  have hd : #(s.val.1 ∪ s.val.2) = p + q := by
    rw [card_union_of_disjoint s.property.1, s.property.2.1, s.property.2.2]
  (⟨s.val.1.preimage ((s.val.1 ∪ s.val.2).orderEmbOfFin hd)
      ((s.val.1 ∪ s.val.2).orderEmbOfFin hd).injective.injOn, by
      rw [← card_map ((s.val.1 ∪ s.val.2).orderEmbOfFin hd).toEmbedding,
        map_preimage_orderEmbOfFin hd subset_union_left, s.property.2.1]⟩, ⟨_, hd⟩)

private lemma splittingLeft_splittingLeftInv (s : Splitting p q r) :
    splittingLeft (splittingLeftInv s) = s := by
  obtain ⟨⟨X, Y⟩, hXY, hX, hY⟩ := s
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact map_preimage_orderEmbOfFin _ subset_union_left
  · simp only [splittingLeft_val, splittingLeftInv]
    rw [map_compl_orderEmbOfFin, map_preimage_orderEmbOfFin _ subset_union_left,
      union_sdiff_left, hXY.sdiff_eq_right]

/-- Pairs `(c, d)` with `#c = p` and `#d = p + q` are the splittings of `Fin (p + q + r)`. -/
private noncomputable def leftEquiv :
    {c : Finset (Fin (p + q)) // #c = p} × {d : Finset (Fin (p + q + r)) // #d = p + q} ≃
      Splitting p q r where
  toFun := splittingLeft
  invFun := splittingLeftInv
  left_inv _ := splittingLeft_injective (splittingLeft_splittingLeftInv _)
  right_inv := splittingLeft_splittingLeftInv

/-- The image of a set of positions under the increasing enumeration of `d'ᶜ` is disjoint from
`d'`. -/
private lemma disjoint_map_orderEmbOfFin_compl {d' : Finset (Fin (p + q + r))} (h : #d' = p)
    (c' : Finset (Fin (q + r))) :
    Disjoint d'
      (c'.map (d'ᶜ.orderEmbOfFin (card_compl_of_card_eq (by simp [add_assoc]) h)).toEmbedding) :=
  disjoint_of_subset_right (map_orderEmbOfFin_subset _ c') disjoint_compl_right

/-- Pairs `(c', d')` with `#c' = q` and `#d' = p` are the splittings of `Fin (p + q + r)`:
`X = d'`, and `Y` is the image of `c'` under the increasing enumeration of `d'ᶜ`. -/
private noncomputable def rightEquiv :
    {c' : Finset (Fin (q + r)) // #c' = q} × {d' : Finset (Fin (p + q + r)) // #d' = p} ≃
      Splitting p q r where
  toFun y := ⟨(y.2.val,
      y.1.val.map
        (y.2.valᶜ.orderEmbOfFin
          (card_compl_of_card_eq (by simp [add_assoc]) y.2.property)).toEmbedding),
    disjoint_map_orderEmbOfFin_compl y.2.property _, y.2.property, by simp [y.1.property]⟩
  invFun s := (⟨s.val.2.preimage
      (s.val.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (by simp [add_assoc]) s.property.2.1))
      (s.val.1ᶜ.orderEmbOfFin _).injective.injOn, by
      rw [← card_map (s.val.1ᶜ.orderEmbOfFin
          (card_compl_of_card_eq (by simp [add_assoc]) s.property.2.1)).toEmbedding,
        map_preimage_orderEmbOfFin (card_compl_of_card_eq (by simp [add_assoc]) s.property.2.1)
          (subset_compl_iff_disjoint_left.2 s.property.1), s.property.2.2]⟩,
    ⟨s.val.1, s.property.2.1⟩)
  left_inv y := by
    ext : 2
    · exact preimage_map _ _
    · rfl
  right_inv s := by
    refine Subtype.ext (Prod.ext rfl ?_)
    exact map_preimage_orderEmbOfFin _ (subset_compl_iff_disjoint_left.2 s.property.1)

/-- The sign of `c` and `d` for the splitting of a pair `(c, d)`. -/
private lemma sign_mul_sign_eq_of_splittingLeft
    (x : {c : Finset (Fin (p + q)) // #c = p} × {d : Finset (Fin (p + q + r)) // #d = p + q}) :
    Perm.sign x.1.val.shufflePerm * Perm.sign x.2.val.shufflePerm =
      (-1) ^ (#{z ∈ (splittingLeft x).val.1 ×ˢ (splittingLeft x).val.2 | z.2 < z.1} +
        #{z ∈ (splittingLeft x).val.1 ×ˢ ((splittingLeft x).val.1 ∪ (splittingLeft x).val.2)ᶜ |
          z.2 < z.1} +
        #{z ∈ (splittingLeft x).val.2 ×ˢ ((splittingLeft x).val.1 ∪ (splittingLeft x).val.2)ᶜ |
          z.2 < z.1}) := by
  have hd : #{z ∈ x.2.val ×ˢ x.2.valᶜ | z.2 < z.1} =
      #{z ∈ (splittingLeft x).val.1 ×ˢ ((splittingLeft x).val.1 ∪ (splittingLeft x).val.2)ᶜ |
          z.2 < z.1} +
        #{z ∈ (splittingLeft x).val.2 ×ˢ ((splittingLeft x).val.1 ∪ (splittingLeft x).val.2)ᶜ |
          z.2 < z.1} := by
    rw [← union_splittingLeft x, union_product, filter_union, card_union_of_disjoint
      (disjoint_filter_filter (disjoint_product.2 (.inl (splittingLeft x).property.1))),
      union_splittingLeft]
  rw [sign_shufflePerm_eq_neg_one_pow, sign_shufflePerm_eq_neg_one_pow, hd,
    ← card_filter_map_product_map_lt (x.2.val.orderEmbOfFin x.2.property) x.1.val x.1.valᶜ,
    ← pow_add]
  simp only [splittingLeft_val]
  exact congrArg _ (add_assoc _ _ _).symm

private lemma rightEquiv_apply_val
    (y : {c' : Finset (Fin (q + r)) // #c' = q} × {d' : Finset (Fin (p + q + r)) // #d' = p}) :
    (rightEquiv y).val = (y.2.val,
      y.1.val.map
        (y.2.valᶜ.orderEmbOfFin
          (card_compl_of_card_eq (by simp [add_assoc]) y.2.property)).toEmbedding) :=
  (rfl)

/-- The sign of `c'` and `d'` for the splitting of a pair `(c', d')`. -/
private lemma sign_mul_sign_eq_of_rightEquiv
    (y : {c' : Finset (Fin (q + r)) // #c' = q} × {d' : Finset (Fin (p + q + r)) // #d' = p}) :
    Perm.sign y.1.val.shufflePerm * Perm.sign y.2.val.shufflePerm =
      (-1) ^ (#{z ∈ (rightEquiv y).val.1 ×ˢ (rightEquiv y).val.2 | z.2 < z.1} +
        #{z ∈ (rightEquiv y).val.1 ×ˢ ((rightEquiv y).val.1 ∪ (rightEquiv y).val.2)ᶜ | z.2 < z.1} +
        #{z ∈ (rightEquiv y).val.2 ×ˢ ((rightEquiv y).val.1 ∪ (rightEquiv y).val.2)ᶜ |
          z.2 < z.1}) := by
  obtain ⟨⟨c', hc'⟩, ⟨d', hd'⟩⟩ := y
  set f := d'ᶜ.orderEmbOfFin (card_compl_of_card_eq (n := q + r) (by simp [add_assoc]) hd')
  have hY : (rightEquiv (⟨c', hc'⟩, ⟨d', hd'⟩)).val.2 = c'.map f.toEmbedding := by
    rw [rightEquiv_apply_val]
  have hX : (rightEquiv (⟨c', hc'⟩, ⟨d', hd'⟩)).val.1 = d' := by
    rw [rightEquiv_apply_val]
  have hZ : (d' ∪ c'.map f.toEmbedding)ᶜ = c'ᶜ.map f.toEmbedding := by
    rw [map_compl_orderEmbOfFin, compl_union, sdiff_eq_inter_compl, inter_comm]
  have hc : d'ᶜ = c'.map f.toEmbedding ∪ (d' ∪ c'.map f.toEmbedding)ᶜ := by
    rw [hZ, ← map_union, union_compl, map_orderEmbOfFin_univ]
  rw [hX, hY, hZ, sign_shufflePerm_eq_neg_one_pow, sign_shufflePerm_eq_neg_one_pow, hc, hZ,
    product_union, filter_union, card_union_of_disjoint (disjoint_filter_filter
      (disjoint_product.2 (.inr (disjoint_map _ |>.2 disjoint_compl_right)))),
    ← card_filter_map_product_map_lt f, ← pow_add]
  exact congrArg _ (add_comm _ _)

/-- The **associativity of shuffles**. A pair `(c, d)`, of a `(p, q)`-shuffle `c` and a
`(p + q, r)`-shuffle `d`, and a pair `(c', d')`, of a `(q, r)`-shuffle `c'` and a
`(p, q + r)`-shuffle `d'`, each describe a splitting of `Fin (p + q + r)` into three sets `X`,
`Y`, `Z` of sizes `p`, `q` and `r`: for `(c, d)`, `X ∪ Y = d` and `X` is the image of `c` under
the increasing enumeration of `d`; for `(c', d')`, `X = d'` and `Y` is the image of `c'` under
the increasing enumeration of `d'ᶜ`. This is the equivalence that matches the pairs with the
same splitting. -/
noncomputable def shuffleAssocEquiv (p q r : ℕ) :
    {c : Finset (Fin (p + q)) // #c = p} × {d : Finset (Fin (p + q + r)) // #d = p + q} ≃
      {c' : Finset (Fin (q + r)) // #c' = q} × {d' : Finset (Fin (p + q + r)) // #d' = p} :=
  leftEquiv.trans rightEquiv.symm

private lemma rightEquiv_shuffleAssocEquiv
    (x : {c : Finset (Fin (p + q)) // #c = p} × {d : Finset (Fin (p + q + r)) // #d = p + q}) :
    rightEquiv (shuffleAssocEquiv p q r x) = splittingLeft x :=
  rightEquiv.apply_symm_apply _

/-- The set `X` of the splitting of a pair `(c, d)`: the image of `c` under the increasing
enumeration of `d` is `d'`. -/
@[simp]
theorem shuffleAssocEquiv_snd
    (x : {c : Finset (Fin (p + q)) // #c = p} × {d : Finset (Fin (p + q + r)) // #d = p + q}) :
    (shuffleAssocEquiv p q r x).2.val =
      x.1.val.map (x.2.val.orderEmbOfFin x.2.property).toEmbedding := by
  simpa only [rightEquiv_apply_val, splittingLeft_val] using
    congrArg (·.val.1) (rightEquiv_shuffleAssocEquiv x)

/-- The set `Y` of the splitting of a pair `(c, d)`: the image of `c'` under the increasing
enumeration of `d'ᶜ` is the image of `cᶜ` under the increasing enumeration of `d`. -/
theorem map_shuffleAssocEquiv_fst
    (x : {c : Finset (Fin (p + q)) // #c = p} × {d : Finset (Fin (p + q + r)) // #d = p + q})
    (h : #(shuffleAssocEquiv p q r x).2.valᶜ = q + r) :
    (shuffleAssocEquiv p q r x).1.val.map
        ((shuffleAssocEquiv p q r x).2.valᶜ.orderEmbOfFin h).toEmbedding =
      x.1.valᶜ.map (x.2.val.orderEmbOfFin x.2.property).toEmbedding := by
  simpa only [rightEquiv_apply_val, splittingLeft_val] using
    congrArg (·.val.2) (rightEquiv_shuffleAssocEquiv x)

/-- The set `Z` of the splitting of a pair `(c, d)`: the image of `c'ᶜ` under the increasing
enumeration of `d'ᶜ` is `dᶜ`. -/
theorem map_compl_shuffleAssocEquiv_fst
    (x : {c : Finset (Fin (p + q)) // #c = p} × {d : Finset (Fin (p + q + r)) // #d = p + q})
    (h : #(shuffleAssocEquiv p q r x).2.valᶜ = q + r) :
    (shuffleAssocEquiv p q r x).1.valᶜ.map
        ((shuffleAssocEquiv p q r x).2.valᶜ.orderEmbOfFin h).toEmbedding =
      x.2.valᶜ := by
  have hX := map_orderEmbOfFin_subset x.2.property x.1.val
  rw [map_compl_orderEmbOfFin, map_shuffleAssocEquiv_fst, shuffleAssocEquiv_snd,
    map_compl_orderEmbOfFin]
  ext a
  have := @hX a
  simp only [mem_sdiff, mem_compl] at this ⊢
  tauto

/-- The pair `(c, d)` of a pair `(c', d')`: `d` is the union of `d'` and the image of `c'` under
the increasing enumeration of `d'ᶜ`. -/
theorem shuffleAssocEquiv_symm_snd
    (y : {c' : Finset (Fin (q + r)) // #c' = q} × {d' : Finset (Fin (p + q + r)) // #d' = p})
    (h : #y.2.valᶜ = q + r) :
    ((shuffleAssocEquiv p q r).symm y).2.val =
      y.2.val ∪ y.1.val.map (y.2.valᶜ.orderEmbOfFin h).toEmbedding := by
  obtain ⟨y, rfl⟩ := (shuffleAssocEquiv p q r).surjective y
  rw [Equiv.symm_apply_apply, map_shuffleAssocEquiv_fst, shuffleAssocEquiv_snd, ← map_union,
    union_compl, map_orderEmbOfFin_univ]

/-- The **associativity of shuffle signs**: for corresponding pairs `(c, d)` and `(c', d')`
(`Finset.shuffleAssocEquiv`), `sign c' * sign d' = sign c * sign d`. Both are `(-1) ^ N`, where
`N` counts the pairs of positions `b < a` that lie in different sets of the splitting, with `a`
in the earlier of the two sets in the order `X`, `Y`, `Z`. -/
theorem sign_shufflePerm_mul_sign_shufflePerm_shuffleAssocEquiv
    (x : {c : Finset (Fin (p + q)) // #c = p} × {d : Finset (Fin (p + q + r)) // #d = p + q}) :
    Perm.sign (shuffleAssocEquiv p q r x).1.val.shufflePerm *
        Perm.sign (shuffleAssocEquiv p q r x).2.val.shufflePerm =
      Perm.sign x.1.val.shufflePerm * Perm.sign x.2.val.shufflePerm := by
  rw [sign_mul_sign_eq_of_rightEquiv, rightEquiv_shuffleAssocEquiv,
    sign_mul_sign_eq_of_splittingLeft]

end Assoc

end Finset

end
