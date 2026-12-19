/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.StaircaseSum
import SymplecticGeometry.Order.Extension.Linear
import TauCeti.Data.Finset.Sort

/-!
# The signed staircase product of `ℤ`-valued functions on finite sets

For linearly ordered types `α` and `β`, the signed staircase product
`SymplecticGeometry.staircaseProd f g` of `f : Finset α →₀ ℤ` and `g : Finset β →₀ ℤ` is the
`ℤ`-bilinear extension of the signed staircase sum `TauCeti.IntervalDiagram.staircaseSum`: a
set `s` of `α` and a set `t` of `β` are read as sets of the linear extensions
`LinearExtension α` and `LinearExtension β`, their signed staircase sum is a function on the finite
sets of `LinearExtension (α × β)`, and it is carried to the finite sets of `α ×ₗ β`, the vertex
type of `PreAbstractSimplicialComplex.orderedProdLex`, along the bijection
`toLex ∘ TauCeti.ofLinearExtension` on vertices. Read on the faces of complexes, it is the
Eilenberg–Zilber shuffle product of two simplicial chains, with values in the chains of the
staircase product of the complexes.

Every nonempty finite set of the linear extension of a linear order is a flag
(`TauCeti.IntervalDiagram.IsFlag.of_nonempty`). The face operator
`TauCeti.IntervalDiagram.flagFaceSum` commutes with a relabelling of the vertices that keeps the
order on each set in the support (`TauCeti.IntervalDiagram.flagFaceSum_domCongr_finsetCongr`),
since then every face keeps its sign `(-1) ^ #{w ∈ s | w < v}`. On a flag of `α × β` the order of
`LinearExtension (α × β)`, the product order and the lexicographic order agree, so the face
operator commutes with the relabelling to `α ×ₗ β` on functions supported on flags
(`TauCeti.IntervalDiagram.flagFaceSum_domCongr_finsetCongr_toLex`). With these, the boundary
formula of the signed staircase sum,
`TauCeti.IntervalDiagram.flagFaceSum_staircaseSum_eq_sum_add_sum`, gives the boundary formula of
the product by bilinearity.

## Main definitions

* `SymplecticGeometry.staircaseProd`: the signed staircase product, a `ℤ`-bilinear map.

## Main results

* `SymplecticGeometry.staircaseProd_apply`, `SymplecticGeometry.staircaseProd_single_single`:
  the product as a double sum over the supports, and its value on two indicators.
* `TauCeti.IntervalDiagram.flagFaceSum_domCongr_finsetCongr`: the face operator commutes with a
  relabelling of the vertices that is strictly monotone on each set in the support.
* `TauCeti.IntervalDiagram.flagFaceSum_single_eq_sum_fin`: the faces of a set, indexed by the
  position of the removed vertex.
* `SymplecticGeometry.flagFaceSum_staircaseProd`: the boundary formula
  `∂ (f ⊠ g) = ∂ f ⊠ g + (-1) ^ k • (f ⊠ ∂ g)`, with `⊠` the signed staircase product and `∂`
  the face operator, when every set in the support of `f` has `k + 1` elements.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §8.7.2 and Appendix A.7.
-/

public section

noncomputable section

open Finset

namespace TauCeti

namespace IntervalDiagram

/-- In the linear extension of a linear order, every nonempty finite set is a flag. -/
lemma IsFlag.of_nonempty {S : Type*} [LinearOrder S] {s : Finset (LinearExtension S)}
    (hs : s.Nonempty) : IsFlag s :=
  ⟨hs, fun _ _ _ _ ↦ le_total _ _⟩

variable {γ δ : Type*} [LinearOrder γ] [LinearOrder δ]

/-- The face operator commutes with a relabelling `e` of the vertices on functions `x` such that
`e` is strictly monotone on each set in the support of `x`. -/
theorem flagFaceSum_domCongr_finsetCongr (e : γ ≃ δ) {x : Finset γ →₀ ℤ}
    (hx : ∀ s ∈ x.support, StrictMonoOn e s) :
    flagFaceSum (Finsupp.domCongr (Equiv.finsetCongr e) x) =
      Finsupp.domCongr (Equiv.finsetCongr e) (flagFaceSum x) := by
  classical
  have key : ∀ s ∈ x.support, flagFaceSum (Finsupp.single (s.map e.toEmbedding) (1 : ℤ)) =
      Finsupp.domCongr (Equiv.finsetCongr e) (flagFaceSum (Finsupp.single s 1)) := by
    intro s hs
    rcases le_or_gt 2 #s with h2 | h2
    · rw [flagFaceSum_single_of_two_le (by rwa [card_map]), flagFaceSum_single_of_two_le h2,
        one_smul, one_smul, map_sum, sum_map]
      refine sum_congr rfl fun v hv ↦ ?_
      rw [map_zsmul, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
        Equiv.finsetCongr_apply, map_erase, filter_map, card_map]
      congr 3
      exact filter_congr fun w hw ↦ (hx s hs).lt_iff_lt hw hv
    · rw [flagFaceSum_single_of_card_le_one (by rw [card_map]; omega),
        flagFaceSum_single_of_card_le_one (by omega), map_zero]
  conv_lhs => rw [← x.sum_single]
  conv_rhs => rw [← x.sum_single]
  simp only [Finsupp.sum, map_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_single, map_zsmul, map_zsmul, Equiv.finsetCongr_apply, key s hs]

/-- The face operator commutes with the relabelling `toLex ∘ ofLinearExtension` of the vertices
from `LinearExtension (α × β)` to `α ×ₗ β` on functions supported on flags: on a flag the order of
the linear extension, the product order and the lexicographic order agree. -/
theorem flagFaceSum_domCongr_finsetCongr_toLex {α β : Type*} [LinearOrder α] [LinearOrder β]
    {x : Finset (LinearExtension (α × β)) →₀ ℤ} (hx : ∀ s ∈ x.support, IsFlag s) :
    flagFaceSum (Finsupp.domCongr
        (Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex)) x) =
      Finsupp.domCongr (Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex))
        (flagFaceSum x) := by
  refine flagFaceSum_domCongr_finsetCongr _ ?_
  rw [Equiv.coe_trans, coe_linearExtensionEquiv_symm]
  intro s hs a ha b hb hab
  refine Prod.Lex.toLex_strictMono (lt_of_le_of_ne ((hx s hs).le_iff ha hb |>.1 hab.le) ?_)
  exact fun h ↦ hab.ne (ofLinearExtension_injective h)

/-- The face operator commutes with the identification of a linear order with its linear
extension. -/
theorem flagFaceSum_domCongr_finsetCongr_linearExtensionEquiv (x : Finset γ →₀ ℤ) :
    flagFaceSum (Finsupp.domCongr (Equiv.finsetCongr linearExtensionEquiv) x) =
      Finsupp.domCongr (Equiv.finsetCongr linearExtensionEquiv) (flagFaceSum x) :=
  flagFaceSum_domCongr_finsetCongr linearExtensionEquiv fun _ _ ↦ by
    rw [coe_linearExtensionEquiv]
    exact strictMono_toLinearExtension.strictMonoOn _

/-- Each set in the support of a signed staircase sum is a flag. -/
lemma isFlag_of_mem_support_staircaseSum {S T : Type*} [PartialOrder S] [PartialOrder T]
    {σ : Finset (LinearExtension S)} {τ : Finset (LinearExtension T)} (hσ : IsFlag σ)
    (hτ : IsFlag τ) {ρ : Finset (LinearExtension (S × T))}
    (hρ : ρ ∈ (staircaseSum σ τ).support) : IsFlag ρ := by
  classical
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_one.2 hσ.nonempty.card_pos
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_one.2 hτ.nonempty.card_pos
  rw [staircaseSum_eq hp hq] at hρ
  obtain ⟨c, -, hc⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hρ)
  have hc' := Finsupp.support_smul hc
  rw [mem_singleton.1 (Finsupp.support_single_subset hc')]
  exact isFlag_staircaseFlag hσ hτ hp hq c.property

/-- The faces of a set with `p + 1 ≥ 2` elements, indexed by the position of the removed vertex
in increasing order. -/
lemma flagFaceSum_single_eq_sum_fin {s : Finset γ} {p : ℕ} (hs : #s = p + 1) (hp : 1 ≤ p)
    (n : ℤ) :
    flagFaceSum (Finsupp.single s n) =
      n • ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
        Finsupp.single (s.erase (s.orderEmbOfFin hs i)) 1 := by
  have h := sum_map univ (s.orderEmbOfFin hs).toEmbedding fun v ↦
    (-1 : ℤ) ^ #{j ∈ s | j < v} • Finsupp.single (s.erase v) (1 : ℤ)
  rw [map_orderEmbOfFin_univ] at h
  rw [flagFaceSum_single_of_two_le (by omega), h]
  simp only [RelEmbedding.coe_toEmbedding, card_filter_lt_orderEmbOfFin]

end IntervalDiagram

end TauCeti

namespace SymplecticGeometry

open TauCeti TauCeti.IntervalDiagram

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The *signed staircase product* of `f : Finset α →₀ ℤ` and `g : Finset β →₀ ℤ`, for linear
orders `α` and `β`: the `ℤ`-bilinear map that sends the indicators of `s` and `t` to the signed
staircase sum of `s` and `t`, read as sets of `LinearExtension α` and `LinearExtension β`, with its
vertices carried from `LinearExtension (α × β)` to `α ×ₗ β` by `toLex ∘ ofLinearExtension`
(`staircaseProd_single_single`). -/
def staircaseProd :
    (Finset α →₀ ℤ) →ₗ[ℤ] (Finset β →₀ ℤ) →ₗ[ℤ] (Finset (α ×ₗ β) →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun s ↦ Finsupp.linearCombination ℤ fun t ↦
    Finsupp.domCongr (Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex))
      (staircaseSum (Equiv.finsetCongr linearExtensionEquiv s)
        (Equiv.finsetCongr linearExtensionEquiv t))

lemma staircaseProd_def :
    (staircaseProd : (Finset α →₀ ℤ) →ₗ[ℤ] (Finset β →₀ ℤ) →ₗ[ℤ] (Finset (α ×ₗ β) →₀ ℤ)) =
      Finsupp.linearCombination ℤ fun s ↦ Finsupp.linearCombination ℤ fun t ↦
        Finsupp.domCongr (Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex))
          (staircaseSum (Equiv.finsetCongr linearExtensionEquiv s)
            (Equiv.finsetCongr linearExtensionEquiv t)) := (rfl)

/-- The signed staircase product of two indicators. -/
lemma staircaseProd_single_single (s : Finset α) (t : Finset β) (m n : ℤ) :
    staircaseProd (Finsupp.single s m) (Finsupp.single t n) =
      (m * n) • Finsupp.domCongr (Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex))
        (staircaseSum (Equiv.finsetCongr linearExtensionEquiv s)
          (Equiv.finsetCongr linearExtensionEquiv t)) := by
  rw [staircaseProd_def, Finsupp.linearCombination_single, LinearMap.smul_apply,
    Finsupp.linearCombination_single, smul_smul]

/-- The signed staircase product as a double sum over the supports. -/
lemma staircaseProd_apply (f : Finset α →₀ ℤ) (g : Finset β →₀ ℤ) :
    staircaseProd f g = ∑ s ∈ f.support, ∑ t ∈ g.support,
      (f s * g t) • Finsupp.domCongr (Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex))
        (staircaseSum (Equiv.finsetCongr linearExtensionEquiv s)
          (Equiv.finsetCongr linearExtensionEquiv t)) := by
  conv_lhs => rw [← f.sum_single, ← g.sum_single]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply,
    staircaseProd_single_single]
  exact sum_comm

/-- The signed staircase product vanishes on the indicator of the empty set in the first
argument. -/
@[simp]
lemma staircaseProd_single_empty_left (n : ℤ) :
    staircaseProd (Finsupp.single (∅ : Finset α) n) =
      (0 : (Finset β →₀ ℤ) →ₗ[ℤ] (Finset (α ×ₗ β) →₀ ℤ)) := by
  refine Finsupp.lhom_ext fun t m ↦ ?_
  rw [staircaseProd_single_single, Equiv.finsetCongr_apply, map_empty, staircaseSum_empty_left,
    map_zero, smul_zero, LinearMap.zero_apply]

/-- The signed staircase product vanishes on the indicator of the empty set in the second
argument. -/
@[simp]
lemma staircaseProd_single_empty_right (f : Finset α →₀ ℤ) (n : ℤ) :
    staircaseProd f (Finsupp.single (∅ : Finset β) n) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add f f' hf hf' => rw [map_add, LinearMap.add_apply, hf, hf', add_zero]
  | single s m =>
    rw [staircaseProd_single_single, Equiv.finsetCongr_apply (s := ∅), map_empty,
      staircaseSum_empty_right, map_zero, smul_zero]

/-- The signed staircase product is the bilinear extension of the signed staircase sum of finite
sets of the linear extensions, applied to `f` and `g` read in the linear extensions and carried
to `α ×ₗ β`. -/
lemma staircaseProd_eq_linearCombination (f : Finset α →₀ ℤ) (g : Finset β →₀ ℤ) :
    staircaseProd f g =
      Finsupp.linearCombination ℤ (fun σ ↦ Finsupp.linearCombination ℤ (fun τ ↦
        Finsupp.domCongr (Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex))
          (staircaseSum σ τ)) (Finsupp.domCongr (Equiv.finsetCongr linearExtensionEquiv) g))
        (Finsupp.domCongr (Equiv.finsetCongr linearExtensionEquiv) f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp [hf, hf']
  | single s m =>
    rw [staircaseProd_def, Finsupp.linearCombination_single, LinearMap.smul_apply]
    simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      Finsupp.linearCombination_single, Finsupp.linearCombination_equivMapDomain,
      Function.comp_def]

/-- The signed staircase product with the faces of an indicator in the first argument. -/
private lemma staircaseProd_flagFaceSum_single_left {s : Finset α} {p : ℕ} (hs : #s = p + 1)
    (hs' : #(Equiv.finsetCongr linearExtensionEquiv s) = p + 1) (t : Finset β) :
    staircaseProd (flagFaceSum (Finsupp.single s 1)) (Finsupp.single t 1) =
      Finsupp.domCongr (Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex))
        (∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
          staircaseSum ((Equiv.finsetCongr linearExtensionEquiv s).erase
            ((Equiv.finsetCongr linearExtensionEquiv s).orderEmbOfFin hs' i))
            (Equiv.finsetCongr linearExtensionEquiv t)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have he (i : Fin 1) : (Equiv.finsetCongr linearExtensionEquiv s).erase
        ((Equiv.finsetCongr linearExtensionEquiv s).orderEmbOfFin hs' i) = ∅ := by
      rw [← card_eq_zero, card_erase_of_mem (orderEmbOfFin_mem _ _ _), hs']
    rw [flagFaceSum_single_of_card_le_one (by omega), map_zero, LinearMap.zero_apply,
      sum_eq_zero fun i _ ↦ by rw [he, staircaseSum_empty_left, smul_zero], map_zero]
  rw [staircaseProd_eq_linearCombination, ← flagFaceSum_domCongr_finsetCongr_linearExtensionEquiv,
    Finsupp.domCongr_apply _ (Finsupp.single s 1), Finsupp.equivMapDomain_single,
    flagFaceSum_single_eq_sum_fin hs' hp, one_smul]
  simp only [map_sum, map_zsmul]
  simp only [Finsupp.linearCombination_single, one_smul, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_single]

/-- The signed staircase product with the faces of an indicator in the second argument. -/
private lemma staircaseProd_flagFaceSum_single_right (s : Finset α) {t : Finset β} {q : ℕ}
    (ht : #t = q + 1) (ht' : #(Equiv.finsetCongr linearExtensionEquiv t) = q + 1) :
    staircaseProd (Finsupp.single s 1) (flagFaceSum (Finsupp.single t 1)) =
      Finsupp.domCongr (Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex))
        (∑ j : Fin (q + 1), (-1 : ℤ) ^ (j : ℕ) •
          staircaseSum (Equiv.finsetCongr linearExtensionEquiv s)
            ((Equiv.finsetCongr linearExtensionEquiv t).erase
              ((Equiv.finsetCongr linearExtensionEquiv t).orderEmbOfFin ht' j))) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have he (j : Fin 1) : (Equiv.finsetCongr linearExtensionEquiv t).erase
        ((Equiv.finsetCongr linearExtensionEquiv t).orderEmbOfFin ht' j) = ∅ := by
      rw [← card_eq_zero, card_erase_of_mem (orderEmbOfFin_mem _ _ _), ht']
    rw [flagFaceSum_single_of_card_le_one (by omega), map_zero,
      sum_eq_zero fun j _ ↦ by rw [he, staircaseSum_empty_right, smul_zero], map_zero]
  rw [staircaseProd_eq_linearCombination, ← flagFaceSum_domCongr_finsetCongr_linearExtensionEquiv,
    Finsupp.domCongr_apply _ (Finsupp.single t 1), Finsupp.equivMapDomain_single,
    flagFaceSum_single_eq_sum_fin ht' hq, one_smul]
  simp only [map_sum, map_zsmul]
  simp only [Finsupp.linearCombination_single, one_smul, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_single]

/-- The boundary formula on two indicators. -/
private lemma flagFaceSum_staircaseProd_single_single {k : ℕ} {s : Finset α} (hs : #s = k + 1)
    (t : Finset β) :
    flagFaceSum (staircaseProd (Finsupp.single s 1) (Finsupp.single t 1)) =
      staircaseProd (flagFaceSum (Finsupp.single s 1)) (Finsupp.single t 1) +
        (-1 : ℤ) ^ k • staircaseProd (Finsupp.single s 1) (flagFaceSum (Finsupp.single t 1)) := by
  have hs' : #(Equiv.finsetCongr linearExtensionEquiv s) = k + 1 := by
    rw [Equiv.finsetCongr_apply, card_map, hs]
  rcases t.eq_empty_or_nonempty with rfl | ht
  · rw [staircaseProd_single_empty_right, staircaseProd_single_empty_right, map_zero,
      flagFaceSum_single_of_card_le_one (s := (∅ : Finset β)) (by simp), map_zero, smul_zero,
      add_zero]
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_one.2 ht.card_pos
  have ht' : #(Equiv.finsetCongr linearExtensionEquiv t) = q + 1 := by
    rw [Equiv.finsetCongr_apply, card_map, hq]
  have hσ := IsFlag.of_nonempty (card_pos.1 (by omega : 0 < #(Equiv.finsetCongr
    linearExtensionEquiv s)))
  have hτ := IsFlag.of_nonempty (card_pos.1 (by omega : 0 < #(Equiv.finsetCongr
    linearExtensionEquiv t)))
  rw [staircaseProd_single_single, one_mul, one_smul,
    flagFaceSum_domCongr_finsetCongr_toLex fun ρ hρ ↦ isFlag_of_mem_support_staircaseSum hσ hτ hρ,
    flagFaceSum_staircaseSum_eq_sum_add_sum hσ hτ hs' ht', map_add, map_zsmul,
    staircaseProd_flagFaceSum_single_left hs hs', staircaseProd_flagFaceSum_single_right s hq ht']

/-- The boundary formula of the signed staircase product: if every set in the support of `f` has
`k + 1` elements, then `∂ (f ⊠ g) = ∂ f ⊠ g + (-1) ^ k • (f ⊠ ∂ g)`, where `⊠` is
`staircaseProd` and `∂` is the face operator `flagFaceSum`. It is the boundary formula of the
signed staircase sum, `TauCeti.IntervalDiagram.flagFaceSum_staircaseSum_eq_sum_add_sum`,
extended by bilinearity. -/
theorem flagFaceSum_staircaseProd {k : ℕ} {f : Finset α →₀ ℤ}
    (hf : ∀ s ∈ f.support, #s = k + 1) (g : Finset β →₀ ℤ) :
    flagFaceSum (staircaseProd f g) =
      staircaseProd (flagFaceSum f) g + (-1 : ℤ) ^ k • staircaseProd f (flagFaceSum g) := by
  have key (s : Finset α) (hs : #s = k + 1) :
      flagFaceSum ∘ₗ (staircaseProd (Finsupp.single s 1) :
          (Finset β →₀ ℤ) →ₗ[ℤ] (Finset (α ×ₗ β) →₀ ℤ)) =
        staircaseProd (flagFaceSum (Finsupp.single s 1)) +
          (-1 : ℤ) ^ k • staircaseProd (Finsupp.single s 1) ∘ₗ flagFaceSum := by
    refine Finsupp.lhom_ext fun t n ↦ ?_
    rw [← Finsupp.smul_single_one t n]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, map_zsmul]
    rw [flagFaceSum_staircaseProd_single_single hs t, smul_add, smul_comm n]
  conv_lhs => rw [← f.sum_single]
  conv_rhs => rw [← f.sum_single]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [← Finsupp.smul_single_one s (f s)]
  simp only [map_zsmul, LinearMap.smul_apply]
  rw [smul_comm ((-1 : ℤ) ^ k) (f s), ← smul_add, ← LinearMap.comp_apply, key s (hf s hs)]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]

end SymplecticGeometry
