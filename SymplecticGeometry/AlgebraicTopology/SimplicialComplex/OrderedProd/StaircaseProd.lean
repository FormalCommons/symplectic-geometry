/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Staircase.Sum
public import SymplecticGeometry.Order.Prod.Lex.Basic
import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Staircase.Assoc
import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Staircase.Comm
import SymplecticGeometry.Data.Finset.Sort
import SymplecticGeometry.Data.Finsupp.Basic
import SymplecticGeometry.GroupTheory.Perm.Shuffle
import SymplecticGeometry.Order.Extension.Linear
import SymplecticGeometry.Order.Prod.Chain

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

The boundary formula of the product follows by bilinearity from the boundary formula of the signed
staircase sum, `TauCeti.IntervalDiagram.flagFaceSum_staircaseSum_eq_sum_add_sum`, since the face
operator commutes with the relabellings of the vertices along `linearExtensionEquiv` and along
`toLex ∘ ofLinearExtension`; the latter needs the support to consist of flags
(`TauCeti.IntervalDiagram.flagFaceSum_domCongr_finsetCongr_toLex`,
`TauCeti.IntervalDiagram.isFlag_of_mem_support_staircaseSum`).

## Main definitions

* `SymplecticGeometry.staircaseProdFinset`: the signed staircase product of two finite sets, the
  signed staircase sum of the sets read in the linear extensions, carried to `α ×ₗ β`.
* `SymplecticGeometry.staircaseProd`: the signed staircase product, the `ℤ`-bilinear map that
  extends `staircaseProdFinset`.

## Main results

* `SymplecticGeometry.staircaseProd_apply`, `SymplecticGeometry.staircaseProd_single_single`:
  the product as a double sum over the supports, and its value on two indicators.
* `SymplecticGeometry.flagFaceSum_staircaseProd`: the boundary formula
  `∂ (f ⊠ g) = ∂ f ⊠ g + (-1) ^ k • (f ⊠ ∂ g)`, with `⊠` the signed staircase product and `∂`
  the face operator, when every set in the support of `f` has `k + 1` elements.
* `SymplecticGeometry.isChain_image_ofLex_of_mem_support_staircaseProd`,
  `SymplecticGeometry.exists_image_ofLex_subset_product_of_mem_support_staircaseProd`: the support
  of `f ⊠ g` consists of chains of `α × β` for the coordinatewise order, each lying in a grid
  `s ×ˢ t` of sets `s` and `t` in the supports of `f` and `g` and having `#s + #t - 1` elements.
  Term by term, this is
  `isChain_image_ofLex_and_subset_and_card_of_mem_support_staircaseProdFinset`:
  every set in the support of a signed staircase sum is a staircase flag
  (`TauCeti.IntervalDiagram.exists_eq_staircaseFlag_of_mem_support_staircaseSum`), and
  `TauCeti.IntervalDiagram.isChain_image_ofLinearExtension_staircaseFlag`,
  `TauCeti.IntervalDiagram.image_ofLinearExtension_staircaseFlag_subset` and
  `TauCeti.IntervalDiagram.card_image_ofLinearExtension_staircaseFlag` describe those.
* `SymplecticGeometry.image_fst_snd_eq_of_mem_support_staircaseProdFinset`: a set in the support
  of `staircaseProdFinset s t` projects onto `s` and `t`.
* `SymplecticGeometry.image_fst_snd_mem_support_of_mem_support_staircaseProd`:
  the projections of a set in the support of `f ⊠ g` lie in the supports of `f` and `g`.
* `SymplecticGeometry.staircaseProd_apply_staircaseFlag`: the coefficient of `f ⊠ g` at the
  transported staircase flag of `s` and `t` along the shuffle `c` is
  `f s * g t * sign c.shufflePerm`. A set in the supports of the terms of two pairs `(s, t)` and
  `(s', t')` determines the pair
  (`SymplecticGeometry.eq_and_eq_of_mem_support_staircaseProdFinset`),
  since its projections are `s` and `t` (`IsChain.image_fst_eq_of_card_add_one_eq`), and the
  term of `(s, t)` takes the value `sign c` there
  (`TauCeti.IntervalDiagram.staircaseSum_apply_staircaseFlag`).
* `SymplecticGeometry.staircaseProdFinset_singleton_right`: the product of a nonempty set `s`
  with a single vertex `b` is the indicator of the copy `a ↦ (a, b)` of `s`.
* `SymplecticGeometry.staircaseProd_single_singleton_right`: the product of `f` with the
  indicator of a singleton `{b}` is `f` pushed forward along `a ↦ (a, b)`, when `f` is supported
  on nonempty sets.
* `SymplecticGeometry.staircaseProd_mapDomain_map`: the product commutes with relabelling the
  vertices along strictly increasing embeddings `φ` and `ψ`, the vertices of `α ×ₗ β` being
  relabelled along `(a, b) ↦ (φ a, ψ b)`. Term by term this is
  `SymplecticGeometry.staircaseProdFinset_map`: the increasing enumerations of the relabelled sets
  are those of the sets followed by `φ` and `ψ` (`Finset.orderEmbOfFin_map_of_strictMonoOn`), so
  the staircase flags correspond.
* `SymplecticGeometry.staircaseProd_assoc`: the product is associative, `(f ⊠ g) ⊠ h` pushed
  forward along `Prod.Lex.prodLexAssoc` is `f ⊠ (g ⊠ h)`. On indicators this is the associativity
  of the signed staircase sum, `TauCeti.IntervalDiagram.staircaseSum_assoc`, which reads the
  intermediate flags in `LinearExtension (α × β)` and `LinearExtension (β × γ)`, while the outer
  products read them in `LinearExtension (α ×ₗ β)` and `LinearExtension (β ×ₗ γ)`. The two orders
  agree on flags, so `SymplecticGeometry.staircaseProdFinset_finsetCongr`, the relabelling of
  both arguments of the product, passes from one to the other by the relabelling lemma
  `TauCeti.IntervalDiagram.staircaseSum_finsetCongr`.
* `SymplecticGeometry.staircaseProdFinset_comm`, `SymplecticGeometry.staircaseProd_comm`: the
  graded commutativity `swap (f ⊠ g) = (-1) ^ (k * l) • (g ⊠ f)`, where `swap` exchanges the
  coordinates of `α ×ₗ β`, when the sets in the supports of `f` and `g` have `k + 1` and `l + 1`
  elements. It is the graded commutativity of the signed staircase sum,
  `TauCeti.IntervalDiagram.staircaseSum_comm`, carried to the lexicographic products.

## References

* [S. Eilenberg and J. A. Zilber, *On products of complexes*][EilenbergZilber1953],
  Amer. J. Math. 75 (1953).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §8.7.3 and Appendix A.7.
-/

public section

noncomputable section

open Finset

namespace SymplecticGeometry

open TauCeti TauCeti.IntervalDiagram

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The *signed staircase product of two finite sets* `s` of `α` and `t` of `β`, for linear
orders `α` and `β`: the signed staircase sum of `s` and `t`, read as sets of `LinearExtension α`
and `LinearExtension β`, with its vertices carried from `LinearExtension (α × β)` to `α ×ₗ β` by
`toLex ∘ ofLinearExtension`. It is the value of `staircaseProd` on the indicators of `s` and `t`
(`staircaseProd_single_one_single_one`). -/
def staircaseProdFinset (s : Finset α) (t : Finset β) : Finset (α ×ₗ β) →₀ ℤ :=
  Finsupp.domCongr (Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex))
    (staircaseSum (Equiv.finsetCongr linearExtensionEquiv s)
      (Equiv.finsetCongr linearExtensionEquiv t))

lemma staircaseProdFinset_def (s : Finset α) (t : Finset β) :
    staircaseProdFinset s t =
      Finsupp.domCongr (Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex))
        (staircaseSum (Equiv.finsetCongr linearExtensionEquiv s)
          (Equiv.finsetCongr linearExtensionEquiv t)) := (rfl)

/-- The value of `staircaseProdFinset s t` on a set `ρ` of `α ×ₗ β`: the coefficient, in the
signed staircase sum of `s` and `t` read in the linear extensions, of the set that
`toLex ∘ ofLinearExtension` carries to `ρ`. -/
lemma staircaseProdFinset_apply (s : Finset α) (t : Finset β) (ρ : Finset (α ×ₗ β)) :
    staircaseProdFinset s t ρ =
      staircaseSum (Equiv.finsetCongr linearExtensionEquiv s)
        (Equiv.finsetCongr linearExtensionEquiv t)
        ((Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex)).symm ρ) := by
  rw [staircaseProdFinset_def, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

/-- The signed staircase product of the empty set with a finite set vanishes. -/
@[simp]
lemma staircaseProdFinset_empty_left (t : Finset β) :
    staircaseProdFinset (∅ : Finset α) t = 0 := by
  rw [staircaseProdFinset_def, Equiv.finsetCongr_apply, map_empty, staircaseSum_empty_left,
    map_zero]

/-- The signed staircase product of a finite set with the empty set vanishes. -/
@[simp]
lemma staircaseProdFinset_empty_right (s : Finset α) :
    staircaseProdFinset s (∅ : Finset β) = 0 := by
  rw [staircaseProdFinset_def, Equiv.finsetCongr_apply (s := ∅), map_empty,
    staircaseSum_empty_right, map_zero]

/-- The *signed staircase product* of `f : Finset α →₀ ℤ` and `g : Finset β →₀ ℤ`, for linear
orders `α` and `β`: the `ℤ`-bilinear map that sends the indicators of `s` and `t` to
`staircaseProdFinset s t` (`staircaseProd_single_one_single_one`). -/
def staircaseProd :
    (Finset α →₀ ℤ) →ₗ[ℤ] (Finset β →₀ ℤ) →ₗ[ℤ] (Finset (α ×ₗ β) →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun s ↦ Finsupp.linearCombination ℤ fun t ↦ staircaseProdFinset s t

lemma staircaseProd_def :
    (staircaseProd : (Finset α →₀ ℤ) →ₗ[ℤ] (Finset β →₀ ℤ) →ₗ[ℤ] (Finset (α ×ₗ β) →₀ ℤ)) =
      Finsupp.linearCombination ℤ fun s ↦ Finsupp.linearCombination ℤ fun t ↦
        staircaseProdFinset s t := (rfl)

/-- The signed staircase product of two indicators. -/
lemma staircaseProd_single_single (s : Finset α) (t : Finset β) (m n : ℤ) :
    staircaseProd (Finsupp.single s m) (Finsupp.single t n) =
      (m * n) • staircaseProdFinset s t := by
  rw [staircaseProd_def, Finsupp.linearCombination_single, LinearMap.smul_apply,
    Finsupp.linearCombination_single, smul_smul]

/-- The signed staircase product of the indicators of `s` and `t` is `staircaseProdFinset s t`. -/
lemma staircaseProd_single_one_single_one (s : Finset α) (t : Finset β) :
    staircaseProd (Finsupp.single s 1) (Finsupp.single t 1) = staircaseProdFinset s t := by
  rw [staircaseProd_single_single, one_mul, one_smul]

/-- The signed staircase product as a double sum over the supports. -/
lemma staircaseProd_apply (f : Finset α →₀ ℤ) (g : Finset β →₀ ℤ) :
    staircaseProd f g = ∑ s ∈ f.support, ∑ t ∈ g.support,
      (f s * g t) • staircaseProdFinset s t := by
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
  rw [staircaseProd_single_single, staircaseProdFinset_empty_left, smul_zero, LinearMap.zero_apply]

/-- The signed staircase product vanishes on the indicator of the empty set in the second
argument. -/
@[simp]
lemma staircaseProd_single_empty_right (f : Finset α →₀ ℤ) (n : ℤ) :
    staircaseProd f (Finsupp.single (∅ : Finset β) n) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add f f' hf hf' => rw [map_add, LinearMap.add_apply, hf, hf', add_zero]
  | single s m =>
    rw [staircaseProd_single_single, staircaseProdFinset_empty_right, smul_zero]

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
    simp only [staircaseProdFinset_def, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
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
        ((Equiv.finsetCongr linearExtensionEquiv s).orderEmbOfFin hs' i) = ∅ :=
      card_eq_zero.1 (card_erase_orderEmbOfFin hs' _)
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
        ((Equiv.finsetCongr linearExtensionEquiv t).orderEmbOfFin ht' j) = ∅ :=
      card_eq_zero.1 (card_erase_orderEmbOfFin ht' _)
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
  rw [staircaseProd_single_one_single_one, staircaseProdFinset_def,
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

/-- Each set `ρ` in the support of `staircaseProdFinset s t`, the signed staircase product of
finite sets `s` of `α` and `t` of `β`, is a chain of `α × β` for the coordinatewise order, read
through `ofLex`, lies in the grid `s ×ˢ t`, and has `#s + #t - 1` elements: it is the transport of a
staircase flag (`exists_eq_staircaseFlag_of_mem_support_staircaseSum`). -/
theorem isChain_image_ofLex_and_subset_and_card_of_mem_support_staircaseProdFinset {s : Finset α}
    {t : Finset β} {ρ : Finset (α ×ₗ β)}
    (hρ : ρ ∈ (staircaseProdFinset s t).support) :
    IsChain (· ≤ ·) ((ρ.image ofLex : Finset (α × β)) : Set (α × β)) ∧
      ρ.image ofLex ⊆ s ×ˢ t ∧ #ρ + 1 = #s + #t := by
  rw [Finsupp.mem_support_iff, staircaseProdFinset_apply] at hρ
  set e := Equiv.finsetCongr (linearExtensionEquiv.symm.trans (toLex : α × β ≃ α ×ₗ β))
  set σ := Equiv.finsetCongr linearExtensionEquiv s
  set τ := Equiv.finsetCongr linearExtensionEquiv t
  obtain ⟨ρ, rfl⟩ := e.surjective ρ
  rw [Equiv.symm_apply_apply, ← Finsupp.mem_support_iff] at hρ
  have hσs : σ.image ofLinearExtension = s := by
    simp only [σ, Equiv.finsetCongr_apply, image_ofLinearExtension_map_linearExtensionEquiv]
  have hτt : τ.image ofLinearExtension = t := by
    simp only [τ, Equiv.finsetCongr_apply, image_ofLinearExtension_map_linearExtensionEquiv]
  obtain ⟨hσ0, hτ0⟩ := nonempty_and_nonempty_of_mem_support_staircaseSum hρ
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_one.2 hσ0.card_pos
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_one.2 hτ0.card_pos
  obtain ⟨c, hc, hρc⟩ := exists_eq_staircaseFlag_of_mem_support_staircaseSum hp hq hρ
  have himage : (e ρ).image ofLex = (staircaseFlag hp hq hc).image ofLinearExtension := by
    rw [← hρc]
    simp only [e, image_ofLex_finsetCongr_linearExtensionEquiv_symm_trans_toLex]
  refine ⟨?_, ?_, ?_⟩
  · rw [himage]
    exact isChain_image_ofLinearExtension_staircaseFlag (.of_nonempty hσ0) (.of_nonempty hτ0)
      hp hq hc
  · rw [himage, ← hσs, ← hτt]
    exact image_ofLinearExtension_staircaseFlag_subset hp hq hc
  · rw [← card_image_of_injective (e ρ) ofLex.injective, himage,
      card_image_ofLinearExtension_staircaseFlag, ← card_image_of_injective σ
        ofLinearExtension_injective, ← card_image_of_injective τ ofLinearExtension_injective,
      hσs, hτt]

/-- Each set in the support of the signed staircase product `f ⊠ g` lies in the support of
`staircaseProdFinset s t` for some `s` in the support of `f` and `t` in the support of `g`. -/
theorem exists_mem_support_staircaseProdFinset_of_mem_support_staircaseProd {f : Finset α →₀ ℤ}
    {g : Finset β →₀ ℤ} {ρ : Finset (α ×ₗ β)} (hρ : ρ ∈ (staircaseProd f g).support) :
    ∃ s ∈ f.support, ∃ t ∈ g.support, ρ ∈ (staircaseProdFinset s t).support := by
  classical
  rw [staircaseProd_apply] at hρ
  obtain ⟨s, hs, hρ⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hρ)
  obtain ⟨t, ht, hρ⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hρ)
  exact ⟨s, hs, t, ht, Finsupp.support_smul hρ⟩

/-- Each set in the support of the signed staircase product of `f : Finset α →₀ ℤ` and
`g : Finset β →₀ ℤ` is a chain of `α × β` for the coordinatewise order, read through `ofLex`. -/
theorem isChain_image_ofLex_of_mem_support_staircaseProd {f : Finset α →₀ ℤ}
    {g : Finset β →₀ ℤ} {ρ : Finset (α ×ₗ β)} (hρ : ρ ∈ (staircaseProd f g).support) :
    IsChain (· ≤ ·) ((ρ.image ofLex : Finset (α × β)) : Set (α × β)) := by
  obtain ⟨s, -, t, -, hρ⟩ := exists_mem_support_staircaseProdFinset_of_mem_support_staircaseProd hρ
  exact (isChain_image_ofLex_and_subset_and_card_of_mem_support_staircaseProdFinset hρ).1

/-- Each set `ρ` in the support of the signed staircase product of `f : Finset α →₀ ℤ` and
`g : Finset β →₀ ℤ` lies, read through `ofLex`, in the grid `s ×ˢ t` of some `s` in the support
of `f` and `t` in the support of `g`, and has `#s + #t - 1` elements. -/
theorem exists_image_ofLex_subset_product_of_mem_support_staircaseProd {f : Finset α →₀ ℤ}
    {g : Finset β →₀ ℤ} {ρ : Finset (α ×ₗ β)} (hρ : ρ ∈ (staircaseProd f g).support) :
    ∃ s ∈ f.support, ∃ t ∈ g.support, ρ.image ofLex ⊆ s ×ˢ t ∧ #ρ + 1 = #s + #t := by
  obtain ⟨s, hs, t, ht, hρ⟩ :=
    exists_mem_support_staircaseProdFinset_of_mem_support_staircaseProd hρ
  exact ⟨s, hs, t, ht,
    (isChain_image_ofLex_and_subset_and_card_of_mem_support_staircaseProdFinset hρ).2⟩

/-- Both `s` and `t` are nonempty when the signed staircase product `staircaseProdFinset s t` of
finite sets `s` of `α` and `t` of `β` has a set in its support. -/
theorem nonempty_and_nonempty_of_mem_support_staircaseProdFinset {s : Finset α}
    {t : Finset β} {ρ : Finset (α ×ₗ β)}
    (hρ : ρ ∈ (staircaseProdFinset s t).support) :
    s.Nonempty ∧ t.Nonempty := by
  rw [Finsupp.mem_support_iff, staircaseProdFinset_apply, ← Finsupp.mem_support_iff] at hρ
  obtain ⟨hs, ht⟩ := nonempty_and_nonempty_of_mem_support_staircaseSum hρ
  rw [Equiv.finsetCongr_apply, map_nonempty] at hs ht
  exact ⟨hs, ht⟩

/-- Every set in the support of the signed staircase product of `f : Finset α →₀ ℤ` and
`g : Finset β →₀ ℤ` is nonempty. -/
theorem nonempty_of_mem_support_staircaseProd {f : Finset α →₀ ℤ} {g : Finset β →₀ ℤ}
    {ρ : Finset (α ×ₗ β)} (hρ : ρ ∈ (staircaseProd f g).support) : ρ.Nonempty := by
  obtain ⟨s, -, t, -, hρ'⟩ :=
    exists_mem_support_staircaseProdFinset_of_mem_support_staircaseProd hρ
  obtain ⟨-, -, hc⟩ :=
    isChain_image_ofLex_and_subset_and_card_of_mem_support_staircaseProdFinset hρ'
  obtain ⟨hs0, ht0⟩ := nonempty_and_nonempty_of_mem_support_staircaseProdFinset hρ'
  rw [← card_pos]
  have := hs0.card_pos
  have := ht0.card_pos
  omega

/-- Read through `ofLex`, each set `ρ` in the support of `staircaseProdFinset s t` projects onto
`s` and onto `t`: it is a chain of the grid `s ×ˢ t` with as many elements as such a chain can
have (`IsChain.image_fst_eq_of_card_add_one_eq`, `IsChain.image_snd_eq_of_card_add_one_eq`). -/
theorem image_fst_snd_eq_of_mem_support_staircaseProdFinset {s : Finset α} {t : Finset β}
    {ρ : Finset (α ×ₗ β)} (hρ : ρ ∈ (staircaseProdFinset s t).support) :
    (ρ.image ofLex).image Prod.fst = s ∧ (ρ.image ofLex).image Prod.snd = t := by
  obtain ⟨hs, ht⟩ := nonempty_and_nonempty_of_mem_support_staircaseProdFinset hρ
  obtain ⟨hc, hst, hcard⟩ :=
    isChain_image_ofLex_and_subset_and_card_of_mem_support_staircaseProdFinset hρ
  have hcard₀ : #(ρ.image ofLex) = #ρ := card_image_of_injective ρ ofLex.injective
  exact ⟨IsChain.image_fst_eq_of_card_add_one_eq hc hst ht (by omega),
    IsChain.image_snd_eq_of_card_add_one_eq hc hst hs (by omega)⟩

/-- A set in the supports of `staircaseProdFinset s t` and of `staircaseProdFinset s' t'`
determines the pair: `s = s'` and `t = t'`, since its projections, read through `ofLex`, are
`s` and `s'`, and `t` and `t'` (`image_fst_snd_eq_of_mem_support_staircaseProdFinset`). -/
theorem eq_and_eq_of_mem_support_staircaseProdFinset {s s' : Finset α} {t t' : Finset β}
    {ρ : Finset (α ×ₗ β)}
    (hρ : ρ ∈ (staircaseProdFinset s t).support)
    (hρ' : ρ ∈ (staircaseProdFinset s' t').support) :
    s = s' ∧ t = t' := by
  obtain ⟨h₁, h₂⟩ := image_fst_snd_eq_of_mem_support_staircaseProdFinset hρ
  obtain ⟨h₁', h₂'⟩ := image_fst_snd_eq_of_mem_support_staircaseProdFinset hρ'
  exact ⟨h₁.symm.trans h₁', h₂.symm.trans h₂'⟩

/-- The projections of each set `ρ` in the support of the signed staircase product of
`f : Finset α →₀ ℤ` and `g : Finset β →₀ ℤ`, read through `ofLex`, lie in the supports of `f` and
of `g`: `ρ` lies in the support of `staircaseProdFinset s t` for some `s` in the support of `f`
and `t` in that of `g`, and it projects onto `s` and onto `t`
(`image_fst_snd_eq_of_mem_support_staircaseProdFinset`). -/
theorem image_fst_snd_mem_support_of_mem_support_staircaseProd
    {f : Finset α →₀ ℤ} {g : Finset β →₀ ℤ} {ρ : Finset (α ×ₗ β)}
    (hρ : ρ ∈ (staircaseProd f g).support) :
    (ρ.image ofLex).image Prod.fst ∈ f.support ∧ (ρ.image ofLex).image Prod.snd ∈ g.support := by
  obtain ⟨s, hs, t, ht, hρ'⟩ :=
    exists_mem_support_staircaseProdFinset_of_mem_support_staircaseProd hρ
  obtain ⟨h₁, h₂⟩ := image_fst_snd_eq_of_mem_support_staircaseProdFinset hρ'
  exact ⟨h₁ ▸ hs, h₂ ▸ ht⟩

/-- The coefficients of the signed staircase product at the staircase flags: the value of
`f ⊠ g` at the staircase flag of `s` and `t` along the `(k, l)`-shuffle `c`, carried to
`α ×ₗ β`, is `f s * g t * sign c.shufflePerm`. Only the term of `(s, t)` in `f ⊠ g` is nonzero
there (`eq_and_eq_of_mem_support_staircaseProdFinset`), and its coefficient is the sign of `c`
(`TauCeti.IntervalDiagram.staircaseSum_apply_staircaseFlag`). -/
theorem staircaseProd_apply_staircaseFlag (f : Finset α →₀ ℤ) (g : Finset β →₀ ℤ)
    {s : Finset α} {t : Finset β} {k l : ℕ}
    (hs : #(Equiv.finsetCongr linearExtensionEquiv s) = k + 1)
    (ht : #(Equiv.finsetCongr linearExtensionEquiv t) = l + 1) {c : Finset (Fin (k + l))}
    (hc : #c = k) :
    staircaseProd f g
        (Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex) (staircaseFlag hs ht hc)) =
      f s * g t * ((Equiv.Perm.sign c.shufflePerm : ℤˣ) : ℤ) := by
  set e := Equiv.finsetCongr (linearExtensionEquiv.symm.trans (toLex : α × β ≃ α ×ₗ β))
  have hst : staircaseProdFinset s t (e (staircaseFlag hs ht hc)) =
      ((Equiv.Perm.sign c.shufflePerm : ℤˣ) : ℤ) := by
    rw [staircaseProdFinset_apply, Equiv.symm_apply_apply,
      staircaseSum_apply_staircaseFlag (.of_nonempty (card_pos.1 (by omega)))
        (.of_nonempty (card_pos.1 (by omega)))]
  -- The terms of the other pairs `(s', t')` vanish at the staircase flag.
  have h0 (s' : Finset α) (t' : Finset β) (h : ¬(s' = s ∧ t' = t)) :
      staircaseProdFinset s' t' (e (staircaseFlag hs ht hc)) = 0 := by
    by_contra h'
    refine h (eq_and_eq_of_mem_support_staircaseProdFinset (Finsupp.mem_support_iff.2 h') ?_)
    rw [Finsupp.mem_support_iff, hst]
    exact Units.ne_zero _
  rw [staircaseProd_apply]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [sum_eq_single s, sum_eq_single t]
  · rw [hst]
  · exact fun t' _ h ↦ by rw [h0 s t' fun h' ↦ h h'.2, mul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.1 h, mul_zero, zero_mul]
  · exact fun s' _ h ↦ sum_eq_zero fun t' _ ↦ by rw [h0 s' t' fun h' ↦ h h'.1, mul_zero]
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

/-- **The signed staircase product with a single vertex.** For a nonempty finite set `s` of `α`
and `b : β`, the signed staircase product of `s` and `{b}` is the indicator of the copy
`a ↦ (a, b)` of `s`: the only staircase flag is that copy, and the only `(#s - 1, 0)`-shuffle is
the identity, of sign `1`. -/
theorem staircaseProdFinset_singleton_right {s : Finset α} (hs : s.Nonempty) (b : β) :
    staircaseProdFinset s {b} = Finsupp.single (s.image fun a => toLex (a, b)) 1 := by
  classical
  set S := s.image fun a => toLex (a, b)
  -- Every set in the support projects onto `s` and onto `{b}`, so it is `S`.
  have hsupp : ∀ ρ ∈ (staircaseProdFinset s {b}).support, ρ = S := fun ρ hρ => by
    obtain ⟨h₁, h₂⟩ := image_fst_snd_eq_of_mem_support_staircaseProdFinset hρ
    have hsnd : ∀ x ∈ ρ, (ofLex x).2 = b := fun x hx =>
      mem_singleton.mp (h₂ ▸ mem_image_of_mem _ (mem_image_of_mem _ hx))
    ext x
    refine ⟨fun hx => mem_image.mpr ⟨(ofLex x).1,
      h₁ ▸ mem_image_of_mem _ (mem_image_of_mem _ hx), ?_⟩, fun hx => ?_⟩
    · rw [← hsnd x hx]
      rfl
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    rw [← h₁] at ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy', rfl⟩ := mem_image.mp hy
    have hy'' : toLex ((ofLex y).1, b) = y := by
      rw [← hsnd y hy']
      rfl
    rw [hy'']
    exact hy'
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one.mpr hs.card_pos
  have hs' : #(Equiv.finsetCongr linearExtensionEquiv s) = k + 1 := by
    rw [Equiv.finsetCongr_apply, card_map, hk]
  have hb' : #(Equiv.finsetCongr linearExtensionEquiv ({b} : Finset β)) = 0 + 1 := by
    rw [Equiv.finsetCongr_apply, card_map, card_singleton]
  have hc : #(univ : Finset (Fin (k + 0))) = k := by simp
  set F := Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex) (staircaseFlag hs' hb' hc)
  -- The coefficient at the staircase flag of the only `(k, 0)`-shuffle is `1`.
  have hF : staircaseProdFinset s {b} F = 1 := by
    rw [← staircaseProd_single_one_single_one, staircaseProd_apply_staircaseFlag,
      Finsupp.single_eq_same, Finsupp.single_eq_same, Finset.sign_shufflePerm_eq_neg_one_pow]
    simp
  have hFS : F = S := hsupp F (Finsupp.mem_support_iff.mpr (by rw [hF]; exact one_ne_zero))
  ext ρ
  by_cases hρ : ρ = S
  · rw [hρ, ← hFS, hF, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hρ]
    exact Finsupp.notMem_support_iff.mp fun h => hρ (hsupp ρ h)

/-- The signed staircase product of `f : Finset α →₀ ℤ`, supported on nonempty sets, with the
indicator of a singleton `{b}` of `β` is `f` pushed forward along `a ↦ (a, b)`. -/
theorem staircaseProd_single_singleton_right {f : Finset α →₀ ℤ}
    (hf : ∀ s ∈ f.support, s.Nonempty) (b : β) :
    staircaseProd f (Finsupp.single {b} 1) =
      Finsupp.mapDomain (Finset.map ((Function.Embedding.sectL α b).trans toLex.toEmbedding))
        f := by
  conv_lhs => rw [← f.sum_single]
  conv_rhs => rw [← f.sum_single, Finsupp.mapDomain_sum]
  rw [Finsupp.sum, Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [staircaseProd_single_single, mul_one, staircaseProdFinset_singleton_right (hf s hs),
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.mapDomain_single, Finset.map_eq_image]
  simp [Function.comp_def]


/-! ### Relabelling the vertices along strictly increasing maps -/

section Map

variable {α' β' : Type*} [LinearOrder α'] [LinearOrder β'] {φ : α ↪ α'} {ψ : β ↪ β'}

/-- The **signed staircase product of finite sets commutes with relabelling** the vertices along
strictly increasing embeddings `φ` and `ψ`: the product of `s.map φ` and `t.map ψ` is the
product of `s` and `t` with each set mapped along `(a, b) ↦ (φ a, ψ b)`. The increasing
enumerations of `s.map φ` and `t.map ψ` are those of `s` and `t` followed by `φ` and `ψ`
(`Finset.orderEmbOfFin_map_of_strictMonoOn`), so the staircase flags correspond. -/
theorem staircaseProdFinset_map (hφ : StrictMono φ) (hψ : StrictMono ψ) (s : Finset α)
    (t : Finset β) :
    staircaseProdFinset (s.map φ) (t.map ψ) =
      Finsupp.mapDomain (Finset.map ((φ.prodMap ψ).congr toLex toLex))
        (staircaseProdFinset s t) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [map_empty, staircaseProdFinset_empty_left, staircaseProdFinset_empty_left,
      Finsupp.mapDomain_zero]
  rcases t.eq_empty_or_nonempty with rfl | ht
  · rw [map_empty, staircaseProdFinset_empty_right, staircaseProdFinset_empty_right,
      Finsupp.mapDomain_zero]
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_one.2 hs.card_pos
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_one.2 ht.card_pos
  set σ := Equiv.finsetCongr linearExtensionEquiv s
  set τ := Equiv.finsetCongr linearExtensionEquiv t
  have hσ : #σ = p + 1 := by simp [σ, hp]
  have hτ : #τ = q + 1 := by simp [τ, hq]
  have hσ' : #(σ.map (φ.congr linearExtensionEquiv linearExtensionEquiv)) = p + 1 := by
    rw [card_map, hσ]
  have hτ' : #(τ.map (ψ.congr linearExtensionEquiv linearExtensionEquiv)) = q + 1 := by
    rw [card_map, hτ]
  rw [staircaseProdFinset_def, staircaseProdFinset_def, finsetCongr_linearExtensionEquiv_map,
    finsetCongr_linearExtensionEquiv_map, staircaseSum_eq hσ' hτ', staircaseSum_eq hσ hτ,
    map_sum, map_sum, Finsupp.mapDomain_finsetSum]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [map_zsmul, map_zsmul, Finsupp.mapDomain_smul]
  simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_single, Finsupp.mapDomain_single]
  congr 2
  rw [Equiv.finsetCongr_apply, Equiv.finsetCongr_apply, staircaseFlag_def, staircaseFlag_def]
  simp only [Finset.map_eq_image, image_image]
  refine image_congr fun k _ ↦ ?_
  simp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.trans_apply,
    staircaseVertex_def, coe_linearExtensionEquiv_symm,
    ofLinearExtension_toLinearExtension, Function.Embedding.coe_prodMap, Prod.map_apply,
    toLex_symm_eq, ofLex_toLex, Function.Embedding.congr_apply, coe_linearExtensionEquiv,
    orderEmbOfFin_map_of_strictMonoOn
      ((Function.Embedding.strictMono_congr_linearExtensionEquiv hφ).strictMonoOn _),
    orderEmbOfFin_map_of_strictMonoOn
      ((Function.Embedding.strictMono_congr_linearExtensionEquiv hψ).strictMonoOn _)]

/-- The **signed staircase product commutes with relabelling** the vertices along strictly
increasing embeddings `φ` and `ψ`: pushing `f` and `g` forward along the images under `φ` and
`ψ` and taking the product is pushing `f ⊠ g` forward along the images under the coordinatewise
map `(a, b) ↦ (φ a, ψ b)` of `α ×ₗ β`. By bilinearity this is `staircaseProdFinset_map`. -/
theorem staircaseProd_mapDomain_map (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (f : Finset α →₀ ℤ) (g : Finset β →₀ ℤ) :
    staircaseProd (Finsupp.mapDomain (Finset.map φ) f) (Finsupp.mapDomain (Finset.map ψ) g) =
      Finsupp.mapDomain (Finset.map ((φ.prodMap ψ).congr toLex toLex)) (staircaseProd f g) := by
  induction f using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, map_zero, LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply, Finsupp.mapDomain_zero]
  | add f f' hf hf' => rw [Finsupp.mapDomain_add, map_add, LinearMap.add_apply, hf, hf',
      map_add, LinearMap.add_apply, Finsupp.mapDomain_add]
  | single s m =>
    induction g using Finsupp.induction_linear with
    | zero => rw [Finsupp.mapDomain_zero, map_zero, map_zero, Finsupp.mapDomain_zero]
    | add g g' hg hg' => rw [Finsupp.mapDomain_add, map_add, hg, hg', map_add,
        Finsupp.mapDomain_add]
    | single t n =>
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, staircaseProd_single_single,
        staircaseProd_single_single, Finsupp.mapDomain_smul, staircaseProdFinset_map hφ hψ]

end Map

/-! ### Associativity -/

section Assoc

variable {γ : Type*} [LinearOrder γ]

/-- The signed staircase product with the indicator of `u` in the second argument. -/
private lemma staircaseProd_single_one_right (y : Finset α →₀ ℤ) (u : Finset β) :
    staircaseProd y (Finsupp.single u 1) =
      Finsupp.linearCombination ℤ (fun ρ ↦ staircaseProdFinset ρ u) y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y y' hy hy' => simp [hy, hy']
  | single s m => simp [staircaseProd_single_single]

/-- The signed staircase product with the indicator of `s` in the first argument. -/
private lemma staircaseProd_single_one_left (s : Finset α) (y : Finset β →₀ ℤ) :
    staircaseProd (Finsupp.single s 1) y =
      Finsupp.linearCombination ℤ (fun ρ ↦ staircaseProdFinset s ρ) y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y y' hy hy' => simp [hy, hy']
  | single t m => simp [staircaseProd_single_single]

/-- Relabelling the vertices of `σ` and `τ` along equivalences `e : S ≃ α` and `e' : T ≃ β` that
are strictly increasing on `σ` and on `τ`, for the orders of the linear extensions, carries the
signed staircase sum of `σ` and `τ` to the signed staircase product of the relabelled sets, along
`toLex ∘ Prod.map e e' ∘ ofLinearExtension`
(`TauCeti.IntervalDiagram.staircaseSum_finsetCongr`). -/
lemma staircaseProdFinset_finsetCongr {S T : Type*} [PartialOrder S] [PartialOrder T]
    {σ : Finset (LinearExtension S)} {τ : Finset (LinearExtension T)} (e : S ≃ α) (e' : T ≃ β)
    (he : StrictMonoOn e.linearExtensionCongr σ)
    (he' : StrictMonoOn e'.linearExtensionCongr τ) :
    staircaseProdFinset (Equiv.finsetCongr (linearExtensionEquiv.symm.trans e) σ)
        (Equiv.finsetCongr (linearExtensionEquiv.symm.trans e') τ) =
      Finsupp.domCongr (Equiv.finsetCongr
        (linearExtensionEquiv.symm.trans ((e.prodCongr e').trans toLex))) (staircaseSum σ τ) := by
  rw [staircaseProdFinset_def, ← Equiv.trans_apply, Equiv.finsetCongr_trans,
    ← Equiv.trans_apply (Equiv.finsetCongr (linearExtensionEquiv.symm.trans e')),
    Equiv.finsetCongr_trans, Equiv.trans_assoc, Equiv.trans_assoc,
    ← Equiv.linearExtensionCongr_def, ← Equiv.linearExtensionCongr_def,
    staircaseSum_finsetCongr e e' he he', Equiv.linearExtensionCongr_def, ← AddEquiv.trans_apply,
    Finsupp.domCongr_trans, Equiv.finsetCongr_trans]
  simp only [Equiv.trans_assoc]
  rw [← Equiv.trans_assoc linearExtensionEquiv, Equiv.self_trans_symm, Equiv.refl_trans]

/-- The left side of the associativity of the signed staircase product on three indicators: the
push-forward along `Prod.Lex.prodLexAssoc` of `(s ⊠ t) ⊠ u` is the left side of
`TauCeti.IntervalDiagram.staircaseSum_assoc`, carried to `α ×ₗ (β ×ₗ γ)`. -/
private lemma mapDomain_staircaseProd_staircaseProdFinset_single {s : Finset α} {t : Finset β}
    (hσ : IsFlag (Equiv.finsetCongr linearExtensionEquiv s))
    (hτ : IsFlag (Equiv.finsetCongr linearExtensionEquiv t)) (u : Finset γ) :
    Finsupp.mapDomain (Finset.map (Prod.Lex.prodLexAssoc α β γ).toEquiv.toEmbedding)
        (staircaseProd (staircaseProdFinset s t) (Finsupp.single u 1)) =
      Finsupp.domCongr (Equiv.finsetCongr (linearExtensionEquiv.symm.trans
          (((Equiv.refl α).prodCongr (toLex : β × γ ≃ β ×ₗ γ)).trans toLex)))
        (Finsupp.domCongr (Equiv.finsetCongr (Equiv.prodAssoc α β γ).linearExtensionCongr)
          ((staircaseSum (Equiv.finsetCongr linearExtensionEquiv s)
            (Equiv.finsetCongr linearExtensionEquiv t)).sum
            fun ρ n ↦ n • staircaseSum ρ (Equiv.finsetCongr linearExtensionEquiv u))) := by
  -- The relabelling of `(α ×ₗ β) ×ₗ γ` that `prodLexAssoc` gives, through the linear extensions.
  have hP : (linearExtensionEquiv.symm.trans
      (((toLex : α × β ≃ α ×ₗ β).prodCongr (Equiv.refl γ)).trans toLex)).trans
        (Prod.Lex.prodLexAssoc α β γ).toEquiv =
      (Equiv.prodAssoc α β γ).linearExtensionCongr.trans
        (linearExtensionEquiv.symm.trans
          (((Equiv.refl α).prodCongr (toLex : β × γ ≃ β ×ₗ γ)).trans toLex)) := by
    ext x
    simp [Prod.Lex.prodLexAssoc, coe_linearExtensionEquiv_symm, Equiv.linearExtensionCongr_apply]
  rw [staircaseProd_single_one_right, staircaseProdFinset_def, Finsupp.domCongr_apply,
    Finsupp.linearCombination_equivMapDomain, Finsupp.linearCombination_apply,
    ← Finsupp.domCongr_finsetCongr, map_finsuppSum, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun π hπ ↦ ?_
  have h := staircaseProdFinset_finsetCongr (τ := Equiv.finsetCongr linearExtensionEquiv u)
    (toLex : α × β ≃ α ×ₗ β) (Equiv.refl γ)
    (isFlag_of_mem_support_staircaseSum hσ hτ hπ).strictMonoOn_linearExtensionCongr_toLex
    (by simpa using strictMonoOn_id)
  rw [Equiv.trans_refl, ← Equiv.finsetCongr_symm, Equiv.symm_apply_apply] at h
  rw [Function.comp_apply, h, map_zsmul, map_zsmul, map_zsmul, ← AddEquiv.trans_apply,
    ← AddEquiv.trans_apply, Finsupp.domCongr_trans, Finsupp.domCongr_trans,
    Equiv.finsetCongr_trans, Equiv.finsetCongr_trans, hP]

/-- The right side of the associativity of the signed staircase product on three indicators:
`s ⊠ (t ⊠ u)` is the right side of `TauCeti.IntervalDiagram.staircaseSum_assoc`, carried to
`α ×ₗ (β ×ₗ γ)`. -/
private lemma staircaseProd_single_staircaseProdFinset (s : Finset α) {t : Finset β}
    {u : Finset γ} (hτ : IsFlag (Equiv.finsetCongr linearExtensionEquiv t))
    (hυ : IsFlag (Equiv.finsetCongr linearExtensionEquiv u)) :
    staircaseProd (Finsupp.single s 1) (staircaseProdFinset t u) =
      Finsupp.domCongr (Equiv.finsetCongr (linearExtensionEquiv.symm.trans
          (((Equiv.refl α).prodCongr (toLex : β × γ ≃ β ×ₗ γ)).trans toLex)))
        ((staircaseSum (Equiv.finsetCongr linearExtensionEquiv t)
          (Equiv.finsetCongr linearExtensionEquiv u)).sum
          fun ρ n ↦ n • staircaseSum (Equiv.finsetCongr linearExtensionEquiv s) ρ) := by
  rw [staircaseProd_single_one_left, staircaseProdFinset_def, Finsupp.domCongr_apply,
    Finsupp.linearCombination_equivMapDomain, Finsupp.linearCombination_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun π hπ ↦ ?_
  have h := staircaseProdFinset_finsetCongr (σ := Equiv.finsetCongr linearExtensionEquiv s)
    (Equiv.refl α) (toLex : β × γ ≃ β ×ₗ γ) (by simpa using strictMonoOn_id)
    (isFlag_of_mem_support_staircaseSum hτ hυ hπ).strictMonoOn_linearExtensionCongr_toLex
  rw [Equiv.trans_refl, ← Equiv.finsetCongr_symm, Equiv.symm_apply_apply] at h
  rw [Function.comp_apply, h, map_zsmul]

/-- The associativity of the signed staircase product on three indicators. -/
private lemma staircaseProd_assoc_single (s : Finset α) (t : Finset β) (u : Finset γ) :
    Finsupp.mapDomain (Finset.map (Prod.Lex.prodLexAssoc α β γ).toEquiv.toEmbedding)
        (staircaseProd (staircaseProdFinset s t) (Finsupp.single u 1)) =
      staircaseProd (Finsupp.single s 1) (staircaseProdFinset t u) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp
  rcases u.eq_empty_or_nonempty with rfl | hu
  · simp
  have hσ : IsFlag (Equiv.finsetCongr linearExtensionEquiv s) := .of_nonempty (by
    rw [Equiv.finsetCongr_apply]; exact hs.map)
  have hτ : IsFlag (Equiv.finsetCongr linearExtensionEquiv t) := .of_nonempty (by
    rw [Equiv.finsetCongr_apply]; exact ht.map)
  have hυ : IsFlag (Equiv.finsetCongr linearExtensionEquiv u) := .of_nonempty (by
    rw [Equiv.finsetCongr_apply]; exact hu.map)
  rw [mapDomain_staircaseProd_staircaseProdFinset_single hσ hτ, staircaseSum_assoc hσ hτ hυ,
    staircaseProd_single_staircaseProdFinset s hτ hυ]

/-- The **associativity of the signed staircase product**: for `f : Finset α →₀ ℤ`,
`g : Finset β →₀ ℤ` and `h : Finset γ →₀ ℤ`, the product `(f ⊠ g) ⊠ h`, pushed forward along the
vertex bijection `Prod.Lex.prodLexAssoc` from `(α ×ₗ β) ×ₗ γ` to `α ×ₗ (β ×ₗ γ)`, is
`f ⊠ (g ⊠ h)`, where `⊠` is `staircaseProd`.

By trilinearity it suffices to treat three indicators, which is the associativity of the signed
staircase sum, `TauCeti.IntervalDiagram.staircaseSum_assoc`, once the intermediate flags are
relabelled from `LinearExtension (α × β)` to `LinearExtension (α ×ₗ β)` and from
`LinearExtension (β × γ)` to `LinearExtension (β ×ₗ γ)`
(`staircaseProdFinset_finsetCongr`). -/
theorem staircaseProd_assoc (f : Finset α →₀ ℤ) (g : Finset β →₀ ℤ) (h : Finset γ →₀ ℤ) :
    Finsupp.mapDomain (Finset.map (Prod.Lex.prodLexAssoc α β γ).toEquiv.toEmbedding)
        (staircaseProd (staircaseProd f g) h) =
      staircaseProd f (staircaseProd g h) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp [Finsupp.mapDomain_add, hf, hf']
  | single s m =>
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g g' hg hg' => simp [Finsupp.mapDomain_add, hg, hg']
  | single t n =>
  induction h using Finsupp.induction_linear with
  | zero => simp
  | add h h' hh hh' => simp [Finsupp.mapDomain_add, hh, hh']
  | single u k =>
  rw [← Finsupp.smul_single_one s m, ← Finsupp.smul_single_one t n, ← Finsupp.smul_single_one u k]
  simp only [map_zsmul, LinearMap.smul_apply, Finsupp.mapDomain_smul,
    staircaseProd_single_one_single_one, staircaseProd_assoc_single]

end Assoc

/-- The **graded commutativity of the signed staircase product of two finite sets**: for sets `s`
of `α` and `t` of `β` with `k + 1` and `l + 1` elements, the product of `s` and `t`, carried to
`β ×ₗ α` by exchanging the coordinates, is `(-1) ^ (k * l)` times the product of `t` and `s`. It
is the graded commutativity of the signed staircase sum, `staircaseSum_comm`, carried to the
lexicographic products. -/
theorem staircaseProdFinset_comm {s : Finset α} {t : Finset β} {k l : ℕ} (hs : #s = k + 1)
    (ht : #t = l + 1) :
    Finsupp.mapDomain (Finset.map (Prod.Lex.swapEquiv α β).toEmbedding)
        (staircaseProdFinset s t) =
      (-1 : ℤ) ^ (k * l) • staircaseProdFinset t s := by
  have hs' : #(Equiv.finsetCongr linearExtensionEquiv s) = k + 1 := by
    rw [Equiv.finsetCongr_apply, card_map, hs]
  have ht' : #(Equiv.finsetCongr linearExtensionEquiv t) = l + 1 := by
    rw [Equiv.finsetCongr_apply, card_map, ht]
  -- Exchanging the coordinates commutes with the relabellings of the vertices.
  have he : (Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex)).trans
        (Equiv.finsetCongr (Prod.Lex.swapEquiv α β)) =
      (Equiv.finsetCongr (Equiv.prodComm α β).linearExtensionCongr).trans
        (Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex)) := by
    rw [Equiv.finsetCongr_trans, Equiv.finsetCongr_trans]
    congr 1
    ext x
    simp
  rw [← Finsupp.domCongr_finsetCongr, Finsupp.domCongr_apply, staircaseProdFinset_def,
    staircaseProdFinset_def, Finsupp.domCongr_apply, ← Finsupp.equivMapDomain_trans, he,
    Finsupp.equivMapDomain_trans, ← Finsupp.domCongr_apply _ (staircaseSum _ _),
    staircaseSum_comm hs' ht', ← Finsupp.domCongr_apply, map_zsmul]

/-- The **graded commutativity of the signed staircase product**: if every set in the support of
`f : Finset α →₀ ℤ` has `k + 1` elements and every set in the support of `g : Finset β →₀ ℤ` has
`l + 1` elements, then `f ⊠ g`, carried to `β ×ₗ α` by exchanging the coordinates, is
`(-1) ^ (k * l) • (g ⊠ f)`, where `⊠` is `staircaseProd`. Read on the faces of complexes, this is
the graded commutativity of the Eilenberg–Zilber shuffle product of a `k`-chain and an
`l`-chain. -/
theorem staircaseProd_comm {k l : ℕ} {f : Finset α →₀ ℤ} (hf : ∀ s ∈ f.support, #s = k + 1)
    {g : Finset β →₀ ℤ} (hg : ∀ t ∈ g.support, #t = l + 1) :
    Finsupp.mapDomain (Finset.map (Prod.Lex.swapEquiv α β).toEmbedding)
        (staircaseProd f g) =
      (-1 : ℤ) ^ (k * l) • staircaseProd g f := by
  simp only [staircaseProd_apply, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_smul, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t ht ↦ sum_congr rfl fun s hs ↦ ?_
  rw [staircaseProdFinset_comm (hf s hs) (hg t ht), smul_comm, mul_comm (f s)]

end SymplecticGeometry

end
