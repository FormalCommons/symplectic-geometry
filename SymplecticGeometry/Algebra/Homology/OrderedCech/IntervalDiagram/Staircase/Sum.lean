/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Staircase.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.Ring.Parity
import TauCeti.Data.Finset.Basic
import TauCeti.Data.Finsupp.Filter
import SymplecticGeometry.Data.Fin.Finset
import SymplecticGeometry.Data.Finsupp.Basic
import SymplecticGeometry.Data.Finset.Sort

/-!
# The signed sum of staircase flags and its faces

This file sets up the combinatorics of the boundary of the Eilenberg–Zilber shuffle map on flags,
as finitely supported `ℤ`-valued functions on finite sets of a linearly ordered type.

The face operator `TauCeti.IntervalDiagram.flagFaceSum` sends the indicator of a set `s` with at
least two elements to the alternating sum of the indicators of its faces `s.erase v`, with the sign
`(-1) ^ #{j ∈ s | j < v}`, and the indicator of a set with at most one element to `0`. These are
the face terms of the differential of the homotopy colimit on the summand of a flag
(`TauCeti.IntervalDiagram.hocolimι_d`), which a one-vertex flag does not have.

For flags `σ` of `S` with `p + 1` vertices and `τ` of `T` with `q + 1` vertices, the signed
staircase sum `TauCeti.IntervalDiagram.staircaseSum σ τ` is the sum, over the `(p, q)`-shuffles
`c`, of the indicators of the staircase flags of `σ` and `τ` along `c`, with the sign of the
shuffle permutation `c.shufflePerm`: the sign that Tau Ceti's `SSet.shuffleChain` gives to the
lattice path of `c`. It is defined for all finite sets `σ` and `τ`, and is `0` when one of them is
empty, so that it can be evaluated at faces of `σ` or `τ` without a cast; the shuffles are the
subtype `{c : Finset (Fin (p + q)) // #c = p}`.

The face operator commutes with a relabelling of the vertices that keeps the order on each set in
the support (`TauCeti.IntervalDiagram.flagFaceSum_domCongr_finsetCongr`), since then every face
keeps its sign `(-1) ^ #{j ∈ s | j < v}`. Every nonempty finite set of the linear extension of a
linear order is a flag (`TauCeti.IntervalDiagram.IsFlag.of_nonempty`), and on a flag of `S × T`
the order of `LinearExtension (S × T)`, the product order and the lexicographic order agree, so
the face operator commutes with the relabelling to `S ×ₗ T` on functions supported on flags
(`TauCeti.IntervalDiagram.flagFaceSum_domCongr_finsetCongr_toLex`).

## Main definitions

* `TauCeti.IntervalDiagram.flagFaceSum`: the face operator, a `ℤ`-linear map.
* `TauCeti.IntervalDiagram.staircaseSum`: the signed staircase sum.
* `TauCeti.IntervalDiagram.singletonIndicator`: the function on finite sets that is `1` at the
  singleton of each element of a finite set, a `0`-chain killed by the face operator.

## Main results

* `TauCeti.IntervalDiagram.flagFaceSum_single_of_two_le`,
  `TauCeti.IntervalDiagram.flagFaceSum_single_of_card_le_one`: the value of the face operator on
  the function `Finsupp.single s n`.
* `TauCeti.IntervalDiagram.flagFaceSum_single_pair`: the faces of an edge `{a, b}` with `a < b`
  are `{b} - {a}`.
* `TauCeti.IntervalDiagram.flagFaceSum_single_univ_fin_two`: the boundary of the interval `univ`
  of `Fin 2` is `[1] - [0]`; its parts on the simplices on `{0}` and on `{1}` are `-[0]` and `[1]`
  (`TauCeti.IntervalDiagram.filter_mem_simplex_zero_flagFaceSum_single_univ_fin_two`,
  `TauCeti.IntervalDiagram.filter_mem_simplex_one_flagFaceSum_single_univ_fin_two`).
* `PreAbstractSimplicialComplex.filter_single_mem_simplex_of_not_subset`: a function on finite
  sets supported at a set `s` restricts to `0` on the simplex on `t` when `s` is not a subset of
  `t`; so the interval `univ` of `Fin 2` itself restricts to `0` on either end.
* `TauCeti.IntervalDiagram.flagFaceSum_flagFaceSum`: the face operator squares to zero. The
  faces `(s.erase v).erase w` and `(s.erase w).erase v` agree and come with opposite signs
  (`Finset.neg_one_pow_card_filter_lt_mul_erase`), so they cancel in pairs by Tau Ceti's
  `Finset.sum_sum_erase_eq_zero`. The proof adapts Tau Ceti's
  `CategoryTheory.Functor.orderedCechD_comp_orderedCechD`, which pairs the same terms for the
  ordered Čech differential.
* `TauCeti.IntervalDiagram.flagFaceSum_mapDomain_map`: the face operator commutes with the
  pushforward along an embedding of the vertices that is strictly monotone on each set in the
  support, and `TauCeti.IntervalDiagram.flagFaceSum_domCongr_finsetCongr`: its case of an
  equivalence, a relabelling of the vertices.
* `TauCeti.IntervalDiagram.flagFaceSum_single_eq_sum_fin`: the faces of a set, indexed by the
  position of the removed vertex.
* `TauCeti.IntervalDiagram.staircaseSum_eq`: the signed staircase sum of sets with `p + 1` and
  `q + 1` elements, as a sum over the `(p, q)`-shuffles.
* `TauCeti.IntervalDiagram.staircaseSum_finsetCongr`: relabelling the vertices of `σ` and `τ`
  along maps that are strictly increasing on them relabels the signed staircase sum
  (`TauCeti.IntervalDiagram.finsetCongr_staircaseFlag`). On a flag of `S × T` the relabelling
  to `S ×ₗ T` is strictly increasing (`TauCeti.IntervalDiagram.IsFlag.strictMonoOn_toLex`), also
  when `S ×ₗ T` is read in its linear extension
  (`TauCeti.IntervalDiagram.IsFlag.strictMonoOn_linearExtensionCongr_toLex`).
* `TauCeti.IntervalDiagram.staircaseSum_apply_staircaseFlag`: for flags `σ` and `τ`, the
  coefficient of the signed staircase sum at the staircase flag along `c` is the sign of `c`.
* `TauCeti.IntervalDiagram.exists_eq_staircaseFlag_of_mem_support_staircaseSum`: every set in
  the support of the signed staircase sum is a staircase flag.
* `TauCeti.IntervalDiagram.isFlag_of_mem_support_staircaseSum`: for flags `σ` and `τ`, every set
  in the support of the signed staircase sum is a flag.
* `TauCeti.IntervalDiagram.exists_isFlag_of_mem_support_staircaseSum`: moreover, it has
  `p + q + 1` elements, and its interval lies in the interval of `S × T` whose factors are those
  of `σ` and `τ`.
* `TauCeti.IntervalDiagram.flagFaceSum_staircaseSum`: the faces of the signed staircase sum, as a
  sum over the shuffles `c` and the vertices `k` of the staircase flag, with the sign
  `sign c * (-1) ^ k`: exactly `k` vertices of a staircase flag lie before its `k`-th vertex.
* `TauCeti.IntervalDiagram.sum_sum_corner_staircaseFlag_erase_eq_zero`: the terms of that sum at
  the inner corners of the staircases cancel in pairs, between the two shuffles that differ by
  exchanging the two steps at the corner. Tau Ceti's boundary formula for `SSet.shuffleChain`
  obtains the same cancellation by an induction over cones; the proof here pairs the shuffles
  directly.
* `TauCeti.IntervalDiagram.sum_erase_staircaseVertex_fst`: the terms of that sum at the vertices
  `k` whose neighbouring steps are all taken in the first factor add up to
  `∑ i, (-1) ^ i • staircaseSum (σ.erase sᵢ) τ`. Such a face is the staircase flag of a face of `σ`
  along the shuffle without the step before `k` (or the first step, for `k = 0`).
* `TauCeti.IntervalDiagram.sum_erase_staircaseVertex_of_forall_notMem`: the faces in this
  expansion that remove a vertex of the staircase flag with no step in the first factor next to
  it make up `(-1) ^ p` times the alternating sum, over the vertices `tⱼ` of `τ`, of the signed
  staircase sums of `σ` and `τ.erase tⱼ`. A step in the second factor is inserted into a
  shuffle of `σ` and `τ.erase tⱼ` at the start for `j = 0`, and otherwise where that shuffle
  takes its step from `t_(j - 1)` (`TauCeti.IntervalDiagram.staircaseStep`); the face of the new
  staircase flag at the vertex after the inserted step is the old flag.
  `TauCeti.IntervalDiagram.sum_erase_staircaseVertex_of_forall_notMem_eq_zero_of_card_eq_one`:
  when `τ` has one vertex and `p ≥ 1`, there are no such faces, so their sum is `0`.
* `TauCeti.IntervalDiagram.flagFaceSum_staircaseSum_eq_sum_add_sum`: the boundary formula. The
  faces of `staircaseSum σ τ` are `∑ i, (-1) ^ i • staircaseSum (σ.erase sᵢ) τ` plus
  `(-1) ^ p • ∑ j, (-1) ^ j • staircaseSum σ (τ.erase tⱼ)`, for all flags `σ` and `τ`, including
  one-vertex flags. Each vertex of a staircase is an inner corner, or has only first-factor
  steps next to it, or only second-factor steps, so the three results above add up to it.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.7.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Lemma 2.1: the boundary squares to zero.
-/

public section

noncomputable section

open Finset

universe u w₁ w₂

/-- A function on finite sets supported at `s` restricts to `0` on the simplex on `t` when `s` is
not a subset of `t`, since `s` is then not a face of that simplex. -/
theorem PreAbstractSimplicialComplex.filter_single_mem_simplex_of_not_subset {ι M : Type*}
    [Zero M] {s t : Finset ι} [DecidablePred (· ∈ PreAbstractSimplicialComplex.simplex t)]
    (h : ¬ s ⊆ t) (m : M) :
    (Finsupp.single s m).filter (· ∈ PreAbstractSimplicialComplex.simplex t) = 0 :=
  Finsupp.filter_single_of_neg _ fun hs ↦ h (PreAbstractSimplicialComplex.mem_simplex.mp hs).2

namespace TauCeti

namespace IntervalDiagram

/-! ### The face operator -/

section Face

variable {α : Type u} [LinearOrder α]

/-- The face operator on finitely supported `ℤ`-valued functions on the finite sets of a linearly
ordered type `α`: the `ℤ`-linear map that sends `Finsupp.single s 1`, for a set `s` with at least
two elements, to `∑ v ∈ s, (-1) ^ #{j ∈ s | j < v} • Finsupp.single (s.erase v) 1`, and sends it
to `0` when `s` has at most one element. -/
def flagFaceSum : (Finset α →₀ ℤ) →ₗ[ℤ] (Finset α →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun s ↦
    if 2 ≤ #s then ∑ v ∈ s, ((-1 : ℤ) ^ #{j ∈ s | j < v}) • Finsupp.single (s.erase v) 1 else 0

lemma flagFaceSum_def :
    (flagFaceSum : (Finset α →₀ ℤ) →ₗ[ℤ] (Finset α →₀ ℤ)) =
      Finsupp.linearCombination ℤ fun s ↦ if 2 ≤ #s then
        ∑ v ∈ s, ((-1 : ℤ) ^ #{j ∈ s | j < v}) • Finsupp.single (s.erase v) 1 else 0 := (rfl)

/-- The faces of a set with at least two elements. -/
lemma flagFaceSum_single_of_two_le {s : Finset α} (hs : 2 ≤ #s) (n : ℤ) :
    flagFaceSum (Finsupp.single s n) =
      n • ∑ v ∈ s, ((-1 : ℤ) ^ #{j ∈ s | j < v}) • Finsupp.single (s.erase v) 1 := by
  rw [flagFaceSum_def, Finsupp.linearCombination_single, ite_eq_left hs]

/-- A set with at most one element has no faces. -/
@[simp]
lemma flagFaceSum_single_of_card_le_one {s : Finset α} (hs : #s ≤ 1) (n : ℤ) :
    flagFaceSum (Finsupp.single s n) = 0 := by
  rw [flagFaceSum_def, Finsupp.linearCombination_single, ite_eq_right (by omega), smul_zero]

/-- The faces of an edge: for `a < b`, the face operator sends the edge `{a, b}` to
`{b} - {a}`. -/
lemma flagFaceSum_single_pair {a b : α} (h : a < b) :
    flagFaceSum (Finsupp.single {a, b} 1) = Finsupp.single {b} 1 - Finsupp.single {a} 1 := by
  have hab : a ≠ b := h.ne
  have ha : #{j ∈ ({a, b} : Finset α) | j < a} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    simp only [mem_insert, mem_singleton]
    rintro j (rfl | rfl)
    exacts [lt_irrefl j, h.not_gt]
  have hb : #{j ∈ ({a, b} : Finset α) | j < b} = 1 := by
    rw [card_eq_one]
    exact ⟨a, by ext j; simp only [mem_filter, mem_insert, mem_singleton]; grind⟩
  rw [flagFaceSum_single_of_two_le (by rw [card_pair hab]) 1, one_smul, sum_pair hab, ha, hb,
    erase_insert (by simpa using hab), erase_insert_of_ne hab, erase_singleton,
    insert_empty]
  simp only [pow_zero, one_smul, pow_one, neg_smul]
  abel

/-- For `v ∈ s`, the coefficient of the face `s.erase v` in the faces of a set `s` with at least
two elements is `(-1) ^ #{j ∈ s | j < v}`. -/
lemma flagFaceSum_single_apply_erase {s : Finset α} (hs : 2 ≤ #s) {v : α} (hv : v ∈ s) (n : ℤ) :
    flagFaceSum (Finsupp.single s n) (s.erase v) = (-1) ^ #{j ∈ s | j < v} * n := by
  rw [flagFaceSum_single_of_two_le hs, smul_apply, sum_apply, Finset.sum_eq_single v]
  · simp [mul_comm]
  · intro w hw hwv
    rw [smul_apply, Finsupp.single_eq_of_ne fun h => hwv ((erase_inj s hw).mp h.symm),
      smul_zero]
  · exact fun h => absurd hv h

/-- The faces of the edge `univ = {0, 1}` of `Fin 2`, the interval `[0, 1]`: its boundary is
`[1] - [0]`. -/
lemma flagFaceSum_single_univ_fin_two :
    flagFaceSum (Finsupp.single (univ : Finset (Fin 2)) 1) =
      Finsupp.single {1} 1 - Finsupp.single {0} 1 := by
  rw [univ_fin2, flagFaceSum_single_pair Fin.zero_lt_one]

/-- The part of the boundary `[1] - [0]` of the interval `univ = {0, 1}` of `Fin 2` on the
simplex on the vertex `0` is `-[0]`. -/
lemma filter_mem_simplex_zero_flagFaceSum_single_univ_fin_two
    [DecidablePred (· ∈ PreAbstractSimplicialComplex.simplex {(0 : Fin 2)})] :
    (flagFaceSum (Finsupp.single (univ : Finset (Fin 2)) 1)).filter
        (· ∈ PreAbstractSimplicialComplex.simplex {(0 : Fin 2)}) =
      -Finsupp.single {0} 1 := by
  rw [flagFaceSum_single_univ_fin_two, Finsupp.filter_sub,
    Finsupp.filter_single_of_neg _ (by simp), Finsupp.filter_single_of_pos _ (by simp), zero_sub]

/-- The part of the boundary `[1] - [0]` of the interval `univ = {0, 1}` of `Fin 2` on the
simplex on the vertex `1` is `[1]`. -/
lemma filter_mem_simplex_one_flagFaceSum_single_univ_fin_two
    [DecidablePred (· ∈ PreAbstractSimplicialComplex.simplex {(1 : Fin 2)})] :
    (flagFaceSum (Finsupp.single (univ : Finset (Fin 2)) 1)).filter
        (· ∈ PreAbstractSimplicialComplex.simplex {(1 : Fin 2)}) =
      Finsupp.single {1} 1 := by
  rw [flagFaceSum_single_univ_fin_two, Finsupp.filter_sub,
    Finsupp.filter_single_of_pos _ (by simp), Finsupp.filter_single_of_neg _ (by simp), sub_zero]

/-- The face operator applied to `f` vanishes at each set that lies in no set of the support of
`f`. -/
lemma flagFaceSum_apply_eq_zero {f : Finset α →₀ ℤ} {ρ : Finset α}
    (h : ∀ s ∈ f.support, ¬ρ ⊆ s) : flagFaceSum f ρ = 0 := by
  rw [flagFaceSum_def, Finsupp.linearCombination_apply, Finsupp.sum, sum_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [smul_apply]
  split_ifs
  · rw [sum_apply, Finset.sum_eq_zero, smul_zero]
    intro v _
    rw [smul_apply,
      Finsupp.single_eq_of_ne fun he : ρ = s.erase v => h s hs (he ▸ erase_subset v s), smul_zero]
  · rw [zero_apply, smul_zero]

/-- Filtering `f` by a predicate that holds on every set of its support containing `ρ` does not
change the face operator at `ρ`. -/
lemma flagFaceSum_filter_apply {f : Finset α →₀ ℤ} {p : Finset α → Prop} [DecidablePred p]
    {ρ : Finset α} (h : ∀ s ∈ f.support, ρ ⊆ s → p s) :
    flagFaceSum (f.filter p) ρ = flagFaceSum f ρ := by
  conv_rhs => rw [← Finsupp.filter_add_filter_not f p]
  rw [map_add, add_apply, flagFaceSum_apply_eq_zero (f := f.filter fun s => ¬p s), add_zero]
  intro s hs hρs
  rw [Finsupp.mem_support_filter] at hs
  exact hs.2 (h s hs.1 hρs)

/-- The face operator squares to zero: `∂ ∘ ∂ = 0` on functions on finite sets. -/
@[simp]
theorem flagFaceSum_flagFaceSum (f : Finset α →₀ ℤ) : flagFaceSum (flagFaceSum f) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | single s n =>
    rcases le_or_gt #s 1 with h1 | h1
    · rw [flagFaceSum_single_of_card_le_one h1, map_zero]
    rw [flagFaceSum_single_of_two_le h1, map_zsmul, map_sum]
    rcases (show 2 ≤ #s from h1).eq_or_lt with h2 | h3
    · refine smul_eq_zero_of_right _ (sum_eq_zero fun v hv ↦ ?_)
      rw [map_zsmul, flagFaceSum_single_of_card_le_one (by rw [card_erase_of_mem hv]; omega),
        smul_zero]
    refine smul_eq_zero_of_right _ ?_
    have hF : ∀ v ∈ s, ((-1 : ℤ) ^ #{j ∈ s | j < v}) •
        flagFaceSum (Finsupp.single (s.erase v) 1) =
          ∑ w ∈ s.erase v, ((-1 : ℤ) ^ #{j ∈ s | j < v} * (-1) ^ #{j ∈ s.erase v | j < w}) •
            Finsupp.single ((s.erase v).erase w) 1 := fun v hv ↦ by
      rw [flagFaceSum_single_of_two_le (by rw [card_erase_of_mem hv]; omega), one_smul,
        smul_sum]
      simp only [mul_smul]
    simp only [map_zsmul]
    rw [sum_congr rfl hF]
    exact sum_sum_erase_eq_zero s fun v hv w hw hvw ↦ by
      rw [Finset.neg_one_pow_card_filter_lt_mul_erase hv hw hvw, erase_right_comm, neg_smul,
        neg_add_cancel]

/-- The face operator squares to zero, as a composition of linear maps. -/
@[simp]
theorem flagFaceSum_comp_flagFaceSum :
    (flagFaceSum : (Finset α →₀ ℤ) →ₗ[ℤ] (Finset α →₀ ℤ)) ∘ₗ flagFaceSum = 0 :=
  LinearMap.ext flagFaceSum_flagFaceSum

/-! ### The `0`-chain that is `1` on each element of a finite set -/

omit [LinearOrder α] in
/-- The function on finite sets of `α` that is `1` at the singleton `{v}` of each `v ∈ s` and `0`
elsewhere: the `0`-chain that is `1` on each vertex of `s`. -/
def singletonIndicator (s : Finset α) : Finset α →₀ ℤ :=
  ∑ v ∈ s, Finsupp.single {v} 1

omit [LinearOrder α] in
lemma singletonIndicator_def (s : Finset α) :
    singletonIndicator s = ∑ v ∈ s, Finsupp.single {v} 1 := (rfl)

omit [LinearOrder α] in
/-- The value of `singletonIndicator s` at a singleton `{v}` is `1` if `v ∈ s` and `0` otherwise. -/
@[simp]
lemma singletonIndicator_apply_singleton [DecidableEq α] (s : Finset α) (v : α) :
    singletonIndicator s {v} = if v ∈ s then 1 else 0 := by
  simp [singletonIndicator_def, Finsupp.single_apply]

omit [LinearOrder α] in
/-- The support of `singletonIndicator s` is the set of singletons of the elements of `s`. -/
lemma support_singletonIndicator (s : Finset α) :
    (singletonIndicator s).support = s.map ⟨singleton, singleton_injective⟩ := by
  classical
  rw [singletonIndicator_def, Finsupp.support_sum_eq_biUnion _ fun i j hij ↦ by simpa using hij]
  ext
  simp [eq_comm]

/-- The face operator sends `singletonIndicator s` to `0`. -/
@[simp]
lemma flagFaceSum_singletonIndicator (s : Finset α) :
    flagFaceSum (singletonIndicator s) = 0 := by
  rw [singletonIndicator_def, map_sum]
  exact sum_eq_zero fun v _ ↦ flagFaceSum_single_of_card_le_one (card_singleton v).le _

variable {β : Type*} [LinearOrder β]

/-- The face operator commutes with the pushforward along an embedding `e` of the vertices, on
functions `x` such that `e` is strictly monotone on each set in the support of `x`. -/
theorem flagFaceSum_mapDomain_map (e : α ↪ β) {x : Finset α →₀ ℤ}
    (hx : ∀ s ∈ x.support, StrictMonoOn e s) :
    flagFaceSum (Finsupp.mapDomain (Finset.map e) x) =
      Finsupp.mapDomain (Finset.map e) (flagFaceSum x) := by
  classical
  have key : ∀ s ∈ x.support, flagFaceSum (Finsupp.single (s.map e) (1 : ℤ)) =
      Finsupp.mapDomain (Finset.map e) (flagFaceSum (Finsupp.single s 1)) := by
    intro s hs
    rcases le_or_gt 2 #s with h2 | h2
    · rw [flagFaceSum_single_of_two_le (by rwa [card_map]), flagFaceSum_single_of_two_le h2,
        one_smul, one_smul, Finsupp.mapDomain_finsetSum, sum_map]
      refine sum_congr rfl fun v hv ↦ ?_
      rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single, map_erase, filter_map, card_map]
      congr 3
      exact filter_congr fun w hw ↦ (hx s hs).lt_iff_lt hw hv
    · rw [flagFaceSum_single_of_card_le_one (by rw [card_map]; omega),
        flagFaceSum_single_of_card_le_one (by omega), Finsupp.mapDomain_zero]
  conv_lhs => rw [← x.sum_single]
  conv_rhs => rw [← x.sum_single]
  simp only [Finsupp.sum, Finsupp.mapDomain_finsetSum, map_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [← Finsupp.smul_single_one, Finsupp.mapDomain_smul, Finsupp.mapDomain_single, map_zsmul,
    map_zsmul, Finsupp.mapDomain_smul, key s hs]

/-- The face operator commutes with a relabelling `e` of the vertices on functions `x` such that
`e` is strictly monotone on each set in the support of `x`. -/
theorem flagFaceSum_domCongr_finsetCongr (e : α ≃ β) {x : Finset α →₀ ℤ}
    (hx : ∀ s ∈ x.support, StrictMonoOn e s) :
    flagFaceSum (Finsupp.domCongr (Equiv.finsetCongr e) x) =
      Finsupp.domCongr (Equiv.finsetCongr e) (flagFaceSum x) := by
  rw [Finsupp.domCongr_finsetCongr, Finsupp.domCongr_finsetCongr, flagFaceSum_mapDomain_map _ hx]

/-- On a flag of `S × T`, the relabelling `toLex ∘ ofLinearExtension` of the vertices from
`LinearExtension (S × T)` to `S ×ₗ T` is strictly increasing: on a flag the order of the linear
extension is the product order, which the lexicographic order extends. -/
theorem IsFlag.strictMonoOn_toLex {S T : Type*} [PartialOrder S] [PartialOrder T]
    {s : Finset (LinearExtension (S × T))} (hs : IsFlag s) :
    StrictMonoOn (linearExtensionEquiv.symm.trans (toLex : S × T ≃ S ×ₗ T)) s := by
  rw [Equiv.coe_trans, coe_linearExtensionEquiv_symm]
  intro a ha b hb hab
  refine Prod.Lex.toLex_strictMono (lt_of_le_of_ne (hs.le_iff ha hb |>.1 hab.le) ?_)
  exact fun h ↦ hab.ne (ofLinearExtension_injective h)

/-- On a flag of `S × T`, the relabelling `toLex ∘ ofLinearExtension` of the vertices is strictly
increasing also when `S ×ₗ T` is read in its linear extension, as `toLex.linearExtensionCongr`
(`TauCeti.IntervalDiagram.IsFlag.strictMonoOn_toLex`), as
`TauCeti.IntervalDiagram.staircaseSum_finsetCongr` asks of a relabelling. -/
theorem IsFlag.strictMonoOn_linearExtensionCongr_toLex {S T : Type*} [PartialOrder S]
    [PartialOrder T] {s : Finset (LinearExtension (S × T))} (hs : IsFlag s) :
    StrictMonoOn (toLex : S × T ≃ S ×ₗ T).linearExtensionCongr s := by
  rw [Equiv.linearExtensionCongr_def, ← Equiv.trans_assoc, Equiv.coe_trans,
    coe_linearExtensionEquiv]
  exact TauCeti.strictMono_toLinearExtension.comp_strictMonoOn hs.strictMonoOn_toLex

/-- The face operator commutes with the relabelling `toLex ∘ ofLinearExtension` of the vertices
from `LinearExtension (S × T)` to `S ×ₗ T` on functions supported on flags: on a flag the order of
the linear extension, the product order and the lexicographic order agree. -/
theorem flagFaceSum_domCongr_finsetCongr_toLex {S T : Type*} [LinearOrder S] [LinearOrder T]
    {x : Finset (LinearExtension (S × T)) →₀ ℤ} (hx : ∀ s ∈ x.support, IsFlag s) :
    flagFaceSum (Finsupp.domCongr
        (Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex)) x) =
      Finsupp.domCongr (Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex))
        (flagFaceSum x) :=
  flagFaceSum_domCongr_finsetCongr _ fun s hs ↦ (hx s hs).strictMonoOn_toLex

/-- The face operator commutes with the identification of a linear order with its linear
extension. -/
theorem flagFaceSum_domCongr_finsetCongr_linearExtensionEquiv (x : Finset α →₀ ℤ) :
    flagFaceSum (Finsupp.domCongr (Equiv.finsetCongr linearExtensionEquiv) x) =
      Finsupp.domCongr (Equiv.finsetCongr linearExtensionEquiv) (flagFaceSum x) :=
  flagFaceSum_domCongr_finsetCongr linearExtensionEquiv fun _ _ ↦ by
    rw [coe_linearExtensionEquiv]
    exact TauCeti.strictMono_toLinearExtension.strictMonoOn _

/-- The faces of a set with `p + 1 ≥ 2` elements, indexed by the position of the removed vertex
in increasing order. -/
lemma flagFaceSum_single_eq_sum_fin {s : Finset α} {p : ℕ} (hs : #s = p + 1) (hp : 1 ≤ p)
    (n : ℤ) :
    flagFaceSum (Finsupp.single s n) =
      n • ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
        Finsupp.single (s.erase (s.orderEmbOfFin hs i)) 1 := by
  have h := sum_map univ (s.orderEmbOfFin hs).toEmbedding fun v ↦
    (-1 : ℤ) ^ #{j ∈ s | j < v} • Finsupp.single (s.erase v) (1 : ℤ)
  rw [map_orderEmbOfFin_univ] at h
  rw [flagFaceSum_single_of_two_le (by omega), h]
  simp only [RelEmbedding.coe_toEmbedding, card_filter_lt_orderEmbOfFin]

end Face

/-- In the linear extension of a linear order, every nonempty finite set is a flag. -/
lemma IsFlag.of_nonempty {S : Type*} [LinearOrder S] {s : Finset (LinearExtension S)}
    (hs : s.Nonempty) : IsFlag s :=
  ⟨hs, fun _ _ _ _ ↦ le_total _ _⟩

/-! ### The signed staircase sum -/

variable {S : Type w₁} {T : Type w₂} [PartialOrder S] [PartialOrder T]

/-- The *signed staircase sum* of finite sets `σ` of `LinearExtension S` and `τ` of
`LinearExtension T` with `p + 1` and `q + 1` elements: the sum, over the `(p, q)`-shuffles `c`,
of `sign c.shufflePerm • Finsupp.single (staircaseFlag hσ hτ hc) 1` (`staircaseSum_eq`). It is
`0` when `σ` or `τ` is empty. -/
def staircaseSum (σ : Finset (LinearExtension S)) (τ : Finset (LinearExtension T)) :
    Finset (LinearExtension (S × T)) →₀ ℤ :=
  if h : 0 < #σ ∧ 0 < #τ then
    ∑ c : {c : Finset (Fin (#σ - 1 + (#τ - 1))) // #c = #σ - 1},
      ((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) •
        Finsupp.single (staircaseFlag (p := #σ - 1) (q := #τ - 1)
          (Nat.sub_add_cancel h.1).symm (Nat.sub_add_cancel h.2).symm c.property) 1
  else 0

/-- The signed staircase sum of sets with `p + 1` and `q + 1` elements, as a sum over the
`(p, q)`-shuffles. -/
lemma staircaseSum_eq {σ : Finset (LinearExtension S)} {τ : Finset (LinearExtension T)}
    {p q : ℕ} (hσ : #σ = p + 1) (hτ : #τ = q + 1) :
    staircaseSum σ τ = ∑ c : {c : Finset (Fin (p + q)) // #c = p},
      ((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) •
        Finsupp.single (staircaseFlag hσ hτ c.property) 1 := by
  obtain rfl : p = #σ - 1 := by omega
  obtain rfl : q = #τ - 1 := by omega
  rw [staircaseSum, dite_eq_left (by omega)]

/-- Each set in the support of the signed staircase sum of sets `σ` and `τ` with `p + 1` and
`q + 1` elements is the staircase flag of `σ` and `τ` along some `(p, q)`-shuffle. -/
lemma exists_eq_staircaseFlag_of_mem_support_staircaseSum {σ : Finset (LinearExtension S)}
    {τ : Finset (LinearExtension T)} {p q : ℕ} (hσ : #σ = p + 1) (hτ : #τ = q + 1)
    {ρ : Finset (LinearExtension (S × T))} (hρ : ρ ∈ (staircaseSum σ τ).support) :
    ∃ (c : Finset (Fin (p + q))) (hc : #c = p), ρ = staircaseFlag hσ hτ hc := by
  classical
  rw [staircaseSum_eq hσ hτ] at hρ
  obtain ⟨c, -, hc⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hρ)
  exact ⟨c, c.property,
    mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hc))⟩

/-- For flags `σ` and `τ`, the coefficient of the signed staircase sum of `σ` and `τ` at the
staircase flag along the `(p, q)`-shuffle `c` is the sign of `c`: distinct shuffles give distinct
staircase flags (`staircaseFlag_inj`). -/
lemma staircaseSum_apply_staircaseFlag {σ : Finset (LinearExtension S)}
    {τ : Finset (LinearExtension T)} (hσ' : IsFlag σ) (hτ' : IsFlag τ) {p q : ℕ}
    (hσ : #σ = p + 1) (hτ : #τ = q + 1) {c : Finset (Fin (p + q))} (hc : #c = p) :
    staircaseSum σ τ (staircaseFlag hσ hτ hc) =
      ((Equiv.Perm.sign c.shufflePerm : ℤˣ) : ℤ) := by
  classical
  rw [staircaseSum_eq hσ hτ, sum_apply,
    sum_eq_single (⟨c, hc⟩ : {c : Finset (Fin (p + q)) // #c = p})]
  · rw [smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · rintro c' - hc'
    rw [smul_apply, Finsupp.single_eq_of_ne, smul_zero]
    exact fun h ↦ hc' (Subtype.ext ((staircaseFlag_inj hσ' hτ' hσ hτ hc c'.property).1 h).symm)
  · simp

/-- Each set in the support of a signed staircase sum is a flag. -/
lemma isFlag_of_mem_support_staircaseSum {σ : Finset (LinearExtension S)}
    {τ : Finset (LinearExtension T)} (hσ : IsFlag σ) (hτ : IsFlag τ)
    {ρ : Finset (LinearExtension (S × T))} (hρ : ρ ∈ (staircaseSum σ τ).support) : IsFlag ρ := by
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_one.2 hσ.nonempty.card_pos
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_one.2 hτ.nonempty.card_pos
  obtain ⟨c, hc, rfl⟩ := exists_eq_staircaseFlag_of_mem_support_staircaseSum hp hq hρ
  exact isFlag_staircaseFlag hσ hτ hp hq hc

/-- Each set in the support of the signed staircase sum of flags `σ` and `τ` with `p + 1` and
`q + 1` elements is a flag with `p + q + 1` elements, whose interval lies in the interval of
`S × T` with factors the intervals of `σ` and `τ`. -/
lemma exists_isFlag_of_mem_support_staircaseSum {σ : Finset (LinearExtension S)}
    {τ : Finset (LinearExtension T)} (hσ' : IsFlag σ) (hτ' : IsFlag τ) {p q m : ℕ}
    (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hm : p + q = m) {ρ : Finset (LinearExtension (S × T))}
    (hρ : ρ ∈ (staircaseSum σ τ).support) :
    ∃ hρ' : IsFlag ρ, #ρ = m + 1 ∧
      flagInterval hρ' ≤ NonemptyInterval.prodEquiv.symm (flagInterval hσ', flagInterval hτ') := by
  obtain ⟨c, hc, rfl⟩ := exists_eq_staircaseFlag_of_mem_support_staircaseSum hσ hτ hρ
  exact ⟨isFlag_staircaseFlag hσ' hτ' hσ hτ hc, by rw [card_staircaseFlag, hm],
    (flagInterval_staircaseFlag hσ' hτ' hσ hτ hc).le⟩

/-- The signed staircase sum vanishes when the first set is empty. -/
@[simp]
lemma staircaseSum_empty_left (τ : Finset (LinearExtension T)) :
    staircaseSum (∅ : Finset (LinearExtension S)) τ = 0 := by
  rw [staircaseSum, dite_eq_right (by simp)]

/-- The signed staircase sum vanishes when the second set is empty. -/
@[simp]
lemma staircaseSum_empty_right (σ : Finset (LinearExtension S)) :
    staircaseSum σ (∅ : Finset (LinearExtension T)) = 0 := by
  rw [staircaseSum, dite_eq_right (by simp)]

/-- Both sets are nonempty when the signed staircase sum of `σ` and `τ` has a set in its
support. -/
lemma nonempty_and_nonempty_of_mem_support_staircaseSum {σ : Finset (LinearExtension S)}
    {τ : Finset (LinearExtension T)} {ρ : Finset (LinearExtension (S × T))}
    (hρ : ρ ∈ (staircaseSum σ τ).support) : σ.Nonempty ∧ τ.Nonempty := by
  refine ⟨ne_empty_iff_nonempty.1 ?_, ne_empty_iff_nonempty.1 ?_⟩ <;> rintro rfl <;> simp at hρ

/-- Relabelling the vertices of `σ` and `τ` along equivalences `e : S ≃ S'` and `e' : T ≃ T'`
that are strictly increasing on `σ` and on `τ` for the orders of the linear extensions relabels
the signed staircase sum along `e × e'`. -/
theorem staircaseSum_finsetCongr {S' T' : Type*} [PartialOrder S'] [PartialOrder T']
    {σ : Finset (LinearExtension S)} {τ : Finset (LinearExtension T)} (e : S ≃ S') (e' : T ≃ T')
    (he : StrictMonoOn e.linearExtensionCongr σ)
    (he' : StrictMonoOn e'.linearExtensionCongr τ) :
    staircaseSum (Equiv.finsetCongr e.linearExtensionCongr σ)
      (Equiv.finsetCongr e'.linearExtensionCongr τ) =
      Finsupp.domCongr (Equiv.finsetCongr (e.prodCongr e').linearExtensionCongr)
        (staircaseSum σ τ) := by
  rcases σ.eq_empty_or_nonempty with rfl | hσ0
  · simp [staircaseSum_empty_left]
  rcases τ.eq_empty_or_nonempty with rfl | hτ0
  · simp [staircaseSum_empty_right]
  obtain ⟨p, hσ⟩ := Nat.exists_eq_add_one.2 hσ0.card_pos
  obtain ⟨q, hτ⟩ := Nat.exists_eq_add_one.2 hτ0.card_pos
  have hσ' : #(Equiv.finsetCongr e.linearExtensionCongr σ) = p + 1 := by
    rw [Equiv.finsetCongr_apply, card_map, hσ]
  have hτ' : #(Equiv.finsetCongr e'.linearExtensionCongr τ) = q + 1 := by
    rw [Equiv.finsetCongr_apply, card_map, hτ]
  rw [staircaseSum_eq hσ' hτ', staircaseSum_eq hσ hτ]
  simp only [map_sum, map_zsmul, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
    finsetCongr_staircaseFlag e e' he he' hσ hτ hσ' hτ']

/-- The faces of the signed staircase sum of flags `σ` and `τ` with `p + 1` and `q + 1` vertices,
`1 ≤ p + q`: the face of the staircase flag along `c` that removes its `k`-th vertex comes with the
sign `sign c.shufflePerm * (-1) ^ k`, since exactly `k` vertices of the flag lie before that
vertex. -/
theorem flagFaceSum_staircaseSum {σ : Finset (LinearExtension S)}
    {τ : Finset (LinearExtension T)} (hσ' : IsFlag σ) (hτ' : IsFlag τ) {p q : ℕ}
    (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hpq : 1 ≤ p + q) :
    flagFaceSum (staircaseSum σ τ) = ∑ c : {c : Finset (Fin (p + q)) // #c = p},
      ∑ k : Fin (p + q + 1), ((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) •
        ((-1 : ℤ) ^ (k : ℕ) • Finsupp.single
          ((staircaseFlag hσ hτ c.property).erase (staircaseVertex hσ hτ c.property k)) 1) := by
  rw [staircaseSum_eq hσ hτ, map_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [map_zsmul, flagFaceSum_single_of_two_le (by rw [card_staircaseFlag]; omega), one_smul,
    smul_sum]
  rw [staircaseFlag_def, sum_image fun k _ l _ h ↦ staircaseVertex_injective hσ hτ c.property h,
    ← staircaseFlag_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← orderEmbOfFin_staircaseFlag hσ' hτ' hσ hτ c.property, card_filter_lt_orderEmbOfFin]

/-! ### Faces at the corners -/

/-- The corners of a `(p, q)`-shuffle `c` with `q ≥ 1` are the vertices `i.succ.castSucc` after
the positions `i : Fin (p + q)` such that exactly one of `i.castSucc` and `i.succ` is in `c`. -/
private lemma filter_corner_eq_map {p q : ℕ} (c : Finset (Fin (p + (q + 1)))) :
    ({k : Fin (p + (q + 1) + 1) | ∃ l l' : Fin (p + (q + 1)), l.val + 1 = k.val ∧
        l'.val = k.val ∧ (l ∈ c ↔ l' ∉ c)} : Finset _) =
      ({i : Fin (p + q) | i.castSucc ∈ c ↔ i.succ ∉ c} : Finset _).map
        ⟨fun i ↦ i.succ.castSucc, (Fin.castSucc_injective _).comp (Fin.succ_injective _)⟩ := by
  ext k
  simp only [mem_filter, mem_univ, true_and, mem_map]
  constructor
  · rintro ⟨l, l', hl, hl', h⟩
    refine ⟨⟨l, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
    rwa [show (⟨l, _⟩ : Fin (p + q)).castSucc = l from Fin.ext rfl,
      show (⟨l, _⟩ : Fin (p + q)).succ = l' from Fin.ext (by simp; omega)]
  · rintro ⟨i, h, rfl⟩
    exact ⟨i.castSucc, i.succ, by simp, by simp, h⟩

/-- The faces of staircase flags at an inner corner cancel in pairs. Call `k : Fin (p + q + 1)` a
corner of the `(p, q)`-shuffle `c` when the positions `k - 1` and `k` both lie in `Fin (p + q)`
and exactly one of them is in `c`. Summed over the shuffles `c` and their corners `k`, the faces
of the expansion `flagFaceSum_staircaseSum` vanish: the face at `k` along `c` is the face at `k`
along the shuffle that exchanges the positions `k - 1` and `k` (`erase_staircaseFlag_map_swap`),
which has the opposite sign (`Finset.sign_shufflePerm_map_swap`). -/
theorem sum_sum_corner_staircaseFlag_erase_eq_zero {σ : Finset (LinearExtension S)}
    {τ : Finset (LinearExtension T)} {p q : ℕ} (hσ : #σ = p + 1) (hτ : #τ = q + 1) :
    ∑ c : {c : Finset (Fin (p + q)) // #c = p},
      ∑ k ∈ {k : Fin (p + q + 1) | ∃ l l' : Fin (p + q), l.val + 1 = k.val ∧ l'.val = k.val ∧
          (l ∈ c.val ↔ l' ∉ c.val)},
        ((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) •
          ((-1 : ℤ) ^ (k : ℕ) • Finsupp.single (M := ℤ)
            ((staircaseFlag hσ hτ c.property).erase (staircaseVertex hσ hτ c.property k)) 1) =
      0 := by
  rcases q with _ | q
  · -- With no steps in the second factor, every position is in `c`: there is no corner.
    refine sum_eq_zero fun c _ ↦ sum_eq_zero fun k hk ↦ ?_
    have hc : c.val = univ := (card_eq_iff_eq_univ _).1 (by simpa using c.property)
    obtain ⟨l, l', -, -, h⟩ := (mem_filter.1 hk).2
    simp [hc] at h
  simp_rw [filter_corner_eq_map, sum_map, Function.Embedding.coeFn_mk, sum_filter]
  rw [← Fintype.sum_prod_type', ← sum_filter]
  -- Pair `(c, i)` with the shuffle that exchanges the positions `i.castSucc` and `i.succ`.
  refine sum_involution (fun x _ ↦ (⟨x.1.val.map (Equiv.swap x.2.castSucc x.2.succ).toEmbedding,
      (card_map _).trans x.1.property⟩, x.2)) (fun x hx ↦ ?_) (fun x hx _ h ↦ ?_) (fun x hx ↦ ?_)
    (fun x _ ↦ ?_)
  · rw [erase_staircaseFlag_map_swap hσ hτ x.1.property x.2,
      Finset.sign_shufflePerm_map_swap _ (mem_filter.1 hx).2]
    simp only [Units.val_neg, neg_smul, add_neg_cancel]
  · have h' := congrArg (fun y ↦ x.2.castSucc ∈ y.1.val) h
    have hx' := (mem_filter.1 hx).2
    simp only [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_left, eq_iff_iff] at h'
    tauto
  · have hx' := (mem_filter.1 hx).2
    simp only [mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.symm_swap,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    tauto
  · ext1
    · refine Subtype.ext (ext fun a ↦ ?_)
      simp only [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_self]
    · rfl

/-! ### Faces at vertices inside runs of steps in the first factor -/

section Fst

variable {σ : Finset (LinearExtension S)} {τ : Finset (LinearExtension T)} {p q : ℕ}

/-- A `(p + 1, q)`-shuffle that has the position `k`, renamed along `finCongr`, is obtained from
a `(p, q)`-shuffle by inserting the step `k`. -/
private lemma exists_map_insert_map_succAboveEmb
    (c : {c : Finset (Fin (p + 1 + q)) // #c = p + 1}) (k : Fin (p + q + 1))
    (hk : finCongr (Nat.add_right_comm p q 1) k ∈ c.val) :
    ∃ c' : {c : Finset (Fin (p + q)) // #c = p},
      (insert k (c'.val.map k.succAboveEmb)).map
        (finCongr (Nat.add_right_comm p q 1)).toEmbedding = c.val ∧
      ∀ l, l ∈ c'.val ↔ finCongr (Nat.add_right_comm p q 1) (k.succAbove l) ∈ c.val := by
  set c₀ := c.val.map (finCongr (Nat.add_right_comm p q 1)).symm.toEmbedding
  have hk₀ : k ∈ c₀ := by simpa [c₀] using hk
  have h₀ := insert_map_preimage_succAbove c₀ hk₀
  have hcard : #(c₀.preimage k.succAbove Fin.succAbove_right_injective.injOn) = p := by
    have := card_insert_map_succAboveEmb (c₀.preimage k.succAbove
      Fin.succAbove_right_injective.injOn) k
    rw [h₀] at this
    have hc₀ : #c₀ = p + 1 := by rw [card_map, c.property]
    omega
  refine ⟨⟨_, hcard⟩, ?_, fun l ↦ ?_⟩
  · rw [h₀]
    ext x
    simp [c₀]
  · simp [c₀]

/-- The faces of the staircase flags at their first vertex, when the first step is taken in the
first factor: inserting a first step in `S` into a `(p, q)`-shuffle and removing the first
vertex gives the staircase flag of the face of `σ` without `s₀`, with the same sign. -/
private lemma sum_erase_staircaseVertex_zero (hσ : #σ = p + 1 + 1) (hτ : #τ = q + 1) :
    ∑ c : {c : Finset (Fin (p + q)) // #c = p},
      ((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) •
        Finsupp.single (staircaseFlag (card_erase_orderEmbOfFin hσ 0) hτ c.property) (1 : ℤ) =
    ∑ c : {c : Finset (Fin (p + 1 + q)) // #c = p + 1} with
        ∀ l : Fin (p + 1 + q), (l.val + 1 = 0 ∨ l.val = 0) → l ∈ c.val,
      ((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) •
        Finsupp.single ((staircaseFlag hσ hτ c.property).erase
          (staircaseVertex hσ hτ c.property 0)) 1 := by
  let e : {c : Finset (Fin (p + q + 1)) // #c = p + 1} ≃
      {c : Finset (Fin (p + 1 + q)) // #c = p + 1} :=
    (Equiv.finsetCongr (finCongr (Nat.add_right_comm p q 1))).subtypeEquiv (by simp)
  refine (sum_congr rfl fun c _ ↦ ?_).trans ((sum_filter_subtype_card_insert_map_succAboveEmb 0
    fun c ↦ ((Equiv.Perm.sign (e c).val.shufflePerm : ℤˣ) : ℤ) •
      Finsupp.single ((staircaseFlag hσ hτ (e c).property).erase
        (staircaseVertex hσ hτ (e c).property 0)) 1).trans
    (sum_equiv e (fun c ↦ ?_) fun _ _ ↦ rfl))
  · simp only [e, Equiv.subtypeEquiv_apply, Equiv.finsetCongr_apply]
    rw [staircaseFlag_insert_map_succAboveEmb_zero_erase_zero hσ hτ c.property _
      (card_erase_orderEmbOfFin hσ 0),
      sign_shufflePerm_map_finCongr, sign_shufflePerm_insert_map_succAboveEmb_eq_staircaseSnd]
    simp
  · simp only [e, mem_filter, mem_univ, true_and, Equiv.subtypeEquiv_apply,
      Equiv.finsetCongr_apply]
    refine ⟨fun h l hl ↦ mem_map_equiv.2 ?_, fun h ↦ by simpa using h ⟨0, by omega⟩ (Or.inr rfl)⟩
    convert h using 1
    ext
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_zero]
    omega

/-- The sign of a face of a staircase flag after a step: inserting a step in `S` at the position
`k = staircaseStep hc j` of the `j`-th step in `S` multiplies the sign of the shuffle by
`(-1) ^ (k - j)`, which with the sign `(-1) ^ (k + 1)` of the face leaves `(-1) ^ (j + 1)`; the
face is the staircase flag of the face of `σ` without `s_(j + 1)`. -/
private lemma sign_smul_erase_staircaseVertex_staircaseStep (hσ : #σ = p + 1 + 1)
    (hτ : #τ = q + 1) (c : {c : Finset (Fin (p + q)) // #c = p}) (j : Fin (p + 1))
    (hc : #((insert (staircaseStep c.property j)
      (c.val.map (staircaseStep c.property j).succAboveEmb)).map
        (finCongr (Nat.add_right_comm p q 1)).toEmbedding) = p + 1) :
    ((Equiv.Perm.sign ((insert (staircaseStep c.property j)
      (c.val.map (staircaseStep c.property j).succAboveEmb)).map
        (finCongr (Nat.add_right_comm p q 1)).toEmbedding).shufflePerm : ℤˣ) : ℤ) •
      ((-1 : ℤ) ^ ((staircaseStep c.property j : ℕ) + 1) •
        Finsupp.single ((staircaseFlag hσ hτ hc).erase (staircaseVertex hσ hτ hc
          (finCongr (Nat.add_right_comm p q 1) (staircaseStep c.property j)).succ)) (1 : ℤ)) =
    (-1 : ℤ) ^ ((j : ℕ) + 1) • (((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) •
      Finsupp.single (staircaseFlag (card_erase_orderEmbOfFin hσ j.succ) hτ c.property)
        (1 : ℤ)) := by
  rw [show (finCongr (Nat.add_right_comm p q 1) (staircaseStep c.property j)).succ =
      Fin.cast (by omega) (staircaseStep c.property j).succ from Fin.ext (by simp),
    staircaseFlag_insert_map_succAboveEmb_staircaseStep_erase_succ hσ hτ c.property j _
      (card_erase_orderEmbOfFin hσ j.succ), smul_smul, smul_smul, sign_shufflePerm_map_finCongr,
    sign_shufflePerm_insert_map_succAboveEmb_eq_staircaseSnd]
  congr 1
  have hK := staircaseFst_add_staircaseSnd c.val (staircaseStep c.property j)
  rw [staircaseFst_staircaseStep] at hK
  have h2 : ((-1 : ℤ) ^ staircaseSnd c.val (staircaseStep c.property j)) *
      (-1) ^ staircaseSnd c.val (staircaseStep c.property j) = 1 :=
    TauCeti.neg_one_pow_mul_neg_one_pow _
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  generalize staircaseSnd c.val (staircaseStep c.property j) = s at hK h2 ⊢
  rw [← hK]
  linear_combination ((-1 : ℤ) ^ ((j : ℕ) + 1) *
    ((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ)) * h2

/-- The faces of the staircase flags at a vertex `k + 1` between two steps in the first factor
(or after a last step in it): they correspond to the pairs of a vertex `s_(j + 1)` of `σ` and a
`(p, q)`-shuffle, by inserting a step in `S` at the position of the `j`-th step in `S`. -/
private lemma sum_erase_staircaseVertex_succ (hσ : #σ = p + 1 + 1) (hτ : #τ = q + 1) :
    ∑ x : Fin (p + 1) × {c : Finset (Fin (p + q)) // #c = p},
      (-1 : ℤ) ^ ((x.1 : ℕ) + 1) • (((Equiv.Perm.sign x.2.val.shufflePerm : ℤˣ) : ℤ) •
        Finsupp.single (staircaseFlag (card_erase_orderEmbOfFin hσ x.1.succ) hτ x.2.property)
          (1 : ℤ)) =
    ∑ x : {c : Finset (Fin (p + 1 + q)) // #c = p + 1} × Fin (p + 1 + q) with
        ∀ l : Fin (p + 1 + q), (l.val = x.2.val ∨ l.val = x.2.val + 1) → l ∈ x.1.val,
      ((Equiv.Perm.sign x.1.val.shufflePerm : ℤˣ) : ℤ) • ((-1 : ℤ) ^ ((x.2 : ℕ) + 1) •
        Finsupp.single ((staircaseFlag hσ hτ x.1.property).erase
          (staircaseVertex hσ hτ x.1.property x.2.succ)) (1 : ℤ)) := by
  refine sum_nbij (fun x ↦ (⟨(insert (staircaseStep x.2.property x.1)
    (x.2.val.map (staircaseStep x.2.property x.1).succAboveEmb)).map
      (finCongr (Nat.add_right_comm p q 1)).toEmbedding,
        by rw [card_map, card_insert_map_succAboveEmb, x.2.property]⟩,
    finCongr (Nat.add_right_comm p q 1) (staircaseStep x.2.property x.1))) ?_ ?_ ?_ ?_
  · rintro ⟨j, c⟩ -
    refine mem_filter.2 ⟨mem_univ _, fun l hl ↦ mem_map_equiv.2
      (mem_insert_map_succAboveEmb_staircaseStep _ _ ?_)⟩
    simp only [finCongr_apply, Fin.val_cast] at hl
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
    omega
  · rintro ⟨j₁, c₁⟩ - ⟨j₂, c₂⟩ - h
    simp only [Prod.mk.injEq, Subtype.mk.injEq, map_inj, EmbeddingLike.apply_eq_iff_eq] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [h₂] at h₁
    obtain rfl : c₁ = c₂ := Subtype.ext (insert_map_succAboveEmb_injective _ h₁)
    have h₃ := congrArg (fun k : Fin (p + q + 1) ↦ staircaseFst c₁.val k) h₂
    simp only [staircaseFst_staircaseStep] at h₃
    exact Prod.ext (Fin.ext h₃) rfl
  · rintro ⟨c, K⟩ hcK
    have hP := (mem_filter.1 hcK).2
    set K₀ := (finCongr (Nat.add_right_comm p q 1)).symm K with hK₀
    obtain ⟨c', h₁, h₂⟩ := exists_map_insert_map_succAboveEmb c K₀
      (by simpa [K₀] using hP K (Or.inl rfl))
    have hstep := staircaseStep_staircaseFst c'.property K₀ fun l hl ↦ (h₂ l).2 (hP _ (Or.inr (by
      rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def, Fin.val_castSucc, hl])]
      simp [K₀, hl])))
    refine ⟨(⟨staircaseFst c'.val K₀, staircaseFst_lt c'.property K₀⟩, c'), by simp,
      Prod.ext (Subtype.ext ?_) ?_⟩
    · dsimp only
      rw [hstep, h₁]
    · dsimp only
      rw [hstep, hK₀, Equiv.apply_symm_apply]
  · rintro ⟨j, c⟩ -
    exact (sign_smul_erase_staircaseVertex_staircaseStep hσ hτ c j _).symm

/-- The faces of the staircase flags of flags `σ` and `τ` with `p + 1` and `q + 1` vertices,
`1 ≤ p + q`, at the vertices `k` whose neighbouring steps (those of the positions `k - 1` and `k`
that exist) are all taken in the first factor, summed with the signs of
`flagFaceSum_staircaseSum`, form the alternating sum of the signed staircase sums of the faces of
`σ` with `τ`. For `p = 0` there is no such vertex, and both sides vanish.

The face at such a vertex `k` is the staircase flag of the face of `σ` without its vertex `sᵢ`,
`i = staircaseFst c k`, along the shuffle that loses the step before `k` (the first step if
`k = 0`), and the signs agree: removing that step changes the sign of the shuffle by
`(-1) ^ (k - i)`. -/
theorem sum_erase_staircaseVertex_fst (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hpq : 1 ≤ p + q) :
    ∑ c : {c : Finset (Fin (p + q)) // #c = p},
      ∑ k : Fin (p + q + 1) with ∀ l : Fin (p + q), (l.val + 1 = k.val ∨ l.val = k.val) → l ∈ c.val,
        ((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) • ((-1 : ℤ) ^ (k : ℕ) •
          Finsupp.single ((staircaseFlag hσ hτ c.property).erase
            (staircaseVertex hσ hτ c.property k)) 1) =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
        staircaseSum (σ.erase (σ.orderEmbOfFin hσ i)) τ := by
  obtain _ | p := p
  · have hσ₀ : σ.erase (σ.orderEmbOfFin hσ 0) = ∅ := card_eq_zero.1 (card_erase_orderEmbOfFin hσ _)
    rw [Fin.sum_univ_one, hσ₀, staircaseSum_empty_left, smul_zero]
    refine sum_eq_zero fun c _ ↦ sum_eq_zero fun k hk ↦ ?_
    have hc : c.val = ∅ := card_eq_zero.1 c.property
    obtain ⟨-, hk⟩ := mem_filter.1 hk
    by_cases h : k.val < 0 + q
    · simpa [hc] using hk ⟨k, h⟩ (Or.inr rfl)
    · simpa [hc] using hk ⟨k.val - 1, by omega⟩ (Or.inl (by simp; omega))
  have hσ' (i : Fin (p + 1 + 1)) : #(σ.erase (σ.orderEmbOfFin hσ i)) = p + 1 :=
    card_erase_orderEmbOfFin hσ _
  conv_lhs => enter [2, c]; rw [sum_filter, Fin.sum_univ_succ]
  rw [sum_add_distrib, Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← sum_filter, staircaseSum_eq (hσ' 0) hτ]
    simpa using (sum_erase_staircaseVertex_zero hσ hτ).symm
  · conv_rhs => enter [2, j]; rw [staircaseSum_eq (hσ' j.succ) hτ, smul_sum]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← sum_filter]
    simpa using (sum_erase_staircaseVertex_succ hσ hτ).symm

end Fst

/-! ### Faces inside runs of steps in the second factor -/

section SndRun

variable {σ : Finset (LinearExtension S)} {τ : Finset (LinearExtension T)} {p q : ℕ}

/-- The faces at the first vertex of the staircase flags whose first step is in the second factor
make up `(-1) ^ p` times the signed staircase sum of `σ` and of `τ` without its first vertex. -/
private lemma sum_erase_staircaseVertex_zero_snd (hσ : #σ = p + 1) (hτ : #τ = q + 1 + 1) :
    ∑ c ∈ univ.filter fun c : {c : Finset (Fin (p + (q + 1))) // #c = p} ↦ 0 ∉ c.val,
      ((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) •
        Finsupp.single ((staircaseFlag hσ hτ c.property).erase
          (staircaseVertex hσ hτ c.property 0)) 1 =
      (-1 : ℤ) ^ p • staircaseSum σ (τ.erase (τ.orderEmbOfFin hτ 0)) := by
  have hτ' : #(τ.erase (τ.orderEmbOfFin hτ 0)) = q + 1 := card_erase_orderEmbOfFin hτ _
  rw [staircaseSum_eq hσ hτ', smul_sum]
  refine (sum_filter_subtype_card_map_succAboveEmb (0 : Fin (p + q + 1)) _).symm.trans
    (sum_congr rfl fun c _ ↦ ?_)
  rw [staircaseFlag_map_succAboveEmb_zero_erase_zero hσ hτ c.property _ hτ',
    sign_shufflePerm_map_succAboveEmb_eq_staircaseFst, c.property]
  simp [mul_smul]

/-- The faces of the staircase flags that remove a vertex after a step in the second factor, which
is not followed by a step in the first factor, make up `(-1) ^ p` times the alternating sum of the
signed staircase sums of `σ` and of `τ` without one of its vertices other than the first. -/
private lemma sum_erase_staircaseVertex_succ_snd (hσ : #σ = p + 1) (hτ : #τ = q + 1 + 1) :
    ∑ x ∈ univ.filter fun x : {c : Finset (Fin (p + (q + 1))) // #c = p} × Fin (p + q + 1) ↦
        ∀ l : Fin (p + (q + 1)), l.val = x.2.val ∨ l.val = x.2.val + 1 → l ∉ x.1.val,
      ((Equiv.Perm.sign x.1.val.shufflePerm : ℤˣ) : ℤ) • ((-1 : ℤ) ^ (x.2.val + 1) •
        Finsupp.single ((staircaseFlag hσ hτ x.1.property).erase
          (staircaseVertex hσ hτ x.1.property x.2.succ)) 1) =
      ∑ j : Fin (q + 1), (-1 : ℤ) ^ p • ((-1 : ℤ) ^ (j.val + 1) •
        staircaseSum σ (τ.erase (τ.orderEmbOfFin hτ j.succ))) := by
  have hτ' (j : Fin (q + 1 + 1)) : #(τ.erase (τ.orderEmbOfFin hτ j)) = q + 1 :=
    card_erase_orderEmbOfFin hτ _
  have e : ∀ j : Fin (q + 1), (-1 : ℤ) ^ p • ((-1 : ℤ) ^ (j.val + 1) •
      staircaseSum σ (τ.erase (τ.orderEmbOfFin hτ j.succ))) =
      ∑ c : {c : Finset (Fin (p + q)) // #c = p}, (-1 : ℤ) ^ p • ((-1 : ℤ) ^ (j.val + 1) •
        (((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) •
          Finsupp.single (staircaseFlag hσ (hτ' j.succ) c.property) 1)) := fun j ↦ by
    rw [staircaseSum_eq hσ (hτ' j.succ), smul_sum, smul_sum]
  rw [sum_congr rfl fun j _ ↦ e j, ← Fintype.sum_prod_type']
  symm
  refine sum_bij'
    (fun x _ ↦
      (⟨x.2.val.map (staircaseStep (card_compl_of_card_eq (by simp) x.2.property) x.1).succAboveEmb,
        by rw [card_map, x.2.property]⟩,
        staircaseStep (card_compl_of_card_eq (by simp) x.2.property) x.1))
    (fun x hx ↦
      (⟨staircaseSnd (x.1.val.preimage x.2.succAbove Fin.succAbove_right_injective.injOn) x.2,
        staircaseSnd_lt (by rw [card_preimage_succAbove _
          ((mem_filter.1 hx).2 x.2 (Or.inl rfl)), x.1.property]) rfl x.2⟩,
       ⟨x.1.val.preimage x.2.succAbove Fin.succAbove_right_injective.injOn,
        by rw [card_preimage_succAbove _ ((mem_filter.1 hx).2 x.2 (Or.inl rfl)), x.1.property]⟩))
    (fun x _ ↦ mem_filter.2 ⟨mem_univ _, fun l hl ↦
      notMem_map_succAboveEmb_staircaseStep_compl _ x.1 hl⟩)
    (fun _ _ ↦ mem_univ _)
    (fun x _ ↦ ?_) (fun x hx ↦ ?_) (fun x _ ↦ ?_)
  · refine Prod.ext (Fin.ext ?_) (Subtype.ext (preimage_succAbove_map_succAboveEmb _ _))
    dsimp only
    rw [preimage_succAbove_map_succAboveEmb, staircaseSnd_staircaseStep_compl]
  · have hk : x.2 ∉ x.1.val := (mem_filter.1 hx).2 x.2 (Or.inl rfl)
    have h := staircaseStep_compl_staircaseSnd
      (card_compl_of_card_eq (s := x.1.val.preimage x.2.succAbove
        Fin.succAbove_right_injective.injOn) (Fintype.card_fin _)
        (by rw [card_preimage_succAbove _ hk, x.1.property])) (k := x.2) fun l hl ↦ by
      rw [mem_preimage]
      refine (mem_filter.1 hx).2 _ (Or.inr ?_)
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simp [hl])), Fin.val_succ, hl]
    refine Prod.ext (Subtype.ext ?_) h
    dsimp only
    rw [h, map_preimage_succAbove _ hk]
  · dsimp only
    rw [staircaseFlag_map_succAboveEmb_staircaseStep_compl_erase_succ hσ hτ x.2.property x.1 _
      (hτ' _), sign_shufflePerm_map_succAboveEmb_eq_staircaseFst, x.2.property]
    have hK := staircaseFst_add_staircaseSnd x.2.val
      (staircaseStep (card_compl_of_card_eq (by simp) x.2.property) x.1)
    rw [staircaseSnd_staircaseStep_compl] at hK
    have hi := (staircaseFst_le_card x.2.val
      (staircaseStep (card_compl_of_card_eq (by simp) x.2.property) x.1)).trans_eq x.2.property
    simp only [smul_smul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    congr 1
    generalize staircaseFst x.2.val
      (staircaseStep (card_compl_of_card_eq (by simp) x.2.property) x.1)
      = i at hK hi
    rw [← hK]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_sub_cancel_left]
    ring

/-- **The faces inside runs of steps in the second factor.** Among the faces of the signed
staircase sum of `σ` and `τ`, with `p + 1` and `q + 2` vertices, in the expansion
`flagFaceSum_staircaseSum`, take those that remove the `k`-th vertex of the staircase flag along
`c` where neither of the steps `k - 1` and `k` of `c` (those that exist) is in the first factor.
They sum to `(-1) ^ p` times the alternating sum, over the vertices `tⱼ` of `τ`, of the signed
staircase sums of `σ` and of `τ` without `tⱼ`. -/
theorem sum_erase_staircaseVertex_of_forall_notMem (hσ : #σ = p + 1) (hτ : #τ = q + 1 + 1) :
    ∑ c : {c : Finset (Fin (p + (q + 1))) // #c = p},
      ∑ k ∈ univ.filter fun k : Fin (p + (q + 1) + 1) ↦
          ∀ l : Fin (p + (q + 1)), l.val + 1 = k.val ∨ l.val = k.val → l ∉ c.val,
        ((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) • ((-1 : ℤ) ^ (k : ℕ) •
          Finsupp.single ((staircaseFlag hσ hτ c.property).erase
            (staircaseVertex hσ hτ c.property k)) 1) =
      (-1 : ℤ) ^ p • ∑ j : Fin (q + 1 + 1), (-1 : ℤ) ^ (j : ℕ) •
        staircaseSum σ (τ.erase (τ.orderEmbOfFin hτ j)) := by
  rw [Fin.sum_univ_succ, smul_add, smul_sum, Fin.val_zero, pow_zero, one_smul]
  simp only [Fin.val_succ]
  rw [← sum_erase_staircaseVertex_zero_snd hσ hτ, ← sum_erase_staircaseVertex_succ_snd hσ hτ]
  simp_rw [sum_filter]
  simp only [Fin.sum_univ_succ]
  rw [sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun c _ ↦ if_congr ?_ (by simp) rfl
    refine ⟨fun h ↦ h 0 (Or.inr rfl), fun h l hl ↦ ?_⟩
    obtain rfl : l = 0 := Fin.ext (by simp only [Fin.val_zero] at hl ⊢; omega)
    exact h
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ ↦ sum_congr rfl fun K _ ↦ if_congr ?_ (by simp) rfl
    simp only [Fin.val_succ]
    exact forall_congr' fun l ↦ imp_congr_left ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- When `τ` has a single vertex and `σ` has `p + 1 ≥ 2` vertices, every step of a staircase is
in the first factor, so every vertex of a staircase flag lies next to such a step. Hence the
terms `(c, k)` of `flagFaceSum_staircaseSum` at `q = 0` where neither of the steps `k - 1` and
`k` of `c` (those that exist) is in the first factor sum to `0`: there are none. -/
theorem sum_erase_staircaseVertex_of_forall_notMem_eq_zero_of_card_eq_one (hσ : #σ = p + 1)
    (hτ : #τ = 0 + 1) (hp : 1 ≤ p) :
    ∑ c : {c : Finset (Fin (p + 0)) // #c = p},
      ∑ k ∈ univ.filter fun k : Fin (p + 0 + 1) ↦
          ∀ l : Fin (p + 0), l.val + 1 = k.val ∨ l.val = k.val → l ∉ c.val,
        ((Equiv.Perm.sign c.val.shufflePerm : ℤˣ) : ℤ) • ((-1 : ℤ) ^ (k : ℕ) •
          Finsupp.single ((staircaseFlag hσ hτ c.property).erase
            (staircaseVertex hσ hτ c.property k)) (1 : ℤ)) = 0 := by
  refine sum_eq_zero fun c _ ↦ ?_
  rw [filter_false_of_mem, sum_empty]
  intro k _ hk
  have hc : c.val = univ := eq_univ_of_card _ (by rw [c.property, Fintype.card_fin, add_zero])
  rcases Nat.lt_or_ge k.val p with h | h
  · exact hk ⟨k, h⟩ (Or.inr rfl) (hc ▸ mem_univ _)
  · exact hk ⟨k - 1, by omega⟩ (Or.inl (by simp only; have := k.isLt; omega)) (hc ▸ mem_univ _)

end SndRun

/-! ### The boundary formula -/

/-- Each vertex `k` of a `(p, q)`-shuffle `c` with `1 ≤ p + q` is of exactly one of three kinds,
by the positions `k - 1` and `k` next to it (those that exist, at least one): an inner corner,
where both exist and exactly one is in `c`; a vertex with all of them in `c`; or one with none
of them in `c`. -/
private lemma ite_corner_add_ite_fst_add_ite_snd {M : Type*} [AddCommMonoid M] {n : ℕ}
    (hn : 1 ≤ n) (c : Finset (Fin n)) (k : Fin (n + 1)) (x : M) :
    ((if ∃ l l' : Fin n, l.val + 1 = k.val ∧ l'.val = k.val ∧ (l ∈ c ↔ l' ∉ c) then x else 0) +
      if ∀ l : Fin n, (l.val + 1 = k.val ∨ l.val = k.val) → l ∈ c then x else 0) +
      (if ∀ l : Fin n, (l.val + 1 = k.val ∨ l.val = k.val) → l ∉ c then x else 0) = x := by
  have hadj : ∃ l : Fin n, l.val + 1 = k.val ∨ l.val = k.val := by
    rcases Nat.lt_or_ge k.val n with h | h
    · exact ⟨⟨k, h⟩, Or.inr rfl⟩
    · exact ⟨⟨k - 1, by omega⟩, Or.inl (by simp only; have := k.isLt; omega)⟩
  obtain ⟨a, ha⟩ := hadj
  by_cases hC : ∃ l l' : Fin n, l.val + 1 = k.val ∧ l'.val = k.val ∧ (l ∈ c ↔ l' ∉ c)
  · obtain ⟨l, l', hl, hl', h⟩ := hC
    have hF : ¬ ∀ l : Fin n, (l.val + 1 = k.val ∨ l.val = k.val) → l ∈ c := fun hF ↦
      (h.1 (hF l (Or.inl hl))) (hF l' (Or.inr hl'))
    have hS : ¬ ∀ l : Fin n, (l.val + 1 = k.val ∨ l.val = k.val) → l ∉ c := fun hS ↦
      hS l (Or.inl hl) (h.2 (hS l' (Or.inr hl')))
    rw [ite_eq_left ⟨l, l', hl, hl', h⟩, ite_eq_right hF, ite_eq_right hS, add_zero, add_zero]
  · rw [ite_eq_right hC, zero_add]
    by_cases hF : ∀ l : Fin n, (l.val + 1 = k.val ∨ l.val = k.val) → l ∈ c
    · rw [ite_eq_left hF, ite_eq_right fun hS ↦ hS a ha (hF a ha), add_zero]
    · rw [ite_eq_right hF, zero_add, ite_eq_left]
      intro l hl hlc
      push Not at hF
      obtain ⟨m, hm, hmc⟩ := hF
      have hlm : l ≠ m := fun h ↦ hmc (h ▸ hlc)
      refine hC ?_
      rcases hl with hl | hl <;> rcases hm with hm | hm
      · exact absurd (Fin.ext (by omega)) hlm
      · exact ⟨l, m, hl, hm, by tauto⟩
      · exact ⟨m, l, hm, hl, by tauto⟩
      · exact absurd (Fin.ext (by omega)) hlm

/-- A sum over the vertices `k` of a `(p, q)`-shuffle `c` with `1 ≤ p + q`, split into the sums
over its inner corners, over the vertices next to steps in `c` only, and over those next to steps
outside `c` only. -/
private lemma sum_eq_sum_corner_add_sum_fst_add_sum_snd {M : Type*} [AddCommMonoid M] {n : ℕ}
    (hn : 1 ≤ n) (c : Finset (Fin n)) (f : Fin (n + 1) → M) :
    ∑ k, f k =
      (∑ k ∈ {k : Fin (n + 1) | ∃ l l' : Fin n, l.val + 1 = k.val ∧ l'.val = k.val ∧
          (l ∈ c ↔ l' ∉ c)}, f k) +
        (∑ k : Fin (n + 1) with ∀ l : Fin n, (l.val + 1 = k.val ∨ l.val = k.val) → l ∈ c, f k) +
        ∑ k ∈ univ.filter fun k : Fin (n + 1) ↦
          ∀ l : Fin n, l.val + 1 = k.val ∨ l.val = k.val → l ∉ c, f k := by
  simp only [sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun k _ ↦ (ite_corner_add_ite_fst_add_ite_snd hn c k (f k)).symm

/-- The boundary formula of the signed staircase sum, the combinatorial step behind the
compatibility of the Eilenberg–Zilber shuffle map with the differentials. For flags `σ` of `S`
with `p + 1` vertices `sᵢ` and `τ` of `T` with `q + 1` vertices `tⱼ`, the faces of the signed
staircase sum of `σ` and `τ` are the alternating sum of the signed staircase sums of the faces
`σ.erase sᵢ` and `τ`, plus `(-1) ^ p` times the alternating sum of those of `σ` and the faces
`τ.erase tⱼ`.

The faces at the inner corners cancel in pairs (`sum_sum_corner_staircaseFlag_erase_eq_zero`),
those at the vertices inside runs of steps in the first factor give the first sum
(`sum_erase_staircaseVertex_fst`), and the others give the second
(`sum_erase_staircaseVertex_of_forall_notMem`). When `p = q = 0` both sides are `0`: a flag with
one vertex has no faces in `flagFaceSum`. -/
theorem flagFaceSum_staircaseSum_eq_sum_add_sum {σ : Finset (LinearExtension S)}
    {τ : Finset (LinearExtension T)} (hσ' : IsFlag σ) (hτ' : IsFlag τ) {p q : ℕ}
    (hσ : #σ = p + 1) (hτ : #τ = q + 1) :
    flagFaceSum (staircaseSum σ τ) =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) • staircaseSum (σ.erase (σ.orderEmbOfFin hσ i)) τ +
        (-1 : ℤ) ^ p • ∑ j : Fin (q + 1), (-1 : ℤ) ^ (j : ℕ) •
          staircaseSum σ (τ.erase (τ.orderEmbOfFin hτ j)) := by
  have hσ₀ (h : p = 0) (i : Fin (p + 1)) : σ.erase (σ.orderEmbOfFin hσ i) = ∅ :=
    card_eq_zero.1 ((card_erase_orderEmbOfFin hσ _).trans h)
  have hτ₀ (h : q = 0) (j : Fin (q + 1)) : τ.erase (τ.orderEmbOfFin hτ j) = ∅ :=
    card_eq_zero.1 ((card_erase_orderEmbOfFin hτ _).trans h)
  rcases Nat.eq_zero_or_pos (p + q) with hpq | hpq
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    rw [staircaseSum_eq hσ hτ, map_sum, sum_eq_zero fun c _ ↦ by
      rw [map_zsmul, flagFaceSum_single_of_card_le_one (by rw [card_staircaseFlag]), smul_zero]]
    simp [hσ₀ rfl, hτ₀ rfl]
  rw [flagFaceSum_staircaseSum hσ' hτ' hσ hτ hpq]
  conv_lhs => enter [2, c]; rw [sum_eq_sum_corner_add_sum_fst_add_sum_snd hpq c.val]
  simp only [sum_add_distrib]
  rw [sum_sum_corner_staircaseFlag_erase_eq_zero hσ hτ, zero_add,
    sum_erase_staircaseVertex_fst hσ hτ hpq]
  congr 1
  rcases q with _ | q
  · rw [sum_erase_staircaseVertex_of_forall_notMem_eq_zero_of_card_eq_one hσ hτ (by omega)]
    simp [hτ₀ rfl]
  · exact sum_erase_staircaseVertex_of_forall_notMem hσ hτ

end IntervalDiagram

end TauCeti
