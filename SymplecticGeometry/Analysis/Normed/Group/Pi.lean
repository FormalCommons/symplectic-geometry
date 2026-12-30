/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.MetricSpace.Isometry
import TauCeti.Data.Fin.Tuple.Basic

/-!
# The sup norm on a finite product: lower bounds, one index, concatenation

Mathlib bounds the sup norm of a finite product from above by its coordinates
(`pi_norm_le_iff_of_nonneg`). This file adds a lower bound in the same spirit: if each coordinate
of `b` has norm at least `min ‖a i‖ c`, then `‖b‖ ≥ min ‖a‖ c`
(`min_norm_le_pi_norm_of_forall`). It also computes the sup norm over an index type with one
element (`Pi.norm_eq_norm_default`), shows that over a finite index type, near a point whose
coordinates all have norm below `r`, every coordinate has norm below `r`
(`Pi.eventually_nhds_forall_norm_lt`; near `0`, for any `r > 0`: `Pi.eventually_forall_norm_lt`),
and computes the sup norm of the concatenation of two tuples (`Fin.norm_append`) and the sup
distance of two concatenations
(`Fin.dist_append`), as rewrite lemmas read off Mathlib's isometry `Fin.appendIsometry`. Last, on
a set of pairs `(τ, w)` with `τ` in a finite product of copies of `ℝ` and every `τ l ≥ 0`, a
property that holds near a point `(0, w₀)` holds for every `τ l ≤ a₁` and `w` near `w₀`, for
some `a₁ > 0` (`Filter.Eventually.exists_forall_le_of_nhds_subtype`). For finitely many bounds
`p j C q q'` between two points, each monotone in its constant `C` and each holding with some
`C ≥ 0` near such a point, one constant makes all of them hold for every `τ l ≤ a₁` and
`w` near `w₀` (`exists_forall_le_of_forall_exists_nhds_subtype`).

Finally, for finitely many vectors `v i`, if every bound `c` on all their norms puts each `v i`
within `δ * c` of a set `C i`, and on each index a vector within `δ` times its norm of its set
gives a statement `Q i` that makes it vanish, then `Q i` holds for every index: take the index
where `‖v i‖` is largest (`Finset.forall_of_forall_infDist_le_mul`).
-/

public section

/-- A coordinatewise lower bound `min ‖a i‖ c ≤ ‖b i‖` gives the same lower bound
`min ‖a‖ c ≤ ‖b‖` for the sup norms. -/
theorem min_norm_le_pi_norm_of_forall {ι : Type*} [Fintype ι] {E F : ι → Type*}
    [∀ i, SeminormedAddGroup (E i)] [∀ i, SeminormedAddGroup (F i)] {a : ∀ i, E i}
    {b : ∀ i, F i} {c : ℝ} (h : ∀ i, min ‖a i‖ c ≤ ‖b i‖) : min ‖a‖ c ≤ ‖b‖ := by
  by_contra! hb
  -- Every coordinate of `b` is below `c`, so it bounds that of `a`, and then `‖a‖ ≤ ‖b‖`.
  have : ‖a‖ ≤ ‖b‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg b)).2 fun i ↦ by
    have hi := (norm_le_pi_norm b i).trans_lt (hb.trans_le (min_le_right _ _))
    have := h i
    rw [min_le_iff] at this
    rcases this with h' | h'
    · exact h'.trans (norm_le_pi_norm b i)
    · exact absurd hi h'.not_gt
  exact this.not_gt (hb.trans_le (min_le_left _ _))

/-- Over an index type with a single element, the sup norm of `x` is the norm of its one
coordinate. -/
theorem Pi.norm_eq_norm_default {ι : Type*} [Fintype ι] [Unique ι] {E : ι → Type*}
    [∀ i, SeminormedAddGroup (E i)] (x : ∀ i, E i) : ‖x‖ = ‖x default‖ := by
  simp [Pi.norm_def, Finset.univ_unique]

open scoped Topology in
/-- In a product over a finite type, if every coordinate of `x₀` has norm less than `r`, then so
does every coordinate of each point near `x₀`. -/
theorem Pi.eventually_nhds_forall_norm_lt {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, SeminormedAddGroup (E i)] {r : ℝ} {x₀ : ∀ i, E i} (h : ∀ i, ‖x₀ i‖ < r) :
    ∀ᶠ x in 𝓝 x₀, ∀ i, ‖x i‖ < r :=
  Filter.eventually_all.2 fun i ↦ ((continuous_apply i).norm.tendsto x₀).eventually_lt_const (h i)

open scoped Topology in
/-- Near `0` in a product over a finite type, every coordinate has norm less than a given
`r > 0`. -/
theorem Pi.eventually_forall_norm_lt {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, SeminormedAddGroup (E i)] {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in 𝓝 (0 : ∀ i, E i), ∀ i, ‖x i‖ < r :=
  Pi.eventually_nhds_forall_norm_lt fun i ↦ by simpa using hr

/-- The sup distance of the concatenations of two pairs of tuples is the larger of the sup
distances of their parts. -/
theorem Fin.dist_append {α : Type*} [PseudoMetricSpace α] {m n : ℕ} (x x' : Fin m → α)
    (y y' : Fin n → α) :
    dist (Fin.append x y) (Fin.append x' y') = max (dist x x') (dist y y') :=
  (Fin.appendIsometry m n).dist_eq (x, y) (x', y')

/-- The sup norm of the concatenation of two tuples is the larger of their sup norms. -/
theorem Fin.norm_append {α : Type*} [SeminormedAddGroup α] {m n : ℕ} (x : Fin m → α)
    (y : Fin n → α) : ‖Fin.append x y‖ = max ‖x‖ ‖y‖ := by
  simpa using Fin.dist_append x 0 y 0

open scoped Topology in
/-- **Small nonnegative coordinates and a neighbourhood.** Let `T` be a set of pairs `(τ, w)`,
with `τ` in `ι → ℝ` for a finite type `ι`, and every `τ l ≥ 0` on `T`. If a property holds for
the points of `T` near a point `q₀` of `T` with `τ = 0`, then there are `a₁ > 0` and a
neighbourhood `N` of the second entry of `q₀` such that it holds for every point `(τ, w)` of `T`
with every `τ l ≤ a₁` and `w ∈ N`. -/
theorem Filter.Eventually.exists_forall_le_of_nhds_subtype {ι Z : Type*} [Finite ι]
    [TopologicalSpace Z] {T : Set ((ι → ℝ) × Z)} (hT : ∀ q ∈ T, ∀ l, 0 ≤ q.1 l) {q₀ : T}
    (hq₀ : (q₀ : (ι → ℝ) × Z).1 = 0) {p : T → Prop} (hp : ∀ᶠ q in 𝓝 q₀, p q) :
    ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (ι → ℝ) × Z).2,
      ∀ q : T, (∀ l, (q : (ι → ℝ) × Z).1 l ≤ a₁) → (q : (ι → ℝ) × Z).2 ∈ N → p q := by
  have := Fintype.ofFinite ι
  obtain ⟨u, hu, hus⟩ := (mem_nhds_subtype _ q₀ _).1 hp
  rw [← Prod.mk.eta (p := (q₀ : (ι → ℝ) × Z)), hq₀] at hu
  obtain ⟨u₁, hu₁, N, hN, hu₁N⟩ := mem_nhds_prod_iff.1 hu
  obtain ⟨ε, hε, hεu₁⟩ := Metric.mem_nhds_iff.1 hu₁
  refine ⟨ε / 2, half_pos hε, N, hN, fun q hqτ hqN ↦ hus (hu₁N ⟨hεu₁ ?_, hqN⟩)⟩
  rw [mem_ball_zero_iff, pi_norm_lt_iff hε]
  intro l
  rw [Real.norm_of_nonneg (hT _ q.property l)]
  exact (hqτ l).trans_lt (half_lt_self hε)

open scoped Topology in
/-- **One constant for finitely many bounds near a point.** Let `T` and `q₀` be as in
`Filter.Eventually.exists_forall_le_of_nhds_subtype`, and let `p j C q q'`, for `j` in a finite
type `κ`, be statements about two points `q`, `q'` of `T` that stay true when the constant `C`
grows. If for every `j` there are `C ≥ 0` and a neighbourhood `U` of `q₀` such that `p j C q q'`
holds for all `q, q' ∈ U`, then there are one `C ≥ 0`, `a₁ > 0` and a neighbourhood `N` of the
second entry of `q₀` such that `p j C q q'` holds for every `j` and all points `(τ, w)`,
`(τ', w')` of `T` with every `τ l, τ' l ≤ a₁` and `w, w' ∈ N`. -/
theorem exists_forall_le_of_forall_exists_nhds_subtype {ι κ Z : Type*} [Finite ι] [Finite κ]
    [TopologicalSpace Z] {T : Set ((ι → ℝ) × Z)} (hT : ∀ q ∈ T, ∀ l, 0 ≤ q.1 l) {q₀ : T}
    (hq₀ : (q₀ : (ι → ℝ) × Z).1 = 0) {p : κ → ℝ → T → T → Prop}
    (hp : ∀ j, ∃ C, 0 ≤ C ∧ ∃ U ∈ 𝓝 q₀, ∀ q ∈ U, ∀ q' ∈ U, p j C q q')
    (hmono : ∀ j C C' q q', C ≤ C' → p j C q q' → p j C' q q') :
    ∃ C, 0 ≤ C ∧ ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (ι → ℝ) × Z).2, ∀ q q' : T,
      (∀ l, (q : (ι → ℝ) × Z).1 l ≤ a₁) → (q : (ι → ℝ) × Z).2 ∈ N →
      (∀ l, (q' : (ι → ℝ) × Z).1 l ≤ a₁) → (q' : (ι → ℝ) × Z).2 ∈ N → ∀ j, p j C q q' := by
  have := Fintype.ofFinite κ
  choose C hC U hU hCU using hp
  -- The neighbourhoods meet in a neighbourhood of `q₀`.
  obtain ⟨a₁, ha₁, N, hN, hqN⟩ := (show ∀ᶠ q in 𝓝 q₀, q ∈ ⋂ j, U j from
    Filter.iInter_mem.2 hU).exists_forall_le_of_nhds_subtype hT hq₀
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ ↦ hC j, a₁, ha₁, N, hN,
    fun q q' hqτ hqN' hq'τ hq'N j ↦ hmono j _ _ q q'
      (Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_univ j)) ?_⟩
  exact hCU j q (Set.mem_iInter.1 (hqN q hqτ hqN') j) q'
    (Set.mem_iInter.1 (hqN q' hq'τ hq'N) j)

/-- **The largest of finitely many vectors.** Let `v i`, `i ∈ s`, be finitely many vectors and
`C i` sets. Suppose that every bound `c` on all the norms `‖v i‖` puts each `v i` within `δ * c`
of `C i`, and that on each index a vector within `δ * ‖v i‖` of `C i` gives a statement `Q i`
which in turn makes `v i` vanish. Then `Q i` holds for every `i ∈ s`. -/
theorem Finset.forall_of_forall_infDist_le_mul {ι E : Type*} [SeminormedAddCommGroup E]
    {s : Finset ι} {v : ι → E} {C : ι → Set E} {Q : ι → Prop} {δ : ℝ}
    (hslope : ∀ c : ℝ, (∀ i ∈ s, ‖v i‖ ≤ c) → ∀ i ∈ s, Metric.infDist (v i) (C i) ≤ δ * c)
    (hQ : ∀ i ∈ s, Metric.infDist (v i) (C i) ≤ δ * ‖v i‖ → Q i)
    (hQv : ∀ i ∈ s, Q i → v i = 0) : ∀ i ∈ s, Q i := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i ↦ ‖v i‖) hs
  have hd := hslope _ hmax
  -- On the index where `‖v i‖` is largest, `Q` holds, so that vector vanishes, and then all do.
  have h0 : ‖v i₀‖ = 0 := by rw [hQv i₀ hi₀ (hQ i₀ hi₀ (hd i₀ hi₀)), norm_zero]
  intro i hi
  have hvi : ‖v i‖ = ‖v i₀‖ := by rw [h0]; exact le_antisymm (h0 ▸ hmax i hi) (norm_nonneg _)
  exact hQ i hi (hvi ▸ hd i hi)

end
