/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.DistinctTriples
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Basic
public import SymplecticGeometry.Topology.Compactification.OnePoint.CrossRatio
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.Data.Finset.Card
import SymplecticGeometry.Data.Set.Function

/-!
# The cross ratio at a quadruple with one coincidence

Over a proper algebraically closed normed field `𝕜` such as `ℂ`, the cross ratio
`OnePoint.crossRatio a b c d`, the image of `d` under the Möbius transformation carrying `a`, `b`,
`c` to `0`, `1`, `∞`, depends continuously on the four points wherever `a`, `b`, `c` are pairwise
distinct, whatever `d` is (`OnePoint.continuousOn_crossRatio_of_pairwise_ne`). This extends Tau
Ceti's `OnePoint.continuousOn_crossRatio`, which covers quadruples of distinct points, and has the
same proof: the Möbius transformation depends continuously on `(a, b, c)` by
`OnePoint.pslHomeomorphDistinctTriples`, and the cross ratio is its inverse applied to `d`.

`OnePoint.crossRatioOfPair i j` is the limit of the cross ratio of injective quadruples at a
quadruple whose points at the positions `i` and `j` coincide and differ from the two others: `0`
for `{0, 3}` and `{1, 2}`, `1` for `{1, 3}` and `{0, 2}`, and `∞` for `{2, 3}` and `{0, 1}`.
That it is the limit is proved in
`SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.Cluster`
(`OnePoint.tendsto_crossRatio_crossRatioOfPair_of_tendsto` for any filter, and
`OnePoint.tendsto_crossRatio_crossRatioOfPair` at a neighbourhood of the quadruple). Its values on
complementary pairs agree (`OnePoint.crossRatioOfPair_eq_of_pairwise_ne`). The compactification of
the moduli space of marked spheres by cross ratios, as in McDuff–Salamon, uses this extension of
the cross ratio to quadruples with one coincidence; here it is written in the normalization of Tau
Ceti's `OnePoint.crossRatio`.

`OnePoint.crossRatioExtend x` puts these values together into one function of a quadruple `x`:
the cross ratio where `x 0`, `x 1`, `x 2` are pairwise distinct, and `crossRatioOfPair` of the
positions of a coincidence among them otherwise. At a quadruple that is injective away from one
position and has the coincidence `x i = x j`, it is `crossRatioOfPair i j`, whichever the pair
is. Two quadruples that are injective away from one position, such that at each position the first
takes a value `a` or the second a value `b`, have their coincidences at complementary pairs, so
their values agree (`OnePoint.crossRatioExtend_eq_of_forall_or`); this is what makes the cross
ratios of a tree of spheres independent of the component on which they are computed. A quadruple
may also have two coincidences, at complementary pairs `{i, j}` and `{k, l}`: as long as no three
of its points coincide, `crossRatioExtend` is `crossRatioOfPair i j`, which is also
`crossRatioOfPair k l` (`OnePoint.crossRatioExtend_eq_crossRatioOfPair_of_forall_ne`), and the
comparison of two quadruples above holds where no three points of either coincide
(`OnePoint.crossRatioExtend_eq_of_forall_or_of_forall_ne`). Like the
cross ratio, `crossRatioExtend` does not change when the four points are moved by a Möbius
transformation (`OnePoint.crossRatioExtend_smul`).

In homogeneous coordinates `v k` of the four points, `crossRatioExtend` is the quotient
`[v₂, v₁] [v₀, v₃] / ([v₀, v₁] [v₂, v₃])` of determinants taken by `OnePoint.projDiv` whenever no
three of the points coincide (`OnePoint.crossRatioExtend_eq_det`), which extends
`OnePoint.crossRatio_eq_det`: a coincidence of two of the first three points makes two of the
vectors proportional, so that the numerator vanishes, the denominator vanishes, or the two agree
by the Plücker relation, giving `0`, `∞` or `1`, the values of `crossRatioOfPair`.

## Main definitions

* `OnePoint.crossRatioOfPair i j`: the limit of the cross ratio at a coincidence of the points at
  the positions `i` and `j`.
* `OnePoint.crossRatioExtend x`: the cross ratio of a quadruple with at most one coincidence.

## Main results

* `OnePoint.continuousOn_crossRatio_of_pairwise_ne`: continuity of the cross ratio where its first
  three points are pairwise distinct.
* `OnePoint.continuousAt_crossRatio_of_pairwise_ne`: the same at one such quadruple.
* `ContinuousAt.crossRatio`: the cross ratio of points that move continuously is continuous where
  its first three points are pairwise distinct.
* `OnePoint.isOpen_setOf_crossRatio_ne_infty`: the cross ratio of points that move continuously is
  finite on an open set.
* `OnePoint.crossRatioExtend_eq_crossRatioOfPair`: the value of `crossRatioExtend` at a
  quadruple with one coincidence.
* `OnePoint.crossRatioExtend_eq_of_forall_or`: `crossRatioExtend` agrees on two quadruples
  whose coincidences are at complementary pairs.
* `OnePoint.crossRatioExtend_eq_crossRatioOfPair_of_eq_of_eq`,
  `OnePoint.crossRatioExtend_eq_crossRatioOfPair_of_forall_ne`: the value of `crossRatioExtend`
  at a quadruple with two coincidences at complementary pairs, and at any quadruple with a
  coincidence of which no three points coincide.
* `OnePoint.crossRatioExtend_eq_of_forall_or_of_forall_ne`: the same for two quadruples in
  neither of which three points coincide.
* `OnePoint.crossRatioExtend_smul`: Möbius invariance of `crossRatioExtend`.
* `OnePoint.crossRatioExtend_eq_det`: `crossRatioExtend` as a quotient of determinants of
  homogeneous coordinates, where no three of the points coincide.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Appendix D (the compactification of the moduli space of marked
  spheres by cross ratios).
-/

public section

open Function Set Topology
open scoped MatrixGroups

namespace OnePoint

section Field

variable {K : Type*} [Field K]

variable (K) in
/-- The limit of the cross ratio `crossRatio (x 0) (x 1) (x 2) (x 3)` of distinct points at a
coincidence of the points at the positions `i` and `j`, and nothing else
(`OnePoint.tendsto_crossRatio_crossRatioOfPair_of_tendsto` in `Quadruple/Cluster.lean`): `0` for
the pairs `{0, 3}` and `{1, 2}`, `1` for `{1, 3}` and `{0, 2}`, and `∞` for `{2, 3}` and `{0, 1}`,
as well as for `i = j`. -/
noncomputable def crossRatioOfPair (i j : Fin 4) : OnePoint K :=
  ![![∞, ∞, ((1 : K) : OnePoint K), ((0 : K) : OnePoint K)],
    ![∞, ∞, ((0 : K) : OnePoint K), ((1 : K) : OnePoint K)],
    ![((1 : K) : OnePoint K), ((0 : K) : OnePoint K), ∞, ∞],
    ![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞, ∞]] i j

/-- The values of `crossRatioOfPair`, as a table indexed by the two positions. -/
theorem crossRatioOfPair_def (i j : Fin 4) :
    crossRatioOfPair K i j =
      ![![∞, ∞, ((1 : K) : OnePoint K), ((0 : K) : OnePoint K)],
        ![∞, ∞, ((0 : K) : OnePoint K), ((1 : K) : OnePoint K)],
        ![((1 : K) : OnePoint K), ((0 : K) : OnePoint K), ∞, ∞],
        ![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞, ∞]] i j :=
  (rfl)

/-- `crossRatioOfPair` depends only on the pair of positions. -/
theorem crossRatioOfPair_comm (i j : Fin 4) :
    crossRatioOfPair K i j = crossRatioOfPair K j i := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem crossRatioOfPair_self (i : Fin 4) : crossRatioOfPair K i i = ∞ := by
  fin_cases i <;> rfl

@[simp] theorem crossRatioOfPair_zero_one : crossRatioOfPair K 0 1 = ∞ := (rfl)

@[simp] theorem crossRatioOfPair_one_zero : crossRatioOfPair K 1 0 = ∞ := (rfl)

@[simp] theorem crossRatioOfPair_zero_two : crossRatioOfPair K 0 2 = ((1 : K) : OnePoint K) :=
  (rfl)

@[simp] theorem crossRatioOfPair_two_zero : crossRatioOfPair K 2 0 = ((1 : K) : OnePoint K) :=
  (rfl)

@[simp] theorem crossRatioOfPair_one_two : crossRatioOfPair K 1 2 = ((0 : K) : OnePoint K) :=
  (rfl)

@[simp] theorem crossRatioOfPair_two_one : crossRatioOfPair K 2 1 = ((0 : K) : OnePoint K) :=
  (rfl)

@[simp] theorem crossRatioOfPair_zero_three : crossRatioOfPair K 0 3 = ((0 : K) : OnePoint K) :=
  (rfl)

@[simp] theorem crossRatioOfPair_three_zero : crossRatioOfPair K 3 0 = ((0 : K) : OnePoint K) :=
  (rfl)

@[simp] theorem crossRatioOfPair_one_three : crossRatioOfPair K 1 3 = ((1 : K) : OnePoint K) :=
  (rfl)

@[simp] theorem crossRatioOfPair_three_one : crossRatioOfPair K 3 1 = ((1 : K) : OnePoint K) :=
  (rfl)

@[simp] theorem crossRatioOfPair_two_three : crossRatioOfPair K 2 3 = ∞ := (rfl)

@[simp] theorem crossRatioOfPair_three_two : crossRatioOfPair K 3 2 = ∞ := (rfl)

end Field

section Extend

variable {K : Type*} [Field K]

/-- `crossRatioOfPair` takes the same value on complementary pairs of positions. -/
theorem crossRatioOfPair_eq_of_pairwise_ne {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k)
    (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    crossRatioOfPair K i j = crossRatioOfPair K k l := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all

variable [DecidableEq K]

open Classical in
/-- **The cross ratio at a quadruple with at most one coincidence.** For points `x 0`, `x 1`,
`x 2` that are pairwise distinct, this is the cross ratio `crossRatio (x 0) (x 1) (x 2) (x 3)`;
where two of these three points coincide, it is `crossRatioOfPair` of their positions. At a
quadruple whose only coincidence is `x i = x j` it is `crossRatioOfPair K i j`
(`OnePoint.crossRatioExtend_eq_crossRatioOfPair`), the limit of the cross ratio of distinct
points (`OnePoint.tendsto_crossRatio_crossRatioOfPair_of_tendsto` in
`Quadruple/Cluster.lean`). -/
noncomputable def crossRatioExtend (x : Fin 4 → OnePoint K) : OnePoint K :=
  if x 0 = x 1 then crossRatioOfPair K 0 1
  else if x 0 = x 2 then crossRatioOfPair K 0 2
  else if x 1 = x 2 then crossRatioOfPair K 1 2
  else crossRatio (x 0) (x 1) (x 2) (x 3)

open Classical in
/-- The definition of `crossRatioExtend`. -/
theorem crossRatioExtend_def (x : Fin 4 → OnePoint K) :
    crossRatioExtend x =
      if x 0 = x 1 then crossRatioOfPair K 0 1
      else if x 0 = x 2 then crossRatioOfPair K 0 2
      else if x 1 = x 2 then crossRatioOfPair K 1 2
      else crossRatio (x 0) (x 1) (x 2) (x 3) :=
  (rfl)

/-- Where its first three points are pairwise distinct, `crossRatioExtend` is the cross ratio. -/
theorem crossRatioExtend_of_pairwise_ne {x : Fin 4 → OnePoint K} (h01 : x 0 ≠ x 1)
    (h02 : x 0 ≠ x 2) (h12 : x 1 ≠ x 2) :
    crossRatioExtend x = crossRatio (x 0) (x 1) (x 2) (x 3) := by
  simp [crossRatioExtend_def, h01, h02, h12]

/-- **`crossRatioExtend` at a quadruple with one coincidence.** If `x i = x j` for positions
`i ≠ j`, and `x` is injective away from one position, then `crossRatioExtend x` is
`crossRatioOfPair K i j`. -/
theorem crossRatioExtend_eq_crossRatioOfPair {x : Fin 4 → OnePoint K} {i j k : Fin 4}
    (hij : i ≠ j) (hp : x i = x j) (hinj : InjOn x {k}ᶜ) :
    crossRatioExtend x = crossRatioOfPair K i j := by
  wlog hk : k = i generalizing i j
  · rw [crossRatioOfPair_comm]
    refine this hij.symm hp.symm ?_
    by_contra hkj
    exact hij (hinj (Ne.symm hk) (Ne.symm hkj) hp)
  subst hk
  -- Two points of `x` differ unless their positions are `k` and `j`.
  have hd (m n : Fin 4) (hmn : m ≠ n) (h₁ : m ≠ k ∨ n ≠ j) (h₂ : m ≠ j ∨ n ≠ k) : x m ≠ x n :=
    hinj.ne_of_eq_of_compl_singleton hij hp hmn h₁ h₂
  fin_cases k <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *
  all_goals first
    | exact absurd rfl hij
    | simp [crossRatioExtend_def, hp, hd, crossRatioOfPair_def]

/-- **`crossRatioExtend` at a quadruple with two coincidences.** If the positions `i`, `j`, `k`,
`l` are pairwise distinct, `x i = x j`, `x k = x l` and `x i ≠ x k`, then `crossRatioExtend x` is
`crossRatioOfPair K i j`, equal to `crossRatioOfPair K k l` by
`crossRatioOfPair_eq_of_pairwise_ne`. -/
theorem crossRatioExtend_eq_crossRatioOfPair_of_eq_of_eq {x : Fin 4 → OnePoint K}
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) (hxij : x i = x j) (hxkl : x k = x l) (hxik : x i ≠ x k) :
    crossRatioExtend x = crossRatioOfPair K i j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp_all [crossRatioExtend_def, eq_comm]

/-- **`crossRatioExtend` at a coincidence of two points, no three coinciding.** If `x i = x j`
for positions `i ≠ j`, and no three of the four points coincide, then `crossRatioExtend x` is
`crossRatioOfPair K i j`, whether or not the two other points coincide too. -/
theorem crossRatioExtend_eq_crossRatioOfPair_of_forall_ne {x : Fin 4 → OnePoint K} {i j : Fin 4}
    (hij : i ≠ j) (hp : x i = x j)
    (h3 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → x a = x b → x b ≠ x c) :
    crossRatioExtend x = crossRatioOfPair K i j := by
  -- The two other positions.
  obtain ⟨k, l, hik, hil, hjk, hjl, hkl⟩ :
      ∃ k l : Fin 4, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
    revert hij
    fin_cases i <;> fin_cases j <;> decide
  have hxik : x i ≠ x k := hp ▸ h3 i j k hij hik hjk hp
  by_cases hxkl : x k = x l
  · exact crossRatioExtend_eq_crossRatioOfPair_of_eq_of_eq hij hik hil hjk hjl hkl hp hxkl hxik
  -- Otherwise `x` is injective away from `i`.
  have hxil : x i ≠ x l := hp ▸ h3 i j l hij hil hjl hp
  have hall : ∀ m : Fin 4, m = i ∨ m = j ∨ m = k ∨ m = l := by omega
  refine crossRatioExtend_eq_crossRatioOfPair hij hp (k := i) fun m hm n hn hmn ↦ ?_
  rcases hall m with rfl | rfl | rfl | rfl <;> rcases hall n with rfl | rfl | rfl | rfl <;>
    simp_all [eq_comm]

/-- **`crossRatioExtend` on two quadruples that split along complementary pairs.** Let `x` and
`y` be quadruples, in neither of which three points coincide, such that at every position `x`
takes the value `a` or `y` takes the value `b`. Then `x` takes the value `a` at exactly two
positions, and `y` the value `b` at the two others, and `crossRatioExtend x = crossRatioExtend y`.
Either quadruple may have a second coincidence, at the pair of positions of the other's. -/
theorem crossRatioExtend_eq_of_forall_or_of_forall_ne {x y : Fin 4 → OnePoint K}
    {a b : OnePoint K} (h : ∀ k, x k = a ∨ y k = b)
    (hx : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → x a = x b → x b ≠ x c)
    (hy : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → y a = y b → y b ≠ y c) :
    crossRatioExtend x = crossRatioExtend y := by
  classical
  set A := Finset.univ.filter (x · = a)
  set B := Finset.univ.filter (y · = b)
  have hAB : A ∪ B = Finset.univ := Finset.eq_univ_of_forall fun m ↦ by simpa [A, B] using h m
  have hsum := Finset.card_union_add_card_inter A B
  rw [hAB, Finset.card_univ, Fintype.card_fin] at hsum
  -- A quadruple in which no three points coincide takes each value at most twice.
  have hcard {z : Fin 4 → OnePoint K} {c : OnePoint K}
      (hz : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → z a = z b → z b ≠ z c) :
      (Finset.univ.filter (z · = c)).card ≤ 2 := by
    by_contra hlt
    obtain ⟨m, hm, n, hn, p, hp, hmn, hmp, hnp⟩ := Finset.two_lt_card.1 (not_le.1 hlt)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm hn hp
    exact hz m n p hmn hmp hnp (hm.trans hn.symm) (hn.trans hp.symm)
  have hA : A.card ≤ 2 := hcard hx
  have hB : B.card ≤ 2 := hcard hy
  obtain ⟨a₁, a₂, ha, hA'⟩ := Finset.card_eq_two.1 (show A.card = 2 by omega)
  obtain ⟨b₁, b₂, hb, hB'⟩ := Finset.card_eq_two.1 (show B.card = 2 by omega)
  have hint : (A ∩ B).card = 0 := by omega
  rw [hA', hB', Finset.card_eq_zero] at hint
  -- A quadruple takes the same value at the two positions where it takes a given value.
  have hpair {z : Fin 4 → OnePoint K} {c : OnePoint K} {m n : Fin 4}
      (hz : Finset.univ.filter (z · = c) = {m, n}) : z m = z n := by
    have hm : m ∈ Finset.univ.filter (z · = c) := by simp [hz]
    have hn : n ∈ Finset.univ.filter (z · = c) := by simp [hz]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm hn
    exact hm.trans hn.symm
  have hxa : x a₁ = x a₂ := hpair hA'
  have hyb : y b₁ = y b₂ := hpair hB'
  -- The two pairs are disjoint.
  have hne {m n : Fin 4} (hm : m = a₁ ∨ m = a₂) (hn : n = b₁ ∨ n = b₂) : m ≠ n := by
    rintro rfl
    have : m ∈ ({a₁, a₂} ∩ {b₁, b₂} : Finset (Fin 4)) := by
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hm, hn⟩
    simp [hint] at this
  rw [crossRatioExtend_eq_crossRatioOfPair_of_forall_ne ha hxa hx,
    crossRatioExtend_eq_crossRatioOfPair_of_forall_ne hb hyb hy]
  exact crossRatioOfPair_eq_of_pairwise_ne ha (hne (.inl rfl) (.inl rfl))
    (hne (.inl rfl) (.inr rfl)) (hne (.inr rfl) (.inl rfl)) (hne (.inr rfl) (.inr rfl)) hb

/-- **`crossRatioExtend` on two quadruples that split along complementary pairs.** Let `x` and
`y` be quadruples, each injective away from one position, such that at every position `x` takes
the value `a` or `y` takes the value `b`. Then `x` and `y` each have exactly one coincidence, at
complementary pairs of positions, and `crossRatioExtend x = crossRatioExtend y`. -/
theorem crossRatioExtend_eq_of_forall_or {x y : Fin 4 → OnePoint K} {a b : OnePoint K}
    (h : ∀ k, x k = a ∨ y k = b) {k l : Fin 4} (hx : InjOn x {k}ᶜ) (hy : InjOn y {l}ᶜ) :
    crossRatioExtend x = crossRatioExtend y :=
  crossRatioExtend_eq_of_forall_or_of_forall_ne h
    (fun _ _ _ ↦ hx.apply_ne_of_apply_eq_of_compl_singleton)
    (fun _ _ _ ↦ hy.apply_ne_of_apply_eq_of_compl_singleton)

/-- **Möbius invariance of `crossRatioExtend`.** Moving the four points by a Möbius
transformation does not change `crossRatioExtend`. -/
@[simp]
theorem crossRatioExtend_smul (g : PGL(2, K)) (x : Fin 4 → OnePoint K) :
    crossRatioExtend (fun k ↦ g • x k) = crossRatioExtend x := by
  simp only [crossRatioExtend_def, crossRatio_smul]
  split_ifs <;> simp_all [smul_left_cancel_iff]

/-- **`crossRatioExtend` in homogeneous coordinates.** If `v k` are homogeneous coordinates of
the points `p k`, and no three of the four points coincide, then `crossRatioExtend p` is the
quotient `projDiv` of `[v₂, v₁] [v₀, v₃]` by `[v₀, v₁] [v₂, v₃]`, which is `∞` where the
denominator vanishes, writing `[u, w]` for the determinant of the matrix with rows `u` and `w`.
Where `p 0`, `p 1`, `p 2` are pairwise distinct this is `OnePoint.crossRatio_eq_det`. -/
theorem crossRatioExtend_eq_det {p : Fin 4 → OnePoint K} {v : Fin 4 → Fin 2 → K}
    (hv : ∀ k, v k ≠ 0)
    (hp : ∀ k, equivProjectivization K (p k) = Projectivization.mk K (v k) (hv k))
    (h3 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → p a = p b → p b ≠ p c) :
    crossRatioExtend p =
      projDiv ↑((Matrix.of ![v 2, v 1]).det * (Matrix.of ![v 0, v 3]).det)
        ↑((Matrix.of ![v 0, v 1]).det * (Matrix.of ![v 2, v 3]).det) := by
  open Matrix in
  have hd {i j : Fin 4} : p i = p j ↔ (of ![v i, v j]).det = 0 :=
    eq_iff_det_eq_zero (hp i) (hp j)
  rw [crossRatioExtend_def]
  split_ifs with h01 h02 h12
  · rw [hd.1 h01, zero_mul, coe_projDiv_coe_zero, crossRatioOfPair_zero_one]
  · have h23 : (of ![v 2, v 3]).det ≠ 0 :=
      fun h ↦ h3 0 2 3 (by decide) (by decide) (by decide) h02 (hd.2 h)
    have h01' : (of ![v 0, v 1]).det ≠ 0 := fun h ↦ h01 (hd.2 h)
    -- Where `[v₀, v₂] = 0`, the Plücker relation makes the numerator equal to the denominator.
    have hnum : (of ![v 2, v 1]).det * (of ![v 0, v 3]).det =
        (of ![v 0, v 1]).det * (of ![v 2, v 3]).det := by
      have h := hd.1 h02
      simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one] at h ⊢
      linear_combination (v 3 0 * v 1 1 - v 3 1 * v 1 0) * h
    rw [hnum, coe_projDiv_coe _ (mul_ne_zero h01' h23), div_self (mul_ne_zero h01' h23),
      crossRatioOfPair_zero_two]
  · have h23 : (of ![v 2, v 3]).det ≠ 0 :=
      fun h ↦ h3 1 2 3 (by decide) (by decide) (by decide) h12 (hd.2 h)
    have h01' : (of ![v 0, v 1]).det ≠ 0 := fun h ↦ h01 (hd.2 h)
    rw [hd.1 h12.symm, zero_mul, coe_projDiv_coe _ (mul_ne_zero h01' h23), zero_div,
      crossRatioOfPair_one_two]
  · exact crossRatio_eq_det hv hp h01 h02 h12

/-- **`crossRatioExtend` in homogeneous coordinates, for a quadruple injective away from one
position.** If `v k` are homogeneous coordinates of the points `p k`, and `p` is injective away
from one position, then `crossRatioExtend p` is the quotient `projDiv` of `[v₂, v₁] [v₀, v₃]` by
`[v₀, v₁] [v₂, v₃]`. -/
theorem crossRatioExtend_eq_det_of_injOn {p : Fin 4 → OnePoint K} {v : Fin 4 → Fin 2 → K}
    (hv : ∀ k, v k ≠ 0)
    (hp : ∀ k, equivProjectivization K (p k) = Projectivization.mk K (v k) (hv k)) {k : Fin 4}
    (hinj : InjOn p {k}ᶜ) :
    crossRatioExtend p =
      projDiv ↑((Matrix.of ![v 2, v 1]).det * (Matrix.of ![v 0, v 3]).det)
        ↑((Matrix.of ![v 0, v 1]).det * (Matrix.of ![v 2, v 3]).det) :=
  crossRatioExtend_eq_det hv hp fun _ _ _ ↦ hinj.apply_ne_of_apply_eq_of_compl_singleton

end Extend

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜] [DecidableEq 𝕜] [IsAlgClosed 𝕜]

/-- **The cross ratio is continuous where its first three points are pairwise distinct**, over a
proper algebraically closed normed field such as `ℂ`, whatever the fourth point is. -/
theorem continuousOn_crossRatio_of_pairwise_ne :
    ContinuousOn (fun p : Fin 4 → OnePoint 𝕜 ↦ crossRatio (p 0) (p 1) (p 2) (p 3))
      {p | p 0 ≠ p 1 ∧ p 0 ≠ p 2 ∧ p 1 ≠ p 2} := by
  set S := {p : Fin 4 → OnePoint 𝕜 | p 0 ≠ p 1 ∧ p 0 ≠ p 2 ∧ p 1 ≠ p 2}
  -- The first three points of a quadruple in `S`, as a triple of distinct points.
  let T : S → distinctTriples 𝕜 := fun p ↦ ⟨(p : Fin 4 → OnePoint 𝕜) ∘ Fin.castSucc,
    mem_distinctTriples.2 (Fin.injective_three_iff.2 p.property)⟩
  have hT : Continuous T :=
    continuous_induced_rng.2 (continuous_pi fun k ↦
      (continuous_apply (Fin.castSucc k)).comp continuous_subtypeVal)
  -- The Möbius transformation carrying `0`, `1`, `∞` to the first three points.
  let g : S → PSL(2, 𝕜) := fun p ↦
    (pslHomeomorphDistinctTriples (zeroOneInftyDistinctTriples 𝕜)).symm (T p)
  have hg (p : S) (k : Fin 3) :
      g p • ![((0 : 𝕜) : OnePoint 𝕜), ((1 : 𝕜) : OnePoint 𝕜), ∞] k =
        (p : Fin 4 → OnePoint 𝕜) k.castSucc := by
    have h := pslHomeomorphDistinctTriples_symm_smul (zeroOneInftyDistinctTriples 𝕜) (T p) k
    rw [coe_zeroOneInftyDistinctTriples] at h
    exact h
  have heq : S.domRestrict (fun p : Fin 4 → OnePoint 𝕜 ↦ crossRatio (p 0) (p 1) (p 2) (p 3)) =
      fun p ↦ (g p)⁻¹ • (p : Fin 4 → OnePoint 𝕜) 3 := funext fun p ↦
    crossRatio_eq_psl_smul _ (inv_smul_eq_iff.2 (by simpa using (hg p 0).symm))
      (inv_smul_eq_iff.2 (by simpa using (hg p 1).symm))
      (inv_smul_eq_iff.2 (by simpa using (hg p 2).symm))
  rw [continuousOn_iff_continuous_domRestrict, heq]
  exact ((pslHomeomorphDistinctTriples _).symm.continuous.comp hT).inv.smul
    ((continuous_apply 3).comp continuous_subtypeVal)

/-- The cross ratio is continuous at a quadruple whose first three points are pairwise distinct,
over a proper algebraically closed normed field such as `ℂ`. -/
theorem continuousAt_crossRatio_of_pairwise_ne {p : Fin 4 → OnePoint 𝕜} (h01 : p 0 ≠ p 1)
    (h02 : p 0 ≠ p 2) (h12 : p 1 ≠ p 2) :
    ContinuousAt (fun p : Fin 4 → OnePoint 𝕜 ↦ crossRatio (p 0) (p 1) (p 2) (p 3)) p :=
  continuousOn_crossRatio_of_pairwise_ne.continuousAt
    (((isOpen_ne_fun (continuous_apply 0) (continuous_apply 1)).inter
      ((isOpen_ne_fun (continuous_apply 0) (continuous_apply 2)).inter
        (isOpen_ne_fun (continuous_apply 1) (continuous_apply 2)))).mem_nhds ⟨h01, h02, h12⟩)

/-- **Continuity of the cross ratio of moving points.** If `a`, `b`, `c` and `d` are continuous
at `x`, and `a x`, `b x`, `c x` are pairwise distinct, then `y ↦ crossRatio (a y) (b y) (c y) (d y)`
is continuous at `x`, over a proper algebraically closed normed field such as `ℂ`. -/
theorem _root_.ContinuousAt.crossRatio {X : Type*} [TopologicalSpace X] {a b c d : X → OnePoint 𝕜}
    {x : X} (ha : ContinuousAt a x) (hb : ContinuousAt b x) (hc : ContinuousAt c x)
    (hd : ContinuousAt d x) (hab : a x ≠ b x) (hac : a x ≠ c x) (hbc : b x ≠ c x) :
    ContinuousAt (fun y ↦ crossRatio (a y) (b y) (c y) (d y)) x :=
  (continuousAt_crossRatio_of_pairwise_ne (p := ![a x, b x, c x, d x]) hab hac hbc).comp
    (f := fun y ↦ ![a y, b y, c y, d y]) (continuousAt_pi.2 fun k ↦ by fin_cases k <;> assumption)

/-- **The set where the cross ratio of moving points is finite is open.** For continuous maps `a`,
`b`, `c` and `d` from a topological space to `OnePoint 𝕜`, over a proper algebraically closed
normed field such as `ℂ`, the set of `x` at which `crossRatio (a x) (b x) (c x) (d x)` is finite
is open. At such a point `a x`, `b x`, `c x` are pairwise distinct
(`OnePoint.crossRatio_of_not_pairwise_ne`), so the cross ratio is continuous there. -/
theorem isOpen_setOf_crossRatio_ne_infty {X : Type*} [TopologicalSpace X]
    {a b c d : X → OnePoint 𝕜} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hd : Continuous d) : IsOpen {x | crossRatio (a x) (b x) (c x) (d x) ≠ ∞} := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  obtain ⟨hab, hac, hbc⟩ := not_not.1 (mt (crossRatio_of_not_pairwise_ne _) hx)
  exact (ha.continuousAt.crossRatio hb.continuousAt hc.continuousAt hd.continuousAt hab hac
    hbc).eventually_ne hx

end OnePoint

end
