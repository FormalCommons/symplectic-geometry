/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.DistinctTriples
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Basic
import SymplecticGeometry.Data.Finset.Card
import SymplecticGeometry.Data.Set.Function
import SymplecticGeometry.Topology.Compactification.OnePoint.CrossRatio

/-!
# The cross ratio at a quadruple with one coincidence

Over a proper algebraically closed normed field `𝕜` such as `ℂ`, the cross ratio
`OnePoint.crossRatio a b c d`, the image of `d` under the Möbius transformation carrying `a`, `b`,
`c` to `0`, `1`, `∞`, depends continuously on the four points wherever `a`, `b`, `c` are pairwise
distinct, whatever `d` is (`OnePoint.continuousOn_crossRatio_of_pairwise_ne`). This extends Tau
Ceti's `OnePoint.continuousOn_crossRatio`, which covers quadruples of distinct points, and has the
same proof: the Möbius transformation depends continuously on `(a, b, c)` by
`OnePoint.pslHomeomorphDistinctTriples`, and the cross ratio is its inverse applied to `d`.

At a quadruple whose points are distinct except for one pair of positions `{i, j}`, the cross
ratio of distinct points nearby converges to `OnePoint.crossRatioOfPair i j`
(`OnePoint.tendsto_crossRatio_crossRatioOfPair`): `0` for `{0, 3}` and `{1, 2}`, `1` for `{1, 3}`
and `{0, 2}`, and `∞` for `{2, 3}` and `{0, 1}`. For the pairs that contain the last position this
is the value of the cross ratio there, by continuity. For the other pairs the convention
`crossRatio a b c d = ∞` for `a`, `b`, `c` not pairwise distinct gives the limit only for `{0, 1}`;
a double transposition of the four points (`OnePoint.crossRatio_swap_within_pairs_of_ne`,
`OnePoint.crossRatio_swap_pairs_of_ne`) leaves the cross ratio of distinct points unchanged and
moves the coincidence to a pair that contains the last position. So the values of
`crossRatioOfPair` on complementary pairs agree. The compactification of the moduli space of
marked spheres by cross ratios, as in McDuff–Salamon, uses this extension of the cross ratio to
quadruples with one coincidence; here it is written in the normalization of Tau Ceti's
`OnePoint.crossRatio`.

`OnePoint.crossRatioExtend x` puts these values together into one function of a quadruple `x`:
the cross ratio where `x 0`, `x 1`, `x 2` are pairwise distinct, and `crossRatioOfPair` of the
positions of a coincidence among them otherwise. At a quadruple that is injective away from one
position and has the coincidence `x i = x j`, it is `crossRatioOfPair i j`, whichever the pair
is. Two quadruples that are injective away from one position, such that at each position the first
takes a value `a` or the second a value `b`, have their coincidences at complementary pairs, so
their values agree (`OnePoint.crossRatioExtend_eq_of_forall_or`); this is what makes the cross
ratios of a tree of spheres independent of the component on which they are computed. Like the
cross ratio, `crossRatioExtend` does not change when the four points are moved by a Möbius
transformation (`OnePoint.crossRatioExtend_smul`).

## Main definitions

* `OnePoint.crossRatioOfPair i j`: the limit of the cross ratio at a coincidence of the points at
  the positions `i` and `j`.
* `OnePoint.crossRatioExtend x`: the cross ratio of a quadruple with at most one coincidence.

## Main results

* `OnePoint.continuousOn_crossRatio_of_pairwise_ne`: continuity of the cross ratio where its first
  three points are pairwise distinct.
* `OnePoint.continuousAt_crossRatio_of_pairwise_ne`: the same at one such quadruple.
* `OnePoint.tendsto_crossRatio_crossRatioOfPair`: the cross ratio of distinct points tends to
  `crossRatioOfPair i j` at a quadruple whose only coincidence is `p i = p j`.
* `OnePoint.crossRatioExtend_eq_crossRatioOfPair`: the value of `crossRatioExtend` at a
  quadruple with one coincidence.
* `OnePoint.crossRatioExtend_eq_of_forall_or`: `crossRatioExtend` agrees on two quadruples
  whose coincidences are at complementary pairs.
* `OnePoint.crossRatioExtend_smul`: Möbius invariance of `crossRatioExtend`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Appendix D (the compactification of the moduli space of marked
  spheres by cross ratios).
-/

public section

open Filter Function Set Topology
open scoped MatrixGroups

namespace OnePoint

section Field

variable {K : Type*} [Field K]

variable (K) in
/-- The limit of the cross ratio `crossRatio (x 0) (x 1) (x 2) (x 3)` of distinct points at a
coincidence of the points at the positions `i` and `j`, and nothing else
(`OnePoint.tendsto_crossRatio_crossRatioOfPair`): `0` for the pairs `{0, 3}` and `{1, 2}`, `1` for
`{1, 3}` and `{0, 2}`, and `∞` for `{2, 3}` and `{0, 1}`, as well as for `i = j`. -/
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
points (`OnePoint.tendsto_crossRatio_crossRatioOfPair`). -/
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

/-- **`crossRatioExtend` on two quadruples that split along complementary pairs.** Let `x` and
`y` be quadruples, each injective away from one position, such that at every position `x` takes
the value `a` or `y` takes the value `b`. Then `x` and `y` each have exactly one coincidence, at
complementary pairs of positions, and `crossRatioExtend x = crossRatioExtend y`. -/
theorem crossRatioExtend_eq_of_forall_or {x y : Fin 4 → OnePoint K} {a b : OnePoint K}
    (h : ∀ k, x k = a ∨ y k = b) {k l : Fin 4} (hx : InjOn x {k}ᶜ) (hy : InjOn y {l}ᶜ) :
    crossRatioExtend x = crossRatioExtend y := by
  classical
  set A := Finset.univ.filter (x · = a)
  set B := Finset.univ.filter (y · = b)
  have hAB : A ∪ B = Finset.univ := Finset.eq_univ_of_forall fun m ↦ by simpa [A, B] using h m
  have hsum := Finset.card_union_add_card_inter A B
  rw [hAB, Finset.card_univ, Fintype.card_fin] at hsum
  have hA : A.card ≤ 2 := hx.card_filter_eq_le_two _ _
  have hB : B.card ≤ 2 := hy.card_filter_eq_le_two _ _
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
  rw [crossRatioExtend_eq_crossRatioOfPair ha hxa hx,
    crossRatioExtend_eq_crossRatioOfPair hb hyb hy]
  exact crossRatioOfPair_eq_of_pairwise_ne ha (hne (.inl rfl) (.inl rfl))
    (hne (.inl rfl) (.inr rfl)) (hne (.inr rfl) (.inl rfl)) (hne (.inr rfl) (.inr rfl)) hb

/-- **Möbius invariance of `crossRatioExtend`.** Moving the four points by a Möbius
transformation does not change `crossRatioExtend`. -/
@[simp]
theorem crossRatioExtend_smul (g : PGL(2, K)) (x : Fin 4 → OnePoint K) :
    crossRatioExtend (fun k ↦ g • x k) = crossRatioExtend x := by
  simp only [crossRatioExtend_def, crossRatio_smul]
  split_ifs <;> simp_all [smul_left_cancel_iff]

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
    mem_distinctTriples.2 fun k l hkl ↦ by
      obtain ⟨h01, h02, h12⟩ := p.property
      fin_cases k <;> fin_cases l <;> simp_all [eq_comm]⟩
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

/-- The cross ratio of distinct points converges, at a quadruple `p` whose first three points are
pairwise distinct, to the cross ratio of `p` taken after a reordering `σ` of the positions that
leaves the cross ratio of distinct points unchanged. -/
private theorem tendsto_crossRatio_of_perm {p : Fin 4 → OnePoint 𝕜} (σ : Fin 4 → Fin 4)
    (hσ : ∀ x : Fin 4 → OnePoint 𝕜, Injective x →
      crossRatio (x (σ 0)) (x (σ 1)) (x (σ 2)) (x (σ 3)) = crossRatio (x 0) (x 1) (x 2) (x 3))
    (hp : p (σ 0) ≠ p (σ 1) ∧ p (σ 0) ≠ p (σ 2) ∧ p (σ 1) ≠ p (σ 2)) :
    Tendsto (fun x : Fin 4 → OnePoint 𝕜 ↦ crossRatio (x 0) (x 1) (x 2) (x 3))
      (𝓝[{x | Injective x}] p)
      (𝓝 (crossRatio (p (σ 0)) (p (σ 1)) (p (σ 2)) (p (σ 3)))) := by
  have hc : ContinuousAt (fun x : Fin 4 → OnePoint 𝕜 ↦ x ∘ σ) p :=
    (continuous_pi fun k ↦ continuous_apply (σ k)).continuousAt
  have h := (continuousAt_crossRatio_of_pairwise_ne (𝕜 := 𝕜) hp.1 hp.2.1 hp.2.2).comp hc
  exact (h.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_of_forall fun x hx ↦ hσ x hx)

/-- **The cross ratio at a quadruple with one coincidence.** At a quadruple `p` whose points are
distinct except that `p i = p j`, the cross ratio of distinct points `x` tends to
`crossRatioOfPair 𝕜 i j` as `x` tends to `p`. -/
theorem tendsto_crossRatio_crossRatioOfPair {p : Fin 4 → OnePoint 𝕜} {i j : Fin 4} (hij : i ≠ j)
    (hp : p i = p j) (hinj : InjOn p {i}ᶜ) :
    Tendsto (fun x : Fin 4 → OnePoint 𝕜 ↦ crossRatio (x 0) (x 1) (x 2) (x 3))
      (𝓝[{x | Injective x}] p) (𝓝 (crossRatioOfPair 𝕜 i j)) := by
  -- Two points of `p` differ unless their positions are `i` and `j`.
  have hd (k l : Fin 4) (hkl : k ≠ l) (h₁ : k ≠ i ∨ l ≠ j) (h₂ : k ≠ j ∨ l ≠ i) : p k ≠ p l :=
    hinj.ne_of_eq_of_compl_singleton hij hp hkl h₁ h₂
  -- The two double transpositions that are used.
  have hσ₁ : ∀ x : Fin 4 → OnePoint 𝕜, Injective x →
      crossRatio (x 1) (x 0) (x 3) (x 2) = crossRatio (x 0) (x 1) (x 2) (x 3) := fun x hx ↦
    crossRatio_swap_within_pairs_of_ne (hx.ne (by decide)) (hx.ne (by decide)) (hx.ne (by decide))
      (hx.ne (by decide)) (hx.ne (by decide)) (hx.ne (by decide))
  have hσ₂ : ∀ x : Fin 4 → OnePoint 𝕜, Injective x →
      crossRatio (x 2) (x 3) (x 0) (x 1) = crossRatio (x 0) (x 1) (x 2) (x 3) := fun x hx ↦
    crossRatio_swap_pairs_of_ne (hx.ne (by decide)) (hx.ne (by decide)) (hx.ne (by decide))
      (hx.ne (by decide)) (hx.ne (by decide)) (hx.ne (by decide))
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *
  all_goals first
    | exact absurd rfl hij
    | convert tendsto_crossRatio_of_perm id (fun _ _ ↦ rfl) ⟨hd 0 1 (by decide) (by decide)
        (by decide), hd 0 2 (by decide) (by decide) (by decide), hd 1 2 (by decide) (by decide)
        (by decide)⟩ using 2; simp [hp, hd, crossRatioOfPair_def]
    | convert tendsto_crossRatio_of_perm ![1, 0, 3, 2] hσ₁ ⟨hd 1 0 (by decide) (by decide)
        (by decide), hd 1 3 (by decide) (by decide) (by decide), hd 0 3 (by decide) (by decide)
        (by decide)⟩ using 2; simp [hp, hd, crossRatioOfPair_def]
    | convert tendsto_crossRatio_of_perm ![2, 3, 0, 1] hσ₂ ⟨hd 2 3 (by decide) (by decide)
        (by decide), hd 2 0 (by decide) (by decide) (by decide), hd 3 0 (by decide) (by decide)
        (by decide)⟩ using 2; simp [hp, crossRatioOfPair_def]

end OnePoint

end
