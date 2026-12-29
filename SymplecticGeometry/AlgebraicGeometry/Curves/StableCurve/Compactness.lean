/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.CrossRatio
public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.Coincidence
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Forget.Basic
import Mathlib.Topology.Sequences
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Clutch
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NormalizedCoords
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.Cluster
import SymplecticGeometry.Logic.Embedding.Option
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Compactness of the space of stable curves

This file studies a point `w` of `moduliSet L` through configurations of distinct points whose
cross ratios tend to `w`.

Three distinct labels `t : Fin 3 ↪ L` fix a normalization, through the coordinates
`normalizedCoords w t` of `Moduli.lean`. The normalized approximating configurations, whose
points tend to these coordinates, and the identities between normalized coordinates with respect
to different triples are in `NormalizedCoords.lean`.

When some normalized coordinates coincide, the labels whose coordinate is a given point `c` form
a cluster. The limit lemmas of `Quadruple/Cluster.lean`, applied to normalized approximating
configurations, constrain `w` at a quadruple `q` of labels that meets the cluster. If `q` has a
single label in the cluster, swapping it for another label of the cluster leaves `w q` unchanged;
the same holds for a single label of `q` outside the cluster and the labels outside it. If `q`
has exactly two labels in the cluster, at the positions `k` and `l`, then `w q` is
`crossRatioOfPair ℂ k l`, the value of the cross ratio at a coincidence of those two points. The
same value comes out when the labels of `q` form two clusters, one of them at the positions `k`
and `l`. Where that value is finite, `w q` is, through a label of `t` in neither cluster, a
product of two values at quadruples with one coincidence each (`apply_eq_coe_mul`).

The cross ratios of a clutching satisfy the same constraints (`Clutch.lean`), and this gives every
point of `moduliSet L` as the cross ratios of a stable tree of spheres
(`TreeCurve.exists_crossRatios_eq`). The proof is by strong induction on the number of labels. If
the normalized coordinates are distinct, a tree with one component does. Otherwise take a cluster
`I`; it and its complement `J` each have at least two labels, since the labels of `t` have the
distinct coordinates `0`, `1`, `∞`. Restrict `w` to the labels of `I` together with one label of
`J`, and to those of `J` together with one label of `I`. By induction these restrictions are the
cross ratios of stable trees, and their clutching, relabelled by `L`, is a stable tree whose cross
ratios are `w`. Together with the reconstruction of a stable tree from its cross ratios
(`Reconstruction.lean`), this identifies the isomorphism classes of stable trees of spheres with
`Moduli L` (`TreeCurve.isoClassEquiv`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.isoClassEquiv`: the bijection from the isomorphism
  classes of stable trees of spheres to `Moduli L`.

## Main results

* `SymplecticGeometry.StableCurve.apply_eq_apply_of_normalizedCoords_eq`,
  `SymplecticGeometry.StableCurve.apply_eq_apply_of_normalizedCoords_ne`,
  `SymplecticGeometry.StableCurve.apply_eq_crossRatioOfPair_of_normalizedCoords_eq`: the
  constraints on `w` at quadruples that meet a cluster.
* `SymplecticGeometry.StableCurve.exists_apply_eq_crossRatioOfPair_factors_of_two_pairs`,
  `SymplecticGeometry.StableCurve.apply_eq_crossRatioOfPair_of_two_pairs`: the factors and the
  value of `w` at a quadruple whose labels form two clusters.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_crossRatios_eq`: every point of `moduliSet L`
  is the vector of cross ratios of a stable tree of spheres.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_toModuli_eq`: the same, for points of
  `Moduli L` and `TreeCurve.toModuli`.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_strictMono_tendsto_toModuli_of_tendsto_forget`:
  a sequence of points of `Moduli L` whose images under two maps forgetting marks converge has a
  subsequence that tends to the point of a stable tree, which forgets to the two limits.
* `SymplecticGeometry.StableCurve.TreeCurve.reprTree`: a chosen stable tree over each point of
  `Moduli L`.
* `SymplecticGeometry.StableCurve.TreeCurve.nonempty_iso_iff_toModuli_eq`: two stable trees of
  spheres are isomorphic exactly when they have the same point of `Moduli L`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open Filter Function Set Topology OnePoint

namespace SymplecticGeometry

namespace StableCurve

variable {L : Type*}

variable [Fintype L]

/-! ### Clusters of normalized coordinates -/

/-- **Replacing a label of a cluster.** Let `w ∈ moduliSet L`, and let `q`, `q'` be quadruples of
labels that agree away from the position `k`, such that the normalized coordinates of `q k` and
`q' k` are a point `c` and those of the other labels of `q` are not. Then `w q' = w q`. -/
theorem apply_eq_apply_of_normalizedCoords_eq {w : (Fin 4 ↪ L) → OnePoint ℂ}
    (hw : w ∈ moduliSet L) {t : Fin 3 ↪ L} {c : OnePoint ℂ} {q q' : Fin 4 ↪ L} {k : Fin 4}
    (hq : ∀ j, j ≠ k → q' j = q j) (hk : normalizedCoords w t (q k) = c)
    (hk' : normalizedCoords w t (q' k) = c)
    (hne : ∀ j, j ≠ k → normalizedCoords w t (q j) ≠ c) :
    w q' = w q := by
  obtain ⟨p, hpc, hpw⟩ := exists_tendsto_normalizedCoords_of_mem_moduliSet hw t
  have e (n : ℕ) : update (⇑(p n) ∘ ⇑q) k (p n (q' k)) = ⇑(p n) ∘ ⇑q' := by
    rw [← comp_update, ← eq_update_iff.2 ⟨rfl, hq⟩]
  have h := tendsto_crossRatio_update_of_tendsto_of_ne (k := k) (z := fun n ↦ p n (q' k))
    (x := fun n ↦ ⇑(p n) ∘ ⇑q) (p := fun j ↦ normalizedCoords w t (q j))
    (.of_forall fun n ↦ (p n).injective.comp q.injective)
    (.of_forall fun n ↦ e n ▸ (p n).injective.comp q'.injective)
    (fun j ↦ hpc (q j)) (by rw [hk, ← hk']; exact hpc (q' k)) (fun j hj ↦ hk ▸ hne j hj)
    (hpw q)
  refine tendsto_nhds_unique (hpw q') (h.congr fun n ↦ ?_)
  simp only [e, comp_apply]

/-- **Replacing a label away from a cluster.** Let `w ∈ moduliSet L`, and let `q`, `q'` be
quadruples of labels that agree away from the position `k`, such that the normalized coordinates
of the labels `q j`, `j ≠ k`, are a point `c` and those of `q k` and `q' k` are not. Then
`w q' = w q`. -/
theorem apply_eq_apply_of_normalizedCoords_ne {w : (Fin 4 ↪ L) → OnePoint ℂ}
    (hw : w ∈ moduliSet L) {t : Fin 3 ↪ L} {c : OnePoint ℂ} {q q' : Fin 4 ↪ L} {k : Fin 4}
    (hq : ∀ j, j ≠ k → q' j = q j) (hk : normalizedCoords w t (q k) ≠ c)
    (hk' : normalizedCoords w t (q' k) ≠ c)
    (heq : ∀ j, j ≠ k → normalizedCoords w t (q j) = c) :
    w q' = w q := by
  obtain ⟨p, hpc, hpw⟩ := exists_tendsto_normalizedCoords_of_mem_moduliSet hw t
  have e (n : ℕ) : update (⇑(p n) ∘ ⇑q) k (p n (q' k)) = ⇑(p n) ∘ ⇑q' := by
    rw [← comp_update, ← eq_update_iff.2 ⟨rfl, hq⟩]
  have h := tendsto_crossRatio_update_of_tendsto_of_forall_ne (k := k)
    (x := fun n ↦ ⇑(p n) ∘ ⇑q) (z := fun n ↦ p n (q' k))
    (.of_forall fun n ↦ (p n).injective.comp q.injective)
    (.of_forall fun n ↦ e n ▸ (p n).injective.comp q'.injective)
    (fun j hj ↦ heq j hj ▸ hpc (q j)) (hpc (q k)) (hpc (q' k)) hk hk' (hpw q)
  refine tendsto_nhds_unique (hpw q') (h.congr fun n ↦ ?_)
  simp only [e, comp_apply]

/-- **A quadruple with two labels in a cluster.** Let `w ∈ moduliSet L`, and let `q` be a
quadruple of labels such that the normalized coordinates of `q k` and `q l`, for positions
`k ≠ l`, are a point `c` and those of the two other labels of `q` are not. Then `w q` is
`crossRatioOfPair ℂ k l`. -/
theorem apply_eq_crossRatioOfPair_of_normalizedCoords_eq {w : (Fin 4 ↪ L) → OnePoint ℂ}
    (hw : w ∈ moduliSet L) {t : Fin 3 ↪ L} {c : OnePoint ℂ} {q : Fin 4 ↪ L} {k l : Fin 4}
    (hkl : k ≠ l) (hk : normalizedCoords w t (q k) = c) (hl : normalizedCoords w t (q l) = c)
    (hne : ∀ m, m ≠ k → m ≠ l → normalizedCoords w t (q m) ≠ c) :
    w q = crossRatioOfPair ℂ k l := by
  obtain ⟨p, hpc, hpw⟩ := exists_tendsto_normalizedCoords_of_mem_moduliSet hw t
  exact tendsto_nhds_unique (hpw q) (tendsto_crossRatio_crossRatioOfPair_of_tendsto hkl
    (.of_forall fun n ↦ (p n).injective.comp q.injective) (fun m ↦ hpc (q m))
    (hk.trans hl.symm) (fun m hm₁ hm₂ ↦ hk ▸ hne m hm₁ hm₂))

omit [Fintype L] in
/-- **A normalizing label away from two clusters.** Let `q` be a quadruple of labels such that
the normalized coordinates of `q i` and `q j` agree exactly when `i` and `j` both lie in `{k, l}`
or both lie outside it. Then the normalized coordinate of one of the normalizing labels `t m` is
that of no label of `q`. -/
theorem exists_normalizedCoords_ne_of_two_pairs {w : (Fin 4 ↪ L) → OnePoint ℂ} {t : Fin 3 ↪ L}
    {q : Fin 4 ↪ L} {k l : Fin 4}
    (hN : ∀ i j, normalizedCoords w t (q i) = normalizedCoords w t (q j) ↔
      (i = k ∨ i = l ↔ j = k ∨ j = l)) :
    ∃ m : Fin 3, ∀ i, normalizedCoords w t (q i) ≠ normalizedCoords w t (t m) := by
  obtain ⟨n, hnk, hnl⟩ : ∃ n, n ≠ k ∧ n ≠ l := by
    have : ∀ k l : Fin 4, ∃ n, n ≠ k ∧ n ≠ l := by decide
    exact this k l
  -- The normalizing labels have the distinct coordinates `0`, `1`, `∞`.
  have hinj := injective_normalizedCoords_apply_self w t
  obtain ⟨m, hmk, hmn⟩ :=
    hinj.exists_ne_and_ne hinj (by decide) (normalizedCoords w t (q k)) (normalizedCoords w t (q n))
  refine ⟨m, fun i hi ↦ ?_⟩
  by_cases h : i = k ∨ i = l
  · exact hmk (hi.symm.trans ((hN i k).2 (iff_of_true h (.inl rfl))))
  · exact hmn (hi.symm.trans ((hN i n).2 (iff_of_false h (by tauto))))

/-- **A finite value at two clusters as a product.** Let `w ∈ moduliSet L`, and let `q` be a
quadruple of labels such that, for positions `k ≠ l`, the normalized coordinates of `q i` and
`q j` agree exactly when `i` and `j` both lie in `{k, l}` or both lie outside it. Suppose that
`crossRatioOfPair ℂ k l` is finite, that is, the clusters are not at the positions `{0, 1}` and
`{2, 3}`. Then there are a label `d` and the quadruples `q₁ = q 0, q 1, q 2, d` and
`q₂ = q 0, d, q 2, q 3`, at both of which `w` takes the value `crossRatioOfPair ℂ k l`, and each
with a position off which the normalized coordinates of its labels are pairwise distinct. By
`apply_eq_coe_mul`, `w q` is then the product of the values at `q₁` and `q₂`.

The label `d` is a normalizing label away from both clusters
(`exists_normalizedCoords_ne_of_two_pairs`), and each of `q₁`, `q₂` has a single coincidence of
coordinates, so its value is given by `apply_eq_crossRatioOfPair_of_normalizedCoords_eq`. -/
theorem exists_apply_eq_crossRatioOfPair_factors_of_two_pairs {w : (Fin 4 ↪ L) → OnePoint ℂ}
    (hw : w ∈ moduliSet L) {t : Fin 3 ↪ L} {q : Fin 4 ↪ L} {k l : Fin 4} (hkl : k ≠ l)
    (hN : ∀ i j, normalizedCoords w t (q i) = normalizedCoords w t (q j) ↔
      (i = k ∨ i = l ↔ j = k ∨ j = l))
    (hfin : crossRatioOfPair ℂ k l ≠ ∞) :
    ∃ (d : L) (q₁ q₂ : Fin 4 ↪ L), ⇑q₁ = ![q 0, q 1, q 2, d] ∧ ⇑q₂ = ![q 0, d, q 2, q 3] ∧
      w q₁ = crossRatioOfPair ℂ k l ∧ w q₂ = crossRatioOfPair ℂ k l ∧
      (∃ a, ∀ i j, i ≠ a → j ≠ a → i ≠ j →
        normalizedCoords w t (q₁ i) ≠ normalizedCoords w t (q₁ j)) ∧
      (∃ a, ∀ i j, i ≠ a → j ≠ a → i ≠ j →
        normalizedCoords w t (q₂ i) ≠ normalizedCoords w t (q₂ j)) := by
  obtain ⟨m, hm⟩ := exists_normalizedCoords_ne_of_two_pairs hN
  set N := normalizedCoords w t
  have hd (i : Fin 4) : q i ≠ t m := fun h ↦ hm i (by rw [h])
  have hd' (i : Fin 4) : N (t m) ≠ N (q i) := (hm i).symm
  have hval (r : Fin 4 ↪ L) {a b : Fin 4} (hab : a ≠ b) (h : N (r a) = N (r b))
      (hne : ∀ c, c ≠ a → c ≠ b → N (r c) ≠ N (r a)) : w r = crossRatioOfPair ℂ a b :=
    apply_eq_crossRatioOfPair_of_normalizedCoords_eq hw hab rfl h.symm hne
  let q₁ : Fin 4 ↪ L := ⟨![q 0, q 1, q 2, t m], by rw [Fin.injective_four_iff]; simp [hd]⟩
  let q₂ : Fin 4 ↪ L := ⟨![q 0, t m, q 2, q 3], by
    rw [Fin.injective_four_iff]; simp [hd, (hd _).symm]⟩
  have h₁ : ⇑q₁ = ![q 0, q 1, q 2, t m] := Function.Embedding.coeFn_mk _ _
  have h₂ : ⇑q₂ = ![q 0, t m, q 2, q 3] := Function.Embedding.coeFn_mk _ _
  refine ⟨t m, q₁, q₂, h₁, h₂, ?_⟩
  -- The clusters `{0, 3}` and `{1, 2}`: the two factors are `0`.
  have h03 {c : OnePoint ℂ} (hc₁ : crossRatioOfPair ℂ 1 2 = c) (hc₂ : crossRatioOfPair ℂ 0 3 = c)
      (e30 : N (q 3) = N (q 0)) (e21 : N (q 2) = N (q 1)) (n01 : N (q 0) ≠ N (q 1)) :
      w q₁ = c ∧ w q₂ = c ∧ (∃ a, ∀ i j, i ≠ a → j ≠ a → i ≠ j → N (q₁ i) ≠ N (q₁ j)) ∧
        (∃ a, ∀ i j, i ≠ a → j ≠ a → i ≠ j → N (q₂ i) ≠ N (q₂ j)) := by
    refine ⟨(hval q₁ (by decide) (by simp [h₁, e21]) fun c hc1 hc2 ↦ ?_).trans hc₁,
      (hval q₂ (by decide) (by simp [h₂, e30]) fun c hc1 hc2 ↦ ?_).trans hc₂,
      ⟨1, fun i j hi hj hij ↦ ?_⟩, ⟨0, fun i j hi hj hij ↦ ?_⟩⟩
    · fin_cases c <;> simp [h₁, n01, hd'] at hc1 hc2 ⊢
    · fin_cases c <;> simp [h₂, e21, Ne.symm n01, hd'] at hc1 hc2 ⊢
    · fin_cases i <;> fin_cases j <;> simp [h₁, e21, n01, Ne.symm n01, hm, hd'] at hi hj hij ⊢
    · fin_cases i <;> fin_cases j <;>
        simp [h₂, e21, e30, n01, Ne.symm n01, hm, hd'] at hi hj hij ⊢
  -- The clusters `{0, 2}` and `{1, 3}`: the two factors are `1`.
  have h02 {c : OnePoint ℂ} (hc : crossRatioOfPair ℂ 0 2 = c)
      (e20 : N (q 2) = N (q 0)) (e31 : N (q 3) = N (q 1)) (n01 : N (q 0) ≠ N (q 1)) :
      w q₁ = c ∧ w q₂ = c ∧ (∃ a, ∀ i j, i ≠ a → j ≠ a → i ≠ j → N (q₁ i) ≠ N (q₁ j)) ∧
        (∃ a, ∀ i j, i ≠ a → j ≠ a → i ≠ j → N (q₂ i) ≠ N (q₂ j)) := by
    refine ⟨(hval q₁ (by decide) (by simp [h₁, e20]) fun c hc1 hc2 ↦ ?_).trans hc,
      (hval q₂ (by decide) (by simp [h₂, e20]) fun c hc1 hc2 ↦ ?_).trans hc,
      ⟨0, fun i j hi hj hij ↦ ?_⟩, ⟨0, fun i j hi hj hij ↦ ?_⟩⟩
    · fin_cases c <;> simp [h₁, Ne.symm n01, hd'] at hc1 hc2 ⊢
    · fin_cases c <;> simp [h₂, e31, Ne.symm n01, hd'] at hc1 hc2 ⊢
    · fin_cases i <;> fin_cases j <;> simp [h₁, e20, n01, Ne.symm n01, hm, hd'] at hi hj hij ⊢
    · fin_cases i <;> fin_cases j <;>
        simp [h₂, e20, e31, n01, Ne.symm n01, hm, hd'] at hi hj hij ⊢
  have e (i j : Fin 4) (h : (i = k ∨ i = l ↔ j = k ∨ j = l)) : N (q i) = N (q j) :=
    (hN i j).2 h
  have n (i j : Fin 4) (h : ¬(i = k ∨ i = l ↔ j = k ∨ j = l)) : N (q i) ≠ N (q j) :=
    fun h' ↦ h ((hN i j).1 h')
  fin_cases k <;> fin_cases l
  all_goals first
    | exact absurd rfl hkl
    | (simp at hfin; done)
    | exact h03 (by simp) (by simp) (e 3 0 (by decide)) (e 2 1 (by decide)) (n 0 1 (by decide))
    | exact h02 (by simp) (e 2 0 (by decide)) (e 3 1 (by decide)) (n 0 1 (by decide))

/-- **A quadruple whose labels form two clusters.** Let `w ∈ moduliSet L`, and let `q` be a
quadruple of labels such that, for positions `k ≠ l`, the normalized coordinates of `q i` and
`q j` agree exactly when `i` and `j` both lie in `{k, l}` or both lie outside it. Then `w q` is
`crossRatioOfPair ℂ k l`, which is also `crossRatioOfPair` of the two other positions. This is
the counterpart of `apply_eq_crossRatioOfPair_of_normalizedCoords_eq` for two coincidences. When
`crossRatioOfPair ℂ k l` is finite, `w q` is the product of two factors that both take this value
(`exists_apply_eq_crossRatioOfPair_factors_of_two_pairs`), which is `0` or `1`. When the clusters
are at the positions `{0, 1}` and `{2, 3}`, take a normalizing label `d` away from both: a finite
value at `q` would make the value `∞` at `q 0, q 1, q 2, d` the product of the value at `q` and
the value `0` at `q 0, q 3, q 2, d` (`apply_eq_coe_mul`). -/
theorem apply_eq_crossRatioOfPair_of_two_pairs {w : (Fin 4 ↪ L) → OnePoint ℂ}
    (hw : w ∈ moduliSet L) {t : Fin 3 ↪ L} {q : Fin 4 ↪ L} {k l : Fin 4} (hkl : k ≠ l)
    (hN : ∀ i j, normalizedCoords w t (q i) = normalizedCoords w t (q j) ↔
      (i = k ∨ i = l ↔ j = k ∨ j = l)) :
    w q = crossRatioOfPair ℂ k l := by
  have h : ⇑q = ![q 0, q 1, q 2, q 3] := by
    ext i
    fin_cases i <;> simp
  by_cases hfin : crossRatioOfPair ℂ k l = ∞
  swap
  · -- A finite value `c`, which is `0` or `1`, is the product of two factors equal to `c`.
    obtain ⟨c, hc⟩ := ne_infty_iff_exists.1 hfin
    obtain ⟨d, q₁, q₂, h₁, h₂, hv₁, hv₂, -, -⟩ :=
      exists_apply_eq_crossRatioOfPair_factors_of_two_pairs hw hkl hN hfin
    rw [apply_eq_coe_mul hw h₁ h₂ h (hv₁.trans hc.symm) (hv₂.trans hc.symm), ← hc]
    have hc01 : c = 0 ∨ c = 1 := by
      fin_cases k <;> fin_cases l <;> first
        | (simp at hfin; done) | (left; simpa using hc) | (right; simpa using hc)
    rcases hc01 with rfl | rfl <;> simp
  -- The clusters `{0, 1}` and `{2, 3}`: the value at `q₁` is `∞`, but a finite value at `q`
  -- would make it the product of that value and the value `0` at `q₃`.
  obtain ⟨m, hm⟩ := exists_normalizedCoords_ne_of_two_pairs hN
  set N := normalizedCoords w t
  have hd (i : Fin 4) : q i ≠ t m := fun h ↦ hm i (by rw [h])
  have hd' (i : Fin 4) : N (t m) ≠ N (q i) := (hm i).symm
  have e (i j : Fin 4) (h : (i = k ∨ i = l ↔ j = k ∨ j = l)) : N (q i) = N (q j) :=
    (hN i j).2 h
  have n (i j : Fin 4) (h : ¬(i = k ∨ i = l ↔ j = k ∨ j = l)) : N (q i) ≠ N (q j) :=
    fun h' ↦ h ((hN i j).1 h')
  obtain ⟨e10, e32, n02⟩ : N (q 1) = N (q 0) ∧ N (q 3) = N (q 2) ∧ N (q 0) ≠ N (q 2) := by
    fin_cases k <;> fin_cases l
    all_goals first
      | exact absurd rfl hkl
      | (simp at hfin; done)
      | exact ⟨e 1 0 (by decide), e 3 2 (by decide), n 0 2 (by decide)⟩
  let q₁ : Fin 4 ↪ L := ⟨![q 0, q 1, q 2, t m], by rw [Fin.injective_four_iff]; simp [hd]⟩
  let q₃ : Fin 4 ↪ L := ⟨![q 0, q 3, q 2, t m], by rw [Fin.injective_four_iff]; simp [hd]⟩
  have h₁ : ⇑q₁ = ![q 0, q 1, q 2, t m] := Function.Embedding.coeFn_mk _ _
  have h₃ : ⇑q₃ = ![q 0, q 3, q 2, t m] := Function.Embedding.coeFn_mk _ _
  have hval (r : Fin 4 ↪ L) {a b : Fin 4} (hab : a ≠ b) (h : N (r a) = N (r b))
      (hne : ∀ c, c ≠ a → c ≠ b → N (r c) ≠ N (r a)) : w r = crossRatioOfPair ℂ a b :=
    apply_eq_crossRatioOfPair_of_normalizedCoords_eq hw hab rfl h.symm hne
  have hv₁ : w q₁ = ∞ :=
    (hval q₁ (by decide) (by simp [h₁, e10]) fun c hc1 hc2 ↦ by
      fin_cases c <;> simp [h₁, Ne.symm n02, hd'] at hc1 hc2 ⊢).trans crossRatioOfPair_zero_one
  have hv₃ : w q₃ = (0 : ℂ) :=
    (hval q₃ (by decide) (by simp [h₃, e32]) fun c hc1 hc2 ↦ by
      fin_cases c <;> simp [h₃, e32, n02, hd'] at hc1 hc2 ⊢).trans crossRatioOfPair_one_two
  rw [hfin]
  by_contra hq
  have hmul := apply_eq_coe_mul hw h h₃ h₁ (coe_affineChart_of_ne_infty hq).symm hv₃
  rw [hv₁] at hmul
  exact coe_ne_infty _ hmul.symm

/-! ### Every point of the space comes from a stable tree -/

namespace TreeCurve

/-- **The clutching along a cluster has the cross ratios `w`.** Let `w ∈ moduliSet L`, let `I` be
the labels whose normalized coordinate is `c` and `J` the others, and let `i₀ ∈ I`, `j₀ ∈ J`. If
`C₁` has the cross ratios of `w` on `I`, with its mark `none` standing for `j₀`, and `C₂` those of
`w` on `J`, with `none` standing for `i₀`, then the clutching of `C₁` and `C₂`, relabelled by `L`,
has the cross ratios `w`. -/
private theorem crossRatios_reindex_clutch {w : (Fin 4 ↪ L) → OnePoint ℂ} (hw : w ∈ moduliSet L)
    {t : Fin 3 ↪ L} {c : OnePoint ℂ} [DecidablePred fun l ↦ normalizedCoords w t l = c]
    {i₀ j₀ : L} (hi₀ : normalizedCoords w t i₀ = c) (hj₀ : normalizedCoords w t j₀ ≠ c)
    (C₁ : TreeCurve (Option {l // normalizedCoords w t l = c}))
    (C₂ : TreeCurve (Option {l // ¬normalizedCoords w t l = c}))
    (h₁ : ∀ q, C₁.crossRatios q = w (q.trans ((Function.Embedding.subtype _).optionElim j₀
      (by simpa using hj₀))))
    (h₂ : ∀ q, C₂.crossRatios q = w (q.trans ((Function.Embedding.subtype _).optionElim i₀
      (by simpa using hi₀)))) :
    ((C₁.clutch C₂).reindex (Equiv.sumCompl _).symm.toEmbedding).crossRatios = w := by
  funext q
  rw [crossRatios_reindex]
  by_cases hI : ∀ k l, normalizedCoords w t (q k) = c → normalizedCoords w t (q l) = c → k = l
  · -- At most one label of `q` lies in the cluster: the cross ratio is read off from `C₂`.
    obtain ⟨q', hq'⟩ := q.exists_option_subtype (fun l ↦ ¬normalizedCoords w t l = c)
      fun k l hk hl ↦ hI k l (not_not.1 hk) (not_not.1 hl)
    have hq (k : Fin 4) : q' k =
        Sum.elim (fun _ ↦ none) Option.some ((q.trans (Equiv.sumCompl _).symm.toEmbedding) k) := by
      by_cases hk : normalizedCoords w t (q k) = c <;>
        simp [hq', hk, Equiv.sumCompl_symm_apply_of_pos, Equiv.sumCompl_symm_apply_of_neg]
    have hval (k : Fin 4) : (q'.trans ((Function.Embedding.subtype _).optionElim i₀
        (by simpa using hi₀))) k = if normalizedCoords w t (q k) = c then i₀ else q k := by
      by_cases hk : normalizedCoords w t (q k) = c <;> simp [hq', hk]
    rw [crossRatios_clutch_of_inr C₁ C₂ hq, h₂]
    by_cases hk : ∃ k, normalizedCoords w t (q k) = c
    · obtain ⟨k, hk⟩ := hk
      exact apply_eq_apply_of_normalizedCoords_eq hw
        (fun j hj ↦ by
          simp [hval, show ¬normalizedCoords w t (q j) = c from fun h ↦ hj (hI j k h hk)]) hk
        (by simp [hval, hk, hi₀]) fun j hj h ↦ hj (hI j k h hk)
    · push Not at hk
      congr 1
      ext k
      simp [hval, hk k]
  by_cases hJ : ∀ k l, normalizedCoords w t (q k) ≠ c → normalizedCoords w t (q l) ≠ c → k = l
  · -- At most one label of `q` lies outside the cluster: the cross ratio is read off from `C₁`.
    obtain ⟨q', hq'⟩ := q.exists_option_subtype (fun l ↦ normalizedCoords w t l = c) hJ
    have hq (k : Fin 4) : q' k =
        Sum.elim Option.some (fun _ ↦ none) ((q.trans (Equiv.sumCompl _).symm.toEmbedding) k) := by
      by_cases hk : normalizedCoords w t (q k) = c <;>
        simp [hq', hk, Equiv.sumCompl_symm_apply_of_pos, Equiv.sumCompl_symm_apply_of_neg]
    have hval (k : Fin 4) : (q'.trans ((Function.Embedding.subtype _).optionElim j₀
        (by simpa using hj₀))) k = if normalizedCoords w t (q k) = c then q k else j₀ := by
      by_cases hk : normalizedCoords w t (q k) = c <;> simp [hq', hk]
    rw [crossRatios_clutch_of_inl C₁ C₂ hq, h₁]
    by_cases hk : ∃ k, normalizedCoords w t (q k) ≠ c
    · obtain ⟨k, hk⟩ := hk
      exact apply_eq_apply_of_normalizedCoords_ne hw
        (fun j hj ↦ by simp [hval, not_not.1 fun h ↦ hj (hJ j k h hk)]) hk
        (by simpa [hval, hk] using hj₀) fun j hj ↦ not_not.1 fun h ↦ hj (hJ j k h hk)
    · push Not at hk
      congr 1
      ext k
      simp [hval, hk k]
  -- Two labels of `q` lie in the cluster and two outside it.
  push Not at hI hJ
  obtain ⟨k, l, hk, hl, hkl⟩ := hI
  obtain ⟨m, n, hm, hn, hmn⟩ := hJ
  have hne (r : Fin 4) (hrk : r ≠ k) (hrl : r ≠ l) : normalizedCoords w t (q r) ≠ c := by
    -- Otherwise `k`, `l`, `r`, `m`, `n` would be five distinct positions.
    intro hr
    have hmk : m ≠ k := by rintro rfl; exact hm hk
    have hml : m ≠ l := by rintro rfl; exact hm hl
    have hmr : m ≠ r := by rintro rfl; exact hm hr
    have hnk : n ≠ k := by rintro rfl; exact hn hk
    have hnl : n ≠ l := by rintro rfl; exact hn hl
    have hnr : n ≠ r := by rintro rfl; exact hn hr
    omega
  rw [crossRatios_clutch_eq_crossRatioOfPair C₁ C₂ hkl (a := ⟨q k, hk⟩) (b := ⟨q l, hl⟩)
    (by simp [Equiv.sumCompl_symm_apply_of_pos, hk])
    (by simp [Equiv.sumCompl_symm_apply_of_pos, hl])
    fun r hrk hrl ↦ ⟨⟨q r, hne r hrk hrl⟩, by
      simp [Equiv.sumCompl_symm_apply_of_neg, hne r hrk hrl]⟩,
    apply_eq_crossRatioOfPair_of_normalizedCoords_eq hw hkl hk hl hne]

/-- **Every point of the space of stable curves comes from a stable tree.** Every point `w` of
`moduliSet L` is the vector of cross ratios of a stable tree of spheres with marks labelled by
`L`. -/
theorem exists_crossRatios_eq {w : (Fin 4 ↪ L) → OnePoint ℂ} (hw : w ∈ moduliSet L) :
    ∃ C : TreeCurve L, C.IsStable ∧ C.crossRatios = w := by
  classical
  induction hn : Fintype.card L using Nat.strong_induction_on generalizing L with
  | _ n ih =>
  subst hn
  have hL : 3 ≤ Fintype.card L := by
    rw [moduliSet_def] at hw
    exact hw.1
  obtain ⟨t⟩ : Nonempty (Fin 3 ↪ L) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hL)
  by_cases hinj : Injective (normalizedCoords w t)
  · -- Distinct normalized coordinates: a tree with one component.
    exact ⟨ofConfig ⟨_, hinj⟩, isStable_ofConfig _ hL,
      by rw [crossRatios_ofConfig, ← eq_crossRatios_normalizedCoords hw hinj]⟩
  -- A cluster of at least two labels: those with the normalized coordinate of `a`.
  obtain ⟨a, b, hab, hne⟩ := not_injective_iff.1 hinj
  -- Two labels of `t` lie outside the cluster, since their normalized coordinates are distinct.
  obtain ⟨h01, h02, h12⟩ := Fin.injective_three_iff.1 (injective_normalizedCoords_apply_self w t)
  obtain ⟨j₁, j₂, hj, hj₁, hj₂⟩ : ∃ j₁ j₂, j₁ ≠ j₂ ∧ normalizedCoords w t j₁ ≠
      normalizedCoords w t a ∧ normalizedCoords w t j₂ ≠ normalizedCoords w t a := by
    by_cases h0 : normalizedCoords w t (t 0) = normalizedCoords w t a
    · exact ⟨t 1, t 2, t.injective.ne (by decide),
        fun h ↦ h01 (h0.trans h.symm),
        fun h ↦ h02 (h0.trans h.symm)⟩
    by_cases h1 : normalizedCoords w t (t 1) = normalizedCoords w t a
    · exact ⟨t 0, t 2, t.injective.ne (by decide), h0,
        fun h ↦ h12 (h1.trans h.symm)⟩
    exact ⟨t 0, t 1, t.injective.ne (by decide), h0, h1⟩
  have hcard : Fintype.card {l // normalizedCoords w t l = normalizedCoords w t a} +
      Fintype.card {l // ¬normalizedCoords w t l = normalizedCoords w t a} = Fintype.card L := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl _)
  have hI : 1 < Fintype.card {l // normalizedCoords w t l = normalizedCoords w t a} :=
    Fintype.one_lt_card_iff.2 ⟨⟨a, rfl⟩, ⟨b, hab.symm⟩, by simpa [Subtype.ext_iff] using hne⟩
  have hJ : 1 < Fintype.card {l // ¬normalizedCoords w t l = normalizedCoords w t a} :=
    Fintype.one_lt_card_iff.2 ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩, by simpa [Subtype.ext_iff] using hj⟩
  -- The restrictions of `w` to the cluster and to its complement come from stable trees.
  have h₁ : 3 ≤ Fintype.card (Option {l // normalizedCoords w t l = normalizedCoords w t a}) := by
    rw [Fintype.card_option]
    omega
  have h₂ : 3 ≤ Fintype.card (Option {l // ¬normalizedCoords w t l = normalizedCoords w t a}) := by
    rw [Fintype.card_option]
    omega
  obtain ⟨C₁, hC₁, hw₁⟩ := ih _ (by rw [Fintype.card_option]; omega)
    (StableCurve.forget ((Function.Embedding.subtype _).optionElim j₁ (by simpa using hj₁)) h₁
      ⟨w, hw⟩).property rfl
  obtain ⟨C₂, hC₂, hw₂⟩ := ih _ (by rw [Fintype.card_option]; omega)
    (StableCurve.forget ((Function.Embedding.subtype _).optionElim a (by simp)) h₂
      ⟨w, hw⟩).property rfl
  exact ⟨_, (isStable_reindex_equiv_iff _ _).2 (IsStable.clutch C₁ C₂ hC₁ hC₂),
    crossRatios_reindex_clutch hw rfl hj₁ C₁ C₂ (fun q ↦ by rw [hw₁, forget_apply])
      fun q ↦ by rw [hw₂, forget_apply]⟩

/-- **Every point of `Moduli L` is the point of a stable tree.** Every point `w` of `Moduli L` is
`C.toModuli hC` for a stable tree of spheres `C` with marks labelled by `L`. -/
theorem exists_toModuli_eq (w : Moduli L) :
    ∃ (C : TreeCurve L) (hC : C.IsStable), C.toModuli hC = w := by
  obtain ⟨C, hC, hCw⟩ := exists_crossRatios_eq w.property
  exact ⟨C, hC, Subtype.ext ((C.coe_toModuli hC).trans hCw)⟩

/-- **Forgetful limits of a convergent family.** If points `D i` of `Moduli L` tend, along a
nontrivial filter, to the point of a stable tree `C`, and forgetting the marks of `D i` outside the
range of an embedding `e : L₁ ↪ L` gives points that tend to `w`, then `w` is the point of the tree
`C.forget e`. -/
theorem toModuli_forget_eq_of_tendsto {ι L₁ : Type*} [Fintype L₁] {l : Filter ι} [l.NeBot]
    {D : ι → Moduli L} {C : TreeCurve L} (hC : C.IsStable) (hD : Tendsto D l (𝓝 (C.toModuli hC)))
    {e : L₁ ↪ L} (h : 3 ≤ Fintype.card L₁) {w : Moduli L₁}
    (hw : Tendsto (fun i ↦ StableCurve.forget e h (D i)) l (𝓝 w)) :
    (C.forget e).toModuli (C.isStable_forget e h) = w := by
  rw [← C.toModuli_forget _ hC h]
  exact tendsto_nhds_unique (((continuous_forget e h).tendsto _).comp hD) hw

/-- **A common limit tree for two forgetful limits.** Let `D ν` be points of `Moduli L`, and let
`e₁ : L₁ ↪ L` and `e₂ : L₂ ↪ L` be embeddings of labels, each with at least three labels in its
domain. If forgetting the marks of `D ν` outside the range of `e₁` gives points that tend to `w₁`,
and forgetting those outside the range of `e₂` gives points that tend to `w₂`, then along a
strictly monotone `ψ` the points `D (ψ ν)` tend to the point of a stable tree `C`, and the trees
`C.forget e₁` and `C.forget e₂` have the points `w₁` and `w₂`. -/
theorem exists_strictMono_tendsto_toModuli_of_tendsto_forget {L₁ L₂ : Type*} [Fintype L₁]
    [Fintype L₂] (D : ℕ → Moduli L) {e₁ : L₁ ↪ L} {e₂ : L₂ ↪ L} (h₁ : 3 ≤ Fintype.card L₁)
    (h₂ : 3 ≤ Fintype.card L₂) {w₁ : Moduli L₁} {w₂ : Moduli L₂}
    (hw₁ : Tendsto (fun ν ↦ StableCurve.forget e₁ h₁ (D ν)) atTop (𝓝 w₁))
    (hw₂ : Tendsto (fun ν ↦ StableCurve.forget e₂ h₂ (D ν)) atTop (𝓝 w₂)) :
    ∃ (ψ : ℕ → ℕ) (C : TreeCurve L) (hC : C.IsStable), StrictMono ψ ∧
      Tendsto (fun ν ↦ D (ψ ν)) atTop (𝓝 (C.toModuli hC)) ∧
      (C.forget e₁).toModuli (C.isStable_forget e₁ h₁) = w₁ ∧
      (C.forget e₂).toModuli (C.isStable_forget e₂ h₂) = w₂ := by
  -- The space of stable curves is compact and metrizable, so `D` has a convergent subsequence,
  -- whose limit is the point of a stable tree; forgetting marks is continuous on that space.
  obtain ⟨w, ψ, hψ, hw⟩ := CompactSpace.tendsto_subseq D
  obtain ⟨C, hC, rfl⟩ := exists_toModuli_eq w
  exact ⟨ψ, C, hC, hψ, hw, toModuli_forget_eq_of_tendsto hC hw h₁ (hw₁.comp hψ.tendsto_atTop),
    toModuli_forget_eq_of_tendsto hC hw h₂ (hw₂.comp hψ.tendsto_atTop)⟩

/-- **A stable tree over a point of `Moduli L`.** A stable tree of spheres with marks labelled by
`L` whose point of `Moduli L` is `w`, chosen once and for all (`exists_toModuli_eq`). It is
determined by `w` only up to isomorphism (`nonempty_iso_iff_toModuli_eq`). -/
noncomputable def reprTree (w : Moduli L) : TreeCurve L :=
  (exists_toModuli_eq w).choose

/-- The chosen tree over a point of `Moduli L` is stable. -/
theorem isStable_reprTree (w : Moduli L) : (reprTree w).IsStable :=
  (exists_toModuli_eq w).choose_spec.choose

/-- The point of `Moduli L` of the chosen tree over `w` is `w`. -/
@[simp]
theorem toModuli_reprTree (w : Moduli L) : (reprTree w).toModuli (isStable_reprTree w) = w :=
  (exists_toModuli_eq w).choose_spec.choose_spec

/-! ### Isomorphism classes of stable trees -/

/-- **Stable trees are isomorphic exactly when they have the same point of `Moduli L`.** -/
theorem nonempty_iso_iff_toModuli_eq {C C' : TreeCurve L} (hC : C.IsStable) (hC' : C'.IsStable) :
    Nonempty (C.Iso C') ↔ C.toModuli hC = C'.toModuli hC' := by
  rw [nonempty_iso_iff_crossRatios_eq hC hC', ← coe_toModuli C hC, ← coe_toModuli C' hC',
    Subtype.coe_inj]

variable (L) in
/-- **The space of stable curves is the set of isomorphism classes of stable trees of spheres.**
The bijection from the isomorphism classes of stable trees of spheres with marks labelled by `L`
to `Moduli L` that sends the class of a tree to its cross ratios. -/
noncomputable def isoClassEquiv : Quotient (isoSetoid L) ≃ Moduli L :=
  Equiv.ofBijective
    (Quotient.lift (fun C ↦ C.val.toModuli C.property) fun _ _ h ↦
      let ⟨e⟩ := isoSetoid_apply.1 h
      toModuli_eq_of_iso _ e _ _)
    ⟨Quotient.ind₂ fun C C' h ↦ Quotient.sound <| isoSetoid_apply.2
      ((nonempty_iso_iff_toModuli_eq C.property C'.property).2 h),
    fun w ↦ let ⟨C, hC, h⟩ := exists_toModuli_eq w
      ⟨⟦⟨C, hC⟩⟧, h⟩⟩

/-- The class of a stable tree of spheres goes to its point of `Moduli L`. -/
@[simp]
theorem isoClassEquiv_mk (C : TreeCurve L) (hC : C.IsStable) :
    isoClassEquiv L ⟦⟨C, hC⟩⟧ = C.toModuli hC :=
  (rfl)

end TreeCurve

end StableCurve

end SymplecticGeometry

end
