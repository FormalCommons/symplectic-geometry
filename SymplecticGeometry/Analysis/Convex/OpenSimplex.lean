/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Side
public import Mathlib.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Points of open simplices

Facts about the open simplex `intrinsicInterior ℝ (convexHull ℝ s)` of an affinely independent
finite set `s`, in the `Finset` form, which complement Tau Ceti's
`TauCeti/Analysis/Convex/OpenSimplex.lean`.

## Main results

* `Finset.sum_smul_mem_intrinsicInterior_convexHull`: a combination of an affinely independent
  finite set with positive weights of sum one lies in the open simplex that it spans. This reads
  Tau Ceti's `AffineIndependent.mem_intrinsicInterior_convexHull_iff` for a finset.
* `Finset.centroid_mem_intrinsicInterior_convexHull`: the centroid of a nonempty affinely
  independent finite set lies in the open simplex that it spans. This reads Tau Ceti's
  `AffineIndependent.centroid_mem_intrinsicInterior_convexHull` for a finset.
* `Finset.lineMap_centroid_mem_intrinsicInterior_convexHull_insert`: the points strictly between
  the centroid of `τ` and a further vertex `a` lie in the open simplex of `insert a τ`.
* `Finset.nonempty_intrinsicInterior_convexHull_insert_inter_of_sSameSide`: if `b` lies strictly
  on the side of `a` with respect to `affineSpan ℝ τ`, the open simplex of `insert a τ` meets the
  closed simplex of `insert b τ`.
* `IsExtreme.subset_of_mem_intrinsicInterior`: an extreme subset `F` of `P` that contains a point
  of the intrinsic interior of a subset `C` of `P` contains `C`. Tau Ceti's
  `IsExtreme.eq_of_mem_intrinsicInterior` is the case `C = P`.
* `Finset.mem_intrinsicInterior_convexHull_of_forall_not_subset_erase`: a point of the intrinsic
  interior of a subset `C` of the closed simplex of `s` lies in the open simplex of `s` when `C`
  lies in no facet of it.
* `Finset.centroid_mem_intrinsicInterior_convexHull_of_forall_not_subset`: if the closed simplex
  of `τ` lies in that of `σ`, which has one more vertex, but in no facet of it, then the centroid
  of `τ` lies in the open simplex of `σ`.

## References

* [C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972],
  Chapter 2.
-/

public section

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A combination of the points of an affinely independent finite set with positive weights of
sum one lies in the open simplex that the set spans. -/
theorem Finset.sum_smul_mem_intrinsicInterior_convexHull {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) {w : E → ℝ} (hw₀ : ∀ y ∈ s, 0 < w y)
    (hw₁ : ∑ y ∈ s, w y = 1) :
    ∑ y ∈ s, w y • y ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  rw [← Finset.setOfPred_mem, ← Subtype.range_coe_subtype, hs.mem_intrinsicInterior_convexHull_iff]
  have hw₁' : ∑ y : s, w y = 1 := by rw [Finset.sum_coe_sort s w, hw₁]
  refine ⟨fun y => w y, fun y => hw₀ _ y.property, hw₁', ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁']
  exact Finset.sum_coe_sort s fun y => w y • y

/-- The centroid of a nonempty affinely independent finite set lies in the open simplex that the
set spans. -/
theorem Finset.centroid_mem_intrinsicInterior_convexHull {s : Finset E} (hne : s.Nonempty)
    (hs : AffineIndependent ℝ ((↑) : s → E)) :
    s.centroid ℝ id ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  have : Nonempty s := hne.coe_sort
  rw [← Finset.centroid_univ, ← Finset.setOfPred_mem, ← Subtype.range_coe_subtype]
  exact hs.centroid_mem_intrinsicInterior_convexHull

/-- Moving from the centroid of a nonempty finite set `τ` towards a point `a ∉ τ`, a positive
distance less than the whole way, lands in the open simplex spanned by `insert a τ`, when that set
is affinely independent. -/
theorem Finset.lineMap_centroid_mem_intrinsicInterior_convexHull_insert [DecidableEq E]
    {τ : Finset E} {a : E} (hs : AffineIndependent ℝ ((↑) : ↥(insert a τ) → E)) (haτ : a ∉ τ)
    (hne : τ.Nonempty) {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    AffineMap.lineMap (τ.centroid ℝ id) a μ ∈
      intrinsicInterior ℝ (convexHull ℝ (insert a (τ : Set E))) := by
  set n : ℝ := (τ.card : ℝ)
  have hn : 0 < n := by simp [n, hne.card_pos]
  set w : E → ℝ := Function.update (fun _ => (1 - μ) * n⁻¹) a μ
  have hwτ : ∀ z ∈ τ, w z = (1 - μ) * n⁻¹ := fun z hz =>
    Function.update_of_ne (by rintro rfl; exact haτ hz) _ _
  have hwa : w a = μ := Function.update_self ..
  have h := sum_smul_mem_intrinsicInterior_convexHull hs (w := w) (by
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact hwa ▸ hμ₀
      · exact hwτ z hz ▸ mul_pos (by linarith) (inv_pos.2 hn))
    (by
      rw [sum_insert haτ, hwa, sum_congr rfl hwτ, sum_const, nsmul_eq_mul]
      field_simp
      ring)
  rw [coe_insert] at h
  convert h using 1
  rw [sum_insert haτ, hwa, sum_congr rfl fun z hz => by rw [hwτ z hz], centroid_def,
    affineCombination_eq_linear_combination _ _ _ (sum_centroidWeights_eq_one_of_nonempty ℝ τ hne),
    AffineMap.lineMap_apply_module]
  simp only [centroidWeights_apply, id, smul_sum, smul_smul, n]
  rw [add_comm]

/-- If a point `b` lies strictly on the side of `a` with respect to the affine span of a finite set
`τ`, and `insert a τ` is affinely independent, then the open simplex spanned by `insert a τ` meets
the closed simplex spanned by `insert b τ`: for the centroid `c` of `τ`, the point
`c + ε • (a - c)` lies in both for `ε > 0` small. -/
theorem Finset.nonempty_intrinsicInterior_convexHull_insert_inter_of_sSameSide [DecidableEq E]
    {τ : Finset E} {a b : E} (hs : AffineIndependent ℝ ((↑) : ↥(insert a τ) → E))
    (h : (affineSpan ℝ (τ : Set E)).SSameSide a b) :
    (intrinsicInterior ℝ (convexHull ℝ (insert a (τ : Set E))) ∩
      convexHull ℝ (insert b (τ : Set E))).Nonempty := by
  set A := affineSpan ℝ (τ : Set E)
  have hτ : τ.Nonempty := coe_nonempty.1 ((affineSpan_nonempty ℝ).1 h.nonempty)
  have haτ : a ∉ τ := fun ha => h.left_notMem (subset_affineSpan ℝ _ ha)
  -- Write `b` as `r • (a - p₁) + p₀` with `r > 0` and `p₀`, `p₁` in the affine span of `τ`.
  obtain ⟨p₁, hp₁, p₀, hp₀, hray⟩ := h.wSameSide
  obtain ⟨r, hr, hrb⟩ := hray.exists_pos_left
    (vsub_ne_zero.2 fun e => h.left_notMem (e ▸ hp₁))
    (vsub_ne_zero.2 fun e => h.right_notMem (e ▸ hp₀))
  have hb : b = r • (a - p₁) + p₀ := by
    rw [vsub_eq_sub, vsub_eq_sub] at hrb
    rw [hrb]
    abel
  subst hb
  -- Moving from the centroid `c` of `τ` inside the affine span of `τ` keeps us in the simplex of
  -- `τ` for a while.
  set c : E := τ.centroid ℝ id
  have hc : c ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set E)) :=
    centroid_mem_intrinsicInterior_convexHull hτ (hs.mono (by exact_mod_cast subset_insert a τ))
  have hcA : c ∈ A := by
    have h := TauCeti.intrinsicInterior_subset_affineSpan hc
    rwa [affineSpan_convexHull] at h
  set v : E := (c - p₀) + r • (p₁ - c)
  have hv : v ∈ (affineSpan ℝ (convexHull ℝ (τ : Set E))).direction := by
    rw [affineSpan_convexHull]
    exact A.direction.add_mem (AffineSubspace.vsub_mem_direction hcA hp₀)
      (A.direction.smul_mem r (AffineSubspace.vsub_mem_direction hp₁ hcA))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), c + t • v ∈ convexHull ℝ (τ : Set E) :=
    TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hc hv
  have hlim : Tendsto (fun l : ℝ => l / (1 - l)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun l : ℝ => l / (1 - l)) (𝓝 0) (𝓝 (0 / (1 - 0))) :=
      tendsto_id.div (tendsto_const_nhds.sub tendsto_id) (by norm_num)
    simpa using this.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ l in 𝓝[>] (0 : ℝ), l * r < 1 ∧ l < 1 := by
    have h1 : Tendsto (fun l : ℝ => l * r) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mul_const r).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
    exact (h1.eventually (gt_mem_nhds one_pos)).and
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds one_pos))
  obtain ⟨l, ⟨hlr, hl1⟩, hq, hl0⟩ :=
    (hsmall.and ((hlim.eventually hev).and self_mem_nhdsWithin)).exists
  -- The point `c + (l * r) • (a - c)` lies in the open simplex of `insert a τ`, and in the closed
  -- simplex of `insert b τ`, between a point of the simplex of `τ` and `b`.
  refine ⟨AffineMap.lineMap c a (l * r), lineMap_centroid_mem_intrinsicInterior_convexHull_insert
    hs haτ hτ (mul_pos hl0 hr) hlr, ?_⟩
  have hq' : c + (l / (1 - l)) • v ∈ convexHull ℝ (insert (r • (a - p₁) + p₀) (τ : Set E)) :=
    convexHull_mono (Set.subset_insert _ _) hq
  have := convex_convexHull ℝ _ hq' (subset_convexHull ℝ _ (Set.mem_insert _ _))
    (by linarith : 0 ≤ 1 - l) hl0.le (by ring)
  convert this using 1
  simp only [AffineMap.lineMap_apply_module, v, smul_add, smul_sub, smul_smul]
  field_simp
  module

/-- Let `F` be an extreme subset of `P` and `C ⊆ P`. If `F` contains a point of the intrinsic
interior of `C`, then `C ⊆ F`. -/
theorem IsExtreme.subset_of_mem_intrinsicInterior {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V] {P F C : Set V} {x : V}
    (hF : IsExtreme ℝ P F) (hCP : C ⊆ P) (hxF : x ∈ F) (hx : x ∈ intrinsicInterior ℝ C) :
    C ⊆ F := fun y hy => by
  obtain ⟨z, hz, hseg⟩ := TauCeti.exists_mem_and_mem_openSegment_of_mem_intrinsicInterior hx
    (subset_affineSpan ℝ C hy)
  exact hF.left_mem_of_mem_openSegment (hCP hy) (hCP hz) hxF hseg

/-- Let `C` be a subset of the closed simplex of an affinely independent finite set `s` and `x` a
point of the intrinsic interior of `C`. If `C` lies in no facet `convexHull ℝ (s.erase v)`,
`v ∈ s`, then `x` lies in the open simplex of `s`. -/
theorem Finset.mem_intrinsicInterior_convexHull_of_forall_not_subset_erase [DecidableEq E]
    {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) {C : Set E}
    (hCs : C ⊆ convexHull ℝ (s : Set E)) {x : E} (hx : x ∈ intrinsicInterior ℝ C)
    (hC : ∀ v ∈ s, ¬C ⊆ convexHull ℝ (s.erase v : Set E)) :
    x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  obtain ⟨w, hw₀, hw₁, hwx⟩ := mem_convexHull'.1 (hCs (intrinsicInterior_subset hx))
  by_cases hpos : ∀ y ∈ s, 0 < w y
  · exact hwx ▸ sum_smul_mem_intrinsicInterior_convexHull hs hpos hw₁
  push Not at hpos
  obtain ⟨v, hv, hwv⟩ := hpos
  have hwv0 : w v = 0 := le_antisymm hwv (hw₀ v hv)
  refine absurd ?_ (hC v hv)
  -- The closed simplex of `s.erase v` is a face of that of `s`, and it contains `x`.
  have hF : IsExtreme ℝ (convexHull ℝ (s : Set E)) (convexHull ℝ (s.erase v : Set E)) := by
    have h := hs.isExtreme_convexHull_inter (s := (s : Set E)) (s.erase v : Set E)
    rwa [Set.inter_eq_right.2 (coe_subset.2 (erase_subset v s))] at h
  have hxF : x ∈ convexHull ℝ (s.erase v : Set E) := by
    refine mem_convexHull'.2 ⟨w, fun y hy => hw₀ y (mem_of_mem_erase hy), ?_, ?_⟩
    · rw [sum_erase s hwv0, hw₁]
    · rw [sum_erase s (by rw [hwv0, zero_smul]), hwx]
  exact hF.subset_of_mem_intrinsicInterior hCs hxF hx

/-- Let `σ` be an affinely independent finite set and `τ` an affinely independent finite set with
one point fewer than `σ`, whose convex hull lies in that of `σ` but not in that of any `ρ ⊆ σ`
with as many points as `τ`. Then the centroid of `τ` lies in the open simplex of `σ`. -/
theorem Finset.centroid_mem_intrinsicInterior_convexHull_of_forall_not_subset {σ τ : Finset E}
    (hσ : AffineIndependent ℝ ((↑) : σ → E)) (hτ : AffineIndependent ℝ ((↑) : τ → E))
    (hτσ : τ.card + 1 = σ.card)
    (hτσ' : convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (σ : Set E))
    (hρ : ∀ ρ ⊆ σ, ρ.card = τ.card → ¬convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (ρ : Set E)) :
    τ.centroid ℝ id ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set E)) := by
  classical
  -- `τ` is nonempty, since otherwise `ρ = ∅` would contradict `hρ`.
  have hτne : τ.Nonempty := Finset.ne_empty_iff_nonempty.1 fun h =>
    hρ ∅ (Finset.empty_subset _) (by simp [h]) (by simp [h])
  exact mem_intrinsicInterior_convexHull_of_forall_not_subset_erase hσ hτσ'
    (centroid_mem_intrinsicInterior_convexHull hτne hτ) fun v hv =>
      hρ _ (erase_subset v σ) (by rw [card_erase_of_mem hv]; omega)

end
