/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Side
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# Top simplices on the two sides of a codimension-one face

Let `L` be a geometric simplicial complex and `τ` a nonempty face of it. Two distinct faces `s`
and `s'` of `L` with one vertex more than `τ`, both containing `τ` and with the same affine span,
lie on the two sides of `τ` in that span: their vertices outside `τ` lie strictly on opposite
sides of `affineSpan ℝ τ`. Otherwise the point `c + ε • (a - c)` of the open simplex of `s`,
for `c` the centroid of `τ`, `a` the vertex of `s` outside `τ` and `ε > 0` small, also lies in the
closed simplex of `s'`, and the open simplices of a complex meet its closed simplices only in their
faces (Tau Ceti's `Geometry.SimplicialComplex.subset_of_mem_intrinsicInterior_of_mem_convexHull`).

So in a given affine subspace whose direction has dimension `τ.card`, at most two faces of `L`
with `τ.card + 1` vertices contain `τ`: of three, two would have their outer vertices on the same
side. No finiteness of `L` is needed.

## Main results

* `Finset.sum_smul_mem_intrinsicInterior_convexHull`: a combination of an affinely independent
  finite set with positive weights of sum one lies in the open simplex that it spans.
* `Finset.lineMap_centroid_mem_intrinsicInterior_convexHull_insert`: the points strictly between
  the centroid of `τ` and a further vertex `a` lie in the open simplex of `insert a τ`.
* `Finset.nonempty_intrinsicInterior_convexHull_insert_inter_of_sSameSide`: if `b` lies strictly
  on the side of `a` with respect to `affineSpan ℝ τ`, the open simplex of `insert a τ` meets the
  closed simplex of `insert b τ`.
* `AffineSubspace.sSameSide_or_sOppSide_of_mem_affineSpan_insert`: two points off a nonempty
  affine subspace `A`, one in the affine span of `A` and the other, lie strictly on the same side
  of `A` or strictly on opposite sides.
* `Geometry.SimplicialComplex.sOppSide_affineSpan_of_affineSpan_eq`: two distinct faces with one
  vertex more than a common nonempty face `τ`, and with the same affine span, have their outer
  vertices strictly on opposite sides of `affineSpan ℝ τ`.
* `Geometry.SimplicialComplex.encard_setOf_subset_le_two`,
  `Geometry.SimplicialComplex.ncard_setOf_subset_le_two`: in an affine subspace whose direction
  has dimension `τ.card`, at most two faces with `τ.card + 1` vertices contain `τ`.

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

namespace AffineSubspace

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- Two points off a nonempty affine subspace `A`, one of them in the affine span of `A` and the
other, lie strictly on the same side of `A` or strictly on opposite sides. -/
theorem sSameSide_or_sOppSide_of_mem_affineSpan_insert {A : AffineSubspace ℝ P} {a b : P}
    (hA : (A : Set P).Nonempty) (ha : a ∉ A) (hb : b ∉ A)
    (hbA : b ∈ affineSpan ℝ (insert a (A : Set P))) : A.SSameSide b a ∨ A.SOppSide b a := by
  obtain ⟨p, hp⟩ := hA
  obtain ⟨r, p₀, hp₀, rfl⟩ := (mem_affineSpan_insert_iff hp a b).1 hbA
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · exact Or.inr (sOppSide_smul_vsub_vadd_left ha hp hp₀ hr)
  · exact (hb (by simpa using hp₀)).elim
  · exact Or.inl (sSameSide_smul_vsub_vadd_left ha hp hp₀ hr)

end AffineSubspace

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
  have : Nonempty τ := hτ.to_subtype
  have hc : c ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set E)) := by
    have hτi : AffineIndependent ℝ ((↑) : τ → E) := hs.mono (by exact_mod_cast subset_insert a τ)
    have h : univ.centroid ℝ ((↑) : τ → E) ∈
        intrinsicInterior ℝ (convexHull ℝ (Set.range ((↑) : τ → E))) :=
      hτi.centroid_mem_intrinsicInterior_convexHull
    rwa [centroid_univ, Subtype.range_coe_subtype, setOfPred_mem] at h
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

namespace Geometry.SimplicialComplex

variable {L : SimplicialComplex ℝ E} {s s' τ : Finset E} {a b : E}

/-- A vertex of a face outside a subface `τ` lies off the affine span of `τ`. -/
theorem notMem_affineSpan_of_subset (hs : s ∈ L.faces) (hτs : τ ⊆ s) (ha : a ∈ s)
    (haτ : a ∉ τ) : a ∉ affineSpan ℝ (τ : Set E) := by
  have h := (L.indep hs).mem_affineSpan_iff ⟨a, ha⟩ {y : s | (y : E) ∈ τ}
  have himg : ((↑) : s → E) '' {y : s | (y : E) ∈ τ} = τ := by
    ext x
    exact ⟨fun ⟨_, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, hτs hx⟩, hx, rfl⟩⟩
  rw [himg] at h
  exact fun h' => haτ (h.1 h')

/-- Let `s` and `s'` be distinct faces of a geometric simplicial complex, each with one vertex
more than a common nonempty face `τ`, and with the same affine span. Then the vertex `a` of `s`
outside `τ` and the vertex `b` of `s'` outside `τ` lie strictly on opposite sides of the affine
span of `τ`. -/
theorem sOppSide_affineSpan_of_affineSpan_eq (hs : s ∈ L.faces) (hs' : s' ∈ L.faces)
    (hss' : s ≠ s') (hτs : τ ⊆ s) (hτs' : τ ⊆ s') (hτ : τ.Nonempty)
    (hcard : s.card = τ.card + 1) (hcard' : s'.card = τ.card + 1)
    (hspan : affineSpan ℝ (s : Set E) = affineSpan ℝ (s' : Set E)) (ha : a ∈ s) (haτ : a ∉ τ)
    (hb : b ∈ s') (hbτ : b ∉ τ) : (affineSpan ℝ (τ : Set E)).SOppSide a b := by
  classical
  set A := affineSpan ℝ (τ : Set E)
  have haA : a ∉ A := notMem_affineSpan_of_subset hs hτs ha haτ
  have hbA : b ∉ A := notMem_affineSpan_of_subset hs' hτs' hb hbτ
  have hsa : s = insert a τ :=
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset ha hτs)
      (by rw [Finset.card_insert_of_notMem haτ, hcard])).symm
  have hs'b : s' = insert b τ :=
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset hb hτs')
      (by rw [Finset.card_insert_of_notMem hbτ, hcard'])).symm
  have hbs : b ∈ affineSpan ℝ (insert a (A : Set E)) := by
    rw [affineSpan_insert_affineSpan, ← Finset.coe_insert, ← hsa, hspan]
    exact subset_affineSpan ℝ _ hb
  have hA : (A : Set E).Nonempty := hτ.to_set.mono (subset_affineSpan ℝ _)
  refine ((AffineSubspace.sSameSide_or_sOppSide_of_mem_affineSpan_insert hA haA hbA
    hbs).resolve_left fun hsame => hss' ?_).symm
  -- Otherwise a point of the open simplex of `s` lies in the closed simplex of `s'`.
  obtain ⟨y, hy, hy'⟩ := Finset.nonempty_intrinsicInterior_convexHull_insert_inter_of_sSameSide
    (hsa ▸ L.indep hs) (AffineSubspace.sSameSide_comm.1 hsame)
  rw [← Finset.coe_insert, ← hsa] at hy
  rw [← Finset.coe_insert, ← hs'b] at hy'
  exact Finset.eq_of_subset_of_card_le (subset_of_mem_intrinsicInterior_of_mem_convexHull hs hs'
    hy hy') (by rw [hcard, hcard'])

/-- In an affine subspace `P` whose direction has dimension `τ.card`, for a nonempty finset `τ`,
at most two faces of a geometric simplicial complex with `τ.card + 1` vertices contain `τ`. -/
theorem encard_setOf_subset_le_two {P : AffineSubspace ℝ E} (hτ : τ.Nonempty)
    (hP : Module.finrank ℝ P.direction = τ.card) :
    {s ∈ L.faces | τ ⊆ s ∧ s.card = τ.card + 1 ∧ (s : Set E) ⊆ P}.encard ≤ 2 := by
  have : FiniteDimensional ℝ P.direction :=
    Module.finite_of_finrank_pos (by rw [hP]; exact hτ.card_pos)
  set S := {s ∈ L.faces | τ ⊆ s ∧ s.card = τ.card + 1 ∧ (s : Set E) ⊆ P}
  have hspan : ∀ s ∈ S, affineSpan ℝ (s : Set E) = P := by
    rintro s ⟨hs, -, hcard, hsP⟩
    have h := (L.indep hs).affineSpan_eq_of_le_of_card_eq_finrank_add_one (sp := P)
      (by rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]; exact affineSpan_le.2 hsP)
      (by rw [Fintype.card_coe, hcard, hP])
    rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem] at h
  have hvert : ∀ s ∈ S, ∃ a ∈ s, a ∉ τ := fun s ⟨_, hτs, hcard, _⟩ =>
    Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hτs, by
      rintro rfl; omega⟩)
  have hopp : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ∀ a ∈ s, a ∉ τ → ∀ b ∈ s', b ∉ τ →
      (affineSpan ℝ (τ : Set E)).SOppSide a b :=
    fun s hs s' hs' hss' a ha haτ b hb hbτ =>
      sOppSide_affineSpan_of_affineSpan_eq hs.1 hs'.1 hss' hs.2.1 hs'.2.1 hτ hs.2.2.1 hs'.2.2.1
        ((hspan s hs).trans (hspan s' hs').symm) ha haτ hb hbτ
  by_contra h
  obtain ⟨t, htS, ht⟩ := Set.exists_subset_encard_eq (k := 3) (Order.add_one_le_of_lt
    (not_le.1 h))
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.1 ht
  have hx : x ∈ S := htS (by simp)
  have hy : y ∈ S := htS (by simp)
  have hz : z ∈ S := htS (by simp)
  obtain ⟨a, ha, haτ⟩ := hvert x hx
  obtain ⟨b, hb, hbτ⟩ := hvert y hy
  obtain ⟨c, hc, hcτ⟩ := hvert z hz
  exact ((hopp x hx y hy hxy a ha haτ b hb hbτ).trans
    (hopp y hy z hz hyz b hb hbτ c hc hcτ)).not_sOppSide (hopp x hx z hz hxz a ha haτ c hc hcτ)

/-- In an affine subspace `P` whose direction has dimension `τ.card`, for a nonempty finset `τ`,
at most two faces of a geometric simplicial complex with `τ.card + 1` vertices contain `τ`,
counted by `Set.ncard`. -/
theorem ncard_setOf_subset_le_two {P : AffineSubspace ℝ E} (hτ : τ.Nonempty)
    (hP : Module.finrank ℝ P.direction = τ.card) :
    {s ∈ L.faces | τ ⊆ s ∧ s.card = τ.card + 1 ∧ (s : Set E) ⊆ P}.ncard ≤ 2 :=
  (Set.encard_le_coe_iff_finite_ncard_le.1 (encard_setOf_subset_le_two hτ hP)).2

end Geometry.SimplicialComplex

end
