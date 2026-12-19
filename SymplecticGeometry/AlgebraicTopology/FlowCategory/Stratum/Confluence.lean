/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.MergeAddVertex

/-!
# Local confluence of the one-step maps of a flow module

For a flow module `W` and a stratum `s` of a triple, two steps from `s` (merges of two adjacent
factors or added vertices) can be completed to a square of chains whose two composite maps of
`W` agree [Pardon2016, Definition 7.1.4]. This is the step of the induction on the codimension
that shows that the map of `W` along a chain from `s` to the top stratum does not depend on the
chain.

## Main results

* `FlowModule.exists_chainMap_comp_eq`: two chains of one step each from a stratum `s` (chains
  that lower the codimension by one) have chains to a common stratum along which the two
  composite maps agree, and that stratum lies below every common upper bound of the two ends.

## Implementation notes

The proof sorts the two steps into the three squares proved before:
`FlowModule.mergeMap_comp_mergeMap` for two merges, `FlowModule.addVertexMap_comp_addVertexMap`
for two added vertices and `FlowModule.mergeMap_comp_addVertexMap` for a merge and an added
vertex. Two equal steps close the square with empty chains.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory

universe v u

namespace SymplecticGeometry

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {C : Type*} [Category C]
  [MonoidalCategory C]

namespace FlowModule

variable (W : FlowModule P C)

open Stratum

variable {t : Triple P}

/-- A square of chains whose sides end at equal strata, and whose composites agree along the
identification of their ends, gives a square of chains with a common end. -/
private lemma exists_of_comp_eqToHom {X : C} {s₁ s₂ a b : Stratum t} (f₁ : X ⟶ W.totalObj s₁)
    (f₂ : X ⟶ W.totalObj s₂) (d₁ : Chain s₁ a) (d₂ : Chain s₂ b) (h : a = b)
    (hle : ∀ s' : Stratum t, s₁ ≤ s' → s₂ ≤ s' → a ≤ s')
    (H : f₁ ≫ W.chainMap d₁ ≫ eqToHom (congrArg W.totalObj h) = f₂ ≫ W.chainMap d₂) :
    ∃ (s₃ : Stratum t) (d₁ : Chain s₁ s₃) (d₂ : Chain s₂ s₃),
      (∀ s' : Stratum t, s₁ ≤ s' → s₂ ≤ s' → s₃ ≤ s') ∧
        f₁ ≫ W.chainMap d₁ = f₂ ≫ W.chainMap d₂ := by
  subst h
  exact ⟨_, d₁, d₂, hle, by simpa using H⟩

omit [MonoidalCategory C] in
/-- For `0 < i < i' < s.m`, a stratum above both `s.merge i` and `s.merge i'` is above the
stratum obtained by the two merges. -/
private lemma merge_merge_le (s : Stratum t) {i i' : ℕ} (h₀ : 0 < i) (hii' : i < i')
    (h₁ : i' < s.m) {s' : Stratum t} (h : s.merge i h₀ (hii'.trans h₁) ≤ s')
    (h' : s.merge i' (by omega) h₁ ≤ s') :
    (s.merge i h₀ (hii'.trans h₁)).merge (i' - 1) (by omega) (by simp; omega) ≤ s' := by
  rw [le_iff, vertices_merge, cuts_merge_eq_diff] at h h'
  rw [le_iff, vertices_merge, vertices_merge, cuts_merge_eq_diff, cuts_merge_eq_diff, cut_merge]
  refine ⟨h.1, Set.subset_sdiff_singleton h.2 fun hc ↦ (h'.2 hc).2 (congrArg s.cut ?_)⟩
  exact Fin.ext ((Fin.val_omitOrderEmb_of_le _ (by simp; omega)).trans (by simp; omega))

/-- Local confluence for two merges of a stratum. -/
private lemma exists_mergeMap_comp_eq_mergeMap_comp (s : Stratum t) {i i' : ℕ} (h₀ : 0 < i)
    (h₁ : i < s.m) (h₀' : 0 < i') (h₁' : i' < s.m) :
    ∃ (s₃ : Stratum t) (d₁ : Chain (s.merge i h₀ h₁) s₃) (d₂ : Chain (s.merge i' h₀' h₁') s₃),
      (∀ s' : Stratum t, s.merge i h₀ h₁ ≤ s' → s.merge i' h₀' h₁' ≤ s' → s₃ ≤ s') ∧
        W.mergeMap s i h₀ h₁ ≫ W.chainMap d₁ = W.mergeMap s i' h₀' h₁' ≫ W.chainMap d₂ := by
  rcases lt_trichotomy i i' with hii' | rfl | hii'
  · exact W.exists_of_comp_eqToHom _ _ (.merge (i' - 1) (by omega) (by simp; omega) (.nil _))
      (.merge i h₀ (by simp; omega) (.nil _)) (s.merge_merge h₀ hii' h₁')
      (fun _ h h' ↦ merge_merge_le s h₀ hii' h₁' h h')
      (by simpa using W.mergeMap_comp_mergeMap s h₀ hii' h₁')
  · exact ⟨_, .nil _, .nil _, fun _ h _ ↦ h, rfl⟩
  · obtain ⟨s₃, d₁, d₂, hle, H⟩ := W.exists_of_comp_eqToHom _ _
      (.merge (i - 1) (by omega) (by simp; omega) (.nil _))
      (.merge i' h₀' (by simp; omega) (.nil _)) (s.merge_merge h₀' hii' h₁)
      (fun _ h h' ↦ merge_merge_le s h₀' hii' h₁ h h')
      (by simpa using W.mergeMap_comp_mergeMap s h₀' hii' h₁)
    exact ⟨s₃, d₂, d₁, fun s' h h' ↦ hle s' h' h, H.symm⟩

/-- Local confluence for two vertices added to a stratum. -/
private lemma exists_addVertexMap_comp_eq_addVertexMap_comp (s : Stratum t)
    {v w : Fin (t.n + 1)} (hv : v ∉ s.vertices) (hw : w ∉ s.vertices) :
    ∃ (s₃ : Stratum t) (d₁ : Chain (s.addVertex hv) s₃) (d₂ : Chain (s.addVertex hw) s₃),
      (∀ s' : Stratum t, s.addVertex hv ≤ s' → s.addVertex hw ≤ s' → s₃ ≤ s') ∧
        W.addVertexMap s hv ≫ W.chainMap d₁ = W.addVertexMap s hw ≫ W.chainMap d₂ := by
  rcases eq_or_ne v w with rfl | hvw
  · exact ⟨_, .nil _, .nil _, fun _ h _ ↦ h, rfl⟩
  have hw' : w ∉ (s.addVertex hv).vertices := by simp [vertices_addVertex, hvw.symm, hw]
  have hv' : v ∉ (s.addVertex hw).vertices := by simp [vertices_addVertex, hvw, hv]
  refine W.exists_of_comp_eqToHom _ _ (.addVertex hw' (.nil _)) (.addVertex hv' (.nil _))
    (s.addVertex_comm hv hw hw' hv') (fun _ h h' ↦ ?_)
    (by simpa using W.addVertexMap_comp_addVertexMap s hv hw hw' hv')
  simp only [le_iff, vertices_addVertex, cuts_addVertex, Set.insert_subset_iff] at h h' ⊢
  exact ⟨⟨h'.1.1, h.1⟩, h.2⟩

/-- Local confluence for a merge and an added vertex of a stratum. -/
private lemma exists_mergeMap_comp_eq_addVertexMap_comp (s : Stratum t) {i : ℕ} (h₀ : 0 < i)
    (h₁ : i < s.m) {v : Fin (t.n + 1)} (hv : v ∉ s.vertices) :
    ∃ (s₃ : Stratum t) (d₁ : Chain (s.merge i h₀ h₁) s₃) (d₂ : Chain (s.addVertex hv) s₃),
      (∀ s' : Stratum t, s.merge i h₀ h₁ ≤ s' → s.addVertex hv ≤ s' → s₃ ≤ s') ∧
        W.mergeMap s i h₀ h₁ ≫ W.chainMap d₁ = W.addVertexMap s hv ≫ W.chainMap d₂ := by
  refine W.exists_of_comp_eqToHom _ _ (.addVertex (v := v) (by rwa [vertices_merge]) (.nil _))
    (.merge i h₀ (by rwa [m_addVertex]) (.nil _)) (s.addVertex_merge i h₀ h₁ hv)
    (fun _ h h' ↦ ?_) (by simpa using W.mergeMap_comp_addVertexMap s i h₀ h₁ hv)
  simp only [le_iff, vertices_addVertex, vertices_merge, cuts_addVertex,
    Set.insert_subset_iff] at h h' ⊢
  exact ⟨⟨h'.1.1, h.1⟩, h.2⟩

/-- A chain from `s` that lowers the codimension by one is a single step: its map is the map of
a merge or of an added vertex, followed by the identification of the strata. -/
private lemma chainMap_eq_of_codim_add_one {s s' : Stratum t} (c : Chain s s')
    (h : s'.codim + 1 = s.codim) :
    (∃ (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m) (e : s.merge i h₀ h₁ = s'),
      W.chainMap c = W.mergeMap s i h₀ h₁ ≫ eqToHom (congrArg W.totalObj e)) ∨
    ∃ (v : Fin (t.n + 1)) (hv : v ∉ s.vertices) (e : s.addVertex hv = s'),
      W.chainMap c = W.addVertexMap s hv ≫ eqToHom (congrArg W.totalObj e) := by
  cases c with
  | nil => omega
  | merge i h₀ h₁ c =>
    obtain rfl := eq_of_le_of_codim_le c.le (by have := s.codim_merge i h₀ h₁; omega)
    exact .inl ⟨i, h₀, h₁, rfl, by simp⟩
  | addVertex hv c =>
    obtain rfl := eq_of_le_of_codim_le c.le (by have := s.codim_addVertex hv; omega)
    exact .inr ⟨_, hv, rfl, by simp⟩

/-- Local confluence of the one-step maps of a flow module: two chains `c₁` and `c₂` from a
stratum `s` that each lower the codimension by one, that is, each a single merge of two adjacent
factors or a single added vertex, extend to chains `c₁ ++ d₁` and `c₂ ++ d₂` to a common stratum
`s₃` along which the maps of `W` agree, and every stratum above both `s₁` and `s₂` is above
`s₃`. Where the two steps differ, the square is one of the
identities `FlowModule.prod_assoc`, `FlowModule.face_face`, `FlowModule.prod_face_left` and
`FlowModule.prod_face_right`, or the interchange law for steps on disjoint factors
[Pardon2016, Definition 7.1.4]. -/
theorem exists_chainMap_comp_eq {s s₁ s₂ : Stratum t} (c₁ : Chain s s₁) (c₂ : Chain s s₂)
    (hc₁ : s₁.codim + 1 = s.codim) (hc₂ : s₂.codim + 1 = s.codim) :
    ∃ (s₃ : Stratum t) (d₁ : Chain s₁ s₃) (d₂ : Chain s₂ s₃),
      (∀ s' : Stratum t, s₁ ≤ s' → s₂ ≤ s' → s₃ ≤ s') ∧
        W.chainMap c₁ ≫ W.chainMap d₁ = W.chainMap c₂ ≫ W.chainMap d₂ := by
  rcases W.chainMap_eq_of_codim_add_one c₁ hc₁ with ⟨i, h₀, h₁, rfl, e₁⟩ | ⟨v, hv, rfl, e₁⟩ <;>
  rcases W.chainMap_eq_of_codim_add_one c₂ hc₂ with ⟨i', h₀', h₁', rfl, e₂⟩ | ⟨w, hw, rfl, e₂⟩ <;>
  simp only [e₁, e₂, eqToHom_refl, Category.comp_id]
  · exact W.exists_mergeMap_comp_eq_mergeMap_comp s h₀ h₁ h₀' h₁'
  · exact W.exists_mergeMap_comp_eq_addVertexMap_comp s h₀ h₁ hw
  · obtain ⟨s₃, d₁, d₂, hle, H⟩ := W.exists_mergeMap_comp_eq_addVertexMap_comp s h₀' h₁' hv
    exact ⟨s₃, d₂, d₁, fun s' h h' ↦ hle s' h' h, H.symm⟩
  · exact W.exists_addVertexMap_comp_eq_addVertexMap_comp s hv hw

end FlowModule

end SymplecticGeometry

end
