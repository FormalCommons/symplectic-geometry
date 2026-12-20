/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Confluence

/-!
# The total map of a flow module along a stratum, and the maps between strata

For a flow module `W` in a monoidal category and a stratum `s` of a triple `t`, every chain of
merges and added vertices from `s` to the top stratum of `t` gives a map from `W.totalObj s`, the
product of the objects of the factors of `s`, to `W.totalObj (Stratum.top t)`, which is `W.obj t`
up to `FlowModule.totalObjTopIso`. Such a chain composes `m - 1` product maps and `n - ℓ` face
maps of `W`, in some order, where `s` has `m` factors and keeps `ℓ + 1` of the `n + 1` vertices
of `t.σ`. This file shows that the map does not depend on the chain:
this is the full coherence of a flow module, which [Pardon2016, Definition 7.1.4] states as a
consequence of the basic commutation identities `FlowModule.prod_assoc`,
`FlowModule.face_face`, `FlowModule.prod_face_left` and `FlowModule.prod_face_right`.
More generally, for strata `s ≤ s'` the map along a chain from `s` to `s'` does not depend on
the chain either, so that the objects `W.totalObj s` form a functor on the poset of strata of
`t`, as the colimit over the boundary strata of `t` needs.

## Main definitions and results

* `FlowModule.stratumMap W (h : s ≤ s')`: the map along a chosen chain from `s` to `s'`, and
  `FlowModule.chainMap_eq_stratumMap`: the map along every such chain is `stratumMap W h`.
* `FlowModule.stratumMap_refl`, `FlowModule.stratumMap_trans`: the maps between strata
  compose.
* `FlowModule.stratumMap_merge`, `FlowModule.stratumMap_addVertex`: along a single step, the
  map between strata is `FlowModule.mergeMap` or `FlowModule.addVertexMap`.
* `FlowModule.totalObjFunctor W t : Stratum t ⥤ C`: the functor `s ↦ W.totalObj s` on the
  poset of strata of `t`, with `FlowModule.stratumMap` on its morphisms.
* `FlowModule.totalMap W s : W.totalObj s ⟶ W.obj t`: the map between strata from `s` to the
  top stratum, followed by `FlowModule.totalObjTopIso`.
* `FlowModule.stratumMap_comp_totalObjTopIso_hom`: for every `h : s ≤ top t`, the map between
  strata along `h`, followed by `FlowModule.totalObjTopIso`, is `totalMap W s`; this is the
  direction in which `simp` rewrites.
* `FlowModule.totalMap_eq`: the map along every chain from `s` to the top stratum, followed by
  `FlowModule.totalObjTopIso`, is `totalMap W s`.
* `FlowModule.stratumMap_comp_totalMap`, `FlowModule.chainMap_comp_totalMap`: the map between
  strata, or along a chain, from `s` to `s'`, followed by `totalMap W s'`, is `totalMap W s`.
* `FlowModule.mergeMap_comp_totalMap`, `FlowModule.addVertexMap_comp_totalMap`: the same for
  the chains of one step, so that `simp` uses it after `FlowModule.chainMap_merge` and
  `FlowModule.chainMap_addVertex` have unfolded a chain.
* `FlowModule.totalMap_top`: on the top stratum, `totalMap` is `FlowModule.totalObjTopIso`.
* `FlowModule.totalMap_prod_top`, `FlowModule.totalMap_face_top`: the total map along the
  product of the top strata of the sources of a product map is that product map, and the total
  map along the face of the top stratum of the source of a face map is that face map, up to the
  identifications of the objects along these strata.
* `FlowModule.stratumMap_prod_face_top_left`, `FlowModule.stratumMap_prod_face_top_right`: the
  map between strata that adds the missing vertex to a face of one factor of
  `Stratum.prod h (top t₁) (top t₂)` is that face map; `FlowModule.stratumMap_face_prod_top`: the
  map that merges the two factors of the face of that stratum is the product map.
* `FlowModule.stratumMap_eq_comp_eqToHom`, `FlowModule.stratumMap_eq_eqToHom_comp`: the maps
  between strata, transported along an equality of strata.

## Implementation notes

The independence of the chain is proved by strong induction on `Stratum.codim`, from the local
confluence `FlowModule.exists_chainMap_comp_eq`, as in the proof of Newman's lemma
[Newman1942], applied to the strata below the target `s'`: the square that
`FlowModule.exists_chainMap_comp_eq` gives stays below every common upper bound of its two
sides, so both sides of it continue by chains to `s'`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
* [M. H. A. Newman, *On theories with a combinatorial definition of "equivalence"*, Ann. of Math.
  43 (1942), 223–243][Newman1942]
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace SymplecticGeometry

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {C : Type*} [Category C]
  [MonoidalCategory C]

namespace FlowModule

variable (W : FlowModule P C)

open Stratum

variable {t : Triple P}

/-- A chain between two different strata starts with one step: it is a chain that lowers the
codimension by one followed by a chain to its end. -/
private lemma exists_chainMap_eq_comp_of_ne {s s' : Stratum t} (c : Chain s s') (h : s ≠ s') :
    ∃ (s₁ : Stratum t) (c₁ : Chain s s₁) (c' : Chain s₁ s'),
      s₁.codim + 1 = s.codim ∧ W.chainMap c = W.chainMap c₁ ≫ W.chainMap c' := by
  cases c with
  | nil => exact absurd rfl h
  | merge i h₀ h₁ c => exact ⟨_, .merge i h₀ h₁ (.nil _), c, s.codim_merge i h₀ h₁, by simp⟩
  | addVertex hv c => exact ⟨_, .addVertex hv (.nil _), c, s.codim_addVertex hv, by simp⟩

/-- Any two chains between the same two strata have the same map. -/
private lemma chainMap_eq_chainMap {s s' : Stratum t} (c d : Chain s s') :
    W.chainMap c = W.chainMap d := by
  induction hn : s.codim using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  rcases eq_or_ne s s' with rfl | hs
  · rw [c.eq_nil, d.eq_nil]
  obtain ⟨s₁, c₁, c', hc₁, hc⟩ := W.exists_chainMap_eq_comp_of_ne c hs
  obtain ⟨s₂, d₁, d', hd₁, hd⟩ := W.exists_chainMap_eq_comp_of_ne d hs
  obtain ⟨s₃, e₁, e₂, hle, H⟩ := W.exists_chainMap_comp_eq c₁ d₁ hc₁ hd₁
  obtain ⟨f⟩ := nonempty_chain_iff_le.2 (hle s' c'.le d'.le)
  rw [hc, hd, ih _ (by omega) c' (e₁.append f) rfl, ih _ (by omega) d' (e₂.append f) rfl,
    chainMap_append, chainMap_append, reassoc_of% H]

/-! ### The maps between strata -/

/-- The map of a flow module `W` between two strata `s ≤ s'` of `t`: the map of `W` along a
chain of merges and added vertices from `s` to `s'`. It does not depend on the chain
(`FlowModule.chainMap_eq_stratumMap`). -/
noncomputable def stratumMap {s s' : Stratum t} (h : s ≤ s') : W.totalObj s ⟶ W.totalObj s' :=
  W.chainMap (Classical.choice (nonempty_chain_iff_le.2 h))

/-- The map of `W` along every chain from `s` to `s'` is `W.stratumMap`. -/
theorem chainMap_eq_stratumMap {s s' : Stratum t} (c : Chain s s') :
    W.chainMap c = W.stratumMap c.le :=
  W.chainMap_eq_chainMap _ _

/-- The map of `W` from a stratum to itself is the identity. -/
@[simp]
theorem stratumMap_refl {s : Stratum t} (h : s ≤ s) : W.stratumMap h = 𝟙 _ := by
  rw [← W.chainMap_eq_stratumMap (.nil s), chainMap_nil]

/-- The map of `W` from `s` to `s.merge i h₀ h₁` is `W.mergeMap`, the product map of `W` that
merges the factors `i - 1` and `i`. -/
@[simp]
theorem stratumMap_merge (s : Stratum t) (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m) :
    W.stratumMap (s.le_merge i h₀ h₁) = W.mergeMap s i h₀ h₁ := by
  simpa using (W.chainMap_eq_stratumMap (.merge i h₀ h₁ (.nil _))).symm

/-- The map of `W` from `s` to `s.addVertex hv` is `W.addVertexMap`, the face map of `W` that
adds the vertex `v`. -/
@[simp]
theorem stratumMap_addVertex (s : Stratum t) {v : Fin (t.n + 1)} (hv : v ∉ s.vertices) :
    W.stratumMap (s.le_addVertex hv) = W.addVertexMap s hv := by
  simpa using (W.chainMap_eq_stratumMap (.addVertex hv (.nil _))).symm

/-- The maps of `W` between strata compose: for `s ≤ s' ≤ s''`, the map from `s` to `s'`
followed by the map from `s'` to `s''` is the map from `s` to `s''`. -/
@[reassoc (attr := simp)]
theorem stratumMap_trans {s s' s'' : Stratum t} (h : s ≤ s') (h' : s' ≤ s'') :
    W.stratumMap h ≫ W.stratumMap h' = W.stratumMap (h.trans h') := by
  obtain ⟨c⟩ := nonempty_chain_iff_le.2 h
  obtain ⟨c'⟩ := nonempty_chain_iff_le.2 h'
  rw [← W.chainMap_eq_stratumMap c, ← W.chainMap_eq_stratumMap c',
    ← W.chainMap_eq_stratumMap (c.append c'), chainMap_append]

/-- The map of `W` from `s` to a stratum `s''` equal to `s'` is the map from `s` to `s'`,
followed by the identification of the objects along `s'` and `s''`. -/
theorem stratumMap_eq_comp_eqToHom {s s' s'' : Stratum t} (h : s ≤ s') (e : s' = s'')
    (h' : s ≤ s'') : W.stratumMap h' = W.stratumMap h ≫ eqToHom (congrArg W.totalObj e) := by
  subst e
  simp

/-- The map of `W` from a stratum `s` equal to `s'` to `s''` is the identification of the objects
along `s` and `s'`, followed by the map from `s'` to `s''`. -/
theorem stratumMap_eq_eqToHom_comp {s s' s'' : Stratum t} (e : s = s') (h : s' ≤ s'')
    (h' : s ≤ s'') : W.stratumMap h' = eqToHom (congrArg W.totalObj e) ≫ W.stratumMap h := by
  subst e
  simp

variable (t) in
/-- The objects of a flow module `W` along the strata of a triple `t`, as a functor on the
poset of strata: it sends a stratum `s` to `W.totalObj s`, and `s ≤ s'` to
`W.stratumMap`. -/
@[expose, simps]
noncomputable def totalObjFunctor : Stratum t ⥤ C where
  obj s := W.totalObj s
  map f := W.stratumMap (leOfHom f)

/-! ### The total map along a stratum -/

/-- The total map of a flow module `W` along a stratum `s` of `t`: the map `FlowModule.stratumMap`
from `s` to the top stratum, followed by the identification `FlowModule.totalObjTopIso` of the
object along the top stratum with `W.obj t`. It is the map along any chain of merges and added
vertices from `s` to the top stratum, followed by that identification
(`FlowModule.totalMap_eq`). -/
noncomputable def totalMap (s : Stratum t) : W.totalObj s ⟶ W.obj t :=
  W.stratumMap s.le_top ≫ (W.totalObjTopIso t).hom

theorem totalMap_def (s : Stratum t) :
    W.totalMap s = W.stratumMap s.le_top ≫ (W.totalObjTopIso t).hom :=
  (rfl)

/-- The full coherence of a flow module: for every chain `c` from a stratum `s` to the top
stratum, the map of `W` along `c`, followed by `FlowModule.totalObjTopIso`, is the total map
along `s`. Such a chain composes, in some order, the `m - 1` product maps that merge the `m`
factors of `s` into one and the `n - ℓ` face maps that add the vertices of `t` that `s` lacks;
so all these composites agree [Pardon2016, Definition 7.1.4]. -/
@[reassoc (attr := simp)]
theorem totalMap_eq {s : Stratum t} (c : Chain s (top t)) :
    W.chainMap c ≫ (W.totalObjTopIso t).hom = W.totalMap s := by
  rw [W.chainMap_eq_stratumMap c, totalMap_def]

/-- The map of `W` from `s` to `s'`, followed by the total map along `s'`, is the total map
along `s`. -/
@[reassoc (attr := simp)]
theorem stratumMap_comp_totalMap {s s' : Stratum t} (h : s ≤ s') :
    W.stratumMap h ≫ W.totalMap s' = W.totalMap s := by
  rw [totalMap_def, totalMap_def, stratumMap_trans_assoc]

/-- The map of `W` from `s` to the top stratum, followed by `FlowModule.totalObjTopIso`, is the
total map along `s`. This is `FlowModule.totalMap_def` read in the direction that `simp` uses. -/
@[reassoc (attr := simp)]
theorem stratumMap_comp_totalObjTopIso_hom {s : Stratum t} (h : s ≤ top t) :
    W.stratumMap h ≫ (W.totalObjTopIso t).hom = W.totalMap s :=
  (W.totalMap_def s).symm

/-- The map of `W` along a chain from `s` to `s'`, followed by the total map along `s'`, is the
total map along `s`. -/
@[reassoc (attr := simp)]
theorem chainMap_comp_totalMap {s s' : Stratum t} (c : Chain s s') :
    W.chainMap c ≫ W.totalMap s' = W.totalMap s := by
  rw [W.chainMap_eq_stratumMap c, stratumMap_comp_totalMap]

/-- The product map of `W` that merges the factors `i - 1` and `i` of `s`, followed by the
total map along the merged stratum, is the total map along `s`. -/
@[reassoc (attr := simp)]
theorem mergeMap_comp_totalMap (s : Stratum t) (i : ℕ) (h₀ : 0 < i) (h₁ : i < s.m) :
    W.mergeMap s i h₀ h₁ ≫ W.totalMap (s.merge i h₀ h₁) = W.totalMap s := by
  rw [← stratumMap_merge, stratumMap_comp_totalMap]

/-- The face map of `W` that adds the vertex `v` to `s`, followed by the total map along the
enlarged stratum, is the total map along `s`. -/
@[reassoc (attr := simp)]
theorem addVertexMap_comp_totalMap (s : Stratum t) {v : Fin (t.n + 1)} (hv : v ∉ s.vertices) :
    W.addVertexMap s hv ≫ W.totalMap (s.addVertex hv) = W.totalMap s := by
  rw [← stratumMap_addVertex, stratumMap_comp_totalMap]

/-- On the top stratum, the total map is the identification `FlowModule.totalObjTopIso` of the
object along the top stratum with `W.obj t`. -/
@[simp]
theorem totalMap_top : W.totalMap (top t) = (W.totalObjTopIso t).hom := by
  rw [totalMap_def, stratumMap_refl, Category.id_comp]

/-- The total map along a stratum equal to the top stratum is `FlowModule.totalObjTopIso`, after
the identification of the objects along the two strata. -/
private lemma totalMap_of_eq_top {s : Stratum t} (e : s = top t) :
    W.totalMap s = eqToHom (congrArg W.totalObj e) ≫ (W.totalObjTopIso t).hom := by
  subst e
  simp

/-! ### The product and face maps as total maps -/

/-- The total map along the stratum `Stratum.prod h (top t₁) (top t₂)` of `t`, for a product
map `h : t.IsProd t₁ t₂`, is the product map `W.prod h`, after the identification of the object
`W.obj t₁ ⊗ (W.obj t₂ ⊗ 𝟙_ C)` along that stratum with `W.obj t₁ ⊗ W.obj t₂`. -/
theorem totalMap_prod_top {t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) :
    W.totalMap (Stratum.prod h (top t₁) (top t₂)) =
      eqToHom (W.totalObj_prod_top h) ≫ (W.obj t₁ ◁ (ρ_ (W.obj t₂)).hom) ≫ W.prod h := by
  have hm : 1 < (Stratum.prod h (top t₁) (top t₂)).m := by simp
  rw [← W.mergeMap_comp_totalMap _ 1 one_pos hm,
    W.mergeMap_eq_listProdMap _ 1 one_pos hm h (pre := []) (post := []) rfl
      (by simp [factors_prod, factors_top]) (by rw [merge_prod_top, factors_top]; rfl),
    W.totalMap_of_eq_top (merge_prod_top h)]
  simp [listProdMap_nil, totalObjTopIso_def]

/-- The total map along the stratum `(top t').face h` of `t`, for a face map
`h : t.IsFace k t'`, is the face map `W.face h`, after the identification of the object along
that stratum with `W.obj t'`. -/
theorem totalMap_face_top {t' : Triple P} {k : ℕ} (h : t.IsFace k t') :
    W.totalMap ((top t').face h) =
      eqToHom (W.totalObj_face h (top t')) ≫ (W.totalObjTopIso t').hom ≫ W.face h := by
  have hv := notMem_vertices_face h (top t')
  have hidx : (((top t').face h).addVertexIndex hv : ℕ) = 0 := by
    have := (((top t').face h).addVertexIndex hv).isLt
    simp only [m_face, m_top] at this
    omega
  have h0 : (((top t').face h).addVertexIndex hv).castSucc = 0 := Fin.ext (by simp [hidx])
  rw [← W.addVertexMap_comp_totalMap _ hv,
    W.addVertexMap_eq_listFaceMap _ hv h (pre := []) (post := []) hidx.symm
      (by rw [h0, a_zero, indexAbove_face_top]; rfl) (by simp [factors_top])
      (by rw [addVertex_face_top, factors_top]; rfl),
    W.totalMap_of_eq_top (addVertex_face_top h)]
  simp [listFaceMap_nil, totalObjTopIso_def]

/-! ### A face of one factor of a product of top strata -/

variable {t₁ t₂ t' t₁' : Triple P} {j : ℕ}

/-- The map of `W` from `Stratum.prod h ((top t₁').face h₁) (top t₂)` to
`Stratum.prod h (top t₁) (top t₂)`, for a product map `h : t.IsProd t₁ t₂` and a face map
`h₁ : t₁.IsFace j t₁'`, is the face map `W.face h₁` on the first factor, after the
identifications of the objects along these strata with `W.obj t₁' ⊗ (W.obj t₂ ⊗ 𝟙_ C)` and
`W.obj t₁ ⊗ (W.obj t₂ ⊗ 𝟙_ C)`: it adds the vertex `j` of `t`. -/
theorem stratumMap_prod_face_top_left (h₁ : t₁.IsFace j t₁') (h : t.IsProd t₁ t₂)
    (hle : Stratum.prod h ((top t₁').face h₁) (top t₂) ≤ Stratum.prod h (top t₁) (top t₂)) :
    W.stratumMap hle =
      eqToHom (by rw [totalObj_def, factors_prod, factors_face, factors_top, factors_top]; rfl) ≫
        (W.face h₁ ▷ (W.obj t₂ ⊗ 𝟙_ C)) ≫ eqToHom (W.totalObj_prod_top h).symm := by
  set s₀ := Stratum.prod h ((top t₁').face h₁) (top t₂) with hs₀
  have hj := h₁.lt_n
  have hn := h₁.n_eq
  let v : Fin (t.n + 1) := h.embLeft ⟨j, by omega⟩
  have hv : v ∉ s₀.vertices := by
    rw [hs₀, vertices_prod, vertices_face, vertices_top, Set.image_univ, h₁.range_emb]
    rintro (⟨x, hx, hxv⟩ | ⟨x, -, hxv⟩)
    · exact hx (by simpa [v] using congrArg Fin.val hxv)
    · have := congrArg Fin.val hxv; simp [v] at this; omega
  have he : s₀.addVertex hv = Stratum.prod h (top t₁) (top t₂) := by
    refine eq_of_le_of_codim_le (le_iff.2 ⟨?_, ?_⟩) ?_
    · rw [vertices_addVertex]
      refine Set.insert_subset ?_ (vertices_subset_of_le hle)
      simp [vertices_top, v]
    · rw [cuts_addVertex]; exact cuts_subset_of_le hle
    · have := s₀.codim_addVertex hv
      simp only [hs₀, codim_prod, codim_face, codim_top] at this ⊢
      omega
  have hidx : s₀.indexAbove hv = ⟨j, by simp [hs₀]; omega⟩ := by
    refine (s₀.indexAbove_eq_iff hv _).2 fun k' ↦ ?_
    rw [Fin.lt_def, Fin.lt_def]
    by_cases hk : (k' : ℕ) ≤ ((top t₁').face h₁).ℓ
    · rw [val_j_prod_of_le h _ _ hk]
      simp only [j_face, h₁.val_emb, val_j_top, Fin.val_cast, v, h.val_embLeft]
      simp only [ℓ_face, ℓ_top] at hk
      split_ifs <;> omega
    · rw [val_j_prod_of_ge h _ _ (by omega)]
      simp only [ℓ_face, ℓ_top] at hk
      simp only [v, h.val_embLeft]
      omega
  have hc : s₀.addVertexIndex hv = ⟨0, by simp [hs₀]⟩ := by
    refine (s₀.addVertexIndex_eq_iff hv _).2 ⟨?_, ?_⟩
    · rw [hidx, Fin.lt_def]
      simpa [s₀.a_zero] using h₁.pos
    · rw [hidx, Fin.le_def, val_a_prod_of_le h _ _ (by simp), val_a_face, val_a_top]
      simp; omega
  rw [W.stratumMap_eq_comp_eqToHom (s₀.le_addVertex hv) he, stratumMap_addVertex,
    W.addVertexMap_eq_listFaceMap s₀ hv h₁ (pre := []) (post := [t₂])
      (by rw [hc]; rfl) (by rw [hc, hidx]; simp [s₀.a_zero])
      (by rw [hs₀, factors_prod, factors_face, factors_top, factors_top]; rfl)
      (by rw [he, factors_prod, factors_top, factors_top]; rfl)]
  simp [listFaceMap_nil]

/-- The map of `W` from `Stratum.prod h (top t₁) ((top t₂').face h₂)` to
`Stratum.prod h (top t₁) (top t₂)`, for a product map `h : t.IsProd t₁ t₂` and a face map
`h₂ : t₂.IsFace j t₂'`, is the face map `W.face h₂` on the second factor, after the
identifications of the objects along these strata with `W.obj t₁ ⊗ (W.obj t₂' ⊗ 𝟙_ C)` and
`W.obj t₁ ⊗ (W.obj t₂ ⊗ 𝟙_ C)`: it adds the vertex `t₁.n + j` of `t`. -/
theorem stratumMap_prod_face_top_right {t₂' : Triple P} (h₂ : t₂.IsFace j t₂')
    (h : t.IsProd t₁ t₂)
    (hle : Stratum.prod h (top t₁) ((top t₂').face h₂) ≤ Stratum.prod h (top t₁) (top t₂)) :
    W.stratumMap hle =
      eqToHom (by rw [totalObj_def, factors_prod, factors_face, factors_top, factors_top]; rfl) ≫
        (W.obj t₁ ◁ (W.face h₂ ▷ 𝟙_ C)) ≫ eqToHom (W.totalObj_prod_top h).symm := by
  set s₀ := Stratum.prod h (top t₁) ((top t₂').face h₂) with hs₀
  have hj := h₂.lt_n
  have hn := h₂.n_eq
  have hn' := h.n_eq
  let v : Fin (t.n + 1) := h.embRight ⟨j, by omega⟩
  have hv : v ∉ s₀.vertices := by
    rw [hs₀, vertices_prod, vertices_face, vertices_top, vertices_top, Set.image_univ,
      Set.image_univ, h₂.range_emb]
    rintro (⟨x, hxv⟩ | ⟨x, hx, hxv⟩)
    · have h1 := congrArg Fin.val hxv
      have h2 : (v : ℕ) = t₁.n + j := h.val_embRight _
      have := x.isLt; have := h₂.pos
      rw [h.val_embLeft] at h1; omega
    · exact hx (by simpa [v] using congrArg Fin.val hxv)
  have he : s₀.addVertex hv = Stratum.prod h (top t₁) (top t₂) := by
    refine eq_of_le_of_codim_le (le_iff.2 ⟨?_, ?_⟩) ?_
    · rw [vertices_addVertex]
      refine Set.insert_subset ?_ (vertices_subset_of_le hle)
      simp [vertices_top, v]
    · rw [cuts_addVertex]; exact cuts_subset_of_le hle
    · have := s₀.codim_addVertex hv
      simp only [hs₀, codim_prod, codim_face, codim_top] at this ⊢
      omega
  have hidx : s₀.indexAbove hv = ⟨t₁.n + j, by simp [hs₀]; omega⟩ := by
    refine (s₀.indexAbove_eq_iff hv _).2 fun k' ↦ ?_
    rw [Fin.lt_def, Fin.lt_def]
    by_cases hk : (k' : ℕ) ≤ (top t₁).ℓ
    · rw [val_j_prod_of_le h _ _ hk]
      simp only [ℓ_top] at hk
      simp only [val_j_top, v, h.val_embRight]
    · rw [val_j_prod_of_ge h _ _ (by omega)]
      simp only [ℓ_top] at hk
      simp only [j_face, h₂.val_emb, val_j_top, Fin.val_cast, v, h.val_embRight, ℓ_top]
      split_ifs <;> omega
  have hc : s₀.addVertexIndex hv = ⟨1, by simp [hs₀]⟩ := by
    refine (s₀.addVertexIndex_eq_iff hv _).2 ⟨?_, ?_⟩
    · rw [hidx, Fin.lt_def, val_a_prod_of_ge h _ _ (by simp)]
      simpa [a_zero] using h₂.pos
    · rw [hidx, Fin.le_def, val_a_prod_of_ge h _ _ (by simp), val_a_face, val_a_top]
      simp; omega
  rw [W.stratumMap_eq_comp_eqToHom (s₀.le_addVertex hv) he, stratumMap_addVertex,
    W.addVertexMap_eq_listFaceMap s₀ hv h₂ (pre := [t₁]) (post := [])
      (by rw [hc]; rfl)
      (by rw [hc, hidx, Fin.castSucc_mk, val_a_prod_of_ge h _ _ (by simp)]; simp [a_zero])
      (by rw [hs₀, factors_prod, factors_face, factors_top, factors_top])
      (by rw [he, factors_prod, factors_top, factors_top])]
  simp [listFaceMap_cons, listFaceMap_nil]

/-- The map of `W` from the face `(Stratum.prod h (top t₁) (top t₂)).face hf` to the face
`(top t').face hf`, for a product map `h : t'.IsProd t₁ t₂` and a face map `hf : t.IsFace k t'`,
is the product map `W.prod h`, after the identifications of the objects along these strata with
`W.obj t₁ ⊗ (W.obj t₂ ⊗ 𝟙_ C)` and `W.obj t' ⊗ 𝟙_ C`: it is the merge of the two factors. -/
theorem stratumMap_face_prod_top {k : ℕ} (h : t'.IsProd t₁ t₂) (hf : t.IsFace k t')
    (hle : (Stratum.prod h (top t₁) (top t₂)).face hf ≤ (top t').face hf) :
    W.stratumMap hle =
      eqToHom (by rw [totalObj_def, factors_face, factors_prod, factors_top, factors_top]; rfl) ≫
        (α_ _ _ _).inv ≫ (W.prod h ▷ 𝟙_ C) ≫
        eqToHom (by rw [totalObj_def, factors_face, factors_top]; rfl) := by
  have hm : 1 < ((Stratum.prod h (top t₁) (top t₂)).face hf).m := by simp
  have he : ((Stratum.prod h (top t₁) (top t₂)).face hf).merge 1 one_pos hm = (top t').face hf := by
    rw [merge_face hf _ 1 one_pos (by simp), merge_prod_top]
  rw [W.stratumMap_eq_comp_eqToHom (Stratum.le_merge _ 1 one_pos hm) he, stratumMap_merge,
    W.mergeMap_eq_listProdMap _ 1 one_pos hm h (pre := []) (post := []) rfl
      (by rw [factors_face, factors_prod, factors_top, factors_top]; rfl)
      (by rw [he, factors_face, factors_top]; rfl)]
  simp [listProdMap_nil]

end FlowModule

end SymplecticGeometry

end
