/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.AtlasIndex
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Map

/-!
# Places and atlas indices along a map of semisimplicial sets

For a map `f : Y ⟶ Z` of semisimplicial sets and a triple `t` over the pulled-back generators
`P.pullback f`, the triple `t.map f` over `P` has the same dimension, its simplex is the image of
`t.σ`, and its generators over a vertex are those of `t` there (`Triple.map`,
`FlowCategory/Module.lean`). So the places of `t` [Pardon2016, §7.2] and those of `t.map f` are
given by the same data, and so are the index sets `Stratum.atlasIndex` over a stratum `s` of `t`
for the index sets `Abar (u.map f)` and over `s.map f` for `Abar`. This is what the pullback of
an implicit atlas on a flow category diagram needs.

## Main definitions and results

* `Triple.Place.mapEquiv f t`: the bijection between the places of `t` and those of `t.map f`
  that keeps the face and the generators. The triple of the image of a place is the image of its
  triple (`Triple.Place.triple_mapEquiv`); it commutes with carrying places along embeddings of
  simplices (`Triple.Place.mapEquiv_map`, `mapEquiv_face`, `mapEquiv_prodLeft`,
  `mapEquiv_prodRight`).
* `Stratum.place_map`: the places of the factors of `s.map f` are the images of those of `s`.
  Since `Stratum.map f` is an order isomorphism, a place lies above `s` exactly when its image
  lies above `s.map f` (`Stratum.mapEquiv_mem_placesAbove_map_iff`), and the places above `s.map f`
  are the images of those above `s` (`Stratum.image_mapEquiv_placesAbove`,
  `Stratum.mapsTo_mapEquiv_placesAbove`).
* `Stratum.atlasIndex.mapEquiv f Abar s`: the equivalence
  `atlasIndex (fun u ↦ Abar (u.map f)) s ≃ atlasIndex Abar (s.map f)`, which maps places by
  `Triple.Place.mapEquiv` and keeps the index of `Abar`: as a map, the relabelling
  `Stratum.atlasIndex.relabel` along `Triple.Place.mapEquiv` (`atlasIndex.coe_mapEquiv`). It
  commutes with `atlasIndex.inclusion` (`atlasIndex.mapEquiv_inclusion`),
  `atlasIndex.faceInclusion` (`atlasIndex.mapEquiv_faceInclusion`) and `atlasIndex.prodInclusion`
  (`atlasIndex.mapEquiv_prodInclusion`).

## Implementation notes

The strata `(s.face h).map f` and `(s.map f).face (h.map f)` are equal (`Stratum.map_face`), but
not definitionally, and so are those of a product map (`Stratum.map_prod`). The commutation with
the face and product inclusions is therefore stated as a heterogeneous equality. The three
commutation lemmas are those of `Stratum.atlasIndex.relabel` (`Stratum/AtlasIndex.lean`), which
the translation by a group action in `FlowCategory/Translate.lean` uses too.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory

universe w v u

namespace SymplecticGeometry

open SemiSSet

variable {Y Z : SemiSSet.{u}} {P : Generators.{v, u} Z} (f : Y ⟶ Z)

/-! ### Places along a map of semisimplicial sets -/

namespace Triple.Place

variable (t : Triple (P.pullback f))

/-- The places of a triple `t` over the pulled-back generators `P.pullback f` correspond to those
of its image `t.map f`: a place keeps its face, read through `Triple.mapVertexOrderIso`, and its
generators, transported along `Triple.vertex_map`. -/
@[expose] def mapEquiv : t.Place ≃ (t.map f).Place where
  toFun x :=
    { k := x.k
      e := x.e.trans (Triple.mapVertexOrderIso f t).toOrderEmbedding
      p := P.cast (z := f.app _ (vertex t.σ (x.e 0)))
        (by rw [RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding, Triple.vertex_map]) x.p
      q := P.cast (z := f.app _ (vertex t.σ (x.e (Fin.last _))))
        (by rw [RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding, Triple.vertex_map]) x.q
      lt := fun hk ↦ (Generators.a_cast (P := P) _ _).trans_lt
        ((x.lt hk).trans_eq (Generators.a_cast (P := P) _ _).symm) }
  invFun x :=
    { k := x.k
      e := x.e.trans (Triple.mapVertexOrderIso f t).symm.toOrderEmbedding
      p := P.cast (z' := f.app _ (vertex t.σ
          ((x.e.trans (Triple.mapVertexOrderIso f t).symm.toOrderEmbedding) 0)))
        (by rw [RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding, ← Triple.vertex_map,
          OrderIso.apply_symm_apply]) x.p
      q := P.cast (z' := f.app _ (vertex t.σ
          ((x.e.trans (Triple.mapVertexOrderIso f t).symm.toOrderEmbedding) (Fin.last _))))
        (by rw [RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding, ← Triple.vertex_map,
          OrderIso.apply_symm_apply]) x.q
      lt := fun hk ↦ (Generators.a_cast (P := P) _ _).trans_lt
        ((x.lt hk).trans_eq (Generators.a_cast (P := P) _ _).symm) }
  left_inv x := Place.ext rfl (heq_of_eq (DFunLike.ext _ _ fun _ ↦
      (Triple.mapVertexOrderIso f t).symm_apply_apply _))
    ((Generators.cast_heq _ _).trans (Generators.cast_heq _ _))
    ((Generators.cast_heq _ _).trans (Generators.cast_heq _ _))
  right_inv x := Place.ext rfl (heq_of_eq (DFunLike.ext _ _ fun _ ↦
      (Triple.mapVertexOrderIso f t).apply_symm_apply _))
    ((Generators.cast_heq _ _).trans (Generators.cast_heq _ _))
    ((Generators.cast_heq _ _).trans (Generators.cast_heq _ _))

variable {f t}

@[simp]
lemma k_mapEquiv (x : t.Place) : (mapEquiv f t x).k = x.k := (rfl)

@[simp]
lemma e_mapEquiv (x : t.Place) :
    (mapEquiv f t x).e = x.e.trans (Triple.mapVertexOrderIso f t).toOrderEmbedding := (rfl)

lemma p_mapEquiv_heq (x : t.Place) : (mapEquiv f t x).p ≍ x.p := Generators.cast_heq ..

lemma q_mapEquiv_heq (x : t.Place) : (mapEquiv f t x).q ≍ x.q := Generators.cast_heq ..

@[simp]
lemma a_p_mapEquiv (x : t.Place) : P.a (mapEquiv f t x).p = P.a x.p := by
  dsimp only [mapEquiv, Equiv.coe_fn_mk]; exact Generators.a_cast _ _

@[simp]
lemma a_q_mapEquiv (x : t.Place) : P.a (mapEquiv f t x).q = P.a x.q := by
  dsimp only [mapEquiv, Equiv.coe_fn_mk]; exact Generators.a_cast _ _

@[simp]
lemma gr_p_mapEquiv (x : t.Place) : P.gr (mapEquiv f t x).p = P.gr x.p := by
  dsimp only [mapEquiv, Equiv.coe_fn_mk]; exact Generators.gr_cast _ _

@[simp]
lemma gr_q_mapEquiv (x : t.Place) : P.gr (mapEquiv f t x).q = P.gr x.q := by
  dsimp only [mapEquiv, Equiv.coe_fn_mk]; exact Generators.gr_cast _ _

@[simp]
lemma k_mapEquiv_symm (x : (t.map f).Place) : ((mapEquiv f t).symm x).k = x.k := (rfl)

@[simp]
lemma e_mapEquiv_symm (x : (t.map f).Place) :
    ((mapEquiv f t).symm x).e = x.e.trans (Triple.mapVertexOrderIso f t).symm.toOrderEmbedding :=
  (rfl)

lemma p_mapEquiv_symm_heq (x : (t.map f).Place) : ((mapEquiv f t).symm x).p ≍ x.p :=
  Generators.cast_heq ..

lemma q_mapEquiv_symm_heq (x : (t.map f).Place) : ((mapEquiv f t).symm x).q ≍ x.q :=
  Generators.cast_heq ..

@[simp]
lemma a_p_mapEquiv_symm (x : (t.map f).Place) : P.a ((mapEquiv f t).symm x).p = P.a x.p := by
  dsimp only [mapEquiv, Equiv.coe_fn_symm_mk]; exact Generators.a_cast _ _

@[simp]
lemma a_q_mapEquiv_symm (x : (t.map f).Place) : P.a ((mapEquiv f t).symm x).q = P.a x.q := by
  dsimp only [mapEquiv, Equiv.coe_fn_symm_mk]; exact Generators.a_cast _ _

@[simp]
lemma gr_p_mapEquiv_symm (x : (t.map f).Place) :
    P.gr ((mapEquiv f t).symm x).p = P.gr x.p := by
  dsimp only [mapEquiv, Equiv.coe_fn_symm_mk]; exact Generators.gr_cast _ _

@[simp]
lemma gr_q_mapEquiv_symm (x : (t.map f).Place) :
    P.gr ((mapEquiv f t).symm x).q = P.gr x.q := by
  dsimp only [mapEquiv, Equiv.coe_fn_symm_mk]; exact Generators.gr_cast _ _

/-- The triple at the image of a place of `t` is the image under `Triple.map f` of the triple at
the place. -/
@[simp]
lemma triple_mapEquiv (x : t.Place) : (mapEquiv f t x).triple = x.triple.map f := by
  refine Triple.ext rfl (heq_of_eq ?_)
    ((p_triple_heq _).trans ((p_mapEquiv_heq x).trans
      ((p_triple_heq x).symm.trans (Triple.p_map_heq f _).symm)))
    ((q_triple_heq _).trans ((q_mapEquiv_heq x).trans
      ((q_triple_heq x).symm.trans (Triple.q_map_heq f _).symm)))
  -- the face of `(t.map f).σ` along `x.e` followed by the cast `mapVertexOrderIso f t`, which
  -- keeps the value, is its face along `x.e`
  exact (SemiSSet.map_face f t.σ x.e).symm

variable {t' t₁ t₂ : Triple (P.pullback f)} {k : ℕ}

/-- Taking the image of a place commutes with carrying it along an embedding `g` of simplices,
for an embedding `g'` between the images that agrees with `g` on the vertices. -/
lemma mapEquiv_map (g : Fin (t'.n + 1) ↪o Fin (t.n + 1)) (hg : SemiSSet.face t.σ g = t'.σ)
    (g' : Fin ((t'.map f).n + 1) ↪o Fin ((t.map f).n + 1))
    (hg' : SemiSSet.face (t.map f).σ g' = (t'.map f).σ)
    (hgg' : ∀ i, g' (Triple.mapVertexOrderIso f t' i) = Triple.mapVertexOrderIso f t (g i))
    (x : t'.Place) :
    mapEquiv f t (map g hg x) = map g' hg' (mapEquiv f t' x) :=
  Place.ext rfl (heq_of_eq (DFunLike.ext _ _ fun i ↦ (hgg' (x.e i)).symm))
    ((p_mapEquiv_heq _).trans ((p_map_heq ..).trans
      ((p_map_heq ..).trans (p_mapEquiv_heq x)).symm))
    ((q_mapEquiv_heq _).trans ((q_map_heq ..).trans
      ((q_map_heq ..).trans (q_mapEquiv_heq x)).symm))

/-- Taking the image of a place of the source of a face map commutes with carrying it into the
target. -/
lemma mapEquiv_face (hf : t.IsFace k t') (x : t'.Place) :
    mapEquiv f t (face hf x) = face (hf.map f) (mapEquiv f t' x) := by
  rw [face_def, face_def]
  exact mapEquiv_map _ _ _ _ (Triple.IsFace.emb_map f hf) x

/-- Taking the image of a place of the first source of a product map commutes with carrying it
into the target. -/
lemma mapEquiv_prodLeft (hp : t.IsProd t₁ t₂) (x : t₁.Place) :
    mapEquiv f t (prodLeft hp x) = prodLeft (hp.map f) (mapEquiv f t₁ x) := by
  rw [prodLeft_def, prodLeft_def]
  exact mapEquiv_map _ _ _ _ (Triple.IsProd.embLeft_map f hp) x

/-- Taking the image of a place of the second source of a product map commutes with carrying it
into the target. -/
lemma mapEquiv_prodRight (hp : t.IsProd t₁ t₂) (x : t₂.Place) :
    mapEquiv f t (prodRight hp x) = prodRight (hp.map f) (mapEquiv f t₂ x) := by
  rw [prodRight_def, prodRight_def]
  exact mapEquiv_map _ _ _ _ (Triple.IsProd.embRight_map f hp) x

end Triple.Place

/-! ### The places of the strata along a map -/

namespace Stratum

variable {f} {t : Triple (P.pullback f)}

/-- The places of the factors of `s.map f` are the images of the places of the factors of `s`. -/
lemma place_map (s : Stratum t) (i : Fin s.m) :
    (s.map f).place i = Triple.Place.mapEquiv f t (s.place i) :=
  -- term mode, not `rw`: `i` indexes the factors of `s`, which are those of `s.map f` only
  -- after unfolding `Stratum.map`
  Triple.Place.ext_of_triple ((triple_place (s.map f) i).trans ((factor_map s i).trans
    ((Triple.Place.triple_mapEquiv _).trans (congrArg (Triple.map f) (triple_place s i))).symm))
    fun x _ _ ↦ (e_place_mk (s.map f) i x _).trans ((j_map _ _).trans
      (congrArg (Triple.mapVertexOrderIso f t)
        ((congrArg s.j (Fin.ext rfl)).trans (e_place_mk s i x _).symm)))

/-- A place of `t` lies above a stratum `s` exactly when its image lies above `s.map f`. -/
@[simp]
lemma mapEquiv_mem_placesAbove_map_iff {s : Stratum t} {x : t.Place} :
    Triple.Place.mapEquiv f t x ∈ (s.map f).placesAbove ↔ x ∈ s.placesAbove := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨s', hs, i, hx⟩ := mem_placesAbove_iff.1 hx
    obtain ⟨s', rfl⟩ := map_surjective s'
    replace hx := (place_map s' i).symm.trans hx
    exact (Triple.Place.mapEquiv f t).injective hx ▸ place_mem_placesAbove (map_le_map_iff.1 hs) i
  · obtain ⟨s', hs, i, rfl⟩ := mem_placesAbove_iff.1 hx
    exact place_map s' i ▸ place_mem_placesAbove (map_monotone hs) i

/-- The places above `s.map f` are the images of the places above `s`. -/
lemma image_mapEquiv_placesAbove (s : Stratum t) :
    Triple.Place.mapEquiv f t '' s.placesAbove = (s.map f).placesAbove := by
  ext y
  obtain ⟨x, rfl⟩ := (Triple.Place.mapEquiv f t).surjective y
  rw [(Triple.Place.mapEquiv f t).injective.mem_set_image, mapEquiv_mem_placesAbove_map_iff]

/-- The image of a place above `s` lies above `s.map f`. -/
lemma mapsTo_mapEquiv_placesAbove (s : Stratum t) :
    Set.MapsTo (Triple.Place.mapEquiv f t) s.placesAbove (s.map f).placesAbove :=
  fun _ ↦ mapEquiv_mem_placesAbove_map_iff.2

/-! ### The atlas indices along a map -/

namespace atlasIndex

variable (Abar : Triple P → Type w)

variable (f) in
/-- The index set over a stratum `s` of `t` for the index sets `Abar (u.map f)` of the triples
`u` over `P.pullback f` is that over `s.map f` for `Abar`: a place is mapped by
`Triple.Place.mapEquiv`, and keeps its index of `Abar`, the triple of the image of a place being
the image of its triple (`Triple.Place.triple_mapEquiv`). The map is the relabelling
`Stratum.atlasIndex.relabel` along `Triple.Place.mapEquiv` (`atlasIndex.coe_mapEquiv`). -/
def mapEquiv (s : Stratum t) : atlasIndex (fun u ↦ Abar (u.map f)) s ≃ atlasIndex Abar (s.map f)
    where
  toFun := relabel (Triple.Place.mapEquiv f t) (Triple.Place.mapEquiv f t).injective
    (mapsTo_mapEquiv_placesAbove s) Triple.Place.triple_mapEquiv fun _ ↦ .refl _
  invFun y := ⟨⟨(Triple.Place.mapEquiv f t).symm y.place, mapEquiv_mem_placesAbove_map_iff.1
      (((Triple.Place.mapEquiv f t).apply_symm_apply _).symm ▸ y.place_mem_placesAbove)⟩,
    cast (congrArg Abar (by
      dsimp only
      rw [← Triple.Place.triple_mapEquiv, Equiv.apply_symm_apply, place_def])) y.snd⟩
  left_inv x := by
    dsimp only
    refine atlasIndex.ext (Abar := fun u ↦ Abar (u.map f)) (s := s) ?_ ?_
    · exact (place_mk ..).trans ((congrArg _ (place_relabel ..)).trans (Equiv.symm_apply_apply ..))
    · exact (cast_heq _ _).trans ((snd_relabel_heq ..).trans
        (heq_of_eq (Function.Embedding.refl_apply ..)))
  right_inv y := by
    dsimp only
    refine atlasIndex.ext (Abar := Abar) (s := s.map f) ?_ ?_
    · rw [place_relabel, place_mk, Equiv.apply_symm_apply]
    · exact (snd_relabel_heq ..).trans
        ((heq_of_eq (Function.Embedding.refl_apply ..)).trans (cast_heq _ _))

variable {Abar}

lemma coe_mapEquiv (s : Stratum t) :
    ⇑(mapEquiv f Abar s) = relabel (Triple.Place.mapEquiv f t)
      (Triple.Place.mapEquiv f t).injective (mapsTo_mapEquiv_placesAbove s)
      Triple.Place.triple_mapEquiv fun _ ↦ .refl _ := by
  rw [mapEquiv, Equiv.coe_fn_mk]

@[simp]
lemma place_mapEquiv {s : Stratum t} (x : atlasIndex (fun u ↦ Abar (u.map f)) s) :
    (mapEquiv f Abar s x).place = Triple.Place.mapEquiv f t x.place := by
  rw [coe_mapEquiv, place_relabel]

/-- The index of `Abar` of the image of an index is that of the index. -/
lemma snd_mapEquiv_heq {s : Stratum t} (x : atlasIndex (fun u ↦ Abar (u.map f)) s) :
    (mapEquiv f Abar s x).snd ≍ x.snd := by
  rw [coe_mapEquiv]
  exact (snd_relabel_heq ..).trans (heq_of_eq (Function.Embedding.refl_apply ..))

@[simp]
lemma place_mapEquiv_symm {s : Stratum t} (x : atlasIndex Abar (s.map f)) :
    ((mapEquiv f Abar s).symm x).place = (Triple.Place.mapEquiv f t).symm x.place := by
  rw [mapEquiv, Equiv.coe_fn_symm_mk, place_mk]

/-- The index of `Abar` of the preimage of an index is that of the index. -/
lemma snd_mapEquiv_symm_heq {s : Stratum t} (x : atlasIndex Abar (s.map f)) :
    ((mapEquiv f Abar s).symm x).snd ≍ x.snd := by
  obtain ⟨y, rfl⟩ := (mapEquiv f Abar s).surjective x
  rw [Equiv.symm_apply_apply]
  exact (snd_mapEquiv_heq y).symm

/-- Taking images of indices commutes with the inclusions for larger strata. -/
lemma mapEquiv_inclusion {s s' : Stratum t} (hss' : s ≤ s')
    (x : atlasIndex (fun u ↦ Abar (u.map f)) s') :
    mapEquiv f Abar s (inclusion _ hss' x) =
      inclusion Abar (map_monotone hss') (mapEquiv f Abar s' x) := by
  rw [coe_mapEquiv, coe_mapEquiv]
  exact relabel_inclusion ..

variable {t' t₁ t₂ : Triple (P.pullback f)} {k : ℕ}

/-- Taking images of indices commutes with the inclusion along a face map, whose target over the
image is `Stratum.map_face`. -/
lemma mapEquiv_faceInclusion (hf : t.IsFace k t') (s : Stratum t')
    (x : atlasIndex (fun u ↦ Abar (u.map f)) s) :
    mapEquiv f Abar (s.face hf) (faceInclusion _ hf s x) ≍
      faceInclusion Abar (hf.map f) (s.map f) (mapEquiv f Abar s x) := by
  rw [coe_mapEquiv, coe_mapEquiv]
  exact relabel_faceInclusion (Triple.Place.mapEquiv_face hf) _ _ (map_face hf s) x

/-- Taking images of indices commutes with the inclusion along a product map, whose target over
the image is `Stratum.map_prod`. -/
lemma mapEquiv_prodInclusion (hp : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂)
    (x : atlasIndex (fun u ↦ Abar (u.map f)) s₁ ⊕ atlasIndex (fun u ↦ Abar (u.map f)) s₂) :
    mapEquiv f Abar (prod hp s₁ s₂) (prodInclusion _ hp s₁ s₂ x) ≍
      prodInclusion Abar (hp.map f) (s₁.map f) (s₂.map f)
        (Sum.map (mapEquiv f Abar s₁) (mapEquiv f Abar s₂) x) := by
  rw [coe_mapEquiv, coe_mapEquiv, coe_mapEquiv]
  exact relabel_prodInclusion (Triple.Place.mapEquiv_prodLeft hp)
    (Triple.Place.mapEquiv_prodRight hp) _ _ _ (map_prod hp s₁ s₂) x

end atlasIndex

end Stratum

end SymplecticGeometry

end
