/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Basic
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.AtlasIndex

/-!
# Translating places, strata and atlas indices

For maps `h +ᵥ ·` of the generators that add `a h` to their action, a triple `t` and a stratum
`s` of `t` have translates `Triple.translate` and `Stratum.translate` (`FlowCategory/Basic.lean`).
This file carries the places of `t` [Pardon2016, §7.2] and the index sets `Stratum.atlasIndex`
of the atlases along these translations, as the lift of a group action to an implicit atlas on a
flow category diagram needs.

## Main definitions and results

* `Triple.Place.translate`: the translate of a place of `t`, a place of the translate of `t`
  with the same face and the translates of its generators. Its triple is the translate of the
  triple of the place (`Triple.Place.triple_translate`); it commutes with carrying places along
  embeddings of simplices (`Triple.Place.translate_map`, `translate_face`, `translate_prodLeft`,
  `translate_prodRight`), and is injective when every `h +ᵥ ·` is
  (`Triple.Place.translate_injective`).
* `Stratum.place_translate`: the places of the translate of a stratum are the translates of its
  places. Translating strata is monotone (`Stratum.translate_mono`) and commutes with the strata
  of face and product maps (`Stratum.translate_face`, `Stratum.translate_prod`), so it carries
  the places above `s` to places above the translate of `s`
  (`Stratum.mapsTo_translate_placesAbove`).
* `Stratum.atlasIndex.translate Abar a a_vadd h eA s`: for equivalences
  `eA t : Abar t ≃ Abar (t.translate a a_vadd h)`, the embedding of the index set over `s` into
  that over the translate of `s`, when every `h +ᵥ ·` is injective. It commutes with
  `atlasIndex.inclusion` (`atlasIndex.translate_inclusion`), `atlasIndex.faceInclusion`
  (`atlasIndex.translate_faceInclusion`) and `atlasIndex.prodInclusion`
  (`atlasIndex.translate_prodInclusion`).
* For an action, translating by `0` and by a sum obeys the laws of an action, on places
  (`Triple.Place.translate_zero`, `Triple.Place.translate_translate`), on strata
  (`Stratum.translate_zero`, `Stratum.translate_translate`) and on indices
  (`Stratum.atlasIndex.translate_zero`, `Stratum.atlasIndex.translate_translate`).

## Implementation notes

The translate of a triple by `0` is equal to the triple, but not definitionally, so the places,
strata and indices over the two have different types. The laws of the action, and the
commutation with the face and product inclusions (whose targets are strata that agree only up
to `Stratum.translate_face` and `Stratum.translate_prod`), are stated as heterogeneous
equalities. They are proved from `Triple.Place.heq_of_triple_eq`, `Stratum.heq_of_triple_eq`
and `Stratum.atlasIndex.heq_of_stratum_heq`, which compare places, strata and indices over
equal triples by their components.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open Opposite Simplicial

universe w v u

namespace SymplecticGeometry

open SemiSSet

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {H : Type*}

/-! ### Translating places -/

section Emb

variable [∀ z, VAdd H (P.P z)] (a : H → ℝ)
  (a_vadd : ∀ z h (p : P.P z), P.a (h +ᵥ p) = a h + P.a p) (h : H) {t t' t₁ t₂ : Triple P}
  {k : ℕ}

/-- The face map of the translates takes the same vertices as the face map. -/
@[simp]
lemma Triple.IsFace.emb_translate (hf : t.IsFace k t') :
    (hf.translate a a_vadd h).emb = hf.emb := by
  ext i; exact (IsFace.val_emb _ i).trans (IsFace.val_emb hf i).symm

/-- The product map of the translates takes the same vertices for its first source. -/
@[simp]
lemma Triple.IsProd.embLeft_translate (hp : t.IsProd t₁ t₂) :
    (hp.translate a a_vadd h).embLeft = hp.embLeft := by
  ext i; exact (IsProd.val_embLeft _ i).trans (IsProd.val_embLeft hp i).symm

/-- The product map of the translates takes the same vertices for its second source. -/
@[simp]
lemma Triple.IsProd.embRight_translate (hp : t.IsProd t₁ t₂) :
    (hp.translate a a_vadd h).embRight = hp.embRight := by
  ext i; exact (IsProd.val_embRight _ i).trans (IsProd.val_embRight hp i).symm

end Emb

namespace Triple.Place

/-- Places of equal triples agree when their dimensions, faces and generators do. -/
lemma heq_of_triple_eq {t t' : Triple P} (ht : t = t') {x : t.Place} {y : t'.Place}
    (hk : x.k = y.k) (he : x.e ≍ y.e) (hp : x.p ≍ y.p) (hq : x.q ≍ y.q) : x ≍ y := by
  subst ht
  exact heq_of_eq (Place.ext hk he hp hq)

section VAdd

variable [∀ z, VAdd H (P.P z)] (a : H → ℝ)
  (a_vadd : ∀ z h (p : P.P z), P.a (h +ᵥ p) = a h + P.a p) (h : H) {t : Triple P}

/-- The translate of a place of `t` by `h`: the place of the translate of `t` with the same face
and the translates `h +ᵥ p`, `h +ᵥ q` of its generators. -/
@[expose] def translate (x : t.Place) : (t.translate a a_vadd h).Place where
  k := x.k
  e := x.e
  p := h +ᵥ x.p
  q := h +ᵥ x.q
  lt hk := Generators.a_vadd_lt_a_vadd a_vadd h (x.lt hk)

@[simp]
lemma k_translate (x : t.Place) : (x.translate a a_vadd h).k = x.k := (rfl)

@[simp]
lemma e_translate (x : t.Place) : (x.translate a a_vadd h).e = x.e := (rfl)

@[simp]
lemma p_translate (x : t.Place) : (x.translate a a_vadd h).p = h +ᵥ x.p := (rfl)

@[simp]
lemma q_translate (x : t.Place) : (x.translate a a_vadd h).q = h +ᵥ x.q := (rfl)

/-- The triple at the translate of a place is the translate of the triple at the place. -/
@[simp]
lemma triple_translate (x : t.Place) :
    (x.translate a a_vadd h).triple = x.triple.translate a a_vadd h := by
  rw [triple_def, triple_def, Triple.translate_restrict]
  -- the face and generators of `x.translate a a_vadd h` are those of `x` and their translates
  rfl

/-- Translating places is injective when every map `h +ᵥ ·` of generators is. -/
lemma translate_injective [∀ z, IsLeftCancelVAdd H (P.P z)] :
    Function.Injective (translate (t := t) a a_vadd h) := by
  intro x y hxy
  obtain ⟨hk, he, hp, hq⟩ := Place.ext_iff.1 hxy
  obtain ⟨k, e, p, q, lt⟩ := x
  obtain ⟨k', e', p', q', lt'⟩ := y
  simp only [k_translate] at hk
  subst hk
  simp only [e_translate] at he
  subst he
  simp only [p_translate, q_translate] at hp hq
  have hp' : h +ᵥ p = h +ᵥ p' := eq_of_heq hp
  have hq' : h +ᵥ q = h +ᵥ q' := eq_of_heq hq
  obtain rfl := IsLeftCancelVAdd.left_cancel _ _ _ hp'
  obtain rfl := IsLeftCancelVAdd.left_cancel _ _ _ hq'
  rfl

variable {t' t₁ t₂ : Triple P} {k : ℕ}

/-- Translating a place commutes with carrying it along an embedding of simplices. -/
lemma translate_map (f : Fin (t'.n + 1) ↪o Fin (t.n + 1)) (hf : SemiSSet.face t.σ f = t'.σ)
    (x : t'.Place) :
    (map f hf x).translate a a_vadd h =
      map (t := t.translate a a_vadd h) (t' := t'.translate a a_vadd h) f hf
        (x.translate a a_vadd h) :=
  Place.ext rfl HEq.rfl (heq_of_eq (Generators.cast_vadd ..).symm)
    (heq_of_eq (Generators.cast_vadd ..).symm)

/-- Translating a place of the source of a face map commutes with carrying it into the
target. -/
lemma translate_face (hf : t.IsFace k t') (x : t'.Place) :
    (face hf x).translate a a_vadd h =
      face (hf.translate a a_vadd h) (x.translate a a_vadd h) := by
  rw [face_def, face_def, translate_map]
  congr 1
  exact (IsFace.emb_translate ..).symm

/-- Translating a place of the first source of a product map commutes with carrying it into the
target. -/
lemma translate_prodLeft (hp : t.IsProd t₁ t₂) (x : t₁.Place) :
    (prodLeft hp x).translate a a_vadd h =
      prodLeft (hp.translate a a_vadd h) (x.translate a a_vadd h) := by
  rw [prodLeft_def, prodLeft_def, translate_map]
  congr 1
  exact (IsProd.embLeft_translate ..).symm

/-- Translating a place of the second source of a product map commutes with carrying it into
the target. -/
lemma translate_prodRight (hp : t.IsProd t₁ t₂) (x : t₂.Place) :
    (prodRight hp x).translate a a_vadd h =
      prodRight (hp.translate a a_vadd h) (x.translate a a_vadd h) := by
  rw [prodRight_def, prodRight_def, translate_map]
  congr 1
  exact (IsProd.embRight_translate ..).symm

end VAdd

section AddAction

variable [AddMonoid H] [∀ z, AddAction H (P.P z)] (a : H → ℝ)
  (a_vadd : ∀ z h (p : P.P z), P.a (h +ᵥ p) = a h + P.a p) {t : Triple P}

/-- Translating a place by `0` gives the place back, over `t.translate a a_vadd 0 = t`. -/
lemma translate_zero (x : t.Place) : x.translate a a_vadd 0 ≍ x :=
  heq_of_triple_eq (Triple.translate_zero ..) rfl HEq.rfl (heq_of_eq (zero_vadd ..))
    (heq_of_eq (zero_vadd ..))

/-- Translating a place by `h₂` and then by `h₁` is translating it by `h₁ + h₂`. -/
lemma translate_translate (h₁ h₂ : H) (x : t.Place) :
    (x.translate a a_vadd h₂).translate a a_vadd h₁ ≍ x.translate a a_vadd (h₁ + h₂) :=
  heq_of_triple_eq (Triple.translate_translate ..) rfl HEq.rfl
    (heq_of_eq (add_vadd ..).symm) (heq_of_eq (add_vadd ..).symm)

end AddAction

end Triple.Place

/-! ### Translating strata -/

namespace Stratum

section VAdd

variable [∀ z, VAdd H (P.P z)] (a : H → ℝ)
  (a_vadd : ∀ z h (p : P.P z), P.a (h +ᵥ p) = a h + P.a p) (h : H) {t : Triple P}

/-- The places of the factors of the translate of a stratum are the translates of the places of
its factors. -/
lemma place_translate (s : Stratum t) (i : Fin s.m) :
    (s.translate a a_vadd h).place i = (s.place i).translate a a_vadd h := by
  refine Triple.Place.ext rfl (heq_of_eq ?_) ((p_place_heq (s.translate a a_vadd h) i).trans ?_)
    ((q_place_heq (s.translate a a_vadd h) i).trans ?_)
  · -- the faces of the two places are both `s.factorEmb i`, through `factorEmb_def`, as
    -- `factorEmb` is not exposed
    exact (e_place (s.translate a a_vadd h) i).trans
      ((factorEmb_def (s.translate a a_vadd h) i).trans
        ((factorEmb_def s i).symm.trans (e_place s i).symm))
  · exact congr_arg₂_heq (fun z (x : P.P z) ↦ h +ᵥ x)
      (congrArg (vertex t.σ) (s.factorEmb_zero i).symm) (p_place_heq s i).symm
  · exact congr_arg₂_heq (fun z (x : P.P z) ↦ h +ᵥ x)
      (congrArg (vertex t.σ) (s.factorEmb_last i).symm) (q_place_heq s i).symm

/-- The translate of a stratum keeps its vertices. -/
@[simp]
lemma vertices_translate (s : Stratum t) : (s.translate a a_vadd h).vertices = s.vertices := by
  rw [vertices_def, vertices_def]
  -- `Stratum.translate` keeps `j`, and `vertices` is not exposed
  rfl

/-- The cut pairs of the translate of a stratum are its cut pairs with translated generators. -/
lemma cuts_translate (s : Stratum t) :
    (s.translate a a_vadd h).cuts =
      Sigma.map (β₂ := fun v ↦ P.P (vertex t.σ v)) id (fun _ ↦ (h +ᵥ ·)) '' s.cuts := by
  rw [cuts_def, cuts_def, ← Set.range_comp]
  refine congrArg Set.range (funext fun i ↦ ?_)
  exact (cut_def (s.translate a a_vadd h) i).trans
    (congrArg (Sigma.map id fun _ ↦ (h +ᵥ ·)) (cut_def s i)).symm

/-- Translating strata is monotone. -/
lemma translate_mono {s s' : Stratum t} (hss' : s ≤ s') :
    s.translate a a_vadd h ≤ s'.translate a a_vadd h := by
  rw [le_iff] at hss' ⊢
  rw [vertices_translate, vertices_translate, cuts_translate, cuts_translate]
  exact ⟨hss'.1, Set.image_mono hss'.2⟩

/-- Translating carries the places above a stratum to places above its translate. -/
lemma mapsTo_translate_placesAbove (s : Stratum t) :
    Set.MapsTo (Triple.Place.translate a a_vadd h) s.placesAbove
      (s.translate a a_vadd h).placesAbove := by
  intro x hx
  obtain ⟨s', hs, i, rfl⟩ := mem_placesAbove_iff.1 hx
  rw [← place_translate]
  exact place_mem_placesAbove (translate_mono a a_vadd h hs) i

variable {t' t₁ t₂ : Triple P} {k : ℕ}

/-- Translating commutes with the stratum given by a face map. -/
lemma translate_face (hf : t.IsFace k t') (s : Stratum t') :
    (s.face hf).translate a a_vadd h = (s.translate a a_vadd h).face (hf.translate a a_vadd h) := by
  refine ext_of_vertices_cuts ?_ ?_
  · rw [vertices_translate, vertices_face, vertices_face, vertices_translate]
    exact congrArg (fun f : Fin (t'.n + 1) ↪o Fin (t.n + 1) ↦ ⇑f '' s.vertices)
      (Triple.IsFace.emb_translate a a_vadd h hf).symm
  · rw [cuts_translate, cuts_face, cuts_face, cuts_translate]
    exact Generators.image_sigma_map_vadd_image_sigma_map_cast h
      (DFunLike.congr_fun (Triple.IsFace.emb_translate a a_vadd h hf).symm) _ _ _

/-- Translating commutes with the stratum given by a product map. -/
lemma translate_prod (hp : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂) :
    (prod hp s₁ s₂).translate a a_vadd h =
      prod (hp.translate a a_vadd h) (s₁.translate a a_vadd h) (s₂.translate a a_vadd h) := by
  refine ext_of_vertices_cuts ?_ ?_
  · rw [vertices_translate, vertices_prod, vertices_prod, vertices_translate, vertices_translate]
    exact congrArg₂ (fun (f : Fin (t₁.n + 1) ↪o Fin (t.n + 1)) (g : Fin (t₂.n + 1) ↪o _) ↦
      ⇑f '' s₁.vertices ∪ ⇑g '' s₂.vertices) (Triple.IsProd.embLeft_translate a a_vadd h hp).symm
      (Triple.IsProd.embRight_translate a a_vadd h hp).symm
  · rw [cuts_translate, cuts_prod, cuts_prod, cuts_translate, cuts_translate]
    exact (Set.image_union _ _ _).trans (congrArg₂ (α := Set _) (β := Set _) (· ∪ ·)
      (Generators.image_sigma_map_vadd_image_sigma_map_cast h
        (DFunLike.congr_fun (Triple.IsProd.embLeft_translate a a_vadd h hp).symm) _ _ _)
      (Generators.image_sigma_map_vadd_image_sigma_map_cast h
        (DFunLike.congr_fun (Triple.IsProd.embRight_translate a a_vadd h hp).symm) _ _ _))

end VAdd

section AddAction

variable [AddMonoid H] [∀ z, AddAction H (P.P z)] (a : H → ℝ)
  (a_vadd : ∀ z h (p : P.P z), P.a (h +ᵥ p) = a h + P.a p) {t : Triple P}

/-- Translating a stratum by `0` gives the stratum back, over `t.translate a a_vadd 0 = t`. -/
lemma translate_zero (s : Stratum t) : s.translate a a_vadd 0 ≍ s :=
  heq_of_triple_eq (Triple.translate_zero ..) rfl HEq.rfl rfl HEq.rfl
    (heq_of_eq (funext fun _ ↦ zero_vadd ..))

/-- Translating a stratum by `h₂` and then by `h₁` is translating it by `h₁ + h₂`. -/
lemma translate_translate (h₁ h₂ : H) (s : Stratum t) :
    (s.translate a a_vadd h₂).translate a a_vadd h₁ ≍ s.translate a a_vadd (h₁ + h₂) :=
  heq_of_triple_eq (Triple.translate_translate ..) rfl HEq.rfl rfl HEq.rfl
    (heq_of_eq (funext fun _ ↦ (add_vadd ..).symm))

end AddAction

/-! ### Translating atlas indices -/

namespace atlasIndex

variable {Abar : Triple P → Type w}

/-- Indices over strata of equal triples agree when the strata do and the indices have the same
places and the same indices of `Abar`. -/
lemma heq_of_stratum_heq {t t' : Triple P} (ht : t = t') {s : Stratum t} {s' : Stratum t'}
    (hs : s ≍ s') {x : atlasIndex Abar s} {y : atlasIndex Abar s'} (hp : x.place ≍ y.place)
    (hsnd : x.snd ≍ y.snd) : x ≍ y := by
  subst ht
  obtain rfl := eq_of_heq hs
  exact heq_of_eq (atlasIndex.ext (eq_of_heq hp) hsnd)

section VAdd

variable [∀ z, VAdd H (P.P z)] [∀ z, IsLeftCancelVAdd H (P.P z)] (a : H → ℝ)
  (a_vadd : ∀ z h (p : P.P z), P.a (h +ᵥ p) = a h + P.a p) (h : H) {t : Triple P}

variable (Abar) in
/-- For equivalences `eA t : Abar t ≃ Abar (t.translate a a_vadd h)`, the index set over a
stratum `s` embeds into that over the translate of `s`: a place is translated
(`Triple.Place.translate`), and its index of `Abar` is mapped by `eA` at its triple, the triple
of the translated place being the translate of that triple (`Triple.Place.triple_translate`). -/
def translate (eA : ∀ t, Abar t ≃ Abar (t.translate a a_vadd h)) (s : Stratum t) :
    atlasIndex Abar s ↪ atlasIndex Abar (s.translate a a_vadd h) :=
  .sigmaMap (Function.Embedding.subtypeMap ⟨_, Triple.Place.translate_injective a a_vadd h⟩
    (mapsTo_translate_placesAbove a a_vadd h s)) fun x ↦
      ((eA x.val.triple).trans (Equiv.cast (congrArg Abar
        (Triple.Place.triple_translate a a_vadd h x.val).symm))).toEmbedding

variable (eA : ∀ t, Abar t ≃ Abar (t.translate a a_vadd h))

@[simp]
lemma place_translate {s : Stratum t} (x : atlasIndex Abar s) :
    (translate Abar a a_vadd h eA s x).place = x.place.translate a a_vadd h := by
  rw [place_def, place_def]
  -- the place of `translate Abar a a_vadd h eA s x` is the translate of that of `x` by definition
  rfl

/-- The index of `Abar` of a translated index is the image under `eA` of that of the index. -/
lemma snd_translate_heq {s : Stratum t} (x : atlasIndex Abar s) :
    (translate Abar a a_vadd h eA s x).snd ≍ eA _ x.snd :=
  cast_heq _ _

/-- Translating indices commutes with the inclusions for larger strata. -/
lemma translate_inclusion {s s' : Stratum t} (hss' : s ≤ s') (x : atlasIndex Abar s') :
    translate Abar a a_vadd h eA s (inclusion Abar hss' x) =
      inclusion Abar (translate_mono a a_vadd h hss') (translate Abar a a_vadd h eA s' x) := by
  refine atlasIndex.ext (by rw [place_translate, place_inclusion, place_inclusion,
    place_translate]) ((snd_translate_heq ..).trans ?_)
  have hT : (inclusion Abar hss' x).fst.val.triple = x.fst.val.triple := by
    rw [← place_def, ← place_def, place_inclusion]
  have hy : (inclusion Abar hss' x).snd ≍ x.snd := by
    rw [snd_inclusion]
    exact cast_heq _ _
  refine (congr_arg₂_heq (fun T (y : Abar T) ↦ eA T y) hT hy).trans ?_
  rw [snd_inclusion]
  exact (snd_translate_heq ..).symm.trans (cast_heq _ _).symm

variable {t' t₁ t₂ : Triple P} {k : ℕ}

/-- Translating indices commutes with the inclusion along a face map, whose target over the
translate is `Stratum.translate_face`. -/
lemma translate_faceInclusion (hf : t.IsFace k t') (s : Stratum t') (x : atlasIndex Abar s) :
    translate Abar a a_vadd h eA (s.face hf) (faceInclusion Abar hf s x) ≍
      faceInclusion Abar (hf.translate a a_vadd h) (s.translate a a_vadd h)
        (translate Abar a a_vadd h eA s x) := by
  refine heq_of_stratum_heq rfl (heq_of_eq (translate_face a a_vadd h hf s))
    (heq_of_eq (by rw [place_translate, place_faceInclusion, place_faceInclusion,
      place_translate, Triple.Place.translate_face])) ((snd_translate_heq ..).trans ?_)
  have hT : (faceInclusion Abar hf s x).fst.val.triple = x.fst.val.triple := by
    rw [← place_def, ← place_def, place_faceInclusion, Triple.Place.triple_face]
  have hy : (faceInclusion Abar hf s x).snd ≍ x.snd := by
    rw [snd_faceInclusion]
    exact cast_heq _ _
  refine (congr_arg₂_heq (fun T (y : Abar T) ↦ eA T y) hT hy).trans ?_
  rw [snd_faceInclusion]
  exact (snd_translate_heq ..).symm.trans (cast_heq _ _).symm

/-- Translating indices commutes with the inclusion along a product map, whose target over the
translate is `Stratum.translate_prod`. -/
lemma translate_prodInclusion (hp : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂)
    (x : atlasIndex Abar s₁ ⊕ atlasIndex Abar s₂) :
    translate Abar a a_vadd h eA (prod hp s₁ s₂) (prodInclusion Abar hp s₁ s₂ x) ≍
      prodInclusion Abar (hp.translate a a_vadd h) (s₁.translate a a_vadd h)
        (s₂.translate a a_vadd h)
        (Sum.map (translate Abar a a_vadd h eA s₁) (translate Abar a a_vadd h eA s₂) x) := by
  refine heq_of_stratum_heq rfl (heq_of_eq (translate_prod a a_vadd h hp s₁ s₂)) ?_ ?_
  · rcases x with x | x
    · exact heq_of_eq (by rw [prodInclusion_inl, place_translate, place_prodLeft, Sum.map_inl,
        prodInclusion_inl, place_prodLeft, place_translate, Triple.Place.translate_prodLeft])
    · exact heq_of_eq (by rw [prodInclusion_inr, place_translate, place_prodRight, Sum.map_inr,
        prodInclusion_inr, place_prodRight, place_translate, Triple.Place.translate_prodRight])
  · refine (snd_translate_heq ..).trans ?_
    rcases x with x | x
    · have hT : (prodLeft Abar hp s₁ s₂ x).fst.val.triple = x.fst.val.triple := by
        rw [← place_def, ← place_def, place_prodLeft, Triple.Place.triple_prodLeft]
      have hy : (prodLeft Abar hp s₁ s₂ x).snd ≍ x.snd := by
        rw [snd_prodLeft]
        exact cast_heq _ _
      rw [prodInclusion_inl]
      refine (congr_arg₂_heq (fun T (y : Abar T) ↦ eA T y) hT hy).trans ?_
      rw [Sum.map_inl, prodInclusion_inl, snd_prodLeft]
      exact (snd_translate_heq ..).symm.trans (cast_heq _ _).symm
    · have hT : (prodRight Abar hp s₁ s₂ x).fst.val.triple = x.fst.val.triple := by
        rw [← place_def, ← place_def, place_prodRight, Triple.Place.triple_prodRight]
      have hy : (prodRight Abar hp s₁ s₂ x).snd ≍ x.snd := by
        rw [snd_prodRight]
        exact cast_heq _ _
      rw [prodInclusion_inr]
      refine (congr_arg₂_heq (fun T (y : Abar T) ↦ eA T y) hT hy).trans ?_
      rw [Sum.map_inr, prodInclusion_inr, snd_prodRight]
      exact (snd_translate_heq ..).symm.trans (cast_heq _ _).symm

end VAdd

section AddAction

variable [AddMonoid H] [∀ z, AddAction H (P.P z)] [∀ z, IsLeftCancelVAdd H (P.P z)] (a : H → ℝ)
  (a_vadd : ∀ z h (p : P.P z), P.a (h +ᵥ p) = a h + P.a p) {t : Triple P}

/-- Translating indices by `0` gives them back, when the equivalences `eA` at `0` do. -/
lemma translate_zero (eA : ∀ t, Abar t ≃ Abar (t.translate a a_vadd 0))
    (heA : ∀ t (y : Abar t), eA t y ≍ y) {s : Stratum t} (x : atlasIndex Abar s) :
    translate Abar a a_vadd 0 eA s x ≍ x :=
  heq_of_stratum_heq (Triple.translate_zero ..) (Stratum.translate_zero ..)
    (by rw [place_translate]; exact Triple.Place.translate_zero ..)
    ((snd_translate_heq ..).trans (heA _ _))

/-- Translating indices by `h₂` and then by `h₁` is translating them by `h₁ + h₂`, when the
equivalences `eA₂` followed by `eA₁` are `eA₁₂`. -/
lemma translate_translate (h₁ h₂ : H) (eA₁ : ∀ t, Abar t ≃ Abar (t.translate a a_vadd h₁))
    (eA₂ : ∀ t, Abar t ≃ Abar (t.translate a a_vadd h₂))
    (eA₁₂ : ∀ t, Abar t ≃ Abar (t.translate a a_vadd (h₁ + h₂)))
    (heA : ∀ t (y : Abar t), eA₁ _ (eA₂ t y) ≍ eA₁₂ t y) {s : Stratum t}
    (x : atlasIndex Abar s) :
    translate Abar a a_vadd h₁ eA₁ (s.translate a a_vadd h₂)
        (translate Abar a a_vadd h₂ eA₂ s x) ≍
      translate Abar a a_vadd (h₁ + h₂) eA₁₂ s x := by
  refine heq_of_stratum_heq (Triple.translate_translate ..) (Stratum.translate_translate ..)
    (by rw [place_translate, place_translate, place_translate]
        exact Triple.Place.translate_translate ..) ((snd_translate_heq ..).trans ?_)
  have hT : (translate Abar a a_vadd h₂ eA₂ s x).fst.val.triple =
      x.fst.val.triple.translate a a_vadd h₂ := by
    rw [← place_def, ← place_def, place_translate, Triple.Place.triple_translate]
  refine (congr_arg₂_heq (fun T (y : Abar T) ↦ eA₁ T y) hT (snd_translate_heq ..)).trans ?_
  exact (heA _ _).trans (snd_translate_heq ..).symm

end AddAction

end atlasIndex

end Stratum

end SymplecticGeometry

end
