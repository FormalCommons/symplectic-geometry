/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Order
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Range
import SymplecticGeometry.Logic.Basic
import SymplecticGeometry.Order.Fin.StrictMono

/-!
# Places of a triple, and the index sets of atlases over its strata

A place of a triple `t = (σ, p, q)` is a triple on a face of `σ` together with that face: an order
embedding `e` of the vertices of a simplex into those of `σ`, with generators over its first and
last vertex. The factors of a stratum of `t` are triples on faces of `σ`, so each sits at a place
of `t`. Two factors with the same triple on different faces of `σ` sit at different places.
The index sets of the implicit atlases on a flow category diagram run over places
[Pardon2016, §7.2]: over a stratum `s`, an index is a place above `s` together with an index of
a family `Abar` of types at the triple of that place.

## Main definitions and results

* `Triple.Place t`: a place of `t`, and `Triple.Place.triple`, the triple on its face.
  `Triple.Place.ext_of_triple`: a place is determined by its triple and its face.
  `Triple.Place.ext_of_ends`: a place is determined by its face and its two ends, each a vertex
  of `t.σ` with a generator over it, as pairs in `Σ v, P.P (vertex t.σ v)`.
* `Triple.Place.map f hf`: a place of `t'` carried into `t` along an embedding `f` of the
  vertices of `t'.σ` into those of `t.σ` with `face t.σ f = t'.σ`. It is injective and keeps the
  triple. Its cases `Triple.Place.face`, `Triple.Place.prodLeft` and `Triple.Place.prodRight`
  carry places along the embeddings `Triple.IsFace.emb`, `Triple.IsProd.embLeft` and
  `Triple.IsProd.embRight` of the sources of a face or a product map.
* `Stratum.place s i`: the place of the `i`-th factor of a stratum `s`, whose triple is that
  factor (`Stratum.triple_place`). Distinct factors sit at distinct places
  (`Stratum.place_injective`), since their first cut pairs differ.
* `Stratum.place_face` and `Stratum.place_prod`: the places of the strata `s.face h` and
  `prod h s₁ s₂` are those of `s`, and those of `s₁` followed by those of `s₂`, carried into `t`.
* `Stratum.placesAbove s`: the places of the factors of the strata `s' ≥ s`. It is antitone in
  `s` (`Stratum.placesAbove_anti`), the top stratum has only the place of `t` itself
  (`Stratum.placesAbove_top`), and it is finite (`Stratum.finite_placesAbove`): the ends of such
  a place are cut pairs of `s`, and its face is an order embedding into `Fin (t.n + 1)`.
* `Stratum.mapsTo_face_placesAbove`, `Stratum.mapsTo_prodLeft_placesAbove` and
  `Stratum.mapsTo_prodRight_placesAbove`: face and product maps carry places above strata of their
  sources to places above the strata `s.face h` and `prod h s₁ s₂`. A place from the first source
  and one from the second differ (`Stratum.prodLeft_ne_prodRight`), since both are places of
  factors of one product stratum.
* `Stratum.atlasIndex Abar s`: the index set over `s`, the sum over the places `x` above `s` of
  `Abar x.triple`, with `Stratum.atlasIndex.place` and `Stratum.atlasIndex.ext_iff`. It is
  finite when `Abar` is.
* `Stratum.atlasIndex.relabel`: the embedding of the index set over `s` for `Abar` into that
  over a stratum `u` of another triple for `Abar'`, along an injective map `φ` of places that
  carries the places above `s` to places above `u` and sends a place with triple `T` to one with
  triple `F T`, and embeddings `Abar T ↪ Abar' (F T)`. Relabelling along the identity is the
  identity (`atlasIndex.relabel_id`), relabelling twice is relabelling along the composites
  (`atlasIndex.relabel_relabel`), and relabellings along maps of places that agree into strata
  over equal triples agree (`atlasIndex.relabel_heq_relabel`). Translating indices and taking
  their images along a map of semisimplicial sets are its cases (`FlowCategory/Translate.lean`,
  `FlowCategory/Map.lean`).
* The inclusions of index sets, as embeddings. These are relabellings with `F = id` and identity
  embeddings: `Stratum.atlasIndex.inclusion` for a larger stratum, along the identity of places,
  with `inclusion_refl` and `inclusion_trans`; `Stratum.atlasIndex.map` along an embedding of
  simplices that carries the places above one stratum to places above another, along
  `Triple.Place.map`; and its cases `Stratum.atlasIndex.faceInclusion` along a face map and
  `atlasIndex.prodLeft`, `atlasIndex.prodRight` along a product map.
* `Stratum.atlasIndex.prodInclusion`: the embedding of the sum of the index sets of the two
  sources of a product map, the `Sum.elim` of `atlasIndex.prodLeft` and `atlasIndex.prodRight`.
* Relabelling commutes with `inclusion`, `atlasIndex.map`, `faceInclusion` and `prodInclusion`
  (`atlasIndex.relabel_inclusion`, `atlasIndex.relabel_map`, `atlasIndex.relabel_faceInclusion`,
  `atlasIndex.relabel_prodInclusion`) when `φ` commutes with the corresponding maps of places.
  In particular `map`, `faceInclusion` and `prodInclusion` commute with `inclusion`
  (`atlasIndex.map_inclusion`, `atlasIndex.faceInclusion_inclusion`,
  `atlasIndex.prodInclusion_inclusion`).
* `Stratum.atlasIndex.restrict`: for sub-families `B T ⊆ Abar T`, the embedding of the index set
  over `s` for `B` into that for `Abar`, the relabelling along the identity of places and the
  inclusions `B T ↪ Abar T`. It commutes with `inclusion`, `faceInclusion` and `prodInclusion`
  (`atlasIndex.inclusion_trans_restrict`, `atlasIndex.faceInclusion_trans_restrict`,
  `atlasIndex.prodInclusion_trans_restrict`). For the full sub-families it is the equivalence
  `Equiv.sigmaCongrRight` of `Equiv.Set.univ` at each place (`atlasIndex.restrict_univ`), and
  restricting to `B` and then to `C T ⊆ B T` is restricting to the images
  `Subtype.val '' C T`, up to `Equiv.sigmaCongrRight` of `Equiv.Set.image`
  (`atlasIndex.restrict_trans_restrict`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open Simplicial

universe v u

namespace SymplecticGeometry

open SemiSSet

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z}

namespace Triple

/-- A place of a triple `t = (σ, p, q)`: a face `e` of `σ`, given by an order embedding of the
vertices of a `k`-simplex into those of `σ`, with a generator `p` over its first vertex and a
generator `q` over its last one, and `a p < a q` if `k = 0`. The triple on that face is
`Place.triple`; two places with the same triple on different faces of `σ` differ. -/
@[ext]
structure Place (t : Triple P) where
  /-- The dimension of the face. -/
  k : ℕ
  /-- The vertices of `t.σ` that the face takes. -/
  e : Fin (k + 1) ↪o Fin (t.n + 1)
  /-- The generator over the first vertex of the face. -/
  p : P.P (vertex t.σ (e 0))
  /-- The generator over the last vertex of the face. -/
  q : P.P (vertex t.σ (e (Fin.last k)))
  /-- On a face with a single vertex, the action increases strictly. -/
  lt : k = 0 → P.a p < P.a q

namespace Place

/-- Places of equal triples agree when their dimensions, faces and generators do. -/
lemma heq_of_triple_eq {t t' : Triple P} (ht : t = t') {x : t.Place} {y : t'.Place}
    (hk : x.k = y.k) (he : x.e ≍ y.e) (hp : x.p ≍ y.p) (hq : x.q ≍ y.q) : x ≍ y := by
  subst ht
  exact heq_of_eq (Place.ext hk he hp hq)

variable {t : Triple P}

/-- The triple at a place: the face of `t.σ` along `x.e`, with the generators of `x`. -/
@[expose] def triple (x : t.Place) : Triple P :=
  t.restrict x.e rfl rfl x.p x.q x.lt

lemma triple_def (x : t.Place) : x.triple = t.restrict x.e rfl rfl x.p x.q x.lt := (rfl)

@[simp]
lemma n_triple (x : t.Place) : x.triple.n = x.k := (rfl)

@[simp]
lemma σ_triple (x : t.Place) : x.triple.σ = SemiSSet.face t.σ x.e := (rfl)

lemma p_triple_heq (x : t.Place) : x.triple.p ≍ x.p := p_restrict_heq ..

lemma q_triple_heq (x : t.Place) : x.triple.q ≍ x.q := q_restrict_heq ..

@[simp]
lemma a_p_triple (x : t.Place) : P.a x.triple.p = P.a x.p := by
  rw [triple_def, a_p_restrict]

@[simp]
lemma a_q_triple (x : t.Place) : P.a x.triple.q = P.a x.q := by
  rw [triple_def, a_q_restrict]

@[simp]
lemma gr_p_triple (x : t.Place) : P.gr x.triple.p = P.gr x.p := by
  rw [triple_def, gr_p_restrict]

@[simp]
lemma gr_q_triple (x : t.Place) : P.gr x.triple.q = P.gr x.q := by
  rw [triple_def, gr_q_restrict]

/-- Equal places take the same vertices of `t.σ`. -/
private lemma e_eq_of_eq {x y : t.Place} (hxy : x = y) (i : ℕ) (hx : i ≤ x.k) (hy : i ≤ y.k) :
    x.e ⟨i, Nat.lt_succ_of_le hx⟩ = y.e ⟨i, Nat.lt_succ_of_le hy⟩ := by
  subst hxy; rfl

/-- A place is determined by the dimension of its face, the vertices of `t.σ` that its face
takes, and its two ends, each a vertex of `t.σ` with the generator over it. -/
lemma ext_of_ends {x y : t.Place} (hk : x.k = y.k)
    (he : ∀ (i : ℕ) (hx : i ≤ x.k) (hy : i ≤ y.k),
      x.e ⟨i, Nat.lt_succ_of_le hx⟩ = y.e ⟨i, Nat.lt_succ_of_le hy⟩)
    (hp : (⟨x.e 0, x.p⟩ : Σ v : Fin (t.n + 1), P.P (vertex t.σ v)) = ⟨y.e 0, y.p⟩)
    (hq : (⟨x.e (Fin.last _), x.q⟩ : Σ v : Fin (t.n + 1), P.P (vertex t.σ v)) =
      ⟨y.e (Fin.last _), y.q⟩) : x = y := by
  obtain ⟨k, e, p, q, lt⟩ := x
  obtain ⟨k', e', p', q', lt'⟩ := y
  subst hk
  obtain rfl : e = e' := by
    ext i; exact congrArg Fin.val (he i (Nat.lt_succ_iff.1 i.isLt) (Nat.lt_succ_iff.1 i.isLt))
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hp hq
  subst hp hq
  rfl

/-- A place is determined by its triple and the vertices of `t.σ` that its face takes. -/
lemma ext_of_triple {x y : t.Place} (h : x.triple = y.triple)
    (he : ∀ (i : ℕ) (hx : i ≤ x.k) (hy : i ≤ y.k),
      x.e ⟨i, Nat.lt_succ_of_le hx⟩ = y.e ⟨i, Nat.lt_succ_of_le hy⟩) : x = y := by
  obtain ⟨k, e, p, q, lt⟩ := x
  obtain ⟨k', e', p', q', lt'⟩ := y
  obtain rfl : k = k' := congrArg Triple.n h
  obtain rfl : e = e' := by
    ext i; exact congrArg Fin.val (he i (Nat.lt_succ_iff.1 i.isLt) (Nat.lt_succ_iff.1 i.isLt))
  have hp := (p_triple_heq _).symm.trans ((Triple.ext_iff.1 h).2.2.1.trans (p_triple_heq _))
  have hq := (q_triple_heq _).symm.trans ((Triple.ext_iff.1 h).2.2.2.trans (q_triple_heq _))
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  rfl

/-! #### Places carried along an embedding of simplices -/

section map

variable {t' : Triple P} (f : Fin (t'.n + 1) ↪o Fin (t.n + 1))

/-- A place of `t'` carried into `t` along an embedding `f` of the vertices of `t'.σ` into those
of `t.σ` with `face t.σ f = t'.σ`: the face `x.e` followed by `f`, with the same generators. -/
@[expose] def map (hf : SemiSSet.face t.σ f = t'.σ) (x : t'.Place) : t.Place where
  k := x.k
  e := x.e.trans f
  p := P.cast (by rw [← hf, vertex_face]; rfl) x.p
  q := P.cast (by rw [← hf, vertex_face]; rfl) x.q
  lt hk := (Generators.a_cast _ _).trans_lt ((x.lt hk).trans_eq (Generators.a_cast _ _).symm)

variable (hf : SemiSSet.face t.σ f = t'.σ)

@[simp]
lemma k_map (x : t'.Place) : (map f hf x).k = x.k := (rfl)

@[simp]
lemma e_map (x : t'.Place) : (map f hf x).e = x.e.trans f := (rfl)

lemma p_map_heq (x : t'.Place) : (map f hf x).p ≍ x.p := Generators.cast_heq ..

lemma q_map_heq (x : t'.Place) : (map f hf x).q ≍ x.q := Generators.cast_heq ..

@[simp]
lemma a_p_map (x : t'.Place) : P.a (map f hf x).p = P.a x.p := by
  dsimp only [map]; exact Generators.a_cast _ _

@[simp]
lemma a_q_map (x : t'.Place) : P.a (map f hf x).q = P.a x.q := by
  dsimp only [map]; exact Generators.a_cast _ _

@[simp]
lemma gr_p_map (x : t'.Place) : P.gr (map f hf x).p = P.gr x.p := by
  dsimp only [map]; exact Generators.gr_cast _ _

@[simp]
lemma gr_q_map (x : t'.Place) : P.gr (map f hf x).q = P.gr x.q := by
  dsimp only [map]; exact Generators.gr_cast _ _

/-- Carrying a place along `f` keeps its triple. -/
@[simp]
lemma triple_map (x : t'.Place) : (map f hf x).triple = x.triple :=
  Triple.ext rfl (heq_of_eq ((σ_triple _).trans ((face_face t.σ f x.e).symm.trans
    ((congrArg (SemiSSet.face · x.e) hf).trans (σ_triple x).symm))))
    ((p_triple_heq _).trans ((p_map_heq f hf x).trans (p_triple_heq _).symm))
    ((q_triple_heq _).trans ((q_map_heq f hf x).trans (q_triple_heq _).symm))

lemma map_injective : Function.Injective (map f hf) := fun x y hxy ↦
  ext_of_triple (by rw [← triple_map f hf x, hxy, triple_map]) fun i hx hy ↦
    f.injective (e_eq_of_eq hxy i hx hy)

end map

/-! #### Places under face and product maps -/

variable {t' t₁ t₂ : Triple P} {k : ℕ}

/-- A place of the source `t'` of the face map of `t` at `k`, as a place of `t`. -/
@[expose] def face (h : t.IsFace k t') : t'.Place → t.Place := map h.emb h.face_emb

/-- A place of the first source `t₁` of a product map into `t`, as a place of `t`. -/
@[expose] def prodLeft (h : t.IsProd t₁ t₂) : t₁.Place → t.Place := map h.embLeft h.face_embLeft

/-- A place of the second source `t₂` of a product map into `t`, as a place of `t`. -/
@[expose] def prodRight (h : t.IsProd t₁ t₂) : t₂.Place → t.Place := map h.embRight h.face_embRight

lemma face_def (h : t.IsFace k t') : face h = map h.emb h.face_emb := (rfl)

lemma prodLeft_def (h : t.IsProd t₁ t₂) : prodLeft h = map h.embLeft h.face_embLeft := (rfl)

lemma prodRight_def (h : t.IsProd t₁ t₂) : prodRight h = map h.embRight h.face_embRight := (rfl)

@[simp]
lemma e_face (h : t.IsFace k t') (x : t'.Place) : (face h x).e = x.e.trans h.emb := (rfl)

@[simp]
lemma e_prodLeft (h : t.IsProd t₁ t₂) (x : t₁.Place) : (prodLeft h x).e = x.e.trans h.embLeft :=
  (rfl)

@[simp]
lemma e_prodRight (h : t.IsProd t₁ t₂) (x : t₂.Place) :
    (prodRight h x).e = x.e.trans h.embRight :=
  (rfl)

@[simp]
lemma k_face (h : t.IsFace k t') (x : t'.Place) : (face h x).k = x.k := (rfl)

@[simp]
lemma k_prodLeft (h : t.IsProd t₁ t₂) (x : t₁.Place) : (prodLeft h x).k = x.k := (rfl)

@[simp]
lemma k_prodRight (h : t.IsProd t₁ t₂) (x : t₂.Place) : (prodRight h x).k = x.k := (rfl)

lemma e_face_mk (h : t.IsFace k t') (y : t'.Place) (x : ℕ) (hx : x < (face h y).k + 1) :
    (face h y).e ⟨x, hx⟩ = h.emb (y.e ⟨x, hx⟩) := (rfl)

lemma e_prodLeft_mk (h : t.IsProd t₁ t₂) (y : t₁.Place) (x : ℕ) (hx : x < (prodLeft h y).k + 1) :
    (prodLeft h y).e ⟨x, hx⟩ = h.embLeft (y.e ⟨x, hx⟩) := (rfl)

lemma e_prodRight_mk (h : t.IsProd t₁ t₂) (y : t₂.Place) (x : ℕ)
    (hx : x < (prodRight h y).k + 1) :
    (prodRight h y).e ⟨x, hx⟩ = h.embRight (y.e ⟨x, hx⟩) := (rfl)

@[simp]
lemma triple_face (h : t.IsFace k t') (x : t'.Place) : (face h x).triple = x.triple :=
  triple_map ..

@[simp]
lemma triple_prodLeft (h : t.IsProd t₁ t₂) (x : t₁.Place) : (prodLeft h x).triple = x.triple :=
  triple_map ..

@[simp]
lemma triple_prodRight (h : t.IsProd t₁ t₂) (x : t₂.Place) :
    (prodRight h x).triple = x.triple :=
  triple_map ..

@[simp]
lemma a_p_face (h : t.IsFace k t') (x : t'.Place) : P.a (face h x).p = P.a x.p :=
  a_p_map ..

@[simp]
lemma a_q_face (h : t.IsFace k t') (x : t'.Place) : P.a (face h x).q = P.a x.q :=
  a_q_map ..

@[simp]
lemma gr_p_face (h : t.IsFace k t') (x : t'.Place) : P.gr (face h x).p = P.gr x.p :=
  gr_p_map ..

@[simp]
lemma gr_q_face (h : t.IsFace k t') (x : t'.Place) : P.gr (face h x).q = P.gr x.q :=
  gr_q_map ..

@[simp]
lemma a_p_prodLeft (h : t.IsProd t₁ t₂) (x : t₁.Place) : P.a (prodLeft h x).p = P.a x.p :=
  a_p_map ..

@[simp]
lemma a_q_prodLeft (h : t.IsProd t₁ t₂) (x : t₁.Place) : P.a (prodLeft h x).q = P.a x.q :=
  a_q_map ..

@[simp]
lemma gr_p_prodLeft (h : t.IsProd t₁ t₂) (x : t₁.Place) : P.gr (prodLeft h x).p = P.gr x.p :=
  gr_p_map ..

@[simp]
lemma gr_q_prodLeft (h : t.IsProd t₁ t₂) (x : t₁.Place) : P.gr (prodLeft h x).q = P.gr x.q :=
  gr_q_map ..

@[simp]
lemma a_p_prodRight (h : t.IsProd t₁ t₂) (x : t₂.Place) : P.a (prodRight h x).p = P.a x.p :=
  a_p_map ..

@[simp]
lemma a_q_prodRight (h : t.IsProd t₁ t₂) (x : t₂.Place) : P.a (prodRight h x).q = P.a x.q :=
  a_q_map ..

@[simp]
lemma gr_p_prodRight (h : t.IsProd t₁ t₂) (x : t₂.Place) : P.gr (prodRight h x).p = P.gr x.p :=
  gr_p_map ..

@[simp]
lemma gr_q_prodRight (h : t.IsProd t₁ t₂) (x : t₂.Place) : P.gr (prodRight h x).q = P.gr x.q :=
  gr_q_map ..

lemma face_injective (h : t.IsFace k t') : Function.Injective (face h) := map_injective ..

lemma prodLeft_injective (h : t.IsProd t₁ t₂) : Function.Injective (prodLeft h) :=
  map_injective ..

lemma prodRight_injective (h : t.IsProd t₁ t₂) : Function.Injective (prodRight h) :=
  map_injective ..

end Place

end Triple

namespace Stratum

variable {t : Triple P} (s : Stratum t)

/-- The place of the `i`-th factor of a stratum: the face `s.factorEmb i` of `t.σ`, with the
generators `s.p i.castSucc` and `s.p i.succ`. -/
@[expose] def place (i : Fin s.m) : t.Place where
  k := (s.a i.succ : ℕ) - s.a i.castSucc
  e := s.factorEmb i
  p := P.cast (by rw [factorEmb_zero]) (s.p i.castSucc)
  q := P.cast (by rw [factorEmb_last]) (s.p i.succ)
  lt hk := by simpa using (s.factor i).lt hk

@[simp]
lemma k_place (i : Fin s.m) : (s.place i).k = (s.a i.succ : ℕ) - s.a i.castSucc := (rfl)

@[simp]
lemma e_place (i : Fin s.m) : (s.place i).e = s.factorEmb i := (rfl)

lemma e_place_mk (i : Fin s.m) (x : ℕ) (hx : x < (s.place i).k + 1) :
    (s.place i).e ⟨x, hx⟩ = s.j ⟨s.a i.castSucc + x, by
      have := s.a_castSucc_le_succ i; have := (s.a i.succ).isLt; simp at hx; omega⟩ :=
  s.factorEmb_apply i ⟨x, hx⟩

lemma p_place_heq (i : Fin s.m) : (s.place i).p ≍ s.p i.castSucc := Generators.cast_heq ..

lemma q_place_heq (i : Fin s.m) : (s.place i).q ≍ s.p i.succ := Generators.cast_heq ..

@[simp]
lemma a_p_place (i : Fin s.m) : P.a (s.place i).p = P.a (s.p i.castSucc) := by
  dsimp only [place]; exact Generators.a_cast _ _

@[simp]
lemma a_q_place (i : Fin s.m) : P.a (s.place i).q = P.a (s.p i.succ) := by
  dsimp only [place]; exact Generators.a_cast _ _

@[simp]
lemma gr_p_place (i : Fin s.m) : P.gr (s.place i).p = P.gr (s.p i.castSucc) := by
  dsimp only [place]; exact Generators.gr_cast _ _

@[simp]
lemma gr_q_place (i : Fin s.m) : P.gr (s.place i).q = P.gr (s.p i.succ) := by
  dsimp only [place]; exact Generators.gr_cast _ _

/-- The triple at the place of the `i`-th factor of a stratum is that factor. -/
@[simp]
lemma triple_place (i : Fin s.m) : (s.place i).triple = s.factor i :=
  Triple.ext rfl HEq.rfl
    ((Triple.Place.p_triple_heq _).trans ((s.p_place_heq i).trans (s.p_factor_heq i).symm))
    ((Triple.Place.q_triple_heq _).trans ((s.q_place_heq i).trans (s.q_factor_heq i).symm))

/-- The first vertex of the place of the `i`-th factor, with its generator, is the `i`-th cut
pair. -/
lemma sigma_mk_place (i : Fin s.m) :
    (⟨(s.place i).e 0, (s.place i).p⟩ : Σ v : Fin (t.n + 1), P.P (vertex t.σ v)) =
      s.cut i.castSucc :=
  by rw [cut_def]; exact Sigma.ext (s.factorEmb_zero i) (s.p_place_heq i)

/-- The last vertex of the place of the `i`-th factor, with its generator, is the `(i + 1)`-th
cut pair. -/
lemma sigma_mk_place_last (i : Fin s.m) :
    (⟨(s.place i).e (Fin.last _), (s.place i).q⟩ : Σ v : Fin (t.n + 1), P.P (vertex t.σ v)) =
      s.cut i.succ :=
  by rw [cut_def]; exact Sigma.ext (s.factorEmb_last i) (s.q_place_heq i)

/-- Distinct factors of a stratum sit at distinct places of `t`, even where they are the same
triple: their first cut pairs differ (`Stratum.strictMono_toLex_cut`). -/
lemma place_injective : Function.Injective s.place := fun i i' h ↦
  Fin.castSucc_injective _ <| s.cut_injective <| by
    rw [← sigma_mk_place, ← sigma_mk_place, h]

/-! #### The places of the strata of faces and products -/

variable {t' t₁ t₂ : Triple P} {k : ℕ}

/-- The places of the factors of `s.face h` are those of `s`, carried into `t`. -/
lemma place_face (h : t.IsFace k t') (s : Stratum t') (i : Fin (s.face h).m) :
    (s.face h).place i = Triple.Place.face h (s.place (Fin.cast (s.m_face h) i)) := by
  refine Triple.Place.ext_of_triple (by simp [factor_face]) fun x _ _ ↦ ?_
  rw [Triple.Place.e_face_mk, e_place, e_place]
  exact factorEmb_face h s i x _ _

/-- The first places of `prod h s₁ s₂` are those of `s₁`, carried into `t`. -/
lemma place_prod_of_lt (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂)
    (i : Fin (prod h s₁ s₂).m) (hi : (i : ℕ) < s₁.m) :
    (prod h s₁ s₂).place i = Triple.Place.prodLeft h (s₁.place ⟨i, hi⟩) := by
  refine Triple.Place.ext_of_triple (by simp [factor_prod_of_lt h s₁ s₂ i hi]) fun x _ _ ↦ ?_
  rw [Triple.Place.e_prodLeft_mk, e_place, e_place]
  exact factorEmb_prod_of_lt h s₁ s₂ i hi x _ _

/-- The last places of `prod h s₁ s₂` are those of `s₂`, carried into `t`. -/
lemma place_prod_of_ge (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂)
    (i : Fin (prod h s₁ s₂).m) (hi : s₁.m ≤ (i : ℕ)) :
    (prod h s₁ s₂).place i = Triple.Place.prodRight h
      (s₂.place ⟨i - s₁.m, by have := i.isLt; simp at this; omega⟩) := by
  refine Triple.Place.ext_of_triple (by simp [factor_prod_of_ge h s₁ s₂ i hi]) fun x _ _ ↦ ?_
  rw [Triple.Place.e_prodRight_mk, e_place, e_place]
  exact factorEmb_prod_of_ge h s₁ s₂ i hi x _ _

/-- The places of the factors of `prod h s₁ s₂` are those of `s₁` followed by those of `s₂`,
carried into `t`. -/
lemma place_prod (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂) :
    (prod h s₁ s₂).place ∘ Fin.cast (m_prod h s₁ s₂).symm =
      Fin.append (Triple.Place.prodLeft h ∘ s₁.place)
        (Triple.Place.prodRight h ∘ s₂.place) := by
  funext i
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · rw [Fin.append_left, Function.comp_apply, Function.comp_apply,
      place_prod_of_lt h s₁ s₂ _ (by simp)]
    exact congrArg _ (congrArg s₁.place (Fin.ext (by simp)))
  · rw [Fin.append_right, Function.comp_apply, Function.comp_apply,
      place_prod_of_ge h s₁ s₂ _ (by simp)]
    congr 2
    ext; simp

/-! #### The places above a stratum -/

/-- The places above a stratum `s`: the places of the factors of the strata `s' ≥ s`. -/
def placesAbove (s : Stratum t) : Set t.Place := {x | ∃ s', s ≤ s' ∧ ∃ i, s'.place i = x}

/-- A place lies above `s` when it is the place of a factor of a stratum `s' ≥ s`. -/
lemma mem_placesAbove_iff {s : Stratum t} {x : t.Place} :
    x ∈ s.placesAbove ↔ ∃ s', s ≤ s' ∧ ∃ i, s'.place i = x := Iff.rfl

/-- The places of the factors of a stratum `s' ≥ s` lie above `s`. -/
lemma place_mem_placesAbove {s s' : Stratum t} (h : s ≤ s') (i : Fin s'.m) :
    s'.place i ∈ s.placesAbove :=
  mem_placesAbove_iff.2 ⟨s', h, i, rfl⟩

/-- The places above a stratum shrink as the stratum goes up: `s ≤ s'` gives
`s'.placesAbove ⊆ s.placesAbove`. -/
lemma placesAbove_anti : Antitone (placesAbove : Stratum t → Set t.Place) :=
  fun _ _ h _ hx ↦
    have ⟨s'', h', i, hx⟩ := mem_placesAbove_iff.1 hx
    mem_placesAbove_iff.2 ⟨s'', h.trans h', i, hx⟩

/-- The only place above the top stratum is the place of its one factor, which is `t` itself
(`Stratum.factor_top`). -/
lemma placesAbove_top : (top t).placesAbove = {(top t).place ⟨0, by simp⟩} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ place_mem_placesAbove le_rfl _⟩
  obtain ⟨s', h, i, hx⟩ := mem_placesAbove_iff.1 hx
  obtain rfl := Stratum.top_le_iff.1 h
  rw [← hx, Set.mem_singleton_iff]
  exact congrArg _ (Fin.ext (by have := i.isLt; simp at this; simp [this]))

/-- The first vertex of a place above `s`, with its generator, is a cut pair of `s`. -/
lemma sigma_mk_mem_cuts_of_mem_placesAbove {s : Stratum t} {x : t.Place}
    (hx : x ∈ s.placesAbove) :
    (⟨x.e 0, x.p⟩ : Σ v : Fin (t.n + 1), P.P (vertex t.σ v)) ∈ s.cuts := by
  obtain ⟨s', h, i, rfl⟩ := mem_placesAbove_iff.1 hx
  exact cuts_subset_of_le h <| s'.mem_cuts.2 ⟨i.castSucc, (s'.sigma_mk_place i).symm⟩

/-- The last vertex of a place above `s`, with its generator, is a cut pair of `s`. -/
lemma sigma_mk_last_mem_cuts_of_mem_placesAbove {s : Stratum t} {x : t.Place}
    (hx : x ∈ s.placesAbove) :
    (⟨x.e (Fin.last _), x.q⟩ : Σ v : Fin (t.n + 1), P.P (vertex t.σ v)) ∈ s.cuts := by
  obtain ⟨s', h, i, rfl⟩ := mem_placesAbove_iff.1 hx
  exact cuts_subset_of_le h <| s'.mem_cuts.2 ⟨i.succ, (s'.sigma_mk_place_last i).symm⟩

/-- There are finitely many places above a stratum `s`: such a place is given by its face, an
order embedding into the finite type `Fin (t.n + 1)`, and its two ends, which are among the
finitely many cut pairs of `s`. -/
theorem finite_placesAbove (s : Stratum t) : s.placesAbove.Finite := by
  have := (s.cuts_def ▸ Set.finite_range s.cut : s.cuts.Finite).to_subtype
  let F (x : s.placesAbove) : Set (Fin (t.n + 1)) × s.cuts × s.cuts :=
    (Set.range x.val.e, ⟨_, sigma_mk_mem_cuts_of_mem_placesAbove x.property⟩,
      ⟨_, sigma_mk_last_mem_cuts_of_mem_placesAbove x.property⟩)
  refine Set.finite_coe_iff.1 (Finite.of_injective F fun x y h ↦ Subtype.ext ?_)
  simp only [F, Prod.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨he, hp, hq⟩ := h
  obtain ⟨hk, he⟩ := Fin.exists_eq_cast_of_strictMono_of_range_eq x.val.e.strictMono
    y.val.e.strictMono he
  exact Triple.Place.ext_of_ends (by simpa using hk) (fun i _ _ ↦ he _) hp hq

/-! #### The places above the strata of faces and products -/

/-- A face map carries the places above a stratum `s` of its source to places above
`s.face h`. -/
lemma mapsTo_face_placesAbove (h : t.IsFace k t') (s : Stratum t') :
    Set.MapsTo (Triple.Place.face h) s.placesAbove (s.face h).placesAbove := by
  rintro _ ⟨s', hs, i, rfl⟩
  have := place_mem_placesAbove (face_mono h hs) (Fin.cast (s'.m_face h).symm i)
  rwa [place_face, Fin.cast_cast, Fin.cast_eq_self] at this

/-- A product map carries the places above a stratum `s₁` of its first source to places above
`prod h s₁ s₂`. -/
lemma mapsTo_prodLeft_placesAbove (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂) :
    Set.MapsTo (Triple.Place.prodLeft h) s₁.placesAbove (prod h s₁ s₂).placesAbove := by
  rintro _ ⟨s', hs, i, rfl⟩
  have := place_mem_placesAbove (prod_le_prod h hs (le_refl s₂))
    ⟨i, by rw [m_prod]; exact Nat.lt_add_right _ i.isLt⟩
  rwa [place_prod_of_lt h s' s₂ _ i.isLt] at this

/-- A product map carries the places above a stratum `s₂` of its second source to places above
`prod h s₁ s₂`. -/
lemma mapsTo_prodRight_placesAbove (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂) :
    Set.MapsTo (Triple.Place.prodRight h) s₂.placesAbove (prod h s₁ s₂).placesAbove := by
  rintro _ ⟨s', hs, i, rfl⟩
  have := place_mem_placesAbove (prod_le_prod h (le_refl s₁) hs)
    ⟨s₁.m + i, by rw [m_prod]; exact Nat.add_lt_add_left i.isLt _⟩
  rw [place_prod_of_ge h s₁ s' _ (Nat.le_add_right _ _)] at this
  convert this using 3
  ext; simp

/-- A place above a stratum of the first source of a product map and a place above a stratum of
its second source are different places of `t`: both are places of factors of one product
stratum, the first of a factor from the first source and the second of one from the second. -/
lemma prodLeft_ne_prodRight (h : t.IsProd t₁ t₂) {s₁ : Stratum t₁} {s₂ : Stratum t₂}
    {x : t₁.Place} {y : t₂.Place} (hx : x ∈ s₁.placesAbove) (hy : y ∈ s₂.placesAbove) :
    Triple.Place.prodLeft h x ≠ Triple.Place.prodRight h y := by
  obtain ⟨s₁', -, i, rfl⟩ := mem_placesAbove_iff.1 hx
  obtain ⟨s₂', -, j, rfl⟩ := mem_placesAbove_iff.1 hy
  intro hij
  have hl := place_prod_of_lt h s₁' s₂' ⟨i, by rw [m_prod]; exact Nat.lt_add_right _ i.isLt⟩
    i.isLt
  have hr := place_prod_of_ge h s₁' s₂'
    ⟨s₁'.m + j, by rw [m_prod]; exact Nat.add_lt_add_left j.isLt _⟩ (Nat.le_add_right _ _)
  have := congrArg Fin.val <| (prod h s₁' s₂').place_injective <| hl.trans <| hij.trans <|
    (congrArg _ (congrArg s₂'.place (Fin.ext (by simp)))).trans hr.symm
  have := i.isLt
  simp only at *
  omega

/-! #### The index sets of the atlases -/

universe w

variable (Abar : Triple P → Type w)

/-- The index set over a stratum `s` of the atlases on a flow category diagram: the pairs of a
place above `s` and an index of `Abar` at the triple of that place. -/
abbrev atlasIndex (s : Stratum t) := Σ x : s.placesAbove, Abar x.val.triple

/-- The index set over a stratum is finite when `Abar` is finite at every triple, since there are
finitely many places above the stratum (`Stratum.finite_placesAbove`). -/
instance [∀ t, Finite (Abar t)] (s : Stratum t) : Finite (atlasIndex Abar s) := by
  have := (finite_placesAbove s).to_subtype
  infer_instance

namespace atlasIndex

universe w' v' u'

variable {Abar} {s s' s'' : Stratum t} {Z' : SemiSSet.{u'}} {P' : Generators.{v', u'} Z'}
  {Abar' : Triple P' → Type w'} {F : Triple P → Triple P'}

/-- The place of an index over `s`, a place above `s`. -/
def place (a : atlasIndex Abar s) : t.Place := a.fst.val

lemma place_def (a : atlasIndex Abar s) : a.place = a.fst.val := (rfl)

@[simp]
lemma place_mk (x : s.placesAbove) (i : Abar x.val.triple) :
    place (⟨x, i⟩ : atlasIndex Abar s) = x.val := (rfl)

lemma place_mem_placesAbove (a : atlasIndex Abar s) : a.place ∈ s.placesAbove := a.fst.property

/-- An index over `s` is determined by its place and its index of `Abar`. -/
@[ext]
protected lemma ext {a b : atlasIndex Abar s} (h : a.place = b.place) (h' : a.snd ≍ b.snd) :
    a = b :=
  Sigma.ext (Subtype.ext h) h'

/-- Indices over strata of equal triples agree when the strata do and the indices have the same
places and the same indices of `Abar`. -/
lemma heq_of_stratum_heq {t t' : Triple P} (ht : t = t') {s : Stratum t} {s' : Stratum t'}
    (hs : s ≍ s') {x : atlasIndex Abar s} {y : atlasIndex Abar s'} (hp : x.place ≍ y.place)
    (hsnd : x.snd ≍ y.snd) : x ≍ y := by
  subst ht
  obtain rfl := eq_of_heq hs
  exact heq_of_eq (atlasIndex.ext (eq_of_heq hp) hsnd)

/-! #### Relabelling indices along a map of places -/

section relabel

/-- For a map of triples `F`, an injective map `φ` of the places of `t` to those of `t'` that
sends each place `x` to one with triple `F x.triple` and carries the places above `s` to places
above `u`, and embeddings `eA T : Abar T ↪ Abar' (F T)`, the embedding of the index set over `s`
for `Abar` into that over `u` for `Abar'`: a place `x` goes to `φ x`, and its index of `Abar` is
mapped by `eA` at the triple of `x`. -/
def relabel {t' : Triple P'} {s : Stratum t} {u : Stratum t'} (φ : t.Place → t'.Place)
    (hφ : Function.Injective φ) (hs : Set.MapsTo φ s.placesAbove u.placesAbove)
    (hF : ∀ x, (φ x).triple = F x.triple) (eA : ∀ T, Abar T ↪ Abar' (F T)) :
    atlasIndex Abar s ↪ atlasIndex Abar' u :=
  .sigmaMap (Function.Embedding.subtypeMap ⟨φ, hφ⟩ hs) fun x ↦
    (eA x.val.triple).trans (Equiv.cast (congrArg Abar' (hF x.val).symm)).toEmbedding

variable {t' : Triple P'} {φ : t.Place → t'.Place} {hφ : Function.Injective φ}
  {hF : ∀ x, (φ x).triple = F x.triple} {eA : ∀ T, Abar T ↪ Abar' (F T)}

@[simp]
lemma place_relabel {s : Stratum t} {u : Stratum t'}
    (hs : Set.MapsTo φ s.placesAbove u.placesAbove) (a : atlasIndex Abar s) :
    (relabel φ hφ hs hF eA a).place = φ a.place := (rfl)

/-- The index of `Abar'` of a relabelled index is the image under `eA` of its index of
`Abar`. -/
lemma snd_relabel_heq {s : Stratum t} {u : Stratum t'}
    (hs : Set.MapsTo φ s.placesAbove u.placesAbove) (a : atlasIndex Abar s) :
    (relabel φ hφ hs hF eA a).snd ≍ eA _ a.snd :=
  cast_heq _ _

/-- Indices with places of the same triple and the same index of `Abar`, relabelled along two
maps of places for the same `F` and `eA`, have the same index of `Abar'`. -/
lemma snd_relabel_heq_snd_relabel {t₀ : Triple P} {t₀' : Triple P'} {φ₀ : t₀.Place → t₀'.Place}
    {hφ₀ : Function.Injective φ₀} {hF₀ : ∀ x, (φ₀ x).triple = F x.triple} {s : Stratum t}
    {u : Stratum t'} {s₀ : Stratum t₀} {u₀ : Stratum t₀'}
    (hs : Set.MapsTo φ s.placesAbove u.placesAbove)
    (hs₀ : Set.MapsTo φ₀ s₀.placesAbove u₀.placesAbove) {a : atlasIndex Abar s}
    {b : atlasIndex Abar s₀} (hT : a.place.triple = b.place.triple) (hsnd : a.snd ≍ b.snd) :
    (relabel φ hφ hs hF eA a).snd ≍ (relabel φ₀ hφ₀ hs₀ hF₀ eA b).snd :=
  (snd_relabel_heq hs a).trans ((congr_arg₂_heq (fun T (z : Abar T) ↦ eA T z) hT hsnd).trans
    (snd_relabel_heq hs₀ b).symm)

/-- Relabelling an index along maps of places `φ` and `φ''` that agree at every place, with
embeddings `eA` and `eA''` that agree at every index, into strata `u ≍ u''` over equal triples,
gives the same index. -/
lemma relabel_heq_relabel {t'' : Triple P'} {F'' : Triple P → Triple P'}
    {φ'' : t.Place → t''.Place} {hφ'' : Function.Injective φ''}
    {hF'' : ∀ x, (φ'' x).triple = F'' x.triple} {eA'' : ∀ T, Abar T ↪ Abar' (F'' T)}
    {s : Stratum t} {u : Stratum t'} {u'' : Stratum t''} (ht : t' = t'') (hu : u ≍ u'')
    (hφφ : ∀ x, φ x ≍ φ'' x) (heA : ∀ T (z : Abar T), eA T z ≍ eA'' T z)
    (hs : Set.MapsTo φ s.placesAbove u.placesAbove)
    (hs'' : Set.MapsTo φ'' s.placesAbove u''.placesAbove) (a : atlasIndex Abar s) :
    relabel φ hφ hs hF eA a ≍ relabel φ'' hφ'' hs'' hF'' eA'' a :=
  heq_of_stratum_heq ht hu (by rw [place_relabel, place_relabel]; exact hφφ _)
    ((snd_relabel_heq hs a).trans ((heA _ _).trans (snd_relabel_heq hs'' a).symm))

/-- Relabelling along the identity of places, with the identity embeddings, is the identity. -/
@[simp]
lemma relabel_id {s : Stratum t} (hs : Set.MapsTo id s.placesAbove s.placesAbove) :
    relabel (F := id) id Function.injective_id hs (fun _ ↦ rfl)
      (fun T ↦ .refl (Abar T)) = .refl _ := by
  ext a : 1
  rw [Function.Embedding.refl_apply]
  exact atlasIndex.ext (place_relabel ..) ((snd_relabel_heq ..).trans
    (heq_of_eq (Function.Embedding.refl_apply ..)))

section relabel_relabel

universe w'' v'' u''

variable {Z'' : SemiSSet.{u''}} {P'' : Generators.{v'', u''} Z''}
  {Abar'' : Triple P'' → Type w''} {F' : Triple P' → Triple P''} {t'' : Triple P''}
  {φ' : t'.Place → t''.Place} {hφ' : Function.Injective φ'}
  {hF' : ∀ x, (φ' x).triple = F' x.triple} {eA' : ∀ T, Abar' T ↪ Abar'' (F' T)}

/-- Relabelling twice is relabelling along the composite of the maps of places, with the
composites of the embeddings. -/
@[simp]
lemma relabel_relabel {s : Stratum t} {u : Stratum t'} {v : Stratum t''}
    (hs : Set.MapsTo φ s.placesAbove u.placesAbove)
    (hu : Set.MapsTo φ' u.placesAbove v.placesAbove) (a : atlasIndex Abar s) :
    relabel φ' hφ' hu hF' eA' (relabel φ hφ hs hF eA a) =
      relabel (F := F' ∘ F) (φ' ∘ φ) (hφ'.comp hφ) (hu.comp hs)
        (fun x ↦ (hF' (φ x)).trans (congrArg F' (hF x))) (fun T ↦ (eA T).trans (eA' (F T)))
        a :=
  atlasIndex.ext (by rw [place_relabel, place_relabel, place_relabel, Function.comp_apply])
    ((snd_relabel_heq hu _).trans
      ((congr_arg₂_heq (fun T (z : Abar' T) ↦ eA' T z)
        ((congrArg Triple.Place.triple (place_relabel hs a)).trans (hF _))
        (snd_relabel_heq hs a)).trans
        (snd_relabel_heq (eA := fun T ↦ (eA T).trans (eA' (F T))) (hu.comp hs) a).symm))

end relabel_relabel

end relabel

/-! #### The inclusion for a larger stratum -/

variable (Abar) in
/-- For strata `s ≤ s'`, the index set over `s'` is a part of that over `s`, since the places
above `s'` lie above `s` (`Stratum.placesAbove_anti`). -/
def inclusion (hst : s ≤ s') : atlasIndex Abar s' ↪ atlasIndex Abar s :=
  relabel (F := id) id Function.injective_id (placesAbove_anti hst) (fun _ ↦ rfl)
    fun T ↦ .refl (Abar T)

lemma inclusion_def (hst : s ≤ s') : inclusion Abar hst =
    relabel (F := id) id Function.injective_id (placesAbove_anti hst) (fun _ ↦ rfl)
      (fun T ↦ .refl (Abar T)) := (rfl)

@[simp]
lemma place_inclusion (hst : s ≤ s') (a : atlasIndex Abar s') :
    (inclusion Abar hst a).place = a.place := (rfl)

@[simp]
lemma snd_inclusion (hst : s ≤ s') (a : atlasIndex Abar s') :
    (inclusion Abar hst a).snd = cast (by simp only [← place_def, place_inclusion]) a.snd :=
      (rfl)

@[simp]
lemma inclusion_refl : inclusion Abar (le_refl s) = .refl _ :=
  relabel_id (Set.mapsTo_id _)

@[simp]
lemma inclusion_inclusion (hst : s ≤ s') (hst' : s' ≤ s'') (a : atlasIndex Abar s'') :
    inclusion Abar hst (inclusion Abar hst' a) = inclusion Abar (hst.trans hst') a :=
  relabel_relabel _ _ a

lemma inclusion_trans (hst : s ≤ s') (hst' : s' ≤ s'') :
    (inclusion Abar hst').trans (inclusion Abar hst) = inclusion Abar (hst.trans hst') :=
  DFunLike.ext _ _ (inclusion_inclusion hst hst')

section relabel

variable {t' : Triple P'} {φ : t.Place → t'.Place} {hφ : Function.Injective φ}
  {hF : ∀ x, (φ x).triple = F x.triple} {eA : ∀ T, Abar T ↪ Abar' (F T)}

/-- Relabelling indices commutes with the inclusions for larger strata. -/
lemma relabel_inclusion {s₀ s : Stratum t} {u₀ u : Stratum t'}
    (hs₀ : Set.MapsTo φ s₀.placesAbove u₀.placesAbove)
    (hs : Set.MapsTo φ s.placesAbove u.placesAbove) (h : s₀ ≤ s) (h' : u₀ ≤ u)
    (a : atlasIndex Abar s) :
    relabel φ hφ hs₀ hF eA (inclusion Abar h a) =
      inclusion Abar' h' (relabel φ hφ hs hF eA a) :=
  atlasIndex.ext (by rw [place_relabel, place_inclusion, place_inclusion, place_relabel])
    ((snd_relabel_heq_snd_relabel hs₀ hs (by rw [place_inclusion])
      ((heq_of_eq (snd_inclusion ..)).trans (cast_heq _ _))).trans
      ((heq_of_eq (snd_inclusion ..)).trans (cast_heq _ _)).symm)

end relabel

/-! #### The inclusion along an embedding of simplices -/

section map

variable {t' : Triple P} (f : Fin (t'.n + 1) ↪o Fin (t.n + 1))
  (hf : SemiSSet.face t.σ f = t'.σ) {s s' : Stratum t'} {u u' : Stratum t}

variable (Abar) in
/-- For an embedding `f` of the vertices of `t'.σ` into those of `t.σ` with `face t.σ f = t'.σ`,
and strata `s` of `t'` and `u` of `t` such that `Triple.Place.map f hf` carries the places above
`s` to places above `u`, the index set over `s` is a part of that over `u`: a place is carried
along `f` (`Triple.Place.map`), and keeps its triple (`Triple.Place.triple_map`). -/
def map (hs : Set.MapsTo (Triple.Place.map f hf) s.placesAbove u.placesAbove) :
    atlasIndex Abar s ↪ atlasIndex Abar u :=
  relabel (F := id) (Triple.Place.map f hf) (Triple.Place.map_injective f hf) hs
    (Triple.Place.triple_map f hf) fun T ↦ .refl (Abar T)

variable (hs : Set.MapsTo (Triple.Place.map f hf) s.placesAbove u.placesAbove)

lemma map_def : map Abar f hf hs =
    relabel (F := id) (Triple.Place.map f hf) (Triple.Place.map_injective f hf) hs
      (Triple.Place.triple_map f hf) (fun T ↦ .refl (Abar T)) := (rfl)

@[simp]
lemma place_map (a : atlasIndex Abar s) :
    (map Abar f hf hs a).place = Triple.Place.map f hf a.place := (rfl)

@[simp]
lemma snd_map (a : atlasIndex Abar s) :
    (map Abar f hf hs a).snd =
      cast (by simp only [← place_def, place_map, Triple.Place.triple_map]) a.snd := (rfl)

/-- The inclusion along an embedding of simplices commutes with the inclusions for larger
strata. -/
lemma map_inclusion (hs' : Set.MapsTo (Triple.Place.map f hf) s'.placesAbove u'.placesAbove)
    (hss' : s ≤ s') (huu' : u ≤ u') (a : atlasIndex Abar s') :
    map Abar f hf hs (inclusion Abar hss' a) = inclusion Abar huu' (map Abar f hf hs' a) :=
  relabel_inclusion ..

end map

/-! #### The inclusion along a face map -/

variable {t' t₁ t₂ : Triple P} {k : ℕ}

variable (Abar) in
/-- The index set over a stratum `s` of the source of a face map `h` is a part of that over
`s.face h`: a place above `s` is carried into `t` along `h`, and keeps its triple. -/
def faceInclusion (h : t.IsFace k t') (s : Stratum t') :
    atlasIndex Abar s ↪ atlasIndex Abar (s.face h) :=
  map Abar h.emb h.face_emb (mapsTo_face_placesAbove h s)

lemma faceInclusion_def (h : t.IsFace k t') (s : Stratum t') :
    faceInclusion Abar h s = map Abar h.emb h.face_emb (mapsTo_face_placesAbove h s) := (rfl)

@[simp]
lemma place_faceInclusion (h : t.IsFace k t') (s : Stratum t') (a : atlasIndex Abar s) :
    (faceInclusion Abar h s a).place = Triple.Place.face h a.place := (rfl)

@[simp]
lemma snd_faceInclusion (h : t.IsFace k t') (s : Stratum t') (a : atlasIndex Abar s) :
    (faceInclusion Abar h s a).snd =
      cast (by simp only [← place_def, place_faceInclusion, Triple.Place.triple_face]) a.snd :=
        (rfl)

/-- The inclusion along a face map commutes with the inclusions for larger strata. -/
lemma faceInclusion_inclusion (h : t.IsFace k t') {s s' : Stratum t'} (hst : s ≤ s')
    (a : atlasIndex Abar s') :
    faceInclusion Abar h s (inclusion Abar hst a) =
      inclusion Abar (face_mono h hst) (faceInclusion Abar h s' a) :=
  map_inclusion ..

/-! #### The inclusion along a product map -/

variable (Abar) in
/-- The index set over a stratum `s₁` of the first source of a product map `h` is a part of that
over `prod h s₁ s₂`. -/
def prodLeft (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂) :
    atlasIndex Abar s₁ ↪ atlasIndex Abar (prod h s₁ s₂) :=
  map Abar h.embLeft h.face_embLeft (mapsTo_prodLeft_placesAbove h s₁ s₂)

variable (Abar) in
/-- The index set over a stratum `s₂` of the second source of a product map `h` is a part of
that over `prod h s₁ s₂`. -/
def prodRight (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂) :
    atlasIndex Abar s₂ ↪ atlasIndex Abar (prod h s₁ s₂) :=
  map Abar h.embRight h.face_embRight (mapsTo_prodRight_placesAbove h s₁ s₂)

section prod

variable (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂)

lemma prodLeft_def : prodLeft Abar h s₁ s₂ =
    map Abar h.embLeft h.face_embLeft (mapsTo_prodLeft_placesAbove h s₁ s₂) :=
  (rfl)

lemma prodRight_def : prodRight Abar h s₁ s₂ =
    map Abar h.embRight h.face_embRight (mapsTo_prodRight_placesAbove h s₁ s₂) :=
  (rfl)

@[simp]
lemma place_prodLeft (a : atlasIndex Abar s₁) :
    (prodLeft Abar h s₁ s₂ a).place = Triple.Place.prodLeft h a.place := (rfl)

@[simp]
lemma snd_prodLeft (a : atlasIndex Abar s₁) :
    (prodLeft Abar h s₁ s₂ a).snd =
      cast (by simp only [← place_def, place_prodLeft, Triple.Place.triple_prodLeft]) a.snd :=
        (rfl)

@[simp]
lemma place_prodRight (a : atlasIndex Abar s₂) :
    (prodRight Abar h s₁ s₂ a).place = Triple.Place.prodRight h a.place := (rfl)

@[simp]
lemma snd_prodRight (a : atlasIndex Abar s₂) :
    (prodRight Abar h s₁ s₂ a).snd =
      cast (by simp only [← place_def, place_prodRight, Triple.Place.triple_prodRight]) a.snd :=
        (rfl)

/-- An index from the first source and one from the second have different places
(`Stratum.prodLeft_ne_prodRight`). -/
lemma prodLeft_ne_prodRight (a : atlasIndex Abar s₁) (b : atlasIndex Abar s₂) :
    prodLeft Abar h s₁ s₂ a ≠ prodRight Abar h s₁ s₂ b := fun hab ↦
  Stratum.prodLeft_ne_prodRight h a.place_mem_placesAbove b.place_mem_placesAbove <| by
    rw [← place_prodLeft, hab, place_prodRight]

variable (Abar) in
/-- The index sets over strata `s₁` and `s₂` of the two sources of a product map `h` are disjoint
parts of that over `prod h s₁ s₂`: the map is `Sum.elim` of `atlasIndex.prodLeft` and
`atlasIndex.prodRight`, injective by `atlasIndex.prodLeft_ne_prodRight`. -/
def prodInclusion : atlasIndex Abar s₁ ⊕ atlasIndex Abar s₂ ↪ atlasIndex Abar (prod h s₁ s₂) :=
  ⟨Sum.elim (prodLeft Abar h s₁ s₂) (prodRight Abar h s₁ s₂),
    (prodLeft Abar h s₁ s₂).injective.sumElim (prodRight Abar h s₁ s₂).injective
      (prodLeft_ne_prodRight h s₁ s₂)⟩

lemma prodInclusion_apply (a : atlasIndex Abar s₁ ⊕ atlasIndex Abar s₂) :
    prodInclusion Abar h s₁ s₂ a = Sum.elim (prodLeft Abar h s₁ s₂) (prodRight Abar h s₁ s₂) a :=
  (rfl)

@[simp]
lemma prodInclusion_inl (a : atlasIndex Abar s₁) :
    prodInclusion Abar h s₁ s₂ (.inl a) = prodLeft Abar h s₁ s₂ a := (rfl)

@[simp]
lemma prodInclusion_inr (a : atlasIndex Abar s₂) :
    prodInclusion Abar h s₁ s₂ (.inr a) = prodRight Abar h s₁ s₂ a := (rfl)

end prod

/-- The inclusion along a product map commutes with the inclusions for larger strata. -/
lemma prodInclusion_inclusion (h : t.IsProd t₁ t₂) {s₁ s₁' : Stratum t₁} {s₂ s₂' : Stratum t₂}
    (hs₁ : s₁ ≤ s₁') (hs₂ : s₂ ≤ s₂') (a : atlasIndex Abar s₁' ⊕ atlasIndex Abar s₂') :
    prodInclusion Abar h s₁ s₂ (Sum.map (inclusion Abar hs₁) (inclusion Abar hs₂) a) =
      inclusion Abar (prod_le_prod h hs₁ hs₂) (prodInclusion Abar h s₁' s₂' a) := by
  rcases a with a | a
  · exact map_inclusion ..
  · exact map_inclusion ..

/-! #### Relabelling and the inclusions along embeddings of simplices -/

section relabel

variable {t' : Triple P'} {φ : t.Place → t'.Place} {hφ : Function.Injective φ}
  {hF : ∀ x, (φ x).triple = F x.triple} {eA : ∀ T, Abar T ↪ Abar' (F T)}

variable {t₀ : Triple P} {t₀' : Triple P'} {φ₀ : t₀.Place → t₀'.Place}
  {hφ₀ : Function.Injective φ₀} {hF₀ : ∀ x, (φ₀ x).triple = F x.triple}

/-- Relabelling indices commutes with the inclusions along embeddings `g` and `g'` of simplices
when the maps of places do: `φ (Triple.Place.map g hg x) = Triple.Place.map g' hg' (φ₀ x)`. -/
lemma relabel_map {g : Fin (t₀.n + 1) ↪o Fin (t.n + 1)} {hg : SemiSSet.face t.σ g = t₀.σ}
    {g' : Fin (t₀'.n + 1) ↪o Fin (t'.n + 1)} {hg' : SemiSSet.face t'.σ g' = t₀'.σ}
    (hφg : ∀ x, φ (Triple.Place.map g hg x) = Triple.Place.map g' hg' (φ₀ x))
    {s₀ : Stratum t₀} {u₀ : Stratum t₀'} {s : Stratum t} {u : Stratum t'}
    (hs₀ : Set.MapsTo φ₀ s₀.placesAbove u₀.placesAbove)
    (hgs : Set.MapsTo (Triple.Place.map g hg) s₀.placesAbove s.placesAbove)
    (hs : Set.MapsTo φ s.placesAbove u.placesAbove)
    (hgu : Set.MapsTo (Triple.Place.map g' hg') u₀.placesAbove u.placesAbove)
    (a : atlasIndex Abar s₀) :
    relabel φ hφ hs hF eA (map Abar g hg hgs a) =
      map Abar' g' hg' hgu (relabel φ₀ hφ₀ hs₀ hF₀ eA a) :=
  atlasIndex.ext (by rw [place_relabel, place_map, place_map, place_relabel, hφg])
    ((snd_relabel_heq_snd_relabel hs hs₀ (by rw [place_map, Triple.Place.triple_map])
      ((heq_of_eq (snd_map ..)).trans (cast_heq _ _))).trans
      ((heq_of_eq (snd_map ..)).trans (cast_heq _ _)).symm)

variable {k : ℕ}

/-- Relabelling indices commutes with the inclusions along face maps `hf` and `hf'` when the
maps of places do, the target `u` of the relabelling over `s₀.face hf` being `u₀.face hf'`. -/
lemma relabel_faceInclusion {hf : t.IsFace k t₀} {hf' : t'.IsFace k t₀'}
    (hφf : ∀ x, φ (Triple.Place.face hf x) = Triple.Place.face hf' (φ₀ x)) {s₀ : Stratum t₀}
    {u₀ : Stratum t₀'} {u : Stratum t'} (hs₀ : Set.MapsTo φ₀ s₀.placesAbove u₀.placesAbove)
    (hs : Set.MapsTo φ (s₀.face hf).placesAbove u.placesAbove) (hu : u = u₀.face hf')
    (a : atlasIndex Abar s₀) :
    relabel φ hφ hs hF eA (faceInclusion Abar hf s₀ a) ≍
      faceInclusion Abar' hf' u₀ (relabel φ₀ hφ₀ hs₀ hF₀ eA a) := by
  subst hu
  rw [faceInclusion_def, faceInclusion_def]
  simp only [Triple.Place.face_def] at hφf
  exact heq_of_eq (relabel_map hφf ..)

variable {t₁ t₂ : Triple P} {t₁' t₂' : Triple P'} {φ₁ : t₁.Place → t₁'.Place}
  {hφ₁ : Function.Injective φ₁} {hF₁ : ∀ x, (φ₁ x).triple = F x.triple}
  {φ₂ : t₂.Place → t₂'.Place} {hφ₂ : Function.Injective φ₂}
  {hF₂ : ∀ x, (φ₂ x).triple = F x.triple}

/-- Relabelling indices commutes with the inclusions along product maps `hp` and `hp'` when the
maps of places do, the target `u` of the relabelling over `prod hp s₁ s₂` being
`prod hp' u₁ u₂`. -/
lemma relabel_prodInclusion {hp : t.IsProd t₁ t₂} {hp' : t'.IsProd t₁' t₂'}
    (hφl : ∀ x, φ (Triple.Place.prodLeft hp x) = Triple.Place.prodLeft hp' (φ₁ x))
    (hφr : ∀ x, φ (Triple.Place.prodRight hp x) = Triple.Place.prodRight hp' (φ₂ x))
    {s₁ : Stratum t₁} {s₂ : Stratum t₂} {u₁ : Stratum t₁'} {u₂ : Stratum t₂'} {u : Stratum t'}
    (hs₁ : Set.MapsTo φ₁ s₁.placesAbove u₁.placesAbove)
    (hs₂ : Set.MapsTo φ₂ s₂.placesAbove u₂.placesAbove)
    (hs : Set.MapsTo φ (prod hp s₁ s₂).placesAbove u.placesAbove) (hu : u = prod hp' u₁ u₂)
    (a : atlasIndex Abar s₁ ⊕ atlasIndex Abar s₂) :
    relabel φ hφ hs hF eA (prodInclusion Abar hp s₁ s₂ a) ≍
      prodInclusion Abar' hp' u₁ u₂
        (Sum.map (relabel φ₁ hφ₁ hs₁ hF₁ eA) (relabel φ₂ hφ₂ hs₂ hF₂ eA) a) := by
  subst hu
  simp only [Triple.Place.prodLeft_def] at hφl
  simp only [Triple.Place.prodRight_def] at hφr
  rcases a with a | a
  · rw [prodInclusion_inl, Sum.map_inl, prodInclusion_inl, prodLeft_def, prodLeft_def]
    exact heq_of_eq (relabel_map hφl ..)
  · rw [prodInclusion_inr, Sum.map_inr, prodInclusion_inr, prodRight_def, prodRight_def]
    exact heq_of_eq (relabel_map hφr ..)

end relabel

/-! #### The index sets of sub-families -/

section restrict

variable (Abar) (B : ∀ T, Set (Abar T))

/-- For sub-families `B T ⊆ Abar T`, the index set over `s` for `B` is a part of that for `Abar`:
the relabelling along the identity of places and the inclusions `B T ↪ Abar T`. -/
def restrict (s : Stratum t) : atlasIndex (fun T ↦ B T) s ↪ atlasIndex Abar s :=
  relabel (F := id) id Function.injective_id (Set.mapsTo_id _) (fun _ ↦ rfl)
    fun _ ↦ Function.Embedding.subtype _

lemma restrict_def (s : Stratum t) : restrict Abar B s =
    relabel (F := id) id Function.injective_id (Set.mapsTo_id _) (fun _ ↦ rfl)
      (fun _ ↦ Function.Embedding.subtype _) := (rfl)

variable {Abar B}

@[simp]
lemma place_restrict (s : Stratum t) (a : atlasIndex (fun T ↦ B T) s) :
    (restrict Abar B s a).place = a.place := (rfl)

@[simp]
lemma snd_restrict (s : Stratum t) (a : atlasIndex (fun T ↦ B T) s) :
    (restrict Abar B s a).snd = cast (by simp only [← place_def, place_restrict]) a.snd.val :=
      (rfl)

/-- The index of `Abar` of an index over `s` for `B`, read in the index set for `Abar`, is its
index of `B`. -/
lemma snd_restrict_heq (s : Stratum t) (a : atlasIndex (fun T ↦ B T) s) :
    (restrict Abar B s a).snd ≍ a.snd.val :=
  (heq_of_eq (snd_restrict s a)).trans (cast_heq _ _)

/-- The indices over `s` for `Abar` that come from the sub-family `B` are those whose index of
`Abar` lies in `B`. -/
lemma range_restrict (s : Stratum t) :
    Set.range (restrict Abar B s) = {a | a.snd ∈ B a.fst.val.triple} := by
  ext a
  refine ⟨?_, fun ha ↦ ⟨⟨a.fst, a.snd, ha⟩, atlasIndex.ext (place_restrict ..) ?_⟩⟩
  · rintro ⟨b, rfl⟩
    exact b.snd.property
  · exact snd_restrict_heq ..

/-- The inclusion of the index sets of a sub-family commutes with the inclusions for larger
strata. -/
lemma restrict_inclusion (hst : s ≤ s') (a : atlasIndex (fun T ↦ B T) s') :
    restrict Abar B s (inclusion _ hst a) = inclusion Abar hst (restrict Abar B s' a) :=
  relabel_inclusion _ _ hst hst a

lemma inclusion_trans_restrict (hst : s ≤ s') :
    (inclusion (fun T ↦ B T) hst).trans (restrict Abar B s) =
      (restrict Abar B s').trans (inclusion Abar hst) :=
  DFunLike.ext _ _ (restrict_inclusion hst)

variable {t' t₁ t₂ : Triple P} {k : ℕ}

/-- The inclusion of the index sets of a sub-family commutes with the inclusions along face
maps. -/
lemma restrict_faceInclusion (h : t.IsFace k t') (s : Stratum t') (a : atlasIndex (fun T ↦ B T) s) :
    restrict Abar B (s.face h) (faceInclusion _ h s a) =
      faceInclusion Abar h s (restrict Abar B s a) :=
  eq_of_heq (relabel_faceInclusion (φ := id) (φ₀ := id) (fun _ ↦ rfl) _ _ rfl a)

lemma faceInclusion_trans_restrict (h : t.IsFace k t') (s : Stratum t') :
    (faceInclusion (fun T ↦ B T) h s).trans (restrict Abar B (s.face h)) =
      (restrict Abar B s).trans (faceInclusion Abar h s) :=
  DFunLike.ext _ _ (restrict_faceInclusion h s)

/-- The inclusion of the index sets of a sub-family commutes with the inclusions along product
maps. -/
lemma restrict_prodInclusion (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂)
    (a : atlasIndex (fun T ↦ B T) s₁ ⊕ atlasIndex (fun T ↦ B T) s₂) :
    restrict Abar B (prod h s₁ s₂) (prodInclusion _ h s₁ s₂ a) =
      prodInclusion Abar h s₁ s₂ (Sum.map (restrict Abar B s₁) (restrict Abar B s₂) a) :=
  eq_of_heq (relabel_prodInclusion (φ := id) (φ₁ := id) (φ₂ := id) (fun _ ↦ rfl) (fun _ ↦ rfl)
    _ _ _ rfl a)

lemma prodInclusion_trans_restrict (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂) :
    (prodInclusion (fun T ↦ B T) h s₁ s₂).trans (restrict Abar B (prod h s₁ s₂)) =
      ((restrict Abar B s₁).sumMap (restrict Abar B s₂)).trans (prodInclusion Abar h s₁ s₂) :=
  DFunLike.ext _ _ (restrict_prodInclusion h s₁ s₂)

variable (Abar) in
/-- The index set over `s` for the full sub-families `univ ⊆ Abar T` is that for `Abar`: the
inclusion `restrict` is the equivalence of sigma types given at each place by `Equiv.Set.univ`. -/
lemma restrict_univ (s : Stratum t) :
    restrict Abar (fun T ↦ (Set.univ : Set (Abar T))) s =
      (Equiv.sigmaCongrRight fun x : s.placesAbove ↦
        Equiv.Set.univ (Abar x.val.triple) :
        atlasIndex (fun T ↦ (Set.univ : Set (Abar T))) s ≃ atlasIndex Abar s).toEmbedding :=
  DFunLike.ext _ _ fun _ ↦ atlasIndex.ext (place_restrict ..) (snd_restrict_heq ..)

variable (Abar) in
/-- Along a face map, the inclusion of the index sets for the full sub-families `univ ⊆ Abar T`
is that for `Abar`, once both index sets are identified with those for `Abar` by the
equivalences of `restrict_univ`. -/
lemma symm_trans_faceInclusion_univ (h : t.IsFace k t') (s : Stratum t') :
    (Equiv.sigmaCongrRight fun x : s.placesAbove ↦
        Equiv.Set.univ (Abar x.val.triple)).symm.toEmbedding.trans
      (faceInclusion (fun T ↦ (Set.univ : Set (Abar T))) h s) =
    (faceInclusion Abar h s).trans (Equiv.sigmaCongrRight fun x : (s.face h).placesAbove ↦
        Equiv.Set.univ (Abar x.val.triple)).symm.toEmbedding := by
  have H := faceInclusion_trans_restrict (B := fun T ↦ (Set.univ : Set (Abar T))) h s
  rw [restrict_univ, restrict_univ] at H
  ext a : 1
  have := DFunLike.congr_fun H ((Equiv.sigmaCongrRight fun x : s.placesAbove ↦
    Equiv.Set.univ (Abar x.val.triple)).symm a)
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at this
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, ← this, Equiv.symm_apply_apply]

/-- Restricting to sub-families `B T ⊆ Abar T` and then to `C T ⊆ B T` is restricting to the
images `Subtype.val '' C T ⊆ Abar T`, once the index sets for `C` and for these images are
identified at each place by `Equiv.Set.image`. -/
lemma restrict_trans_restrict (C : ∀ T, Set (B T)) (s : Stratum t) :
    (restrict (fun T ↦ B T) C s).trans (restrict Abar B s) =
      (Equiv.sigmaCongrRight fun x : s.placesAbove ↦
          Equiv.Set.image Subtype.val (C x.val.triple) Subtype.val_injective).toEmbedding.trans
        (restrict Abar (fun T ↦ Subtype.val '' C T) s) :=
  DFunLike.ext _ _ fun _ ↦ atlasIndex.ext (place_restrict ..) <|
    (snd_restrict_heq _ _).trans (snd_restrict_heq _ _).symm

/-- Along a face map, the inclusion of the index sets for sub-families `C T ⊆ B T` is that for
their images `Subtype.val '' C T ⊆ Abar T`, once both index sets are identified by the
equivalences of `restrict_trans_restrict`. -/
lemma symm_trans_faceInclusion_image (C : ∀ T, Set (B T)) (h : t.IsFace k t') (s : Stratum t') :
    (Equiv.sigmaCongrRight fun x : s.placesAbove ↦
        Equiv.Set.image Subtype.val (C x.val.triple) Subtype.val_injective).symm.toEmbedding.trans
      (faceInclusion (fun T ↦ C T) h s) =
    (faceInclusion (fun T ↦ Subtype.val '' C T) h s).trans
      (Equiv.sigmaCongrRight fun x : (s.face h).placesAbove ↦
        Equiv.Set.image Subtype.val (C x.val.triple) Subtype.val_injective).symm.toEmbedding := by
  ext a : 1
  obtain ⟨b, rfl⟩ := (Equiv.sigmaCongrRight fun x : s.placesAbove ↦
    Equiv.Set.image Subtype.val (C x.val.triple) Subtype.val_injective).surjective a
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  rw [Equiv.eq_symm_apply]
  apply (restrict Abar (fun T ↦ Subtype.val '' C T) (s.face h)).injective
  have H₁ := DFunLike.congr_fun (restrict_trans_restrict (B := B) C s) b
  have H₂ := DFunLike.congr_fun (restrict_trans_restrict (B := B) C (s.face h))
    (faceInclusion (fun T ↦ C T) h s b)
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at H₁ H₂
  rw [restrict_faceInclusion, ← H₁, ← H₂, restrict_faceInclusion, restrict_faceInclusion]

end restrict

end atlasIndex

end Stratum

end SymplecticGeometry

end
