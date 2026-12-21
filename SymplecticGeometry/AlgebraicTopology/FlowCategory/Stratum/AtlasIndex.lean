/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Order
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Range

/-!
# Places of a triple and of the factors of its strata

A place of a triple `t = (σ, p, q)` is a triple on a face of `σ` together with that face: an order
embedding `e` of the vertices of a simplex into those of `σ`, with generators over its first and
last vertex. The factors of a stratum of `t` are triples on faces of `σ`, so each sits at a place
of `t`. Two factors with the same triple on different faces of `σ` sit at different places.
The index sets of the implicit atlases on a flow category diagram run over places
[Pardon2016, §7.2].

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
  let F (x : s.placesAbove) : Fin (t.n + 1) × Set (Fin (t.n + 1)) × s.cuts × s.cuts :=
    (⟨x.val.k, by simpa [Nat.lt_succ_iff] using Fintype.card_le_of_embedding x.val.e.toEmbedding⟩,
      Set.range x.val.e, ⟨_, sigma_mk_mem_cuts_of_mem_placesAbove x.property⟩,
      ⟨_, sigma_mk_last_mem_cuts_of_mem_placesAbove x.property⟩)
  refine Set.finite_coe_iff.1 (Finite.of_injective F ?_)
  rintro ⟨⟨k, e, p, q, lt⟩, _⟩ ⟨⟨k', e', p', q', lt'⟩, _⟩ h
  simp only [F, Prod.mk.injEq, Fin.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨rfl, he, hp, hq⟩ := h
  obtain rfl := OrderEmbedding.range_inj_of_wellFoundedLT.1 he
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hp hq
  subst hp hq
  rfl

end Stratum

end SymplecticGeometry

end
