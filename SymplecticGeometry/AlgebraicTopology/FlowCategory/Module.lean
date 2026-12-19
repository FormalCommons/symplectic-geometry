/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.Basic.Real.Basic
public import SymplecticGeometry.AlgebraicTopology.SemiSimplicialSet.Basic
public import SymplecticGeometry.Data.Fin.OrderEmb
public import TauCeti.Order.Interval.Set.Fin
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Gluing
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# Flow modules

Pardon's machine for Floer-type homology groups [Pardon2016, §7.1] starts from a semisimplicial
set `Z`, a set of generators over each vertex of `Z`, and objects attached to *triples*
`(σ, p, q)`: a simplex `σ` of `Z` with a generator `p` over its first vertex and a generator `q`
over its last one. A flow module (Pardon's `F`-module) assigns an object of a monoidal category
to every triple, with product maps that break a triple at a vertex `k` of `σ` and face maps that
come from the faces of `σ` omitting an interior vertex.

## Main definitions

* `Generators Z`: a type `P z` of generators over each vertex `z`, with a grading `gr` and an
  action `a`.
* `Triple P`: a simplex `σ` with generators `p` over its first and `q` over its last vertex,
  with `a p < a q` when `σ` is a vertex. `Triple.prodLeft`, `Triple.prodRight` and
  `Triple.face` are the triples that the product and face maps start from, and
  `Triple.IsProd`, `Triple.IsFace` say that given triples are these. The embeddings
  `Triple.IsProd.embLeft`, `Triple.IsProd.embRight` and `Triple.IsFace.emb` carry the vertices
  of the source triples into those of the target.
* `FlowModule P C`: a flow module in a monoidal category `C`, given by its objects, its product
  and face maps, and the three kinds of commutation identities among them: two products
  (`FlowModule.prod_assoc`), two faces (`FlowModule.face_face`), and a product with a face
  (`FlowModule.prod_face_left`, `FlowModule.prod_face_right`).
* `FlowModule.Hom` and the category of flow modules; `FlowModule.pullback f` along a map
  `f : Y ⟶ Z` of semisimplicial sets.
* `FlowModule.support W empty`: the least set of triples that contains those whose object is
  not `empty` and is closed under the product and face maps.
* `Stratum t`: a stratum of a triple `t`, given by vertices `j` of `t.σ` that contain the
  first and last one, cut points `a` among them and generators `p` at the cut points.
  `Stratum.factors` is the list of triples it is made of, `Stratum.codim` its codimension, and
  `Stratum.top` the stratum with all vertices and the single factor `t`, the only one of
  codimension zero (`Stratum.codim_eq_zero_iff`). `Stratum.vertices` and `Stratum.cuts` are its
  vertices and its cut pairs `Stratum.cut`, each a cut point with its generator, as subsets of
  those of `t`.
* `Stratum.prod h s₁ s₂` and `Stratum.face h s`: the strata of the target of a product or a face
  map given by strata of its sources. Their factors are those of `s₁` followed by those of
  `s₂` (`Stratum.factors_prod`), and those of `s` (`Stratum.factors_face`). The vertices and
  cut points of `Stratum.prod h s₁ s₂` are Tau Ceti's gluing `EndpointGluing.map` of those of
  `s₁` and `s₂`.

The product and face maps take their source triples as arguments, with a proof that they are the
ones the map starts from (`Triple.IsProd`, `Triple.IsFace`). The identities then compare maps
between the same objects, with no transport along equalities of triples.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory MonoidalCategory Opposite Simplicial

universe v u

namespace SymplecticGeometry

open SemiSSet

/-! ### Generators and triples -/

/-- A set of generators over a semisimplicial set `Z`: a type `P z` for every vertex `z`, with a
grading `gr` and an action `a`. -/
structure Generators (Z : SemiSSet.{u}) where
  /-- The generators over a vertex. -/
  P : Z.obj (op ⦋0⦌ₛ) → Type v
  /-- The grading. -/
  gr {z : Z.obj (op ⦋0⦌ₛ)} : P z → ℤ
  /-- The action. -/
  a {z : Z.obj (op ⦋0⦌ₛ)} : P z → ℝ

namespace Generators

variable {Z : SemiSSet.{u}} (P : Generators.{v, u} Z)

/-- Transport of a generator along an equality of vertices. -/
def cast {z z' : Z.obj (op ⦋0⦌ₛ)} (h : z = z') (x : P.P z) : P.P z' :=
  _root_.cast (congrArg P.P h) x

variable {P}

lemma cast_heq {z z' : Z.obj (op ⦋0⦌ₛ)} (h : z = z') (x : P.P z) : P.cast h x ≍ x :=
  _root_.cast_heq _ _

@[simp]
lemma cast_rfl {z : Z.obj (op ⦋0⦌ₛ)} (x : P.P z) : P.cast rfl x = x := (rfl)

@[simp]
lemma cast_cast {z z' z'' : Z.obj (op ⦋0⦌ₛ)} (h : z = z') (h' : z' = z'') (x : P.P z) :
    P.cast h' (P.cast h x) = P.cast (h.trans h') x := by
  subst h h'; rfl

@[simp]
lemma gr_cast {z z' : Z.obj (op ⦋0⦌ₛ)} (h : z = z') (x : P.P z) : P.gr (P.cast h x) = P.gr x := by
  subst h; rfl

@[simp]
lemma a_cast {z z' : Z.obj (op ⦋0⦌ₛ)} (h : z = z') (x : P.P z) : P.a (P.cast h x) = P.a x := by
  subst h; rfl

/-- Generators over equal vertices that are heterogeneously equal have the same action. -/
lemma a_eq_of_heq {z z' : Z.obj (op ⦋0⦌ₛ)} (h : z = z') {x : P.P z} {y : P.P z'}
    (hxy : x ≍ y) : P.a x = P.a y := by
  subst h; rw [eq_of_heq hxy]

/-- The generators over `Y` pulled back along a map `f : Y ⟶ Z`: over a vertex `y`, those of
`P` over `f y`. -/
@[expose] def pullback {Y : SemiSSet.{u}} (f : Y ⟶ Z) (P : Generators.{v, u} Z) :
    Generators.{v, u} Y where
  P y := P.P (f.app _ y)
  gr := P.gr
  a := P.a

@[simp]
lemma pullback_P {Y : SemiSSet.{u}} (f : Y ⟶ Z) (y : Y.obj (op ⦋0⦌ₛ)) :
    (P.pullback f).P y = P.P (f.app _ y) := (rfl)

@[simp]
lemma pullback_gr {Y : SemiSSet.{u}} (f : Y ⟶ Z) {y : Y.obj (op ⦋0⦌ₛ)}
    (x : (P.pullback f).P y) : (P.pullback f).gr x = P.gr (z := f.app _ y) x := (rfl)

@[simp]
lemma pullback_a {Y : SemiSSet.{u}} (f : Y ⟶ Z) {y : Y.obj (op ⦋0⦌ₛ)}
    (x : (P.pullback f).P y) : (P.pullback f).a x = P.a (z := f.app _ y) x := (rfl)

end Generators

/-- A triple `(σ, p, q)` over a set of generators `P`: an `n`-simplex `σ`, a generator `p` over
its first vertex and a generator `q` over its last vertex, with `a p < a q` if `n = 0`. -/
@[ext]
structure Triple {Z : SemiSSet.{u}} (P : Generators.{v, u} Z) where
  /-- The dimension of the simplex. -/
  n : ℕ
  /-- The simplex. -/
  σ : Z.obj (op ⦋n⦌ₛ)
  /-- The generator over the first vertex. -/
  p : P.P (vertex σ 0)
  /-- The generator over the last vertex. -/
  q : P.P (vertex σ (Fin.last n))
  /-- Over a vertex, the action increases strictly. -/
  lt : n = 0 → P.a p < P.a q

namespace Triple

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z}

/-- The triple on the face of `t.σ` along an order embedding `e`, with a generator `p` over the
vertex `i = e 0` and a generator `q` over the vertex `j = e m` of `t.σ`. -/
@[expose] def restrict (t : Triple P) {m : ℕ} (e : Fin (m + 1) ↪o Fin (t.n + 1))
    {i j : Fin (t.n + 1)} (hi : e 0 = i) (hj : e (Fin.last m) = j) (p : P.P (vertex t.σ i))
    (q : P.P (vertex t.σ j)) (h : m = 0 → P.a p < P.a q) : Triple P where
  n := m
  σ := face t.σ e
  p := P.cast (by rw [vertex_face, hi]) p
  q := P.cast (by rw [vertex_face, hj]) q
  lt hm := by simpa using h hm

@[simp]
lemma n_restrict (t : Triple P) {m : ℕ} (e : Fin (m + 1) ↪o Fin (t.n + 1)) {i j : Fin (t.n + 1)}
    (hi hj p q h) : (t.restrict e (i := i) (j := j) hi hj p q h).n = m := (rfl)

@[simp]
lemma σ_restrict (t : Triple P) {m : ℕ} (e : Fin (m + 1) ↪o Fin (t.n + 1)) {i j : Fin (t.n + 1)}
    (hi hj p q h) : (t.restrict e (i := i) (j := j) hi hj p q h).σ = face t.σ e := (rfl)

lemma p_restrict_heq (t : Triple P) {m : ℕ} (e : Fin (m + 1) ↪o Fin (t.n + 1))
    {i j : Fin (t.n + 1)} (hi hj p q h) : (t.restrict e (i := i) (j := j) hi hj p q h).p ≍ p :=
  by dsimp only [restrict, Generators.cast]; exact cast_heq _ _

lemma q_restrict_heq (t : Triple P) {m : ℕ} (e : Fin (m + 1) ↪o Fin (t.n + 1))
    {i j : Fin (t.n + 1)} (hi hj p q h) : (t.restrict e (i := i) (j := j) hi hj p q h).q ≍ q :=
  by dsimp only [restrict, Generators.cast]; exact cast_heq _ _

@[simp]
lemma a_p_restrict (t : Triple P) {m : ℕ} (e : Fin (m + 1) ↪o Fin (t.n + 1))
    {i j : Fin (t.n + 1)} (hi hj p q h) :
    P.a (t.restrict e (i := i) (j := j) hi hj p q h).p = P.a p :=
  by dsimp only [restrict]; exact Generators.a_cast _ _

@[simp]
lemma a_q_restrict (t : Triple P) {m : ℕ} (e : Fin (m + 1) ↪o Fin (t.n + 1))
    {i j : Fin (t.n + 1)} (hi hj p q h) :
    P.a (t.restrict e (i := i) (j := j) hi hj p q h).q = P.a q :=
  by dsimp only [restrict]; exact Generators.a_cast _ _

@[simp]
lemma gr_p_restrict (t : Triple P) {m : ℕ} (e : Fin (m + 1) ↪o Fin (t.n + 1))
    {i j : Fin (t.n + 1)} (hi hj p q h) :
    P.gr (t.restrict e (i := i) (j := j) hi hj p q h).p = P.gr p :=
  by dsimp only [restrict]; exact Generators.gr_cast _ _

@[simp]
lemma gr_q_restrict (t : Triple P) {m : ℕ} (e : Fin (m + 1) ↪o Fin (t.n + 1))
    {i j : Fin (t.n + 1)} (hi hj p q h) :
    P.gr (t.restrict e (i := i) (j := j) hi hj p q h).q = P.gr q :=
  by dsimp only [restrict]; exact Generators.gr_cast _ _

/-- The source of the product map that breaks `t` at the vertex `k` on the left: the triple
`(σ|[0 … k], p, q)` for a generator `q` over `σ(k)`. -/
@[expose] def prodLeft (t : Triple P) (k : ℕ) (hk : k ≤ t.n)
    (q : P.P (vertex t.σ ⟨k, by omega⟩)) (hl : k = 0 → P.a t.p < P.a q) : Triple P :=
  t.restrict (Fin.castLEOrderEmb (by omega : k + 1 ≤ t.n + 1)) (by ext; simp) (by ext; simp)
    t.p q hl

/-- The source of the product map that breaks `t` at the vertex `k` on the right: the triple
`(σ|[k … n], q, r)` for a generator `q` over `σ(k)`. -/
@[expose] def prodRight (t : Triple P) (k : ℕ) (hk : k ≤ t.n)
    (q : P.P (vertex t.σ ⟨k, by omega⟩)) (hr : k = t.n → P.a q < P.a t.q) : Triple P :=
  t.restrict (Fin.intervalOrderEmb (m := t.n + 1) (d := t.n - k) k (by omega)) (by ext; simp)
    (by ext; simp; omega) q t.q
    (fun h ↦ hr (by omega))

/-- The source of the face map of `t` at the interior vertex `k`: the triple
`(σ|[0 … k̂ … n], p, q)`. -/
@[expose] def face (t : Triple P) (k : ℕ) (h₀ : 0 < k) (h₁ : k < t.n) : Triple P :=
  t.restrict (Fin.omitOrderEmb t.n k h₁) (Fin.omitOrderEmb_zero h₁ h₀)
    (Fin.omitOrderEmb_last h₁) t.p t.q
    (fun h ↦ absurd h (by omega))

@[simp]
lemma n_prodLeft (t : Triple P) (k hk q hl) : (t.prodLeft k hk q hl).n = k := (rfl)

@[simp]
lemma n_prodRight (t : Triple P) (k hk q hr) : (t.prodRight k hk q hr).n = t.n - k := (rfl)

@[simp]
lemma n_face (t : Triple P) (k h₀ h₁) : (t.face k h₀ h₁).n = t.n - 1 := (rfl)

@[simp]
lemma σ_prodLeft (t : Triple P) (k hk q hl) :
    (t.prodLeft k hk q hl).σ =
      SemiSSet.face t.σ (Fin.castLEOrderEmb (by omega : k + 1 ≤ t.n + 1)) := (rfl)

@[simp]
lemma σ_prodRight (t : Triple P) (k hk q hr) :
    (t.prodRight k hk q hr).σ =
      SemiSSet.face t.σ (Fin.intervalOrderEmb (m := t.n + 1) (d := t.n - k) k (by omega)) := (rfl)

@[simp]
lemma σ_face (t : Triple P) (k h₀ h₁) :
    (t.face k h₀ h₁).σ = SemiSSet.face t.σ (Fin.omitOrderEmb t.n k h₁) := (rfl)

lemma p_prodLeft_heq (t : Triple P) (k hk q hl) : (t.prodLeft k hk q hl).p ≍ t.p :=
  p_restrict_heq _ _ _ _ _ _ _

lemma q_prodLeft_heq (t : Triple P) (k hk q hl) : (t.prodLeft k hk q hl).q ≍ q :=
  q_restrict_heq _ _ _ _ _ _ _

lemma p_prodRight_heq (t : Triple P) (k hk q hr) : (t.prodRight k hk q hr).p ≍ q :=
  p_restrict_heq _ _ _ _ _ _ _

lemma q_prodRight_heq (t : Triple P) (k hk q hr) : (t.prodRight k hk q hr).q ≍ t.q :=
  q_restrict_heq _ _ _ _ _ _ _

lemma p_face_heq (t : Triple P) (k h₀ h₁) : (t.face k h₀ h₁).p ≍ t.p :=
  p_restrict_heq _ _ _ _ _ _ _

lemma q_face_heq (t : Triple P) (k h₀ h₁) : (t.face k h₀ h₁).q ≍ t.q :=
  q_restrict_heq _ _ _ _ _ _ _

@[simp]
lemma a_p_prodLeft (t : Triple P) (k hk q hl) : P.a (t.prodLeft k hk q hl).p = P.a t.p := by
  exact a_p_restrict ..

@[simp]
lemma a_q_prodLeft (t : Triple P) (k hk q hl) : P.a (t.prodLeft k hk q hl).q = P.a q := by
  exact a_q_restrict ..

@[simp]
lemma a_p_prodRight (t : Triple P) (k hk q hr) : P.a (t.prodRight k hk q hr).p = P.a q := by
  exact a_p_restrict ..

@[simp]
lemma a_q_prodRight (t : Triple P) (k hk q hr) : P.a (t.prodRight k hk q hr).q = P.a t.q := by
  exact a_q_restrict ..

@[simp]
lemma gr_p_prodLeft (t : Triple P) (k hk q hl) : P.gr (t.prodLeft k hk q hl).p = P.gr t.p := by
  exact gr_p_restrict ..

@[simp]
lemma gr_q_prodLeft (t : Triple P) (k hk q hl) : P.gr (t.prodLeft k hk q hl).q = P.gr q := by
  exact gr_q_restrict ..

@[simp]
lemma gr_p_prodRight (t : Triple P) (k hk q hr) : P.gr (t.prodRight k hk q hr).p = P.gr q := by
  exact gr_p_restrict ..

@[simp]
lemma gr_q_prodRight (t : Triple P) (k hk q hr) :
    P.gr (t.prodRight k hk q hr).q = P.gr t.q := by
  exact gr_q_restrict ..

@[simp]
lemma a_p_face (t : Triple P) (k h₀ h₁) : P.a (t.face k h₀ h₁).p = P.a t.p := by
  exact a_p_restrict ..

@[simp]
lemma a_q_face (t : Triple P) (k h₀ h₁) : P.a (t.face k h₀ h₁).q = P.a t.q := by
  exact a_q_restrict ..

@[simp]
lemma gr_p_face (t : Triple P) (k h₀ h₁) : P.gr (t.face k h₀ h₁).p = P.gr t.p := by
  exact gr_p_restrict ..

@[simp]
lemma gr_q_face (t : Triple P) (k h₀ h₁) : P.gr (t.face k h₀ h₁).q = P.gr t.q := by
  exact gr_q_restrict ..

/-- `t.IsProd t₁ t₂`: the triples `t₁` and `t₂` are the two sources of a product map into `t`,
that is, `t₁ = (σ|[0 … k], p, q)` and `t₂ = (σ|[k … n], q, r)` for `t = (σ, p, r)`, a vertex
`k` of `σ` and a generator `q` over `σ(k)`. The vertex `k` is the dimension of `t₁`. -/
def IsProd (t t₁ t₂ : Triple P) : Prop :=
  ∃ (k : ℕ) (hk : k ≤ t.n) (q : P.P (vertex t.σ ⟨k, by omega⟩)) (hl : k = 0 → P.a t.p < P.a q)
    (hr : k = t.n → P.a q < P.a t.q), t₁ = t.prodLeft k hk q hl ∧ t₂ = t.prodRight k hk q hr

/-- `t.IsFace k t'`: the triple `t'` is the source of the face map of `t` at the interior
vertex `k`. -/
def IsFace (t : Triple P) (k : ℕ) (t' : Triple P) : Prop :=
  ∃ (h₀ : 0 < k) (h₁ : k < t.n), t' = t.face k h₀ h₁

lemma isProd_prodLeft_prodRight (t : Triple P) (k hk q hl hr) :
    t.IsProd (t.prodLeft k hk q hl) (t.prodRight k hk q hr) :=
  ⟨k, hk, q, hl, hr, rfl, rfl⟩

lemma isFace_face (t : Triple P) (k h₀ h₁) : t.IsFace k (t.face k h₀ h₁) := ⟨h₀, h₁, rfl⟩

lemma IsProd.n_eq {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) : t₁.n + t₂.n = t.n := by
  obtain ⟨k, hk, q, hl, hr, rfl, rfl⟩ := h
  simp only [n_prodLeft, n_prodRight]; omega

lemma IsFace.n_eq {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') : t'.n + 1 = t.n := by
  obtain ⟨h₀, h₁, rfl⟩ := h
  simp only [n_face]; omega

/-- The image of a triple over the pulled-back generators `P.pullback f` under `f`. -/
@[expose] def map {Y : SemiSSet.{u}} (f : Y ⟶ Z) (t : Triple (P.pullback f)) : Triple P where
  n := t.n
  σ := f.app _ t.σ
  p := P.cast (map_vertex f t.σ 0) t.p
  q := P.cast (map_vertex f t.σ (Fin.last t.n)) t.q
  lt h := (Generators.a_cast (map_vertex f t.σ 0) t.p).trans_lt ((t.lt h).trans_eq
    (Generators.a_cast (map_vertex f t.σ (Fin.last t.n)) t.q).symm)

@[simp]
lemma n_map {Y : SemiSSet.{u}} (f : Y ⟶ Z) (t : Triple (P.pullback f)) : (t.map f).n = t.n :=
  (rfl)

@[simp]
lemma σ_map {Y : SemiSSet.{u}} (f : Y ⟶ Z) (t : Triple (P.pullback f)) :
    (t.map f).σ = f.app _ t.σ := (rfl)

lemma p_map_heq {Y : SemiSSet.{u}} (f : Y ⟶ Z) (t : Triple (P.pullback f)) : (t.map f).p ≍ t.p :=
  Generators.cast_heq (map_vertex f t.σ 0) t.p

lemma q_map_heq {Y : SemiSSet.{u}} (f : Y ⟶ Z) (t : Triple (P.pullback f)) : (t.map f).q ≍ t.q :=
  Generators.cast_heq (map_vertex f t.σ (Fin.last t.n)) t.q

@[simp]
lemma a_p_map {Y : SemiSSet.{u}} (f : Y ⟶ Z) (t : Triple (P.pullback f)) :
    P.a (t.map f).p = P.a (z := f.app _ (vertex t.σ 0)) t.p :=
  Generators.a_cast (map_vertex f t.σ 0) t.p

@[simp]
lemma a_q_map {Y : SemiSSet.{u}} (f : Y ⟶ Z) (t : Triple (P.pullback f)) :
    P.a (t.map f).q = P.a (z := f.app _ (vertex t.σ (Fin.last t.n))) t.q :=
  Generators.a_cast (map_vertex f t.σ (Fin.last t.n)) t.q

@[simp]
lemma gr_p_map {Y : SemiSSet.{u}} (f : Y ⟶ Z) (t : Triple (P.pullback f)) :
    P.gr (t.map f).p = P.gr (z := f.app _ (vertex t.σ 0)) t.p :=
  Generators.gr_cast (map_vertex f t.σ 0) t.p

@[simp]
lemma gr_q_map {Y : SemiSSet.{u}} (f : Y ⟶ Z) (t : Triple (P.pullback f)) :
    P.gr (t.map f).q = P.gr (z := f.app _ (vertex t.σ (Fin.last t.n))) t.q :=
  Generators.gr_cast (map_vertex f t.σ (Fin.last t.n)) t.q

lemma map_prodLeft {Y : SemiSSet.{u}} (f : Y ⟶ Z) (t : Triple (P.pullback f)) (k hk q hl) :
    (t.prodLeft k hk q hl).map f =
      (t.map f).prodLeft k hk (P.cast (map_vertex f t.σ ⟨k, by omega⟩) q)
        (fun h ↦ (a_p_map f t).trans_lt ((hl h).trans_eq
          (Generators.a_cast (map_vertex f t.σ ⟨k, by omega⟩) q).symm)) :=
  Triple.ext rfl (heq_of_eq (SemiSSet.map_face _ _ _))
    ((p_map_heq _ _).trans ((p_prodLeft_heq _ _ _ _ _).trans
      ((p_prodLeft_heq _ _ _ _ _).trans (p_map_heq _ _)).symm))
    ((q_map_heq _ _).trans ((q_prodLeft_heq _ _ _ _ _).trans
      ((q_prodLeft_heq _ _ _ _ _).trans
        (Generators.cast_heq (map_vertex f t.σ ⟨k, by omega⟩) q)).symm))

lemma map_prodRight {Y : SemiSSet.{u}} (f : Y ⟶ Z) (t : Triple (P.pullback f)) (k hk q hr) :
    (t.prodRight k hk q hr).map f =
      (t.map f).prodRight k hk (P.cast (map_vertex f t.σ ⟨k, by omega⟩) q)
        (fun h ↦ (Generators.a_cast (map_vertex f t.σ ⟨k, by omega⟩) q).trans_lt
          ((hr h).trans_eq (a_q_map f t).symm)) :=
  Triple.ext rfl (heq_of_eq (SemiSSet.map_face _ _ _))
    ((p_map_heq _ _).trans ((p_prodRight_heq _ _ _ _ _).trans
      ((p_prodRight_heq _ _ _ _ _).trans
        (Generators.cast_heq (map_vertex f t.σ ⟨k, by omega⟩) q)).symm))
    ((q_map_heq _ _).trans ((q_prodRight_heq _ _ _ _ _).trans
      ((q_prodRight_heq _ _ _ _ _).trans (q_map_heq _ _)).symm))

lemma map_face {Y : SemiSSet.{u}} (f : Y ⟶ Z) (t : Triple (P.pullback f)) (k h₀ h₁) :
    (t.face k h₀ h₁).map f = (t.map f).face k h₀ h₁ :=
  Triple.ext rfl (heq_of_eq (SemiSSet.map_face _ _ _))
    ((p_map_heq _ _).trans ((p_face_heq _ _ _ _).trans
      ((p_face_heq _ _ _ _).trans (p_map_heq _ _)).symm))
    ((q_map_heq _ _).trans ((q_face_heq _ _ _ _).trans
      ((q_face_heq _ _ _ _).trans (q_map_heq _ _)).symm))

lemma IsProd.map {Y : SemiSSet.{u}} (f : Y ⟶ Z) {t t₁ t₂ : Triple (P.pullback f)}
    (h : t.IsProd t₁ t₂) : (t.map f).IsProd (t₁.map f) (t₂.map f) := by
  obtain ⟨k, hk, q, hl, hr, rfl, rfl⟩ := h
  rw [map_prodLeft, map_prodRight]
  exact isProd_prodLeft_prodRight _ _ _ _ _ _

lemma IsFace.map {Y : SemiSSet.{u}} (f : Y ⟶ Z) {t t' : Triple (P.pullback f)} {k : ℕ}
    (h : t.IsFace k t') : (t.map f).IsFace k (t'.map f) := by
  obtain ⟨h₀, h₁, rfl⟩ := h
  rw [map_face]
  exact isFace_face _ _ _ _

section Embeddings

variable {t t₁ t₂ t' : Triple P} {k : ℕ}

lemma IsFace.pos (h : t.IsFace k t') : 0 < k := h.1

lemma IsFace.lt_n (h : t.IsFace k t') : k < t.n := h.2.1

/-- The vertices of the source `t'` of a face map of `t` at `k`, as the vertices of `t.σ` other
than `k`. -/
def IsFace.emb (h : t.IsFace k t') : Fin (t'.n + 1) ↪o Fin (t.n + 1) :=
  (Fin.castOrderIso (by have := h.n_eq; omega)).toOrderEmbedding.trans
    (Fin.omitOrderEmb t.n k h.lt_n)

lemma IsFace.val_emb (h : t.IsFace k t') (i : Fin (t'.n + 1)) :
    (h.emb i : ℕ) = if (i : ℕ) < k then (i : ℕ) else (i : ℕ) + 1 := by
  simp [IsFace.emb, Fin.val_omitOrderEmb]

/-- The face map at an interior vertex keeps the first vertex. -/
@[simp]
lemma IsFace.emb_zero (h : t.IsFace k t') : h.emb 0 = 0 := by simp [IsFace.emb, h.pos]

/-- The face map at an interior vertex keeps the last vertex. -/
@[simp]
lemma IsFace.emb_last (h : t.IsFace k t') : h.emb (Fin.last _) = Fin.last _ := by simp [IsFace.emb]

lemma IsFace.face_emb (h : t.IsFace k t') : SemiSSet.face t.σ h.emb = t'.σ := by
  obtain ⟨h₀, h₁, rfl⟩ := h
  rw [σ_face]; congr 1

lemma IsFace.vertex_eq (h : t.IsFace k t') (i : Fin (t'.n + 1)) :
    vertex t'.σ i = vertex t.σ (h.emb i) := by
  rw [← h.face_emb, vertex_face]

lemma IsFace.p_heq (h : t.IsFace k t') : t'.p ≍ t.p := by
  obtain ⟨h₀, h₁, rfl⟩ := h; exact p_face_heq ..

lemma IsFace.q_heq (h : t.IsFace k t') : t'.q ≍ t.q := by
  obtain ⟨h₀, h₁, rfl⟩ := h; exact q_face_heq ..

/-- The vertices of the first source `t₁` of a product map into `t`, as the first vertices of
`t.σ`. -/
def IsProd.embLeft (h : t.IsProd t₁ t₂) : Fin (t₁.n + 1) ↪o Fin (t.n + 1) :=
  Fin.castLEOrderEmb (by have := h.n_eq; omega)

/-- The vertices of the second source `t₂` of a product map into `t`, as the last vertices of
`t.σ`. -/
def IsProd.embRight (h : t.IsProd t₁ t₂) : Fin (t₂.n + 1) ↪o Fin (t.n + 1) :=
  Fin.intervalOrderEmb t₁.n (by have := h.n_eq; omega)

@[simp]
lemma IsProd.val_embLeft (h : t.IsProd t₁ t₂) (i : Fin (t₁.n + 1)) :
    (h.embLeft i : ℕ) = i := by simp [IsProd.embLeft]

@[simp]
lemma IsProd.val_embRight (h : t.IsProd t₁ t₂) (i : Fin (t₂.n + 1)) :
    (h.embRight i : ℕ) = t₁.n + i := by simp [IsProd.embRight, Fin.intervalOrderEmb_apply_val]

lemma IsProd.face_embLeft (h : t.IsProd t₁ t₂) : SemiSSet.face t.σ h.embLeft = t₁.σ := by
  obtain ⟨k, hk, q, hl, hr, rfl, rfl⟩ := h
  rw [σ_prodLeft]; congr 1

lemma IsProd.face_embRight (h : t.IsProd t₁ t₂) : SemiSSet.face t.σ h.embRight = t₂.σ := by
  obtain ⟨k, hk, q, hl, hr, rfl, rfl⟩ := h
  rw [σ_prodRight]; congr 1

lemma IsProd.vertex_left (h : t.IsProd t₁ t₂) (i : Fin (t₁.n + 1)) :
    vertex t₁.σ i = vertex t.σ (h.embLeft i) := by
  rw [← h.face_embLeft, vertex_face]

lemma IsProd.vertex_right (h : t.IsProd t₁ t₂) (i : Fin (t₂.n + 1)) :
    vertex t₂.σ i = vertex t.σ (h.embRight i) := by
  rw [← h.face_embRight, vertex_face]

lemma IsProd.p_heq (h : t.IsProd t₁ t₂) : t₁.p ≍ t.p := by
  obtain ⟨k, hk, q, hl, hr, rfl, rfl⟩ := h; exact p_prodLeft_heq ..

lemma IsProd.q_heq (h : t.IsProd t₁ t₂) : t₂.q ≍ t.q := by
  obtain ⟨k, hk, q, hl, hr, rfl, rfl⟩ := h; exact q_prodRight_heq ..

lemma IsProd.q_heq_p (h : t.IsProd t₁ t₂) : t₁.q ≍ t₂.p := by
  obtain ⟨k, hk, q, hl, hr, rfl, rfl⟩ := h
  exact (q_prodLeft_heq ..).trans (p_prodRight_heq ..).symm

end Embeddings

end Triple

/-! ### Flow modules -/

/-- A flow module over the generators `P` in a monoidal category `C` [Pardon2016, Definition
7.1.4]: an object `obj t` for every triple, product maps `obj t₁ ⊗ obj t₂ ⟶ obj t` that break
`t = (σ, p, r)` at a vertex `k` of `σ` (for `0 ≤ k ≤ n`), and face maps `obj t' ⟶ obj t` from the
face of `σ` that omits an interior vertex `k` (for `0 < k < n`), such that two products, two
faces, and a product and a face commute. Pardon asks that every composite of product and face
maps be independent of the order in which they are applied, and remarks that this comes down to
three basic commutation identities; these are the identities asked for here, with the one for a
product and a face split by the factor that carries the face.

The maps take their source triples as arguments, with a proof (`Triple.IsProd`, `Triple.IsFace`)
that they are the sources; the identities are stated for any triples that satisfy these
relations. -/
structure FlowModule {Z : SemiSSet.{u}} (P : Generators.{v, u} Z) (C : Type*) [Category C]
    [MonoidalCategory C] where
  /-- The object of a triple. -/
  obj : Triple P → C
  /-- The product map that breaks `t` at the vertex `t₁.n`. -/
  prod {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) : obj t₁ ⊗ obj t₂ ⟶ obj t
  /-- The face map of `t` at the interior vertex `k`. -/
  face {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') : obj t' ⟶ obj t
  /-- Breaking `t` at the two vertices `t₁.n` and `t₁.n + t₂.n`, first at the second and then
  the front part at the first, or first at the first and then the back part at the second, gives
  the same map. -/
  prod_assoc {t t₁ t₂ t₃ t₁₂ t₂₃ : Triple P} (h₁₂ : t₁₂.IsProd t₁ t₂) (h : t.IsProd t₁₂ t₃)
    (h₂₃ : t₂₃.IsProd t₂ t₃) (h' : t.IsProd t₁ t₂₃) :
    (prod h₁₂ ▷ obj t₃) ≫ prod h = (α_ _ _ _).hom ≫ (obj t₁ ◁ prod h₂₃) ≫ prod h'
  /-- Omitting two interior vertices `j < k` in either order gives the same map. -/
  face_face {t t₁ t₂ t₃ : Triple P} {j k : ℕ} (hjk : j < k) (h₁ : t.IsFace k t₁)
    (h₂ : t₁.IsFace j t₂) (h₃ : t.IsFace j t₃) (h₄ : t₃.IsFace (k - 1) t₂) :
    face h₂ ≫ face h₁ = face h₄ ≫ face h₃
  /-- A face of the left factor of a product is a face of the product. -/
  prod_face_left {t t₁ t₂ t' t₁' : Triple P} {j : ℕ} (h₁ : t₁.IsFace j t₁')
    (h : t.IsProd t₁ t₂) (h' : t'.IsProd t₁' t₂) (hf : t.IsFace j t') :
    (face h₁ ▷ obj t₂) ≫ prod h = prod h' ≫ face hf
  /-- A face of the right factor of a product is a face of the product. -/
  prod_face_right {t t₁ t₂ t' t₂' : Triple P} {j : ℕ} (h₂ : t₂.IsFace j t₂')
    (h : t.IsProd t₁ t₂) (h' : t'.IsProd t₁ t₂') (hf : t.IsFace (t₁.n + j) t') :
    (obj t₁ ◁ face h₂) ≫ prod h = prod h' ≫ face hf

namespace FlowModule

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {C : Type*} [Category C]
  [MonoidalCategory C]

/-- The flow module with every object the monoidal unit, the product maps the unitor, and the
face maps the identity. -/
@[expose, simps]
def trivial (P : Generators.{v, u} Z) (C : Type*) [Category C] [MonoidalCategory C] :
    FlowModule P C where
  obj _ := 𝟙_ C
  prod _ := (λ_ _).hom
  face _ := 𝟙 _
  prod_assoc _ _ _ _ := by monoidal_coherence
  face_face _ _ _ _ _ := rfl
  prod_face_left _ _ _ _ := by simp
  prod_face_right _ _ _ _ := by simp

instance : Inhabited (FlowModule P C) := ⟨trivial P C⟩

/-- A map of flow modules: maps of the objects of every triple that commute with the product and
the face maps. -/
@[ext]
structure Hom (W W' : FlowModule P C) where
  /-- The map at a triple. -/
  app (t : Triple P) : W.obj t ⟶ W'.obj t
  /-- The maps commute with the product maps. -/
  prod {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) :
    (app t₁ ⊗ₘ app t₂) ≫ W'.prod h = W.prod h ≫ app t := by cat_disch
  /-- The maps commute with the face maps. -/
  face {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') :
    app t' ≫ W'.face h = W.face h ≫ app t := by cat_disch

attribute [reassoc] Hom.prod Hom.face

instance : Category (FlowModule P C) where
  Hom := Hom
  id W := { app _ := 𝟙 _ }
  comp f g :=
    { app t := f.app t ≫ g.app t
      prod h := by
        rw [← tensorHom_comp_tensorHom, Category.assoc, g.prod, f.prod_assoc]
      face h := by rw [Category.assoc, g.face, f.face_assoc] }

@[simp]
lemma id_app (W : FlowModule P C) (t : Triple P) : Hom.app (𝟙 W) t = 𝟙 _ := (rfl)

@[simp, reassoc]
lemma comp_app {W W' W'' : FlowModule P C} (f : W ⟶ W') (g : W' ⟶ W'') (t : Triple P) :
    Hom.app (f ≫ g) t = f.app t ≫ g.app t := (rfl)

@[ext]
lemma hom_ext {W W' : FlowModule P C} {f g : W ⟶ W'} (h : ∀ t, f.app t = g.app t) : f = g :=
  Hom.ext (funext h)

/-- The pullback of a flow module along a map `f : Y ⟶ Z`: a flow module over the generators
`P.pullback f`, whose object at a triple is that of its image under `f`. -/
@[expose, implicit_reducible]
def pullback {Y : SemiSSet.{u}} (f : Y ⟶ Z) (W : FlowModule P C) :
    FlowModule (P.pullback f) C where
  obj t := W.obj (t.map f)
  prod h := W.prod (h.map f)
  face h := W.face (h.map f)
  prod_assoc _ _ _ _ := W.prod_assoc _ _ _ _
  face_face hjk _ _ _ _ := W.face_face hjk _ _ _ _
  prod_face_left _ _ _ _ := W.prod_face_left _ _ _ _
  prod_face_right _ _ _ _ := W.prod_face_right _ _ _ _

@[simp]
lemma pullback_obj {Y : SemiSSet.{u}} (f : Y ⟶ Z) (W : FlowModule P C)
    (t : Triple (P.pullback f)) : (W.pullback f).obj t = W.obj (t.map f) := (rfl)

@[simp]
lemma pullback_prod {Y : SemiSSet.{u}} (f : Y ⟶ Z) (W : FlowModule P C)
    {t t₁ t₂ : Triple (P.pullback f)} (h : t.IsProd t₁ t₂) :
    (W.pullback f).prod h = W.prod (h.map f) := (rfl)

@[simp]
lemma pullback_face {Y : SemiSSet.{u}} (f : Y ⟶ Z) (W : FlowModule P C)
    {t t' : Triple (P.pullback f)} {k : ℕ} (h : t.IsFace k t') :
    (W.pullback f).face h = W.face (h.map f) := (rfl)

/-! ### The support -/

/-- The triples in the support of a flow module, for a predicate `empty` on the objects of `C`:
the least predicate that holds for every triple whose object is not `empty`, and for the target of
a product or face map whenever it holds for all of its sources. -/
inductive MemSupport (W : FlowModule P C) (empty : C → Prop) : Triple P → Prop
  /-- A triple whose object is not `empty` is in the support. -/
  | of_not_empty {t : Triple P} : ¬ empty (W.obj t) → MemSupport W empty t
  /-- The target of a product map whose two sources are in the support is in it. -/
  | prod {t t₁ t₂ : Triple P} : t.IsProd t₁ t₂ → MemSupport W empty t₁ →
      MemSupport W empty t₂ → MemSupport W empty t
  /-- The target of a face map whose source is in the support is in it. -/
  | face {t t' : Triple P} {k : ℕ} : t.IsFace k t' → MemSupport W empty t' →
      MemSupport W empty t

/-- The support of a flow module, for a predicate `empty` on the objects of `C` (emptiness for
spaces and posets, being zero for complexes): the least set of triples that contains every triple
whose object is not `empty`, and that contains the target of a product or face map whenever it
contains all of its sources. -/
def support (W : FlowModule P C) (empty : C → Prop) : Set (Triple P) :=
  {t | W.MemSupport empty t}

variable (W : FlowModule P C) (empty : C → Prop)

@[simp]
lemma mem_support_iff {t : Triple P} : t ∈ W.support empty ↔ W.MemSupport empty t := Iff.rfl

lemma subset_support : {t | ¬ empty (W.obj t)} ⊆ W.support empty :=
  fun _ ht ↦ MemSupport.of_not_empty ht

lemma prod_mem_support {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) (h₁ : t₁ ∈ W.support empty)
    (h₂ : t₂ ∈ W.support empty) : t ∈ W.support empty :=
  MemSupport.prod h h₁ h₂

lemma face_mem_support {t t' : Triple P} {k : ℕ} (h : t.IsFace k t')
    (h' : t' ∈ W.support empty) : t ∈ W.support empty :=
  MemSupport.face h h'

/-- The support is contained in every set of triples that contains the triples whose object is
not `empty` and is closed under the product and face maps. -/
lemma support_subset {S : Set (Triple P)} (hS : {t | ¬ empty (W.obj t)} ⊆ S)
    (hprod : ∀ {t t₁ t₂ : Triple P}, t.IsProd t₁ t₂ → t₁ ∈ S → t₂ ∈ S → t ∈ S)
    (hface : ∀ {t t' : Triple P} {k : ℕ}, t.IsFace k t' → t' ∈ S → t ∈ S) :
    W.support empty ⊆ S := by
  intro t ht
  induction ht with
  | of_not_empty h => exact hS h
  | prod h _ _ ih₁ ih₂ => exact hprod h ih₁ ih₂
  | face h _ ih => exact hface h ih

/-- The support is the least set of triples that contains the triples whose object is not
`empty` and is closed under the product and face maps. -/
lemma isLeast_support :
    IsLeast {S : Set (Triple P) | {t | ¬ empty (W.obj t)} ⊆ S ∧
      (∀ {t t₁ t₂ : Triple P}, t.IsProd t₁ t₂ → t₁ ∈ S → t₂ ∈ S → t ∈ S) ∧
      ∀ {t t' : Triple P} {k : ℕ}, t.IsFace k t' → t' ∈ S → t ∈ S} (W.support empty) :=
  ⟨⟨W.subset_support empty, W.prod_mem_support empty, W.face_mem_support empty⟩,
    fun _ ⟨hS, hprod, hface⟩ ↦ W.support_subset empty hS hprod hface⟩

end FlowModule

/-! ### Strata of a triple -/

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z}

/-- A stratum of a triple `t = (σ, p, q)` [Pardon2016, §7.1]: vertices
`0 = j 0 < ⋯ < j ℓ = n` of `σ`, cut points `0 = a 0 ≤ ⋯ ≤ a m = ℓ` with `1 ≤ m`, and generators
`p i` over the vertices `σ (j (a i))` with `p 0 = p` and `p m = q`. Its factors are the triples
`(σ|[j (a (i - 1)) … j (a i)], p (i - 1), p i)` for `1 ≤ i ≤ m`; so that each of them is a triple,
the action increases strictly from `p (i - 1)` to `p i` whenever `a (i - 1) = a i`.

Pardon also asks that the factors lie in the support of a flow module; that condition is not part
of this structure. -/
@[ext]
structure Stratum (t : Triple P) where
  /-- The number of vertices, minus one. -/
  ℓ : ℕ
  /-- The vertices of `t.σ` that the stratum keeps. -/
  j : Fin (ℓ + 1) ↪o Fin (t.n + 1)
  /-- The first vertex is the first vertex of `t.σ`. -/
  j_zero : j 0 = 0
  /-- The last vertex is the last vertex of `t.σ`. -/
  j_last : j (Fin.last ℓ) = Fin.last t.n
  /-- The number of factors. -/
  m : ℕ
  /-- There is at least one factor. -/
  one_le_m : 1 ≤ m
  /-- The cut points, as indices of the vertices `j`. -/
  a : Fin (m + 1) →o Fin (ℓ + 1)
  /-- The first cut point is the first vertex. -/
  a_zero : a 0 = 0
  /-- The last cut point is the last vertex. -/
  a_last : a (Fin.last m) = Fin.last ℓ
  /-- The generator at each cut point. -/
  p (i : Fin (m + 1)) : P.P (vertex t.σ (j (a i)))
  /-- The first generator is that of `t` at its first vertex. -/
  p_zero : p 0 ≍ t.p
  /-- The last generator is that of `t` at its last vertex. -/
  p_last : p (Fin.last m) ≍ t.q
  /-- On a factor with a single vertex, the action increases strictly. -/
  lt (i : Fin m) : a i.castSucc = a i.succ → P.a (p i.castSucc) < P.a (p i.succ)

namespace Stratum

variable {t : Triple P} (s : Stratum t)

/-- A stratum keeps at most the `n + 1` vertices of `t.σ`. -/
lemma ℓ_le : s.ℓ ≤ t.n := by simpa using Fintype.card_le_of_embedding s.j.toEmbedding

lemma a_castSucc_le_succ (i : Fin s.m) : (s.a i.castSucc : ℕ) ≤ s.a i.succ :=
  Fin.le_def.1 (s.a.monotone (Fin.castSucc_le_succ i))

/-- The embedding of the vertices of the `i`-th factor of a stratum into those of `t.σ`. -/
def factorEmb (i : Fin s.m) :
    Fin ((s.a i.succ : ℕ) - s.a i.castSucc + 1) ↪o Fin (t.n + 1) :=
  (Fin.intervalOrderEmb (m := s.ℓ + 1) (s.a i.castSucc : ℕ)
    (by have := s.a_castSucc_le_succ i; have := (s.a i.succ).isLt; omega)).trans s.j

lemma factorEmb_def (i : Fin s.m) :
    s.factorEmb i = (Fin.intervalOrderEmb (m := s.ℓ + 1) (s.a i.castSucc : ℕ)
      (by have := s.a_castSucc_le_succ i; have := (s.a i.succ).isLt; omega)).trans s.j :=
  (rfl)

lemma factorEmb_apply (i : Fin s.m) (k : Fin ((s.a i.succ : ℕ) - s.a i.castSucc + 1)) :
    s.factorEmb i k = s.j ⟨s.a i.castSucc + k, by
      have := s.a_castSucc_le_succ i; have := (s.a i.succ).isLt; omega⟩ := by
  simp only [factorEmb_def, RelEmbedding.coe_trans, Function.comp_apply]
  congr 1; ext; simp [Fin.intervalOrderEmb_apply_val]

lemma factorEmb_zero (i : Fin s.m) : s.factorEmb i 0 = s.j (s.a i.castSucc) := by
  rw [factorEmb_apply]; congr 1

lemma factorEmb_last (i : Fin s.m) :
    s.factorEmb i (Fin.last _) = s.j (s.a i.succ) := by
  rw [factorEmb_apply]; congr 1; ext
  have := s.a_castSucc_le_succ i; simp; omega

/-- The `i`-th factor of a stratum, for `i < m`: the triple on the face of `t.σ` with the
vertices `j (a i) < ⋯ < j (a (i + 1))` and the generators `p i` and `p (i + 1)`. -/
@[expose] def factor (i : Fin s.m) : Triple P :=
  t.restrict (s.factorEmb i) (s.factorEmb_zero i) (s.factorEmb_last i) (s.p i.castSucc)
    (s.p i.succ) fun h ↦ s.lt i (by
      have := s.a_castSucc_le_succ i; ext; omega)

@[simp]
lemma n_factor (i : Fin s.m) : (s.factor i).n = (s.a i.succ : ℕ) - s.a i.castSucc := (rfl)

@[simp]
lemma σ_factor (i : Fin s.m) : (s.factor i).σ = face t.σ (s.factorEmb i) := (rfl)

lemma p_factor_heq (i : Fin s.m) : (s.factor i).p ≍ s.p i.castSucc :=
  Triple.p_restrict_heq ..

lemma q_factor_heq (i : Fin s.m) : (s.factor i).q ≍ s.p i.succ :=
  Triple.q_restrict_heq ..

@[simp]
lemma a_p_factor (i : Fin s.m) : P.a (s.factor i).p = P.a (s.p i.castSucc) :=
  Triple.a_p_restrict ..

@[simp]
lemma a_q_factor (i : Fin s.m) : P.a (s.factor i).q = P.a (s.p i.succ) :=
  Triple.a_q_restrict ..

@[simp]
lemma gr_p_factor (i : Fin s.m) : P.gr (s.factor i).p = P.gr (s.p i.castSucc) :=
  Triple.gr_p_restrict ..

@[simp]
lemma gr_q_factor (i : Fin s.m) : P.gr (s.factor i).q = P.gr (s.p i.succ) :=
  Triple.gr_q_restrict ..

/-- The factors of a stratum, in order: the triples `(σ|[j (a (i - 1)) … j (a i)], p (i - 1), p i)`
for `1 ≤ i ≤ m`. -/
def factors : List (Triple P) := List.ofFn s.factor

lemma factors_def : s.factors = List.ofFn s.factor := (rfl)

@[simp]
lemma length_factors : s.factors.length = s.m := List.length_ofFn

@[simp]
lemma getElem_factors (i : ℕ) (hi : i < s.factors.length) :
    s.factors[i] = s.factor ⟨i, by simpa using hi⟩ := List.getElem_ofFn ..

@[simp]
lemma mem_factors {t' : Triple P} : t' ∈ s.factors ↔ ∃ i, s.factor i = t' := List.mem_ofFn' ..

/-- The dimensions of the factors of a stratum add up to `ℓ`. -/
lemma sum_map_n_factors : (s.factors.map Triple.n).sum = s.ℓ := by
  rw [factors_def, List.map_ofFn, List.sum_ofFn]
  apply Nat.cast_injective (R := ℤ)
  have := Fin.sum_univ_succ_sub_castSucc fun i ↦ ((s.a i : ℕ) : ℤ)
  simp only [s.a_zero, s.a_last, Fin.val_zero, Fin.val_last, Nat.cast_zero, sub_zero] at this
  rw [Nat.cast_sum, ← this]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Nat.cast_sub (s.a_castSucc_le_succ i)]

/-- The codimension `(m - 1) + (n - ℓ)` of a stratum, with `m` factors on `ℓ + 1` of the
`n + 1` vertices of `t.σ`. -/
def codim : ℕ := (s.m - 1) + (t.n - s.ℓ)

lemma codim_def : s.codim = (s.m - 1) + (t.n - s.ℓ) := (rfl)

variable (t) in
/-- The top stratum of a triple: all the vertices of `t.σ` and a single factor, `t` itself. -/
def top : Stratum t where
  ℓ := t.n
  j := RelEmbedding.refl _
  j_zero := rfl
  j_last := rfl
  m := 1
  one_le_m := le_rfl
  a := ⟨fun i ↦ if i = 0 then 0 else Fin.last t.n, by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all⟩
  a_zero := rfl
  a_last := rfl
  p i := if h : i = 0 then
      P.cast (congrArg (vertex t.σ) (ite_eq_left h).symm) t.p
    else P.cast (congrArg (vertex t.σ) (ite_eq_right h).symm) t.q
  p_zero := by simp only [dite_true]; exact Generators.cast_heq _ _
  p_last := by
    simp only [Fin.last_eq_zero_iff, one_ne_zero, dite_false]; exact Generators.cast_heq _ _
  lt i h := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hn : t.n = 0 := by
      have : (if (0 : Fin 2) = 0 then (0 : Fin (t.n + 1)) else Fin.last t.n) =
          if (1 : Fin 2) = 0 then 0 else Fin.last t.n := h
      simp [Fin.ext_iff] at this
      omega
    simpa using t.lt hn

@[simp]
lemma ℓ_top : (top t).ℓ = t.n := (rfl)

@[simp]
lemma m_top : (top t).m = 1 := (rfl)

@[simp]
lemma val_j_top (k : Fin ((top t).ℓ + 1)) : ((top t).j k : ℕ) = k := (rfl)

lemma val_a_top (i : Fin ((top t).m + 1)) :
    ((top t).a i : ℕ) = if i = 0 then 0 else t.n := by
  split_ifs with h
  · rw [h, a_zero, Fin.val_zero]
  · obtain rfl : i = Fin.last _ := by
      have := i.isLt
      simp only [Fin.ext_iff, Fin.val_zero, m_top, Fin.val_last] at h this ⊢
      omega
    rw [a_last, Fin.val_last, ℓ_top]

@[simp]
lemma codim_top : (top t).codim = 0 := by simp [codim_def]

lemma factor_top (i : Fin (top t).m) : (top t).factor i = t := by
  rcases i with ⟨_ | k, hk⟩
  swap; · simp at hk
  have hn : ((top t).factor ⟨0, hk⟩).n = t.n := by simp [val_a_top]
  have hσ : ∀ (d : ℕ) (e : Fin (d + 1) ↪o Fin (t.n + 1)), d = t.n → face t.σ e ≍ t.σ := by
    rintro d e rfl
    rw [face_eq_self]
  exact Triple.ext hn (hσ _ _ hn) (((top t).p_factor_heq _).trans (top t).p_zero)
    (((top t).q_factor_heq _).trans (top t).p_last)

@[simp]
lemma factors_top : (top t).factors = [t] := by
  simp [factors_def, List.ofFn_succ, factor_top]

/-! ### Vertices and cut pairs of a stratum -/

/-- The vertices of `t.σ` that a stratum keeps: the range of `s.j`. -/
def vertices : Set (Fin (t.n + 1)) := Set.range s.j

lemma vertices_def : s.vertices = Set.range s.j := (rfl)

@[simp]
lemma mem_vertices {v : Fin (t.n + 1)} : v ∈ s.vertices ↔ ∃ k, s.j k = v := Iff.rfl

lemma j_mem_vertices (k : Fin (s.ℓ + 1)) : s.j k ∈ s.vertices := ⟨k, rfl⟩

@[simp high]
lemma zero_mem_vertices : 0 ∈ s.vertices := ⟨0, s.j_zero⟩

@[simp high]
lemma last_mem_vertices : Fin.last t.n ∈ s.vertices := ⟨Fin.last s.ℓ, s.j_last⟩

@[simp]
lemma vertices_top : (top t).vertices = Set.univ :=
  Set.eq_univ_of_forall fun v ↦ ⟨v, rfl⟩

/-- The `i`-th cut pair of a stratum: the cut point `s.j (s.a i)`, as a vertex of `t.σ`, together
with the generator `s.p i` over it. -/
def cut (i : Fin (s.m + 1)) : Σ v : Fin (t.n + 1), P.P (vertex t.σ v) := ⟨s.j (s.a i), s.p i⟩

lemma cut_def (i : Fin (s.m + 1)) : s.cut i = ⟨s.j (s.a i), s.p i⟩ := (rfl)

@[simp]
lemma cut_fst (i : Fin (s.m + 1)) : (s.cut i).1 = s.j (s.a i) := (rfl)

/-- The first cut pair of a stratum is the first vertex with the generator `t.p`. -/
@[simp]
lemma cut_zero : s.cut 0 = ⟨0, t.p⟩ :=
  Sigma.ext ((congrArg s.j s.a_zero).trans s.j_zero) s.p_zero

/-- The last cut pair of a stratum is the last vertex with the generator `t.q`. -/
@[simp]
lemma cut_last : s.cut (Fin.last s.m) = ⟨Fin.last t.n, t.q⟩ :=
  Sigma.ext ((congrArg s.j s.a_last).trans s.j_last) s.p_last

/-- The cut pairs of a stratum: the range of `s.cut`. -/
def cuts : Set (Σ v : Fin (t.n + 1), P.P (vertex t.σ v)) := Set.range s.cut

lemma cuts_def : s.cuts = Set.range s.cut := (rfl)

@[simp]
lemma mem_cuts {x : Σ v : Fin (t.n + 1), P.P (vertex t.σ v)} :
    x ∈ s.cuts ↔ ∃ i, s.cut i = x := Iff.rfl

lemma cut_mem_cuts (i : Fin (s.m + 1)) : s.cut i ∈ s.cuts := ⟨i, rfl⟩

@[simp high]
lemma zero_mem_cuts : (⟨0, t.p⟩ : Σ v, P.P (vertex t.σ v)) ∈ s.cuts := ⟨0, s.cut_zero⟩

@[simp high]
lemma last_mem_cuts : (⟨Fin.last t.n, t.q⟩ : Σ v, P.P (vertex t.σ v)) ∈ s.cuts :=
  ⟨Fin.last s.m, s.cut_last⟩

/-- The cut pairs of the top stratum are the first vertex with `t.p` and the last vertex with
`t.q`. -/
@[simp]
lemma cuts_top : (top t).cuts = {⟨0, t.p⟩, ⟨Fin.last t.n, t.q⟩} := by
  refine Set.Subset.antisymm ?_ (Set.insert_subset_iff.2
    ⟨(top t).zero_mem_cuts, Set.singleton_subset_iff.2 (top t).last_mem_cuts⟩)
  rintro _ ⟨i, rfl⟩
  obtain rfl | rfl : i = 0 ∨ i = Fin.last (top t).m := by
    rcases i with ⟨_ | _ | k, hk⟩
    · exact .inl rfl
    · exact .inr rfl
    · simp at hk
  · exact .inl (top t).cut_zero
  · exact .inr (top t).cut_last

/-! ### Strata of codimension zero -/

/-- A stratum with a single factor that keeps every vertex of `t.σ` is the top stratum. -/
lemma eq_top_of_m_eq_one_of_ℓ_eq (hm : s.m = 1) (hℓ : s.ℓ = t.n) : s = top t := by
  obtain ⟨ℓ, j, j_zero, j_last, m, one_le_m, a, a_zero, a_last, p, p_zero, p_last, lt⟩ := s
  dsimp only at hm hℓ
  subst hm hℓ
  obtain rfl : j = RelEmbedding.refl _ := by
    ext k
    exact congrArg Fin.val (congrFun j.strictMono.eq_id k)
  obtain rfl : a = (top t).a := by
    ext i
    rcases i with ⟨_ | _ | k, hk⟩
    · exact congrArg Fin.val (a_zero.trans (top t).a_zero.symm)
    · exact congrArg Fin.val (a_last.trans (top t).a_last.symm)
    · omega
  obtain rfl : p = (top t).p := by
    funext i
    rcases i with ⟨_ | _ | k, hk⟩
    · exact eq_of_heq (p_zero.trans (top t).p_zero.symm)
    · exact eq_of_heq (p_last.trans (top t).p_last.symm)
    · omega
  -- every field is now that of `top t`, by its definition
  rfl

/-- A stratum has codimension zero exactly when it is the top stratum. -/
lemma codim_eq_zero_iff : s.codim = 0 ↔ s = top t := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ codim_top⟩
  have := s.one_le_m
  have := s.ℓ_le
  rw [codim_def] at h
  exact s.eq_top_of_m_eq_one_of_ℓ_eq (by omega) (by omega)

variable {t' t₁ t₂ : Triple P} {k : ℕ}

/-! #### The stratum from a face map -/

/-- The stratum of `t` that a stratum `s` of the source `t'` of the face map of `t` at `k`
gives: the same cut points and generators, with the vertices of `s` carried into `t.σ` along
`h.emb`, which omits the vertex `k`. -/
def face (h : t.IsFace k t') (s : Stratum t') : Stratum t where
  ℓ := s.ℓ
  j := s.j.trans h.emb
  j_zero := by rw [RelEmbedding.trans_apply, s.j_zero, h.emb_zero]
  j_last := by rw [RelEmbedding.trans_apply, s.j_last, h.emb_last]
  m := s.m
  one_le_m := s.one_le_m
  a := s.a
  a_zero := s.a_zero
  a_last := s.a_last
  p i := P.cast (h.vertex_eq _) (s.p i)
  p_zero := (Generators.cast_heq _ _).trans (s.p_zero.trans h.p_heq)
  p_last := (Generators.cast_heq _ _).trans (s.p_last.trans h.q_heq)
  lt i hi := (Generators.a_cast _ _).trans_lt
    ((s.lt i hi).trans_eq (Generators.a_cast _ _).symm)

section face

variable (h : t.IsFace k t') (s : Stratum t')

@[simp]
lemma ℓ_face : (s.face h).ℓ = s.ℓ := (rfl)

@[simp]
lemma m_face : (s.face h).m = s.m := (rfl)

/-- The vertices of `s.face h` are those of `s`, carried into `t.σ` by `h.emb`. -/
@[simp]
lemma j_face (i : Fin ((s.face h).ℓ + 1)) :
    (s.face h).j i = h.emb (s.j (Fin.cast (congrArg (· + 1) (s.ℓ_face h)) i)) := (rfl)

/-- The cut points of `s.face h` are those of `s`. -/
@[simp]
lemma val_a_face (i : Fin ((s.face h).m + 1)) :
    ((s.face h).a i : ℕ) = s.a (Fin.cast (congrArg (· + 1) (s.m_face h)) i) := (rfl)

/-- The generators of `s.face h` are those of `s`. -/
lemma p_face_heq (i : Fin ((s.face h).m + 1)) :
    (s.face h).p i ≍ s.p (Fin.cast (congrArg (· + 1) (s.m_face h)) i) :=
  Generators.cast_heq (h.vertex_eq _) _

/-- The cut vertices of `s.face h` are those of `s`, carried into `t.σ` by `h.emb`. -/
lemma j_a_face (i : Fin ((s.face h).m + 1)) :
    (s.face h).j ((s.face h).a i) =
      h.emb (s.j (s.a (Fin.cast (congrArg (· + 1) (s.m_face h)) i))) := by
  rw [j_face]
  exact congrArg (fun x ↦ h.emb (s.j x)) (Fin.ext ((Fin.val_cast ..).trans (val_a_face h s i)))

/-- The vertices of `s.face h` are those of `s`, carried into `t.σ`. -/
lemma vertices_face : (s.face h).vertices = h.emb '' s.vertices := by
  rw [vertices_def, vertices_def,
    show ⇑(s.face h).j = h.emb ∘ s.j ∘ finCongr (congrArg (· + 1) (s.ℓ_face h)) from
    funext (j_face h s), Set.range_comp, Function.Surjective.range_comp (finCongr _).surjective]

/-- The cut vertices of `s.face h` are those of `s`, carried into `t.σ`. -/
lemma range_j_comp_a_face : Set.range ((s.face h).j ∘ (s.face h).a) =
    h.emb '' Set.range (s.j ∘ s.a) := by
  rw [show (s.face h).j ∘ (s.face h).a =
      h.emb ∘ (s.j ∘ s.a) ∘ finCongr (congrArg (· + 1) (s.m_face h)) from
    funext (j_a_face h s), Set.range_comp, Function.Surjective.range_comp (finCongr _).surjective]

/-- The cut pairs of `s.face h`, each a cut vertex with its generator, are those of `s`,
carried into `t.σ` along `h.emb`. -/
lemma cuts_face :
    (s.face h).cuts = Sigma.map h.emb (fun v ↦ P.cast (h.vertex_eq v)) '' s.cuts := by
  rw [cuts_def, cuts_def, ← Function.Surjective.range_comp
    (finCongr (congrArg (· + 1) (s.m_face h))).surjective, ← Set.range_comp]
  refine congrArg Set.range (funext fun i ↦ ?_)
  rw [Function.comp_apply, cut_def, Function.comp_apply, cut_def]
  exact Sigma.ext (j_a_face h s i)
    ((s.p_face_heq h i).trans (Generators.cast_heq (h.vertex_eq _) _).symm)

/-- A face map raises the codimension by one. -/
@[simp]
lemma codim_face : (s.face h).codim = s.codim + 1 := by
  have := h.n_eq; have := s.ℓ_le
  simp only [codim_def, m_face, ℓ_face]; omega

/-- The factors of `s.face h` are those of `s`. -/
lemma factor_face (i : Fin (s.face h).m) :
    (s.face h).factor i = s.factor (Fin.cast (s.m_face h) i) := by
  have e₁ := val_a_face h s i.castSucc
  have e₂ := val_a_face h s i.succ
  rw [show Fin.cast (congrArg (· + 1) (s.m_face h)) i.castSucc =
      (Fin.cast (s.m_face h) i).castSucc from Fin.ext (by simp)] at e₁
  rw [show Fin.cast (congrArg (· + 1) (s.m_face h)) i.succ =
      (Fin.cast (s.m_face h) i).succ from Fin.ext (by simp)] at e₂
  have hn : ((s.face h).factor i).n = (s.factor (Fin.cast (s.m_face h) i)).n := by
    rw [n_factor, n_factor, e₁, e₂]
  refine Triple.ext hn ?_ ?_ ?_
  · rw [σ_factor, σ_factor, ← h.face_emb, face_face]
    refine face_heq_face _ _ _ hn fun x ↦ ?_
    rw [factorEmb_apply, j_face, RelEmbedding.coe_trans, Function.comp_apply, factorEmb_apply]
    exact congrArg (fun y ↦ h.emb (s.j y)) (Fin.ext (by simp [e₁]))
  · exact ((s.face h).p_factor_heq i).trans ((s.p_face_heq h _).trans
      ((congr_arg_heq s.p (Fin.ext (by simp))).trans (s.p_factor_heq _).symm))
  · exact ((s.face h).q_factor_heq i).trans ((s.p_face_heq h _).trans
      ((congr_arg_heq s.p (Fin.ext (by simp))).trans (s.q_factor_heq _).symm))

/-- The factors of `s.face h` are those of `s`. -/
@[simp]
lemma factors_face : (s.face h).factors = s.factors := by
  rw [factors_def, factors_def, List.ofFn_congr (s.m_face h)]
  congr 1; funext i; simp [factor_face]

end face

/-! #### The stratum from a product map -/

section prod

open TauCeti.SimplexCategory

variable (h : t.IsProd t₁ t₂) (s₁ : Stratum t₁) (s₂ : Stratum t₂)

/-- The vertices of `prod h s₁ s₂`: the gluing `EndpointGluing.map` of `s₁.j`, which keeps the
last vertex, to `s₂.j`, which keeps the first, so that those of `s₂` are shifted by `t₁.n`. -/
private def prodJ : Fin (s₁.ℓ + s₂.ℓ + 1) → Fin (t.n + 1) := fun i ↦
  Fin.cast (congrArg (· + 1) h.n_eq)
    ((EndpointGluing.map (TopPreserving.homMk (SimplexCategory.Hom.mk s₁.j.toOrderHom) s₁.j_last)
      (BotPreserving.homMk (SimplexCategory.Hom.mk s₂.j.toOrderHom) s₂.j_zero)).toOrderHom i)

private lemma val_prodJ_of_le {i : Fin (s₁.ℓ + s₂.ℓ + 1)} (hi : (i : ℕ) ≤ s₁.ℓ) :
    (prodJ h s₁ s₂ i : ℕ) = s₁.j ⟨i, by omega⟩ := by
  simp only [prodJ, Fin.val_cast]
  rw [EndpointGluing.map_toOrderHom_val_of_le]
  · simp
  · exact hi

private lemma val_prodJ_of_ge {i : Fin (s₁.ℓ + s₂.ℓ + 1)} (hi : s₁.ℓ ≤ (i : ℕ)) :
    (prodJ h s₁ s₂ i : ℕ) = t₁.n + s₂.j ⟨i - s₁.ℓ, by omega⟩ := by
  simp only [prodJ, Fin.val_cast]
  rw [EndpointGluing.map_toOrderHom_val_of_ge]
  · simp
  · exact hi

private lemma prodJ_strictMono : StrictMono (prodJ h s₁ s₂) := by
  refine Fin.strictMono_iff_lt_succ.2 fun i ↦ Fin.lt_def.2 ?_
  have := i.isLt
  by_cases hi : (i : ℕ) < s₁.ℓ
  · rw [val_prodJ_of_le h s₁ s₂ (by simp; omega), val_prodJ_of_le h s₁ s₂ (by simp; omega)]
    exact s₁.j.strictMono (Fin.lt_def.2 (by simp))
  · rw [val_prodJ_of_ge h s₁ s₂ (by simp; omega), val_prodJ_of_ge h s₁ s₂ (by simp; omega)]
    exact Nat.add_lt_add_left (s₂.j.strictMono (Fin.lt_def.2 (by simp; omega))) _

/-- The cut points of `prod h s₁ s₂`: the gluing `EndpointGluing.map` of `s₁.a` to `s₂.a`, so
that those of `s₂` are shifted by `s₁.ℓ`. -/
private def prodA : Fin (s₁.m + s₂.m + 1) →o Fin (s₁.ℓ + s₂.ℓ + 1) :=
  (EndpointGluing.map (TopPreserving.homMk (SimplexCategory.Hom.mk s₁.a) s₁.a_last)
    (BotPreserving.homMk (SimplexCategory.Hom.mk s₂.a) s₂.a_zero)).toOrderHom

-- `EndpointGluing.map_toOrderHom_val_of_le/_of_ge` at `prodA`: the generators of `prod` and the
-- proofs of its fields need them before `val_a_prod_of_le/_of_ge` can be stated.
private lemma val_prodA_of_le {i : Fin (s₁.m + s₂.m + 1)} (hi : (i : ℕ) ≤ s₁.m) :
    (prodA s₁ s₂ i : ℕ) = s₁.a ⟨i, by omega⟩ := by
  rw [prodA, EndpointGluing.map_toOrderHom_val_of_le]
  · simp
  · exact hi

private lemma val_prodA_of_ge {i : Fin (s₁.m + s₂.m + 1)} (hi : s₁.m ≤ (i : ℕ)) :
    (prodA s₁ s₂ i : ℕ) = s₁.ℓ + s₂.a ⟨i - s₁.m, by omega⟩ := by
  rw [prodA, EndpointGluing.map_toOrderHom_val_of_ge]
  · simp
  · exact hi

private lemma vertex_prod_left {i : Fin (s₁.m + s₂.m + 1)} (hi : (i : ℕ) ≤ s₁.m) :
    vertex t₁.σ (s₁.j (s₁.a ⟨i, by omega⟩)) = vertex t.σ (prodJ h s₁ s₂ (prodA s₁ s₂ i)) := by
  have := (s₁.a ⟨i, by omega⟩).isLt
  rw [h.vertex_left]; congr 1; ext
  rw [Triple.IsProd.val_embLeft, val_prodJ_of_le h s₁ s₂ (by rw [val_prodA_of_le s₁ s₂ hi]; omega)]
  congr 3; exact Fin.ext (val_prodA_of_le s₁ s₂ hi).symm

private lemma vertex_prod_right {i : Fin (s₁.m + s₂.m + 1)} (hi : s₁.m ≤ (i : ℕ)) :
    vertex t₂.σ (s₂.j (s₂.a ⟨i - s₁.m, by omega⟩)) =
      vertex t.σ (prodJ h s₁ s₂ (prodA s₁ s₂ i)) := by
  rw [h.vertex_right]; congr 1; ext
  rw [Triple.IsProd.val_embRight, val_prodJ_of_ge h s₁ s₂ (by rw [val_prodA_of_ge s₁ s₂ hi]; omega)]
  congr 3; exact Fin.ext (by simp only [val_prodA_of_ge s₁ s₂ hi]; omega)

/-- The generators of `prod h s₁ s₂`: those of `s₁`, followed by those of `s₂` after the
first; the last generator of `s₁` and the first of `s₂` are both the generator of the cut. -/
private def prodP (i : Fin (s₁.m + s₂.m + 1)) : P.P (vertex t.σ (prodJ h s₁ s₂ (prodA s₁ s₂ i))) :=
  if hi : (i : ℕ) ≤ s₁.m then P.cast (vertex_prod_left h s₁ s₂ hi) (s₁.p ⟨i, by omega⟩)
  else P.cast (vertex_prod_right h s₁ s₂ (by omega)) (s₂.p ⟨i - s₁.m, by omega⟩)

private lemma prodP_heq_of_le {i : Fin (s₁.m + s₂.m + 1)} (hi : (i : ℕ) ≤ s₁.m) :
    prodP h s₁ s₂ i ≍ s₁.p ⟨i, by omega⟩ := by
  simp only [prodP, hi, ↓reduceDIte]; exact Generators.cast_heq _ _

private lemma prodP_heq_of_ge {i : Fin (s₁.m + s₂.m + 1)} (hi : s₁.m ≤ (i : ℕ)) :
    prodP h s₁ s₂ i ≍ s₂.p ⟨i - s₁.m, by omega⟩ := by
  rcases hi.lt_or_eq with hi | hi
  · simp only [prodP, hi.not_ge, ↓reduceDIte]; exact Generators.cast_heq _ _
  · refine (prodP_heq_of_le h s₁ s₂ hi.ge).trans ?_
    have h₁ : (⟨i, by omega⟩ : Fin (s₁.m + 1)) = Fin.last _ := Fin.ext hi.symm
    have h₂ : (⟨i - s₁.m, by omega⟩ : Fin (s₂.m + 1)) = 0 := Fin.ext (by simp; omega)
    rw [h₁, h₂]
    exact s₁.p_last.trans (h.q_heq_p.trans s₂.p_zero.symm)

private lemma a_prodP_of_le {i : Fin (s₁.m + s₂.m + 1)} (hi : (i : ℕ) ≤ s₁.m) :
    P.a (prodP h s₁ s₂ i) = P.a (s₁.p ⟨i, by omega⟩) :=
  Generators.a_eq_of_heq (vertex_prod_left h s₁ s₂ hi).symm (prodP_heq_of_le h s₁ s₂ hi)

private lemma a_prodP_of_ge {i : Fin (s₁.m + s₂.m + 1)} (hi : s₁.m ≤ (i : ℕ)) :
    P.a (prodP h s₁ s₂ i) = P.a (s₂.p ⟨i - s₁.m, by omega⟩) :=
  Generators.a_eq_of_heq (vertex_prod_right h s₁ s₂ hi).symm (prodP_heq_of_ge h s₁ s₂ hi)

/-- The stratum of `t` that strata `s₁` and `s₂` of the two sources `t₁` and `t₂` of a product
map into `t` give: the vertices and cut points of `s₁`, followed by those of `s₂` shifted by
`t₁.n`, so that the vertex `t₁.n`, with the generator of the cut, becomes a cut point. -/
def prod : Stratum t where
  ℓ := s₁.ℓ + s₂.ℓ
  j := OrderEmbedding.ofStrictMono _ (prodJ_strictMono h s₁ s₂)
  j_zero := by
    ext
    rw [OrderEmbedding.coe_ofStrictMono, val_prodJ_of_le h s₁ s₂ (Nat.zero_le _)]
    simp [s₁.j_zero]
  j_last := by
    have := h.n_eq
    ext
    rw [OrderEmbedding.coe_ofStrictMono, val_prodJ_of_ge h s₁ s₂ (by simp)]
    simp only [Fin.val_last, Nat.add_sub_cancel_left]
    rw [show (⟨s₂.ℓ, by omega⟩ : Fin (s₂.ℓ + 1)) = Fin.last _ from rfl, s₂.j_last, Fin.val_last]
    omega
  m := s₁.m + s₂.m
  one_le_m := by have := s₁.one_le_m; omega
  a := prodA s₁ s₂
  a_zero := by
    ext
    rw [val_prodA_of_le s₁ s₂ (Nat.zero_le _)]
    simp [s₁.a_zero]
  a_last := by
    ext
    rw [val_prodA_of_ge s₁ s₂ (by simp)]
    simp only [Fin.val_last, Nat.add_sub_cancel_left]
    rw [show (⟨s₂.m, by omega⟩ : Fin (s₂.m + 1)) = Fin.last _ from rfl, s₂.a_last, Fin.val_last]
  p := prodP h s₁ s₂
  p_zero := (prodP_heq_of_le h s₁ s₂ (by simp)).trans (s₁.p_zero.trans h.p_heq)
  p_last := (prodP_heq_of_ge h s₁ s₂ (by simp)).trans
    ((congr_arg_heq s₂.p (Fin.ext (by simp))).trans (s₂.p_last.trans h.q_heq))
  lt i hi := by
    have hi' : (prodA s₁ s₂ i.castSucc : ℕ) = prodA s₁ s₂ i.succ := congrArg Fin.val hi
    by_cases hm : (i : ℕ) < s₁.m
    · have h₁ : (i.castSucc : ℕ) ≤ s₁.m := by simp; omega
      have h₂ : (i.succ : ℕ) ≤ s₁.m := by simp; omega
      refine (a_prodP_of_le h s₁ s₂ h₁).trans_lt
        (lt_of_lt_of_eq ?_ (a_prodP_of_le h s₁ s₂ h₂).symm)
      refine s₁.lt ⟨i, hm⟩ (Fin.ext ?_)
      rw [val_prodA_of_le s₁ s₂ h₁, val_prodA_of_le s₁ s₂ h₂] at hi'
      exact hi'
    · have h₁ : s₁.m ≤ (i.castSucc : ℕ) := by simp; omega
      have h₂ : s₁.m ≤ (i.succ : ℕ) := by simp; omega
      refine (a_prodP_of_ge h s₁ s₂ h₁).trans_lt
        (lt_of_lt_of_eq ?_ (a_prodP_of_ge h s₁ s₂ h₂).symm)
      rw [val_prodA_of_ge s₁ s₂ h₁, val_prodA_of_ge s₁ s₂ h₂, Nat.add_left_cancel_iff] at hi'
      have := s₂.lt ⟨i - s₁.m, by omega⟩ (Fin.ext (by convert hi' using 3 <;> simp; omega))
      rwa [show (⟨i.castSucc - s₁.m, by simp; omega⟩ : Fin (s₂.m + 1)) =
          (⟨i - s₁.m, by omega⟩ : Fin s₂.m).castSucc from Fin.ext (by simp),
        show (⟨i.succ - s₁.m, by simp; omega⟩ : Fin (s₂.m + 1)) =
          (⟨i - s₁.m, by omega⟩ : Fin s₂.m).succ from Fin.ext (by simp; omega)]

@[simp]
lemma ℓ_prod : (prod h s₁ s₂).ℓ = s₁.ℓ + s₂.ℓ := (rfl)

@[simp]
lemma m_prod : (prod h s₁ s₂).m = s₁.m + s₂.m := (rfl)

/-- The first vertices of `prod h s₁ s₂` are those of `s₁`. -/
lemma val_j_prod_of_le {i : Fin ((prod h s₁ s₂).ℓ + 1)} (hi : (i : ℕ) ≤ s₁.ℓ) :
    ((prod h s₁ s₂).j i : ℕ) = s₁.j ⟨i, by omega⟩ :=
  val_prodJ_of_le h s₁ s₂ hi

/-- The last vertices of `prod h s₁ s₂` are those of `s₂`, shifted by `t₁.n`. -/
lemma val_j_prod_of_ge {i : Fin ((prod h s₁ s₂).ℓ + 1)} (hi : s₁.ℓ ≤ (i : ℕ)) :
    ((prod h s₁ s₂).j i : ℕ) =
      t₁.n + s₂.j ⟨i - s₁.ℓ, by have := i.isLt; have := ℓ_prod h s₁ s₂; omega⟩ :=
  val_prodJ_of_ge h s₁ s₂ hi

/-- The first cut points of `prod h s₁ s₂` are those of `s₁`. -/
lemma val_a_prod_of_le {i : Fin ((prod h s₁ s₂).m + 1)} (hi : (i : ℕ) ≤ s₁.m) :
    ((prod h s₁ s₂).a i : ℕ) = s₁.a ⟨i, by omega⟩ :=
  val_prodA_of_le s₁ s₂ hi

/-- The last cut points of `prod h s₁ s₂` are those of `s₂`, shifted by `s₁.ℓ`. -/
lemma val_a_prod_of_ge {i : Fin ((prod h s₁ s₂).m + 1)} (hi : s₁.m ≤ (i : ℕ)) :
    ((prod h s₁ s₂).a i : ℕ) =
      s₁.ℓ + s₂.a ⟨i - s₁.m, by have := i.isLt; have := m_prod h s₁ s₂; omega⟩ :=
  val_prodA_of_ge s₁ s₂ hi

/-- The first generators of `prod h s₁ s₂` are those of `s₁`. -/
lemma p_prod_heq_of_le {i : Fin ((prod h s₁ s₂).m + 1)} (hi : (i : ℕ) ≤ s₁.m) :
    (prod h s₁ s₂).p i ≍ s₁.p ⟨i, by omega⟩ :=
  prodP_heq_of_le h s₁ s₂ hi

/-- The last generators of `prod h s₁ s₂` are those of `s₂`; the generator at the cut `t₁.n`
is both the last of `s₁` and the first of `s₂`. -/
lemma p_prod_heq_of_ge {i : Fin ((prod h s₁ s₂).m + 1)} (hi : s₁.m ≤ (i : ℕ)) :
    (prod h s₁ s₂).p i ≍
      s₂.p ⟨i - s₁.m, by have := i.isLt; have := m_prod h s₁ s₂; omega⟩ :=
  prodP_heq_of_ge h s₁ s₂ hi

/-- A product map adds the codimensions of its two strata, and one more for the new cut. -/
@[simp]
lemma codim_prod : (prod h s₁ s₂).codim = s₁.codim + s₂.codim + 1 := by
  have := h.n_eq; have := s₁.ℓ_le; have := s₂.ℓ_le; have := s₁.one_le_m; have := s₂.one_le_m
  simp only [codim_def, m_prod, ℓ_prod]; omega

/-- The first factors of `prod h s₁ s₂` are those of `s₁`. -/
lemma factor_prod_of_lt (i : Fin (prod h s₁ s₂).m) (hi : (i : ℕ) < s₁.m) :
    (prod h s₁ s₂).factor i = s₁.factor ⟨i, hi⟩ := by
  have h₁ : (i.castSucc : ℕ) ≤ s₁.m := by simp; omega
  have h₂ : (i.succ : ℕ) ≤ s₁.m := by simp; omega
  have e₁ := val_a_prod_of_le h s₁ s₂ h₁
  have e₂ := val_a_prod_of_le h s₁ s₂ h₂
  have hn : ((prod h s₁ s₂).factor i).n = (s₁.factor ⟨i, hi⟩).n := by
    rw [n_factor, n_factor, e₁, e₂]; rfl
  refine Triple.ext hn ?_ ?_ ?_
  · rw [σ_factor, σ_factor, ← h.face_embLeft, face_face]
    refine face_heq_face _ _ _ hn fun x ↦ Fin.ext ?_
    have := (s₁.a ⟨_, Nat.lt_succ_of_le h₂⟩).isLt
    have := x.isLt
    simp only [n_factor] at hn
    rw [factorEmb_apply]
    refine (val_j_prod_of_le h s₁ s₂ (by simp only [e₁, e₂] at hn this ⊢; omega)).trans ?_
    rw [RelEmbedding.coe_trans, Function.comp_apply, Triple.IsProd.val_embLeft, factorEmb_apply]
    congr 3
    simp [e₁]
  · exact ((prod h s₁ s₂).p_factor_heq _).trans ((p_prod_heq_of_le h s₁ s₂ h₁).trans
      ((congr_arg_heq s₁.p (Fin.ext (by simp))).trans (s₁.p_factor_heq _).symm))
  · exact ((prod h s₁ s₂).q_factor_heq _).trans ((p_prod_heq_of_le h s₁ s₂ h₂).trans
      ((congr_arg_heq s₁.p (Fin.ext (by simp))).trans (s₁.q_factor_heq _).symm))

/-- The last factors of `prod h s₁ s₂` are those of `s₂`. -/
lemma factor_prod_of_ge (i : Fin (prod h s₁ s₂).m) (hi : s₁.m ≤ (i : ℕ)) :
    (prod h s₁ s₂).factor i = s₂.factor ⟨i - s₁.m, by have := i.isLt; simp at this; omega⟩ := by
  have := i.isLt; simp only [m_prod] at this
  have h₁ : s₁.m ≤ (i.castSucc : ℕ) := by simp; omega
  have h₂ : s₁.m ≤ (i.succ : ℕ) := by simp; omega
  have e₁ := val_a_prod_of_ge h s₁ s₂ h₁
  have e₂ := val_a_prod_of_ge h s₁ s₂ h₂
  have i₁ : (⟨i.castSucc - s₁.m, by simp; omega⟩ : Fin (s₂.m + 1)) =
      (⟨i - s₁.m, by omega⟩ : Fin s₂.m).castSucc := Fin.ext (by simp)
  have i₂ : (⟨i.succ - s₁.m, by simp; omega⟩ : Fin (s₂.m + 1)) =
      (⟨i - s₁.m, by omega⟩ : Fin s₂.m).succ := Fin.ext (by simp; omega)
  rw [i₁] at e₁; rw [i₂] at e₂
  have hn : ((prod h s₁ s₂).factor i).n = (s₂.factor ⟨i - s₁.m, by omega⟩).n := by
    rw [n_factor, n_factor, e₁, e₂]; omega
  refine Triple.ext hn ?_ ?_ ?_
  · rw [σ_factor, σ_factor, ← h.face_embRight, face_face]
    refine face_heq_face _ _ _ hn fun x ↦ Fin.ext ?_
    have := (s₂.a (⟨i - s₁.m, by omega⟩ : Fin s₂.m).succ).isLt
    have := x.isLt
    simp only [n_factor] at hn
    rw [factorEmb_apply]
    refine (val_j_prod_of_ge h s₁ s₂ (by simp only [e₁]; omega)).trans ?_
    rw [RelEmbedding.coe_trans, Function.comp_apply, Triple.IsProd.val_embRight, factorEmb_apply]
    congr 3
    ext; simp [e₁]; omega
  · refine ((prod h s₁ s₂).p_factor_heq _).trans ((p_prod_heq_of_ge h s₁ s₂ h₁).trans ?_)
    rw [i₁]; exact (s₂.p_factor_heq _).symm
  · refine ((prod h s₁ s₂).q_factor_heq _).trans ((p_prod_heq_of_ge h s₁ s₂ h₂).trans ?_)
    rw [i₂]; exact (s₂.q_factor_heq _).symm

/-- The factors of `prod h s₁ s₂` are those of `s₁` followed by those of `s₂`. -/
@[simp]
lemma factors_prod : (prod h s₁ s₂).factors = s₁.factors ++ s₂.factors := by
  rw [factors_def, factors_def, factors_def]
  refine (List.ofFn_add (f := ((prod h s₁ s₂).factor : Fin (s₁.m + s₂.m) → Triple P))).trans ?_
  congr 1 <;> congr 1 <;> funext i
  · exact (factor_prod_of_lt h s₁ s₂ _ (by simp)).trans (congrArg s₁.factor (Fin.ext (by simp)))
  · exact (factor_prod_of_ge h s₁ s₂ _ (by simp)).trans (congrArg s₂.factor (Fin.ext (by simp)))

/-- The vertices of `prod h s₁ s₂` are those of `s₁` and those of `s₂`, carried into `t.σ`. -/
lemma vertices_prod : (prod h s₁ s₂).vertices =
    h.embLeft '' s₁.vertices ∪ h.embRight '' s₂.vertices := by
  rw [vertices_def, vertices_def, vertices_def]
  have hℓ := ℓ_prod h s₁ s₂
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : (i : ℕ) ≤ s₁.ℓ
    · exact Or.inl ⟨_, ⟨⟨i, by omega⟩, rfl⟩, Fin.ext (val_j_prod_of_le h s₁ s₂ hi).symm⟩
    · exact Or.inr ⟨_, ⟨⟨i - s₁.ℓ, by omega⟩, rfl⟩,
        Fin.ext ((val_j_prod_of_ge h s₁ s₂ (by omega)).trans (by simp)).symm⟩
  · rintro (⟨_, ⟨x, rfl⟩, rfl⟩ | ⟨_, ⟨x, rfl⟩, rfl⟩)
    · exact ⟨⟨x, by omega⟩, Fin.ext ((val_j_prod_of_le h s₁ s₂ (by simp; omega)).trans (by simp))⟩
    · exact ⟨⟨s₁.ℓ + x, by omega⟩,
        Fin.ext ((val_j_prod_of_ge h s₁ s₂ (by simp)).trans (by simp))⟩

/-- The cut vertices of `prod h s₁ s₂` up to the cut `t₁.n` are those of `s₁`. -/
lemma j_a_prod_of_le {i : Fin ((prod h s₁ s₂).m + 1)} (hi : (i : ℕ) ≤ s₁.m) :
    (prod h s₁ s₂).j ((prod h s₁ s₂).a i) = h.embLeft (s₁.j (s₁.a ⟨i, by omega⟩)) := by
  have := (s₁.a ⟨i, by omega⟩).isLt
  refine Fin.ext ((val_j_prod_of_le h s₁ s₂ (by rw [val_a_prod_of_le h s₁ s₂ hi]; omega)).trans ?_)
  rw [Triple.IsProd.val_embLeft]
  congr 2; ext; exact val_a_prod_of_le h s₁ s₂ hi

/-- The cut vertices of `prod h s₁ s₂` from the cut `t₁.n` on are those of `s₂`. -/
lemma j_a_prod_of_ge {i : Fin ((prod h s₁ s₂).m + 1)} (hi : s₁.m ≤ (i : ℕ)) :
    (prod h s₁ s₂).j ((prod h s₁ s₂).a i) =
      h.embRight (s₂.j (s₂.a ⟨i - s₁.m, by have := i.isLt; have := m_prod h s₁ s₂; omega⟩)) := by
  refine Fin.ext ((val_j_prod_of_ge h s₁ s₂
    ((Nat.le_add_right _ _).trans_eq (val_a_prod_of_ge h s₁ s₂ hi).symm)).trans ?_)
  rw [Triple.IsProd.val_embRight]
  congr 3; ext; simp [val_a_prod_of_ge h s₁ s₂ hi]

/-- The cut vertices of `prod h s₁ s₂` are those of `s₁` and those of `s₂`, carried into
`t.σ`; the last of `s₁` and the first of `s₂` both become the vertex `t₁.n`. -/
lemma range_j_comp_a_prod : Set.range ((prod h s₁ s₂).j ∘ (prod h s₁ s₂).a) =
    h.embLeft '' Set.range (s₁.j ∘ s₁.a) ∪ h.embRight '' Set.range (s₂.j ∘ s₂.a) := by
  have hm := m_prod h s₁ s₂
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : (i : ℕ) ≤ s₁.m
    · exact Or.inl ⟨_, ⟨⟨i, by omega⟩, rfl⟩, (j_a_prod_of_le h s₁ s₂ hi).symm⟩
    · exact Or.inr ⟨_, ⟨⟨i - s₁.m, by omega⟩, rfl⟩, (j_a_prod_of_ge h s₁ s₂ (by omega)).symm⟩
  · rintro (⟨_, ⟨x, rfl⟩, rfl⟩ | ⟨_, ⟨x, rfl⟩, rfl⟩)
    · exact ⟨⟨x, by omega⟩, j_a_prod_of_le h s₁ s₂ (by simp; omega)⟩
    · refine ⟨⟨s₁.m + x, by omega⟩, (j_a_prod_of_ge h s₁ s₂ (by simp)).trans ?_⟩
      simp

/-- The cut pairs of `prod h s₁ s₂`, each a cut vertex with its generator, are those of `s₁` and
those of `s₂`, carried into `t.σ`; the last pair of `s₁` and the first of `s₂` both become the
vertex `t₁.n` with the generator of the cut. -/
lemma cuts_prod :
    (prod h s₁ s₂).cuts =
      Sigma.map h.embLeft (fun v ↦ P.cast (h.vertex_left v)) '' s₁.cuts ∪
        Sigma.map h.embRight (fun v ↦ P.cast (h.vertex_right v)) '' s₂.cuts := by
  have hm := m_prod h s₁ s₂
  have hl : ∀ (i : Fin ((prod h s₁ s₂).m + 1)) (hi : (i : ℕ) ≤ s₁.m),
      (prod h s₁ s₂).cut i =
        Sigma.map h.embLeft (fun v ↦ P.cast (h.vertex_left v)) (s₁.cut ⟨i, by omega⟩) := by
    intro i hi
    rw [cut_def, cut_def]
    exact Sigma.ext (j_a_prod_of_le h s₁ s₂ hi)
      ((p_prod_heq_of_le h s₁ s₂ hi).trans (Generators.cast_heq (h.vertex_left _) _).symm)
  have hr : ∀ (i : Fin ((prod h s₁ s₂).m + 1)) (hi : s₁.m ≤ (i : ℕ)),
      (prod h s₁ s₂).cut i =
        Sigma.map h.embRight (fun v ↦ P.cast (h.vertex_right v))
          (s₂.cut ⟨i - s₁.m, by omega⟩) := by
    intro i hi
    rw [cut_def, cut_def]
    exact Sigma.ext (j_a_prod_of_ge h s₁ s₂ hi)
      ((p_prod_heq_of_ge h s₁ s₂ hi).trans (Generators.cast_heq (h.vertex_right _) _).symm)
  rw [cuts_def, cuts_def, cuts_def]
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : (i : ℕ) ≤ s₁.m
    · exact Or.inl ⟨_, ⟨⟨i, by omega⟩, rfl⟩, (hl i hi).symm⟩
    · exact Or.inr ⟨_, ⟨⟨i - s₁.m, by omega⟩, rfl⟩, (hr i (by omega)).symm⟩
  · rintro (⟨_, ⟨x, rfl⟩, rfl⟩ | ⟨_, ⟨x, rfl⟩, rfl⟩)
    · exact ⟨⟨x, by omega⟩, hl _ (by simp; omega)⟩
    · refine ⟨⟨s₁.m + x, by omega⟩, (hr _ (by simp)).trans ?_⟩
      exact congrArg _ (congrArg s₂.cut (Fin.ext (by simp)))

end prod

end Stratum

end SymplecticGeometry

end
