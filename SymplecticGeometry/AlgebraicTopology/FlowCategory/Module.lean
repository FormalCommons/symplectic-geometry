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
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence
import SymplecticGeometry.Data.Sigma.Basic
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.SuccAbove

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
  action `a`; `Generators.empty Z` has no generators.
* `Triple P`: a simplex `σ` with generators `p` over its first and `q` over its last vertex,
  with `a p < a q` when `σ` is a vertex. `Triple.prodLeft`, `Triple.prodRight` and
  `Triple.face` are the triples that the product and face maps start from, and
  `Triple.IsProd`, `Triple.IsFace` say that given triples are these. The embeddings
  `Triple.IsProd.embLeft`, `Triple.IsProd.embRight` and `Triple.IsFace.emb` carry the vertices
  of the source triples into those of the target. `Triple.IsFace.emb_emb` is the
  simplicial identity for the embeddings of two face maps; `Triple.IsProd.embLeft_embLeft` and
  the lemmas after it say how the embeddings compose in the other identities of a flow module.
* `FlowModule P C`: a flow module in a monoidal category `C`, given by its objects, its product
  and face maps, and the three kinds of commutation identities among them: two products
  (`FlowModule.prod_assoc`), two faces (`FlowModule.face_face`), and a product with a face
  (`FlowModule.prod_face_left`, `FlowModule.prod_face_right`).
* `FlowModule.Hom` and the category of flow modules; `FlowModule.pullback f` along a map
  `f : Y ⟶ Z` of semisimplicial sets. The image `Triple.map f t` of a triple over the pulled-back
  generators has the same dimension, and `Triple.mapVertexOrderIso f t` reads a vertex of `t.σ`
  as one of `(t.map f).σ`.
* `FlowModule.support W empty`: the least set of triples that contains those whose object is
  not `empty` and is closed under the product and face maps; `FlowModule.support_eq_empty_iff`
  says that it is empty exactly when every object is `empty`.
  `FlowModule.mem_support_pullback_iff` says that a triple is in the support of `W.pullback f`
  exactly when its image under `f` is in the support of `W`; for the reverse direction,
  `Triple.IsProd.exists_of_map` and `Triple.IsFace.exists_of_map` lift the product and face maps
  into `t.map f` to maps into `t`.

The strata of a triple are in `SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.Basic`.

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

/-- Carrying a vertex with a generator over it along `f` and then along `g`, transporting the
generator each time, is carrying it along a map `k` that agrees with `g ∘ f`. -/
lemma sigma_map_cast_sigma_map_cast {α β γ : Type*} {u : α → Z.obj (op ⦋0⦌ₛ)}
    {v : β → Z.obj (op ⦋0⦌ₛ)} {w : γ → Z.obj (op ⦋0⦌ₛ)} {f : α → β} {g : β → γ} {k : α → γ}
    (hf : ∀ x, u x = v (f x)) (hg : ∀ y, v y = w (g y)) (hgf : ∀ x, g (f x) = k x)
    (x : Σ a, P.P (u a)) :
    Sigma.map g (fun y ↦ P.cast (hg y)) (Sigma.map f (fun a ↦ P.cast (hf a)) x) =
      (Sigma.map k (fun a ↦ P.cast ((hf a).trans ((hg _).trans (congrArg w (hgf a))))) x :
        Σ c, P.P (w c)) :=
  Sigma.map_map_eq_map hgf (fun _ _ ↦ (cast_heq _ _).trans ((cast_heq _ _).trans
    (cast_heq _ _).symm)) x

/-- A set of vertices with generators over them, carried along `f` and then along `g`, is the
set carried along a map `k` that agrees with `g ∘ f`. -/
lemma image_sigma_map_cast_image {α β γ : Type*} {u : α → Z.obj (op ⦋0⦌ₛ)}
    {v : β → Z.obj (op ⦋0⦌ₛ)} {w : γ → Z.obj (op ⦋0⦌ₛ)} {f : α → β} {g : β → γ} {k : α → γ}
    (hf : ∀ x, u x = v (f x)) (hg : ∀ y, v y = w (g y)) (hgf : ∀ x, g (f x) = k x)
    (S : Set (Σ a, P.P (u a))) :
    Sigma.map g (fun y ↦ P.cast (hg y)) '' (Sigma.map f (fun a ↦ P.cast (hf a)) '' S) =
      Sigma.map (β₂ := fun c ↦ P.P (w c)) k
        (fun a ↦ P.cast ((hf a).trans ((hg _).trans (congrArg w (hgf a))))) '' S := by
  rw [Set.image_image]
  exact Set.image_congr fun x _ ↦ sigma_map_cast_sigma_map_cast hf hg hgf x

@[simp]
lemma gr_cast {z z' : Z.obj (op ⦋0⦌ₛ)} (h : z = z') (x : P.P z) : P.gr (P.cast h x) = P.gr x := by
  subst h; rfl

@[simp]
lemma a_cast {z z' : Z.obj (op ⦋0⦌ₛ)} (h : z = z') (x : P.P z) : P.a (P.cast h x) = P.a x := by
  subst h; rfl

/-- Transport of generators along an equality of vertices is injective. -/
lemma cast_injective {z z' : Z.obj (op ⦋0⦌ₛ)} (h : z = z') : Function.Injective (P.cast h) := by
  subst h; exact Function.injective_id

/-- Transport of generators along an equality of vertices commutes with maps `h +ᵥ ·` given over
every vertex. -/
lemma cast_vadd {H : Type*} [∀ z, VAdd H (P.P z)] {z z' : Z.obj (op ⦋0⦌ₛ)} (e : z = z') (h : H)
    (x : P.P z) : P.cast e (h +ᵥ x) = h +ᵥ P.cast e x := by
  subst e; rfl

/-- Maps `h +ᵥ ·` given over every vertex commute with carrying vertices with generators over
them along maps `f` and `g` that agree, transporting each generator. -/
lemma image_sigma_map_vadd_image_sigma_map_cast {H : Type*} [∀ z, VAdd H (P.P z)] (h : H)
    {α β : Type*} {u : α → Z.obj (op ⦋0⦌ₛ)} {v : β → Z.obj (op ⦋0⦌ₛ)} {f g : α → β}
    (hfg : ∀ x, f x = g x) (hf : ∀ x, u x = v (f x)) (hg : ∀ x, u x = v (g x))
    (S : Set (Σ x, P.P (u x))) :
    Sigma.map (β₂ := fun y ↦ P.P (v y)) id (fun _ ↦ (h +ᵥ ·)) ''
        (Sigma.map (β₂ := fun y ↦ P.P (v y)) f (fun x ↦ P.cast (hf x)) '' S) =
      Sigma.map (β₂ := fun y ↦ P.P (v y)) g (fun x ↦ P.cast (hg x)) ''
        (Sigma.map (β₂ := fun x ↦ P.P (u x)) id (fun _ ↦ (h +ᵥ ·)) '' S) := by
  rw [Set.image_image, Set.image_image]
  exact Set.image_congr fun x _ ↦ Sigma.ext (hfg x.1)
    ((heq_of_eq (cast_vadd (hf x.1) h x.2).symm).trans
      ((cast_heq (hf x.1) _).trans (cast_heq (hg x.1) _).symm))

/-- Carrying vertices with generators over them along an injective map `f`, transporting each
generator, is injective. -/
lemma sigma_map_cast_injective {α β : Type*} {u : α → Z.obj (op ⦋0⦌ₛ)}
    {v : β → Z.obj (op ⦋0⦌ₛ)} {f : α → β} (hf : Function.Injective f) (h : ∀ x, u x = v (f x)) :
    Function.Injective
      (Sigma.map f (fun a ↦ P.cast (h a)) : (Σ a, P.P (u a)) → Σ b, P.P (v b)) :=
  hf.sigma_map fun a ↦ cast_injective (h a)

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

/-- The grading of `P` on a generator transported in `P.pullback f` is that of the generator.
This is `gr_cast` read through `pullback_gr`; `gr_cast` for `P` does not match it, since the
transported generator is typed through `P.pullback f`. -/
@[simp]
lemma gr_pullback_cast {Y : SemiSSet.{u}} (f : Y ⟶ Z) {y y' : Y.obj (op ⦋0⦌ₛ)} (h : y = y')
    (x : (P.pullback f).P y) :
    P.gr (z := f.app _ y') ((P.pullback f).cast h x) = P.gr (z := f.app _ y) x := by
  subst h; rfl

/-- The action of `P` on a generator transported in `P.pullback f` is that on the generator:
`a_cast` read through `pullback_a`, as `gr_pullback_cast` is for the grading. -/
@[simp]
lemma a_pullback_cast {Y : SemiSSet.{u}} (f : Y ⟶ Z) {y y' : Y.obj (op ⦋0⦌ₛ)} (h : y = y')
    (x : (P.pullback f).P y) :
    P.a (z := f.app _ y') ((P.pullback f).cast h x) = P.a (z := f.app _ y) x := by
  subst h; rfl

section Action

variable {H : Type*} {Y : SemiSSet.{u}} (f : Y ⟶ Z)

/-- An action of `H` on the generators over each vertex of `Z` gives one on the pulled-back
generators: over a vertex `y`, that on the generators over `f y`. -/
instance [AddMonoid H] [∀ z, AddAction H (P.P z)] (y : Y.obj (op ⦋0⦌ₛ)) :
    AddAction H ((P.pullback f).P y) :=
  inferInstanceAs (AddAction H (P.P (f.app _ y)))

/-- The action of `H` on the pulled-back generators is cancellative when that on the generators
of `P` is. -/
instance [AddMonoid H] [∀ z, AddAction H (P.P z)] [∀ z, IsCancelVAdd H (P.P z)]
    (y : Y.obj (op ⦋0⦌ₛ)) : IsCancelVAdd H ((P.pullback f).P y) :=
  inferInstanceAs (IsCancelVAdd H (P.P (f.app _ y)))

lemma pullback_vadd [AddMonoid H] [∀ z, AddAction H (P.P z)] (h : H) {y : Y.obj (op ⦋0⦌ₛ)}
    (p : (P.pullback f).P y) : h +ᵥ p = (h +ᵥ (p : P.P (f.app _ y)) : P.P (f.app _ y)) :=
  (rfl)

end Action

/-- Transport in the pulled-back generators `P.pullback f` along `h : y = y'` is transport in `P`
along `f y = f y'`.

It is not `@[simp]`: `simp` rewrites the inner transport of a nested one first, which leaves
`(P.pullback f).cast h' (P.cast _ x)`, a transport in `P.pullback f` of a transport in `P`. Neither
this lemma nor `cast_cast` for `P` or for `P.pullback f` matches that term. -/
lemma pullback_cast {Y : SemiSSet.{u}} (f : Y ⟶ Z) {y y' : Y.obj (op ⦋0⦌ₛ)} (h : y = y')
    (x : (P.pullback f).P y) : (P.pullback f).cast h x = P.cast (congrArg (f.app _) h) x :=
  (rfl)

-- `simp` combines the lemmas on `P.pullback f` with the cast lemmas.
example {Y : SemiSSet.{u}} (f : Y ⟶ Z) {y y' : Y.obj (op ⦋0⦌ₛ)} (h : y = y')
    (x : (P.pullback f).P y) :
    (P.pullback f).gr ((P.pullback f).cast h x) = (P.pullback f).gr x := by
  simp

example {Y : SemiSSet.{u}} (f : Y ⟶ Z) {y y' : Y.obj (op ⦋0⦌ₛ)} (h : y = y')
    (x : (P.pullback f).P y) :
    (P.pullback f).a ((P.pullback f).cast h x) = (P.pullback f).a x := by
  simp

example {Y : SemiSSet.{u}} (f : Y ⟶ Z) {y y' y'' : Y.obj (op ⦋0⦌ₛ)} (h : y = y')
    (h' : y' = y'') (x : (P.pullback f).P y) :
    (P.pullback f).gr ((P.pullback f).cast h' ((P.pullback f).cast h x)) =
      P.gr (z := f.app _ y) x := by
  simp

-- The same with `simp only`, which does not depend on how the default simp set orders lemmas.
example {Y : SemiSSet.{u}} (f : Y ⟶ Z) {y y' y'' : Y.obj (op ⦋0⦌ₛ)} (h : y = y')
    (h' : y' = y'') (x : (P.pullback f).P y) :
    (P.pullback f).gr ((P.pullback f).cast h' ((P.pullback f).cast h x)) =
      P.gr (z := f.app _ y) x := by
  simp only [pullback_gr, cast_cast, gr_pullback_cast]

example {Y : SemiSSet.{u}} (f : Y ⟶ Z) {y y' : Y.obj (op ⦋0⦌ₛ)} (h : y = y')
    (x : (P.pullback f).P y) :
    P.a (z := f.app _ y') ((P.pullback f).cast h x) = (P.pullback f).a x := by
  simp only [pullback_a, a_pullback_cast]

example {Y : SemiSSet.{u}} (f : Y ⟶ Z) {y y' y'' : Y.obj (op ⦋0⦌ₛ)} (h : y = y')
    (h' : y' = y'') (x : (P.pullback f).P y) :
    (P.pullback f).cast h' ((P.pullback f).cast h x) = (P.pullback f).cast (h.trans h') x := by
  simp

/-- Transporting a vertex of `Y` with a generator of `P.pullback f` over it along `e`, and then
carrying it to the generators `P` along `k`, is carrying it to `P` along `k'` and then
transporting it along `e'`, when `k ∘ e` agrees with `e' ∘ k'`. -/
lemma sigma_map_cast_sigma_map_pullback_cast {Y : SemiSSet.{u}} (f : Y ⟶ Z) {α β γ δ : Type*}
    {u : α → Y.obj (op ⦋0⦌ₛ)} {v : β → Y.obj (op ⦋0⦌ₛ)} {u' : γ → Z.obj (op ⦋0⦌ₛ)}
    {v' : δ → Z.obj (op ⦋0⦌ₛ)} {e : α → β} {k : β → δ} {k' : α → γ} {e' : γ → δ}
    (he : ∀ a, u a = v (e a)) (hk : ∀ b, f.app _ (v b) = v' (k b))
    (hk' : ∀ a, f.app _ (u a) = u' (k' a)) (he' : ∀ c, u' c = v' (e' c))
    (h : ∀ a, k (e a) = e' (k' a)) (x : Σ a, (P.pullback f).P (u a)) :
    Sigma.map (β₂ := fun d ↦ P.P (v' d)) k (fun b ↦ P.cast (hk b))
        (Sigma.map e (fun a ↦ (P.pullback f).cast (he a)) x) =
      Sigma.map e' (fun c ↦ P.cast (he' c))
        (Sigma.map (β₂ := fun c ↦ P.P (u' c)) k' (fun a ↦ P.cast (hk' a)) x) :=
  -- `(P.pullback f).cast` agrees with `P.cast` by the definition of `Generators.pullback`.
  (sigma_map_cast_sigma_map_cast (v := fun b ↦ f.app _ (v b)) (fun a ↦ congrArg _ (he a)) hk
    (fun _ ↦ rfl) x).trans (sigma_map_cast_sigma_map_cast hk' he' (fun a ↦ (h a).symm) x).symm

/-- The generators with no generator over any vertex. -/
@[expose, simps]
def empty (Z : SemiSSet.{u}) : Generators.{v, u} Z where
  P _ := PEmpty
  gr p := p.elim
  a p := p.elim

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

lemma isProd_iff (t t₁ t₂ : Triple P) : t.IsProd t₁ t₂ ↔
    ∃ (k : ℕ) (hk : k ≤ t.n) (q : P.P (vertex t.σ ⟨k, by omega⟩))
      (hl : k = 0 → P.a t.p < P.a q) (hr : k = t.n → P.a q < P.a t.q),
      t₁ = t.prodLeft k hk q hl ∧ t₂ = t.prodRight k hk q hr :=
  Iff.rfl

lemma isFace_iff (t : Triple P) (k : ℕ) (t' : Triple P) :
    t.IsFace k t' ↔ ∃ (h₀ : 0 < k) (h₁ : k < t.n), t' = t.face k h₀ h₁ :=
  Iff.rfl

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

/- Stated in the type of the right side, the `t.n`-simplices of `Z`: the type of the left side
has `(t.map f).n`, which is `t.n` only after unfolding `Triple.map`, so `simp` could not close the
goal `a = a` left after the rewrite, and `simp only [σ_map]` would not prove this statement. -/
@[simp]
lemma σ_map {Y : SemiSSet.{u}} (f : Y ⟶ Z) (t : Triple (P.pullback f)) :
    Eq (α := Z.obj (op ⦋t.n⦌ₛ)) (t.map f).σ (f.app _ t.σ) := (rfl)

/-- The vertices of `t.σ` read as those of `(t.map f).σ`, which has the same dimension: the
order isomorphism `Fin.cast` along `n_map`. -/
@[expose] def mapVertexOrderIso {Y : SemiSSet.{u}} (f : Y ⟶ Z) (t : Triple (P.pullback f)) :
    Fin (t.n + 1) ≃o Fin ((t.map f).n + 1) :=
  Fin.castOrderIso (congrArg (· + 1) (n_map f t).symm)

lemma mapVertexOrderIso_apply {Y : SemiSSet.{u}} (f : Y ⟶ Z) (t : Triple (P.pullback f))
    (v : Fin (t.n + 1)) :
    mapVertexOrderIso f t v = Fin.cast (congrArg (· + 1) (n_map f t).symm) v :=
  (rfl)

lemma mapVertexOrderIso_symm_apply {Y : SemiSSet.{u}} (f : Y ⟶ Z) (t : Triple (P.pullback f))
    (v : Fin ((t.map f).n + 1)) :
    (mapVertexOrderIso f t).symm v = Fin.cast (congrArg (· + 1) (n_map f t)) v :=
  (rfl)

/-- The vertices of `(t.map f).σ` are the images under `f` of those of `t.σ`, a vertex of `t.σ`
read as one of `(t.map f).σ` through `mapVertexOrderIso`. -/
lemma vertex_map {Y : SemiSSet.{u}} (f : Y ⟶ Z) (t : Triple (P.pullback f)) (v : Fin (t.n + 1)) :
    vertex (t.map f).σ (mapVertexOrderIso f t v) = f.app _ (vertex t.σ v) :=
  -- `(t.map f).σ` is `f.app _ t.σ`, a simplex of dimension `t.n`, by the definition of `map`
  (map_vertex f t.σ v).symm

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

/-- The sources of a product map into the image `t.map f` of a triple are the images of the
sources of a product map into `t`. -/
lemma IsProd.exists_of_map {Y : SemiSSet.{u}} (f : Y ⟶ Z) {t : Triple (P.pullback f)}
    {s₁ s₂ : Triple P} (h : (t.map f).IsProd s₁ s₂) :
    ∃ t₁ t₂ : Triple (P.pullback f), t.IsProd t₁ t₂ ∧ t₁.map f = s₁ ∧ t₂.map f = s₂ := by
  obtain ⟨k, hk, q, hl, hr, rfl, rfl⟩ := h
  have hk' : k ≤ t.n := hk.trans_eq (n_map f t)
  let q' : (P.pullback f).P (vertex t.σ ⟨k, by omega⟩) :=
    P.cast (map_vertex f t.σ ⟨k, by omega⟩).symm q
  have hq : P.cast (map_vertex f t.σ ⟨k, by omega⟩) q' = q :=
    (Generators.cast_cast _ _ q).trans (Generators.cast_rfl q)
  have ha : P.a q = (P.pullback f).a q' := (Generators.a_cast _ q).symm
  have hl' : k = 0 → (P.pullback f).a t.p < (P.pullback f).a q' := fun h0 ↦
    (a_p_map f t).symm.trans_lt ((hl h0).trans_eq ha)
  have hr' : k = t.n → (P.pullback f).a q' < (P.pullback f).a t.q := fun hn ↦
    ha.symm.trans_lt ((hr hn).trans_eq (a_q_map f t))
  refine ⟨t.prodLeft k hk' q' hl', t.prodRight k hk' q' hr', isProd_prodLeft_prodRight .., ?_, ?_⟩
  · rw [map_prodLeft]; congr
  · rw [map_prodRight]; congr

/-- The source of a face map into the image `t.map f` of a triple is the image of the source
of a face map into `t`. -/
lemma IsFace.exists_of_map {Y : SemiSSet.{u}} (f : Y ⟶ Z) {t : Triple (P.pullback f)}
    {s : Triple P} {k : ℕ} (h : (t.map f).IsFace k s) :
    ∃ t' : Triple (P.pullback f), t.IsFace k t' ∧ t'.map f = s := by
  obtain ⟨h₀, h₁, rfl⟩ := h
  exact ⟨t.face k h₀ h₁, isFace_face .., map_face ..⟩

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

/-- The face map at `k` hits every vertex of `t.σ` except `k`. -/
lemma IsFace.range_emb (h : t.IsFace k t') :
    Set.range h.emb = {v : Fin (t.n + 1) | (v : ℕ) ≠ k} := by
  simp [IsFace.emb, Set.range_comp, Fin.ext_iff, Set.ext_iff]

/-- A left inverse of the face map at `k` (`IsFace.unemb_emb`, `IsFace.emb_unemb`): the
degeneracy `Fin.predAbove` at `k`, which sends both `k` and `k + 1` to `k`
(`IsFace.val_unemb`). -/
def IsFace.unemb (h : t.IsFace k t') (v : Fin (t.n + 1)) : Fin (t'.n + 1) :=
  ((⟨k, h.lt_n⟩ : Fin t.n).predAbove v).cast (by have := h.n_eq; omega)

lemma IsFace.val_unemb (h : t.IsFace k t') (v : Fin (t.n + 1)) :
    (h.unemb v : ℕ) = if (v : ℕ) ≤ k then (v : ℕ) else (v : ℕ) - 1 := by
  simp only [IsFace.unemb, Fin.val_cast, Fin.val_predAbove]
  split_ifs <;> omega

/-- The face map at `k` carries `h.unemb v` back to `v`, for a vertex `v` other than `k`. -/
lemma IsFace.emb_unemb (h : t.IsFace k t') {v : Fin (t.n + 1)} (hv : (v : ℕ) ≠ k) :
    h.emb (h.unemb v) = v := by
  have := Fin.succAbove_predAbove (p := (⟨k, h.lt_n⟩ : Fin t.n)) (i := v)
    (by simpa [Fin.ext_iff] using hv)
  simpa [IsFace.emb, IsFace.unemb, Fin.omitOrderEmb_apply] using this

/-- `h.unemb` is a left inverse of the face map at `k`. -/
@[simp]
lemma IsFace.unemb_emb (h : t.IsFace k t') (i : Fin (t'.n + 1)) : h.unemb (h.emb i) = i :=
  h.emb.injective <| h.emb_unemb <| by
    have : h.emb i ∈ Set.range h.emb := ⟨i, rfl⟩
    rwa [h.range_emb] at this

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

/-- The simplicial identity for the embeddings of two face maps: omitting the interior vertices
`j < k` of `t.σ`, first `k` and then `j`, or first `j` and then `k - 1`, gives the same embedding
of the vertices of `t₂.σ` into those of `t.σ`. It is `Fin.omitOrderEmb_trans_omitOrderEmb` read
through the casts in `IsFace.emb`. -/
lemma IsFace.emb_emb {t₃ : Triple P} {j : ℕ} (hjk : j < k) (h₁ : t.IsFace k t₁)
    (h₂ : t₁.IsFace j t₂) (h₃ : t.IsFace j t₃) (h₄ : t₃.IsFace (k - 1) t₂) (i : Fin (t₂.n + 1)) :
    h₁.emb (h₂.emb i) = h₃.emb (h₄.emb i) := by
  refine Fin.ext ?_
  simp only [IsFace.val_emb]
  split_ifs <;> omega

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

/-- The images of the two sources of a product map meet only at the vertex `t₁.n`, the last vertex
of `t₁` and the first of `t₂`. -/
lemma IsProd.embLeft_eq_embRight_iff (h : t.IsProd t₁ t₂) {x : Fin (t₁.n + 1)}
    {y : Fin (t₂.n + 1)} : h.embLeft x = h.embRight y ↔ x = Fin.last _ ∧ y = 0 := by
  have := x.isLt
  simp only [Fin.ext_iff, val_embLeft, val_embRight, Fin.val_last, Fin.val_zero]
  omega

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

/-! #### The embeddings in the identities of a flow module -/

section Identities

variable {t₃ t₁₂ t₂₃ t₁' t₂' : Triple P} {j : ℕ}

/-- For the two ways of writing a triple as a product of three, the first source sits in `t` in
the same way. -/
lemma IsProd.embLeft_embLeft (h₁₂ : t₁₂.IsProd t₁ t₂) (h : t.IsProd t₁₂ t₃)
    (h' : t.IsProd t₁ t₂₃) (i : Fin (t₁.n + 1)) : h.embLeft (h₁₂.embLeft i) = h'.embLeft i :=
  Fin.ext (by simp)

/-- For the two ways of writing a triple as a product of three, the middle source sits in `t` in
the same way. -/
lemma IsProd.embLeft_embRight (h₁₂ : t₁₂.IsProd t₁ t₂) (h : t.IsProd t₁₂ t₃)
    (h₂₃ : t₂₃.IsProd t₂ t₃) (h' : t.IsProd t₁ t₂₃) (i : Fin (t₂.n + 1)) :
    h.embLeft (h₁₂.embRight i) = h'.embRight (h₂₃.embLeft i) :=
  Fin.ext (by simp)

/-- For the two ways of writing a triple as a product of three, the last source sits in `t` in
the same way. -/
lemma IsProd.embRight_embRight (h₁₂ : t₁₂.IsProd t₁ t₂) (h : t.IsProd t₁₂ t₃)
    (h₂₃ : t₂₃.IsProd t₂ t₃) (h' : t.IsProd t₁ t₂₃) (i : Fin (t₃.n + 1)) :
    h'.embRight (h₂₃.embRight i) = h.embRight i :=
  Fin.ext (by simp [← h₁₂.n_eq, Nat.add_assoc])

/-- If `t₁'` is the face of `t₁` at `j`, the vertices of `t₁'` sit in `t` in the same way
through the product `t'` of `t₁'` and `t₂` and its face map at `j`, as through the face map and
the product `t` of `t₁` and `t₂`. -/
lemma IsFace.emb_embLeft_of_isFace_left (h₁ : t₁.IsFace j t₁') (h : t.IsProd t₁ t₂)
    (h' : t'.IsProd t₁' t₂) (hf : t.IsFace j t') (i : Fin (t₁'.n + 1)) :
    hf.emb (h'.embLeft i) = h.embLeft (h₁.emb i) :=
  Fin.ext (by simp [IsFace.val_emb])

/-- If `t₁'` is the face of `t₁` at `j`, the vertices of `t₂` sit in `t` in the same way through
the product `t'` of `t₁'` and `t₂` and its face map at `j`, as through the product `t` of `t₁`
and `t₂`. -/
lemma IsFace.emb_embRight_of_isFace_left (h₁ : t₁.IsFace j t₁') (h : t.IsProd t₁ t₂)
    (h' : t'.IsProd t₁' t₂) (hf : t.IsFace j t') (i : Fin (t₂.n + 1)) :
    hf.emb (h'.embRight i) = h.embRight i := by
  have := h₁.n_eq
  have := h₁.lt_n
  refine Fin.ext ?_
  simp only [IsFace.val_emb, IsProd.val_embRight]
  split_ifs <;> omega

/-- If `t₂'` is the face of `t₂` at `j`, the vertices of `t₁` sit in `t` in the same way through
the product `t'` of `t₁` and `t₂'` and its face map at `t₁.n + j`, as through the product `t` of
`t₁` and `t₂`. -/
lemma IsFace.emb_embLeft_of_isFace_right (h₂ : t₂.IsFace j t₂') (h : t.IsProd t₁ t₂)
    (h' : t'.IsProd t₁ t₂') (hf : t.IsFace (t₁.n + j) t') (i : Fin (t₁.n + 1)) :
    hf.emb (h'.embLeft i) = h.embLeft i := by
  have := h₂.pos
  have := i.isLt
  refine Fin.ext ?_
  simp only [IsFace.val_emb, IsProd.val_embLeft]
  split_ifs <;> omega

/-- If `t₂'` is the face of `t₂` at `j`, the vertices of `t₂'` sit in `t` in the same way
through the product `t'` of `t₁` and `t₂'` and its face map at `t₁.n + j`, as through the face
map and the product `t` of `t₁` and `t₂`. -/
lemma IsFace.emb_embRight_of_isFace_right (h₂ : t₂.IsFace j t₂') (h : t.IsProd t₁ t₂)
    (h' : t'.IsProd t₁ t₂') (hf : t.IsFace (t₁.n + j) t') (i : Fin (t₂'.n + 1)) :
    hf.emb (h'.embRight i) = h.embRight (h₂.emb i) := by
  refine Fin.ext ?_
  simp only [IsFace.val_emb, IsProd.val_embRight]
  split_ifs <;> omega

end Identities

/-! #### The embeddings along a map of semisimplicial sets -/

/-- The image under `f` of a face map embeds the vertices as the face map does, the vertices of
`s'.map f` and `s.map f` read as those of `s'` and `s` through `mapVertexOrderIso`. -/
lemma IsFace.emb_map {Y : SemiSSet.{u}} (f : Y ⟶ Z) {s s' : Triple (P.pullback f)}
    (h : s.IsFace k s') (i : Fin (s'.n + 1)) :
    (h.map f).emb (mapVertexOrderIso f s' i) = mapVertexOrderIso f s (h.emb i) :=
  Fin.ext (by simp only [IsFace.val_emb, Fin.coe_orderIso_apply])

/-- The image under `f` of a product map embeds the first source as the product map does, the
vertices of `s₁.map f` and `s.map f` read as those of `s₁` and `s` through `mapVertexOrderIso`. -/
lemma IsProd.embLeft_map {Y : SemiSSet.{u}} (f : Y ⟶ Z) {s s₁ s₂ : Triple (P.pullback f)}
    (h : s.IsProd s₁ s₂) (i : Fin (s₁.n + 1)) :
    (h.map f).embLeft (mapVertexOrderIso f s₁ i) = mapVertexOrderIso f s (h.embLeft i) :=
  Fin.ext (by simp only [IsProd.val_embLeft, Fin.coe_orderIso_apply])

/-- The image under `f` of a product map embeds the second source as the product map does, the
vertices of `s₂.map f` and `s.map f` read as those of `s₂` and `s` through `mapVertexOrderIso`. -/
lemma IsProd.embRight_map {Y : SemiSSet.{u}} (f : Y ⟶ Z) {s s₁ s₂ : Triple (P.pullback f)}
    (h : s.IsProd s₁ s₂) (i : Fin (s₂.n + 1)) :
    (h.map f).embRight (mapVertexOrderIso f s₂ i) = mapVertexOrderIso f s (h.embRight i) :=
  Fin.ext (by simp only [IsProd.val_embRight, Fin.coe_orderIso_apply, n_map])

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

@[simp, reassoc] -- not `attr := simp`: simp already rewrites the `_assoc` form's left side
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

/-- The object of a triple outside the support satisfies `empty`. -/
lemma empty_obj_of_notMem_support {t : Triple P} (ht : t ∉ W.support empty) : empty (W.obj t) :=
  not_not.1 fun h ↦ ht (W.subset_support empty h)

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

/-- The support is empty exactly when every object of `W` is `empty`. -/
lemma support_eq_empty_iff : W.support empty = ∅ ↔ ∀ t, empty (W.obj t) := by
  refine ⟨fun h t ↦ W.empty_obj_of_notMem_support empty (by simp [h]), fun h ↦
    Set.subset_empty_iff.1 <|
      W.support_subset empty (fun t ht ↦ (ht (h t)).elim) (fun _ h₁ _ ↦ h₁) (fun _ h' ↦ h')⟩

/-- A triple over the pulled-back generators is in the support of the pulled-back flow module
`W.pullback f` if and only if its image under `f` is in the support of `W`. -/
lemma mem_support_pullback_iff {Y : SemiSSet.{u}} (f : Y ⟶ Z) (t : Triple (P.pullback f)) :
    t ∈ (W.pullback f).support empty ↔ t.map f ∈ W.support empty := by
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · induction ht with
    | of_not_empty h => exact W.subset_support empty h
    | prod h _ _ ih₁ ih₂ => exact W.prod_mem_support empty (h.map f) ih₁ ih₂
    | face h _ ih => exact W.face_mem_support empty (h.map f) ih
  · suffices ∀ s ∈ W.support empty, ∀ t : Triple (P.pullback f), t.map f = s →
        t ∈ (W.pullback f).support empty from this _ ht t rfl
    intro s hs
    induction hs with
    | of_not_empty h =>
      rintro t rfl
      exact (W.pullback f).subset_support empty h
    | prod h _ _ ih₁ ih₂ =>
      rintro t rfl
      obtain ⟨t₁, t₂, h', rfl, rfl⟩ := h.exists_of_map f
      exact (W.pullback f).prod_mem_support empty h' (ih₁ t₁ rfl) (ih₂ t₂ rfl)
    | face h _ ih =>
      rintro t rfl
      obtain ⟨t', h', rfl⟩ := h.exists_of_map f
      exact (W.pullback f).face_mem_support empty h' (ih t' rfl)

end FlowModule

end SymplecticGeometry

end
