/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Semisimplicial sets

A semisimplicial set is a presheaf of types on Mathlib's `SemiSimplexCategory`, the category
of the finite ordinals `⦋n⦌ₛ` and the order embeddings between them; it is a simplicial set
without degeneracies. This file gives the few semisimplicial notions that the construction of
Floer-type homology groups from flow category diagrams needs [Pardon2016, §7].

## Main definitions

* `SemiSimplexCategory.δ i`: the face maps `⦋n⦌ₛ ⟶ ⦋n + 1⦌ₛ`, with the simplicial identity
  `SemiSimplexCategory.δ_comp_δ`.
* `SemiSSet`: semisimplicial sets, with the face `SemiSSet.face σ e` of a simplex `σ` along an
  order embedding `e`, its vertices `SemiSSet.vertex σ i` and its faces `SemiSSet.δ i σ`.
* `SemiSSet.stdSimplex n`: the standard `n`-simplex, the presheaf represented by `⦋n⦌ₛ`, with
  Yoneda's bijection `SemiSSet.stdSimplex.yonedaEquiv`.
* `SemiSSet.boundary n`: its boundary, the subfunctor of the simplices that miss a vertex, with
  the map `SemiSSet.boundary.desc` out of the boundary of `stdSimplex (n + 1)` given by a family
  of `n`-simplices that agree on common faces.
* `SSet.toSemiSSet`: the underlying semisimplicial set of a simplicial set.
* `SemiSSet.IsTrivialFibration p`: the right lifting property of `p` with respect to every
  inclusion `boundary n ⟶ stdSimplex n`.

## Main results

* `SemiSSet.boundary.hom_ext_iff`: maps out of the boundary of `stdSimplex (n + 1)` are
  determined by their values on its `n + 2` faces; with `SemiSSet.boundary.desc_app_face`,
  `SemiSSet.boundary.map_eq_map_zero` and `SemiSSet.boundary.map_eq_map_of_δ_δ`, such maps are
  the families of `n`-simplices that satisfy the simplicial identities on their faces.
* `SemiSSet.isTrivialFibration_iff_exists_lift`: `p` is a trivial fibration if and only if
  every `n`-simplex of the target whose boundary lifts has a lift with that boundary, the form
  of the lifting property used for the resolution of [Pardon2016, §7.5].
* `SemiSSet.IsTrivialFibration.exists_section`: a trivial fibration has a section, built by
  lifting the simplices of the target one dimension after the other.
* `SemiSSet.IsTrivialFibration.pullback`: trivial fibrations are stable under base change.

The standard simplex and its boundary follow Mathlib's `SSet.stdSimplex` and `SSet.boundary`;
a simplex of the boundary is written as a face of a face of the simplex through
`SimplexCategory.eq_comp_δ_of_not_surjective'` (in `SemiSimplexCategory.exists_eq_comp_δ`),
as Mathlib's `SSet.boundary_obj_eq_univ` does through
`SimplexCategory.eq_comp_δ_of_not_surjective`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SemiSimplexCategory

/-- The source of a morphism of `SemiSimplexCategory` has at most the length of its target. -/
lemma len_le_of_hom {a b : SemiSimplexCategory} (g : a ⟶ b) : a.len ≤ b.len :=
  SimplexCategory.len_le_of_mono (toSimplexCategory.map g)

/-- The only endomorphism of an object of `SemiSimplexCategory` is the identity. -/
lemma hom_eq_id {a : SemiSimplexCategory} (g : a ⟶ a) : g = 𝟙 a :=
  toSimplexCategory.map_injective
    ((SimplexCategory.eq_id_of_mono (toSimplexCategory.map g)).trans
      (toSimplexCategory.map_id a).symm)

lemma toSimplexCategory_map_apply {a b : SemiSimplexCategory} (g : a ⟶ b) (k : Fin (a.len + 1)) :
    (toSimplexCategory.map g).toOrderHom k = homEquiv g k := (rfl)

/-- The `i`-th face map `⦋n⦌ₛ ⟶ ⦋n + 1⦌ₛ`, the order embedding whose image misses `i`. -/
def δ {n : ℕ} (i : Fin (n + 2)) : ⦋n⦌ₛ ⟶ ⦋n + 1⦌ₛ :=
  @homOfMono ⦋n⦌ₛ ⦋n + 1⦌ₛ (SimplexCategory.δ i) (inferInstanceAs (Mono (SimplexCategory.δ i)))

@[simp]
lemma toSimplexCategory_map_δ {n : ℕ} (i : Fin (n + 2)) :
    toSimplexCategory.map (δ i) = SimplexCategory.δ i :=
  @toSimplexCategory_map_homOfMono ⦋n⦌ₛ ⦋n + 1⦌ₛ _ (inferInstanceAs (Mono (SimplexCategory.δ i)))

@[simp]
lemma homEquiv_δ {n : ℕ} (i : Fin (n + 2)) : homEquiv (δ i) = Fin.succAboveOrderEmb i := by
  ext j : 1
  rw [← toSimplexCategory_map_apply, toSimplexCategory_map_δ]
  exact SimplexCategory.δ_apply i j

/-- The simplicial identity `δ i ≫ δ j.succ = δ j ≫ δ i.castSucc` for `i ≤ j`. -/
lemma δ_comp_δ {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j) :
    δ i ≫ δ j.succ = δ j ≫ δ i.castSucc :=
  toSimplexCategory.map_injective (by simpa using SimplexCategory.δ_comp_δ h)

/-- A morphism into `⦋n + 1⦌ₛ` whose image misses `i` factors through `δ i`. -/
lemma exists_eq_comp_δ {a : SemiSimplexCategory} {n : ℕ} (g : a ⟶ ⦋n + 1⦌ₛ) (i : Fin (n + 2))
    (hi : ∀ k, homEquiv g k ≠ i) : ∃ g' : a ⟶ ⦋n⦌ₛ, g = g' ≫ δ i := by
  obtain ⟨θ, hθ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' (toSimplexCategory.map g) i
    fun k ↦ (toSimplexCategory_map_apply g k).trans_ne (hi k)
  have hm : Mono (toSimplexCategory.map g) := inferInstance
  rw [hθ] at hm
  have : Mono θ := @mono_of_mono _ _ _ _ _ θ (SimplexCategory.δ i) hm
  refine ⟨@homOfMono a ⦋n⦌ₛ θ this, toSimplexCategory.map_injective ?_⟩
  rw [Functor.map_comp, toSimplexCategory_map_δ, @toSimplexCategory_map_homOfMono a ⦋n⦌ₛ θ this]
  exact hθ

end SemiSimplexCategory

namespace SymplecticGeometry

/-- A semisimplicial set: a presheaf of types on Mathlib's `SemiSimplexCategory`, whose
morphisms are the order embeddings `Fin (m + 1) ↪o Fin (n + 1)`. -/
abbrev SemiSSet : Type (u + 1) := SemiSimplexCategoryᵒᵖ ⥤ Type u

namespace SemiSSet

variable {X Y : SemiSSet.{u}}

/-! ### Faces and vertices -/

/-- The face of an `n`-simplex `σ` along an order embedding `e : Fin (m + 1) ↪o Fin (n + 1)`:
the `m`-simplex on the vertices `e 0 < ⋯ < e m` of `σ`. -/
def face {m n : ℕ} (σ : X.obj (op ⦋n⦌ₛ)) (e : Fin (m + 1) ↪o Fin (n + 1)) :
    X.obj (op ⦋m⦌ₛ) :=
  X.map (SemiSimplexCategory.homEquiv.symm e).op σ

lemma face_def {m n : ℕ} (σ : X.obj (op ⦋n⦌ₛ)) (e : Fin (m + 1) ↪o Fin (n + 1)) :
    face σ e = X.map (SemiSimplexCategory.homEquiv.symm e).op σ := (rfl)

/-- The face of an `n`-simplex along any order embedding of `Fin (n + 1)` into itself is the
simplex itself, since such an embedding is the identity. -/
@[simp]
lemma face_eq_self {n : ℕ} (σ : X.obj (op ⦋n⦌ₛ)) (e : Fin (n + 1) ↪o Fin (n + 1)) :
    face σ e = σ := by
  rw [face_def, SemiSimplexCategory.hom_eq_id (SemiSimplexCategory.homEquiv.symm e)]
  simp

lemma face_id {n : ℕ} (σ : X.obj (op ⦋n⦌ₛ)) : face σ (RelEmbedding.refl _) = σ :=
  face_eq_self σ _

@[simp]
lemma face_face {k m n : ℕ} (σ : X.obj (op ⦋n⦌ₛ)) (e : Fin (m + 1) ↪o Fin (n + 1))
    (e' : Fin (k + 1) ↪o Fin (m + 1)) : face (face σ e) e' = face σ (e'.trans e) := by
  have : SemiSimplexCategory.homEquiv.symm (e'.trans e) =
      SemiSimplexCategory.homEquiv.symm e' ≫ SemiSimplexCategory.homEquiv.symm e :=
    SemiSimplexCategory.homEquiv.injective (by simp)
  simp [face_def, this]

/-- Faces of a simplex along embeddings of possibly different, but equal, dimensions agree
when the embeddings take the same values. -/
lemma face_heq_face {n d d' : ℕ} (σ : X.obj (op ⦋n⦌ₛ)) (e : Fin (d + 1) ↪o Fin (n + 1))
    (e' : Fin (d' + 1) ↪o Fin (n + 1)) (hd : d = d')
    (he : ∀ x, e x = e' (Fin.cast (by omega) x)) :
    face σ e ≍ face σ e' := by
  subst hd
  exact heq_of_eq (congrArg _ (by ext x; simp [he]))

@[simp]
lemma map_face {m n : ℕ} (f : X ⟶ Y) (σ : X.obj (op ⦋n⦌ₛ)) (e : Fin (m + 1) ↪o Fin (n + 1)) :
    f.app _ (face σ e) = face (f.app _ σ) e :=
  by rw [face_def, face_def, NatTrans.naturality_apply]

/-- The order embedding `Fin 1 ↪o Fin (n + 1)` with image `{i}`. -/
def vertexEmb {n : ℕ} (i : Fin (n + 1)) : Fin 1 ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (fun _ ↦ i) fun a b h ↦ absurd h (Subsingleton.elim a b).not_lt

@[simp]
lemma vertexEmb_apply {n : ℕ} (i : Fin (n + 1)) (j : Fin 1) : vertexEmb i j = i := (rfl)

/-- The `i`-th vertex of an `n`-simplex. -/
def vertex {n : ℕ} (σ : X.obj (op ⦋n⦌ₛ)) (i : Fin (n + 1)) : X.obj (op ⦋0⦌ₛ) :=
  face σ (vertexEmb i)

lemma vertex_def {n : ℕ} (σ : X.obj (op ⦋n⦌ₛ)) (i : Fin (n + 1)) :
    vertex σ i = face σ (vertexEmb i) := (rfl)

@[simp]
lemma vertex_face {m n : ℕ} (σ : X.obj (op ⦋n⦌ₛ)) (e : Fin (m + 1) ↪o Fin (n + 1))
    (i : Fin (m + 1)) : vertex (face σ e) i = vertex σ (e i) := by
  rw [vertex_def, vertex_def, face_face]
  congr 1

@[simp]
lemma vertex_zero (σ : X.obj (op ⦋0⦌ₛ)) : vertex σ 0 = σ := by
  rw [vertex_def, ← face_id σ, face_face]
  congr 1
  ext j : 1
  exact Subsingleton.elim (α := Fin 1) _ _

@[simp]
lemma map_vertex {n : ℕ} (f : X ⟶ Y) (σ : X.obj (op ⦋n⦌ₛ)) (i : Fin (n + 1)) :
    f.app _ (vertex σ i) = vertex (f.app _ σ) i :=
  map_face f σ _

/-- The `i`-th face `δ i σ` of an `(n + 1)`-simplex `σ`: the face opposite to its `i`-th
vertex. -/
def δ {n : ℕ} (i : Fin (n + 2)) (σ : X.obj (op ⦋n + 1⦌ₛ)) : X.obj (op ⦋n⦌ₛ) :=
  X.map (SemiSimplexCategory.δ i).op σ

lemma δ_def {n : ℕ} (i : Fin (n + 2)) (σ : X.obj (op ⦋n + 1⦌ₛ)) :
    δ i σ = X.map (SemiSimplexCategory.δ i).op σ := (rfl)

lemma δ_eq_face {n : ℕ} (i : Fin (n + 2)) (σ : X.obj (op ⦋n + 1⦌ₛ)) :
    δ i σ = face σ (Fin.succAboveOrderEmb i) := by
  rw [δ_def, face_def, ← SemiSimplexCategory.homEquiv_δ, Equiv.symm_apply_apply]

/-- The simplicial identity `δ i ∘ δ j.succ = δ j ∘ δ i.castSucc` for `i ≤ j`. -/
lemma δ_δ {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j) (σ : X.obj (op ⦋n + 2⦌ₛ)) :
    δ i (δ j.succ σ) = δ j (δ i.castSucc σ) := by
  simp only [δ_def, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    SemiSimplexCategory.δ_comp_δ h]

@[simp]
lemma map_δ {n : ℕ} (f : X ⟶ Y) (i : Fin (n + 2)) (σ : X.obj (op ⦋n + 1⦌ₛ)) :
    f.app _ (δ i σ) = δ i (f.app _ σ) := by
  rw [δ_def, δ_def, NatTrans.naturality_apply]

/-! ### Standard simplices and their boundaries -/

/-- The standard `n`-simplex, the semisimplicial set represented by `⦋n⦌ₛ`: its `m`-simplices
are the order embeddings `Fin (m + 1) ↪o Fin (n + 1)`. -/
-- `@[expose]`: without it, the compiler rejects `stdSimplex.hom`, `stdSimplex.ofHom` and the
-- definitions built on them, as their compiled types would differ in importing modules.
@[expose] def stdSimplex (n : ℕ) : SemiSSet.{u} := uliftYoneda.{u}.obj ⦋n⦌ₛ

/-- The morphism `⦋m⦌ₛ ⟶ ⦋n⦌ₛ` of a simplex of `stdSimplex n`. -/
def stdSimplex.hom {m : SemiSimplexCategoryᵒᵖ} {n : ℕ} (s : (stdSimplex.{u} n).obj m) :
    m.unop ⟶ ⦋n⦌ₛ :=
  ULift.down s

/-- The simplex of `stdSimplex n` given by a morphism `⦋m⦌ₛ ⟶ ⦋n⦌ₛ`. -/
def stdSimplex.ofHom {m : SemiSimplexCategoryᵒᵖ} {n : ℕ} (g : m.unop ⟶ ⦋n⦌ₛ) :
    (stdSimplex.{u} n).obj m :=
  ULift.up g

@[simp]
lemma stdSimplex.hom_ofHom {m : SemiSimplexCategoryᵒᵖ} {n : ℕ} (g : m.unop ⟶ ⦋n⦌ₛ) :
    stdSimplex.hom (stdSimplex.ofHom.{u} g) = g := (rfl)

@[simp]
lemma stdSimplex.ofHom_hom {m : SemiSimplexCategoryᵒᵖ} {n : ℕ} (s : (stdSimplex.{u} n).obj m) :
    stdSimplex.ofHom (stdSimplex.hom s) = s := (rfl)

@[simp]
lemma stdSimplex.hom_map {m m' : SemiSimplexCategoryᵒᵖ} {n : ℕ} (g : m ⟶ m')
    (s : (stdSimplex.{u} n).obj m) :
    stdSimplex.hom ((stdSimplex n).map g s) = g.unop ≫ stdSimplex.hom s := by
  simp only [stdSimplex, uliftYoneda_obj_map]
  rfl

@[simp]
lemma stdSimplex.map_ofHom {m m' : SemiSimplexCategoryᵒᵖ} {n : ℕ} (g : m ⟶ m')
    (f : m.unop ⟶ ⦋n⦌ₛ) :
    (stdSimplex.{u} n).map g (stdSimplex.ofHom f) = stdSimplex.ofHom (g.unop ≫ f) := by
  simp only [stdSimplex, uliftYoneda_obj_map]
  rfl

lemma stdSimplex.hom_injective {m : SemiSimplexCategoryᵒᵖ} {n : ℕ} :
    Function.Injective (stdSimplex.hom (m := m) (n := n) : (stdSimplex.{u} n).obj m → _) :=
  fun s t h ↦ by rw [← stdSimplex.ofHom_hom s, h, stdSimplex.ofHom_hom]

/-- Yoneda's lemma for the standard simplex: maps `stdSimplex n ⟶ X` correspond to the
`n`-simplices of `X`. -/
def stdSimplex.yonedaEquiv {n : ℕ} : (stdSimplex.{u} n ⟶ X) ≃ X.obj (op ⦋n⦌ₛ) :=
  uliftYonedaEquiv

lemma stdSimplex.yonedaEquiv_apply {n : ℕ} (f : stdSimplex.{u} n ⟶ X) :
    stdSimplex.yonedaEquiv f = f.app _ (stdSimplex.ofHom (𝟙 _)) := (rfl)

@[simp]
lemma stdSimplex.yonedaEquiv_symm_app {m : SemiSimplexCategoryᵒᵖ} {n : ℕ}
    (x : X.obj (op ⦋n⦌ₛ)) (s : (stdSimplex.{u} n).obj m) :
    (stdSimplex.yonedaEquiv.symm x).app m s = X.map (stdSimplex.hom s).op x := (rfl)

@[simp]
lemma stdSimplex.yonedaEquiv_symm_comp {n : ℕ} (x : X.obj (op ⦋n⦌ₛ)) (f : X ⟶ Y) :
    stdSimplex.yonedaEquiv.symm x ≫ f = stdSimplex.yonedaEquiv.symm (f.app _ x) :=
  uliftYonedaEquiv_symm_comp x f

/-- The boundary of the standard `n`-simplex: the subfunctor of the simplices that miss a
vertex, that is, whose order embedding is not surjective. -/
def boundary (n : ℕ) : Subfunctor (stdSimplex.{u} n) where
  obj _ := Set.ofPred fun s ↦
    ¬ Function.Surjective (SemiSimplexCategory.homEquiv (stdSimplex.hom s))
  map g s hs h := hs (by
    simp only [stdSimplex.hom_map, SemiSimplexCategory.homEquiv_comp, RelEmbedding.coe_trans] at h
    exact Function.Surjective.of_comp h)

@[simp]
lemma mem_boundary_iff {m : SemiSimplexCategoryᵒᵖ} {n : ℕ} (s : (stdSimplex.{u} n).obj m) :
    s ∈ (boundary n).obj m ↔
      ¬ Function.Surjective (SemiSimplexCategory.homEquiv (stdSimplex.hom s)) := Iff.rfl

/-- A simplex of `stdSimplex n` lies in the boundary if and only if its dimension is less
than `n`. -/
lemma mem_boundary_iff_len_lt {m : SemiSimplexCategoryᵒᵖ} {n : ℕ}
    (s : (stdSimplex.{u} n).obj m) : s ∈ (boundary n).obj m ↔ m.unop.len < n := by
  have hle := SemiSimplexCategory.len_le_of_hom (stdSimplex.hom s)
  have hinj := (SemiSimplexCategory.homEquiv (stdSimplex.hom s)).injective
  rw [mem_boundary_iff]
  constructor
  · intro h
    refine lt_of_le_of_ne hle fun heq ↦ h ?_
    exact ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp [heq]⟩).2
  · intro h hs
    have := Fintype.card_le_of_surjective _ hs
    simp only [Fintype.card_fin] at this
    omega

/-- The `i`-th face of the standard `(n + 1)`-simplex, as an `n`-simplex of its boundary. -/
def boundary.face {n : ℕ} (i : Fin (n + 2)) : (boundary.{u} (n + 1)).toFunctor.obj (op ⦋n⦌ₛ) :=
  ⟨stdSimplex.ofHom (SemiSimplexCategory.δ i), by
    rw [mem_boundary_iff, stdSimplex.hom_ofHom, SemiSimplexCategory.homEquiv_δ]
    intro h
    obtain ⟨j, hj⟩ := h i
    exact Fin.succAbove_ne i j hj⟩

@[simp]
lemma boundary.coe_face {n : ℕ} (i : Fin (n + 2)) :
    (boundary.face.{u} i : (stdSimplex (n + 1)).obj (op ⦋n⦌ₛ)) =
      stdSimplex.ofHom (SemiSimplexCategory.δ i) := (rfl)

lemma boundary_ι_app_face {n : ℕ} (i : Fin (n + 2)) :
    (boundary.{u} (n + 1)).ι.app _ (boundary.face i) =
      stdSimplex.ofHom (SemiSimplexCategory.δ i) := by
  simp

/-- A simplex of the boundary of `stdSimplex (n + 1)` is a face of one of the
`boundary.face i`. -/
lemma boundary.exists_eq_map_face {m : SemiSimplexCategoryᵒᵖ} {n : ℕ}
    (s : (boundary.{u} (n + 1)).toFunctor.obj m) :
    ∃ (i : Fin (n + 2)) (g : op ⦋n⦌ₛ ⟶ m),
      s = (boundary (n + 1)).toFunctor.map g (boundary.face i) := by
  obtain ⟨s, hs⟩ := s
  rw [mem_boundary_iff, Function.Surjective, not_forall] at hs
  obtain ⟨i, hi⟩ := hs
  obtain ⟨g, hg⟩ := SemiSimplexCategory.exists_eq_comp_δ (stdSimplex.hom s) i
    (fun k hk ↦ hi ⟨k, hk⟩)
  refine ⟨i, g.op, Subtype.ext (stdSimplex.hom_injective ?_)⟩
  simp [boundary.face, hg]

/-- Two maps out of the boundary of `stdSimplex (n + 1)` agree if they agree on each of its
`n + 2` faces. -/
@[ext]
lemma boundary.hom_ext {n : ℕ} {f g : (boundary.{u} (n + 1)).toFunctor ⟶ X}
    (h : ∀ i, f.app _ (boundary.face i) = g.app _ (boundary.face i)) : f = g := by
  ext m s
  obtain ⟨i, g', rfl⟩ := boundary.exists_eq_map_face s
  exact (NatTrans.naturality_apply f g' _).trans
    ((congrArg _ (h i)).trans (NatTrans.naturality_apply g g' _).symm)

/-- The two ways of writing a simplex of the boundary as a face of a `boundary.face i` differ
by morphisms `g`, `g'` with `g ≫ δ i = g' ≫ δ j`. -/
private lemma boundary.comp_δ_eq_of_map_face_eq {m : SemiSimplexCategoryᵒᵖ} {n : ℕ}
    {i j : Fin (n + 2)} {g g' : op ⦋n⦌ₛ ⟶ m}
    (h : (boundary.{u} (n + 1)).toFunctor.map g (boundary.face i) =
      (boundary (n + 1)).toFunctor.map g' (boundary.face j)) :
    g.unop ≫ SemiSimplexCategory.δ i = g'.unop ≫ SemiSimplexCategory.δ j := by
  simpa [boundary.face] using congrArg (fun t ↦ stdSimplex.hom t.val) h

/-- The function underlying `boundary.desc`: on a simplex of the boundary, written as a face
along `g` of the `i`-th face, the face of `x i` along `g`. -/
private noncomputable def boundary.descApp {n : ℕ} (x : Fin (n + 2) → X.obj (op ⦋n⦌ₛ))
    (m : SemiSimplexCategoryᵒᵖ) (s : (boundary.{u} (n + 1)).toFunctor.obj m) : X.obj m :=
  X.map (boundary.exists_eq_map_face s).choose_spec.choose
    (x (boundary.exists_eq_map_face s).choose)

private lemma boundary.descApp_eq {n : ℕ} (x : Fin (n + 2) → X.obj (op ⦋n⦌ₛ))
    (hx : ∀ ⦃a : SemiSimplexCategory⦄ (i j : Fin (n + 2)) (g g' : a ⟶ ⦋n⦌ₛ),
      g ≫ SemiSimplexCategory.δ i = g' ≫ SemiSimplexCategory.δ j →
        X.map g.op (x i) = X.map g'.op (x j))
    {m : SemiSimplexCategoryᵒᵖ} (i : Fin (n + 2)) (g : op ⦋n⦌ₛ ⟶ m) :
    boundary.descApp x m ((boundary.{u} (n + 1)).toFunctor.map g (boundary.face i)) =
      X.map g (x i) := by
  have h := (boundary.exists_eq_map_face
    ((boundary.{u} (n + 1)).toFunctor.map g (boundary.face i))).choose_spec.choose_spec
  have := hx _ _ _ _ (boundary.comp_δ_eq_of_map_face_eq h.symm)
  rw [boundary.descApp]
  simpa only [Quiver.Hom.op_unop] using this

/-- The map out of the boundary of `stdSimplex (n + 1)` with value `x i` on the `i`-th face,
for a family `x` of `n`-simplices that agree on the common faces: whenever two faces
`g ≫ δ i` and `g' ≫ δ j` of the simplex coincide, the faces of `x i` along `g` and of `x j`
along `g'` agree. See `boundary.map_eq_map_zero` and `boundary.map_eq_map_of_δ_δ` for this
condition in terms of the faces `δ` of the `x i`. -/
noncomputable def boundary.desc {n : ℕ} (x : Fin (n + 2) → X.obj (op ⦋n⦌ₛ))
    (hx : ∀ ⦃a : SemiSimplexCategory⦄ (i j : Fin (n + 2)) (g g' : a ⟶ ⦋n⦌ₛ),
      g ≫ SemiSimplexCategory.δ i = g' ≫ SemiSimplexCategory.δ j →
        X.map g.op (x i) = X.map g'.op (x j)) :
    (boundary.{u} (n + 1)).toFunctor ⟶ X where
  app m := ↾boundary.descApp x m
  naturality m m' f := by
    ext s
    obtain ⟨i, g, rfl⟩ := boundary.exists_eq_map_face s
    have h := boundary.descApp_eq x hx i (g ≫ f)
    rw [Functor.map_comp, ConcreteCategory.comp_apply, Functor.map_comp,
      ConcreteCategory.comp_apply, ← boundary.descApp_eq x hx i g] at h
    exact h

/-- The value of `boundary.desc x hx` on the simplex `g ≫ δ i`, a face of the `i`-th face, is
the face of `x i` along `g`.

Here `(boundary.desc x hx).app m` is applied as a function on the subtype
`(boundary (n + 1)).obj m`, the form to which `simp` brings `(boundary (n + 1)).toFunctor.obj m`
by `Subfunctor.toFunctor_obj`; stated on the latter, the lemma would not fire in `simp`. -/
@[simp]
lemma boundary.desc_app_ofHom_comp_δ {n : ℕ} (x : Fin (n + 2) → X.obj (op ⦋n⦌ₛ))
    (hx : ∀ ⦃a : SemiSimplexCategory⦄ (i j : Fin (n + 2)) (g g' : a ⟶ ⦋n⦌ₛ),
      g ≫ SemiSimplexCategory.δ i = g' ≫ SemiSimplexCategory.δ j →
        X.map g.op (x i) = X.map g'.op (x j))
    {m : SemiSimplexCategoryᵒᵖ} (i : Fin (n + 2)) (g : m.unop ⟶ ⦋n⦌ₛ)
    (h : stdSimplex.ofHom (g ≫ SemiSimplexCategory.δ i) ∈ (boundary.{u} (n + 1)).obj m) :
    ConcreteCategory.hom (X := ((boundary.{u} (n + 1)).obj m : Type u))
        ((boundary.desc x hx).app m) ⟨stdSimplex.ofHom (g ≫ SemiSimplexCategory.δ i), h⟩ =
      X.map g.op (x i) := by
  -- the component of `boundary.desc` is `boundary.descApp` by definition
  have : (boundary.desc x hx).app m ((boundary (n + 1)).toFunctor.map g.op (boundary.face i)) =
      X.map g.op (x i) := boundary.descApp_eq x hx i g.op
  simpa using this

/-- The value of `boundary.desc x hx` on the `i`-th face is `x i`. As in
`boundary.desc_app_ofHom_comp_δ`, the function is applied on the subtype
`(boundary (n + 1)).obj (op ⦋n⦌ₛ)`, the form that `simp` gives it. -/
@[simp]
lemma boundary.desc_app_face {n : ℕ} (x : Fin (n + 2) → X.obj (op ⦋n⦌ₛ))
    (hx : ∀ ⦃a : SemiSimplexCategory⦄ (i j : Fin (n + 2)) (g g' : a ⟶ ⦋n⦌ₛ),
      g ≫ SemiSimplexCategory.δ i = g' ≫ SemiSimplexCategory.δ j →
        X.map g.op (x i) = X.map g'.op (x j))
    (i : Fin (n + 2)) :
    ConcreteCategory.hom (X := ((boundary.{u} (n + 1)).obj (op ⦋n⦌ₛ) : Type u))
      ((boundary.desc x hx).app _) (boundary.face i) = x i := by
  have : (boundary.desc x hx).app _ ((boundary (n + 1)).toFunctor.map (𝟙 _) (boundary.face i)) =
      X.map (𝟙 _) (x i) := boundary.descApp_eq x hx i (𝟙 _)
  simpa using this

/-- Any pair of vertices satisfies the condition of `boundary.desc`: two faces `g ≫ δ i` and
`g' ≫ δ j` of the standard `1`-simplex coincide only if `i = j` and `g = g'`. -/
lemma boundary.map_eq_map_zero (x : Fin 2 → X.obj (op ⦋0⦌ₛ)) ⦃a : SemiSimplexCategory⦄
    (i j : Fin 2) (g g' : a ⟶ ⦋0⦌ₛ)
    (h : g ≫ SemiSimplexCategory.δ i = g' ≫ SemiSimplexCategory.δ j) :
    X.map g.op (x i) = X.map g'.op (x j) := by
  obtain rfl : i = j := by
    have := congrArg (fun f ↦ SemiSimplexCategory.homEquiv f 0) h
    simp only [SemiSimplexCategory.homEquiv_comp, SemiSimplexCategory.homEquiv_δ,
      RelEmbedding.coe_trans, Function.comp_apply, Fin.succAboveOrderEmb_apply,
      Fin.fin_one_eq_zero] at this
    revert this
    fin_cases i <;> fin_cases j <;> simp
  rw [cancel_mono] at h
  rw [h]

/-- The simplicial identities `δ i (x j.succ) = δ j (x i.castSucc)` for `i ≤ j` give the
condition of `boundary.desc`. -/
lemma boundary.map_eq_map_of_δ_δ {n : ℕ} (x : Fin (n + 3) → X.obj (op ⦋n + 1⦌ₛ))
    (hx : ∀ i j : Fin (n + 2), i ≤ j → δ i (x j.succ) = δ j (x i.castSucc))
    ⦃a : SemiSimplexCategory⦄ (i j : Fin (n + 3)) (g g' : a ⟶ ⦋n + 1⦌ₛ)
    (h : g ≫ SemiSimplexCategory.δ i = g' ≫ SemiSimplexCategory.δ j) :
    X.map g.op (x i) = X.map g'.op (x j) := by
  -- the case `i < j`, to which the others reduce
  have key : ∀ (i j : Fin (n + 3)) (g g' : a ⟶ ⦋n + 1⦌ₛ), i < j →
      g ≫ SemiSimplexCategory.δ i = g' ≫ SemiSimplexCategory.δ j →
        X.map g.op (x i) = X.map g'.op (x j) := by
    intro i j g g' hij h
    obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij)
    obtain ⟨c, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hij)
    have hcb : c ≤ b := Fin.castSucc_lt_succ_iff.1 hij
    obtain ⟨k, rfl⟩ := SemiSimplexCategory.exists_eq_comp_δ g b fun l hl ↦ by
      have := congrArg (fun f ↦ SemiSimplexCategory.homEquiv f l) h
      simp only [SemiSimplexCategory.homEquiv_comp, SemiSimplexCategory.homEquiv_δ,
        RelEmbedding.coe_trans, Function.comp_apply, Fin.succAboveOrderEmb_apply, hl,
        Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hcb)] at this
      exact Fin.succAbove_ne _ _ this.symm
    have hg' : g' = k ≫ SemiSimplexCategory.δ c := by
      rw [← cancel_mono (SemiSimplexCategory.δ b.succ), ← h, Category.assoc, Category.assoc,
        SemiSimplexCategory.δ_comp_δ hcb]
    subst hg'
    simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← δ_def, hx c b hcb]
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact key i j g g' hij h
  · rw [cancel_mono] at h
    rw [h]
  · exact (key j i g' g hij h.symm).symm

end SemiSSet

/-! ### The underlying semisimplicial set of a simplicial set -/

/-- The underlying semisimplicial set of a simplicial set: restriction along
`SemiSimplexCategory.toSimplexCategory`. -/
abbrev SSet.toSemiSSet : SSet.{u} ⥤ SemiSSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj SemiSimplexCategory.toSimplexCategory.op

@[simp]
lemma SSet.toSemiSSet_obj_obj (X : SSet.{u}) (n : ℕ) :
    (SSet.toSemiSSet.obj X).obj (op ⦋n⦌ₛ) = X _⦋n⦌ := (rfl)

/- The next four equations are stated in the type of their right side, a set of simplices of
`X` or `Y`, and not in that of their left side, `(SSet.toSemiSSet.obj X).obj _` or
`(SSet.toSemiSSet.obj Y).obj _`. That type reduces to the simplices of `X` or `Y` only once the
plain definition `SemiSimplexCategory.toSimplexCategory` is unfolded, which `simp` does not do,
so after the rewrite `simp` could not close the goal `a = a`, and `simp only [L]` would not
prove the lemma's own statement. -/

@[simp]
lemma SSet.toSemiSSet_map_app (X Y : SSet.{u}) (f : X ⟶ Y) (n : ℕ) (x : X _⦋n⦌) :
    Eq (α := Y _⦋n⦌) ((SSet.toSemiSSet.map f).app (op ⦋n⦌ₛ) x) (f.app _ x) := (rfl)

@[simp]
lemma SSet.toSemiSSet_face (X : SSet.{u}) {m n : ℕ} (x : X _⦋n⦌)
    (e : Fin (m + 1) ↪o Fin (n + 1)) :
    Eq (α := X _⦋m⦌) (SemiSSet.face (X := SSet.toSemiSSet.obj X) x e)
      (X.map (SimplexCategory.mkHom e.toOrderHom).op x) := (rfl)

@[simp]
lemma SSet.toSemiSSet_vertex (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) (i : Fin (n + 1)) :
    Eq (α := X _⦋0⦌) (SemiSSet.vertex (X := SSet.toSemiSSet.obj X) x i)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x) := (rfl)

@[simp]
lemma SSet.toSemiSSet_δ (X : SSet.{u}) {n : ℕ} (x : X _⦋n + 1⦌) (i : Fin (n + 2)) :
    Eq (α := X _⦋n⦌) (SemiSSet.δ (X := SSet.toSemiSSet.obj X) i x) (X.δ i x) := (rfl)

namespace SemiSSet

variable {X Y : SemiSSet.{u}}

/-! ### Trivial fibrations -/

/-- The boundary inclusions `boundary n ⟶ stdSimplex n` of semisimplicial sets. -/
def boundaryInclusions : MorphismProperty SemiSSet.{u} :=
  MorphismProperty.ofHoms fun n : ℕ ↦ (boundary.{u} n).ι

lemma boundary_ι_mem_boundaryInclusions (n : ℕ) : boundaryInclusions (boundary.{u} n).ι :=
  MorphismProperty.ofHoms.mk n

/-- A trivial fibration of semisimplicial sets: a map with the right lifting property with
respect to every boundary inclusion `boundary n ⟶ stdSimplex n`. -/
def IsTrivialFibration (p : X ⟶ Y) : Prop := boundaryInclusions.rlp p

lemma isTrivialFibration_def (p : X ⟶ Y) : IsTrivialFibration p ↔ boundaryInclusions.rlp p :=
  Iff.rfl

lemma isTrivialFibration_iff (p : X ⟶ Y) :
    IsTrivialFibration p ↔ ∀ n, HasLiftingProperty (boundary n).ι p :=
  ⟨fun h n ↦ h _ (boundary_ι_mem_boundaryInclusions n), fun h _ _ _ ⟨n⟩ ↦ h n⟩

/-- A map `p` is a trivial fibration if and only if, for every map `f` from the boundary of
`stdSimplex n` to `X` and every `n`-simplex `y` of `Y` whose boundary is `p ∘ f`, there is an
`n`-simplex of `X` with boundary `f` over `y`. -/
lemma isTrivialFibration_iff_exists_lift (p : X ⟶ Y) :
    IsTrivialFibration p ↔
      ∀ (n : ℕ) (f : (boundary.{u} n).toFunctor ⟶ X) (y : Y.obj (op ⦋n⦌ₛ)),
        f ≫ p = (boundary n).ι ≫ stdSimplex.yonedaEquiv.symm y →
          ∃ x : X.obj (op ⦋n⦌ₛ),
            (boundary n).ι ≫ stdSimplex.yonedaEquiv.symm x = f ∧ p.app _ x = y := by
  rw [isTrivialFibration_iff]
  refine ⟨fun h n f y hy ↦ ?_, fun h n ↦ ⟨fun {f g} sq ↦ ?_⟩⟩
  · have sq : CommSq f (boundary n).ι p (stdSimplex.yonedaEquiv.symm y) := ⟨hy⟩
    refine ⟨stdSimplex.yonedaEquiv sq.lift, by simp, ?_⟩
    rw [← stdSimplex.yonedaEquiv.symm.injective.eq_iff, ← stdSimplex.yonedaEquiv_symm_comp]
    simp
  · obtain ⟨x, hx, hxy⟩ := h n f (stdSimplex.yonedaEquiv g)
      (by rw [Equiv.symm_apply_apply]; exact sq.w)
    exact ⟨⟨⟨stdSimplex.yonedaEquiv.symm x, hx,
      by rw [stdSimplex.yonedaEquiv_symm_comp, hxy, Equiv.symm_apply_apply]⟩⟩⟩

/-- Trivial fibrations are stable under base change. -/
lemma IsTrivialFibration.pullback {X' Y' : SemiSSet.{u}} {p : X ⟶ Y} {p' : X' ⟶ Y'}
    {f : Y' ⟶ Y} {f' : X' ⟶ X} (sq : IsPullback f' p' p f) (hp : IsTrivialFibration p) :
    IsTrivialFibration p' :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := boundaryInclusions.rlp) sq hp

namespace IsTrivialFibration

variable {p : X ⟶ Y}

/-- A section of `p` on the simplices of dimension less than `n`, compatible with the faces
between them. -/
private structure PartialSection (p : X ⟶ Y) (n : ℕ) where
  app : ∀ k < n, Y.obj (op ⦋k⦌ₛ) → X.obj (op ⦋k⦌ₛ)
  app_comp : ∀ k (hk : k < n) y, p.app _ (app k hk y) = y
  naturality : ∀ k k' (hk : k < n) (hk' : k' < n) (g : ⦋k'⦌ₛ ⟶ ⦋k⦌ₛ) y,
    X.map g.op (app k hk y) = app k' hk' (Y.map g.op y)

/-- The map from the boundary of `stdSimplex k`, for `k ≤ n`, that a partial section below
`n` gives on the faces of a `k`-simplex `y` of `Y`. -/
private def PartialSection.boundaryMap {n : ℕ} (s : PartialSection p n) (k : ℕ) (hk : k ≤ n)
    (y : Y.obj (op ⦋k⦌ₛ)) : (boundary.{u} k).toFunctor ⟶ X where
  app K := ↾fun t ↦ s.app K.unop.len
    (lt_of_lt_of_le ((mem_boundary_iff_len_lt t.val).1 t.property) hk)
    (Y.map (stdSimplex.hom t.val).op y)
  naturality K K' g := by
    ext t
    symm
    have hK := (mem_boundary_iff_len_lt _).1 ((boundary k).toFunctor.map g t).property
    refine (s.naturality _ _ _ (lt_of_lt_of_le hK hk) g.unop _).trans ?_
    simp

private lemma PartialSection.boundaryMap_comp {n : ℕ} (s : PartialSection p n) (k : ℕ)
    (hk : k ≤ n) (y : Y.obj (op ⦋k⦌ₛ)) :
    s.boundaryMap k hk y ≫ p = (boundary k).ι ≫ stdSimplex.yonedaEquiv.symm y := by
  ext K t
  exact s.app_comp _ _ _

/-- A lift, along a trivial fibration, of a `k`-simplex `y` with the boundary that a partial
section below `n ≥ k` gives. -/
private lemma PartialSection.exists_lift (hp : IsTrivialFibration p) {n : ℕ}
    (s : PartialSection p n) (k : ℕ) (hk : k ≤ n) (y : Y.obj (op ⦋k⦌ₛ)) :
    ∃ x : X.obj (op ⦋k⦌ₛ), (boundary k).ι ≫ stdSimplex.yonedaEquiv.symm x = s.boundaryMap k hk y ∧
      p.app _ x = y :=
  (isTrivialFibration_iff_exists_lift p).1 hp k _ y (s.boundaryMap_comp k hk y)

/-- The extension of a partial section below `n` to one below `n + 1`, by lifting the
`n`-simplices of `Y`. -/
private noncomputable def PartialSection.extend (hp : IsTrivialFibration p) {n : ℕ}
    (s : PartialSection p n) : PartialSection p (n + 1) where
  app k hk y := if h : k < n then s.app k h y else (s.exists_lift hp k (by omega) y).choose
  app_comp k hk y := by
    split_ifs with h
    · exact s.app_comp k h y
    · exact (s.exists_lift hp k (by omega) y).choose_spec.2
  naturality k k' hk hk' g y := by
    have hle := SemiSimplexCategory.len_le_of_hom g
    simp only at hle
    by_cases h : k < n
    · have h' : k' < n := by omega
      simp only [h, h', ↓reduceDIte]
      exact s.naturality k k' h h' g y
    by_cases h' : k' < n
    · simp only [h, h', ↓reduceDIte]
      have hx := congrArg (fun φ ↦ φ.app (op ⦋k'⦌ₛ) ⟨stdSimplex.ofHom g, by
        rw [mem_boundary_iff_len_lt]; exact lt_of_lt_of_le h' (by omega)⟩)
        (s.exists_lift hp k (by omega) y).choose_spec.1
      exact hx
    · obtain rfl : k' = k := by omega
      simp only [h, ↓reduceDIte, SemiSimplexCategory.hom_eq_id g, op_id]
      simp

/-- Partial sections below every `n`, each extending the previous one. -/
private noncomputable def partialSection (hp : IsTrivialFibration p) :
    ∀ n, PartialSection p n
  | 0 => ⟨fun k hk ↦ absurd hk (Nat.not_lt_zero k), fun k hk ↦ absurd hk (Nat.not_lt_zero k),
      fun k _ hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  | n + 1 => (partialSection hp n).extend hp

private lemma partialSection_app (hp : IsTrivialFibration p) (n k : ℕ) (hk : k < n)
    (y : Y.obj (op ⦋k⦌ₛ)) :
    (partialSection hp n).app k hk y = (partialSection hp (k + 1)).app k (by omega) y := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : k < n
    · rw [← ih h]
      simp only [partialSection, PartialSection.extend, h, ↓reduceDIte]
    · obtain rfl : k = n := by omega
      rfl

/-- A trivial fibration of semisimplicial sets has a section. -/
lemma exists_section (hp : IsTrivialFibration p) : ∃ s : Y ⟶ X, s ≫ p = 𝟙 Y := by
  refine ⟨{
    app K := ↾fun y ↦ (partialSection hp (K.unop.len + 1)).app _ (Nat.lt_succ_self _) y
    naturality K K' g := by
      ext y
      symm
      have hle := SemiSimplexCategory.len_le_of_hom g.unop
      exact ((partialSection hp _).naturality _ _ (Nat.lt_succ_self _)
        (Nat.lt_succ_of_le hle) g.unop y).trans (partialSection_app hp _ _ _ _) }, ?_⟩
  ext K y
  exact (partialSection hp _).app_comp _ (Nat.lt_succ_self _) y

end IsTrivialFibration

end SemiSSet

end SymplecticGeometry

end
