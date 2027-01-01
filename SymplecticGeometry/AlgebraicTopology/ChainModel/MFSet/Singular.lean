/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Simplicial

/-!
# The MF-set of singular simplices of a space

For a topological space `B`, the MF-set `SymplecticGeometry.MFSet.singular B` has an index for
each singular simplex of `B`: a pair of a natural number `n` (in `ULift ℕ`) and a continuous map
`f` from the standard simplex `PLCell.simplex n` to `B`. The cell of `(n, f)` is
`PLCell.simplex n`, as in the standard simplicial MF-set `SymplecticGeometry.MFSet.simplicial`,
and the face of `(n, f)` at a nonempty set `V` of vertices is the singular simplex
`SymplecticGeometry.MFSet.singularFace f V`, the restriction of `f` to the face at `V` read on
the standard simplex of dimension `V.card - 1` through `PLCell.simplexFaceIso n V`, with which
the face is identified. The axioms are those of `SymplecticGeometry.MFSet.simplicial`, together
with the matching identities of the faces of the maps.

Forgetting the map gives the morphism `SymplecticGeometry.MFSet.singularToSimplicial B` to the
standard simplicial MF-set, with identity isomorphisms of cells, and composing with continuous
maps makes `singular` a functor from topological spaces to MF-sets,
`SymplecticGeometry.MFSet.singularFunctor`, compatible with these morphisms.

## Main definitions

* `SymplecticGeometry.MFSet.singularFace`: the face of a singular simplex at a set of vertices.
* `SymplecticGeometry.MFSet.singular`: the MF-set of singular simplices of a space.
* `SymplecticGeometry.MFSet.singularToSimplicial`: its morphism to the standard simplicial
  MF-set, which forgets the map.
* `SymplecticGeometry.MFSet.singularMap`, `SymplecticGeometry.MFSet.singularFunctor`: its
  functoriality in continuous maps.

## Main results

* `SymplecticGeometry.MFSet.singularFace_top`,
  `SymplecticGeometry.MFSet.singularFace_singularFace`: the face at the greatest set of vertices
  and the faces of faces of a singular simplex.
* `SymplecticGeometry.MFSet.singular_ι`, `SymplecticGeometry.MFSet.singular_cell`,
  `SymplecticGeometry.MFSet.singular_faceIdx`, `SymplecticGeometry.MFSet.singular_faceIso`:
  its indices, cells, face indices and face identifications.
* `SymplecticGeometry.MFSet.singular_cellFaceMap`: its face maps are those of `simplicial`.
* `SymplecticGeometry.MFSet.singularMap_comp_singularToSimplicial`: the morphisms to the
  standard simplicial MF-set are natural in the space.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe u

namespace MFSet

variable {B B' B'' : Type u} [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']

/-- The **face of a singular simplex** `f : PLCell.simplex n → B` at a nonempty set `V` of
vertices: the singular simplex of dimension `V.card - 1` that maps a point `x` to the image
under `f` of the point of the face at `V` that `PLCell.simplexFaceIso n V` sends to `x`, that is,
`f` after the face map `MFSet.cellFaceMap` of `simplicial` at `V`. -/
def singularFace {n : ℕ} (f : C(PLCell.simplex.{u} n, B)) (V : (PLCell.simplex.{u} n).Idx) :
    C(PLCell.simplex.{u} (V.val.card - 1), B) :=
  f.comp (simplicial.cellFaceMap ⟨n⟩ V)

/-- The face of a singular simplex `f` at `V` maps `x` to the image under `f` of the inverse of
`PLCell.simplexFaceIso n V` at `x`. -/
@[simp]
theorem singularFace_apply {n : ℕ} (f : C(PLCell.simplex.{u} n, B))
    (V : (PLCell.simplex.{u} n).Idx) (x : PLCell.simplex.{u} (V.val.card - 1)) :
    singularFace f V x = f (inv (PLCell.simplexFaceIso n V) x).val :=
  congrArg f (simplicial.cellFaceMap_apply ⟨n⟩ V x)

/-- The face opposite to `i` of a singular simplex `f` of dimension `n + 1`, read on the standard
`n`-simplex through the cast along the number of vertices of the face, is `f` after the
push-forward of the weights along `Fin.succAbove i`. -/
theorem singularFace_simplexFacet_eqToHom_apply {n : ℕ} (f : C(PLCell.simplex.{u} (n + 1), B))
    (i : Fin (n + 2)) (x : PLCell.simplex.{u} n) :
    singularFace f (PLCell.simplexFacet i)
        (eqToHom (congrArg PLCell.simplex.{u} (PLCell.card_simplexFacet_sub_one i).symm) x) =
      f (Convexity.StdSimplex.map (fun m : ULift.{u} (Fin (n + 1)) => (⟨i.succAbove m.down⟩ :
        ULift.{u} (Fin (n + 2)))) x) := by
  rw [singularFace_apply, PLCell.coe_inv_simplexFaceIso_simplexFacet_eqToHom_apply]

/-- The face of a composite `g ∘ f` of a singular simplex with a continuous map is the composite
of the face of `f` with `g`. -/
@[simp]
theorem singularFace_comp {n : ℕ} (g : C(B, B')) (f : C(PLCell.simplex.{u} n, B))
    (V : (PLCell.simplex.{u} n).Idx) : singularFace (g.comp f) V = g.comp (singularFace f V) :=
  (rfl)

/-- The face of a singular simplex `f` at the greatest set of vertices is `f`, read through the
cast `eqToHom` of standard simplices along `SymplecticGeometry.MFSet.faceIdx_top`. -/
theorem singularFace_top {n : ULift.{u} ℕ} (f : C(PLCell.simplex.{u} n.down, B))
    (x : PLCell.simplex.{u} ((⊤ : (PLCell.simplex.{u} n.down).Idx).val.card - 1)) :
    singularFace f ⊤ x = f (eqToHom (congrArg simplicial.cell (simplicial.faceIdx_top n)) x) := by
  rw [singularFace_apply, ← simplicial_faceIso, simplicial.inv_faceIso_top_apply_coe]

/-- The face of a face of a singular simplex `f`: the face of `singularFace f s` at the image of a
set `t` of vertices of the face at `s` is the face of `f` at `t.val`, read through the cast
`eqToHom` of standard simplices along `SymplecticGeometry.MFSet.faceIdx_faceIdx`. -/
theorem singularFace_singularFace {n : ULift.{u} ℕ} (f : C(PLCell.simplex.{u} n.down, B))
    (s : (PLCell.simplex.{u} n.down).Idx) (t : ((PLCell.simplex.{u} n.down).face s).Idx)
    (x : PLCell.simplex.{u} (((PLCell.simplexFaceIso n.down s).idxIso t).val.card - 1)) :
    singularFace (singularFace f s) ((PLCell.simplexFaceIso n.down s).idxIso t) x =
      singularFace f t.val
        (eqToHom (congrArg simplicial.cell (simplicial.faceIdx_faceIdx n s t)) x) := by
  rw [singularFace_apply, singularFace_apply, singularFace_apply]
  -- `simplicial_faceIso` cannot be rewritten here, since `x`'s type depends on the face
  -- identification; the face identifications of `simplicial` are `PLCell.simplexFaceIso` by
  -- definition, as `simplicial_faceIso` states.
  exact congrArg f (simplicial.inv_faceIso_faceIso_apply_coe n s t x)

/-- Two singular simplices `(m, f)` and `(n, g)` are equal when `m = n` and `f` agrees with `g`
through the cast `eqToHom` of standard simplices along that equality. -/
theorem singular_sigma_ext {m n : ULift.{u} ℕ} (h : m = n) {f : C(PLCell.simplex.{u} m.down, B)}
    {g : C(PLCell.simplex.{u} n.down, B)}
    (hfg : ∀ x, f x = g (eqToHom (congrArg simplicial.cell h) x)) :
    (⟨m, f⟩ : Σ n : ULift.{u} ℕ, C(PLCell.simplex.{u} n.down, B)) = ⟨n, g⟩ := by
  subst h
  exact Sigma.ext rfl (heq_of_eq (ContinuousMap.ext fun x => by simpa using hfg x))

variable (B) in
/-- The **MF-set of singular simplices** of a space `B`: its indices are the pairs of a natural
number `n`, lifted to `ULift ℕ`, and a continuous map `f` from the standard simplex
`PLCell.simplex n` to `B`; the cell of `(n, f)` is `PLCell.simplex n`, and its face at a
nonempty set `V` of vertices has the index `(V.card - 1, singularFace f V)`, with which it is
identified through `PLCell.simplexFaceIso n V`, as in `SymplecticGeometry.MFSet.simplicial`. -/
@[expose, implicit_reducible]
def singular : MFSet.{u} where
  ι := Σ n : ULift.{u} ℕ, C(PLCell.simplex.{u} n.down, B)
  cell i := simplicial.cell i.1
  faceIdx i V := ⟨simplicial.faceIdx i.1 V, singularFace i.2 V⟩
  faceIso i V := simplicial.faceIso i.1 V
  faceIdx_top i := singular_sigma_ext (simplicial.faceIdx_top i.1) (singularFace_top i.2)
  faceIso_top i := simplicial.faceIso_top i.1
  faceIdx_faceIdx i s t :=
    singular_sigma_ext (simplicial.faceIdx_faceIdx i.1 s t) (singularFace_singularFace i.2 s t)
  faceIso_faceIso i s t := simplicial.faceIso_faceIso i.1 s t

/-- The indices of the MF-set of singular simplices of `B` are the singular simplices of `B`: the
pairs of a natural number `n`, lifted to `ULift ℕ`, and a continuous map from
`PLCell.simplex n` to `B`. -/
@[simp]
theorem singular_ι : (singular B).ι = Σ n : ULift.{u} ℕ, C(PLCell.simplex.{u} n.down, B) :=
  (rfl)

/-- The cell of a singular simplex `(n, f)` in the MF-set of singular simplices is the standard
`n`-simplex. -/
@[simp]
theorem singular_cell (i : (singular B).ι) : (singular B).cell i = PLCell.simplex.{u} i.1.down :=
  (rfl)

/-- In the MF-set of singular simplices, the face of a singular simplex `(n, f)` at a nonempty set
`V` of vertices has the index `(V.card - 1, singularFace f V)`. -/
@[simp]
theorem singular_faceIdx (i : (singular B).ι) (V : ((singular B).cell i).Idx) :
    (singular B).faceIdx i V = ⟨⟨V.val.card - 1⟩, singularFace i.2 V⟩ :=
  (rfl)

/-- In the MF-set of singular simplices, the face of the cell of `(n, f)` at a nonempty set `V` of
vertices is identified with the standard simplex of dimension `V.card - 1` by
`PLCell.simplexFaceIso n V`. -/
@[simp]
theorem singular_faceIso (i : (singular B).ι) (V : ((singular B).cell i).Idx) :
    (singular B).faceIso i V = PLCell.simplexFaceIso i.1.down V :=
  (rfl)

/-- The face map of the cell of a singular simplex `(n, f)` at a nonempty set `V` of vertices is
the face map of `simplicial` at `V`: both face identifications are `PLCell.simplexFaceIso n V`. -/
theorem singular_cellFaceMap (i : (singular B).ι) (V : ((singular B).cell i).Idx) :
    (singular B).cellFaceMap i V = simplicial.cellFaceMap i.1 V :=
  ContinuousMap.ext fun x => by
    rw [cellFaceMap_apply, cellFaceMap_apply, singular_faceIso, simplicial_faceIso]

/-! ### The morphism to the standard simplicial MF-set -/

variable (B) in
/-- The **morphism from the MF-set of singular simplices of `B` to the standard simplicial
MF-set** that forgets the map: it sends a singular simplex `(n, f)` to `n`, with the identity
isomorphism of the cell `PLCell.simplex n`. -/
@[expose]
def singularToSimplicial : singular B ⟶ simplicial.{u} where
  map i := i.1
  iso i := 𝟙 ((singular B).cell i)
  map_faceIdx i s := by simp
  faceIso_comp_iso i s := by simp [PLCell.Iso.face_id]

/-- The morphism from the MF-set of singular simplices to the standard simplicial MF-set sends a
singular simplex `(n, f)` to `n`. -/
@[simp]
theorem singularToSimplicial_map (i : (singular B).ι) : (singularToSimplicial B).map i = i.1 :=
  (rfl)

/-- The isomorphisms of cells of the morphism from the MF-set of singular simplices to the
standard simplicial MF-set are identities. -/
@[simp]
theorem singularToSimplicial_iso (i : (singular B).ι) :
    (singularToSimplicial B).iso i = 𝟙 (PLCell.simplex.{u} i.1.down) :=
  (rfl)

/-- The isomorphisms of cells of the morphism from the MF-set of singular simplices to the
standard simplicial MF-set fix every point. -/
-- A pre-lemma, so that `simp` uses it before `singularToSimplicial_iso` rewrites the isomorphism
-- of cells to an identity, after which `CategoryTheory.id_apply` no longer applies.
-- The equation is at the type of `n`: at the cell of the image of `i`, which is that type only by
-- unfolding, `simp` would rewrite the left side but not close `a = a`.
@[simp↓]
theorem singularToSimplicial_iso_apply (i : (singular B).ι) (n : (singular B).cell i) :
    @Eq ((singular B).cell i) ((singularToSimplicial B).iso i n) n :=
  CategoryTheory.id_apply n

/-- The inverses of the isomorphisms of cells of the morphism from the MF-set of singular
simplices to the standard simplicial MF-set fix every point. -/
-- A pre-lemma, for the same reason as `singularToSimplicial_iso_apply`.
@[simp↓]
theorem inv_singularToSimplicial_iso_apply (i : (singular B).ι) (n : (singular B).cell i) :
    inv ((singularToSimplicial B).iso i) n = n :=
  PLCell.inv_id_apply _ n

/-! ### Functoriality in the space -/

/-- The **morphism of MF-sets of singular simplices induced by a continuous map** `g : B → B'`:
it sends a singular simplex `(n, f)` to `(n, g ∘ f)`, with the identity isomorphism of the cell
`PLCell.simplex n`. -/
@[expose]
def singularMap (g : C(B, B')) : singular B ⟶ singular B' where
  map i := ⟨i.1, g.comp i.2⟩
  iso i := 𝟙 ((singular B).cell i)
  -- Both sides are `(⟨V.card - 1⟩, g ∘ singularFace f V)` by `singular_faceIdx` and
  -- `singularFace_comp`, which hold by definition; `rw` cannot rewrite the first component of
  -- the dependent pair alone.
  map_faceIdx i s := by rw [PLCell.id_idxIso_apply]; rfl
  faceIso_comp_iso i s := by simp [PLCell.Iso.face_id]

/-- The morphism induced by a continuous map `g` sends a singular simplex `(n, f)` to
`(n, g ∘ f)`. -/
@[simp]
theorem singularMap_map (g : C(B, B')) (i : (singular B).ι) :
    (singularMap g).map i = ⟨i.1, g.comp i.2⟩ :=
  (rfl)

/-- The isomorphisms of cells of the morphism induced by a continuous map are identities. -/
@[simp]
theorem singularMap_iso (g : C(B, B')) (i : (singular B).ι) :
    (singularMap g).iso i = 𝟙 (PLCell.simplex.{u} i.1.down) :=
  (rfl)

variable (B) in
/-- The identity map of `B` induces the identity of its MF-set of singular simplices. -/
@[simp]
theorem singularMap_id : singularMap (ContinuousMap.id B) = 𝟙 (singular B) :=
  (rfl)

/-- The morphism induced by a composite of continuous maps is the composite of the induced
morphisms. -/
theorem singularMap_comp (g : C(B, B')) (g' : C(B', B'')) :
    singularMap (g'.comp g) = singularMap g ≫ singularMap g' :=
  -- The indices agree by definition, and the isomorphisms of cells are identities.
  hom_hext (fun _ => rfl) fun _ => heq_of_eq (Category.comp_id _).symm

/-- The morphisms from the MF-sets of singular simplices to the standard simplicial MF-set are
natural in the space: composing the morphism induced by a continuous map with the morphism to
the standard simplicial MF-set gives the morphism to the standard simplicial MF-set. -/
@[simp]
theorem singularMap_comp_singularToSimplicial (g : C(B, B')) :
    singularMap g ≫ singularToSimplicial B' = singularToSimplicial B :=
  -- The indices agree by definition, and the isomorphisms of cells are identities.
  hom_hext (fun _ => rfl) fun _ => heq_of_eq (Category.comp_id _)

/-- The **MF-set of singular simplices, as a functor** from topological spaces to MF-sets: a
space goes to its MF-set of singular simplices `SymplecticGeometry.MFSet.singular`, and a
continuous map to the morphism `SymplecticGeometry.MFSet.singularMap` that it induces. -/
@[expose]
def singularFunctor : TopCat.{u} ⥤ MFSet.{u} where
  obj X := singular X
  map g := singularMap g.hom
  map_id X := singularMap_id X
  map_comp g g' := singularMap_comp g.hom g'.hom

/-- The MF-set of singular simplices functor sends a space to its MF-set of singular
simplices. -/
@[simp]
theorem singularFunctor_obj (X : TopCat.{u}) : singularFunctor.obj X = singular X :=
  (rfl)

/-- The MF-set of singular simplices functor sends a continuous map to the morphism that it
induces. -/
@[simp]
theorem singularFunctor_map {X Y : TopCat.{u}} (g : X ⟶ Y) :
    singularFunctor.map g = singularMap g.hom :=
  (rfl)

end MFSet

end SymplecticGeometry

end
