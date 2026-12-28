/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Basic

/-!
# Pushouts of MF-sets along morphisms injective on indices

The pushout of morphisms `f : X ⟶ Y` and `g : X ⟶ Z` with `f.map` injective,
`SymplecticGeometry.MFSet.pushout`, glues `Y` onto `Z` along `X`: its indices are those of `Y`
outside the range of `f.map` and those of `Z`. An index `f.map x` of `Y` goes to the index
`g.map x`, its cell being compared with the cell there through the inverse of `f.iso x` followed
by `g.iso x`, where `x` is unique since `f.map` is injective. Such gluings attach new cells along
cells that are already there, as in the construction of saturated MF-sets [Pardon2016, §8.7].

## Main definitions

* `SymplecticGeometry.MFSet.pushout`, with `SymplecticGeometry.MFSet.pushout.inl`,
  `SymplecticGeometry.MFSet.pushout.inr` and `SymplecticGeometry.MFSet.pushout.desc`: the pushout
  of morphisms of MF-sets along a morphism that is injective on indices.

## Main results

* `SymplecticGeometry.MFSet.pushout.isColimit`, `SymplecticGeometry.MFSet.pushout.isPushout`,
  `SymplecticGeometry.MFSet.hasPushout_of_injective`: the pushout cocone is a colimit, so its
  square is a pushout square and pushouts along morphisms injective on indices exist.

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

variable {Y Z : MFSet.{u}}

section Pushout

/-- The indices of the pushout of `f : X ⟶ Y` and of a morphism `X ⟶ Z`: those of `Y` outside the
range of `f.map`, and those of `Z`. -/
abbrev PushoutIdx {X : MFSet.{u}} (f : X ⟶ Y) (Z : MFSet.{u}) : Type u :=
  {j : Y.ι // j ∉ Set.range f.map} ⊕ Z.ι

/-- The cell of an index of the pushout: the cell of `Y` or of `Z` that it comes from. It is
reducible, so that the cell of `.inl j` unfolds to `Y.cell j.val` and that of `.inr k` to
`Z.cell k` when implicit arguments are unified. -/
@[expose, reducible]
def pushoutCell {X : MFSet.{u}} (f : X ⟶ Y) (Z : MFSet.{u}) : PushoutIdx f Z → PLCell.{u}
  | .inl j => Y.cell j.val
  | .inr k => Z.cell k

variable {X : MFSet.{u}} (f : X ⟶ Y) (g : X ⟶ Z)

open Classical in
/-- The index in the pushout of an index `j` of `Y`, with the isomorphism of cells from the cell of
`j` to its cell. For `j` in the range of `f.map`, with a chosen preimage `x`, it is the index of
`g.map x`, through the inverse of `f.iso x` followed by `g.iso x`; the preimage is unique when
`f.map` is injective. For `j` outside the range of `f.map`, it is the index `j` itself, through
the identity. -/
def pushoutInlData (j : Y.ι) : Σ p : PushoutIdx f Z, Y.cell j ⟶ pushoutCell f Z p :=
  if h : j ∈ Set.range f.map then
    ⟨.inr (g.map h.choose),
      eqToHom (congrArg Y.cell h.choose_spec.symm) ≫ inv (f.iso h.choose) ≫ g.iso h.choose⟩
  else ⟨.inl ⟨j, h⟩, 𝟙 _⟩

/-- When `f.map` is injective, the index `f.map x` goes to the index of `g.map x` in the pushout,
through the inverse of `f.iso x` followed by `g.iso x`. -/
@[simp]
theorem pushoutInlData_map (hf : Function.Injective f.map) (x : X.ι) :
    pushoutInlData f g (f.map x) = ⟨.inr (g.map x), inv (f.iso x) ≫ g.iso x⟩ := by
  have key : ∀ c (e : f.map c = f.map x),
      (⟨.inr (g.map c), eqToHom (congrArg Y.cell e.symm) ≫ inv (f.iso c) ≫ g.iso c⟩ :
        Σ p : PushoutIdx f Z, Y.cell (f.map x) ⟶ pushoutCell f Z p) =
        ⟨.inr (g.map x), inv (f.iso x) ≫ g.iso x⟩ := by
    intro c e
    obtain rfl := hf e
    simp
  have h : f.map x ∈ Set.range f.map := ⟨x, rfl⟩
  rw [pushoutInlData, dite_eq_left h]
  exact key _ h.choose_spec

/-- An index outside the range of `f.map` goes to itself in the pushout, through the identity. -/
@[simp]
theorem pushoutInlData_of_notMem {j : Y.ι} (h : j ∉ Set.range f.map) :
    pushoutInlData f g j = ⟨.inl ⟨j, h⟩, 𝟙 _⟩ := by
  rw [pushoutInlData, dite_eq_right h]

/-- The identity of the cell of an index `j` of `Y` outside the range of `f.map`, read as an
isomorphism to the cell of `j` in the pushout, is the identity on strata. -/
private theorem pushoutCell_inl_idxIso_id {j : Y.ι} (h : j ∉ Set.range f.map)
    (s : (Y.cell j).Idx) :
    PLCell.Iso.idxIso (X := Y.cell j) (Y := pushoutCell f Z (.inl ⟨j, h⟩)) (𝟙 (Y.cell j)) s =
      s :=
  DFunLike.congr_fun (PLCell.id_idxIso (Y.cell j)) s

/-- When `pushoutInlData f g j = ⟨p, φ⟩`, its isomorphism of cells is `φ`, followed by the
isomorphism `eqToHom` along the equality of the indices. -/
theorem pushoutInlData_snd_eq {j : Y.ι} {p : PushoutIdx f Z}
    {φ : Y.cell j ⟶ pushoutCell f Z p} (h : pushoutInlData f g j = ⟨p, φ⟩) :
    (pushoutInlData f g j).2 =
      φ ≫ eqToHom (congrArg (pushoutCell f Z) (congrArg Sigma.fst h).symm) := by
  generalize pushoutInlData f g j = d at h ⊢
  subst h
  simp

/-- The face index in the pushout: at an index `j` of `Y`, the index in the pushout of the face
index of `j` in `Y`, and that of `Z` at an index of `Z`. It is `implicit_reducible`, so that when
implicit arguments are unified the face index at an index `.inr k` of `Z` unfolds to `.inr` of the
face index of `k` in `Z`. -/
@[expose, implicit_reducible]
def pushoutFaceIdx : (p : PushoutIdx f Z) → (pushoutCell f Z p).Idx → PushoutIdx f Z
  | .inl j, s => (pushoutInlData f g (Y.faceIdx j.val s)).1
  | .inr k, s => .inr (Z.faceIdx k s)

/-- The face identification in the pushout: at an index `j` of `Y`, that of `Y` followed by the
isomorphism of cells of `pushoutInlData` at its face index, and that of `Z` at an index of `Z`. -/
@[expose]
def pushoutFaceIso : (p : PushoutIdx f Z) → (s : (pushoutCell f Z p).Idx) →
    (pushoutCell f Z p).face s ⟶ pushoutCell f Z (pushoutFaceIdx f g p s)
  | .inl j, s => Y.faceIso j.val s ≫ (pushoutInlData f g (Y.faceIdx j.val s)).2
  | .inr k, s => Z.faceIso k s

/-- In the pushout, the face index of an index `j` of `Y` at `s` is the index in the pushout of
the face index of `j` in `Y`. -/
@[simp]
theorem pushoutFaceIdx_inl (j : {j : Y.ι // j ∉ Set.range f.map}) (s : (Y.cell j.val).Idx) :
    pushoutFaceIdx f g (.inl j) s = (pushoutInlData f g (Y.faceIdx j.val s)).1 :=
  (rfl)

/-- In the pushout, the face index of an index `k` of `Z` at `s` is that of `Z`. -/
@[simp]
theorem pushoutFaceIdx_inr (k : Z.ι) (s : (Z.cell k).Idx) :
    pushoutFaceIdx f g (.inr k) s = .inr (Z.faceIdx k s) :=
  (rfl)

/-- In the pushout, the face identification of an index `j` of `Y` at `s` is that of `Y`,
followed by the isomorphism of cells of `pushoutInlData` at its face index. -/
@[simp]
theorem pushoutFaceIso_inl (j : {j : Y.ι // j ∉ Set.range f.map}) (s : (Y.cell j.val).Idx) :
    pushoutFaceIso f g (.inl j) s =
      Y.faceIso j.val s ≫ (pushoutInlData f g (Y.faceIdx j.val s)).2 :=
  (rfl)

/-- In the pushout, the face identification of an index `k` of `Z` at `s` is that of `Z`. -/
@[simp]
theorem pushoutFaceIso_inr (k : Z.ι) (s : (Z.cell k).Idx) :
    pushoutFaceIso f g (.inr k) s = Z.faceIso k s :=
  (rfl)

/-- The indices given by `pushoutInlData` are compatible with the face indices: the face index in
the pushout of the index of `j`, at the image of `s`, is the index of the face index of `j` at
`s`. -/
theorem pushoutFaceIdx_inlData (hf : Function.Injective f.map) (j : Y.ι) (s : (Y.cell j).Idx) :
    pushoutFaceIdx f g (pushoutInlData f g j).1 ((pushoutInlData f g j).2.idxIso s) =
      (pushoutInlData f g (Y.faceIdx j s)).1 := by
  by_cases h : j ∈ Set.range f.map
  · obtain ⟨x, rfl⟩ := h
    obtain ⟨s, rfl⟩ := (f.iso x).idxIso.surjective s
    rw [pushoutInlData_map f g hf, ← f.map_faceIdx, pushoutInlData_map f g hf]
    simp [pushoutFaceIdx]
  · rw [pushoutInlData_of_notMem f g h]
    exact congrArg (fun u => (pushoutInlData f g (Y.faceIdx j u)).1)
      (pushoutCell_inl_idxIso_id f h s)

/-- The isomorphisms of cells given by `pushoutInlData` are compatible with the face
identifications, up to the cast along the equality of `pushoutFaceIdx_inlData`. -/
theorem pushoutFaceIso_inlData (hf : Function.Injective f.map) (j : Y.ι) (s : (Y.cell j).Idx)
    (h : pushoutFaceIdx f g (pushoutInlData f g j).1 ((pushoutInlData f g j).2.idxIso s) =
      (pushoutInlData f g (Y.faceIdx j s)).1) :
    Y.faceIso j s ≫ (pushoutInlData f g (Y.faceIdx j s)).2 =
      (pushoutInlData f g j).2.face s ≫
        pushoutFaceIso f g (pushoutInlData f g j).1 ((pushoutInlData f g j).2.idxIso s) ≫
          eqToHom (congrArg (pushoutCell f Z) h) := by
  by_cases hj : j ∈ Set.range f.map
  · obtain ⟨x, rfl⟩ := hj
    obtain ⟨s, rfl⟩ := (f.iso x).idxIso.surjective s
    revert h
    rw [pushoutInlData_map f g hf x]
    dsimp only [pushoutFaceIso, pushoutFaceIdx, pushoutCell]
    intro h
    -- Move `f.iso` across the face identifications of `Y`, cancel it with its inverse, and move
    -- `g.iso` across those of `Z`.
    rw [dcongr_arg (fun j => (pushoutInlData f g j).2) (f.map_faceIdx x s).symm,
      pushoutInlData_snd_eq f g (pushoutInlData_map f g hf _)]
    have key : Y.faceIso (f.map x) ((f.iso x).idxIso s) ≫
        eqToHom (congrArg Y.cell (f.map_faceIdx x s).symm) =
          inv ((f.iso x).face s) ≫ X.faceIso x s ≫ f.iso (X.faceIdx x s) := by
      rw [IsIso.eq_inv_comp, f.faceIso_comp_iso]
    rw [reassoc_of% key]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    rw [reassoc_of% g.faceIso_comp_iso, PLCell.Iso.face_comp, PLCell.Iso.face_inv]
    simp only [Category.assoc]
    rw [← eqToHom_naturality_assoc (C := PLCell.{u}) (fun s => PLCell.Iso.face (g.iso x) s)
      (by simp : s = PLCell.Iso.idxIso (inv (C := PLCell.{u}) (f.iso x)) ((f.iso x).idxIso s))]
    simp only [eqToHom_trans_assoc]
    rw [← eqToHom_naturality_assoc (C := PLCell.{u}) (Z.faceIso (g.map x))
      (by simp : (g.iso x).idxIso s =
        PLCell.Iso.idxIso (inv (C := PLCell.{u}) (f.iso x) ≫ g.iso x) ((f.iso x).idxIso s))]
    -- What is left differs only by `eqToHom`, whose types are written with `pushoutCell` on one
    -- side and with the cells of `Z` on the other, so they are compared by `exact`.
    congr 3
    exact (eqToHom_trans (C := PLCell.{u}) _ _).trans (eqToHom_trans (C := PLCell.{u}) _ _).symm
  · revert h
    rw [pushoutInlData_of_notMem f g hj]
    intro h
    simp only [PLCell.Iso.face_id]
    -- `pushoutFaceIso` at `.inl ⟨j, hj⟩` and `s` is `Y.faceIso j s ≫ (pushoutInlData f g _).2` by
    -- definition; the `eqToHom` are compared by `exact`, as their types are written differently.
    exact ((eqToHom_naturality_assoc (C := PLCell.{u}) (pushoutFaceIso f g (.inl ⟨j, hj⟩))
      (pushoutCell_inl_idxIso_id f hj s).symm _).symm.trans ((congrArg _
        ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (Category.comp_id _))).symm

/-- The **pushout** of morphisms of MF-sets `f : X ⟶ Y` and `g : X ⟶ Z` with `f.map` injective:
the MF-set obtained by gluing `Y` onto `Z` along `X`. Its indices are those of `Y` outside the
range of `f.map` and those of `Z`, each with its cell; the face identifications are those of `Y`
followed, at a face index `f.map x`, by the inverse of `f.iso x` and by `g.iso x`, and those of
`Z`.

It is reducible, so that its indices and cells unfold to `PushoutIdx` and `pushoutCell` when
implicit arguments are unified. -/
@[expose, reducible]
def pushout (hf : Function.Injective f.map) : MFSet.{u} where
  ι := PushoutIdx f Z
  cell := pushoutCell f Z
  faceIdx := pushoutFaceIdx f g
  faceIso := pushoutFaceIso f g
  faceIdx_top
    | .inl j => by
      dsimp only [pushoutFaceIdx, pushoutCell]
      rw [faceIdx_top, pushoutInlData_of_notMem f g j.property]
    | .inr k => congrArg Sum.inr (Z.faceIdx_top k)
  faceIso_top
    | .inl j => by
      have h : Y.faceIso j.val ⊤ ≫ (pushoutInlData f g (Y.faceIdx j.val ⊤)).2 =
          (Y.cell j.val).faceTopIso ≫
            eqToHom (congrArg (pushoutCell f Z)
              (show Sum.inl j = (pushoutInlData f g (Y.faceIdx j.val ⊤)).1 by
                rw [faceIdx_top, pushoutInlData_of_notMem f g j.property])) := by
        rw [dcongr_arg (fun j => (pushoutInlData f g j).2) (Y.faceIdx_top j.val),
          pushoutInlData_snd_eq f g (pushoutInlData_of_notMem f g j.property), Y.faceIso_top]
        simp only [Category.id_comp, Category.assoc, eqToHom_trans]
      exact h
    | .inr k => Z.faceIso_top k
  faceIdx_faceIdx
    | .inl j, s, t => by
      have h : pushoutFaceIdx f g (pushoutInlData f g (Y.faceIdx j.val s)).1
            ((Y.faceIso j.val s ≫ (pushoutInlData f g (Y.faceIdx j.val s)).2).idxIso t) =
          (pushoutInlData f g (Y.faceIdx j.val t.val)).1 := by
        rw [PLCell.comp_idxIso, OrderIso.trans_apply, pushoutFaceIdx_inlData f g hf,
          Y.faceIdx_faceIdx]
      exact h
    | .inr k, s, t => congrArg Sum.inr (Z.faceIdx_faceIdx k s t)
  faceIso_faceIso
    | .inl ⟨j, hj⟩, s, t => by
      -- Move the isomorphism of cells of `pushoutInlData` at the face index of `j` at `s` across
      -- the face identifications of the pushout, then use the strict transitivity in `Y`.
      have e : pushoutFaceIdx f g (pushoutInlData f g (Y.faceIdx j s)).1
            ((Y.faceIso j s ≫ (pushoutInlData f g (Y.faceIdx j s)).2).idxIso t) =
          (pushoutInlData f g (Y.faceIdx j t.val)).1 := by
        rw [PLCell.comp_idxIso, OrderIso.trans_apply, pushoutFaceIdx_inlData f g hf,
          Y.faceIdx_faceIdx]
      have h : (Y.faceIso j s ≫ (pushoutInlData f g (Y.faceIdx j s)).2).face t ≫
            pushoutFaceIso f g (pushoutInlData f g (Y.faceIdx j s)).1
              ((Y.faceIso j s ≫ (pushoutInlData f g (Y.faceIdx j s)).2).idxIso t) ≫
            eqToHom (congrArg (pushoutCell f Z) e) =
          (Y.cell j).faceFaceIso s t ≫ Y.faceIso j t.val ≫
            (pushoutInlData f g (Y.faceIdx j t.val)).2 := by
        set m := Y.faceIdx j s
        set t' := (Y.faceIso j s).idxIso t
        have key : (pushoutInlData f g m).2.face t' ≫
            pushoutFaceIso f g (pushoutInlData f g m).1 ((pushoutInlData f g m).2.idxIso t') =
              Y.faceIso m t' ≫ (pushoutInlData f g (Y.faceIdx m t')).2 ≫
                eqToHom (congrArg (pushoutCell f Z) (pushoutFaceIdx_inlData f g hf m t').symm) := by
          rw [reassoc_of% pushoutFaceIso_inlData f g hf m t' (pushoutFaceIdx_inlData f g hf m t')]
          simp
        rw [PLCell.Iso.face_comp]
        simp only [Category.assoc]
        rw [← eqToHom_naturality_assoc (C := PLCell.{u})
            (pushoutFaceIso f g (pushoutInlData f g m).1)
            (by rw [PLCell.comp_idxIso, OrderIso.trans_apply] :
              (pushoutInlData f g m).2.idxIso t' =
                (Y.faceIso j s ≫ (pushoutInlData f g m).2).idxIso t),
          reassoc_of% key, dcongr_arg (fun j => (pushoutInlData f g j).2) (Y.faceIdx_faceIdx j s t)]
        simp only [Category.assoc]
        rw [reassoc_of% (Y.faceIso_faceIso j s t)]
        simp
      exact h
    | .inr k, s, t => Z.faceIso_faceIso k s t

namespace pushout

/-- The morphism from `Y` to the pushout of `f : X ⟶ Y` and `g : X ⟶ Z`: an index of `Y` outside
the range of `f.map` goes to itself, and `f.map x` goes to the index of `g.map x`, through the
inverse of `f.iso x` followed by `g.iso x`. -/
@[expose, reducible]
def inl (hf : Function.Injective f.map) : Y ⟶ pushout f g hf where
  map j := (pushoutInlData f g j).1
  iso j := (pushoutInlData f g j).2
  map_faceIdx j s := (pushoutFaceIdx_inlData f g hf j s).symm
  faceIso_comp_iso j s := pushoutFaceIso_inlData f g hf j s (pushoutFaceIdx_inlData f g hf j s)

/-- The morphism from `Z` to the pushout of `f : X ⟶ Y` and `g : X ⟶ Z`: each index of `Z` goes to
itself, through the identity of its cell. -/
@[expose, reducible]
def inr (hf : Function.Injective f.map) : Z ⟶ pushout f g hf where
  map k := .inr k
  iso k := 𝟙 (Z.cell k)
  -- The face indices and identifications of the pushout at `.inr k` are those of `Z` at `k`, so
  -- the axioms are those of the identity of `Z`.
  map_faceIdx k s := congrArg Sum.inr ((Hom.id Z).map_faceIdx k s)
  faceIso_comp_iso k s := (Hom.id Z).faceIso_comp_iso k s

@[simp]
theorem inl_map (hf : Function.Injective f.map) (j : Y.ι) :
    (inl f g hf).map j = (pushoutInlData f g j).1 :=
  (rfl)

@[simp]
theorem inl_iso (hf : Function.Injective f.map) (j : Y.ι) :
    (inl f g hf).iso j = (pushoutInlData f g j).2 :=
  (rfl)

@[simp]
theorem inr_map (hf : Function.Injective f.map) (k : Z.ι) :
    (inr f g hf).map k = .inr k :=
  (rfl)

@[simp]
theorem inr_iso (hf : Function.Injective f.map) (k : Z.ι) :
    (inr f g hf).iso k = 𝟙 (Z.cell k) :=
  (rfl)

/-- The square of the pushout commutes: `f ≫ inl = g ≫ inr`. -/
theorem condition (hf : Function.Injective f.map) : f ≫ inl f g hf = g ≫ inr f g hf := by
  refine hom_ext (fun x => congrArg Sigma.fst (pushoutInlData_map f g hf x)) fun x => ?_
  rw [comp_iso, comp_iso, inl_iso, inr_iso, pushoutInlData_snd_eq f g (pushoutInlData_map f g hf x)]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc, Category.comp_id]
  exact (Category.assoc _ _ _).trans ((congrArg _ (eqToHom_trans _ _)).trans (Category.comp_id _))

end pushout

variable {V : MFSet.{u}} (a : Y ⟶ V) (b : Z ⟶ V)

/-- The map of indices of the morphism out of the pushout given by `a : Y ⟶ V` and `b : Z ⟶ V`:
`a.map` on the indices of `Y`, and `b.map` on those of `Z`. -/
@[expose]
def pushoutDescMap : PushoutIdx f Z → V.ι
  | .inl j => a.map j.val
  | .inr k => b.map k

/-- The isomorphisms of cells of the morphism out of the pushout given by `a : Y ⟶ V` and
`b : Z ⟶ V`: `a.iso` on the indices of `Y`, and `b.iso` on those of `Z`. -/
@[expose]
def pushoutDescIso : (p : PushoutIdx f Z) → pushoutCell f Z p ⟶ V.cell (pushoutDescMap f a b p)
  | .inl j => a.iso j.val
  | .inr k => b.iso k

variable {f g}

/-- When `f ≫ a = g ≫ b`, the map `pushoutDescMap` sends the index in the pushout of an index `j`
of `Y` to `a.map j`. -/
theorem pushoutDescMap_inlData (hf : Function.Injective f.map) (w : f ≫ a = g ≫ b) (j : Y.ι) :
    pushoutDescMap f a b (pushoutInlData f g j).1 = a.map j := by
  by_cases h : j ∈ Set.range f.map
  · obtain ⟨x, rfl⟩ := h
    rw [pushoutInlData_map f g hf]
    exact (congrArg (fun φ : X ⟶ V => φ.map x) w).symm
  · rw [pushoutInlData_of_notMem f g h]
    -- `pushoutDescMap` at `.inl ⟨j, h⟩` is `a.map j` by definition.
    rfl

/-- When `f ≫ a = g ≫ b`, the isomorphism of cells of `pushoutInlData` at `j`, followed by that of
`pushoutDescIso` at its index, is `a.iso j`, up to the cast along `pushoutDescMap_inlData`. -/
theorem pushoutDescIso_inlData (hf : Function.Injective f.map) (w : f ≫ a = g ≫ b) (j : Y.ι)
    (h : pushoutDescMap f a b (pushoutInlData f g j).1 = a.map j) :
    (pushoutInlData f g j).2 ≫ pushoutDescIso f a b (pushoutInlData f g j).1 =
      a.iso j ≫ eqToHom (congrArg V.cell h.symm) := by
  by_cases hj : j ∈ Set.range f.map
  · obtain ⟨x, rfl⟩ := hj
    revert h
    rw [pushoutInlData_map f g hf]
    intro h
    dsimp only [pushoutDescIso, pushoutDescMap, pushoutCell]
    have := Hom.congr_iso w.symm x
    rw [comp_iso, comp_iso] at this
    rw [Category.assoc, this]
    exact (congrArg _ (Category.assoc _ _ _)).trans (IsIso.inv_hom_id_assoc _ _)
  · revert h
    rw [pushoutInlData_of_notMem f g hj]
    intro h
    dsimp only [pushoutDescIso, pushoutDescMap, pushoutCell]
    simp

variable (f g) in
/-- The morphism out of the pushout of `f` and `g` given by morphisms `a : Y ⟶ V` and `b : Z ⟶ V`
with `f ≫ a = g ≫ b`: it is `a` on the indices of `Y` outside the range of `f.map`, and `b` on
those of `Z`. -/
@[expose]
def pushout.desc (hf : Function.Injective f.map) (w : f ≫ a = g ≫ b) : pushout f g hf ⟶ V where
  map := pushoutDescMap f a b
  iso := pushoutDescIso f a b
  map_faceIdx
    | .inl j, s => (pushoutDescMap_inlData a b hf w _).trans (a.map_faceIdx j.val s)
    | .inr k, s => b.map_faceIdx k s
  faceIso_comp_iso
    | .inl ⟨j, _⟩, s => by
      have h : (Y.faceIso j s ≫ (pushoutInlData f g (Y.faceIdx j s)).2) ≫
            pushoutDescIso f a b (pushoutInlData f g (Y.faceIdx j s)).1 =
          (a.iso j).face s ≫ V.faceIso (a.map j) ((a.iso j).idxIso s) ≫
            eqToHom (congrArg V.cell
              ((pushoutDescMap_inlData a b hf w _).trans (a.map_faceIdx j s)).symm) := by
        rw [Category.assoc, pushoutDescIso_inlData a b hf w _ (pushoutDescMap_inlData a b hf w _),
          reassoc_of% a.faceIso_comp_iso]
        simp
      exact h
    | .inr k, s => b.faceIso_comp_iso k s

namespace pushout

variable {a b}

@[simp]
theorem desc_map_inl (hf : Function.Injective f.map) (w : f ≫ a = g ≫ b)
    (j : {j : Y.ι // j ∉ Set.range f.map}) :
    (desc f g a b hf w).map (.inl j) = a.map j.val :=
  (rfl)

@[simp]
theorem desc_map_inr (hf : Function.Injective f.map) (w : f ≫ a = g ≫ b) (k : Z.ι) :
    (desc f g a b hf w).map (.inr k) = b.map k :=
  (rfl)

@[simp]
theorem desc_iso_inl (hf : Function.Injective f.map) (w : f ≫ a = g ≫ b)
    (j : {j : Y.ι // j ∉ Set.range f.map}) :
    (desc f g a b hf w).iso (.inl j) = a.iso j.val :=
  (rfl)

@[simp]
theorem desc_iso_inr (hf : Function.Injective f.map) (w : f ≫ a = g ≫ b) (k : Z.ι) :
    (desc f g a b hf w).iso (.inr k) = b.iso k :=
  (rfl)

@[reassoc (attr := simp)]
theorem inl_desc (hf : Function.Injective f.map) (w : f ≫ a = g ≫ b) :
    inl f g hf ≫ desc f g a b hf w = a :=
  hom_ext (pushoutDescMap_inlData a b hf w) fun j =>
    -- The `eqToHom` are compared by `exact`, since their types are written with `pushoutCell` on
    -- one side and with the cells of `pushout` on the other.
    (congrArg (· ≫ _) (pushoutDescIso_inlData a b hf w j (pushoutDescMap_inlData a b hf w j))).trans
      ((Category.assoc _ _ _).trans
        ((congrArg _ ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (Category.comp_id _)))

@[reassoc (attr := simp)]
theorem inr_desc (hf : Function.Injective f.map) (w : f ≫ a = g ≫ b) :
    inr f g hf ≫ desc f g a b hf w = b :=
  -- On the indices of `Z`, `inr ≫ desc` is `b` by definition.
  hom_ext (fun _ => rfl) fun k => by
    rw [comp_iso, inr_iso, Category.id_comp]
    exact (congrArg _ (eqToHom_refl _ _)).trans (Category.comp_id _)

/-- Two morphisms out of the pushout are equal when their composites with `inl` and with `inr`
are. -/
@[ext 1100]
theorem hom_ext (hf : Function.Injective f.map) {φ ψ : pushout f g hf ⟶ V}
    (hl : inl f g hf ≫ φ = inl f g hf ≫ ψ) (hr : inr f g hf ≫ φ = inr f g hf ≫ ψ) : φ = ψ := by
  have hmap : ∀ p, φ.map p = ψ.map p
    | .inl j => by
      have := congrArg (fun χ : Y ⟶ V => χ.map j.val) hl
      simp only [comp_map, pushoutInlData_of_notMem f g j.property] at this
      exact this
    | .inr k => congrArg (fun χ : Z ⟶ V => χ.map k) hr
  refine MFSet.hom_ext hmap fun p => ?_
  rcases p with j | k
  · have key : ∀ h : φ.map (pushoutInlData f g j.val).1 = ψ.map (pushoutInlData f g j.val).1,
        (pushoutInlData f g j.val).2 ≫ φ.iso (pushoutInlData f g j.val).1 ≫
          eqToHom (congrArg V.cell h) =
        (pushoutInlData f g j.val).2 ≫ ψ.iso (pushoutInlData f g j.val).1 := fun h => by
      have := Hom.congr_iso hl.symm j.val
      simp only [comp_iso] at this
      exact (Category.assoc _ _ _).symm.trans this.symm
    rw [pushoutInlData_of_notMem f g j.property] at key
    exact (Category.id_comp _).symm.trans ((key (hmap _)).trans (Category.id_comp _))
  · have := Hom.congr_iso hr.symm k
    simp only [comp_iso, Category.id_comp] at this
    exact this.symm

variable (f g) in
/-- The pushout cocone of `f : X ⟶ Y` and `g : X ⟶ Z` with `f.map` injective, with the morphisms
`inl` and `inr`. It is reducible, so that `simp` sees its point as `pushout f g hf` and its legs as
`inl` and `inr` after `isColimit_desc` rewrites a `desc` of `isColimit`. -/
@[expose, reducible]
def cocone (hf : Function.Injective f.map) : Limits.PushoutCocone f g :=
  Limits.PushoutCocone.mk (inl f g hf) (inr f g hf) (condition f g hf)

variable (f g) in
/-- The pushout cocone of morphisms of MF-sets `f : X ⟶ Y` and `g : X ⟶ Z` with `f.map` injective
is a colimit: the gluing `pushout f g hf` is the pushout in the category of MF-sets. -/
def isColimit (hf : Function.Injective f.map) : Limits.IsColimit (cocone f g hf) :=
  Limits.PushoutCocone.IsColimit.mk _ (fun s => desc f g s.inl s.inr hf s.condition)
    (fun s => inl_desc hf s.condition) (fun s => inr_desc hf s.condition)
    (fun s _ hl hr => hom_ext hf (hl.trans (inl_desc hf s.condition).symm)
      (hr.trans (inr_desc hf s.condition).symm))

/-- The morphism out of the pushout that `isColimit` gives for a pushout cocone `s` is
`pushout.desc` of the two legs of `s`. -/
@[simp]
theorem isColimit_desc (hf : Function.Injective f.map) (s : Limits.PushoutCocone f g) :
    (isColimit f g hf).desc s = desc f g s.inl s.inr hf s.condition :=
  (rfl)

variable (f g) in
/-- The square of `f : X ⟶ Y`, `g : X ⟶ Z`, `inl` and `inr`, with `f.map` injective, is a pushout
square in the category of MF-sets. -/
theorem isPushout (hf : Function.Injective f.map) : IsPushout f g (inl f g hf) (inr f g hf) :=
  IsPushout.of_isColimit (isColimit f g hf)

end pushout

/-- A pushout of morphisms of MF-sets exists along a morphism that is injective on indices. -/
theorem hasPushout_of_injective (hf : Function.Injective f.map) : Limits.HasPushout f g :=
  ⟨⟨⟨pushout.cocone f g hf, pushout.isColimit f g hf⟩⟩⟩

end Pushout

end MFSet

end SymplecticGeometry

end
