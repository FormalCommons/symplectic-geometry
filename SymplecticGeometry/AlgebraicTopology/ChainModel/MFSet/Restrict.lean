/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Basic

/-!
# Sub-MF-sets

A set `S` of indices of an MF-set `Y` that contains the face indices of its members carries an
MF-set of its own, `SymplecticGeometry.MFSet.restrict Y S hS`: its indices are the elements of
`S`, with the cells, face indices and face identifications of `Y`. Its inclusion
`SymplecticGeometry.MFSet.restrictι Y S hS` into `Y` is the identity on cells, and is injective
on indices.

A morphism into `Y` whose indices lie in `S` is a morphism into the sub-MF-set
(`SymplecticGeometry.MFSet.restrictLift`). A morphism of MF-sets that is injective on indices is
a monomorphism (`SymplecticGeometry.MFSet.mono_of_injective`); in particular the inclusion of a
sub-MF-set is one, so the lift is the only morphism into the sub-MF-set with the given composite
(`SymplecticGeometry.MFSet.eq_restrictLift_iff`). The range of the map of indices of any morphism
`ψ : X ⟶ Y` contains the face indices of its members, and when `ψ` is injective on indices, `X`
is isomorphic to the sub-MF-set on that range (`SymplecticGeometry.MFSet.isoRestrictRange`). So a
morphism into `Y` whose indices lie in the range of `ψ` factors through `ψ`
(`SymplecticGeometry.MFSet.exists_comp_eq_of_injective`).

A morphism of MF-sets can be given by an index and an isomorphism of cells for each index of its
domain that are compatible with the faces at the strata other than the greatest
(`SymplecticGeometry.MFSet.homMk`): at the greatest stratum the compatibility holds by the axioms
of an MF-set (`SymplecticGeometry.MFSet.exists_eq_faceIdx_idxIso_top`).

## Main definitions

* `SymplecticGeometry.MFSet.restrict`: the sub-MF-set on a set of indices closed under taking
  faces.
* `SymplecticGeometry.MFSet.restrictι`: its inclusion.
* `SymplecticGeometry.MFSet.restrictLift`: a morphism with indices in `S`, as a morphism into the
  sub-MF-set on `S`.
* `SymplecticGeometry.MFSet.isoRestrictRange`: a morphism injective on indices is an isomorphism
  onto the sub-MF-set on its range.
* `SymplecticGeometry.MFSet.homMk`: the morphism of MF-sets given by an index and an isomorphism
  of cells for each index, compatible with the faces at the strata other than the greatest.

## Main results

* `SymplecticGeometry.MFSet.restrictι_injective`: the inclusion of a sub-MF-set is injective on
  indices.
* `SymplecticGeometry.MFSet.mono_of_injective`, `SymplecticGeometry.MFSet.eq_restrictLift_iff`:
  a morphism injective on indices is a monomorphism, and the lift into a sub-MF-set is unique.
* `SymplecticGeometry.MFSet.exists_comp_eq_of_injective`: a morphism whose indices lie in the
  range of a morphism injective on indices factors through it.
* `SymplecticGeometry.MFSet.restrict_data_eq_of_comp`: a morphism from a sub-MF-set that
  restricts to a morphism `f` from a smaller one has the indices and isomorphisms of cells of `f`
  there.
* `SymplecticGeometry.MFSet.faceRel_of_ne_top`: compatibility with the faces at the strata
  other than the greatest gives it at every stratum.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace MFSet

universe u

variable (Y : MFSet.{u}) (S : Set Y.ι) (hS : ∀ i ∈ S, ∀ s, Y.faceIdx i s ∈ S)

/-- The **sub-MF-set** of `Y` on a set `S` of indices that contains the face indices of its
members: its indices are the elements of `S`, with the cells, face indices and face
identifications of `Y`. -/
@[expose, reducible]
def restrict : MFSet.{u} where
  ι := S
  cell i := Y.cell i.val
  faceIdx i s := ⟨Y.faceIdx i.val s, hS _ i.property s⟩
  faceIso i s := Y.faceIso i.val s
  faceIdx_top i := Subtype.ext (Y.faceIdx_top i.val)
  faceIso_top i := Y.faceIso_top i.val
  faceIdx_faceIdx i s t := Subtype.ext (Y.faceIdx_faceIdx i.val s t)
  faceIso_faceIso i s t := Y.faceIso_faceIso i.val s t

-- Not `@[simp]`, as for the next two lemmas: `simp` reduces the projections of the reducible
-- structure literal `Y.restrict S hS` before it looks up lemmas, so it never uses them.
theorem restrict_ι : (Y.restrict S hS).ι = S :=
  (rfl)

theorem restrict_cell (i : (Y.restrict S hS).ι) : (Y.restrict S hS).cell i = Y.cell i.val :=
  (rfl)

theorem restrict_faceIdx_coe (i : (Y.restrict S hS).ι) (s : ((Y.restrict S hS).cell i).Idx) :
    ((Y.restrict S hS).faceIdx i s).val = Y.faceIdx i.val s :=
  (rfl)

theorem restrict_faceIso (i : (Y.restrict S hS).ι) (s : ((Y.restrict S hS).cell i).Idx) :
    (Y.restrict S hS).faceIso i s = Y.faceIso i.val s :=
  (rfl)

/-- The inclusion of a sub-MF-set: each index goes to itself, through the identity of its
cell. -/
@[expose, reducible]
def restrictι : Y.restrict S hS ⟶ Y where
  map i := i.val
  iso i := 𝟙 (Y.cell i.val)
  -- The face indices and identifications are those of `Y`, so the axioms are those of the
  -- identity of `Y`.
  map_faceIdx i s := (Hom.id Y).map_faceIdx i.val s
  faceIso_comp_iso i s := (Hom.id Y).faceIso_comp_iso i.val s

-- Not `@[simp]`, as for the next lemma: `simp` reduces the projections of the reducible
-- structure literal `Y.restrictι S hS` before it looks up lemmas, so it never uses them.
theorem restrictι_map (i : (Y.restrict S hS).ι) : (Y.restrictι S hS).map i = i.val :=
  (rfl)

theorem restrictι_iso (i : (Y.restrict S hS).ι) : (Y.restrictι S hS).iso i = 𝟙 (Y.cell i.val) :=
  (rfl)

/-- The inclusion of a sub-MF-set is injective on indices. -/
theorem restrictι_injective : Function.Injective (Y.restrictι S hS).map :=
  Subtype.val_injective

variable {Y S hS} {X : MFSet.{u}}

/-- A morphism of MF-sets whose indices lie in `S`, as a morphism into the sub-MF-set on `S`: the
same maps of indices and isomorphisms of cells. -/
@[expose, reducible]
def restrictLift (φ : X ⟶ Y) (h : ∀ x, φ.map x ∈ S) : X ⟶ Y.restrict S hS where
  map x := ⟨φ.map x, h x⟩
  iso x := φ.iso x
  map_faceIdx x s := Subtype.ext (φ.map_faceIdx x s)
  faceIso_comp_iso x s := φ.faceIso_comp_iso x s

-- Not `@[simp]`, as for the next lemma: `simp` reduces the projections of the reducible
-- structure literal `restrictLift φ h` before it looks up lemmas, so it never uses them.
theorem restrictLift_map_coe (φ : X ⟶ Y) (h : ∀ x, φ.map x ∈ S) (x : X.ι) :
    ((restrictLift (hS := hS) φ h).map x).val = φ.map x :=
  (rfl)

theorem restrictLift_iso (φ : X ⟶ Y) (h : ∀ x, φ.map x ∈ S) (x : X.ι) :
    (restrictLift (hS := hS) φ h).iso x = φ.iso x :=
  (rfl)

/-- The morphism into a sub-MF-set, followed by the inclusion, is the morphism it comes from. -/
@[reassoc (attr := simp)]
theorem restrictLift_restrictι (φ : X ⟶ Y) (h : ∀ x, φ.map x ∈ S) :
    restrictLift (hS := hS) φ h ≫ Y.restrictι S hS = φ :=
  hom_ext (fun _ => rfl) fun x => by
    rw [comp_iso, restrictι_iso, Category.comp_id]
    exact (congrArg _ (eqToHom_refl _ _)).trans (Category.comp_id _)

/-- A morphism of MF-sets that is injective on indices is a monomorphism. -/
theorem mono_of_injective (ψ : X ⟶ Y) (hψ : Function.Injective ψ.map) : Mono ψ where
  right_cancellation {W} g h e := by
    have hmap (w : W.ι) : g.map w = h.map w := hψ (by simpa using Hom.congr_map e w)
    refine hom_ext hmap fun w => ?_
    -- `Hom.congr_iso e w`, with the isomorphisms of cells of the composites unfolded, and the
    -- cast stated along the equality of indices of `ψ`.
    have key : g.iso w ≫ ψ.iso (g.map w) = (h.iso w ≫ ψ.iso (h.map w)) ≫
        eqToHom (congrArg (fun j => Y.cell (ψ.map j)) (hmap w).symm) := by
      have := Hom.congr_iso e w
      rwa [comp_iso, comp_iso] at this
    -- Compose with the isomorphism of cells of `ψ`, and move it across the `eqToHom`.
    rw [← cancel_mono (ψ.iso (h.map w)), Category.assoc, ← eqToHom_naturality (f := X.cell)
      (g := fun j => Y.cell (ψ.map j)) ψ.iso (hmap w), reassoc_of% key]
    simp

/-- The inclusion of a sub-MF-set is a monomorphism. -/
instance mono_restrictι : Mono (Y.restrictι S hS) :=
  mono_of_injective _ (restrictι_injective Y S hS)

/-- A morphism into a sub-MF-set is `SymplecticGeometry.MFSet.restrictLift φ h` if and only if
its composite with the inclusion is `φ`. -/
theorem eq_restrictLift_iff (φ : X ⟶ Y) (h : ∀ x, φ.map x ∈ S) (g : X ⟶ Y.restrict S hS) :
    g = restrictLift φ h ↔ g ≫ Y.restrictι S hS = φ := by
  rw [← cancel_mono (Y.restrictι S hS), restrictLift_restrictι]

/-- If a morphism `g` from the sub-MF-set on `T` restricts to `f` on a subset `S`, then the index
and the isomorphism of cells of `g` at each index in `S` are those of `f`. -/
theorem restrict_data_eq_of_comp {T : Set Y.ι} {hT : ∀ i ∈ T, ∀ s, Y.faceIdx i s ∈ T}
    (hST : S ⊆ T) {f : Y.restrict S hS ⟶ X} {g : Y.restrict T hT ⟶ X}
    (h : restrictLift (restrictι Y S hS) (fun i => hST i.property) ≫ g = f) (i : S) :
    (⟨g.map ⟨i.val, hST i.property⟩, g.iso ⟨i.val, hST i.property⟩⟩ :
      Σ x : X.ι, Y.cell i.val ⟶ X.cell x) = ⟨f.map i, f.iso i⟩ := by
  subst h
  rw [comp_iso, restrictLift_iso (restrictι Y S hS), restrictι_iso, Category.id_comp]
  -- The index of `i` under the lift of the inclusion is `⟨i.val, _⟩` by definition.
  rfl

/-- The range of the map of indices of a morphism of MF-sets contains the face indices of its
members. -/
theorem faceIdx_mem_range_map (ψ : X ⟶ Y) :
    ∀ i ∈ Set.range ψ.map, ∀ s, Y.faceIdx i s ∈ Set.range ψ.map := by
  rintro _ ⟨x, rfl⟩ s
  refine ⟨X.faceIdx x ((inv (ψ.iso x)).idxIso s), ?_⟩
  rw [ψ.map_faceIdx, ← OrderIso.trans_apply, ← PLCell.comp_idxIso, IsIso.inv_hom_id,
    PLCell.id_idxIso, OrderIso.refl_apply]

/-- A morphism of MF-sets that is injective on indices is an isomorphism onto the sub-MF-set on
the range of its map of indices. -/
def isoRestrictRange (ψ : X ⟶ Y) (hψ : Function.Injective ψ.map) :
    X ≅ Y.restrict (Set.range ψ.map) (faceIdx_mem_range_map ψ) :=
  isoOfEquiv (restrictLift ψ Set.mem_range_self) (Equiv.ofInjective ψ.map hψ) fun _ => rfl

@[simp]
theorem isoRestrictRange_hom (ψ : X ⟶ Y) (hψ : Function.Injective ψ.map) :
    (isoRestrictRange ψ hψ).hom = restrictLift ψ Set.mem_range_self :=
  isoOfEquiv_hom _ _ _

/-- A morphism of MF-sets `φ : X ⟶ Y` whose indices lie in the range of the map of indices of a
morphism `ψ : W ⟶ Y` that is injective on indices factors through `ψ`. -/
theorem exists_comp_eq_of_injective {W : MFSet.{u}} (ψ : W ⟶ Y) (hψ : Function.Injective ψ.map)
    (φ : X ⟶ Y) (h : ∀ x, φ.map x ∈ Set.range ψ.map) : ∃ g : X ⟶ W, g ≫ ψ = φ :=
  ⟨restrictLift φ h ≫ (isoRestrictRange ψ hψ).inv, by
    calc (restrictLift φ h ≫ (isoRestrictRange ψ hψ).inv) ≫ ψ
        = (restrictLift φ h ≫ (isoRestrictRange ψ hψ).inv) ≫
            ((isoRestrictRange ψ hψ).hom ≫ Y.restrictι _ _) := by
          rw [isoRestrictRange_hom, restrictLift_restrictι]
      _ = φ := by rw [Category.assoc, Iso.inv_hom_id_assoc, restrictLift_restrictι]⟩

/-! ### Morphisms given by their compatibility with the proper faces -/

section HomMk

/-- At the greatest stratum, an isomorphism `φ` from a cell `C` to the cell of an index `y` is
compatible with the faces: the face index of `y` at the image of `⊤` is `y`, and the face of `φ`
at `⊤`, followed by the face identification of `Y`, is `φ` read through `PLCell.faceTopIso`, up
to the cast along this equality of indices. -/
theorem exists_eq_faceIdx_idxIso_top {C : PLCell.{u}} (y : Y.ι) (φ : C ⟶ Y.cell y) :
    ∃ h : y = Y.faceIdx y (φ.idxIso ⊤),
      C.faceTopIso ≫ φ =
        φ.face ⊤ ≫ Y.faceIso y (φ.idxIso ⊤) ≫ eqToHom (congrArg Y.cell h.symm) := by
  have hm : φ.idxIso ⊤ = ⊤ := (PLCell.Iso.idxIso φ).map_top
  refine ⟨by rw [hm, Y.faceIdx_top], ?_⟩
  have h3 := eqToHom_naturality (Y.faceIso y) hm
  have h4 : Y.faceIso y (φ.idxIso ⊤) = eqToHom (congrArg (Y.cell y).face hm) ≫
      (Y.cell y).faceTopIso ≫ eqToHom (by rw [hm, Y.faceIdx_top]) := by
    rw [← cancel_mono (eqToHom (congrArg (Y.cell ∘ Y.faceIdx y) hm)), h3, Y.faceIso_top]
    simp
  rw [← PLCell.Iso.face_top φ, h4]
  simp

/-- An index `(d x).1` of `Y` and an isomorphism of cells `(d x).2` for each index `x` of `X`
that are compatible with the faces at the strata other than the greatest are compatible with the
faces at every stratum. -/
theorem faceRel_of_ne_top (d : ∀ x : X.ι, Σ y : Y.ι, X.cell x ⟶ Y.cell y)
    (rel : ∀ x s, s ≠ ⊤ → ∃ h : (d (X.faceIdx x s)).1 = Y.faceIdx (d x).1 ((d x).2.idxIso s),
      X.faceIso x s ≫ (d (X.faceIdx x s)).2 =
        (d x).2.face s ≫ Y.faceIso (d x).1 ((d x).2.idxIso s) ≫ eqToHom (congrArg Y.cell h.symm))
    (x : X.ι) (s : (X.cell x).Idx) :
    ∃ h : (d (X.faceIdx x s)).1 = Y.faceIdx (d x).1 ((d x).2.idxIso s),
      X.faceIso x s ≫ (d (X.faceIdx x s)).2 =
        (d x).2.face s ≫ Y.faceIso (d x).1 ((d x).2.idxIso s) ≫
          eqToHom (congrArg Y.cell h.symm) := by
  by_cases hs : s = ⊤
  · subst hs
    rw [X.faceIso_top, Category.assoc]
    -- The face index at `⊤` is `x` itself, but only propositionally.
    have key : ∀ (j : X.ι) (hj : x = j), ∃ h : (d j).1 = Y.faceIdx (d x).1 ((d x).2.idxIso ⊤),
        (X.cell x).faceTopIso ≫ eqToHom (congrArg X.cell hj) ≫ (d j).2 =
          (d x).2.face ⊤ ≫ Y.faceIso (d x).1 ((d x).2.idxIso ⊤) ≫
            eqToHom (congrArg Y.cell h.symm) := by
      rintro _ rfl
      obtain ⟨h, h'⟩ := exists_eq_faceIdx_idxIso_top (d x).1 (d x).2
      exact ⟨h, by rw [eqToHom_refl, Category.id_comp, h']⟩
    exact key _ (X.faceIdx_top x).symm
  · exact rel x s hs

/-- The morphism of MF-sets given by an index `(d x).1` of `Y` and an isomorphism of cells
`(d x).2` for each index `x` of `X`, compatible with the faces at the strata other than the
greatest: the face index of `(d x).1` at the image of `s` is the index of the face of `x` at
`s`, and the face identifications correspond, up to the cast along this equality of indices. At
the greatest stratum the compatibility holds by the axioms of an MF-set. -/
@[expose]
def homMk (d : ∀ x : X.ι, Σ y : Y.ι, X.cell x ⟶ Y.cell y)
    (rel : ∀ x s, s ≠ ⊤ → ∃ h : (d (X.faceIdx x s)).1 = Y.faceIdx (d x).1 ((d x).2.idxIso s),
      X.faceIso x s ≫ (d (X.faceIdx x s)).2 =
        (d x).2.face s ≫ Y.faceIso (d x).1 ((d x).2.idxIso s) ≫
          eqToHom (congrArg Y.cell h.symm)) :
    X ⟶ Y where
  map x := (d x).1
  iso x := (d x).2
  map_faceIdx x s := (faceRel_of_ne_top d rel x s).1
  faceIso_comp_iso x s := (faceRel_of_ne_top d rel x s).2

variable (d : ∀ x : X.ι, Σ y : Y.ι, X.cell x ⟶ Y.cell y)
    (rel : ∀ x s, s ≠ ⊤ → ∃ h : (d (X.faceIdx x s)).1 = Y.faceIdx (d x).1 ((d x).2.idxIso s),
      X.faceIso x s ≫ (d (X.faceIdx x s)).2 =
        (d x).2.face s ≫ Y.faceIso (d x).1 ((d x).2.idxIso s) ≫
          eqToHom (congrArg Y.cell h.symm))

@[simp]
theorem homMk_map (x : X.ι) : (homMk d rel).map x = (d x).1 :=
  (rfl)

@[simp]
theorem homMk_iso (x : X.ι) : (homMk d rel).iso x = (d x).2 :=
  (rfl)

/-- The index and the isomorphism of cells of `homMk d rel` at `x` are `d x`. -/
theorem homMk_sigma (x : X.ι) :
    (⟨(homMk d rel).map x, (homMk d rel).iso x⟩ : Σ y : Y.ι, X.cell x ⟶ Y.cell y) = d x :=
  (rfl)

end HomMk

end MFSet

end SymplecticGeometry

end
