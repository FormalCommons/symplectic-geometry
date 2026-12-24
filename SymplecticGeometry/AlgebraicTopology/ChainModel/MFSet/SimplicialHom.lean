/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Restrict

/-!
# Morphisms out of the standard simplicial MF-set

A morphism of MF-sets from the standard simplicial MF-set `SymplecticGeometry.MFSet.simplicial`
to `Y` is given by an index of `Y` for each `n`, with an isomorphism from the standard
`n`-simplex to its cell (`SymplecticGeometry.MFSet.SimplexData`), such that the face of the data
at `n` at each stratum `V` of the standard `n`-simplex is the data at `V.card - 1`
(`SymplecticGeometry.MFSet.SimplexData.FaceRel`). This is the compatibility condition of
`SymplecticGeometry.MFSet.homMk` for the standard simplicial MF-set
(`SymplecticGeometry.MFSet.SimplexData.faceRel_iff`), so, as there, it is asked only at the strata
other than the greatest.

The same holds for the sub-MF-sets of `SymplecticGeometry.MFSet.simplicial`
(`SymplecticGeometry.MFSet.restrict`), such as the one on the indices below `n`
(`SymplecticGeometry.MFSet.simplicial_faceIdx_mem_setOf_lt`): this file builds a morphism from such
a sub-MF-set out of such data (`SymplecticGeometry.MFSet.simplicialRestrictHomMk`, the case of
`SymplecticGeometry.MFSet.homMk` for these sub-MF-sets), and
conversely reads the data and its compatibility off a morphism
(`SymplecticGeometry.MFSet.faceRel_simplicialRestrict_hom`); the data determine the morphism
(`SymplecticGeometry.MFSet.hom_ext_sigma`), and a morphism that restricts to another
has the same data on the smaller set
(`SymplecticGeometry.MFSet.simplicialRestrict_data_eq_of_comp`).
A morphism from the whole of `SymplecticGeometry.MFSet.simplicial` is built in the same way
(`SymplecticGeometry.MFSet.simplicialHomMk`).

## Main definitions

* `SymplecticGeometry.MFSet.SimplexData`: an index of an MF-set with an isomorphism from the
  standard `n`-simplex to its cell.
* `SymplecticGeometry.MFSet.SimplexData.FaceRel`: the face of such data at a stratum of the
  standard simplex is other such data.
* `SymplecticGeometry.MFSet.simplicialRestrictHomMk`, `SymplecticGeometry.MFSet.simplicialHomMk`:
  the morphisms from a sub-MF-set of the standard simplicial MF-set, and from the whole of it,
  given by data compatible with the faces.

## Main results

* `SymplecticGeometry.MFSet.SimplexData.faceRel_iff`: the relation `FaceRel` is the compatibility
  condition of `SymplecticGeometry.MFSet.homMk` for the standard simplicial MF-set.
* `SymplecticGeometry.MFSet.simplicial_faceIdx_mem_setOf_lt`: the indices of the standard
  simplicial MF-set below `n` are closed under taking faces.
* `SymplecticGeometry.MFSet.faceRel_simplicialRestrict_hom`: the data of a morphism from a
  sub-MF-set of the standard simplicial MF-set are compatible with the faces.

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

variable {Y : MFSet.{u}}

variable (Y) in
/-- An index of `Y` with an isomorphism from the standard `n`-simplex to its cell. -/
abbrev SimplexData (n : ℕ) : Type u :=
  Σ y : Y.ι, PLCell.simplex.{u} n ⟶ Y.cell y

/-- The face of `a` at the stratum `V` of the standard simplex is `b`: the index of `b` is the face
index of that of `a` at the image of `V`, and the isomorphism of `b`, read through
`PLCell.simplexFaceIso` and the equality `V.card - 1 = k` of dimensions, is the face of that of
`a` at `V`, followed by the face identification of `Y`. -/
@[expose]
def SimplexData.FaceRel {n k : ℕ} (a : SimplexData Y n) (V : (PLCell.simplex.{u} n).Idx)
    (hk : V.val.card - 1 = k) (b : SimplexData Y k) : Prop :=
  ∃ h : b.1 = Y.faceIdx a.1 (a.2.idxIso V),
    PLCell.simplexFaceIso n V ≫ eqToHom (congrArg PLCell.simplex hk) ≫ b.2 =
      a.2.face V ≫ Y.faceIso a.1 (a.2.idxIso V) ≫ eqToHom (congrArg Y.cell h.symm)

/-- The face of `a` at the stratum `V` is `b`, in the dimension `V.card - 1`, if and only if `a`
and `b`, as the data at `n` and at its face index `V.card - 1` of a morphism from the standard
simplicial MF-set, satisfy the compatibility condition of `SymplecticGeometry.MFSet.homMk` at
`V`. -/
theorem SimplexData.faceRel_iff {n : ℕ} (a : SimplexData Y n) (V : (PLCell.simplex.{u} n).Idx)
    (b : SimplexData Y (V.val.card - 1)) :
    a.FaceRel V rfl b ↔ ∃ h : b.1 = Y.faceIdx a.1 (a.2.idxIso V),
      simplicial.faceIso ⟨n⟩ V ≫ b.2 =
        a.2.face V ≫ Y.faceIso a.1 (a.2.idxIso V) ≫ eqToHom (congrArg Y.cell h.symm) := by
  rw [simplicial_faceIso, FaceRel, eqToHom_refl]
  simp only [Category.id_comp]

/-- The indices of the standard simplicial MF-set below `n` are closed under taking faces. -/
theorem simplicial_faceIdx_mem_setOf_lt (n : ℕ) :
    ∀ i ∈ {m : simplicial.{u}.ι | m.down < n}, ∀ s,
      simplicial.faceIdx i s ∈ {m : simplicial.{u}.ι | m.down < n} :=
  fun _ hi s => lt_of_le_of_lt (PLCell.simplex_card_sub_one_le s) hi

section Restrict

variable {S : Set simplicial.{u}.ι} {hS : ∀ i ∈ S, ∀ s, simplicial.faceIdx i s ∈ S}

/-- The data of a morphism `f` from a sub-MF-set of the standard simplicial MF-set are compatible
with the faces: at each stratum `V` of the standard simplex of an index `i`, the face of the data
of `f` at `i` is its data at the face index of `i` at `V`. -/
theorem faceRel_simplicialRestrict_hom (f : simplicial.restrict S hS ⟶ Y) (i : S)
    (V : (PLCell.simplex.{u} i.val.down).Idx) :
    SimplexData.FaceRel (⟨f.map i, f.iso i⟩ : SimplexData Y i.val.down) V rfl
      ⟨f.map ⟨simplicial.faceIdx i.val V, hS _ i.property V⟩,
        f.iso ⟨simplicial.faceIdx i.val V, hS _ i.property V⟩⟩ := by
  have h := f.faceIso_comp_iso i V
  rw [restrict_faceIso] at h
  exact (SimplexData.faceRel_iff _ _ _).2 ⟨f.map_faceIdx i V, h⟩

/-- The morphism from a sub-MF-set of the standard simplicial MF-set given by an index of `Y` for
each of its indices `i`, with an isomorphism from the standard `i`-simplex to its cell, compatible
with the faces at the strata other than the greatest. -/
@[expose]
def simplicialRestrictHomMk (d : ∀ i : S, SimplexData Y i.val.down)
    (rel : ∀ (i : S) (V : (PLCell.simplex.{u} i.val.down).Idx), V ≠ ⊤ →
      (d i).FaceRel V rfl (d ⟨simplicial.faceIdx i.val V, hS _ i.property V⟩)) :
    simplicial.restrict S hS ⟶ Y :=
  homMk d fun i V hV => by
    rw [restrict_faceIso]
    exact (SimplexData.faceRel_iff _ _ _).1 (rel i V hV)

@[simp]
theorem simplicialRestrictHomMk_map (d : ∀ i : S, SimplexData Y i.val.down)
    (rel : ∀ (i : S) (V : (PLCell.simplex.{u} i.val.down).Idx), V ≠ ⊤ →
      (d i).FaceRel V rfl (d ⟨simplicial.faceIdx i.val V, hS _ i.property V⟩)) (i : S) :
    (simplicialRestrictHomMk d rel).map i = (d i).1 :=
  homMk_map (X := simplicial.restrict S hS) d _ i

@[simp]
theorem simplicialRestrictHomMk_iso (d : ∀ i : S, SimplexData Y i.val.down)
    (rel : ∀ (i : S) (V : (PLCell.simplex.{u} i.val.down).Idx), V ≠ ⊤ →
      (d i).FaceRel V rfl (d ⟨simplicial.faceIdx i.val V, hS _ i.property V⟩)) (i : S) :
    (simplicialRestrictHomMk d rel).iso i = (d i).2 :=
  homMk_iso (X := simplicial.restrict S hS) d _ i

/-- The data of `simplicialRestrictHomMk d rel` at each index `i` are `d i`. -/
theorem simplicialRestrictHomMk_data (d : ∀ i : S, SimplexData Y i.val.down)
    (rel : ∀ (i : S) (V : (PLCell.simplex.{u} i.val.down).Idx), V ≠ ⊤ →
      (d i).FaceRel V rfl (d ⟨simplicial.faceIdx i.val V, hS _ i.property V⟩)) (i : S) :
    (⟨(simplicialRestrictHomMk d rel).map i, (simplicialRestrictHomMk d rel).iso i⟩ :
      SimplexData Y i.val.down) = d i :=
  homMk_sigma (X := simplicial.restrict S hS) d _ i

/-- If a morphism `g` from the sub-MF-set of the standard simplicial MF-set on `T` restricts to
`f` on a subset `S`, then the data of `g` at each index in `S` are those of `f`. -/
theorem simplicialRestrict_data_eq_of_comp {T : Set simplicial.{u}.ι}
    {hT : ∀ i ∈ T, ∀ s, simplicial.faceIdx i s ∈ T} (hST : S ⊆ T)
    {f : simplicial.restrict S hS ⟶ Y} {g : simplicial.restrict T hT ⟶ Y}
    (h : restrictLift (restrictι _ S hS) (fun i => hST i.property) ≫ g = f) (i : S) :
    (⟨g.map ⟨i.val, hST i.property⟩, g.iso ⟨i.val, hST i.property⟩⟩ :
      SimplexData Y i.val.down) = ⟨f.map i, f.iso i⟩ := by
  subst h
  rw [comp_iso, restrictLift_iso (restrictι _ S hS), restrictι_iso, Category.id_comp]
  rfl

end Restrict

/-- The morphism from the standard simplicial MF-set given by an index of `Y` for each `n`, with
an isomorphism from the standard `n`-simplex to its cell, compatible with the faces at the strata
other than the greatest. -/
@[expose]
def simplicialHomMk (d : ∀ n : ℕ, SimplexData Y n)
    (rel : ∀ n (V : (PLCell.simplex.{u} n).Idx), V ≠ ⊤ → (d n).FaceRel V rfl (d (V.val.card - 1))) :
    simplicial.{u} ⟶ Y :=
  -- The face index `simplicial.faceIdx n V` is `⟨V.card - 1⟩` by definition (`simplicial_faceIdx`).
  homMk (fun n => d n.down) fun n V hV => (SimplexData.faceRel_iff _ _ _).1 (rel n.down V hV)

@[simp]
theorem simplicialHomMk_map (d : ∀ n : ℕ, SimplexData Y n)
    (rel : ∀ n (V : (PLCell.simplex.{u} n).Idx), V ≠ ⊤ → (d n).FaceRel V rfl (d (V.val.card - 1)))
    (n : simplicial.{u}.ι) : (simplicialHomMk d rel).map n = (d n.down).1 :=
  homMk_map _ _ n

@[simp]
theorem simplicialHomMk_iso (d : ∀ n : ℕ, SimplexData Y n)
    (rel : ∀ n (V : (PLCell.simplex.{u} n).Idx), V ≠ ⊤ → (d n).FaceRel V rfl (d (V.val.card - 1)))
    (n : simplicial.{u}.ι) : (simplicialHomMk d rel).iso n = (d n.down).2 :=
  homMk_iso _ _ n

/-- The data of `simplicialHomMk d rel` at each index `n` are `d n`. -/
theorem simplicialHomMk_data (d : ∀ n : ℕ, SimplexData Y n)
    (rel : ∀ n (V : (PLCell.simplex.{u} n).Idx), V ≠ ⊤ → (d n).FaceRel V rfl (d (V.val.card - 1)))
    (n : simplicial.{u}.ι) :
    (⟨(simplicialHomMk d rel).map n, (simplicialHomMk d rel).iso n⟩ : SimplexData Y n.down) =
      d n.down :=
  homMk_sigma _ _ n

end MFSet

end SymplecticGeometry

end
