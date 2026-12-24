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
(`SymplecticGeometry.MFSet.SimplexData.FaceRel`). At the greatest stratum this holds for any data
(`SymplecticGeometry.MFSet.SimplexData.faceRel_top`), so it is asked only at the other strata.

The same holds for the sub-MF-sets of `SymplecticGeometry.MFSet.simplicial`
(`SymplecticGeometry.MFSet.restrict`), such as the one on the indices below `n`
(`SymplecticGeometry.MFSet.simplicial_faceIdx_mem_setOf_lt`): this file builds a morphism from such
a sub-MF-set out of such data (`SymplecticGeometry.MFSet.simplicialRestrictHomMk`), and
conversely reads the data and its compatibility off a morphism
(`SymplecticGeometry.MFSet.faceRel_simplicialRestrict_hom`); the data determine the morphism
(`SymplecticGeometry.MFSet.simplicialRestrict_hom_ext`), and a morphism that restricts to another
has the same data on the smaller set
(`SymplecticGeometry.MFSet.simplicialRestrict_data_eq_of_comp`).
A morphism from the whole of `SymplecticGeometry.MFSet.simplicial` is built in the same way
(`SymplecticGeometry.MFSet.simplicialHomMk`), and the data of such a morphism are read off in the
same way (`SymplecticGeometry.MFSet.faceRel_simplicial_hom`,
`SymplecticGeometry.MFSet.simplicial_hom_ext`).

## Main definitions

* `SymplecticGeometry.MFSet.SimplexData`: an index of an MF-set with an isomorphism from the
  standard `n`-simplex to its cell.
* `SymplecticGeometry.MFSet.SimplexData.FaceRel`: the face of such data at a stratum of the
  standard simplex is other such data.
* `SymplecticGeometry.MFSet.simplicialRestrictHomMk`, `SymplecticGeometry.MFSet.simplicialHomMk`:
  the morphisms from a sub-MF-set of the standard simplicial MF-set, and from the whole of it,
  given by data compatible with the faces.

## Main results

* `SymplecticGeometry.MFSet.simplicial_faceIdx_mem_setOf_lt`: the indices of the standard
  simplicial MF-set below `n` are closed under taking faces.
* `SymplecticGeometry.MFSet.faceRel_simplicialRestrict_hom`: the data of a morphism from a
  sub-MF-set of the standard simplicial MF-set are compatible with the faces.
* `SymplecticGeometry.MFSet.simplicialRestrict_hom_ext`: such a morphism is determined by its data.
* `SymplecticGeometry.MFSet.faceRel_simplicial_hom`, `SymplecticGeometry.MFSet.simplicial_hom_ext`:
  the same for a morphism from the whole standard simplicial MF-set.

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

/-- At the greatest stratum, the face of `a` is `a` itself. -/
theorem SimplexData.faceRel_top {n : ℕ} (a : SimplexData Y n)
    (hk : (⊤ : (PLCell.simplex.{u} n).Idx).val.card - 1 = n) : a.FaceRel ⊤ hk a := by
  have hm : a.2.idxIso ⊤ = ⊤ := (PLCell.Iso.idxIso a.2).map_top
  refine ⟨by rw [hm, Y.faceIdx_top], ?_⟩
  have h1 := PLCell.simplexFaceIso_top_comp_eqToHom.{u} n
  have h2 := PLCell.Iso.face_top a.2
  have h3 := eqToHom_naturality (Y.faceIso a.1) hm
  have h4 : Y.faceIso a.1 (a.2.idxIso ⊤) = eqToHom (congrArg (Y.cell a.1).face hm) ≫
      (Y.cell a.1).faceTopIso ≫ eqToHom (by rw [hm, Y.faceIdx_top]) := by
    rw [← cancel_mono (eqToHom (congrArg (Y.cell ∘ Y.faceIdx a.1) hm)), h3, Y.faceIso_top]
    simp
  rw [← Category.assoc, h1, ← h2, h4]
  simp

/-- The indices of the standard simplicial MF-set below `n` are closed under taking faces. -/
theorem simplicial_faceIdx_mem_setOf_lt (n : ℕ) :
    ∀ i ∈ {m : simplicial.{u}.ι | m.down < n}, ∀ s,
      simplicial.faceIdx i s ∈ {m : simplicial.{u}.ι | m.down < n} :=
  fun _ hi s => lt_of_le_of_lt (PLCell.simplex_card_sub_one_le s) hi

section Restrict

variable {S : Set simplicial.{u}.ι} {hS : ∀ i ∈ S, ∀ s, simplicial.faceIdx i s ∈ S}

/-- Data compatible with the faces at the strata other than the greatest are compatible with the
faces at every stratum. -/
theorem faceRel_simplicialRestrict_of_ne_top (d : ∀ i : S, SimplexData Y i.val.down)
    (rel : ∀ (i : S) (V : (PLCell.simplex.{u} i.val.down).Idx), V ≠ ⊤ →
      (d i).FaceRel V rfl (d ⟨simplicial.faceIdx i.val V, hS _ i.property V⟩))
    (i : S) (V : (PLCell.simplex.{u} i.val.down).Idx) :
    (d i).FaceRel V rfl (d ⟨simplicial.faceIdx i.val V, hS _ i.property V⟩) := by
  by_cases hV : V = ⊤
  · subst hV
    -- The face index at `⊤` is `i` itself, but only propositionally.
    have key : ∀ (j : S), j = i → ∀ (hk : (⊤ : (PLCell.simplex.{u} i.val.down).Idx).val.card -
        1 = j.val.down), (d i).FaceRel ⊤ hk (d j) := by
      rintro _ rfl hk
      exact (d _).faceRel_top hk
    exact key _ (Subtype.ext (simplicial.faceIdx_top i.val)) rfl
  · exact rel i V hV

/-- The morphism from a sub-MF-set of the standard simplicial MF-set given by an index of `Y` for
each of its indices `i`, with an isomorphism from the standard `i`-simplex to its cell, compatible
with the faces at the strata other than the greatest. -/
@[expose]
def simplicialRestrictHomMk (d : ∀ i : S, SimplexData Y i.val.down)
    (rel : ∀ (i : S) (V : (PLCell.simplex.{u} i.val.down).Idx), V ≠ ⊤ →
      (d i).FaceRel V rfl (d ⟨simplicial.faceIdx i.val V, hS _ i.property V⟩)) :
    simplicial.restrict S hS ⟶ Y where
  map i := (d i).1
  iso i := (d i).2
  map_faceIdx i V := (faceRel_simplicialRestrict_of_ne_top d rel i V).1
  faceIso_comp_iso i V := by
    obtain ⟨_, h⟩ := faceRel_simplicialRestrict_of_ne_top d rel i V
    rw [eqToHom_refl, Category.id_comp, ← simplicial_faceIso, ← restrict_faceIso] at h
    exact h

@[simp]
theorem simplicialRestrictHomMk_map (d : ∀ i : S, SimplexData Y i.val.down)
    (rel : ∀ (i : S) (V : (PLCell.simplex.{u} i.val.down).Idx), V ≠ ⊤ →
      (d i).FaceRel V rfl (d ⟨simplicial.faceIdx i.val V, hS _ i.property V⟩)) (i : S) :
    (simplicialRestrictHomMk d rel).map i = (d i).1 :=
  (rfl)

@[simp]
theorem simplicialRestrictHomMk_iso (d : ∀ i : S, SimplexData Y i.val.down)
    (rel : ∀ (i : S) (V : (PLCell.simplex.{u} i.val.down).Idx), V ≠ ⊤ →
      (d i).FaceRel V rfl (d ⟨simplicial.faceIdx i.val V, hS _ i.property V⟩)) (i : S) :
    (simplicialRestrictHomMk d rel).iso i = (d i).2 :=
  (rfl)

/-- The data of `simplicialRestrictHomMk d rel` at each index `i` are `d i`. -/
theorem simplicialRestrictHomMk_data (d : ∀ i : S, SimplexData Y i.val.down)
    (rel : ∀ (i : S) (V : (PLCell.simplex.{u} i.val.down).Idx), V ≠ ⊤ →
      (d i).FaceRel V rfl (d ⟨simplicial.faceIdx i.val V, hS _ i.property V⟩)) (i : S) :
    (⟨(simplicialRestrictHomMk d rel).map i, (simplicialRestrictHomMk d rel).iso i⟩ :
      SimplexData Y i.val.down) = d i :=
  (rfl)

/-- The data of a morphism `f` from a sub-MF-set of the standard simplicial MF-set are compatible
with the faces: at each stratum `V` of the standard simplex of an index `i`, the face of the data
of `f` at `i` is its data at the face index of `i` at `V`. -/
theorem faceRel_simplicialRestrict_hom (f : simplicial.restrict S hS ⟶ Y) (i : S)
    (V : (PLCell.simplex.{u} i.val.down).Idx) :
    SimplexData.FaceRel (⟨f.map i, f.iso i⟩ : SimplexData Y i.val.down) V rfl
      ⟨f.map ⟨simplicial.faceIdx i.val V, hS _ i.property V⟩,
        f.iso ⟨simplicial.faceIdx i.val V, hS _ i.property V⟩⟩ := by
  refine ⟨f.map_faceIdx i V, ?_⟩
  have h := f.faceIso_comp_iso i V
  rw [restrict_faceIso, simplicial_faceIso] at h
  rw [eqToHom_refl, Category.id_comp]
  exact h

/-- Two morphisms from a sub-MF-set of the standard simplicial MF-set are equal when their data
are equal at each index. -/
theorem simplicialRestrict_hom_ext {f g : simplicial.restrict S hS ⟶ Y}
    (h : ∀ i : S, (⟨f.map i, f.iso i⟩ : SimplexData Y i.val.down) = ⟨g.map i, g.iso i⟩) :
    f = g :=
  hom_ext (fun i => congrArg Sigma.fst (h i)) fun i =>
    eq_of_heq ((comp_eqToHom_heq _ _).trans (Sigma.mk.inj_iff.mp (h i)).2)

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
  restrictLift (hS := fun _ _ _ => Set.mem_univ _) (𝟙 simplicial) (fun _ => Set.mem_univ _) ≫
    simplicialRestrictHomMk (fun i => d i.val.down) fun i V hV => rel i.val.down V hV

@[simp]
theorem simplicialHomMk_map (d : ∀ n : ℕ, SimplexData Y n)
    (rel : ∀ n (V : (PLCell.simplex.{u} n).Idx), V ≠ ⊤ → (d n).FaceRel V rfl (d (V.val.card - 1)))
    (n : simplicial.{u}.ι) : (simplicialHomMk d rel).map n = (d n.down).1 :=
  (rfl)

@[simp]
theorem simplicialHomMk_iso (d : ∀ n : ℕ, SimplexData Y n)
    (rel : ∀ n (V : (PLCell.simplex.{u} n).Idx), V ≠ ⊤ → (d n).FaceRel V rfl (d (V.val.card - 1)))
    (n : simplicial.{u}.ι) : (simplicialHomMk d rel).iso n = (d n.down).2 := by
  unfold simplicialHomMk
  rw [comp_iso, restrictLift_iso, id_iso, simplicialRestrictHomMk_iso]
  exact Category.id_comp _

/-- The data of `simplicialHomMk d rel` at each index `n` are `d n`. -/
theorem simplicialHomMk_data (d : ∀ n : ℕ, SimplexData Y n)
    (rel : ∀ n (V : (PLCell.simplex.{u} n).Idx), V ≠ ⊤ → (d n).FaceRel V rfl (d (V.val.card - 1)))
    (n : simplicial.{u}.ι) :
    (⟨(simplicialHomMk d rel).map n, (simplicialHomMk d rel).iso n⟩ : SimplexData Y n.down) =
      d n.down :=
  Sigma.ext (simplicialHomMk_map d rel n) (heq_of_eq (simplicialHomMk_iso d rel n))

/-- The data of a morphism `f` from the standard simplicial MF-set are compatible with the faces:
at each stratum `V` of the standard `n`-simplex, the face of the data of `f` at `n` is its data at
`V.card - 1`. -/
theorem faceRel_simplicial_hom (f : simplicial.{u} ⟶ Y) (n : ℕ)
    (V : (PLCell.simplex.{u} n).Idx) :
    SimplexData.FaceRel (⟨f.map ⟨n⟩, f.iso ⟨n⟩⟩ : SimplexData Y n) V rfl
      ⟨f.map ⟨V.val.card - 1⟩, f.iso ⟨V.val.card - 1⟩⟩ := by
  refine ⟨f.map_faceIdx ⟨n⟩ V, ?_⟩
  have h := f.faceIso_comp_iso ⟨n⟩ V
  rw [simplicial_faceIso] at h
  rw [eqToHom_refl, Category.id_comp]
  exact h

/-- Two morphisms from the standard simplicial MF-set are equal when their data are equal at each
index. -/
theorem simplicial_hom_ext {f g : simplicial.{u} ⟶ Y}
    (h : ∀ n : simplicial.{u}.ι, (⟨f.map n, f.iso n⟩ : SimplexData Y n.down) = ⟨g.map n, g.iso n⟩) :
    f = g :=
  hom_ext (fun n => congrArg Sigma.fst (h n)) fun n =>
    eq_of_heq ((comp_eqToHom_heq _ _).trans (Sigma.mk.inj_iff.mp (h n)).2)

end MFSet

end SymplecticGeometry

end
