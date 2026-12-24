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

This file builds such a morphism out of such data
(`SymplecticGeometry.MFSet.simplicialHomMk`, the case of `SymplecticGeometry.MFSet.homMk` for
the standard simplicial MF-set); the data determine the morphism
(`SymplecticGeometry.MFSet.hom_ext_sigma`).

## Main definitions

* `SymplecticGeometry.MFSet.SimplexData`: an index of an MF-set with an isomorphism from the
  standard `n`-simplex to its cell.
* `SymplecticGeometry.MFSet.SimplexData.FaceRel`: the face of such data at a stratum of the
  standard simplex is other such data.
* `SymplecticGeometry.MFSet.simplicialHomMk`: the morphism from the standard simplicial MF-set
  given by data compatible with the faces.

## Main results

* `SymplecticGeometry.MFSet.SimplexData.faceRel_iff`: the relation `FaceRel` is the compatibility
  condition of `SymplecticGeometry.MFSet.homMk` for the standard simplicial MF-set.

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
