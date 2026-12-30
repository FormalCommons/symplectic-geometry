/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Map
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.StratumDim
import SymplecticGeometry.AlgebraicTopology.ChainModel.StratumDim

/-!
# Sections of a family over an MF-set

A **section** of a family `F` over an MF-set `Y` (`SymplecticGeometry.MFSet.Family.Section`) is
an element `val i : F.obj i` for every index `i` of `Y` such that restricting the element over `i`
to the face at a stratum `t` of the cell of `i` gives the element over the index of that face,
`F.res i t (val i) = val (Y.faceIdx i t)`. Both sides are elements of `F.obj (Y.faceIdx i t)`, so
no cast is needed. A morphism of families carries sections to sections
(`SymplecticGeometry.MFSet.Family.Section.map`).

A family has a section as soon as elements given over the faces of a cell at its strata below the
greatest one, compatible with one another (`SymplecticGeometry.MFSet.Family.BoundaryCompatible`),
are always the restrictions of an element over the cell
(`SymplecticGeometry.MFSet.Family.nonempty_section_of_forall_exists`): the section is then chosen
by induction on the dimension of the cells, since the proper faces of a cell have smaller
dimension. This is the induction of the proof of
`SymplecticGeometry.MFSet.IsSaturated.exists_comp_eq_of_injective`, for families.

A section of the family of equivariant maps of a circle MF-set to a space `F` lets one pair the
equivariant maps to a space `X` with it, giving equivariant maps to `X × F`; this is
`SymplecticGeometry.CircleMFSet.pairSection`, in
`SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Section`.

## Main definitions

* `SymplecticGeometry.MFSet.Family.Section`: a section of a family over an MF-set.
* `SymplecticGeometry.MFSet.Family.Section.map`: the image of a section under a morphism of
  families.
* `SymplecticGeometry.MFSet.Family.BoundaryCompatible`: elements over the proper faces of a
  cell that are compatible with the restrictions.

## Main results

* `SymplecticGeometry.MFSet.Family.Section.ext`: sections are equal when their elements agree.
* `SymplecticGeometry.MFSet.Family.Section.res_val`: the elements of a section are compatible with
  the restrictions to faces.
* `SymplecticGeometry.MFSet.Family.Section.map_id`,
  `SymplecticGeometry.MFSet.Family.Section.map_map`: the image under the identity is the section,
  and the image of the image is the image under the composite.
* `SymplecticGeometry.MFSet.Family.nonempty_section_of_forall_exists`: a family has a section when
  compatible elements over the proper faces of each cell extend over the cell.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

open CategoryTheory

namespace SymplecticGeometry

universe u v v' v''

namespace MFSet

namespace Family

variable {Y : MFSet.{u}}

/-- A **section** of a family `F` over an MF-set `Y`: an element `val i` of `F.obj i` for every
index `i` of `Y`, whose restriction to the face at each stratum `t` of the cell of `i` is the
element over the index of that face, `Y.faceIdx i t`. -/
structure Section (F : Family.{u, v} Y) where
  /-- The element over an index. -/
  val : ∀ i : Y.ι, F.obj i
  /-- The restriction of the element over `i` to the face at a stratum `t` of the cell of `i` is
  the element over the index of that face. -/
  res_val : ∀ (i : Y.ι) (t : (Y.cell i).Idx), F.res i t (val i) = val (Y.faceIdx i t)

namespace Section

variable {F : Family.{u, v} Y} {G : Family.{u, v'} Y} {H : Family.{u, v''} Y}

attribute [simp] res_val

/-- Two sections of a family are equal when their elements agree over every index. -/
@[ext]
theorem ext {e e' : F.Section} (h : ∀ i, e.val i = e'.val i) : e = e' := by
  obtain ⟨e, _⟩ := e
  obtain ⟨e', _⟩ := e'
  obtain rfl : e = e' := funext h
  rfl

/-- The **image of a section** `e` of `F` under a morphism of families `φ : F.Hom G`: the section
of `G` whose element over each index is the image under `φ` of the element of `e`. -/
def map (e : F.Section) (φ : F.Hom G) : G.Section where
  val i := φ.app i (e.val i)
  res_val i t := by rw [← φ.app_res, e.res_val]

/-- The element over an index of the image of a section under a morphism of families is the image
of the element of the section. -/
@[simp]
theorem map_val (e : F.Section) (φ : F.Hom G) (i : Y.ι) : (e.map φ).val i = φ.app i (e.val i) :=
  (rfl)

/-- The image of a section under the identity morphism is the section. -/
@[simp]
theorem map_id (e : F.Section) : e.map (Hom.id F) = e :=
  Section.ext fun i => by rw [map_val, Hom.id_app]

/-- The image under `ψ` of the image under `φ` of a section is its image under `φ.comp ψ`. -/
@[simp]
theorem map_map (e : F.Section) (φ : F.Hom G) (ψ : G.Hom H) :
    (e.map φ).map ψ = e.map (φ.comp ψ) :=
  Section.ext fun i => by rw [map_val, map_val, map_val, Hom.comp_app]

end Section

/-! ### Existence of sections -/

section Exists

variable (F : Family.{u, v} Y)

/-- A **partial section** of `F` below `n`: elements over the indices whose cells have a greatest
stratum of dimension less than `n`, compatible with the restrictions to faces. -/
private structure PartialSection (n : ℕ) where
  val : ∀ i : Y.ι, (Y.cell i).dim ⊤ < n → F.obj i
  res_val : ∀ (i : Y.ι) (hi : (Y.cell i).dim ⊤ < n) (t : (Y.cell i).Idx),
    F.res i t (val i hi) = val (Y.faceIdx i t) ((dim_top_faceIdx_le i t).trans_lt hi)

variable {F}

private theorem val_heq {P : Y.ι → Prop} (v : ∀ i, P i → F.obj i) {i j : Y.ι} (h : i = j)
    (hi : P i) (hj : P j) : v i hi ≍ v j hj := by
  subst h
  rfl

/-- Elements over the faces of the cell of `k` at the strata below the greatest one are
**compatible on the boundary** when restricting the element over the face at `s` to the face at
the image of a stratum `u` of that face gives the element over the face at `u`, up to the cast
along `SymplecticGeometry.MFSet.faceIdx_faceIdx`. -/
def BoundaryCompatible {k : Y.ι} (b : ∀ t : (Y.cell k).Idx, t < ⊤ → F.obj (Y.faceIdx k t)) :
    Prop :=
  ∀ (s : (Y.cell k).Idx) (hs : s < ⊤) (u : ((Y.cell k).face s).Idx),
    cast (congrArg F.obj (Y.faceIdx_faceIdx k s u))
      (F.res _ ((Y.faceIso k s).idxIso u) (b s hs)) = b u.val (lt_of_le_of_lt u.property hs)

/-- Elements are compatible on the boundary exactly when, for each stratum `s < ⊤` and each
stratum `u` of the face at `s`, restricting the element over the face at `s` to the face at the
image of `u` gives the element over the face at `u`, up to the cast along
`SymplecticGeometry.MFSet.faceIdx_faceIdx`. -/
theorem boundaryCompatible_iff {k : Y.ι}
    {b : ∀ t : (Y.cell k).Idx, t < ⊤ → F.obj (Y.faceIdx k t)} :
    BoundaryCompatible b ↔ ∀ (s : (Y.cell k).Idx) (hs : s < ⊤) (u : ((Y.cell k).face s).Idx),
      cast (congrArg F.obj (Y.faceIdx_faceIdx k s u))
        (F.res _ ((Y.faceIso k s).idxIso u) (b s hs)) = b u.val (lt_of_le_of_lt u.property hs) :=
  Iff.rfl

/-- Elements compatible on the boundary: restricting the element over the face at `s` to the face
at the image of a stratum `u` of that face gives the element over the face at `u`, up to the cast
along `SymplecticGeometry.MFSet.faceIdx_faceIdx`. -/
theorem BoundaryCompatible.cast_res {k : Y.ι}
    {b : ∀ t : (Y.cell k).Idx, t < ⊤ → F.obj (Y.faceIdx k t)} (hb : BoundaryCompatible b)
    (s : (Y.cell k).Idx) (hs : s < ⊤) (u : ((Y.cell k).face s).Idx) :
    cast (congrArg F.obj (Y.faceIdx_faceIdx k s u))
      (F.res _ ((Y.faceIso k s).idxIso u) (b s hs)) = b u.val (lt_of_le_of_lt u.property hs) :=
  boundaryCompatible_iff.mp hb s hs u

/-- The restrictions of an element over `k` to the faces at the strata below the greatest one
are compatible on the boundary. -/
theorem boundaryCompatible_res {k : Y.ι} (x : F.obj k) :
    BoundaryCompatible (F := F) fun t (_ : t < ⊤) => F.res k t x :=
  boundaryCompatible_iff.mpr fun s _ u => F.cast_res_res k s u x

/-- One step of the induction: a partial section below `n` extends to one below `n + 1`. -/
private theorem PartialSection.exists_extend
    (h : ∀ (k : Y.ι) (b : ∀ t : (Y.cell k).Idx, t < ⊤ → F.obj (Y.faceIdx k t)),
      BoundaryCompatible b → ∃ x : F.obj k, ∀ t (ht : t < ⊤), F.res k t x = b t ht)
    {n : ℕ} (p : PartialSection F n) :
    ∃ q : PartialSection F (n + 1), ∀ i hi, q.val i (hi.trans n.lt_succ_self) = p.val i hi := by
  have hb : ∀ k : Y.ι, (Y.cell k).dim ⊤ < n + 1 → ∀ t : (Y.cell k).Idx, t < ⊤ →
      (Y.cell (Y.faceIdx k t)).dim ⊤ < n := fun k hk t ht => by
    rw [dim_top_faceIdx]
    exact ((Y.cell k).dim_strictMono ht).trans_le (Nat.lt_succ_iff.mp hk)
  have hc : ∀ k (hk : (Y.cell k).dim ⊤ < n + 1),
      BoundaryCompatible (F := F) fun t ht => p.val (Y.faceIdx k t) (hb k hk t ht) := by
    intro k hk
    refine boundaryCompatible_iff.mpr fun s hs u => ?_
    rw [p.res_val, cast_eq_iff_heq]
    exact val_heq p.val (Y.faceIdx_faceIdx k s u) _ _
  choose x hx using fun k (hk : (Y.cell k).dim ⊤ < n + 1) => h k _ (hc k hk)
  let v : ∀ i : Y.ι, (Y.cell i).dim ⊤ < n + 1 → F.obj i := fun i hi =>
    if h' : (Y.cell i).dim ⊤ < n then p.val i h' else x i hi
  have hv : ∀ i hi (h' : (Y.cell i).dim ⊤ < n), v i hi = p.val i h' :=
    fun _ _ h' => dite_eq_left h'
  refine ⟨⟨v, fun i hi t => ?_⟩, fun i hi => hv i _ hi⟩
  by_cases h' : (Y.cell i).dim ⊤ < n
  · rw [hv i hi h', hv _ _ ((dim_top_faceIdx_le i t).trans_lt h'), p.res_val]
  obtain rfl | ht := eq_or_lt_of_le (le_top : t ≤ ⊤)
  · refine eq_of_heq (((cast_eq_iff_heq).mp (F.cast_res_top i (v i hi))).trans ?_)
    exact val_heq v (Y.faceIdx_top i).symm _ _
  · have hx' : v i hi = x i hi := dite_eq_right h'
    rw [hx', hx i hi t ht, hv]

/-- **A family has a section when compatible elements over the boundary of each cell extend over
the cell.** If, for every index `k` of `Y`, all elements over the faces of the cell of `k` at the
strata below the greatest one that are compatible on the boundary
(`SymplecticGeometry.MFSet.Family.BoundaryCompatible`) are the restrictions of an element over
`k`, then `F` has a section. -/
theorem nonempty_section_of_forall_exists
    (h : ∀ (k : Y.ι) (b : ∀ t : (Y.cell k).Idx, t < ⊤ → F.obj (Y.faceIdx k t)),
      BoundaryCompatible b → ∃ x : F.obj k, ∀ t (ht : t < ⊤), F.res k t x = b t ht) :
    Nonempty F.Section := by
  let stage : ∀ n, PartialSection F n := fun n => Nat.rec
    ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    (fun _ p => Classical.choose (PartialSection.exists_extend h p)) n
  have hstage : ∀ m n (hmn : m ≤ n) i (hi : (Y.cell i).dim ⊤ < m),
      (stage n).val i (hi.trans_le hmn) = (stage m).val i hi := by
    intro m n hmn i hi
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      exact (Classical.choose_spec (PartialSection.exists_extend h (stage n)) i _).trans ih
  refine ⟨⟨fun i => (stage _).val i ((Y.cell i).dim ⊤).lt_succ_self, fun i t => ?_⟩⟩
  rw [(stage _).res_val]
  exact hstage _ _ (Nat.succ_le_succ (dim_top_faceIdx_le i t)) _ _

end Exists

section Morphisms

variable {F G H : Family.{u, v} Y}

namespace Section

/-- The image of a section under the identity morphism of the category of families is the
section: `SymplecticGeometry.MFSet.Family.Section.map_id` for `𝟙 F`. -/
@[simp]
theorem map_categoryId (e : F.Section) : e.map (𝟙 F) = e := by
  rw [id_eq_homId, map_id]

/-- The image of a section under a composite `φ ≫ ψ` in the category of families is its image
under `φ.comp ψ`, the form to which `SymplecticGeometry.MFSet.Family.Section.map_map` rewrites
`(e.map φ).map ψ`. -/
@[simp]
theorem map_categoryComp (e : F.Section) (φ : F ⟶ G) (ψ : G ⟶ H) :
    e.map (φ ≫ ψ) = e.map (φ.comp ψ) := by
  rw [comp_eq_homComp]

end Section

end Morphisms

end Family

end MFSet

end SymplecticGeometry

end
