/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Basic

/-!
# Coproducts of MF-sets

The **coproduct** `SymplecticGeometry.MFSet.sigma Y` of a family of MF-sets indexed by a type
`α : Type u` has as indices the pairs `⟨a, i⟩` of `a : α` and an index `i` of `Y a`, with the
cells, face indices and face identifications of `Y a`. It has the inclusions
`SymplecticGeometry.MFSet.sigmaι`, which are the identity on cells, and the morphism
`SymplecticGeometry.MFSet.sigmaDesc` given by a morphism out of each summand. These form a
colimit cofan, `SymplecticGeometry.MFSet.isColimitSigmaCofan`, so the category of MF-sets has
coproducts indexed by `Type u`. The coproduct `SymplecticGeometry.MFSet.sigmaMap` of a family of
morphisms is injective on indices when each of them is, and so is the morphism `sigmaDesc g` when
each `g a` is and their images are disjoint. An MF-set without indices, such as the
coproduct of the empty family, is initial.

## Main definitions

* `SymplecticGeometry.MFSet.sigma`, `SymplecticGeometry.MFSet.sigmaι`,
  `SymplecticGeometry.MFSet.sigmaDesc`, `SymplecticGeometry.MFSet.sigmaMap`: the coproduct of a
  family of MF-sets, its inclusions, the morphism out of it given by a family of morphisms, and
  the coproduct of a family of morphisms.
* `SymplecticGeometry.MFSet.sigmaCofan`: the cofan of the inclusions.

## Main results

* `SymplecticGeometry.MFSet.sigmaι_sigmaDesc`, `SymplecticGeometry.MFSet.sigma_hom_ext`: the
  morphism out of the coproduct restricts to the given ones, and is determined by them.
* `SymplecticGeometry.MFSet.isColimitSigmaCofan`: the cofan of the inclusions is a colimit, and
  the instance `SymplecticGeometry.MFSet.instHasCoproducts`.
* `SymplecticGeometry.MFSet.sigmaι_sigmaMap`: the coproduct of morphisms restricts to each of
  them on the summands.
* `SymplecticGeometry.MFSet.sigmaDesc_injective`: the morphism out of the coproduct given by
  morphisms injective on indices with disjoint images is injective on indices.
* `SymplecticGeometry.MFSet.sigmaDesc_injective_uliftBool`: its case of two summands, indexed
  by `ULift Bool`.
* `SymplecticGeometry.MFSet.sigmaMap_injective`: a coproduct of morphisms injective on indices is
  injective on indices.
* `SymplecticGeometry.MFSet.isInitialOfIsEmpty`: an MF-set without indices is initial, with
  `SymplecticGeometry.MFSet.homOfIsEmpty` as its morphism to any MF-set.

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

section Sigma

variable {α : Type u} (Y : α → MFSet.{u})

/-- The **coproduct** of a family of MF-sets `Y : α → MFSet`: its indices are the pairs of
`a : α` and an index of `Y a`, with the cells, face indices and face identifications of
`Y a`. -/
@[expose, reducible]
def sigma : MFSet.{u} where
  ι := Σ a, (Y a).ι
  cell i := (Y i.1).cell i.2
  faceIdx i s := ⟨i.1, (Y i.1).faceIdx i.2 s⟩
  faceIso i s := (Y i.1).faceIso i.2 s
  faceIdx_top i := congrArg (Sigma.mk i.1) ((Y i.1).faceIdx_top i.2)
  faceIso_top i := (Y i.1).faceIso_top i.2
  faceIdx_faceIdx i s t := congrArg (Sigma.mk i.1) ((Y i.1).faceIdx_faceIdx i.2 s t)
  faceIso_faceIso i s t := (Y i.1).faceIso_faceIso i.2 s t

@[simp]
theorem sigma_ι : (sigma Y).ι = Σ a, (Y a).ι :=
  (rfl)

@[simp]
theorem sigma_cell (i : (sigma Y).ι) : (sigma Y).cell i = (Y i.1).cell i.2 :=
  (rfl)

@[simp]
theorem sigma_faceIdx (i : (sigma Y).ι) (s : ((sigma Y).cell i).Idx) :
    (sigma Y).faceIdx i s = ⟨i.1, (Y i.1).faceIdx i.2 s⟩ :=
  (rfl)

theorem sigma_faceIso (i : (sigma Y).ι) (s : ((sigma Y).cell i).Idx) :
    (sigma Y).faceIso i s = (Y i.1).faceIso i.2 s :=
  (rfl)

/-- The inclusion of a summand into the coproduct of MF-sets: an index `i` of `Y a` goes to
`⟨a, i⟩`, through the identity of its cell. -/
@[expose, reducible]
def sigmaι (a : α) : Y a ⟶ sigma Y where
  map i := ⟨a, i⟩
  iso i := 𝟙 ((Y a).cell i)
  map_faceIdx i s := congrArg (Sigma.mk a) ((Hom.id (Y a)).map_faceIdx i s)
  faceIso_comp_iso i s := (Hom.id (Y a)).faceIso_comp_iso i s

@[simp]
theorem sigmaι_map (a : α) (i : (Y a).ι) : (sigmaι Y a).map i = ⟨a, i⟩ :=
  (rfl)

@[simp]
theorem sigmaι_iso (a : α) (i : (Y a).ι) : (sigmaι Y a).iso i = 𝟙 ((Y a).cell i) :=
  (rfl)

variable {Y} {Z : MFSet.{u}}

/-- The morphism out of the coproduct of MF-sets given by a morphism out of each summand: the
index `⟨a, i⟩` goes where `g a` sends `i`, through the isomorphism of cells of `g a` at `i`. -/
@[expose, reducible]
def sigmaDesc (g : ∀ a, Y a ⟶ Z) : sigma Y ⟶ Z where
  map i := (g i.1).map i.2
  iso i := (g i.1).iso i.2
  map_faceIdx i s := (g i.1).map_faceIdx i.2 s
  faceIso_comp_iso i s := (g i.1).faceIso_comp_iso i.2 s

@[simp]
theorem sigmaDesc_map (g : ∀ a, Y a ⟶ Z) (i : (sigma Y).ι) :
    (sigmaDesc g).map i = (g i.1).map i.2 :=
  (rfl)

@[simp]
theorem sigmaDesc_iso (g : ∀ a, Y a ⟶ Z) (i : (sigma Y).ι) :
    (sigmaDesc g).iso i = (g i.1).iso i.2 :=
  (rfl)

/-- The morphism out of the coproduct of MF-sets given by morphisms `g a` out of the summands is
injective on indices when each `g a` is and indices of distinct summands have distinct images. -/
theorem sigmaDesc_injective {g : ∀ a, Y a ⟶ Z} (hg : ∀ a, Function.Injective (g a).map)
    (hd : Pairwise fun a b => ∀ i j, (g a).map i ≠ (g b).map j) :
    Function.Injective (sigmaDesc g).map := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  obtain rfl : a = b := by_contra fun hab => hd hab i j h
  exact congrArg (Sigma.mk a) (hg a h)

/-- The case of two summands of `sigmaDesc_injective`: for a family `Y` indexed by `ULift Bool`,
the morphism `sigmaDesc g` is injective on indices when `g ⟨false⟩` and `g ⟨true⟩` are and
their images are disjoint. -/
theorem sigmaDesc_injective_uliftBool {Y : ULift.{u} Bool → MFSet.{u}} {g : ∀ b, Y b ⟶ Z}
    (h₀ : Function.Injective (g ⟨false⟩).map) (h₁ : Function.Injective (g ⟨true⟩).map)
    (hd : ∀ i j, (g ⟨false⟩).map i ≠ (g ⟨true⟩).map j) :
    Function.Injective (sigmaDesc g).map := by
  refine sigmaDesc_injective (fun ⟨b⟩ => ?_) fun ⟨a⟩ ⟨b⟩ hab i j => ?_
  · cases b
    exacts [h₀, h₁]
  · cases a <;> cases b
    · exact absurd rfl hab
    · exact hd i j
    · exact (hd j i).symm
    · exact absurd rfl hab

/-- The morphism out of the coproduct given by morphisms out of the summands restricts to each of
them. -/
@[reassoc (attr := simp)]
theorem sigmaι_sigmaDesc (g : ∀ a, Y a ⟶ Z) (a : α) : sigmaι Y a ≫ sigmaDesc g = g a :=
  hom_ext (fun _ => rfl) fun _ =>
    (Category.id_comp _ =≫ _).trans <| (congrArg _ (eqToHom_refl _ _)).trans (Category.comp_id _)

/-- Morphisms out of the coproduct of MF-sets are equal when their restrictions to the summands
are. -/
theorem sigma_hom_ext {f g : sigma Y ⟶ Z} (h : ∀ a, sigmaι Y a ≫ f = sigmaι Y a ≫ g) : f = g := by
  refine hom_ext (fun i => Hom.congr_map (h i.1) i.2) fun ⟨a, i⟩ => ?_
  have := Hom.congr_iso (h a) i
  simp only [comp_iso, Category.id_comp] at this
  rw [this]
  exact (Category.assoc _ _ _).trans
    ((congrArg _ (eqToHom_trans _ _)).trans
      ((congrArg _ (eqToHom_refl _ _)).trans (Category.comp_id _)))

variable (Y) in
/-- The cofan of the inclusions of the summands into the coproduct of MF-sets. -/
@[expose, reducible]
def sigmaCofan : Limits.Cofan Y :=
  Limits.Cofan.mk (sigma Y) (sigmaι Y)

variable (Y) in
/-- The cofan of the inclusions into the coproduct of MF-sets is a colimit: `sigma Y` is the
coproduct of the family `Y` in the category of MF-sets. -/
def isColimitSigmaCofan : Limits.IsColimit (sigmaCofan Y) :=
  Limits.Cofan.IsColimit.mk _ (fun s => sigmaDesc s.inj) (fun s a => sigmaι_sigmaDesc s.inj a)
    fun s _ hm => sigma_hom_ext fun a => (hm a).trans (sigmaι_sigmaDesc s.inj a).symm

/-- The morphism out of the coproduct that `isColimitSigmaCofan` gives for a cofan `s` is
`sigmaDesc` of the legs of `s`. -/
@[simp]
theorem isColimitSigmaCofan_desc (s : Limits.Cofan Y) :
    (isColimitSigmaCofan Y).desc s = sigmaDesc s.inj :=
  (rfl)

/-- The category of MF-sets has coproducts indexed by `Type u`. -/
instance instHasCoproducts : Limits.HasCoproducts.{u} MFSet.{u} :=
  Limits.hasCoproducts_of_colimit_cofans sigmaCofan isColimitSigmaCofan

variable {Z : α → MFSet.{u}}

/-- The coproduct of a family of morphisms of MF-sets `g a : Y a ⟶ Z a`: the index `⟨a, i⟩` goes
to `⟨a, (g a).map i⟩`, through the isomorphism of cells of `g a` at `i`. -/
@[expose]
def sigmaMap (g : ∀ a, Y a ⟶ Z a) : sigma Y ⟶ sigma Z :=
  sigmaDesc fun a => g a ≫ sigmaι Z a

@[simp]
theorem sigmaMap_map (g : ∀ a, Y a ⟶ Z a) (i : (sigma Y).ι) :
    (sigmaMap g).map i = ⟨i.1, (g i.1).map i.2⟩ :=
  (rfl)

@[simp]
theorem sigmaMap_iso (g : ∀ a, Y a ⟶ Z a) (i : (sigma Y).ι) :
    (sigmaMap g).iso i =
      (g i.1).iso i.2 ≫ eqToHom (congrArg (sigma Z).cell (sigmaMap_map g i).symm) :=
  congrArg (_ ≫ ·) (eqToHom_refl _ _).symm

/-- The coproduct of a family of morphisms restricts on the summand of `a` to `g a`, followed by
the inclusion of the summand of `a`. -/
@[reassoc (attr := simp)]
theorem sigmaι_sigmaMap (g : ∀ a, Y a ⟶ Z a) (a : α) :
    sigmaι Y a ≫ sigmaMap g = g a ≫ sigmaι Z a :=
  sigmaι_sigmaDesc (fun a => g a ≫ sigmaι Z a) a

/-- The coproduct of morphisms of MF-sets that are injective on indices is injective on
indices. -/
theorem sigmaMap_injective {g : ∀ a, Y a ⟶ Z a} (hg : ∀ a, Function.Injective (g a).map) :
    Function.Injective (sigmaMap g).map :=
  sigmaDesc_injective (g := fun a => g a ≫ sigmaι Z a) (fun a => sigma_mk_injective.comp (hg a))
    fun _ _ hab _ _ h => hab (congrArg Sigma.fst h)

end Sigma

/-! ### MF-sets without indices -/

/-- The morphism from an MF-set without indices to any MF-set. -/
def homOfIsEmpty (X Y : MFSet.{u}) [IsEmpty X.ι] : X ⟶ Y where
  map := isEmptyElim
  iso := isEmptyElim
  map_faceIdx := isEmptyElim
  faceIso_comp_iso := isEmptyElim

/-- Two morphisms from an MF-set without indices are equal. -/
theorem hom_ext_of_isEmpty {X Y : MFSet.{u}} [IsEmpty X.ι] (f g : X ⟶ Y) : f = g :=
  hom_ext isEmptyElim isEmptyElim

/-- An MF-set without indices is initial. -/
def isInitialOfIsEmpty (X : MFSet.{u}) [IsEmpty X.ι] : Limits.IsInitial X :=
  Limits.IsInitial.ofUniqueHom (fun Y => homOfIsEmpty X Y) fun _ _ => hom_ext_of_isEmpty _ _

end MFSet

end SymplecticGeometry

end
