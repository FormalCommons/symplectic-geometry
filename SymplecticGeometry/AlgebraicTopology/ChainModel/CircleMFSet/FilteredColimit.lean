/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Collared
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.FilteredColimit

/-!
# Filtered colimits of circle MF-sets over a fixed space

For a filtered diagram `F : J ⥤ CircleMFSet` and continuous equivariant maps from the spaces of
its terms to a space `E`, compatible with the maps of spaces of the diagram
(`SymplecticGeometry.CircleMFSet.SpaceCocone F E`), the circle MF-set
`SymplecticGeometry.CircleMFSet.filteredColimit F c hE` has space `E` and, as bases, the filtered
colimit `SymplecticGeometry.MFSet.filteredColimit` of the bases of the diagram. Its map at a class
of indices is the map of the chosen representative, followed by the map to `E`. The morphisms of
the diagram at an index, and so the comparison isomorphisms of cells of the filtered colimit of
the bases, carry shifts that make them morphisms of circle cells into `E`
(`SymplecticGeometry.CircleMFSet.toColimitHom`); the face shift of a class is the face shift of
its representative plus the shift of that morphism at the face index. Only the maps to `E` and the
shifts are new here: the indices, cells and face identifications are those of
`SymplecticGeometry.MFSet.filteredColimit`. That the orbit projection of `E` is a principal bundle
is a hypothesis `hE`, in the form of the field `exists_principalBundle` of a circle MF-set.

The morphisms `SymplecticGeometry.CircleMFSet.filteredColimitι` from the terms have the given
maps to `E` as maps of spaces and `SymplecticGeometry.MFSet.filteredColimitι` as morphisms of
bases; they commute with the morphisms of the diagram, are injective on indices when the morphisms
of the diagram are (`SymplecticGeometry.CircleMFSet.filteredColimitι_map_injective`), and a
morphism from a circle MF-set with finitely many indices into the colimit factors through one of
them, given a lift of its map of spaces through an injective map to `E`
(`SymplecticGeometry.CircleMFSet.exists_comp_filteredColimitι_eq`). Collared bases pass to the
colimit (`SymplecticGeometry.CircleMFSet.hasCollaredCells_filteredColimit_base`).

For a sequence `f n : Y n ⟶ Y (n + 1)`, the diagram is `CategoryTheory.Functor.ofSequence f`;
`SymplecticGeometry.CircleMFSet.SpaceCocone.ofSequence` builds its cocone of spaces from maps
`p n` with `p (n + 1) ∘ f n = p n`, and `SymplecticGeometry.CircleMFSet.ofSequenceι` are the
morphisms from the terms, with `SymplecticGeometry.CircleMFSet.comp_ofSequenceι_succ`,
`SymplecticGeometry.CircleMFSet.ofSequenceι_map_injective` and
`SymplecticGeometry.CircleMFSet.exists_comp_ofSequenceι_eq`, the analogues of the statements of the
same names for MF-sets. The proofs of `SymplecticGeometry.CircleMFSet.ofSequence_map_base_injective`
and `SymplecticGeometry.CircleMFSet.SpaceCocone.ofSequence` follow that of
`SymplecticGeometry.MFSet.ofSequence_map_injective`.

Pardon builds saturated circle MF-sets as such colimits [Pardon2016, §8.7].

## Main definitions

* `SymplecticGeometry.CircleMFSet.baseFunctor`: the functor that sends a circle MF-set to its
  MF-set of bases.
* `SymplecticGeometry.CircleMFSet.SpaceCocone`: compatible equivariant maps from the spaces of a
  diagram of circle MF-sets to a space.
* `SymplecticGeometry.CircleMFSet.filteredColimit`,
  `SymplecticGeometry.CircleMFSet.filteredColimitι`: the colimit over `E` of a filtered diagram,
  and the morphisms into it.
* `SymplecticGeometry.CircleMFSet.ofSequenceι`: the morphisms from the terms of a sequence to its
  colimit.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory Bundle MulAction TauCeti

namespace SymplecticGeometry

open OrderedTriangulation

namespace CircleMFSet

universe u v

/-- The functor that sends a circle MF-set to its MF-set of bases, and a morphism to its morphism
of bases. -/
@[expose, implicit_reducible]
def baseFunctor : CircleMFSet.{v} ⥤ MFSet.{0} where
  obj Y := Y.base
  map f := Hom.base f
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
theorem baseFunctor_obj (Y : CircleMFSet.{v}) : baseFunctor.obj Y = Y.base :=
  (rfl)

@[simp]
theorem baseFunctor_map {Y Y' : CircleMFSet.{v}} (f : Y ⟶ Y') :
    baseFunctor.map f = Hom.base f :=
  (rfl)

variable {J : Type} [Category.{u} J] (F : J ⥤ CircleMFSet.{v})
  (E : Type v) [TopologicalSpace E] [MulAction Circle E]

/-- A **cocone of spaces** under a diagram `F` of circle MF-sets with point `E`: continuous
equivariant maps `app j` from the spaces of the terms of `F` to `E`, such that
`app k ∘ (F.map f).spaceMap = app j` for every `f : j ⟶ k`. -/
structure SpaceCocone where
  /-- The map from the space of each term to `E`. -/
  app (j : J) : C((F.obj j).space, E)
  /-- The maps are equivariant. -/
  app_smul (j : J) (g : Circle) (x : (F.obj j).space) : app j (g • x) = g • app j x
  /-- The maps commute with the maps of spaces of the diagram. -/
  app_spaceMap {j k : J} (f : j ⟶ k) (x : (F.obj j).space) :
    app k (Hom.spaceMap (F.map f) x) = app j x

variable {F E} (c : SpaceCocone F E)

namespace SpaceCocone

/-- The circle cell of an index `i` of the term `F.obj j` of a diagram, into the point `E` of a
cocone of spaces: the cell of `i`, with the map of `F.obj j` at `i` followed by the map to
`E`. -/
@[expose, implicit_reducible]
def circleCell (j : J) (i : (F.obj j).base.ι) : CircleCell E where
  base := (F.obj j).base.cell i
  map := (c.app j).comp ((F.obj j).map i)

@[simp]
theorem circleCell_base (j : J) (i : (F.obj j).base.ι) :
    (c.circleCell j i).base = (F.obj j).base.cell i :=
  (rfl)

@[simp]
theorem circleCell_map_apply (j : J) (i : (F.obj j).base.ι) (n : (F.obj j).base.cell i) :
    (c.circleCell j i).map n = c.app j ((F.obj j).map i n) :=
  (rfl)

/-- Along a morphism `f : j ⟶ k` of the index category, the isomorphism of cells
`SymplecticGeometry.MFSet.cellMap` of the diagram of bases is the isomorphism of bases of a
morphism of circle cells into `E`: the shift is that of `F.map f`. -/
theorem exists_baseIso_eq_cellMap {j k : J} (f : j ⟶ k) {i : (F.obj j).base.ι}
    {i' : (F.obj k).base.ι} (h : ((F ⋙ baseFunctor).map f).map i = i') :
    ∃ φ : c.circleCell j i ⟶ c.circleCell k i',
      CircleCell.Hom.baseIso φ = MFSet.cellMap (F ⋙ baseFunctor) f h := by
  subst h
  refine ⟨⟨(Hom.base (F.map f)).iso i, Hom.shift (F.map f) i, Hom.isPLMap_shift (F.map f) i,
    fun n => ?_⟩, by rw [MFSet.cellMap_rfl]; rfl⟩
  rw [circleCell_map_apply, circleCell_map_apply, ← c.app_smul]
  exact (congrArg (c.app k) (Hom.smul_map (F.map f) i n)).trans (c.app_spaceMap f _)

variable [IsFiltered J]

/-- The comparison isomorphism of cells `SymplecticGeometry.MFSet.cellComparison` of the diagram
of bases is the isomorphism of bases of a morphism of circle cells into `E`. -/
theorem exists_baseIso_eq_cellComparison {j j' : J} {i : (F.obj j).base.ι}
    {i' : (F.obj j').base.ι} (h : ∃ (k : J) (f : j ⟶ k) (g : j' ⟶ k),
      ((F ⋙ baseFunctor).map f).map i = ((F ⋙ baseFunctor).map g).map i') :
    ∃ φ : c.circleCell j i ⟶ c.circleCell j' i',
      CircleCell.Hom.baseIso φ = MFSet.cellComparison (F ⋙ baseFunctor) h := by
  obtain ⟨k, f, g, hfg⟩ := id h
  obtain ⟨φ, hφ⟩ := c.exists_baseIso_eq_cellMap f (rfl : _ = ((F ⋙ baseFunctor).map f).map i)
  obtain ⟨ψ, hψ⟩ := c.exists_baseIso_eq_cellMap g hfg.symm
  exact ⟨φ ≫ inv ψ, by
    rw [CircleCell.comp_baseIso, CircleCell.inv_baseIso, hφ, hψ,
      MFSet.cellComparison_eq _ h f g rfl hfg.symm]⟩

end SpaceCocone

variable [IsFiltered J]

/-- The morphism of circle cells into `E` from the circle cell of an index `i` of `F.obj j` to
the circle cell of the chosen representative of its class `x` in the colimit of the indices of
the bases. Its isomorphism of bases is `SymplecticGeometry.MFSet.toColimitCell`
(`SymplecticGeometry.CircleMFSet.toColimitHom_baseIso`); it is a chosen morphism with this
isomorphism of bases, which exists by `SpaceCocone.exists_baseIso_eq_cellComparison`. -/
def toColimitHom {j : J} (i : (F.obj j).base.ι)
    {x : ((F ⋙ baseFunctor) ⋙ MFSet.indexFunctor).ColimitType}
    (h : ((F ⋙ baseFunctor) ⋙ MFSet.indexFunctor).ιColimitType j i = x) :
    c.circleCell j i ⟶
      c.circleCell (MFSet.colimitRep (F ⋙ baseFunctor) x).1
        (MFSet.colimitRep (F ⋙ baseFunctor) x).2 :=
  (c.exists_baseIso_eq_cellComparison ((Functor.ιColimitType_eq_iff_of_isFiltered _ _ _).1
    (h.trans (MFSet.ιColimitType_colimitRep _ x).symm))).choose

@[simp]
theorem toColimitHom_baseIso {j : J} (i : (F.obj j).base.ι)
    {x : ((F ⋙ baseFunctor) ⋙ MFSet.indexFunctor).ColimitType}
    (h : ((F ⋙ baseFunctor) ⋙ MFSet.indexFunctor).ιColimitType j i = x) :
    CircleCell.Hom.baseIso (toColimitHom c i h) = MFSet.toColimitCell (F ⋙ baseFunctor) i h := by
  rw [toColimitHom, (c.exists_baseIso_eq_cellComparison _).choose_spec, MFSet.toColimitCell_def]

variable [ContinuousSMul Circle E]
  (hE : ∃ A : MapFiber.Atlas Circle (Quotient.mk (orbitRel Circle E)),
    letI := A.fiberBundle
    PrincipalBundle Circle (OrbitFiber Circle E))

variable (F) in
/-- The **filtered colimit over `E`** of a filtered diagram `F` of circle MF-sets, along a cocone
of spaces `c` with point `E`: the circle MF-set with space `E` whose bases are the filtered
colimit `SymplecticGeometry.MFSet.filteredColimit` of the bases of `F`, whose map at a class of
indices is the map of its chosen representative followed by the map to `E`, and whose face shift
at a class is the face shift of its representative plus the shift of
`SymplecticGeometry.CircleMFSet.toColimitHom` at the face index. -/
@[expose, implicit_reducible]
def filteredColimit : CircleMFSet.{v} where
  base := MFSet.filteredColimit (F ⋙ baseFunctor)
  space := E
  exists_principalBundle := hE
  map x := (c.circleCell _ (MFSet.colimitRep (F ⋙ baseFunctor) x).2).map
  faceShift x s y := (F.obj _).faceShift (MFSet.colimitRep (F ⋙ baseFunctor) x).2 s y +
    CircleCell.Hom.shift (toColimitHom c _ rfl) ((F.obj _).base.faceIso _ s y)
  isPLMap_faceShift x s := isPLMap_addCircle_add.comp (((F.obj _).isPLMap_faceShift _ s).prodMk
    ((CircleCell.Hom.isPLMap_shift (toColimitHom c _ rfl)).comp (PLCell.Iso.isPLMap _)))
  smul_map_faceIso x s y := by
    rw [AddCircle.toCircle_add, mul_smul]
    have h := CircleCell.Hom.smul_map_baseIso (toColimitHom c _ rfl)
      ((F.obj _).base.faceIso (MFSet.colimitRep (F ⋙ baseFunctor) x).2 s y)
    rw [toColimitHom_baseIso, SpaceCocone.circleCell_map_apply] at h
    -- The face identification of the filtered colimit of the bases is that of the representative
    -- followed by `toColimitCell`, by `MFSet.filteredColimit_faceIso`.
    rw [MFSet.filteredColimit_faceIso, CategoryTheory.comp_apply]
    -- `h` is stated for the circle cell of the representative of the class of the face index of
    -- the representative of `x`, which is the face index of `x` in the filtered colimit of the
    -- bases by definition (`MFSet.filteredColimit_faceIdx`).
    erw [h]
    rw [SpaceCocone.circleCell_map_apply, ← c.app_smul, (F.obj _).smul_map_faceIso]
    -- The map of `x` is that of `SpaceCocone.circleCell` at its representative, by definition.
    rfl

@[simp]
theorem filteredColimit_base :
    (filteredColimit F c hE).base = MFSet.filteredColimit (F ⋙ baseFunctor) :=
  (rfl)

@[simp]
theorem filteredColimit_space : (filteredColimit F c hE).space = E :=
  (rfl)

/-- The map of the filtered colimit at a class of indices is the map of its chosen
representative, followed by the map to `E`. -/
theorem filteredColimit_map_apply (x : (filteredColimit F c hE).base.ι)
    (n : (filteredColimit F c hE).base.cell x) :
    (filteredColimit F c hE).map x n =
      c.app _ ((F.obj _).map (MFSet.colimitRep (F ⋙ baseFunctor) x).2 n) :=
  (rfl)

/-- Collared bases pass to the filtered colimit over `E`. -/
theorem hasCollaredCells_filteredColimit_base (hF : ∀ j, (F.obj j).base.HasCollaredCells) :
    (filteredColimit F c hE).base.HasCollaredCells :=
  MFSet.hasCollaredCells_filteredColimit hF

variable (F) in
/-- The morphism from the term `F.obj j` to the filtered colimit over `E`: the map of spaces is
the map of the cocone of spaces, the morphism of bases is
`SymplecticGeometry.MFSet.filteredColimitι`, and the shift at an index is that of
`SymplecticGeometry.CircleMFSet.toColimitHom`. -/
@[expose]
def filteredColimitι (j : J) : F.obj j ⟶ filteredColimit F c hE where
  spaceMap := c.app j
  spaceMap_smul := c.app_smul j
  base := MFSet.filteredColimitι (F ⋙ baseFunctor) j
  shift i := CircleCell.Hom.shift (toColimitHom c i rfl)
  isPLMap_shift i := CircleCell.Hom.isPLMap_shift (toColimitHom c i rfl)
  smul_map i n := by
    have h := CircleCell.Hom.smul_map_baseIso (toColimitHom c i rfl) n
    rw [toColimitHom_baseIso] at h
    exact h

@[simp]
theorem filteredColimitι_spaceMap (j : J) :
    Hom.spaceMap (filteredColimitι F c hE j) = c.app j :=
  (rfl)

@[simp]
theorem filteredColimitι_base (j : J) :
    Hom.base (filteredColimitι F c hE j) = MFSet.filteredColimitι (F ⋙ baseFunctor) j :=
  (rfl)

/-- The morphisms to the filtered colimit over `E` commute with the morphisms of the diagram. -/
@[reassoc (attr := simp)]
theorem map_comp_filteredColimitι {j k : J} (f : j ⟶ k) :
    F.map f ≫ filteredColimitι F c hE k = filteredColimitι F c hE j :=
  hom_ext (ContinuousMap.ext (c.app_spaceMap f))
    (MFSet.map_comp_filteredColimitι (F ⋙ baseFunctor) f)

variable (F) in
/-- The cocone of a filtered diagram of circle MF-sets over its filtered colimit over `E`. -/
@[expose, simps]
def filteredColimitCocone : Limits.Cocone F where
  pt := filteredColimit F c hE
  ι.app j := filteredColimitι F c hE j
  ι.naturality j k f := by simp

/-- In a filtered diagram of circle MF-sets whose morphisms are injective on indices, the
morphisms into the filtered colimit over `E` are injective on indices. -/
theorem filteredColimitι_map_injective
    (hF : ∀ ⦃j k : J⦄ (f : j ⟶ k), Function.Injective (Hom.base (F.map f)).map) (j : J) :
    Function.Injective (Hom.base (filteredColimitι F c hE j)).map :=
  MFSet.filteredColimitι_map_injective hF j

/-- In a filtered diagram of circle MF-sets whose morphisms are injective on indices, let `φ` be a
morphism from a circle MF-set with finitely many indices to the filtered colimit over `E`. If the
maps `c.app j` are injective, and the map of spaces of `φ` lifts through each `c.app j` as
`q j`, then `φ` factors through the morphism from some term `F.obj j`, by a morphism whose map of
spaces is `q j`. -/
theorem exists_comp_filteredColimitι_eq
    (hF : ∀ ⦃j k : J⦄ (f : j ⟶ k), Function.Injective (Hom.base (F.map f)).map)
    (hc : ∀ j, Function.Injective (c.app j)) {X : CircleMFSet.{v}} [Finite X.base.ι]
    (φ : X ⟶ filteredColimit F c hE) (q : ∀ j, C(X.space, (F.obj j).space))
    (hq : ∀ j x, c.app j (q j x) = Hom.spaceMap φ x) :
    ∃ (j : J) (g : X ⟶ F.obj j), Hom.spaceMap g = q j ∧ g ≫ filteredColimitι F c hE j = φ := by
  obtain ⟨j, b, hb⟩ := MFSet.exists_comp_filteredColimitι_eq hF (Hom.base φ)
  obtain ⟨φs, hφs, φb, φh, hφh, hφm⟩ := φ
  subst hb
  refine ⟨j, ⟨q j, fun g x => hc j ?_, b,
    fun i y => φh i y - Hom.shift (filteredColimitι F c hE j) (b.map i) (b.iso i y),
    fun i => isPLMap_addCircle_sub.comp ((hφh i).prodMk
      ((Hom.isPLMap_shift (filteredColimitι F c hE j) _).comp (PLCell.Iso.isPLMap (b.iso i)))),
    fun i y => hc j ?_⟩,
    rfl, hom_ext (ContinuousMap.ext (hq j)) rfl⟩
  · rw [c.app_smul, hq, hq]
    exact hφs g x
  · have hι := Hom.smul_map (filteredColimitι F c hE j) (b.map i) (b.iso i y)
    -- The morphism of bases of `φ` is `b ≫ MFSet.filteredColimitι _ j`, whose image index and
    -- isomorphism of cells at `i` are those of `b` followed by those of the morphism of bases
    -- of `filteredColimitι F c hE j`, by `MFSet.comp_map` and `MFSet.comp_iso`.
    have hφ := hφm i y
    rw [MFSet.comp_iso] at hφ
    -- The composite in `MFSet.comp_iso` is stated with its target cell up to definitional
    -- equality, which `rw` does not see through.
    erw [CategoryTheory.comp_apply] at hφ
    rw [filteredColimitι_spaceMap] at hι
    rw [c.app_smul, hq, ← hφ, ← hι, smul_smul, ← AddCircle.toCircle_add, sub_add_cancel]
    -- The image index of `i` under `b ≫ _` is that under `b` followed by `_`, by `MFSet.comp_map`.
    rfl

section Sequence

variable {Y : ℕ → CircleMFSet.{v}} (f : ∀ n, Y n ⟶ Y (n + 1))

/-- In the diagram of a sequence of morphisms of circle MF-sets that are injective on indices,
every morphism is injective on indices. -/
theorem ofSequence_map_base_injective (hf : ∀ n, Function.Injective (Hom.base (f n)).map)
    ⦃m n : ℕ⦄ (g : m ⟶ n) : Function.Injective (Hom.base ((Functor.ofSequence f).map g)).map := by
  rw [Subsingleton.elim g (homOfLE (leOfHom g))]
  induction n, leOfHom g using Nat.le_induction with
  | base =>
    rw [Subsingleton.elim (homOfLE _) (𝟙 m), CategoryTheory.Functor.map_id, id_base]
    exact fun a b h => h
  | succ n hmn ih =>
    rw [← homOfLE_comp hmn (Nat.le_add_right n 1), CategoryTheory.Functor.map_comp,
      Functor.ofSequence_map_homOfLE_succ, comp_base]
    exact (hf n).comp (ih (homOfLE hmn))

/-- The cocone of spaces under the diagram of a sequence of morphisms `f n : Y n ⟶ Y (n + 1)` of
circle MF-sets given by continuous equivariant maps `p n` from the spaces of the terms to `E`
with `p (n + 1) ∘ (f n).spaceMap = p n`. -/
@[expose]
def SpaceCocone.ofSequence (p : ∀ n, C((Y n).space, E))
    (hp : ∀ n (g : Circle) (x : (Y n).space), p n (g • x) = g • p n x)
    (hpf : ∀ n x, p (n + 1) (Hom.spaceMap (f n) x) = p n x) :
    SpaceCocone (Functor.ofSequence f) E where
  app := p
  app_smul := hp
  app_spaceMap {m n} g x := by
    rw [Subsingleton.elim g (homOfLE (leOfHom g))]
    induction n, leOfHom g using Nat.le_induction with
    | base =>
      rw [Subsingleton.elim (homOfLE _) (𝟙 m), CategoryTheory.Functor.map_id, id_spaceMap,
        ContinuousMap.id_apply]
    | succ n hmn ih =>
      rw [← homOfLE_comp hmn (Nat.le_add_right n 1), CategoryTheory.Functor.map_comp,
        Functor.ofSequence_map_homOfLE_succ, comp_spaceMap, ContinuousMap.comp_apply, hpf]
      exact ih (homOfLE hmn)

omit [ContinuousSMul Circle E] in
@[simp]
theorem SpaceCocone.ofSequence_app (p : ∀ n, C((Y n).space, E))
    (hp : ∀ n (g : Circle) (x : (Y n).space), p n (g • x) = g • p n x)
    (hpf : ∀ n x, p (n + 1) (Hom.spaceMap (f n) x) = p n x) (n : ℕ) :
    (SpaceCocone.ofSequence f p hp hpf).app n = p n :=
  (rfl)

variable (c : SpaceCocone (Functor.ofSequence f) E)
  (hE : ∃ A : MapFiber.Atlas Circle (Quotient.mk (orbitRel Circle E)),
    letI := A.fiberBundle
    PrincipalBundle Circle (OrbitFiber Circle E))

/-- The morphism from the term `Y n` of a sequence of morphisms of circle MF-sets to the colimit
of the sequence over `E`: the morphism `SymplecticGeometry.CircleMFSet.filteredColimitι` at `n`,
with source `Y n`. -/
def ofSequenceι (n : ℕ) : Y n ⟶ filteredColimit (Functor.ofSequence f) c hE :=
  filteredColimitι (Functor.ofSequence f) c hE n

theorem ofSequenceι_def (n : ℕ) :
    ofSequenceι f c hE n = filteredColimitι (Functor.ofSequence f) c hE n :=
  (rfl)

/-- The morphism from `Y (n + 1)` to the colimit of a sequence over `E`, after `f n`, is the
morphism from `Y n`. -/
@[reassoc (attr := simp)]
theorem comp_ofSequenceι_succ (n : ℕ) :
    f n ≫ ofSequenceι f c hE (n + 1) = ofSequenceι f c hE n := by
  have h := map_comp_filteredColimitι c hE (homOfLE (Nat.le_add_right n 1))
  rwa [Functor.ofSequence_map_homOfLE_succ] at h

/-- For a sequence of morphisms of circle MF-sets that are injective on indices, the morphism from
each term to the colimit of the sequence over `E` is injective on indices. -/
theorem ofSequenceι_map_injective (hf : ∀ n, Function.Injective (Hom.base (f n)).map) (n : ℕ) :
    Function.Injective (Hom.base (ofSequenceι f c hE n)).map :=
  filteredColimitι_map_injective c hE (ofSequence_map_base_injective f hf) n

/-- For a sequence of morphisms of circle MF-sets that are injective on indices, let `φ` be a
morphism from a circle MF-set with finitely many indices to the colimit of the sequence over `E`.
If the maps `c.app n` are injective, and the map of spaces of `φ` lifts through each `c.app n` as
`q n`, then `φ` factors through the morphism from some term `Y n`, by a morphism whose map of
spaces is `q n`. -/
theorem exists_comp_ofSequenceι_eq (hf : ∀ n, Function.Injective (Hom.base (f n)).map)
    (hc : ∀ n, Function.Injective (c.app n)) {X : CircleMFSet.{v}} [Finite X.base.ι]
    (φ : X ⟶ filteredColimit (Functor.ofSequence f) c hE) (q : ∀ n, C(X.space, (Y n).space))
    (hq : ∀ n x, c.app n (q n x) = Hom.spaceMap φ x) :
    ∃ (n : ℕ) (g : X ⟶ Y n), Hom.spaceMap g = q n ∧ g ≫ ofSequenceι f c hE n = φ :=
  exists_comp_filteredColimitι_eq c hE (ofSequence_map_base_injective f hf) hc φ q hq

end Sequence

end CircleMFSet

end SymplecticGeometry

end
