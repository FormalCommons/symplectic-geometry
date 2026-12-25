/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.KSheaf.IntervalDiagram.MappingCone
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute
import SymplecticGeometry.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# The absolute partial diagram as the cone diagram of the boundary chains

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` and `B` a finite set of
indices. Tau Ceti builds, for each interval `I ⊆ J ⊆ B`, the K-presheaf
`𝒜.boundaryPartialComplex k I hJB` of invariant chains on the physical boundary of the deformation
space, its inclusion `boundaryPartialComplexInclusion` into the partial virtual complex, and the
weighted interval arrows `boundaryPartialComplexArrow`; the absolute partial complexes are the
pointwise mapping cones of the inclusions, and form the interval diagram
`𝒜.absolutePartialVirtualDiagram k hΓ B` (Pardon, Definitions 4.2.5 and 4.2.6). Tau Ceti does not
package the boundary complexes themselves as an interval diagram.

This file does so, and identifies Tau Ceti's absolute diagram with the cone diagram of the
library, `TopCat.KPresheaf.intervalDiagramMappingCone`, of the resulting map of interval diagrams.

## Main definitions

* `TauCeti.ImplicitAtlasWithBoundary.boundaryPartialComplexDiagram`: the interval diagram on the
  subsets of `B` of the boundary partial complexes and their weighted interval arrows.
* `TauCeti.ImplicitAtlasWithBoundary.boundaryPartialComplexDiagramInclusion`: the map of interval
  diagrams from it to the partial virtual diagram `𝒜.partialVirtualDiagram k hΓ d B`, given on
  each interval by the inclusion of the boundary chains.
* `TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualDiagramIsoMappingCone`: the
  isomorphism, with identity components, of the absolute partial diagram with the cone diagram
  of that map.

## Main results

* `partialVirtualDiagramToAbsolute_comp_absolutePartialVirtualDiagramIsoMappingCone_hom`:
  under this isomorphism, Tau Ceti's restriction `partialVirtualDiagramToAbsolute` from the
  relative to the absolute partial complexes is the inclusion `intervalDiagramMappingConeInr` of
  the target diagram into the cone diagram.

The instances `TauCeti.ImplicitAtlas.Core.isStrictlyLE_partialVirtualDiagram_obj_obj` and
`TauCeti.ImplicitAtlasWithBoundary.isStrictlyLE_boundaryPartialComplexDiagram_obj_obj` bound the
cochain degrees of the values of the partial virtual diagram and of the boundary diagram by
`d + m_B`, where `m_B = dim E_B`, so that their flag totals can be formed at `d + m_B`. The
instance `TauCeti.ImplicitAtlasWithBoundary.isStrictlyLE_absolutePartialVirtualDiagram_obj_obj`
gives the same bound for the values of Tau Ceti's absolute partial diagram, the mapping cones of
the inclusions of the boundary complexes into the partial virtual complexes.

The components of the isomorphism are identities, since the values of the two diagrams agree by
definition and their arrows are the maps of mapping cones `CochainComplex.mappingCone.map` of the
same squares on every compact set.

The diagram `boundaryPartialComplexDiagram` and the map `boundaryPartialComplexDiagramInclusion`
are built as Tau Ceti builds `TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualDiagram` and
`TauCeti.ImplicitAtlasWithBoundary.partialVirtualDiagramToAbsolute`, from the boundary complexes
and their arrows in place of the absolute ones.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. **20** (2016), Definitions 4.2.5 and
  4.2.6.
-/

public section

noncomputable section

open CategoryTheory

universe u

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X]

namespace TauCeti.ImplicitAtlas.Core

variable (𝒜 : ImplicitAtlas.Core Γ E ρ T act X) (k : Type u) [CommRing k]
  (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ) (B : Finset A)

/-- The partial virtual complexes of `B` in virtual dimension `d` are concentrated in the cochain
degrees `≤ d + m_B`, as complexes of invariant chains. -/
instance isStrictlyLE_partialVirtualDiagram_obj_obj
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) :
    (((𝒜.partialVirtualDiagram k hΓ d B).obj x).obj K).IsStrictlyLE
      (d + ∑ α ∈ B, (Module.finrank ℝ (E α) : ℤ)) := by
  rw [partialVirtualDiagram_obj, partialVirtualComplex, Functor.comp_obj]
  exact isStrictlySupported_invariantChainsFunctor_obj k B _ _

end TauCeti.ImplicitAtlas.Core

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core

variable {bd : Set X} {d : ℤ} (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)
  (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (B : Finset A)

/-! ### The interval diagram of the boundary partial complexes -/

-- The body is exposed so that the values are definitionally the boundary partial complexes, as
-- for Tau Ceti's `absolutePartialVirtualDiagram`: the statement of
-- `boundaryPartialComplexDiagramInclusion_app`, a map out of these values, typechecks only then.
/-- **The interval diagram of boundary partial complexes** of a finite set `B` of indices: the
boundary partial complex `N'_IJ` on each interval `I ⊆ J` of subsets of `B`, and the interval arrow
`N'_IJ ⟶ N'_I'J'`, weighted by `|Γ_(J ∖ J')|⁻¹`, on each inclusion of intervals
`I ⊆ I' ⊆ J' ⊆ J`. -/
@[expose]
def boundaryPartialComplexDiagram :
    IntervalDiagram (Set.Iic B)
      (TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X)) where
  obj x := 𝒜.boundaryPartialComplex k x.unop.fst.val x.unop.snd.property
  map {x y} f := 𝒜.boundaryPartialComplexArrow k hΓ
    (NonemptyInterval.le_def.1 (leOfHom f.unop)).1 y.unop.fst_le_snd
    (NonemptyInterval.le_def.1 (leOfHom f.unop)).2 x.unop.snd.property
  map_id _ := boundaryPartialComplexArrow_self hΓ _ _
  map_comp _ _ :=
    (boundaryPartialComplexArrow_comp_boundaryPartialComplexArrow hΓ _ _ _ _ _ _ _).symm

/-- The value of the interval diagram of boundary partial complexes on an interval `I ⊆ J` of
subsets of `B` is the boundary partial complex `N'_IJ`. -/
@[simp]
theorem boundaryPartialComplexDiagram_obj (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    (𝒜.boundaryPartialComplexDiagram k hΓ B).obj x =
      𝒜.boundaryPartialComplex k x.unop.fst.val x.unop.snd.property :=
  (rfl)

/-- The boundary partial complexes of `B` are concentrated in the cochain degrees `≤ d + m_B`,
as complexes of invariant chains. -/
instance isStrictlyLE_boundaryPartialComplexDiagram_obj_obj
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) :
    (((𝒜.boundaryPartialComplexDiagram k hΓ B).obj x).obj K).IsStrictlyLE
      (d + ∑ α ∈ B, (Module.finrank ℝ (E α) : ℤ)) := by
  rw [boundaryPartialComplexDiagram_obj, boundaryPartialComplex_def, Functor.comp_obj]
  exact isStrictlySupported_invariantChainsFunctor_obj k B _ _

/-- The absolute partial complexes of `B` are concentrated in the cochain degrees `≤ d + m_B`:
they are the mapping cones of the inclusions of the boundary partial complexes into the partial
virtual complexes, and both of these are concentrated in those degrees. -/
instance isStrictlyLE_absolutePartialVirtualDiagram_obj_obj
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) :
    (((𝒜.absolutePartialVirtualDiagram k hΓ B).obj x).obj K).IsStrictlyLE
      (d + ∑ α ∈ B, (Module.finrank ℝ (E α) : ℤ)) :=
  NatTrans.isStrictlyLE_mappingConeFunctor_obj
    (F := (𝒜.boundaryPartialComplexDiagram k hΓ B).obj x)
    (G := (𝒜.partialVirtualDiagram k hΓ d B).obj x) _ _

/-- The arrows of the interval diagram of boundary partial complexes are the weighted interval
arrows `boundaryPartialComplexArrow`. -/
theorem boundaryPartialComplexDiagram_map {x y : (NonemptyInterval (Set.Iic B))ᵒᵖ} (f : x ⟶ y) :
    (𝒜.boundaryPartialComplexDiagram k hΓ B).map f =
      𝒜.boundaryPartialComplexArrow k hΓ (NonemptyInterval.le_def.1 (leOfHom f.unop)).1
        y.unop.fst_le_snd (NonemptyInterval.le_def.1 (leOfHom f.unop)).2 x.unop.snd.property :=
  (rfl)

-- The body is exposed so that the cone diagram of this map has, by definition, the absolute
-- partial complexes as values (`absolutePartialVirtualDiagramIsoMappingCone`).
/-- **The inclusion of the boundary chains as a map of interval diagrams**: on each interval
`I ⊆ J` of subsets of `B`, the inclusion `i_* : N'_IJ ⟶ R_IJ` of the boundary partial complex in
the partial virtual complex, which commutes with the weighted interval arrows
(`boundaryPartialComplexInclusion_comp_partialVirtualComplexArrow`). -/
@[expose]
def boundaryPartialComplexDiagramInclusion :
    𝒜.boundaryPartialComplexDiagram k hΓ B ⟶ 𝒜.partialVirtualDiagram k hΓ d B where
  app x := 𝒜.boundaryPartialComplexInclusion k x.unop.fst.val x.unop.snd.property
  naturality _ _ _ :=
    (boundaryPartialComplexInclusion_comp_partialVirtualComplexArrow hΓ _ _ _ _).symm

-- Not `@[simp]`: `simp` would rewrite this component inside a composite that stays typed at
-- the objects before unfolding, where `Category.id_comp`, `Category.comp_id` and
-- `NatTrans.naturality` then no longer apply.
/-- The component of the inclusion of the boundary chains, as a map of interval diagrams, at an
interval `I ⊆ J` is the inclusion `i_* : N'_IJ ⟶ R_IJ`. -/
theorem boundaryPartialComplexDiagramInclusion_app (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    Eq (α := 𝒜.boundaryPartialComplex k x.unop.fst.val x.unop.snd.property ⟶
        𝒜.partialVirtualComplex k d x.unop.fst.val x.unop.snd.property)
      ((𝒜.boundaryPartialComplexDiagramInclusion k hΓ B).app x)
      (𝒜.boundaryPartialComplexInclusion k x.unop.fst.val x.unop.snd.property) :=
  (rfl)

/-! ### The absolute partial diagram as a cone diagram -/

/-- **The absolute partial diagram is the cone diagram of the boundary chains.** Tau Ceti's
interval diagram of absolute partial complexes `𝒜.absolutePartialVirtualDiagram k hΓ B` is
isomorphic to the interval diagram `TopCat.KPresheaf.intervalDiagramMappingCone` of pointwise
mapping cones of the inclusion of the boundary chains
`𝒜.boundaryPartialComplexDiagramInclusion k hΓ B`, by the identity on each interval
(`absolutePartialVirtualDiagramIsoMappingCone_hom_app`): the values of the two diagrams are the
same mapping cones, and on each compact set both arrows are the map of mapping cones of the same
square. -/
def absolutePartialVirtualDiagramIsoMappingCone :
    𝒜.absolutePartialVirtualDiagram k hΓ B ≅
      TopCat.KPresheaf.intervalDiagramMappingCone
        (𝒜.boundaryPartialComplexDiagramInclusion k hΓ B) :=
  -- The values agree by definition (`absolutePartialVirtualComplex`,
  -- `intervalDiagramMappingCone`, `boundaryPartialComplexDiagramInclusion`).
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {x y} f ↦ by
    have h : (𝒜.absolutePartialVirtualDiagram k hΓ B).map f =
        (TopCat.KPresheaf.intervalDiagramMappingCone
          (𝒜.boundaryPartialComplexDiagramInclusion k hΓ B)).map f := by
      ext K : 2
      rw [absolutePartialVirtualDiagram_map, absolutePartialVirtualComplexArrow_app,
        TopCat.KPresheaf.intervalDiagramMappingCone_map, NatTrans.mappingConeFunctorMap_app]
      -- The arrows of the source and target of the inclusion of the boundary chains are, by
      -- `boundaryPartialComplexDiagram_map` and `partialVirtualDiagram_map`, the weighted
      -- interval arrows on the left; `rw` cannot use these lemmas, since the proof of
      -- commutativity that `mappingCone.map` takes depends on them.
      rfl
    -- The identities are those of the values of the two diagrams, which are the same.
    exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)

-- Not `@[simp]`: `simp` would rewrite this component inside a composite that stays typed at
-- the objects before unfolding, where `Iso.hom_inv_id_app`, `Category.id_comp` and
-- `Category.comp_id` then no longer apply, so `simp` would stop cancelling it against the
-- component of the inverse.
/-- The component of `absolutePartialVirtualDiagramIsoMappingCone` at every interval is the
identity of the absolute partial complex. -/
theorem absolutePartialVirtualDiagramIsoMappingCone_hom_app
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    Eq (α := (𝒜.absolutePartialVirtualDiagram k hΓ B).obj x ⟶
        (𝒜.absolutePartialVirtualDiagram k hΓ B).obj x)
      ((𝒜.absolutePartialVirtualDiagramIsoMappingCone k hΓ B).hom.app x) (𝟙 _) :=
  (rfl)

-- Not `@[simp]`: `simp` would rewrite this component inside a composite that stays typed at
-- the objects before unfolding, where `Iso.hom_inv_id_app`, `Category.id_comp` and
-- `Category.comp_id` then no longer apply, so `simp` would stop cancelling it against the
-- component of the inverse.
/-- The inverse of `absolutePartialVirtualDiagramIsoMappingCone` at every interval is the
identity of the absolute partial complex. -/
theorem absolutePartialVirtualDiagramIsoMappingCone_inv_app
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    Eq (α := (TopCat.KPresheaf.intervalDiagramMappingCone
          (𝒜.boundaryPartialComplexDiagramInclusion k hΓ B)).obj x ⟶
        (TopCat.KPresheaf.intervalDiagramMappingCone
          (𝒜.boundaryPartialComplexDiagramInclusion k hΓ B)).obj x)
      ((𝒜.absolutePartialVirtualDiagramIsoMappingCone k hΓ B).inv.app x) (𝟙 _) :=
  (rfl)

/-- **The restriction to the absolute partial complexes is the inclusion into the cone
diagram.** Under `absolutePartialVirtualDiagramIsoMappingCone`, Tau Ceti's map of interval
diagrams `partialVirtualDiagramToAbsolute` from the relative to the absolute partial complexes is
the inclusion `TopCat.KPresheaf.intervalDiagramMappingConeInr` of the partial virtual diagram into
the cone diagram of the inclusion of the boundary chains: on each interval and compact set, both
are `CochainComplex.mappingCone.inr` of the inclusion of the boundary chains. -/
@[reassoc (attr := simp)]
theorem partialVirtualDiagramToAbsolute_comp_absolutePartialVirtualDiagramIsoMappingCone_hom :
    𝒜.partialVirtualDiagramToAbsolute k hΓ B ≫
        (𝒜.absolutePartialVirtualDiagramIsoMappingCone k hΓ B).hom =
      TopCat.KPresheaf.intervalDiagramMappingConeInr
        (𝒜.boundaryPartialComplexDiagramInclusion k hΓ B) := by
  ext x : 2
  have h : (𝒜.partialVirtualDiagramToAbsolute k hΓ B).app x =
      (TopCat.KPresheaf.intervalDiagramMappingConeInr
        (𝒜.boundaryPartialComplexDiagramInclusion k hΓ B)).app x := by
    ext K : 2
    rw [partialVirtualDiagramToAbsolute_app, partialVirtualComplexToAbsolute_app,
      TopCat.KPresheaf.intervalDiagramMappingConeInr_app_app]
    -- The component at `x` of the inclusion of the boundary chains is
    -- `boundaryPartialComplexInclusion` (`boundaryPartialComplexDiagramInclusion_app`); `rw`
    -- cannot use this lemma, since the type of `mappingCone.inr` depends on it.
    rfl
  rw [NatTrans.comp_app, absolutePartialVirtualDiagramIsoMappingCone_hom_app]
  -- The identity is that of the absolute partial complex, the value of the cone diagram.
  exact (Category.comp_id _).trans h

end TauCeti.ImplicitAtlasWithBoundary

end
