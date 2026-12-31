/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.AbsoluteDiagram
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Basic
public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Absolute
public import Mathlib.Data.Finset.Interval

/-!
# The absolute virtual complex as a mapping cone

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` and `B` a finite set of
indices, with `m_B = dim E_B`. Tau Ceti defines the absolute virtual complex
`TauCeti.ImplicitAtlasWithBoundary.absoluteVirtualComplex` as the flag total of the interval
diagram of the absolute partial complexes, each the mapping cone of the inclusion of the boundary
chains into the relative partial complex (Pardon, Definitions 4.2.5 and 4.2.6). This file shows
that taking the mapping cone commutes with the flag total: the absolute virtual complex is the
mapping cone of the map of flag totals induced by the inclusion of the boundary chains, from the
flag total of the boundary partial complexes to the relative virtual complex
`TauCeti.ImplicitAtlas.Core.virtualComplex`.

## Main definitions

* `TauCeti.ImplicitAtlasWithBoundary.absoluteVirtualComplexIsoMappingCone`: the isomorphism of
  K-presheaves of the absolute virtual complex with the pointwise mapping cone of
  the map of flag totals induced by the inclusion of the boundary chains
  `boundaryPartialComplexDiagramInclusion`.

## Main results

* `virtualComplexToAbsolute_comp_absoluteVirtualComplexIsoMappingCone_hom`: under this
  isomorphism, Tau Ceti's restriction `virtualComplexToAbsolute` from the relative to the absolute
  virtual complex is the inclusion `mappingCone.inr` of the relative virtual complex into the cone.

The isomorphism is the isomorphism of flag totals `TopCat.KPresheaf.intervalDiagramTotalMapIso`
induced by the identification of Tau Ceti's absolute diagram with the cone diagram
(`absolutePartialVirtualDiagramIsoMappingCone`), followed by the commutation of flag totals with
mapping cones, `TopCat.KPresheaf.intervalDiagramTotalMappingConeIso`, which rests on Tau Ceti's
`HomologicalComplex₂.totalMappingConeIso`. The bound `≤ d + m_B` on the degrees of the values that
the latter needs comes from the instances
`TauCeti.ImplicitAtlasWithBoundary.isStrictlyLE_boundaryPartialComplexDiagram_obj_obj` of
`SymplecticGeometry.Topology.ImplicitAtlas.Boundary.AbsoluteDiagram` and
`TauCeti.ImplicitAtlas.Core.isStrictlyLE_partialVirtualDiagram_obj_obj` of
`SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Basic`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. **20** (2016), Definitions 4.2.5 and
  4.2.6.
-/

public section

noncomputable section

open CategoryTheory Module TopCat.KPresheaf

universe u

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X]
  (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (B : Finset A)

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core

variable {bd : Set X} {d : ℤ} (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- Tau Ceti's restriction `virtualComplexToAbsolute` from the relative to the absolute virtual
complex is the map of flag totals induced by the map of interval diagrams
`partialVirtualDiagramToAbsolute`. -/
theorem virtualComplexToAbsolute_eq_intervalDiagramTotalMap :
    𝒜.virtualComplexToAbsolute k hΓ B =
      intervalDiagramTotalMap (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
        (𝒜.partialVirtualDiagramToAbsolute k hΓ B) := by
  ext K : 2
  rw [virtualComplexToAbsolute_app, intervalDiagramTotalMap_app]

/-- **The absolute virtual complex is a mapping cone.** The absolute virtual complex
`C_vir(−; B)` of an implicit atlas with boundary is isomorphic, as a K-presheaf of cochain
complexes, to the pointwise mapping cone of the boundary chain map on flag totals: the map of
flag totals, formed at `d + m_B`, induced by the inclusion of the boundary chains
`boundaryPartialComplexDiagramInclusion`, from the flag total of the boundary partial complexes
to the relative virtual complex `C_vir(− rel ∂; B)`. It is the map of flag totals of
`absolutePartialVirtualDiagramIsoMappingCone`, followed by `intervalDiagramTotalMappingConeIso`
(`absoluteVirtualComplexIsoMappingCone_hom`). -/
def absoluteVirtualComplexIsoMappingCone :
    𝒜.absoluteVirtualComplex k hΓ B ≅
      NatTrans.mappingConeFunctor (intervalDiagramTotalMap (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
        (𝒜.boundaryPartialComplexDiagramInclusion k hΓ B)) :=
  intervalDiagramTotalMapIso _ (𝒜.absolutePartialVirtualDiagramIsoMappingCone k hΓ B) ≪≫
    intervalDiagramTotalMappingConeIso _ _

/-- The isomorphism `absoluteVirtualComplexIsoMappingCone` is the map of flag totals induced by
`absolutePartialVirtualDiagramIsoMappingCone`, followed by the commutation of flag totals with
mapping cones `intervalDiagramTotalMappingConeIso`. -/
theorem absoluteVirtualComplexIsoMappingCone_hom :
    (𝒜.absoluteVirtualComplexIsoMappingCone k hΓ B).hom =
      intervalDiagramTotalMap (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
          (𝒜.absolutePartialVirtualDiagramIsoMappingCone k hΓ B).hom ≫
        (intervalDiagramTotalMappingConeIso _ _).hom :=
  (Iso.trans_hom _ _).trans (congrArg (· ≫ _) (intervalDiagramTotalMapIso_hom _ _))

-- Only the `_assoc` form is `@[simp]`: the type of the right-hand side agrees with the type of
-- the equation only after unfolding definitions, not reducibly, so rewriting with this form
-- leaves a goal `a = a` that simp does not close.
/-- **The restriction to the absolute complex is the inclusion into the cone.** Under
`absoluteVirtualComplexIsoMappingCone`, Tau Ceti's restriction `virtualComplexToAbsolute` from the
relative to the absolute virtual complex is the inclusion `mappingCone.inr` of the relative virtual
complex into the mapping cone of the boundary chain map on flag totals, on every compact set. -/
@[reassoc]
theorem virtualComplexToAbsolute_comp_absoluteVirtualComplexIsoMappingCone_hom :
    𝒜.virtualComplexToAbsolute k hΓ B ≫ (𝒜.absoluteVirtualComplexIsoMappingCone k hΓ B).hom =
      NatTrans.mappingConeInr
        (intervalDiagramTotalMap (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
          (𝒜.boundaryPartialComplexDiagramInclusion k hΓ B)) := by
  have h := intervalDiagramTotalMap_comp_assoc (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
    (𝒜.partialVirtualDiagramToAbsolute k hΓ B)
    (𝒜.absolutePartialVirtualDiagramIsoMappingCone k hΓ B).hom
    (intervalDiagramTotalMappingConeIso _ _).hom
  rw [partialVirtualDiagramToAbsolute_comp_absolutePartialVirtualDiagramIsoMappingCone_hom,
    intervalDiagramTotalMap_inr_comp_intervalDiagramTotalMappingConeIso_hom] at h
  rw [absoluteVirtualComplexIsoMappingCone_hom, virtualComplexToAbsolute_eq_intervalDiagramTotalMap]
  -- The middle object is written `absoluteVirtualComplex` on the left and as the flag total of
  -- `absolutePartialVirtualDiagram` in `h`, which it is by definition.
  exact h.symm

attribute [simp] virtualComplexToAbsolute_comp_absoluteVirtualComplexIsoMappingCone_hom_assoc

end TauCeti.ImplicitAtlasWithBoundary

end
