/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.NormalIso
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Footprint.LeftSide
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Footprint.RightSide
import SymplecticGeometry.LinearAlgebra.Dimension.Constructions

/-!
# The boundary normal isomorphisms are compatible with the footprint maps

Let `o` be orientation data of a cell-like stratification `σ` of an implicit atlas with boundary
`𝒜` by `(S, ∂S)`, and `σ' = σ.boundaryStratification` the stratification of the boundary atlas
by the boundary faces. This file proves `Orientation.boundaryNormalIso_footprintMap`: the
isomorphisms `o.boundaryNormalIso I s`, with the lines `o_s`, satisfy the equation of the field
`normalIso_footprintMap` of `CellLikeStratification.Orientation` for `σ'` (Pardon,
Definition 6.1.6).

The proof rewrites the left side of the equation by
`Orientation.pullback_map_boundaryNormalIso_hom_comp_regStratumSliceNormalOrientationIso_hom`
(`CellLike/Boundary/Footprint/LeftSide.lean`) and its right side by
`Orientation.map_regLocusSliceInterNormalOrientationIso_hom_comp_pullback_map_boundaryNormalIso_hom`
(`CellLike/Boundary/Footprint/RightSide.lean`). Both are then the same composite of comparisons
around the pullback along the homeomorphism of the slice parts, of the two sides of
`o.normalIso_footprintMap h s`, times the signs `(-1)^(m_J)` and `(-1)^(m_I) · (-1)^(dim E_(J∖I))`
for `m_K = ∑ α ∈ K, dim E_α`. The field of `σ` identifies the composites, and the signs agree since
`m_J = m_I + dim E_(J∖I)` (`Module.finrank_pi_finset_eq_add_sdiff`). So the sign that
`Orientation.boundarySignIso` chose is the one the field asks for.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology TopCat SymplecticGeometry
  TensorProduct Set.Notation

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS}
  {k : Type u} [CommRing k]

namespace Orientation

variable (o : σ.Orientation k)

/-- **The boundary normal isomorphisms are compatible with the footprint maps.** For `I ⊆ J` and
a boundary face `s`, the isomorphisms `o.boundaryNormalIso I s` and `o.boundaryNormalIso J s`
satisfy the equation of the field `normalIso_footprintMap` of orientation data, for the
stratification `σ.boundaryStratification` of the boundary atlas and the line `o.line s` of `s`:
on the part of the slice `C'_IJ` in the closed stratum `Y'_J` of `s`, the pullback of
`o.boundaryNormalIso J s` followed by the slice comparison of the closed strata agrees with the
swap of the twists, the slice comparison of the regular loci of the boundary atlas and the
pullback along the footprint map of `o.boundaryNormalIso I s`. -/
theorem boundaryNormalIso_footprintMap {I J : Finset A} (h : I ⊆ J) (s : bdS) :
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic J s ↓∩
              𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic J s ↓∩
              𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)))).map
            (o.boundaryNormalIso J s).hom) ≫
      (σ.boundaryStratification.regStratumSliceNormalOrientationIso k h s).hom =
    (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.line s)) (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceInterNormalOrientationIso k h
          (σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s)).hom ≫
      (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceInterFootprint h
            (σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).inv.app
        _ ≫
      (Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceInterFootprint h
          (σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
        (o.boundaryNormalIso I s).hom := by
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace I
  rw [o.pullback_map_boundaryNormalIso_hom_comp_regStratumSliceNormalOrientationIso_hom h s,
    o.map_regLocusSliceInterNormalOrientationIso_hom_comp_pullback_map_boundaryNormalIso_hom h s,
    o.normalIso_footprintMap h s, Module.finrank_pi_finset_eq_add_sdiff h, pow_add]

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
