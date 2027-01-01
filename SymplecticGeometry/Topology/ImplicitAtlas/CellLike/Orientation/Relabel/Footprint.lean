/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Relabel.NormalIso
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation.Relabel
import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.InterRelabel

/-!
# The relabelled isomorphisms of condition 3 are compatible with the footprint maps

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` indexed by `A`, `o`
orientation data of `σ` over `k`, `f : A' ↪ A` an embedding whose footprints cover `X`, and
`σ.relabel f hf` the relabelled stratification of `𝒜.relabel f hf`. This file proves
`normalIso_footprintMap_relabelNormalIso`: for `I ⊆ J` in `A'` and a stratum `s`, the
isomorphisms `o.relabelNormalIso f hf I s` and `o.relabelNormalIso f hf J s` satisfy the equation
of the field `normalIso_footprintMap` of orientation data of `σ.relabel f hf`, with the line
`o.line s`.

The proof transports the field `o.normalIso_footprintMap` at `f I ⊆ f J` along the homeomorphism
`regLocusSliceInterRelabelHomeomorph` of the slices, with the comparisons of the slice
isomorphisms under relabelling:
`pullback_map_regStratumSliceNormalOrientationIso_hom_comp_relabelRegStratumIicOrientationSheafIso`
for the closed strata and
`pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_regLocusRelabelOrientationIso` for
the regular loci. It follows the proof of `Orientation.restrictNormalIso_footprintMap`
(`CellLike/Restrict/NormalIsoFootprint.lean`) for the restriction to a closed stratum.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §5.2 (subatlases)
  and §6.1 (Definition 6.1.6).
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
  {k : Type u} [CommRing k] {A' : Type u} [DecidableEq A'] (f : A' ↪ A)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)

namespace Orientation

variable (o : σ.Orientation k) {I J : Finset A'} (h : I ⊆ J) (s : S)

/-- **The relabelled isomorphisms of condition 3 are compatible with the footprint maps.** For
`I ⊆ J` in `A'` and a stratum `s`, the isomorphisms `o.relabelNormalIso f hf J s` and
`o.relabelNormalIso f hf I s` satisfy the equation of the field `normalIso_footprintMap` of
orientation data of `σ.relabel f hf`, with the line `o.line s` of `s`. -/
theorem normalIso_footprintMap_relabelNormalIso :
    letI := (𝒜.relabel f hf).regLocusChartedSpace J
    letI := (𝒜.relabel f hf).regLocusChartedSpace I
    (sheafCompose _ 𝕆[k, fun α ↦ E (f α)] I J).map
        ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (ofHom (ContinuousMap.subtypeVal
              ((σ.relabel f hf).regStratumIic J s ↓∩ (𝒜.relabel f hf).regLocusSlice h)))).inv.app
            _ ≫
          (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal
              ((σ.relabel f hf).regStratumIic J s ↓∩ (𝒜.relabel f hf).regLocusSlice h)))).map
            (o.relabelNormalIso f hf J s).hom) ≫
      ((σ.relabel f hf).regStratumSliceNormalOrientationIso k h s).hom =
    (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.line s)) (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A')) → E (f α))))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
        ((𝒜.relabel f hf).regLocusSliceInterNormalOrientationIso k h
          ((σ.relabel f hf).regLocusSliceFootprint_mem_regStratumIic_iff h s)).hom ≫
      (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (ofHom ((𝒜.relabel f hf).regLocusSliceInterFootprint h
              ((σ.relabel f hf).regLocusSliceFootprint_mem_regStratumIic_iff h s)))).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((𝒜.relabel f hf).regLocusSliceInterFootprint h
          ((σ.relabel f hf).regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
        (o.relabelNormalIso f hf I s).hom := by
  sorry

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
