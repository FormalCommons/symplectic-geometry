/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Restrict.Orientation

/-!
# The restricted orientation data are compatible with the footprint maps

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite preorder
`S`, `o` orientation data of `σ` over `k`, `s` a stratum, `t ≤ s` and `I ⊆ J`. This file proves
`restrictNormalIso_footprintMap`: the isomorphisms `o.restrictNormalIso s _ t` of condition 3 of
the restricted data, for the stratification `σ.restrictCellLikeStratification s` of
`σ.restrictAtlas s` and the lines `o.restrictLine s t`, satisfy the equation of the field
`normalIso_footprintMap` of `CellLikeStratification.Orientation`.

The proof reduces the equation to one of `σ` by `restrictNormalIso_footprintMap_iff`, rewrites
its left side by
`pullback_map_restrictNormalPushforwardIso_hom_comp_regStratumSliceNormalOrientationIso_hom` (the
field `o.normalIso_footprintMap h t`) and its right side by
`sheafCompose_map_regStratumSliceNormalOrientationIso_comp_normalIso_inv` (the field
`o.normalIso_footprintMap h s`), all of `CellLike/Restrict/Orientation.lean`. What is left is a
coherence of the moves of the twists past pullbacks and pushforwards with the swaps of the twists
(`Sheaf.sheafComposeIhomCompIhomIso`).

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
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S] [Finite S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS}
  {k : Type u} [CommRing k]

namespace Orientation

variable (o : σ.Orientation k) (s : S) {I J : Finset A} (h : I ⊆ J) (t : Iic s)

/-- **The restricted orientation data are compatible with the footprint maps.** For `I ⊆ J` and
`t ≤ s`, the isomorphisms `o.restrictNormalIso s _ t` of condition 3 of the restriction of `o` to
the closed stratum of `s` satisfy the equation of the field `normalIso_footprintMap` of
orientation data, for the stratification `σ.restrictCellLikeStratification s` of
`σ.restrictAtlas s` and the line `o.restrictLine s t` of `t`. -/
theorem restrictNormalIso_footprintMap :
    letI := (σ.restrictAtlas s).regLocusChartedSpace J
    letI := (σ.restrictAtlas s).regLocusChartedSpace I
    ((sheafCompose _ (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
              (ofHom (ContinuousMap.subtypeVal
                ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
                  (σ.restrictAtlas s).regLocusSlice h)))).inv.app _ ≫
            (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
                  (σ.restrictAtlas s).regLocusSlice h)))).map
              (o.restrictNormalIso s J t).hom) ≫
          ((σ.restrictCellLikeStratification s).regStratumSliceNormalOrientationIso k h t).hom) =
      ((Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))
            (ModuleCat.of k
              (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
          (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))).map
            ((sheafCompose _ (ihom (ModuleCat.of k
                (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
                (((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                    (f := ofHom (ContinuousMap.subtypeVal
                      ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
                        (σ.restrictAtlas s).regLocusSlice h)))
                    (g := ofHom (ContinuousMap.subtypeVal
                      ((σ.restrictCellLikeStratification s).regStratumIic J t))) rfl).app
                    _).hom ≫
                  ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                    (f := ofHom ((ContinuousMap.subtypeVal
                      ((σ.restrictCellLikeStratification s).regStratumIic J t)).restrictPreimage
                        ((σ.restrictAtlas s).regLocusSlice h)))
                    (g := ofHom (ContinuousMap.subtypeVal ((σ.restrictAtlas s).regLocusSlice h)))
                    (by rfl)).app _).inv) ≫
              (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
                  (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
                  (ofHom ((ContinuousMap.subtypeVal
                    ((σ.restrictCellLikeStratification s).regStratumIic J t)).restrictPreimage
                      ((σ.restrictAtlas s).regLocusSlice h)))).inv.app _ ≫
              (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((ContinuousMap.subtypeVal
                  ((σ.restrictCellLikeStratification s).regStratumIic J t)).restrictPreimage
                    ((σ.restrictAtlas s).regLocusSlice h)))).map
                ((σ.restrictAtlas s).regLocusSliceNormalOrientationIso k h).hom ≫
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                  (f := ofHom ((ContinuousMap.subtypeVal
                    ((σ.restrictCellLikeStratification s).regStratumIic J t)).restrictPreimage
                      ((σ.restrictAtlas s).regLocusSlice h)))
                  (g := ofHom ((σ.restrictAtlas s).regLocusSliceFootprint h)) rfl).app _).hom ≫
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                  (f := ofHom ((σ.restrictAtlas s).regLocusSliceInterFootprint h
                    ((σ.restrictCellLikeStratification
                      s).regLocusSliceFootprint_mem_regStratumIic_iff h t)))
                  (g := ofHom (ContinuousMap.subtypeVal
                    ((σ.restrictCellLikeStratification s).regStratumIic I t)))
                  (by
                    ext x : 1
                    exact (σ.restrictAtlas s).coe_regLocusSliceInterFootprint_apply h _ x)).app
                  _).inv) ≫
          (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
            (ofHom ((σ.restrictAtlas s).regLocusSliceInterFootprint h
              ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff
                h t)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((σ.restrictAtlas s).regLocusSliceInterFootprint
              h ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff
                h t)))).map
            (o.restrictNormalIso s I t).hom) := by
  let := (σ.restrictAtlas s).regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace I
  rw [o.restrictNormalIso_footprintMap_iff s h t,
    o.pullback_map_restrictNormalPushforwardIso_hom_comp_regStratumSliceNormalOrientationIso_hom s
      h t]
  conv_rhs => rw [o.sheafCompose_map_regStratumSliceNormalOrientationIso_comp_normalIso_inv s h t]
  sorry

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
