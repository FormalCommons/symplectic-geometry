/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Slice.Sign
import SymplecticGeometry.CategoryTheory.Monoidal.Closed.Preadditive
import SymplecticGeometry.Topology.Sheaves.Pullback.Ihom.Swap
import TauCeti.Algebra.Ring.NegOnePow

/-!
# The slice comparison of the boundary atlas after the swap of the twists

Let `o` be orientation data of a cell-like stratification `σ` of an implicit atlas with boundary
`𝒜` by `(S, ∂S)`, `𝒜'` the boundary atlas, `σ' = σ.boundaryStratification`, `I ⊆ J` and `s` a
boundary face. Write `L = k ⊗ o_s`, `Λ = k ⊗ o(E_(J∖I))`, `r = dim E_(J∖I)`,
`D' = Y'_J ↓∩ C'` and `D = Y_J^s ↓∩ C` for the slices of the closed strata of `s` of `σ'` and of
`σ`, and `φ = boundaryRegStratumSliceHomeomorph h s : D' ≃ₜ D`, as in
`CellLike/Boundary/Slice/Sign.lean`.

The right side of the footprint compatibility of the normal isomorphisms of the boundary
orientation data starts with the swap `Hom(Λ, Hom(L, -)) ≅ Hom(L, Hom(Λ, -))` of the twists,
followed by the twist by `L` of the slice comparison `regLocusSliceInterNormalOrientationIso` of
`𝒜'` on `D'`. The theorem of this file, in the namespace `Orientation`,
`sheafComposeIhomCompIhomIso_hom_app_comp_map_boundaryAtlas_regLocusSliceInterNormalOrientationIso`,
writes that composite through the first two steps of the right side of
`o.normalIso_footprintMap h s`, the swap and the twist by `L` of the slice comparison of `𝒜` on
`D`, pulled back along `φ`: it is `(-1) ^ r` times the composite of

* inside both twists, the inverse of the identifications of the `J` side of
  `pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryIso`
  (the squares of the inclusions and the pullback of `regLocusOrientationSheafBoundaryIso k J`);
* the moves of both twists into the pullback along `φ`;
* `φ^*` of the swap and of the twist by `L` of the slice comparison of `𝒜` on `D`;
* the move of the twist by `L` out of the pullback along `φ`;
* inside the twist by `L`, the identifications of the `I` side of that lemma (the footprint
  square, the square of the inclusions, and the pullback of
  `regLocusOrientationSheafBoundaryIso k I`).

The proof puts the sign of that lemma on the slice comparison of `𝒜'`, writes that comparison as
`Hom(Λ, -)` of a section, followed by the move of the twist by `Λ` back inside the pullback along
`φ` and the remaining steps, and moves the swap past the pullback along `φ` by
`TopCat.Sheaf.sheafComposeIhomCompIhomIso_hom_app_comp_map_comp_pullback_map`
(`Sheaves/Pullback/Ihom/Swap.lean`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

noncomputable section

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

/-- **The slice comparison of the boundary atlas after the swap of the twists.**
Let `I ⊆ J`, `s` a boundary face, `L = k ⊗ o_s`, `Λ = k ⊗ o(E_(J∖I))`, `r = dim E_(J∖I)`, and use
the notation of the module docstring. On `D' = Y'_J ↓∩ C'`, the swap
`Hom(Λ, Hom(L, -)) ≅ Hom(L, Hom(Λ, -))` followed by the twist by `L` of the forward map of
`regLocusSliceInterNormalOrientationIso` of the boundary atlas is `(-1) ^ r` times the composite
of

* inside the twists by `Λ` and `L`: the inverse of the pullback of
  `regLocusOrientationSheafBoundaryIso k J` and of the identifications of the squares
  `ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion` and
  `ofHom_subtypeVal_comp_boundaryRegStratumIicHomeomorph`;
* the moves of the twists by `L` and then by `Λ` into the pullback along `φ`;
* `φ^*` of the swap followed by the twist by `L` of the forward map of
  `regLocusSliceInterNormalOrientationIso` of `𝒜` on `D = Y_J^s ↓∩ C`;
* the move of the twist by `L` out of the pullback along `φ`;
* inside the twist by `L`: the identifications of the squares
  `ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph` and
  `ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion`, and the pullback of
  `regLocusOrientationSheafBoundaryIso k I`. -/
@[reassoc]
theorem
  sheafComposeIhomCompIhomIso_hom_app_comp_map_boundaryAtlas_regLocusSliceInterNormalOrientationIso
    {I J : Finset A} (h : I ⊆ J) (s : bdS) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
    (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.line s)) (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceInterNormalOrientationIso k h
          (σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s)).hom =
    (-1 : ℤ) ^ Module.finrank ℝ ((α : (J \ I : Finset A)) → E α) •
      ((sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
            ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                (σ.boundaryStratification.regStratumIic J s ↓∩
                  𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)))).map
              ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                  (σ.boundaryStratification.regStratumIic J s)))).map
                (𝒜.regLocusOrientationSheafBoundaryIso k J).inv ≫
              (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
                (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion (I := J) s)).hom.app
                (orientationSheaf k (𝒜.regLocus J)
                  (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J)))) ≫
            (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
              (σ.ofHom_subtypeVal_comp_boundaryRegStratumIicHomeomorph h s)).hom.app
              ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                (σ.regStratumIic J s)))).obj
                (orientationSheaf k (𝒜.regLocus J)
                  (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))))) ≫
          (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (isoOfHomeo (X := of _) (Y := of _)
              (σ.boundaryRegStratumSliceHomeomorph h s)).hom).inv.app
            ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
              (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).obj
              ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                (σ.regStratumIic J s)))).obj
                (orientationSheaf k (𝒜.regLocus J)
                  (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J)))))) ≫
        (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
          (isoOfHomeo (X := of _) (Y := of _)
            (σ.boundaryRegStratumSliceHomeomorph h s)).hom).inv.app _ ≫
        (Sheaf.pullback (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
            (σ.boundaryRegStratumSliceHomeomorph h s)).hom).map
          ((Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.line s)) (ModuleCat.of k
              (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
            (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
              (𝒜.regLocusSliceInterNormalOrientationIso k h
                (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)).hom) ≫
        (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (isoOfHomeo (X := of _) (Y := of _)
            (σ.boundaryRegStratumSliceHomeomorph h s)).hom).hom.app _ ≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
          ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
            (σ.ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph h s)).inv.app
            ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
              (σ.regStratumIic I s)))).obj
              (orientationSheaf k (𝒜.regLocus I)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) ≫
          (Sheaf.pullback (ModuleCat.{u} k)
              (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceInterFootprint h
                (σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
            ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
              (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion (I := I) s)).inv.app
              (orientationSheaf k (𝒜.regLocus I)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≫
            (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                (σ.boundaryStratification.regStratumIic I s)))).map
              (𝒜.regLocusOrientationSheafBoundaryIso k I).hom))) := by
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
  have H :=
    pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryIso
      σ k h s
  -- put the sign on the slice comparison of the boundary atlas, then solve for it
  rw [← Preadditive.comp_zsmul, ← Preadditive.comp_zsmul] at H
  -- on abstract morphisms: from `n = α ≫ Hom(Λ, q) ≫ N'`, with a section `q'` of `q` and a left
  -- inverse `β` of `α`, `N' = Hom(Λ, q') ≫ β ≫ n`
  have step : ∀ {X' : TopCat.{u}} (T : X'.Sheaf (ModuleCat.{u} k) ⥤ X'.Sheaf (ModuleCat.{u} k))
      {F' B Z K : X'.Sheaf (ModuleCat.{u} k)} {q : B ⟶ F'} {q' : F' ⟶ B}, q' ≫ q = 𝟙 F' →
      ∀ {α : Z ⟶ T.obj B} {β : T.obj B ⟶ Z}, β ≫ α = 𝟙 _ →
      ∀ {n : Z ⟶ K} {N' : T.obj F' ⟶ K}, n = α ≫ T.map q ≫ N' → N' = T.map q' ≫ β ≫ n := by
    intro X' T F' B Z K q q' hq α β hβ n N' hN
    rw [hN, reassoc_of% hβ, ← T.map_comp_assoc, hq, T.map_id, Category.id_comp]
  refine Eq.trans ?_ (congrArg
    (fun t ↦ (-1 : ℤ) ^ Module.finrank ℝ ((α : (J \ I : Finset A)) → E α) • t)
    (TopCat.Sheaf.sheafComposeIhomCompIhomIso_hom_app_comp_map_comp_pullback_map_assoc
      _ _ _ _ _ _))
  rw [← Functor.map_comp, Category.assoc, Category.assoc, ← step _ ?_ ?_ H, Functor.map_zsmul,
    Preadditive.comp_zsmul, TauCeti.neg_one_pow_smul_neg_one_pow_smul]
  · simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
  · exact Iso.inv_hom_id_app _ _

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end

end
