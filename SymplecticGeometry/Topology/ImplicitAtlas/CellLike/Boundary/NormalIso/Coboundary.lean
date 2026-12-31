/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.NormalIso.Pushforward
import SymplecticGeometry.Topology.Sheaves.Pullback.Basic
import SymplecticGeometry.Topology.Sheaves.Pullback.PastedSquare

/-!
# The normal isomorphisms of the boundary orientation data and the coboundaries

Keep the notation of `NormalIso/Basic.lean`. This file proves
`Orientation.boundaryNormalIso_coboundary`: for boundary faces `t < t'` with
`dim t' = dim t + 1`, `o.boundaryNormalIso I t` is `(-1)^(m_I)` times the precomposition with the
inverse of the coboundary `o_t ≅ o_t'`, followed by the pullback of `o.boundaryNormalIso I t'` to
the closed stratum of `t` and the boundary map of the boundary stratification. This is the field
`normalIso_coboundary` of `CellLikeStratification.Orientation` for `σ.boundaryStratification`,
with the lines `o_s`, the coboundaries of `o` and the isomorphisms `boundaryNormalIso`.

The proof follows that of `Orientation.restrictNormalIso_coboundary`
(`CellLike/Orientation/Basic.lean`). Both sides are pushed forward along the homeomorphism
`φ_t = boundaryRegStratumIicHomeomorph I t`, where `boundaryNormalIso` becomes
`boundaryNormalPushforwardIso` (`pushforward_mapIso_boundaryNormalIso`) and the boundary map of
the boundary stratification becomes that of `σ`
(`pushforward_map_regStratumBoundaryMap_boundaryStratification`). Then `o.normalIso_coboundary`
applies, the sign `boundarySignIso` of `boundaryNormalIso` is a scalar on both sides, and what
is left is a coherence of the identifications of inverse images along the square of the
inclusions of closed strata over `φ_t` and `φ_t'`. It is
`TopCat.Sheaf.sheafCompose_map_pullbackCompPushforwardIsoOfComm_hom_app_of_comp_eq` for the twist
`ihom (k ⊗ o_t')`, once the pullback of `boundaryNormalIso I t'` in front is moved past the
inverse base change isomorphism.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology TopCat SymplecticGeometry
  TensorProduct

universe u v w

namespace TopCat.Sheaf

open Limits TopologicalSpace

section Paste

variable {A : Type v} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {W Z P P' Q Q' : TopCat.{u}} (Φ : P' ≅ P) (Φ' : Q' ≅ Q) {j : W ⟶ Z}
  {ι₁' : P' ⟶ W} {ι₂' : Q' ⟶ W} {ι₁ : P ⟶ Z} {ι₂ : Q ⟶ Z} {i' : P' ⟶ Q'} {i : P ⟶ Q}
  (w₁ : ι₁' ≫ j = Φ.hom ≫ ι₁) (w₂ : ι₂' ≫ j = Φ'.hom ≫ ι₂) (ha : i' ≫ Φ'.hom = Φ.hom ≫ i)
  (e : i ≫ ι₂ = ι₁) (e' : i' ≫ ι₂' = ι₁')

variable {B : Type w} [Category.{u} B] {FB : B → B → Type*} {CB : B → Type u}
  [∀ X Y, FunLike (FB X Y) (CB X) (CB Y)] [ConcreteCategory.{u} B FB] [HasColimits B]
  [HasLimits B] [PreservesLimits (CategoryTheory.forget B)]
  [PreservesFilteredColimits (CategoryTheory.forget B)]
  [(CategoryTheory.forget B).ReflectsIsomorphisms]
  (G : A ⥤ B)
  [(Opens.grothendieckTopology P).HasSheafCompose G]
  [(Opens.grothendieckTopology P').HasSheafCompose G]
  [(Opens.grothendieckTopology Q).HasSheafCompose G]
  [(Opens.grothendieckTopology Q').HasSheafCompose G]
  [∀ x : P, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
  [∀ x : P', PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
  [∀ y : Q, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]
  [∀ y : Q', PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]

/-- `sheafCompose_map_pullbackCompPushforwardIsoOfComm_hom_app_of_comp_eq` with a morphism
`θ : H ⟶ j^* F` in front, in the form in which it occurs in
`Orientation.boundaryNormalIso_coboundary`. -/
private theorem sheafCompose_map_pullbackCompPushforwardIsoOfComm_hom_app_of_comp_eq_of_hom
    (F : Z.Sheaf A) (H : W.Sheaf A) (θ : H ⟶ (pullback A j).obj F) :
    (pushforward B Φ.hom).map ((sheafCompose _ G).map ((pullback A ι₁').map θ)) ≫
      (pushforwardSheafComposeIso G Φ.hom _).inv ≫
      (sheafCompose _ G).map ((pullbackCompPushforwardIsoOfComm A Φ w₁).hom.app F) ≫
      (sheafCompose _ G).map ((pullbackCompIsoOfEq A e).inv.app F) ≫
      (pullbackSheafComposeIso G i).inv.app ((pullback A ι₂).obj F) =
    (pushforward B Φ.hom).map ((sheafCompose _ G).map ((pullbackCompIsoOfEq A e').inv.app H)) ≫
      (pushforward B Φ.hom).map ((pullbackSheafComposeIso G i').inv.app ((pullback A ι₂').obj H)) ≫
      (pullbackPushforwardBaseChangeIsoOfIso B Φ' Φ ha).inv.app
        ((sheafCompose _ G).obj ((pullback A ι₂').obj H)) ≫
      (pullback B i).map ((pushforward B Φ'.hom).map
        ((sheafCompose _ G).map ((pullback A ι₂').map θ))) ≫
      (pullback B i).map (pushforwardSheafComposeIso G Φ'.hom _).inv ≫
      (pullback B i).map ((sheafCompose _ G).map
        ((pullbackCompPushforwardIsoOfComm A Φ' w₂).hom.app F)) := by
  rw [sheafCompose_map_pullbackCompPushforwardIsoOfComm_hom_app_of_comp_eq Φ Φ' w₁ w₂ ha e e' G]
  -- move `θ` to the front on the right
  have hB := (pullbackPushforwardBaseChangeIsoOfIso B Φ' Φ ha).inv.naturality
    ((sheafCompose _ G).map ((pullback A ι₂').map θ))
  dsimp only [Functor.comp_map, Functor.comp_obj] at hB
  rw [← reassoc_of% hB, ← Functor.map_comp_assoc (pushforward B Φ.hom)
      ((pullbackSheafComposeIso G i').inv.app _), pullbackSheafComposeIso_inv_naturality,
    Functor.map_comp, Category.assoc, ← Functor.map_comp_assoc (pushforward B Φ.hom)
      ((sheafCompose _ G).map ((pullbackCompIsoOfEq A e').inv.app H)),
    ← Functor.map_comp (sheafCompose _ G), ← pullbackCompIsoOfEq_inv_naturality, Functor.map_comp,
    Functor.map_comp, Category.assoc]

end Paste

end TopCat.Sheaf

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

variable (o : σ.Orientation k) (I : Finset A)

/-- **Compatibility of the boundary normal isomorphisms with the coboundaries.** For boundary
faces `t < t'` with `dim t' = dim t + 1`, `o.boundaryNormalIso I t` is
`(-1)^(∑ α ∈ I, dim E_α)` times the precomposition with the inverse of the coboundary
`o_t ≅ o_t'` of `o`, followed by the pullback of `o.boundaryNormalIso I t'` to the closed stratum
of `t` of the boundary stratification and the boundary map of the boundary stratification: the
field `normalIso_coboundary` for the boundary data. -/
theorem boundaryNormalIso_coboundary {t t' : bdS} (htt' : t < t')
    (hdim : dim t' = dim t + 1) :
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (o.boundaryNormalIso I t).hom =
      (-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α) •
        ((sheafCompose_map _ (pre (ModuleCat.ofHom
            ((o.coboundary (Subtype.coe_lt_coe.2 htt') hdim).inv.hom.baseChange k)))).app _ ≫
          (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line t')))).map
            ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
              (f := ofHom (ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic
                  (σ := σ.boundaryStratification) (I := I) htt'.le)))
              (g := ofHom (ContinuousMap.subtypeVal
                (σ.boundaryStratification.regStratumIic I t')))
              (by ext; simp)).app _).inv ≫
          (TopCat.Sheaf.pullbackSheafComposeIso
              (ihom (ModuleCat.of k (k ⊗[ℤ] o.line t')))
              (ofHom (ContinuousMap.inclusion
                (regStratumIic_subset_regStratumIic
                  (σ := σ.boundaryStratification) (I := I) htt'.le)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.inclusion
              (regStratumIic_subset_regStratumIic
                (σ := σ.boundaryStratification) (I := I) htt'.le)))).map
            (o.boundaryNormalIso I t').hom ≫
          σ.boundaryStratification.regStratumBoundaryMap I k htt' hdim) := by
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace I
  apply (TopCat.Sheaf.pushforward (ModuleCat.{u} k)
    (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
      (σ.boundaryRegStratumIicHomeomorph I t)).hom).map_injective
  rw [← cancel_mono (σ.boundaryRegStratumIicOrientationSheafIso I k t).hom,
    ← Functor.mapIso_hom, pushforward_mapIso_boundaryNormalIso, Functor.map_zsmul,
    Preadditive.zsmul_comp]
  simp only [Functor.map_comp, Category.assoc]
  rw [σ.pushforward_map_regStratumBoundaryMap_boundaryStratification I k htt' hdim]
  rw [o.pullback_map_boundaryNormalIso_hom_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app_assoc
      I t' (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I t))
      (f' := ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic htt'.le)))
      (f := ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic (σ := σ)
        (I := I) (Subtype.coe_le_coe.2 htt'.le))))
      (σ.ofHom_inclusion_comp_boundaryRegStratumIicHomeomorph I htt'.le),
    ← Functor.map_comp_assoc, boundaryNormalPushforwardIso_hom, boundaryNormalPushforwardIso_hom]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [o.normalIso_coboundary I (Subtype.coe_lt_coe.2 htt') hdim]
  simp only [Preadditive.comp_zsmul]
  congr 1
  -- the sign `boundarySignIso` is the scalar `(-1)^(m_I)` on both sides
  rw [o.sheafComposeMapIso_boundarySignIso_hom_app I t
      (Y := of (σ.boundaryStratification.regStratumIic I t)),
    o.sheafComposeMapIso_boundarySignIso_hom_app I t'
      (Y := of (σ.boundaryStratification.regStratumIic I t'))]
  simp only [Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    CategoryTheory.Functor.map_id, Category.id_comp]
  congr 1
  rw [← Functor.map_comp_assoc (Sheaf.pullback _ _)
    (σ.boundaryRegStratumIicOrientationSheafIso I k t').inv, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [← Category.assoc]
  congr 2
  simp only [Category.assoc]
  -- move the precomposition with the coboundary to the front on the left
  simp only [NatTrans.naturality_assoc (sheafCompose_map _ (pre (ModuleCat.ofHom
    ((o.coboundary (Subtype.coe_lt_coe.2 htt') hdim).inv.hom.baseChange k))))]
  have hpf := TopCat.Sheaf.sheafCompose_map_app_comp_pushforwardSheafComposeIso_hom
    (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
      (σ.boundaryRegStratumIicHomeomorph I t)).hom
    (pre (ModuleCat.ofHom ((o.coboundary (Subtype.coe_lt_coe.2 htt') hdim).inv.hom.baseChange k)))
    ((Sheaf.pullback (ModuleCat.{u} k)
      (ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic I t)))).obj
      ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).obj
        (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))))
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at hpf
  rw [reassoc_of% hpf, ← Functor.map_comp_assoc, NatTrans.naturality, Functor.map_comp_assoc]
  congr 1
  -- what is left is the pasting of the identifications along the closed strata of `t` and `t'`
  exact TopCat.Sheaf.sheafCompose_map_pullbackCompPushforwardIsoOfComm_hom_app_of_comp_eq_of_hom
    _ _ _ _ _ _ _ _ _ _ _

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification
