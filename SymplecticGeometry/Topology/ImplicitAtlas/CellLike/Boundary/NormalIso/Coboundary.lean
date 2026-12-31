/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.NormalIso.Pushforward
import SymplecticGeometry.Topology.Sheaves.Pullback.Basic
import SymplecticGeometry.Topology.Sheaves.Pullback.BaseChangeCompose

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
inclusions of closed strata over `φ_t` and `φ_t'`:

* `TopCat.Sheaf.pullbackCompPushforwardIsoOfComm_hom_app_of_comp_eq`: the isomorphism
  `TopCat.Sheaf.pullbackCompPushforwardIsoOfComm` of a square pasted from two is that of the
  second square pulled back, read through the base change isomorphism of the first. Its proof
  writes both base changes through `TopCat.Sheaf.pullbackInvIsoPushforwardHom`
  (`pullbackPushforwardBaseChangeIsoOfIso_inv_app_eq_pullbackInvIsoPushforwardHom`) and compares
  the identifications `TopCat.Sheaf.pullbackCompIsoOfEq` that are left by their associativity,
  `TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp`.
* `TopCat.Sheaf.sheafCompose_map_pullbackCompPushforwardIsoOfComm_hom_app_of_comp_eq`: the same
  through a functor `G` of the coefficients, such as the twist `ihom (k ⊗ o_t')`, with a morphism
  `θ` into `j^* F` in front, in the form in which it occurs in the proof. Its last step is the lemma
`pushforward_map_pullbackSheafComposeIso_inv_app_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app`
  of `TopCat.Sheaf`.

These two lemmas say nothing of implicit atlases; they are stated here, next to their one use.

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

/-- **`pullbackCompPushforwardIsoOfComm` of a pasted square.** Let `Φ : P' ≅ P` and
`Φ' : Q' ≅ Q` be homeomorphisms, `i' : P' ⟶ Q'` and `i : P ⟶ Q` maps with
`i' ≫ Φ' = Φ ≫ i`, and `ι₂' : Q' ⟶ W`, `ι₂ : Q ⟶ Z`, `j : W ⟶ Z` with
`ι₂' ≫ j = Φ' ≫ ι₂`, and `ι₁' : P' ⟶ W`, `ι₁ : P ⟶ Z` with `i' ≫ ι₂' = ι₁'`, `i ≫ ι₂ = ι₁` and
`ι₁' ≫ j = Φ ≫ ι₁` (which follows from the others; it is an argument so that any proof of it may
be given).
For a sheaf `F` on `Z`, the isomorphism `Φ_* ι₁'^* j^* F ≅ ι₁^* F` of
`TopCat.Sheaf.pullbackCompPushforwardIsoOfComm` is the identification `ι₁'^* ≅ i'^* ι₂'^*`
under `Φ_*`, the inverse base change isomorphism `Φ_* i'^* ≅ i^* Φ'_*` of the square of `i'`
and `i`, the pullback along `i` of the isomorphism `Φ'_* ι₂'^* j^* F ≅ ι₂^* F`, and the
identification `i^* ι₂^* ≅ ι₁^*`. -/
theorem pullbackCompPushforwardIsoOfComm_hom_app_of_comp_eq (F : Z.Sheaf A) :
    (pullbackCompPushforwardIsoOfComm A Φ w₁).hom.app F =
      (pushforward A Φ.hom).map ((pullbackCompIsoOfEq A e').inv.app ((pullback A j).obj F)) ≫
        (pullbackPushforwardBaseChangeIsoOfIso A Φ' Φ ha).inv.app
          ((pullback A ι₂').obj ((pullback A j).obj F)) ≫
        (pullback A i).map ((pullbackCompPushforwardIsoOfComm A Φ' w₂).hom.app F) ≫
        (pullbackCompIsoOfEq A e).hom.app F := by
  rw [pullbackPushforwardBaseChangeIsoOfIso_inv_app_eq_pullbackInvIsoPushforwardHom,
    pullbackCompPushforwardIsoOfComm_hom_app, pullbackCompPushforwardIsoOfComm_hom_app]
  simp only [Functor.map_comp, Category.assoc]
  -- `i^*` of `PIPH(Φ').hom ≫ Φ'_* m ≫ PIPH(Φ').inv` is `i^* Φ'.inv^* m`
  have hn := (pullbackInvIsoPushforwardHom A Φ').hom.naturality
    ((pullbackCompIsoOfEq A (f := ι₂') (g := j) rfl).hom.app F)
  have hn2 : (pullbackInvIsoPushforwardHom A Φ').hom.app
        ((pullback A ι₂').obj ((pullback A j).obj F)) ≫
      (pushforward A Φ'.hom).map ((pullbackCompIsoOfEq A (f := ι₂') (g := j) rfl).hom.app F) ≫
      (pullbackInvIsoPushforwardHom A Φ').inv.app ((pullback A (ι₂' ≫ j)).obj F) =
      (pullback A Φ'.inv).map ((pullbackCompIsoOfEq A (f := ι₂') (g := j) rfl).hom.app F) := by
    rw [← Category.assoc, ← Iso.app_inv, Iso.comp_inv_eq, Iso.app_hom]
    exact hn.symm
  simp only [← Functor.map_comp_assoc (pullback A i)]
  rw [reassoc_of% hn2]
  -- move `Φ_*` past `PIPH(Φ).inv` on both sides
  have hL := (pullbackInvIsoPushforwardHom A Φ).inv.naturality
    ((pullbackCompIsoOfEq A (f := ι₁') (g := j) rfl).hom.app F)
  have hR := (pullbackInvIsoPushforwardHom A Φ).inv.naturality
    ((pullbackCompIsoOfEq A e').inv.app ((pullback A j).obj F))
  erw [reassoc_of% hL, reassoc_of% hR]
  congr 1
  simp only [pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app]
  have hq : (Φ'.inv ≫ ι₂') ≫ j = ι₂ := by
    rw [Category.assoc, w₂, Iso.inv_hom_id_assoc]
  have hp : (i ≫ Φ'.inv ≫ ι₂') ≫ j = ι₁ := by
    rw [Category.assoc, hq, e]
  rw [pullbackCompCompIsoOfEq_hom_app (f := Φ'.inv) (g := ι₂') (h := j), Functor.map_comp,
    Category.assoc, pullbackCompIsoOfEq_hom_app_comp (f := i) (g := Φ'.inv ≫ ι₂') (h := j)
      (k := ι₂) (l := ι₁) (m := i ≫ Φ'.inv ≫ ι₂') hq e rfl hp,
    ← Category.assoc ((pullback A i).map _),
    pullbackCompIsoOfEq_hom_app_comp (f := i) (g := Φ'.inv) (h := ι₂') (k := Φ'.inv ≫ ι₂')
      (l := i ≫ Φ'.inv ≫ ι₂') (m := i ≫ Φ'.inv) rfl rfl rfl (Category.assoc _ _ _),
    Category.assoc, Iso.inv_hom_id_app_assoc]
  have hs : Φ.inv ≫ i' = i ≫ Φ'.inv := (CommSq.mk ha.symm).horiz_inv.w
  have hl : Φ.inv ≫ ι₁' = i ≫ Φ'.inv ≫ ι₂' := by
    rw [← e', ← Category.assoc, hs, Category.assoc]
  rw [← reassoc_of% (pullbackCompIsoOfEq_hom_app_comp (A := A) (f := Φ.inv) (g := i') (h := ι₂')
      (k := ι₁') (l := i ≫ Φ'.inv ≫ ι₂') (m := i ≫ Φ'.inv) e' hl hs (Category.assoc _ _ _)
      ((pullback A j).obj F)),
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    pullbackCompIsoOfEq_hom_app_comp_hom_app]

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

/-- **`pullbackCompPushforwardIsoOfComm` of a pasted square, through a functor `G`.** In the
setting of `pullbackCompPushforwardIsoOfComm_hom_app_of_comp_eq`, for sheaves `F` on `Z` and
`H` on `W` and a morphism `θ : H ⟶ j^* F`, the two morphisms `Φ_* (G ∘ ι₁'^* H) ⟶
i^* (G ∘ ι₂^* F)` agree: one is `Φ_*` of `G ∘ ι₁'^* θ`, `G` moved past `Φ_*`, `G` applied to
the isomorphism `Φ_* ι₁'^* j^* F ≅ ι₁^* F` and to the identification `ι₁^* ≅ i^* ι₂^*`, and `G`
moved past `i^*`; the other identifies `ι₁'^*` with `i'^* ι₂'^*`, moves `G` past `i'^*`,
applies the inverse base change isomorphism of the square of `i'` and `i`, and then, under
`i^*`, `Φ'_*` of `G ∘ ι₂'^* θ`, `G` moved past `Φ'_*` and `G` applied to
`Φ'_* ι₂'^* j^* F ≅ ι₂^* F`. -/
theorem sheafCompose_map_pullbackCompPushforwardIsoOfComm_hom_app_of_comp_eq (F : Z.Sheaf A)
    (H : W.Sheaf A) (θ : H ⟶ (pullback A j).obj F) :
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
  rw [pullbackCompPushforwardIsoOfComm_hom_app_of_comp_eq Φ Φ' w₁ w₂ ha e e']
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (sheafCompose _ G) ((pullbackCompIsoOfEq A e).hom.app F),
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    ← pullbackSheafComposeIso_inv_naturality]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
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
  congr 1
  rw [reassoc_of% (pushforwardSheafComposeIso_inv_naturality G Φ.hom
      ((pullbackCompIsoOfEq A e').inv.app ((pullback A j).obj F)))]
  congr 1
  rw [reassoc_of% (
  pushforward_map_pullbackSheafComposeIso_inv_app_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app
      G Φ' Φ ha), ← Functor.map_comp, Iso.hom_inv_id]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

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
  -- `erw`: the closed strata are written `{ x // x ∈ _ }` in the goal and `↥_` in the lemma
  erw [o.sheafComposeMapIso_boundarySignIso_hom_app I t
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
  exact TopCat.Sheaf.sheafCompose_map_pullbackCompPushforwardIsoOfComm_hom_app_of_comp_eq _ _
    _ _ _ _ _ _ _ _ _

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification
