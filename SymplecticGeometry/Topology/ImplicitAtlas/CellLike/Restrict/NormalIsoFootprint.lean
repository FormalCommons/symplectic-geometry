/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Restrict.Orientation
import SymplecticGeometry.Topology.Sheaves.Pullback.BaseChangeCompose
import SymplecticGeometry.Topology.Sheaves.Pullback.Ihom.Swap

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

Two pieces of that coherence are stated over arbitrary spaces and maps: the moves of a twist past
the pullbacks to two nested closed strata and to their slices
(`pullbackSheafComposeIso_slice_coherence`), and the identifications of the iterated pullbacks
along the footprint maps of the two slices (`pullbackCompIsoOfEq_footprint_coherence`). The
common last factors of the two sides are cancelled through `comp4_comp_eq_comp5_comp` and
`comp3_comp_eq_comp4_comp` rather than by reassociating the whole goal, which is slow on terms
of this size.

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

/-- The identifications of iterated pullbacks along the footprint maps of the slices of `t` and of
`s` agree. A step of `restrictNormalIso_footprintMap`, where `F` is the orientation sheaf of
`Y_I`. -/
private theorem pullbackCompIsoOfEq_footprint_coherence {P Q R U V W : TopCat.{u}} {ι : P ⟶ Q}
    {a : Q ⟶ R} {a' : P ⟶ R} {b : R ⟶ U} {c : Q ⟶ V} {d : V ⟶ U} {c' : P ⟶ W} {d' : W ⟶ U}
    {j : W ⟶ V} (e : ι ≫ a = a') (hs : c ≫ d = a ≫ b) (ht : c' ≫ d' = a' ≫ b) (hj : j ≫ d = d')
    (hc : c' ≫ j = ι ≫ c) (F : U.Sheaf (ModuleCat.{u} k)) :
    ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := a') (g := b) rfl).app F).hom ≫
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) ht).app F).inv =
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) e).inv.app
          ((Sheaf.pullback (ModuleCat.{u} k) b).obj F) ≫
        (Sheaf.pullback (ModuleCat.{u} k) ι).map
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := a) (g := b) rfl).hom.app F ≫
            (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) hs).inv.app F) ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := ι) (g := c) rfl).hom.app
          ((Sheaf.pullback (ModuleCat.{u} k) d).obj F) ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) hc).inv.app
          ((Sheaf.pullback (ModuleCat.{u} k) d).obj F) ≫
        (Sheaf.pullback (ModuleCat.{u} k) c').map
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) hj).hom.app F) := by
  rw [Iso.comp_inv_eq]
  simp only [Functor.map_comp, Category.assoc, Iso.app_hom]
  rw [Sheaf.pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app,
    Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app,
    Sheaf.pullbackCompIsoOfEq_hom_app_comp_hom_app,
    Sheaf.pullback_map_pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app,
    Sheaf.pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app,
    Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app]

/-- The moves of the twist by `M` past the pullbacks to the closed strata `Y_J^t ⊆ Y_J^s` and to
their slices agree. A step of `restrictNormalIso_footprintMap`, where `G` is the orientation sheaf
of `Y_J`, `ι` the inclusion of the slice of `t` into that of `s`, and `inc` that of `Y_J^t` into
`Y_J^s`. -/
private theorem pullbackSheafComposeIso_slice_coherence (M : ModuleCat.{u} k)
    [Limits.PreservesFilteredColimits (ihom M)]
    {P Q Yt Ys C U : TopCat.{u}} {ι : P ⟶ Q} {vt : P ⟶ Yt} {vs : Q ⟶ Ys} {inc : Yt ⟶ Ys}
    {ut : Yt ⟶ U} {us : Ys ⟶ U} {slt : P ⟶ C} {sls : Q ⟶ C} {cC : C ⟶ U}
    (hinc : inc ≫ us = ut) (hslt : slt ≫ cC = vt ≫ ut) (hsls : sls ≫ cC = vs ≫ us)
    (hfg : ι ≫ vs = vt ≫ inc) (e : ι ≫ sls = slt) (G : U.Sheaf (ModuleCat.{u} k)) :
    (Sheaf.pullback (ModuleCat.{u} k) vt).map
        ((Sheaf.pullbackSheafComposeIso (ihom M) inc).hom.app
            ((Sheaf.pullback (ModuleCat.{u} k) us).obj G) ≫
          (sheafCompose (Opens.grothendieckTopology Yt) (ihom M)).map
            ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) hinc).hom.app G)) ≫
      (Sheaf.pullbackSheafComposeIso (ihom M) vt).hom.app
          ((Sheaf.pullback (ModuleCat.{u} k) ut).obj G) ≫
      (sheafCompose (Opens.grothendieckTopology P) (ihom M)).map
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := vt) (g := ut) rfl).app G).hom ≫
      (sheafCompose (Opens.grothendieckTopology P) (ihom M)).map
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) hslt).app G).inv =
    (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := vt) (g := inc) rfl).hom.app
        ((sheafCompose (Opens.grothendieckTopology Ys) (ihom M)).obj
          ((Sheaf.pullback (ModuleCat.{u} k) us).obj G)) ≫
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) hfg).inv.app
          ((sheafCompose (Opens.grothendieckTopology Ys) (ihom M)).obj
            ((Sheaf.pullback (ModuleCat.{u} k) us).obj G)) ≫
      (Sheaf.pullback (ModuleCat.{u} k) ι).map
          ((Sheaf.pullbackSheafComposeIso (ihom M) vs).hom.app
            ((Sheaf.pullback (ModuleCat.{u} k) us).obj G)) ≫
      (Sheaf.pullbackSheafComposeIso (ihom M) ι).hom.app
          ((Sheaf.pullback (ModuleCat.{u} k) vs).obj
            ((Sheaf.pullback (ModuleCat.{u} k) us).obj G)) ≫
      (sheafCompose (Opens.grothendieckTopology P) (ihom M)).map
          ((Sheaf.pullback (ModuleCat.{u} k) ι).map
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := vs) (g := us) rfl).hom.app G) ≫
            (Sheaf.pullback (ModuleCat.{u} k) ι).map
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) hsls).inv.app G)) ≫
      (sheafCompose (Opens.grothendieckTopology P) (ihom M)).map
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) e).hom.app
            ((Sheaf.pullback (ModuleCat.{u} k) cC).obj G)) := by
  have k1 := Sheaf.pullbackCompIsoOfEq_hom_app_comp_pullbackSheafComposeIso_hom_app (ihom M) hfg
    ((Sheaf.pullback (ModuleCat.{u} k) us).obj G)
  rw [← Iso.app_hom (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) hfg)
      ((Sheaf.pullback (ModuleCat.{u} k) us).obj G),
    ← Functor.mapIso_hom, ← Category.assoc, ← Iso.comp_inv_eq,
    Functor.mapIso_inv, Iso.app_inv] at k1
  conv_rhs => rw [reassoc_of% k1.symm, Iso.inv_hom_id_app_assoc]
  conv_rhs => rw [reassoc_of%
    (Sheaf.pullbackCompIsoOfEq_hom_app_comp_pullbackSheafComposeIso_hom_app (ihom M)
      (f := vt) (g := inc) rfl ((Sheaf.pullback (ModuleCat.{u} k) us).obj G))]
  rw [Functor.map_comp, Category.assoc]
  erw [(Sheaf.pullbackSheafComposeIso (ihom M) vt).hom.naturality_assoc]
  refine whisker_eq _ (whisker_eq _ ?_)
  simp only [Functor.comp_map, ← Functor.map_comp]
  refine congrArg _ ?_
  conv_lhs => rw [← Category.assoc]
  rw [Iso.comp_inv_eq]
  simp only [Functor.map_comp, Category.assoc, Iso.app_hom]
  rw [Sheaf.pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app,
    Sheaf.pullbackCompIsoOfEq_hom_app_comp_hom_app,
    Sheaf.pullback_map_pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app,
    Sheaf.pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app,
    Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app,
    Sheaf.pullbackCompIsoOfEq_hom_app_comp_hom_app]

/-- Cancel a common last map from both sides of an equation of composites, given on the right
with one more factor. A step of `restrictNormalIso_footprintMap`. -/
private theorem comp4_comp_eq_comp5_comp {C : Type*} [Category C] {A X₁ X₂ X₃ Y Y₁ Y₂ Y₃ W Z : C}
    {f₁ : A ⟶ X₁} {f₂ : X₁ ⟶ X₂} {f₃ : X₂ ⟶ X₃} {f₄ : X₃ ⟶ Y} {g₁ : A ⟶ Y₁} {g₂ : Y₁ ⟶ Y₂}
    {g₃ : Y₂ ⟶ Y₃} {g₄ : Y₃ ⟶ W} {x : W ⟶ Y} (n : Y ⟶ Z)
    (e : f₁ ≫ f₂ ≫ f₃ ≫ f₄ = g₁ ≫ g₂ ≫ g₃ ≫ g₄ ≫ x) :
    f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ n = g₁ ≫ g₂ ≫ g₃ ≫ g₄ ≫ x ≫ n := by
  simp only [← Category.assoc] at e ⊢
  rw [e]

/-- Cancel a common last map from both sides of an equation of composites, given on the right
with one more factor. A step of `restrictNormalIso_footprintMap`. -/
private theorem comp3_comp_eq_comp4_comp {C : Type*} [Category C] {A X₁ X₂ Y Y₁ Y₂ W Z : C}
    {f₁ : A ⟶ X₁} {f₂ : X₁ ⟶ X₂} {f₃ : X₂ ⟶ Y} {g₁ : A ⟶ Y₁} {g₂ : Y₁ ⟶ Y₂} {g₃ : Y₂ ⟶ W}
    {x : W ⟶ Y} (n : Y ⟶ Z) (e : f₁ ≫ f₂ ≫ f₃ = g₁ ≫ g₂ ≫ g₃ ≫ x) :
    f₁ ≫ f₂ ≫ f₃ ≫ n = g₁ ≫ g₂ ≫ g₃ ≫ x ≫ n := by
  simp only [← Category.assoc] at e ⊢
  rw [e]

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
                    (f := ofHom
                      ((σ.restrictCellLikeStratification s).regStratumIicSliceInclusion h t))
                    (g := ofHom (ContinuousMap.subtypeVal ((σ.restrictAtlas s).regLocusSlice h)))
                    ((σ.restrictCellLikeStratification
                      s).ofHom_regStratumIicSliceInclusion_comp_subtypeVal h t)).app _).inv) ≫
              (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
                  (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
                  (ofHom ((σ.restrictCellLikeStratification s).regStratumIicSliceInclusion h
                    t))).inv.app _ ≫
              (Sheaf.pullback (ModuleCat.{u} k)
                  (ofHom ((σ.restrictCellLikeStratification s).regStratumIicSliceInclusion h
                    t))).map
                ((σ.restrictAtlas s).regLocusSliceNormalOrientationIso k h).hom ≫
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                  (f := ofHom ((σ.restrictCellLikeStratification s).regStratumIicSliceInclusion h
                    t))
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
  -- the equation of `σ`, with the fields at `t` and at `s` put into its two sides
  rw [o.restrictNormalIso_footprintMap_iff s h t,
    o.pullback_map_restrictNormalPushforwardIso_hom_comp_regStratumSliceNormalOrientationIso_hom s
      h t]
  conv_rhs => rw [o.sheafCompose_map_regStratumSliceNormalOrientationIso_comp_normalIso_inv s h t]
  set NI := (Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k (k ⊗[ℤ] o.line s))
      (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))).inv.app _ ≫
    (sheafCompose_map _ (pre (o.restrictLineBaseChangeIso s t).inv)).app _ ≫
    (o.normalIso I t).hom
  -- both sides end with `ψ^* N_I`, for the footprint map `ψ : Y_J^t ↓∩ C_IJ → Y_I^t`; the
  -- cancellations go through `comp4_comp_eq_comp5_comp` and `comp3_comp_eq_comp4_comp`, as a
  -- reassociation of the whole goal is slow
  rw [Functor.map_comp (Sheaf.pullback (ModuleCat.{u} k) _) _ NI]
  refine comp4_comp_eq_comp5_comp _ ?_
  -- then with the move of the twist by `L` past `ψ^*`, once the rest of the right side is moved
  -- inside that twist
  conv_rhs => rw [Sheaf.pullbackSheafComposeIso_inv_naturality]
  refine comp3_comp_eq_comp4_comp _ ?_
  -- the square of the base change, stated as the base change lemma expects it: a proof term of
  -- another but defeq type would make the goal ill-typed at `.implicit` transparency
  have hc := σ.ofHom_subtypeVal_comp_restrictRegStratumIicHomeomorph h s t
  -- on the left, the moves of the twist by `L` past the pullbacks to the slices and past the base
  -- change of their square become the move past the pushforward to `Y_J^t ↓∩ C_IJ`
  open TopCat.Sheaf in rw [reassoc_of%
    (
  pushforward_map_pullbackSheafComposeIso_inv_app_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app
      (ihom (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)))
      (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph J s t))
      (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
      (f' := ofHom (ContinuousMap.subtypeVal
        ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
          (σ.restrictAtlas s).regLocusSlice h)))
      (f := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))
      hc _)]
  simp only [← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc]
  -- both sides now start with that move, inside the twist by `Λ`
  rw [Functor.map_comp_assoc]
  refine whisker_eq _ ?_
  -- the swap of `Λ` past `L` moved past the twists by `L` of the rest of the left side; `erw`, as
  -- these twists live on the slice written in two ways, `rw` does not match them
  rw [Functor.map_comp_assoc]
  conv_lhs => arg 2; erw [(Sheaf.sheafComposeIhomCompIhomIso
    (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t)) _).hom.naturality_assoc]
  simp only [Functor.comp_map]
  erw [(Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.restrictLine s t))
    _).hom.naturality_assoc]
  refine whisker_eq _ ?_
  -- what is left is an equation inside the twist by `L`
  simp only [Functor.comp_map, ← Functor.map_comp]
  refine congrArg _ ?_
  simp only [Category.assoc]
  -- the right side: the base change of the slices of `s` and `t`, moved past the twist by `Λ`
  conv_rhs => simp only [Functor.map_comp, Category.assoc]
  open TopCat.Sheaf in conv_rhs => rw [reassoc_of%
    (
  pushforward_map_pullbackSheafComposeIso_inv_app_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
      (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s))
      (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
      (f' := ofHom ((σ.restrictCellLikeStratification s).regStratumIicSliceInclusion h t))
      (f := ofHom (σ.regStratumIicSliceInclusionOfLE h t.property))
      (σ.ofHom_regStratumIicSliceInclusion_comp_restrictRegLocusSliceHomeomorph h s t) _)]
  -- `Λ` moved back out of the pushforward along the slice homeomorphism of `t`
  conv_rhs => rw [← Sheaf.pushforwardSheafComposeIso_hom_naturality_assoc,
    ← Sheaf.pushforwardSheafComposeIso_hom_naturality_assoc]
  -- `erw`: the two objects of this cancelling pair are written through `Functor.comp`
  conv_rhs => erw [Iso.hom_inv_id_assoc]
  -- the moves of `Λ` past the pushforward along the slice homeomorphism of `s` and past `ι^*`
  -- cancel
  conv_rhs => rw [← Functor.map_comp_assoc (Sheaf.pullback (ModuleCat.{u} k)
    (ofHom (σ.regStratumIicSliceInclusionOfLE h t.property))), Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp,
    Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
    Sheaf.pullbackSheafComposeIso_inv_naturality_assoc, Iso.inv_hom_id_app_assoc]
  -- the swap at the slice of `t` as the pullback along `ι` of the swap at the slice of `s`
  conv_rhs => simp only [Functor.map_comp, Category.assoc]
  conv_rhs => dsimp only [Functor.comp_obj]
  repeat rw [← Sheaf.pullbackSheafComposeIso_inv_naturality_assoc
    (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
    (f := ofHom (σ.regStratumIicSliceInclusionOfLE h t.property))]
  open TopCat.Sheaf in
    rw [sheafComposeIhomCompIhomIso_hom_app_comp_pullbackSheafComposeIso_inv_app_assoc]
  conv_rhs =>
    simp only [← Functor.map_comp_assoc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  -- the base changes of the two sides, through the slice of `s` and through `Y_J^t`
  have hfg := σ.ofHom_regStratumIicSliceInclusionOfLE_comp_subtypeVal h t.property
  conv_rhs => simp only [Iso.app_hom, Iso.app_inv]
  conv_rhs => rw [Functor.map_comp (Sheaf.pullback (ModuleCat.{u} k)
    (ofHom (σ.regStratumIicSliceInclusionOfLE h t.property))), Category.assoc]
  open TopCat.Sheaf in conv_rhs => rw [reassoc_of%
    (pullbackPushforwardBaseChangeIsoOfIso_inv_app_comp_of_comp_eq (ModuleCat.{u} k)
      (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
      (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusHomeomorph J s))
      (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph J s t))
      (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s)) hc
      (σ.ofHom_subtypeVal_regStratumIic_comp_restrictRegLocusHomeomorph J s t)
      (σ.ofHom_regStratumIicSliceInclusion_comp_restrictRegLocusSliceHomeomorph h s t)
      (σ.ofHom_subtypeVal_comp_restrictRegLocusHomeomorph h s) hfg
      ((σ.restrictCellLikeStratification s).ofHom_regStratumIicSliceInclusion_comp_subtypeVal h
        t) _)]
  -- both sides now start with the same base changes
  simp only [Functor.map_comp, Category.assoc]
  refine whisker_eq _ (whisker_eq _ ?_)
  -- on the right, the identifications `(sv_t ≫ incl)^* ≅ ι^* sv_s^*` moved past the pullback of
  -- `restrictRegLocusOrientationSheafIso` and of `normalIso J s`
  simp only [← Functor.map_comp_assoc]
  conv_rhs => rw [Functor.map_comp (Sheaf.pullback (ModuleCat.{u} k)
    (ofHom (σ.regStratumIicSliceInclusionOfLE h t.property))), Category.assoc]
  conv_rhs => rw [← Sheaf.pullbackCompIsoOfEq_inv_naturality_assoc,
    ← Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc]
  -- both sides now start with the pullbacks of `restrictRegLocusOrientationSheafIso` and of
  -- `normalIso J s`; what is left moves `L`, `Λ` and the swaps
  simp only [Functor.map_comp, Category.assoc]
  refine whisker_eq _ (whisker_eq _ ?_)
  -- the two pullback identifications after the left side's swap, moved before it
  have nat := (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.line s))
    (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))
    (J := Opens.grothendieckTopology (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h))).hom.naturality
  simp only [Functor.comp_map] at nat
  conv_lhs => rw [← reassoc_of% nat, ← reassoc_of% nat]
  -- on the right, the pullback along `ι` of the swap written as the swap at the slice of `t`:
  -- the stray identity is split as the move of `L` past `ι^*` and back
  conv_rhs => rw [← Iso.hom_inv_id_app (Sheaf.pullbackSheafComposeIso
    (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
    (ofHom (σ.regStratumIicSliceInclusionOfLE h t.property))),
    Functor.map_comp, Category.assoc]
  open TopCat.Sheaf in
    conv_rhs =>
      rw [← sheafComposeIhomCompIhomIso_hom_app_comp_pullbackSheafComposeIso_inv_app_assoc]
  -- the moves of `L` and of `Λ` past `ι^*` pushed past the maps after them
  repeat rw [Sheaf.pullbackSheafComposeIso_inv_naturality_assoc
    (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
    (f := ofHom (σ.regStratumIicSliceInclusionOfLE h t.property))]
  conv_rhs => simp only [← Functor.map_comp_assoc
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s))))]
  repeat rw [Sheaf.pullbackSheafComposeIso_inv_naturality_assoc
    (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
    (f := ofHom (σ.regStratumIicSliceInclusionOfLE h t.property))]
  -- the right side's two pullback identifications moved before its swap too
  conv_rhs => rw [Functor.map_comp (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))),
    Category.assoc, Functor.map_comp (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))),
    Category.assoc, ← reassoc_of% nat, ← reassoc_of% nat]
  -- the moves of `Λ` past `ι^*` and past the pullback to the slice of `s`, as the move past the
  -- pullback to the slice of `t`
  have e := σ.ofHom_regStratumIicSliceInclusionOfLE_comp_regStratumIicSliceInclusion h t.property
  have key := Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app
    (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))) e
    ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)))).obj
      (orientationSheaf k (𝒜.regLocus J) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim J))))
  rw [← Category.assoc, ← Iso.app_hom, ← Iso.eq_comp_inv, Category.assoc] at key
  conv_rhs => rw [reassoc_of% key]
  -- the identification `ι^* (sl_s)^* ≅ (sl_t)^*` moved past the pullback of the slice comparison
  conv_rhs => rw [Iso.app_inv, ← Sheaf.pullbackCompIsoOfEq_inv_naturality_assoc]
  -- the end of both sides: the moves of `L` past `ι^*` and past the pullbacks of the footprint maps
  -- as the move past the footprint map of the slice of `t`
  conv_rhs => rw [Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app_assoc]
  conv_rhs => rw [
    Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullback_map_pullbackSheafComposeIso_hom_app_assoc,
    Iso.inv_hom_id_app_assoc, Sheaf.pullbackSheafComposeIso_inv_naturality]
  -- the identification `ι^* (sl_s)^* ≅ (sl_t)^*` of the right side moved before its swap
  conv_rhs => rw [Functor.map_comp (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))),
    Category.assoc, ← reassoc_of% nat]
  simp only [Functor.map_comp, Category.assoc]
  simp only [← Functor.map_comp_assoc]
  -- both sides are now a map twisted by `Λ`, the swap at the slice of `t`, and a map twisted by
  -- `L`; the twisted maps are compared one by one
  dsimp only [Functor.comp_obj]
  refine congrArg₂ (· ≫ ·) (congrArg _ ?_) (whisker_eq _ (eq_whisker (congrArg _ ?_) _))
  · -- the moves of `L` past the pullbacks of the closed strata `Y_J^t`, `Y_J^s` and of the slices
    exact pullbackSheafComposeIso_slice_coherence _ _ _ _ _ _ _
  · -- the identifications of iterated pullbacks of the orientation sheaf of `Y_I`
    exact whisker_eq _ (whisker_eq _ (pullbackCompIsoOfEq_footprint_coherence _ _ _ _ _ _))

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
