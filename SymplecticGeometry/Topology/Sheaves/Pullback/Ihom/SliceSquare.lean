/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Compose.ModuleCat
public import SymplecticGeometry.Topology.Sheaves.Pullback.Comp
import SymplecticGeometry.Topology.Sheaves.Pullback.Basic

/-!
# Pulling back a twisted square of sheaves along a map of squares

Consider two diagrams of the same shape in `TopCat`, an outer one and an inner one,

`X_J ←i– C –ψ_C→ X_I` and `X'_J ←i'– C' –ψ_C'→ X'_I`,

related by maps `ι : C' → C`, `j_J : X'_J → X_J` and `j_I : X'_I → X_I` with `i' ≫ j_J = ι ≫ i`
and `ψ_C' ≫ j_I = ι ≫ ψ_C`, sheaves of modules `o_J`, `o_I` on `X_J`, `X_I` and `o'_J`, `o'_I` on
`X'_J`, `X'_I` with morphisms `b_J : j_J^* o_J ⟶ o'_J`, `b_I : j_I^* o_I ⟶ o'_I`, and morphisms
`N : Hom(L, i^* o_J) ⟶ ψ_C^* o_I` and `N' : Hom(L, i'^* o'_J) ⟶ ψ_C'^* o'_I` for a twist
`Hom(L, -) = ihom L`. An equation `H` on `C'` says that `ι^* N`, followed by `b_I`, is `n` times
`b_J` inside the twist followed by `N'`.

Let now `κ : P → C` and `κ' : P' → C'` be maps that factor through parts `p_J : P → Y_J`,
`y_J : Y_J → X_J` (and the same with primes), with footprint maps `ψ : P → Y_I`, `ψ' : P' → Y'_I`
into parts `y_I : Y_I → X_I`, `y'_I : Y'_I → X'_I`, and let `φ : P' → P`, `φ_J : Y'_J → Y_J` and
`φ_I : Y'_I → Y_I` be maps compatible with all of these. Then the restrictions of `N` and `N'`
to `P` and `P'` (the pullbacks along `κ`, `κ'` between the identifications of iterated
pullbacks) satisfy the same equation, read on `P'` through `φ`:
`pullback_map_sheafCompose_ihom_comp_eq_zsmul_of_comm`.

This is the step that carries the sign of a slice comparison of the regular loci of an implicit
atlas to the slices of the closed strata of a stratification. The identifications of iterated
pullbacks are compared by `pullbackCompIsoOfComm_inv_app_comp_pullback_map_of_comm` and
`pullback_map_comp_pullbackCompIsoOfComm_hom_app_comp_pullback_map_of_comm`, through Tau Ceti's
`TopCat.Sheaf.pullbackCompIsoOfEq` and its triple form `TopCat.Sheaf.pullbackCompCompIsoOfEq`.

`TopCat.Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm` (`Sheaves/Pullback/Prism.lean`)
restricts compatibilities of the same shape, but between isomorphisms, possibly with a change of
the twisting module and without a sign; the statement here allows any morphisms `N`, `N'`,
`b_J`, `b_I` and an integer factor `n`, which is how the sign `(-1) ^ dim E_(J∖I)` of the slice
comparisons of the boundary atlas enters.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

universe u

namespace TopCat.Sheaf

variable {k : Type u} [CommRing k]
  {P' P C' C YJ YJ' XJ XJ' YI YI' XI XI' : TopCat.{u}}
  {φ : P' ⟶ P} {κ : P ⟶ C} {κ' : P' ⟶ C'} {ι : C' ⟶ C}
  {pJ : P ⟶ YJ} {pJ' : P' ⟶ YJ'} {yJ : YJ ⟶ XJ} {yJ' : YJ' ⟶ XJ'} {jJ : XJ' ⟶ XJ}
  {φJ : YJ' ⟶ YJ} {i : C ⟶ XJ} {i' : C' ⟶ XJ'}
  {ψ : P ⟶ YI} {ψ' : P' ⟶ YI'} {ψC : C ⟶ XI} {ψC' : C' ⟶ XI'} {yI : YI ⟶ XI}
  {yI' : YI' ⟶ XI'} {jI : XI' ⟶ XI} {φI : YI' ⟶ YI}

/-- **The footprint side of a map of squares.** For maps as in the module docstring, the
identification `φ^* κ^* ψ_C^* F ≅ κ'^* ι^* ψ_C^* F`, followed by `φ^*` of the identification
`κ^* ψ_C^* F ≅ ψ^* y_I^* F` and by the identifications `φ^* ψ^* y_I^* F ≅ ψ'^* φ_I^* y_I^* F ≅
ψ'^* y'_I^* j_I^* F`, is `κ'^*` of the identification `ι^* ψ_C^* F ≅ ψ_C'^* j_I^* F` followed by
the identification `κ'^* ψ_C'^* j_I^* F ≅ ψ'^* y'_I^* j_I^* F`. -/
theorem pullbackCompIsoOfComm_inv_app_comp_pullback_map_of_comm (hsq : φ ≫ κ = κ' ≫ ι)
    (hYI : yI' ≫ jI = φI ≫ yI) (hψ : ψ' ≫ φI = φ ≫ ψ) (hfoot : ψ ≫ yI = κ ≫ ψC)
    (hfoot' : ψ' ≫ yI' = κ' ≫ ψC') (hιf : ψC' ≫ jI = ι ≫ ψC) (F : XI.Sheaf (ModuleCat.{u} k)) :
    (pullbackCompIsoOfComm (ModuleCat.{u} k) hsq).inv.app ((pullback _ ψC).obj F) ≫
      (pullback _ φ).map ((pullbackCompIsoOfEq _ (f := κ) (g := ψC) rfl).hom.app F ≫
        (pullbackCompIsoOfEq _ hfoot).inv.app F) ≫
      (pullbackCompIsoOfComm (ModuleCat.{u} k) hψ).inv.app ((pullback _ yI).obj F) ≫
      (pullback _ ψ').map ((pullbackCompIsoOfComm (ModuleCat.{u} k) hYI).inv.app F) =
    (pullback _ κ').map ((pullbackCompIsoOfComm (ModuleCat.{u} k) hιf.symm).hom.app F) ≫
      (pullbackCompIsoOfEq _ (f := κ') (g := ψC') rfl).hom.app ((pullback _ jI).obj F) ≫
        (pullbackCompIsoOfEq _ hfoot').inv.app ((pullback _ jI).obj F) := by
  rw [← cancel_mono ((pullbackCompCompIsoOfEq _ (f := ψ') (g := yI') (h := jI) rfl).hom.app F)]
  simp only [pullbackCompIsoOfComm_hom_app, pullbackCompIsoOfComm_inv_app, Functor.map_comp,
    Category.assoc, pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app,
    pullback_map_pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app,
    pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app, pullbackCompIsoOfEq_hom_app_comp_hom_app]

/-- **The inner side of a map of squares.** For maps as in the module docstring, `φ^*` of the
identification `p_J^* y_J^* F ≅ κ^* i^* F`, followed by the identification
`φ^* κ^* i^* F ≅ κ'^* ι^* i^* F` and by `κ'^*` of the identification
`ι^* i^* F ≅ i'^* j_J^* F`, is the identification
`φ^* p_J^* y_J^* F ≅ p'_J^* φ_J^* y_J^* F ≅ p'_J^* y'_J^* j_J^* F` followed by the identification
`p'_J^* y'_J^* j_J^* F ≅ κ'^* i'^* j_J^* F`. -/
theorem pullback_map_comp_pullbackCompIsoOfComm_hom_app_comp_pullback_map_of_comm
    (hsq : φ ≫ κ = κ' ≫ ι) (hP : pJ' ≫ φJ = φ ≫ pJ) (hYJ : yJ' ≫ jJ = φJ ≫ yJ)
    (hκ : κ ≫ i = pJ ≫ yJ) (hκ' : κ' ≫ i' = pJ' ≫ yJ') (hι : i' ≫ jJ = ι ≫ i)
    (F : XJ.Sheaf (ModuleCat.{u} k)) :
    (pullback _ φ).map ((pullbackCompIsoOfEq _ (f := pJ) (g := yJ) rfl).hom.app F ≫
        (pullbackCompIsoOfEq _ hκ).inv.app F) ≫
      (pullbackCompIsoOfComm (ModuleCat.{u} k) hsq).hom.app ((pullback _ i).obj F) ≫
      (pullback _ κ').map ((pullbackCompIsoOfComm (ModuleCat.{u} k) hι.symm).hom.app F) =
    (pullbackCompIsoOfComm (ModuleCat.{u} k) hP).inv.app ((pullback _ yJ).obj F) ≫
      (pullback _ pJ').map ((pullbackCompIsoOfComm (ModuleCat.{u} k) hYJ).inv.app F) ≫
      (pullbackCompIsoOfEq _ (f := pJ') (g := yJ') rfl).hom.app ((pullback _ jJ).obj F) ≫
        (pullbackCompIsoOfEq _ hκ').inv.app ((pullback _ jJ).obj F) := by
  rw [← cancel_mono ((pullbackCompCompIsoOfEq _ (f := κ') (g := i') (h := jJ) rfl).hom.app F)]
  simp only [pullbackCompIsoOfComm_hom_app, pullbackCompIsoOfComm_inv_app, Functor.map_comp,
    Category.assoc, pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app,
    pullback_map_pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app,
    pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app, pullbackCompIsoOfEq_hom_app_comp_hom_app]

variable (L : ModuleCat.{u} k) [Limits.PreservesFilteredColimits (ihom L)]

/-- **Pulling back a twisted square along a map of squares.** With the maps, sheaves and
morphisms of the module docstring, suppose that on `C'`, `ι^* N` followed by the identification
`ι^* ψ_C^* o_I ≅ ψ_C'^* j_I^* o_I` and by `ψ_C'^* b_I` is `n` times the move of the twist past
`ι^*`, followed by the twist of the identification `ι^* i^* o_J ≅ i'^* j_J^* o_J` and of
`i'^* b_J`, and by `N'`. Then the same holds on `P'` for the restrictions of `N` and `N'` to `P`
and `P'`: `φ^*` of the restriction of `N`, followed by the identification
`φ^* ψ^* y_I^* o_I ≅ ψ'^* y'_I^* j_I^* o_I` and by `ψ'^* y'_I^* b_I`, is `n` times the move of
the twist past `φ^*`, followed by the twist of the identification
`φ^* p_J^* y_J^* o_J ≅ p'_J^* y'_J^* j_J^* o_J` and of `p'_J^* y'_J^* b_J`, and by the
restriction of `N'`. Here the restriction of `N` is the twist of `p_J^* y_J^* o_J ≅ κ^* i^* o_J`,
the move of the twist past `κ^*`, `κ^* N` and `κ^* ψ_C^* o_I ≅ ψ^* y_I^* o_I`, and the same for
`N'`. -/
theorem pullback_map_sheafCompose_ihom_comp_eq_zsmul_of_comm (hsq : φ ≫ κ = κ' ≫ ι)
    (hP : pJ' ≫ φJ = φ ≫ pJ) (hYJ : yJ' ≫ jJ = φJ ≫ yJ)
    (hYI : yI' ≫ jI = φI ≫ yI) (hψ : ψ' ≫ φI = φ ≫ ψ) (hκ : κ ≫ i = pJ ≫ yJ)
    (hκ' : κ' ≫ i' = pJ' ≫ yJ') (hfoot : ψ ≫ yI = κ ≫ ψC) (hfoot' : ψ' ≫ yI' = κ' ≫ ψC')
    (hι : i' ≫ jJ = ι ≫ i) (hιf : ψC' ≫ jI = ι ≫ ψC)
    {oJ : XJ.Sheaf (ModuleCat.{u} k)} {oJ' : XJ'.Sheaf (ModuleCat.{u} k)}
    {oI : XI.Sheaf (ModuleCat.{u} k)} {oI' : XI'.Sheaf (ModuleCat.{u} k)}
    (bJ : (pullback _ jJ).obj oJ ⟶ oJ') (bI : (pullback _ jI).obj oI ⟶ oI')
    (N : (sheafCompose _ (ihom L)).obj ((pullback _ i).obj oJ) ⟶ (pullback _ ψC).obj oI)
    (N' : (sheafCompose _ (ihom L)).obj ((pullback _ i').obj oJ') ⟶ (pullback _ ψC').obj oI')
    (n : ℤ)
    (H : (pullback _ ι).map N ≫ (pullbackCompIsoOfComm _ hιf.symm).hom.app oI ≫
        (pullback _ ψC').map bI =
      n • ((pullbackSheafComposeIso (ihom L) ι).hom.app ((pullback _ i).obj oJ) ≫
        (sheafCompose _ (ihom L)).map ((pullbackCompIsoOfComm _ hι.symm).hom.app oJ ≫
          (pullback _ i').map bJ) ≫ N')) :
    (pullback _ φ).map ((sheafCompose _ (ihom L)).map
          ((pullbackCompIsoOfEq _ (f := pJ) (g := yJ) rfl).hom.app oJ ≫
            (pullbackCompIsoOfEq _ hκ).inv.app oJ) ≫
        (pullbackSheafComposeIso (ihom L) κ).inv.app ((pullback _ i).obj oJ) ≫
        (pullback _ κ).map N ≫
        (pullbackCompIsoOfEq _ (f := κ) (g := ψC) rfl).hom.app oI ≫
        (pullbackCompIsoOfEq _ hfoot).inv.app oI) ≫
      (pullbackCompIsoOfComm _ hψ).inv.app ((pullback _ yI).obj oI) ≫
      (pullback _ ψ').map ((pullbackCompIsoOfComm _ hYI).inv.app oI ≫ (pullback _ yI').map bI) =
    n • ((pullbackSheafComposeIso (ihom L) φ).hom.app
          ((pullback _ pJ).obj ((pullback _ yJ).obj oJ)) ≫
      (sheafCompose _ (ihom L)).map ((pullbackCompIsoOfComm _ hP).inv.app ((pullback _ yJ).obj oJ) ≫
        (pullback _ pJ').map ((pullbackCompIsoOfComm _ hYJ).inv.app oJ ≫
          (pullback _ yJ').map bJ)) ≫
      ((sheafCompose _ (ihom L)).map
          ((pullbackCompIsoOfEq _ (f := pJ') (g := yJ') rfl).hom.app oJ' ≫
            (pullbackCompIsoOfEq _ hκ').inv.app oJ') ≫
        (pullbackSheafComposeIso (ihom L) κ').inv.app ((pullback _ i').obj oJ') ≫
        (pullback _ κ').map N' ≫
        (pullbackCompIsoOfEq _ (f := κ') (g := ψC') rfl).hom.app oI' ≫
        (pullbackCompIsoOfEq _ hfoot').inv.app oI')) := by
  -- the footprint side: move `bI` to the end and compare the identifications
  have hF : (pullbackCompIsoOfComm (ModuleCat.{u} k) hsq).inv.app ((pullback _ ψC).obj oI) ≫
      (pullback _ φ).map ((pullbackCompIsoOfEq _ (f := κ) (g := ψC) rfl).hom.app oI ≫
        (pullbackCompIsoOfEq _ hfoot).inv.app oI) ≫
      (pullbackCompIsoOfComm _ hψ).inv.app ((pullback _ yI).obj oI) ≫
      (pullback _ ψ').map ((pullbackCompIsoOfComm _ hYI).inv.app oI ≫ (pullback _ yI').map bI) =
      (pullback _ κ').map ((pullbackCompIsoOfComm _ hιf.symm).hom.app oI ≫
        (pullback _ ψC').map bI) ≫
      (pullbackCompIsoOfEq _ (f := κ') (g := ψC') rfl).hom.app oI' ≫
        (pullbackCompIsoOfEq _ hfoot').inv.app oI' := by
    have := pullbackCompIsoOfComm_inv_app_comp_pullback_map_of_comm hsq hYI hψ hfoot hfoot' hιf oI
    simp only [Functor.map_comp, Category.assoc] at this ⊢
    rw [pullbackCompIsoOfEq_hom_naturality_assoc, pullbackCompIsoOfEq_inv_naturality,
      ← reassoc_of% this]
  -- the twist side: move `bJ` to the end and use the inner side
  have hT : (pullback _ φ).map ((sheafCompose _ (ihom L)).map
          ((pullbackCompIsoOfEq _ (f := pJ) (g := yJ) rfl).hom.app oJ ≫
            (pullbackCompIsoOfEq _ hκ).inv.app oJ)) ≫
        (pullback _ φ).map ((pullbackSheafComposeIso (ihom L) κ).inv.app ((pullback _ i).obj oJ)) ≫
        (pullbackCompIsoOfComm (ModuleCat.{u} k) hsq).hom.app
          ((sheafCompose _ (ihom L)).obj ((pullback _ i).obj oJ)) ≫
        (pullback _ κ').map ((pullbackSheafComposeIso (ihom L) ι).hom.app ((pullback _ i).obj oJ) ≫
          (sheafCompose _ (ihom L)).map ((pullbackCompIsoOfComm _ hι.symm).hom.app oJ ≫
            (pullback _ i').map bJ)) =
      (pullbackSheafComposeIso (ihom L) φ).hom.app
          ((pullback _ pJ).obj ((pullback _ yJ).obj oJ)) ≫
        (sheafCompose _ (ihom L)).map ((pullbackCompIsoOfComm _ hP).inv.app
            ((pullback _ yJ).obj oJ) ≫
          (pullback _ pJ').map ((pullbackCompIsoOfComm _ hYJ).inv.app oJ ≫
            (pullback _ yJ').map bJ)) ≫
        (sheafCompose _ (ihom L)).map
          ((pullbackCompIsoOfEq _ (f := pJ') (g := yJ') rfl).hom.app oJ' ≫
            (pullbackCompIsoOfEq _ hκ').inv.app oJ') ≫
        (pullbackSheafComposeIso (ihom L) κ').inv.app ((pullback _ i').obj oJ') := by
    -- the inner identifications, with `bJ` moved to the end
    have hI : (pullback _ φ).map ((pullbackCompIsoOfEq _ (f := pJ) (g := yJ) rfl).hom.app oJ ≫
          (pullbackCompIsoOfEq _ hκ).inv.app oJ) ≫
        (pullbackCompIsoOfComm (ModuleCat.{u} k) hsq).hom.app ((pullback _ i).obj oJ) ≫
        (pullback _ κ').map ((pullbackCompIsoOfComm (ModuleCat.{u} k) hι.symm).hom.app oJ ≫
          (pullback _ i').map bJ) =
        (pullbackCompIsoOfComm (ModuleCat.{u} k) hP).inv.app ((pullback _ yJ).obj oJ) ≫
          (pullback _ pJ').map ((pullbackCompIsoOfComm (ModuleCat.{u} k) hYJ).inv.app oJ ≫
            (pullback _ yJ').map bJ) ≫
          (pullbackCompIsoOfEq _ (f := pJ') (g := yJ') rfl).hom.app oJ' ≫
            (pullbackCompIsoOfEq _ hκ').inv.app oJ' := by
      have := pullback_map_comp_pullbackCompIsoOfComm_hom_app_comp_pullback_map_of_comm hsq hP hYJ
        hκ hκ' hι oJ
      simp only [Functor.map_comp, Category.assoc] at this ⊢
      rw [pullbackCompIsoOfEq_hom_naturality_assoc, pullbackCompIsoOfEq_inv_naturality,
        ← reassoc_of% this]
    have h1 := (Iso.inv_comp_eq ((pullbackSheafComposeIso (ihom L) φ).app _)).1
      (pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app (ihom L) hsq
        ((pullback _ i).obj oJ))
    have h2 := pullbackCompIsoOfEq_inv_app_comp_pullback_map_pullbackSheafComposeIso_hom_app
      (ihom L) (f := κ') (g := ι) rfl ((pullback _ i).obj oJ)
    have hI' := congrArg (sheafCompose (Opens.grothendieckTopology P') (ihom L)).map hI
    rw [pullbackCompIsoOfComm_hom_app (w := hsq)] at hI'
    simp only [Functor.map_comp, Category.assoc] at hI' h1 ⊢
    rw [pullbackCompIsoOfComm_hom_app (w := hsq)]
    simp only [Category.assoc]
    rw [reassoc_of% h1, reassoc_of% h2, Iso.inv_hom_id_app_assoc]
    simp only [Iso.app_hom,
      pullbackSheafComposeIso_inv_naturality_assoc, pullbackSheafComposeIso_inv_naturality]
    -- `erw`: the naturality square of `pullbackSheafComposeIso (ihom L) φ` is stated for the
    -- composite functors, which `rw` does not match against the applied form of the goal
    erw [(pullbackSheafComposeIso (ihom L) φ).hom.naturality_assoc,
      (pullbackSheafComposeIso (ihom L) φ).hom.naturality_assoc]
    simp only [Functor.comp_map, Functor.comp_obj]
    rw [reassoc_of% hI']
  have hH := congrArg (pullback (ModuleCat.{u} k) κ').map H
  have hN : (pullback (ModuleCat.{u} k) φ).map ((pullback _ κ).map N) =
      (pullbackCompIsoOfComm (ModuleCat.{u} k) hsq).hom.app _ ≫
        (pullback _ κ').map ((pullback _ ι).map N) ≫
        (pullbackCompIsoOfComm (ModuleCat.{u} k) hsq).inv.app _ :=
    (NatIso.naturality_2 (pullbackCompIsoOfComm (ModuleCat.{u} k) hsq) N).symm
  simp only [Functor.map_comp, Functor.map_zsmul, Category.assoc] at hF hT hH ⊢
  rw [hN]
  simp only [Category.assoc]
  rw [hF, reassoc_of% hH]
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc]
  rw [reassoc_of% hT]

end TopCat.Sheaf

end
