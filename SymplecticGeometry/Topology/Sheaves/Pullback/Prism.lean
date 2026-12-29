/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Compose
public import SymplecticGeometry.Topology.Sheaves.Pullback.Comp

/-!
# Pullbacks of sheaves along commutative prisms of continuous maps

For sheaves on topological spaces with values in a concrete category, this file compares
composites of the canonical identifications of iterated pullbacks
`TopCat.Sheaf.pullbackCompIsoOfEq` and `TopCat.Sheaf.pullbackCompIsoOfComm` along commutative
prisms of continuous maps. For sheaves of modules, it deduces how a compatibility of isomorphisms
of twisted sheaves on two spaces passes to subspaces:

* `TopCat.Sheaf.pullbackCompIsoOfEq_prism_of_comm` and
  `TopCat.Sheaf.pullbackCompIsoOfEq_prism_of_comm'`: two identifications of the same iterated
  pullbacks, built along different faces of a prism of commutative squares, agree;
* `TopCat.Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm`: let `Φ` and `Φ'` be
  isomorphisms `Hom(Λ, i^* F) ≅ ψ^* G` and `Hom(Λ', i'^* F') ≅ ψ'^* G'` of sheaves on spaces `C`
  and `C'`, compatible along a map `C' → C` with given isomorphisms of `F'`, `G'` with pullbacks
  of `F`, `G` and with a map `Λ' → Λ`. Restricted along maps `W → C`, `W' → C'` that fit into
  commutative squares, they are compatible in the same way along a map `W' → W`;
* `TopCat.Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm_id`: the case of a single
  module `Λ = Λ'` and the identity map `Λ → Λ`, where neither the hypothesis nor the conclusion
  has a change of twisting line.

The first two are instances of the coherence of the identifications of triple pullbacks, and
follow by `simp` from the lemmas about `TopCat.Sheaf.pullbackCompCompIsoOfEq` in
`SymplecticGeometry.Topology.Sheaves.Pullback.Comp`. The third rewrites with them, with the
naturality of the identifications, and with the coherence lemmas of
`TopCat.Sheaf.pullbackSheafComposeIso` in `SymplecticGeometry.Topology.Sheaves.Compose`. The
fourth is the third for `M = 𝟙 Λ`, where `MonoidalClosed.pre_id` and `sheafCompose_id` remove the
precomposition with `M`.
-/

public section

open CategoryTheory MonoidalClosed

universe w u

namespace TopCat.Sheaf

variable {W' W C' C Z' Z X' Y : TopCat.{w}} {eW : W' ⟶ W} {r : W ⟶ C} {r' : W' ⟶ C'}
  {w : W ⟶ Z} {z : Z ⟶ Y} {w' : W' ⟶ Z'} {z' : Z' ⟶ X'} {eZ : Z' ⟶ Z} {φ : X' ⟶ Y}
  {i : C ⟶ Y} {i' : C' ⟶ X'} {φC : C' ⟶ C}

section Prism

variable {A : Type u} [Category.{w} A] {FA : A → A → Type*} {CA : A → Type w}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA] [Limits.HasColimits A]
  [Limits.HasLimits A] [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- Let `w ≫ z = r ≫ i`, `w' ≫ z' = r' ≫ i'`, `z' ≫ φ = eZ ≫ z`, `eW ≫ w = w' ≫ eZ`,
`eW ≫ r = r' ≫ φC` and `φC ≫ i = i' ≫ φ` be commutative squares of continuous maps. For a sheaf
`F` on `Y`, the two identifications `eW^* w^* z^* F ≅ r'^* i'^* φ^* F` built from
`TopCat.Sheaf.pullbackCompIsoOfEq` agree: one passes through `eW^* r^* i^* F` and
`r'^* φC^* i^* F`, the other through `w'^* eZ^* z^* F` and `w'^* z'^* φ^* F`. -/
theorem pullbackCompIsoOfEq_prism_of_comm (hWC : w ≫ z = r ≫ i) (hWC' : w' ≫ z' = r' ≫ i')
    (sqZ : z' ≫ φ = eZ ≫ z) (sqW : eW ≫ w = w' ≫ eZ) (sqr : eW ≫ r = r' ≫ φC)
    (sqC : φC ≫ i = i' ≫ φ) (F : Y.Sheaf A) :
    (pullback _ eW).map ((pullbackCompIsoOfEq _ hWC).hom.app F ≫
        (pullbackCompIsoOfEq _ (f := r) (g := i) rfl).inv.app F) ≫
      (pullbackCompIsoOfEq _ sqr).hom.app ((pullback _ i).obj F) ≫
      (pullbackCompIsoOfEq _ (f := r') (g := φC) rfl).inv.app ((pullback _ i).obj F) ≫
      (pullback _ r').map ((pullbackCompIsoOfEq _ sqC).hom.app F ≫
        (pullbackCompIsoOfEq _ (f := i') (g := φ) rfl).inv.app F) =
    (pullbackCompIsoOfComm _ sqW).hom.app ((pullback _ z).obj F) ≫
      (pullback _ w').map ((pullbackCompIsoOfComm _ sqZ).inv.app F) ≫
      (pullbackCompIsoOfEq _ hWC').hom.app ((pullback _ φ).obj F) ≫
      (pullbackCompIsoOfEq _ (f := r') (g := i') rfl).inv.app ((pullback _ φ).obj F) := by
  rw [← cancel_mono ((pullbackCompCompIsoOfEq _ (f := r') (g := i') (h := φ) rfl).hom.app F)]
  simp

/-- `pullbackCompIsoOfEq_prism_of_comm` rearranged, for the same six commutative squares: for a
sheaf `F` on `Y`, the two identifications `r'^* i'^* φ^* F ≅ w'^* z'^* φ^* F` built from
`TopCat.Sheaf.pullbackCompIsoOfEq` agree: one passes through `r'^* φC^* i^* F`,
`eW^* r^* i^* F`, `eW^* w^* z^* F` and `w'^* eZ^* z^* F`, the other through
`(r' ≫ i')^* φ^* F`. -/
theorem pullbackCompIsoOfEq_prism_of_comm' (hWC : w ≫ z = r ≫ i) (hWC' : w' ≫ z' = r' ≫ i')
    (sqZ : z' ≫ φ = eZ ≫ z) (sqW : eW ≫ w = w' ≫ eZ) (sqr : eW ≫ r = r' ≫ φC)
    (sqC : φC ≫ i = i' ≫ φ) (F : Y.Sheaf A) :
    (pullback _ r').map ((pullbackCompIsoOfComm _ sqC).inv.app F) ≫
      (pullbackCompIsoOfEq _ (f := r') (g := φC) rfl).hom.app ((pullback _ i).obj F) ≫
      (pullbackCompIsoOfEq _ sqr).inv.app ((pullback _ i).obj F) ≫
      (pullback _ eW).map ((pullbackCompIsoOfEq _ (f := r) (g := i) rfl).hom.app F ≫
        (pullbackCompIsoOfEq _ hWC).inv.app F) ≫
      (pullbackCompIsoOfComm _ sqW).hom.app ((pullback _ z).obj F) ≫
      (pullback _ w').map ((pullbackCompIsoOfComm _ sqZ).inv.app F) =
    (pullbackCompIsoOfEq _ (f := r') (g := i') rfl).hom.app ((pullback _ φ).obj F) ≫
      (pullbackCompIsoOfEq _ hWC').inv.app ((pullback _ φ).obj F) := by
  rw [← cancel_mono ((pullbackCompCompIsoOfEq _ (f := w') (g := z') (h := φ) rfl).hom.app F)]
  simp

end Prism

variable {k : Type w} [CommRing k]

/-- **Restricting a compatibility of isomorphisms of twisted sheaves to subspaces.** On spaces `C`
and `C'`, let `Φ : Hom(Λ, i^* oJ) ≅ ψC^* oI` and `Φ' : Hom(Λ', i'^* oJ') ≅ ψC'^* oI'` be
isomorphisms of sheaves of `k`-modules, where `Hom(Λ, -)` is `sheafCompose _ (ihom Λ)`. Suppose
(`hC`) that `φC^* Φ`, followed by `ψC'^*` of `RI : χ^* oI ≅ oI'`, is `Φ'` preceded by
`i'^*` of `RJ : φ^* oJ ≅ oJ'` inside the twist and by the precomposition with `M : Λ' ⟶ Λ`,
the iterated pullbacks being identified along `φC ≫ i = i' ≫ φ` and `φC ≫ ψC = ψC' ≫ χ`.

Restrict `Φ` along `r : W ⟶ C` to an isomorphism `Hom(Λ, w^* z^* oJ) ≅ ψ^* zI^* oI`, through
the squares `w ≫ z = r ≫ i` and `ψ ≫ zI = r ≫ ψC`, and `Φ'` along `r' : W' ⟶ C'` in the same
way, and let `RJ` and `RI` induce `z'^* oJ' ≅ eZ^* z^* oJ` and `zI'^* oI' ≅ eI^* zI^* oI`
through the squares `z' ≫ φ = eZ ≫ z` and `zI' ≫ χ = eI ≫ zI`. Then the restrictions satisfy
the same compatibility along `eW : W' ⟶ W`, for the squares `eW ≫ w = w' ≫ eZ`,
`eW ≫ ψ = ψ' ≫ eI` and `eW ≫ r = r' ≫ φC`. -/
theorem pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm {ZI' ZI XI' XI : TopCat.{w}}
    {ψC : C ⟶ XI} {ψC' : C' ⟶ XI'}
    {χ : XI' ⟶ XI} {ψ : W ⟶ ZI} {zI : ZI ⟶ XI} {ψ' : W' ⟶ ZI'} {zI' : ZI' ⟶ XI'}
    {eI : ZI' ⟶ ZI} (hWC : w ≫ z = r ≫ i) (hWC' : w' ≫ z' = r' ≫ i')
    (sqZ : z' ≫ φ = eZ ≫ z) (sqW : eW ≫ w = w' ≫ eZ) (sqr : eW ≫ r = r' ≫ φC)
    (sqC : φC ≫ i = i' ≫ φ) (hψ : ψ ≫ zI = r ≫ ψC) (hψ' : ψ' ≫ zI' = r' ≫ ψC')
    (sqI : zI' ≫ χ = eI ≫ zI) (sqWψ : eW ≫ ψ = ψ' ≫ eI) (sqCψ : φC ≫ ψC = ψC' ≫ χ)
    (Λ Λ' : ModuleCat.{w} k) [Limits.PreservesFilteredColimits (ihom Λ)]
    [Limits.PreservesFilteredColimits (ihom Λ')] (M : Λ' ⟶ Λ)
    (oJ : Y.Sheaf (ModuleCat.{w} k)) (oJ' : X'.Sheaf (ModuleCat.{w} k))
    (oI : XI.Sheaf (ModuleCat.{w} k)) (oI' : XI'.Sheaf (ModuleCat.{w} k))
    (RJ : (pullback _ φ).obj oJ ≅ oJ') (RI : (pullback _ χ).obj oI ≅ oI')
    (Φ : (sheafCompose _ (ihom Λ)).obj ((pullback _ i).obj oJ) ≅ (pullback _ ψC).obj oI)
    (Φ' : (sheafCompose _ (ihom Λ')).obj ((pullback _ i').obj oJ') ≅ (pullback _ ψC').obj oI')
    (hC : (pullback _ φC).map Φ.hom ≫ (pullbackCompIsoOfComm _ sqCψ).hom.app oI ≫
        (pullback _ ψC').map RI.hom =
      (pullbackSheafComposeIso (ihom Λ) φC).hom.app ((pullback _ i).obj oJ) ≫
        (sheafCompose _ (ihom Λ)).map ((pullbackCompIsoOfEq _ sqC).hom.app oJ ≫
          (pullbackCompIsoOfEq _ (f := i') (g := φ) rfl).inv.app oJ ≫ (pullback _ i').map RJ.hom) ≫
        (sheafCompose_map _ (pre M)).app ((pullback _ i').obj oJ') ≫ Φ'.hom) :
    (pullback _ eW).map ((sheafCompose _ (ihom Λ)).mapIso
          ((pullbackCompIsoOfEq _ hWC).app _ ≪≫
            (pullbackCompIsoOfEq _ (f := r) (g := i) rfl).symm.app _) ≪≫
        (pullbackSheafComposeIso (ihom Λ) r).symm.app _ ≪≫ (pullback _ r).mapIso Φ ≪≫
        (pullbackCompIsoOfEq _ (f := r) (g := ψC) rfl).app _ ≪≫
        (pullbackCompIsoOfEq _ hψ).symm.app _).hom ≫
      (pullbackCompIsoOfComm _ sqWψ).hom.app ((pullback _ zI).obj oI) ≫
      (pullback _ ψ').map ((pullback _ zI').mapIso RI.symm ≪≫
        (pullbackCompIsoOfComm _ sqI).app oI).inv =
    (pullbackSheafComposeIso (ihom Λ) eW).hom.app ((pullback _ w).obj ((pullback _ z).obj oJ)) ≫
      (sheafCompose _ (ihom Λ)).map ((pullbackCompIsoOfComm _ sqW).hom.app ((pullback _ z).obj oJ) ≫
        (pullback _ w').map ((pullback _ z').mapIso RJ.symm ≪≫
          (pullbackCompIsoOfComm _ sqZ).app oJ).inv) ≫
      (sheafCompose_map _ (pre M)).app ((pullback _ w').obj ((pullback _ z').obj oJ')) ≫
      ((sheafCompose _ (ihom Λ')).mapIso
          ((pullbackCompIsoOfEq _ hWC').app _ ≪≫
            (pullbackCompIsoOfEq _ (f := r') (g := i') rfl).symm.app _) ≪≫
        (pullbackSheafComposeIso (ihom Λ') r').symm.app _ ≪≫ (pullback _ r').mapIso Φ' ≪≫
        (pullbackCompIsoOfEq _ (f := r') (g := ψC') rfl).app _ ≪≫
        (pullbackCompIsoOfEq _ hψ').symm.app _).hom := by
  rw [← cancel_epi ((pullbackSheafComposeIso (ihom Λ) eW).inv.app
    ((pullback _ w).obj ((pullback _ z).obj oJ))), Iso.inv_hom_id_app_assoc]
  simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom,
    Iso.app_inv, Iso.symm_hom, Iso.symm_inv, Functor.map_comp, Category.assoc]
  have hC' : (pullbackSheafComposeIso (ihom Λ) φC).inv.app ((pullback _ i).obj oJ) ≫
      (pullback _ φC).map Φ.hom =
    (sheafCompose _ (ihom Λ)).map ((pullbackCompIsoOfEq _ sqC).hom.app oJ ≫
        (pullbackCompIsoOfEq _ (f := i') (g := φ) rfl).inv.app oJ ≫ (pullback _ i').map RJ.hom) ≫
      (sheafCompose_map _ (pre M)).app ((pullback _ i').obj oJ') ≫ Φ'.hom ≫
      (pullback _ ψC').map RI.inv ≫ (pullbackCompIsoOfComm _ sqCψ).inv.app oI := by
    rw [← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom, ← reassoc_of% hC]
    simp
  rw [pullbackSheafComposeIso_inv_naturality_assoc, pullbackSheafComposeIso_inv_naturality_assoc]
  simp only [Functor.comp_obj]
  rw [pullbackSheafComposeIso_inv_app_comp_pullback_map_inv_app_of_comm_assoc (ihom Λ) sqr,
    ← pullbackCompIsoOfEq_inv_naturality_assoc,
    ← pullbackCompIsoOfEq_hom_naturality_assoc, ← Functor.map_comp_assoc (pullback _ r'), hC']
  simp only [Functor.map_comp, Category.assoc]
  rw [pullbackSheafComposeIso_inv_naturality_assoc, pullbackSheafComposeIso_inv_naturality_assoc,
    pullbackSheafComposeIso_inv_naturality_assoc,
    pullbackSheafComposeIso_inv_app_comp_pullback_map_sheafCompose_map_app_assoc,
    ← (sheafCompose_map _ (pre M)).naturality_assoc,
    ← (sheafCompose_map _ (pre M)).naturality_assoc]
  -- the identifications of pullbacks of `oJ`, with `RJ` moved past them
  have hJ := congrArg (sheafCompose _ (ihom Λ)).map
    (pullbackCompIsoOfEq_prism_of_comm hWC hWC' sqZ sqW sqr sqC oJ =≫
      (pullback _ r').map ((pullback _ i').map RJ.hom))
  have hn := congrArg (sheafCompose _ (ihom Λ)).map
    ((pullbackCompIsoOfEq_hom_naturality_assoc hWC' RJ.hom _).trans
      (whisker_eq _ (pullbackCompIsoOfEq_inv_naturality (f := r') (g := i') rfl RJ.hom)))
  simp only [Functor.map_comp, Category.assoc] at hJ hn
  rw [reassoc_of% hn, reassoc_of% hJ]
  -- the identifications of pullbacks of `oI`, with `RI` moved past them
  have hI := pullbackCompIsoOfEq_prism_of_comm' hψ hψ' sqI sqWψ sqr sqCψ oI
  simp only [Functor.map_comp, Category.assoc] at hI
  rw [reassoc_of% hI, pullbackCompIsoOfEq_hom_naturality_assoc,
    pullbackCompIsoOfEq_inv_naturality_assoc, ← Functor.map_comp (pullback _ ψ'),
    ← Functor.map_comp (pullback _ zI'), Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- `pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm` for a single twisting line: `Φ` and `Φ'`
are both twisted by `Hom(Λ, -)` and `M = 𝟙 Λ`. If `φC^* Φ`, followed by `ψC'^*` of `RI`, is `Φ'`
preceded by `i'^*` of `RJ` inside the twist (`hC`), then the restrictions of `Φ` along `r` and of
`Φ'` along `r'` satisfy the same compatibility along `eW`, again with no change of twisting
line. -/
theorem pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm_id {ZI' ZI XI' XI : TopCat.{w}}
    {ψC : C ⟶ XI} {ψC' : C' ⟶ XI'}
    {χ : XI' ⟶ XI} {ψ : W ⟶ ZI} {zI : ZI ⟶ XI} {ψ' : W' ⟶ ZI'} {zI' : ZI' ⟶ XI'}
    {eI : ZI' ⟶ ZI} (hWC : w ≫ z = r ≫ i) (hWC' : w' ≫ z' = r' ≫ i')
    (sqZ : z' ≫ φ = eZ ≫ z) (sqW : eW ≫ w = w' ≫ eZ) (sqr : eW ≫ r = r' ≫ φC)
    (sqC : φC ≫ i = i' ≫ φ) (hψ : ψ ≫ zI = r ≫ ψC) (hψ' : ψ' ≫ zI' = r' ≫ ψC')
    (sqI : zI' ≫ χ = eI ≫ zI) (sqWψ : eW ≫ ψ = ψ' ≫ eI) (sqCψ : φC ≫ ψC = ψC' ≫ χ)
    (Λ : ModuleCat.{w} k) [Limits.PreservesFilteredColimits (ihom Λ)]
    (oJ : Y.Sheaf (ModuleCat.{w} k)) (oJ' : X'.Sheaf (ModuleCat.{w} k))
    (oI : XI.Sheaf (ModuleCat.{w} k)) (oI' : XI'.Sheaf (ModuleCat.{w} k))
    (RJ : (pullback _ φ).obj oJ ≅ oJ') (RI : (pullback _ χ).obj oI ≅ oI')
    (Φ : (sheafCompose _ (ihom Λ)).obj ((pullback _ i).obj oJ) ≅ (pullback _ ψC).obj oI)
    (Φ' : (sheafCompose _ (ihom Λ)).obj ((pullback _ i').obj oJ') ≅ (pullback _ ψC').obj oI')
    (hC : (pullback _ φC).map Φ.hom ≫ (pullbackCompIsoOfComm _ sqCψ).hom.app oI ≫
        (pullback _ ψC').map RI.hom =
      (pullbackSheafComposeIso (ihom Λ) φC).hom.app ((pullback _ i).obj oJ) ≫
        (sheafCompose _ (ihom Λ)).map ((pullbackCompIsoOfEq _ sqC).hom.app oJ ≫
          (pullbackCompIsoOfEq _ (f := i') (g := φ) rfl).inv.app oJ ≫ (pullback _ i').map RJ.hom) ≫
        Φ'.hom) :
    (pullback _ eW).map ((sheafCompose _ (ihom Λ)).mapIso
          ((pullbackCompIsoOfEq _ hWC).app _ ≪≫
            (pullbackCompIsoOfEq _ (f := r) (g := i) rfl).symm.app _) ≪≫
        (pullbackSheafComposeIso (ihom Λ) r).symm.app _ ≪≫ (pullback _ r).mapIso Φ ≪≫
        (pullbackCompIsoOfEq _ (f := r) (g := ψC) rfl).app _ ≪≫
        (pullbackCompIsoOfEq _ hψ).symm.app _).hom ≫
      (pullbackCompIsoOfComm _ sqWψ).hom.app ((pullback _ zI).obj oI) ≫
      (pullback _ ψ').map ((pullback _ zI').mapIso RI.symm ≪≫
        (pullbackCompIsoOfComm _ sqI).app oI).inv =
    (pullbackSheafComposeIso (ihom Λ) eW).hom.app ((pullback _ w).obj ((pullback _ z).obj oJ)) ≫
      (sheafCompose _ (ihom Λ)).map ((pullbackCompIsoOfComm _ sqW).hom.app ((pullback _ z).obj oJ) ≫
        (pullback _ w').map ((pullback _ z').mapIso RJ.symm ≪≫
          (pullbackCompIsoOfComm _ sqZ).app oJ).inv) ≫
      ((sheafCompose _ (ihom Λ)).mapIso
          ((pullbackCompIsoOfEq _ hWC').app _ ≪≫
            (pullbackCompIsoOfEq _ (f := r') (g := i') rfl).symm.app _) ≪≫
        (pullbackSheafComposeIso (ihom Λ) r').symm.app _ ≪≫ (pullback _ r').mapIso Φ' ≪≫
        (pullbackCompIsoOfEq _ (f := r') (g := ψC') rfl).app _ ≪≫
        (pullbackCompIsoOfEq _ hψ').symm.app _).hom := by
  have key := pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm hWC hWC' sqZ sqW sqr sqC hψ hψ'
    sqI sqWψ sqCψ Λ Λ (𝟙 Λ) oJ oJ' oI oI' RJ RI Φ Φ'
    (by rwa [pre_id, sheafCompose_id, NatTrans.id_app, Category.id_comp])
  rwa [pre_id, sheafCompose_id, NatTrans.id_app, Category.id_comp] at key

end TopCat.Sheaf

end
