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
* `TopCat.Sheaf.pullbackCompIsoOfComm_symm_app_trans_pullback_mapIso_comp`: for maps
  `Z₀ → Z₁ → Z₂` lying over maps `X₀ → X₁ → X₂`, the restriction to `Z₀` of a composite of
  isomorphisms `φ₀^* F₁ ≅ F₀` and `φ₁^* F₂ ≅ F₁` is the composite of their restrictions, and
  `TopCat.Sheaf.pullbackCompIsoOfComm_symm_app_trans_pullback_mapIso_pullbackIdIso`: the
  restriction of `(𝟙 X)^* F ≅ F` to `Z` is `(𝟙 Z)^* (i^* F) ≅ i^* F`;
* `TopCat.Sheaf.pullbackSheafComposeIso_app_trans_sheafCompose_mapIso_comp`: for sheaves of
  modules, the twist `Hom(Λ, -)` of a composite of isomorphisms `ψ₀^* O₁ ≅ O₀` and
  `ψ₁^* O₂ ≅ O₁`, moved past the pullbacks, is the composite of their twists;
* `TopCat.Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm`: let `Φ` and `Φ'` be
  isomorphisms `Hom(Λ, i^* F) ≅ ψ^* G` and `Hom(Λ', i'^* F') ≅ ψ'^* G'` of sheaves on spaces `C`
  and `C'`, compatible along a map `C' → C` with given isomorphisms of `F'`, `G'` with pullbacks
  of `F`, `G` and with a map `Λ' → Λ`. Restricted along maps `W → C`, `W' → C'` that fit into
  commutative squares, they are compatible in the same way along a map `W' → W`;
* `TopCat.Sheaf.pullback_map_hom_comp_pullbackCompIsoOfComm_of_comm_id`: the case of a single
  module `Λ = Λ'` and the identity map `Λ → Λ`, where neither the hypothesis nor the conclusion
  has a change of twisting line.

The prism lemmas are instances of the coherence of the identifications of triple pullbacks, and
follow by `simp` from the lemmas about `TopCat.Sheaf.pullbackCompCompIsoOfEq` in
`SymplecticGeometry.Topology.Sheaves.Pullback.Comp`. So does the composition law of restrictions,
once the naturality of `TopCat.Sheaf.pullbackCompIsoOfComm` has moved `Φ₁` past the
identifications; its identity law follows from the unit laws of
`TopCat.Sheaf.pullbackCompIsoOfEq`, and the twisted composition law from
`TopCat.Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullback_map_pullbackSheafComposeIso_hom_app`. The
compatibility of twisted isomorphisms rewrites with the prism lemmas, with the naturality of the
identifications, and with the coherence lemmas of `TopCat.Sheaf.pullbackSheafComposeIso` in
`SymplecticGeometry.Topology.Sheaves.Compose`. Its case `M = 𝟙 Λ` follows, where
`MonoidalClosed.pre_id` and `sheafCompose_id` remove the precomposition with `M`.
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

/-- **Restricting a composite of comparisons along a composite of maps to subspaces.** Let
`i₀ : Z₀ ⟶ X₀`, `i₁ : Z₁ ⟶ X₁` and `i₂ : Z₂ ⟶ X₂` be continuous maps, and `φ₀ : X₀ ⟶ X₁`,
`φ₁ : X₁ ⟶ X₂`, `χ : X₀ ⟶ X₂` and `ψ₀ : Z₀ ⟶ Z₁`, `ψ₁ : Z₁ ⟶ Z₂`, `ψχ : Z₀ ⟶ Z₂` maps over them
(`h₀`, `h₁`, `hχ`) with `φ₀ ≫ φ₁ = χ` and `ψ₀ ≫ ψ₁ = ψχ`. For isomorphisms
`Φ₀ : φ₀^* F₁ ≅ F₀` and `Φ₁ : φ₁^* F₂ ≅ F₁`, two isomorphisms `ψχ^* i₂^* F₂ ≅ i₀^* F₀` agree:

* the identification `ψχ^* i₂^* ≅ i₀^* χ^*` of `TopCat.Sheaf.pullbackCompIsoOfComm`, followed by
  `i₀^*` of the composite `χ^* F₂ ≅ φ₀^* φ₁^* F₂ ≅ φ₀^* F₁ ≅ F₀`;
* the identification `ψχ^* ≅ ψ₀^* ψ₁^*`, then `ψ₀^*` of the restriction of `Φ₁` to `Z₁`
  (`ψ₁^* i₂^* F₂ ≅ i₁^* φ₁^* F₂ ≅ i₁^* F₁`), then the restriction of `Φ₀` to `Z₀`. -/
theorem pullbackCompIsoOfComm_symm_app_trans_pullback_mapIso_comp
    {Z₀ Z₁ Z₂ X₀ X₁ X₂ : TopCat.{w}} {i₀ : Z₀ ⟶ X₀} {i₁ : Z₁ ⟶ X₁} {i₂ : Z₂ ⟶ X₂}
    {φ₀ : X₀ ⟶ X₁} {φ₁ : X₁ ⟶ X₂} {χ : X₀ ⟶ X₂} {ψ₀ : Z₀ ⟶ Z₁} {ψ₁ : Z₁ ⟶ Z₂}
    {ψχ : Z₀ ⟶ Z₂} (h₀ : i₀ ≫ φ₀ = ψ₀ ≫ i₁) (h₁ : i₁ ≫ φ₁ = ψ₁ ≫ i₂)
    (hχ : i₀ ≫ χ = ψχ ≫ i₂) (e : φ₀ ≫ φ₁ = χ) (eψ : ψ₀ ≫ ψ₁ = ψχ) {F₀ : X₀.Sheaf A}
    {F₁ : X₁.Sheaf A} {F₂ : X₂.Sheaf A} (Φ₀ : (pullback A φ₀).obj F₁ ≅ F₀)
    (Φ₁ : (pullback A φ₁).obj F₂ ≅ F₁) :
    (pullbackCompIsoOfComm A hχ).symm.app F₂ ≪≫
        (pullback A i₀).mapIso ((pullbackCompIsoOfEq A e).symm.app F₂ ≪≫
          (pullback A φ₀).mapIso Φ₁ ≪≫ Φ₀) =
      (pullbackCompIsoOfEq A eψ).symm.app ((pullback A i₂).obj F₂) ≪≫
        (pullback A ψ₀).mapIso ((pullbackCompIsoOfComm A h₁).symm.app F₂ ≪≫
          (pullback A i₁).mapIso Φ₁) ≪≫
        (pullbackCompIsoOfComm A h₀).symm.app F₁ ≪≫ (pullback A i₀).mapIso Φ₀ := by
  -- the identifications of the iterated pullbacks of `F₂` agree
  have hC : (pullbackCompIsoOfComm A hχ).inv.app F₂ ≫
        (pullback A i₀).map ((pullbackCompIsoOfEq A e).inv.app F₂) =
      (pullbackCompIsoOfEq A eψ).inv.app ((pullback A i₂).obj F₂) ≫
        (pullback A ψ₀).map ((pullbackCompIsoOfComm A h₁).inv.app F₂) ≫
        (pullbackCompIsoOfComm A h₀).inv.app ((pullback A φ₁).obj F₂) := by
    subst e eψ
    rw [← cancel_mono ((pullbackCompCompIsoOfEq A (f := i₀) (g := φ₀) (h := φ₁) hχ).hom.app F₂)]
    simp
  have hn := (pullbackCompIsoOfComm A h₀).inv.naturality Φ₁.hom
  simp only [Functor.comp_obj, Functor.comp_map] at hn
  ext : 1
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]
  rw [reassoc_of% hC, reassoc_of% hn]

/-- **Restricting the identification of the pullback along the identity to a subspace.** For a
continuous map `i : Z ⟶ X` and the square `i ≫ 𝟙 X = 𝟙 Z ≫ i`, the identification
`(𝟙 Z)^* i^* F ≅ i^* (𝟙 X)^* F` of `TopCat.Sheaf.pullbackCompIsoOfComm`, followed by `i^*` of the
isomorphism `(𝟙 X)^* F ≅ F` of `TopCat.Sheaf.pullbackIdIso`, is that isomorphism at `i^* F`. -/
theorem pullbackCompIsoOfComm_symm_app_trans_pullback_mapIso_pullbackIdIso {Z X : TopCat.{w}}
    {i : Z ⟶ X} (h : i ≫ 𝟙 X = 𝟙 Z ≫ i) (F : X.Sheaf A) :
    (pullbackCompIsoOfComm A h).symm.app F ≪≫ (pullback A i).mapIso ((pullbackIdIso A X).app F) =
      (pullbackIdIso A Z).app ((pullback A i).obj F) := by
  ext : 1
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom,
    pullbackCompIsoOfComm_inv_app, Category.assoc]
  rw [← pullbackCompIsoOfEq_hom_app_comp_id (Category.comp_id i),
    ← pullbackCompIsoOfEq_hom_app_id_comp (Category.id_comp i),
    pullbackCompIsoOfEq_inv_app_comp_hom_app_of_eq h (Category.comp_id i) rfl
      (Category.id_comp i), Iso.hom_inv_id_app_assoc]

end Prism

variable {k : Type w} [CommRing k]

/-- **Twisting a composite of comparisons along a composite of maps.** Let `ψ₀ : Z₀ ⟶ Z₁`,
`ψ₁ : Z₁ ⟶ Z₂` and `ψχ : Z₀ ⟶ Z₂` be continuous maps with `ψ₀ ≫ ψ₁ = ψχ`, and let
`R₀ : ψ₀^* O₁ ≅ O₀` and `R₁ : ψ₁^* O₂ ≅ O₁` be isomorphisms of sheaves of `k`-modules. Write
`Hom(Λ, -)` for `sheafCompose _ (ihom Λ)`. Two isomorphisms `ψχ^* Hom(Λ, O₂) ≅ Hom(Λ, O₀)` agree:

* the twist moved past the pullback along `ψχ` (`TopCat.Sheaf.pullbackSheafComposeIso`), followed
  by the composite `ψχ^* O₂ ≅ ψ₀^* ψ₁^* O₂ ≅ ψ₀^* O₁ ≅ O₀` inside the twist;
* the identification `ψχ^* ≅ ψ₀^* ψ₁^*`, then `ψ₀^*` of the twist moved past `ψ₁^*` followed by
  `R₁` inside the twist, then the twist moved past `ψ₀^*` followed by `R₀` inside the twist. -/
theorem pullbackSheafComposeIso_app_trans_sheafCompose_mapIso_comp {Z₀ Z₁ Z₂ : TopCat.{w}}
    {ψ₀ : Z₀ ⟶ Z₁} {ψ₁ : Z₁ ⟶ Z₂} {ψχ : Z₀ ⟶ Z₂} (eψ : ψ₀ ≫ ψ₁ = ψχ) (Λ : ModuleCat.{w} k)
    [Limits.PreservesFilteredColimits (ihom Λ)] {O₀ : Z₀.Sheaf (ModuleCat.{w} k)}
    {O₁ : Z₁.Sheaf (ModuleCat.{w} k)} {O₂ : Z₂.Sheaf (ModuleCat.{w} k)}
    (R₀ : (pullback _ ψ₀).obj O₁ ≅ O₀) (R₁ : (pullback _ ψ₁).obj O₂ ≅ O₁) :
    (pullbackSheafComposeIso (ihom Λ) ψχ).app O₂ ≪≫
        (sheafCompose _ (ihom Λ)).mapIso ((pullbackCompIsoOfEq _ eψ).symm.app O₂ ≪≫
          (pullback _ ψ₀).mapIso R₁ ≪≫ R₀) =
      (pullbackCompIsoOfEq _ eψ).symm.app ((sheafCompose _ (ihom Λ)).obj O₂) ≪≫
        (pullback _ ψ₀).mapIso ((pullbackSheafComposeIso (ihom Λ) ψ₁).app O₂ ≪≫
          (sheafCompose _ (ihom Λ)).mapIso R₁) ≪≫
        (pullbackSheafComposeIso (ihom Λ) ψ₀).app O₁ ≪≫ (sheafCompose _ (ihom Λ)).mapIso R₀ := by
  ext : 1
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]
  rw [pullbackSheafComposeIso_hom_naturality_assoc,
    pullbackCompIsoOfEq_inv_app_comp_pullback_map_pullbackSheafComposeIso_hom_app_assoc,
    Iso.inv_hom_id_app_assoc]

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
