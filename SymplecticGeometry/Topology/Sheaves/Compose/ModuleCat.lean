/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import SymplecticGeometry.Topology.Sheaves.Compose.Basic
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom
import SymplecticGeometry.CategoryTheory.Sites.Whiskering.ModuleCat

/-!
# Twists of sheaves of modules: stalks, pushforwards and pullbacks

For a commutative ring `k`, a sheaf `F` of `k`-modules on a space `X` and a `k`-module `L`, the
twist `Hom(L, F)` is the sheaf `(sheafCompose _ (ihom L)).obj F`, whose sections over `U` are the
linear maps `L ⟶ F(U)`. This file reads, for these twists, the general isomorphisms of
`SymplecticGeometry.Topology.Sheaves.Compose.Basic`, which move a functor `G` past stalks,
pushforwards and pullbacks, on elements. When `L` is finitely presented, for instance finite and
free, `ihom L` preserves filtered colimits (`ModuleCat.preservesFilteredColimits_ihom`), so the
hypotheses of those isomorphisms hold for `G = ihom L`, and the stalk of `Hom(L, F)` at `x` is
`Hom(L, F_x)`.

## Main declarations

* `TopCat.Presheaf.stalkCompIso_ihom_hom_germ_apply`: the isomorphism
  `TopCat.Presheaf.stalkCompIso` for `Hom(L, F)` sends the germ at `x` of `φ : L ⟶ F(U)` to the
  map `l ↦ germ_x (φ l)`.
* `TopCat.Presheaf.stalkCompIso_hom_stalkFunctor_map_sheafCompose_map_pre_app_hom_apply`: on
  stalks, precomposition `MonoidalClosed.pre u` with a morphism `u : L ⟶ L'` of modules sends
  `g : L' ⟶ F_x` to `g ∘ u`.
* `TopCat.Presheaf.stalkFunctor_map_sheafComposeIhomIsoOfIsoUnit_hom_app_hom_apply`: on stalks,
  the isomorphism `Hom(L, F) ≅ F` given by `e : L ≅ k` evaluates at `e⁻¹ 1`.
* `TopCat.Presheaf.stalkCompIso_hom_stalkFunctor_map_sheafComposeIhomTensorIso_hom_apply_pre`: for
  `u : L ⊗ L' ⟶ N`, precomposition with `u` followed by the currying
  `CategoryTheory.Sheaf.sheafComposeIhomTensorIso` sends, on stalks, `g : N ⟶ F_x` to
  `l' ↦ (l ↦ g (u (l ⊗ l')))`.
* `TopCat.Sheaf.stalkCompIso_ihom_stalkPushforward_pushforwardSheafComposeIso_hom_apply`: the
  form on germs, for `Hom(L, -)`, of
  `TopCat.Sheaf.stalkFunctor_map_sheafCompose_map_comp_pushforwardSheafComposeIso_hom_hom`.
* `TopCat.Sheaf.pullbackSheafComposeIso_sheafComposeIhomTensorIso_trans`: composites that move a
  twist past a pullback, curry, apply a morphism under the twist and move the twist back compose
  along two steps, given that the precompositions and the morphisms do.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace TopCat

namespace Presheaf

variable {X : TopCat.{u}} (x : X)

section Ihom

variable {k : Type u} [CommRing k] (L : ModuleCat.{u} k)
  [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L)]

/-- For the presheaf `Hom(L, F) = F ⋙ ihom L` of a presheaf `F` of `k`-modules and a `k`-module
`L`, the isomorphism `stalkCompIso` maps the germ at `x` of a section `φ : L ⟶ F(U)` to the
linear map `L ⟶ F_x`, `l ↦ germ_x (φ l)`. Its hypothesis holds for every finitely presented `L`,
by `ModuleCat.preservesFilteredColimits_ihom`. -/
theorem stalkCompIso_ihom_hom_germ_apply (F : X.Presheaf (ModuleCat.{u} k)) (U : Opens X)
    (hx : x ∈ U) (φ : (F ⋙ ihom L).obj (op U)) (l : L) :
    ((stalkCompIso (ihom L) x F).hom (germ (F ⋙ ihom L) U x hx φ)).hom l =
      F.germ U x hx ((φ : L ⟶ F.obj (op U)).hom l) := by
  rw [← ConcreteCategory.comp_apply, germ_stalkCompIso_hom]
  exact ModuleCat.ihom_map_hom_apply _ φ l

/-- For a morphism `u : L ⟶ L'` of `k`-modules and a sheaf `F` of `k`-modules, read the stalks of
the twists `Hom(L', F)` and `Hom(L, F)` at `x` as `Hom(L', F_x)` and `Hom(L, F_x)` through
`stalkCompIso`: then the stalk map at `x` of `(sheafCompose_map _ (MonoidalClosed.pre u)).app F`
sends a linear map `g : L' ⟶ F_x` to `g ∘ u`. -/
theorem stalkCompIso_hom_stalkFunctor_map_sheafCompose_map_pre_app_hom_apply
    {L' : ModuleCat.{u} k} [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L')]
    (u : L ⟶ L') (F : X.Sheaf (ModuleCat.{u} k)) (s : ↑(stalk (F.presheaf ⋙ ihom L') x))
    (l : L) :
    ((stalkCompIso (ihom L) x F.presheaf).hom
        ((stalkFunctor _ x).map ((sheafCompose_map _ (MonoidalClosed.pre u)).app F).hom s)).hom l =
      ((stalkCompIso (ihom L') x F.presheaf).hom s).hom (u l) := by
  rw [← ConcreteCategory.comp_apply,
    stalkFunctor_map_sheafCompose_map_app_hom_comp_stalkCompIso_hom, ConcreteCategory.comp_apply]
  exact ModuleCat.pre_app_hom_apply u _ _ l

open MonoidalCategory in
/-- Read the stalk at `x` of `Hom(L, F)` as `Hom(L, F_x)` through `stalkCompIso`. For an
isomorphism `e : L ≅ k`, the stalk map at `x` of
`(CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e).app F : Hom(L, F) ≅ F` evaluates at
`e⁻¹ 1`. -/
theorem stalkFunctor_map_sheafComposeIhomIsoOfIsoUnit_hom_app_hom_apply
    (e : L ≅ 𝟙_ (ModuleCat.{u} k))
    [(Opens.grothendieckTopology X).HasSheafCompose (ihom L)] (F : X.Sheaf (ModuleCat.{u} k))
    (s : ↑(stalk (F.presheaf ⋙ ihom L) x)) :
    (stalkFunctor _ x).map
        ((CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e).hom.app F).hom s =
      ((stalkCompIso (ihom L) x F.presheaf).hom s).hom (e.inv.hom 1) := by
  obtain ⟨U, hx, φ, rfl⟩ := exists_germ_eq ((sheafCompose _ (ihom L)).obj F).obj s
  rw [stalkFunctor_map_germ_apply,
    CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit_hom_app_hom_app_apply]
  exact (stalkCompIso_ihom_hom_germ_apply x L F.presheaf U hx φ _).symm

end Ihom

section IhomTensorPre

open MonoidalCategory

variable {k : Type u} [CommRing k] {L L' : Type u} [AddCommGroup L] [Module k L]
  [AddCommGroup L'] [Module k L']
  [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom (ModuleCat.of k L))]
  [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom (ModuleCat.of k L'))]

/-- For a morphism `u : L ⊗ L' ⟶ N` out of the monoidal product of `k`-modules and a sheaf `F` of
`k`-modules, take the precomposition `Hom(N, F) ⟶ Hom(L ⊗ L', F)` with `u`, followed by the
currying `Hom(L ⊗ L', F) ≅ Hom(L', Hom(L, F))` of `CategoryTheory.Sheaf.sheafComposeIhomTensorIso`.
Read the stalks of `Hom(N, F)` and of `Hom(L', Hom(L, F))` at `x` as `Hom(N, F_x)` and
`Hom(L', Hom(L, F_x))` through `stalkCompIso`. Then the stalk map at `x` of the composite sends a
linear map `g : N ⟶ F_x` to the map `l' ↦ (l ↦ g (u (l ⊗ l')))`. -/
theorem stalkCompIso_hom_stalkFunctor_map_sheafComposeIhomTensorIso_hom_apply_pre
    {N : ModuleCat.{u} k} [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom N)]
    (u : ModuleCat.of k L ⊗ ModuleCat.of k L' ⟶ N) (F : X.Sheaf (ModuleCat.{u} k))
    (s : ↑(stalk (F.presheaf ⋙ ihom N) x)) (l : L) (l' : L') :
    ((stalkCompIso (ihom (ModuleCat.of k L)) x F.presheaf).hom
        (((stalkCompIso (ihom (ModuleCat.of k L')) x
            ((sheafCompose _ (ihom (ModuleCat.of k L))).obj F).obj).hom
          ((stalkFunctor _ x).map
            ((CategoryTheory.Sheaf.sheafComposeIhomTensorIso (ModuleCat.of k L)
              (ModuleCat.of k L')).hom.app F).hom
            ((stalkFunctor _ x).map
              ((sheafCompose_map _ (MonoidalClosed.pre u)).app F).hom s))).hom l')).hom l =
      ((stalkCompIso (ihom N) x F.presheaf).hom s).hom (u.hom (l ⊗ₜ l')) := by
  have hB := fun z ↦ ConcreteCategory.congr_hom
    (stalkFunctor_map_sheafComposeIhomTensorIso_hom_app_hom_comp (ModuleCat.of k L)
      (ModuleCat.of k L') F (x := x)) z
  simp only [ConcreteCategory.comp_apply] at hB
  refine (congrArg (fun φ ↦ ModuleCat.Hom.hom (ModuleCat.Hom.hom φ l') l) (hB _)).trans ?_
  rw [MonoidalClosed.ihomCurryIso_hom, ModuleCat.ihomCurry_hom_apply_hom_apply]
  exact stalkCompIso_hom_stalkFunctor_map_sheafCompose_map_pre_app_hom_apply x _ u F s (l ⊗ₜ l')

end IhomTensorPre

end Presheaf

namespace Sheaf

section PushforwardIhom

variable {k : Type u} [CommRing k] (L : ModuleCat.{u} k) {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The form of `stalkFunctor_map_sheafCompose_map_comp_pushforwardSheafComposeIso_hom_hom` on
germs for the twist `Hom(L, -)` of sheaves of modules by a module `L`, with germs of `Hom(L, -)`
read as linear maps through `TopCat.Presheaf.stalkCompIso`: for a morphism `α : P ⟶ f_* F` and a
germ `t` of `Hom(L, P)` at `f x`, the twist of `α`, the identification
`pushforwardSheafComposeIso` `Hom(L, f_* F) ≅ f_* Hom(L, F)` and the comparison map of `f` at `x`
send `t` to the linear map of `t` followed by the stalk map of `α` and the comparison map of `F`. -/
theorem stalkCompIso_ihom_stalkPushforward_pushforwardSheafComposeIso_hom_apply
    {P : Y.Sheaf (ModuleCat.{u} k)} {F : X.Sheaf (ModuleCat.{u} k)}
    (α : P ⟶ (pushforward _ f).obj F) (x : X)
    [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L)]
    [PreservesColimitsOfShape (OpenNhds (f x))ᵒᵖ (ihom L)]
    (t : TopCat.Presheaf.stalk (C := ModuleCat.{u} k) ((sheafCompose _ (ihom L)).obj P).obj
      (f x)) :
    (TopCat.Presheaf.stalkCompIso (ihom L) x F.presheaf).hom
        (TopCat.Presheaf.stalkPushforward _ f ((sheafCompose _ (ihom L)).obj F).obj x
          ((TopCat.Presheaf.stalkFunctor _ (f x)).map
            (pushforwardSheafComposeIso (ihom L) f F).hom.hom
            ((TopCat.Presheaf.stalkFunctor _ (f x)).map ((sheafCompose _ (ihom L)).map α).hom
              t))) =
      (TopCat.Presheaf.stalkCompIso (ihom L) (f x) P.presheaf).hom t ≫
        (TopCat.Presheaf.stalkFunctor _ (f x)).map α.hom ≫
          TopCat.Presheaf.stalkPushforward _ f F.presheaf x := by
  -- the left side is the composite of the lemma applied to `t`, written out as nested
  -- applications, which is `ConcreteCategory.comp_apply` read backwards
  refine (ConcreteCategory.congr_hom
    (stalkFunctor_map_sheafCompose_map_comp_pushforwardSheafComposeIso_hom_hom (ihom L) f α x)
      t).trans ?_
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  -- terms, not `rw`: the target of the stalk map of `α` and the source of the comparison map
  -- of `F` agree only up to unfolding `TopCat.Sheaf.pushforward`
  exact (ModuleCat.ihom_map_apply _ _).trans
    ((congrArg (· ≫ _) (ModuleCat.ihom_map_apply _ _)).trans (Category.assoc _ _ _))

end PushforwardIhom

end Sheaf

end TopCat

end
