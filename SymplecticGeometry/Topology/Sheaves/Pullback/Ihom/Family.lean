/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Compose
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom

/-!
# Germs of twisted pullback comparisons, and their local constancy in a family

Let `f : X ⟶ Y` be a continuous map, `k` a commutative ring, `L` a `k`-module such that the twist
`Hom(L, -) = ihom L` preserves the colimits that define stalks, `F` a sheaf of `k`-modules on `Y`,
`G` one on `X`, and `α : f^* F ⟶ G` a morphism. Its twist is the morphism
`f^* Hom(L, F) ⟶ Hom(L, G)` made of the isomorphism `f^* Hom(L, F) ≅ Hom(L, f^* F)` of
`TopCat.Sheaf.pullbackSheafComposeIso` followed by `Hom(L, α)`.

Take a section `s : L ⟶ F(V)` of `Hom(L, F)` over an open set `V` of `Y` and a point `x` of
`f⁻¹ V`. Apply to it the unit `Hom(L, F) ⟶ f_* f^* Hom(L, F)` over `V`, then the twist of `α`,
and take the germ at `x`. Read through `TopCat.Presheaf.stalkCompIso` as a linear map
`L ⟶ G_x`, this germ is `s` followed by the same composite for `α` itself: the unit
`F ⟶ f_* f^* F` over `V`, then `α`, then the germ map of `G` at `x`. This holds because the unit
of `Hom(L, F)` followed by the comparison is `Hom(L, -)` applied to the unit of `F`
(`TopCat.Sheaf.pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app`), and
because of the reading of the germs of `Hom(L, G)` in
`TopCat.Presheaf.stalkCompIso_ihom_hom_germ_apply`.

Since the reading is injective, the composite of the twist is determined by that of `α`. So for a
family `f_t : X ⟶ Y` of maps and `α_t : f_t^* F ⟶ G` of morphisms, indexed by a topological
space `P`, if the composites of `α_t` (unit, then `α_t`, then germ at `x`) do not change for `t`
near `t₀`, those of the twists of `α_t` do not change either. The isomorphisms of the twisted
orientation sheaves of the regular zero sets of implicit atlases,
`TauCeti.ImplicitAtlasWithBoundary.regZeroSetTwistedOrientationPullbackIso`, are built in this way.

## Main declarations

* `TopCat.Sheaf.stalkCompIso_hom_pullbackSheafComposeIso_hom_app_comp_sheafCompose_map_germ_apply`:
  the germ of the image of a section of `Hom(L, F)` under the unit and the twist of `α`, read as
  a linear map out of `L`, evaluated at an element of `L`.
* `TopCat.Sheaf.eventually_pullbackSheafComposeIso_hom_app_comp_sheafCompose_map_germ_eq`: for a
  family `α_t` whose composites of the unit, `α_t` and a germ are locally constant in `t`, those
  of the twists are locally constant too.

## References

This is standard sheaf theory; it is used for the twisted orientation sheaves of the regular
zero sets in [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves*][Pardon2016], Definitions 4.1.3 and 8.3.1.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite Topology

universe u

namespace TopCat.Sheaf

variable {k : Type u} [CommRing k] (L : ModuleCat.{u} k) {X Y : TopCat.{u}}
  [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L)]
  [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ (ihom L)]

/-- For a morphism `α : f^* F ⟶ G` of sheaves of `k`-modules, a section `s : L ⟶ F(V)` of
`Hom(L, F)` over an open set `V` of `Y` and a point `x` of `f⁻¹ V`: take the image of `s` under
the unit `Hom(L, F) ⟶ f_* f^* Hom(L, F)` over `V`, then under the isomorphism
`f^* Hom(L, F) ≅ Hom(L, f^* F)` of `pullbackSheafComposeIso` followed by `Hom(L, α)`, and its germ
at `x`. Read as a linear map `L ⟶ G_x` through `stalkCompIso`, it sends `l : L` to the image of
`s l` under the unit `F ⟶ f_* f^* F` over `V`, then `α`, then the germ map of `G` at `x`. -/
theorem stalkCompIso_hom_pullbackSheafComposeIso_hom_app_comp_sheafCompose_map_germ_apply
    (f : X ⟶ Y) {F : Y.Sheaf (ModuleCat.{u} k)} {G : X.Sheaf (ModuleCat.{u} k)}
    (α : (pullback (ModuleCat.{u} k) f).obj F ⟶ G) (V : Opens Y) (x : X) (hx : f x ∈ V)
    (s : ToType (((sheafCompose _ (ihom L)).obj F).obj.obj (op V))) (l : L) :
    ((Presheaf.stalkCompIso (ihom L) x G.presheaf).hom
        (((pullbackPushforwardUnit f ((sheafCompose _ (ihom L)).obj F)).app (op V) ≫
          ((pullbackSheafComposeIso (ihom L) f).hom.app F ≫
            (sheafCompose _ (ihom L)).map α).hom.app (op ((Opens.map f).obj V)) ≫
          Presheaf.germ ((sheafCompose _ (ihom L)).obj G).obj _ x hx) s)).hom l =
      ((pullbackPushforwardUnit f F).app (op V) ≫ α.hom.app (op ((Opens.map f).obj V)) ≫
        G.presheaf.germ _ x hx) ((s : L ⟶ F.presheaf.obj (op V)).hom l) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, pullbackSheafComposeIso_hom,
    Category.assoc,
    pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app_assoc,
    sheafCompose_map_hom, Functor.whiskerRight_app, ← Functor.map_comp_assoc,
    ConcreteCategory.comp_apply]
  refine (Presheaf.stalkCompIso_ihom_hom_germ_apply x L G.presheaf _ hx _ l).trans ?_
  rw [ModuleCat.ihom_map_hom_apply]
  simp only [ConcreteCategory.comp_apply]

/-- **Local constancy of germs survives the twist.** Let `f_t : X ⟶ Y` be maps and
`α_t : f_t^* F ⟶ G` morphisms of sheaves of `k`-modules, indexed by `t` in a topological space
`P`. Let `V` be an open set of `Y`, `x` a point of `X` and `t₀` with `f_{t₀} x ∈ V`, and suppose
that for `t` near `t₀`, `f_t x ∈ V` and the unit `F ⟶ f_{t*} f_t^* F` over `V`, followed by `α_t`
and by the germ map of `G` at `x`, is the same as for `t₀`. Then the same holds for the twists
`f_t^* Hom(L, F) ⟶ Hom(L, G)` of `α_t`: the isomorphism of `pullbackSheafComposeIso` followed by
`Hom(L, α_t)`. -/
theorem eventually_pullbackSheafComposeIso_hom_app_comp_sheafCompose_map_germ_eq
    {P : Type*} [TopologicalSpace P] (f : P → (X ⟶ Y)) {F : Y.Sheaf (ModuleCat.{u} k)}
    {G : X.Sheaf (ModuleCat.{u} k)} (α : ∀ t, (pullback (ModuleCat.{u} k) (f t)).obj F ⟶ G)
    (V : Opens Y) (x : X) (t₀ : P) (hx : f t₀ x ∈ V)
    (hα : ∀ᶠ t in 𝓝 t₀, ∃ hxt : f t x ∈ V,
      (pullbackPushforwardUnit (f t) F).app (op V) ≫
          (α t).hom.app (op ((Opens.map (f t)).obj V)) ≫ G.presheaf.germ _ x hxt =
        (pullbackPushforwardUnit (f t₀) F).app (op V) ≫
          (α t₀).hom.app (op ((Opens.map (f t₀)).obj V)) ≫ G.presheaf.germ _ x hx) :
    ∀ᶠ t in 𝓝 t₀, ∃ hxt : f t x ∈ V,
      (pullbackPushforwardUnit (f t) ((sheafCompose _ (ihom L)).obj F)).app (op V) ≫
          ((pullbackSheafComposeIso (ihom L) (f t)).hom.app F ≫
            (sheafCompose _ (ihom L)).map (α t)).hom.app (op ((Opens.map (f t)).obj V)) ≫
          Presheaf.germ ((sheafCompose _ (ihom L)).obj G).obj _ x hxt =
        (pullbackPushforwardUnit (f t₀) ((sheafCompose _ (ihom L)).obj F)).app (op V) ≫
          ((pullbackSheafComposeIso (ihom L) (f t₀)).hom.app F ≫
            (sheafCompose _ (ihom L)).map (α t₀)).hom.app (op ((Opens.map (f t₀)).obj V)) ≫
          Presheaf.germ ((sheafCompose _ (ihom L)).obj G).obj _ x hx := by
  filter_upwards [hα] with t ⟨hxt, heq⟩
  refine ⟨hxt, ?_⟩
  ext s : 2
  refine (ConcreteCategory.bijective_of_isIso
    (Presheaf.stalkCompIso (ihom L) x G.presheaf).hom).1 ?_
  -- the reading of a germ is an element of `(ihom L).obj _`, that is, a morphism out of `L`
  refine ModuleCat.hom_ext (LinearMap.ext fun l ↦ ?_)
  rw [stalkCompIso_hom_pullbackSheafComposeIso_hom_app_comp_sheafCompose_map_germ_apply,
    stalkCompIso_hom_pullbackSheafComposeIso_hom_app_comp_sheafCompose_map_germ_apply, heq]

end TopCat.Sheaf

end
