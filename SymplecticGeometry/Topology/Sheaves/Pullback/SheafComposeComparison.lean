/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.RingTheory.Finiteness.Defs
public import SymplecticGeometry.Topology.Sheaves.Compose.Basic
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom

/-!
# Germs of the comparison of a pullback with a composite, and their local constancy in a family

Let `G : A ⥤ B` be a functor, `f : X ⟶ Y` a continuous map, `F` a sheaf on `Y` and `F'` a sheaf
on `X`, both with values in `A`, and `α : f^* F ⟶ F'` a morphism. Composing with `G` gives the
morphism `f^* (G ∘ F) ⟶ G ∘ F'`: the comparison `TopCat.Sheaf.pullbackSheafComposeComparison`
followed by `G ∘ α`. For an open set `V` of `Y` and a point `x` of `f⁻¹ V`, the unit
`G ∘ F ⟶ f_* f^* (G ∘ F)` over `V`, followed by this morphism and by the germ map at `x`, is
read through `TopCat.Presheaf.stalkCompIso` as `G` applied to the same composite for `α` itself
(`TopCat.Sheaf.unit_comp_pullbackSheafComposeComparison_comp_map_germ_stalkCompIso_hom`).
It combines
`TopCat.Sheaf.pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app`
with `TopCat.Presheaf.germ_stalkCompIso_hom`, and needs `G` to preserve the colimit that defines
the stalk only at `x`.

For the twist `G = Hom(L, -)` by a module `L`, a section `s : L ⟶ F(V)` of the twist is
determined by the sections `s l`, and the first lemma then reads elementwise: the germ of the
image of `s`, as a linear map on `L` through `stalkCompIso`, sends `l` to the germ of the image of
`s l` under the unit and `α`
(`TopCat.Sheaf.stalkCompIso_ihom_hom_germ_pullbackSheafComposeComparison_comp_map_apply`).
Consider families `f_t : X ⟶ Y` and `α_t : f_t^* F ⟶ F'`, indexed by a topological space `P`.
When `L` is finite, finitely many `l` span it, so if for each `l` the germ of the image of `s l`
under `α_t` does not change for `t` near `t₀`, neither does the germ of the image of `s`
(`TopCat.Sheaf.eventually_germ_pullbackSheafComposeComparison_comp_map_ihom_eq`). The
neighbourhood of `t₀` may depend on the section, as it does for the families of comparisons on
subspaces that this lemma serves.
For this twist the comparison is the isomorphism `TopCat.Sheaf.pullbackSheafComposeIso`; the
isomorphisms of the twisted orientation sheaves of the regular zero sets of implicit atlases,
`TauCeti.ImplicitAtlasWithBoundary.regZeroSetTwistedOrientationPullbackIso`, are built in this
way.

## Main declarations

* `TopCat.Sheaf.unit_comp_pullbackSheafComposeComparison_comp_map_germ_stalkCompIso_hom`:
  the germ at `x` of the unit followed by the comparison and `G ∘ α`, read through
  `stalkCompIso`.
* `TopCat.Sheaf.stalkCompIso_ihom_hom_germ_pullbackSheafComposeComparison_comp_map_apply`: for
  the twist by a module, the same germ read as a linear map on `L`, at each `l : L`.
* `TopCat.Sheaf.eventually_germ_pullbackSheafComposeComparison_comp_map_ihom_eq`: for the twist
  by a finite module, local constancy of the germ of the image of one section `s`, from that of
  the germs of the images of the sections `s l`.

## References

This is standard sheaf theory; it is used for the twisted orientation sheaves of the regular
zero sets in [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves*][Pardon2016], Definitions 4.1.3 and 8.3.1.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite Topology

universe u v w

namespace TopCat.Sheaf

variable {A : Type v} {B : Type w} [Category.{u} A] [Category.{u} B]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {FB : B → B → Type*} {CB : B → Type u} [∀ X Y, FunLike (FB X Y) (CB X) (CB Y)]
  [ConcreteCategory.{u} B FB] [HasColimits B] [HasLimits B]
  [PreservesLimits (CategoryTheory.forget B)] [PreservesFilteredColimits (CategoryTheory.forget B)]
  [(CategoryTheory.forget B).ReflectsIsomorphisms]
  (G : A ⥤ B) {X Y : TopCat.{u}}
  [(Opens.grothendieckTopology X).HasSheafCompose G]
  [(Opens.grothendieckTopology Y).HasSheafCompose G]

/-- For a morphism `α : f^* F ⟶ F'`, an open set `V` of `Y` and a point `x` of `f⁻¹ V`: the unit
`G ∘ F ⟶ f_* f^* (G ∘ F)` over `V`, followed by the comparison `f^* (G ∘ F) ⟶ G ∘ f^* F` and
`G ∘ α` over `f⁻¹ V`, by the germ map of `G ∘ F'` at `x` and by `stalkCompIso`, is `G` applied to
the unit `F ⟶ f_* f^* F` over `V` followed by `α` and by the germ map of `F'` at `x`. -/
@[reassoc]
theorem unit_comp_pullbackSheafComposeComparison_comp_map_germ_stalkCompIso_hom
    (f : X ⟶ Y) {F : Y.Sheaf A} {F' : X.Sheaf A} (α : (pullback A f).obj F ⟶ F') (V : Opens Y)
    (x : X) (hx : f x ∈ V) [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G] :
    (pullbackPushforwardUnit f ((sheafCompose _ G).obj F)).app (op V) ≫
        ((pullbackSheafComposeComparison G f).app F ≫ (sheafCompose _ G).map α).hom.app
          (op ((Opens.map f).obj V)) ≫
        Presheaf.germ ((sheafCompose _ G).obj F').obj _ x hx ≫
        (Presheaf.stalkCompIso G x F'.presheaf).hom =
      G.map ((pullbackPushforwardUnit f F).app (op V) ≫ α.hom.app (op ((Opens.map f).obj V)) ≫
        F'.presheaf.germ _ x hx) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc,
    pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app_assoc,
    sheafCompose_map_hom, Functor.whiskerRight_app, G.map_comp, G.map_comp]
  -- a term, not `rw`: the germ map is that of `(sheafCompose _ G).obj F'`, whose presheaf is
  -- `F'.presheaf ⋙ G` only by unfolding `sheafCompose`
  exact congrArg (_ ≫ _ ≫ ·) (Presheaf.germ_stalkCompIso_hom G x F'.presheaf _ (Opens.mem_map.2 hx))

section Ihom

variable {k : Type u} [CommRing k] (L : ModuleCat.{u} k) {X Y : TopCat.{u}}
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom L)]
  [(Opens.grothendieckTopology Y).HasSheafCompose (ihom L)]

/-- For a morphism `α : f^* F ⟶ F'` of sheaves of `k`-modules, an open set `V` of `Y`, a point
`x` of `f⁻¹ V` and a section `s : L ⟶ F(V)` of the twist `Hom(L, F)` over `V`: the germ at `x`
of the image of `s` under the unit for `Hom(L, F)`, the comparison and `Hom(L, α)`, read as a
linear map `L ⟶ F'_x` through `stalkCompIso`, sends `l : L` to the germ at `x` of the image of
`s l` under the unit `F ⟶ f_* f^* F` and `α`. -/
theorem stalkCompIso_ihom_hom_germ_pullbackSheafComposeComparison_comp_map_apply
    (f : X ⟶ Y) {F : Y.Sheaf (ModuleCat.{u} k)} {F' : X.Sheaf (ModuleCat.{u} k)}
    (α : (pullback _ f).obj F ⟶ F') (V : Opens Y) (x : X) (hx : f x ∈ V)
    [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L)]
    (s : ToType (((sheafCompose _ (ihom L)).obj F).obj.obj (op V))) (l : L) :
    ((Presheaf.stalkCompIso (ihom L) x F'.presheaf).hom
        (Presheaf.germ ((sheafCompose _ (ihom L)).obj F').obj _ x hx
          (((pullbackSheafComposeComparison (ihom L) f).app F ≫
            (sheafCompose _ (ihom L)).map α).hom.app (op ((Opens.map f).obj V))
            ((pullbackPushforwardUnit f ((sheafCompose _ (ihom L)).obj F)).app (op V) s)))).hom l =
      F'.presheaf.germ _ x hx (α.hom.app (op ((Opens.map f).obj V))
        ((pullbackPushforwardUnit f F).app (op V) ((s : L ⟶ F.obj.obj (op V)).hom l))) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    unit_comp_pullbackSheafComposeComparison_comp_map_germ_stalkCompIso_hom,
    ModuleCat.ihom_map_hom_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]

/-- **Local constancy of germs survives the twist by a finite module, one section at a time.**
Let `L` be a finite `k`-module, `f_t : X ⟶ Y` maps and `α_t : f_t^* F ⟶ F'` morphisms of sheaves
of `k`-modules, indexed by `t` in a topological space `P`, and let `V` be an open set of `Y`, `x`
a point of `X` and `t₀` with `f_{t₀} x ∈ V`. Let `s : L ⟶ F(V)` be a section of the twist
`Hom(L, F)` over `V`, and suppose that for every `l : L`, for `t` near `t₀`, `f_t x ∈ V` and the
germ at `x` of the image of `s l` under the unit `F ⟶ f_{t*} f_t^* F` and `α_t` is the same as
for `t₀`. Then for `t` near `t₀`, `f_t x ∈ V` and the germ at `x` of the image of `s` under the
unit for `Hom(L, F)` and the comparison followed by `Hom(L, α_t)` is the same as for `t₀`. -/
theorem eventually_germ_pullbackSheafComposeComparison_comp_map_ihom_eq [Module.Finite k L]
    {P : Type*} [TopologicalSpace P] (f : P → (X ⟶ Y)) {F : Y.Sheaf (ModuleCat.{u} k)}
    {F' : X.Sheaf (ModuleCat.{u} k)} (α : ∀ t, (pullback _ (f t)).obj F ⟶ F') (V : Opens Y)
    (x : X) (t₀ : P) (hx : f t₀ x ∈ V) [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L)]
    (s : ToType (((sheafCompose _ (ihom L)).obj F).obj.obj (op V)))
    (hα : ∀ l : L, ∀ᶠ t in 𝓝 t₀, ∃ hxt : f t x ∈ V,
      F'.presheaf.germ _ x hxt ((α t).hom.app (op ((Opens.map (f t)).obj V))
          ((pullbackPushforwardUnit (f t) F).app (op V) ((s : L ⟶ F.obj.obj (op V)).hom l))) =
        F'.presheaf.germ _ x hx ((α t₀).hom.app (op ((Opens.map (f t₀)).obj V))
          ((pullbackPushforwardUnit (f t₀) F).app (op V) ((s : L ⟶ F.obj.obj (op V)).hom l)))) :
    ∀ᶠ t in 𝓝 t₀, ∃ hxt : f t x ∈ V,
      Presheaf.germ ((sheafCompose _ (ihom L)).obj F').obj _ x hxt
          (((pullbackSheafComposeComparison (ihom L) (f t)).app F ≫
            (sheafCompose _ (ihom L)).map (α t)).hom.app (op ((Opens.map (f t)).obj V))
            ((pullbackPushforwardUnit (f t) ((sheafCompose _ (ihom L)).obj F)).app (op V) s)) =
        Presheaf.germ ((sheafCompose _ (ihom L)).obj F').obj _ x hx
          (((pullbackSheafComposeComparison (ihom L) (f t₀)).app F ≫
            (sheafCompose _ (ihom L)).map (α t₀)).hom.app (op ((Opens.map (f t₀)).obj V))
            ((pullbackPushforwardUnit (f t₀) ((sheafCompose _ (ihom L)).obj F)).app (op V) s)) := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := k) (M := L)
  filter_upwards [hα 0, (Filter.eventually_all_finset S).2 fun l _ ↦ hα l] with t h0 hSt
  refine ⟨h0.1, (Presheaf.stalkCompIso (ihom L) x F'.presheaf).toLinearEquiv.injective ?_⟩
  refine ModuleCat.hom_ext (LinearMap.ext_on hS fun l hl ↦ ?_)
  obtain ⟨_, h⟩ := hSt l hl
  rw [Iso.toLinearEquiv_apply, Iso.toLinearEquiv_apply,
    stalkCompIso_ihom_hom_germ_pullbackSheafComposeComparison_comp_map_apply,
    stalkCompIso_ihom_hom_germ_pullbackSheafComposeComparison_comp_map_apply]
  exact h

end Ihom

end TopCat.Sheaf

end
