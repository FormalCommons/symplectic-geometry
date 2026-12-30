/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Pullback.Comp

/-!
# Locally constant germs of a family of pullback comparisons, restricted to subspaces

Let `ι' : Z' ⟶ X'` and `ι : Z ⟶ X` be continuous maps, and `f : X' ⟶ X`, `g : Z' ⟶ Z` maps with
`ι' ≫ f = g ≫ ι`. A morphism `Φ : f^* F ⟶ G` of sheaves gives a morphism `g^* ι^* F ⟶ ι'^* G`:
the identification `TopCat.Sheaf.pullbackCompIsoOfComm` of the iterated pullbacks around the
square, followed by `ι'^* Φ`. This is how a comparison of sheaves on `X'` and `X` is restricted
to subspaces `Z'` and `Z`.

On stalks at a point `z` of `Z'`, read through `TopCat.Sheaf.stalkPullbackIso`, the restricted
morphism is the map of `Φ` on the stalks at `ι' z`
(`TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfComm_inv_app_comp`).
So on a section of `ι^* F` whose germ at `g z` is that of a section `r` of `F`, its germ at `z`
is the germ at `ι' z` of the image of `r` under the unit of `f` and `Φ`
(`TopCat.Sheaf.germ_pullbackCompIsoOfComm_inv_app_comp_pullback_map_of_germ_eq`).

Now let `f t` and `g t` depend on a parameter `t` in a topological space `P`, with a family of
morphisms `Φ t : (f t)^* F ⟶ G`. Suppose that the germs of `Φ t` are locally constant in `t`: for
a section `r` of `F` over an open `V` of `X` and a point `x` of `X'` with `f t₀ x ∈ V`, for `t`
near `t₀` the point `f t x` lies in `V` and the germ at `x` of the image of `r` under the unit of
`f t` and `Φ t` is the one at `t₀`. If `ι` is inducing, the restricted morphisms have locally
constant germs in the same sense, for sections of `ι^* F` over opens of `Z` and points of `Z'`
(`TopCat.Sheaf.eventually_germ_pullbackCompIsoOfComm_inv_app_comp_pullback_map_eq`). The proof
represents the germ of a section of `ι^* F` by a section of `F` and applies the hypothesis to it,
on an open of `X` whose preimage under `ι` lies in the open where the two agree.

The statement is about one section at a time, not about the maps from all sections at once:
for the inclusion of `{0} ∪ {1 / n | n ≥ 1}` into `ℝ`, a point as `X'` and `Z'`, the parameter
`t` in `{0} ∪ {1 / n}` itself and the constant sheaf, the indicator function of `{1 / m}` changes
its germ at `t = 1 / m`, so no neighbourhood of `0` serves every section.

## References

This is standard sheaf theory. It is used for the local constancy behind
[J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 8.3.1.
-/

public section

open CategoryTheory Limits Opposite Topology Filter TopologicalSpace

universe v u

namespace TopCat.Sheaf

variable {A : Type u} [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{v} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {X' X Z' Z : TopCat.{v}}
  {ι' : Z' ⟶ X'} {ι : Z ⟶ X}

/-- On stalks, the restriction to subspaces of a morphism `Φ : f^* F ⟶ G` along a square
`ι' ≫ f = g ≫ ι`, that is, the inverse of `TopCat.Sheaf.pullbackCompIsoOfComm` followed by
`ι'^* Φ`, is the map of `Φ` on stalks: at a point `z` of `Z'`, preceded by
`TopCat.Sheaf.stalkPullbackIso` for `ι` and for `g`, it is the identification `eqToHom` of the
stalks of `F` at the equal points `ι (g z)` and `f (ι' z)`, followed by `stalkPullbackIso` for
`f`, the map of `Φ` on the stalks at `ι' z` and `stalkPullbackIso` for `ι'`. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfComm_inv_app_comp
    {f : X' ⟶ X} {g : Z' ⟶ Z} (w : ι' ≫ f = g ≫ ι) {F : X.Sheaf A} {G : X'.Sheaf A}
    (Φ : (pullback A f).obj F ⟶ G) (z : Z') :
    (stalkPullbackIso _ ι F (g z)).hom ≫ (stalkPullbackIso _ g ((pullback A ι).obj F) z).hom ≫
        (Presheaf.stalkFunctor A z).map
          ((pullbackCompIsoOfComm A w).inv.app F ≫ (pullback A ι').map Φ).hom =
      eqToHom (congrArg F.presheaf.stalk (ConcreteCategory.congr_hom w.symm z)) ≫
        (stalkPullbackIso _ f F (ι' z)).hom ≫ (Presheaf.stalkFunctor A (ι' z)).map Φ.hom ≫
          (stalkPullbackIso _ ι' G z).hom := by
  have h := pullbackCompIsoOfComm_symm_app w F
  rw [Iso.ext_iff, Iso.app_hom, Iso.symm_hom, Iso.app_hom] at h
  rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, h,
    stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfComm_hom_app_assoc,
    stalkPullbackIso_hom_naturality]

/-- The germ of the restriction to subspaces of a morphism `Φ : f^* F ⟶ G`, along a square
`ι' ≫ f = g ≫ ι`, on a section `s` of `ι^* F` over an open `W` of `Z`. If the germ of `s` at
`g z` is, through `TopCat.Sheaf.stalkPullbackIso`, the germ at `ι (g z)` of a section `r` of `F`
over an open `V` of `X`, then the germ at `z` of the image of `s` under the unit of `g` and the
restricted morphism is the image under `stalkPullbackIso` for `ι'` of the germ at `ι' z` of the
image of `r` under the unit of `f` and `Φ`. -/
theorem germ_pullbackCompIsoOfComm_inv_app_comp_pullback_map_of_germ_eq {f : X' ⟶ X}
    {g : Z' ⟶ Z} (w : ι' ≫ f = g ≫ ι) {F : X.Sheaf A} {G : X'.Sheaf A}
    (Φ : (pullback A f).obj F ⟶ G) {W : Opens Z} {z : Z'} (hz : g z ∈ W)
    (s : ToType (((pullback A ι).obj F).obj.obj (op W))) {V : Opens X} (hV : ι (g z) ∈ V)
    (r : ToType (F.obj.obj (op V)))
    (hs : ((pullback A ι).obj F).presheaf.germ W (g z) hz s =
      (stalkPullbackIso _ ι F (g z)).hom (F.presheaf.germ V (ι (g z)) hV r)) :
    ((pullback A ι').obj G).presheaf.germ _ z (Opens.mem_map.2 hz)
        (((pullbackCompIsoOfComm A w).inv.app F ≫ (pullback A ι').map Φ).hom.app _
          ((pullbackPushforwardUnit g ((pullback A ι).obj F)).app (op W) s)) =
      (stalkPullbackIso _ ι' G z).hom (G.presheaf.germ _ (ι' z)
        (Opens.mem_map.2 (ConcreteCategory.congr_hom w z ▸ hV))
        (Φ.hom.app _ ((pullbackPushforwardUnit f F).app (op V) r))) := by
  have ha : (Presheaf.stalkFunctor A z).map
        ((pullbackCompIsoOfComm A w).inv.app F ≫ (pullback A ι').map Φ).hom
        ((stalkPullbackIso _ g ((pullback A ι).obj F) z).hom
          (((pullback A ι).obj F).presheaf.germ W (g z) hz s)) =
      ((pullback A ι').obj G).presheaf.germ _ z (Opens.mem_map.2 hz)
        (((pullbackCompIsoOfComm A w).inv.app F ≫ (pullback A ι').map Φ).hom.app _
          ((pullbackPushforwardUnit g ((pullback A ι).obj F)).app (op W) s)) := by
    rw [germ_stalkPullbackIso_hom_apply]
    -- the source of the morphism is `(ι^* ⋙ g^*) F`, which is `g^* (ι^* F)` only by unfolding
    -- the composite functor, so the germ lemma is applied up to that unfolding
    exact Presheaf.stalkFunctor_map_germ_apply _ _ _ _ _
  have hA := ConcreteCategory.congr_hom
    (stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfComm_inv_app_comp w Φ z)
    (F.presheaf.germ V (ι (g z)) hV r)
  simp only [ConcreteCategory.comp_apply] at hA
  rw [← ha, hs, hA, ← Presheaf.stalkFunctor_map_germ_apply,
    ← germ_stalkPullbackIso_hom_apply f F (ι' z) V (ConcreteCategory.congr_hom w z ▸ hV)]
  congr 3
  -- the points `ι (g z)` and `f (ι' z)` agree only through the square `w`
  exact Presheaf.germ_comp_eqToHom_stalk_apply F.presheaf (ConcreteCategory.congr_hom w z).symm
    V hV r

/-- **Locally constant germs of a family of comparisons survive the restriction to
subspaces.** Let `ι' : Z' ⟶ X'` be continuous and `ι : Z ⟶ X` inducing, and for `t` in a
topological space `P` let `f t : X' ⟶ X` and `g t : Z' ⟶ Z` satisfy `ι' ≫ f t = g t ≫ ι`. Let
`Φ t : (f t)^* F ⟶ G` be morphisms of sheaves whose germs are locally constant in `t`: for a
section `r` of `F` over an open `V` of `X` and a point `x` of `X'` with `f t₀ x ∈ V`, for `t` near
`t₀` we have `f t x ∈ V`, and the germ at `x` of the image of `r` under the unit of `f t` and
`Φ t` is the one at `t₀`. Then the same holds for the restrictions
`g t^* ι^* F ⟶ ι'^* G` of `Φ t` (the inverse of `TopCat.Sheaf.pullbackCompIsoOfComm` followed by
`ι'^* (Φ t)`), for a section `s` of `ι^* F` over an open `W` of `Z` and a point `z` of `Z'` with
`g t₀ z ∈ W`. -/
theorem eventually_germ_pullbackCompIsoOfComm_inv_app_comp_pullback_map_eq (hι : IsInducing ι)
    {P : Type*} [TopologicalSpace P] {f : P → (X' ⟶ X)} {g : P → (Z' ⟶ Z)}
    (w : ∀ t, ι' ≫ f t = g t ≫ ι) {F : X.Sheaf A} {G : X'.Sheaf A}
    (Φ : ∀ t, (pullback A (f t)).obj F ⟶ G)
    (hΦ : ∀ (V : Opens X) (x : X') (t₀ : P) (hx : f t₀ x ∈ V) (r : ToType (F.obj.obj (op V))),
      ∀ᶠ t in 𝓝 t₀, ∃ hxt : f t x ∈ V,
        G.presheaf.germ _ x (Opens.mem_map.2 hxt)
            ((Φ t).hom.app _ ((pullbackPushforwardUnit (f t) F).app (op V) r)) =
          G.presheaf.germ _ x (Opens.mem_map.2 hx)
            ((Φ t₀).hom.app _ ((pullbackPushforwardUnit (f t₀) F).app (op V) r)))
    (W : Opens Z) (z : Z') (t₀ : P) (hz : g t₀ z ∈ W)
    (s : ToType (((pullback A ι).obj F).obj.obj (op W))) :
    ∀ᶠ t in 𝓝 t₀, ∃ hzt : g t z ∈ W,
      ((pullback A ι').obj G).presheaf.germ _ z (Opens.mem_map.2 hzt)
          (((pullbackCompIsoOfComm A (w t)).inv.app F ≫ (pullback A ι').map (Φ t)).hom.app _
            ((pullbackPushforwardUnit (g t) ((pullback A ι).obj F)).app (op W) s)) =
        ((pullback A ι').obj G).presheaf.germ _ z (Opens.mem_map.2 hz)
          (((pullbackCompIsoOfComm A (w t₀)).inv.app F ≫ (pullback A ι').map (Φ t₀)).hom.app _
            ((pullbackPushforwardUnit (g t₀) ((pullback A ι).obj F)).app (op W) s)) := by
  -- near `g t₀ z`, the section `s` is the image of a section `s₀` of `F` over `W₀`, on `N`
  obtain ⟨W₀, s₀, N, hzN, iW, iU, hN⟩ :=
    exists_map_pullbackPushforwardUnit_app_eq_map ι F s (g t₀ z) hz
  -- `N` is the preimage of an open `V'` of `X`, as `ι` is inducing
  obtain ⟨V', hV', hNV'⟩ := hι.isOpen_iff.1 N.isOpen
  let V : Opens X := ⟨V', hV'⟩ ⊓ W₀
  let r : ToType (F.obj.obj (op V)) := F.presheaf.map (homOfLE (inf_le_right : V ≤ W₀)).op s₀
  have hVN {y : Z} (hy : ι y ∈ V) : y ∈ N := by
    rw [← SetLike.mem_coe, ← hNV']
    exact hy.1
  -- the germ of `s` at a point `y` of `N` is that of `s₀` at `ι y`
  have hgerm (y : Z) (hy : ι y ∈ V) (hyW : y ∈ W) :
      ((pullback A ι).obj F).presheaf.germ W y hyW s =
        (stalkPullbackIso _ ι F y).hom (F.presheaf.germ V (ι y) hy r) := by
    rw [Presheaf.germ_res_apply, germ_stalkPullbackIso_hom_apply,
      ← Presheaf.germ_res_apply _ iW y (hVN hy), hN, Presheaf.germ_res_apply]
  have hV₀ : ι (g t₀ z) ∈ V := ⟨show g t₀ z ∈ ι ⁻¹' V' by rw [hNV']; exact hzN, iW.le hzN⟩
  filter_upwards [hΦ V (ι' z) t₀ (ConcreteCategory.congr_hom (w t₀) z ▸ hV₀) r]
    with t ⟨hxt, ht⟩
  have hV : ι (g t z) ∈ V := (ConcreteCategory.congr_hom (w t) z).symm ▸ hxt
  have hzt := iU.le (hVN hV)
  refine ⟨hzt, ?_⟩
  rw [germ_pullbackCompIsoOfComm_inv_app_comp_pullback_map_of_germ_eq (w t) (Φ t) hzt s hV r
      (hgerm _ hV hzt),
    germ_pullbackCompIsoOfComm_inv_app_comp_pullback_map_of_germ_eq (w t₀) (Φ t₀) hz s hV₀ r
      (hgerm _ hV₀ hz), ht]

end TopCat.Sheaf

end
