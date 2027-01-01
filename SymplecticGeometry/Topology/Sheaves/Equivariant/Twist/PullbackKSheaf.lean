/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Closed
public import SymplecticGeometry.Topology.Sheaves.Equivariant.InvariantPushforwardKSheaf
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Pullback
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Twist.Basic
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Compose
import SymplecticGeometry.Topology.Sheaves.Equivariant.OfMono

/-!
# The action on the K-sheaf of a twisted pullback

Let a group `G` act on locally compact Hausdorff spaces `X` and `Y` through `σ` and `ρ`, let
`c : X ⟶ Y` be an injective continuous map with `c ∘ σ g = ρ g ∘ c`, and let `p : X ⟶ W` be a
proper map with `p ∘ σ g = p`. Let `R` be a K-sheaf of `k`-modules on `Y` and `e` a
`G`-equivariant structure on its sheaf `P`. For a module `L` with a linear action `τ` of `G`, the
sheaf `Hom(L, c^* P)` carries the equivariant structure `(e.pullback c _).twist τ`, under which
`g` acts by `φ ↦ e_g ∘ φ ∘ τ(g⁻¹)`. Its K-sheaf is the K-sheaf `K' ↦ Hom(L, R(c(K')))` of the
twisted K-sheaf pullback, through `TopCat.KSheaf.sheafComposePullbackIso` and the counit of
`TopCat.sheafEquivKSheaf`.

For a compact `K ⊆ W`, put `C = c(p⁻¹(K))`. This file shows that, read through that
identification, the action `EquivariantStructure.kPushforwardAction` of `g` on the germs along
`p⁻¹(K)` is `φ ↦ a ∘ φ ∘ τ(g⁻¹)` as soon as an endomorphism `a` of `R(C)` describes the action of
`g` on the components of the sections of `P` on `C`. In categorical terms the map is
`(ihom L).map a` followed by `MonoidalClosed.pre` of `τ(g⁻¹)`, as in
`EquivariantStructure.twistIso_hom_app`.

## Main results

* `SymplecticGeometry.twistPullbackKSheafIso`: for an endofunctor `G` of `k`-modules that
  preserves limits and filtered colimits and an isomorphism `φ` from a sheaf `P` to the sheaf of
  `R`, the isomorphism from the K-sheaf of `G(c^* P)` to `K' ↦ G(R(c(K')))`, and
  `SymplecticGeometry.map_pullbackPushforwardUnit_app_kGerm_twistPullbackKSheafIso_hom_app`, the
  same isomorphism on the germs of the pullbacks of sections of `P`.
* `SymplecticGeometry.EquivariantStructure.pullback_kPushforwardAction_app_comp`: the untwisted
  statement, for the K-sheaf of `c^* P` with the structure `e.pullback c _`.
* `SymplecticGeometry.EquivariantStructure.twist_pullback_kPushforwardAction_app_comp`: the
  statement for `Hom(L, c^* P)` with the twisted structure, for a finitely presented `L`.
* `SymplecticGeometry.EquivariantStructure.twist_pullback_kPushforwardAction_app_comp_of_iso`: the
  same for a sheaf `P` with its own equivariant structure and an isomorphism `φ` to the sheaf of
  `R`, read in `R` through `twistPullbackKSheafIso` for `G = Hom(L, -)`.

## Implementation notes

The germs of `p_* F` along `K` give all germs of `F` along `p⁻¹(K)`
(`TopCat.Sheaf.toKPresheafPushforwardIso`), and on them `g` acts by the translate
(`EquivariantStructure.kGerm_kPushforwardAction_app`). The translate on `Hom(L, c^* P)` is
`Hom(L, -)` of the translate on `c^* P`, followed by the precomposition with `τ(g⁻¹)`, and the
naturality of `MonoidalClosed.pre` reduces the twisted statement to the untwisted one. That one
is checked on the germs of the pullbacks of sections of `P`, which suffice
(`TopCat.Sheaf.pullback_toKPresheaf_hom_ext`): there the action of `g` is that of `e`
(`EquivariantStructure.pullbackPushforwardUnit_app_comp_pullback_iso_hom_app`), and the
hypothesis on `a` applies. For a sheaf isomorphic to that of `R`, the structure is carried to the
sheaf of `R` along the isomorphism (`EquivariantStructure.ofIso`), and the isomorphism, being
equivariant (`EquivariantStructure.isHom_ofIso`), moves the action across
(`EquivariantStructure.IsHom.kPushforwardAction_comp`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A (sheaves and K-sheaves, equivariant
  sheaves).
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

section TwistPullbackKSheafIso

variable {X Y : TopCat.{u}} [T2Space X] [LocallyCompactSpace X] [T2Space Y]
  [LocallyCompactSpace Y] {k : Type u} [CommRing k] {c : X ⟶ Y} (hc : Function.Injective c)
  {R : KSheaf (ModuleCat.{u} k) Y} (G : ModuleCat.{u} k ⥤ ModuleCat.{u} k)
  [Limits.PreservesLimitsOfSize.{u, u} G] [Limits.PreservesFilteredColimitsOfSize.{u, u} G]
  {P : TopCat.Sheaf (ModuleCat.{u} k) Y}

/-- **The K-sheaf of a twisted pullback of a sheaf isomorphic to that of a K-sheaf.** Let
`c : X ⟶ Y` be an injective continuous map of locally compact Hausdorff spaces, `R` a K-sheaf of
`k`-modules on `Y`, `G` an endofunctor of `k`-modules that preserves limits and filtered colimits,
and `φ : P ≅ (sheafEquivKSheaf _ Y).inverse.obj R` an isomorphism from a sheaf `P` on `Y` to the
sheaf of `R`. This is the isomorphism from the K-sheaf (`TopCat.sheafEquivKSheaf`) of the sheaf
`G(c^* P)` to the K-sheaf `K ↦ G(R(c(K)))`: the K-sheaf of `G(c^* φ)`, followed by
`TopCat.KSheaf.sheafComposePullbackIso` and the counit of `TopCat.sheafEquivKSheaf`. On germs it
is described by `map_pullbackPushforwardUnit_app_kGerm_twistPullbackKSheafIso_hom_app`. -/
noncomputable def twistPullbackKSheafIso
    (φ : P ≅ (sheafEquivKSheaf (ModuleCat.{u} k) Y).inverse.obj R) :
    (sheafEquivKSheaf (ModuleCat.{u} k) X).functor.obj
        ((sheafCompose _ G).obj ((Sheaf.pullback (ModuleCat.{u} k) c).obj P)) ≅
      (KSheaf.compose G).obj ((KSheaf.pullback c hc).obj R) :=
  (sheafEquivKSheaf _ X).functor.mapIso
      ((sheafCompose _ G).mapIso ((Sheaf.pullback _ c).mapIso φ) ≪≫
        KSheaf.sheafComposePullbackIso G hc R) ≪≫
    (sheafEquivKSheaf _ X).counitIso.app _

theorem twistPullbackKSheafIso_def
    (φ : P ≅ (sheafEquivKSheaf (ModuleCat.{u} k) Y).inverse.obj R) :
    twistPullbackKSheafIso hc G φ =
      (sheafEquivKSheaf _ X).functor.mapIso
          ((sheafCompose _ G).mapIso ((Sheaf.pullback _ c).mapIso φ) ≪≫
            KSheaf.sheafComposePullbackIso G hc R) ≪≫
        (sheafEquivKSheaf _ X).counitIso.app _ :=
  (rfl)

/-- The morphism of `twistPullbackKSheafIso`: the K-sheaf morphism of `G(c^* φ)` followed by
`TopCat.KSheaf.sheafComposePullbackIso`, and then the counit of `TopCat.sheafEquivKSheaf`. -/
theorem twistPullbackKSheafIso_hom
    (φ : P ≅ (sheafEquivKSheaf (ModuleCat.{u} k) Y).inverse.obj R) :
    (twistPullbackKSheafIso hc G φ).hom =
      (sheafEquivKSheaf _ X).functor.map
          ((sheafCompose _ G).map ((Sheaf.pullback (ModuleCat.{u} k) c).map φ.hom) ≫
            (KSheaf.sheafComposePullbackIso G hc R).hom) ≫
        (sheafEquivKSheaf _ X).counitIso.hom.app _ := by
  rw [twistPullbackKSheafIso_def, Iso.trans_hom, Functor.mapIso_hom, Iso.trans_hom,
    Functor.mapIso_hom, Functor.mapIso_hom, Iso.app_hom]

/-- **`twistPullbackKSheafIso` on germs.** Take a section of `P` over an open `V ⊆ Y`, send it by
the unit `P ⟶ c_* c^* P` to a section of `c^* P` over `c⁻¹(V)`, apply `G`, and take its germ
along a compact `K ⊆ c⁻¹(V)`. Then `twistPullbackKSheafIso hc G φ` at `K`, read in `G((c^* R)(K))`
by `TopCat.KSheaf.compose_obj_obj_obj`, sends it to `G` of the section read in `R` through `φ`,
its component on `c(K)`, and this component read in `(c^* R)(K)` by
`TopCat.KSheaf.pullback_obj_obj_obj`. -/
theorem map_pullbackPushforwardUnit_app_kGerm_twistPullbackKSheafIso_hom_app
    (φ : P ≅ (sheafEquivKSheaf (ModuleCat.{u} k) Y).inverse.obj R) (V : Opens Y) (K : Compacts X)
    (hK : (K : Set X) ⊆ (Opens.map c).obj V) :
    G.map ((Sheaf.pullbackPushforwardUnit c P).app (op V)) ≫
        Presheaf.kGerm ((sheafCompose _ G).obj
          ((Sheaf.pullback (ModuleCat.{u} k) c).obj P)).obj K ((Opens.map c).obj V) hK ≫
        (twistPullbackKSheafIso hc G φ).hom.hom.app (op K) ≫
        eqToHom (KSheaf.compose_obj_obj_obj _ _ (op K)) =
      G.map (φ.hom.hom.app (op V) ≫
        eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj _ Y R V) ≫
        R.obj.kRestrict V (K.map c c.hom.continuous)
          (by rw [Compacts.coe_map]; exact Set.image_subset_iff.2 hK) ≫
        eqToHom (KSheaf.pullback_obj_obj_obj hc R K).symm) := by
  rw [twistPullbackKSheafIso_hom]
  -- the counit of `sheafEquivKSheaf` sends the germ along `K` to the component on `K`
  refine (whisker_eq _
    (kGerm_sheafEquivKSheaf_functor_map_comp_counitIso_hom_app_assoc (C := ModuleCat.{u} k) _ K _
      hK _)).trans ?_
  -- `φ` passes through the unit by naturality, and the twisted pullback reads a section over
  -- `c⁻¹(V)` through its components on `c(K)`
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, sheafCompose_map_hom,
    Functor.whiskerRight_app, Category.assoc, ← Functor.map_comp_assoc,
    ← Sheaf.pullbackPushforwardUnit_naturality_app, Functor.map_comp, Category.assoc,
    eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp,
    KSheaf.sheafComposePullbackIso_hom_hom_app_kRestrict, ← Functor.map_comp]

end TwistPullbackKSheafIso

namespace EquivariantStructure

variable {G : Type*} [Group G] {X Y W : TopCat.{u}} [T2Space X] [LocallyCompactSpace X]
  [T2Space Y] [LocallyCompactSpace Y] {σ : G →* (X ≃ₜ X)} {ρ : G →* (Y ≃ₜ Y)}
  {k : Type u} [CommRing k] {c : X ⟶ Y} (hc : Function.Injective c)
  (hcσ : ∀ g x, c (σ g x) = ρ g (c x)) (p : X ⟶ W) (hp : ∀ g x, p (σ g x) = p x)
  (hpp : IsProperMap p) {R : KSheaf (ModuleCat.{u} k) Y}
  (e : EquivariantStructure ρ ((sheafEquivKSheaf (ModuleCat.{u} k) Y).inverse.obj R))

include hc in
/-- The computation behind `pullback_kPushforwardAction_app_comp`, for any morphism `β` from the
germs of `c^* P` along `p⁻¹(K)` to `R(c(p⁻¹ K))` that sends the germ of the pullback of a section
of `P` over `V` to the component of that section on `c(p⁻¹ K)`. -/
private theorem pullback_kPushforwardAction_app_comp_aux (g : G) (K : Compacts W)
    (β : (Presheaf.toKPresheaf ((Sheaf.pullback (ModuleCat.{u} k) c).obj
        ((sheafEquivKSheaf _ Y).inverse.obj R)).obj).obj (op (Compacts.properPreimage hpp K)) ⟶
      R.obj.obj (op ((Compacts.properPreimage hpp K).map c c.hom.continuous)))
    (hβ : ∀ (V : Opens Y)
      (hV : (Compacts.properPreimage hpp K : Set X) ⊆ (Opens.map c).obj V),
      (Sheaf.pullbackPushforwardUnit c ((sheafEquivKSheaf _ Y).inverse.obj R)).app (op V) ≫
          Presheaf.kGerm ((Sheaf.pullback (ModuleCat.{u} k) c).obj
            ((sheafEquivKSheaf _ Y).inverse.obj R)).obj (Compacts.properPreimage hpp K)
            ((Opens.map c).obj V) hV ≫ β =
        eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj _ Y R V) ≫
          R.obj.kRestrict V ((Compacts.properPreimage hpp K).map c c.hom.continuous)
            (by rw [Compacts.coe_map]; exact Set.image_subset_iff.2 hV))
    (a : R.obj.obj (op ((Compacts.properPreimage hpp K).map c c.hom.continuous)) ⟶
      R.obj.obj (op ((Compacts.properPreimage hpp K).map c c.hom.continuous)))
    (ha : ∀ (V : Opens Y)
      (hV : (((Compacts.properPreimage hpp K).map c c.hom.continuous : Compacts Y) : Set Y) ⊆ V)
      (hV' : (((Compacts.properPreimage hpp K).map c c.hom.continuous : Compacts Y) : Set Y) ⊆
        (Opens.map (actionHom ρ g)).obj V),
      (e.iso g).hom.app (op V) ≫ eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj _ Y R V) ≫
          R.obj.kRestrict V _ hV =
        eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj _ Y R _) ≫ R.obj.kRestrict _ _ hV' ≫ a) :
    ((e.pullback c hcσ).kPushforwardAction p hp hpp g).app (op K) ≫ β = β ≫ a := by
  refine Sheaf.pullback_toKPresheaf_hom_ext hc R (Compacts.properPreimage hpp K)
    (f₁ := _ ≫ β) (f₂ := β ≫ a) fun V hV ↦ ?_
  obtain ⟨V₀, rfl⟩ : ∃ V₀, (Opens.map (actionHom ρ g)).obj V₀ = V :=
    ⟨(Opens.map (actionHom ρ g⁻¹)).obj V, by
      rw [← map_actionHom_mul_obj, inv_mul_cancel, map_actionHom_one_obj]⟩
  have hV₀ : (Compacts.properPreimage hpp K : Set X) ⊆ (Opens.map c).obj V₀ := by
    rw [map_map_actionHom_obj c hcσ] at hV
    intro x hx
    simpa [actionHom_apply] using
      hV (show p (σ g⁻¹ x) ∈ (K : Set W) by rw [hp]; exact hx)
  obtain ⟨U, hKU, hUV₀⟩ : ∃ U : Opens W, (K : Set W) ⊆ U ∧
      (Opens.map p).obj U ≤ (Opens.map c).obj V₀ :=
    ⟨⟨_, isClosedMap_iff_kernImage.mp hpp.isClosedMap ((Opens.map c).obj V₀).isOpen⟩,
      Set.subset_kernImage_iff.mpr hV₀, Set.subset_kernImage_iff.mp subset_rfl⟩
  have hUV : (Opens.map p).obj U ≤ (Opens.map c).obj ((Opens.map (actionHom ρ g)).obj V₀) := by
    rw [map_map_actionHom_obj c hcσ, ← map_actionHom_obj_map_obj p hp g U]
    exact (Opens.map _).monotone hUV₀
  have hKU' : (Compacts.properPreimage hpp K : Set X) ⊆ (Opens.map p).obj U :=
    Set.preimage_mono hKU
  rw [← Presheaf.kGerm_res _ _ (homOfLE hUV) hKU', Category.assoc, Category.assoc,
    (e.pullback c hcσ).kGerm_kPushforwardAction_app_assoc p hp hpp g K U hKU]
  have h1 : (Sheaf.pullbackPushforwardUnit c ((sheafEquivKSheaf _ Y).inverse.obj R)).app
        (op ((Opens.map (actionHom ρ g)).obj V₀)) ≫
      ((Sheaf.pullback _ c).obj ((sheafEquivKSheaf _ Y).inverse.obj R)).obj.map
        (homOfLE hUV).op ≫
      ((Sheaf.pullback _ c).obj ((sheafEquivKSheaf _ Y).inverse.obj R)).obj.map
          (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g U).symm)) ≫
        ((e.pullback c hcσ).iso g).hom.app (op ((Opens.map p).obj U)) =
      (e.iso g).hom.app (op V₀) ≫
        (Sheaf.pullbackPushforwardUnit c ((sheafEquivKSheaf _ Y).inverse.obj R)).app (op V₀) ≫
        ((Sheaf.pullback _ c).obj ((sheafEquivKSheaf _ Y).inverse.obj R)).obj.map
          (homOfLE hUV₀).op := by
    rw [← e.pullbackPushforwardUnit_app_comp_pullback_iso_hom_app_assoc c hcσ g V₀,
      ← ((e.pullback c hcσ).iso g).hom.naturality (homOfLE hUV₀).op, Presheaf.pushforward_obj_map,
      ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    -- both sides restrict along maps between the same two opens, and such maps are equal
    rfl
  have hC : (((Compacts.properPreimage hpp K).map c c.hom.continuous : Compacts Y) : Set Y) ⊆
      V₀ := by
    rw [Compacts.coe_map]
    exact Set.image_subset_iff.2 hV₀
  rw [Presheaf.kGerm_res_assoc, reassoc_of% (hβ _ hV), ← ha V₀ hC, ← hβ V₀ hV₀,
    ← Presheaf.kGerm_res _ _ (homOfLE hUV₀) hKU', reassoc_of% h1, Category.assoc]

/-- **The action of `g` on the K-sheaf of a pullback.** Let `β` be the isomorphism from the
K-sheaf of `c^* P` to the K-sheaf pullback `K' ↦ R(c(K'))`: the K-sheaf of
`TopCat.Sheaf.sheafEquivKSheafInversePullbackIso` followed by the counit of
`TopCat.sheafEquivKSheaf`. Fix `g` and a compact `K ⊆ W`, and let `a` be an endomorphism of
`R(C)`, `C = c(p⁻¹(K))`, such that for every open `V ⊇ C` the isomorphism of `g` of `e` over `V`,
followed by the component on `C`, is the component on `C` over `(ρ g)⁻¹(V)` followed by `a`.
Then the component of `β` at `p⁻¹(K)`, read in `R(C)` through
`TopCat.KSheaf.pullback_obj_obj_obj`, takes the action `EquivariantStructure.kPushforwardAction`
of `g` for the structure `e.pullback c hcσ` to `a`. -/
theorem pullback_kPushforwardAction_app_comp (g : G) (K : Compacts W)
    (a : R.obj.obj (op ((Compacts.properPreimage hpp K).map c c.hom.continuous)) ⟶
      R.obj.obj (op ((Compacts.properPreimage hpp K).map c c.hom.continuous)))
    (ha : ∀ (V : Opens Y)
      (hV : (((Compacts.properPreimage hpp K).map c c.hom.continuous : Compacts Y) : Set Y) ⊆ V)
      (hV' : (((Compacts.properPreimage hpp K).map c c.hom.continuous : Compacts Y) : Set Y) ⊆
        (Opens.map (actionHom ρ g)).obj V),
      (e.iso g).hom.app (op V) ≫ eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj _ Y R V) ≫
          R.obj.kRestrict V _ hV =
        eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj _ Y R _) ≫ R.obj.kRestrict _ _ hV' ≫ a) :
    ((e.pullback c hcσ).kPushforwardAction p hp hpp g).app (op K) ≫
        ((sheafEquivKSheaf _ X).functor.map
            ((Sheaf.sheafEquivKSheafInversePullbackIso hc).hom.app R) ≫
          (sheafEquivKSheaf _ X).counitIso.hom.app _).hom.app (op (Compacts.properPreimage hpp K)) ≫
        eqToHom (KSheaf.pullback_obj_obj_obj hc R _) =
      ((sheafEquivKSheaf _ X).functor.map
            ((Sheaf.sheafEquivKSheafInversePullbackIso hc).hom.app R) ≫
          (sheafEquivKSheaf _ X).counitIso.hom.app _).hom.app (op (Compacts.properPreimage hpp K)) ≫
        eqToHom (KSheaf.pullback_obj_obj_obj hc R _) ≫ a :=
  (e.pullback_kPushforwardAction_app_comp_aux hc hcσ p hp hpp g K _
    (fun V hV ↦ Sheaf.pullbackPushforwardUnit_app_kGerm_comp hc R V _ hV) a ha).trans
    (Category.assoc _ _ _)

section Twist

variable {L : Type u} [AddCommGroup L] [Module k L] [Module.FinitePresentation k L]
  (τ : Representation k G L)

omit [Module.FinitePresentation k L] in
include hc in
/-- The computation behind `twist_pullback_kPushforwardAction_app_comp`, for any morphism `Ψ` out
of the germs of `Hom(L, c^* P)` along `p⁻¹(K)` that is `Hom(L, -)` of a morphism `β` as in
`pullback_kPushforwardAction_app_comp_aux` on germs. -/
private theorem twist_pullback_kPushforwardAction_app_comp_aux (g : G) (K : Compacts W)
    (β : (Presheaf.toKPresheaf ((Sheaf.pullback (ModuleCat.{u} k) c).obj
        ((sheafEquivKSheaf _ Y).inverse.obj R)).obj).obj (op (Compacts.properPreimage hpp K)) ⟶
      R.obj.obj (op ((Compacts.properPreimage hpp K).map c c.hom.continuous)))
    (hβ : ∀ (V : Opens Y)
      (hV : (Compacts.properPreimage hpp K : Set X) ⊆ (Opens.map c).obj V),
      (Sheaf.pullbackPushforwardUnit c ((sheafEquivKSheaf _ Y).inverse.obj R)).app (op V) ≫
          Presheaf.kGerm ((Sheaf.pullback (ModuleCat.{u} k) c).obj
            ((sheafEquivKSheaf _ Y).inverse.obj R)).obj (Compacts.properPreimage hpp K)
            ((Opens.map c).obj V) hV ≫ β =
        eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj _ Y R V) ≫
          R.obj.kRestrict V ((Compacts.properPreimage hpp K).map c c.hom.continuous)
            (by rw [Compacts.coe_map]; exact Set.image_subset_iff.2 hV))
    (a : R.obj.obj (op ((Compacts.properPreimage hpp K).map c c.hom.continuous)) ⟶
      R.obj.obj (op ((Compacts.properPreimage hpp K).map c c.hom.continuous)))
    (ha : ∀ (V : Opens Y)
      (hV : (((Compacts.properPreimage hpp K).map c c.hom.continuous : Compacts Y) : Set Y) ⊆ V)
      (hV' : (((Compacts.properPreimage hpp K).map c c.hom.continuous : Compacts Y) : Set Y) ⊆
        (Opens.map (actionHom ρ g)).obj V),
      (e.iso g).hom.app (op V) ≫ eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj _ Y R V) ≫
          R.obj.kRestrict V _ hV =
        eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj _ Y R _) ≫ R.obj.kRestrict _ _ hV' ≫ a)
    (Ψ : (Presheaf.toKPresheaf ((sheafCompose _ (ihom (ModuleCat.of k L))).obj
        ((Sheaf.pullback (ModuleCat.{u} k) c).obj
          ((sheafEquivKSheaf _ Y).inverse.obj R))).obj).obj (op (Compacts.properPreimage hpp K)) ⟶
      (ihom (ModuleCat.of k L)).obj
        (R.obj.obj (op ((Compacts.properPreimage hpp K).map c c.hom.continuous))))
    (hΨ : ∀ (U : Opens X) (hU : (Compacts.properPreimage hpp K : Set X) ⊆ U),
      Presheaf.kGerm ((sheafCompose _ (ihom (ModuleCat.of k L))).obj
          ((Sheaf.pullback (ModuleCat.{u} k) c).obj
            ((sheafEquivKSheaf _ Y).inverse.obj R))).obj _ U hU ≫ Ψ =
        (ihom (ModuleCat.of k L)).map (Presheaf.kGerm ((Sheaf.pullback (ModuleCat.{u} k) c).obj
          ((sheafEquivKSheaf _ Y).inverse.obj R)).obj _ U hU ≫ β)) :
    (((e.pullback c hcσ).twist τ).kPushforwardAction p hp hpp g).app (op K) ≫ Ψ =
      Ψ ≫ (ihom (ModuleCat.of k L)).map a ≫
        (MonoidalClosed.pre (ModuleCat.ofHom (τ g⁻¹))).app _ := by
  have hu := e.pullback_kPushforwardAction_app_comp_aux hc hcσ p hp hpp g K β hβ a ha
  rw [← cancel_epi ((Sheaf.toKPresheafPushforwardIso p hpp _).hom.app (op K))]
  refine Presheaf.toKPresheaf_hom_ext _ fun U hU ↦ ?_
  have hKU' : (Compacts.properPreimage hpp K : Set X) ⊆ (Opens.map p).obj U :=
    Set.preimage_mono hU
  rw [Sheaf.kGerm_toKPresheafPushforwardIso_hom_app_assoc,
    Sheaf.kGerm_toKPresheafPushforwardIso_hom_app_assoc]
  -- `erw`: the compact set of the goal is the image of `K` under the base change functor of
  -- `KPresheaf.pushforward`, which is `Compacts.properPreimage hpp K` only after unfolding
  erw [kGerm_kPushforwardAction_app_assoc _ p hp hpp g K U hU]
  have key : (ihom (ModuleCat.of k L)).map
        (((Sheaf.pullback _ c).obj ((sheafEquivKSheaf _ Y).inverse.obj R)).obj.map
          (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g U).symm))) ≫
      (ihom (ModuleCat.of k L)).map
        (((e.pullback c hcσ).iso g).hom.app (op ((Opens.map p).obj U))) ≫
      (MonoidalClosed.pre (ModuleCat.ofHom (τ g⁻¹))).app _ ≫
      (ihom (ModuleCat.of k L)).map (Presheaf.kGerm ((Sheaf.pullback (ModuleCat.{u} k) c).obj
          ((sheafEquivKSheaf _ Y).inverse.obj R)).obj _ _ hKU' ≫ β) =
      (ihom (ModuleCat.of k L)).map (Presheaf.kGerm ((Sheaf.pullback (ModuleCat.{u} k) c).obj
          ((sheafEquivKSheaf _ Y).inverse.obj R)).obj _ _ hKU' ≫ β) ≫
        (ihom (ModuleCat.of k L)).map a ≫ (MonoidalClosed.pre (ModuleCat.ofHom (τ g⁻¹))).app _ := by
    rw [← (MonoidalClosed.pre (ModuleCat.ofHom (τ g⁻¹))).naturality, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, Category.assoc,
      ← kGerm_kPushforwardAction_app_assoc _ p hp hpp g K U hU, hu]
  have hiso : (((e.pullback c hcσ).twist τ).iso g).hom.app (op ((Opens.map p).obj U)) =
      (ihom (ModuleCat.of k L)).map
        (((e.pullback c hcσ).iso g).hom.app (op ((Opens.map p).obj U))) ≫
      (MonoidalClosed.pre (ModuleCat.ofHom (τ g⁻¹))).app _ := by
    rw [twist_iso, twistIso_hom_app]
  rw [hiso]
  -- `erw`: the sheaf `Hom(L, c^* P)` is `sheafCompose` of `c^* P`, whose sections are those of
  -- `c^* P` under `ihom L` only after unfolding `sheafCompose`
  erw [hΨ _ hKU', reassoc_of% (hΨ _ hKU')]
  exact key

/-- **The action of `g` on the K-sheaf of a twisted pullback.** Let `Φ` be the isomorphism from
the K-sheaf of `Hom(L, c^* P)` to the K-sheaf `K' ↦ Hom(L, R(c(K')))`: the K-sheaf of
`TopCat.KSheaf.sheafComposePullbackIso` followed by the counit of `TopCat.sheafEquivKSheaf`. Fix
`g` and a compact `K ⊆ W`, and let `a` be an endomorphism of `R(C)`, `C = c(p⁻¹(K))`, such that
for every open `V ⊇ C` the isomorphism of `g` of `e` over `V`, followed by the component on `C`,
is the component on `C` over `(ρ g)⁻¹(V)` followed by `a`. Then the component of `Φ` at
`p⁻¹(K)`, read in `Hom(L, R(C))` through `TopCat.KSheaf.compose_obj_obj_obj` and
`TopCat.KSheaf.pullback_obj_obj_obj`, takes the action
`EquivariantStructure.kPushforwardAction` of `g` for the structure `(e.pullback c hcσ).twist τ`
to `φ ↦ a ∘ φ ∘ τ(g⁻¹)`, that is `(ihom L).map a` followed by `MonoidalClosed.pre` of
`τ(g⁻¹)`. -/
theorem twist_pullback_kPushforwardAction_app_comp (g : G) (K : Compacts W)
    (a : R.obj.obj (op ((Compacts.properPreimage hpp K).map c c.hom.continuous)) ⟶
      R.obj.obj (op ((Compacts.properPreimage hpp K).map c c.hom.continuous)))
    (ha : ∀ (V : Opens Y)
      (hV : (((Compacts.properPreimage hpp K).map c c.hom.continuous : Compacts Y) : Set Y) ⊆ V)
      (hV' : (((Compacts.properPreimage hpp K).map c c.hom.continuous : Compacts Y) : Set Y) ⊆
        (Opens.map (actionHom ρ g)).obj V),
      (e.iso g).hom.app (op V) ≫ eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj _ Y R V) ≫
          R.obj.kRestrict V _ hV =
        eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj _ Y R _) ≫ R.obj.kRestrict _ _ hV' ≫ a) :
    (((e.pullback c hcσ).twist τ).kPushforwardAction p hp hpp g).app (op K) ≫
        ((sheafEquivKSheaf _ X).functor.map
            (KSheaf.sheafComposePullbackIso (ihom (ModuleCat.of k L)) hc R).hom ≫
          (sheafEquivKSheaf _ X).counitIso.hom.app _).hom.app (op (Compacts.properPreimage hpp K)) ≫
        eqToHom (KSheaf.compose_obj_obj_obj _ _ _) ≫
        (ihom (ModuleCat.of k L)).map (eqToHom (KSheaf.pullback_obj_obj_obj hc R _)) =
      ((sheafEquivKSheaf _ X).functor.map
            (KSheaf.sheafComposePullbackIso (ihom (ModuleCat.of k L)) hc R).hom ≫
          (sheafEquivKSheaf _ X).counitIso.hom.app _).hom.app (op (Compacts.properPreimage hpp K)) ≫
        eqToHom (KSheaf.compose_obj_obj_obj _ _ _) ≫
        (ihom (ModuleCat.of k L)).map (eqToHom (KSheaf.pullback_obj_obj_obj hc R _)) ≫
        (ihom (ModuleCat.of k L)).map a ≫ (MonoidalClosed.pre (ModuleCat.ofHom (τ g⁻¹))).app _ := by
  refine (e.twist_pullback_kPushforwardAction_app_comp_aux hc hcσ p hp hpp τ g K _
    (fun V hV ↦ Sheaf.pullbackPushforwardUnit_app_kGerm_comp hc R V _ hV) a ha
    (((sheafEquivKSheaf _ X).functor.map
            (KSheaf.sheafComposePullbackIso (ihom (ModuleCat.of k L)) hc R).hom ≫
          (sheafEquivKSheaf _ X).counitIso.hom.app _).hom.app (op (Compacts.properPreimage hpp K)) ≫
        eqToHom (KSheaf.compose_obj_obj_obj _ _ _) ≫
        (ihom (ModuleCat.of k L)).map (eqToHom (KSheaf.pullback_obj_obj_obj hc R _)))
    (fun U hU ↦ ?_)).trans ?_
  · refine (TopCat.kGerm_sheafEquivKSheaf_functor_map_comp_counitIso_hom_app_assoc
      (KSheaf.sheafComposePullbackIso (ihom (ModuleCat.of k L)) hc R).hom
      (Compacts.properPreimage hpp K) U hU _).trans ?_
    refine Eq.trans ?_ (congrArg (ihom (ModuleCat.of k L)).map
      (TopCat.kGerm_sheafEquivKSheaf_functor_map_comp_counitIso_hom_app_assoc
        (F := ((sheafEquivKSheaf _ Y).inverse ⋙ Sheaf.pullback _ c).obj R)
        ((Sheaf.sheafEquivKSheafInversePullbackIso hc).hom.app R) (Compacts.properPreimage hpp K)
        U hU _)).symm
    rw [KSheaf.sheafComposePullbackIso_def, Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
      NatTrans.comp_app, Iso.app_hom, Functor.mapIso_hom, sheafCompose_map_hom,
      Functor.whiskerRight_app]
    simp only [eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp]
    refine (Category.assoc _ _ _).trans ?_
    refine (whisker_eq _ (KSheaf.sheafComposeIso_hom_app_hom_app_kRestrict_assoc
      (ihom (ModuleCat.of k L)) ((KSheaf.pullback c hc).obj R) U _ hU _)).trans ?_
    exact (whisker_eq _ (Functor.map_comp _ _ _).symm).trans (Functor.map_comp _ _ _).symm
  · exact (Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))

/-- **The action of `g` on the K-sheaf of a twisted pullback, for a sheaf isomorphic to that of
`R`.** The form of `twist_pullback_kPushforwardAction_app_comp` for a sheaf `P` on `Y` with an
equivariant structure `e'` and an isomorphism `φ : P ≅ (sheafEquivKSheaf _ Y).inverse.obj R`. The
map `Φ` is replaced by `twistPullbackKSheafIso hc (ihom L) φ`, which is `Φ` preceded by
`Hom(L, c^* -)` of `φ`, and the hypothesis on `a` reads the sections of `P` in `R` through `φ`:
for every open `V ⊇ C`, the isomorphism of `g` of `e'` over `V`, followed by `φ` over `V` and the
component on `C`, is `φ` over `(ρ g)⁻¹(V)`, followed by the component on `C` and by `a`. -/
theorem twist_pullback_kPushforwardAction_app_comp_of_iso {P : TopCat.Sheaf (ModuleCat.{u} k) Y}
    (φ : P ≅ (sheafEquivKSheaf (ModuleCat.{u} k) Y).inverse.obj R)
    (e' : EquivariantStructure ρ P) (g : G) (K : Compacts W)
    (a : R.obj.obj (op ((Compacts.properPreimage hpp K).map c c.hom.continuous)) ⟶
      R.obj.obj (op ((Compacts.properPreimage hpp K).map c c.hom.continuous)))
    (ha : ∀ (V : Opens Y)
      (hV : (((Compacts.properPreimage hpp K).map c c.hom.continuous : Compacts Y) : Set Y) ⊆ V)
      (hV' : (((Compacts.properPreimage hpp K).map c c.hom.continuous : Compacts Y) : Set Y) ⊆
        (Opens.map (actionHom ρ g)).obj V),
      (e'.iso g).hom.app (op V) ≫ φ.hom.hom.app (op V) ≫
          eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj _ Y R V) ≫ R.obj.kRestrict V _ hV =
        φ.hom.hom.app (op ((Opens.map (actionHom ρ g)).obj V)) ≫
          eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj _ Y R _) ≫ R.obj.kRestrict _ _ hV' ≫ a) :
    (((e'.pullback c hcσ).twist τ).kPushforwardAction p hp hpp g).app (op K) ≫
        (twistPullbackKSheafIso hc (ihom (ModuleCat.of k L)) φ).hom.hom.app
          (op (Compacts.properPreimage hpp K)) ≫
        eqToHom (KSheaf.compose_obj_obj_obj _ _ _) ≫
        (ihom (ModuleCat.of k L)).map (eqToHom (KSheaf.pullback_obj_obj_obj hc R _)) =
      (twistPullbackKSheafIso hc (ihom (ModuleCat.of k L)) φ).hom.hom.app
          (op (Compacts.properPreimage hpp K)) ≫
        eqToHom (KSheaf.compose_obj_obj_obj _ _ _) ≫
        (ihom (ModuleCat.of k L)).map (eqToHom (KSheaf.pullback_obj_obj_obj hc R _)) ≫
        (ihom (ModuleCat.of k L)).map a ≫ (MonoidalClosed.pre (ModuleCat.ofHom (τ g⁻¹))).app _ := by
  rw [twistPullbackKSheafIso_hom]
  -- the structure on the sheaf of `R` for which `φ` is equivariant
  let e := ofIso e' φ.symm
  have hφ : IsHom e' e φ.hom := IsHom.inv (φ := φ.symm) (isHom_ofIso e' φ.symm)
  -- the action is moved across `Hom(L, c^* φ)` ...
  have h1 := NatTrans.congr_app (((hφ.pullback c hcσ).twist τ).kPushforwardAction_comp
    p hp hpp g) (op K)
  -- ... to the structure `e`, where `twist_pullback_kPushforwardAction_app_comp` computes it
  have h2 := e.twist_pullback_kPushforwardAction_app_comp hc hcσ p hp hpp τ g K a
    fun V hV hV' ↦ by
      rw [ofIso_iso_hom_app, Iso.symm_hom, Iso.symm_inv, Category.assoc, Category.assoc,
        ha V hV hV', ← Category.assoc,
        ← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id,
        ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app]
      exact Category.id_comp _
  simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    Category.assoc] at h1 h2 ⊢
  refine Eq.trans ?_ ((whisker_eq _ h2).trans (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans ?_)
  -- `erw` and `rfl`: the component at `p⁻¹(K)` of the K-sheaf morphism of a morphism of sheaves
  -- is the component at `K` of its pushforward to `W`, which `h1` is about, by definition only
  erw [h1]
  rfl

end Twist

end EquivariantStructure

end SymplecticGeometry
