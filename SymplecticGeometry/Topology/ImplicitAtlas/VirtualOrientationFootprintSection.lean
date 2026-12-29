/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationSheaf
import SymplecticGeometry.CategoryTheory.ConcreteCategory.EqToHom

/-!
# Sections of the virtual orientation sheaf over a footprint

Let `𝒜` be an implicit atlas with boundary on `X` and `k` a commutative ring. Over an open `U` of
`X` inside the footprint `V_I`, the projection `virtualOrientationSheafπ 𝒜 k I` of the virtual
orientation sheaf `𝔬_X` to the pushforward `ι_I_* 𝓛_I` of the chart orientation sheaf is a
bijection on sections. So a global section `t` of `𝓛_I = chartOrientationSheaf 𝒜 k I` gives a
section of `𝔬_X` over `V_I`, the one whose `I`-th component is `t`.

## Main declarations

* `TauCeti.ImplicitAtlasWithBoundary.isIso_virtualOrientationSheafπ_hom_app` and
  `virtualOrientationSheafπ_hom_app_bijective`: over an open `U ⊆ V_I`, the component of
  `virtualOrientationSheafπ 𝒜 k I` is an isomorphism of `k`-modules. Its stalk maps at the points
  of `U` are isomorphisms (`isIso_stalkFunctor_map_virtualOrientationSheafπ`), which suffices for
  a map of sheaves of modules (Mathlib's `TopCat.Presheaf.app_isIso_of_stalkFunctor_map_iso`).
* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafFootprintSection 𝒜 k I t`: the section
  of `𝔬_X` over `V_I` attached to a global section `t` of `chartOrientationSheaf 𝒜 k I`. Its image
  under `virtualOrientationSheafπ 𝒜 k I` is the restriction of `t` to the preimage of `V_I`
  (`virtualOrientationSheafπ_hom_app_virtualOrientationSheafFootprintSection`), and so is the image
  of its germs on stalks
  (`stalkFunctor_map_virtualOrientationSheafπ_germ_virtualOrientationSheafFootprintSection`).
  Over an open `W ⊆ V_I`, the projection sends its restriction to `W` to the restriction of `t`
  (`virtualOrientationSheafπ_hom_app_map_virtualOrientationSheafFootprintSection`), an instance
  of `virtualOrientationSheafπ_hom_app_map_of_hom_app_eq`: the restriction of a section whose
  `I`-th component is the restriction of `t` has as `I`-th component the restriction of `t`.
* `TauCeti.ImplicitAtlasWithBoundary.map_virtualOrientationSheafFootprintSection_inf_eq`: for a
  family of global sections `t I` of the chart orientation sheaves that is compatible under
  `chartOrientationSheafIso`, the sections over `V_I` and `V_J` attached to `t I` and `t J` agree
  on `V_I ∩ V_J`, for all finite `I` and `J`. Over an open `W ⊆ V_I ∩ V_K` with `I ⊆ K`, the
  projection to `ι_K_* 𝓛_K` sends the restriction of the section attached to `t I` to the
  restriction of `t K`
  (`virtualOrientationSheafπ_hom_app_map_virtualOrientationSheafFootprintSection_of_subset`, from
  `sheafRestrict_map_virtualOrientationSheafπ_comp_chartOrientationSheafRestrictIso_hom` and
  `chartOrientationSheafRestrictIso_hom_hom_app_res_of_chartOrientationSheafIso`); apply this with
  `K = I ∪ J`, over which the projection is injective on `V_I ∩ V_J`.

Neither local orientability nor the invertibility of the orders of the groups `Γ_α` is used.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the virtual orientation sheaf), and the proof of Theorem 9.2.10 (the gluing of compatible
  chart orientations into a section of the virtual orientation sheaf).
-/

public section

open CategoryTheory Opposite TopCat TopologicalSpace

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

variable (k : Type w) [CommRing k]

/-- Over an open `U` of `X` inside the footprint `V_I`, the component of the projection
`virtualOrientationSheafπ 𝒜 k I` from the sections of the virtual orientation sheaf over `U` to
those of the pushforward `ι_I_* 𝓛_I` is an isomorphism of `k`-modules. -/
theorem isIso_virtualOrientationSheafπ_hom_app (I : Finset A) (U : Opens (TopCat.of X))
    (hU : (U : Set X) ⊆ 𝒜.footprint I) :
    IsIso ((𝒜.virtualOrientationSheafπ k I).hom.app (op U)) :=
  have (x : U) := 𝒜.isIso_stalkFunctor_map_virtualOrientationSheafπ k I (hU x.property)
  TopCat.Presheaf.app_isIso_of_stalkFunctor_map_iso _ U

/-- Over an open `U` of `X` inside the footprint `V_I`, the projection
`virtualOrientationSheafπ 𝒜 k I` is a bijection from the sections of the virtual orientation sheaf
over `U` to those of the pushforward `ι_I_* 𝓛_I`. -/
theorem virtualOrientationSheafπ_hom_app_bijective (I : Finset A) (U : Opens (TopCat.of X))
    (hU : (U : Set X) ⊆ 𝒜.footprint I) :
    Function.Bijective ((𝒜.virtualOrientationSheafπ k I).hom.app (op U)) :=
  have := 𝒜.isIso_virtualOrientationSheafπ_hom_app k I U hU
  ConcreteCategory.bijective_of_isIso _

/-- **The section of the virtual orientation sheaf attached to a chart section.** For a global
section `t` of the chart orientation sheaf `chartOrientationSheaf 𝒜 k I` on `V_I`, the section of
the virtual orientation sheaf `𝔬_X` over the open `V_I` of `X` whose image under the projection
`virtualOrientationSheafπ 𝒜 k I` is the restriction of `t` to the preimage of `V_I` in `V_I`
(`virtualOrientationSheafπ_hom_app_virtualOrientationSheafFootprintSection`). It exists and is
unique since that projection is bijective over `V_I`
(`virtualOrientationSheafπ_hom_app_bijective`). -/
noncomputable def virtualOrientationSheafFootprintSection (I : Finset A)
    (t : ToType ((𝒜.chartOrientationSheaf k I).obj.obj (op ⊤))) :
    ToType ((𝒜.virtualOrientationSheaf k).obj.obj
      (op (⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩ : Opens (TopCat.of X)))) :=
  have := 𝒜.isIso_virtualOrientationSheafπ_hom_app k I ⟨_, 𝒜.isOpen_footprint I⟩ subset_rfl
  inv ((𝒜.virtualOrientationSheafπ k I).hom.app (op ⟨_, 𝒜.isOpen_footprint I⟩))
    ((𝒜.chartOrientationSheaf k I).obj.map (homOfLE le_top).op t)

/-- The image under `virtualOrientationSheafπ 𝒜 k I` of the section of the virtual orientation
sheaf over `V_I` attached to a global section `t` of `chartOrientationSheaf 𝒜 k I` is the
restriction of `t` to the preimage of `V_I`. -/
theorem virtualOrientationSheafπ_hom_app_virtualOrientationSheafFootprintSection (I : Finset A)
    (t : ToType ((𝒜.chartOrientationSheaf k I).obj.obj (op ⊤))) :
    (𝒜.virtualOrientationSheafπ k I).hom.app
        (op (⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩ : Opens (TopCat.of X)))
        (𝒜.virtualOrientationSheafFootprintSection k I t) =
      (𝒜.chartOrientationSheaf k I).obj.map (homOfLE le_top).op t := by
  have := 𝒜.isIso_virtualOrientationSheafπ_hom_app k I ⟨_, 𝒜.isOpen_footprint I⟩ subset_rfl
  rw [virtualOrientationSheafFootprintSection]
  exact IsIso.inv_hom_id_apply _ _

/-- Let `s` be a section of the virtual orientation sheaf over an open `U` of `X` whose image under
`virtualOrientationSheafπ 𝒜 k I` is the restriction of a global section `t` of
`chartOrientationSheaf 𝒜 k I` to the preimage of `U` in `V_I`. Then for every open `W ⊆ U`, the
image of the restriction of `s` to `W` is the restriction of `t` to the preimage of `W`. -/
theorem virtualOrientationSheafπ_hom_app_map_of_hom_app_eq (I : Finset A)
    {U W : Opens (TopCat.of X)} (hWU : W ≤ U)
    (s : ToType ((𝒜.virtualOrientationSheaf k).obj.obj (op U)))
    (t : ToType ((𝒜.chartOrientationSheaf k I).obj.obj (op ⊤)))
    (hs : (𝒜.virtualOrientationSheafπ k I).hom.app (op U) s =
      (𝒜.chartOrientationSheaf k I).obj.map (homOfLE le_top).op t) :
    (𝒜.virtualOrientationSheafπ k I).hom.app (op W)
        ((𝒜.virtualOrientationSheaf k).obj.map (homOfLE hWU).op s) =
      (𝒜.chartOrientationSheaf k I).obj.map (homOfLE le_top).op t := by
  have hn := ConcreteCategory.congr_hom
    ((𝒜.virtualOrientationSheafπ k I).hom.naturality (homOfLE hWU).op) s
  simp only [ConcreteCategory.comp_apply, hs] at hn
  rw [hn]
  -- the sections of `ι_I_* 𝓛_I` over `W` are those of `𝓛_I` over the preimage of `W`
  -- (`TopCat.Sheaf.pushforward_obj_obj_obj`, true by definition)
  refine (eqToHom_apply_self (Sheaf.pushforward_obj_obj_obj _ (𝒜.chartOrientationSheaf k I) W)
    _).symm.trans ((Sheaf.eqToHom_pushforward_obj_obj_obj_pushforward_obj_obj_map_apply _ _
      (homOfLE hWU) _).trans ?_)
  -- and the `eqToHom` of `TopCat.Sheaf.pushforward_obj_obj_obj` over `U` likewise
  exact (congrArg _ (eqToHom_apply_self _ _)).trans (Functor.map_map_apply _ _ _ _ _)

/-- For an open `W` of `X` inside the footprint `V_I`, the projection
`virtualOrientationSheafπ 𝒜 k I` sends the restriction to `W` of the section over `V_I` attached to
a global section `t` of `chartOrientationSheaf 𝒜 k I` to the restriction of `t` to the preimage of
`W` in `V_I`. -/
theorem virtualOrientationSheafπ_hom_app_map_virtualOrientationSheafFootprintSection
    (I : Finset A) (t : ToType ((𝒜.chartOrientationSheaf k I).obj.obj (op ⊤)))
    (W : Opens (TopCat.of X)) (hWI : (W : Set X) ⊆ 𝒜.footprint I) :
    (𝒜.virtualOrientationSheafπ k I).hom.app (op W)
        ((𝒜.virtualOrientationSheaf k).obj.map
          (homOfLE hWI : W ⟶ ⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩).op
          (𝒜.virtualOrientationSheafFootprintSection k I t)) =
      (𝒜.chartOrientationSheaf k I).obj.map (homOfLE le_top).op t :=
  𝒜.virtualOrientationSheafπ_hom_app_map_of_hom_app_eq k I hWI _ t
    (𝒜.virtualOrientationSheafπ_hom_app_virtualOrientationSheafFootprintSection k I t)

/-- A section `s` of the virtual orientation sheaf over `V_I` is the section attached to a global
section `t` of `chartOrientationSheaf 𝒜 k I` if and only if its image under
`virtualOrientationSheafπ 𝒜 k I` is the restriction of `t` to the preimage of `V_I`. -/
theorem eq_virtualOrientationSheafFootprintSection_iff (I : Finset A)
    (t : ToType ((𝒜.chartOrientationSheaf k I).obj.obj (op ⊤)))
    (s : ToType ((𝒜.virtualOrientationSheaf k).obj.obj
      (op (⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩ : Opens (TopCat.of X))))) :
    s = 𝒜.virtualOrientationSheafFootprintSection k I t ↔
      (𝒜.virtualOrientationSheafπ k I).hom.app (op ⟨_, 𝒜.isOpen_footprint I⟩) s =
        (𝒜.chartOrientationSheaf k I).obj.map (homOfLE le_top).op t := by
  rw [← virtualOrientationSheafπ_hom_app_virtualOrientationSheafFootprintSection,
    (𝒜.virtualOrientationSheafπ_hom_app_bijective k I _ subset_rfl).injective.eq_iff]

/-- At a point `x` of the footprint `V_I`, the stalk map of `virtualOrientationSheafπ 𝒜 k I`, an
isomorphism (`isIso_stalkFunctor_map_virtualOrientationSheafπ`), sends the germ at `x` of the
section of the virtual orientation sheaf over `V_I` attached to a global section `t` of
`chartOrientationSheaf 𝒜 k I` to the germ at `x` of the restriction of `t` to the preimage of
`V_I`, a section of the pushforward `ι_I_* 𝓛_I` over `V_I`. -/
theorem stalkFunctor_map_virtualOrientationSheafπ_germ_virtualOrientationSheafFootprintSection
    (I : Finset A) (t : ToType ((𝒜.chartOrientationSheaf k I).obj.obj (op ⊤))) {x : X}
    (hx : x ∈ 𝒜.footprint I) :
    (Presheaf.stalkFunctor (ModuleCat.{w} k) x).map (𝒜.virtualOrientationSheafπ k I).hom
        ((𝒜.virtualOrientationSheaf k).presheaf.germ
          (⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩ : Opens (TopCat.of X)) x hx
          (𝒜.virtualOrientationSheafFootprintSection k I t)) =
      ((Sheaf.pushforward _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
          (𝒜.chartOrientationSheaf k I)).presheaf.germ
          (⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩ : Opens (TopCat.of X)) x hx
        ((𝒜.chartOrientationSheaf k I).obj.map (homOfLE le_top).op t) := by
  rw [Presheaf.stalkFunctor_map_germ_apply,
    virtualOrientationSheafπ_hom_app_virtualOrientationSheafFootprintSection]

/-- Let `I ⊆ K`, and let `t_I` and `t_K` be global sections of `chartOrientationSheaf 𝒜 k I` and
`chartOrientationSheaf 𝒜 k K` such that `chartOrientationSheafIso h` sends the restriction of `t_I`
to `footprintInter I K` to the restriction of `t_K` to `footprintInter K I`. Then over every open
`W` of `X` inside `V_I ∩ V_K`, the projection `virtualOrientationSheafπ 𝒜 k K` sends the
restriction to `W` of the section over `V_I` attached to `t_I` to the restriction of `t_K` to the
preimage of `W` in `V_K`. -/
theorem virtualOrientationSheafπ_hom_app_map_virtualOrientationSheafFootprintSection_of_subset
    {I K : Finset A} (h : I ⊆ K)
    (tI : ToType ((𝒜.chartOrientationSheaf k I).obj.obj (op ⊤)))
    (tK : ToType ((𝒜.chartOrientationSheaf k K).obj.obj (op ⊤)))
    (ht : (𝒜.chartOrientationSheafIso k h).hom.hom.app (op ⊤)
        (eqToHom ((𝒜.footprintInter I K).sheafRestrict_obj_obj_obj'
            (𝒜.chartOrientationSheaf k I) ⊤).symm
          ((𝒜.chartOrientationSheaf k I).obj.map (homOfLE le_top).op tI)) =
      eqToHom (Sheaf.pushforward_obj_obj_obj (𝒜.footprintInterIso I K).hom
          ((𝒜.footprintInter K I).sheafRestrict.obj (𝒜.chartOrientationSheaf k K)) ⊤).symm
        (eqToHom ((𝒜.footprintInter K I).sheafRestrict_obj_obj_obj'
            (𝒜.chartOrientationSheaf k K) _).symm
          ((𝒜.chartOrientationSheaf k K).obj.map (homOfLE le_top).op tK)))
    (W : Opens (TopCat.of X)) (hWI : (W : Set X) ⊆ 𝒜.footprint I)
    (hWK : (W : Set X) ⊆ 𝒜.footprint K) :
    (𝒜.virtualOrientationSheafπ k K).hom.app (op W)
        ((𝒜.virtualOrientationSheaf k).obj.map
          (homOfLE hWI : W ⟶ ⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩).op
          (𝒜.virtualOrientationSheafFootprintSection k I tI)) =
      (𝒜.chartOrientationSheaf k K).obj.map (homOfLE le_top).op tK := by
  -- `W` as the image in `X` of the top open of `W`, over which the comparison lemmas are stated
  set W' : Opens (TopCat.of X) := W.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj ⊤
  have hWW' : W ≤ W' := fun x hx ↦ ⟨⟨x, hx⟩, trivial, rfl⟩
  have hW'I : (W' : Set X) ⊆ 𝒜.footprint I := by
    rintro _ ⟨y, -, rfl⟩
    exact hWI y.property
  have H : (𝒜.virtualOrientationSheafπ k K).hom.app (op W')
        ((𝒜.virtualOrientationSheaf k).obj.map
          (homOfLE hW'I : W' ⟶ ⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩).op
          (𝒜.virtualOrientationSheafFootprintSection k I tI)) =
      (𝒜.chartOrientationSheaf k K).obj.map (homOfLE le_top).op tK := by
    -- the image under `π_I` of the restriction to `W'` of the section attached to `t_I`, as a
    -- section of `ι_I_* 𝓛_I` (`TopCat.Sheaf.pushforward_obj_obj_obj`, true by definition)
    have hI : (𝒜.virtualOrientationSheafπ k I).hom.app (op W')
        ((𝒜.virtualOrientationSheaf k).obj.map
          (homOfLE hW'I : W' ⟶ ⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩).op
          (𝒜.virtualOrientationSheafFootprintSection k I tI)) =
        eqToHom (Sheaf.pushforward_obj_obj_obj
            (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I))) (𝒜.chartOrientationSheaf k I)
            W').symm
          ((𝒜.chartOrientationSheaf k I).obj.map (homOfLE le_top).op tI) :=
      (𝒜.virtualOrientationSheafπ_hom_app_map_virtualOrientationSheafFootprintSection k I tI W'
        hW'I).trans (eqToHom_apply_self _ _).symm
    have hs := ConcreteCategory.congr_hom (congrArg (fun f ↦ f.hom.app (op (⊤ : Opens W)))
      (𝒜.sheafRestrict_map_virtualOrientationSheafπ_comp_chartOrientationSheafRestrictIso_hom k h
        W hWI hWK))
      (eqToHom (W.sheafRestrict_obj_obj_obj' (𝒜.virtualOrientationSheaf k) ⊤).symm
        ((𝒜.virtualOrientationSheaf k).obj.map
          (homOfLE hW'I : W' ⟶ ⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩).op
          (𝒜.virtualOrientationSheafFootprintSection k I tI)))
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply] at hs
    have e : ∀ {F G : Sheaf (Opens.grothendieckTopology (TopCat.of X)) (ModuleCat.{w} k)}
        (f : F ⟶ G) (s : ToType (F.obj.obj (op W'))),
        (W.sheafRestrict.map f).hom.app (op ⊤) (eqToHom (W.sheafRestrict_obj_obj_obj' F ⊤).symm s) =
          eqToHom (W.sheafRestrict_obj_obj_obj' G ⊤).symm (f.hom.app _ s) := fun f s ↦
      (eqToHom_symm_eqToHom_apply _ _).symm.trans <| congrArg _ <| by
        rw [Opens.eqToHom_sheafRestrict_obj_obj_obj'_sheafRestrict_map_hom_app_apply,
          eqToHom_symm_eqToHom_apply]
    rw [e, e, hI, 𝒜.chartOrientationSheafRestrictIso_hom_hom_app_res_of_chartOrientationSheafIso k
      h tI tK ht W hWI hWK ⊤] at hs
    rw [eqToHom_eqToHom_apply] at hs
    refine (eqToHom_symm_eqToHom_apply (W.sheafRestrict_obj_obj_obj' _ ⊤).symm _).symm.trans ?_
    rw [← hs, eqToHom_eqToHom_apply]
    -- the composite `eqToHom` is between the sections of `ι_K_* 𝓛_K` over `W'` and those of
    -- `𝓛_K` over the preimage of `W'`, equal by definition
    exact eqToHom_apply_self _ _
  rw [← Functor.map_map_apply _ (homOfLE hW'I : W' ⟶ ⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩).op
    (homOfLE hWW').op]
  exact 𝒜.virtualOrientationSheafπ_hom_app_map_of_hom_app_eq k K hWW' _ tK H

/-- **The sections over the footprints attached to compatible chart sections agree on overlaps.**
Let `t I` be a global section of `chartOrientationSheaf 𝒜 k I` for every finite `I`, such that
for every `h : I ⊆ J` the isomorphism `chartOrientationSheafIso h` sends the restriction of `t I`
to `footprintInter I J` to the restriction of `t J` to `footprintInter J I`. Then for all finite
`I` and `J`, nested or not, the sections of the virtual orientation sheaf over `V_I` and over `V_J`
attached to `t I` and to `t J` (`virtualOrientationSheafFootprintSection`) have the same
restriction to `V_I ∩ V_J`. Both restrictions are sent by `virtualOrientationSheafπ 𝒜 k (I ∪ J)`,
which is injective over `V_I ∩ V_J ⊆ V_(I ∪ J)`, to the restriction of `t (I ∪ J)`. -/
theorem map_virtualOrientationSheafFootprintSection_inf_eq
    (t : ∀ I, ToType ((𝒜.chartOrientationSheaf k I).obj.obj (op ⊤)))
    (ht : ∀ ⦃I J : Finset A⦄ (h : I ⊆ J), (𝒜.chartOrientationSheafIso k h).hom.hom.app (op ⊤)
        (eqToHom ((𝒜.footprintInter I J).sheafRestrict_obj_obj_obj'
            (𝒜.chartOrientationSheaf k I) ⊤).symm
          ((𝒜.chartOrientationSheaf k I).obj.map (homOfLE le_top).op (t I))) =
      eqToHom (Sheaf.pushforward_obj_obj_obj (𝒜.footprintInterIso I J).hom
          ((𝒜.footprintInter J I).sheafRestrict.obj (𝒜.chartOrientationSheaf k J)) ⊤).symm
        (eqToHom ((𝒜.footprintInter J I).sheafRestrict_obj_obj_obj'
            (𝒜.chartOrientationSheaf k J) _).symm
          ((𝒜.chartOrientationSheaf k J).obj.map (homOfLE le_top).op (t J))))
    (I J : Finset A) :
    (𝒜.virtualOrientationSheaf k).obj.map
        (homOfLE inf_le_left : (⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩ ⊓
          ⟨𝒜.footprint J, 𝒜.isOpen_footprint J⟩ : Opens (TopCat.of X)) ⟶
            ⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩).op
        (𝒜.virtualOrientationSheafFootprintSection k I (t I)) =
      (𝒜.virtualOrientationSheaf k).obj.map
        (homOfLE inf_le_right : (⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩ ⊓
          ⟨𝒜.footprint J, 𝒜.isOpen_footprint J⟩ : Opens (TopCat.of X)) ⟶
            ⟨𝒜.footprint J, 𝒜.isOpen_footprint J⟩).op
        (𝒜.virtualOrientationSheafFootprintSection k J (t J)) := by
  let U : Opens (TopCat.of X) :=
    ⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩ ⊓ ⟨𝒜.footprint J, 𝒜.isOpen_footprint J⟩
  have hK : (U : Set X) ⊆ 𝒜.footprint (I ∪ J) :=
    𝒜.footprint_inter_footprint_subset_footprint_union I J
  refine (𝒜.virtualOrientationSheafπ_hom_app_bijective k (I ∪ J) U hK).injective ?_
  exact (𝒜.virtualOrientationSheafπ_hom_app_map_virtualOrientationSheafFootprintSection_of_subset
    k Finset.subset_union_left (t I) (t _) (ht _) U Set.inter_subset_left hK).trans
      (𝒜.virtualOrientationSheafπ_hom_app_map_virtualOrientationSheafFootprintSection_of_subset
        k Finset.subset_union_right (t J) (t _) (ht _) U Set.inter_subset_right hK).symm

end TauCeti.ImplicitAtlasWithBoundary

end
