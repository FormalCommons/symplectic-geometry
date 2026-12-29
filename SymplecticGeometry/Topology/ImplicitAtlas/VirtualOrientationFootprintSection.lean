/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationSheaf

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

Neither local orientability nor the invertibility of the orders of the groups `Γ_α` is used.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the virtual orientation sheaf).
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

end TauCeti.ImplicitAtlasWithBoundary

end
