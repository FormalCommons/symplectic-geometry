/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationSheaf
public import SymplecticGeometry.Topology.Sheaves.ExtensionByZero

/-!
# The virtual orientation sheaf relative to the boundary

Let `𝒜` be an implicit atlas with boundary on `X`, and `𝔬_X = virtualOrientationSheaf 𝒜 k` its
virtual orientation sheaf. This file defines the virtual orientation sheaf relative to the
boundary `∂X` and its map to `𝔬_X`.

## Main results

* `virtualOrientationRelBoundary 𝒜 k`: the virtual orientation sheaf relative to the boundary,
  `j_! j^* 𝔬_X` for the inclusion `j` of the interior `X ∖ ∂X` (`baseInteriorOpens`, open since
  `∂X` is closed by Tau Ceti's `isClosed_baseBoundary`), built with
  `TopCat.Sheaf.extendByZeroRestrictFunctor` as for a manifold in
  `SymplecticGeometry.orientationRelBoundarySheafIso`. The counit of the adjunction between
  extension by zero and restriction is the monomorphism `virtualOrientationRelBoundaryι` into
  `𝔬_X`, an isomorphism on stalks off `∂X`
  (`isIso_stalkFunctor_map_virtualOrientationRelBoundaryι`), and the stalks of
  `virtualOrientationRelBoundary 𝒜 k` vanish on `∂X`
  (`isZero_stalk_virtualOrientationRelBoundary`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (where the virtual orientation sheaf relative to the boundary is defined as `j_! j^* 𝔬_X`) and
  Definition A.6.2 (the manifold case: the relative orientation sheaf of a manifold with boundary,
  built from its orientation sheaf by extension by zero, which the docstring of
  `virtualOrientationRelBoundary` compares with).
-/

public section

open CategoryTheory Limits TopCat TopologicalSpace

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

/-- The interior `X ∖ ∂X` of the base of an implicit atlas with boundary, an open set of `X` since
the boundary `∂X` is closed (`isClosed_baseBoundary`). -/
def baseInteriorOpens : Opens (TopCat.of X) :=
  ⟨bdᶜ, 𝒜.isClosed_baseBoundary.isOpen_compl⟩

@[simp]
theorem coe_baseInteriorOpens : (𝒜.baseInteriorOpens : Set X) = bdᶜ :=
  (rfl)

@[simp]
theorem mem_baseInteriorOpens {x : X} : x ∈ 𝒜.baseInteriorOpens ↔ x ∉ bd :=
  Iff.rfl

/-- **The virtual orientation sheaf relative to the boundary** `𝔬_(X rel ∂X) = j_! j^* 𝔬_X`, for
`𝔬_X = virtualOrientationSheaf 𝒜 k` and `j` the inclusion of the interior `X ∖ ∂X`
(`baseInteriorOpens`): the extension by zero of the restriction of `𝔬_X` to `X ∖ ∂X`. For a
manifold with boundary, the relative orientation sheaf is the sheaf so built from the
orientation sheaf (`SymplecticGeometry.orientationRelBoundarySheafIso`).

Milestone: *Virtual orientation sheaf* (`2JTFD`, `TRYF2@1`): the sheaf relative to the
boundary. -/
@[expose] noncomputable def virtualOrientationRelBoundary :
    TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of X) :=
  (Sheaf.extendByZeroRestrictFunctor (𝒜.virtualOrientationSheaf k)).obj 𝒜.baseInteriorOpens

theorem virtualOrientationRelBoundary_def :
    𝒜.virtualOrientationRelBoundary k =
      (𝒜.baseInteriorOpens.extendByZero (ModuleCat.{w} k)).obj
        (𝒜.baseInteriorOpens.sheafRestrict.obj (𝒜.virtualOrientationSheaf k)) :=
  (rfl)

/-- The morphism `j_! j^* 𝔬_X ⟶ 𝔬_X` from the virtual orientation sheaf relative to the boundary
to the virtual orientation sheaf: the counit of the adjunction between extension by zero and
restriction along the inclusion `j` of `X ∖ ∂X`. -/
noncomputable def virtualOrientationRelBoundaryι :
    𝒜.virtualOrientationRelBoundary k ⟶ 𝒜.virtualOrientationSheaf k :=
  (𝒜.baseInteriorOpens.extendByZeroAdjunction (ModuleCat.{w} k)).counit.app
    (𝒜.virtualOrientationSheaf k)

theorem virtualOrientationRelBoundaryι_def :
    𝒜.virtualOrientationRelBoundaryι k =
      (𝒜.baseInteriorOpens.extendByZeroAdjunction (ModuleCat.{w} k)).counit.app
        (𝒜.virtualOrientationSheaf k) :=
  (rfl)

/-- The virtual orientation sheaf relative to the boundary is a subsheaf of the virtual
orientation sheaf: `virtualOrientationRelBoundaryι` is a monomorphism. -/
instance mono_virtualOrientationRelBoundaryι : Mono (𝒜.virtualOrientationRelBoundaryι k) := by
  rw [virtualOrientationRelBoundaryι_def]
  -- the source of the morphism is still `virtualOrientationRelBoundary 𝒜 k`, which instance
  -- search does not unfold, so the instance is applied by name
  exact Opens.mono_extendByZeroAdjunction_counit_app _ _

/-- The restriction of `virtualOrientationRelBoundaryι` to `X ∖ ∂X` is an isomorphism. -/
instance isIso_sheafRestrict_map_virtualOrientationRelBoundaryι :
    IsIso (𝒜.baseInteriorOpens.sheafRestrict.map (𝒜.virtualOrientationRelBoundaryι k)) := by
  rw [virtualOrientationRelBoundaryι_def]
  -- applied by name, as in `mono_virtualOrientationRelBoundaryι`
  exact Opens.isIso_sheafRestrict_map_extendByZeroAdjunction_counit_app_self _ _

/-- At a point off the boundary, `virtualOrientationRelBoundaryι` is an isomorphism on stalks. -/
theorem isIso_stalkFunctor_map_virtualOrientationRelBoundaryι {x : X} (hx : x ∉ bd) :
    IsIso ((Presheaf.stalkFunctor (ModuleCat.{w} k) x).map
      (𝒜.virtualOrientationRelBoundaryι k).hom) :=
  Opens.isIso_stalkFunctor_map_of_isIso_sheafRestrict_map _ _ (𝒜.mem_baseInteriorOpens.2 hx)

/-- At a point of the boundary, the stalk of the virtual orientation sheaf relative to the
boundary is zero. -/
theorem isZero_stalk_virtualOrientationRelBoundary {x : X} (hx : x ∈ bd) :
    IsZero ((𝒜.virtualOrientationRelBoundary k).presheaf.stalk x) := by
  rw [virtualOrientationRelBoundary_def]
  exact Opens.isZero_stalk_extendByZero_obj _ _ fun h ↦ (𝒜.mem_baseInteriorOpens.1 h) hx

end TauCeti.ImplicitAtlasWithBoundary

end
