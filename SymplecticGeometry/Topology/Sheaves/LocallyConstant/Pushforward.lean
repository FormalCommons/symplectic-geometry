/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import SymplecticGeometry.Topology.Algebra.Module.HalfSpace
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Sheaves.Functors
public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Module
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import SymplecticGeometry.Topology.LocallyConstant.DenseExtend

/-!
# Pushforwards of sheaves of locally constant functions

For a continuous map `f : X ⟶ Y`, composition with `f` sends a locally constant function on an
open `U ⊆ Y` to one on `f⁻¹(U)`. This is a morphism from the sheaf of `k`-modules of locally
constant `M`-valued functions on `Y` to the pushforward along `f` of the same sheaf on `X`,
`TopCat.Hom.locallyConstantModuleCatComap`.

It is an isomorphism when `f` is an embedding with dense range and every point of `Y` has
arbitrarily small neighbourhoods whose traces on the range of `f` are preconnected: then every
locally constant function on `f⁻¹(U)` extends uniquely to `U`. The case in view is the inclusion of
an open set `W ⊆ Y` near whose every point `Y` looks like a closed half-space near its boundary,
with `W` the open half-space: there the pushforward of the constant sheaf of `W` is the constant
sheaf of `Y`.

The morphism is the module version of Tau Ceti's `TopCat.Hom.locallyConstantAddCommGrpComap`,
which is for abelian groups of locally constant ring-valued functions.

## Main definitions

* `TopCat.Hom.locallyConstantModuleCatComap k M f`: composition with `f`, from the sheaf of locally
  constant functions on `Y` to the pushforward of that on `X`.

## Main results

* `TopCat.Hom.isIso_locallyConstantModuleCatComap`: the morphism is an isomorphism for an
  embedding with dense range whose range has arbitrarily small preconnected traces.
* `TopCat.isIso_locallyConstantModuleCatComap_halfSpace`: the case of the open half-space
  `{x | 0 < f x}` inside the closed half-space `{x | 0 ≤ f x}`.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology

universe u v w

namespace TopCat

variable (k : Type u) [Ring k] (M : Type w) [AddCommGroup M] [Module k M] {X Y : TopCat.{v}}
  (f : X ⟶ Y)

/-- Composition with a continuous map `f : X ⟶ Y`, as the morphism from the sheaf of `k`-modules of
locally constant `M`-valued functions on `Y` to its pushforward along `f` from `X`: a locally
constant function `g` on an open `U ⊆ Y` goes to `g ∘ f` on `f⁻¹(U)`. -/
def Hom.locallyConstantModuleCatComap :
    locallyConstantModuleCatSheaf Y k M ⟶
      (Sheaf.pushforward (ModuleCat.{max v w} k) f).obj (locallyConstantModuleCatSheaf X k M) where
  hom :=
    { app U := ModuleCat.ofHom (LocallyConstant.comapₗ k (f.hom.restrictPreimage U.unop))
      naturality _ _ _ := rfl }

/-- The component of `f.locallyConstantModuleCatComap k M` at `U` composes with the restriction of
`f` to `f⁻¹(U) ⟶ U`. -/
theorem Hom.locallyConstantModuleCatComap_hom_app_apply (U : (Opens Y)ᵒᵖ)
    (g : LocallyConstant U.unop M) :
    (f.locallyConstantModuleCatComap k M).hom.app U g = g.comap (f.hom.restrictPreimage U.unop) :=
  (rfl)

/-- Composition with an embedding `f` with dense range is an isomorphism from the sheaf of locally
constant functions on `Y` to the pushforward of that on `X`, when every point of `Y` has
arbitrarily small neighbourhoods whose traces on the range of `f` are preconnected. -/
theorem Hom.isIso_locallyConstantModuleCatComap (hf : IsEmbedding f) (hd : DenseRange f)
    (h : ∀ y, ∀ s ∈ 𝓝 y, ∃ V ∈ 𝓝 y, V ⊆ s ∧ IsPreconnected (V ∩ Set.range f)) :
    IsIso (f.locallyConstantModuleCatComap k M) := by
  have (U : (Opens Y)ᵒᵖ) : IsIso ((f.locallyConstantModuleCatComap k M).hom.app U) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr <|
      LocallyConstant.comap_restrictPreimage_bijective_of_isPreconnected_inter_range f.hom hf hd h
        U.unop.isOpen
  -- the image of a morphism of sheaves in presheaves is its underlying morphism `hom`
  have : IsIso ((sheafToPresheaf _ _).map (f.locallyConstantModuleCatComap k M)) :=
    NatIso.isIso_of_isIso_app (f.locallyConstantModuleCatComap k M).hom
  exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : StrongDual ℝ E)

/-- For a nonzero continuous linear functional `φ`, the pushforward from the open half-space
`{x | 0 < φ x}` to the closed half-space `{x | 0 ≤ φ x}` of the sheaf of locally constant
functions is the sheaf of locally constant functions of the closed half-space, by composition with
the inclusion. -/
theorem isIso_locallyConstantModuleCatComap_halfSpace (hφ : φ ≠ 0) :
    IsIso (Hom.locallyConstantModuleCatComap k M
      (Opens.inclusion' (X := TopCat.of {x : E | 0 ≤ φ x}) φ.openHalfSpace)) := by
  refine Hom.isIso_locallyConstantModuleCatComap k M _
    (Opens.isOpenEmbedding (X := TopCat.of {x : E | 0 ≤ φ x}) φ.openHalfSpace).isEmbedding ?_ ?_
  · rw [DenseRange, Opens.set_range_inclusion', ContinuousLinearMap.coe_openHalfSpace]
    exact φ.dense_setOf_pos_halfSpace hφ
  · rw [Opens.set_range_inclusion', ContinuousLinearMap.coe_openHalfSpace]
    exact φ.exists_isPreconnected_inter_setOf_pos_halfSpace

end TopCat

end
