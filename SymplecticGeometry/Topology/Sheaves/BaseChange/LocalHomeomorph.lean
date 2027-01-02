/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.BaseChange.Basic
public import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Topology.Category.TopCat.Pullback
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Base change along a local homeomorphism

Consider a pullback square of topological spaces
```
  X' --i'--> X
  |          |
  f'         f
  v          v
  Y' --i---> Y
```
that is, `IsPullback f' i' i f` in `TopCat`, in which `f` is a local homeomorphism and `i` is any
continuous map. This file shows that for every sheaf `G` on `Y'` the base change morphism
`f^* i_* G ⟶ i'_* f'^* G` of `SymplecticGeometry.Topology.Sheaves.BaseChange.Basic` is an
isomorphism.

Near any point of `X`, the map `f` is an open embedding on an open `O`, with image `W`. The
restriction of the pullback square over `O` and `W` is again a pullback
(`CategoryTheory.IsPullback.restrictPreimage`, from Tau Ceti), and its bottom map `O → W` is a
homeomorphism, so its top map `i'⁻¹ O → i⁻¹ W`, a restriction of `f'`, is one too. So `f'` is an
open embedding on `i'⁻¹ O` with image `i⁻¹ W`, and the base change morphism is an isomorphism on
sections over `O`
(`TopCat.Sheaf.isIso_pullbackPushforwardBaseChange_app_hom_app_of_isOpenEmbedding`). These opens
are arbitrarily small, so it is an isomorphism on every stalk.

This covers the restriction of a local homeomorphism over an open of its target
(`TopologicalSpace.Opens.isIso_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph`), and the
restriction of a pushforward to an open set
(`IsOpen.isIso_pullbackPushforwardBaseChange_app_ofHom_subtypeVal_comp`), where the local
homeomorphism is the inclusion of the open set.

## Main declarations

* `TopCat.Sheaf.isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph`:
  the base change morphism of such a square is an isomorphism on every stalk.
* `TopCat.Sheaf.isIso_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph`: it is an
  isomorphism of sheaves.

## References

* [The Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

public section

open CategoryTheory TopologicalSpace Opposite Limits Topology

universe u v

namespace TopCat.Sheaf

variable (A : Type u) [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{v} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {X X' Y Y' : TopCat.{v}}
  {f' : X' ⟶ Y'} {i : Y' ⟶ Y} {i' : X' ⟶ X} {f : X ⟶ Y}

/-- For a pullback square `f' ≫ i = i' ≫ f` of topological spaces in which `f` is a local
homeomorphism, the base change morphism `f^* i_* G ⟶ i'_* f'^* G` is an isomorphism on the stalk
at every point of `X`. -/
theorem isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph
    (h : IsPullback f' i' i f) (hf : IsLocalHomeomorph f) (G : Y'.Sheaf A) (x : X) :
    IsIso ((Presheaf.stalkFunctor A x).map ((pullbackPushforwardBaseChange A h.w).app G).hom) := by
  refine Presheaf.isIso_stalkFunctor_map_of_forall_exists_isIso_app _ fun N hxN ↦ ?_
  obtain ⟨e, hxe, he⟩ := hf x
  set O : Opens X := N ⊓ ⟨e.source, e.open_source⟩
  refine ⟨O, inf_le_left, ⟨hxN, hxe⟩, ?_⟩
  have hO : IsOpenEmbedding (f ∘ ((↑) : O → X)) :=
    he ▸ e.isOpenEmbedding_comp O.isOpen.isOpenEmbedding_subtypeVal
      (by rw [Subtype.range_coe]; exact fun y hy ↦ hy.2)
  set W : Opens Y := ⟨f '' O, hf.isOpenMap _ O.isOpen⟩
  have hS : Set.MapsTo f (O : Set X) (W : Set Y) := fun y hy ↦ ⟨y, hy, rfl⟩
  have sq := h.restrictPreimage hS
  -- the restriction `O → W` of `f` is a homeomorphism, hence so is its base change
  have hg : IsIso (TopCat.ofHom ⟨hS.restrict, f.hom.continuous.restrict hS⟩) := by
    rw [TopCat.isIso_iff_isHomeomorph, isHomeomorph_iff_isEmbedding_surjective]
    refine ⟨(IsEmbedding.subtypeVal.of_comp_iff).1 hO.isEmbedding, ?_⟩
    rintro ⟨_, y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  have hφ := (TopCat.isIso_iff_isHomeomorph _).1 (sq.isIso_fst_of_isIso hg)
  refine isIso_pullbackPushforwardBaseChange_app_hom_app_of_isOpenEmbedding A h.w G hO
    (W := W) rfl ?_ ?_
  · exact ((Opens.map i).obj W).isOpen.isOpenEmbedding_subtypeVal.comp hφ.isOpenEmbedding
  · ext y
    constructor
    · intro hy
      obtain ⟨x', hx'⟩ := hφ.surjective ⟨y, hy⟩
      exact ⟨x'.val, x'.property, congrArg Subtype.val hx'⟩
    · rintro ⟨x', hx', rfl⟩
      exact (TopCat.ofHom ⟨(f'.mapsTo_preimage_of_comp_eq_comp h.w hS).restrict,
        f'.hom.continuous.restrict _⟩ ⟨x', hx'⟩).property

/-- For a pullback square `f' ≫ i = i' ≫ f` of topological spaces in which `f` is a local
homeomorphism, the base change morphism `f^* i_* G ⟶ i'_* f'^* G` is an isomorphism of sheaves on
`X`. -/
theorem isIso_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph (h : IsPullback f' i' i f)
    (hf : IsLocalHomeomorph f) (G : Y'.Sheaf A) :
    IsIso ((pullbackPushforwardBaseChange A h.w).app G) :=
  have := isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph A h hf G
  Presheaf.isIso_of_stalkFunctor_map_iso _

end TopCat.Sheaf

end
