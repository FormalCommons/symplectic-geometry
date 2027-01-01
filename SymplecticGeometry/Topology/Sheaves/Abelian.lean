/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Stalks
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced

/-!
# Short exact sequences of sheaves on stalks, and the additive stalk functor

For sheaves on a topological space with values in a concrete abelian category whose forgetful
functor preserves limits and filtered colimits, such as modules over a ring, a short complex of
sheaves is short exact if and only if its stalks are short exact at every point
(`TopCat.Sheaf.shortExact_iff_stalkFunctor_map_shortExact`). Exactness in the middle is Mathlib's
`TopCat.Sheaf.exact_iff_stalkFunctor_map_exact`; that the first map is a monomorphism and the
second an epimorphism are the exactness of `F₁ ⟶ F₁ ⟶ F₂` and `F₂ ⟶ F₃ ⟶ F₃` with a zero map
on the outside, which the same result reads on stalks.

A further result covers the common case of a short complex that splits trivially at every point,
in one way on a set `Z` and in the other way off it, such as a sequence
`0 ⟶ j_! j^* F ⟶ F ⟶ i_* G ⟶ 0` for a closed set `Z` with inclusion `i` and open complement with
inclusion `j`: on `Z` the first stalk vanishes and the second map is an isomorphism on stalks,
off `Z` the third stalk vanishes and the first map is an isomorphism on stalks.

The file also makes instance search find the additivity of the stalk functor at a point of a space
written `TopCat.of X`, such as a subspace (`TopCat.Presheaf.additive_stalkFunctor`). Mathlib's
instance `TopCat.instAdditivePresheafStalkFunctor` covers every space, but instance search indexes
it under the carrier `X.1` of a bundled space `X`; the carrier of `TopCat.of X` reduces to `X`, so
the search never tries Mathlib's instance there. It also makes instance search find the additivity
of the forgetful functor from sheaves to presheaves, for every space and values in any preadditive
category (`TopCat.Sheaf.additive_forget`), and on `TopCat.of X` in particular
(`TopCat.Sheaf.additive_forget_of`). Mathlib's instance for `TopCat.Sheaf.forget` asks for an
abelian category with sheafification, and instance search misses it on `TopCat.of X` for the same
reason.

## Main results

* `TopCat.Sheaf.shortExact_iff_stalkFunctor_map_shortExact`: short exactness of sheaves is short
  exactness on stalks.
* `TopCat.Sheaf.shortExact_of_isZero_stalk_of_isIso_stalkFunctor_map`: a short complex of sheaves
  that splits trivially on the stalks at every point, as above, is short exact.

## References

* [R. Hartshorne, *Algebraic Geometry*, Exercise II.1.2][Hartshorne1977]
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u v

namespace TopCat.Presheaf

/-- The stalk functor at a point `x` of a space written `TopCat.of X` is additive. This is
Mathlib's instance `TopCat.instAdditivePresheafStalkFunctor`, which instance search does not find
for `TopCat.of X`: it is indexed under the carrier of a bundled space, which for `TopCat.of X`
reduces to `X`. -/
instance additive_stalkFunctor {X : Type u} [TopologicalSpace X] (x : X) {C : Type v}
    [Category.{u} C] [Abelian C] [HasColimits C] :
    (stalkFunctor C (X := TopCat.of X) x).Additive :=
  have {Y : TopCat.{u}} (y : Y) : (stalkFunctor C y).Additive := inferInstance
  this (Y := TopCat.of X) x

end TopCat.Presheaf

namespace TopCat.Sheaf

/-- The forgetful functor from sheaves to presheaves on a space `X`, with values in a preadditive
category, is additive. This is Mathlib's `Functor.fullSubcategoryInclusion_additive`, since
`sheafToPresheaf` is the inclusion of a full subcategory; instance search does not see through the
definition `TopCat.Sheaf.forget` to find it. -/
instance additive_forget {C : Type*} [Category* C] [Preadditive C] (X : TopCat.{u}) :
    (forget C X).Additive :=
  inferInstanceAs (sheafToPresheaf _ C).Additive

/-- The forgetful functor from sheaves to presheaves on a space written `TopCat.of X` is additive.
This is `TopCat.Sheaf.additive_forget`, which instance search does not find for `TopCat.of X`: it
is indexed under the carrier of a bundled space, which for `TopCat.of X` reduces to `X`. -/
instance additive_forget_of {C : Type*} [Category* C] [Preadditive C] {X : Type u}
    [TopologicalSpace X] : (forget C (TopCat.of X)).Additive :=
  additive_forget (TopCat.of X)

variable {C : Type v} [Category.{u} C] [HasColimits C] [HasLimits C]
  {FC : C → C → Type*} {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [instCC : ConcreteCategory C FC] [PreservesFilteredColimits (CategoryTheory.forget C)]
  [PreservesLimits (CategoryTheory.forget C)] {X : TopCat.{u}}

include instCC in
/-- A short complex of sheaves with values in a concrete abelian category, whose forgetful functor
preserves limits and filtered colimits, is short exact if and only if its stalks at every point
are. -/
theorem shortExact_iff_stalkFunctor_map_shortExact [Abelian C] (S : ShortComplex (Sheaf C X)) :
    S.ShortExact ↔ ∀ x : X, (S.map (forget C X ⋙ Presheaf.stalkFunctor C x)).ShortExact := by
  refine ⟨fun h x ↦ h.map_of_exact _, fun h ↦ ?_⟩
  have : Mono S.f := by
    rw [← (ShortComplex.mk (0 : S.X₁ ⟶ S.X₁) S.f (by simp)).exact_iff_mono rfl]
    refine (exact_iff_stalkFunctor_map_exact _).2 fun x ↦ ?_
    exact (ShortComplex.exact_iff_mono _ (by simp)).2 (h x).mono_f
  have : Epi S.g := by
    rw [← (ShortComplex.mk S.g (0 : S.X₃ ⟶ S.X₃) (by simp)).exact_iff_epi rfl]
    refine (exact_iff_stalkFunctor_map_exact _).2 fun x ↦ ?_
    exact (ShortComplex.exact_iff_epi _ (by simp)).2 (h x).epi_g
  exact ⟨(exact_iff_stalkFunctor_map_exact S).2 fun x ↦ (h x).exact⟩

include instCC in
/-- A short complex `S` of sheaves with values in a concrete abelian category, whose forgetful
functor preserves limits and filtered colimits, is short exact if, for a set `Z`, at each point of
`Z` the stalk of `S.X₁` is zero and `S.g` is an isomorphism on stalks, and at each point off `Z`
the stalk of `S.X₃` is zero and `S.f` is an isomorphism on stalks. -/
theorem shortExact_of_isZero_stalk_of_isIso_stalkFunctor_map [Abelian C]
    (S : ShortComplex (Sheaf C X)) (Z : Set X)
    (h₁ : ∀ x ∈ Z, IsZero (S.X₁.presheaf.stalk x))
    (hg : ∀ x ∈ Z, IsIso ((Presheaf.stalkFunctor C x).map S.g.hom))
    (h₃ : ∀ x ∉ Z, IsZero (S.X₃.presheaf.stalk x))
    (hf : ∀ x ∉ Z, IsIso ((Presheaf.stalkFunctor C x).map S.f.hom)) : S.ShortExact :=
  (shortExact_iff_stalkFunctor_map_shortExact S).2 fun x ↦ by
    by_cases hx : x ∈ Z
    · exact (ShortComplex.Splitting.ofIsZeroOfIsIso _ (h₁ x hx) (hg x hx)).shortExact
    · exact (ShortComplex.Splitting.ofIsIsoOfIsZero _ (hf x hx) (h₃ x hx)).shortExact

end TopCat.Sheaf

end
