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
# Morphisms and short exact sequences of sheaves on stalks

For sheaves on a topological space with values in a concrete category whose forgetful functor
preserves limits and filtered colimits and reflects isomorphisms, such as modules over a ring,
two morphisms that agree on every stalk are equal
(`TopCat.Sheaf.hom_ext_of_stalkFunctor_map`): their sections agree on every germ, and Mathlib's
`TopCat.Presheaf.section_ext` applies.

If the category is also abelian, a short complex of sheaves is short exact if and only if its
stalks are short exact at every point
(`TopCat.Sheaf.shortExact_iff_stalkFunctor_map_shortExact`). Exactness in the middle is Mathlib's
`TopCat.Sheaf.exact_iff_stalkFunctor_map_exact`; that the first map is a monomorphism and the
second an epimorphism are the exactness of `F₁ ⟶ F₁ ⟶ F₂` and `F₂ ⟶ F₃ ⟶ F₃` with a zero map
on the outside, which the same result reads on stalks.

## Main results

* `TopCat.Sheaf.hom_ext_of_stalkFunctor_map`: morphisms of sheaves are determined by their maps on
  stalks.
* `TopCat.Sheaf.shortExact_iff_stalkFunctor_map_shortExact`: short exactness of sheaves is short
  exactness on stalks.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977,
  Exercise II.1.2.
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u v

namespace TopCat.Sheaf

variable {C : Type v} [Category.{u} C] [HasColimits C] [HasLimits C]
  {FC : C → C → Type*} {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [instCC : ConcreteCategory C FC] [PreservesFilteredColimits (CategoryTheory.forget C)]
  [PreservesLimits (CategoryTheory.forget C)] {X : TopCat.{u}}

include instCC in
/-- Two morphisms of sheaves with values in a concrete category, whose forgetful functor preserves
limits and filtered colimits and reflects isomorphisms, are equal if their maps on the stalks at
every point are. -/
theorem hom_ext_of_stalkFunctor_map [(CategoryTheory.forget C).ReflectsIsomorphisms]
    {F G : Sheaf C X} {f g : F ⟶ G}
    (h : ∀ x : X, (Presheaf.stalkFunctor C x).map f.hom = (Presheaf.stalkFunctor C x).map g.hom) :
    f = g := by
  ext U : 3
  refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  exact Presheaf.section_ext G U.unop _ _ fun x hx ↦ by
    rw [← Presheaf.stalkFunctor_map_germ_apply, ← Presheaf.stalkFunctor_map_germ_apply, h]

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

end TopCat.Sheaf

end
