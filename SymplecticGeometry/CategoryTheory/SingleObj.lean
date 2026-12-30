/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Limits.Final
public import TauCeti.Algebra.Group.Pi.Finset
import SymplecticGeometry.Algebra.Group.Pi.Finset
import SymplecticGeometry.CategoryTheory.Limits.Final

/-!
# The functor of single-object categories induced by a surjective monoid hom

A monoid hom `f : M →* N` induces the functor `f.toFunctor : SingleObj M ⥤ SingleObj N`
(Mathlib's `CategoryTheory.SingleObj.mapHom`). It is the identity on the one object, so it is
essentially surjective, and it is full exactly when `f` is surjective. A full and essentially
surjective functor is initial and final (`CategoryTheory.Functor.initial_of_full_of_essSurj`), so
for surjective `f` limits and colimits over `SingleObj N` may be computed over `SingleObj M`.

For a functor `F : SingleObj N ⥤ C`, which is an action of `N` on an object of `C`, a limit of
`F` is its object of invariants. So the invariants of the action of `M` pulled back along a
surjective `f` are the invariants of `F`: a cone over `F` is a limit exactly when its whiskering
by `f.toFunctor` is one (Mathlib's `CategoryTheory.Functor.Initial.isLimitWhiskerEquiv`), and
`CategoryTheory.Functor.Initial.limitIso` compares the two limits.

## Main results

* `CategoryTheory.SingleObj.essSurj_of_nonempty`: every functor from a nonempty category to a
  single-object category is essentially surjective.
* `MonoidHom.full_toFunctor_iff`: `f.toFunctor` is full if and only if `f` is surjective.
* `MonoidHom.initial_toFunctor`, `MonoidHom.final_toFunctor`: for surjective `f`, the functor
  `f.toFunctor` is initial and final.
* `Finset.initial_toFunctor_restrict₂MonoidHom`: the restriction `Finset.restrict₂MonoidHom` of
  a product of monoids over a finset to a smaller one induces an initial functor.
-/

public section

universe u v

open CategoryTheory

namespace CategoryTheory.SingleObj

/-- A functor from a nonempty category to a single-object category is essentially surjective. -/
instance essSurj_of_nonempty {C : Type*} [Category* C] [Nonempty C] {N : Type v} [Monoid N]
    (F : C ⥤ SingleObj N) : F.EssSurj where
  mem_essImage _ := ⟨Classical.arbitrary C, ⟨Iso.refl _⟩⟩

end CategoryTheory.SingleObj

namespace MonoidHom

variable {M : Type u} {N : Type v} [Monoid M] [Monoid N] (f : M →* N)

/-- The functor of single-object categories induced by a monoid hom is full if and only if the
hom is surjective. -/
theorem full_toFunctor_iff : f.toFunctor.Full ↔ Function.Surjective f :=
  ⟨fun _ g ↦ f.toFunctor.map_surjective (X := SingleObj.star M) (Y := SingleObj.star M) g,
    fun hf ↦ ⟨fun {_ _} g ↦ hf g⟩⟩

/-- For a surjective monoid hom `f`, the induced functor of single-object categories is
initial: limits of an action of the codomain are limits of its pullback along `f`. -/
theorem initial_toFunctor (hf : Function.Surjective f) : f.toFunctor.Initial :=
  have := (full_toFunctor_iff f).2 hf
  Functor.initial_of_full_of_essSurj _

/-- For a surjective monoid hom `f`, the induced functor of single-object categories is final:
colimits of an action of the codomain are colimits of its pullback along `f`. -/
theorem final_toFunctor (hf : Function.Surjective f) : f.toFunctor.Final :=
  have := (full_toFunctor_iff f).2 hf
  Functor.final_of_full_of_essSurj _

end MonoidHom

namespace Finset

variable {ι : Type u} (Γ : ι → Type v) [∀ i, Monoid (Γ i)] {s t : Finset ι}

/-- The restriction `Finset.restrict₂MonoidHom Γ h : (∀ i : t, Γ i) →* ∀ i : s, Γ i` along
`h : s ⊆ t` induces an initial functor of single-object categories: the invariants of an action
of `∀ i : s, Γ i` are those of its pullback to `∀ i : t, Γ i`. -/
theorem initial_toFunctor_restrict₂MonoidHom (h : s ⊆ t) :
    (restrict₂MonoidHom Γ h).toFunctor.Initial :=
  (restrict₂MonoidHom Γ h).initial_toFunctor (surjective_restrict₂MonoidHom Γ h)

end Finset

end
