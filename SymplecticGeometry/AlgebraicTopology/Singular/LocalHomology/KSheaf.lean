/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.KSheaf

/-!
# The local homology K-presheaf under homeomorphisms

Tau Ceti's `TauCeti.localHomologyKPresheaf R X k` sends a compact set `K ⊆ X` to the local
homology `Hₖ(X, X ∖ K)`. This file shows that it is carried to itself by homeomorphisms: the
pushforward of the local homology K-presheaf of `X` along a homeomorphism `f : X → Y` is the
local homology K-presheaf of `Y`, through the maps of local homology that `f` induces.

## Main results

* `TauCeti.isIso_localHomologyMap_of_isHomeomorph`: the map of local homology induced by a
  homeomorphism is an isomorphism, for sets that correspond under it. This is the
  `IsHomeomorph` form of Tau Ceti's `TauCeti.isIso_localHomologyMap_homeomorph`.

## Main definitions

* `TauCeti.localHomologyKPresheafPushforwardIso`: the pushforward of the local homology
  K-presheaf along a homeomorphism is the local homology K-presheaf of the target.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [Limits.HasCoproducts.{w} A] [Abelian A] (R : A)
  {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- For a homeomorphism `f : X → Y` and sets `S ⊆ X`, `T ⊆ Y` with `f⁻¹(T) ⊆ S` and
`f(S) ⊆ T`, the map `Hₖ(X, X ∖ S) → Hₖ(Y, Y ∖ T)` induced by `f` is an isomorphism. -/
theorem isIso_localHomologyMap_of_isHomeomorph {f : C(X, Y)} (hf : IsHomeomorph f) {S : Set X}
    {T : Set Y} (h : f ⁻¹' T ⊆ S) (h' : f '' S ⊆ T) (k : ℕ) :
    IsIso (localHomologyMap R f h k) := by
  rw [localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ rfl :
    f = (hf.homeomorph f).toContinuousMap)]
  exact isIso_localHomologyMap_homeomorph R _ _
    (by rw [Homeomorph.preimage_symm]; exact h') k

/-- The pushforward of the local homology K-presheaf `K ↦ Hₖ(X, X ∖ K)` along a homeomorphism
`f : X → Y` is the local homology K-presheaf of `Y`: at a compact `K ⊆ Y`, the map induced by `f`
identifies `Hₖ(X, X ∖ f⁻¹(K))` with `Hₖ(Y, Y ∖ K)`. -/
def localHomologyKPresheafPushforwardIso (f : C(X, Y)) (hf : IsHomeomorph f) (k : ℕ) :
    (TopCat.KPresheaf.pushforward (TopCat.ofHom f) hf.isProperMap).obj
        (localHomologyKPresheaf R X k) ≅
      localHomologyKPresheaf R Y k :=
  NatIso.ofComponents
    (fun K ↦ @asIso _ _ _ _ (localHomologyMap R f (S := f ⁻¹' (K.unop : Set Y)) subset_rfl k)
      (isIso_localHomologyMap_of_isHomeomorph R hf _ (Set.image_preimage_subset _ _) k))
    fun _ ↦ (localHomologyRestriction_comp_localHomologyMap R f _ _ k).trans
      (localHomologyMap_comp_localHomologyRestriction R f _ _ k).symm

@[simp]
lemma localHomologyKPresheafPushforwardIso_hom_app (f : C(X, Y)) (hf : IsHomeomorph f) (k : ℕ)
    (K : (Compacts (TopCat.of Y))ᵒᵖ) :
    (localHomologyKPresheafPushforwardIso R f hf k).hom.app K =
      localHomologyMap R f (S := f ⁻¹' (K.unop : Set Y)) subset_rfl k :=
  (rfl)

end TauCeti

end
