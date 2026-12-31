/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Topology.Sets.Compacts
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
import TauCeti.Topology.Homeomorph.Congr

/-!
# Actions by homeomorphisms on K-presheaves of local homology

Let `Z` be a monotone map from the compact subsets of a space `X` to the subsets of a space `M`,
so that `K ↦ Hₖ(M, M ∖ Z K)` is a K-presheaf on `X`, the composite of `Z` with Tau Ceti's
`TauCeti.localHomologyFunctor`. An action `φ : G →* (M ≃ₜ M)` of a monoid by homeomorphisms
with `φ g ⁻¹' Z K ⊆ Z K` for all `g` and `K` acts on this K-presheaf: `g` acts at `K` by the map
`TauCeti.localHomologyMap` induced by `φ g`. This is the monoid hom
`TauCeti.localHomologyKPresheafAction` from `G` to the endomorphisms of the K-presheaf, so that
`CategoryTheory.SingleObj.functor` makes it a functor `SingleObj G ⥤ ((Compacts X)ᵒᵖ ⥤ A)`.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Set

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M : Type w} [TopologicalSpace M] {X : TopCat.{w}} {G : Type*} [Monoid G]

/-- **The action of homeomorphisms on a K-presheaf of local homology.** For an action
`φ : G →* (M ≃ₜ M)` by homeomorphisms and a monotone map `Z` from the compact subsets of `X` to
the subsets of `M` with `φ g ⁻¹' Z K ⊆ Z K` for all `g` and `K`, the monoid hom from `G` to the
endomorphisms of the K-presheaf `K ↦ Hₖ(M, M ∖ Z K)` that sends `g` to the maps of local
homology induced by `φ g`. -/
-- The body is exposed so that users of the action, such as the functors that
-- `CategoryTheory.SingleObj.functor` makes of it, compute its maps by `rfl`.
@[expose]
def localHomologyKPresheafAction (φ : G →* (M ≃ₜ M)) (Z : Compacts X →o Set M)
    (hZ : ∀ g K, φ g ⁻¹' Z K ⊆ Z K) (k : ℕ) :
    G →* End (Z.monotone.functor.op ⋙ localHomologyFunctor R M k) where
  toFun g := .of
    { app K := localHomologyMap R (φ g).toContinuousMap (hZ g K.unop) k
      naturality K L f :=
        (localHomologyRestriction_comp_localHomologyMap R _ _ _ k).trans
          (localHomologyMap_comp_localHomologyRestriction R _ _ _ k).symm }
  map_one' := End.ext <| NatTrans.ext <| funext fun K ↦
    localHomologyMap_eq_id R (j := (φ 1).toContinuousMap)
      (by rw [map_one, Homeomorph.ofClass_one]) _ k
  map_mul' g h := End.ext <| NatTrans.ext <| funext fun K ↦
    (localHomologyMap_congr R (j₁ := (φ (g * h)).toContinuousMap)
      (j₂ := (φ g).toContinuousMap.comp (φ h).toContinuousMap)
      (by rw [map_mul, Homeomorph.ofClass_mul]) _ k).trans
      (localHomologyMap_comp ..).symm

/-- An element `g` acts on `Hₖ(M, M ∖ Z K)` by the map of local homology induced by `φ g`. -/
@[simp]
theorem localHomologyKPresheafAction_apply_asHom_app (φ : G →* (M ≃ₜ M))
    (Z : Compacts X →o Set M) (hZ : ∀ g K, φ g ⁻¹' Z K ⊆ Z K) (k : ℕ) (g : G)
    (K : (Compacts X)ᵒᵖ) :
    (localHomologyKPresheafAction R φ Z hZ k g).asHom.app K =
      localHomologyMap R (φ g).toContinuousMap (hZ g K.unop) k :=
  (rfl)

end TauCeti

end
