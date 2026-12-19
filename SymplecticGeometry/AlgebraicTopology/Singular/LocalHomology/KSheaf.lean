/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.KSheaf
public import TauCeti.Topology.Sheaves.KSheaf.Pullback

/-!
# The local homology K-presheaf under homeomorphisms and open embeddings

Tau Ceti's `TauCeti.localHomologyKPresheaf R X k` sends a compact set `K ⊆ X` to the local
homology `Hₖ(X, X ∖ K)`. This file shows that it is carried to itself by homeomorphisms: the
pushforward of the local homology K-presheaf of `X` along a homeomorphism `f : X → Y` is the
local homology K-presheaf of `Y`, through the maps of local homology that `f` induces.

It also shows that the local homology K-presheaf only depends on a neighbourhood of each compact
set: for an open embedding `j : M → N` into a Hausdorff space, the pullback
`K ↦ Hₖ(N, N ∖ j(K))` (Tau Ceti's `TopCat.KPresheaf.pullback`) of the local homology K-presheaf
of `N` is that of `M`, by excision (`TauCeti.localHomologyIsoOfIsOpenEmbeddingOfPreimage`) at
each compact set.

## Main results

* `TauCeti.isIso_localHomologyMap_of_isHomeomorph`: the map of local homology induced by a
  homeomorphism is an isomorphism, for sets that correspond under it. This is the
  `IsHomeomorph` form of Tau Ceti's `TauCeti.isIso_localHomologyMap_homeomorph`.

## Main definitions

* `TauCeti.localHomologyKPresheafPushforwardIso`: the pushforward of the local homology
  K-presheaf along a homeomorphism is the local homology K-presheaf of the target.
* `TauCeti.localHomologyKPresheafPullbackIso`: the pullback of the local homology K-presheaf
  along an open embedding into a Hausdorff space is the local homology K-presheaf of the source.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition A.6.2.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3: local
  homology, computed by excision in a neighbourhood.
-/

public section

noncomputable section

open CategoryTheory Set TopologicalSpace Topology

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

section OpenEmbedding

variable {M N : Type w} [TopologicalSpace M] [TopologicalSpace N] [T2Space N]

/-- **Excision for the local homology K-presheaf.** For an open embedding `j : M → N` into a
Hausdorff space, the pullback along `j` of the local homology K-presheaf `L ↦ Hₖ(N, N ∖ L)`,
which sends a compact `K ⊆ M` to `Hₖ(N, N ∖ j(K))`, is the local homology K-presheaf
`K ↦ Hₖ(M, M ∖ K)` of `M`. At `K`, its inverse is the map of local homology induced by `j`,
an isomorphism by excision (`TauCeti.localHomologyIsoOfIsOpenEmbeddingOfPreimage`). -/
def localHomologyKPresheafPullbackIso {j : C(M, N)} (hj : IsOpenEmbedding j) (k : ℕ) :
    (TopCat.KPresheaf.pullback (TopCat.ofHom j)).obj (localHomologyKPresheaf R N k) ≅
      localHomologyKPresheaf R M k :=
  (NatIso.ofComponents (fun K ↦ localHomologyIsoOfIsOpenEmbeddingOfPreimage R hj
      (T := (Compacts.map j j.continuous K.unop : Set N))
      (by rw [Compacts.coe_map]; exact hj.injective.preimage_image _)
      (Compacts.isCompact _).isClosed (by rw [Compacts.coe_map]; exact image_subset_range _ _) k)
    fun _ ↦ by
      simp only [localHomologyIsoOfIsOpenEmbeddingOfPreimage_hom]
      exact (localHomologyRestriction_comp_localHomologyMap R j _ _ k).trans
        (localHomologyMap_comp_localHomologyRestriction R j _ _ k).symm).symm

@[simp]
lemma localHomologyKPresheafPullbackIso_inv_app {j : C(M, N)} (hj : IsOpenEmbedding j) (k : ℕ)
    (K : (Compacts (TopCat.of M))ᵒᵖ) :
    (localHomologyKPresheafPullbackIso R hj k).inv.app K =
      localHomologyMap R j (T := (Compacts.map j j.continuous K.unop : Set N))
        (by rw [Compacts.coe_map]; exact (hj.injective.preimage_image _).subset) k :=
  localHomologyIsoOfIsOpenEmbeddingOfPreimage_hom R hj _ _ _ k

lemma localHomologyKPresheafPullbackIso_hom_app {j : C(M, N)} (hj : IsOpenEmbedding j) (k : ℕ)
    (K : (Compacts (TopCat.of M))ᵒᵖ) :
    (localHomologyKPresheafPullbackIso R hj k).hom.app K =
      (localHomologyIsoOfIsOpenEmbeddingOfPreimage R hj
        (T := (Compacts.map j j.continuous K.unop : Set N))
        (by rw [Compacts.coe_map]; exact hj.injective.preimage_image _)
        (Compacts.isCompact _).isClosed
        (by rw [Compacts.coe_map]; exact image_subset_range _ _) k).inv :=
  (rfl)

end OpenEmbedding

end TauCeti

end
