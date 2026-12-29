/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalHomeomorph

/-!
# Local homology along the identity and composites of local homeomorphisms

Tau Ceti's `TauCeti.localHomologyIsoOfIsLocalHomeomorph` identifies the local homology of `M` at
`x` with that of `N` at `π x`, for a local homeomorphism `π : M → N` of `T₁` spaces. This file
shows that these isomorphisms compose: for local homeomorphisms `π : M → N` and `ρ : N → P`, the
isomorphism of `ρ ∘ π` at `x` is that of `π` at `x` followed by that of `ρ` at `π x`
(`TauCeti.localHomologyIsoOfIsLocalHomeomorph_comp`). Both sides are read through an open
neighbourhood of `x` on which `π` and `ρ ∘ π` are open embeddings, by Tau Ceti's
`TauCeti.localHomologyIsoOfIsOpenEmbedding_trans_localHomologyIsoOfIsLocalHomeomorph`.
For the identity of `M`, the isomorphism is the identity
(`TauCeti.localHomologyIsoOfIsLocalHomeomorph_id`): the identity is an open embedding, and Tau
Ceti's `TauCeti.localHomologyIsoOfIsOpenEmbedding_id` says this for open embeddings. On an open
set `S` on which `π` is injective, `π` is an open embedding, so its isomorphism at a point of `S`
is induced by `π` on `S`
(`TauCeti.localHomologyMap_subtypeVal_comp_localHomologyIsoOfIsLocalHomeomorph_hom`).

## Main results

* `TauCeti.localHomologyIsoOfIsLocalHomeomorph_id`: the local homology isomorphism of the
  identity is the identity.

* `TauCeti.localHomologyIsoOfIsLocalHomeomorph_comp`: the local homology isomorphism of a
  composite of local homeomorphisms is the composite of their isomorphisms.

* `TauCeti.localHomologyMap_subtypeVal_comp_localHomologyIsoOfIsLocalHomeomorph_hom`: on an open
  set `S` on which `π` is injective, the local homology isomorphism of `π` at `x ∈ S` is induced
  by `π` on `S`, along any set of `S` that contains `x`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.3.
-/

public section

open CategoryTheory Limits Set Topology

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- **The local homology isomorphism of the identity is the identity.** For a `T₁` space `M`, the
isomorphism `Hₖ(M, M ∖ {x}) ≅ Hₖ(M, M ∖ {x})` of the identity of `M`, as a local homeomorphism,
is `Iso.refl`. -/
@[simp]
theorem localHomologyIsoOfIsLocalHomeomorph_id {M : Type w} [TopologicalSpace M] [T1Space M]
    (hπ : IsLocalHomeomorph (id : M → M)) (x : M) (k : ℕ) :
    localHomologyIsoOfIsLocalHomeomorph R hπ x k = Iso.refl _ :=
  (localHomologyIsoOfIsLocalHomeomorph_eq_localHomologyIsoOfIsOpenEmbedding R hπ
    IsOpenEmbedding.id x k).trans (localHomologyIsoOfIsOpenEmbedding_id R x k)

/-- **The local homology isomorphisms of local homeomorphisms compose.** For local homeomorphisms
`π : M → N` and `ρ : N → P` of `T₁` spaces, the isomorphism
`Hₖ(M, M ∖ {x}) ≅ Hₖ(P, P ∖ {ρ (π x)})` of `ρ ∘ π` is that of `π` at `x` followed by that of `ρ`
at `π x`. -/
theorem localHomologyIsoOfIsLocalHomeomorph_comp {M N P : Type w} [TopologicalSpace M]
    [TopologicalSpace N] [TopologicalSpace P] [T1Space M] [T1Space N] [T1Space P]
    {π : M → N} {ρ : N → P} (hρ : IsLocalHomeomorph ρ) (hπ : IsLocalHomeomorph π) (x : M)
    (k : ℕ) :
    localHomologyIsoOfIsLocalHomeomorph R (hρ.comp hπ) x k =
      localHomologyIsoOfIsLocalHomeomorph R hπ x k ≪≫
        localHomologyIsoOfIsLocalHomeomorph R hρ (π x) k := by
  obtain ⟨e, hxe, he⟩ := hπ x
  obtain ⟨e', hxe', he'⟩ := hρ.comp hπ x
  -- an open neighbourhood `S` of `x` on which both `π` and `ρ ∘ π` are open embeddings
  have hS : IsOpen (e.source ∩ e'.source) := e.open_source.inter e'.open_source
  have hj : IsOpenEmbedding (Subtype.val : (e.source ∩ e'.source : Set M) → M) :=
    hS.isOpenEmbedding_subtypeVal
  have hπj : IsOpenEmbedding (π ∘ (Subtype.val : (e.source ∩ e'.source : Set M) → M)) := by
    rw [he]
    exact e.isOpenEmbedding_restrict.comp
      (.inclusion inter_subset_left (hS.preimage continuous_subtypeVal))
  have hρπj : IsOpenEmbedding
      (ρ ∘ π ∘ (Subtype.val : (e.source ∩ e'.source : Set M) → M)) := by
    rw [← Function.comp_assoc, he']
    exact e'.isOpenEmbedding_restrict.comp
      (.inclusion inter_subset_right (hS.preimage continuous_subtypeVal))
  -- the isomorphism of the inclusion of `S`, followed by either side, is that of `ρ ∘ π` on `S`
  have h₁ := localHomologyIsoOfIsOpenEmbedding_trans_localHomologyIsoOfIsLocalHomeomorph R hπ hj
    hπj ⟨x, hxe, hxe'⟩ k
  have h₂ := localHomologyIsoOfIsOpenEmbedding_trans_localHomologyIsoOfIsLocalHomeomorph R hρ hπj
    hρπj ⟨x, hxe, hxe'⟩ k
  have h₃ := localHomologyIsoOfIsOpenEmbedding_trans_localHomologyIsoOfIsLocalHomeomorph R
    (hρ.comp hπ) hj hρπj ⟨x, hxe, hxe'⟩ k
  rw [← h₁, Iso.trans_assoc] at h₂
  ext1
  exact (cancel_epi _).1 (congrArg Iso.hom (h₃.trans h₂.symm))

/-- **The local homology isomorphism of a local homeomorphism on an injectivity set.** Let `π` be
injective on an open set `S` containing `x`, and let `C` be a set of points of `S` that contains
`x`. The map `Hₖ(S, S ∖ C) ⟶ Hₖ(M, M ∖ {x})` induced by the inclusion, followed by the local
homology isomorphism of `π` at `x`, is the map `Hₖ(S, S ∖ C) ⟶ Hₖ(N, N ∖ {π x})` induced by `π`
on `S`. -/
@[reassoc]
theorem localHomologyMap_subtypeVal_comp_localHomologyIsoOfIsLocalHomeomorph_hom
    {M N : Type w} [TopologicalSpace M] [TopologicalSpace N] [T1Space M] [T1Space N] {π : M → N}
    (hπ : IsLocalHomeomorph π) {S : Set M} (hS : IsOpen S) (hπS : InjOn π S) {x : M}
    (hx : x ∈ S) {C : Set S} (hC : (ContinuousMap.subtypeVal S) ⁻¹' {x} ⊆ C) (k : ℕ) :
    localHomologyMap R (ContinuousMap.subtypeVal S) hC k ≫
        (localHomologyIsoOfIsLocalHomeomorph R hπ x k).hom =
      localHomologyMap R ⟨π ∘ Subtype.val, hπ.continuous.comp continuous_subtypeVal⟩
        (show _ ⁻¹' {π x} ⊆ C from fun m hm ↦ hC (hπS m.property hx hm)) k := by
  have hemb : IsOpenEmbedding (π ∘ (Subtype.val : S → M)) :=
    (hπ.comp hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
      fun a b h ↦ Subtype.ext (hπS a.property b.property h)
  have hι : localHomologyMap R (ContinuousMap.subtypeVal S) hC k =
      localHomologyRestriction R (singleton_subset_iff.2 (hC rfl : ⟨x, hx⟩ ∈ C)) k ≫
        (localHomologyIsoOfIsOpenEmbedding R hS.isOpenEmbedding_subtypeVal ⟨x, hx⟩ k).hom := by
    rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyRestriction_comp_localHomologyMap]
    exact localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ rfl) _ k
  rw [localHomologyIsoOfIsLocalHomeomorph_eq_symm_trans R hπ hS hemb hx, Iso.trans_hom,
    Iso.symm_hom, hι, Category.assoc, Iso.hom_inv_id_assoc, localHomologyIsoOfIsOpenEmbedding_hom,
    localHomologyRestriction_comp_localHomologyMap]

end TauCeti

end
