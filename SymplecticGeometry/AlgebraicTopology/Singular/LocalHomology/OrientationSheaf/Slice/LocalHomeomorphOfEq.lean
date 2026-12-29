/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.LocalHomeomorph

/-!
# Slices under a local homeomorphism, for `HalfSpaceOrSelf` of equal dimensions

The model `modelWithCornersHalfSpaceOrSelf n` depends on `n`, and for spaces charted on
`HalfSpaceOrSelf m` and `HalfSpaceOrSelf n` with `m = n` by a proof but not by unfolding, the
comparison of orientation sheaves along a local homeomorphism is
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq`. This file restates the
slice isomorphism under a local homeomorphism for it:

* `SymplecticGeometry.IsNormalCoordinate.pullback_map_sliceOrientationSheafIso_comp_ofEq`: the
  slice isomorphism under a local homeomorphism `f`, on a slice equal to the preimage
  (`IsNormalCoordinate.pullback_map_sliceOrientationSheafIso_comp_of_eq_preimage`),
  for ambient spaces and slices whose dimensions are equal by proofs, and for a normal coordinate
  of the slice upstairs that is equal to `ν ∘ f` by a proof.

It is proved by substituting the equalities, after which it is the slice statement itself. It
serves the open embeddings of the regular loci of one implicit atlas into those of another, such
as the summands of a union of atlases, whose regular loci are charted on models of equal dimension
that are not equal by unfolding. The comparisons around a commutative square of local
homeomorphisms in this setting are
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_comm`.
-/

public section

noncomputable section

open CategoryTheory TopCat TauCeti
open scoped TensorProduct

universe w

namespace SymplecticGeometry

variable (k : Type w) [CommRing k] {m n : ℕ}

namespace IsNormalCoordinate

variable {m₀ n₀ : ℕ} {T T' : Type w} [TopologicalSpace T] [T2Space T] [TopologicalSpace T']
  [T2Space T'] [ChartedSpace (HalfSpaceOrSelf.{w} n₀) T] [ChartedSpace (HalfSpaceOrSelf.{w} m₀) T']
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T}

/-- **The slice isomorphism under a local homeomorphism, for dimensions equal by proofs.** Let
`f : T' → T` be a local homeomorphism, where `T` is charted on `HalfSpaceOrSelf n₀` and `T'` on
`HalfSpaceOrSelf m₀` with `m₀ = n₀`. Let `ν` be a normal coordinate of `C ⊆ T`, with `C` charted
on `HalfSpaceOrSelf n`, and `ν'` one of `S ⊆ T'`, with `S` charted on `HalfSpaceOrSelf m`, where
`m = n`, `S = f⁻¹(C)` and `ν' = ν ∘ f`. Let `g : S → C` be a local homeomorphism with
`i ∘ g = f ∘ i_S`, where `i`, `i_S` are the inclusions. Writing `Hom(Λ, -)` for the twist by
`Λ = k ⊗ o_F`, two morphisms `g^* Hom(Λ, i^* 𝔬_T) ⟶ 𝔬_S` agree:

* `g^*` of `sliceOrientationSheafIso` of `ν`, then the comparison
  `orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq` along `g`;
* the twist moved past `g^*` (`TopCat.Sheaf.pullbackSheafComposeIso`), then the twist of the
  identification `g^* i^* ≅ i_S^* f^*` (`TopCat.Sheaf.pullbackCompIsoOfEq`) followed by `i_S^*`
  of the comparison `orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq` along `f`, and then
  `sliceOrientationSheafIso` of `ν'`. -/
theorem pullback_map_sliceOrientationSheafIso_comp_ofEq
    (h : IsNormalCoordinate (modelWithCornersHalfSpaceOrSelf.{w} n₀)
      (modelWithCornersHalfSpaceOrSelf.{w} n) ν C)
    (h₀ : m₀ = n₀) (h₁ : m = n) {f : C(T', T)} (hf : IsLocalHomeomorph f) {S : Set T'}
    (hS : S = f ⁻¹' C) {ν' : T' → F} (hν : ν ∘ f = ν')
    (h' : IsNormalCoordinate (modelWithCornersHalfSpaceOrSelf.{w} m₀)
      (modelWithCornersHalfSpaceOrSelf.{w} m) ν' S)
    {g : C(S, C)} (hg : IsLocalHomeomorph g)
    (hgf : (ContinuousMap.subtypeVal C).comp g = f.comp (ContinuousMap.subtypeVal S)) :
    letI := h.chartedSpace
    letI := h'.chartedSpace
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom g)).map (h.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k h₁ g hg).hom =
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
        (ofHom g)).hom.app
        ((Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T (modelWithCornersHalfSpaceOrSelf n₀))) ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := ofHom g)
            (g := ofHom (ContinuousMap.subtypeVal C))
            (h := ofHom (ContinuousMap.subtypeVal S) ≫ ofHom f)
            (by rw [← ofHom_comp, ← ofHom_comp, hgf])).hom.app
            (orientationSheaf k T (modelWithCornersHalfSpaceOrSelf n₀)) ≫
          (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := ofHom (ContinuousMap.subtypeVal S)) (g := ofHom f) rfl).inv.app
            (orientationSheaf k T (modelWithCornersHalfSpaceOrSelf n₀)) ≫
          (Sheaf.pullback (ModuleCat.{w} k) (ofHom (ContinuousMap.subtypeVal S))).map
            (orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k h₀ f hf).hom) ≫
      (h'.sliceOrientationSheafIso k).hom := by
  subst h₀ h₁ hν
  rw [orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_rfl,
    orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_rfl]
  exact h.pullback_map_sliceOrientationSheafIso_comp_of_eq_preimage k hf hS h' hg hgf

end IsNormalCoordinate

end SymplecticGeometry

end
