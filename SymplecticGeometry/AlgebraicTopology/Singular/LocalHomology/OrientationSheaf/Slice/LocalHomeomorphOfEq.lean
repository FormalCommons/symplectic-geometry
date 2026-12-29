/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.LocalHomeomorph
public import SymplecticGeometry.Topology.Sheaves.Pullback.Comp

/-!
# Local homeomorphisms between spaces charted on `HalfSpaceOrSelf` of equal dimensions

The model `modelWithCornersHalfSpaceOrSelf n` depends on `n`, and for spaces charted on
`HalfSpaceOrSelf m` and `HalfSpaceOrSelf n` with `m = n` by a proof but not by unfolding, the
comparison of orientation sheaves along a local homeomorphism is
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq`. This file restates two
facts about `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for it:

* `SymplecticGeometry.pullback_map_orientationSheafPullbackIsoOfIsLocalHomeomorph_inv_comp_ofEq`:
  for a commutative square `r ∘ q = s ∘ p` of local homeomorphisms, where `p` and `r` keep the
  dimension and `q` and `s` pass from dimension `m` to dimension `n = m`, the comparisons along
  the four sides agree, up to the identification of iterated pullbacks around the square
  (`TopCat.Sheaf.pullbackCompIsoOfComm`);
* `SymplecticGeometry.IsNormalCoordinate.pullback_map_sliceOrientationSheafIso_comp_ofEq`: the
  slice isomorphism under a local homeomorphism `f`, on a slice equal to the preimage
  (`IsNormalCoordinate.pullback_map_sliceOrientationSheafIso_comp_of_eq_preimage`),
  for ambient spaces and slices whose dimensions are equal by proofs, and for a normal coordinate
  of the slice upstairs that is equal to `ν ∘ f` by a proof.

Both are proved by substituting the equalities, after which they are
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq` and the slice
statement itself. They serve the open embeddings of the regular loci of one implicit atlas into
those of another, such as the summands of a union of atlases, whose regular loci are charted on
models of equal dimension that are not equal by unfolding.
-/

public section

noncomputable section

open CategoryTheory TopCat Module TauCeti
open scoped TensorProduct

universe w

namespace SymplecticGeometry

variable (k : Type w) [CommRing k] {m n : ℕ}

section Square

variable {P Q R S : Type w} [TopologicalSpace P] [T2Space P] [TopologicalSpace Q] [T2Space Q]
  [TopologicalSpace R] [T2Space R] [TopologicalSpace S] [T2Space S]
  [ChartedSpace (HalfSpaceOrSelf.{w} m) P] [ChartedSpace (HalfSpaceOrSelf.{w} m) Q]
  [ChartedSpace (HalfSpaceOrSelf.{w} n) R] [ChartedSpace (HalfSpaceOrSelf.{w} n) S]

/-- **The comparisons of orientation sheaves around a square of local homeomorphisms.** Let
`p : P → Q`, `q : P → R`, `r : R → S` and `s : Q → S` be local homeomorphisms with
`r ∘ q = s ∘ p`, where `P` and `Q` are charted on `HalfSpaceOrSelf m`, `R` and `S` on
`HalfSpaceOrSelf n`, and `m = n`. Two morphisms `q^* r^* 𝔬_S ⟶ p^* 𝔬_Q` agree:

* `q^*` of the inverse of the comparison `orientationSheafPullbackIsoOfIsLocalHomeomorph` along
  `r`, then the identification `q^* r^* ≅ p^* s^*` of `TopCat.Sheaf.pullbackCompIsoOfComm`, then
  `p^*` of the comparison `orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq` along `s`;
* the comparison `orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq` along `q`, then the inverse
  of the comparison along `p`. -/
theorem pullback_map_orientationSheafPullbackIsoOfIsLocalHomeomorph_inv_comp_ofEq (h : m = n)
    {p : C(P, Q)} {q : C(P, R)} {r : C(R, S)} {s : C(Q, S)} (hp : IsLocalHomeomorph p)
    (hq : IsLocalHomeomorph q) (hr : IsLocalHomeomorph r) (hs : IsLocalHomeomorph s)
    (sq : ofHom q ≫ ofHom r = ofHom p ≫ ofHom s) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom q)).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k (modelWithCornersHalfSpaceOrSelf n)
          (modelWithCornersHalfSpaceOrSelf n) r hr).inv ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) sq).hom.app
        (orientationSheaf k S (modelWithCornersHalfSpaceOrSelf n)) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom p)).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k h s hs).hom =
    (orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k h q hq).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k (modelWithCornersHalfSpaceOrSelf m)
        (modelWithCornersHalfSpaceOrSelf m) p hp).inv := by
  subst h
  rw [orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_rfl,
    orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_rfl]
  have e : r.comp q = s.comp p := ContinuousMap.ext fun x ↦ ConcreteCategory.congr_hom sq x
  -- both sides go through the comparison along the common composite `s ∘ p`
  have h₁ : (orientationSheafPullbackIsoOfIsLocalHomeomorph k (modelWithCornersHalfSpaceOrSelf m)
        (modelWithCornersHalfSpaceOrSelf m) q hq).hom ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k (modelWithCornersHalfSpaceOrSelf m)
          (modelWithCornersHalfSpaceOrSelf m) (s.comp p) (hs.comp hp)).inv =
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom q)).map
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k (modelWithCornersHalfSpaceOrSelf m)
            (modelWithCornersHalfSpaceOrSelf m) r hr).inv ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) sq).hom.app
          (orientationSheaf k S (modelWithCornersHalfSpaceOrSelf m)) :=
    orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq k _ _ _ q r (s.comp p) hq hr
      (hs.comp hp) e
  have h₂ : (orientationSheafPullbackIsoOfIsLocalHomeomorph k (modelWithCornersHalfSpaceOrSelf m)
        (modelWithCornersHalfSpaceOrSelf m) p hp).hom ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k (modelWithCornersHalfSpaceOrSelf m)
          (modelWithCornersHalfSpaceOrSelf m) (s.comp p) (hs.comp hp)).inv =
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom p)).map
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k (modelWithCornersHalfSpaceOrSelf m)
            (modelWithCornersHalfSpaceOrSelf m) s hs).inv ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := ofHom p) (g := ofHom s) rfl).hom.app
          (orientationSheaf k S (modelWithCornersHalfSpaceOrSelf m)) :=
    orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq k _ _ _ p s (s.comp p) hp hs
      (hs.comp hp) rfl
  simp only [Sheaf.pullbackCompIsoOfComm_hom_app, Category.assoc]
  rw [reassoc_of% h₁.symm]
  refine whisker_eq _ ?_
  rw [← cancel_epi (orientationSheafPullbackIsoOfIsLocalHomeomorph k
    (modelWithCornersHalfSpaceOrSelf m) (modelWithCornersHalfSpaceOrSelf m) p hp).hom,
    reassoc_of% h₂]
  simp

end Square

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
