/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Circle
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.Orientation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.RelativeFundamentalClass
public import TauCeti.Topology.Circle.Loop
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
import TauCeti.Data.Set.Image

/-!
# The boundary class of a compact manifold with collared boundary

We work in the setting of Tau Ceti's relative fundamental class
(`TauCeti.HomologicalOrientation.fundamentalClassRel`): `X` is compact Hausdorff, `ι : M → X` is
an open embedding of an `(n + 1)`-manifold oriented by `o`, and the complement `∂X = X ∖ ι(M)` is
the image of a collared map. The connecting morphism of the pair `(X, ∂X)` carries the relative
fundamental class `[X, ∂X]` to the *boundary class* `∂[X, ∂X] ∈ Hₙ(∂X; ℤ)`.

## Main definitions

* `TauCeti.HomologicalOrientation.boundaryClass`: the boundary class `∂[X, ∂X]`.

## Main results

* `TauCeti.HomologicalOrientation.boundaryClass_neg`: reversing the orientation negates the
  boundary class.
* `TauCeti.HomologicalOrientation.map_subtypeVal_boundaryClass`: the boundary class vanishes in
  `Hₙ(X; ℤ)`, by exactness of the sequence of the pair.
* `TauCeti.HomologicalOrientation.boundaryClass_eq_fundamentalClass_boundary`: when `∂X` is an
  `n`-manifold, the boundary class is the fundamental class of `∂X` for Tau Ceti's boundary
  orientation `TauCeti.HomologicalOrientation.boundary`.
* `TauCeti.HomologicalOrientation.boundaryClass_eq_sum_mapFundamentalClass_comap`: if `∂X` is
  the union of the pairwise disjoint ranges of finitely many open embeddings of compact
  manifolds, the boundary class is the sum of the images of their fundamental classes for the
  pulled-back boundary orientation, by Tau Ceti's
  `TauCeti.HomologicalOrientation.fundamentalClass_eq_sum_mapFundamentalClass_comap`.
* `TauCeti.HomologicalOrientation.sum_map_toCircle_eq_boundaryClass`: the case of a boundary
  covered by loops `γ i` that are open embeddings of the circle, each of which sends the generator
  of `H₁(S¹; ℤ)` (`Circle.singularHomologyOneIso`) to the fundamental class of the circle for the
  pulled-back boundary orientation: the classes of the loops add up to the boundary class.
* `TauCeti.HomologicalOrientation.localHomologyMap_homeomorph_fundamentalClassRel_comap`,
  `TauCeti.HomologicalOrientation.map_boundaryClass_comap`: a homeomorphism `h : X ≃ₜ X'` that
  restricts to a homeomorphism `φ : M ≃ₜ M'` carries the relative fundamental class and the
  boundary class for `o'.comap φ` to those for `o'`. The first follows from the uniqueness of the
  relative fundamental class (`TauCeti.HomologicalOrientation.eq_fundamentalClassRel`), the second
  from it by naturality of the connecting morphism. The proof of the first adapts that of Tau
  Ceti's `TauCeti.HomologicalOrientation.localHomologyMap_fundamentalClassOn_comap` from the
  fundamental class along a compact set to the relative fundamental class.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3: the fundamental
  class of a compact manifold with boundary and its image in the homology of the boundary.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Set Topology Module

namespace TauCeti.HomologicalOrientation

variable {X M : Type} {N : Type*} [TopologicalSpace X] [TopologicalSpace N] [TopologicalSpace M]
  [T2Space X] [CompactSpace X] [T2Space M] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] {ι : M → X} {f : N → X}

variable {n : ℕ} (o : HomologicalOrientation M E (n + 1)) (hn : finrank ℝ E = n + 1)
  (hι : IsOpenEmbedding ι) (hιf : range ι = (range f)ᶜ) (hf : IsCollared f)

/-- **The boundary class** `∂[X, ∂X] ∈ Hₙ(∂X; ℤ)`, for a compact Hausdorff space `X` containing
an oriented `(n + 1)`-manifold `M` as the open subset `ι(M)`, whose complement `∂X` is collared:
the image of the relative fundamental class `[X, ∂X]` under the connecting morphism of the pair
`(X, ∂X)`.

This is the right-hand side of Tau Ceti's
`TauCeti.HomologicalOrientation.fundamentalClass_boundary`, but it needs no manifold structure and
no compactness instance on `∂X`. When `∂X` is an `n`-manifold, it is the fundamental class
of `∂X` for the boundary orientation `TauCeti.HomologicalOrientation.boundary`
(`TauCeti.HomologicalOrientation.boundaryClass_eq_fundamentalClass_boundary`). -/
def boundaryClass :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of ↥((range ι)ᶜ : Set X)) :=
  ((TopPair.ofSubset (X := TopCat.of X) (range ι)ᶜ).singularHomologyδ
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1) n rfl).hom (o.fundamentalClassRel hn hι hιf hf)

theorem boundaryClass_def :
    o.boundaryClass hn hι hιf hf =
      ((TopPair.ofSubset (X := TopCat.of X) (range ι)ᶜ).singularHomologyδ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1) n rfl).hom (o.fundamentalClassRel hn hι hιf hf) :=
  (rfl)

/-- Reversing the orientation negates the boundary class. -/
@[simp]
theorem boundaryClass_neg : (-o).boundaryClass hn hι hιf hf = -o.boundaryClass hn hι hιf hf := by
  rw [boundaryClass_def, boundaryClass_def, fundamentalClassRel_neg]
  exact map_neg _ _

/-- The boundary class vanishes in `Hₙ(X; ℤ)`, by exactness of the sequence of the pair
`(X, ∂X)`. -/
@[simp]
theorem map_subtypeVal_boundaryClass :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
        TopCat.of ↥((range ι)ᶜ : Set X) ⟶ TopCat.of X)).hom
        (o.boundaryClass hn hι hιf hf) = 0 := by
  have h := (TopPair.ofSubset (X := TopCat.of X) (range ι)ᶜ).singularHomologyδ_comp
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1) n rfl
  -- `h` is the vanishing of the composite morphism; evaluate it at `[X, ∂X]`.
  exact ConcreteCategory.congr_hom h (o.fundamentalClassRel hn hι hιf hf)

section Pieces

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F ↥((range ι)ᶜ : Set X)]

/-- **The boundary class is the fundamental class of the boundary.** When the boundary `∂X` is a
manifold of dimension `n`, the boundary class is the fundamental class of `∂X` for the boundary
orientation `TauCeti.HomologicalOrientation.boundary`. The compactness of `∂X`, which the
fundamental class needs, holds since `∂X` is closed in the compact space `X`. -/
theorem boundaryClass_eq_fundamentalClass_boundary (hF : finrank ℝ F = n) :
    haveI : CompactSpace ↥((range ι)ᶜ : Set X) :=
      isCompact_iff_compactSpace.1 hι.isOpen_range.isClosed_compl.isCompact
    o.boundaryClass hn hι hιf hf = (o.boundary (F := F) hn hι hιf hf rfl).fundamentalClass hF := by
  rw [fundamentalClass_boundary, boundaryClass_def]

/-- **The boundary class of a decomposition of the boundary into open pieces.** Let the boundary
`∂X`, a manifold of dimension `n`, be the union of the pairwise disjoint ranges of finitely many
open embeddings `j i : N i → ∂X` of compact spaces. Then the boundary class is the sum of the
images of the fundamental classes of the `N i`, oriented by pulling back the boundary orientation
`TauCeti.HomologicalOrientation.boundary`. -/
theorem boundaryClass_eq_sum_mapFundamentalClass_comap (hF : finrank ℝ F = n) {κ : Type*}
    [Fintype κ] {N : κ → Type} [∀ i, TopologicalSpace (N i)] [∀ i, T2Space (N i)]
    [∀ i, ChartedSpace F (N i)] [∀ i, CompactSpace (N i)]
    {j : ∀ i, C(N i, ↥((range ι)ᶜ : Set X))} (hj : ∀ i, IsOpenEmbedding (j i))
    (hdisj : Pairwise fun i k ↦ Disjoint (range (j i)) (range (j k)))
    (hcover : ∀ z, ∃ i, z ∈ range (j i)) :
    o.boundaryClass hn hι hιf hf =
      ∑ i, ((o.boundary (F := F) hn hι hιf hf rfl).comap (hj i)).mapFundamentalClass hF (j i) := by
  -- Tau Ceti's lemma takes the compactness of `∂X` as an instance.
  have : CompactSpace ↥((range ι)ᶜ : Set X) :=
    isCompact_iff_compactSpace.1 hι.isOpen_range.isClosed_compl.isCompact
  rw [o.boundaryClass_eq_fundamentalClass_boundary hn hι hιf hf hF]
  exact fundamentalClass_eq_sum_mapFundamentalClass_comap _ hF hj hdisj hcover

end Pieces

/-- **Loops covering the boundary represent the boundary class.** Let the boundary `∂X` of a
compact surface be a `1`-manifold modelled on `EuclideanSpace ℝ (Fin 1)`, and let `γ i` be
finitely many loops in `∂X` that, read as maps from the circle (`Path.toCircle`), are open
embeddings with pairwise disjoint ranges covering `∂X`. Suppose that each sends the generator of
`H₁(S¹; ℤ)` (`Circle.singularHomologyOneIso`) to the fundamental class of the circle oriented by
pulling back the boundary orientation along it: the loops run positively around the boundary.
Then the images of the generator along the loops add up to the boundary class. -/
theorem sum_map_toCircle_eq_boundaryClass (o : HomologicalOrientation M E 2)
    (hn : finrank ℝ E = 2) (hι : IsOpenEmbedding ι) (hιf : range ι = (range f)ᶜ)
    (hf : IsCollared f) [ChartedSpace (EuclideanSpace ℝ (Fin 1)) ↥((range ι)ᶜ : Set X)]
    {κ : Type*} [Fintype κ] {x : κ → ↥((range ι)ᶜ : Set X)} (γ : ∀ i, Path (x i) (x i))
    (hγ : ∀ i, IsOpenEmbedding (γ i).toCircle)
    (hdisj : Pairwise fun i k ↦ Disjoint (range (γ i).toCircle) (range (γ k).toCircle))
    (hcover : ∀ z, ∃ i, z ∈ range (γ i).toCircle)
    (hpos : ∀ i, ((o.boundary (F := EuclideanSpace ℝ (Fin 1)) hn hι hιf hf rfl).comap
        (hγ i)).fundamentalClass finrank_euclideanSpace_fin =
      (Circle.singularHomologyOneIso (ModuleCat.of ℤ (ULift.{0} ℤ))).inv.hom (ULift.up 1)) :
    ∑ i, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (γ i).toCircle)).hom
          ((Circle.singularHomologyOneIso (ModuleCat.of ℤ (ULift.{0} ℤ))).inv.hom (ULift.up 1)) =
      o.boundaryClass hn hι hιf hf := by
  rw [o.boundaryClass_eq_sum_mapFundamentalClass_comap hn hι hιf hf finrank_euclideanSpace_fin hγ
    hdisj hcover]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mapFundamentalClass_def, hpos i]

section Homeomorph

variable {X' M' : Type} {N' : Type*} [TopologicalSpace X'] [TopologicalSpace N']
  [TopologicalSpace M'] [T2Space X'] [CompactSpace X'] [T2Space M'] [ChartedSpace E M']
  {ι' : M' → X'} {f' : N' → X'}

/-- **The relative fundamental class under a homeomorphism.** Let `h : X ≃ₜ X'` and
`φ : M ≃ₜ M'` be homeomorphisms with `h ∘ ι = ι' ∘ φ`, for two instances of the setting of the
relative fundamental class. Then `h` carries the relative fundamental class for the pull-back
`o'.comap φ` of an orientation `o'` of `M'` to the relative fundamental class for `o'`. Tau Ceti's
`TauCeti.HomologicalOrientation.localHomologyMap_fundamentalClassRel_comap` is the case of a
self-homeomorphism of `X` in the setting of its file. -/
theorem localHomologyMap_homeomorph_fundamentalClassRel_comap {d : ℕ}
    (o' : HomologicalOrientation M' E d) (hd : finrank ℝ E = d) (hι : IsOpenEmbedding ι)
    (hιf : range ι = (range f)ᶜ)
    (hf : IsCollared f) (hι' : IsOpenEmbedding ι') (hιf' : range ι' = (range f')ᶜ)
    (hf' : IsCollared f') (h : X ≃ₜ X') (φ : M ≃ₜ M') (hφ : h ∘ ι = ι' ∘ φ) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) h.toContinuousMap
        (by rw [Homeomorph.coe_toContinuousMap, ← φ.surjective.range_comp, ← hφ,
          h.injective.preimage_range_comp]) d
        ((o'.comap φ.isOpenEmbedding).fundamentalClassRel hd hι hιf hf) =
      o'.fundamentalClassRel hd hι' hιf' hf' := by
  refine o'.eq_fundamentalClassRel hd hι' hιf' hf' fun x' ↦ ?_
  obtain ⟨x, rfl⟩ := φ.surjective x'
  set R := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hx : h.toContinuousMap ⁻¹' {ι' (φ x)} ⊆ {ι x} := fun y hy ↦
    h.injective (hy.trans (congrFun hφ x).symm)
  have hφx : (⟨φ, φ.isOpenEmbedding.continuous⟩ : C(M, M')) ⁻¹' {φ x} ⊆ {x} := fun _ hy ↦
    φ.injective hy
  rw [← ConcreteCategory.comp_apply, localHomologyMap_comp_localHomologyRestriction,
    ← localHomologyRestriction_comp_localHomologyMap R _ (singleton_subset_iff.2 (mem_range_self x))
      hx, ConcreteCategory.comp_apply, localHomologyRestriction_fundamentalClassRel, comap_apply,
    IsOpenEmbedding.coe_localOrientationEquiv_symm, ← ConcreteCategory.comp_apply,
    localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap R hι hι' x (φ x)
      (f := ⟨φ, φ.isOpenEmbedding.continuous⟩) (fun z ↦ congrFun hφ z) hφx,
    ConcreteCategory.comp_apply]
  exact congrArg _
    (localHomologyIsoOfIsOpenEmbedding_inv_comp_localHomologyMap_apply R φ.isOpenEmbedding x hφx
      d _)

/-- **The boundary class under a homeomorphism.** Let `h : X ≃ₜ X'` and `φ : M ≃ₜ M'` be
homeomorphisms with `h ∘ ι = ι' ∘ φ`, for two instances of the setting of the boundary class, and
let `g : ∂X → ∂X'` be the restriction of `h`. Then `g` carries the boundary class for the pull-back
`o'.comap φ` of an orientation `o'` of `M'` to the boundary class for `o'`. -/
theorem map_boundaryClass_comap (o' : HomologicalOrientation M' E (n + 1))
    (hι' : IsOpenEmbedding ι') (hιf' : range ι' = (range f')ᶜ) (hf' : IsCollared f')
    (h : X ≃ₜ X') (φ : M ≃ₜ M') (hφ : h ∘ ι = ι' ∘ φ)
    (g : C(↥((range ι)ᶜ : Set X), ↥((range ι')ᶜ : Set X'))) (hg : ∀ z, (g z : X') = h z) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom g)).hom ((o'.comap φ.isOpenEmbedding).boundaryClass hn hι hιf hf) =
        o'.boundaryClass hn hι' hιf' hf' := by
  have hpre : h.toContinuousMap ⁻¹' range ι' ⊆ range ι := by
    rw [Homeomorph.coe_toContinuousMap, ← φ.surjective.range_comp, ← hφ,
      h.injective.preimage_range_comp]
  set F := TopPair.ofSubsetMap (X := TopCat.of X) (Y := TopCat.of X') (B := (range ι)ᶜ)
    (B' := (range ι')ᶜ) (TopCat.ofHom h.toContinuousMap)
    ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 hpre))
  -- The restriction of `h` to the subspaces of the pairs is `g`.
  have hsnd : TopPair.Hom.snd F = TopCat.ofHom g := by
    ext z
    refine Subtype.ext ?_
    exact (TopPair.ofSubsetMap_snd_apply _ _ z).trans (hg z).symm
  have hnat := ConcreteCategory.congr_hom
    (TopPair.singularHomologyδ_naturality (ModuleCat.of ℤ (ULift.{0} ℤ)) F (n + 1) n rfl)
    ((o'.comap φ.isOpenEmbedding).fundamentalClassRel hn hι hιf hf)
  rw [hsnd] at hnat
  rw [boundaryClass_def, boundaryClass_def,
    ← localHomologyMap_homeomorph_fundamentalClassRel_comap o' hn hι hιf hf hι' hιf' hf' h φ hφ,
    localHomologyMap_def]
  -- `hnat` is the goal for composites, stated with `SSet.homologyMap` for the singular homology
  -- functor (`TauCeti.singularHomologyFunctor_obj_map`) and with the subspace of the pair
  -- `(X, ∂X)` for `∂X`: the two agree only after unfolding, hence `exact`.
  exact hnat

end Homeomorph

end TauCeti.HomologicalOrientation

end
