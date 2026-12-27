/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.OrientationSheaf
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Iso
import SymplecticGeometry.Topology.Sheaves.Pullback.Ihom

/-!
# The slice isomorphism followed by the boundary map of the slice, through a boundary class

Let `ν : T → F` be a normal coordinate of a slice `C ⊆ T`, with `T` charted with corners on `E`
and `C` charted on the half-space `{x | 0 ≤ f' x}` of a nonzero functional `f'` on a space `E'`
of dimension `n' + 1`. Write `i : C → T` for the inclusion and `Λ = k ⊗ o_F`. The composite of
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso`,
`Hom_k(Λ, i^* 𝔬_T) ≅ 𝔬_C`, with the boundary map `SymplecticGeometry.orientationSheafBoundaryMap`
of `C` goes from the twisted pullback to the pushforward to `C` of the orientation sheaf of `∂C`.

The main result,
`orientationSheafStalkLocalHomologyIso_hom_sliceOrientationSheafIso_orientationSheafBoundaryMap`
(in the namespace `SymplecticGeometry.IsNormalCoordinate`), reads this composite at a point `z`
of `∂C` in the local homology `H_n'(∂C, ∂C ∖ z; k)`. The data are an open `U` of `T`
containing `z`, a linear map `t : Λ ⟶ 𝔬_T(U)` and a germ `s` at `z` whose linear map
`Λ → (𝔬_T)_z` is `t` followed by the germ at `z`; a neighbourhood `K` of `z` in `C`; a class
`α ∈ H_(n'+1)(C, (C ∖ K) ∪ ∂C; k)` that restricts, at every point of `K` in the manifold
interior of `C`, to the slice image of `t` there; and a class `γ ∈ H_n'(∂C, ∂C ∖ K; k)` that is
related to `α` by the connecting map of the triple `(C, (C ∖ K) ∪ ∂C, C ∖ K)`. The value of the
composite at `s` is then the restriction of `γ` to `z`. No sign enters.

The proof takes the section of `Hom_k(Λ, i^* 𝔬_T)` over `i⁻¹ U` given by `t`
(`TopCat.Sheaf.ihomPullbackSection`), whose germ at `z` is `s`
(`TopCat.Sheaf.eq_germ_ihomPullbackSection_iff`). At the interior points of `C`, the germs of its
image under the slice isomorphism are the slice images of `t`
(`IsNormalCoordinate.stalkFunctor_map_sliceOrientationSheafIso_hom`), so `α` reads that image,
and `SymplecticGeometry.orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset` on `C`
concludes, once its reading of the germ is identified with `orientationSheafStalkLocalHomologyIso`
(`SymplecticGeometry.germ_orientationSheafStalkLocalHomologyIso_hom` and
`SymplecticGeometry.germ_orientationSheafStalkIso_hom`).

## Main results

* `orientationSheafStalkLocalHomologyIso_hom_sliceOrientationSheafIso_orientationSheafBoundaryMap`
  (in the namespace `SymplecticGeometry.IsNormalCoordinate`): the slice isomorphism followed by
  the boundary map of `C`, at a point `z` of `∂C`, is the restriction of a boundary class `γ`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  and Definition A.6.2 (the orientation sheaf of a manifold and its boundary map).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology Manifold TopologicalSpace Module
  TauCeti Opposite
open scoped TensorProduct

universe w

namespace SymplecticGeometry

namespace IsNormalCoordinate

variable {n' : ℕ} (k : Type w) [CommRing k]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [T2Space T] [ChartedSpace H T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {f' : StrongDual ℝ E'} (hf' : f' ≠ 0)
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T}

/-- **The slice isomorphism followed by the boundary map of the slice, at a point of `∂C`.** Let
`ν` be a normal coordinate of a slice `C ⊆ T`, with `C` charted on the half-space of `f' ≠ 0` on a
space `E'` of dimension `n' + 1`, and let `Λ = k ⊗ o_F`. Let `z` be a point of `∂C`, `U` an open of
`T` containing `z`, `t : Λ ⟶ (orientationSheaf k T I)(U)` a linear map, and `s` a germ at `z` of
`Hom(Λ, i^* (orientationSheaf k T I))` whose linear map `Λ → (orientationSheaf k T I)_z`
(through `TopCat.Presheaf.stalkCompIso` and the inverse of `TopCat.Sheaf.stalkPullbackIso`) is
`t` followed by the germ at `z`. Let `K` be a neighbourhood of `z` in `C`, let
`α ∈ H_(n'+1)(C, (C ∖ K) ∪ ∂C; k)` restrict, at every point `y ∈ K` of the manifold interior of
`C` with `y ∈ U`, to the class in `H_(n'+1)(C, C ∖ y; k)`, through
`orientationSheafStalkIsoOfMemInterior`, of the element that
`Module.Invertible.linearMapEquivOfEquivTensor`, through the normal factor
`orientationSheafStalkEquiv` at `y`, attaches to `t` followed by the germ at `y`; and let
`γ ∈ H_n'(∂C, ∂C ∖ K; k)` be sent by the inclusion of `∂C` to the image of `α` in
`H_n'((C ∖ K) ∪ ∂C, C ∖ K; k)` under the connecting map of the triple
`(C, (C ∖ K) ∪ ∂C, C ∖ K)`. Then the stalk map at `z` of `sliceOrientationSheafIso` followed by
`orientationSheafBoundaryMap` of `C`, then `TopCat.Presheaf.stalkPushforwardIso` along `∂C → C`
and `orientationSheafStalkLocalHomologyIso` of `∂C`, with the degree `dim ker f'` read as `n'`,
sends `s` to the restriction of `γ` to `z`. -/
theorem
    orientationSheafStalkLocalHomologyIso_hom_sliceOrientationSheafIso_orientationSheafBoundaryMap
    (hn' : finrank ℝ E' = n' + 1)
    (h : IsNormalCoordinate I (f'.halfSpaceModelWithCorners hf') ν C)
    (z : letI := h.chartedSpace; (f'.halfSpaceModelWithCorners hf').boundary C)
    {U : Opens T} (hzU : ((z : C) : T) ∈ U)
    (t : ModuleCat.of k (k ⊗[ℤ] orientationModule F) ⟶ (orientationSheaf k T I).presheaf.obj (op U))
    (s : letI := h.chartedSpace
      ↑(TopCat.Presheaf.stalk (X := TopCat.of C)
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj (orientationSheaf k T I))).obj
        (z : C)))
    (hs : letI := h.chartedSpace
      (TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
          (X := TopCat.of C) (z : C)
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
              (orientationSheaf k T I)).presheaf).hom s ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I) (z : C)).inv =
      t ≫ (orientationSheaf k T I).presheaf.germ U _ hzU)
    {K : Set C} (hKz : letI := h.chartedSpace; K ∈ 𝓝 (z : C))
    (α : letI := h.chartedSpace
      ↑((TopPair.ofSubset (X := TopCat.of C)
        (Kᶜ ∪ (f'.halfSpaceModelWithCorners hf').boundary C)).singularHomology
          (ModuleCat.of k k) (n' + 1)))
    (hα : letI := h.chartedSpace
      ∀ (y : C) (hyK : y ∈ K) (hyC : y ∈ (f'.halfSpaceModelWithCorners hf').interior C)
        (hyU : (y : T) ∈ U),
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of C))
            (subset_compl_singleton_iff.2
              (show y ∉ Kᶜ ∪ (f'.halfSpaceModelWithCorners hf').boundary C from
                fun hy' ↦ ((mem_union _ _ _).1 hy').elim (· hyK)
                  (disjoint_left.1 (f'.halfSpaceModelWithCorners hf').disjoint_interior_boundary
                    hyC))))
            (ModuleCat.of k k) (n' + 1) α =
          ((orientationSheafStalkIsoOfMemInterior k C (f'.halfSpaceModelWithCorners hf')
              ⟨y, hyC⟩).hom ≫
            eqToHom (congrArg (localHomology (ModuleCat.of k k) ({y} : Set C)) hn'))
            (Module.Invertible.linearMapEquivOfEquivTensor
              (h.orientationSheafStalkEquiv k y ((h.mem_interior_iff y).1 hyC) hyC)
              (t ≫ (orientationSheaf k T I).presheaf.germ U (y : T) hyU).hom))
    (γ : letI := h.chartedSpace
      ↑((TopPair.ofSubset (X := TopCat.of ((f'.halfSpaceModelWithCorners hf').boundary C))
        ((((↑) : (f'.halfSpaceModelWithCorners hf').boundary C → C) ⁻¹' K)ᶜ ∪ ∅)).singularHomology
          (ModuleCat.of k k) n'))
    (hγ : letI := h.chartedSpace
      TopPair.singularHomologyMap (TopTriple.ofSubsetInnerPairMap
        (subset_union_left (s := Kᶜ) (t := (f'.halfSpaceModelWithCorners hf').boundary C))
        (TopCat.ofHom (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))
        (fun y ↦ mem_union_right _ y.property)
        (fun _ (hy : _ ∈ (((↑) : (f'.halfSpaceModelWithCorners hf').boundary C → C) ⁻¹' K)ᶜ ∪ ∅) ↦
          hy.elim id False.elim))
        (ModuleCat.of k k) n' γ =
      (TopTriple.singularHomologyδOfSubset (ModuleCat.of k k) (X := TopCat.of C)
        (subset_union_left (s := Kᶜ) (t := (f'.halfSpaceModelWithCorners hf').boundary C))
        (n' + 1) n') α) :
    letI := h.chartedSpace
    ((orientationSheafStalkLocalHomologyIso k ((f'.halfSpaceModelWithCorners hf').boundary C)
        (E := LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) z).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) {z})
        (Module.Dual.finrank_ker_eq_of_ne_zero
          (fun h ↦ hf' (ContinuousLinearMap.coe_injective h)) hn')))
      ((TopCat.Presheaf.stalkPushforwardIso
          (f := TopCat.ofHom
            (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))
          Topology.IsInducing.subtypeVal
          (orientationSheaf k ((f'.halfSpaceModelWithCorners hf').boundary C)
            𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))).presheaf z).hom
        ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) (z : C)).map
          ((h.sliceOrientationSheafIso k).hom ≫ orientationSheafBoundaryMap k C hf' hn').hom s)) =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap
          (𝟙 (TopCat.of ((f'.halfSpaceModelWithCorners hf').boundary C)))
          (subset_compl_singleton_iff.2
            (show z ∉ (((↑) : (f'.halfSpaceModelWithCorners hf').boundary C → C) ⁻¹' K)ᶜ ∪ ∅ from
              fun hz' ↦ hz'.elim (· (mem_of_mem_nhds hKz : (z : C) ∈ K)) id)))
          (ModuleCat.of k k) n' γ := by
  let := h.chartedSpace
  have hzV : (z : C) ∈ (Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj U :=
    Opens.mem_map.2 hzU
  -- The section `σ` of the twisted pullback given by `t` has germ `s` at `z`.
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = TopCat.Sheaf.ihomPullbackSection
      (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I) t := ⟨_, rfl⟩
  have hsσ := (TopCat.Sheaf.eq_germ_ihomPullbackSection_iff
    (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I) (z : C) t hzV s).2 hs
  rw [← hσ] at hsσ
  -- The germs of the image `τ` of `σ` in `𝔬_C` are the images of the germs of `σ`.
  have hτ (y : C) (hyV : y ∈ (Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj U) :=
    (TopCat.Presheaf.stalkFunctor_map_germ_apply _ y hyV (h.sliceOrientationSheafIso k).hom.hom
      σ).symm
  -- The germs of `τ` at interior points are read by `α`.
  have hsα : ∀ (x : (f'.halfSpaceModelWithCorners hf').interior C)
      (hxV : x.val ∈ (Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj U)
      (hxP : x.val ∉ Kᶜ ∪ (f'.halfSpaceModelWithCorners hf').boundary C),
      ((orientationSheaf k C (f'.halfSpaceModelWithCorners hf')).presheaf.germ _ x.val hxV ≫
        (orientationSheafStalkIsoOfMemInterior k C _ x).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set C)) hn'))
        ((h.sliceOrientationSheafIso k).hom.hom.app _ σ) =
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (𝟙 (TopCat.of C)) (subset_compl_singleton_iff.2 hxP))
          (ModuleCat.of k k) (n' + 1) α := by
    intro x hxV hxP
    have hxK : x.val ∈ K := by_contra fun hc ↦ hxP (Or.inl hc)
    rw [hα x.val hxK x.property (Opens.mem_map.1 hxV), ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, hτ x.val hxV,
      h.stalkFunctor_map_sliceOrientationSheafIso_hom k x, hσ,
      TopCat.Sheaf.stalkCompIso_hom_germ_ihomPullbackSection_comp_stalkPullbackIso_inv]
    rw [ConcreteCategory.comp_apply]
    -- `rfl`: the image of `x` under `TopCat.ofHom (ContinuousMap.subtypeVal C)` is `↑x`, and
    -- `⟨↑x, _⟩` is `x`, only by unfolding
    rfl
  have hG := orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset k C hf' hn'
    ((h.sliceOrientationSheafIso k).hom.hom.app _ σ)
    (subset_union_left (s := Kᶜ) (t := (f'.halfSpaceModelWithCorners hf').boundary C)) α
    (B' := (((↑) : (f'.halfSpaceModelWithCorners hf').boundary C → C) ⁻¹' K)ᶜ ∪ ∅) γ
    subset_union_right (fun _ hy ↦ hy.elim id False.elim) hγ hsα z hzV
    (fun hz' ↦ hz'.elim (· (mem_of_mem_nhds hKz : (z : C) ∈ K)) id)
    (Filter.mem_of_superset hKz fun y hy hyP ↦ hyP.elim (absurd hy) id)
    (Filter.mem_of_superset hKz fun y hy hyQ ↦ absurd hy hyQ)
  refine Eq.trans ?_ hG
  -- It remains to identify the two readings of the germ at `z`.
  have hmor := germ_orientationSheafStalkLocalHomologyIso_hom k
    ((f'.halfSpaceModelWithCorners hf').boundary C) (E := LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) z
    ((Opens.map (TopCat.ofHom
      (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))).obj
      ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj U))
    (Opens.mem_map.2 hzV)
  have hiso := ConcreteCategory.congr_hom
    (germ_orientationSheafStalkIso_hom k C hf' hn' _ z hzV)
    ((h.sliceOrientationSheafIso k).hom.hom.app _ σ)
  rw [orientationSheafStalkIso_hom] at hiso
  simp only [ConcreteCategory.comp_apply]
  rw [hsσ, ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp,
    ConcreteCategory.comp_apply, ← hτ]
  -- the stalk map of the boundary map at `z`, then `stalkPushforwardIso`, is
  -- `orientationSheafStalkIso`, which sends the germ of `τ` to the germ of its boundary image
  refine (congrArg _ (congrArg (orientationSheafStalkLocalHomologyIso k
    ((f'.halfSpaceModelWithCorners hf').boundary C) (E := LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
    z).hom.hom ((ConcreteCategory.comp_apply _ _ _).symm.trans hiso))).trans ?_
  exact ConcreteCategory.congr_hom (_ ≫= (hmor =≫ eqToHom _))
    ((h.sliceOrientationSheafIso k).hom.hom.app _ σ)

end IsNormalCoordinate

end SymplecticGeometry

end
