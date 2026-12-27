/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Boundary.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Topology.Sheaves.Abelian
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Boundary.SliceIso
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Boundary.Cross.BoundarySliceMap
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.CollarNeighbourhood
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.RelativeClass
import SymplecticGeometry.Algebra.Category.ModuleCat.Stalk
import SymplecticGeometry.Topology.Sheaves.Pullback.Ihom
import SymplecticGeometry.Topology.Sheaves.Stalks

/-!
# The slice isomorphism and the boundary maps, up to the sign `(-1) ^ dim F`

Let `T` and a slice `C ⊆ T`, cut out by a normal coordinate `ν : T → F`, be charted on
half-spaces, and let the restriction of `ν` to `∂T` be a normal coordinate `hb` of the boundary
slice `S = {x : ∂T | ↑x ∈ C}`. Write `i : C → T` for the inclusion and `Λ = k ⊗ o_F`. There are
two morphisms of sheaves on `C`, from the twisted pullback `Hom_k(Λ, i^* 𝔬_T)` to the
pushforward along `∂C → C` of the orientation sheaf of `∂C`:

* the slice isomorphism `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso`,
  `Hom_k(Λ, i^* 𝔬_T) ≅ 𝔬_C`, followed by the boundary map
  `SymplecticGeometry.orientationSheafBoundaryMap` of `C`;
* `SymplecticGeometry.IsNormalCoordinate.boundarySliceOrientationSheafMap`, the boundary map of
  `T` carried to `∂C` through the slice isomorphism of the boundary slice.

The main result, `IsNormalCoordinate.sliceOrientationSheafIso_hom_comp_orientationSheafBoundaryMap`,
says that the first is `(-1) ^ dim F` times the second.

The proof compares the two at every stalk at a point `z` of `∂C`
(`TopCat.Sheaf.hom_ext_pushforward_of_stalkFunctor_map`), read in the local homology of `∂C` at
`z`. A germ there is given by a linear map `t` from `Λ` to the sections of `𝔬_T` over an open
`U` (`TopCat.Presheaf.exists_le_comp_germ_eq_of_finitePresentation`). In a normal slice chart at
`z`, take a compact neighbourhood `K` of `z` in `C`, small enough for the product chart and `U`,
for which every relative class of `(C, (C ∖ K) ∪ ∂C)` has a boundary class
(`SymplecticGeometry.exists_isCompact_forall_exists_eq_singularHomologyδOfSubset`); a class `α`
of `(C, (C ∖ K) ∪ ∂C)` that reads the slice image of `t`
(`SymplecticGeometry.exists_singularHomology_eq_germ_orientationSheaf`); and a boundary class
`γ` of `α`. The first morphism sends the germ to the restriction of `γ` to `z`, by
`orientationSheafStalkLocalHomologyIso_hom_sliceOrientationSheafIso_orientationSheafBoundaryMap`
in the namespace `SymplecticGeometry.IsNormalCoordinate`, and the second to `(-1) ^ dim F` times
it, by
`orientationSheafStalkLocalHomologyIso_hom_boundarySliceOrientationSheafMap_eq_neg_one_pow_smul`
in the namespace `SymplecticGeometry.IsNormalSliceChart`.

## Main results

* `IsNormalCoordinate.sliceOrientationSheafIso_hom_comp_orientationSheafBoundaryMap` (in the
  namespace `SymplecticGeometry`): the slice isomorphism followed by the boundary map of `C` is
  `(-1) ^ dim F` times the boundary map of `T` carried to `∂C`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  (the orientation sheaf and its boundary map), Section 4.1 and Remark 4.4.1 (the normal factor
  written first).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology Metric TauCeti Module Manifold
  TopologicalSpace Opposite
open scoped TensorProduct

universe w

namespace SymplecticGeometry

namespace IsNormalCoordinate

variable {n n' : ℕ} (k : Type w) [CommRing k]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} {hf : f ≠ 0}
  {T : Type w} [TopologicalSpace T] [T2Space T] [ChartedSpace {x : E | 0 ≤ f x} T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {f' : StrongDual ℝ E'} {hf' : f' ≠ 0}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T}

omit [FiniteDimensional ℝ E] [T2Space T] [FiniteDimensional ℝ E'] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- In a normal slice chart at a point `z` of the slice, the product of a closed ball about `0`
and a neighbourhood of `z` in `C` lies in the source of the product chart up to the boundary,
which sends it into a given open neighbourhood of `z`. -/
private theorem exists_closedBall_prod_subset_inter_preimage
    {e : OpenPartialHomeomorph T (F × {x : E' | 0 ≤ f' x})}
    (he : IsNormalSliceChart (f.halfSpaceModelWithCorners hf) (f'.halfSpaceModelWithCorners hf')
      ν C e) [Nonempty C] {z : C} (hz : (z : T) ∈ e.source) {U : Set T} (hU : IsOpen U)
    (hzU : (z : T) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∃ v ∈ 𝓝 z, closedBall (0 : F) r ×ˢ v ⊆
      he.productChartWithBoundary.source ∩ he.productChartWithBoundary ⁻¹' U := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1
    ((he.productChartWithBoundary.continuousOn.isOpen_inter_preimage
      he.productChartWithBoundary.open_source hU).mem_nhds
      ⟨he.mk_zero_mem_productChartWithBoundary_source_iff.2 hz, by
        rw [mem_preimage, he.productChartWithBoundary_apply_zero hz]; exact hzU⟩)
  obtain ⟨r, hr, hru⟩ := nhds_basis_closedBall.mem_iff.1 hu
  exact ⟨r, hr, v, hv, fun p hp ↦ huv ⟨hru hp.1, hp.2⟩⟩

/-- The step of `sliceOrientationSheafIso_hom_comp_orientationSheafBoundaryMap` at a point
`φ x` of `∂C`, for a germ `s` given by a linear map `t` into the sections over an open `U`. -/
private theorem stalkFunctor_map_apply_eq_of_comp_germ_eq
    (hn : finrank ℝ E = n + 1)
    (hn' : finrank ℝ E' = finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) + 1)
    (h : IsNormalCoordinate (f.halfSpaceModelWithCorners hf) (f'.halfSpaceModelWithCorners hf')
      ν C)
    (hb : IsNormalCoordinate 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
      𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
      (fun x : (f.halfSpaceModelWithCorners hf).boundary T ↦ ν x)
      {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
    (x : {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}) {U : Opens T}
    (hzU : ((h.boundarySliceHomeomorph x : C) : T) ∈ U)
    (t : ModuleCat.of k (k ⊗[ℤ] orientationModule F) ⟶
      (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.obj (op U))
    (s : letI := h.chartedSpace
      ↑(TopCat.Presheaf.stalk (X := TopCat.of C)
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
              (orientationSheaf k T (f.halfSpaceModelWithCorners hf)))).obj
        (h.boundarySliceHomeomorph x : C)))
    (ht : letI := h.chartedSpace
      t ≫ (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.germ U _ hzU =
        (TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
          (X := TopCat.of C) (h.boundarySliceHomeomorph x : C)
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
              (orientationSheaf k T (f.halfSpaceModelWithCorners hf))).presheaf).hom s ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal C))
          (orientationSheaf k T (f.halfSpaceModelWithCorners hf))
          (h.boundarySliceHomeomorph x : C)).inv) :
    letI := h.chartedSpace
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C)
        ((TopCat.ofHom (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))
          (h.boundarySliceHomeomorph x))).map
      ((h.sliceOrientationSheafIso k).hom ≫ orientationSheafBoundaryMap k C hf' hn').hom s =
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C)
        ((TopCat.ofHom (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))
          (h.boundarySliceHomeomorph x))).map
      (((-1 : ℤ) ^ finrank ℝ F) • boundarySliceOrientationSheafMap k hf hn h hb).hom s := by
  let := h.chartedSpace
  let := hb.chartedSpace
  have : Nonempty C := ⟨h.boundarySliceHomeomorph x⟩
  have hq : finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) + 1 = finrank ℝ E' := hn'.symm
  have hxz : ((h.boundarySliceHomeomorph x : C) : T) =
      ((x : (f.halfSpaceModelWithCorners hf).boundary T) : T) :=
    h.coe_coe_boundarySliceHomeomorph_apply x
  have hxU : ((x : (f.halfSpaceModelWithCorners hf).boundary T) : T) ∈ U := hxz ▸ hzU
  -- A normal slice chart at `z`, and a radius `r` and a neighbourhood `v` of `z` in `C` on which
  -- the product chart is defined and lands in `U`.
  obtain ⟨e, hze, he⟩ := isNormalCoordinate_iff.1 h _ (h.boundarySliceHomeomorph x : C).property
  obtain ⟨r, hr, v, hv, hrv⟩ := exists_closedBall_prod_subset_inter_preimage he hze U.isOpen hzU
  -- A compact neighbourhood `K ⊆ v ∩ i⁻¹ U` of `z` in `C` on which relative classes of
  -- `(C, (C ∖ K) ∪ ∂C)` have boundary classes.
  obtain ⟨K, hK, hKz, hKW, hγex⟩ := exists_isCompact_forall_exists_eq_singularHomologyδOfSubset
    C hf' hn' (h.boundarySliceHomeomorph x)
    (W := v ∩ ((↑) : C → T) ⁻¹' U) (Filter.inter_mem hv
      (U.isOpen.preimage continuous_subtypeVal |>.mem_nhds hzU))
  have hDK : closedBall (0 : F) r ×ˢ K ⊆ he.productChartWithBoundary.source :=
    fun p hp ↦ (hrv ⟨hp.1, (hKW hp.2).1⟩).1
  have hKU : he.productChartWithBoundary '' (closedBall 0 r ×ˢ K) ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hrv ⟨hp.1, (hKW hp.2).1⟩).2
  -- The section `σ` of the twisted pullback given by `t`, and its image `τ` in `𝔬_C`.
  set V := (Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj U
  set σ := TopCat.Sheaf.ihomPullbackSection (TopCat.ofHom (ContinuousMap.subtypeVal C))
    (orientationSheaf k T (f.halfSpaceModelWithCorners hf)) t
  set τ := (h.sliceOrientationSheafIso k).hom.hom.app (op V) σ
  -- A class `α` of `(C, (C ∖ K) ∪ ∂C)` that reads the germs of `τ` at the interior points of `K`.
  obtain ⟨α, hα⟩ : ∃ α : ↑((TopPair.ofSubset (X := TopCat.of C)
      (Kᶜ ∪ (f'.halfSpaceModelWithCorners hf').boundary C)).singularHomology
        (ModuleCat.of k k) (finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) + 1)),
      ∀ (y : (f'.halfSpaceModelWithCorners hf').interior C) (hyV : y.val ∈ V)
        (hyP : y.val ∉ Kᶜ ∪ (f'.halfSpaceModelWithCorners hf').boundary C),
        ((orientationSheaf k C (f'.halfSpaceModelWithCorners hf')).presheaf.germ V y.val hyV ≫
          (orientationSheafStalkIsoOfMemInterior k C _ y).hom ≫
          eqToHom (congrArg (localHomology (ModuleCat.of k k) ({y.val} : Set C)) hn')) τ =
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (𝟙 (TopCat.of C)) (subset_compl_singleton_iff.2 hyP))
          (ModuleCat.of k k) _ α := by
    let := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf' hn' C
    rw [← ContinuousLinearMap.boundary_euclideanHalfSpaceChartedSpace hf' hn' C]
    exact exists_singularHomology_eq_germ_orientationSheaf k hn'
      (ContinuousLinearMap.interiorOpens_euclideanHalfSpaceChartedSpace hf' hn' C).symm τ hK
      (fun y hy ↦ (hKW hy).2)
  -- So `α` reads the slice image of `t` at the interior points of `K`.
  have hαt : ∀ (y : C) (hyK : y ∈ K) (hyC : y ∈ (f'.halfSpaceModelWithCorners hf').interior C)
      (hyU : (y : T) ∈ U),
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of C))
          (subset_compl_singleton_iff.2
            (show y ∉ Kᶜ ∪ (f'.halfSpaceModelWithCorners hf').boundary C from
              (f'.halfSpaceModelWithCorners hf').notMem_compl_union_boundary_of_mem_interior
                hyK hyC)))
          (ModuleCat.of k k) _ α =
        ((orientationSheafStalkIsoOfMemInterior k C (f'.halfSpaceModelWithCorners hf')
            ⟨y, hyC⟩).hom ≫
          eqToHom (congrArg (localHomology (ModuleCat.of k k) ({y} : Set C)) hn'))
          (Module.Invertible.linearMapEquivOfEquivTensor
            (h.orientationSheafStalkEquiv k y ((h.mem_interior_iff y).1 hyC) hyC)
            (t ≫ (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.germ U
              (y : T) hyU).hom) := by
    intro y hyK hyC hyU
    have hyV : y ∈ V := Opens.mem_map.2 hyU
    rw [← hα ⟨y, hyC⟩ hyV
      ((f'.halfSpaceModelWithCorners hf').notMem_compl_union_boundary_of_mem_interior hyK hyC),
      ConcreteCategory.comp_apply,
      ← TopCat.Presheaf.stalkFunctor_map_germ_apply _ y hyV (h.sliceOrientationSheafIso k).hom.hom
        σ, h.stalkFunctor_map_sliceOrientationSheafIso_hom k ⟨y, hyC⟩,
      TopCat.Sheaf.stalkCompIso_hom_germ_ihomPullbackSection_comp_stalkPullbackIso_inv]
    -- `rfl`: the image of `y` under `TopCat.ofHom (ContinuousMap.subtypeVal C)` is `↑y`, and
    -- `⟨↑y, _⟩` is `y`, only by unfolding
    rfl
  -- Transport along the degree `dim E' = dim ker f' + 1`.
  have hdeg : ∀ {d d' : ℕ} (hd : d = d') (A : ℕ → ModuleCat.{w} k) (a : A d),
      eqToHom (congrArg A hd.symm) (eqToHom (congrArg A hd) a) = a := by
    rintro _ _ rfl _ _
    rfl
  have hgen : ∀ {d d' : ℕ} (hd : d = d') (A B : ℕ → ModuleCat.{w} k) (g : ∀ d, A d ⟶ B d)
      (a : A d), g d' (eqToHom (congrArg A hd) a) = eqToHom (congrArg B hd) (g d a) := by
    rintro _ _ rfl _ _ _ _
    rfl
  -- The class `α` in the degree `dim E'`, and a boundary class `γ` of it.
  set α' := (eqToHom (congrArg (fun d ↦ (TopPair.ofSubset (X := TopCat.of C)
    (Kᶜ ∪ (f'.halfSpaceModelWithCorners hf').boundary C)).singularHomology
      (ModuleCat.of k k) d) hn'.symm)) α
  obtain ⟨γ, hγ⟩ := hγex k (ModuleCat.of k k) hq α'
  have hαt' : ∀ (y : C) (hyK : y ∈ K) (hyC : y ∈ (f'.halfSpaceModelWithCorners hf').interior C)
      (hyU : (y : T) ∈ U),
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of C))
          (subset_compl_singleton_iff.2
            (show y ∉ Kᶜ ∪ (f'.halfSpaceModelWithCorners hf').boundary C from
              (f'.halfSpaceModelWithCorners hf').notMem_compl_union_boundary_of_mem_interior
                hyK hyC)))
          (ModuleCat.of k k) (finrank ℝ E') α' =
        (orientationSheafStalkIsoOfMemInterior k C (f'.halfSpaceModelWithCorners hf')
            ⟨y, hyC⟩).hom
          (Module.Invertible.linearMapEquivOfEquivTensor
            (h.orientationSheafStalkEquiv k y ((h.mem_interior_iff y).1 hyC) hyC)
            (t ≫ (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.germ U
              (y : T) hyU).hom) := by
    intro y hyK hyC hyU
    rw [hgen hn'.symm _ _ (fun d ↦ TopPair.singularHomologyMap (TopPair.ofSubsetMap
      (𝟙 (TopCat.of C)) (subset_compl_singleton_iff.2
        (show y ∉ Kᶜ ∪ (f'.halfSpaceModelWithCorners hf').boundary C from
          (f'.halfSpaceModelWithCorners hf').notMem_compl_union_boundary_of_mem_interior
            hyK hyC))) (ModuleCat.of k k) d), hαt y hyK hyC hyU, ConcreteCategory.comp_apply]
    -- `localHomology R {y} d` is the homology of the pair `(C, C ∖ {y})` by definition
    exact hdeg hn' (localHomology (ModuleCat.of k k) ({y} : Set C)) _
  have hγ' : TopPair.singularHomologyMap (TopTriple.ofSubsetInnerPairMap
        (subset_union_left (s := Kᶜ) (t := (f'.halfSpaceModelWithCorners hf').boundary C))
        (TopCat.ofHom (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))
        (fun y ↦ mem_union_right _ y.property)
        (union_empty _).subset)
        (ModuleCat.of k k) _ γ =
      (TopTriple.singularHomologyδOfSubset (ModuleCat.of k k) (X := TopCat.of C)
        (subset_union_left (s := Kᶜ) (t := (f'.halfSpaceModelWithCorners hf').boundary C))
        (finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) + 1)
        (finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)))) α := by
    refine hγ.trans ?_
    have hδ : ∀ (d : ℕ) (hd : finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) + 1 = d),
        TopTriple.singularHomologyδOfSubset (ModuleCat.of k k) (X := TopCat.of C)
          (subset_union_left (s := Kᶜ) (t := (f'.halfSpaceModelWithCorners hf').boundary C))
          d _ hd ((eqToHom (congrArg (fun d ↦ (TopPair.ofSubset (X := TopCat.of C)
            (Kᶜ ∪ (f'.halfSpaceModelWithCorners hf').boundary C)).singularHomology
              (ModuleCat.of k k) d) hd)) α) =
        TopTriple.singularHomologyδOfSubset (ModuleCat.of k k) (X := TopCat.of C)
          (subset_union_left (s := Kᶜ) (t := (f'.halfSpaceModelWithCorners hf').boundary C))
          _ _ rfl α := by
      rintro _ rfl
      rfl
    exact hδ _ hq
  have hL :=
    orientationSheafStalkLocalHomologyIso_hom_sliceOrientationSheafIso_orientationSheafBoundaryMap
      k hf' hn' h (h.boundarySliceHomeomorph x) hzU t s ht.symm hKz α hαt γ hγ'
  open IsNormalSliceChart in
  have hR :=
    orientationSheafStalkLocalHomologyIso_hom_boundarySliceOrientationSheafMap_eq_neg_one_pow_smul
    k h he hn hb hr hK hDK x hKz hKU hxU t s (by
      have h1 := congrArg (fun φ ↦ φ ≫ (orientationSheaf k T
        (f.halfSpaceModelWithCorners hf)).presheaf.stalkSpecializes (specializes_of_eq hxz.symm)) ht
      simp only [Category.assoc, TopCat.Presheaf.germ_stalkSpecializes] at h1
      exact h1.symm) α' hαt' γ hγ
  -- Compare the two readings in the local homology of `∂C` at `z`.
  refine (ConcreteCategory.bijective_of_isIso
    ((TopCat.Presheaf.stalkPushforwardIso
        (f := TopCat.ofHom
          (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))
        Topology.IsInducing.subtypeVal
        (orientationSheaf k ((f'.halfSpaceModelWithCorners hf').boundary C)
          𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))).presheaf (h.boundarySliceHomeomorph x)).hom ≫
      (orientationSheafStalkLocalHomologyIso k ((f'.halfSpaceModelWithCorners hf').boundary C)
        (E := LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) (h.boundarySliceHomeomorph x)).hom)).1 ?_
  simp only [eqToHom_refl, Category.comp_id] at hL
  refine ((ConcreteCategory.comp_apply _ _ _).trans hL).trans ?_
  refine Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _).symm
  have hz : (((-1 : ℤ) ^ finrank ℝ F) • boundarySliceOrientationSheafMap k hf hn h hb).hom =
      ((-1 : ℤ) ^ finrank ℝ F) • (boundarySliceOrientationSheafMap k hf hn h hb).hom := by
    simpa using (sheafToPresheaf _ _).map_zsmul (f := boundarySliceOrientationSheafMap k hf hn h hb)
      (r := (-1 : ℤ) ^ finrank ℝ F)
  -- instance search does not find the additivity of the stalk functor here, so name it
  have := TopCat.instAdditivePresheafStalkFunctor (C := ModuleCat.{w} k)
    (X := TopCat.of C) ((TopCat.ofHom (ContinuousMap.subtypeVal
      ((f'.halfSpaceModelWithCorners hf').boundary C))) (h.boundarySliceHomeomorph x))
  have hz2 := (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
    ((TopCat.ofHom (ContinuousMap.subtypeVal
      ((f'.halfSpaceModelWithCorners hf').boundary C))) (h.boundarySliceHomeomorph x))).map_zsmul
    (f := (boundarySliceOrientationSheafMap k hf hn h hb).hom) (r := (-1 : ℤ) ^ finrank ℝ F)
  rw [hz, hz2]
  have hR' := congrArg (((-1 : ℤ) ^ finrank ℝ F) • ·) hR
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at hR'
  rw [← hR', ← map_zsmul]
  exact congrArg _ ((map_zsmul _ _ _).symm.trans
    (congrArg _ (LinearMap.congr_fun (ModuleCat.hom_zsmul _ _) s).symm))


/-- **The slice isomorphism commutes with the boundary maps up to `(-1) ^ dim F`.** Let `T` and
the slice `C` cut out by the normal coordinate `ν : T → F` be charted on half-spaces, with `T` of
dimension `n + 1` and `C` of dimension `n' + 1`, and let `hb` say that the restriction of `ν` to
`∂T` is a normal coordinate of the boundary slice. Then the slice isomorphism
`sliceOrientationSheafIso`, followed by the boundary map `orientationSheafBoundaryMap` of `C`, is
`(-1) ^ dim F` times `boundarySliceOrientationSheafMap`, the boundary map of `T` carried to
`∂C` through the slice isomorphism of the boundary slice. -/
theorem sliceOrientationSheafIso_hom_comp_orientationSheafBoundaryMap
    (hn : finrank ℝ E = n + 1) (hn' : finrank ℝ E' = n' + 1)
    (h : IsNormalCoordinate (f.halfSpaceModelWithCorners hf) (f'.halfSpaceModelWithCorners hf')
      ν C)
    (hb : IsNormalCoordinate 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
      𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
      (fun x : (f.halfSpaceModelWithCorners hf).boundary T ↦ ν x)
      {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}) :
    letI := h.chartedSpace
    (h.sliceOrientationSheafIso k).hom ≫ orientationSheafBoundaryMap k C hf' hn' =
      ((-1 : ℤ) ^ finrank ℝ F) • boundarySliceOrientationSheafMap k hf hn h hb := by
  let := h.chartedSpace
  let := hb.chartedSpace
  have hq : finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) + 1 = finrank ℝ E' :=
    Module.Dual.finrank_ker_add_one_of_ne_zero (fun h ↦ hf' (ContinuousLinearMap.coe_injective h))
  obtain rfl : n' = finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) := by omega
  refine TopCat.Sheaf.hom_ext_pushforward_of_stalkFunctor_map fun z ↦ ?_
  have : Nonempty C := ⟨z⟩
  obtain ⟨x, rfl⟩ := h.boundarySliceHomeomorph.surjective z
  set zC : C := (h.boundarySliceHomeomorph x : C)
  refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  -- A linear map `t` into sections over an open `U ∋ z` that gives the germ `s`.
  obtain ⟨U, -, hzU, t, ht⟩ := TopCat.Presheaf.exists_le_comp_germ_eq_of_finitePresentation
    (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf (x := (zC : T))
    ((TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
          (X := TopCat.of C) zC
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
              (orientationSheaf k T (f.halfSpaceModelWithCorners hf))).presheaf).hom s ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal C))
          (orientationSheaf k T (f.halfSpaceModelWithCorners hf)) zC).inv)
    (V := ⊤) trivial
  exact stalkFunctor_map_apply_eq_of_comp_germ_eq k hn hn' h hb x hzU t s ht

end IsNormalCoordinate

end SymplecticGeometry

end
