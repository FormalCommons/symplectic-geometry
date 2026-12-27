/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Boundary.LocalHomology
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Boundary.Cross.Section

/-!
# The boundary-slice map at a point of `∂C`, through a boundary class

Let `T` and the slice `C ⊆ T` cut out by a normal coordinate `ν : T → F` be charted on
half-spaces, let the restriction of `ν` to `∂T` be a normal coordinate of the boundary slice
`S = {x : ∂T | ↑x ∈ C}`, and let `φ : S ≃ₜ ∂C` be
`SymplecticGeometry.IsNormalCoordinate.boundarySliceHomeomorph`. Let `e` be a normal slice chart,
`Ψ = SymplecticGeometry.IsNormalSliceChart.productChartWithBoundary`, `r > 0`, and `K ⊆ C` a
compact neighbourhood of `φ x`, for a point `x : S`, with `closedBall 0 r ×ˢ K` in the source of
`Ψ`. Write `K' = Ψ '' (closedBall 0 r ×ˢ K)`, and let `t` be a linear map from `k ⊗ o_F` to the
sections of the orientation sheaf of `T` over an open `U ⊇ K'`.

Let `C` have dimension `n' + 1`. Suppose that a class `α ∈ H_(n'+1)(C, (C ∖ K) ∪ ∂C; k)`
restricts, at every interior point of `C` in `K`, to the slice image of `t` there, and that
`γ ∈ H_n'(∂C, ∂C ∖ K; k)` is related to `α` by the connecting map of the triple
`(C, (C ∖ K) ∪ ∂C, C ∖ K)`. Then the value of
`SymplecticGeometry.IsNormalCoordinate.boundarySliceOrientationSheafMap` at a germ `s` at `φ x`
given by `t`, read in the local homology `H_n'(∂C, ∂C ∖ φ x; k)`, is
`(-1) ^ dim F` times the restriction of `γ` to `φ x`
(`orientationSheafStalkLocalHomologyIso_hom_boundarySliceOrientationSheafMap_eq_neg_one_pow_smul`,
in the namespace `SymplecticGeometry.IsNormalSliceChart`).

The proof goes through the boundary map of `T`. For `u ∈ k ⊗ o_F`, the section `t u` has, at the
interior points of `K'`, the germs of the carried cross product of `u` and `α`
(`IsNormalSliceChart.germ_orientationSheaf_eq_productChartWithBoundaryCross`), and the sign
lemma `singularHomologyMap_ofSubsetInnerPairMap_productChartWithBoundaryCrossBoundary_tmul` (in
the same namespace) gives a boundary class for it, `(-1) ^ dim F` times the boundary companion
of `u ⊗ γ`. So
`SymplecticGeometry.orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset` reads the
germ at `x` of the boundary map of `T` applied to `t u` as that companion, and
`IsNormalSliceChart.orientationSheafStalkEquiv_eq_tmul_of_productChartWithBoundaryCrossBoundary`
gives its normal factor: `u` tensored with `(-1) ^ dim F` times the germ of the orientation sheaf
of `S` whose image under `φ` restricts `γ`. The element that
`Module.Invertible.linearMapEquivOfEquivTensor` attaches to the boundary map of `t` is therefore
that germ, and
`IsNormalCoordinate.orientationSheafStalkLocalHomologyIso_hom_boundarySliceOrientationSheafMap`
concludes.

## Main results

* `orientationSheafStalkLocalHomologyIso_hom_boundarySliceOrientationSheafMap_eq_neg_one_pow_smul`
  (in the namespace `SymplecticGeometry.IsNormalSliceChart`): the boundary-slice map at `φ x` is
  `(-1) ^ dim F` times the restriction of a boundary class `γ`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  and Section 4.1, Remark 4.4.1 (the normal factor written first).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology Metric TauCeti Module Manifold
  TopologicalSpace Opposite
open scoped TensorProduct

universe w

namespace SymplecticGeometry

namespace IsNormalSliceChart

variable {n n' : ℕ} (k : Type w) [CommRing k]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} {hf : f ≠ 0}
  {T : Type w} [TopologicalSpace T] [T2Space T] [ChartedSpace {x : E | 0 ≤ f x} T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {f' : StrongDual ℝ E'} {hf' : f' ≠ 0}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × {x : E' | 0 ≤ f' x})}
  (h : IsNormalCoordinate (f.halfSpaceModelWithCorners hf) (f'.halfSpaceModelWithCorners hf') ν C)
  (he : IsNormalSliceChart (f.halfSpaceModelWithCorners hf) (f'.halfSpaceModelWithCorners hf') ν
    C e) [Nonempty C]

/-- The step of
`orientationSheafStalkLocalHomologyIso_hom_boundarySliceOrientationSheafMap_eq_neg_one_pow_smul`
with the degree `d = dim E'` of `α` a variable, which the proof substitutes. -/
private theorem stalkLocalHomologyIso_boundarySliceOrientationSheafMap_of_degree
    {d : ℕ} (hd : finrank ℝ E' = d) (hd' : finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) + 1 = d)
    (hn : finrank ℝ E = n + 1)
    (hb : IsNormalCoordinate 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
      𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
      (fun x : (f.halfSpaceModelWithCorners hf).boundary T ↦ ν x)
      {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
    {r : ℝ} (hr : 0 < r) {K : Set C} (hK : IsCompact K)
    (hDK : closedBall (0 : F) r ×ˢ K ⊆ he.productChartWithBoundary.source)
    (x : {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
    (hKx : letI := h.chartedSpace; K ∈ 𝓝 (h.boundarySliceHomeomorph x : C))
    {U : Opens T} (hKU : he.productChartWithBoundary '' (closedBall 0 r ×ˢ K) ⊆ U)
    (hxU : ((x : (f.halfSpaceModelWithCorners hf).boundary T) : T) ∈ U)
    (t : ModuleCat.of k (k ⊗[ℤ] orientationModule F) ⟶
      (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.obj (op U))
    (s : letI := h.chartedSpace
      ↑(TopCat.Presheaf.stalk (X := TopCat.of C)
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
              (orientationSheaf k T (f.halfSpaceModelWithCorners hf)))).obj
        (h.boundarySliceHomeomorph x : C)))
    (hs : letI := h.chartedSpace
      (TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
          (X := TopCat.of C) (h.boundarySliceHomeomorph x : C)
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
              (orientationSheaf k T (f.halfSpaceModelWithCorners hf))).presheaf).hom s ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal C))
          (orientationSheaf k T (f.halfSpaceModelWithCorners hf))
          (h.boundarySliceHomeomorph x : C)).inv ≫
        (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.stalkSpecializes
          (specializes_of_eq (h.coe_coe_boundarySliceHomeomorph_apply x).symm) =
      t ≫ (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.germ U _ hxU)
    (α : letI := h.chartedSpace
      ↑((TopPair.ofSubset (X := TopCat.of C)
        (Kᶜ ∪ (f'.halfSpaceModelWithCorners hf').boundary C)).singularHomology
          (ModuleCat.of k k) d))
    (hα : letI := h.chartedSpace
      ∀ (y : C) (hyK : y ∈ K) (hyC : y ∈ (f'.halfSpaceModelWithCorners hf').interior C)
        (hyU : (y : T) ∈ U),
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of C))
            (subset_compl_singleton_iff.2
              (show y ∉ Kᶜ ∪ (f'.halfSpaceModelWithCorners hf').boundary C from
                (f'.halfSpaceModelWithCorners hf').notMem_compl_union_boundary_of_mem_interior
                  hyK hyC)))
            (ModuleCat.of k k) d α =
          ((orientationSheafStalkIsoOfMemInterior k C (f'.halfSpaceModelWithCorners hf')
              ⟨y, hyC⟩).hom ≫
            eqToHom (congrArg (localHomology (ModuleCat.of k k) ({y} : Set C)) hd))
            (Module.Invertible.linearMapEquivOfEquivTensor
              (h.orientationSheafStalkEquiv k y ((h.mem_interior_iff y).1 hyC) hyC)
              (t ≫ (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.germ U
                (y : T) hyU).hom))
    (γ : letI := h.chartedSpace
      ↑((TopPair.ofSubset (X := TopCat.of ((f'.halfSpaceModelWithCorners hf').boundary C))
        ((((↑) : (f'.halfSpaceModelWithCorners hf').boundary C → C) ⁻¹' K)ᶜ ∪ ∅)).singularHomology
          (ModuleCat.of k k) (finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)))))
    (hγ : letI := h.chartedSpace
      TopPair.singularHomologyMap (TopTriple.ofSubsetInnerPairMap
        (subset_union_left (s := Kᶜ) (t := (f'.halfSpaceModelWithCorners hf').boundary C))
        (TopCat.ofHom (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))
        (fun y ↦ mem_union_right _ y.property)
        (union_empty _).subset)
        (ModuleCat.of k k) (finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))) γ =
      TopTriple.singularHomologyδOfSubset (ModuleCat.of k k) (X := TopCat.of C)
        (subset_union_left (s := Kᶜ) (t := (f'.halfSpaceModelWithCorners hf').boundary C))
        d (finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))) hd' α) :
    letI := h.chartedSpace
    letI := hb.chartedSpace
    (orientationSheafStalkLocalHomologyIso k ((f'.halfSpaceModelWithCorners hf').boundary C)
        (E := LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) (h.boundarySliceHomeomorph x)).hom
      ((TopCat.Presheaf.stalkPushforwardIso
          (f := TopCat.ofHom
            (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))
          Topology.IsInducing.subtypeVal
          (orientationSheaf k ((f'.halfSpaceModelWithCorners hf').boundary C)
            𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))).presheaf (h.boundarySliceHomeomorph x)).hom
        ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C)
            (h.boundarySliceHomeomorph x : C)).map
          (IsNormalCoordinate.boundarySliceOrientationSheafMap k hf hn h hb).hom s)) =
      ((-1 : ℤ) ^ finrank ℝ F) • TopPair.singularHomologyMap (TopPair.ofSubsetMap
          (𝟙 (TopCat.of ((f'.halfSpaceModelWithCorners hf').boundary C)))
          (subset_compl_singleton_iff.2
            (show h.boundarySliceHomeomorph x ∉
                (((↑) : (f'.halfSpaceModelWithCorners hf').boundary C → C) ⁻¹' K)ᶜ ∪ ∅ from
              notMem_compl_union (mem_of_mem_nhds hKx :
                (h.boundarySliceHomeomorph x : C) ∈ K) (notMem_empty _))))
          (ModuleCat.of k k) (finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))) γ := by
  subst hd
  simp only [eqToHom_refl, Category.comp_id] at hα
  let := h.chartedSpace
  let := hb.chartedSpace
  have : Nonempty {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C} := ⟨x⟩
  have : Nonempty ((f.halfSpaceModelWithCorners hf).boundary T) := ⟨x⟩
  set K' := he.productChartWithBoundary '' (closedBall 0 r ×ˢ K)
  have hxK : (h.boundarySliceHomeomorph x : C) ∈ K := mem_of_mem_nhds hKx
  have hxe : ((h.boundarySliceHomeomorph x : C) : T) ∈ e.source :=
    he.coe_mem_source_of_prod_subset hDK (mem_closedBall_self hr.le) hxK
  have hK'x : K' ∈ 𝓝 ((x : (f.halfSpaceModelWithCorners hf).boundary T) : T) := by
    have := he.image_mem_nhds_productChartWithBoundary hxe (closedBall_mem_nhds 0 hr) hKx
    rwa [h.coe_coe_boundarySliceHomeomorph_apply] at this
  -- The degrees: `dim ker f = n`, `dim F + dim E' = n + 1` and `dim F + dim ker f' = n`.
  have hq : finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) + 1 = finrank ℝ E' :=
    Module.Dual.finrank_ker_add_one_of_ne_zero (fun h ↦ hf' (ContinuousLinearMap.coe_injective h))
  have hpq : finrank ℝ F + finrank ℝ E' = n + 1 := (he.finrank_eq_add hxe).symm.trans hn
  have hpq' : finrank ℝ F + finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) = n := by omega
  obtain rfl : finrank ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ)) = n :=
    Module.Dual.finrank_ker_eq_of_ne_zero (fun h ↦ hf (ContinuousLinearMap.coe_injective h)) hn
  set p := finrank ℝ F
  -- The germ `g` of the orientation sheaf of `S` at `x` whose image under `φ` restricts `γ`.
  have hxφ : (h.boundarySliceHomeomorph : _ → _) ⁻¹' {h.boundarySliceHomeomorph x} ⊆ {x} :=
    fun _ hy ↦ h.boundarySliceHomeomorph.injective hy
  have hφx : (h.boundarySliceHomeomorph.symm : _ → _) ⁻¹' {x} ⊆ {h.boundarySliceHomeomorph x} :=
    fun _ hy ↦ h.boundarySliceHomeomorph.symm_apply_eq.1 hy
  set γx := TopPair.singularHomologyMap (TopPair.ofSubsetMap
    (𝟙 (TopCat.of ((f'.halfSpaceModelWithCorners hf').boundary C)))
    (subset_compl_singleton_iff.2
      (show h.boundarySliceHomeomorph x ∉
          (((↑) : (f'.halfSpaceModelWithCorners hf').boundary C → C) ⁻¹' K)ᶜ ∪ ∅ from
        notMem_compl_union hxK (notMem_empty _))))
    (ModuleCat.of k k) (finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))) γ
  set g := (orientationSheafStalkLocalHomologyIso k
    {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}
    (E := LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) x).inv
      (localHomologyMap (ModuleCat.of k k) h.boundarySliceHomeomorph.symm.toContinuousMap hφx _ γx)
  have hγg : γx = localHomologyMap (ModuleCat.of k k) h.boundarySliceHomeomorph.toContinuousMap
      hxφ _ ((orientationSheafStalkLocalHomologyIso k
        {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}
        (E := LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) x).hom g) := by
    rw [Iso.inv_hom_id_apply]
    exact ((ConcreteCategory.congr_hom (localHomologyMap_comp_localHomologyMap_symm
      (ModuleCat.of k k) h.boundarySliceHomeomorph.symm hφx hxφ _) γx).trans
        (ModuleCat.id_apply _ _)).symm
  -- For each `u`, the normal factor of the germ at `x` of the boundary map of `t u`.
  have key (u : k ⊗[ℤ] orientationModule F) :
      hb.orientationSheafStalkEquiv k x (by simp [ModelWithCorners.interior_eq_univ])
        (by simp [ModelWithCorners.interior_eq_univ])
        ((t ≫ (orientationSheafBoundaryMap k T hf hn).hom.app (op U) ≫
          (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
            𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.germ
            ((Opens.map (TopCat.ofHom
              (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary T)))).obj U)
            x hxU) u) = u ⊗ₜ (((-1 : ℤ) ^ p) • g) := by
    set a := baseChangeOrientationModuleLocalHomologyEquiv k F u
    -- The boundary class of the carried cross product of `a` and `α`.
    have hsign :=
      singularHomologyMap_ofSubsetInnerPairMap_productChartWithBoundaryCrossBoundary_tmul k h he
        hr.le hK hDK hpq hq hpq' a α γ hγ
    have hβ := congrArg (((-1 : ℤ) ^ p) • ·) hsign
    simp only [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at hβ
    rw [← map_zsmul] at hβ
    have hG := orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset k T hf hn (t u)
      (subset_union_left (s := K'ᶜ) (t := (f.halfSpaceModelWithCorners hf).boundary T))
      (productChartWithBoundaryCross k h he hr.le hK hDK p (finrank ℝ E') _ hpq (a ⊗ₜ α))
      (B' := (((↑) : (f.halfSpaceModelWithCorners hf).boundary T → T) ⁻¹' K')ᶜ ∪ ∅) _
      subset_union_right (union_empty _).subset hβ
      (fun y hyU hyP ↦ germ_orientationSheaf_eq_productChartWithBoundaryCross k h he hn hpq hr.le
        hK hDK hKU t u α hα y hyU hyP) x hxU
      (notMem_compl_union (mem_of_mem_nhds hK'x :
        ((x : (f.halfSpaceModelWithCorners hf).boundary T) : T) ∈ K') (notMem_empty _))
      (Filter.mem_of_superset hK'x fun y hy hyP ↦ hyP.elim (absurd hy) id)
      (Filter.mem_of_superset hK'x fun y hy hyQ ↦ absurd hy hyQ)
    refine orientationSheafStalkEquiv_eq_tmul_of_productChartWithBoundaryCrossBoundary k h he hb
      hr.le hK hDK x hxK u (((-1 : ℤ) ^ p) • γ) (((-1 : ℤ) ^ p) • g) ?_ _ ?_
    · rw [map_zsmul, map_zsmul, map_zsmul, ← hγg]
    · have hmor := germ_orientationSheafStalkLocalHomologyIso_hom k
        ((f.halfSpaceModelWithCorners hf).boundary T) (E := LinearMap.ker (f : E →ₗ[ℝ] ℝ)) x
        ((Opens.map (TopCat.ofHom
          (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary T)))).obj U)
        (Opens.mem_map.2 hxU)
      simp only [eqToHom_refl, Category.comp_id] at hG
      refine (ConcreteCategory.comp_apply _ _ _).symm.trans ?_
      rw [Category.assoc]
      refine (ConcreteCategory.congr_hom
        (whisker_eq t ((Category.assoc _ _ _).trans (whisker_eq _ hmor))) u).trans ?_
      rw [ConcreteCategory.comp_apply t]
      refine hG.trans ?_
      rw [ConcreteCategory.comp_apply, TensorProduct.tmul_smul, map_zsmul, map_zsmul, map_zsmul]
  -- So the element attached to the boundary map of `t` is `(-1) ^ p • g`.
  have hlin : Module.Invertible.linearMapEquivOfEquivTensor
      (hb.orientationSheafStalkEquiv k x (by rw [ModelWithCorners.interior_eq_univ]; trivial)
        (by rw [ModelWithCorners.interior_eq_univ]; trivial))
      (t ≫ (orientationSheafBoundaryMap k T hf hn).hom.app (op U) ≫
        (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
          𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.germ
          ((Opens.map (TopCat.ofHom
            (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary T)))).obj U)
          x hxU).hom = ((-1 : ℤ) ^ p) • g := by
    rw [eq_comm, ← LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun u ↦ ?_
    rw [Module.Invertible.linearMapEquivOfEquivTensor_symm_apply, LinearEquiv.symm_apply_eq]
    exact (key u).symm
  rw [IsNormalCoordinate.orientationSheafStalkLocalHomologyIso_hom_boundarySliceOrientationSheafMap
    k hf hn h hb x s U hxU t hs, hlin, map_zsmul, map_zsmul, ← hγg]

/-- **The boundary-slice map at a point of `∂C`, through a boundary class.** Let `T` and the slice
`C` be charted on half-spaces, with `C` of dimension `n' + 1`, `hb` say that the restriction of
`ν` to `∂T` is a normal coordinate of the boundary slice `S`,
`φ = IsNormalCoordinate.boundarySliceHomeomorph` and `Ψ = productChartWithBoundary`. Let `x ∈ S`,
let `r > 0` and let `K` be a compact neighbourhood of `φ x` in `C` with `closedBall 0 r ×ˢ K` in
the source of `Ψ`, and let `U` be an open of `T` containing `K' = Ψ '' (closedBall 0 r ×ˢ K)`,
and so `x`. Let `t : k ⊗ o_F → (orientationSheaf k T I)(U)` be linear and `s` the germ at `φ x`
that it gives, as in
`IsNormalCoordinate.orientationSheafStalkLocalHomologyIso_hom_boundarySliceOrientationSheafMap`.
Let `α ∈ H_(n'+1)(C, (C ∖ K) ∪ ∂C; k)` restrict, at every point of `K` in the manifold interior
of `C`, to the class of the slice image of `t` there (as in
`germ_orientationSheaf_eq_productChartWithBoundaryCross`, with the degree `dim E'` read as
`n' + 1`), and let `γ ∈ H_n'(∂C, ∂C ∖ K; k)` be sent by the inclusion of `∂C` to the image of `α`
in `H_n'((C ∖ K) ∪ ∂C, C ∖ K; k)` under the connecting map of the triple
`(C, (C ∖ K) ∪ ∂C, C ∖ K)`. Then the stalk map at `φ x` of
`IsNormalCoordinate.boundarySliceOrientationSheafMap`, followed by
`TopCat.Presheaf.stalkPushforwardIso` along `∂C → C` and `orientationSheafStalkLocalHomologyIso`
of `∂C`, with the degree `dim ker f'` read as `n'`, sends `s` to `(-1) ^ dim F` times the
restriction of `γ` to `φ x`.

The degrees are those of the lemma of the same shape for the slice isomorphism followed by the
boundary map of `C` (in the namespace `IsNormalCoordinate`), so that the same `α` and `γ` serve
both. -/
theorem
    orientationSheafStalkLocalHomologyIso_hom_boundarySliceOrientationSheafMap_eq_neg_one_pow_smul
    (hn : finrank ℝ E = n + 1) (hn' : finrank ℝ E' = n' + 1)
    (hb : IsNormalCoordinate 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
      𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
      (fun x : (f.halfSpaceModelWithCorners hf).boundary T ↦ ν x)
      {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
    {r : ℝ} (hr : 0 < r) {K : Set C} (hK : IsCompact K)
    (hDK : closedBall (0 : F) r ×ˢ K ⊆ he.productChartWithBoundary.source)
    (x : {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
    (hKx : letI := h.chartedSpace; K ∈ 𝓝 (h.boundarySliceHomeomorph x : C))
    {U : Opens T} (hKU : he.productChartWithBoundary '' (closedBall 0 r ×ˢ K) ⊆ U)
    (hxU : ((x : (f.halfSpaceModelWithCorners hf).boundary T) : T) ∈ U)
    (t : ModuleCat.of k (k ⊗[ℤ] orientationModule F) ⟶
      (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.obj (op U))
    (s : letI := h.chartedSpace
      ↑(TopCat.Presheaf.stalk (X := TopCat.of C)
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
              (orientationSheaf k T (f.halfSpaceModelWithCorners hf)))).obj
        (h.boundarySliceHomeomorph x : C)))
    (hs : letI := h.chartedSpace
      (TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
          (X := TopCat.of C) (h.boundarySliceHomeomorph x : C)
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
              (orientationSheaf k T (f.halfSpaceModelWithCorners hf))).presheaf).hom s ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal C))
          (orientationSheaf k T (f.halfSpaceModelWithCorners hf))
          (h.boundarySliceHomeomorph x : C)).inv ≫
        (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.stalkSpecializes
          (specializes_of_eq (h.coe_coe_boundarySliceHomeomorph_apply x).symm) =
      t ≫ (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.germ U _ hxU)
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
                (f'.halfSpaceModelWithCorners hf').notMem_compl_union_boundary_of_mem_interior
                  hyK hyC)))
            (ModuleCat.of k k) (n' + 1) α =
          ((orientationSheafStalkIsoOfMemInterior k C (f'.halfSpaceModelWithCorners hf')
              ⟨y, hyC⟩).hom ≫
            eqToHom (congrArg (localHomology (ModuleCat.of k k) ({y} : Set C)) hn'))
            (Module.Invertible.linearMapEquivOfEquivTensor
              (h.orientationSheafStalkEquiv k y ((h.mem_interior_iff y).1 hyC) hyC)
              (t ≫ (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.germ U
                (y : T) hyU).hom))
    (γ : letI := h.chartedSpace
      ↑((TopPair.ofSubset (X := TopCat.of ((f'.halfSpaceModelWithCorners hf').boundary C))
        ((((↑) : (f'.halfSpaceModelWithCorners hf').boundary C → C) ⁻¹' K)ᶜ ∪ ∅)).singularHomology
          (ModuleCat.of k k) n'))
    (hγ : letI := h.chartedSpace
      TopPair.singularHomologyMap (TopTriple.ofSubsetInnerPairMap
        (subset_union_left (s := Kᶜ) (t := (f'.halfSpaceModelWithCorners hf').boundary C))
        (TopCat.ofHom (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))
        (fun y ↦ mem_union_right _ y.property)
        (union_empty _).subset)
        (ModuleCat.of k k) n' γ =
      (TopTriple.singularHomologyδOfSubset (ModuleCat.of k k) (X := TopCat.of C)
        (subset_union_left (s := Kᶜ) (t := (f'.halfSpaceModelWithCorners hf').boundary C))
        (n' + 1) n') α) :
    letI := h.chartedSpace
    letI := hb.chartedSpace
    ((orientationSheafStalkLocalHomologyIso k ((f'.halfSpaceModelWithCorners hf').boundary C)
        (E := LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) (h.boundarySliceHomeomorph x)).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) {h.boundarySliceHomeomorph x})
        (Module.Dual.finrank_ker_eq_of_ne_zero
          (fun h ↦ hf' (ContinuousLinearMap.coe_injective h)) hn')))
      ((TopCat.Presheaf.stalkPushforwardIso
          (f := TopCat.ofHom
            (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))
          Topology.IsInducing.subtypeVal
          (orientationSheaf k ((f'.halfSpaceModelWithCorners hf').boundary C)
            𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))).presheaf (h.boundarySliceHomeomorph x)).hom
        ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C)
            (h.boundarySliceHomeomorph x : C)).map
          (IsNormalCoordinate.boundarySliceOrientationSheafMap k hf hn h hb).hom s)) =
      ((-1 : ℤ) ^ finrank ℝ F) • TopPair.singularHomologyMap (TopPair.ofSubsetMap
          (𝟙 (TopCat.of ((f'.halfSpaceModelWithCorners hf').boundary C)))
          (subset_compl_singleton_iff.2
            (show h.boundarySliceHomeomorph x ∉
                (((↑) : (f'.halfSpaceModelWithCorners hf').boundary C → C) ⁻¹' K)ᶜ ∪ ∅ from
              notMem_compl_union (mem_of_mem_nhds hKx :
                (h.boundarySliceHomeomorph x : C) ∈ K) (notMem_empty _))))
          (ModuleCat.of k k) n' γ := by
  obtain rfl : n' = finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) :=
    (Module.Dual.finrank_ker_eq_of_ne_zero
      (fun h ↦ hf' (ContinuousLinearMap.coe_injective h)) hn').symm
  simp only [eqToHom_refl, Category.comp_id]
  exact stalkLocalHomologyIso_boundarySliceOrientationSheafMap_of_degree k h he hn' rfl hn hb hr
    hK hDK x hKx hKU hxU t s hs α hα γ hγ

end IsNormalSliceChart

end SymplecticGeometry

end
