/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Boundary.Cross.Stalk
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.RelativeClass
import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart

/-!
# A section is the carried cross product of its slice image on the whole normal ball

Let `T` be charted on the half-space `{x | 0 ≤ f x}` of a nonzero functional `f` on a space of
dimension `n + 1`, let `e` be a normal slice chart of the slice `C ⊆ T` cut out by a
normal coordinate `ν : T → F`, and let
`Ψ = SymplecticGeometry.IsNormalSliceChart.productChartWithBoundary`.
Take `r ≥ 0` and a compact `K ⊆ C` with `closedBall 0 r ×ˢ K` in the source of `Ψ`, and let
`K' = Ψ '' (closedBall 0 r ×ˢ K)`. For an open `U ⊇ K'` of `T`, a linear map
`t : k ⊗ o_F → (orientationSheaf k T I)(U)` and `u ∈ k ⊗ o_F`, suppose that a class `α` of
`H_q(C, (C ∖ K) ∪ ∂C; k)` restricts, at every interior point of `C` in `K`, to the class of the
slice image of `t` there. Then at every point of `K'` in the manifold interior of `T`, the class of
the germ of `t u` is the restriction of the carried cross product
`SymplecticGeometry.IsNormalSliceChart.productChartWithBoundaryCross` of `u` and `α`
(`IsNormalSliceChart.germ_orientationSheaf_eq_productChartWithBoundaryCross`). The statement has
the form of the hypothesis `hs` of
`SymplecticGeometry.orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset`, with
`P = (T ∖ K') ∪ ∂T`.

A point of `K'` in the interior of `T` is `Ψ (v, y)` with `y ∈ K` in the interior of `C`. At the
point `Ψ (0, y) = y` of the slice, the claim is
`IsNormalSliceChart.orientationSheafStalkIsoOfMemInterior_germ_eq_productChartWithBoundaryCross`.
It spreads along the normal ball `Ψ '' (closedBall 0 r ×ˢ {y})` by
`SymplecticGeometry.germ_orientationSheaf_eq_of_starConvex_symm_image`: that set is the image of
the convex set `closedBall 0 r ×ˢ {ψ y}` under the inverse of the chart `Ψ⁻¹` followed by
`id × ψ`, where `ψ`, the chart of `C` at `y` followed by `ModelWithCorners.interiorChart`, takes
values in the model vector space.

## Main results

* `germ_orientationSheaf_eq_productChartWithBoundaryCross` (in the namespace
  `SymplecticGeometry.IsNormalSliceChart`): at the interior points of `K'`, the germs of a section
  are the restrictions of the carried cross product of its slice image.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  and Section 4.1.
-/

public section

noncomputable section

open CategoryTheory Opposite Set Topology Metric TauCeti Module Manifold
open scoped TensorProduct

universe w

namespace SymplecticGeometry

namespace IsNormalSliceChart

variable {n : ℕ} (k : Type w) [CommRing k]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} {hf : f ≠ 0}
  {T : Type w} [TopologicalSpace T] [T2Space T] [ChartedSpace {x : E | 0 ≤ f x} T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × H')}
  (h : IsNormalCoordinate (f.halfSpaceModelWithCorners hf) I' ν C)
  (he : IsNormalSliceChart (f.halfSpaceModelWithCorners hf) I' ν C e) [Nonempty C]

/-- **A section is the carried cross product of its slice image, on a normal ball.** Let `T` be
charted on the half-space of a nonzero functional `f` on a space `E` of dimension `n + 1`, and let
`Ψ = productChartWithBoundary`. In the setting of `productChartWithBoundaryCross`, in the degrees
`dim F`, `dim E'` and `n + 1`, let `K' = Ψ '' (closedBall 0 r ×ˢ K)` lie in the open `U` of `T`, let
`t : k ⊗ o_F → (orientationSheaf k T I)(U)` be a linear map and `u ∈ k ⊗ o_F`. Suppose that at every
point `y ∈ K` of the manifold interior of the slice, the class
`α ∈ H_(dim E')(C, (C ∖ K) ∪ ∂C; k)` restricts to the class of the slice image of `t` at `y`: the
germ of the orientation sheaf of `C` that `Module.Invertible.linearMapEquivOfEquivTensor`, through
the normal factor `IsNormalCoordinate.orientationSheafStalkEquiv` at `y`, attaches to `t` followed
by the germ at `y`. Then at every point `x` of the manifold interior of `T` in `K'`, the germ of
`t u` at `x`, read in `H_(n+1)(T, T ∖ {x}; k)` through `orientationSheafStalkIsoOfMemInterior`, is
the restriction to `x` of the image of `u ⊗ α` under `productChartWithBoundaryCross`, with `u` read
as a class at the origin of `F` (`TauCeti.baseChangeOrientationModuleLocalHomologyEquiv`). -/
theorem germ_orientationSheaf_eq_productChartWithBoundaryCross
    (hn : finrank ℝ E = n + 1) (hpq : finrank ℝ F + finrank ℝ E' = n + 1)
    {r : ℝ} (hr : 0 ≤ r) {K : Set C} (hK : IsCompact K)
    (hDK : closedBall (0 : F) r ×ˢ K ⊆ he.productChartWithBoundary.source)
    {U : TopologicalSpace.Opens T}
    (hKU : he.productChartWithBoundary '' (closedBall 0 r ×ˢ K) ⊆ U)
    (t : ModuleCat.of k (k ⊗[ℤ] orientationModule F) ⟶
      (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.obj (op U))
    (u : k ⊗[ℤ] orientationModule F)
    (α : letI := h.chartedSpace
      ↑((TopPair.ofSubset (X := TopCat.of C) (Kᶜ ∪ I'.boundary C)).singularHomology
        (ModuleCat.of k k) (finrank ℝ E')))
    (hα : letI := h.chartedSpace
      ∀ (y : C) (hyK : y ∈ K) (hyC : y ∈ I'.interior C) (hyU : (y : T) ∈ U),
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of C))
            (subset_compl_singleton_iff.2
              (show y ∉ Kᶜ ∪ I'.boundary C from fun hy' ↦ ((mem_union _ _ _).1 hy').elim (· hyK)
                (disjoint_left.1 I'.disjoint_interior_boundary hyC))))
            (ModuleCat.of k k) (finrank ℝ E') α =
          (orientationSheafStalkIsoOfMemInterior k C I' ⟨y, hyC⟩).hom
            (Module.Invertible.linearMapEquivOfEquivTensor
              (h.orientationSheafStalkEquiv k y ((h.mem_interior_iff y).1 hyC) hyC)
              (t ≫ (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.germ U
                (y : T) hyU).hom))
    (x : (f.halfSpaceModelWithCorners hf).interior T) (hxU : x.val ∈ U)
    (hxP : x.val ∉ (he.productChartWithBoundary '' (closedBall 0 r ×ˢ K))ᶜ ∪
      (f.halfSpaceModelWithCorners hf).boundary T) :
    letI := h.chartedSpace
    ((orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.germ U x.val hxU ≫
        (orientationSheafStalkIsoOfMemInterior k T _ x).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set T)) hn)) (t u) =
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 (TopCat.of T)) (subset_compl_singleton_iff.2 hxP))
        (ModuleCat.of k k) (n + 1)
        (productChartWithBoundaryCross k h he hr hK hDK (finrank ℝ F) (finrank ℝ E') (n + 1) hpq
          (baseChangeOrientationModuleLocalHomologyEquiv k F u ⊗ₜ α)) := by
  let := h.chartedSpace
  set Ψ := he.productChartWithBoundary
  set K' := Ψ '' (closedBall 0 r ×ˢ K)
  -- The point `x` is `Ψ (v, y)` with `y ∈ K` an interior point of the slice.
  obtain ⟨⟨v, y⟩, ⟨hv, hyK⟩, hxv⟩ : x.val ∈ K' := by
    by_contra hc
    exact hxP (Or.inl hc)
  have hyT : (y : T) ∈ (f.halfSpaceModelWithCorners hf).interior T :=
    (he.productChartWithBoundary_mem_interior_iff (hDK ⟨hv, hyK⟩)).1 (hxv ▸ x.property)
  have hyC : y ∈ I'.interior C := (h.mem_interior_iff y).2 hyT
  have hye : (y : T) ∈ e.source := he.coe_mem_source_of_prod_subset hDK (mem_closedBall_self hr) hyK
  have h0y : ((0 : F), y) ∈ Ψ.source := hDK ⟨mem_closedBall_self hr, hyK⟩
  have hΨ0 : Ψ (0, y) = y := he.productChartWithBoundary_apply_zero hye
  -- A chart of `T` with values in `F × E'` in which the normal ball over `y` is convex.
  set ψ : OpenPartialHomeomorph C E' := (chartAt H' y).trans I'.interiorChart
  have hyψ : y ∈ ψ.source := by
    simp only [ψ, OpenPartialHomeomorph.trans_source, ModelWithCorners.interiorChart_source,
      mem_inter_iff, mem_preimage]
    exact ⟨mem_chart_source H' y, hyC⟩
  set φ : OpenPartialHomeomorph T (F × E') :=
    Ψ.symm.trans ((OpenPartialHomeomorph.refl F).prod ψ)
  set L : Set (F × E') := closedBall 0 r ×ˢ {ψ y}
  have hφsymm (w : F) : φ.symm (w, ψ y) = Ψ (w, y) := by
    simp [φ, ψ.left_inv hyψ]
  have hLφ : L ⊆ φ.target := by
    rintro ⟨w, z⟩ ⟨hw, rfl⟩
    simp only [φ, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.prod_target,
      OpenPartialHomeomorph.refl_target, OpenPartialHomeomorph.symm_target, mem_inter_iff,
      mem_prod, mem_univ, true_and, mem_preimage, OpenPartialHomeomorph.prod_symm,
      OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq, ψ.left_inv hyψ]
    exact ⟨ψ.map_source hyψ, hDK ⟨hw, hyK⟩⟩
  have hS : φ.symm '' L ⊆ K' := by
    rintro _ ⟨⟨w, z⟩, ⟨hw, rfl⟩, rfl⟩
    exact ⟨(w, y), ⟨hw, hyK⟩, (hφsymm w).symm⟩
  have hSint : ∀ p ∈ φ.symm '' L, p ∈ (f.halfSpaceModelWithCorners hf).interior T := by
    rintro _ ⟨⟨w, z⟩, ⟨hw, rfl⟩, rfl⟩
    rw [hφsymm]
    exact (he.productChartWithBoundary_mem_interior_iff (p := (w, y)) (hDK ⟨hw, hyK⟩)).2 hyT
  have hSB : Disjoint (φ.symm '' L) ((f.halfSpaceModelWithCorners hf).boundary T) :=
    disjoint_left.2 fun p hp ↦
      disjoint_left.1 (f.halfSpaceModelWithCorners hf).disjoint_interior_boundary (hSint p hp)
  have hSP : Disjoint (φ.symm '' L) (K'ᶜ ∪ (f.halfSpaceModelWithCorners hf).boundary T) :=
    disjoint_left.2 fun p hp hP ↦ hP.elim (· (hS hp)) (disjoint_left.1 hSB hp)
  have hyS : (y : T) ∈ φ.symm '' L :=
    ⟨(0, ψ y), ⟨mem_closedBall_self hr, rfl⟩, (hφsymm 0).trans hΨ0⟩
  have hxS : x.val ∈ φ.symm '' L := ⟨(v, ψ y), ⟨hv, rfl⟩, (hφsymm v).trans hxv⟩
  have hφy : φ y = (0, ψ y) := by
    have : Ψ.symm y = (0, y) := by rw [← hΨ0, Ψ.left_inv h0y]
    simp [φ, this]
  have hL : StarConvex ℝ (φ y) L := by
    rw [hφy]
    exact ((convex_closedBall 0 r).prod (convex_singleton _)).starConvex
      ⟨mem_closedBall_self hr, rfl⟩
  -- The centre case, moved from the degree `finrank ℝ E` to the degree `n + 1`.
  have hcast : ∀ (m : ℕ) (hm : finrank ℝ E = m) (hpq₀ : finrank ℝ F + finrank ℝ E' = finrank ℝ E)
      (hpq' : finrank ℝ F + finrank ℝ E' = m)
      (hP : K'ᶜ ∪ (f.halfSpaceModelWithCorners hf).boundary T ⊆ {(y : T)}ᶜ),
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({(y : T)} : Set T)) hm)
          (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of T)) hP)
            (ModuleCat.of k k) (finrank ℝ E)
            (productChartWithBoundaryCross k h he hr hK hDK _ _ _ hpq₀
              (baseChangeOrientationModuleLocalHomologyEquiv k F u ⊗ₜ α))) =
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of T)) hP)
          (ModuleCat.of k k) m (productChartWithBoundaryCross k h he hr hK hDK _ _ _ hpq'
            (baseChangeOrientationModuleLocalHomologyEquiv k F u ⊗ₜ α)) := by
    rintro m rfl _ _ _
    simp
  have hcentre := orientationSheafStalkIsoOfMemInterior_germ_eq_productChartWithBoundaryCross k h
    he hr hK hDK t u α hyK hyC (hKU (hS hyS)) (hα y hyK hyC (hKU (hS hyS)))
  have hy₀ := congrArg (eqToHom (congrArg (localHomology (ModuleCat.of k k) ({(y : T)} : Set T))
    hn)) hcentre
  rw [hcast _ hn _ hpq] at hy₀
  -- Spread the centre case along the normal ball.
  let := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf hn T
  have hSB' : Disjoint (φ.symm '' L) ((𝓡∂ (n + 1)).boundary T) := by
    rwa [ContinuousLinearMap.boundary_euclideanHalfSpaceChartedSpace hf hn T]
  exact germ_orientationSheaf_eq_of_starConvex_symm_image k hn
    (ContinuousLinearMap.interiorOpens_euclideanHalfSpaceChartedSpace hf hn T).symm (t u) _ φ
    ((isCompact_closedBall 0 r).prod isCompact_singleton) hLφ (fun p hp ↦ hKU (hS hp)) hSB' hSP
    (x := ⟨y, hyT⟩) hyS hL hy₀ hxS

end IsNormalSliceChart

end SymplecticGeometry

end
