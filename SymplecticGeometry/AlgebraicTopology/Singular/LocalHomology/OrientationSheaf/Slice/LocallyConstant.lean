/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic
public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.NormalCoordinate
import SymplecticGeometry.Geometry.Manifold.LocallyFlat.NormalProduct
import SymplecticGeometry.Topology.Sheaves.LocallyConstant.ConstantSheaf
import SymplecticGeometry.Topology.Sheaves.LocallyConstant.InteriorPushforward
import TauCeti.CategoryTheory.Sites.ConstantSheaf
import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart
import TauCeti.Topology.Sheaves.Functors

/-!
# The two sheaves on a slice that the base change compares are locally constant

Let `T` be a Hausdorff space charted with corners `I` on a finite-dimensional real normed space
`E`, and let `ν : T → F` be a normal coordinate of a slice `C ⊆ T`
(`SymplecticGeometry.IsNormalCoordinate`), with `F` finite-dimensional and `I'` a model with
corners on a finite-dimensional `E'`. Give `C` the charts
`SymplecticGeometry.IsNormalCoordinate.chartedSpace`. Then the manifold interior `C°` of `C` lies in
the manifold interior `T°` of `T` (`SymplecticGeometry.IsNormalCoordinate.interior_eq`), and this
file names the inclusion `C° → T°` (`SymplecticGeometry.IsNormalCoordinate.interiorInclusion`).

The file shows that the following sheaves of `k`-modules on `C` are locally constant with value
`k`:

* the pullback of the orientation sheaf `orientationSheaf k T I` along the inclusion `C → T`
  (`SymplecticGeometry.isLocallyConstantIn_pullback_orientationSheaf`), which holds for any subset
  `C` of `T`, since the pullback of a locally constant sheaf is locally constant
  (`CategoryTheory.Sheaf.IsLocallyConstantIn.pullback`);
* the pushforward along the inclusion `C° → C` of the pullback along `C° → T°` of the sheaf `G` of
  the orientation K-sheaf of `T°`, the sheaf that `orientationSheaf k T I` pushes forward
  (`isLocallyConstantIn_pushforward_pullback_orientationSheaf` in the namespace
  `SymplecticGeometry.IsNormalCoordinate`).

These are the two sides of the base change morphism on a slice.

For the second, take a point `x` of `C` and the normal slice chart `e : T → F × H'` that `ν` gives
at `x`. On the interior points of `T` in the source of `e`, the map `y ↦ (ν y, I' (e y).2)` is an
open embedding into `F × E'`, since there `I'` sends the second coordinate of `e` into the
interior of its range, where `I'` is an open embedding (`ModelWithCorners.interiorChart`). Followed
by a linear isomorphism `F × E' ≃ E`, which exists by invariance of dimension for `e`
(`SymplecticGeometry.IsNormalSliceChart.finrank_eq_add`), it shows that `G` is constant there
(`SymplecticGeometry.orientationSheafIsoOfIsOpenEmbedding`). So the pullback of `G` to `C°` is
constant on the interior points of `C` in the source of `e`, and the pushforward to `C` is locally
constant by `ModelWithCorners.isLocallyConstantIn_pushforward_interior`, whose proof is that of
`SymplecticGeometry.orientationSheaf_isLocallyConstant`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the slices) and Definition A.6.2 (the orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Manifold TopologicalSpace

universe w

namespace SymplecticGeometry

variable (k : Type w) [Ring k]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {T : Type w} [TopologicalSpace T] [T2Space T] [ChartedSpace H T]

/-- **The pullback of the orientation sheaf to a subset is locally constant.** For a Hausdorff
space `T` with charts on `H`, modelled with corners by `I` on a real normed space `E` of finite
dimension, and for any subset `C ⊆ T`, the pullback of the orientation sheaf
`orientationSheaf k T I` along the inclusion `C → T` is locally constant with value `k`. -/
theorem isLocallyConstantIn_pullback_orientationSheaf (C : Set T) :
    ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
      (orientationSheaf k T I)).IsLocallyConstantIn (Opens.grothendieckTopology (TopCat.of C))
      (ObjectProperty.singleton (ModuleCat.of k k)).isoClosure :=
  (orientationSheaf_isLocallyConstant k T I).pullback _

namespace IsNormalCoordinate

variable {k I}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} (h : IsNormalCoordinate I I' ν C)

/-- **The pushforward from the interior of a slice of the pulled-back orientation sheaf is locally
constant.** For a normal coordinate `ν : T → F` of a slice `C ⊆ T`, with `C` charted by
`chartedSpace`, let `G` be the sheaf of the orientation K-sheaf `K ↦ Hₙ(T°, T° ∖ K; k)` of the
interior `T°` of `T`, `n = dim E`, the sheaf that `orientationSheaf k T I` pushes forward. The
pushforward along the inclusion `C° → C` of the pullback of `G` along `C° → T°` is locally
constant with value `k`. -/
theorem isLocallyConstantIn_pushforward_pullback_orientationSheaf :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    ((TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (Opens.inclusion' (X := TopCat.of C) (I'.interiorOpens C))).obj
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior T) E)))).IsLocallyConstantIn
      (Opens.grothendieckTopology (TopCat.of C))
      (ObjectProperty.singleton (ModuleCat.of k k)).isoClosure := by
  let := h.chartedSpace
  have := ChartedSpace.locallyCompactSpace E (I.interior T)
  refine I'.isLocallyConstantIn_pushforward_interior _ fun x ↦ ?_
  let e := h.chart x
  have he : IsNormalSliceChart I I' ν C e := h.isNormalSliceChart_chart x
  have hx : (x : T) ∈ e.source := h.mem_chart_source x
  have : Nonempty (I.interior T) :=
    (I.dense_interior_of_finiteDimensional.nonempty (h := ⟨(x : T)⟩)).to_subtype
  let L : (F × E') ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_prod, he.finrank_eq_add hx])
  -- on the interior points of its source, the normal slice chart followed by `I'` on the second
  -- factor and by `L` is a chart of the interior of `T` on `E`
  let Φ : OpenPartialHomeomorph (I.interior T) E :=
    ((I.isOpen_interior_of_finiteDimensional T).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
        Subtype.val).trans
      (e.trans (((OpenPartialHomeomorph.refl F).prod I'.interiorChart).trans
        L.toHomeomorph.toOpenPartialHomeomorph))
  have hsrc : Subtype.val ⁻¹' e.source = Φ.source := by
    ext y
    simp only [Φ, mfld_simps, ModelWithCorners.interiorChart_source]
    exact ⟨fun hy ↦ ⟨hy, (he.mem_interior_iff _ hy).1 y.property⟩, fun hy ↦ hy.1⟩
  let O : Opens (TopCat.of (I.interior T)) := ⟨Subtype.val ⁻¹' e.source, hsrc ▸ Φ.open_source⟩
  have hj : IsOpenEmbedding (Φ.source.domRestrict Φ ∘ Homeomorph.setCongr hsrc) :=
    Φ.isOpenEmbedding_restrict.comp (Homeomorph.isOpenEmbedding _)
  let j : C(O, E) := ⟨_, hj.continuous⟩
  let i' : TopCat.of (I'.interior C) ⟶ TopCat.of (I.interior T) := TopCat.ofHom h.interiorInclusion
  let g : TopCat.of ((Opens.map i').obj O) ⟶ TopCat.of O :=
    TopCat.ofHom (i'.hom.restrictPreimage O)
  -- instance search does not find Tau Ceti's instance `final_opensMap` for the local map `g`
  have : (Opens.map g).Final := TopCat.Hom.final_opensMap g
  exact ⟨(Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj ⟨e.source, e.open_source⟩,
    hx, ⟨(Opens.pullbackCompSheafRestrictIsoRestrictPreimage _ i' O).app _ ≪≫
      (TopCat.Sheaf.pullback _ g).mapIso (orientationSheafRestrictIso k O (E := E) ≪≫
        (orientationSheafIsoOfIsOpenEmbedding k (j := j) hj
          (Module.finBasis ℝ E).orientation).symm ≪≫
        (TopCat.constantSheafIsoLocallyConstantModuleCat _ k k).symm) ≪≫
      (Opens.map g).sheafPullbackConstantSheafIso (ModuleCat.{w} k) _ _ (ModuleCat.of k k)⟩⟩

end IsNormalCoordinate

end SymplecticGeometry

end
