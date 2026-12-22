/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Twisted
public import SymplecticGeometry.Topology.Sheaves.GlueHom

/-!
# The twisted slice isomorphism over the interior of a slice

Let `T` be a Hausdorff space charted with corners `I` on a finite-dimensional real normed space
`E`, and let `ν : T → F` be a normal coordinate of a slice `C ⊆ T`
(`SymplecticGeometry.IsNormalCoordinate`), with `F` finite-dimensional and `C` charted by
`SymplecticGeometry.IsNormalCoordinate.chartedSpace` on a model with corners `I'` on a
finite-dimensional `E'`. Write `T°` and `C°` for the manifold interiors,
`i° : C° → T°` for `SymplecticGeometry.IsNormalCoordinate.interiorInclusion`, `G` and `G_C` for
the sheaves of the orientation K-sheaves of `T°` and `C°`, and `L = k ⊗ o_F` with `o_F` the
integral orientation line of `F`.

This file glues the isomorphisms `SymplecticGeometry.IsNormalSliceChart.twistedSliceIso` of the
normal slice charts `SymplecticGeometry.IsNormalCoordinate.chart` at the points of `C°` into an
isomorphism of sheaves of `k`-modules on `C°`

`Hom_k(L, i°^* G) ≅ G_C`

(`SymplecticGeometry.IsNormalCoordinate.twistedSliceIso`), with `TopCat.Sheaf.glueIso`. The
sets `V_e` of these charts cover `C°`
(`SymplecticGeometry.IsNormalCoordinate.isOpenCover_interiorSliceSource`). The local
isomorphisms agree on the overlaps, by
`TopCat.Sheaf.agreeOnOverlaps_of_sheafRestrictStalkMap_eq`: at a point `y` of `C°`, the stalk
map of the local isomorphism of a chart `e` is the stalk isomorphism
`SymplecticGeometry.IsNormalSliceChart.orientationSheafStalkEquiv` of `e` at `y` with
the invertible factor `L` cancelled (in `SymplecticGeometry.IsNormalSliceChart`,
`orientationSheafInteriorStalkIso_inv_sheafRestrictStalkMap_twistedSliceIso`),
and that stalk isomorphism does not depend on `e`
(`SymplecticGeometry.IsNormalSliceChart.orientationSheafStalkEquiv_eq`); so the stalk maps of two
charts at a common point agree
(`SymplecticGeometry.IsNormalSliceChart.sheafRestrictStalkMap_twistedSliceIso_eq`).

The stalk lemma `orientationSheafInteriorStalkIso_inv_twistedSliceIso_stalk` (in
`SymplecticGeometry.IsNormalCoordinate`) reads the stalk map of the glued isomorphism at a point
`y` of `C°` in the same way, through the normal factor of the slice on stalks,
`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv`: read a germ of
`Hom_k(L, i°^* G)` at `y` as a linear map `L → (orientationSheaf k T I)_y`; its image,
read in `(orientationSheaf k C I')_y`, is the element that
`Module.Invertible.linearMapEquivOfEquivTensor` attaches to that map.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the slices) and Definition A.6.2 (the orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology Manifold TopologicalSpace Module
  TauCeti
open scoped TensorProduct

universe w

namespace SymplecticGeometry

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type w} [NormedAddCommGroup F]
  {ν : T → F} {C : Set T} (h : IsNormalCoordinate I I' ν C)

namespace IsNormalCoordinate

/-- The open sets `V_e` of the normal slice charts `IsNormalCoordinate.chart` at the points of
the manifold interior `C°` of the slice cover `C°`. -/
theorem isOpenCover_interiorSliceSource :
    letI := h.chartedSpace
    IsOpenCover fun y : I'.interior C ↦ h.interiorSliceSource (h.chart (y : C)) :=
  letI := h.chartedSpace
  IsOpenCover.mk <| eq_top_iff.2 fun y _ ↦ Opens.mem_iSup.2
    ⟨y, (h.mem_interiorSliceSource_iff y).2 (h.mem_chart_source (y : C))⟩

end IsNormalCoordinate

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [T2Space T]

namespace IsNormalSliceChart

variable {e : OpenPartialHomeomorph T (F × H')} (he : IsNormalSliceChart I I' ν C e)
  (k : Type w) [CommRing k]

/-- **The stalk map of `twistedSliceIso` at a point of `V_e`, on the stalks over `C°`.** Let `y`
be a point of `V_e`. Read a germ `s` at `y` of `Hom_k(L, i°^* G)` as a linear map
`L → (orientationSheaf k T I)_y`, through `TopCat.Presheaf.stalkCompIso`, the inverse of
`TopCat.Sheaf.stalkPullbackIso` along `i°`, `orientationKSheafStalkIso` for `T°` and the inverse
of `orientationSheafInteriorStalkIso` for `T`. Read its image under the stalk map of
`twistedSliceIso` at `y` (`TopologicalSpace.Opens.sheafRestrictStalkMap`) in the stalk at `y` of
`orientationSheaf k C I'`, through `orientationKSheafStalkIso` for `C°` and the inverse of
`orientationSheafInteriorStalkIso` for `C`. Then that image is the element that
`Module.Invertible.linearMapEquivOfEquivTensor` attaches to the linear map through the stalk
isomorphism `IsNormalSliceChart.orientationSheafStalkEquiv` of `e` at `y`. -/
theorem orientationSheafInteriorStalkIso_inv_sheafRestrictStalkMap_twistedSliceIso [Nonempty C]
    (y : h.interiorSliceSource e)
    (s : letI := h.chartedSpace
      haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
      ↑(TopCat.Presheaf.stalk (X := TopCat.of (I'.interior C))
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
              (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)))).obj
        (y : I'.interior C))) :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    (orientationSheafInteriorStalkIso k C I' (y : I'.interior C)).inv
        ((orientationKSheafStalkIso k (I'.interior C) (y : I'.interior C)).hom
          (Opens.sheafRestrictStalkMap (X := TopCat.of (I'.interior C)) (h.interiorSliceSource e)
            (twistedSliceIso h he k).hom y s)) =
      Module.Invertible.linearMapEquivOfEquivTensor
        (he.orientationSheafStalkEquiv k ((y : I'.interior C) : C)
          ((h.mem_interiorSliceSource_iff (y : I'.interior C)).1 y.property)
          ((h.mem_interior_iff _).1 (y : I'.interior C).property) (y : I'.interior C).property)
        (((TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
            (y : I'.interior C)
            ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
              ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
                (orientationKSheaf (ModuleCat.of k k) (I.interior T) E))).presheaf).hom s ≫
          (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
              (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)) y).inv ≫
          (orientationKSheafStalkIso k (I.interior T) (TopCat.ofHom h.interiorInclusion y)).hom ≫
          (orientationSheafInteriorStalkIso k T I
            ⟨((y : I'.interior C) : C),
              (h.mem_interior_iff _).1 (y : I'.interior C).property⟩).inv).hom) := by
  let := h.chartedSpace
  have := ChartedSpace.locallyCompactSpace E (I.interior T)
  have := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  have key := orientationSheafInteriorStalkIso_inv_twistedSliceIso_stalk h he k y
    (((h.interiorSliceSource e).sheafRestrictStalkIso
      ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
            (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)))) y).inv s)
  rw [Iso.inv_hom_id_apply] at key
  rw [Opens.sheafRestrictStalkMap_def, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  exact key

/-- **The stalk maps of `twistedSliceIso` do not depend on the normal slice chart.** For two
normal slice charts `e` and `e₂` of `(ν, C)` and a point `y` of `C°` in both sources, the stalk
maps at `y` of the isomorphisms `twistedSliceIso` of `e` and of `e₂`, read on the stalks over `C°`
(`TopologicalSpace.Opens.sheafRestrictStalkMap`), are equal. -/
theorem sheafRestrictStalkMap_twistedSliceIso_eq [Nonempty C]
    {e₂ : OpenPartialHomeomorph T (F × H')} (he₂ : IsNormalSliceChart I I' ν C e₂)
    (y : @ModelWithCorners.interior _ _ _ _ _ _ _ I' C _ h.chartedSpace)
    (hy : y ∈ h.interiorSliceSource e) (hy₂ : y ∈ h.interiorSliceSource e₂) :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    Opens.sheafRestrictStalkMap (X := TopCat.of (I'.interior C)) (h.interiorSliceSource e)
        (twistedSliceIso h he k).hom ⟨y, hy⟩ =
      Opens.sheafRestrictStalkMap (X := TopCat.of (I'.interior C)) (h.interiorSliceSource e₂)
        (twistedSliceIso h he₂ k).hom ⟨y, hy₂⟩ := by
  let := h.chartedSpace
  have := ChartedSpace.locallyCompactSpace E (I.interior T)
  have := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  have h₁ := orientationSheafInteriorStalkIso_inv_sheafRestrictStalkMap_twistedSliceIso h he k
    ⟨y, hy⟩ s
  have h₂ := orientationSheafInteriorStalkIso_inv_sheafRestrictStalkMap_twistedSliceIso h he₂ k
    ⟨y, hy₂⟩ s
  rw [he.orientationSheafStalkEquiv_eq k he₂ _ _ ((h.mem_interiorSliceSource_iff y).1 hy₂)] at h₁
  have h₃ := congrArg (orientationKSheafStalkIso k (I'.interior C) y).inv
    (congrArg (orientationSheafInteriorStalkIso k C I' y).hom (h₁.trans h₂.symm))
  simpa only [Iso.inv_hom_id_apply, Iso.hom_inv_id_apply] using h₃

end IsNormalSliceChart

namespace IsNormalCoordinate

variable (k : Type w) [CommRing k]

/-- **The twisted slice isomorphism over the interior of the slice.** Let `ν` be a normal
coordinate of a slice `C ⊆ T`, with `C` charted by `IsNormalCoordinate.chartedSpace`. Write `G`
and `G_C` for the sheaves of the orientation K-sheaves of `T°` and `C°`, `i° : C° → T°` for the
inclusion and `L = k ⊗ o_F`. Then `Hom_k(L, i°^* G)` is isomorphic to `G_C`, as sheaves of
`k`-modules on `C°`.

It is glued (`TopCat.Sheaf.glueIso`) from the isomorphisms `IsNormalSliceChart.twistedSliceIso`
over the sets `V_e` of the normal slice charts `IsNormalCoordinate.chart` at the points of `C°`.
Its stalk maps are described by
`IsNormalCoordinate.orientationSheafInteriorStalkIso_inv_twistedSliceIso_stalk`. -/
def twistedSliceIso :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
            (orientationKSheaf (ModuleCat.of k k) (I.interior T) E))) ≅
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I'.interior C))).inverse.obj
        (orientationKSheaf (ModuleCat.of k k) (I'.interior C) E') :=
  letI := h.chartedSpace
  haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
  haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  TopCat.Sheaf.glueIso (h.isOpenCover_interiorSliceSource)
    (fun y : I'.interior C ↦ haveI : Nonempty C := ⟨y⟩
      (h.isNormalSliceChart_chart (y : C)).twistedSliceIso h k)
    (TopCat.Sheaf.agreeOnOverlaps_of_sheafRestrictStalkMap_eq fun y₁ y₂ x hx₁ hx₂ ↦
      haveI : Nonempty C := ⟨y₁⟩
      (h.isNormalSliceChart_chart (y₁ : C)).sheafRestrictStalkMap_twistedSliceIso_eq h k
        (h.isNormalSliceChart_chart (y₂ : C)) x hx₁ hx₂)

theorem twistedSliceIso_def :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    h.twistedSliceIso k = TopCat.Sheaf.glueIso (h.isOpenCover_interiorSliceSource)
      (fun y : I'.interior C ↦ haveI : Nonempty C := ⟨y⟩
        (h.isNormalSliceChart_chart (y : C)).twistedSliceIso h k)
      (TopCat.Sheaf.agreeOnOverlaps_of_sheafRestrictStalkMap_eq fun y₁ y₂ x hx₁ hx₂ ↦
        haveI : Nonempty C := ⟨y₁⟩
        (h.isNormalSliceChart_chart (y₁ : C)).sheafRestrictStalkMap_twistedSliceIso_eq h k
          (h.isNormalSliceChart_chart (y₂ : C)) x hx₁ hx₂) :=
  (rfl)

/-- **The stalks of the twisted slice isomorphism over `C°`.** Let `y` be a point of `C°`. Read
a germ `s` at `y` of `Hom_k(L, i°^* G)` as a linear map `L → (orientationSheaf k T I)_y`, through
`TopCat.Presheaf.stalkCompIso`, the inverse of `TopCat.Sheaf.stalkPullbackIso` along `i°`,
`orientationKSheafStalkIso` for `T°` and the inverse of `orientationSheafInteriorStalkIso` for
`T`. Read its image under the stalk map of `IsNormalCoordinate.twistedSliceIso` at `y` in the
stalk at `y` of `orientationSheaf k C I'`, through `orientationKSheafStalkIso` for `C°` and the
inverse of `orientationSheafInteriorStalkIso` for `C`. Then that image is the element that
`Module.Invertible.linearMapEquivOfEquivTensor` attaches to the linear map through the normal
factor of the slice on stalks, `IsNormalCoordinate.orientationSheafStalkEquiv` at `y`: the stalk
map is that isomorphism with the invertible factor `L` cancelled. -/
theorem orientationSheafInteriorStalkIso_inv_twistedSliceIso_stalk
    (y : @ModelWithCorners.interior _ _ _ _ _ _ _ I' C _ h.chartedSpace)
    (s : letI := h.chartedSpace
      haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
      ↑(TopCat.Presheaf.stalk (X := TopCat.of (I'.interior C))
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
              (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)))).obj y)) :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    (orientationSheafInteriorStalkIso k C I' y).inv
        ((orientationKSheafStalkIso k (I'.interior C) y).hom
          ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of (I'.interior C))
            y).map (h.twistedSliceIso k).hom.hom s)) =
      Module.Invertible.linearMapEquivOfEquivTensor
        (h.orientationSheafStalkEquiv k (y : C) ((h.mem_interior_iff _).1 y.property)
          y.property)
        (((TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))) y
            ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
              ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
                (orientationKSheaf (ModuleCat.of k k) (I.interior T) E))).presheaf).hom s ≫
          (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
              (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)) y).inv ≫
          (orientationKSheafStalkIso k (I.interior T) (TopCat.ofHom h.interiorInclusion y)).hom ≫
          (orientationSheafInteriorStalkIso k T I
            ⟨(y : C), (h.mem_interior_iff _).1 y.property⟩).inv).hom) := by
  let := h.chartedSpace
  have := ChartedSpace.locallyCompactSpace E (I.interior T)
  have := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  have : Nonempty C := ⟨y⟩
  have hy : y ∈ h.interiorSliceSource (h.chart (y : C)) :=
    (h.mem_interiorSliceSource_iff y).2 (h.mem_chart_source (y : C))
  rw [twistedSliceIso_def, TopCat.Sheaf.glueIso_hom,
    TopCat.Sheaf.stalkFunctor_map_glueHom _ _ y hy,
    h.orientationSheafStalkEquiv_eq k (h.isNormalSliceChart_chart (y : C)) (y : C)
      (h.mem_chart_source (y : C))]
  exact (h.isNormalSliceChart_chart (y : C))
    |>.orientationSheafInteriorStalkIso_inv_sheafRestrictStalkMap_twistedSliceIso h k ⟨y, hy⟩ s

end IsNormalCoordinate

end SymplecticGeometry

end
