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

(`SymplecticGeometry.IsNormalCoordinate.twistedSliceIso`), with `TopCat.Sheaf.glueIsoOfStalkMap`.
The sets `V_e` of these charts cover `C°`
(`SymplecticGeometry.IsNormalCoordinate.isOpenCover_interiorSliceSource`). The local
isomorphisms of all charts whose sets contain a point `y` of `C°` have the same stalk map at
`y`, and the gluing takes that map at `y`: the stalk map at `y` of the local isomorphism of a
chart `e` is the stalk isomorphism
`SymplecticGeometry.IsNormalSliceChart.orientationSheafStalkEquiv` of `e` at `y` with
the invertible factor `L` cancelled (in `SymplecticGeometry.IsNormalSliceChart`,
`orientationSheafInteriorStalkIso_inv_twistedSliceIso_stalk`), and that stalk isomorphism does
not depend on `e` (`SymplecticGeometry.IsNormalSliceChart.orientationSheafStalkEquiv_eq`); so
the stalk maps of two charts at a common point agree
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
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3 (the
  compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps `ψ_IJ`,
  which needs a comparison of the orientation sheaf of the zero set of `s_(J∖I)` in `X_J^reg` over
  `X_I^reg`, a slice, with that of `X_J^reg` twisted by the orientation line of `E_(J∖I)`, here for
  a general slice) and Definition A.6.2 (the orientation sheaf of a manifold).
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
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [T2Space T]

namespace IsNormalCoordinate

variable (k : Type w) [CommRing k]

/-- **The twisted slice isomorphism over the interior of the slice.** Let `ν` be a normal
coordinate of a slice `C ⊆ T`, with `C` charted by `IsNormalCoordinate.chartedSpace`. Write `G`
and `G_C` for the sheaves of the orientation K-sheaves of `T°` and `C°`, `i° : C° → T°` for the
inclusion and `L = k ⊗ o_F`. Then `Hom_k(L, i°^* G)` is isomorphic to `G_C`, as sheaves of
`k`-modules on `C°`.

It is glued (`TopCat.Sheaf.glueIsoOfStalkMap`) from the isomorphisms
`IsNormalSliceChart.twistedSliceIso` over the sets `V_e` of the normal slice charts
`IsNormalCoordinate.chart` at the points of `C°`.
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
  TopCat.Sheaf.glueIsoOfStalkMap (h.isOpenCover_interiorSliceSource)
    (fun y : I'.interior C ↦ haveI : Nonempty C := ⟨y⟩
      (h.isNormalSliceChart_chart (y : C)).twistedSliceIso h k)
    (fun y ↦ haveI : Nonempty C := ⟨y⟩
      Opens.sheafRestrictStalkMap (X := TopCat.of (I'.interior C))
        (h.interiorSliceSource (h.chart (y : C)))
        ((h.isNormalSliceChart_chart (y : C)).twistedSliceIso h k).hom
        ⟨y, (h.mem_interiorSliceSource_iff y).2 (h.mem_chart_source (y : C))⟩)
    (fun y₁ x hx₁ ↦ haveI : Nonempty C := ⟨y₁⟩
      (h.isNormalSliceChart_chart (y₁ : C)).sheafRestrictStalkMap_twistedSliceIso_eq h k
        (h.isNormalSliceChart_chart (x : C)) x hx₁
        ((h.mem_interiorSliceSource_iff x).2 (h.mem_chart_source (x : C))))

theorem twistedSliceIso_def :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    h.twistedSliceIso k = TopCat.Sheaf.glueIsoOfStalkMap (h.isOpenCover_interiorSliceSource)
      (fun y : I'.interior C ↦ haveI : Nonempty C := ⟨y⟩
        (h.isNormalSliceChart_chart (y : C)).twistedSliceIso h k)
      (fun y ↦ haveI : Nonempty C := ⟨y⟩
        Opens.sheafRestrictStalkMap (X := TopCat.of (I'.interior C))
          (h.interiorSliceSource (h.chart (y : C)))
          ((h.isNormalSliceChart_chart (y : C)).twistedSliceIso h k).hom
          ⟨y, (h.mem_interiorSliceSource_iff y).2 (h.mem_chart_source (y : C))⟩)
      (fun y₁ x hx₁ ↦ haveI : Nonempty C := ⟨y₁⟩
        (h.isNormalSliceChart_chart (y₁ : C)).sheafRestrictStalkMap_twistedSliceIso_eq h k
          (h.isNormalSliceChart_chart (x : C)) x hx₁
          ((h.mem_interiorSliceSource_iff x).2 (h.mem_chart_source (x : C)))) :=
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
    (y : letI := h.chartedSpace; I'.interior C)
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
  rw [twistedSliceIso_def, TopCat.Sheaf.glueIsoOfStalkMap_hom,
    TopCat.Sheaf.stalkFunctor_map_glueHomOfStalkMap,
    h.orientationSheafStalkEquiv_eq k (h.isNormalSliceChart_chart (y : C)) (y : C)
      (h.mem_chart_source (y : C))]
  exact (h.isNormalSliceChart_chart (y : C))
    |>.orientationSheafInteriorStalkIso_inv_twistedSliceIso_stalk h k ⟨y, hy⟩ s

end IsNormalCoordinate

end SymplecticGeometry

end
