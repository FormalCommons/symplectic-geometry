/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.InteriorEq
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.LocalHomeomorph.Corners
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Iso
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Stalk
public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.NormalCoordinate
public import SymplecticGeometry.Topology.IsLocalHomeomorph
public import SymplecticGeometry.Topology.Sheaves.Compose.Basic
public import TauCeti.Topology.IsLocalHomeomorph.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.LineTwist
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.InteriorStalk
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.InteriorEq
import SymplecticGeometry.Topology.Sheaves.Pullback.Comp
import SymplecticGeometry.Topology.Sheaves.Pullback.Ihom.Basic

/-!
# The slice isomorphism under a local homeomorphism

Let `f : T' → T` be a local homeomorphism of spaces charted with corners on the same model space
`E`, let `ν : T → F` be a normal coordinate of the slice `C ⊆ T`
(`SymplecticGeometry.IsNormalCoordinate`), and let `ν ∘ f` be a normal coordinate of
`C' = f⁻¹(C)` (as `SymplecticGeometry.IsNormalCoordinate.comp` shows it is), the slices being
charted on the same `H'`. Write `f_C : C' → C` for the restriction of `f`. At a point `x` of `C'`
in the manifold interiors of `T'` and of `C'`, this file shows that the stalk isomorphisms
`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv`,
`(orientationSheaf k T I)_(f x) ≃ (k ⊗ o_F) ⊗ (orientationSheaf k C I')_(f x)` and its analogue
for `ν ∘ f` at `x`, correspond under the stalk maps of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for `f` and for `f_C`, read
through `TopCat.Sheaf.stalkPullbackIso`, with the identity on `k ⊗ o_F`
(`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_isLocalHomeomorph_apply`).

The proof reads both stalk isomorphisms through normal slice charts. If `g : T' → T` is an open
partial homeomorphism that agrees with `f` near `x` and `e` is a normal slice chart at `f x`, then
`g.trans e` is a normal slice chart at `x` (`SymplecticGeometry.IsNormalSliceChart.trans`). Its
product chart, followed by `f`, is the product chart of `e` after `id × f_C`, so the local
homology isomorphism of the restriction of `f` to the interiors is that of `id × f_C`, read
through the two product charts, by
`IsNormalSliceChart.localHomologyProductChartIso_hom_comp_localHomologyIsoOfIsLocalHomeomorph_hom`.
The rest of the argument holds for any local homeomorphism `φ` between the slices of two normal
slice charts, charted on the same `H'`, and is stated as
`IsNormalSliceChart.orientationSheafStalkEquiv_apply_of_localHomologyIsoOfIsLocalHomeomorph`,
which `Slice/OpenSubslice.lean` uses too. There the cross product with the orientation line
carries the local homology isomorphism of `φ` to that of `id × φ`
(`SymplecticGeometry.localHomologyIsoOfIsLocalHomeomorph_prodMap_orientationLineCross`),
and the stalk maps of `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` are the
inverses of local homology isomorphisms
(`orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior`
for `φ`, and `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk` for `f`).
The argument follows the one for homeomorphisms in `Slice/Equivariant.lean`
(`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_homeomorph_apply`), with local
homology isomorphisms of local homeomorphisms in place of maps of local homology.

The same holds for sheaves, with each slice charted by `IsNormalCoordinate.chartedSpace`:
`pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph`
says that `f_C^*` of the slice isomorphism
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso` of `ν`, followed by the comparison
of orientation sheaves along `f_C`, is the slice isomorphism of `ν ∘ f` after the twist is moved
past `f_C^*` (`TopCat.Sheaf.pullbackSheafComposeIso`), the pullbacks along the two factorizations
`C' → C → T` and `C' → T' → T` are identified (Tau Ceti's `TopCat.Sheaf.pullbackCompIsoOfEq`) and
the comparison of orientation sheaves along `f` is applied. It is a case of
`pullback_map_sliceOrientationSheafIso_comp_of_orientationSheafStalkEquiv`, which holds for any
local homeomorphism `φ` between the slices of two normal coordinates, charted on the same `H'`,
and any morphism `α` of sheaves from `φ^*` of the pullback of the first orientation sheaf to the
pullback of the second, whose stalk maps relate the two stalk isomorphisms; for `f_C`, `α` is the
identification of the pullbacks followed by the comparison along `f`, and its stalk maps relate
them by the stalk form above. `Slice/OpenSubslice.lean` uses it too. Its proof follows that of
`sheafCompose_map_pullbackPushforwardBaseChange_comp_sliceOrientationSheafIso_hom`
(`Slice/Transport.lean`): both sides are morphisms into an orientation sheaf, so
`SymplecticGeometry.orientationSheaf_hom_ext` reduces it to the stalks at interior points, where
`IsNormalCoordinate.stalkFunctor_map_sliceOrientationSheafIso_hom` reads both slice isomorphisms
through the stalk isomorphisms,
`TopCat.Sheaf.stalkCompIso_ihom_pullbackSheafComposeIso_hom_stalkPullbackIso_hom_apply` reads a
germ moved past `φ^*` and twisted by `α` as a linear map, and the hypothesis on the stalk maps of
`α` compares them (`Module.Invertible.linearMapEquivOfEquivTensor_comp`).

`pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph'`
reads the same equation on a space `C''` charted with corners, through a local homeomorphism
`φ : C'' → C'`, with the pullbacks and the comparisons of orientation sheaves taken along
`f_C ∘ φ` and `φ`. It is the form to use where `C'` is identified with another slice, such as a
slice of the regular locus of an implicit atlas. Its proof pulls the equation back along `φ`, and
splits the comparison along `f_C ∘ φ` by
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_comp`; the twists moved past
the two pullbacks merge by `TopCat.Sheaf.pullbackSheafComposeIso_hom_app_of_comp_eq`, and the
coherence of the identifications of pullbacks is decided by the `simp` lemmas of
`TopCat.Sheaf.pullbackCompCompIsoOfEq`.

`pullback_map_sliceOrientationSheafIso_comp_of_eq_preimage` is the unprimed statement for a slice
`S` of `T'` given with an equation `S = f⁻¹(C)` and a map `g : S → C` over `f`; after `subst`,
`g` is the restriction of `f`. With it,
`pullback_map_sliceOrientationSheafIso_comp_eqToHom_of_preimage_eq_preimage` compares the slice
isomorphisms of `ν` on two slices `C₁` and `C₂` of `T`, for slice models of the same dimension,
whose preimages `f⁻¹(C₁) = f⁻¹(C₂) = W` agree: both are read on `W` through the same
identifications of pullbacks along `W → T'` and `f`, and the slice isomorphisms of `ν ∘ f` on `W`
for the two models are compared by
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso_hom_comp_eqToHom`
(`Slice/InteriorEq.lean`).

`pullback_map_sliceOrientationSheafIso_comp_of_interior_eq` compares, through local
homeomorphisms `φ₁ : C'' → S₁` and `φ₂ : C'' → S₂` with the same composite `j : C'' → T'`, the
slice isomorphisms of two normal coordinates `ν₁` of `S₁` and `ν₂` of `S₂` for two charted
structures on `T'` with the same manifold interior, where `ν₁ = ν₂` and `S₁ = S₂` are given as
equations. Its right side has the shape of that of
`pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph'`, with
the equality of the two orientation sheaves of `T'` pulled back along `j` in the middle, so that
the two statements can be chained. After `subst`, `φ₁ = φ₂`; the slice isomorphism of `ν₁` is
written through that of `ν₂` by
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso_hom_comp_eqToHom_of_interior_eq`
(`Slice/InteriorEq.lean`), the equality of the two orientation sheaves of the slice is moved past
the comparison along `φ₁` by
`SymplecticGeometry.pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom`,
and what is left is the naturality of `TopCat.Sheaf.pullbackSheafComposeIso` and of
`TopCat.Sheaf.pullbackCompIsoOfEq`.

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

namespace IsNormalSliceChart

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T] [T1Space T]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E H₀}
  {T' : Type w} [TopologicalSpace T'] [ChartedSpace H₀ T'] [T1Space T']
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × H')}
  (he : IsNormalSliceChart I I' ν C e)
include he

variable (k : Type w) [CommRing k]

/-- **The product charts of a normal slice chart and of its pullback along a local
homeomorphism.** Let `f : T' → T` be a local homeomorphism, `g` an open partial homeomorphism
that agrees with `f` on its source, and suppose that `g.trans e` is a normal slice chart of
`(ν ∘ f, f⁻¹(C))` (`SymplecticGeometry.IsNormalSliceChart.trans`). At a point `x` of `f⁻¹(C)` in
the source of `g.trans e` and in the manifold interior of `T'`, the local homology isomorphism of
the product chart of `g.trans e` at `x`, followed by the local homology isomorphism of the
restriction `T'° → T°` of `f`, is the local homology isomorphism of `id × f_C` at `(0, x)`,
`f_C : f⁻¹(C) → C` the restriction of `f`, followed by the local homology isomorphism of the
product chart of `e` at `f x`. -/
theorem localHomologyProductChartIso_hom_comp_localHomologyIsoOfIsLocalHomeomorph_hom
    {f : C(T', T)} (hf : IsLocalHomeomorph f) (g : OpenPartialHomeomorph T' T)
    (hfg : ∀ y ∈ g.source, f y = g y)
    (he' : IsNormalSliceChart I₀ I' (ν ∘ f) (f ⁻¹' C) (g.trans e))
    (x : f ⁻¹' C) (hx' : (x : T') ∈ (g.trans e).source) (hxT' : (x : T') ∈ I₀.interior T')
    (hx : ((C.restrictPreimage f x : C) : T) ∈ e.source)
    (hxT : ((C.restrictPreimage f x : C) : T) ∈ I.interior T) :
    (he'.localHomologyProductChartIso k x hx' hxT').hom ≫
      (localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
        (hf.isLocalHomeomorph_restrictModelWithCornersInterior I₀ I rfl) ⟨x, hxT'⟩
        (finrank ℝ E)).hom =
    (localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
        (IsLocalHomeomorph.prodMap (f := (id : F → F)) IsOpenEmbedding.id.isLocalHomeomorph
          (hf.restrictPreimage C)) ((0 : F), x) (finrank ℝ F + finrank ℝ E')).hom ≫
      (he.localHomologyProductChartIso k (C.restrictPreimage f x) hx hxT).hom := by
  have : Nonempty C := ⟨C.restrictPreimage f x⟩
  have : Nonempty (f ⁻¹' C) := ⟨x⟩
  set R := ModuleCat.of k k
  set r := hf.restrictModelWithCornersInterior I₀ I rfl
  have hr := hf.isLocalHomeomorph_restrictModelWithCornersInterior I₀ I rfl
  -- the product chart of `g.trans e` lands in the source of `g`, and `f` carries it to the
  -- product chart of `e` after `id × f_C`
  have hg (p : he'.productChart.source) : he'.productChart p ∈ g.source :=
    (he'.productChart_mem_source p.property).1
  have hfΨ (p : he'.productChart.source) := he.apply_productChart_trans g hfg he' p.property
  have hj := he'.isOpenEmbedding_productChartInterior
  have p0mem := he'.mk_zero_mem_productChart_source_iff.2 ⟨hx', hxT'⟩
  have q0mem := he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT⟩
  -- the map `W' → W` induced by `id × f_C`
  let a : C(he'.productChart.source, he.productChart.source) :=
    ⟨fun p ↦ ⟨((p : F × f ⁻¹' C).1, C.restrictPreimage f (p : F × f ⁻¹' C).2),
      he.mem_productChart_source_trans g hfg he' p.property⟩, by fun_prop⟩
  have hja : ∀ p, (r (he'.productChartInterior p) : T) = he.productChartInterior (a p) := fun p ↦
    -- `r` and `a` are `f` and `id × f_C` by definition
    (congrArg f (he'.coe_productChartInterior_apply p)).trans
      ((hfΨ p).trans (he.coe_productChartInterior_apply (a p)).symm)
  have hinj : Function.Injective (Prod.map (id : F → F) (C.restrictPreimage f) ∘
      (Subtype.val : he'.productChart.source → F × f ⁻¹' C)) := by
    intro p q hpq
    have h1 : a p = a q := Subtype.ext hpq
    have h2 : he'.productChart p = he'.productChart q := by
      refine g.injOn (hg p) (hg q) ?_
      rw [← hfg _ (hg p), ← hfg _ (hg q), hfΨ p, hfΨ q]
      exact congrArg (fun z : he.productChart.source ↦ he.productChart (z : F × C)) h1
    exact hj.injective (Subtype.ext (by
      rw [coe_productChartInterior_apply, coe_productChartInterior_apply]
      exact h2))
  have hprod := IsLocalHomeomorph.prodMap (f := (id : F → F))
    IsOpenEmbedding.id.isLocalHomeomorph (hf.restrictPreimage C)
  have hva : IsOpenEmbedding (Prod.map (id : F → F) (C.restrictPreimage f) ∘
      (Subtype.val : he'.productChart.source → F × f ⁻¹' C)) :=
    (hprod.comp he'.productChart.open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      ).isOpenEmbedding_of_injective hinj
  have hapre : a ⁻¹' {⟨((0 : F), C.restrictPreimage f x), q0mem⟩} ⊆ {⟨((0 : F), x), p0mem⟩} :=
    fun p hp ↦ hinj (congrArg Subtype.val (mem_singleton_iff.1 hp))
  -- the open set of `T'°` on which `r` is injective
  set S : Set (I₀.interior T') := Subtype.val ⁻¹' g.source
  have hS : IsOpen S := g.open_source.preimage continuous_subtypeVal
  have hxS : (⟨x, hxT'⟩ : I₀.interior T') ∈ S := hx'.1
  have hrS : IsOpenEmbedding (r ∘ (Subtype.val : S → I₀.interior T')) :=
    (hr.comp hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
      fun p q hpq ↦ Subtype.ext (Subtype.ext (g.injOn p.property q.property (by
        rw [← hfg _ p.property, ← hfg _ q.property]; exact congrArg Subtype.val hpq)))
  let jS : C(he'.productChart.source, S) := ⟨fun p ↦ ⟨he'.productChartInterior p, by
    simpa only [S, mem_preimage, coe_productChartInterior_apply] using (hg p)⟩,
    by fun_prop⟩
  have hjSpre : jS ⁻¹' {⟨⟨x, hxT'⟩, hxS⟩} ⊆ {⟨((0 : F), x), p0mem⟩} := fun p hp ↦
    he'.productChartInterior_preimage_singleton hx' hxT'
      (congrArg Subtype.val (mem_singleton_iff.1 hp))
  -- both sides are the map of local homology of the product chart of `e` after `id × f_C`
  have hRHS : (localHomologyIsoOfIsOpenEmbedding R hva ⟨((0 : F), x), p0mem⟩ (finrank ℝ E)).hom =
      localHomologyMap R a hapre (finrank ℝ E) ≫ (localHomologyIsoOfIsOpenEmbedding R
        he.productChart.open_source.isOpenEmbedding_subtypeVal
        ⟨((0 : F), C.restrictPreimage f x), q0mem⟩ (finrank ℝ E)).hom := by
    rw [localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal, localHomologyMap_comp]
    exact localHomologyIsoOfIsOpenEmbedding_hom_continuousMap R
      ((ContinuousMap.subtypeVal _).comp a) hva _ _
  have hLHS : localHomologyMap R he'.productChartInterior
        (he'.productChartInterior_preimage_singleton hx' hxT')
        (finrank ℝ E) ≫
      (localHomologyIsoOfIsOpenEmbedding R hS.isOpenEmbedding_subtypeVal ⟨⟨x, hxT'⟩, hxS⟩
        (finrank ℝ E)).inv ≫
      (localHomologyIsoOfIsOpenEmbedding R hrS ⟨⟨x, hxT'⟩, hxS⟩ (finrank ℝ E)).hom =
      localHomologyMap R a hapre (finrank ℝ E) ≫ localHomologyMap R he.productChartInterior
        (T := {r ⟨x, hxT'⟩}) (he.productChartInterior_preimage_singleton hx hxT)
        (finrank ℝ E) := by
    have hjS : localHomologyMap R he'.productChartInterior
        (he'.productChartInterior_preimage_singleton hx' hxT')
        (finrank ℝ E) = localHomologyMap R jS hjSpre (finrank ℝ E) ≫
          (localHomologyIsoOfIsOpenEmbedding R hS.isOpenEmbedding_subtypeVal ⟨⟨x, hxT'⟩, hxS⟩
            (finrank ℝ E)).hom := by
      rw [localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal, localHomologyMap_comp]
      exact localHomologyMap_congr _ (ContinuousMap.ext fun _ ↦ rfl) _ _
    rw [hjS, Category.assoc, Iso.hom_inv_id_assoc, localHomologyIsoOfIsOpenEmbedding_hom,
      localHomologyMap_comp]
    exact (localHomologyMap_congr _ (ContinuousMap.ext fun p ↦ Subtype.ext (hja p)) _ _).trans
      (localHomologyMap_comp R (j := a) he.productChartInterior _ _ _).symm
  have hdeg := he'.finrank_eq_add hx'
  have h1 : (he'.localHomologyProductChartIso k x hx' hxT').hom ≫
      (localHomologyIsoOfIsLocalHomeomorph R hr ⟨x, hxT'⟩ (finrank ℝ E)).hom =
      eqToHom (congrArg (localHomology R ({((0 : F), x)} : Set (F × f ⁻¹' C))) hdeg.symm) ≫
        (localHomologyIsoOfIsOpenEmbedding R
          he'.productChart.open_source.isOpenEmbedding_subtypeVal ⟨((0 : F), x), p0mem⟩
          (finrank ℝ E)).inv ≫
        localHomologyMap R a hapre (finrank ℝ E) ≫ localHomologyMap R he.productChartInterior
          (T := {r ⟨x, hxT'⟩}) (he.productChartInterior_preimage_singleton hx hxT)
          (finrank ℝ E) := by
    refine (cancel_epi ((localHomologyIsoOfIsOpenEmbedding R
      he'.productChart.open_source.isOpenEmbedding_subtypeVal ⟨((0 : F), x), p0mem⟩
        (finrank ℝ E)).hom ≫
      eqToHom (congrArg (localHomology R ({((0 : F), x)} : Set (F × f ⁻¹' C))) hdeg))).1 ?_
    rw [Category.assoc, Category.assoc,
      reassoc_of% (he'.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom
        k x hx' hxT'), eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.hom_inv_id_assoc, localHomologyIsoOfIsLocalHomeomorph_eq_symm_trans R hr hS hrS hxS,
      Iso.trans_hom, Iso.symm_hom, hLHS]
  have h2 : (localHomologyIsoOfIsLocalHomeomorph R hprod ((0 : F), x)
        (finrank ℝ F + finrank ℝ E')).hom ≫
      (he.localHomologyProductChartIso k (C.restrictPreimage f x) hx hxT).hom =
      eqToHom (congrArg (localHomology R ({((0 : F), x)} : Set (F × f ⁻¹' C))) hdeg.symm) ≫
        (localHomologyIsoOfIsOpenEmbedding R
          he'.productChart.open_source.isOpenEmbedding_subtypeVal ⟨((0 : F), x), p0mem⟩
          (finrank ℝ E)).inv ≫
        localHomologyMap R a hapre (finrank ℝ E) ≫ localHomologyMap R he.productChartInterior
          (he.productChartInterior_preimage_singleton hx hxT) (finrank ℝ E) := by
    refine (cancel_epi ((localHomologyIsoOfIsOpenEmbedding R
      he'.productChart.open_source.isOpenEmbedding_subtypeVal ⟨((0 : F), x), p0mem⟩
        (finrank ℝ E)).hom ≫
      eqToHom (congrArg (localHomology R ({((0 : F), x)} : Set (F × f ⁻¹' C))) hdeg))).1 ?_
    rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.hom_inv_id_assoc,
      localHomologyIsoOfIsLocalHomeomorph_eq_symm_trans R hprod he'.productChart.open_source hva
        p0mem, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      ← eqToHom_naturality_assoc (fun d ↦ (localHomologyIsoOfIsOpenEmbedding R
        he'.productChart.open_source.isOpenEmbedding_subtypeVal ⟨((0 : F), x), p0mem⟩ d).inv)
        hdeg, Iso.hom_inv_id_assoc,
      ← eqToHom_naturality_assoc (fun d ↦ (localHomologyIsoOfIsOpenEmbedding R hva
        ⟨((0 : F), x), p0mem⟩ d).hom) hdeg, hRHS, Category.assoc,
      he.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom]
  -- the two sides differ only in how the image of `x` in `T°` is written: as the restriction
  -- of `f` to the interiors applied to `x`, and as the point `f x` with its membership proof
  exact h1.trans h2.symm

section Stalk

variable [T2Space T] [T2Space T'] [ChartedSpace H' C]

/-- **The stalk isomorphisms of two normal slice charts related by a local homeomorphism of
slices.** Let `e'` be a normal slice chart of `(ν', C')` on `T'`, with the same `F` and slice model
`H'` as `e`, and let `φ : C' → C` be a local homeomorphism. Let `x` be a point of `C'` in the
sources and the manifold interiors, with `φ x` in the source of `e` and the interior of `T`, and
let `s'` and `s` be germs of the orientation sheaves of `T'` at `x` and of `T` at `φ x`. Suppose
that the local homology isomorphism of `id × φ` at `(0, x)` carries the class that the product
chart of `e'` gives `s'` to the class that the product chart of `e` gives `s`. Then the stalk
isomorphism `SymplecticGeometry.IsNormalSliceChart.orientationSheafStalkEquiv` of `e'` at `x`
takes `s'` to the image of `s` under that of `e` at `φ x`, followed by the identity on `k ⊗ o_F`
tensored with the stalk map of `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph`
for `φ`, read through `TopCat.Sheaf.stalkPullbackIso`. -/
theorem orientationSheafStalkEquiv_apply_of_localHomologyIsoOfIsLocalHomeomorph
    {ν' : T' → F} {C' : Set T'} [ChartedSpace H' C'] {e' : OpenPartialHomeomorph T' (F × H')}
    (he' : IsNormalSliceChart I₀ I' ν' C' e') {φ : C(C', C)} (hφ : IsLocalHomeomorph φ) (x : C')
    (hx' : (x : T') ∈ e'.source) (hxT' : (x : T') ∈ I₀.interior T')
    (hxC' : x ∈ I'.interior C') (hx : ((φ x : C) : T) ∈ e.source)
    (hxT : ((φ x : C) : T) ∈ I.interior T)
    (s' : (orientationSheaf k T' I₀).presheaf.stalk (x : T'))
    (s : (orientationSheaf k T I).presheaf.stalk ((φ x : C) : T))
    (hs : (localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
        (IsLocalHomeomorph.prodMap (f := (id : F → F)) IsOpenEmbedding.id.isLocalHomeomorph hφ)
        ((0 : F), x) (finrank ℝ F + finrank ℝ E')).hom
        ((he'.localHomologyProductChartIso k x hx' hxT').inv
          ((orientationSheafInteriorStalkIso k T' I₀ ⟨x, hxT'⟩).hom s')) =
      (he.localHomologyProductChartIso k (φ x) hx hxT).inv
        ((orientationSheafInteriorStalkIso k T I ⟨φ x, hxT⟩).hom s)) :
    he'.orientationSheafStalkEquiv k x hx' hxT' hxC' s' =
      LinearMap.lTensor _
        ((TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom φ) (orientationSheaf k C I') x).hom ≫
          (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C') x).map
            (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I' φ hφ).hom.hom).hom
        (he.orientationSheafStalkEquiv k (φ x) hx hxT
          (hφ.mapsTo_modelWithCorners_interior I' I' rfl hxC') s) := by
  have hxC := hφ.mapsTo_modelWithCorners_interior I' I' rfl hxC'
  set a := finrank ℝ E'
  set Lp := localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
    (IsLocalHomeomorph.prodMap (f := (id : F → F)) IsOpenEmbedding.id.isLocalHomeomorph hφ)
    ((0 : F), x) (finrank ℝ F + a)
  set ψ := (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom φ) (orientationSheaf k C I') x).hom ≫
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C') x).map
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I' φ hφ).hom.hom
  -- the stalk map of `φ` is the inverse of the local homology isomorphism of `φ`, and the cross
  -- product with the orientation line carries the latter to the local homology isomorphism of
  -- `id × φ`
  have hCs := ConcreteCategory.congr_hom
    (orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior
      k I' I' φ hφ ⟨x, hxC'⟩)
  have hlin : Lp.hom.hom ∘ₗ orientationLineCross k F x a ∘ₗ
      LinearMap.lTensor _ (orientationSheafStalkIsoOfMemInterior k C' I' ⟨x, hxC'⟩).hom.hom ∘ₗ
      LinearMap.lTensor _ ψ.hom =
      orientationLineCross k F (φ x) a ∘ₗ
        LinearMap.lTensor _ (orientationSheafStalkIsoOfMemInterior k C I' ⟨φ x, hxC⟩).hom.hom :=
    TensorProduct.ext' fun u v ↦ by
      simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul]
      rw [localHomologyIsoOfIsLocalHomeomorph_prodMap_orientationLineCross k F hφ]
      exact congrArg (fun c ↦ orientationLineCross k F (φ x) a (u ⊗ₜ c)) (hCs v)
  -- compare both sides after the cross product with the orientation line and `id × φ`
  refine (orientationLineCrossStalkEquiv k F I' ⟨x, hxC'⟩ ≪≫ₗ Lp.toLinearEquiv).injective ?_
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    Iso.toLinearEquiv_apply, orientationLineCrossStalkEquiv_apply,
    orientationLineCrossStalkEquiv_apply,
    he'.orientationLineCross_map_orientationSheafStalkEquiv k x hx' hxT' hxC' s', hs,
    ← he.orientationLineCross_map_orientationSheafStalkEquiv k (φ x) hx hxT hxC s]
  exact (LinearMap.congr_fun hlin _).symm

end Stalk

end IsNormalSliceChart

namespace IsNormalCoordinate

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T] [T2Space T]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E H₀}
  {T' : Type w} [TopologicalSpace T'] [ChartedSpace H₀ T'] [T2Space T']
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} [ChartedSpace H' C] (h : IsNormalCoordinate I I' ν C)
include h

variable (k : Type w) [CommRing k]

/-- **The stalk isomorphism of a slice under a local homeomorphism.** Let `f : T' → T` be a local
homeomorphism, and let `ν ∘ f` be a normal coordinate of `f⁻¹(C)`, with `f_C : f⁻¹(C) → C` the
restriction of `f`. At a point `x` of `f⁻¹(C)` in the manifold interiors of `T'` and of `f⁻¹(C)`,
read the stalk of the orientation sheaf of `T` at `f x` in the stalk of that of `T'` at `x`, and
the stalk of the orientation sheaf of `C` at `f x` in that of `f⁻¹(C)` at `x`, through the stalk
maps of `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for `f` and for `f_C`
after `TopCat.Sheaf.stalkPullbackIso`. Then the stalk isomorphism
`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv` of `ν ∘ f` at `x` is that of
`ν` at `f x`, followed by the identity on `k ⊗ o_F` tensored with the stalk map for `f_C`. -/
theorem orientationSheafStalkEquiv_isLocalHomeomorph_apply {f : C(T', T)} (hf : IsLocalHomeomorph f)
    [ChartedSpace H' (f ⁻¹' C)] (h' : IsNormalCoordinate I₀ I' (ν ∘ f) (f ⁻¹' C))
    (x : f ⁻¹' C) (hxT : (x : T') ∈ I₀.interior T') (hxC : x ∈ I'.interior (f ⁻¹' C))
    (s : (orientationSheaf k T I).presheaf.stalk (f x)) :
    h'.orientationSheafStalkEquiv k x hxT hxC
        ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of T') (x : T')).map
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₀ I f hf).hom.hom
          ((TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom f) (orientationSheaf k T I)
            (x : T')).hom s)) =
      LinearMap.lTensor _
        ((TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (f.restrictPreimage C))
            (orientationSheaf k C I') x).hom ≫
          (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of (f ⁻¹' C)) x).map
            (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I' (f.restrictPreimage C)
              (hf.restrictPreimage C)).hom.hom).hom
        (h.orientationSheafStalkEquiv k (C.restrictPreimage f x)
          (hf.mapsTo_modelWithCorners_interior I₀ I rfl hxT)
          ((hf.restrictPreimage C).mapsTo_modelWithCorners_interior I' I' rfl hxC) s) := by
  set fC := f.restrictPreimage C
  have hfC : IsLocalHomeomorph fC := hf.restrictPreimage C
  have hxT0 := hf.mapsTo_modelWithCorners_interior I₀ I rfl hxT
  have hxC0 := hfC.mapsTo_modelWithCorners_interior I' I' rfl hxC
  -- the chart of `ν ∘ f` at `x` built from that of `ν` at `f x`
  obtain ⟨g, hxg, hfg⟩ := hf x
  set e := h.chart (C.restrictPreimage f x)
  have he := h.isNormalSliceChart_chart (C.restrictPreimage f x)
  have hx : ((fC x : C) : T) ∈ e.source := h.mem_chart_source _
  have he' : IsNormalSliceChart I₀ I' (ν ∘ f) (f ⁻¹' C) (g.trans e) := by
    have := he.trans g fun y _ ↦ by
      rw [← hfg]
      exact hf.mem_modelWithCorners_interior_iff I₀ I rfl y
    rw [hfg]
    exact this
  have hx' : (x : T') ∈ (g.trans e).source :=
    ⟨hxg, by
      rw [mem_preimage, OpenPartialHomeomorph.symm_symm, ← hfg]
      exact hx⟩
  rw [h'.orientationSheafStalkEquiv_eq k he' x hx' hxT hxC,
    h.orientationSheafStalkEquiv_eq k he (C.restrictPreimage f x) hx hxT0 hxC0]
  set Lp := localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
    (IsLocalHomeomorph.prodMap (f := (id : F → F)) IsOpenEmbedding.id.isLocalHomeomorph hfC)
    ((0 : F), x) (finrank ℝ F + finrank ℝ E')
  set P' := he'.localHomologyProductChartIso k x hx' hxT
  set P := he.localHomologyProductChartIso k (C.restrictPreimage f x) hx hxT0
  set Lr := localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
    (hf.isLocalHomeomorph_restrictModelWithCornersInterior I₀ I rfl) ⟨x, hxT⟩ (finrank ℝ E)
  -- the stalk map of `f` is the inverse of the local homology isomorphism of `T'° → T°`
  have hT := ConcreteCategory.congr_hom
    (orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk k I₀ I f hf ⟨x, hxT⟩) s
  simp only [ConcreteCategory.comp_apply] at hT
  have hT' : (orientationSheafInteriorStalkIso k T' I₀ ⟨x, hxT⟩).hom
      ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of T') (x : T')).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₀ I f hf).hom.hom
        ((TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom f) (orientationSheaf k T I) (x : T')).hom
          s)) =
      Lr.inv ((orientationSheafInteriorStalkIso k T I
        (hf.restrictModelWithCornersInterior I₀ I rfl ⟨x, hxT⟩)).hom s) :=
    (Iso.hom_inv_id_apply Lr _).symm.trans (congrArg Lr.inv.hom hT)
  -- the product charts of `g.trans e` and `e` differ by `id × f_C`
  have hA0 := he.localHomologyProductChartIso_hom_comp_localHomologyIsoOfIsLocalHomeomorph_hom k
    hf g (fun y _ ↦ congrFun hfg y) he' x hx' hxT hx hxT0
  have hA : ∀ w, Lp.hom (P'.inv (Lr.inv w)) = P.inv w := fun w ↦ by
    have h5 : (P'.hom ≫ Lr.hom) (P'.inv (Lr.inv w)) = w := by
      rw [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
    -- `exact`: the two sides of `hA0` are stated at the image of `x` in `T°` written in two
    -- ways, as the restriction of `f` to the interiors applied to `x` and as `f x`
    exact (Iso.hom_inv_id_apply P _).symm.trans (congrArg P.inv.hom
      ((ConcreteCategory.comp_apply _ _ _).symm.trans
        ((ConcreteCategory.congr_hom hA0 (P'.inv (Lr.inv w))).symm.trans h5)))
  refine he.orientationSheafStalkEquiv_apply_of_localHomologyIsoOfIsLocalHomeomorph k he' hfC x
    hx' hxT hxC hx hxT0 _ s ?_
  rw [hT']
  -- `exact`: `hA` writes the image of `x` in `T°` as the restriction of `f` applied to `x`, the
  -- goal as `f x`
  exact hA _

end IsNormalCoordinate

namespace IsNormalCoordinate

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T] [T2Space T]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E H₀}
  {T' : Type w} [TopologicalSpace T'] [ChartedSpace H₀ T'] [T2Space T']
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} (h : IsNormalCoordinate I I' ν C)
include h

variable (k : Type w) [CommRing k]

omit h in
/-- The identification `f_C^* i^* ≅ i'^* f^*` of the pullbacks of the orientation sheaf of `T`
along the two factorizations of `C' → T`, followed by `i'^*` of the comparison of orientation
sheaves along `f`, on stalks at `x`: read through `TopCat.Sheaf.stalkPullbackIso` on both sides,
it is the stalk map of the comparison along `f` at `x`. -/
private theorem stalkFunctor_map_pullbackCompIsoOfEq_comp_orientationSheafPullbackIso
    {f : C(T', T)} (hf : IsLocalHomeomorph f) (C : Set T) (x : f ⁻¹' C) :
    (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom (f.restrictPreimage C))
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)) x).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x).map
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom (f.restrictPreimage C))
            (g := TopCat.ofHom (ContinuousMap.subtypeVal C))
            (h := TopCat.ofHom (ContinuousMap.subtypeVal (f ⁻¹' C)) ≫ TopCat.ofHom f)
            (by ext; rfl)).hom.app
            (orientationSheaf k T I) ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom (ContinuousMap.subtypeVal (f ⁻¹' C)))
            (g := TopCat.ofHom f) rfl).inv.app (orientationSheaf k T I) ≫
          (TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal (f ⁻¹' C)))).map
            (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₀ I f hf).hom).hom ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal (f ⁻¹' C))) (orientationSheaf k T' I₀) x).inv =
    (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))
        (orientationSheaf k T I) (TopCat.ofHom (f.restrictPreimage C) x)).inv ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom f)
        (orientationSheaf k T I) (TopCat.ofHom (ContinuousMap.subtypeVal (f ⁻¹' C)) x)).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal (f ⁻¹' C)) x)).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₀ I f hf).hom.hom := by
  have h4 :=
    TopCat.Sheaf.stalkFunctor_map_pullbackCompIsoOfEq_hom_app_comp_inv_app_comp_stalkPullbackIso_inv
    (TopCat.ofHom (f.restrictPreimage C)) (TopCat.ofHom (ContinuousMap.subtypeVal C))
    (TopCat.ofHom (ContinuousMap.subtypeVal (f ⁻¹' C))) (TopCat.ofHom f)
    (h := TopCat.ofHom (ContinuousMap.subtypeVal (f ⁻¹' C)) ≫ TopCat.ofHom f) (by ext; rfl) rfl
    (orientationSheaf k T I) x
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc,
    TopCat.Sheaf.stalkPullbackIso_inv_naturality]
  have h4' := h4 =≫ ((TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom f)
    (orientationSheaf k T I) (TopCat.ofHom (ContinuousMap.subtypeVal (f ⁻¹' C)) x)).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal (f ⁻¹' C)) x)).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₀ I f hf).hom.hom)
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc,
    Iso.inv_hom_id_assoc] at h4'
  refine (whisker_eq _ h4').trans ?_
  rw [Iso.hom_inv_id_assoc]
  -- `exact`: the identification of the stalks of `T` at `i (f_C x)` and at `f (i' x)`, two ways
  -- of writing one point, is `eqToHom` of a proof by `rfl`, so it is the identity
  exact whisker_eq _ (Category.id_comp _)

/-- **The slice isomorphisms of sheaves along a local homeomorphism of slices, from their stalks.**
Let `ν'` be a normal coordinate of a slice `C' ⊆ T'`, with the same `F` and slice model as `ν`,
and let `φ : C' → C` be a local homeomorphism. Write `i : C → T` and `i' : C' → T'` for the
inclusions and `Hom(Λ, -)` for the twist by `Λ = k ⊗ o_F`, and let
`α : φ^* i^* (orientationSheaf k T I) ⟶ i'^* (orientationSheaf k T' I₀)` be a morphism of
sheaves. Read the stalk map of `α` at `x ∈ C'` as a linear map from the stalk of the orientation
sheaf of `T` at `φ x` to that of `T'` at `x`, through `TopCat.Sheaf.stalkPullbackIso`. Suppose
that at each `x` in the manifold interiors of `T'` and of `C'`, the stalk isomorphism
`orientationSheafStalkEquiv` of `ν'` at `x`, after this map, is that of `ν` at `φ x` followed by
the identity on `k ⊗ o_F` tensored with the stalk map of
`orientationSheafPullbackIsoOfIsLocalHomeomorph` for `φ`. Then two morphisms
`φ^* Hom(Λ, i^* (orientationSheaf k T I)) ⟶ orientationSheaf k C' I'` agree:

* `φ^*` of `sliceOrientationSheafIso` of `ν`, then the comparison
  `orientationSheafPullbackIsoOfIsLocalHomeomorph` along `φ`;
* the twist moved past `φ^*` (`TopCat.Sheaf.pullbackSheafComposeIso`), then the twist of `α`,
  and then `sliceOrientationSheafIso` of `ν'`. -/
theorem pullback_map_sliceOrientationSheafIso_comp_of_orientationSheafStalkEquiv
    {ν' : T' → F} {C' : Set T'} (h' : IsNormalCoordinate I₀ I' ν' C') {φ : C(C', C)}
    (hφ : IsLocalHomeomorph φ)
    (α : (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom φ)).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)) ⟶
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C'))).obj
        (orientationSheaf k T' I₀))
    (hα : letI := h.chartedSpace
      letI := h'.chartedSpace
      ∀ (x : C') (hxT' : (x : T') ∈ I₀.interior T') (hxC' : x ∈ I'.interior C')
        (hxT : ((TopCat.ofHom φ x : C) : T) ∈ I.interior T) (hxC : TopCat.ofHom φ x ∈ I'.interior C)
        (s : (orientationSheaf k T I).presheaf.stalk ((TopCat.ofHom φ x : C) : T)),
        h'.orientationSheafStalkEquiv k x hxT' hxC'
          (((TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I)
              (TopCat.ofHom φ x)).hom ≫
            (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom φ)
              ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj (orientationSheaf k T I)) x).hom ≫
            (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x).map α.hom ≫
            (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal C')) (orientationSheaf k T' I₀)
              x).inv).hom s) =
          LinearMap.lTensor _
            ((TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom φ) (orientationSheaf k C I') x).hom ≫
              (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C') x).map
                (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I' φ hφ).hom.hom).hom
            (h.orientationSheafStalkEquiv k (TopCat.ofHom φ x) hxT hxC s)) :
    letI := h.chartedSpace
    letI := h'.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom φ)).map
        (h.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I' φ hφ).hom =
    (TopCat.Sheaf.pullbackSheafComposeIso 𝕆ᵥ[k] F
        (TopCat.ofHom φ)).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)) ≫
      (sheafCompose _ 𝕆ᵥ[k] F).map α ≫
      (h'.sliceOrientationSheafIso k).hom := by
  let := h.chartedSpace
  let := h'.chartedSpace
  refine orientationSheaf_hom_ext k C' I' fun y ↦ ?_
  obtain ⟨x, hxC'⟩ := y
  have hxC := hφ.mapsTo_modelWithCorners_interior I' I' rfl hxC'
  rw [← cancel_epi (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom φ)
    ((sheafCompose _ 𝕆ᵥ[k] F).obj
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
        (orientationSheaf k T I))) x).hom]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp]
  rw [← TopCat.Sheaf.stalkPullbackIso_hom_naturality_assoc]
  refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  -- read both slice isomorphisms through their stalk isomorphisms, and compare these by `hα`
  rw [stalkFunctor_map_sliceOrientationSheafIso_hom h' k ⟨x, hxC'⟩,
    stalkFunctor_map_sliceOrientationSheafIso_hom h k (⟨(TopCat.ofHom φ) x, hxC⟩ : I'.interior C),
    ← LinearMap.comp_apply (f := ModuleCat.Hom.hom _), ← ModuleCat.hom_comp]
  -- compare by `hα`, with the stalk map of `α` typed on the stalk of `T` at `i (φ x)`, as
  -- `stalkPullbackIso` types it, so that the module structure on its domain is found
  refine Eq.symm (Eq.trans ?_ (Module.Invertible.linearMapEquivOfEquivTensor_comp _ _
    (_ : (orientationSheaf k T I).presheaf.stalk
        (TopCat.ofHom (ContinuousMap.subtypeVal C) (TopCat.ofHom φ x)) →ₗ[k]
      (orientationSheaf k T' I₀).presheaf.stalk (x : T')) _
    (hα x ((h'.mem_interior_iff _).1 hxC') hxC' ((h.mem_interior_iff _).1 hxC) hxC) _))
  congr 1
  refine LinearMap.ext fun m ↦ ?_
  refine (congrArg (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
    (TopCat.ofHom (ContinuousMap.subtypeVal C')) (orientationSheaf k T' I₀) x).inv.hom
    (TopCat.Sheaf.stalkCompIso_ihom_pullbackSheafComposeIso_hom_stalkPullbackIso_hom_apply _
      (TopCat.ofHom φ) α x s m)).trans ?_
  -- the right side is a composite of linear maps applied to `m`, where `stalkPullbackIso` of `i`
  -- meets its inverse
  exact congrArg (fun y ↦ (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
      (TopCat.ofHom (ContinuousMap.subtypeVal C')) (orientationSheaf k T' I₀) x).inv.hom
      ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x).map α.hom
        ((TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom φ)
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj (orientationSheaf k T I)) x).hom y)))
    (Iso.inv_hom_id_apply (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
      (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I)
      (TopCat.ofHom φ x)) _).symm

/-- **The slice isomorphism of sheaves under a local homeomorphism.** Let `f : T' → T` be a local
homeomorphism, and let `ν ∘ f` be a normal coordinate of `C' = f⁻¹(C)`. Write `i : C → T` and
`i' : C' → T'` for the inclusions, `f_C : C' → C` for the restriction of `f`, and `Hom(Λ, -)` for
the twist by `Λ = k ⊗ o_F`. Two morphisms `f_C^* Hom(Λ, i^* (orientationSheaf k T I)) ⟶
orientationSheaf k C' I'` agree:

* `f_C^*` of `sliceOrientationSheafIso` of `ν`, then the comparison
  `orientationSheafPullbackIsoOfIsLocalHomeomorph` along `f_C`;
* the twist moved past the pullback (`TopCat.Sheaf.pullbackSheafComposeIso`), then the twist of
  the identification `f_C^* i^* ≅ i'^* f^*` of the pullbacks along the two factorizations of
  `C' → T` (`TopCat.Sheaf.pullbackCompIsoOfEq`), followed by `i'^*` of the comparison
  `orientationSheafPullbackIsoOfIsLocalHomeomorph` along `f`, and then `sliceOrientationSheafIso`
  of `ν ∘ f`. -/
theorem pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph
    {f : C(T', T)} (hf : IsLocalHomeomorph f) (h' : IsNormalCoordinate I₀ I' (ν ∘ f) (f ⁻¹' C)) :
    letI := h.chartedSpace
    letI := h'.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (f.restrictPreimage C))).map
        (h.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I' (f.restrictPreimage C)
        (hf.restrictPreimage C)).hom =
    (TopCat.Sheaf.pullbackSheafComposeIso 𝕆ᵥ[k] F
        (TopCat.ofHom (f.restrictPreimage C))).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)) ≫
      (sheafCompose _ 𝕆ᵥ[k] F).map
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom (f.restrictPreimage C))
            (g := TopCat.ofHom (ContinuousMap.subtypeVal C))
            (h := TopCat.ofHom (ContinuousMap.subtypeVal (f ⁻¹' C)) ≫ TopCat.ofHom f)
            (by ext; rfl)).hom.app
            (orientationSheaf k T I) ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom (ContinuousMap.subtypeVal (f ⁻¹' C)))
            (g := TopCat.ofHom f) rfl).inv.app (orientationSheaf k T I) ≫
          (TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal (f ⁻¹' C)))).map
            (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₀ I f hf).hom) ≫
      (h'.sliceOrientationSheafIso k).hom := by
  let := h.chartedSpace
  let := h'.chartedSpace
  refine h.pullback_map_sliceOrientationSheafIso_comp_of_orientationSheafStalkEquiv k h'
    (φ := f.restrictPreimage C)
    (hf.restrictPreimage C) _ fun x hxT hxC _ _ s ↦ ?_
  -- the stalk map of the identifications of pullbacks followed by `i'^*` of the comparison along
  -- `f` is the stalk map of that comparison
  have h1 := (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
    (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I)
    (TopCat.ofHom (f.restrictPreimage C) x)).hom ≫=
      stalkFunctor_map_pullbackCompIsoOfEq_comp_orientationSheafPullbackIso k (I₀ := I₀) hf C x
  rw [Iso.hom_inv_id_assoc] at h1
  refine (congrArg (h'.orientationSheafStalkEquiv k x hxT hxC) ?_).trans
    (h.orientationSheafStalkEquiv_isLocalHomeomorph_apply k hf h' x hxT hxC s)
  rw [h1]
  -- `exact`: the right side writes the point `i' x` of `T'` as `x`
  exact ConcreteCategory.comp_apply _ _ _

/-- **The slice isomorphism of sheaves under a local homeomorphism, read on another space.** In
the setting of
`pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph`, let
`φ : C'' → C' = f⁻¹(C)` be a local homeomorphism from a space `C''` charted with corners on the
model space `E'` of the slices, and write `g = f_C ∘ φ : C'' → C` and `j = i' ∘ φ : C'' → T'`.
Two morphisms `g^* Hom(Λ, i^* (orientationSheaf k T I)) ⟶ orientationSheaf k C'' I''` agree:

* `g^*` of `sliceOrientationSheafIso` of `ν`, then the comparison
  `orientationSheafPullbackIsoOfIsLocalHomeomorph` along `g`;
* the twist moved past `g^*` (`TopCat.Sheaf.pullbackSheafComposeIso`), then the twist of the
  identification `g^* i^* ≅ j^* f^*` of the pullbacks along the two factorizations of
  `C'' → T` (`TopCat.Sheaf.pullbackCompIsoOfEq`), followed by `j^*` of the comparison along `f`
  and by the identification `j^* ≅ φ^* i'^*`; then the twist moved back before `φ^*`,
  `φ^*` of `sliceOrientationSheafIso` of `ν ∘ f`, and the comparison along `φ`.

The maps `g` and `j` are given with the equations `f_C ∘ φ = g` and `i' ∘ φ = j`, so that the
statement applies where they have other definitions. -/
theorem
    pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph'
    {f : C(T', T)} (hf : IsLocalHomeomorph f) (h' : IsNormalCoordinate I₀ I' (ν ∘ f) (f ⁻¹' C))
    {C'' : Type w} [TopologicalSpace C''] [T2Space C''] {H'' : Type*} [TopologicalSpace H'']
    (I'' : ModelWithCorners ℝ E' H'') [ChartedSpace H'' C''] {φ : C(C'', f ⁻¹' C)}
    (hφ : IsLocalHomeomorph φ) {g : C(C'', C)} (hg : IsLocalHomeomorph g) {j : C(C'', T')}
    (hgφ : (f.restrictPreimage C).comp φ = g)
    (hjφ : (ContinuousMap.subtypeVal (f ⁻¹' C)).comp φ = j) :
    letI := h.chartedSpace
    letI := h'.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g)).map
        (h.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I'' I' g hg).hom =
    (TopCat.Sheaf.pullbackSheafComposeIso 𝕆ᵥ[k] F
        (TopCat.ofHom g)).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)) ≫
      (sheafCompose _ 𝕆ᵥ[k] F).map
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom g)
            (g := TopCat.ofHom (ContinuousMap.subtypeVal C))
            (h := TopCat.ofHom j ≫ TopCat.ofHom f) (by subst hgφ hjφ; rfl)).hom.app
            (orientationSheaf k T I) ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom j)
            (g := TopCat.ofHom f) rfl).inv.app (orientationSheaf k T I) ≫
          (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom j)).map
            (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₀ I f hf).hom ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom φ)
            (g := TopCat.ofHom (ContinuousMap.subtypeVal (f ⁻¹' C))) (h := TopCat.ofHom j)
            (by subst hjφ; rfl)).inv.app (orientationSheaf k T' I₀)) ≫
      (TopCat.Sheaf.pullbackSheafComposeIso 𝕆ᵥ[k] F
        (TopCat.ofHom φ)).inv.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (f ⁻¹' C)))).obj (orientationSheaf k T' I₀)) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom φ)).map
        (h'.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I'' I' φ hφ).hom := by
  let := h.chartedSpace
  let := h'.chartedSpace
  subst hgφ hjφ
  -- write the comparison along `f_C ∘ φ` through those along `φ` and `f_C`, and apply the
  -- statement for `f` under `φ^*`
  rw [orientationSheafPullbackIsoOfIsLocalHomeomorph_comp k I'' I' I' φ (f.restrictPreimage C) hφ
    (hf.restrictPreimage C)]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom]
  rw [TopCat.Sheaf.pullbackCompIsoOfEq_inv_naturality_assoc, ← Functor.map_comp_assoc,
    pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph h k
      hf h']
  simp only [Functor.map_comp, Category.assoc]
  simp only [← Category.assoc]
  congr 2
  -- both sides end with `φ^*` of the slice isomorphism of `ν ∘ f` and the comparison along `φ`;
  -- move the twist past `φ^*` and merge it with the twist moved past `f_C^*`
  simp only [Category.assoc]
  rw [← cancel_mono ((TopCat.Sheaf.pullbackSheafComposeIso
    𝕆ᵥ[k] F (TopCat.ofHom φ)).hom.app _)]
  simp only [Category.assoc, Iso.inv_hom_id_app, Functor.comp_obj, Category.comp_id]
  rw [TopCat.Sheaf.pullbackSheafComposeIso_hom_naturality,
    TopCat.Sheaf.pullbackSheafComposeIso_hom_naturality_assoc,
    TopCat.Sheaf.pullbackSheafComposeIso_hom_naturality_assoc,
    TopCat.Sheaf.pullbackSheafComposeIso_hom_app_of_comp_eq_assoc
      (h := TopCat.ofHom ((f.restrictPreimage C).comp φ))]
  simp only [← Functor.map_comp]
  congr 2
  -- what is left is a coherence of the identifications of pullbacks, by naturality and by the
  -- `simp` lemmas of `TopCat.Sheaf.pullbackCompCompIsoOfEq`
  simp only [Functor.map_comp]
  rw [TopCat.Sheaf.pullbackCompIsoOfEq_inv_naturality]
  simp only [← Category.assoc]
  congr 1
  -- both sides end in `φ^* i'^* f^*` of the orientation sheaf: followed by the identification
  -- `pullbackCompCompIsoOfEq` with its pullback along `φ ≫ i' ≫ f`, they fold by its `simp` lemmas
  rw [← cancel_mono ((TopCat.Sheaf.pullbackCompCompIsoOfEq _ (f := TopCat.ofHom φ)
    (g := TopCat.ofHom (ContinuousMap.subtypeVal (f ⁻¹' C))) (h := TopCat.ofHom f) rfl).hom.app _)]
  simp

/-- **The slice isomorphism of sheaves under a local homeomorphism, on a slice equal to the
preimage.** The statement of
`pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph` for a
slice `S ⊆ T'` that is equal to `f⁻¹(C)`, with a normal coordinate `ν ∘ f` of `S` and a local
homeomorphism `g : S → C` with `i ∘ g = f ∘ i_S`, where `i_S : S → T'` is the inclusion. Two
morphisms `g^* Hom(Λ, i^* (orientationSheaf k T I)) ⟶ orientationSheaf k S I'` agree:

* `g^*` of `sliceOrientationSheafIso` of `ν`, then the comparison
  `orientationSheafPullbackIsoOfIsLocalHomeomorph` along `g`;
* the twist moved past `g^*` (`TopCat.Sheaf.pullbackSheafComposeIso`), then the twist of the
  identification `g^* i^* ≅ i_S^* f^*` (`TopCat.Sheaf.pullbackCompIsoOfEq`), followed by `i_S^*`
  of the comparison along `f`, and then `sliceOrientationSheafIso` of `ν ∘ f` on `S`.

The slice `S` and the map `g` are free, so that the statement applies to two slices of `T` with
equal preimages, read over one slice `S` of `T'`. -/
theorem pullback_map_sliceOrientationSheafIso_comp_of_eq_preimage {f : C(T', T)}
    (hf : IsLocalHomeomorph f) {S : Set T'} (hS : S = f ⁻¹' C)
    (h' : IsNormalCoordinate I₀ I' (ν ∘ f) S) {g : C(S, C)} (hg : IsLocalHomeomorph g)
    (hgf : (ContinuousMap.subtypeVal C).comp g = f.comp (ContinuousMap.subtypeVal S)) :
    letI := h.chartedSpace
    letI := h'.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g)).map
        (h.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I' g hg).hom =
    (TopCat.Sheaf.pullbackSheafComposeIso 𝕆ᵥ[k] F
        (TopCat.ofHom g)).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)) ≫
      (sheafCompose _ 𝕆ᵥ[k] F).map
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom g)
            (g := TopCat.ofHom (ContinuousMap.subtypeVal C))
            (h := TopCat.ofHom (ContinuousMap.subtypeVal S) ≫ TopCat.ofHom f)
            (by rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp, hgf])).hom.app
            (orientationSheaf k T I) ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom (ContinuousMap.subtypeVal S))
            (g := TopCat.ofHom f) rfl).inv.app (orientationSheaf k T I) ≫
          (TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal S))).map
            (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₀ I f hf).hom) ≫
      (h'.sliceOrientationSheafIso k).hom := by
  subst hS
  -- over `S = f⁻¹(C)`, `g` is the restriction of `f`
  obtain rfl : g = f.restrictPreimage C :=
    ContinuousMap.ext fun x ↦ Subtype.ext (DFunLike.congr_fun hgf x)
  exact h.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph
    k hf h'

omit h in
/-- **The slice isomorphisms of one function on two slices with equal preimages.** Let
`f : T' → T` be a local homeomorphism, and let `ν` be a normal coordinate of two slices `C₁` and
`C₂` of `T`, for models `I₁` on `E₁` and `I₂` on `E₂` of the slices with `dim E₁ = dim E₂`. Let
`W ⊆ T'` be equal to `f⁻¹(C₁)` and to `f⁻¹(C₂)`, and let `ν ∘ f` be a normal coordinate of `W` for
`I₁` and for `I₂`. They chart `W` in two ways with the same manifold interior, so they give the
same orientation sheaf of `W`
(`SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq`).
Write `i₁, i₂` for the inclusions of `C₁, C₂` and `i_W : W → T'` for that of `W`, and let
`g₁ : W → C₁` and `g₂ : W → C₂` be local homeomorphisms with `i₁ ∘ g₁ = f ∘ i_W` and
`i₂ ∘ g₂ = f ∘ i_W` (so `g₂` is the restriction of `f`). Two morphisms
`g₁^* Hom(Λ, i₁^* (orientationSheaf k T I)) ⟶ orientationSheaf k W I₂` agree:

* `g₁^*` of `sliceOrientationSheafIso` of `ν` on `C₁`, then the comparison
  `orientationSheafPullbackIsoOfIsLocalHomeomorph` along `g₁`, then the equality of the two
  orientation sheaves of `W`;
* the twist moved past `g₁^*` (`TopCat.Sheaf.pullbackSheafComposeIso`), then the twist of the
  identifications `g₁^* i₁^* ≅ (f ∘ i_W)^* ≅ g₂^* i₂^*` (`TopCat.Sheaf.pullbackCompIsoOfEq`), the
  twist moved back before `g₂^*`, then `g₂^*` of `sliceOrientationSheafIso` of `ν` on `C₂` and
  the comparison along `g₂`.

The set `W` and the maps `g₁`, `g₂` are free, so that the statement applies to a trace and maps to
the two slices that are named on their own. -/
theorem pullback_map_sliceOrientationSheafIso_comp_eqToHom_of_preimage_eq_preimage
    {E₁ : Type w} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {E₂ : Type w} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {C₁ C₂ : Set T} (h₁ : IsNormalCoordinate I I₁ ν C₁) (h₂ : IsNormalCoordinate I I₂ ν C₂)
    (hE : finrank ℝ E₁ = finrank ℝ E₂) {f : C(T', T)} (hf : IsLocalHomeomorph f) {W : Set T'}
    (hW₁ : W = f ⁻¹' C₁) (hW₂ : W = f ⁻¹' C₂) (h₁' : IsNormalCoordinate I₀ I₁ (ν ∘ f) W)
    (h₂' : IsNormalCoordinate I₀ I₂ (ν ∘ f) W) {g₁ : C(W, C₁)} (hg₁ : IsLocalHomeomorph g₁)
    (hg₁f : (ContinuousMap.subtypeVal C₁).comp g₁ = f.comp (ContinuousMap.subtypeVal W))
    {g₂ : C(W, C₂)} (hg₂ : IsLocalHomeomorph g₂)
    (hg₂f : (ContinuousMap.subtypeVal C₂).comp g₂ = f.comp (ContinuousMap.subtypeVal W)) :
    letI := h₁.chartedSpace
    letI := h₂.chartedSpace
    letI := h₁'.chartedSpace
    letI := h₂'.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g₁)).map
        (h₁.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₁ I₁ g₁ hg₁).hom ≫
      eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂
        (c₁ := h₁'.chartedSpace) (c₂ := h₂'.chartedSpace) hE
        (h₁'.interior_eq.trans h₂'.interior_eq.symm)) =
    (TopCat.Sheaf.pullbackSheafComposeIso 𝕆ᵥ[k] F
        (TopCat.ofHom g₁)).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C₁))).obj
          (orientationSheaf k T I)) ≫
      (sheafCompose _ 𝕆ᵥ[k] F).map
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom g₁)
            (g := TopCat.ofHom (ContinuousMap.subtypeVal C₁))
            (h := TopCat.ofHom (ContinuousMap.subtypeVal W) ≫ TopCat.ofHom f)
            (by rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp, hg₁f])).hom.app
            (orientationSheaf k T I) ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom g₂)
            (g := TopCat.ofHom (ContinuousMap.subtypeVal C₂))
            (h := TopCat.ofHom (ContinuousMap.subtypeVal W) ≫ TopCat.ofHom f)
            (by rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp, hg₂f])).inv.app
            (orientationSheaf k T I)) ≫
      (TopCat.Sheaf.pullbackSheafComposeIso 𝕆ᵥ[k] F
        (TopCat.ofHom g₂)).inv.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C₂))).obj
          (orientationSheaf k T I)) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g₂)).map
        (h₂.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂ I₂ g₂ hg₂).hom := by
  subst hW₂
  -- over `W = f⁻¹(C₂)`, `g₂` is the restriction of `f`
  obtain rfl : g₂ = f.restrictPreimage C₂ :=
    ContinuousMap.ext fun x ↦ Subtype.ext (DFunLike.congr_fun hg₂f x)
  let := h₁.chartedSpace
  let := h₂.chartedSpace
  let := h₁'.chartedSpace
  let := h₂'.chartedSpace
  -- read both slice isomorphisms on `W`, and compare those of `ν ∘ f` for the two models
  rw [reassoc_of% h₁.pullback_map_sliceOrientationSheafIso_comp_of_eq_preimage k hf hW₁ h₁' hg₁
      hg₁f,
    h₂.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph
      k hf h₂',
    h₂'.sliceOrientationSheafIso_hom_comp_eqToHom k h₁' rfl hE.symm]
  -- cancel the twist moved back and forth past `g₂^*`, and the identification through `f ∘ i_W`
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc]

end IsNormalCoordinate

namespace IsNormalCoordinate

section ModelCongr

variable (k : Type w) [CommRing k] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H']
  {F : Type w} [NormedAddCommGroup F] {ν : T → F} {C : Set T}
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [T2Space T] {N : Type w} [TopologicalSpace N] [T2Space N]
  [ChartedSpace H' N]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- **The orientation sheaf of a slice under a change of the models.** Let `ν` be a normal
coordinate of `C ⊆ T` for the models `I₁`, `I₁'` and for equal models `I₂ = I₁`, `I₂' = I₁'`.
The orientation sheaf of `C`, charted by the first reading for the model `I₁'`, is that of `C`
charted by the second reading for `I₂'`. -/
theorem orientationSheaf_congr {I₁ I₂ : ModelWithCorners ℝ E H} (e : I₁ = I₂)
    {I₁' I₂' : ModelWithCorners ℝ E' H'} (e' : I₁' = I₂') (h₁ : IsNormalCoordinate I₁ I₁' ν C)
    (h₂ : IsNormalCoordinate I₂ I₂' ν C) :
    (letI := h₁.chartedSpace; orientationSheaf k C I₁') =
      (letI := h₂.chartedSpace; orientationSheaf k C I₂') := by
  subst e e'
  rfl

/-- **The slice isomorphism under a change of the models.** With `ν`, `I₁ = I₂` and `I₁' = I₂'`
as in `orientationSheaf_congr`, the slice isomorphism of the first reading, followed by the
equality `orientationSheaf_congr` of the orientation sheaves of `C`, is the slice isomorphism of
the second reading after the `eqToHom` that changes the model of `T`. -/
theorem sliceOrientationSheafIso_hom_comp_eqToHom_orientationSheaf_congr
    {I₁ I₂ : ModelWithCorners ℝ E H} (e : I₁ = I₂) {I₁' I₂' : ModelWithCorners ℝ E' H'}
    (e' : I₁' = I₂') (h₁ : IsNormalCoordinate I₁ I₁' ν C) (h₂ : IsNormalCoordinate I₂ I₂' ν C) :
    (letI := h₁.chartedSpace; (h₁.sliceOrientationSheafIso k).hom) ≫
      eqToHom (orientationSheaf_congr k e e' h₁ h₂) =
    eqToHom (by rw [e]) ≫ (letI := h₂.chartedSpace; (h₂.sliceOrientationSheafIso k).hom) := by
  subst e e'
  simp

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- **The pullback of orientation sheaves under a change of the models of a slice.** With `ν`,
`I₁ = I₂` and `I₁' = I₂'` as in `orientationSheaf_congr`, and a local homeomorphism
`ψ : C → N`, the inverse of `orientationSheafPullbackIsoOfIsLocalHomeomorph` for `ψ`, with `C`
charted by the first reading, followed by `ψ^*` of the `eqToHom` that changes the model of `N`,
is the equality `orientationSheaf_congr` followed by the same inverse with `C` charted by the
second reading. -/
theorem orientationSheafPullbackIsoOfIsLocalHomeomorph_inv_comp_pullback_map_eqToHom_congr
    {I₁ I₂ : ModelWithCorners ℝ E H} (e : I₁ = I₂) {I₁' I₂' : ModelWithCorners ℝ E' H'}
    (e' : I₁' = I₂') (h₁ : IsNormalCoordinate I₁ I₁' ν C) (h₂ : IsNormalCoordinate I₂ I₂' ν C)
    (ψ : C(C, N)) (hψ : IsLocalHomeomorph ψ) :
    (letI := h₁.chartedSpace;
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₁' I₁' ψ hψ).inv) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ)).map
        (eqToHom (by rw [e'])) =
    eqToHom (orientationSheaf_congr k e e' h₁ h₂) ≫
      (letI := h₂.chartedSpace;
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂' I₂' ψ hψ).inv) := by
  subst e e'
  simp

/-- **The slice comparison under a change of the models.** Let `ν` be a normal coordinate of
`C ⊆ T` for the models `I₁`, `I₁'` and for equal models `I₂ = I₁`, `I₂' = I₁'`, so that the
two readings chart `C` alike. For a local homeomorphism `ψ : C → N`, the slice isomorphism
followed by the inverse of `orientationSheafPullbackIsoOfIsLocalHomeomorph` for `ψ` is the same
for both readings, up to the `eqToHom`s that change the models of `T` and `N`. -/
theorem sliceOrientationSheafIso_hom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_inv_congr
    {I₁ I₂ : ModelWithCorners ℝ E H} (e : I₁ = I₂) {I₁' I₂' : ModelWithCorners ℝ E' H'}
    (e' : I₁' = I₂') (h₁ : IsNormalCoordinate I₁ I₁' ν C) (h₂ : IsNormalCoordinate I₂ I₂' ν C)
    (ψ : C(C, N)) (hψ : IsLocalHomeomorph ψ) :
    (letI := h₁.chartedSpace;
      (h₁.sliceOrientationSheafIso k).hom ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₁' I₁' ψ hψ).inv) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ)).map
        (eqToHom (by rw [e'])) =
    eqToHom (by rw [e]) ≫
      (letI := h₂.chartedSpace;
        (h₂.sliceOrientationSheafIso k).hom ≫
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂' I₂' ψ hψ).inv) := by
  subst e e'
  simp

end ModelCongr

end IsNormalCoordinate

section AmbientInteriorEq

variable {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E₀₁ : Type w} [NormedAddCommGroup E₀₁] [NormedSpace ℝ E₀₁] [FiniteDimensional ℝ E₀₁]
  {H₀₁ : Type*} [TopologicalSpace H₀₁] {J₁ : ModelWithCorners ℝ E₀₁ H₀₁}
  {E₀₂ : Type w} [NormedAddCommGroup E₀₂] [NormedSpace ℝ E₀₂] [FiniteDimensional ℝ E₀₂]
  {H₀₂ : Type*} [TopologicalSpace H₀₂] {J₂ : ModelWithCorners ℝ E₀₂ H₀₂}
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E' H₁}
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E' H₂}
  {T' : Type w} [TopologicalSpace T'] [T2Space T'] (k : Type w) [CommRing k]

namespace IsNormalCoordinate

/-- **The slice isomorphisms of two normal coordinates with the same function and slice, for two
charted structures on the ambient space, read through local homeomorphisms.** Let `T'` be charted
in two ways, `c₁` for a model `J₁` on `E₀₁` and `c₂` for a model `J₂` on `E₀₂`, with the same
manifold interior and `dim E₀₁ = dim E₀₂`. Let `ν₁` be a normal coordinate of `S₁ ⊆ T'` for `J₁`
and a slice model `I₁`, and `ν₂` one of `S₂` for `J₂` and a slice model `I₂`, both slice models on
the same space `E'`, with `ν₁ = ν₂` and `S₁ = S₂`. Let `C''` be charted with corners on `E'`, and
let `φ₁ : C'' → S₁` and `φ₂ : C'' → S₂` be local homeomorphisms with `i₁ ∘ φ₁ = j = i₂ ∘ φ₂`,
where `i₁`, `i₂` are the inclusions. Write `Hom(Λ, -)` for the twist by `Λ = k ⊗ o_F`. Two
morphisms `φ₁^* Hom(Λ, i₁^* (orientationSheaf k T' J₁)) ⟶ orientationSheaf k C'' I''` agree:

* `φ₁^*` of `sliceOrientationSheafIso` of `ν₁`, then the comparison
  `orientationSheafPullbackIsoOfIsLocalHomeomorph` along `φ₁`;
* the twist moved past `φ₁^*` (`TopCat.Sheaf.pullbackSheafComposeIso`), then the twist of the
  identification `φ₁^* i₁^* ≅ j^*` (`TopCat.Sheaf.pullbackCompIsoOfEq`), of `j^*` of the equality
  of the two orientation sheaves of `T'`
  (`SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq`) and of the
  identification `j^* ≅ φ₂^* i₂^*`; then the twist moved back before `φ₂^*`, `φ₂^*` of
  `sliceOrientationSheafIso` of `ν₂`, and the comparison along `φ₂`.

The equations between the functions, the slices and the maps are hypotheses, so that the
statement applies where they hold only up to a proof. -/
@[reassoc]
theorem pullback_map_sliceOrientationSheafIso_comp_of_interior_eq
    [c₁ : ChartedSpace H₀₁ T'] [c₂ : ChartedSpace H₀₂ T'] {ν₁ ν₂ : T' → F} {S₁ S₂ : Set T'}
    (h₁ : IsNormalCoordinate J₁ I₁ ν₁ S₁) (h₂ : IsNormalCoordinate J₂ I₂ ν₂ S₂)
    (h : J₁.interior T' = J₂.interior T') (hE₀ : finrank ℝ E₀₁ = finrank ℝ E₀₂)
    (hν : ν₁ = ν₂) (hS : S₁ = S₂)
    {C'' : Type w} [TopologicalSpace C''] [T2Space C''] {H'' : Type*} [TopologicalSpace H'']
    (I'' : ModelWithCorners ℝ E' H'') [ChartedSpace H'' C''] {φ₁ : C(C'', S₁)}
    (hφ₁ : IsLocalHomeomorph φ₁) {φ₂ : C(C'', S₂)} (hφ₂ : IsLocalHomeomorph φ₂) {j : C(C'', T')}
    (hj₁ : (ContinuousMap.subtypeVal S₁).comp φ₁ = j)
    (hj₂ : (ContinuousMap.subtypeVal S₂).comp φ₂ = j) :
    letI := h₁.chartedSpace
    letI := h₂.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom φ₁)).map
        (h₁.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I'' I₁ φ₁ hφ₁).hom =
    (TopCat.Sheaf.pullbackSheafComposeIso 𝕆ᵥ[k] F
        (TopCat.ofHom φ₁)).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal S₁))).obj
          (orientationSheaf k T' J₁)) ≫
      (sheafCompose _ 𝕆ᵥ[k] F).map
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom φ₁)
            (g := TopCat.ofHom (ContinuousMap.subtypeVal S₁)) (h := TopCat.ofHom j)
            (by subst hj₁; rfl)).hom.app (orientationSheaf k T' J₁) ≫
          (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom j)).map
            (eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k J₁ J₂ hE₀ h)) ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom φ₂)
            (g := TopCat.ofHom (ContinuousMap.subtypeVal S₂)) (h := TopCat.ofHom j)
            (by subst hj₂; rfl)).inv.app (orientationSheaf k T' J₂)) ≫
      (TopCat.Sheaf.pullbackSheafComposeIso 𝕆ᵥ[k] F
        (TopCat.ofHom φ₂)).inv.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal S₂))).obj
          (orientationSheaf k T' J₂)) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom φ₂)).map
        (h₂.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I'' I₂ φ₂ hφ₂).hom := by
  subst hν hS hj₂
  -- `φ₁` and `φ₂` have the same composite with the inclusion of the slice, so they are equal
  obtain rfl : φ₁ = φ₂ := ContinuousMap.ext fun x ↦ Subtype.ext (DFunLike.congr_fun hj₁ x)
  let := h₁.chartedSpace
  let := h₂.chartedSpace
  -- write the slice isomorphism of `ν₁` through that of `ν₂`, and move the equality of the two
  -- orientation sheaves of the slice past the comparison along `φ₁`
  rw [← h₁.sliceOrientationSheafIso_hom_comp_eqToHom_of_interior_eq k h₂ h hE₀ rfl]
  simp only [Functor.map_comp, Category.assoc]
  rw [pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom k (I := I'')
    I₂ I₁ (h₂.interior_eq.trans ((congrArg (Subtype.val ⁻¹' ·) h).symm.trans h₁.interior_eq.symm))]
  -- what is left is `φ₁^*` of the twist of `i₁^*` of the equality of the orientation sheaves of
  -- `T'`, read through the identifications of pullbacks; move the twist past `φ₁^*`
  simp only [← Category.assoc]
  congr 2
  rw [← cancel_mono ((TopCat.Sheaf.pullbackSheafComposeIso
    𝕆ᵥ[k] F (TopCat.ofHom φ₁)).hom.app _)]
  simp only [Category.assoc, Iso.inv_hom_id_app, Functor.comp_obj, Category.comp_id]
  rw [TopCat.Sheaf.pullbackSheafComposeIso_hom_naturality]
  simp only [← Functor.map_comp]
  congr 1
  rw [TopCat.Sheaf.pullbackCompIsoOfEq_inv_naturality, Iso.hom_inv_id_app_assoc]

end IsNormalCoordinate

end AmbientInteriorEq

end SymplecticGeometry

end
