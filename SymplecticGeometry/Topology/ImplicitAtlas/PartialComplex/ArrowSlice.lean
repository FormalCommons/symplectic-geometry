/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.Slice.ArrowHomotopy
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Homotopy
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Local

/-!
# The two ends of the homotopy of slices along an arrow agree in local homology and on cones

Let `𝒜` be an implicit atlas with boundary, `I ⊆ I' ⊆ J' ⊆ J ⊆ B` finite sets of indices, and
`e` a chart as in `SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.Slice.ArrowHomotopy`,
with its open set `N_e ⊆ E_(B ∖ I) × Y_IJ` (`deformationArrowSliceDomain`). For `K ⊆ X`, write
`Z_K` for the supports of the deformation spaces `D_(I,J,B)` and `D_(I',J',B)`
(`deformationSupport`). From `N_e` there are two ways into `D_(I',J',B)`:

* the inclusion `N_e → E_(B ∖ I) × Y_IJ`, the slice of `(I, J)` (`deformationSlice`), and the
  comparison map `D_(I,J,B) → D_(I',J',B)` (Tau Ceti's `deformationMap`, with `B' = B` and zero
  extra coordinates);
* the chart `deformationArrowSliceChart : N_e → E_(B ∖ I') × Y_(I'J')` followed by the slice of
  `(I', J')`.

The main result, `localHomologyMap_deformationMap_comp_deformationSlice`, says that these induce
the same map of local homology, in Tau Ceti's sense (`TauCeti.localHomologyMap`), from
`H_n(N_e, N_e ∖ deformationSlice⁻¹ Z_K)` to `H_n(D_(I',J',B), D_(I',J',B) ∖ Z_K)`, with
coefficients in any object `R` of an abelian category with coproducts, and in particular in the
dual orientation line `k ⊗ 𝔬(E_B)^∨` of the partial virtual complexes. Each composite is written
as the composite of the maps of local homology of its factors, along the supports
`deformationSlice⁻¹ Z_K` of `(I, J)` and of `(I', J')`, which are the sets of the slice
isomorphisms `deformationSliceLocalHomologyIso`.

The homotopy `deformationArrowSliceHomotopy` joins the two composites
(`deformationArrowSliceHomotopy_zero`, `deformationArrowSliceHomotopy_one`), and at every time it
sends a point of `N_e` into `Z_K` exactly when the point lies over `{0} × L_K`
(`mem_deformationSupport_deformationArrowSliceHomotopy_iff`), that is, in
`deformationSlice⁻¹ Z_K`
(`mem_deformationSupport_deformationArrowSliceHomotopy_iff_deformationSlice`). Tau Ceti's
`TauCeti.localHomologyMap_eq_of_homotopy`, the homology form of
`TopPair.Homotopy.singularChainComplexMap`, then gives the equality. The homotopy is not
equivariant, so this is a statement about local homology before invariants are taken.

The absolute partial complexes are built from relative cones along the boundary, and
`whiskerRight_relativeConeKPresheafOfMap_deformationMap_comp_deformationSlice` is the same
statement for them: on the cohomology of the relative cones of the boundary slices of `(I, J)` and
of `(I', J')`, of `N_e` and of the physical boundaries `∂ₓD_(I,J,B)` and `∂ₓD_(I',J',B)`,
the two composites induce the same maps, for a chart `e` whose chart
`n = e.zeroSliceProdChart hC` keeps the boundary of `Y_(I'J')`. The homotopy and the chart then
send the points of `N_e` over the boundary slice of `(I, J)` into the physical boundary and into
the boundary slice of `(I', J')`
(`deformationArrowSliceHomotopy_mem_deformationBoundary_of_mem`,
`deformationArrowSliceChart_mem_deformationSliceBoundary_of_mem`, from the homotopy and the chart
on the boundary, read in the boundary atlas), and the homotopy invariance of the maps of relative
cones, `SymplecticGeometry.whiskerRight_relativeConeKPresheafOfMap_homologyFunctor_eq_of_homotopy`,
gives the equality. It holds in every degree and for any coefficients, in particular in degree `0`
with the coefficients of `deformationSliceRelativeConeHomologyIso`. The relative cones are built
from chains in one universe, so this form takes `X`, the groups `Γ_α` and the spaces `E_α` and
`T_I` in the universe of the indices, as `deformationSliceRelativeConeHomologyIso` does.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.2.1
  (the deformation spaces and their comparison maps) and Section 4.3 (the local computation of
  the partial virtual complexes), and Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4), for the
  relative cones.
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)
  {I I' J' J B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
  {H : Type*} [TopologicalSpace H]
  (e : OpenPartialHomeomorph (𝒜.regLocusSlice hI'J') (((α : ↥(I' \ I)) → E α) × H))
  (hC : ∀ y ∈ e.source, y ∈ 𝒜.regLocusSliceFootprint hI'J' ⁻¹' 𝒜.regLocusSlice hII' ↔
    (e y).1 = 0)
  [Nonempty (𝒜.regLocusSliceFootprint hI'J' ⁻¹' 𝒜.regLocusSlice hII')]
  {𝓒 : Type u} [Category.{v} 𝓒] [HasCoproducts.{w} 𝓒] [Abelian 𝓒] (R : 𝓒)

/-- **The two ends of the homotopy of slices along an arrow agree in local homology.** For
`K ⊆ X`, coefficients `R` and a degree `n`, the map of local homology
`H_n(N_e, N_e ∖ deformationSlice⁻¹ Z_K; R) → H_n(D_(I',J',B), D_(I',J',B) ∖ Z_K; R)` induced by
the inclusion of `N_e`, the slice of `(I, J)` and the comparison map `deformationMap` is the map
induced by `deformationArrowSliceChart` and the slice of `(I', J')`. The supports on the slices
are the preimages `deformationSlice⁻¹ Z_K` of `(I, J)` and of `(I', J')`. -/
theorem localHomologyMap_deformationMap_comp_deformationSlice
    (hfst : ∀ y ∈ e.source,
      (e y).1 = kuranishiSdiff 𝒜.kuranishi I I' (𝒜.regLocusSliceFootprint hI'J' y))
    (K : Set X) (n : ℕ) :
    localHomologyMap R ⟨Subtype.val, continuous_subtypeVal⟩
        (S := Subtype.val ⁻¹' (𝒜.deformationSlice (hII'.trans (hI'J'.trans hJ'J)) hJB ⁻¹'
          𝒜.deformationSupport I hJB K)) subset_rfl n ≫
      localHomologyMap R (𝒜.deformationSlice (hII'.trans (hI'J'.trans hJ'J)) hJB) subset_rfl n ≫
        localHomologyMap R
          ⟨fun p ↦ 𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0,
            continuous_deformationMap.comp (continuous_id.prodMk continuous_const)⟩
          (preimage_subset_iff.2 fun p hp ↦
            ((deformationMap_mem_deformationSupport_iff p 0).1 hp).1) n =
      localHomologyMap R (𝒜.deformationArrowSliceChart hII' hI'J' hJ'J hJB e hC)
          (preimage_subset_iff.2 fun p hp ↦
            (deformationSlice_deformationArrowSliceChart_mem_deformationSupport_iff hfst p).1
              hp) n ≫
        localHomologyMap R (𝒜.deformationSlice hI'J' (hJ'J.trans hJB)) subset_rfl n := by
  simp only [localHomologyMap_comp]
  refine localHomologyMap_eq_of_homotopy R
    { toContinuousMap := 𝒜.deformationArrowSliceHomotopy hII' hI'J' hJ'J hJB e hC hfst
      map_zero_left p := deformationArrowSliceHomotopy_zero hfst p
      map_one_left p := deformationArrowSliceHomotopy_one hfst p } ?_ _ _ n
  exact fun τ p hp h ↦
    hp ((mem_deformationSupport_deformationArrowSliceHomotopy_iff_deformationSlice hfst (τ, p)).1 h)

end TauCeti.ImplicitAtlasWithBoundary

/-! ### The form on relative cones -/

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core SymplecticGeometry

variable {A : Type w} [DecidableEq A] {Γ : A → Type w} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
  {I I' J' J B : Finset A} {hII' : I ⊆ I'} {hI'J' : I' ⊆ J'} {hJ'J : J' ⊆ J} {hJB : J ⊆ B}
  {H : Type*} [TopologicalSpace H]
  {e : OpenPartialHomeomorph (𝒜.regLocusSlice hI'J') (((α : ↥(I' \ I)) → E α) × H)}
  {hC : ∀ y ∈ e.source, y ∈ 𝒜.regLocusSliceFootprint hI'J' ⁻¹' 𝒜.regLocusSlice hII' ↔
    (e y).1 = 0}
  [Nonempty (𝒜.regLocusSliceFootprint hI'J' ⁻¹' 𝒜.regLocusSlice hII')]
  (hfst : ∀ y ∈ e.source,
    (e y).1 = kuranishiSdiff 𝒜.kuranishi I I' (𝒜.regLocusSliceFootprint hI'J' y))
  (hbd : MapsTo (e.zeroSliceProdChart hC)
    ((e.zeroSliceProdChart hC).source ∩
      Prod.snd ⁻¹' (Subtype.val ⁻¹' range (𝒜.regLocusSliceBoundaryAtlasInclusion hI'J')))
    (range (𝒜.regLocusSliceBoundaryAtlasInclusion hI'J')))

variable {𝓒 : Type u} [Category.{v} 𝓒] [HasCoproducts.{w} 𝓒] [Abelian 𝓒] (R : 𝓒)

/-- **The two ends of the homotopy of slices along an arrow agree on relative cones.** Let `e` be
a chart as in `localHomologyMap_deformationMap_comp_deformationSlice` whose chart
`n = e.zeroSliceProdChart hC` keeps the boundary of `Y_(I'J')` (`hbd`). Write `N_e^∂ ⊆ N_e` for
the points over the boundary slice `deformationSliceBoundary` of `(I, J)`. On the cohomology, in
every degree `i`, of the relative cones in degree `p` with coefficients `R`, the composite of the
maps of relative cones induced by

* the inclusion of `N_e`, from the cone of `N_e^∂ ⊆ N_e` along the preimages of
  `deformationSliceSupportHom` to the cone of the boundary slice of `(I, J)` along
  `deformationSliceSupportHom`,
* the slice of `(I, J)`, to the cone of `∂ₓD_(I,J,B) ⊆ D_(I,J,B)` along the supports `Z_K`,
* the comparison map `deformationMap`, to the cone of `∂ₓD_(I',J',B) ⊆ D_(I',J',B)`,

is the composite of those induced by `deformationArrowSliceChart`, to the cone of the boundary
slice of `(I', J')`, and by the slice of `(I', J')`. With `R` the dual orientation line
`k ⊗ 𝔬(E_B)^∨` and `i = 0`, these are the relative cones of
`deformationSliceRelativeConeHomologyIso`. -/
theorem whiskerRight_relativeConeKPresheafOfMap_deformationMap_comp_deformationSlice
    (p : ℤ) (i : ℤ) :
    Functor.whiskerRight
        (relativeConeKPresheafOfMap (ContinuousMap.subtypeVal _)
            (N := Subtype.val ⁻¹'
              𝒜.deformationSliceBoundary (hII'.trans (hI'J'.trans hJ'J)) hJB)
            (N' := 𝒜.deformationSliceBoundary (hII'.trans (hI'J'.trans hJ'J)) hJB)
            (Z' := 𝒜.deformationSliceSupportHom (hII'.trans (hI'J'.trans hJ'J)) hJB)
            (mapsTo_preimage _ _) (subtypeVal_preimage_subset_relativeConeSupportOf _ _) p R ≫
          relativeConeKPresheafOfMap (𝒜.deformationSlice (hII'.trans (hI'J'.trans hJ'J)) hJB)
            (𝒜.mapsTo_deformationSlice_deformationSliceBoundary _ hJB)
            (Z := 𝒜.deformationSliceSupportHom (hII'.trans (hI'J'.trans hJ'J)) hJB)
            (Z' := 𝒜.deformationSupportHom I hJB) (fun _ ↦ by rfl) p R ≫
          relativeConeKPresheafOfMap
            ⟨fun q ↦ 𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl q 0,
              continuous_deformationMap.comp (continuous_id.prodMk continuous_const)⟩
            (N := 𝒜.deformationBoundary I hJB) (N' := 𝒜.deformationBoundary I' (hJ'J.trans hJB))
            (Z := 𝒜.deformationSupportHom I hJB)
            (fun q hq ↦ (deformationMap_mem_deformationBoundary_iff q 0).2 hq)
            (Z' := 𝒜.deformationSupportHom I' (hJ'J.trans hJB))
            (fun _ q hq ↦ by
              rw [mem_preimage, deformationSupportHom_apply, ContinuousMap.coe_mk] at hq
              exact ((deformationMap_mem_deformationSupport_iff q 0).1 hq).1) p R)
        (HomologicalComplex.homologyFunctor 𝓒 (ComplexShape.up ℤ) i) =
      Functor.whiskerRight
        (relativeConeKPresheafOfMap (𝒜.deformationArrowSliceChart hII' hI'J' hJ'J hJB e hC)
            (N := Subtype.val ⁻¹'
              𝒜.deformationSliceBoundary (hII'.trans (hI'J'.trans hJ'J)) hJB)
            (N' := 𝒜.deformationSliceBoundary hI'J' (hJ'J.trans hJB))
            (Z := relativeConeSupportOf (𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC)
              (𝒜.deformationSliceSupportHom (hII'.trans (hI'J'.trans hJ'J)) hJB))
            (fun _ hq ↦ deformationArrowSliceChart_mem_deformationSliceBoundary_of_mem hbd hq)
            (Z' := 𝒜.deformationSliceSupportHom hI'J' (hJ'J.trans hJB))
            (fun _ q hq ↦ by
              rw [mem_preimage, deformationSliceSupportHom_apply, mem_preimage,
                deformationSlice_deformationArrowSliceChart_mem_deformationSupport_iff hfst] at hq
              rwa [relativeConeSupportOf_apply, mem_preimage, deformationSliceSupportHom_apply,
                mem_preimage]) p R ≫
          relativeConeKPresheafOfMap (𝒜.deformationSlice hI'J' (hJ'J.trans hJB))
            (𝒜.mapsTo_deformationSlice_deformationSliceBoundary _ _)
            (Z := 𝒜.deformationSliceSupportHom hI'J' (hJ'J.trans hJB))
            (Z' := 𝒜.deformationSupportHom I' (hJ'J.trans hJB)) (fun _ ↦ by rfl) p R)
        (HomologicalComplex.homologyFunctor 𝓒 (ComplexShape.up ℤ) i) := by
  -- `rw [relativeConeKPresheafOfMap_comp]` finds no instance of its left side here, although
  -- the composites unify with it, so the three steps are composed by `Eq.trans`.
  refine (congrArg (Functor.whiskerRight · _) ((congrArg (_ ≫ ·)
    (relativeConeKPresheafOfMap_comp ..)).trans (relativeConeKPresheafOfMap_comp ..))).trans
    (Eq.trans ?_ (congrArg (Functor.whiskerRight · _) (relativeConeKPresheafOfMap_comp ..)).symm)
  refine whiskerRight_relativeConeKPresheafOfMap_homologyFunctor_eq_of_homotopy R p _ _ _ _
    { toContinuousMap := 𝒜.deformationArrowSliceHomotopy hII' hI'J' hJ'J hJB e hC hfst
      map_zero_left q := deformationArrowSliceHomotopy_zero hfst q
      map_one_left q := deformationArrowSliceHomotopy_one hfst q }
    (fun τ q hq ↦ deformationArrowSliceHomotopy_mem_deformationBoundary_of_mem hfst hbd τ hq)
    (fun K τ q hq ↦ ?_) i
  rw [relativeConeSupportOf_apply, mem_preimage, deformationSliceSupportHom_apply, mem_preimage,
    ← mem_deformationSupport_deformationArrowSliceHomotopy_iff_deformationSlice hfst (τ, q)]
  exact hq

end TauCeti.ImplicitAtlasWithBoundary
