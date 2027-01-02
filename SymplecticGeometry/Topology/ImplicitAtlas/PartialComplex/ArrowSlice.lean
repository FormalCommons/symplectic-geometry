/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.Slice.ArrowHomotopy
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.FiniteSet

/-!
# The slices along an arrow in local homology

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

## Along the points over a point of `X`

For a point `p ∈ X`, the support `{0} × L_p = deformationSlice⁻¹ Z_{p}` is finite
(`finite_preimage_deformationSlice_deformationSupport_singleton`, with its `Finite` instance), so
the library's `TauCeti.isIso_biproductLift_localHomologyRestriction` applies to it: the local
homology of `E_(B ∖ I) × Y_IJ` along `{0} × L_p` is the biproduct of the local homology at its
points. The set `N_e` is not small enough to read one of these points on it, since with `(0, x)`
it contains every `(0, x'')` with `ψ_(J'J) x'' = ψ_(J'J) x`; but it contains an open
neighbourhood of `(0, x)` that meets `{0} × L_p` only in `(0, x)`
(`exists_isOpen_subset_deformationArrowSliceDomain`), on which the local homology at `(0, x)` is
read by excision (Tau Ceti's `TauCeti.localHomologyAlong`).

* `localHomologyAlong_comp_localHomologyMap_deformationMap_comp_deformationSlice`: on such a
  neighbourhood `U ⊆ N_e`, the component at a point of the map induced by the slice of `(I, J)`
  and `deformationMap` is the map induced by the inclusion `U → N_e`,
  `deformationArrowSliceChart` and the slice of `(I', J')`, by the main result above.
* `localHomologyMap_deformationSlice_comp_localHomologyMap_deformationMap_eq`: hence the map of
  local homology along `{0} × L_p` induced by the slice of `(I, J)` and `deformationMap` is the
  only map whose components, each read on such a neighbourhood, are these maps
  (`TauCeti.localHomology_hom_ext_of_finite_of_localHomologyAlong`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.2.1
  (the deformation spaces and their comparison maps) and Section 4.3 (the local computation of
  the partial virtual complexes).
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

variable {𝒜 hII' hI'J' hJ'J hJB e hC}

/-- **A neighbourhood in `N_e` of one point of `{0} × L_p`.** For a point `p ∈ X` and a point `z`
of `N_e`, there is an open set `U ⊆ N_e` of `E_(B ∖ I) × Y_IJ` that contains `z` and no other
point of the finite set `{0} × L_p = deformationSlice⁻¹ Z_{p}`. The set `N_e` itself need not do:
it contains, with `(0, x)`, every point `(0, x'')` with `ψ_(J'J) x'' = ψ_(J'J) x`. A point
`(0, x)` lies in `N_e` exactly when `ψ_(J'J) x` lies in the source of `e`
(`mk_zero_mem_deformationArrowSliceDomain_iff`). -/
theorem exists_isOpen_subset_deformationArrowSliceDomain (p : X)
    {z : ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice (hII'.trans (hI'J'.trans hJ'J))}
    (hz : z ∈ 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC) :
    ∃ U, IsOpen U ∧ U ⊆ 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC ∧ z ∈ U ∧
      ∀ w ∈ U, w ∈ 𝒜.deformationSlice (hII'.trans (hI'J'.trans hJ'J)) hJB ⁻¹'
        𝒜.deformationSupport I hJB {p} → w = z := by
  refine ⟨𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC ∩
    (𝒜.deformationSlice (hII'.trans (hI'J'.trans hJ'J)) hJB ⁻¹'
      𝒜.deformationSupport I hJB {p} \ {z})ᶜ,
    (isOpen_deformationArrowSliceDomain 𝒜 hII' hI'J' hJ'J hJB e hC).inter
      ((finite_preimage_deformationSlice_deformationSupport_singleton _ hJB p).sdiff
        (t := {z})).isClosed.isOpen_compl,
    inter_subset_left, ⟨hz, fun h ↦ h.2 rfl⟩, fun w hw hwS ↦ by_contra fun h ↦ hw.2 ⟨hwS, h⟩⟩

/-- **The component at a point of the map of local homology along `{0} × L_K`.** Let `U ⊆ N_e` be
an open set of `E_(B ∖ I) × Y_IJ` that meets `{0} × L_K = deformationSlice⁻¹ Z_K` only in a point
`z`. The local homology at `z`, read on `U` by excision and pushed into
`H_n(E_(B ∖ I) × Y_IJ, E_(B ∖ I) × Y_IJ ∖ {0} × L_K)` (`TauCeti.localHomologyAlong`), followed by
the maps of the slice of `(I, J)` and of the comparison map `deformationMap`, is the inverse of the
excision isomorphism of `U` followed by the maps of the inclusion `U → N_e`, of
`deformationArrowSliceChart` and of the slice of `(I', J')`. -/
theorem localHomologyAlong_comp_localHomologyMap_deformationMap_comp_deformationSlice
    (hfst : ∀ y ∈ e.source,
      (e y).1 = kuranishiSdiff 𝒜.kuranishi I I' (𝒜.regLocusSliceFootprint hI'J' y))
    {K : Set X} {U : Set (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice (hII'.trans (hI'J'.trans hJ'J)))}
    (hU : IsOpen U) (hUN : U ⊆ 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC) {z}
    (hz : z ∈ U) (hUS : ∀ w ∈ U, w ∈ 𝒜.deformationSlice (hII'.trans (hI'J'.trans hJ'J)) hJB ⁻¹'
        𝒜.deformationSupport I hJB K → w = z) (n : ℕ) :
    localHomologyAlong R hU hz hUS n ≫
      localHomologyMap R (𝒜.deformationSlice (hII'.trans (hI'J'.trans hJ'J)) hJB) subset_rfl n ≫
        localHomologyMap R
          ⟨fun p ↦ 𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0,
            continuous_deformationMap.comp (continuous_id.prodMk continuous_const)⟩
          (preimage_subset_iff.2 fun p hp ↦
            ((deformationMap_mem_deformationSupport_iff p 0).1 hp).1) n =
      (localHomologyIsoOfIsOpenEmbedding R hU.isOpenEmbedding_subtypeVal ⟨z, hz⟩ n).inv ≫
        localHomologyMap R (ContinuousMap.inclusion hUN)
          (S := {(⟨z, hz⟩ : U)})
          (T := Subtype.val ⁻¹' (𝒜.deformationSlice (hII'.trans (hI'J'.trans hJ'J)) hJB ⁻¹'
            𝒜.deformationSupport I hJB K))
          (by intro w hw; exact
            Subtype.ext (hUS w.val w.property (by simpa using hw))) n ≫
          localHomologyMap R (𝒜.deformationArrowSliceChart hII' hI'J' hJ'J hJB e hC)
            (preimage_subset_iff.2 fun p hp ↦
              (deformationSlice_deformationArrowSliceChart_mem_deformationSupport_iff hfst p).1
                hp) n ≫
            localHomologyMap R (𝒜.deformationSlice hI'J' (hJ'J.trans hJB)) subset_rfl n := by
  rw [← localHomologyMap_deformationMap_comp_deformationSlice 𝒜 hII' hI'J' hJ'J hJB e hC R hfst
      K n, reassoc_of% (localHomologyMap_comp R (ContinuousMap.inclusion hUN)
        ⟨Subtype.val, continuous_subtypeVal⟩ _ subset_rfl n),
    localHomologyAlong_def R hU hz hUS (by intro w hw; exact Subtype.ext (hUS _ w.property hw)),
    Category.assoc]
  -- The inclusion of `U` is the inclusion `U → N_e` followed by that of `N_e`.
  rfl

/-- **The map of local homology along `{0} × L_p` is determined by its components.** For a point
`p ∈ X`, a map `g` from the local homology of `E_(B ∖ I) × Y_IJ` along the finite set
`{0} × L_p = deformationSlice⁻¹ Z_{p}` to that of `D_(I',J',B)` along `Z_{p}` is the map induced
by the slice of `(I, J)` and the comparison map `deformationMap`, once at each point `z` of
`{0} × L_p` there are a chart `e` as above and an open set `U ⊆ N_e` meeting `{0} × L_p` only in
`z` on which the component of `g` at `z` (`TauCeti.localHomologyAlong`) is the inverse of the
excision isomorphism of `U` followed by the maps of the inclusion `U → N_e`, of
`deformationArrowSliceChart` and of the slice of `(I', J')`. -/
theorem localHomologyMap_deformationSlice_comp_localHomologyMap_deformationMap_eq (p : X) (n : ℕ)
    {g : localHomology R (𝒜.deformationSlice (hII'.trans (hI'J'.trans hJ'J)) hJB ⁻¹'
        𝒜.deformationSupport I hJB {p}) n ⟶
      localHomology R (𝒜.deformationSupport I' (hJ'J.trans hJB) {p}) n}
    (h : ∀ z ∈ 𝒜.deformationSlice (hII'.trans (hI'J'.trans hJ'J)) hJB ⁻¹'
        𝒜.deformationSupport I hJB {p},
      ∃ (e : OpenPartialHomeomorph (𝒜.regLocusSlice hI'J') (((α : ↥(I' \ I)) → E α) × H))
        (hC : ∀ y ∈ e.source, y ∈ 𝒜.regLocusSliceFootprint hI'J' ⁻¹' 𝒜.regLocusSlice hII' ↔
          (e y).1 = 0)
        (hfst : ∀ y ∈ e.source,
          (e y).1 = kuranishiSdiff 𝒜.kuranishi I I' (𝒜.regLocusSliceFootprint hI'J' y))
        (U : Set (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice (hII'.trans (hI'J'.trans hJ'J))))
        (hU : IsOpen U) (hUN : U ⊆ 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC)
        (hz : z ∈ U) (hUS : ∀ w ∈ U, w ∈ 𝒜.deformationSlice (hII'.trans (hI'J'.trans hJ'J)) hJB ⁻¹'
          𝒜.deformationSupport I hJB {p} → w = z),
        localHomologyAlong R hU hz hUS n ≫ g =
          (localHomologyIsoOfIsOpenEmbedding R hU.isOpenEmbedding_subtypeVal ⟨z, hz⟩ n).inv ≫
            localHomologyMap R (ContinuousMap.inclusion hUN)
              (S := {(⟨z, hz⟩ : U)})
              (T := Subtype.val ⁻¹' (𝒜.deformationSlice (hII'.trans (hI'J'.trans hJ'J)) hJB ⁻¹'
                𝒜.deformationSupport I hJB {p}))
              (by intro w hw; exact
                Subtype.ext (hUS w.val w.property (by simpa using hw))) n ≫
              localHomologyMap R (𝒜.deformationArrowSliceChart hII' hI'J' hJ'J hJB e hC)
                (preimage_subset_iff.2 fun q hq ↦
                  (deformationSlice_deformationArrowSliceChart_mem_deformationSupport_iff hfst
                    q).1 hq) n ≫
                localHomologyMap R (𝒜.deformationSlice hI'J' (hJ'J.trans hJB)) subset_rfl n) :
    localHomologyMap R (𝒜.deformationSlice (hII'.trans (hI'J'.trans hJ'J)) hJB) subset_rfl n ≫
        localHomologyMap R
          ⟨fun q ↦ 𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl q 0,
            continuous_deformationMap.comp (continuous_id.prodMk continuous_const)⟩
          (preimage_subset_iff.2 fun q hq ↦
            ((deformationMap_mem_deformationSupport_iff q 0).1 hq).1) n = g := by
  choose e hC hfst U hU hUN hz hUS hg using h
  refine localHomology_hom_ext_of_finite_of_localHomologyAlong R (U := fun z ↦ U z z.property)
    (fun z ↦ hU z z.property) (fun z ↦ hz z z.property) (fun z ↦ hUS z z.property) fun z ↦ ?_
  rw [hg, localHomologyAlong_comp_localHomologyMap_deformationMap_comp_deformationSlice R
    (hfst z z.property)]

end TauCeti.ImplicitAtlasWithBoundary
