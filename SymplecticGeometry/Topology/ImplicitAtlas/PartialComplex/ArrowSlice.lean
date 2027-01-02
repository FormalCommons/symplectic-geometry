/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.Slice.ArrowHomotopy
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System

/-!
# The two ends of the homotopy of slices along an arrow agree in local homology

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
`deformationSlice⁻¹ Z_K`. Tau Ceti's `TauCeti.localHomologyMap_eq_of_homotopy`, the homology form
of `TopPair.Homotopy.singularChainComplexMap`, then gives the equality. The homotopy is not
equivariant, so this is a statement about local homology before invariants are taken.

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

variable {A : Type w} [DecidableEq A] {Γ : A → Type w} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)
  {I I' J' J B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
  {H : Type*} [TopologicalSpace H]
  (e : OpenPartialHomeomorph (𝒜.regLocusSlice hI'J') (((α : ↥(I' \ I)) → E α) × H))
  (hC : ∀ y ∈ e.source, y ∈ 𝒜.regLocusSliceFootprint hI'J' ⁻¹' 𝒜.regLocusSlice hII' ↔
    (e y).1 = 0)
  [Nonempty (𝒜.regLocusSliceFootprint hI'J' ⁻¹' 𝒜.regLocusSlice hII')]
  {𝓒 : Type u} [Category.{v} 𝓒] [HasCoproducts.{w} 𝓒] [Abelian 𝓒] (R : 𝓒)

variable {𝒜 hII' hI'J' hJ'J hJB e hC} in
/-- A point of `N_e` is sent into the support `Z_K ⊆ D_(I',J',B)` by the slice of `(I', J')`
after `deformationArrowSliceChart` only if the slice of `(I, J)` sends it into the support
`Z_K ⊆ D_(I,J,B)`. -/
theorem deformationSlice_mem_deformationSupport_of_deformationArrowSliceChart
    (hfst : ∀ y ∈ e.source,
      (e y).1 = kuranishiSdiff 𝒜.kuranishi I I' (𝒜.regLocusSliceFootprint hI'J' y))
    {K : Set X} {p : 𝒜.deformationArrowSliceDomain hII' hI'J' hJ'J hJB e hC}
    (hp : 𝒜.deformationSlice hI'J' (hJ'J.trans hJB)
      (𝒜.deformationArrowSliceChart hII' hI'J' hJ'J hJB e hC p) ∈
        𝒜.deformationSupport I' (hJ'J.trans hJB) K) :
    𝒜.deformationSlice (hII'.trans (hI'J'.trans hJ'J)) hJB p.val ∈
      𝒜.deformationSupport I hJB K := by
  rw [← deformationArrowSliceHomotopy_one hfst,
    mem_deformationSupport_deformationArrowSliceHomotopy_iff hfst,
    ← mem_deformationSupport_deformationArrowSliceHomotopy_iff hfst (0, p),
    deformationArrowSliceHomotopy_zero hfst, deformationMap_mem_deformationSupport_iff] at hp
  exact hp.1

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
          (preimage_subset_iff.2 fun _ hp ↦
            deformationSlice_mem_deformationSupport_of_deformationArrowSliceChart
              hfst hp) n ≫
        localHomologyMap R (𝒜.deformationSlice hI'J' (hJ'J.trans hJB)) subset_rfl n := by
  simp only [localHomologyMap_comp]
  refine localHomologyMap_eq_of_homotopy R
    { toContinuousMap := 𝒜.deformationArrowSliceHomotopy hII' hI'J' hJ'J hJB e hC hfst
      map_zero_left p := deformationArrowSliceHomotopy_zero hfst p
      map_one_left p := deformationArrowSliceHomotopy_one hfst p } ?_ _ _ n
  intro τ p hp h
  refine hp (deformationSlice_mem_deformationSupport_of_deformationArrowSliceChart hfst ?_)
  rw [← deformationArrowSliceHomotopy_one hfst,
    mem_deformationSupport_deformationArrowSliceHomotopy_iff hfst]
  exact (mem_deformationSupport_deformationArrowSliceHomotopy_iff hfst (τ, p)).1 h

end TauCeti.ImplicitAtlasWithBoundary
