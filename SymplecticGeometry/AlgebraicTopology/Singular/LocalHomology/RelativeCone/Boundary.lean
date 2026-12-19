/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ManifoldWithBoundary
import TauCeti.AlgebraicTopology.Singular.LocalHomology.PureKSheaf

/-!
# The cohomology sheaf of the relative cone at a point of the boundary subset

Let `M` be a Hausdorff `(n + 1)`-manifold with boundary and `N ⊆ M` a subset. At a point `p` of
`M`, the relative cone is the mapping cone of the map
`C_(n + 1 - •)(N, N ∖ {p}) ⟶ C_(n + 1 - •)(M, M ∖ {p})` induced by the inclusion of `N`. Its
mapping cone sequence `C(M, M ∖ {p}) ⟶ cone ⟶ C(N, N ∖ {p})⟦1⟧` is short exact. When `p` lies
in `∂M`, the local homology of `M` at `p` vanishes in every degree
(`SymplecticGeometry.isZero_localHomology_singleton_of_mem_boundary`), so the projection of the
cone onto `C(N, N ∖ {p})⟦1⟧` is an isomorphism on cohomology in degree `0`. This identifies the
cohomology of the cone with `H_n(N, N ∖ {p})`; topologically, the map is the boundary map
`H_(n+1)(M, (M ∖ {p}) ∪ N) ⟶ H_n(N, N ∖ {p})`.

## Main definitions

* `SymplecticGeometry.relativeConeHomologyZeroBoundaryIso`: for `p ∈ N` a boundary point of `M`,
  the cohomology in degree `0` of the cone at `{p}` is `H_n(N, N ∖ {p}; S)`.
* `SymplecticGeometry.relativeConeHomologyZeroSheafStalkBoundaryIso`: for a tame boundary subset
  `N` and `p ∈ N`, the stalk at `p` of `relativeConeHomologyZeroSheaf S hN` is
  `H_n(N, N ∖ {p}; S)`. The lemma
  `SymplecticGeometry.germ_relativeConeHomologyZeroSheafStalkBoundaryIso_hom` computes it on
  germs.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Lemma A.6.4 (Lemma A.6.3 in
  arXiv:1309.2370v4), which uses this boundary map.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set TopologicalSpace HomologicalComplex TauCeti
open scoped Manifold

universe w

namespace SymplecticGeometry

variable {M : Type w} [TopologicalSpace M] {N : Set M} {Λ : Type w} [Ring Λ]
  (S : ModuleCat.{w} Λ)

/-- The points of `N` that `N → M` sends to a point `p ∈ N` form the singleton `{⟨p, hp⟩}`. -/
lemma relativeConeSupportOf_coeOrderHom_singleton_of_mem {p : M} (hp : p ∈ N) :
    relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M)) {p} = {⟨p, hp⟩} := by
  ext x
  rw [relativeConeSupportOf_apply, mem_preimage, Compacts.coeOrderHom_apply, Compacts.coe_singleton,
    mem_singleton_iff, mem_singleton_iff, Subtype.ext_iff]

variable (N) in
/-- The projection of the relative cone at a point `p` onto the shifted relative chains of `N`,
`cone(C_(n + 1 - •)(N, N ∖ {p}) ⟶ C_(n + 1 - •)(M, M ∖ {p})) ⟶ C_(n + 1 - •)(N, N ∖ {p})⟦1⟧`,
on cohomology in degree `0`. -/
def relativeConeHomologyZeroToShift (n : ℕ) (p : M) :
    ((relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1)).obj
        (op {p})).homology 0 ⟶
      (((localChainKPresheaf S (relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M)))
        (n + 1)).obj (op {p}))⟦(1 : ℤ)⟧).homology 0 :=
  homologyMap (CochainComplex.mappingCone.triangleRotateShortComplex
    ((relativeConeInclusion S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1)).app
      (op {p}))).g 0

variable (N) in
lemma relativeConeHomologyZeroToShift_def (n : ℕ) (p : M) :
    relativeConeHomologyZeroToShift N S n p =
      homologyMap (CochainComplex.mappingCone.triangleRotateShortComplex
        ((relativeConeInclusion S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1)).app
          (op {p}))).g 0 :=
  (rfl)

variable {n : ℕ} [T2Space M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- At a boundary point `p` of `M`, the projection of the relative cone onto the shifted relative
chains of `N` is an isomorphism on cohomology in degree `0`: the relative chains of `M` at `p`
are acyclic. -/
theorem isIso_relativeConeHomologyZeroToShift {p : M} (hp : p ∈ (𝓡∂ (n + 1)).boundary M) :
    IsIso (relativeConeHomologyZeroToShift N S n p) := by
  let φ := (relativeConeInclusion S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1)).app (op {p})
  have hT : (CochainComplex.mappingCone.triangleRotateShortComplex φ).ShortExact :=
    shortExact_of_degreewise_shortExact _ fun i ↦
      (CochainComplex.mappingCone.triangleRotateShortComplexSplitting φ i).shortExact
  have hL (i : ℤ) : IsZero (((localChainKPresheaf S (Compacts.coeOrderHom (TopCat.of M))
      (n + 1)).obj (op {p})).homology i) :=
    ((localChainComplex_extend_exactAt_iff S _ _ _).2 fun k _ ↦ by
      rw [unop_op, Compacts.coeOrderHom_apply, Compacts.coe_singleton]
      exact isZero_localHomology_singleton_of_mem_boundary S hp k).isZero_homology
  rw [relativeConeHomologyZeroToShift_def]
  have : Mono (homologyMap (CochainComplex.mappingCone.triangleRotateShortComplex φ).g 0) :=
    (hT.homology_exact₂ 0).mono_g ((hL 0).eq_of_src _ _)
  have : Epi (homologyMap (CochainComplex.mappingCone.triangleRotateShortComplex φ).g 0) :=
    (hT.homology_exact₃ 0 1 rfl).epi_f ((hL 1).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi
    (homologyMap (CochainComplex.mappingCone.triangleRotateShortComplex φ).g 0)

/-- **The cohomology of the relative cone at a boundary point.** Let `M` be a Hausdorff
`(n + 1)`-manifold with boundary, `N ⊆ M`, and `p ∈ N` a point of `∂M`. The cohomology in degree
`0` of the mapping cone of `C_(n + 1 - •)(N, N ∖ {p}) ⟶ C_(n + 1 - •)(M, M ∖ {p})` is
`H_n(N, N ∖ {p}; S)`: the projection of the cone onto `C_(n + 1 - •)(N, N ∖ {p})⟦1⟧` is an
isomorphism on cohomology (`isIso_relativeConeHomologyZeroToShift`), and the cohomology in degree
`0` of the shift is that of `C_(n + 1 - •)(N, N ∖ {p})` in degree `1`, which is
`H_n(N, N ∖ {p})`. -/
def relativeConeHomologyZeroBoundaryIso {p : M} (hpb : p ∈ (𝓡∂ (n + 1)).boundary M)
    (hp : p ∈ N) :
    ((relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1)).obj
        (op {p})).homology 0 ≅ localHomology S {(⟨p, hp⟩ : N)} n :=
  haveI := isIso_relativeConeHomologyZeroToShift S (N := N) hpb
  asIso (relativeConeHomologyZeroToShift N S n p) ≪≫
    ((HomologicalComplex.homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0).shiftIso
      1 0 1 (add_zero 1)).app _ ≪≫
    (localChainComplex S _).extendHomologyIso (ComplexShape.embeddingUpIntLE (n + 1))
      (j := n) (j' := 1) (by simp) ≪≫
    eqToIso (congrArg (fun s ↦ localHomology S s n)
      (relativeConeSupportOf_coeOrderHom_singleton_of_mem hp))

lemma relativeConeHomologyZeroBoundaryIso_def {p : M} (hpb : p ∈ (𝓡∂ (n + 1)).boundary M)
    (hp : p ∈ N) :
    relativeConeHomologyZeroBoundaryIso S hpb hp =
      haveI := isIso_relativeConeHomologyZeroToShift S (N := N) hpb
      asIso (relativeConeHomologyZeroToShift N S n p) ≪≫
        ((HomologicalComplex.homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0).shiftIso
          1 0 1 (add_zero 1)).app _ ≪≫
        (localChainComplex S _).extendHomologyIso (ComplexShape.embeddingUpIntLE (n + 1))
          (j := n) (j' := 1) (by simp) ≪≫
        eqToIso (congrArg (fun s ↦ localHomology S s n)
          (relativeConeSupportOf_coeOrderHom_singleton_of_mem hp)) :=
  (rfl)

/-- **The stalk of the cohomology sheaf of the relative cone at a point of `N`.** For a Hausdorff
`(n + 1)`-manifold with boundary `M`, a tame boundary subset `N`, coefficients in a module `S` and
`p ∈ N`, the stalk at `p` of `relativeConeHomologyZeroSheaf S hN` is `H_n(N, N ∖ {p}; S)`:
`relativeConeHomologyZeroSheafStalkIso` followed by `relativeConeHomologyZeroBoundaryIso`. -/
def relativeConeHomologyZeroSheafStalkBoundaryIso (hN : IsTameBoundarySubset n N) {p : M}
    (hp : p ∈ N) :
    (relativeConeHomologyZeroSheaf S hN).presheaf.stalk p ≅
      localHomology S {(⟨p, hp⟩ : N)} n :=
  relativeConeHomologyZeroSheafStalkIso S hN p ≪≫
    relativeConeHomologyZeroBoundaryIso S (hN.subset_boundary hp) hp

lemma relativeConeHomologyZeroSheafStalkBoundaryIso_def (hN : IsTameBoundarySubset n N) {p : M}
    (hp : p ∈ N) :
    relativeConeHomologyZeroSheafStalkBoundaryIso S hN hp =
      relativeConeHomologyZeroSheafStalkIso S hN p ≪≫
        relativeConeHomologyZeroBoundaryIso S (hN.subset_boundary hp) hp :=
  (rfl)

/-- `relativeConeHomologyZeroSheafStalkBoundaryIso` sends the germ at `p ∈ N` of a section over
`U` to its component on `{p}`, in the cohomology in degree `0` of the cone on `{p}`, followed by
`relativeConeHomologyZeroBoundaryIso`. -/
@[reassoc]
lemma germ_relativeConeHomologyZeroSheafStalkBoundaryIso_hom (hN : IsTameBoundarySubset n N)
    {p : M} (hp : p ∈ N) (U : Opens M) (hpU : p ∈ U) :
    (relativeConeHomologyZeroSheaf S hN).presheaf.germ U p hpU ≫
        (relativeConeHomologyZeroSheafStalkBoundaryIso S hN hp).hom =
      eqToHom (congrArg (fun P ↦ P.obj (op U)) (relativeConeHomologyZeroSheaf_presheaf S hN)) ≫
        (relativeConeHomologyZeroKSheaf S hN).obj.kRestrict U {p} (singleton_subset_iff.2 hpU) ≫
        eqToHom (congrArg (fun P ↦ P.obj (op {p})) (relativeConeHomologyZeroKSheaf_obj S hN)) ≫
        (relativeConeHomologyZeroBoundaryIso S (hN.subset_boundary hp) hp).hom := by
  rw [relativeConeHomologyZeroSheafStalkBoundaryIso_def, Iso.trans_hom,
    germ_relativeConeHomologyZeroSheafStalkIso_hom_assoc]

end SymplecticGeometry

end
