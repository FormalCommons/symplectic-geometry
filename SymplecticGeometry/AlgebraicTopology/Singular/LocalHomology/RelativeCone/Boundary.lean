/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ManifoldWithBoundary
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory
import TauCeti.AlgebraicTopology.Singular.LocalHomology.PureKSheaf

/-!
# The connecting morphism of the relative cone

Let `N` be a subset of a space `M`, `Z` a monotone map from the compact subsets of a space `Y` to
the subsets of `M`, and `p = k + 1`. On a compact set `K`, the relative cone
`relativeConeKPresheafOf R N Z p` is the mapping cone of the map
`C_(p - •)(N, N ∖ Z K) ⟶ C_(p - •)(M, M ∖ Z K)` induced by the inclusion of `N`, and its mapping
cone sequence `C(M, M ∖ Z K) ⟶ cone ⟶ C(N, N ∖ Z K)⟦1⟧` is short exact (Tau Ceti's
`CategoryTheory.NatTrans.mappingConeInrShortComplex` and
`CategoryTheory.NatTrans.shortExact_mappingConeInrShortComplex`). The projection onto the shifted
first term, on cohomology in degree `0`, is a morphism of K-presheaves from the cohomology of the
cone to `K ↦ H_k(N, N ∖ Z K)`, `SymplecticGeometry.relativeConeHomologyZeroδ`. Topologically it is
the boundary map `H_p(M, (M ∖ Z K) ∪ N) ⟶ H_k(N, N ∖ Z K)`, with the sign of the connecting
morphisms of pairs and triples. Nothing here needs a manifold.

When `M` is a Hausdorff `(n + 1)`-manifold with boundary and `p` a point of `N` in `∂M`, the local
homology of `M` at `p` vanishes in every degree
(`SymplecticGeometry.isZero_localHomology_singleton_of_mem_boundary`), so the component of this
morphism at `{p}`, for the cone on `M`, identifies the cohomology of the cone with
`H_n(N, N ∖ {p})`.

## Main definitions

* `SymplecticGeometry.localChainKPresheafHomologyIsoOf`: the cohomology in degree `p - k` of
  `K ↦ C_(p - •)(M, M ∖ Z K)` is `K ↦ H_k(M, M ∖ Z K)`, for any support map `Z`.
* `SymplecticGeometry.relativeConeHomologyZeroδ R N Z k`: the connecting morphism of the relative
  cone, from its cohomology in degree `0` to `K ↦ H_k(N, N ∖ Z K)`.
* `SymplecticGeometry.relativeConeHomologyZeroBoundaryIso`: for `p ∈ N` a boundary point of `M`,
  the cohomology in degree `0` of the cone at `{p}` is `H_n(N, N ∖ {p}; S)`.
* `SymplecticGeometry.relativeConeHomologyZeroSheafStalkBoundaryIso`: for a tame boundary subset
  `N` and `p ∈ N`, the stalk at `p` of `relativeConeHomologyZeroSheaf S hN` is
  `H_n(N, N ∖ {p}; S)`. The lemma
  `SymplecticGeometry.germ_relativeConeHomologyZeroSheafStalkBoundaryIso_hom` computes it on
  germs.

## Main results

* `SymplecticGeometry.relativeConeHomologyZeroδ_exact`: the inclusion of the second term into the
  cone, on cohomology in degree `0`, followed by `relativeConeHomologyZeroδ`, is exact.
* `SymplecticGeometry.mono_relativeConeHomologyZeroδ_app` and
  `SymplecticGeometry.isIso_relativeConeHomologyZeroδ_app`: the component at `K` is a
  monomorphism when `H_p(M, M ∖ Z K)` vanishes, and an isomorphism when `H_k(M, M ∖ Z K)` vanishes
  too.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Lemma A.6.4 (Lemma A.6.3 in
  arXiv:1309.2370v4), which uses this boundary map.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set TopologicalSpace HomologicalComplex TauCeti
open scoped Manifold

universe w v u

namespace SymplecticGeometry

/-! ### The connecting morphism of the relative cone along a support map -/

section General

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M : Type w} [TopologicalSpace M] {Y : TopCat.{w}}

/-- **The cohomology of local chains along a support map is local homology.** For a monotone map
`Z` from the compact subsets of `Y` to the subsets of `M`, the cohomology in degree `i = p - k` of
the K-presheaf `K ↦ C_(p - •)(M, M ∖ Z K)` is the K-presheaf `K ↦ Hₖ(M, M ∖ Z K)`. Tau Ceti's
`TauCeti.localChainKPresheafHomologyIso` is the case of `Compacts.coeOrderHom`; the proof is
its proof. -/
def localChainKPresheafHomologyIsoOf (Z : Compacts Y →o Set M) (p : ℤ) (k : ℕ) {i : ℤ}
    (hi : p - k = i) :
    localChainKPresheaf R Z p ⋙ homologyFunctor A (ComplexShape.up ℤ) i ≅
      Z.monotone.functor.op ⋙ localHomologyFunctor R M k :=
  NatIso.ofComponents
    (fun K ↦ (localChainComplex R (Z K.unop)).extendHomologyIso
      (ComplexShape.embeddingUpIntLE p) hi)
    fun _ ↦ (extendHomologyIso_hom_naturality _ _ hi).trans
      (by rw [homologyMap_localChainRestriction]; rfl)

@[simp]
lemma localChainKPresheafHomologyIsoOf_hom_app (Z : Compacts Y →o Set M) (p : ℤ) (k : ℕ) {i : ℤ}
    (hi : p - k = i) (K : (Compacts Y)ᵒᵖ) :
    (localChainKPresheafHomologyIsoOf R Z p k hi).hom.app K =
      ((localChainComplex R (Z K.unop)).extendHomologyIso
        (ComplexShape.embeddingUpIntLE p) hi).hom :=
  (rfl)

@[simp]
lemma localChainKPresheafHomologyIsoOf_inv_app (Z : Compacts Y →o Set M) (p : ℤ) (k : ℕ) {i : ℤ}
    (hi : p - k = i) (K : (Compacts Y)ᵒᵖ) :
    (localChainKPresheafHomologyIsoOf R Z p k hi).inv.app K =
      ((localChainComplex R (Z K.unop)).extendHomologyIso
        (ComplexShape.embeddingUpIntLE p) hi).inv :=
  (rfl)

variable (N : Set M) (Z : Compacts Y →o Set M) (k : ℕ)

/-- **The connecting morphism of the relative cone.** For `N ⊆ M`, a monotone map `Z` from the
compact subsets of `Y` to the subsets of `M`, and `p = k + 1`, the morphism of K-presheaves on `Y`
from the cohomology in degree `0` of `relativeConeKPresheafOf R N Z p` to `K ↦ H_k(N, N ∖ Z K)`:
the projection of the cone onto its shifted first term `C_(p - •)(N, N ∖ Z K)⟦1⟧` (the second map
of Tau Ceti's `CategoryTheory.NatTrans.mappingConeInrShortComplex`) on cohomology in degree `0`,
followed by the identification of the cohomology of the shift in degree `0` with that of
`C_(p - •)(N, N ∖ Z K)` in degree `1`, which is `H_k(N, N ∖ Z K)`
(`localChainKPresheafHomologyIsoOf`).

A cocycle of the cone in degree `0` is a pair `(x, y)` of a `k`-cycle `x` of `(N, N ∖ Z K)` and a
`(k + 1)`-chain `y` of `(M, M ∖ Z K)` with `∂y = -x`; it is sent to the class of `-x = ∂y`. This is
the sign of the connecting morphisms of pairs and triples (`TopTriple.singularHomologyδ`), applied
to the class of `y`. -/
def relativeConeHomologyZeroδ :
    relativeConeKPresheafOf R N Z (k + 1) ⋙ homologyFunctor A (ComplexShape.up ℤ) 0 ⟶
      (relativeConeSupportOf N Z).monotone.functor.op ⋙ localHomologyFunctor R N k :=
  Functor.whiskerRight (NatTrans.mappingConeInrShortComplex
      (relativeConeInclusion R N Z (k + 1))).g (homologyFunctor A (ComplexShape.up ℤ) 0) ≫
    Functor.whiskerLeft (localChainKPresheaf R (relativeConeSupportOf N Z) (k + 1))
      ((homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso 1 0 1 (add_zero 1)).hom ≫
    (localChainKPresheafHomologyIsoOf R (relativeConeSupportOf N Z) (k + 1) k
      (by ring)).hom

lemma relativeConeHomologyZeroδ_def :
    relativeConeHomologyZeroδ R N Z k =
      Functor.whiskerRight (NatTrans.mappingConeInrShortComplex
          (relativeConeInclusion R N Z (k + 1))).g (homologyFunctor A (ComplexShape.up ℤ) 0) ≫
        Functor.whiskerLeft (localChainKPresheaf R (relativeConeSupportOf N Z) (k + 1))
          ((homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso 1 0 1 (add_zero 1)).hom ≫
        (localChainKPresheafHomologyIsoOf R (relativeConeSupportOf N Z) (k + 1) k
          (by ring)).hom :=
  (rfl)

/-- The component of `relativeConeHomologyZeroδ` at `K`: the projection of the cone at `K` onto
`C_(p - •)(N, N ∖ Z K)⟦1⟧` on cohomology in degree `0`, followed by the identification of the
cohomology of the shift with `H_k(N, N ∖ Z K)`. -/
lemma relativeConeHomologyZeroδ_app (K : (Compacts Y)ᵒᵖ) :
    (relativeConeHomologyZeroδ R N Z k).app K =
      homologyMap (CochainComplex.mappingCone.triangle
          ((relativeConeInclusion R N Z (k + 1)).app K)).mor₃ 0 ≫
        ((homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso 1 0 1 (add_zero 1)).hom.app _ ≫
        ((localChainComplex R (relativeConeSupportOf N Z K.unop)).extendHomologyIso
          (ComplexShape.embeddingUpIntLE (k + 1)) (by simp)).hom := by
  (rfl)

/-- **Exactness at the cohomology of the relative cone.** The inclusion of
`C_(p - •)(M, M ∖ Z K)` into the cone, on cohomology in degree `0`, followed by
`relativeConeHomologyZeroδ`, is exact at the cohomology in degree `0` of the cone. -/
theorem relativeConeHomologyZeroδ_exact :
    (ShortComplex.mk (Functor.whiskerRight (NatTrans.mappingConeInrShortComplex
        (relativeConeInclusion R N Z (k + 1))).f (homologyFunctor A (ComplexShape.up ℤ) 0))
      (relativeConeHomologyZeroδ R N Z k) (by
        rw [relativeConeHomologyZeroδ_def, ← Category.assoc, ← Functor.whiskerRight_comp,
          ShortComplex.zero, Functor.whiskerRight_zero, zero_comp])).Exact := by
  rw [ShortComplex.exact_iff_evaluation]
  intro K
  have hS := ((NatTrans.shortExact_mappingConeInrShortComplex
    (relativeConeInclusion R N Z (k + 1))).map_of_exact ((evaluation _ _).obj K)).homology_exact₂ 0
  refine ShortComplex.exact_of_iso ?_ hS
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (((homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso 1 0 1 (add_zero 1)).app
        ((localChainKPresheaf R (relativeConeSupportOf N Z) (k + 1)).obj K) ≪≫
      (localChainComplex R (relativeConeSupportOf N Z K.unop)).extendHomologyIso
        (ComplexShape.embeddingUpIntLE (k + 1)) (by simp)) ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact homologyFunctor_map ..
  · rw [Iso.refl_hom, Category.id_comp]
    -- both sides are those of `relativeConeHomologyZeroδ_app`, up to the components of a short
    -- complex mapped by `evaluation` and of a composite of isomorphisms
    exact relativeConeHomologyZeroδ_app R N Z k K

/-- The component of `relativeConeHomologyZeroδ` at `K` is a monomorphism when
`H_p(M, M ∖ Z K)` vanishes, `p = k + 1`. -/
theorem mono_relativeConeHomologyZeroδ_app {K : (Compacts Y)ᵒᵖ}
    (h : IsZero (localHomology R (Z K.unop) (k + 1))) :
    Mono ((relativeConeHomologyZeroδ R N Z k).app K) := by
  rw [relativeConeHomologyZeroδ_app]
  set φ := (relativeConeInclusion R N Z (k + 1)).app K
  have hT : (CochainComplex.mappingCone.triangleRotateShortComplex φ).ShortExact :=
    shortExact_of_degreewise_shortExact _ fun i ↦
      (CochainComplex.mappingCone.triangleRotateShortComplexSplitting φ i).shortExact
  have hL : ((localChainKPresheaf R Z (k + 1)).obj K).ExactAt 0 :=
    (localChainComplex_extend_exactAt_iff R _ _ _).2 fun j hj ↦ by
      obtain rfl : j = k + 1 := by omega
      exact h
  have : Mono (homologyMap (CochainComplex.mappingCone.triangle φ).mor₃ 0) :=
    (hT.homology_exact₂ 0).mono_g (hL.isZero_homology.eq_of_src _ _)
  have hiso := IsIso.comp_isIso' (inferInstance : IsIso
    (((homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso 1 0 1 (add_zero 1)).hom.app
      ((localChainKPresheaf R (relativeConeSupportOf N Z) (k + 1)).obj K))) (Iso.isIso_hom
    ((localChainComplex R (relativeConeSupportOf N Z K.unop)).extendHomologyIso
      (ComplexShape.embeddingUpIntLE (k + 1)) (j := k) (j' := 1) (by simp)))
  exact mono_comp' this (@IsIso.mono_of_iso _ _ _ _ _ hiso)

/-- **The connecting morphism of the relative cone is an isomorphism where `M` has no local
homology.** The component of `relativeConeHomologyZeroδ` at `K` is an isomorphism when
`H_p(M, M ∖ Z K)` and `H_k(M, M ∖ Z K)` both vanish, `p = k + 1`. -/
theorem isIso_relativeConeHomologyZeroδ_app {K : (Compacts Y)ᵒᵖ}
    (h : IsZero (localHomology R (Z K.unop) (k + 1)))
    (h' : IsZero (localHomology R (Z K.unop) k)) :
    IsIso ((relativeConeHomologyZeroδ R N Z k).app K) := by
  rw [relativeConeHomologyZeroδ_app]
  set φ := (relativeConeInclusion R N Z (k + 1)).app K
  have hT : (CochainComplex.mappingCone.triangleRotateShortComplex φ).ShortExact :=
    shortExact_of_degreewise_shortExact _ fun i ↦
      (CochainComplex.mappingCone.triangleRotateShortComplexSplitting φ i).shortExact
  have hL (i : ℤ) (hi : i = 0 ∨ i = 1) : ((localChainKPresheaf R Z (k + 1)).obj K).ExactAt i :=
    (localChainComplex_extend_exactAt_iff R _ _ _).2 fun j hj ↦ by
      obtain rfl | rfl : j = k + 1 ∨ j = k := by omega
      exacts [h, h']
  have := (quasiIsoAt_iff_isIso_homologyMap _ _).1
    (hT.quasiIsoAt_g 0 (hL 0 (.inl rfl)) fun j hj ↦ hL j (.inr (by simp at hj; omega)))
  exact IsIso.comp_isIso' this (IsIso.comp_isIso' inferInstance (Iso.isIso_hom _))

end General

/-! ### The relative cone at a point of the boundary -/

variable {M : Type w} [TopologicalSpace M] {N : Set M} {Λ : Type w} [Ring Λ]
  (S : ModuleCat.{w} Λ)

/-- The points of `N` that `N → M` sends to a point `p ∈ N` form the singleton `{⟨p, hp⟩}`. -/
lemma relativeConeSupportOf_coeOrderHom_singleton_of_mem {p : M} (hp : p ∈ N) :
    relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M)) {p} = {⟨p, hp⟩} := by
  ext x
  rw [relativeConeSupportOf_apply, mem_preimage, Compacts.coeOrderHom_apply, Compacts.coe_singleton,
    mem_singleton_iff, mem_singleton_iff, Subtype.ext_iff]

variable {n : ℕ} [T2Space M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

variable (N) in
/-- At a boundary point `p` of a Hausdorff `(n + 1)`-manifold with boundary `M`, the component at
`{p}` of the connecting morphism of the relative cone on `M` is an isomorphism: the local homology
of `M` at `p` vanishes. -/
theorem isIso_relativeConeHomologyZeroδ_app_singleton {p : M}
    (hp : p ∈ (𝓡∂ (n + 1)).boundary M) :
    IsIso ((relativeConeHomologyZeroδ S N (Compacts.coeOrderHom (TopCat.of M)) n).app
      (op {p})) := by
  refine isIso_relativeConeHomologyZeroδ_app S N _ n ?_ ?_ <;>
  · rw [unop_op, Compacts.coeOrderHom_apply, Compacts.coe_singleton]
    exact isZero_localHomology_singleton_of_mem_boundary S hp _

/-- **The cohomology of the relative cone at a boundary point.** Let `M` be a Hausdorff
`(n + 1)`-manifold with boundary, `N ⊆ M`, and `p ∈ N` a point of `∂M`. The cohomology in degree
`0` of the mapping cone of `C_(n + 1 - •)(N, N ∖ {p}) ⟶ C_(n + 1 - •)(M, M ∖ {p})` is
`H_n(N, N ∖ {p}; S)`, by the component at `{p}` of `relativeConeHomologyZeroδ`
(`isIso_relativeConeHomologyZeroδ_app_singleton`). -/
def relativeConeHomologyZeroBoundaryIso {p : M} (hpb : p ∈ (𝓡∂ (n + 1)).boundary M)
    (hp : p ∈ N) :
    ((relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1)).obj
        (op {p})).homology 0 ≅ localHomology S {(⟨p, hp⟩ : N)} n :=
  haveI := isIso_relativeConeHomologyZeroδ_app_singleton N S hpb
  asIso ((relativeConeHomologyZeroδ S N (Compacts.coeOrderHom (TopCat.of M)) n).app (op {p})) ≪≫
    eqToIso (congrArg (fun s ↦ localHomology S s n)
      (relativeConeSupportOf_coeOrderHom_singleton_of_mem hp))

lemma relativeConeHomologyZeroBoundaryIso_def {p : M} (hpb : p ∈ (𝓡∂ (n + 1)).boundary M)
    (hp : p ∈ N) :
    relativeConeHomologyZeroBoundaryIso S hpb hp =
      haveI := isIso_relativeConeHomologyZeroδ_app_singleton N S hpb
      asIso ((relativeConeHomologyZeroδ S N (Compacts.coeOrderHom (TopCat.of M)) n).app
          (op {p})) ≪≫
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
@[reassoc (attr := simp)]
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
