/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Cotangent.Bundle.Induced.BalancedProduct
public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq
public import SymplecticGeometry.LinearAlgebra.Dual.PolynomialFunctions
public import TauCeti.Geometry.Lie.Subgroup.BalancedProduct
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Basic
import SymplecticGeometry.Geometry.Lie.GroupLieAlgebra.Normed
import SymplecticGeometry.Geometry.Lie.Subgroup.BalancedProduct
import SymplecticGeometry.Geometry.Symplectic.Cotangent.Bundle.Induced.Model
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm.SymplecticSlice
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.ProperAction.Orbit
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# The norm square of a moment map in a chart

Let a compact Hausdorff Lie group `G` act smoothly on a manifold `M` with a closed nondegenerate
`G`-invariant two-form `σ` and a coadjoint-equivariant moment map `μ`, and let `B` be a
nondegenerate `Ad`-invariant form on `𝔤`. This file shows that the norm square
`TauCeti.momentNormSq` of `μ` for `B` is a real polynomial in suitable coordinates around every
point, which is what the Łojasiewicz inequality for it needs.

The first step is about an induced space `Y = G ×_K Z` alone, for a closed subgroup `K`, a
finite-dimensional real vector space `Z` on which `K` acts, a point `z` fixed by `K`, and a
`K`-equivariant `f : Z → 𝔤*` with moment map `μ_Y [g, n] = Ad*_g (f n)`
(`TauCeti.CotangentBundle.balancedProductInducedMomentMap`). For a complement `C` of `𝔨` in `𝔤`,
the map `s (w, n) = [exp w, n]` from `C × Z` to `Y` is a local diffeomorphism at `(0, z)`
(`TauCeti.BalancedProduct.isLocalDiffeomorphAt_mk_mulInvariantExp`), and the norm square of
`μ_Y [exp w, n]` is `B^∨ (f n) (f n)`
(`TauCeti.CotangentBundle.dualForm_balancedProductInducedMomentMap_mk`). So if
`n ↦ B^∨ (f n) (f n)` is a polynomial function on `Z`, the norm square of `μ_Y` is a polynomial in
the chart given by a local inverse of `s` followed by a linear isomorphism onto a Euclidean space.

The second step reads the norm square of `μ` on the local normal form of Tau Ceti. A compact
group acts properly (`TauCeti.properSMul_of_compactSpace`), so the stabilizer `K = G_x` of a
point `x` is compact and has `Ad(K)`-invariant subspaces `𝔪`, `𝔮` of `𝔤` with
`𝔤_x ⊕ 𝔪 = 𝔤_{μ x}` and `𝔤_{μ x} ⊕ 𝔮 = 𝔤`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_subrepresentation_complements`), and
`exists_partialDiffeomorph_balancedProductInducedMomentMap_eq_symplecticSlice`, in the namespace
`TauCeti.CotangentBundle`, gives a partial diffeomorphism `Φ` from a neighbourhood of `x` into the
local model `Y = G ×_K (𝔪* × V)`, with `V` the symplectic slice at `x`, `Φ x = [1, 0]` and
`μ_Y ∘ Φ = μ`, for the fibre moment map `f = TauCeti.CotangentBundle.localModelMap`. That `f` is
polynomial (`TauCeti.CotangentBundle.dualForm_localModelMap_mem_polynomialFunctions`), so `Φ`
followed by the chart of the first step is the chart.

## Main results

* `CotangentBundle.exists_partialDiffeomorph_dualForm_balancedProductInducedMomentMap_eq_eval`,
  in the namespace `TauCeti`:
  near `[1, z]`, a smooth chart of `G ×_K Z` into a Euclidean space in which the norm square of
  `μ_Y` is a polynomial.
* `SymplecticGeometry.exists_partialDiffeomorph_momentNormSq_eq_eval`: around every point, a
  smooth chart into a Euclidean space in which the norm square of `μ` is a polynomial.

## References

* [V. Guillemin and S. Sternberg][GuilleminSternberg1990]
* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985).
* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. 51 (2005),
  117–127, for the norm square of the moment map in a chart.
-/

public section


open Function MulAction TauCeti TauCeti.Lie TauCeti.CotangentBundle
open TauCeti.SmoothTwoForm.IsNondegenerate (SymplecticSliceModule)
open scoped Manifold ContDiff GroupLieAlgebra

noncomputable section

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {K : Subgroup G} [IsClosed (K : Set G)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MulAction K Z] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, Z) ∞ K Z]
  {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- **The norm square of the moment map of `G ×_K Z` is a polynomial in a chart.** Let `z ∈ Z` be
fixed by `K`, let `j : C → 𝔤` be injective with image a complement of the Lie algebra of `K`, let
`f : Z → 𝔤*` be `K`-equivariant, and let `B` be a nondegenerate `Ad`-invariant form on `𝔤` such
that `n ↦ B^∨ (f n) (f n)` is a polynomial function on `Z`, with `B^∨ = B.dualForm hB`. Then
`[1, z]` lies in the source of a smooth partial diffeomorphism `e` from `G ×_K Z` to a Euclidean
space `ℝ^d` in which the norm square of the moment map `μ_Y [g, n] = Ad*_g (f n)` is a real
polynomial `P` in the coordinates: `B^∨ (μ_Y y) (μ_Y y) = P (e y)` for every `y` in the source of
`e`. -/
theorem exists_partialDiffeomorph_dualForm_balancedProductInducedMomentMap_eq_eval
    {j : C →L[ℝ] E} (hj : Injective j)
    (hcompl : IsCompl (LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (LinearMap.range j.toLinearMap))
    {z : Z} (hz : ∀ k : K, k • z = z) {f : Z → E →L[ℝ] ℝ}
    (hfK : ∀ (k : K) (n : Z), f (k • n) = f n ∘L adjointContinuousLinearMap (I := I) (k : G)⁻¹)
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} (hB : B.Nondegenerate)
    (hBG : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hf : (fun n ↦ B.dualForm hB (f n : E →ₗ[ℝ] ℝ) (f n : E →ₗ[ℝ] ℝ)) ∈
      Module.polynomialFunctions ℝ Z) :
    letI := BalancedProduct.rightTranslationChartedSpace K Z I 𝓘(ℝ, Z) F
    ∃ (d : ℕ) (e : PartialDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × Z))
        𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (BalancedProduct K K.RightTranslation Z)
        (EuclideanSpace ℝ (Fin d)) ∞) (P : MvPolynomial (Fin d) ℝ),
      BalancedProduct.mk K (K.toRightTranslation 1) z ∈ e.source ∧ ∀ y ∈ e.source,
        B.dualForm hB (balancedProductInducedMomentMap G hfK y)
          (balancedProductInducedMomentMap G hfK y) = MvPolynomial.eval (e y) P := by
  let _ := BalancedProduct.rightTranslationChartedSpace K Z I 𝓘(ℝ, Z) F
  have := FiniteDimensional.of_injective j.toLinearMap hj
  -- Exponential coordinates `s (w, n) = [exp (j w), n]` on `G ×_K Z` near `[1, z]`.
  have hs : IsLocalDiffeomorphAt 𝓘(ℝ, C × Z) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × Z)) ∞
      (fun p : C × Z ↦
        BalancedProduct.mk K
          (K.toRightTranslation (mulInvariantExp (I := I) (j p.1 : GroupLieAlgebra I G))) p.2)
      (0, z) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact BalancedProduct.isLocalDiffeomorphAt_mk_mulInvariantExp (I := I) F hj hcompl hz
  let L := toEuclidean (E := C × Z)
  -- In the coordinates `L (w, n)` the norm square is `B^∨ (f n) (f n)`, a polynomial function.
  obtain ⟨P, hP⟩ := (EuclideanSpace.basisFun (Fin _) ℝ).toBasis.mem_polynomialFunctions_iff.1
    (Module.comp_linearMap_mem_polynomialFunctions
      (LinearMap.snd ℝ C Z ∘ₗ L.symm.toLinearMap) hf)
  refine ⟨_, hs.localInverse.trans (L.toPartialDiffeomorph (n := ∞)), P, ?_, fun y hy ↦ ?_⟩
  · rw [PartialDiffeomorph.trans_toPartialDiffeomorph_source]
    -- `mulInvariantExp_zero` is stated for `0 : 𝔤`, and `j 0 = 0` gives `0 : E`, its carrier.
    have h0 : mulInvariantExp (I := I) (G := G) (j 0 : GroupLieAlgebra I G) = 1 := by
      rw [map_zero]
      exact mulInvariantExp_zero (I := I) (G := G)
    have h := hs.localInverse_mem_source
    dsimp only at h
    rwa [h0] at h
  · rw [PartialDiffeomorph.trans_toPartialDiffeomorph_source] at hy
    have hP' := hP (L (hs.localInverse y))
    simp only [EuclideanSpace.basisFun_toBasis, PiLp.basisFun_equivFun, Function.comp_apply,
      LinearMap.comp_apply, LinearMap.snd_apply] at hP'
    rw [PartialDiffeomorph.coe_trans, Function.comp_apply]
    conv_lhs => rw [← hs.localInverse_right_inv hy]
    rw [dualForm_balancedProductInducedMomentMap_mk hfK hB hBG]
    simpa using hP'.symm

end TauCeti.CotangentBundle

namespace SymplecticGeometry

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [T2Space G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **The norm square of a moment map is a polynomial in a chart.** Let a compact Hausdorff Lie
group `G` act smoothly on `M`, let `σ` be a closed nondegenerate `G`-invariant two-form on `M` with
coadjoint-equivariant moment map `μ`, and let `B` be a nondegenerate `Ad`-invariant bilinear form
on `𝔤`. Then every `x : M` lies in the source of a smooth partial diffeomorphism `e` from `M` to
a Euclidean space `ℝ^d` in which the norm square `y ↦ B^∨ (μ y) (μ y)` (`momentNormSq`) is a real
polynomial `P` in the coordinates: `momentNormSq μ (B.toDual hB).symm y = P (e y)` for every `y` in
the source of `e`. -/
theorem exists_partialDiffeomorph_momentNormSq_eq_eval (hσc : σ.IsClosed)
    (hσ : σ.IsNondegenerate)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) σ = σ)
    (hμ : σ.IsEquivariantMomentMap μ) {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
    (hB : B.Nondegenerate)
    (hBG : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B) (x : M) :
    ∃ (d : ℕ) (e : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M
      (EuclideanSpace ℝ (Fin d)) ∞) (P : MvPolynomial (Fin d) ℝ),
      x ∈ e.source ∧ ∀ y ∈ e.source,
        momentNormSq μ (B.toDual hB).symm y = MvPolynomial.eval (e y) P := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : ProperSMul G M := properSMul_of_compactSpace G M
  have hc : IsCompact (stabilizer G x : Set G) := ProperSMul.isCompact_stabilizer x
  have hx : IsClosed (stabilizer G x : Set G) := hc.isClosed
  have : CompactSpace (stabilizer G x) := isCompact_iff_compactSpace.1 hc
  -- Invariant complements `𝔤_x ⊕ 𝔪 = 𝔤_{μ x}` and `𝔤_{μ x} ⊕ 𝔮 = 𝔤`, and a Lie group structure on
  -- the stabilizer by the closed-subgroup theorem.
  obtain ⟨𝔪, 𝔮, h𝔪, h𝔪', h𝔮⟩ := hσ.exists_subrepresentation_complements (fun g _ ↦ hσG g)
    (hμ.momentCocycle_eq_zero x) hc
  let d := EmbeddedLieSubgroupData.ofIsClosed (I := I) hx
  let _ := d.chartedSpace
  let _ := d.lieGroup
  let _ := d.contMDiffSMul (I'' := I) (M := G)
  have hι := d.injective_groupLieAlgebraMap_subtype
  have hrange := range_groupLieAlgebraMap_subtype_stabilizer (I' := I') d
  have := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := x) hσG
  let := strongDualCoadjointAction 𝔪
  have := contMDiffSMul_strongDualCoadjointAction
    (J := 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule)) (𝔪 := 𝔪)
  let := BalancedProduct.rightTranslationChartedSpace (stabilizer G x)
    (SymplecticSliceFiber 𝔪 hσ) I 𝓘(ℝ, SymplecticSliceFiber 𝔪 hσ)
    (lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule
  -- Tau Ceti's local normal form with the symplectic slice: `Φ` from a neighbourhood of `x` into
  -- the local model `Y`, with `μ_Y ∘ Φ = μ`.
  obtain ⟨Φ, hxΦ, hΦx, -, -, hΦμ⟩ :=
    exists_partialDiffeomorph_balancedProductInducedMomentMap_eq_symplecticSlice h𝔪 h𝔪' h𝔮 hι
      hrange hσ hσG hμ hσc
  have hpoly := dualForm_localModelMap_mem_polynomialFunctions (K := stabilizer G x)
    (SymplecticSliceModule.symplecticForm (I := I) (G := G) hσ (x := x))
    (LinearMap.toContinuousLinearMap (μ x) : E →L[ℝ] ℝ) (sliceComplementProjection h𝔪 h𝔪' h𝔮)
    (sliceIsotropyProjection h𝔪 h𝔪' h𝔮 hι hrange) hB
  -- A chart of the local model near `[1, 0]` in which the norm square is a polynomial, with
  -- exponential coordinates along the complement `𝔪 ⊕ 𝔮` of `𝔤_x`.
  obtain ⟨n, e', P, he'0, he'P⟩ :=
    exists_partialDiffeomorph_dualForm_balancedProductInducedMomentMap_eq_eval (I := I)
      (j := (𝔪.toSubmodule ⊔ 𝔮.toSubmodule).subtypeL) Subtype.val_injective
      (by
        rw [Submodule.toLinearMap_subtypeL, Submodule.range_subtype, hrange]
        exact isCompl_isotropy_sup h𝔪 h𝔪' h𝔮)
      (fun k ↦ smul_zero k) (localModelMap_smul_symplecticSlice h𝔪 h𝔪' h𝔮 hι hrange hσ hσG hμ)
      hB hBG hpoly
  refine ⟨n, Φ.trans e', P, ?_, fun y hy ↦ ?_⟩
  · rw [PartialDiffeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage, hΦx]
    exact ⟨hxΦ, he'0⟩
  rw [PartialDiffeomorph.trans_source] at hy
  rw [momentNormSq_toDual_symm_eq_dualForm, ← hΦμ y hy.1, he'P _ hy.2,
    PartialDiffeomorph.coe_trans, Function.comp_apply]

end SymplecticGeometry

end
