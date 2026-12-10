/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Basic
import SymplecticGeometry.Geometry.Lie.GroupLieAlgebra.Normed
import SymplecticGeometry.Geometry.Lie.Subgroup.BalancedProduct
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.LocalModel.NormSq
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.LocalModel.OfPoint
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm
import TauCeti.Topology.Algebra.ProperAction.Basic
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# The norm square of a moment map in a chart

Let a compact Hausdorff Lie group `G` act smoothly on a manifold `M` with a closed nondegenerate
`G`-invariant two-form `σ` and a coadjoint-equivariant moment map `μ`, and let `B` be a
nondegenerate `Ad`-invariant form on `𝔤`. This file shows that the norm square
`TauCeti.momentNormSq` of `μ` for `B` is a real polynomial in suitable coordinates around every
point, which is what the Łojasiewicz inequality for it needs.

The proof reads the norm square on the local normal form of Tau Ceti. A compact group acts
properly (`TauCeti.properSMul_of_compactSpace`), so at a point `x` with stabilizer `K = G_x` the
linear normal form of
`SymplecticGeometry.LocalModelData.exists_linearNormalForm_ofPoint_of_isCompact_stabilizer`
feeds `TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`. It
gives a partial diffeomorphism `Φ` from a neighbourhood of `x` into the local model
`Y = G ×_K (𝔪* × V)`, with `Φ x = [1, 0]` and `μ_Y ∘ Φ = μ`, where `μ_Y` is the moment map
`TauCeti.CotangentBundle.balancedProductInducedMomentMap` of the fibre moment map
`f = TauCeti.CotangentBundle.localModelMap`. Let `𝔠 = 𝔪 ⊕ 𝔮` be the complement of `𝔨` in `𝔤`
that the normal form provides. The map `s (w, z) = [exp w, z]` from `𝔠 × (𝔪* × V)` to `Y` is a
local diffeomorphism at `0` (`TauCeti.BalancedProduct.isLocalDiffeomorphAt_mk_mulInvariantExp`),
and the norm square of `μ_Y [exp w, z]` is `B^∨ (f z) (f z)`
(`TauCeti.CotangentBundle.dualForm_balancedProductInducedMomentMap_mk`), a polynomial function of
`z` (`SymplecticGeometry.LocalModelData.dualForm_localModelMap_mem_polynomialFunctions`). So
`Φ` followed by a local inverse of `s` and a linear isomorphism onto a Euclidean space is the
chart.

## Main results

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
open scoped Manifold ContDiff GroupLieAlgebra

noncomputable section

namespace SymplecticGeometry

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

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
  -- The linear normal form at `x`, for the local model `D` at `x`.
  obtain ⟨𝔪, 𝔮, h𝔪, h𝔪', h𝔮, eV, eA, hK, hF, hj, hP𝔮, hC, hjν, e, he, he𝔪, he𝔮, heK⟩ :=
    LocalModelData.exists_linearNormalForm_ofPoint_of_isCompact_stabilizer hc hσ
      (fun g _ ↦ hσG g) hμ
  let d := EmbeddedLieSubgroupData.ofIsClosed (I := I) hx
  let _ := d.chartedSpace
  let _ := d.lieGroup
  let _ := d.contMDiffSMul (I'' := I) (M := G)
  let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ
    (hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) x)))
  let D := LocalModelData.ofPoint hσ (fun g _ ↦ hσG g) hμ d h𝔪 h𝔪' h𝔮 eV eA
  let := D.strongDual𝔪DistribMulAction
  let := D.repDistribMulAction
  have := D.smulCommClass_repDistribMulAction
  have := D.contMDiffSMul_repDistribMulAction
  have := D.contMDiffSMul_strongDual𝔪_prod
  let := BalancedProduct.rightTranslationChartedSpace (stabilizer G x) (StrongDual ℝ D.𝔪E × V) I
    𝓘(ℝ, StrongDual ℝ D.𝔪E × V) (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule
  have hf := (contDiff_localModelMap (K := stabilizer G x)
    (F := (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule) D.σ
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ) D.τ) D.proj𝔪
    D.proj𝔨).contMDiff
  -- Tau Ceti's local normal form: `Φ` from a neighbourhood of `x` into `Y`, with `μ_Y ∘ Φ = μ`.
  obtain ⟨Φ, hxΦ, hΦx, -, -, hΦμ⟩ := exists_partialDiffeomorph_balancedProductInducedMomentMap_eq
    (hf := hf) (hfK := D.localModelMap_smul) (hσK := D.mpullback_smul_localModelForm)
    (hμ := D.isMomentMap_localModelForm) hσc hσG hμ (hσ.nondegenerate_bilinFormAt x) rfl hK hF hj
    hP𝔮 hC hjν e he he𝔪 he𝔮 heK
  clear he he𝔪 he𝔮 heK hjν hP𝔮 hj hF hK
  -- Exponential coordinates `s (w, z) = [exp w, z]` on `Y` near `[1, 0]`, for the complement
  -- `𝔠 = 𝔪 ⊕ 𝔮` of `𝔨`.
  let 𝔠 := LinearMap.range ((D.𝔪.subtype : D.𝔪E →ₗ[ℝ] GroupLieAlgebra I G).coprod D.𝔮.subtype)
  let s : 𝔠 × (StrongDual ℝ D.𝔪E × V) →
      BalancedProduct (stabilizer G x) (stabilizer G x).RightTranslation (StrongDual ℝ D.𝔪E × V) :=
    fun p ↦ BalancedProduct.mk (stabilizer G x)
      ((stabilizer G x).toRightTranslation (mulInvariantExp (I := I) (p.1 : GroupLieAlgebra I G)))
      p.2
  have hs : IsLocalDiffeomorphAt 𝓘(ℝ, 𝔠 × (StrongDual ℝ D.𝔪E × V))
      𝓘(ℝ, ProperSMul.QuotientModelSpace
        (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule
        (E × (StrongDual ℝ D.𝔪E × V))) ∞ s 0 := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact BalancedProduct.isLocalDiffeomorphAt_mk_mulInvariantExp (I := I)
      (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G x)).toSubmodule (j := 𝔠.subtypeL)
      Subtype.val_injective
      (by rw [Submodule.toLinearMap_subtypeL, Submodule.range_subtype]; exact hC)
      (z := 0)
      fun k ↦ smul_zero k
  have hs0 : s 0 = BalancedProduct.mk (stabilizer G x) ((stabilizer G x).toRightTranslation 1) 0 :=
    by simp [s]
  let L := toEuclidean (E := 𝔠 × (StrongDual ℝ D.𝔪E × V))
  let e := (Φ.trans hs.localInverse).trans (L.toPartialDiffeomorph (n := ∞))
  have he (y : M) : y ∈ e.source ↔ y ∈ Φ.source ∧ Φ y ∈ hs.localInverse.source := by
    rw [PartialDiffeomorph.trans_toPartialDiffeomorph_source, PartialDiffeomorph.trans_source,
      Set.mem_inter_iff, Set.mem_preimage]
  have he_apply (y : M) : e y = L (hs.localInverse (Φ y)) := by
    simp [e]
  -- The norm square read in the coordinates `L (w, z)` is a polynomial function of them.
  obtain ⟨P, hP⟩ := (EuclideanSpace.basisFun (Fin _) ℝ).toBasis.mem_polynomialFunctions_iff.1
    (Module.comp_linearMap_mem_polynomialFunctions
      (LinearMap.snd ℝ 𝔠 (StrongDual ℝ D.𝔪E × V) ∘ₗ L.symm.toLinearMap)
      (D.dualForm_localModelMap_mem_polynomialFunctions hB))
  let f := localModelMap D.σ ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ) D.τ)
    D.proj𝔪 D.proj𝔨
  have hP' (v : EuclideanSpace ℝ (Fin _)) : MvPolynomial.eval v P =
      B.dualForm hB (f (L.symm v).2 : E →ₗ[ℝ] ℝ) (f (L.symm v).2 : E →ₗ[ℝ] ℝ) := by
    refine Eq.trans ?_ (hP v)
    congr 1
  refine ⟨_, e, P, (he x).2 ⟨hxΦ, hΦx ▸ hs0 ▸ hs.localInverse_mem_source⟩, fun y hy ↦ ?_⟩
  obtain ⟨hy, hyr⟩ := (he y).1 hy
  rw [momentNormSq_toDual_symm_eq_dualForm, ← hΦμ y hy, ← hs.localInverse_right_inv hyr,
    dualForm_balancedProductInducedMomentMap_mk hB D.localModelMap_smul hBG, he_apply, hP',
    ContinuousLinearEquiv.symm_apply_apply]

end SymplecticGeometry

end
