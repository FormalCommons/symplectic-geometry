/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.LocalModel.Descent

/-!
# The moment map of the local model, on `G × (A × V)` and on `G ×_K (A × V)`

Let `G` be a real Lie group with Lie algebra `𝔤`, acting on `G × (A × V)` by left multiplication
of the first factor, `g • (h, p) = (g * h, p)`: the statements take any such action, together
with this equation, and `SymplecticGeometry.prodFstMulAction` is one. For the covectors
`ν (η, v) = τ + ι𝔪 η + ι𝔥 (μ_V v)` of the Marle–Guillemin–Sternberg local model, the map
`μ (g, p) = Ad*_g (ν p)` is a coadjoint-equivariant moment map of the local model's two-form on
`G × (A × V)`. This is the case of the local model of
`TauCeti.CotangentBundle.isEquivariantMomentMap_inducedForm`, in
`SymplecticGeometry/Geometry/Symplectic/Cotangent/Bundle/Induced/Basic.lean`.

The last part of the file states, for the local model, the values of Tau Ceti's moment map
`TauCeti.CotangentBundle.balancedProductInducedMomentMap`, `[g, p] ↦ Ad*_g (ν p)`, on the balanced
product `G ×_K (A × V)`. Tau Ceti's
`TauCeti.CotangentBundle.isEquivariantMomentMap_balancedProductInducedForm` makes it an
equivariant moment map of the descended form
`TauCeti.CotangentBundle.balancedProductInducedForm`, and its equivariance needs no smooth
structure (`TauCeti.CotangentBundle.balancedProductInducedMomentMap_smul`).

## Main results

* `SymplecticGeometry.LocalModelData.isEquivariantMomentMap_form`: the case of the local model's
  form.
* `SymplecticGeometry.LocalModelData.balancedProductInducedMomentMap_mk_zero`: the values of the
  moment map of the local model on `G ×_K (A × V)` along the zero section.

## References

* [V. Guillemin and S. Sternberg][GuilleminSternberg1990]
* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985).
-/

public section

open TauCeti TauCeti.Lie TauCeti.Manifold TauCeti.CotangentBundle
open scoped Manifold ContDiff

noncomputable section

namespace SymplecticGeometry

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-! ### The local model -/

namespace LocalModelData

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Subgroup G} [IsClosed (K : Set G)] [CompactSpace K] [FiniteDimensional ℝ F]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  (D : LocalModelData (I := I) K (F := F) V A)

/-- **The moment map of the local model's form on `G × (A × V)`.** For an action of `G` by left
multiplication of the first factor, `g • (h, p) = (g * h, p)`, the map
`(g, p) ↦ Ad*_g (D.covector p)` is a coadjoint-equivariant moment map of `D.form`. -/
theorem isEquivariantMomentMap_form [T2Space G] [I.Boundaryless]
    [MulAction G (G × (A × V))]
    [ContMDiffSMul I (I.prod 𝓘(ℝ, A × V)) ∞ G (G × (A × V))]
    (hsmul : ∀ (g : G) (q : G × (A × V)), g • q = (g * q.1, q.2)) :
    SmoothTwoForm.IsEquivariantMomentMap D.form
      fun q : G × (A × V) ↦ coadjointRepresentation ℝ I G q.1 (D.covector q.2) := by
  rw [form_eq_inducedForm_of_contMDiff_apply]
  exact isEquivariantMomentMap_inducedForm hsmul D.contMDiff_covector_apply _

/-! ### The moment map on `G ×_K (A × V)` -/

/-- Along the zero section, the moment map of the local model is `[g, 0, 0] ↦ Ad*_g τ`. -/
theorem balancedProductInducedMomentMap_mk_zero (g : G) :
    letI := D.fiberDistribMulAction
    balancedProductInducedMomentMap G D.covectorCLM_smul
        (BalancedProduct.mk K (K.toRightTranslation g) ((0 : A), (0 : V))) =
      coadjointRepresentation ℝ I G g D.τ := by
  let := D.fiberDistribMulAction
  rw [balancedProductInducedMomentMap_mk, toLinearMap_covectorCLM, ← Prod.zero_eq_mk, covector_zero]

end LocalModelData

end SymplecticGeometry

end
