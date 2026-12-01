/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.LieGroup
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
import SymplecticGeometry.Geometry.Lie.ProdFstMulAction
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# The induced form on `G × N`: slices, values and an equivariant moment map

Let `G` be a real Lie group with Lie algebra `𝔤`, `N` a manifold with a two-form `β`, and
`f : N → 𝔤*` a smooth map. Tau Ceti's `TauCeti.CotangentBundle.inducedForm` is the two-form
`-d⟨f, θ⟩ + pr_N^* β` on `G × N`, with `θ` the left-invariant Maurer–Cartan form. This file adds
to Tau Ceti's API for it:

* `TauCeti.CotangentBundle.mpullback_prodMk_inducedForm`: on the slice `G × {p}` the induced form
  is the left-invariant Kirillov form of `f p`, since `pr_N` is constant there.
* The values of the induced form on left-trivialized tangent vectors, in terms of the derivative
  of `f`: `TauCeti.CotangentBundle.eval₂_inducedForm_prodVectorField` on product vector fields
  `(X_{ξᵢ}, Yᵢ)` with `X_{ξᵢ}` left-invariant, and
  `TauCeti.CotangentBundle.eval₂_inducedForm_of_tangentSpaceProdEquiv_eq` with Fréchet derivatives
  when `N` is a normed space. They follow from Tau Ceti's
  `TauCeti.CotangentBundle.eval₂_inducedForm`.
* `TauCeti.CotangentBundle.isEquivariantMomentMap_inducedForm`: for an action of `G` on `G × N`
  by left multiplication of the first factor, `(g, p) ↦ Ad*_g (f p)` is a coadjoint-equivariant
  moment map of the induced form. The moment map equation is Tau Ceti's
  `TauCeti.CotangentBundle.isMomentMap_inducedForm`, read through
  `TauCeti.InfinitesimalAction.fundamental_eq_prod_zero_of_smul_eq`; the equivariance holds because
  `Ad*` is a homomorphism.

## References

* [V. Guillemin and S. Sternberg][GuilleminSternberg1990]
* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985).
-/

public section

open Bundle SymplecticGeometry TauCeti.Manifold
open scoped Manifold ContDiff

noncomputable section

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {N : Type*} {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- On the slice `G × {p}`, the induced form `-d⟨f, θ⟩ + pr_N^* β` on `G × N` is the
left-invariant Kirillov form of `f p`: the term `pr_N^* β` vanishes there, as `pr_N` is constant
on the slice. -/
@[simp]
theorem mpullback_prodMk_inducedForm {f : N → E →L[ℝ] ℝ} (hf : ContMDiff J 𝓘(ℝ, E →L[ℝ] ℝ) ∞ f)
    (β : SmoothForm J N ℝ 2) (p : N) :
    SmoothForm.mpullback (fun g : G ↦ (g, p)) (contMDiff_id.prodMk contMDiff_const)
        (inducedForm I G β hf) =
      Module.Dual.leftInvariantKirillovForm (I := I) (G := G) (f p : E →ₗ[ℝ] ℝ) := by
  -- `Φ (g, f p)` and the left-invariant covector field of `f p` at `g` are covectors at `g` with
  -- the values `f p (d(L_{g⁻¹})_g v)`.
  have h : leftTrivialization I G ∘ Prod.map id f ∘ (fun g : G ↦ (g, p)) =
      Module.Dual.leftInvariantCovector (I := I) (G := G) (f p : E →ₗ[ℝ] ℝ) :=
    funext fun g ↦ CotangentBundle.ext
      (by
        simp only [Function.comp_apply, Prod.map_apply, id_eq, proj_leftTrivialization]
        exact (Module.Dual.proj_leftInvariantCovector _ g).symm) fun v ↦
      (leftTrivialization_snd_apply _ v).trans
        (Module.Dual.leftInvariantCovector_snd_apply (I := I) (G := G) _ g v).symm
  rw [inducedForm_def, neg_mextDerivₗ_inducedLiouvilleForm, map_add,
    SmoothForm.mpullback_prodMk_left_mpullback_snd, add_zero, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback]
  refine Eq.trans ?_ (Module.Dual.leftInvariantKirillovForm_eq_mpullback_symplecticForm _).symm
  simp only [h]

/-! ### The form on left-trivialized tangent vectors -/

/-- The induced form `-d⟨f, θ⟩ + pr_N^* β` on `G × N` on the product vector fields `(X_{ξᵢ}, Yᵢ)`
of left-invariant vector fields `X_{ξᵢ}` on `G` and vector fields `Yᵢ` on `N`: at `(g, p)` it is
`f p ⁅ξ₁, ξ₂⁆ - df_p (Y₁ p) ξ₂ + df_p (Y₂ p) ξ₁ + β_p (Y₁ p, Y₂ p)`. -/
theorem eval₂_inducedForm_prodVectorField {f : N → E →L[ℝ] ℝ}
    (hf : ContMDiff J 𝓘(ℝ, E →L[ℝ] ℝ) ∞ f) (β : SmoothForm J N ℝ 2) (g : G) (p : N)
    (ξ₁ ξ₂ : GroupLieAlgebra I G) (Y₁ Y₂ : Π y : N, TangentSpace J y) :
    (inducedForm I G β hf).eval₂
        (g, p) (prodVectorField (mulInvariantVectorField ξ₁) Y₁ (g, p))
        (prodVectorField (mulInvariantVectorField ξ₂) Y₂ (g, p)) =
      f p (⁅ξ₁, ξ₂⁆ : GroupLieAlgebra I G) - mvfderiv J f p (Y₁ p) ξ₂ +
        mvfderiv J f p (Y₂ p) ξ₁ + β.eval₂ p (Y₁ p) (Y₂ p) := by
  have h₁ := tangentSpaceProdEquiv_prodVectorField (mulInvariantVectorField ξ₁) Y₁ (g, p)
  have h₂ := tangentSpaceProdEquiv_prodVectorField (mulInvariantVectorField ξ₂) Y₂ (g, p)
  rw [tangentSpaceProdEquiv_apply] at h₁ h₂
  rw [eval₂_inducedForm hf, h₁, h₂, mfderiv_inv_mul_mulInvariantVectorField,
    mfderiv_inv_mul_mulInvariantVectorField]
  linear_combination (Module.Dual.kirillovForm_apply _ ξ₁ ξ₂).trans
    (congrFun (ContinuousLinearMap.coe_coe (f p)) _)

/-- **The induced form `-d⟨f, θ⟩ + pr_N^* β` on left-trivialized tangent vectors.** For `N` a
normed space `F`, at `(g, p)` the form pairs the tangent vectors `(d(L_g) ξᵢ, wᵢ)` to
`f p ⁅ξ₁, ξ₂⁆ - df_p w₁ ξ₂ + df_p w₂ ξ₁ + β_p (w₁, w₂)`. -/
theorem eval₂_inducedForm_of_tangentSpaceProdEquiv_eq {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → E →L[ℝ] ℝ}
    (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ f) (β : SmoothForm 𝓘(ℝ, F) F ℝ 2)
    {g : G} {p : F} {u₁ u₂ : TangentSpace (I.prod 𝓘(ℝ, F)) (g, p)} {ξ₁ ξ₂ : GroupLieAlgebra I G}
    {w₁ w₂ : F} (hu₁ : tangentSpaceProdEquiv (g, p) u₁ = (mulInvariantVectorField ξ₁ g, w₁))
    (hu₂ : tangentSpaceProdEquiv (g, p) u₂ = (mulInvariantVectorField ξ₂ g, w₂)) :
    (inducedForm I G β hf).eval₂ (g, p) u₁ u₂ =
      f p (⁅ξ₁, ξ₂⁆ : GroupLieAlgebra I G) - fderiv ℝ f p w₁ ξ₂ + fderiv ℝ f p w₂ ξ₁ +
        β.eval₂ p w₁ w₂ := by
  rw [tangentSpaceProdEquiv_apply] at hu₁ hu₂
  have hv₁ : u₁.1 = mulInvariantVectorField ξ₁ g := congrArg Prod.fst hu₁
  have hv₂ : u₂.1 = mulInvariantVectorField ξ₂ g := congrArg Prod.fst hu₂
  have hw₁ : u₁.2 = w₁ := congrArg Prod.snd hu₁
  have hw₂ : u₂.2 = w₂ := congrArg Prod.snd hu₂
  rw [eval₂_inducedForm hf, hv₁, hv₂, hw₁, hw₂, mfderiv_inv_mul_mulInvariantVectorField,
    mfderiv_inv_mul_mulInvariantVectorField]
  have hd (w : TangentSpace 𝓘(ℝ, F) p) (ξ : E) : mvfderiv 𝓘(ℝ, F) f p w ξ = fderiv ℝ f p w ξ :=
    congrArg (· ξ) (mvfderiv_eq_fderiv_apply f p w)
  linear_combination hd w₂ ξ₁ - hd w₁ ξ₂ + (Module.Dual.kirillovForm_apply _ ξ₁ ξ₂).trans
    (congrFun (ContinuousLinearMap.coe_coe (f p)) _)

/-! ### An equivariant moment map -/

/-- **An equivariant moment map of the induced form.** For an action of `G` on `G × N` by left
multiplication of the first factor, `g • (h, p) = (g * h, p)`, the map `(g, p) ↦ Ad*_g (f p)` is
a coadjoint-equivariant moment map of the induced form `-d⟨f, θ⟩ + pr_N^* β`, for every two-form
`β` on `N`. -/
theorem isEquivariantMomentMap_inducedForm [CompleteSpace E'] [T2Space G] [I.Boundaryless]
    [MulAction G (G × N)] [ContMDiffSMul I (I.prod J) ∞ G (G × N)]
    (hsmul : ∀ (g : G) (q : G × N), g • q = (g * q.1, q.2)) {f : N → E →L[ℝ] ℝ}
    (hf : ContMDiff J 𝓘(ℝ, E →L[ℝ] ℝ) ∞ f) (β : SmoothForm J N ℝ 2) :
    SmoothTwoForm.IsEquivariantMomentMap (inducedForm I G β hf)
      fun q : G × N ↦ Lie.coadjointRepresentation ℝ I G q.1 (f q.2 : E →ₗ[ℝ] ℝ) := by
  have h := isMomentMap_inducedForm (I := I) (G := G) (σ := β) hf
  rw [← InfinitesimalAction.fundamental_eq_prod_zero_of_smul_eq hsmul] at h
  exact
    { toIsMomentMap := h
      apply_smul g q := by
        rw [hsmul, map_mul]
        exact mul_apply_eq_comp _ _ _ }

end TauCeti.CotangentBundle

end
