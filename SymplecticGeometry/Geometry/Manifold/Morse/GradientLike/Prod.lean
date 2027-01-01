/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike.Basic
public import TauCeti.Geometry.Manifold.IsManifold.Prod
public import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Prod.Gradient

/-!
# Gradient-like fields on a product

If `X` is gradient-like for `f` on `M` and `Y` is gradient-like for `g` on `N`
(`SymplecticGeometry.IsGradientLike`), and `f` and `g` are differentiable, then the product
field `(X, Y)` (`TauCeti.Manifold.prodVectorField`) is gradient-like for the separated sum
`f ∘ Prod.fst + g ∘ Prod.snd` on `M × N`. This is the gradient-like part of the product of two
Weinstein structures.

The product `M × N` is read in the product charts with values in the normed space `E × E'`
(`TauCeti.chartedSpaceProd` and `TauCeti.isManifold_chartedSpaceProd`, local instances), as in
Tau Ceti's `TauCeti.Geometry.Manifold.Morse.Prod`, so that the result combines with Tau Ceti's
statements on the critical points and Morse indices of separated sums in these charts.

## Main declarations

* `SymplecticGeometry.IsGradientLike.prodVectorField`: the product of gradient-like fields is
  gradient-like for the separated sum.

## Implementation notes

The witnesses are the product metric `Bundle.ContMDiffRiemannianMetric.prodTangentSpace` of the
two metrics and the function `min (δ₁ ∘ Prod.fst) (δ₂ ∘ Prod.snd)` of the two constants. For the
product metric, the gradient of the separated sum is the product of the gradients
(`TauCeti.Manifold.mgradient_comp_fst_add_comp_snd`), so the squared norms of the field and of
the gradient split into the sums of those of the factors, while its differential along `(X, Y)`
is `df(X) + dg(Y)` (`TauCeti.mvfderiv_comp_fst_add_comp_snd_apply`); the two inequalities then
add. These lemmas are stated for Mathlib's product model `𝓘(ℝ, E).prod 𝓘(ℝ, E')`, and the
proof passes to the model `𝓘(ℝ, E × E')` along `modelWithCornersSelf_prod`, as Tau Ceti's
`TauCeti.IsBottAdaptedPseudoGradient.prod` does.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017]
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Bundle
open scoped ContDiff Manifold

open TauCeti TauCeti.Manifold

namespace SymplecticGeometry

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N]
  {f : M → ℝ} {g : N → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {Y : (y : N) → TangentSpace 𝓘(ℝ, E') y}

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

namespace IsGradientLike

/-- **The product of gradient-like fields is gradient-like for the separated sum.** If `X` is
gradient-like for a differentiable `f` on `M` and `Y` for a differentiable `g` on `N`, then the
product field `(X, Y)` is gradient-like for `f ∘ Prod.fst + g ∘ Prod.snd` on `M × N`, in the
product charts with values in `E × E'`.

Differentiability cannot be dropped: a gradient-like field vanishes where its function is not
differentiable, while the separated sum is differentiable at no point over such a point, so
there its differential and gradient vanish while `(X, Y)` is `(0, Y y)`, which need not vanish. -/
theorem prodVectorField (hX : IsGradientLike f X) (hY : IsGradientLike g Y)
    (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f) (hg : MDifferentiable 𝓘(ℝ, E') 𝓘(ℝ) g) :
    IsGradientLike (f ∘ Prod.fst + g ∘ Prod.snd) (Manifold.prodVectorField X Y) := by
  obtain ⟨g₁, δ₁, hδ₁c, hδ₁, h₁⟩ := (isGradientLike_def f X).1 hX
  obtain ⟨g₂, δ₂, hδ₂c, hδ₂, h₂⟩ := (isGradientLike_def g Y).1 hY
  refine (isGradientLike_def _ _).2 ?_
  -- Tau Ceti's lemmas on products are stated for the product model `𝓘(ℝ, E).prod 𝓘(ℝ, E')`;
  -- generalize the model `𝓘(ℝ, E × E')` of the goal, to replace it by the product model.
  have key : ∀ (I' : ModelWithCorners ℝ (E × E') (E × E')) [IsManifold I' ∞ (M × N)],
      I' = 𝓘(ℝ, E).prod 𝓘(ℝ, E') →
      ∃ G : ContMDiffRiemannianMetric I' ∞ (E × E') (fun p : M × N ↦ TangentSpace I' p),
        ∃ δ : M × N → ℝ, Continuous δ ∧ (∀ p, 0 < δ p) ∧
          letI : RiemannianBundle (fun p : M × N ↦ TangentSpace I' p) := ⟨G.toRiemannianMetric⟩
          ∀ p, δ p * (G.inner p (Manifold.prodVectorField X Y p)
              (Manifold.prodVectorField X Y p) +
            ‖mgradient I' (f ∘ Prod.fst + g ∘ Prod.snd) p‖ ^ 2) ≤
              mvfderiv I' (f ∘ Prod.fst + g ∘ Prod.snd) p (Manifold.prodVectorField X Y p) := by
    intro I' _ hI
    subst hI
    refine ⟨g₁.prodTangentSpace g₂, fun p ↦ min (δ₁ p.1) (δ₂ p.2),
      (hδ₁c.comp continuous_fst).min (hδ₂c.comp continuous_snd),
      fun p ↦ lt_min (hδ₁ p.1) (hδ₂ p.2), fun p ↦ ?_⟩
    let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g₁.toRiemannianMetric⟩
    let : RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, E') y) := ⟨g₂.toRiemannianMetric⟩
    -- The product metric is the one that Tau Ceti's scoped instance builds from the factors.
    have hinst : (⟨(g₁.prodTangentSpace g₂).toRiemannianMetric⟩ :
        RiemannianBundle (fun p : M × N ↦ TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, E')) p)) =
        instRiemannianBundleProd := by
      rw [ContMDiffRiemannianMetric.prodTangentSpace_toRiemannianMetric]
      exact congrArg RiemannianBundle.mk riemannianBundleProd_g.symm
    have hgrad :
        letI : RiemannianBundle (fun p : M × N ↦ TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, E')) p) :=
          ⟨(g₁.prodTangentSpace g₂).toRiemannianMetric⟩
        mgradient (𝓘(ℝ, E).prod 𝓘(ℝ, E')) (f ∘ Prod.fst + g ∘ Prod.snd) p =
          Manifold.prodVectorField (mgradient 𝓘(ℝ, E) f) (mgradient 𝓘(ℝ, E') g) p := by
      rw [hinst]
      exact congrFun (mgradient_comp_fst_add_comp_snd hf hg) p
    rw [hgrad, (g₁.prodTangentSpace g₂).norm_sq,
      ContMDiffRiemannianMetric.prodTangentSpace_inner,
      ContMDiffRiemannianMetric.prodTangentSpace_inner,
      mvfderiv_comp_fst_add_comp_snd_apply (hf _) (hg _)]
    simp only [tangentSpaceProdEquiv_prodVectorField]
    rw [← g₁.norm_sq p.1 (mgradient 𝓘(ℝ, E) f p.1), ← g₂.norm_sq p.2 (mgradient 𝓘(ℝ, E') g p.2)]
    rw [Manifold.prodVectorField_fst, Manifold.prodVectorField_snd]
    have hA : 0 ≤ g₁.inner p.1 (X p.1) (X p.1) + ‖mgradient 𝓘(ℝ, E) f p.1‖ ^ 2 :=
      add_nonneg (g₁.toRiemannianMetric.inner_self_nonneg p.1 (X p.1)) (sq_nonneg _)
    have hB : 0 ≤ g₂.inner p.2 (Y p.2) (Y p.2) + ‖mgradient 𝓘(ℝ, E') g p.2‖ ^ 2 :=
      add_nonneg (g₂.toRiemannianMetric.inner_self_nonneg p.2 (Y p.2)) (sq_nonneg _)
    have h₁' := (mul_le_mul_of_nonneg_right (min_le_left (δ₁ p.1) (δ₂ p.2)) hA).trans (h₁ p.1)
    have h₂' := (mul_le_mul_of_nonneg_right (min_le_right (δ₁ p.1) (δ₂ p.2)) hB).trans (h₂ p.2)
    linarith
  exact key _ modelWithCornersSelf_prod

end IsGradientLike

end SymplecticGeometry

end
