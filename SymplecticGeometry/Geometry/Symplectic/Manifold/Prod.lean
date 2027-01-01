/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.IsManifold.Prod
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Prod
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# Pull-backs of the product form, and the product form over `𝓘(ℝ, E × F)`

For two-forms `σ` on `M` and `τ` on `N` and an element `g` of a monoid acting smoothly on both,
`TauCeti.SmoothTwoForm.mpullback_smul_prod` says that if `g` preserves `σ` and `τ`, it preserves
the product form `σ.prod τ` for the diagonal action on `M × N`. This is the naturality of the
product form, `TauCeti.SmoothTwoForm.mpullback_prodMap_prod`, for the product map `g × g`, which is
the diagonal action of `g`. The proof is the one of the field `mpullback_smul` in Tau Ceti's
`TauCeti.SmoothTwoForm.HamiltonianTorusData.prod`
(`TauCeti/Geometry/Symplectic/Hamiltonian/EquivariantMomentMap/Torus.lean`), for any monoid in
place of a torus.

On a slice `x ↦ (x, c)` of `M × N` the product form restricts to `σ`
(`TauCeti.SmoothTwoForm.mpullback_prodMk_left_prod`), by Tau Ceti's
`TauCeti.SmoothTwoForm.mpullback_prod`, the pull-back of the product form along a map into the
product.

For manifolds `M` and `N` modelled on normed spaces `E` and `F`, Tau Ceti's product form lives
over the product model `𝓘(ℝ, E).prod 𝓘(ℝ, F)`. In the product charts `TauCeti.chartedSpaceProd`,
`M × N` is also a manifold over `𝓘(ℝ, E × F)` (`TauCeti.isManifold_chartedSpaceProd`); the two
models are equal (`modelWithCornersSelf_prod`) but not definitionally, and both tangent spaces are
`E × F`. `TauCeti.SmoothTwoForm.prodSelf` is the product form read over `𝓘(ℝ, E × F)`, with the
same values (`TauCeti.SmoothTwoForm.prodSelf_apply`,
`TauCeti.SmoothTwoForm.eval₂_prodSelf_mk`), and it is symplectic when both factors are
(`TauCeti.SmoothTwoForm.IsSymplectic.prodSelf`). Its smoothness over `𝓘(ℝ, E × F)` and its
symplecticity are transferred from the product model through a model `I₀` equal to it, which is
then substituted, as in Tau Ceti's `TauCeti.Manifold.contMDiff_prodVectorField_chartedSpaceProd`.

For closed forms `σ` and `τ` and smooth Liouville fields `X` of `σ` and `Y` of `τ`, the product
field `(X, Y)` is a Liouville field of the product form (`TauCeti.IsLiouvilleVectorField.prod`):
its interior product with `pr₁^* σ + pr₂^* τ` is `pr₁^* (ι_X σ) + pr₂^* (ι_Y τ)`
(`TauCeti.SmoothTwoForm.interior_prodVectorField_prod_of_interior_eq`), a primitive of the
product form (`TauCeti.SmoothTwoForm.mextDeriv_mpullback_fst_add_mpullback_snd`). The same holds
for `prodSelf σ τ` over `𝓘(ℝ, E × F)` (`TauCeti.IsLiouvilleVectorField.prodSelf`), again through
a model `I₀` equal to the product model.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Monoid G]
  {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [MulAction G M] [MulAction G N] [ContMDiffSMul IG I ∞ G M] [ContMDiffSMul IG J ∞ G N]

/-- **The diagonal action preserves the product form.** If `g` preserves the two-forms `σ` on `M`
and `τ` on `N`, it preserves the product form `σ.prod τ` on `M × N` for the diagonal action. -/
theorem mpullback_smul_prod {σ : SmoothTwoForm I M} {τ : SmoothTwoForm J N} (g : G)
    (hσ : SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := IG) g) σ = σ)
    (hτ : SmoothForm.mpullback (fun y : N ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := IG) g) τ = τ) :
    SmoothForm.mpullback (fun p : M × N ↦ g • p)
      (ContMDiffSMul.contMDiff_const_smul (I := IG) g) (σ.prod τ) = σ.prod τ := by
  have hg := mpullback_prodMap_prod (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := I) g)
    (ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := J) g) σ τ
  rw [hσ, hτ] at hg
  -- On `M × N`, `g` acts by definition as the product map of its actions on the factors.
  exact hg

/-- The product form `σ ⊕ τ` restricts to `σ` on each slice `x ↦ (x, c)` of `M × N`: the pull-back
of `pr₂^* τ` along a slice vanishes, since `pr₂` is constant on it. -/
theorem mpullback_prodMk_left_prod (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) (c : N) :
    SmoothForm.mpullback (fun x : M ↦ (x, c)) (contMDiff_id.prodMk contMDiff_const)
      (σ.prod τ) = σ := by
  simp only [mpullback_prod, Function.comp_def, SmoothForm.mpullback_const, add_zero]
  exact SmoothForm.mpullback_eq_self_of_eq_id _ rfl σ

end TauCeti.SmoothTwoForm

/-! ### The product form over the model `𝓘(ℝ, E × F)` -/

namespace TauCeti.SmoothTwoForm

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

/-- The product form `σ.prod τ` is smooth over any model `I₀` of `M × N` equal to the product model
`𝓘(ℝ, E).prod 𝓘(ℝ, F)`. -/
private theorem isSmoothForm_prod_of_eq (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (τ : SmoothTwoForm 𝓘(ℝ, F) N) (I₀ : ModelWithCorners ℝ (E × F) (E × F))
    (hI : I₀ = 𝓘(ℝ, E).prod 𝓘(ℝ, F)) [IsManifold I₀ ∞ (M × N)] :
    IsSmoothForm I₀ ∞ (σ.prod τ).val := by
  subst hI
  exact (σ.prod τ).isSmoothForm

/-- The product form `pr₁^* σ + pr₂^* τ` of two-forms `σ` on `M` and `τ` on `N`, over the model
`𝓘(ℝ, E × F)` of `M × N` in the product charts `TauCeti.chartedSpaceProd`: Tau Ceti's product
form `σ.prod τ`, which is over the product model `𝓘(ℝ, E).prod 𝓘(ℝ, F)`, read over `𝓘(ℝ, E × F)`;
both tangent spaces of `M × N` are `E × F`. -/
noncomputable def prodSelf (σ : SmoothTwoForm 𝓘(ℝ, E) M) (τ : SmoothTwoForm 𝓘(ℝ, F) N) :
    SmoothTwoForm 𝓘(ℝ, E × F) (M × N) :=
  ⟨(σ.prod τ).val,
    (isSmoothForm_prod_of_eq σ τ _ modelWithCornersSelf_prod).mem_smoothBundleForms⟩

/-- The form `prodSelf σ τ` has, at each point, the value of Tau Ceti's product form
`σ.prod τ`. -/
theorem prodSelf_apply (σ : SmoothTwoForm 𝓘(ℝ, E) M) (τ : SmoothTwoForm 𝓘(ℝ, F) N) (p : M × N) :
    (prodSelf σ τ).val p = (σ.prod τ).val p :=
  (rfl)

/-- The form `prodSelf σ τ` on pairs of tangent vectors: `((a, c), (b, d)) ↦ σ(a, b) + τ(c, d)`. -/
theorem eval₂_prodSelf_mk (σ : SmoothTwoForm 𝓘(ℝ, E) M) (τ : SmoothTwoForm 𝓘(ℝ, F) N) (p : M × N)
    (a b : TangentSpace 𝓘(ℝ, E) p.1) (c d : TangentSpace 𝓘(ℝ, F) p.2) :
    (prodSelf σ τ).eval₂ p (a, c) (b, d) = σ.eval₂ p.1 a b + τ.eval₂ p.2 c d :=
  -- The pairs are elaborated in `E × F`, not in the tangent space, so `eval₂_apply` and
  -- `prodSelf_apply` do not rewrite; the two sides evaluate the same value `(σ.prod τ).val p`.
  (SmoothBundleForm.eval₂_apply (prodSelf σ τ) p (a, c) (b, d)).trans <|
    (congrArg (fun φ ↦ φ ![(a, c), (b, d)]) (prodSelf_apply σ τ p)).trans <|
      (SmoothBundleForm.eval₂_apply (σ.prod τ) p (a, c) (b, d)).symm.trans
        (eval₂_prod_mk σ τ p a b c d)

/-- A form over a model `I₀` of `M × N` equal to the product model `𝓘(ℝ, E).prod 𝓘(ℝ, F)`, with the
values of the product form of symplectic forms, is symplectic. -/
private theorem isSymplectic_of_val_eq_prod {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    {τ : SmoothTwoForm 𝓘(ℝ, F) N} (hσ : σ.IsSymplectic) (hτ : τ.IsSymplectic)
    (I₀ : ModelWithCorners ℝ (E × F) (E × F)) (hI : I₀ = 𝓘(ℝ, E).prod 𝓘(ℝ, F))
    [IsManifold I₀ ∞ (M × N)] (Ω : SmoothTwoForm I₀ (M × N)) (hΩ : Ω.val = (σ.prod τ).val) :
    Ω.IsSymplectic := by
  subst hI
  obtain rfl : Ω = σ.prod τ := Subtype.ext hΩ
  exact hσ.prod hτ

/-- **The product of symplectic manifolds is symplectic**, over the model `𝓘(ℝ, E × F)`. -/
theorem IsSymplectic.prodSelf {σ : SmoothTwoForm 𝓘(ℝ, E) M} {τ : SmoothTwoForm 𝓘(ℝ, F) N}
    (hσ : σ.IsSymplectic) (hτ : τ.IsSymplectic) : (prodSelf σ τ).IsSymplectic :=
  isSymplectic_of_val_eq_prod hσ hτ _ modelWithCornersSelf_prod _ (funext (prodSelf_apply σ τ))

end TauCeti.SmoothTwoForm

/-! ### Products of Liouville vector fields -/

namespace TauCeti.IsLiouvilleVectorField

section Model

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {σ : SmoothTwoForm I M} {τ : SmoothTwoForm J N}
  {X : (x : M) → TangentSpace I x} {Y : (y : N) → TangentSpace J y}

/-- **Products of Liouville vector fields.** If `X` is a smooth Liouville vector field of the
closed form `σ` on `M` and `Y` one of the closed form `τ` on `N`, then the product field `(X, Y)`
is a Liouville vector field of the product form `pr₁^* σ + pr₂^* τ` on `M × N`. -/
theorem prod (hX : IsLiouvilleVectorField σ.val X) (hY : IsLiouvilleVectorField τ.val Y)
    (hσ : σ.IsClosed) (hτ : τ.IsClosed) (hXs : ContMDiff I I.tangent ∞ (T% X))
    (hYs : ContMDiff J J.tangent ∞ (T% Y)) :
    IsLiouvilleVectorField (σ.prod τ).val (Manifold.prodVectorField X Y) := by
  have hZ := Manifold.contMDiff_prodVectorField hXs hYs
  -- `ι_X σ` and `ι_Y τ` as smooth one-forms, primitives of `σ` and `τ`.
  have hXα : RoughForm.interior X σ.val = (σ.interiorₗ ⟨X, hXs⟩).val :=
    (SmoothTwoForm.coe_interiorₗ (σ := σ) ⟨X, hXs⟩).symm
  have hYβ : RoughForm.interior Y τ.val = (τ.interiorₗ ⟨Y, hYs⟩).val :=
    (SmoothTwoForm.coe_interiorₗ (σ := τ) ⟨Y, hYs⟩).symm
  have hdX := (isLiouvilleVectorField_iff_mextDeriv_interior_eq σ.mdifferentiable
    (hXs.mdifferentiable (by simp)) ((SmoothForm.isClosed_def _).1 hσ)).1 hX
  have hdY := (isLiouvilleVectorField_iff_mextDeriv_interior_eq τ.mdifferentiable
    (hYs.mdifferentiable (by simp)) ((SmoothForm.isClosed_def _).1 hτ)).1 hY
  rw [isLiouvilleVectorField_iff_mextDeriv_interior_eq (σ.prod τ).mdifferentiable
      (hZ.mdifferentiable (by simp))
      ((SmoothForm.isClosed_def _).1 (SmoothTwoForm.isClosed_prod hσ hτ)),
    SmoothTwoForm.interior_prodVectorField_prod_of_interior_eq hXα hYβ]
  exact SmoothTwoForm.mextDeriv_mpullback_fst_add_mpullback_snd (hXα ▸ hdX) (hYβ ▸ hdY)

end Model

section Self

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M} {τ : SmoothTwoForm 𝓘(ℝ, F) N}
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {Y : (y : N) → TangentSpace 𝓘(ℝ, F) y}

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

/-- **Products of Liouville vector fields**, over the model `𝓘(ℝ, E × F)`: if `X` is a smooth
Liouville vector field of the closed form `σ` on `M` and `Y` one of the closed form `τ` on `N`,
then the product field `(X, Y)` is a Liouville vector field of `SmoothTwoForm.prodSelf σ τ` on
`M × N`, in the product charts with values in `E × F`. -/
theorem prodSelf (hX : IsLiouvilleVectorField σ.val X) (hY : IsLiouvilleVectorField τ.val Y)
    (hσ : σ.IsClosed) (hτ : τ.IsClosed) (hXs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% X))
    (hYs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞ (T% Y)) :
    IsLiouvilleVectorField (SmoothTwoForm.prodSelf σ τ).val (Manifold.prodVectorField X Y) := by
  -- `𝓘(ℝ, E × F)` equals the product model but not definitionally, so the equality is used
  -- through a model `I₀`, which is then substituted.
  suffices ∀ I₀ : ModelWithCorners ℝ (E × F) (E × F), I₀ = 𝓘(ℝ, E).prod 𝓘(ℝ, F) →
      ∀ [IsManifold I₀ ∞ (M × N)] (Ω : SmoothTwoForm I₀ (M × N)), Ω.val = (σ.prod τ).val →
        IsLiouvilleVectorField Ω.val (Manifold.prodVectorField X Y) from
    this _ modelWithCornersSelf_prod _ (funext (SmoothTwoForm.prodSelf_apply σ τ))
  rintro I₀ rfl _ Ω hΩ
  obtain rfl : Ω = σ.prod τ := Subtype.ext hΩ
  exact hX.prod hY hσ hτ hXs hYs

end Self

end TauCeti.IsLiouvilleVectorField

end
