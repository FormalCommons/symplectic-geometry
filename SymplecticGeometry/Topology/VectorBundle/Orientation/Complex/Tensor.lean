/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor
public import SymplecticGeometry.Topology.VectorBundle.TensorProduct.External
public import SymplecticGeometry.Topology.VectorBundle.FiniteTrivializingCover
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import SymplecticGeometry.Topology.VectorBundle.Complex.ChernClass.ProjectiveSpace
import SymplecticGeometry.AlgebraicTopology.Cohomology.LerayHirsch.ProjectiveSpace
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
import SymplecticGeometry.Analysis.Normed.Module.TensorProduct.ProjectiveSeminorm
import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Tensor
import SymplecticGeometry.Topology.VectorBundle.Complex.FirstChernClass
import SymplecticGeometry.Topology.VectorBundle.ProjectiveBundle.ClassifyingMap
import SymplecticGeometry.Geometry.Manifold.Projectivization.Tautological
import SymplecticGeometry.Geometry.Manifold.Projectivization.TwistCore
import SymplecticGeometry.AlgebraicTopology.Singular.Nullhomotopic

/-!
# The Euler class of a tensor product of complex line bundles

Let `T` and `T'` be the tautological lines of the complex projective spaces `ℙ ℂ V` and `ℙ ℂ W`
(`Projectivization.Tautological`), and let `T ⊠ T'` be their external tensor product over
`ℙ ℂ V × ℙ ℂ W` (`TauCeti.ExternalTensor`): Tau Ceti's tensor product bundle of the pull-backs of
`T` and `T'` along the two projections, with model fibre `TauCeti.ProjectiveTensor ℂ ℂ ℂ`, a
complex line (`TauCeti.ProjectiveTensor.finrank_eq_mul`). This file computes its Euler class: it is
`pr₁^* e(T) + pr₂^* e(T')` (`Projectivization.complexEulerClass_tensorProduct_tautological`), and
so `-(pr₁^* h + pr₂^* h')` in integral cohomology, `h` and `h'` being the hyperplane classes
(`Projectivization.uliftIntegralCohomologyIso_complexEulerClass_tensorProduct_tautological`).

Two consequences follow.

* `TauCeti.complexEulerClass_tensorProduct`: for complex line bundles `L` and `L'` over a normal
  base, each with a finite trivializing cover
  (`SymplecticGeometry.Bundle.HasFiniteTrivializingCover`; over a compact base every bundle has
  one), the Euler class of Tau Ceti's tensor product bundle `L ⊗ L'` is `e(L) + e(L')`.
* `Projectivization.complexEulerClass_twistCore_one`: on `ℙ ℂ (Fin (n + 1) → ℂ)`, the Euler class
  of Tau Ceti's `twistCore 1`, the bundle `𝒪(1)`, read in integral cohomology, is the hyperplane
  class.

`TauCeti.complexEulerClass` asks for a real structure on the model fibre and on the fibres,
compatible with the complex one. Here it is the restriction of scalars from `ℂ` to `ℝ`, which
Mathlib provides as instances on every complex vector space (`Module.complexToReal`,
`NormedSpace.complexToReal`, with `IsScalarTower.complexToReal`); on the fibres
`T x ⊗[ℂ] T' y` instance search finds the action of `ℝ` on the left factor
(`TensorProduct.leftModule`), which agrees with the restriction of scalars. No choice is made in
this file: any statement about complex line bundles whose model fibre or fibres are such tensor
products gets the same structure from the same instances.

## Proof

Both sides are classes in `H²(ℙ ℂ V × ℙ ℂ W; ULift ℤ)`. By the vanishing criterion
`Projectivization.eq_zero_of_singularCohomologyMap_prodMk_eq_zero` (Leray–Hirsch for the product,
with `W` finite-dimensional and `ℙ ℂ V` path-connected), it suffices that they agree on the two axes
`ℙ ℂ V × {y₀}` and `{x₀} × ℙ ℂ W`. Along the inclusion `g` of the first, `T ⊠ T'` pulls back to
`g^*(pr₁^* T) ⊗ g^*(pr₂^* T')` (`TauCeti.firstChernClass_tensorProduct_pullback`), whose first
factor is `T` and whose second has the constant section `w₀`, a nonzero vector of `y₀`. That
factor then does not change the class
(`TauCeti.firstChernClass_tensorProduct_eq_of_forall_ne_zero`), so `e(T ⊠ T')` pulls back to
`e(T)`, first Chern classes of lines being Euler classes
(`SymplecticGeometry.Bundle.firstChernClass_eq_complexEulerClass`); the class `pr₂^* e(T')` pulls
back through a point, so to zero. The second axis is the same, with
`TauCeti.firstChernClass_tensorProduct_eq_of_forall_ne_zero_left`.

For line bundles `L` and `L'` with finite trivializing covers over a normal base `B`, the
classifying maps `g : B → ℙ ℂ (Fin N → ℂ)` and `g' : B → ℙ ℂ (Fin M → ℂ)` of
`SymplecticGeometry.Bundle.exists_fiberwise_tautological_fin` come with fibrewise isomorphisms
`L b ≃ T (g b)` and `L' b ≃ T' (g' b)`, that is, onto the two factors of `T ⊠ T'` at
`(g, g') b`. Tau Ceti's naturality of the first Chern class of a tensor product
(`TauCeti.firstChernClass_tensorProduct_eq_singularCohomologyMap_of_fiberwise`), read for lines
as Euler classes, then gives
`e(L ⊗ L') = (g, g')^* e(T ⊠ T')`, which is `g^* e(T) + g'^* e(T') = e(L) + e(L')`.

For `𝒪(1)`: the Euler class of Tau Ceti's `twistCore 0` is zero
(`Projectivization.complexEulerClass_twistCore_zero`). Through
`Projectivization.twistCoreTensorEquiv 1 (-1)`, `twistCore 1 ⊗ twistCore (-1)` is isomorphic to it,
so `e(𝒪(1)) = -e(𝒪(-1))`, which is the hyperplane class by
`Projectivization.complexEulerClass_twistCore_neg_one`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press (1974), §14 (the orientation that the complex structure gives the
  underlying real bundle, and the top Chern class as its Euler class).
* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §20 (the
  tautological line of a projective space and the class `x = -e(S)`).
* A. Hatcher, *Vector Bundles and K-Theory*, §3.1 (the proof of Proposition 3.10: the first
  Chern class of a tensor product of line bundles, through the external tensor product of the
  tautological lines of two projective spaces and the restriction to the two axes).
* [P. Griffiths, J. Harris, *Principles of Algebraic Geometry*][GriffithsHarris1978], Chapter 1,
  §1 (the line bundles `𝒪(k)` on projective space and their tensor products).
-/

public section

noncomputable section

open Bundle Module TauCeti CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped LinearAlgebra.Projectivization TensorProduct TauCeti.ModuleTopology

namespace Projectivization

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]


/-- On `ℙ ℂ V × {y₀}`, the Euler class of the external tensor product of the tautological lines
pulls back to that of the tautological line of `ℙ ℂ V`. -/
private theorem complexEulerClass_tensorProduct_tautological_left (y₀ : ℙ ℂ W) :
    complexEulerClass (r := 0) ℂ (Tautological ℂ V) (finrank_self ℂ) =
      TopCat.singularCohomologyMap (TopCat.ofHom (.prodMk (.id _) (.const _ y₀))) 2
        (complexEulerClass (r := 0) (ProjectiveTensor ℂ ℂ ℂ)
          (ExternalTensor ℂ (Tautological ℂ V) (Tautological ℂ W))
          (by simp)) := by
  -- `c ↦ c • y₀.rep`, from `ℂ` to the line `y₀`.
  let e : ℂ ≃ₗ[ℂ] Tautological ℂ W y₀ := toTautological y₀.rep_ne_zero (submodule_eq y₀)
  let g : C(ℙ ℂ V, ℙ ℂ V × ℙ ℂ W) := .prodMk (.id _) (.const _ y₀)
  set A₁ := (ContinuousMap.fst : C(ℙ ℂ V × ℙ ℂ W, ℙ ℂ V)) *ᵖ (Tautological ℂ V)
  set A₂ := (ContinuousMap.snd : C(ℙ ℂ V × ℙ ℂ W, ℙ ℂ W)) *ᵖ (Tautological ℂ W)
  -- Instance search does not find the tensor product structure on these nested pull-backs.
  let := Bundle.TensorProduct.topologicalSpaceTotalSpace ℂ ℂ ((g : _ → _) *ᵖ A₁) ℂ
    ((g : _ → _) *ᵖ A₂)
  let := Bundle.TensorProduct.fiberBundle ℂ ℂ ((g : _ → _) *ᵖ A₁) ℂ ((g : _ → _) *ᵖ A₂)
  let := Bundle.TensorProduct.vectorBundle ℂ ℂ ((g : _ → _) *ᵖ A₁) ℂ ((g : _ → _) *ᵖ A₂)
  -- The pull-back of the second factor has the nowhere-zero constant section `e 1`.
  have hs : Continuous fun x ↦ TotalSpace.mk' ℂ (E := (g : _ → _) *ᵖ A₂) x (e 1) :=
    Pullback.continuous_iff.2 ⟨continuous_id, Pullback.continuous_iff.2
      ⟨g.continuous, continuous_const (y := (⟨y₀, e 1⟩ : TotalSpace ℂ (Tautological ℂ W)))⟩⟩
  -- The tautological line is the pull-back of the first factor along `g`, fibre by fibre.
  have hT : Continuous fun v : TotalSpace ℂ (Tautological ℂ V) ↦
      TotalSpace.mk' ℂ (E := (g : _ → _) *ᵖ A₁) v.proj v.snd :=
    (inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff.2 <|
      (continuous_proj_tautological ℂ V).prodMk <|
        (inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff.2 <|
          (g.continuous.comp (continuous_proj_tautological ℂ V)).prodMk continuous_id
  have h := firstChernClass_tensorProduct_pullback (F₁ := ℂ) (F₂ := ℂ) (E₁ := A₁) (E₂ := A₂) g
  rw [firstChernClass_tensorProduct_eq_of_forall_ne_zero (finrank_self ℂ) hs
      (fun _ ↦ e.map_ne_zero_iff.2 one_ne_zero),
    ← firstChernClass_eq_of_fiberwise (E := (g : _ → _) *ᵖ A₁) (E' := Tautological ℂ V)
      (φ := fun _ ↦ .refl ℂ _) hT,
    SymplecticGeometry.Bundle.firstChernClass_eq_complexEulerClass _ (finrank_self ℂ),
    SymplecticGeometry.Bundle.firstChernClass_eq_complexEulerClass _ (by simp)] at h
  exact h

/-- On `{x₀} × ℙ ℂ W`, the Euler class of the external tensor product of the tautological lines
pulls back to that of the tautological line of `ℙ ℂ W`. -/
private theorem complexEulerClass_tensorProduct_tautological_right (x₀ : ℙ ℂ V) :
    complexEulerClass (r := 0) ℂ (Tautological ℂ W) (finrank_self ℂ) =
      TopCat.singularCohomologyMap (TopCat.ofHom (.prodMk (.const _ x₀) (.id _))) 2
        (complexEulerClass (r := 0) (ProjectiveTensor ℂ ℂ ℂ)
          (ExternalTensor ℂ (Tautological ℂ V) (Tautological ℂ W))
          (by simp)) := by
  -- `c ↦ c • x₀.rep`, from `ℂ` to the line `x₀`.
  let e : ℂ ≃ₗ[ℂ] Tautological ℂ V x₀ := toTautological x₀.rep_ne_zero (submodule_eq x₀)
  let g : C(ℙ ℂ W, ℙ ℂ V × ℙ ℂ W) := .prodMk (.const _ x₀) (.id _)
  set A₁ := (ContinuousMap.fst : C(ℙ ℂ V × ℙ ℂ W, ℙ ℂ V)) *ᵖ (Tautological ℂ V)
  set A₂ := (ContinuousMap.snd : C(ℙ ℂ V × ℙ ℂ W, ℙ ℂ W)) *ᵖ (Tautological ℂ W)
  -- As in `complexEulerClass_tensorProduct_tautological_left`.
  let := Bundle.TensorProduct.topologicalSpaceTotalSpace ℂ ℂ ((g : _ → _) *ᵖ A₁) ℂ
    ((g : _ → _) *ᵖ A₂)
  let := Bundle.TensorProduct.fiberBundle ℂ ℂ ((g : _ → _) *ᵖ A₁) ℂ ((g : _ → _) *ᵖ A₂)
  let := Bundle.TensorProduct.vectorBundle ℂ ℂ ((g : _ → _) *ᵖ A₁) ℂ ((g : _ → _) *ᵖ A₂)
  -- The pull-back of the first factor has the nowhere-zero constant section `e 1`.
  have hs : Continuous fun y ↦ TotalSpace.mk' ℂ (E := (g : _ → _) *ᵖ A₁) y (e 1) :=
    Pullback.continuous_iff.2 ⟨continuous_id, Pullback.continuous_iff.2
      ⟨g.continuous, continuous_const (y := (⟨x₀, e 1⟩ : TotalSpace ℂ (Tautological ℂ V)))⟩⟩
  -- The tautological line is the pull-back of the second factor along `g`, fibre by fibre.
  have hT : Continuous fun v : TotalSpace ℂ (Tautological ℂ W) ↦
      TotalSpace.mk' ℂ (E := (g : _ → _) *ᵖ A₂) v.proj v.snd :=
    (inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff.2 <|
      (continuous_proj_tautological ℂ W).prodMk <|
        (inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff.2 <|
          (g.continuous.comp (continuous_proj_tautological ℂ W)).prodMk continuous_id
  have h := firstChernClass_tensorProduct_pullback (F₁ := ℂ) (F₂ := ℂ) (E₁ := A₁) (E₂ := A₂) g
  rw [firstChernClass_tensorProduct_eq_of_forall_ne_zero_left (finrank_self ℂ) hs
      (fun _ ↦ e.map_ne_zero_iff.2 one_ne_zero),
    ← firstChernClass_eq_of_fiberwise (E := (g : _ → _) *ᵖ A₂) (E' := Tautological ℂ W)
      (φ := fun _ ↦ .refl ℂ _) hT,
    SymplecticGeometry.Bundle.firstChernClass_eq_complexEulerClass _ (finrank_self ℂ),
    SymplecticGeometry.Bundle.firstChernClass_eq_complexEulerClass _ (by simp)] at h
  exact h

/-- **The Euler class of the external tensor product of two tautological lines.** Let `T` and
`T'` be the tautological lines of the complex projective spaces `ℙ ℂ V` and `ℙ ℂ W`, with `W`
finite-dimensional. The Euler class of the tensor product of their pull-backs to
`ℙ ℂ V × ℙ ℂ W` along the two projections is `pr₁^* e(T) + pr₂^* e(T')`. -/
theorem complexEulerClass_tensorProduct_tautological [FiniteDimensional ℂ W] :
    complexEulerClass (r := 0) (ProjectiveTensor ℂ ℂ ℂ)
        (ExternalTensor ℂ (Tautological ℂ V) (Tautological ℂ W))
        (by simp) =
      TopCat.singularCohomologyMap (TopCat.ofHom ContinuousMap.fst) 2
          (complexEulerClass (r := 0) ℂ (Tautological ℂ V) (finrank_self ℂ)) +
        TopCat.singularCohomologyMap (TopCat.ofHom ContinuousMap.snd) 2
          (complexEulerClass (r := 0) ℂ (Tautological ℂ W) (finrank_self ℂ)) := by
  rcases isEmpty_or_nonempty (ℙ ℂ V × ℙ ℂ W) with h | ⟨x₀, y₀⟩
  · exact (ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_of_isEmpty _ ℤ _ (TopCat.of (ℙ ℂ V × ℙ ℂ W)) _)).elim _ _
  have : Nontrivial V := nontrivial_of_ne _ _ x₀.rep_ne_zero
  have : Nontrivial W := nontrivial_of_ne _ _ y₀.rep_ne_zero
  obtain ⟨m, hW⟩ : ∃ m, finrank ℂ W = m + 1 :=
    ⟨finrank ℂ W - 1, (Nat.sub_add_cancel finrank_pos).symm⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_singularCohomologyMap_prodMk_eq_zero hW x₀ y₀ ?_ ?_
  · have h₁ : TopCat.ofHom (.prodMk (.id _) (.const _ y₀)) ≫ TopCat.ofHom ContinuousMap.fst =
        𝟙 (TopCat.of (ℙ ℂ V)) :=
      TopCat.ext fun _ ↦ by simp
    have h₂ : TopCat.ofHom (.prodMk (.id _) (.const _ y₀)) ≫ TopCat.ofHom ContinuousMap.snd =
        TopCat.const (X := TopCat.of (ℙ ℂ V)) (y₀ : TopCat.of (ℙ ℂ W)) :=
      -- `TopCat.const_apply` does not match points of `TopCat.of (ℙ ℂ V × ℙ ℂ W)`; both sides
      -- send `x` to `y₀` by definition.
      TopCat.ext fun _ ↦ rfl
    rw [map_sub, map_add, ← complexEulerClass_tensorProduct_tautological_left,
      ← TopCat.singularCohomologyMap_comp_apply, h₁,
      ← TopCat.singularCohomologyMap_comp_apply, h₂,
      TopCat.singularCohomologyMap_const_eq_zero _ two_ne_zero, TopCat.singularCohomologyMap_id]
    simp
  · have h₁ : TopCat.ofHom (.prodMk (.const _ x₀) (.id _)) ≫ TopCat.ofHom ContinuousMap.fst =
        TopCat.const (X := TopCat.of (ℙ ℂ W)) (x₀ : TopCat.of (ℙ ℂ V)) :=
      -- As for `h₂` on the other axis.
      TopCat.ext fun _ ↦ rfl
    have h₂ : TopCat.ofHom (.prodMk (.const _ x₀) (.id _)) ≫ TopCat.ofHom ContinuousMap.snd =
        𝟙 (TopCat.of (ℙ ℂ W)) :=
      TopCat.ext fun _ ↦ by simp
    rw [map_sub, map_add, ← complexEulerClass_tensorProduct_tautological_right,
      ← TopCat.singularCohomologyMap_comp_apply, h₁,
      ← TopCat.singularCohomologyMap_comp_apply, h₂,
      TopCat.singularCohomologyMap_const_eq_zero _ two_ne_zero, TopCat.singularCohomologyMap_id]
    simp

/-- **The Euler class of the external tensor product of two tautological lines, in integral
cohomology.** Read in `H²(ℙ ℂ V × ℙ ℂ W; ℤ)` through `TopCat.uliftIntegralCohomologyIso`, the Euler
class of `complexEulerClass_tensorProduct_tautological` is `-(pr₁^* h + pr₂^* h')`, where `h` and
`h'` are the hyperplane classes of `ℙ ℂ V` and `ℙ ℂ W`. -/
theorem uliftIntegralCohomologyIso_complexEulerClass_tensorProduct_tautological
    [FiniteDimensional ℂ W] :
    ((TopCat.of (ℙ ℂ V × ℙ ℂ W)).uliftIntegralCohomologyIso 2).hom
        (complexEulerClass (r := 0) (ProjectiveTensor ℂ ℂ ℂ)
          (ExternalTensor ℂ (Tautological ℂ V) (Tautological ℂ W))
          (by simp)) =
      -(TopCat.singularCohomologyMap (TopCat.ofHom ContinuousMap.fst) 2 (hyperplaneClass V) +
        TopCat.singularCohomologyMap (TopCat.ofHom ContinuousMap.snd) 2 (hyperplaneClass W)) := by
  rw [complexEulerClass_tensorProduct_tautological, map_add, hyperplaneClass_def,
    hyperplaneClass_def, map_neg, map_neg, neg_add, neg_neg, neg_neg]
  rw [TopCat.uliftIntegralCohomologyIso_naturality_apply,
    TopCat.uliftIntegralCohomologyIso_naturality_apply]

end Projectivization

/-! ### Complex line bundles with finite trivializing covers -/

namespace TauCeti

open Projectivization SymplecticGeometry.Bundle

variable {B : Type} [TopologicalSpace B] [NormalSpace B]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {L : B → Type} [TopologicalSpace (TotalSpace G L)] [∀ b, AddCommGroup (L b)]
  [∀ b, Module ℝ (L b)] [∀ b, Module ℂ (L b)] [∀ b, IsScalarTower ℝ ℂ (L b)]
  [∀ b, TopologicalSpace (L b)] [FiberBundle G L] [VectorBundle ℂ G L]
  {G' : Type} [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  {L' : B → Type} [TopologicalSpace (TotalSpace G' L')] [∀ b, AddCommGroup (L' b)]
  [∀ b, Module ℝ (L' b)] [∀ b, Module ℂ (L' b)] [∀ b, IsScalarTower ℝ ℂ (L' b)]
  [∀ b, TopologicalSpace (L' b)] [FiberBundle G' L'] [VectorBundle ℂ G' L']

/-- **The Euler class of a tensor product of complex line bundles.** For complex line bundles `L`
and `L'` over a normal base, each with a finite trivializing cover (as over a compact base, by
`HasFiniteTrivializingCover.of_compactSpace`), the Euler class of Tau Ceti's tensor product
bundle `L ⊗ L'` is the sum of the Euler classes of `L` and `L'`. -/
theorem complexEulerClass_tensorProduct (hG : finrank ℂ G = 1)
    (hG' : finrank ℂ G' = 1) (hL : HasFiniteTrivializingCover ℂ G L)
    (hL' : HasFiniteTrivializingCover ℂ G' L') :
    complexEulerClass (r := 0) (ProjectiveTensor ℂ G G') (fun b ↦ L b ⊗[ℂ] L' b)
        (by simp [hG, hG']) =
      complexEulerClass (r := 0) G L hG + complexEulerClass (r := 0) G' L' hG' := by
  obtain ⟨N, g, φ, hφ⟩ := exists_fiberwise_tautological_fin hG hL
  obtain ⟨M, g', φ', hφ'⟩ := exists_fiberwise_tautological_fin hG' hL'
  set P := ℙ ℂ (Fin N → ℂ) × ℙ ℂ (Fin M → ℂ)
  -- The classifying map of `L ⊗ L'` to the product of the projective spaces.
  let γ : C(B, P) := g.prodMk g'
  set A₁ := (ContinuousMap.fst : C(P, ℙ ℂ (Fin N → ℂ))) *ᵖ (Tautological ℂ (Fin N → ℂ))
  set A₂ := (ContinuousMap.snd : C(P, ℙ ℂ (Fin M → ℂ))) *ᵖ (Tautological ℂ (Fin M → ℂ))
  -- `φ` and `φ'`, continuous into the two factors of the external tensor product over `γ`.
  have hφγ : Continuous fun v : TotalSpace G L ↦
      TotalSpace.mk' ℂ (E := A₁) (γ v.proj) (φ v.proj v.snd) :=
    (inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff.2 <|
      (γ.continuous.comp (FiberBundle.continuous_proj G L)).prodMk hφ
  have hφγ' : Continuous fun v : TotalSpace G' L' ↦
      TotalSpace.mk' ℂ (E := A₂) (γ v.proj) (φ' v.proj v.snd) :=
    (inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff.2 <|
      (γ.continuous.comp (FiberBundle.continuous_proj G' L')).prodMk hφ'
  -- Naturality of `c₁` of a tensor product, read as Euler classes of lines.
  have h := firstChernClass_tensorProduct_eq_singularCohomologyMap_of_fiberwise
    (E₁ := A₁) (E₂ := A₂) (g := γ) (φ₁ := φ) (φ₂ := φ') hφγ hφγ'
  rw [firstChernClass_eq_complexEulerClass _ (by simp [hG, hG']),
    firstChernClass_eq_complexEulerClass _ (by simp)] at h
  rw [h,
    complexEulerClass_tensorProduct_tautological, map_add,
    complexEulerClass_eq_singularCohomologyMap_of_fiberwise _ hG hφ,
    complexEulerClass_eq_singularCohomologyMap_of_fiberwise _ hG' hφ',
    ← TopCat.singularCohomologyMap_comp_apply,
    ← TopCat.singularCohomologyMap_comp_apply]
  rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
    show ContinuousMap.fst.comp γ = g from ContinuousMap.ext fun _ ↦ by simp [γ],
    show ContinuousMap.snd.comp γ = g' from ContinuousMap.ext fun _ ↦ by simp [γ]]

end TauCeti

/-! ### The Euler class of `𝒪(1)` -/

namespace Projectivization

variable {n : ℕ}

/-- **The Euler class of `𝒪(1)`.** On `ℙ ℂ (Fin (n + 1) → ℂ)`, the Euler class of Tau Ceti's
`twistCore 1`, read in integral cohomology through `TopCat.uliftIntegralCohomologyIso`, is the
hyperplane class. -/
theorem complexEulerClass_twistCore_one :
    ((TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))).uliftIntegralCohomologyIso 2).hom
        (complexEulerClass (r := 0) ℂ (twistCore (𝕜 := ℂ) (n := n) 1).Fiber
          (finrank_self ℂ)) =
      hyperplaneClass (Fin (n + 1) → ℂ) := by
  -- `𝒪(1 + (-1))` is `𝒪(0)`, whose Euler class vanishes.
  have h₀ : complexEulerClass (r := 0) ℂ (twistCore (𝕜 := ℂ) (n := n) (1 + -1)).Fiber
      (finrank_self ℂ) = 0 := by
    rw [show (1 : ℤ) + -1 = 0 by norm_num]
    exact complexEulerClass_twistCore_zero
  have h := complexEulerClass_eq_of_fiberwise (by simp) (finrank_self ℂ)
    (φ := twistCoreTensorEquiv (𝕜 := ℂ) (n := n) 1 (-1))
    (continuous_twistCoreTensorEquiv (𝕜 := ℂ) (n := n) 1 (-1))
  rw [h₀, complexEulerClass_tensorProduct (finrank_self ℂ) (finrank_self ℂ)
      .of_compactSpace .of_compactSpace, eq_comm,
    add_eq_zero_iff_eq_neg] at h
  rw [h, map_neg, complexEulerClass_twistCore_neg_one, neg_neg]

end Projectivization

end
