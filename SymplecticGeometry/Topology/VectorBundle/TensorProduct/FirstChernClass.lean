/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import SymplecticGeometry.Topology.VectorBundle.TensorProduct.External
import TauCeti.Topology.FiberBundle.Pullback
import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Tensor

/-!
# The first Chern class of an external tensor product: swap and axes

Let `E₁ → B₁` and `E₂ → B₂` be complex vector bundles, and `E₁ ⊠ E₂` their external tensor
product over `B₁ × B₂` (`TauCeti.ExternalTensor`). Swapping the factors, `c₁(E₁ ⊠ E₂)` is the
pull-back of `c₁(E₂ ⊠ E₁)` along `Prod.swap`
(`TauCeti.firstChernClass_externalTensor_eq_singularCohomologyMap_prodSwap`). If `E₂` is a line
with a nonzero vector `w₀` in its fibre over `y₀`, then `E₁ ⊠ E₂` restricted to the axis
`B₁ × {y₀}` is `E₁ ⊗ ℂ w₀`, which is isomorphic to `E₁`. So the first Chern class of `E₁ ⊠ E₂`
pulls back along `x ↦ (x, y₀)` to `c₁(E₁)`
(`TauCeti.firstChernClass_eq_singularCohomologyMap_externalTensor`), and likewise on
`{x₀} × B₂` when `E₁` is a line with a nonzero vector over `x₀`
(`TauCeti.firstChernClass_eq_singularCohomologyMap_externalTensor_left`).

The swap combines the symmetry of `c₁` of a tensor product over one base
(`TauCeti.firstChernClass_tensorProduct_comm`) with its naturality
(`TauCeti.firstChernClass_tensorProduct_eq_singularCohomologyMap_of_fiberwise`), as Tau Ceti's
`TauCeti.firstChernClass_tensorProduct_eq_of_forall_ne_zero_left` derives its left form from
`TauCeti.firstChernClass_tensorProduct_comm`. For the first axis, the proof pulls the two factors
of `E₁ ⊠ E₂` back along the axis inclusion (`TauCeti.firstChernClass_tensorProduct_pullback`),
drops the factor that the constant vector trivializes
(`TauCeti.firstChernClass_tensorProduct_eq_of_forall_ne_zero`), and identifies the other factor
with the bundle it comes from (`TauCeti.firstChernClass_eq_of_fiberwise`); the other axis follows
through the swap. This is the restriction to the two axes in the proof of Proposition 3.10 of
Hatcher.

## References

* [A. Hatcher, *Vector Bundles and K-Theory*][Hatcher2017], §3.1 (the proof of Proposition 3.10:
  the first Chern class of a tensor product of line bundles, through the restriction to the two
  axes).
-/

public section

noncomputable section

open Bundle Module
open scoped TauCeti.ModuleTopology

namespace TauCeti

variable {B₁ B₂ : Type} [TopologicalSpace B₁] [TopologicalSpace B₂]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  {E₁ : B₁ → Type} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁]
  [VectorBundle ℂ F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]
  {E₂ : B₂ → Type} [∀ y, AddCommGroup (E₂ y)] [∀ y, Module ℂ (E₂ y)]
  [∀ y, TopologicalSpace (E₂ y)] [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]
  [VectorBundle ℂ F₂ E₂]

/-- **Swapping the factors of an external tensor product.** The first Chern class of `E₁ ⊠ E₂`
over `B₁ × B₂` is the pull-back along `Prod.swap` of that of `E₂ ⊠ E₁` over `B₂ × B₁`, through
the fibrewise symmetry `v ⊗ w ↦ w ⊗ v`. -/
theorem firstChernClass_externalTensor_eq_singularCohomologyMap_prodSwap :
    firstChernClass (ProjectiveTensor ℂ F₁ F₂) (ExternalTensor ℂ E₁ E₂) =
      TopCat.singularCohomologyMap (TopCat.ofHom .prodSwap) 2
        (firstChernClass (ProjectiveTensor ℂ F₂ F₁) (ExternalTensor ℂ E₂ E₁)) := by
  set A₁ := (ContinuousMap.fst : C(B₁ × B₂, B₁)) *ᵖ E₁
  set A₂ := (ContinuousMap.snd : C(B₁ × B₂, B₂)) *ᵖ E₂
  -- Instance search does not find the tensor product structure on `A₂ ⊗ A₁`.
  let := Bundle.TensorProduct.topologicalSpaceTotalSpace ℂ F₂ A₂ F₁ A₁
  let := Bundle.TensorProduct.fiberBundle ℂ F₂ A₂ F₁ A₁
  let := Bundle.TensorProduct.vectorBundle ℂ F₂ A₂ F₁ A₁
  -- Over `B₁ × B₂`, `E₁ ⊠ E₂ = A₁ ⊗ A₂` has the class of `A₂ ⊗ A₁`, whose two factors are the
  -- pull-backs along `Prod.swap` of those of `E₂ ⊠ E₁`.
  refine (firstChernClass_tensorProduct_comm (E₁ := A₁) (E₂ := A₂)).trans
    (firstChernClass_tensorProduct_eq_singularCohomologyMap_of_fiberwise
      (g := .prodSwap) (φ₁ := fun _ ↦ .refl ℂ _) (φ₂ := fun _ ↦ .refl ℂ _) ?_ ?_)
  · exact Pullback.continuous_iff.2 ⟨continuous_swap.comp (Pullback.continuous_proj F₂ E₂ _),
      Pullback.continuous_lift F₂ E₂ _⟩
  · exact Pullback.continuous_iff.2 ⟨continuous_swap.comp (Pullback.continuous_proj F₁ E₁ _),
      Pullback.continuous_lift F₁ E₁ _⟩

/-- **The external tensor product with a line, along an axis.** If `E₂` is a complex line bundle
and `w₀` is a nonzero vector of its fibre over `y₀`, the first Chern class of `E₁ ⊠ E₂` pulls back
along `x ↦ (x, y₀)` to that of `E₁`. -/
theorem firstChernClass_eq_singularCohomologyMap_externalTensor (hF₂ : finrank ℂ F₂ = 1)
    {y₀ : B₂} {w₀ : E₂ y₀} (hw₀ : w₀ ≠ 0) :
    firstChernClass F₁ E₁ =
      TopCat.singularCohomologyMap (TopCat.ofHom (.prodMk (.id _) (.const _ y₀))) 2
        (firstChernClass (ProjectiveTensor ℂ F₁ F₂) (ExternalTensor ℂ E₁ E₂)) := by
  let g : C(B₁, B₁ × B₂) := .prodMk (.id _) (.const _ y₀)
  set A₁ := (ContinuousMap.fst : C(B₁ × B₂, B₁)) *ᵖ E₁
  set A₂ := (ContinuousMap.snd : C(B₁ × B₂, B₂)) *ᵖ E₂
  -- Instance search does not find the tensor product structure on these nested pull-backs.
  let := Bundle.TensorProduct.topologicalSpaceTotalSpace ℂ F₁ ((g : _ → _) *ᵖ A₁) F₂
    ((g : _ → _) *ᵖ A₂)
  let := Bundle.TensorProduct.fiberBundle ℂ F₁ ((g : _ → _) *ᵖ A₁) F₂ ((g : _ → _) *ᵖ A₂)
  let := Bundle.TensorProduct.vectorBundle ℂ F₁ ((g : _ → _) *ᵖ A₁) F₂ ((g : _ → _) *ᵖ A₂)
  -- The pull-back of the second factor has the nowhere-zero constant section `w₀`.
  have hs : Continuous fun x ↦ TotalSpace.mk' F₂ (E := (g : _ → _) *ᵖ A₂) x w₀ :=
    Pullback.continuous_iff.2 ⟨continuous_id, Pullback.continuous_iff.2
      ⟨g.continuous, continuous_const (y := (⟨y₀, w₀⟩ : TotalSpace F₂ E₂))⟩⟩
  -- `E₁` is the pull-back of the first factor along `g`, fibre by fibre.
  have hT : Continuous fun v : TotalSpace F₁ E₁ ↦
      TotalSpace.mk' F₁ (E := (g : _ → _) *ᵖ A₁) v.proj v.snd :=
    Pullback.continuous_iff.2 ⟨FiberBundle.continuous_proj F₁ E₁,
      Pullback.continuous_iff.2 ⟨g.continuous.comp (FiberBundle.continuous_proj F₁ E₁),
        continuous_id⟩⟩
  have h :=
    firstChernClass_tensorProduct_pullback (F₁ := F₁) (F₂ := F₂) (E₁ := A₁) (E₂ := A₂) g
  rw [firstChernClass_tensorProduct_eq_of_forall_ne_zero hF₂ hs (fun _ ↦ hw₀),
    ← firstChernClass_eq_of_fiberwise (E := (g : _ → _) *ᵖ A₁) (E' := E₁)
      (φ := fun _ ↦ .refl ℂ _) hT] at h
  exact h

/-- **The external tensor product with a line, along the other axis.** If `E₁` is a complex line
bundle and `v₀` is a nonzero vector of its fibre over `x₀`, the first Chern class of `E₁ ⊠ E₂`
pulls back along `y ↦ (x₀, y)` to that of `E₂`. -/
theorem firstChernClass_eq_singularCohomologyMap_externalTensor_left (hF₁ : finrank ℂ F₁ = 1)
    {x₀ : B₁} {v₀ : E₁ x₀} (hv₀ : v₀ ≠ 0) :
    firstChernClass F₂ E₂ =
      TopCat.singularCohomologyMap (TopCat.ofHom (.prodMk (.const _ x₀) (.id _))) 2
        (firstChernClass (ProjectiveTensor ℂ F₁ F₂) (ExternalTensor ℂ E₁ E₂)) := by
  have hg : ContinuousMap.prodSwap.comp (.prodMk (.const B₂ x₀) (.id B₂)) =
      .prodMk (.id B₂) (.const B₂ x₀) :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [firstChernClass_externalTensor_eq_singularCohomologyMap_prodSwap,
    ← CategoryTheory.ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
    ← TopCat.ofHom_comp, hg]
  exact firstChernClass_eq_singularCohomologyMap_externalTensor hF₁ hv₀

end TauCeti

end
