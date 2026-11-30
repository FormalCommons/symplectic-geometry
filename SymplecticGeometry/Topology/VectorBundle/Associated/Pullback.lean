/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.Metric
public import TauCeti.Topology.FiberBundle.Associated.Pullback

/-!
# The pull-back comparison of associated bundles is isometric

Let `P` be a principal `G`-bundle over `B`, let `G` act linearly and isometrically on an inner
product space `F`, and let `f : B' → B` be continuous. Tau Ceti compares the fibres of
`AssociatedBundle G (f *ᵖ P) F` and of `f *ᵖ AssociatedBundle G P F` by the equivalence
`TauCeti.AssociatedBundle.pullbackEquiv f b`, which sends `[p, v]` to `[p, v]`. Both fibres carry
the inner product of `F` in every frame (`TauCeti.AssociatedBundle.inner_mk`), so the comparison
preserves norms, and inner products for every field of scalars `𝕜` of an inner product on `F`
that the action preserves. With Tau Ceti's
`TauCeti.AssociatedBundle.pullbackContinuousLinearEquiv_apply`,
`simp` gives the same for the continuous linear form of the comparison.

## Main results

* `TauCeti.AssociatedBundle.inner_pullbackEquiv`, `TauCeti.AssociatedBundle.norm_pullbackEquiv`:
  the comparison preserves the inner product and the norm of the fibres.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*,
  §§10.7 and 10.11.
-/

public section

noncomputable section

open Bundle
open scoped InnerProductSpace

namespace TauCeti.AssociatedBundle

variable {𝕜 B B' G F : Type*} [RCLike 𝕜] [TopologicalSpace B]
  [TopologicalSpace B'] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, Nonempty (P b)] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [DistribMulAction G F] [SMulCommClass G 𝕜 F] [ContinuousSMul G F] [IsIsometricSMul G F]
  {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B] (f : K)

/-- The pull-back comparison `pullbackEquiv f b`, from the fibre of
`AssociatedBundle G (f *ᵖ P) F` at `b` to that of `AssociatedBundle G P F` at `f b`, preserves
the inner product of the fibres. -/
@[simp]
theorem inner_pullbackEquiv (b : B') (x y : AssociatedBundle G ((f : B' → B) *ᵖ P) F b) :
    ⟪pullbackEquiv f b x, pullbackEquiv f b y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  let p : ((f : B' → B) *ᵖ P) b := Classical.arbitrary (P (f b))
  obtain ⟨v, rfl⟩ := (mk_bijective (G := G) (F := F) p).surjective x
  obtain ⟨w, rfl⟩ := (mk_bijective (G := G) (F := F) p).surjective y
  rw [pullbackEquiv_mk, pullbackEquiv_mk]
  -- The left side is an inner product in a fibre of `AssociatedBundle G P F`, the right side in
  -- one of `AssociatedBundle G (f *ᵖ P) F`.
  exact (inner_mk (P := P) (p : P (f b)) v w).trans (inner_mk p v w).symm

/-- The pull-back comparison `pullbackEquiv f b`, from the fibre of
`AssociatedBundle G (f *ᵖ P) F` at `b` to that of `AssociatedBundle G P F` at `f b`, preserves
the norm of the fibres. -/
@[simp]
theorem norm_pullbackEquiv (b : B') (x : AssociatedBundle G ((f : B' → B) *ᵖ P) F b) :
    ‖pullbackEquiv f b x‖ = ‖x‖ := by
  let p : ((f : B' → B) *ᵖ P) b := Classical.arbitrary (P (f b))
  obtain ⟨v, rfl⟩ := (mk_bijective (G := G) (F := F) p).surjective x
  rw [pullbackEquiv_mk]
  exact (norm_mk (P := P) (p : P (f b)) v).trans (norm_mk p v).symm

end TauCeti.AssociatedBundle

end
