/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.Metric
public import TauCeti.Topology.FiberBundle.Associated.Pullback
public import TauCeti.Topology.VectorBundle.Associated.Pullback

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
`simp` gives the same for the continuous linear form of the comparison. The norm of its image
is stated here in the fibre of `AssociatedBundle G P F` at `f b`, where `rw` can use it, and
also for its inverse; the inverse then commutes with normalization.

## Main results

* `TauCeti.AssociatedBundle.inner_pullbackEquiv`, `TauCeti.AssociatedBundle.norm_pullbackEquiv`:
  the comparison preserves the inner product and the norm of the fibres.
* `TauCeti.AssociatedBundle.inner_smul_pullbackContinuousLinearEquiv`: the continuous linear
  form of the comparison preserves the products `⟪c • x, y⟫` for scalars `c` of a second field.
* `TauCeti.AssociatedBundle.norm_pullbackContinuousLinearEquiv`,
  `TauCeti.AssociatedBundle.norm_pullbackContinuousLinearEquiv_symm`: the continuous linear form
  of the comparison and its inverse preserve the norm.
* `TauCeti.AssociatedBundle.pullbackContinuousLinearEquiv_symm_inv_norm_smul`: the inverse of the
  comparison commutes with normalization `v ↦ ‖v‖⁻¹ • v`.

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

/-- The continuous linear form `e = pullbackContinuousLinearEquiv 𝕜' f b` of the pull-back
comparison, for a second field of scalars `𝕜'` of `F`, preserves the inner products
`⟪c • x, y⟫_𝕜` of the fibres for every scalar `c : 𝕜'`: `⟪c • e x, e y⟫_𝕜 = ⟪c • x, y⟫_𝕜`. The
left side is taken in the fibre of `AssociatedBundle G P F` at `f b`. For `𝕜 = ℝ`, `𝕜' = ℂ` and
`c = i`, these are the products `⟪i x, y⟫_ℝ` of a connection covector. -/
theorem inner_smul_pullbackContinuousLinearEquiv {𝕜' : Type*} [NontriviallyNormedField 𝕜']
    [NormedSpace 𝕜' F] [SMulCommClass G 𝕜' F] (b : B') (c : 𝕜')
    (x y : AssociatedBundle G ((f : B' → B) *ᵖ P) F b) :
    ⟪(c • pullbackContinuousLinearEquiv 𝕜' f b x : AssociatedBundle G P F (f b)),
        (pullbackContinuousLinearEquiv 𝕜' f b y : AssociatedBundle G P F (f b))⟫_𝕜 =
      ⟪c • x, y⟫_𝕜 := by
  rw [← map_smul, pullbackContinuousLinearEquiv_apply, pullbackContinuousLinearEquiv_apply,
    inner_pullbackEquiv]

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

/-- The continuous linear form `pullbackContinuousLinearEquiv 𝕜 f b` of the pull-back
comparison, from the fibre of `AssociatedBundle G (f *ᵖ P) F` at `b` to that of
`AssociatedBundle G P F` at `f b`, preserves the norm of the fibres. The norm of the image is
that of the fibre of `AssociatedBundle G P F` at `f b`, the form in which the image appears in
that bundle. -/
theorem norm_pullbackContinuousLinearEquiv (b : B')
    (x : AssociatedBundle G ((f : B' → B) *ᵖ P) F b) :
    @Norm.norm (AssociatedBundle G P F (f b)) _ (pullbackContinuousLinearEquiv 𝕜 f b x) = ‖x‖ := by
  rw [pullbackContinuousLinearEquiv_apply]
  exact norm_pullbackEquiv f b x

/-- The inverse of the pull-back comparison `pullbackContinuousLinearEquiv 𝕜 f b`, from the
fibre of `AssociatedBundle G P F` at `f b` to that of `AssociatedBundle G (f *ᵖ P) F` at `b`,
preserves the norm of the fibres. -/
@[simp]
theorem norm_pullbackContinuousLinearEquiv_symm (b : B') (v : AssociatedBundle G P F (f b)) :
    ‖(pullbackContinuousLinearEquiv (G := G) (P := P) (F := F) 𝕜 f b).symm v‖ = ‖v‖ := by
  set e := pullbackContinuousLinearEquiv (G := G) (P := P) (F := F) 𝕜 f b
  conv_rhs => rw [← e.apply_symm_apply v]
  exact (norm_pullbackContinuousLinearEquiv f b _).symm

variable [NormedSpace ℝ F]

/-- The inverse `e⁻¹` of the pull-back comparison `e = pullbackContinuousLinearEquiv 𝕜 f b`
commutes with normalization: `e⁻¹ (‖v‖⁻¹ • v) = ‖e⁻¹ v‖⁻¹ • e⁻¹ v` for `v` in the fibre of
`AssociatedBundle G P F` at `f b`. -/
theorem pullbackContinuousLinearEquiv_symm_inv_norm_smul (b : B')
    (v : AssociatedBundle G P F (f b)) :
    (pullbackContinuousLinearEquiv (G := G) (P := P) (F := F) 𝕜 f b).symm (‖v‖⁻¹ • v) =
      ‖(pullbackContinuousLinearEquiv (G := G) (P := P) (F := F) 𝕜 f b).symm v‖⁻¹ •
        (pullbackContinuousLinearEquiv (G := G) (P := P) (F := F) 𝕜 f b).symm v := by
  rw [norm_pullbackContinuousLinearEquiv_symm]
  exact map_real_smul _ (ContinuousLinearEquiv.continuous _) _ _

end TauCeti.AssociatedBundle

end
