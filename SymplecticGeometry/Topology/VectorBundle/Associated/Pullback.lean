/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.Metric
public import TauCeti.Topology.VectorBundle.Associated.Pullback

/-!
# The pull-back comparison of associated bundles is isometric

Let `P` be a principal `G`-bundle over `B`, let `G` act linearly and isometrically on a normed
space `F`, and let `f : B' → B` be continuous. Tau Ceti compares the fibres of
`AssociatedBundle G (f *ᵖ P) F` and of `f *ᵖ AssociatedBundle G P F` by the equivalence
`TauCeti.AssociatedBundle.pullbackEquiv f b`, which sends `[p, v]` to `[p, v]`. Both fibres carry
the norm of `F` in every frame (`TauCeti.AssociatedBundle.norm_mk`), so the comparison preserves
norms, and its continuous linear form `TauCeti.AssociatedBundle.pullbackContinuousLinearEquiv`
is a linear isometry equivalence onto the fibre of `f *ᵖ AssociatedBundle G P F` at `b`. This file
packages it as such, in the way Tau Ceti packages a frame as
`TauCeti.AssociatedBundle.mkLinearIsometryEquiv`. Norms and inner products of its images, and of
those of its inverse, then follow by `simp`. The fibre of `f *ᵖ AssociatedBundle G P F` at `b` is
that of `AssociatedBundle G P F` at `f b` only after unfolding `Bundle.Pullback`; for goals stated
in the latter fibre the norm is also given there, where `rw` can use it.

## Main definitions

* `TauCeti.AssociatedBundle.pullbackLinearIsometryEquiv 𝕜 f b`: the pull-back comparison as a
  linear isometry equivalence, whose underlying continuous linear equivalence is
  `TauCeti.AssociatedBundle.pullbackContinuousLinearEquiv 𝕜 f b`.

## Main results

* `TauCeti.AssociatedBundle.norm_pullbackEquiv`, `TauCeti.AssociatedBundle.inner_pullbackEquiv`,
  and `TauCeti.AssociatedBundle.norm_pullbackEquiv_symm`,
  `TauCeti.AssociatedBundle.inner_pullbackEquiv_symm`: the comparison and its inverse preserve
  the norm and the inner product of the fibres.
* `TauCeti.AssociatedBundle.inner_smul_pullbackContinuousLinearEquiv`: the continuous linear
  form of the comparison preserves the products `⟪c • x, y⟫` for scalars `c` of a second field.
* `TauCeti.AssociatedBundle.norm_pullbackContinuousLinearEquiv`,
  `TauCeti.AssociatedBundle.norm_pullbackContinuousLinearEquiv_symm`: the norm of an image under
  the continuous linear comparison and its inverse, in the fibre of `AssociatedBundle G P F` where
  `rw` can use it.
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

variable {𝕜 B B' G F : Type*} [TopologicalSpace B]
  [TopologicalSpace B'] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, Nonempty (P b)] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [NormedAddCommGroup F] [DistribMulAction G F] [ContinuousSMul G F] [IsIsometricSMul G F]
  {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B] (f : K)

/-- The pull-back comparison `pullbackEquiv f b`, from the fibre of
`AssociatedBundle G (f *ᵖ P) F` at `b` to that of `f *ᵖ AssociatedBundle G P F` at `b`,
preserves the norm of the fibres. -/
@[simp]
theorem norm_pullbackEquiv (b : B') (x : AssociatedBundle G ((f : B' → B) *ᵖ P) F b) :
    ‖pullbackEquiv f b x‖ = ‖x‖ := by
  let p : ((f : B' → B) *ᵖ P) b := Classical.arbitrary (P (f b))
  obtain ⟨v, rfl⟩ := (mk_bijective (G := G) (F := F) p).surjective x
  rw [pullbackEquiv_mk]
  exact (norm_mk (P := P) (p : P (f b)) v).trans (norm_mk p v).symm

/-- The inverse of the pull-back comparison `pullbackEquiv f b`, from the fibre of
`f *ᵖ AssociatedBundle G P F` at `b` to that of `AssociatedBundle G (f *ᵖ P) F` at `b`,
preserves the norm of the fibres. -/
@[simp]
theorem norm_pullbackEquiv_symm (b : B')
    (v : Bundle.Pullback (f : B' → B) (AssociatedBundle G P F) b) :
    ‖(pullbackEquiv f b).symm v‖ = ‖v‖ := by
  conv_rhs => rw [← (pullbackEquiv f b).apply_symm_apply v]
  exact (norm_pullbackEquiv f b _).symm

section NormedSpace

variable [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass G 𝕜 F]

variable (𝕜) in
/-- The pull-back comparison as a linear isometry equivalence, from the fibre of
`AssociatedBundle G (f *ᵖ P) F` at `b` to that of `f *ᵖ AssociatedBundle G P F` at `b`. It sends
`[p, v]` to `[p, v]`; its underlying continuous linear equivalence is
`pullbackContinuousLinearEquiv 𝕜 f b`. -/
def pullbackLinearIsometryEquiv (b : B') :
    AssociatedBundle G ((f : B' → B) *ᵖ P) F b ≃ₗᵢ[𝕜]
      Bundle.Pullback (f : B' → B) (AssociatedBundle G P F) b where
  toLinearEquiv := (pullbackContinuousLinearEquiv 𝕜 f b).toLinearEquiv
  norm_map' x := by simp

/-- The isometric pull-back comparison is `pullbackEquiv`. -/
@[simp]
theorem pullbackLinearIsometryEquiv_apply (b : B')
    (x : AssociatedBundle G ((f : B' → B) *ᵖ P) F b) :
    pullbackLinearIsometryEquiv 𝕜 f b x = pullbackEquiv f b x :=
  pullbackContinuousLinearEquiv_apply f b x

/-- The inverse of the isometric pull-back comparison is the inverse of `pullbackEquiv`. -/
@[simp]
theorem pullbackLinearIsometryEquiv_symm_apply (b : B')
    (v : Bundle.Pullback (f : B' → B) (AssociatedBundle G P F) b) :
    (pullbackLinearIsometryEquiv 𝕜 f b).symm v = (pullbackEquiv f b).symm v :=
  pullbackContinuousLinearEquiv_symm_apply f b v

/-- Forgetting the metric of the isometric pull-back comparison gives Tau Ceti's continuous
linear comparison `pullbackContinuousLinearEquiv 𝕜 f b`. -/
@[simp]
theorem toContinuousLinearEquiv_pullbackLinearIsometryEquiv (b : B') :
    (pullbackLinearIsometryEquiv (G := G) (P := P) (F := F) 𝕜 f b).toContinuousLinearEquiv =
      pullbackContinuousLinearEquiv 𝕜 f b := by
  ext x
  exact (pullbackLinearIsometryEquiv_apply f b x).trans
    (pullbackContinuousLinearEquiv_apply f b x).symm

/-- The continuous linear form `pullbackContinuousLinearEquiv 𝕜 f b` of the pull-back
comparison preserves the norm of the fibres, with the norm of the image taken in the fibre of
`AssociatedBundle G P F` at `f b`. That fibre is the one of `f *ᵖ AssociatedBundle G P F` at `b`
only after unfolding `Bundle.Pullback`, so in goals stated with it `rw` can use this form, while
`LinearIsometryEquiv.norm_map` does not match. -/
theorem norm_pullbackContinuousLinearEquiv (b : B')
    (x : AssociatedBundle G ((f : B' → B) *ᵖ P) F b) :
    @Norm.norm (AssociatedBundle G P F (f b)) _ (pullbackContinuousLinearEquiv 𝕜 f b x) = ‖x‖ :=
  -- The two norms agree once `Bundle.Pullback` is unfolded.
  (pullbackLinearIsometryEquiv 𝕜 f b).norm_map x

/-- The inverse of the continuous linear form `pullbackContinuousLinearEquiv 𝕜 f b` of the
pull-back comparison preserves the norm of the fibres, for `v` in the fibre of
`AssociatedBundle G P F` at `f b`. As for `norm_pullbackContinuousLinearEquiv`, this is the
form that `rw` can use in goals stated with that fibre. -/
theorem norm_pullbackContinuousLinearEquiv_symm (b : B') (v : AssociatedBundle G P F (f b)) :
    ‖(pullbackContinuousLinearEquiv (G := G) (P := P) (F := F) 𝕜 f b).symm v‖ = ‖v‖ :=
  -- The two norms of `v` agree once `Bundle.Pullback` is unfolded.
  (pullbackLinearIsometryEquiv 𝕜 f b).symm.norm_map v

variable [NormedSpace ℝ F]

/-- The inverse `e⁻¹` of the pull-back comparison `e = pullbackContinuousLinearEquiv 𝕜 f b`
commutes with normalization: `e⁻¹ (‖v‖⁻¹ • v) = ‖e⁻¹ v‖⁻¹ • e⁻¹ v` for `v` in the fibre of
`AssociatedBundle G P F` at `f b`. -/
theorem pullbackContinuousLinearEquiv_symm_inv_norm_smul (b : B')
    (v : AssociatedBundle G P F (f b)) :
    (pullbackContinuousLinearEquiv (G := G) (P := P) (F := F) 𝕜 f b).symm (‖v‖⁻¹ • v) =
      ‖(pullbackContinuousLinearEquiv (G := G) (P := P) (F := F) 𝕜 f b).symm v‖⁻¹ •
        (pullbackContinuousLinearEquiv (G := G) (P := P) (F := F) 𝕜 f b).symm v := by
  have h : ‖(pullbackContinuousLinearEquiv (G := G) (P := P) (F := F) 𝕜 f b).symm v‖ = ‖v‖ :=
    -- The inverse of the isometry is that of `pullbackContinuousLinearEquiv 𝕜 f b`, and the norms
    -- of the two fibres agree once `Bundle.Pullback` is unfolded.
    (pullbackLinearIsometryEquiv 𝕜 f b).symm.norm_map v
  rw [h]
  exact map_real_smul _ (ContinuousLinearEquiv.continuous _) _ _

end NormedSpace

variable [RCLike 𝕜] [InnerProductSpace 𝕜 F] [SMulCommClass G 𝕜 F]

/-- The pull-back comparison `pullbackEquiv f b`, from the fibre of
`AssociatedBundle G (f *ᵖ P) F` at `b` to that of `f *ᵖ AssociatedBundle G P F` at `b`,
preserves the inner product of the fibres. -/
@[simp]
theorem inner_pullbackEquiv (b : B') (x y : AssociatedBundle G ((f : B' → B) *ᵖ P) F b) :
    ⟪pullbackEquiv f b x, pullbackEquiv f b y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  simpa using LinearIsometryEquiv.inner_map_map
    (E := AssociatedBundle G ((f : B' → B) *ᵖ P) F b)
    (E' := Bundle.Pullback (f : B' → B) (AssociatedBundle G P F) b)
    (pullbackLinearIsometryEquiv 𝕜 f b) x y

/-- The inverse of the pull-back comparison `pullbackEquiv f b`, from the fibre of
`f *ᵖ AssociatedBundle G P F` at `b` to that of `AssociatedBundle G (f *ᵖ P) F` at `b`,
preserves the inner product of the fibres. -/
@[simp]
theorem inner_pullbackEquiv_symm (b : B')
    (v w : Bundle.Pullback (f : B' → B) (AssociatedBundle G P F) b) :
    ⟪(pullbackEquiv f b).symm v, (pullbackEquiv f b).symm w⟫_𝕜 = ⟪v, w⟫_𝕜 := by
  simpa using LinearIsometryEquiv.inner_map_map
    (E := Bundle.Pullback (f : B' → B) (AssociatedBundle G P F) b)
    (E' := AssociatedBundle G ((f : B' → B) *ᵖ P) F b) (pullbackLinearIsometryEquiv 𝕜 f b).symm v w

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

end TauCeti.AssociatedBundle

end
