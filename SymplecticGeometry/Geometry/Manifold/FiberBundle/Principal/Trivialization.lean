/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.GroupAction

/-!
# The fibre coordinate of an equivariant trivialization

Let `P` be a smooth principal `G`-bundle with charted total space
`TauCeti.ManifoldTotalSpace G P`, and `e` an equivariant trivialization of `P`
(`Trivialization.IsEquivariant`). Its fibre coordinate `θ x = (e x).2 ∈ G`, read on the charted
total space, is `Bundle.Trivialization.manifoldSnd e`, defined for any fibre bundle in
`FiberBundle/Basic.lean`. It satisfies `θ (x • g) = θ x * g` over the base set of `e`
(`Bundle.Trivialization.manifoldSnd_op_smul`). This file records a consequence of this identity,
stated for an arbitrary form:

* `Bundle.Trivialization.mpullback_op_smul_mpullback_snd`: if `θ` is differentiable over the base
  set of `e`, then at a point `x` over it the action of `g` pulls back `θ^* η` to `θ^* (R_g^* η)`,
  for every form `η` on `G`, `R_g` being right multiplication by `g`. It is the case `f = θ` of
  `TauCeti.mpullback_op_smul_mpullback_of_eventually_apply_op_smul`, which holds for any map `f`
  to `G`, on any manifold with a right action of `G`, with `f (y • g) = f y * g` near `x`.

Applied to `θ` through `Bundle.Trivialization.manifoldSnd_op_smul`, Tau Ceti's
`TauCeti.PrincipalBundle.mfderiv_rightFundamentalVectorField_of_apply_op_smul` gives the
derivative of `θ` along the fundamental vector fields. The fibre coordinate of
`trivializationAt G P b₀` is Tau Ceti's `TauCeti.ManifoldTotalSpace.fiberCoord G P b₀`
(`Bundle.Trivialization.manifoldSnd_trivializationAt`), of which Tau Ceti states the same
facts (`TauCeti.PrincipalBundle.fiberCoord_op_smul`,
`TauCeti.PrincipalBundle.mfderiv_fiberCoord_rightFundamentalVectorField`).

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §1 (the local connection forms of a principal bundle over a trivialization).
-/

public section

open Bundle Manifold MulOpposite TauCeti
open scoped Manifold Topology

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G]
  [Group G] [ContMDiffMul IG 1 G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

namespace Bundle.Trivialization

variable (e : Trivialization G (π G P)) [e.IsEquivariant]

omit [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [PrincipalBundle G P] in
/-- Over the base set of an equivariant trivialization `e`, the fibre coordinate of `x • g` is that
of `x` times `g`. -/
theorem manifoldSnd_op_smul {x : ManifoldTotalSpace G P}
    (hx : ManifoldTotalSpace.proj G P x ∈ e.baseSet) (g : G) :
    e.manifoldSnd (op g • x) = e.manifoldSnd x * g := by
  rw [manifoldSnd_apply, manifoldSnd_apply, ManifoldTotalSpace.homeomorph_symm_smul]
  exact e.snd_apply_smul hx _ g

/-- Let `e` be an equivariant trivialization whose fibre coordinate `θ` is differentiable over its
base set. At a point `x` over the base set, the action of `g` pulls back `θ^* η` to
`θ^* (R_g^* η)`, for every form `η` on `G`, where `R_g` is right multiplication by `g`. -/
theorem mpullback_op_smul_mpullback_snd {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousConstSMul ℝ F]
    {k : ℕ} {x : ManifoldTotalSpace G P}
    (hθ : ∀ x : ManifoldTotalSpace G P,
      ManifoldTotalSpace.proj G P x ∈ e.baseSet →
        MDifferentiableAt (IB.prod IG) IG e.manifoldSnd x)
    (hx : ManifoldTotalSpace.proj G P x ∈ e.baseSet) (g : G)
    (η : RoughForm IG G F k) :
    TauCeti.mpullback (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op g • y)
      (TauCeti.mpullback (IB.prod IG) IG e.manifoldSnd η) x =
      TauCeti.mpullback (IB.prod IG) IG e.manifoldSnd
        (TauCeti.mpullback IG IG (fun w : G ↦ w * g) η) x := by
  have hS := e.open_baseSet.preimage
    ((FiberBundle.continuous_proj G P).comp (ManifoldTotalSpace.homeomorph G P).symm.continuous)
  refine TauCeti.mpullback_op_smul_mpullback_of_eventually_apply_op_smul g (hθ _ hx) ?_ η
  filter_upwards [hS.mem_nhds hx] with y hy
  exact e.manifoldSnd_op_smul hy g

end Bundle.Trivialization

end
