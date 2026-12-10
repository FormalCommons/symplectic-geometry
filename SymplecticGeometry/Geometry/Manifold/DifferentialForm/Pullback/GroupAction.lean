/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.Geometry.Manifold.Algebra.SMul
import SymplecticGeometry.Geometry.Manifold.Algebra.SMul

/-!
# Pulling forms back along a map that intertwines a right action with right multiplication

Let a group `G`, with a `C¹` multiplication, act on the right on a manifold `M`, each element
acting by a `C¹` map (an action of `Gᵐᵒᵖ` with `ContMDiffConstSMul`). Let `f : M → G` satisfy
`f (y • g) = f y * g` for `y` near a point `x`. This file shows:

* `TauCeti.mpullback_op_smul_mpullback_of_eventually_apply_op_smul`: if `f` is differentiable at
  `x`, then at `x` the action of `g` pulls back `f^* η` to `f^* (R_g^* η)`, for every form `η` on
  `G`, `R_g` being right multiplication by `g`. The proof applies Tau Ceti's
  `TauCeti.mpullback_comp_at` on both sides of `Filter.EventuallyEq.mpullback_eq`. That `f` is
  differentiable at `x • g` as well comes from the library's
  `MDifferentiableAt.smul_point_of_eventually_apply_smul`, with `G` acting on itself on the right
  through Tau Ceti's instance `ContMDiffMul.contMDiffConstSMul_op`.

This is the statement for forms, on any manifold with such an action, of Tau Ceti's
`TauCeti.PrincipalBundle.mfderiv_mfderiv_op_smul_of_eventually_apply_op_smul`, which is stated
on the total space of a principal bundle, and assumes in addition that `f` is differentiable at
`x • g`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §1.
-/

public section

open MulOpposite
open scoped Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G]
  [Group G] [ContMDiffMul IG 1 G] [MulAction Gᵐᵒᵖ M] [ContMDiffConstSMul I 1 Gᵐᵒᵖ M]

namespace TauCeti

/-- Let `G` act on the right on `M` by `C¹` maps, and let `f : M → G`, differentiable at `x`,
satisfy `f (y • g) = f y * g` for `y` near `x`. At `x`, the action of `g` pulls back `f^* η` to
`f^* (R_g^* η)`, for every form `η` on `G`, where `R_g` is right multiplication by `g`. -/
theorem mpullback_op_smul_mpullback_of_eventually_apply_op_smul {F : Type*} [AddCommGroup F]
    [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousConstSMul ℝ F] {k : ℕ}
    {f : M → G} {x : M} (g : G) (hf : MDifferentiableAt I IG f x)
    (hfg : ∀ᶠ y in 𝓝 x, f (op g • y) = f y * g) (η : RoughForm IG G F k) :
    mpullback I I (fun y : M ↦ op g • y) (mpullback I IG f η) x =
      mpullback I IG f (mpullback IG IG (fun w : G ↦ w * g) η) x := by
  have hsmul : MDifferentiableAt I I (fun y : M ↦ op g • y) x :=
    ContMDiffConstSMul.mdifferentiable_const_smul (n := 1) one_ne_zero (op g) x
  have hfx : MDifferentiableAt I IG f (op g • x) :=
    hf.smul_point_of_eventually_apply_smul (r := op g) one_ne_zero hfg
  have heq : f ∘ (fun y ↦ op g • y) =ᶠ[𝓝 x] (fun w : G ↦ w * g) ∘ f := hfg
  rw [← mpullback_comp_at hsmul hfx, heq.mpullback_eq,
    mpullback_comp_at hf mdifferentiableAt_mul_right]

end TauCeti

end
