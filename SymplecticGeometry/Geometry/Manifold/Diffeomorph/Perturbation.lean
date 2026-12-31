/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Parametric
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation

/-!
# Smooth families of Lipschitz-small perturbations of the identity

Let `v : P → E → E` be a family of maps of a Banach space `E`, indexed by a Banach space `P`, with
every `v p`, `p ∈ Ω`, Lipschitz with a constant less than `1`, which may depend on `p`. Each
`x ↦ x + v p x` is then a homeomorphism of `E` (Tau Ceti's `LipschitzWith.idAddHomeomorph`).
This file shows that when `v` is `C^n`, `1 ≤ n`, jointly in the parameter and the point on
`Ω ×ˢ univ`, with `Ω` open, the inverses `(p, y) ↦ (x ↦ x + v p x)⁻¹ y` are jointly `C^n` there.
The inverses are written with `Function.invFun`, so that the function is defined for every
parameter. The proof applies Tau Ceti's parametric inverse function theorem
`ContDiffOn.parametric_invFun` to `(p, x) ↦ x + v p x`, as Tau Ceti's proof of
`LipschitzWith.contDiffAt_idAddSmulHomeomorph_symm` does for the perturbations `w p • u`.

## Main results

* `LipschitzWith.contDiffOn_invFun_id_add`: the inverses of a `C^n` family of perturbations of
  the identity, each Lipschitz with a constant less than `1`, are jointly `C^n` in the parameter and
  the point.
-/

public section

open Set Function

namespace LipschitzWith

variable {𝕂 : Type*} [RCLike 𝕂] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]
  [CompleteSpace E] {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕂 P] [CompleteSpace P]
  {v : P → E → E} {Ω : Set P} {n : WithTop ℕ∞}

/-- **The inverses of a smooth family of Lipschitz-small perturbations of the identity are
jointly smooth.** Let `v : P → E → E` be `C^n`, `1 ≤ n`, jointly in `(p, x)` on `Ω ×ˢ univ`,
with `Ω` open, and let every `v p`, `p ∈ Ω`, be Lipschitz with some constant `K < 1`, which may
depend on `p`. Then
`(p, y) ↦ (x ↦ x + v p x)⁻¹ y` is `C^n` on `Ω ×ˢ univ`. -/
theorem contDiffOn_invFun_id_add (hv : ContDiffOn 𝕂 n (fun q : P × E ↦ v q.1 q.2) (Ω ×ˢ univ))
    (hΩ : IsOpen Ω) (hlip : ∀ p ∈ Ω, ∃ K < 1, LipschitzWith K (v p)) (hn : 1 ≤ n) :
    ContDiffOn 𝕂 n (fun q : P × E ↦ invFun (fun x ↦ x + v q.1 x) q.2) (Ω ×ˢ univ) := by
  refine (contDiffOn_snd.add hv).parametric_invFun hΩ hn (fun p hp ↦ ?_) fun p hp x ↦ ?_
  · obtain ⟨K, hK, hl⟩ := hlip p hp
    simpa only [coe_idAddHomeomorph] using (hl.idAddHomeomorph 𝕂 hK).bijective
  · obtain ⟨K, hK, hl⟩ := hlip p hp
    have hvp : ContDiff 𝕂 n (v p) := contDiffOn_univ.1 <| hv.comp
      (contDiffOn_const.prodMk contDiffOn_id) fun x _ ↦ ⟨hp, mem_univ x⟩
    rw [(hl.hasFDerivAt_id_add (𝕜 := 𝕂) hK
      ((hvp.differentiable (zero_lt_one.trans_le hn).ne') x)).fderiv]
    exact ⟨_, rfl⟩

end LipschitzWith

end
