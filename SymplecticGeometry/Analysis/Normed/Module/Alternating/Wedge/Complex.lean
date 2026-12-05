/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.AlmostComplexType

/-!
# The wedge of complex-valued forms: real and imaginary parts, and types

Let `E` be a real seminormed space. Tau Ceti's `ContinuousAlternatingMap.wedgeMul` is the wedge
`α ∧ β` of continuous alternating maps with values in a normed algebra, taken for its
multiplication. For complex-valued forms `α : E [⋀^Fin k]→L[ℝ] ℂ` and `β : E [⋀^Fin l]→L[ℝ] ℂ`,
this file splits `α ∧ β` into real and imaginary parts, writing `Re ω` for
`Complex.reCLM.compContinuousAlternatingMap ω` and `Im ω` for
`Complex.imCLM.compContinuousAlternatingMap ω`. It also shows that types `(p,q)` for a real
endomorphism `J` of `E` add under the wedge of forms valued in any normed `ℂ`-algebra, which is
Tau Ceti's `ContinuousAlternatingMap.IsOfType.pairedWedge` for the multiplication of the algebra.

## Main results

* `Complex.reCLM_compContinuousAlternatingMap_wedgeMul`:
  `Re (α ∧ β) = Re α ∧ Re β - Im α ∧ Im β`.
* `Complex.imCLM_compContinuousAlternatingMap_wedgeMul`:
  `Im (α ∧ β) = Re α ∧ Im β + Im α ∧ Re β`.
* `ContinuousAlternatingMap.IsOfType.wedgeMul`: if `α` has type `(p,q)` and `β` type `(p',q')`,
  then `α ∧ β` has type `(p + p', q + q')`.
-/

public section

namespace Complex

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {k l : ℕ}

/-- The real part of the wedge `α ∧ β` of complex-valued forms is `Re α ∧ Re β - Im α ∧ Im β`. -/
@[simp]
theorem reCLM_compContinuousAlternatingMap_wedgeMul (α : E [⋀^Fin k]→L[ℝ] ℂ)
    (β : E [⋀^Fin l]→L[ℝ] ℂ) :
    reCLM.compContinuousAlternatingMap (α.wedgeMul β) =
      (reCLM.compContinuousAlternatingMap α).wedge (reCLM.compContinuousAlternatingMap β) -
        (imCLM.compContinuousAlternatingMap α).wedge (imCLM.compContinuousAlternatingMap β) := by
  ext v
  simp [ContinuousAlternatingMap.wedgeMul_def, ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.pairedWedge_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Units.smul_def, ← mul_sub]

/-- The imaginary part of the wedge `α ∧ β` of complex-valued forms is
`Re α ∧ Im β + Im α ∧ Re β`. -/
@[simp]
theorem imCLM_compContinuousAlternatingMap_wedgeMul (α : E [⋀^Fin k]→L[ℝ] ℂ)
    (β : E [⋀^Fin l]→L[ℝ] ℂ) :
    imCLM.compContinuousAlternatingMap (α.wedgeMul β) =
      (reCLM.compContinuousAlternatingMap α).wedge (imCLM.compContinuousAlternatingMap β) +
        (imCLM.compContinuousAlternatingMap α).wedge (reCLM.compContinuousAlternatingMap β) := by
  ext v
  simp [ContinuousAlternatingMap.wedgeMul_def, ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.pairedWedge_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    Units.smul_def, ← mul_add]

end Complex

namespace ContinuousAlternatingMap

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {k l : ℕ} {J : E →L[ℝ] E}
  {p q p' q' : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {α : E [⋀^Fin k]→L[ℝ] A}
  {β : E [⋀^Fin l]→L[ℝ] A}

/-- The wedge `α ∧ β` of forms valued in a normed `ℂ`-algebra, of types `(p,q)` and `(p',q')`
for `J`, has type `(p + p', q + q')`. -/
theorem IsOfType.wedgeMul (hα : α.IsOfType J p q) (hβ : β.IsOfType J p' q') :
    (α.wedgeMul β).IsOfType J (p + p') (q + q') := by
  rw [wedgeMul_def]
  exact hα.pairedWedge (fun c a b ↦ smul_mul_assoc c a b) (fun c a b ↦ mul_smul_comm c a b) hβ

end ContinuousAlternatingMap

end
