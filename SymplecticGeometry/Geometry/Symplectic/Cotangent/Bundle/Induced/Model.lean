/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Model

/-!
# The fibre form of the Marle–Guillemin–Sternberg local model

Tau Ceti's `TauCeti.CotangentBundle.localModelForm 𝔪 ω` is the pullback `pr_V^* ω` of a symplectic
form `ω` on `V` to the fibre `𝔪* × V` of the local model `G ×_K (𝔪* × V)`. Its body is not exposed
outside Tau Ceti's file, and Tau Ceti states no lemma for it. This file adds that lemma,
`TauCeti.CotangentBundle.localModelForm_def`, so that pullbacks of the fibre form along maps whose
second component is that of their argument can be computed by
`TauCeti.SmoothForm.mpullback_mpullback_of_comp_eq`. It is proved from the values
`TauCeti.CotangentBundle.eval₂_localModelForm` of the form.

## Main results

* `TauCeti.CotangentBundle.localModelForm_def`: `localModelForm 𝔪 ω = pr_V^* ω`.

## References

* [V. Guillemin and S. Sternberg][GuilleminSternberg1990]
* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985).
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

variable (𝔪 : Type*) [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ωV : SymplecticForm V)

/-- The fibre form `localModelForm 𝔪 ω` of the local model is the pullback of the constant form
`ω` on `V` along the second projection `𝔪* × V → V`. -/
theorem localModelForm_def :
    localModelForm 𝔪 ωV = SmoothForm.mpullback Prod.snd contDiff_snd.contMDiff ωV.constSmooth := by
  refine SmoothBundleForm.ext_eval₂ fun p u w ↦ ?_
  rw [eval₂_localModelForm, SmoothForm.eval₂_mpullback]
  -- `Prod.snd` is the continuous linear map `ContinuousLinearMap.snd`, by definition.
  exact (ωV.eval₂_constSmooth_mfderiv_continuousLinearMap
    (ContinuousLinearMap.snd ℝ (StrongDual ℝ 𝔪) V) p u w).symm

end TauCeti.CotangentBundle

end
