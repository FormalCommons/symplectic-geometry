/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Continuity

import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Eigenspace

/-!
# Naturality of Riesz idempotents, and eigenvectors in their range and kernel

For a continuous unital algebra homomorphism `φ` between complex Banach algebras, of any type
with an `AlgHomClass` instance, `φ` maps Tau Ceti's Riesz idempotent `rieszIdempotent a K` to
`rieszIdempotent (φ a) K'` whenever the clopen parts `K` and `K'` of the spectra agree on the
spectrum of `φ a` (`AlgHom.map_rieszIdempotent`). This follows from Tau Ceti's
`AlgHom.map_holomorphicCalculus`.

For an operator `T` on a complex Banach space and the part `spectrumBallClopens T μ r` of its
spectrum inside a circle, an eigenvector in the range of the Riesz idempotent has its eigenvalue
in the open disc
(`ContinuousLinearMap.eq_zero_of_rieszIdempotent_spectrumBallClopens_apply_eq_self`), and, when
the circle misses the spectrum, one in its kernel has its eigenvalue outside the closed disc
(`ContinuousLinearMap.eq_zero_of_rieszIdempotent_spectrumBallClopens_apply_eq_zero`). Both
follow from Tau Ceti's `ContinuousLinearMap.maxGenEigenspace_le_ker_rieszIdempotent` and
`ContinuousLinearMap.maxGenEigenspace_le_range_rieszIdempotent`, which place the generalized
eigenvectors of `T` in the kernel or the range of a Riesz idempotent according to their
eigenvalue.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer, 1995, §I.5.3.
* J. B. Conway, *A Course in Functional Analysis*, second edition, VII.4.
-/

public section

open Metric Set TauCeti TopologicalSpace

namespace AlgHom

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormedRing B]
  [NormedAlgebra ℂ B] [CompleteSpace B]

/-- A continuous unital algebra homomorphism `φ` maps the Riesz idempotent of a clopen part `K`
of the spectrum of `a` to that of a clopen part `K'` of the spectrum of `φ a`, as soon as `K'` is
the trace of `K` on the spectrum of `φ a`. -/
theorem map_rieszIdempotent {F : Type*} [FunLike F A B] [AlgHomClass F ℂ A B] (φ : F)
    (hφ : Continuous φ) {a : A} (K : Clopens (spectrum ℂ a))
    (K' : Clopens (spectrum ℂ (φ a)))
    (hK : ∀ (x : ℂ) (hx : x ∈ spectrum ℂ (φ a)),
      (⟨x, hx⟩ : spectrum ℂ (φ a)) ∈ K' ↔
        (⟨x, AlgHom.spectrum_apply_subset φ a hx⟩ : spectrum ℂ a) ∈ K) :
    φ (rieszIdempotent a K) = rieszIdempotent (φ a) K' := by
  rw [rieszIdempotent_def, rieszIdempotent_def, map_holomorphicCalculus φ hφ,
    holomorphicGerms.eq_indicator_of_isIdempotentElem
      ((holomorphicGerms.isIdempotentElem_indicator K).map _) (K := K')]
  intro x hx
  rw [holomorphicGerms.eval_restrict, holomorphicGerms.eval_indicator_eq_one_iff, hK]

end AlgHom

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- No nonzero vector in the range of the Riesz idempotent of the part of the spectrum of `T`
inside the circle `sphere μ r` is an eigenvector of `T` for an eigenvalue `w` with
`r ≤ dist w μ`. -/
theorem eq_zero_of_rieszIdempotent_spectrumBallClopens_apply_eq_self {T : E →L[ℂ] E} {μ : ℂ}
    {r : ℝ} {v : E} (hP : rieszIdempotent T (spectrumBallClopens T μ r) v = v) {w : ℂ}
    (hw : r ≤ dist w μ) (hT : T v = w • v) : v = 0 := by
  by_cases h : Disjoint (sphere μ r) (spectrum ℂ T)
  · have hw' : w ∉ ((↑) '' (spectrumBallClopens T μ r : Set (spectrum ℂ T)) : Set ℂ) := by
      rw [image_coe_spectrumBallClopens h]
      exact fun hw' ↦ (mem_ball.1 hw'.2).not_ge hw
    have hv := maxGenEigenspace_le_ker_rieszIdempotent T _ hw'
      (Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 hT))
    rwa [LinearMap.mem_ker, coe_coe, hP] at hv
  · simpa [spectrumBallClopens_eq_bot_of_not_disjoint h, eq_comm] using hP

/-- If the circle `sphere μ r` misses the spectrum of `T`, no nonzero vector in the kernel of the
Riesz idempotent of the part of the spectrum inside it is an eigenvector of `T` for an eigenvalue
`w` with `dist w μ ≤ r`. -/
theorem eq_zero_of_rieszIdempotent_spectrumBallClopens_apply_eq_zero {T : E →L[ℂ] E} {μ : ℂ}
    {r : ℝ} (h : Disjoint (sphere μ r) (spectrum ℂ T)) {v : E}
    (hP : rieszIdempotent T (spectrumBallClopens T μ r) v = 0) {w : ℂ} (hw : dist w μ ≤ r)
    (hT : T v = w • v) : v = 0 := by
  obtain ⟨u, hu⟩ := maxGenEigenspace_le_range_rieszIdempotent T (spectrumBallClopens T μ r)
    (fun x hx ↦ (mem_spectrumBallClopens h).2 <| (hx ▸ hw : dist (x : ℂ) μ ≤ r).lt_of_ne
      fun hr ↦ disjoint_right.1 h x.property (mem_sphere.2 hr))
    (Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 hT))
  rw [coe_coe] at hu
  rw [← hu, ← mul_apply_eq_comp, (isIdempotentElem_rieszIdempotent T _).eq, hu] at hP
  exact hP

end ContinuousLinearMap

end
