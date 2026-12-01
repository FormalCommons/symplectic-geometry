/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Morse.Hessian
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Critical Hessians read in a partial diffeomorphism onto a normed space

Let `Φ` be a `C²` partial diffeomorphism from a boundaryless manifold `M` onto an open subset of a
normed space `G`. At a critical point `x` of `f : M → ℝ` in the source of `Φ`, the critical
Hessian of `f` is the second derivative of `f ∘ Φ.symm` at `Φ x`, applied to the images of the
two tangent vectors under `dΦ`. The proof applies the second-order chain rule
`TauCeti.criticalHessian_comp_apply` to `Φ.symm`. Nondegenerate critical points and Morse indices
along local diffeomorphisms, possibly between manifolds with different models, are Tau Ceti's
`IsLocalDiffeomorphAt.isManifoldNondegenerateCriticalPoint_comp_iff` and
`IsLocalDiffeomorphAt.manifoldMorseIndex_comp`.

## Main results

* `PartialDiffeomorph.criticalHessian_apply_eq_fderiv_fderiv`: the critical Hessian of `f` at a
  critical point in the source of `Φ` is the second derivative of `f ∘ Φ.symm` on the images of
  the vectors under `dΦ`. It is the form for partial diffeomorphisms of Tau Ceti's
  `TauCeti.criticalHessian_apply_eq_of_mem_maximalAtlas`, and
  `PartialDiffeomorph.contMDiffAt_of_contDiffAt_comp_symm` gives the `C²` hypothesis on `f` that
  it needs.

## References

* J. Milnor, *Morse Theory*, Princeton University Press, 1963, §2.
-/

public section

open Function TauCeti
open scoped Manifold

namespace PartialDiffeomorph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : WithTop ℕ∞} {f : M → ℝ} {x : M} [I.Boundaryless]

/-- **The critical Hessian read in a partial diffeomorphism onto a normed space.** Let `Φ` be a
`C^n` partial diffeomorphism from a boundaryless manifold `M` onto an open subset of a normed
space `G`, with `2 ≤ n`, and `x` a point of its source. If `x` is a critical point of `f` and
`f ∘ Φ.symm` is `C²` at `Φ x`, the critical Hessian of `f` at `x` is the second derivative of
`f ∘ Φ.symm` at `Φ x`, evaluated on the images of the two vectors under the differential of `Φ`. -/
theorem criticalHessian_apply_eq_fderiv_fderiv (Φ : PartialDiffeomorph I 𝓘(ℝ, G) M G n)
    (hn : 2 ≤ n) (hx : x ∈ Φ.source) (hf : ContDiffAt ℝ 2 (f ∘ Φ.symm) (Φ x))
    (hcrit : x ∈ criticalPoints I f) (v w : TangentSpace I x) :
    criticalHessian I f x v w =
      fderiv ℝ (fderiv ℝ (f ∘ Φ.symm)) (Φ x) (mfderiv I 𝓘(ℝ, G) Φ x v)
        (mfderiv I 𝓘(ℝ, G) Φ x w) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have hΦs : ContMDiffAt 𝓘(ℝ, G) I 2 Φ.symm (Φ x) :=
    (Φ.symm.contMDiffAt (Φ.map_source hx)).of_le hn
  have hΦx : Φ.symm (Φ x) = x := Φ.left_inv hx
  have h := criticalHessian_comp_apply hΦx
    (Φ.contMDiffAt_of_contDiffAt_comp_symm hn hx hf) hΦs hcrit
    (mfderiv I 𝓘(ℝ, G) Φ x v) (mfderiv I 𝓘(ℝ, G) Φ x w)
  rw [Φ.mfderiv_symm_apply_mfderiv_apply hn0 hx, Φ.mfderiv_symm_apply_mfderiv_apply hn0 hx,
    criticalHessian_modelSpace] at h
  exact h.symm

end PartialDiffeomorph

end
