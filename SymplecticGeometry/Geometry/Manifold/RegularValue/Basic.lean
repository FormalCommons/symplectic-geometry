/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue

/-!
# The tangent image at a regular point spans with every subspace

At a regular point `x` of a map `f : M → N` in the sense of Tau Ceti's `TauCeti.IsRegularPoint`,
the manifold derivative of `f` is surjective, so its range is the whole tangent space at `f x`.
Its span with any subspace of that tangent space is therefore the whole space. This is the form
in which a regular point gives the transversality condition `range df_x ⊔ V = ⊤` that results
on transverse maps ask for.

## Main results

* `TauCeti.IsRegularPoint.range_mfderiv_sup_eq_top` and
  `TauCeti.IsRegularPoint.sup_range_mfderiv_eq_top`: at a regular point, the range of the
  manifold derivative spans the tangent space with any subspace, on either side.
-/

public section

open scoped Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {f : M → N} {x : M}

/-- At a regular point `x` of `f`, the range of `mfderiv I J f x` and any subspace `V` of the
tangent space at `f x` span that tangent space. -/
theorem IsRegularPoint.range_mfderiv_sup_eq_top (hf : IsRegularPoint I J f x)
    (V : Submodule 𝕜 (TangentSpace J (f x))) : (mfderiv I J f x).range ⊔ V = ⊤ := by
  rw [LinearMap.range_eq_top.2 (isRegularPoint_iff.1 hf), top_sup_eq]

/-- At a regular point `x` of `f`, any subspace `V` of the tangent space at `f x` and the range
of `mfderiv I J f x` span that tangent space. -/
theorem IsRegularPoint.sup_range_mfderiv_eq_top (hf : IsRegularPoint I J f x)
    (V : Submodule 𝕜 (TangentSpace J (f x))) : V ⊔ (mfderiv I J f x).range = ⊤ := by
  rw [sup_comm, hf.range_mfderiv_sup_eq_top]

end TauCeti

end
