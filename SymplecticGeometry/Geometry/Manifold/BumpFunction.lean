/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Cutting off a locally `C^n` function with a smooth bump function

Let `b` be a smooth bump function on a manifold `M` centred at `c`, whose closed support lies in
an open set `S`, and let `g : M → ℝ` be `C^n` on `S`, with `n ≤ ∞`. Then the product `b * g` is
`C^n` on all of `M` (`SmoothBumpFunction.contMDiff_mul_of_contMDiffOn`), and it agrees with `g`
near `c` (`SmoothBumpFunction.mul_eventuallyEq`). Mathlib's `SmoothBumpFunction.contMDiff_smul`
asks `g` to be smooth on the whole chart source at `c`; here `g` only needs to be `C^n` on a
neighbourhood of the closed support of `b`. The proof follows that of
`SmoothBumpFunction.contMDiff_smul`, by `contMDiff_of_tsupport`.

Consequently, on a Hausdorff manifold with a finite-dimensional model, a function that is `C^n`
on an open neighbourhood of a point agrees near that point with a function that is `C^n`
everywhere (`ContMDiffOn.exists_contMDiff_eventuallyEq`).
-/

public section

open Set Filter
open scoped Topology Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace SmoothBumpFunction

variable {c : M} (b : SmoothBumpFunction I c)

/-- A smooth bump function times any function agrees with that function near the centre of the
bump function. -/
theorem mul_eventuallyEq (g : M → ℝ) : ⇑b * g =ᶠ[𝓝 c] g := by
  filter_upwards [b.eventuallyEq_one] with x hx
  simp [hx]

/-- If the closed support of a smooth bump function `b` lies in an open set `S` and `g` is `C^n`
on `S`, with `n ≤ ∞`, then `b * g` is `C^n` on the whole manifold. -/
theorem contMDiff_mul_of_contMDiffOn [T2Space M] [IsManifold I ∞ M] {n : WithTop ℕ∞} (hn : n ≤ ∞)
    {S : Set M} (hS : IsOpen S) (hbS : tsupport b ⊆ S) {g : M → ℝ}
    (hg : ContMDiffOn I 𝓘(ℝ) n g S) : ContMDiff I 𝓘(ℝ) n (⇑b * g) :=
  contMDiff_of_tsupport fun _ hx ↦ (b.contMDiffAt.of_le hn).mul
    (hg.contMDiffAt (hS.mem_nhds (hbS (tsupport_mul_subset_left hx))))

end SmoothBumpFunction

/-- On a Hausdorff manifold with a finite-dimensional model, a real function that is `C^n`, with
`n ≤ ∞`, on an open set `S` containing `c` agrees near `c` with a function that is `C^n` on the
whole manifold. -/
theorem ContMDiffOn.exists_contMDiff_eventuallyEq [T2Space M] [IsManifold I ∞ M]
    {n : WithTop ℕ∞} (hn : n ≤ ∞) {S : Set M} {c : M} {g : M → ℝ}
    (hg : ContMDiffOn I 𝓘(ℝ) n g S) (hS : IsOpen S) (hc : c ∈ S) :
    ∃ G : M → ℝ, ContMDiff I 𝓘(ℝ) n G ∧ G =ᶠ[𝓝 c] g := by
  obtain ⟨b, -, hbS⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) c).mem_iff.1
    (hS.mem_nhds hc)
  exact ⟨⇑b * g, b.contMDiff_mul_of_contMDiffOn hn hS hbS hg, b.mul_eventuallyEq g⟩

end
