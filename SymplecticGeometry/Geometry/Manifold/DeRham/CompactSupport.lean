/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.CompactSupport

/-!
# Compactly supported closed forms on a compact manifold

On a compact manifold every smooth form has compact support (Tau Ceti's
`TauCeti.compactlySupportedForms_eq_top`), so the compactly supported closed forms are exactly the
closed forms. This file records that equality, so that a closed form on a compact manifold can be
fed to Tau Ceti's results about compactly supported cohomology, such as the Poincaré pairing.

## Main results

* `TauCeti.compactlySupportedClosedForms_eq_closedForms`: on a compact manifold, the submodule of
  compactly supported closed `k`-forms is the submodule of closed `k`-forms.

## References

* [R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §1.
-/

public section

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- On a compact manifold, a smooth `k`-form is a compactly supported closed form exactly when it
is closed. -/
@[simp]
theorem compactlySupportedClosedForms_eq_closedForms [CompactSpace M] (k : ℕ) :
    compactlySupportedClosedForms I M k = closedForms I M k :=
  le_antisymm (compactlySupportedClosedForms_le_closedForms I k) fun _ hφ ↦
    (mem_compactlySupportedClosedForms I).2 ⟨by simp [compactlySupportedForms_eq_top], hφ⟩

end TauCeti

end
