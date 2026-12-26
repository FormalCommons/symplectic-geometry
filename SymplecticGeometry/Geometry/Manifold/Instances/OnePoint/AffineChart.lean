/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

/-!
# The affine chart of the Riemann sphere in real coordinates

Tau Ceti's affine chart `OnePoint.affineChart` reads a finite point `z` of `OnePoint ℂ` as `z`.
Composed with Mathlib's real coordinates `Complex.equivRealProdCLM : ℂ ≃L[ℝ] ℝ × ℝ`, it reads
the finite points of the Riemann sphere as points of the real plane. This file records facts
about that reading, with few imports.

## Main results

* `OnePoint.injOn_equivRealProdCLM_affineChart`: distinct finite points of the Riemann sphere
  have distinct readings in the affine chart and real coordinates.
-/

public section

namespace OnePoint

open Set

/-- Distinct finite points of the Riemann sphere have distinct readings in the affine chart and
the real coordinates `Complex.equivRealProdCLM`. -/
theorem injOn_equivRealProdCLM_affineChart :
    InjOn (fun y : OnePoint ℂ ↦ Complex.equivRealProdCLM (affineChart y)) {y | y ≠ ∞} :=
  Complex.equivRealProdCLM.injective.comp_injOn <| by
    simpa only [affineChart_source, compl_singleton_eq] using affineChart.injOn

end OnePoint

end
