/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Moduli
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Compactness of the space of stable curves

This file studies a point `w` of `moduliSet L` through configurations of distinct points whose
cross ratios tend to `w`.

Three distinct labels `t : Fin 3 ↪ L` fix a normalization, through the coordinates
`normalizedCoords w t` of `Moduli.lean`.

Every point of `moduliSet L` is a limit of cross ratios of configurations that put the marks of
`t` at `0`, `1`, `∞` (`exists_tendsto_crossRatios_of_mem_moduliSet`): take any sequence whose
cross ratios tend to `w`, and move each configuration by a Möbius map. Along any such family,
the points of the configurations tend to the normalized coordinates of `w`
(`tendsto_of_tendsto_crossRatios`). When the normalized coordinates are distinct, they form a
configuration whose cross ratios are `w` (`eq_crossRatios_normalizedCoords`).

## Main results

* `SymplecticGeometry.StableCurve.exists_tendsto_crossRatios_of_mem_moduliSet`: normalized
  configurations whose cross ratios approximate a point of `moduliSet L`.
* `SymplecticGeometry.StableCurve.tendsto_of_tendsto_crossRatios`: their points tend to the
  normalized coordinates.
* `SymplecticGeometry.StableCurve.eq_crossRatios_normalizedCoords`: a point of `moduliSet L`
  whose normalized coordinates are distinct is the vector of cross ratios of a configuration.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open Filter Function Set Topology OnePoint

namespace SymplecticGeometry

namespace StableCurve

variable {L : Type*}

/-! ### Normalized approximating configurations -/

/-- **The points of normalized approximating configurations tend to the normalized
coordinates.** If the cross ratios of configurations `p n` that eventually put `t 0`, `t 1`, `t 2`
at `0`, `1`, `∞` tend to `w`, the points of `p n` tend to the normalized coordinates of `w`. -/
theorem tendsto_of_tendsto_crossRatios {ι : Type*} {l : Filter ι} {w : (Fin 4 ↪ L) → OnePoint ℂ}
    {t : Fin 3 ↪ L} {p : ι → L ↪ OnePoint ℂ}
    (hp : Tendsto (fun n ↦ crossRatios (p n)) l (𝓝 w))
    (h0 : ∀ᶠ n in l, p n (t 0) = (0 : ℂ)) (h1 : ∀ᶠ n in l, p n (t 1) = (1 : ℂ))
    (h2 : ∀ᶠ n in l, p n (t 2) = ∞) :
    Tendsto (fun n ↦ ⇑(p n)) l (𝓝 (normalizedCoords w t)) := by
  refine (((continuous_normalizedCoords t).tendsto w).comp hp).congr' ?_
  filter_upwards [h0, h1, h2] with n hn0 hn1 hn2
  exact normalizedCoords_crossRatios_of_eq hn0 hn1 hn2

variable [Fintype L]

/-- **Normalized approximating configurations.** Every point `w` of `moduliSet L` is the limit
of the cross ratios of a sequence of configurations that put three given labels `t 0`, `t 1`,
`t 2` at `0`, `1`, `∞`. -/
theorem exists_tendsto_crossRatios_of_mem_moduliSet {w : (Fin 4 ↪ L) → OnePoint ℂ}
    (hw : w ∈ moduliSet L) (t : Fin 3 ↪ L) :
    ∃ p : ℕ → L ↪ OnePoint ℂ, Tendsto (fun n ↦ crossRatios (p n)) atTop (𝓝 w) ∧
      ∀ n, p n (t 0) = (0 : ℂ) ∧ p n (t 1) = (1 : ℂ) ∧ p n (t 2) = ∞ := by
  rw [moduliSet_def, mem_ofPred_eq] at hw
  obtain ⟨x, hx, hxw⟩ := mem_closure_iff_seq_limit.1 hw.2
  choose p hp using hx
  have hg (n : ℕ) := (existsUnique_psl_smul_zero_one_infty_eq (K := ℂ)
    (x := p n (t 0)) (y := p n (t 1)) (z := p n (t 2)) (by simp) (by simp) (by simp)).exists
  choose g hg using hg
  refine ⟨fun n ↦ (g n)⁻¹ • p n, ?_, fun n ↦ ?_⟩
  · simpa only [crossRatios_smul, hp] using hxw
  · obtain ⟨h0, h1, h2⟩ := hg n
    simp only [FunLike.coe_smul, Pi.smul_apply, ← h0, ← h1, ← h2, inv_smul_smul,
      and_self]

/-- A point `w` of `moduliSet L` whose normalized coordinates with respect to three labels are
distinct is the vector of cross ratios of the configuration that they form. -/
theorem eq_crossRatios_normalizedCoords {w : (Fin 4 ↪ L) → OnePoint ℂ} (hw : w ∈ moduliSet L)
    {t : Fin 3 ↪ L} (h : Injective (normalizedCoords w t)) :
    w = crossRatios ⟨normalizedCoords w t, h⟩ := by
  obtain ⟨p, hp, hpt⟩ := exists_tendsto_crossRatios_of_mem_moduliSet hw t
  exact tendsto_nhds_unique hp (tendsto_crossRatios
    (tendsto_of_tendsto_crossRatios hp (.of_forall fun n ↦ (hpt n).1)
      (.of_forall fun n ↦ (hpt n).2.1) (.of_forall fun n ↦ (hpt n).2.2)))

end StableCurve

end SymplecticGeometry

end
