/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Moduli
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Embedding
import TauCeti.Geometry.Manifold.Instances.OnePoint.Quadruple.Basic
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Compactness of the space of stable curves

This file studies a point `w` of `moduliSet L` through configurations of distinct points whose
cross ratios tend to `w`.

Three distinct labels `t : Fin 3 ↪ L` fix a normalization: `normalizedCoords w t i` is `w` at the
quadruple `t 0, t 1, t 2, i` when `i` is none of the `t k`, and `0`, `1`, `∞` at `t 0`, `t 1`,
`t 2`. For the cross ratios of a configuration `p`, it is the image of `p i` under the Möbius map
that sends `p (t 0)`, `p (t 1)`, `p (t 2)` to `0`, `1`, `∞` (`normalizedCoords_crossRatios`); for
the cross ratios of a tree of spheres it is `TreeCurve.crossRatioWith`.

Every point of `moduliSet L` is a limit of cross ratios of configurations that put the marks of
`t` at `0`, `1`, `∞` (`exists_tendsto_crossRatios_of_mem_moduliSet`): take any sequence whose
cross ratios tend to `w`, and move each configuration by a Möbius map. Along any such family,
the points of the configurations tend to the normalized coordinates of `w`
(`tendsto_of_tendsto_crossRatios`). When the normalized coordinates are distinct, they form a
configuration whose cross ratios are `w` (`eq_crossRatios_normalizedCoords`).

## Main definitions

* `SymplecticGeometry.StableCurve.normalizedCoords`: the coordinates of the labels of a vector of
  cross ratios, normalized by three labels.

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
open scoped MatrixGroups

namespace SymplecticGeometry

namespace StableCurve

variable {L : Type*}

/-! ### Normalized coordinates -/

open Classical in
/-- The coordinates of the labels of a vector `w` of cross ratios, normalized by three distinct
labels `t`: for a label `i` that is none of the `t k`, the value of `w` at the quadruple
`t 0, t 1, t 2, i`, and `0`, `1`, `∞` at `t 0`, `t 1`, `t 2`. -/
noncomputable def normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) (t : Fin 3 ↪ L) (i : L) :
    OnePoint ℂ :=
  if h : i ∈ range t then
    ![((0 : ℂ) : OnePoint ℂ), (1 : ℂ), ∞] (t.invOfMemRange ⟨i, h⟩)
  else w (Fin.Embedding.snoc t h)

open Classical in
theorem normalizedCoords_def (w : (Fin 4 ↪ L) → OnePoint ℂ) (t : Fin 3 ↪ L) (i : L) :
    normalizedCoords w t i =
      if h : i ∈ range t then
        ![((0 : ℂ) : OnePoint ℂ), (1 : ℂ), ∞] (t.invOfMemRange ⟨i, h⟩)
      else w (Fin.Embedding.snoc t h) :=
  (rfl)

/-- The normalized coordinates of the three normalizing labels are `0`, `1`, `∞`. -/
@[simp]
theorem normalizedCoords_apply_self (w : (Fin 4 ↪ L) → OnePoint ℂ) (t : Fin 3 ↪ L) (k : Fin 3) :
    normalizedCoords w t (t k) = ![((0 : ℂ) : OnePoint ℂ), (1 : ℂ), ∞] k := by
  rw [normalizedCoords_def, dite_eq_left (mem_range_self k)]
  simp

/-- The normalized coordinate of a label that is not one of the three normalizing labels is a
value of the vector of cross ratios. -/
theorem normalizedCoords_of_notMem (w : (Fin 4 ↪ L) → OnePoint ℂ) {t : Fin 3 ↪ L} {i : L}
    (h : i ∉ range t) : normalizedCoords w t i = w (Fin.Embedding.snoc t h) := by
  rw [normalizedCoords_def, dite_eq_right h]

/-- The normalized coordinates depend continuously on the vector of cross ratios. -/
@[fun_prop]
theorem continuous_normalizedCoords (t : Fin 3 ↪ L) :
    Continuous fun w : (Fin 4 ↪ L) → OnePoint ℂ ↦ normalizedCoords w t := by
  refine continuous_pi fun i ↦ ?_
  by_cases h : i ∈ range t
  · simpa only [normalizedCoords_def, dite_eq_left h] using continuous_const
  · simpa only [normalizedCoords_def, dite_eq_right h] using continuous_apply _

/-- The normalized coordinates of the cross ratios of a configuration `p`: the cross ratio of
`p (t 0)`, `p (t 1)`, `p (t 2)` with `p i`, the image of `p i` under the Möbius map that sends
`p (t 0)`, `p (t 1)`, `p (t 2)` to `0`, `1`, `∞`. -/
theorem normalizedCoords_crossRatios (p : L ↪ OnePoint ℂ) (t : Fin 3 ↪ L) (i : L) :
    normalizedCoords (crossRatios p) t i =
      crossRatio (p (t 0)) (p (t 1)) (p (t 2)) (p i) := by
  have h01 : p (t 0) ≠ p (t 1) := by simp
  have h02 : p (t 0) ≠ p (t 2) := by simp
  have h12 : p (t 1) ≠ p (t 2) := by simp
  by_cases hi : i ∈ range t
  · obtain ⟨k, rfl⟩ := hi
    rw [normalizedCoords_apply_self]
    fin_cases k
    · exact (crossRatio_fourth_eq_first h01 h02 h12).symm
    · exact (crossRatio_fourth_eq_second h01 h02 h12).symm
    · exact (crossRatio_fourth_eq_third _ _ _).symm
  · rw [normalizedCoords_of_notMem _ hi, crossRatios_apply]
    simp [Fin.Embedding.snoc, Fin.snoc, Fin.castPred, Fin.castLT]

/-- For a configuration that puts the three normalizing labels at `0`, `1`, `∞`, the normalized
coordinates of its cross ratios are its points. -/
theorem normalizedCoords_crossRatios_of_eq {p : L ↪ OnePoint ℂ} {t : Fin 3 ↪ L}
    (h0 : p (t 0) = (0 : ℂ)) (h1 : p (t 1) = (1 : ℂ)) (h2 : p (t 2) = ∞) :
    normalizedCoords (crossRatios p) t = p := by
  ext i
  rw [normalizedCoords_crossRatios, h0, h1, h2, crossRatio_zero_one_infty]

/-- The cross ratio of three labels with a fourth in a tree of spheres is the normalized
coordinate of the cross ratios of the tree. -/
theorem TreeCurve.crossRatioWith_eq_normalizedCoords (C : TreeCurve L) (t : Fin 3 ↪ L) (i : L) :
    C.crossRatioWith t i = normalizedCoords C.crossRatios t i := by
  by_cases h : i ∈ range t
  · obtain ⟨k, rfl⟩ := h
    simp
  · rw [TreeCurve.crossRatioWith_of_notMem h, normalizedCoords_of_notMem _ h]

/-! ### Normalized approximating configurations -/

/-- The cross ratios of configurations depend continuously on the configuration: if the points
of `p n` tend to those of `p`, the cross ratios of `p n` tend to those of `p`. -/
theorem tendsto_crossRatios {ι : Type*} {l : Filter ι} {p : ι → L ↪ OnePoint ℂ}
    {p₀ : L ↪ OnePoint ℂ} (h : Tendsto (fun n ↦ ⇑(p n)) l (𝓝 ⇑p₀)) :
    Tendsto (fun n ↦ crossRatios (p n)) l (𝓝 (crossRatios p₀)) := by
  refine tendsto_pi_nhds.2 fun q ↦ ?_
  simp only [crossRatios_apply]
  have hq : Tendsto (fun n ↦ ⇑(p n) ∘ q) l (𝓝 (⇑p₀ ∘ q)) :=
    tendsto_pi_nhds.2 fun k ↦ tendsto_pi_nhds.1 h (q k)
  exact ((continuousOn_crossRatio (𝕜 := ℂ)) _ (p₀.injective.comp q.injective)).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hq, Eventually.of_forall fun n ↦
      (p n).injective.comp q.injective⟩)

/-- **The points of normalized approximating configurations tend to the normalized
coordinates.** If the cross ratios of configurations `p n` that put `t 0`, `t 1`, `t 2` at `0`,
`1`, `∞` tend to `w`, the points of `p n` tend to the normalized coordinates of `w`. -/
theorem tendsto_of_tendsto_crossRatios {ι : Type*} {l : Filter ι} {w : (Fin 4 ↪ L) → OnePoint ℂ}
    {t : Fin 3 ↪ L} {p : ι → L ↪ OnePoint ℂ}
    (hp : Tendsto (fun n ↦ crossRatios (p n)) l (𝓝 w)) (h0 : ∀ n, p n (t 0) = (0 : ℂ))
    (h1 : ∀ n, p n (t 1) = (1 : ℂ)) (h2 : ∀ n, p n (t 2) = ∞) :
    Tendsto (fun n ↦ ⇑(p n)) l (𝓝 (normalizedCoords w t)) := by
  refine (((continuous_normalizedCoords t).tendsto w).comp hp).congr fun n ↦ ?_
  exact normalizedCoords_crossRatios_of_eq (h0 n) (h1 n) (h2 n)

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
    (tendsto_of_tendsto_crossRatios hp (fun n ↦ (hpt n).1) (fun n ↦ (hpt n).2.1)
      fun n ↦ (hpt n).2.2))

end StableCurve

end SymplecticGeometry

end
