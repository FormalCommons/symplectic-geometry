/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Moduli
public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.Coincidence
import Mathlib.Analysis.Complex.Polynomial.Basic
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.Cluster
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

When some normalized coordinates coincide, the labels whose coordinate is a given point `c` form
a cluster. The limit lemmas of `Quadruple/Cluster.lean`, applied to normalized approximating
configurations, constrain `w` at a quadruple `q` of labels that meets the cluster. If `q` has a
single label in the cluster, swapping it for another label of the cluster leaves `w q` unchanged;
the same holds for a single label of `q` outside the cluster and the labels outside it. If `q`
has exactly two labels in the cluster, at the positions `k` and `l`, then `w q` is
`crossRatioOfPair ℂ k l`, the value of the cross ratio at a coincidence of those two points.

## Main results

* `SymplecticGeometry.StableCurve.exists_tendsto_crossRatios_of_mem_moduliSet`: normalized
  configurations whose cross ratios approximate a point of `moduliSet L`.
* `SymplecticGeometry.StableCurve.tendsto_of_tendsto_crossRatios`: their points tend to the
  normalized coordinates.
* `SymplecticGeometry.StableCurve.eq_crossRatios_normalizedCoords`: a point of `moduliSet L`
  whose normalized coordinates are distinct is the vector of cross ratios of a configuration.
* `SymplecticGeometry.StableCurve.exists_tendsto_normalizedCoords_of_mem_moduliSet`: the same
  approximation, stated label by label and quadruple by quadruple.
* `SymplecticGeometry.StableCurve.apply_eq_apply_of_normalizedCoords_eq`,
  `SymplecticGeometry.StableCurve.apply_eq_apply_of_normalizedCoords_ne`,
  `SymplecticGeometry.StableCurve.apply_eq_crossRatioOfPair_of_normalizedCoords_eq`: the
  constraints on `w` at quadruples that meet a cluster.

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

/-! ### Clusters of normalized coordinates -/

/-- Every point `w` of `moduliSet L` is approached by a sequence of configurations whose points
tend to the normalized coordinates of `w` with respect to `t`, label by label, and whose cross
ratio at each quadruple `q` of labels tends to `w q`. -/
theorem exists_tendsto_normalizedCoords_of_mem_moduliSet {w : (Fin 4 ↪ L) → OnePoint ℂ}
    (hw : w ∈ moduliSet L) (t : Fin 3 ↪ L) :
    ∃ p : ℕ → L ↪ OnePoint ℂ,
      (∀ i, Tendsto (fun n ↦ p n i) atTop (𝓝 (normalizedCoords w t i))) ∧
      ∀ q : Fin 4 ↪ L, Tendsto (fun n ↦ crossRatio (p n (q 0)) (p n (q 1)) (p n (q 2))
        (p n (q 3))) atTop (𝓝 (w q)) := by
  obtain ⟨p, hp, hpt⟩ := exists_tendsto_crossRatios_of_mem_moduliSet hw t
  have hc := tendsto_of_tendsto_crossRatios hp (.of_forall fun n ↦ (hpt n).1)
    (.of_forall fun n ↦ (hpt n).2.1) (.of_forall fun n ↦ (hpt n).2.2)
  exact ⟨p, fun i ↦ tendsto_pi_nhds.1 hc i, fun q ↦ by
    simpa only [crossRatios_apply] using tendsto_pi_nhds.1 hp q⟩

/-- **Replacing a label of a cluster.** Let `w ∈ moduliSet L`, and let `q`, `q'` be quadruples of
labels that agree away from the position `k`, such that the normalized coordinates of `q k` and
`q' k` are a point `c` and those of the other labels of `q` are not. Then `w q' = w q`. -/
theorem apply_eq_apply_of_normalizedCoords_eq {w : (Fin 4 ↪ L) → OnePoint ℂ}
    (hw : w ∈ moduliSet L) {t : Fin 3 ↪ L} {c : OnePoint ℂ} {q q' : Fin 4 ↪ L} {k : Fin 4}
    (hq : ∀ j, j ≠ k → q' j = q j) (hk : normalizedCoords w t (q k) = c)
    (hk' : normalizedCoords w t (q' k) = c)
    (hne : ∀ j, j ≠ k → normalizedCoords w t (q j) ≠ c) :
    w q' = w q := by
  obtain ⟨p, hpc, hpw⟩ := exists_tendsto_normalizedCoords_of_mem_moduliSet hw t
  have e (n : ℕ) : update (⇑(p n) ∘ ⇑q) k (p n (q' k)) = ⇑(p n) ∘ ⇑q' := by
    rw [← comp_update, ← eq_update_iff.2 ⟨rfl, hq⟩]
  have h := tendsto_crossRatio_update_of_tendsto_of_ne (k := k) (z := fun n ↦ p n (q' k))
    (x := fun n ↦ ⇑(p n) ∘ ⇑q) (p := fun j ↦ normalizedCoords w t (q j))
    (.of_forall fun n ↦ (p n).injective.comp q.injective)
    (.of_forall fun n ↦ e n ▸ (p n).injective.comp q'.injective)
    (fun j ↦ hpc (q j)) (by rw [hk, ← hk']; exact hpc (q' k)) (fun j hj ↦ hk ▸ hne j hj)
    (hpw q)
  refine tendsto_nhds_unique (hpw q') (h.congr fun n ↦ ?_)
  simp only [e, comp_apply]

/-- **Replacing a label away from a cluster.** Let `w ∈ moduliSet L`, and let `q`, `q'` be
quadruples of labels that agree away from the position `k`, such that the normalized coordinates
of the labels `q j`, `j ≠ k`, are a point `c` and those of `q k` and `q' k` are not. Then
`w q' = w q`. -/
theorem apply_eq_apply_of_normalizedCoords_ne {w : (Fin 4 ↪ L) → OnePoint ℂ}
    (hw : w ∈ moduliSet L) {t : Fin 3 ↪ L} {c : OnePoint ℂ} {q q' : Fin 4 ↪ L} {k : Fin 4}
    (hq : ∀ j, j ≠ k → q' j = q j) (hk : normalizedCoords w t (q k) ≠ c)
    (hk' : normalizedCoords w t (q' k) ≠ c)
    (heq : ∀ j, j ≠ k → normalizedCoords w t (q j) = c) :
    w q' = w q := by
  obtain ⟨p, hpc, hpw⟩ := exists_tendsto_normalizedCoords_of_mem_moduliSet hw t
  have e (n : ℕ) : update (⇑(p n) ∘ ⇑q) k (p n (q' k)) = ⇑(p n) ∘ ⇑q' := by
    rw [← comp_update, ← eq_update_iff.2 ⟨rfl, hq⟩]
  have h := tendsto_crossRatio_update_of_tendsto_of_forall_ne (k := k)
    (x := fun n ↦ ⇑(p n) ∘ ⇑q) (z := fun n ↦ p n (q' k))
    (.of_forall fun n ↦ (p n).injective.comp q.injective)
    (.of_forall fun n ↦ e n ▸ (p n).injective.comp q'.injective)
    (fun j hj ↦ heq j hj ▸ hpc (q j)) (hpc (q k)) (hpc (q' k)) hk hk' (hpw q)
  refine tendsto_nhds_unique (hpw q') (h.congr fun n ↦ ?_)
  simp only [e, comp_apply]

/-- **A quadruple with two labels in a cluster.** Let `w ∈ moduliSet L`, and let `q` be a
quadruple of labels such that the normalized coordinates of `q k` and `q l`, for positions
`k ≠ l`, are a point `c` and those of the two other labels of `q` are not. Then `w q` is
`crossRatioOfPair ℂ k l`. -/
theorem apply_eq_crossRatioOfPair_of_normalizedCoords_eq {w : (Fin 4 ↪ L) → OnePoint ℂ}
    (hw : w ∈ moduliSet L) {t : Fin 3 ↪ L} {c : OnePoint ℂ} {q : Fin 4 ↪ L} {k l : Fin 4}
    (hkl : k ≠ l) (hk : normalizedCoords w t (q k) = c) (hl : normalizedCoords w t (q l) = c)
    (hne : ∀ m, m ≠ k → m ≠ l → normalizedCoords w t (q m) ≠ c) :
    w q = crossRatioOfPair ℂ k l := by
  obtain ⟨p, hpc, hpw⟩ := exists_tendsto_normalizedCoords_of_mem_moduliSet hw t
  exact tendsto_nhds_unique (hpw q) (tendsto_crossRatio_crossRatioOfPair_of_tendsto hkl
    (.of_forall fun n ↦ (p n).injective.comp q.injective) (fun m ↦ hpc (q m))
    (hk.trans hl.symm) (fun m hm₁ hm₂ ↦ hk ▸ hne m hm₁ hm₂))

end StableCurve

end SymplecticGeometry

end
