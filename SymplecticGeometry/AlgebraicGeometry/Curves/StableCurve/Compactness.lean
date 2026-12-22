/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing
public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.Coincidence
import Mathlib.Analysis.Complex.Polynomial.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Clutch
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Forget.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.Cluster
import SymplecticGeometry.Logic.Embedding.Option
import SymplecticGeometry.Topology.Compactification.OnePoint.CrossRatio
import SymplecticGeometry.Topology.Compactification.OnePoint.Nhds
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity
import TauCeti.Topology.Constructions.Pi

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

Two identities of cross ratios of configurations pass to all of `moduliSet L` along such
sequences, where both sides are continuous at the limit. If the coordinates of a second triple
`t'` with respect to `t` are distinct, the coordinates with respect to `t'` are their images under
the Möbius map that sends those three to `0`, `1`, `∞`
(`normalizedCoords_eq_crossRatio_normalizedCoords`). And `w` at `c, b, a, e` is the product of
`w` at `c, b, a, d` and `w` at `c, d, a, e` when these two are finite (`apply_eq_coe_mul`).

The value of `w` at a quadruple `q` is the normalized coordinate of `q 3` with respect to the
first three labels of `q`. So by the change of triple, `w` is determined by its normalized
coordinates with respect to a family of triples once every triple of labels has distinct
coordinates with respect to one of them (`eq_of_forall_normalizedCoords_eq`). Near the point of a
stable tree `C`, take for each component the triple of a choice of three labels whose marks
project onto it at distinct points: a triple of labels sees a component of `C`
(`TreeCurve.median`), where its coordinates are distinct at `C`, and they stay distinct
nearby. Hence on a neighbourhood of `C.toModuli hC` a point is determined by its normalized
coordinates on the components
(`TreeCurve.exists_mem_nhds_eq_of_forall_normalizedCoords_eq`).

When some normalized coordinates coincide, the labels whose coordinate is a given point `c` form
a cluster. The limit lemmas of `Quadruple/Cluster.lean`, applied to normalized approximating
configurations, constrain `w` at a quadruple `q` of labels that meets the cluster. If `q` has a
single label in the cluster, swapping it for another label of the cluster leaves `w q` unchanged;
the same holds for a single label of `q` outside the cluster and the labels outside it. If `q`
has exactly two labels in the cluster, at the positions `k` and `l`, then `w q` is
`crossRatioOfPair ℂ k l`, the value of the cross ratio at a coincidence of those two points.

The cross ratios of a clutching satisfy the same constraints (`Clutch.lean`), and this gives every
point of `moduliSet L` as the cross ratios of a stable tree of spheres
(`TreeCurve.exists_crossRatios_eq`). The proof is by strong induction on the number of labels. If
the normalized coordinates are distinct, a tree with one component does. Otherwise take a cluster
`I`; it and its complement `J` each have at least two labels, since the labels of `t` have the
distinct coordinates `0`, `1`, `∞`. Restrict `w` to the labels of `I` together with one label of
`J`, and to those of `J` together with one label of `I`. By induction these restrictions are the
cross ratios of stable trees, and their clutching, relabelled by `L`, is a stable tree whose cross
ratios are `w`. Together with the reconstruction of a stable tree from its cross ratios
(`Reconstruction.lean`), this identifies the isomorphism classes of stable trees of spheres with
`Moduli L` (`TreeCurve.isoClassEquiv`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.isoClassEquiv`: the bijection from the isomorphism
  classes of stable trees of spheres to `Moduli L`.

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
* `SymplecticGeometry.StableCurve.normalizedCoords_eq_crossRatio_normalizedCoords`: the
  normalized coordinates with respect to another triple, through a cross ratio.
* `SymplecticGeometry.StableCurve.apply_eq_coe_mul`: the value of `w` at `c, b, a, e` is the
  product of its finite values at `c, b, a, d` and at `c, d, a, e`.
* `SymplecticGeometry.StableCurve.eq_of_forall_normalizedCoords_eq`: a point of `moduliSet L` is
  determined by its normalized coordinates with respect to a family of triples that separates
  every triple of labels.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_mem_nhds_eq_of_forall_normalizedCoords_eq`:
  near the point of a stable tree, a point of `Moduli L` is determined by its normalized
  coordinates with respect to triples of labels that see the components of the tree.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_crossRatios_eq`: every point of `moduliSet L`
  is the vector of cross ratios of a stable tree of spheres.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_toModuli_eq`: the same, for points of
  `Moduli L` and `TreeCurve.toModuli`.
* `SymplecticGeometry.StableCurve.TreeCurve.nonempty_iso_iff_toModuli_eq`: two stable trees of
  spheres are isomorphic exactly when they have the same point of `Moduli L`.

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

/-! ### Identities between cross ratios on the closure -/

/-- **Change of the normalizing triple.** Let `w ∈ moduliSet L`, and let `t`, `t'` be triples of
labels such that the normalized coordinates of `t' 0`, `t' 1`, `t' 2` with respect to `t` are
distinct. Then the normalized coordinates of `w` with respect to `t'` are the images of those
with respect to `t` under the Möbius map that sends the coordinates of `t' 0`, `t' 1`, `t' 2`
to `0`, `1`, `∞`. -/
theorem normalizedCoords_eq_crossRatio_normalizedCoords {w : (Fin 4 ↪ L) → OnePoint ℂ}
    (hw : w ∈ moduliSet L) {t t' : Fin 3 ↪ L} (h : Injective fun k ↦ normalizedCoords w t (t' k))
    (i : L) :
    normalizedCoords w t' i = crossRatio (normalizedCoords w t (t' 0))
      (normalizedCoords w t (t' 1)) (normalizedCoords w t (t' 2)) (normalizedCoords w t i) := by
  obtain ⟨p, hp, hpt⟩ := exists_tendsto_crossRatios_of_mem_moduliSet hw t
  have hc := tendsto_of_tendsto_crossRatios hp (.of_forall fun n ↦ (hpt n).1)
    (.of_forall fun n ↦ (hpt n).2.1) (.of_forall fun n ↦ (hpt n).2.2)
  refine tendsto_nhds_unique
    (tendsto_pi_nhds.1 (((continuous_normalizedCoords t').tendsto w).comp hp) i) ?_
  simp only [comp_def, normalizedCoords_crossRatios]
  let Q : Fin 4 → L := ![t' 0, t' 1, t' 2, i]
  exact (continuousAt_crossRatio_of_pairwise_ne (p := fun k ↦ normalizedCoords w t (Q k))
    (h.ne (by decide : (0 : Fin 3) ≠ 1)) (h.ne (by decide : (0 : Fin 3) ≠ 2))
    (h.ne (by decide : (1 : Fin 3) ≠ 2))).tendsto.comp
    (tendsto_pi_nhds.2 fun k ↦ tendsto_pi_nhds.1 hc (Q k))

/-- **The cross ratio across a label, as a product.** Let `w ∈ moduliSet L`, and let `q₁`, `q₂`,
`q` be the quadruples of labels `c, b, a, d`, then `c, d, a, e`, then `c, b, a, e`. If `w q₁` and
`w q₂` are finite, then `w q` is their product. For configurations, this says that the Möbius map
sending `c`, `d`, `a` to `0`, `1`, `∞` is the one sending `c`, `b`, `a` there divided by its value
at `d` (`OnePoint.crossRatio_eq_coe_mul`). -/
theorem apply_eq_coe_mul {w : (Fin 4 ↪ L) → OnePoint ℂ} (hw : w ∈ moduliSet L) {a b c d e : L}
    {q₁ q₂ q : Fin 4 ↪ L} (h₁ : ⇑q₁ = ![c, b, a, d]) (h₂ : ⇑q₂ = ![c, d, a, e])
    (h : ⇑q = ![c, b, a, e]) {x y : ℂ} (hx : w q₁ = x) (hy : w q₂ = y) :
    w q = (x * y : ℂ) := by
  obtain ⟨p, hp, -⟩ := exists_tendsto_crossRatios_of_mem_moduliSet hw (Fin.castSuccEmb.trans q₁)
  have hlim (r : Fin 4 ↪ L) := tendsto_pi_nhds.1 hp r
  obtain ⟨u, hu, hu'⟩ := exists_tendsto_of_tendsto_coe (hx ▸ hlim q₁)
  obtain ⟨v, hv, hv'⟩ := exists_tendsto_of_tendsto_coe (hy ▸ hlim q₂)
  refine tendsto_nhds_unique (hlim q) <| ((continuous_coe.tendsto _).comp (hu'.mul hv')).congr' ?_
  filter_upwards [hu, hv] with n hn₁ hn₂
  simp only [crossRatios_apply, h₁, h₂, h, comp_apply] at hn₁ hn₂ ⊢
  exact (crossRatio_eq_coe_mul hn₁ hn₂).symm

/-! ### Points determined by their normalized coordinates -/

/-- **A point of `moduliSet L` is determined by normalized coordinates that separate every
triple.** Let `t` be a family of triples of labels such that for every triple `q` of labels,
the normalized coordinates of `q 0`, `q 1`, `q 2` with respect to some `t v` are distinct. If
`w'` has the same normalized coordinates as `w` with respect to every `t v`, then `w = w'`: the
value at a quadruple `q` is the normalized coordinate of `q 3` with respect to `q 0`, `q 1`,
`q 2`, which the change of triple writes through the normalized coordinates with respect to
`t v`. -/
theorem eq_of_forall_normalizedCoords_eq {ι : Type*} {w w' : (Fin 4 ↪ L) → OnePoint ℂ}
    (hw : w ∈ moduliSet L) (hw' : w' ∈ moduliSet L) {t : ι → Fin 3 ↪ L}
    (ht : ∀ q : Fin 3 ↪ L, ∃ v, Injective fun k ↦ normalizedCoords w (t v) (q k))
    (h : ∀ v, normalizedCoords w (t v) = normalizedCoords w' (t v)) : w = w' := by
  funext q
  obtain ⟨v, hv⟩ := ht (Fin.castSuccEmb.trans q)
  have hv' : Injective fun k ↦ normalizedCoords w' (t v) ((Fin.castSuccEmb.trans q) k) := by
    simpa only [h v] using hv
  have hq : q 3 ∉ range (Fin.castSuccEmb.trans q) := by
    rintro ⟨k, hk⟩
    have := q.injective hk
    fin_cases k <;> simp_all
  have hsnoc : Fin.Embedding.snoc (Fin.castSuccEmb.trans q) hq = q := by
    ext k : 1
    rw [Fin.Embedding.coe_snoc_three]
    fin_cases k <;> simp
  rw [← hsnoc, ← normalizedCoords_of_notMem w hq, ← normalizedCoords_of_notMem w' hq,
    normalizedCoords_eq_crossRatio_normalizedCoords hw hv,
    normalizedCoords_eq_crossRatio_normalizedCoords hw' hv', h v]

/-! ### Every point of the space comes from a stable tree -/

namespace TreeCurve

/-- **The clutching along a cluster has the cross ratios `w`.** Let `w ∈ moduliSet L`, let `I` be
the labels whose normalized coordinate is `c` and `J` the others, and let `i₀ ∈ I`, `j₀ ∈ J`. If
`C₁` has the cross ratios of `w` on `I`, with its mark `none` standing for `j₀`, and `C₂` those of
`w` on `J`, with `none` standing for `i₀`, then the clutching of `C₁` and `C₂`, relabelled by `L`,
has the cross ratios `w`. -/
private theorem crossRatios_reindex_clutch {w : (Fin 4 ↪ L) → OnePoint ℂ} (hw : w ∈ moduliSet L)
    {t : Fin 3 ↪ L} {c : OnePoint ℂ} [DecidablePred fun l ↦ normalizedCoords w t l = c]
    {i₀ j₀ : L} (hi₀ : normalizedCoords w t i₀ = c) (hj₀ : normalizedCoords w t j₀ ≠ c)
    (C₁ : TreeCurve (Option {l // normalizedCoords w t l = c}))
    (C₂ : TreeCurve (Option {l // ¬normalizedCoords w t l = c}))
    (h₁ : ∀ q, C₁.crossRatios q = w (q.trans ((Function.Embedding.subtype _).optionElim j₀
      (by simpa using hj₀))))
    (h₂ : ∀ q, C₂.crossRatios q = w (q.trans ((Function.Embedding.subtype _).optionElim i₀
      (by simpa using hi₀)))) :
    ((C₁.clutch C₂).reindex (Equiv.sumCompl _).symm.toEmbedding).crossRatios = w := by
  funext q
  rw [crossRatios_reindex]
  by_cases hI : ∀ k l, normalizedCoords w t (q k) = c → normalizedCoords w t (q l) = c → k = l
  · -- At most one label of `q` lies in the cluster: the cross ratio is read off from `C₂`.
    obtain ⟨q', hq'⟩ := q.exists_option_subtype (fun l ↦ ¬normalizedCoords w t l = c)
      fun k l hk hl ↦ hI k l (not_not.1 hk) (not_not.1 hl)
    have hq (k : Fin 4) : q' k =
        Sum.elim (fun _ ↦ none) Option.some ((q.trans (Equiv.sumCompl _).symm.toEmbedding) k) := by
      by_cases hk : normalizedCoords w t (q k) = c <;>
        simp [hq', hk, Equiv.sumCompl_symm_apply_of_pos, Equiv.sumCompl_symm_apply_of_neg]
    have hval (k : Fin 4) : (q'.trans ((Function.Embedding.subtype _).optionElim i₀
        (by simpa using hi₀))) k = if normalizedCoords w t (q k) = c then i₀ else q k := by
      by_cases hk : normalizedCoords w t (q k) = c <;> simp [hq', hk]
    rw [crossRatios_clutch_of_inr C₁ C₂ hq, h₂]
    by_cases hk : ∃ k, normalizedCoords w t (q k) = c
    · obtain ⟨k, hk⟩ := hk
      exact apply_eq_apply_of_normalizedCoords_eq hw
        (fun j hj ↦ by
          simp [hval, show ¬normalizedCoords w t (q j) = c from fun h ↦ hj (hI j k h hk)]) hk
        (by simp [hval, hk, hi₀]) fun j hj h ↦ hj (hI j k h hk)
    · push Not at hk
      congr 1
      ext k
      simp [hval, hk k]
  by_cases hJ : ∀ k l, normalizedCoords w t (q k) ≠ c → normalizedCoords w t (q l) ≠ c → k = l
  · -- At most one label of `q` lies outside the cluster: the cross ratio is read off from `C₁`.
    obtain ⟨q', hq'⟩ := q.exists_option_subtype (fun l ↦ normalizedCoords w t l = c) hJ
    have hq (k : Fin 4) : q' k =
        Sum.elim Option.some (fun _ ↦ none) ((q.trans (Equiv.sumCompl _).symm.toEmbedding) k) := by
      by_cases hk : normalizedCoords w t (q k) = c <;>
        simp [hq', hk, Equiv.sumCompl_symm_apply_of_pos, Equiv.sumCompl_symm_apply_of_neg]
    have hval (k : Fin 4) : (q'.trans ((Function.Embedding.subtype _).optionElim j₀
        (by simpa using hj₀))) k = if normalizedCoords w t (q k) = c then q k else j₀ := by
      by_cases hk : normalizedCoords w t (q k) = c <;> simp [hq', hk]
    rw [crossRatios_clutch_of_inl C₁ C₂ hq, h₁]
    by_cases hk : ∃ k, normalizedCoords w t (q k) ≠ c
    · obtain ⟨k, hk⟩ := hk
      exact apply_eq_apply_of_normalizedCoords_ne hw
        (fun j hj ↦ by simp [hval, not_not.1 fun h ↦ hj (hJ j k h hk)]) hk
        (by simpa [hval, hk] using hj₀) fun j hj ↦ not_not.1 fun h ↦ hj (hJ j k h hk)
    · push Not at hk
      congr 1
      ext k
      simp [hval, hk k]
  -- Two labels of `q` lie in the cluster and two outside it.
  push Not at hI hJ
  obtain ⟨k, l, hk, hl, hkl⟩ := hI
  obtain ⟨m, n, hm, hn, hmn⟩ := hJ
  have hne (r : Fin 4) (hrk : r ≠ k) (hrl : r ≠ l) : normalizedCoords w t (q r) ≠ c := by
    -- Otherwise `k`, `l`, `r`, `m`, `n` would be five distinct positions.
    intro hr
    have hmk : m ≠ k := by rintro rfl; exact hm hk
    have hml : m ≠ l := by rintro rfl; exact hm hl
    have hmr : m ≠ r := by rintro rfl; exact hm hr
    have hnk : n ≠ k := by rintro rfl; exact hn hk
    have hnl : n ≠ l := by rintro rfl; exact hn hl
    have hnr : n ≠ r := by rintro rfl; exact hn hr
    omega
  rw [crossRatios_clutch_eq_crossRatioOfPair C₁ C₂ hkl (a := ⟨q k, hk⟩) (b := ⟨q l, hl⟩)
    (by simp [Equiv.sumCompl_symm_apply_of_pos, hk])
    (by simp [Equiv.sumCompl_symm_apply_of_pos, hl])
    fun r hrk hrl ↦ ⟨⟨q r, hne r hrk hrl⟩, by
      simp [Equiv.sumCompl_symm_apply_of_neg, hne r hrk hrl]⟩,
    apply_eq_crossRatioOfPair_of_normalizedCoords_eq hw hkl hk hl hne]

/-- **Every point of the space of stable curves comes from a stable tree.** Every point `w` of
`moduliSet L` is the vector of cross ratios of a stable tree of spheres with marks labelled by
`L`. -/
theorem exists_crossRatios_eq {w : (Fin 4 ↪ L) → OnePoint ℂ} (hw : w ∈ moduliSet L) :
    ∃ C : TreeCurve L, C.IsStable ∧ C.crossRatios = w := by
  classical
  induction hn : Fintype.card L using Nat.strong_induction_on generalizing L with
  | _ n ih =>
  subst hn
  have hL : 3 ≤ Fintype.card L := by
    rw [moduliSet_def] at hw
    exact hw.1
  obtain ⟨t⟩ : Nonempty (Fin 3 ↪ L) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hL)
  by_cases hinj : Injective (normalizedCoords w t)
  · -- Distinct normalized coordinates: a tree with one component.
    exact ⟨ofConfig ⟨_, hinj⟩, isStable_ofConfig _ hL,
      by rw [crossRatios_ofConfig, ← eq_crossRatios_normalizedCoords hw hinj]⟩
  -- A cluster of at least two labels: those with the normalized coordinate of `a`.
  obtain ⟨a, b, hab, hne⟩ := not_injective_iff.1 hinj
  -- Two labels of `t` lie outside the cluster, since their normalized coordinates are distinct.
  have ht : Injective fun k ↦ normalizedCoords w t (t k) := Fin.injective_three_iff.2 (by simp)
  obtain ⟨h01, h02, h12⟩ := Fin.injective_three_iff.1 ht
  obtain ⟨j₁, j₂, hj, hj₁, hj₂⟩ : ∃ j₁ j₂, j₁ ≠ j₂ ∧ normalizedCoords w t j₁ ≠
      normalizedCoords w t a ∧ normalizedCoords w t j₂ ≠ normalizedCoords w t a := by
    by_cases h0 : normalizedCoords w t (t 0) = normalizedCoords w t a
    · exact ⟨t 1, t 2, t.injective.ne (by decide),
        fun h ↦ h01 (h0.trans h.symm),
        fun h ↦ h02 (h0.trans h.symm)⟩
    by_cases h1 : normalizedCoords w t (t 1) = normalizedCoords w t a
    · exact ⟨t 0, t 2, t.injective.ne (by decide), h0,
        fun h ↦ h12 (h1.trans h.symm)⟩
    exact ⟨t 0, t 1, t.injective.ne (by decide), h0, h1⟩
  have hcard : Fintype.card {l // normalizedCoords w t l = normalizedCoords w t a} +
      Fintype.card {l // ¬normalizedCoords w t l = normalizedCoords w t a} = Fintype.card L := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl _)
  have hI : 1 < Fintype.card {l // normalizedCoords w t l = normalizedCoords w t a} :=
    Fintype.one_lt_card_iff.2 ⟨⟨a, rfl⟩, ⟨b, hab.symm⟩, by simpa [Subtype.ext_iff] using hne⟩
  have hJ : 1 < Fintype.card {l // ¬normalizedCoords w t l = normalizedCoords w t a} :=
    Fintype.one_lt_card_iff.2 ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩, by simpa [Subtype.ext_iff] using hj⟩
  -- The restrictions of `w` to the cluster and to its complement come from stable trees.
  have h₁ : 3 ≤ Fintype.card (Option {l // normalizedCoords w t l = normalizedCoords w t a}) := by
    rw [Fintype.card_option]
    omega
  have h₂ : 3 ≤ Fintype.card (Option {l // ¬normalizedCoords w t l = normalizedCoords w t a}) := by
    rw [Fintype.card_option]
    omega
  obtain ⟨C₁, hC₁, hw₁⟩ := ih _ (by rw [Fintype.card_option]; omega)
    (StableCurve.forget ((Function.Embedding.subtype _).optionElim j₁ (by simpa using hj₁)) h₁
      ⟨w, hw⟩).property rfl
  obtain ⟨C₂, hC₂, hw₂⟩ := ih _ (by rw [Fintype.card_option]; omega)
    (StableCurve.forget ((Function.Embedding.subtype _).optionElim a (by simp)) h₂
      ⟨w, hw⟩).property rfl
  exact ⟨_, (isStable_reindex_equiv_iff _ _).2 (IsStable.clutch C₁ C₂ hC₁ hC₂),
    crossRatios_reindex_clutch hw rfl hj₁ C₁ C₂ (fun q ↦ by rw [hw₁, forget_apply])
      fun q ↦ by rw [hw₂, forget_apply]⟩

/-- **Every point of `Moduli L` is the point of a stable tree.** Every point `w` of `Moduli L` is
`C.toModuli hC` for a stable tree of spheres `C` with marks labelled by `L`. -/
theorem exists_toModuli_eq (w : Moduli L) :
    ∃ (C : TreeCurve L) (hC : C.IsStable), C.toModuli hC = w := by
  obtain ⟨C, hC, hCw⟩ := exists_crossRatios_eq w.property
  exact ⟨C, hC, Subtype.ext ((C.coe_toModuli hC).trans hCw)⟩

/-! ### Points near a stable tree -/

/-- **Near a stable tree, a point of `Moduli L` is determined by its normalized coordinates on
the components.** Let `t v` be, for each component `v` of a stable tree `C`, three labels whose
marks project onto `v` at pairwise distinct points. Then on some neighbourhood of
`C.toModuli hC`, two points with the same normalized coordinates with respect to every `t v` are
equal. -/
theorem exists_mem_nhds_eq_of_forall_normalizedCoords_eq {C : TreeCurve L} (hC : C.IsStable)
    {t : C.V → Fin 3 ↪ L} (ht : ∀ v, Injective fun k ↦ C.pointToward v (t v k)) :
    ∃ U ∈ 𝓝 (C.toModuli hC), ∀ w ∈ U, ∀ w' ∈ U,
      (∀ v, normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) (t v) = normalizedCoords w' (t v)) →
        w = w' := by
  -- Every triple `q` has distinct normalized coordinates with respect to the triple of the
  -- component that it sees, at `C` and hence nearby.
  have hU : ∀ᶠ w : Moduli L in 𝓝 (C.toModuli hC), ∀ q : Fin 3 ↪ L,
      Injective fun k ↦ normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) (t (C.median q)) (q k) := by
    refine eventually_all.2 fun q ↦ ?_
    have h := (injective_pointToward_iff_injective_normalizedCoords (ht (C.median q)) q).1
      (injective_pointToward_median q)
    rw [← coe_toModuli C hC] at h
    have hc : Continuous fun (w : Moduli L) (k : Fin 3) ↦
        normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) (t (C.median q)) (q k) :=
      continuous_pi fun k ↦ (continuous_apply (q k)).comp
        ((continuous_normalizedCoords _).comp continuous_subtypeVal)
    exact hc.continuousAt.preimage_mem_nhds (TauCeti.isOpen_setOf_injective.mem_nhds h)
  exact ⟨_, hU, fun w hw w' _ h ↦ Subtype.ext
    (eq_of_forall_normalizedCoords_eq w.property w'.property (fun q ↦ ⟨_, hw q⟩) h)⟩

/-! ### Isomorphism classes of stable trees -/

/-- **Stable trees are isomorphic exactly when they have the same point of `Moduli L`.** -/
theorem nonempty_iso_iff_toModuli_eq {C C' : TreeCurve L} (hC : C.IsStable) (hC' : C'.IsStable) :
    Nonempty (C.Iso C') ↔ C.toModuli hC = C'.toModuli hC' := by
  rw [nonempty_iso_iff_crossRatios_eq hC hC', ← coe_toModuli C hC, ← coe_toModuli C' hC',
    Subtype.coe_inj]

variable (L) in
/-- **The space of stable curves is the set of isomorphism classes of stable trees of spheres.**
The bijection from the isomorphism classes of stable trees of spheres with marks labelled by `L`
to `Moduli L` that sends the class of a tree to its cross ratios. -/
noncomputable def isoClassEquiv : Quotient (isoSetoid L) ≃ Moduli L :=
  Equiv.ofBijective
    (Quotient.lift (fun C ↦ C.val.toModuli C.property) fun _ _ h ↦
      let ⟨e⟩ := isoSetoid_apply.1 h
      toModuli_eq_of_iso _ e _ _)
    ⟨Quotient.ind₂ fun C C' h ↦ Quotient.sound <| isoSetoid_apply.2
      ((nonempty_iso_iff_toModuli_eq C.property C'.property).2 h),
    fun w ↦ let ⟨C, hC, h⟩ := exists_toModuli_eq w
      ⟨⟦⟨C, hC⟩⟧, h⟩⟩

/-- The class of a stable tree of spheres goes to its point of `Moduli L`. -/
@[simp]
theorem isoClassEquiv_mk (C : TreeCurve L) (hC : C.IsStable) :
    isoClassEquiv L ⟦⟨C, hC⟩⟧ = C.toModuli hC :=
  (rfl)

end TreeCurve

end StableCurve

end SymplecticGeometry

end
