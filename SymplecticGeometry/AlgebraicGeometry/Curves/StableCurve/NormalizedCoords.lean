/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Moduli
import Mathlib.Analysis.Complex.Polynomial.Basic
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.Topology.Compactification.OnePoint.CrossRatio
import SymplecticGeometry.Topology.Compactification.OnePoint.Nhds
import TauCeti.Data.Fin.VecNotation
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Normalized coordinates of points of the space of stable curves

This file proves identities between the normalized coordinates `normalizedCoords w t` of a point
`w` of `moduliSet L`, defined in `Moduli.lean`, with respect to different triples of labels
`t : Fin 3 ↪ L`. They hold for configurations of distinct points, and pass to the closure along
configurations whose cross ratios tend to `w`.

Every point of `moduliSet L` is a limit of cross ratios of configurations that put the marks of
`t` at `0`, `1`, `∞` (`exists_tendsto_crossRatios_of_mem_moduliSet`): take any sequence whose
cross ratios tend to `w`, and move each configuration by a Möbius map. Along any such family,
the points of the configurations tend to the normalized coordinates of `w`
(`tendsto_of_tendsto_crossRatios`). Both limits, stated label by label for the points and
quadruple by quadruple for the cross ratios, are the form that the proofs below use
(`exists_tendsto_normalizedCoords_of_mem_moduliSet`). When the normalized coordinates are
distinct, they form a configuration whose cross ratios are `w`
(`eq_crossRatios_normalizedCoords`).

Two identities of cross ratios of configurations pass to all of `moduliSet L` along such
sequences, where both sides are continuous at the limit. If the coordinates of a second triple
`t'` with respect to `t` are distinct, the coordinates with respect to `t'` are their images under
the Möbius map that sends those three to `0`, `1`, `∞`
(`normalizedCoords_eq_crossRatio_normalizedCoords`). And `w` at `c, b, a, e` is the product of
`w` at `c, b, a, d` and `w` at `c, d, a, e` when these two are finite (`apply_eq_coe_mul`).

The value of `w` at a quadruple `q` is the normalized coordinate of `q 3` with respect to the
first three labels of `q`. So by the change of triple, `w` is determined by its normalized
coordinates with respect to a family of triples once every triple of labels has distinct
coordinates with respect to one of them (`eq_of_forall_normalizedCoords_eq`).

## Main results

* `SymplecticGeometry.StableCurve.exists_tendsto_crossRatios_of_mem_moduliSet`: normalized
  configurations whose cross ratios approximate a point of `moduliSet L`.
* `SymplecticGeometry.StableCurve.tendsto_of_tendsto_crossRatios`: their points tend to the
  normalized coordinates.
* `SymplecticGeometry.StableCurve.exists_tendsto_normalizedCoords_of_mem_moduliSet`: normalized
  approximating configurations, stated label by label and quadruple by quadruple.
* `SymplecticGeometry.StableCurve.eq_crossRatios_normalizedCoords`: a point of `moduliSet L`
  whose normalized coordinates are distinct is the vector of cross ratios of a configuration.
* `SymplecticGeometry.StableCurve.normalizedCoords_eq_crossRatio_normalizedCoords`: the
  normalized coordinates with respect to another triple, through a cross ratio.
* `SymplecticGeometry.StableCurve.apply_eq_crossRatio_normalizedCoords`: the value of `w` at a
  quadruple, as a cross ratio of normalized coordinates.
* `SymplecticGeometry.StableCurve.apply_eq_coe_mul`: the value of `w` at `c, b, a, e` is the
  product of its finite values at `c, b, a, d` and at `c, d, a, e`.
* `SymplecticGeometry.StableCurve.apply_eq_apply_of_coe_eq_swap_pairs`: the value of `w` does
  not change when the two pairs of a quadruple are exchanged.
* `SymplecticGeometry.StableCurve.apply_eq_apply_of_coe_eq_swap_within_pairs`: nor when the two
  labels of each pair are exchanged.
* `SymplecticGeometry.StableCurve.exists_perm_apply_three_eq_and_apply_trans_eq`: a reordering
  of a quadruple by the Klein four-group that moves any label last and keeps the value of `w`.
* `SymplecticGeometry.StableCurve.apply_eq_coe_mul_of_swap_pairs`: the same product, with the
  second factor read at `a, e, c, d`.
* `SymplecticGeometry.StableCurve.apply_eq_inversion_smul_of_coe_eq_swap_first_third`: exchanging
  the first and third labels of a quadruple inverts the value of `w`.
* `SymplecticGeometry.StableCurve.eq_of_forall_normalizedCoords_eq`: a point of `moduliSet L` is
  determined by its normalized coordinates with respect to a family of triples that separates
  every triple of labels.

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

/-- A point `w` of `moduliSet L` whose normalized coordinates with respect to three labels are
distinct is the vector of cross ratios of the configuration that they form. -/
theorem eq_crossRatios_normalizedCoords {w : (Fin 4 ↪ L) → OnePoint ℂ} (hw : w ∈ moduliSet L)
    {t : Fin 3 ↪ L} (h : Injective (normalizedCoords w t)) :
    w = crossRatios ⟨normalizedCoords w t, h⟩ := by
  obtain ⟨p, hpc, hpw⟩ := exists_tendsto_normalizedCoords_of_mem_moduliSet hw t
  refine tendsto_nhds_unique (tendsto_pi_nhds.2 fun q ↦ ?_)
    (tendsto_crossRatios (tendsto_pi_nhds.2 hpc))
  simpa only [crossRatios_apply] using hpw q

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
  obtain ⟨p, hpc, hpw⟩ := exists_tendsto_normalizedCoords_of_mem_moduliSet hw t
  have hp : Tendsto (fun n ↦ crossRatios (p n)) atTop (𝓝 w) :=
    tendsto_pi_nhds.2 fun q ↦ by simpa only [crossRatios_apply] using hpw q
  refine tendsto_nhds_unique
    (tendsto_pi_nhds.1 (((continuous_normalizedCoords t').tendsto w).comp hp) i) ?_
  simp only [comp_def, normalizedCoords_crossRatios]
  have hev (j : L) : Continuous fun z : L → OnePoint ℂ ↦ z j := continuous_apply j
  exact ((hev (t' 0)).continuousAt.crossRatio (hev (t' 1)).continuousAt
    (hev (t' 2)).continuousAt (hev i).continuousAt (h.ne (by decide : (0 : Fin 3) ≠ 1))
    (h.ne (by decide : (0 : Fin 3) ≠ 2)) (h.ne (by decide : (1 : Fin 3) ≠ 2))).tendsto.comp
    (tendsto_pi_nhds.2 hpc)

/-- **The value at a quadruple as a cross ratio of normalized coordinates.** Let
`w ∈ moduliSet L`, `t` a triple of labels and `q` a quadruple of labels whose first three labels
have distinct normalized coordinates with respect to `t`. Then `w q` is the cross ratio of the
normalized coordinates of `q 0`, `q 1`, `q 2`, `q 3` with respect to `t`: it is the normalized
coordinate of `q 3` with respect to the first three labels of `q` (`normalizedCoords_init_last`),
which the change of triple `normalizedCoords_eq_crossRatio_normalizedCoords` writes through `t`. -/
theorem apply_eq_crossRatio_normalizedCoords {w : (Fin 4 ↪ L) → OnePoint ℂ}
    (hw : w ∈ moduliSet L) {t : Fin 3 ↪ L} {q : Fin 4 ↪ L}
    (h : Injective fun k ↦ normalizedCoords w t (Fin.Embedding.init q k)) :
    w q = crossRatio (normalizedCoords w t (q 0)) (normalizedCoords w t (q 1))
      (normalizedCoords w t (q 2)) (normalizedCoords w t (q 3)) := by
  rw [← normalizedCoords_init_last w q, normalizedCoords_eq_crossRatio_normalizedCoords hw h]
  simp [Fin.Embedding.init_apply]

/-- **The cross ratio across a label, as a product.** Let `w ∈ moduliSet L`, and let `q₁`, `q₂`,
`q` be the quadruples of labels `c, b, a, d`, then `c, d, a, e`, then `c, b, a, e`. If `w q₁` and
`w q₂` are finite, then `w q` is their product. For configurations, this says that the Möbius map
sending `c`, `d`, `a` to `0`, `1`, `∞` is the one sending `c`, `b`, `a` there divided by its value
at `d` (`OnePoint.crossRatio_eq_coe_mul`). -/
theorem apply_eq_coe_mul {w : (Fin 4 ↪ L) → OnePoint ℂ} (hw : w ∈ moduliSet L) {a b c d e : L}
    {q₁ q₂ q : Fin 4 ↪ L} (h₁ : ⇑q₁ = ![c, b, a, d]) (h₂ : ⇑q₂ = ![c, d, a, e])
    (h : ⇑q = ![c, b, a, e]) {x y : ℂ} (hx : w q₁ = x) (hy : w q₂ = y) :
    w q = (x * y : ℂ) := by
  obtain ⟨p, hp, -⟩ := exists_tendsto_crossRatios_of_mem_moduliSet hw (Fin.Embedding.init q₁)
  have hlim (r : Fin 4 ↪ L) := tendsto_pi_nhds.1 hp r
  obtain ⟨u, hu, hu'⟩ := exists_tendsto_of_tendsto_coe (hx ▸ hlim q₁)
  obtain ⟨v, hv, hv'⟩ := exists_tendsto_of_tendsto_coe (hy ▸ hlim q₂)
  refine tendsto_nhds_unique (hlim q) <| ((continuous_coe.tendsto _).comp (hu'.mul hv')).congr' ?_
  filter_upwards [hu, hv] with n hn₁ hn₂
  simp only [crossRatios_apply, h₁, h₂, h, comp_apply] at hn₁ hn₂ ⊢
  exact (crossRatio_eq_coe_mul hn₁ hn₂).symm

/-- **Exchanging the two pairs of a quadruple.** For `w ∈ moduliSet L`, the value of `w` at
`q 2, q 3, q 0, q 1` is its value at `q`. For configurations this is the symmetry
`OnePoint.crossRatio_swap_pairs_of_ne` of the cross ratio of four distinct points, and both sides
are continuous in `w`. -/
theorem apply_eq_apply_of_coe_eq_swap_pairs {w : (Fin 4 ↪ L) → OnePoint ℂ}
    (hw : w ∈ moduliSet L) {q q' : Fin 4 ↪ L} (h : ⇑q' = ![q 2, q 3, q 0, q 1]) :
    w q' = w q := by
  have hcl : IsClosed {w : (Fin 4 ↪ L) → OnePoint ℂ | w q' = w q} :=
    isClosed_eq (continuous_apply _) (continuous_apply _)
  rw [moduliSet_def, mem_ofPred_eq] at hw
  refine hcl.closure_subset_iff.2 ?_ hw.2
  rintro _ ⟨p, rfl⟩
  have hp := p.injective.comp q.injective
  simp only [mem_ofPred_eq, crossRatios_apply, h, Matrix.cons_val]
  exact crossRatio_swap_pairs_of_ne (hp.ne (by decide : (0 : Fin 4) ≠ 1))
    (hp.ne (by decide : (0 : Fin 4) ≠ 2)) (hp.ne (by decide : (0 : Fin 4) ≠ 3))
    (hp.ne (by decide : (1 : Fin 4) ≠ 2)) (hp.ne (by decide : (1 : Fin 4) ≠ 3))
    (hp.ne (by decide : (2 : Fin 4) ≠ 3))

/-- **Exchanging the labels within each pair of a quadruple.** For `w ∈ moduliSet L`, the value
of `w` at `q 1, q 0, q 3, q 2` is its value at `q`. For configurations this is the symmetry
`OnePoint.crossRatio_swap_within_pairs_of_ne` of the cross ratio of four distinct points, and both
sides are continuous in `w`. -/
theorem apply_eq_apply_of_coe_eq_swap_within_pairs {w : (Fin 4 ↪ L) → OnePoint ℂ}
    (hw : w ∈ moduliSet L) {q q' : Fin 4 ↪ L} (h : ⇑q' = ![q 1, q 0, q 3, q 2]) :
    w q' = w q := by
  have hcl : IsClosed {w : (Fin 4 ↪ L) → OnePoint ℂ | w q' = w q} :=
    isClosed_eq (continuous_apply _) (continuous_apply _)
  rw [moduliSet_def, mem_ofPred_eq] at hw
  refine hcl.closure_subset_iff.2 ?_ hw.2
  rintro _ ⟨p, rfl⟩
  have hp := p.injective.comp q.injective
  simp only [mem_ofPred_eq, crossRatios_apply, h, Matrix.cons_val]
  exact crossRatio_swap_within_pairs_of_ne (hp.ne (by decide : (0 : Fin 4) ≠ 1))
    (hp.ne (by decide : (0 : Fin 4) ≠ 2)) (hp.ne (by decide : (0 : Fin 4) ≠ 3))
    (hp.ne (by decide : (1 : Fin 4) ≠ 2)) (hp.ne (by decide : (1 : Fin 4) ≠ 3))
    (hp.ne (by decide : (2 : Fin 4) ≠ 3))

/-- **Any label of a quadruple can be moved last.** For every `k : Fin 4` there is a
permutation `σ` of `Fin 4` with `σ 3 = k` such that every `w ∈ moduliSet L` takes the same value
at `q` and at `q ∘ σ`, for every quadruple `q`. The permutations are those of the Klein four-group:
the identity, the exchange of the two pairs (`apply_eq_apply_of_coe_eq_swap_pairs`), the exchange
within each pair (`apply_eq_apply_of_coe_eq_swap_within_pairs`), and their product. -/
theorem exists_perm_apply_three_eq_and_apply_trans_eq (k : Fin 4) :
    ∃ σ : Equiv.Perm (Fin 4), σ 3 = k ∧
      ∀ {w : (Fin 4 ↪ L) → OnePoint ℂ}, w ∈ moduliSet L → ∀ q, w (σ.toEmbedding.trans q) = w q := by
  have hsp {w : (Fin 4 ↪ L) → OnePoint ℂ} (hw : w ∈ moduliSet L) (q : Fin 4 ↪ L) :
      w ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3).toEmbedding.trans q) = w q :=
    apply_eq_apply_of_coe_eq_swap_pairs hw (by ext i; fin_cases i <;> rfl)
  have hwp {w : (Fin 4 ↪ L) → OnePoint ℂ} (hw : w ∈ moduliSet L) (q : Fin 4 ↪ L) :
      w ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3).toEmbedding.trans q) = w q :=
    apply_eq_apply_of_coe_eq_swap_within_pairs hw (by ext i; fin_cases i <;> rfl)
  fin_cases k
  · refine ⟨Equiv.swap 0 1 * Equiv.swap 2 3 * (Equiv.swap 0 2 * Equiv.swap 1 3), by decide,
      fun hw q ↦ ?_⟩
    rw [Equiv.Perm.mul_def, Equiv.trans_toEmbedding, Function.Embedding.trans_assoc, hsp hw,
      hwp hw]
  · exact ⟨_, by decide, fun hw q ↦ hsp hw q⟩
  · exact ⟨_, by decide, fun hw q ↦ hwp hw q⟩
  · exact ⟨1, rfl, fun _ _ ↦ rfl⟩

/-- **The cross ratio across a label, as a product, with the pairs of the second quadruple
exchanged.** Let `w ∈ moduliSet L`, and let `q₁`, `q₂`, `q` be the quadruples of labels
`c, b, a, d`, then `a, e, c, d`, then `c, b, a, e`. If `w q₁` and `w q₂` are finite, then `w q`
is their product. This is `apply_eq_coe_mul`, where `w q₂` is the value at `c, d, a, e` by
`apply_eq_apply_of_coe_eq_swap_pairs`. -/
theorem apply_eq_coe_mul_of_swap_pairs {w : (Fin 4 ↪ L) → OnePoint ℂ} (hw : w ∈ moduliSet L)
    {a b c d e : L} {q₁ q₂ q : Fin 4 ↪ L} (h₁ : ⇑q₁ = ![c, b, a, d]) (h₂ : ⇑q₂ = ![a, e, c, d])
    (h : ⇑q = ![c, b, a, e]) {x y : ℂ} (hx : w q₁ = x) (hy : w q₂ = y) :
    w q = (x * y : ℂ) := by
  refine apply_eq_coe_mul hw h₁
    (q₂ := (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3).toEmbedding.trans q₂) ?_ h hx
    (hy ▸ apply_eq_apply_of_coe_eq_swap_pairs hw ?_)
  · rw [Function.Embedding.coe_trans, Equiv.coe_toEmbedding, h₂, Matrix.vec4_comp_swap_pairs]
  · rw [Function.Embedding.coe_trans, Equiv.coe_toEmbedding, h₂, Matrix.vec4_comp_swap_pairs]
    simp

/-- **Exchanging the first and third labels of a quadruple.** For `w ∈ moduliSet L`, the value of
`w` at `q 2, q 1, q 0, q 3` is the image of its value at `q` under the inversion `z ↦ z⁻¹`, which
exchanges `0` and `∞`. For configurations this is `OnePoint.crossRatio_swap_first_third`, since
the cross ratio of four distinct points is neither `0` nor `∞` (`OnePoint.crossRatio_mem_compl`),
and both sides are continuous in `w`. -/
theorem apply_eq_inversion_smul_of_coe_eq_swap_first_third {w : (Fin 4 ↪ L) → OnePoint ℂ}
    (hw : w ∈ moduliSet L) {q q' : Fin 4 ↪ L} (h : ⇑q' = ![q 2, q 1, q 0, q 3]) :
    w q' = inversion (K := ℂ) • w q := by
  have hcl : IsClosed {w : (Fin 4 ↪ L) → OnePoint ℂ | w q' = inversion (K := ℂ) • w q} :=
    isClosed_eq (continuous_apply _) ((continuous_const_smul _).comp (continuous_apply _))
  rw [moduliSet_def, mem_ofPred_eq] at hw
  refine hcl.closure_subset_iff.2 ?_ hw.2
  rintro _ ⟨p, rfl⟩
  have hc := crossRatio_mem_compl (q.trans p)
  simp only [Function.Embedding.trans_apply, mem_compl_iff, mem_insert_iff, mem_singleton_iff,
    not_or] at hc
  obtain ⟨t, ht⟩ := ne_infty_iff_exists.1 hc.2.2
  have h0 : t ≠ 0 := by
    rintro rfl
    exact hc.1 ht.symm
  simp only [mem_ofPred_eq, crossRatios_apply, h, Matrix.cons_val, ← ht, inversion_smul_coe h0]
  exact crossRatio_swap_first_third ht.symm h0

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
  obtain ⟨v, hv⟩ := ht (Fin.Embedding.init q)
  rw [apply_eq_crossRatio_normalizedCoords hw hv,
    apply_eq_crossRatio_normalizedCoords hw' (h v ▸ hv), h v]

end StableCurve

end SymplecticGeometry

end
