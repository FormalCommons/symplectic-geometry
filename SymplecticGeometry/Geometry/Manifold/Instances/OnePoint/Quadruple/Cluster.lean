/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.Coincidence
import TauCeti.Algebra.Field.CrossRatio
import TauCeti.Topology.Compactification.OnePoint.Nhds

/-!
# Limits of cross ratios of quadruples with a cluster of points

Let `x n` be a family of injective quadruples of points of `OnePoint 𝕜`, over a proper
algebraically closed normed field `𝕜` such as `ℂ`, converging pointwise along a filter, and such
that some of the four points come together in the limit. This file describes what happens to
the cross ratio `crossRatio (x n 0) (x n 1) (x n 2) (x n 3)` in three situations, which are those
met in the compactification of the moduli space of marked spheres by cross ratios, where points
cluster at a node (McDuff–Salamon, Appendix D):

* if one point of a cluster is replaced by another point that converges to the same limit, while
  the three other points converge away from it, the limit of the cross ratio does not change
  (`OnePoint.tendsto_crossRatio_update_of_tendsto_of_ne`);
* if three points converge to the same limit and the fourth one, converging away from it, is
  replaced by another point converging away from it, the limit of the cross ratio does not change
  (`OnePoint.tendsto_crossRatio_update_of_tendsto_of_forall_ne`);
* if exactly two points, at the positions `i` and `j`, converge to the same limit, the cross
  ratio tends to `OnePoint.crossRatioOfPair 𝕜 i j`, also when the two other points come
  together (`OnePoint.tendsto_crossRatio_crossRatioOfPair_of_tendsto`). This extends
  `OnePoint.tendsto_crossRatio_crossRatioOfPair`, where the two other points have distinct limits.

In none of them are the limits of the other points required to be distinct.

The proofs first move all points by one Möbius transformation that sends every limit to a finite
point (`OnePoint.exists_psl_smul_ne_infty`), which does not change the cross ratio. Then the
points are eventually finite (`OnePoint.exists_tendsto_of_tendsto_coe`), and the cross ratio is
`(d - a) (b - c) / ((d - c) (b - a))` (Tau Ceti's `OnePoint.crossRatio_coe`), which is Tau Ceti's
cross ratio of field elements `TauCeti.crossRatio d b a c`. In the first two situations the
quotient of the two cross ratios that are compared is a quotient of two products of two
differences with the same nonzero limit, so it tends to `1`, and then the two cross ratios have
the same limit (`OnePoint.tendsto_coe_of_tendsto_coe_of_tendsto_div`). In the third, the factors
of the formula that do not involve both points of the cluster have nonzero limits; where the
factor of these two points is in the denominator, the cross ratio tends to `∞`
(`OnePoint.tendsto_coe_div_infty`).

## Main results

* `OnePoint.tendsto_coe_of_tendsto_coe_of_tendsto_div`: if `r n` converges in `OnePoint 𝕜` and
  `s n / r n` tends to `1`, then `s n` has the same limit.
* `OnePoint.tendsto_coe_div_infty`: a quotient whose numerator has a nonzero limit and whose
  denominator tends to `0` tends to `∞`.
* `OnePoint.exists_psl_smul_ne_infty`: a Möbius transformation sends finitely many given points
  to finite points.
* `OnePoint.tendsto_crossRatio_update_of_tendsto_of_ne`: replacing a point of a cluster.
* `OnePoint.tendsto_crossRatio_update_of_tendsto_of_forall_ne`: replacing a point away from a
  cluster of three.
* `OnePoint.tendsto_crossRatio_crossRatioOfPair_of_tendsto`: the limit at a cluster of two
  points.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Appendix D (the compactification of the moduli space of marked
  spheres by cross ratios).
-/

public section

open Filter Function Bornology Topology
open scoped MatrixGroups

namespace OnePoint

section Topology

variable {ι : Type*} {l : Filter ι}

/-- A family of points of `OnePoint X` that converges to a finite point `v` is eventually given
by a family of points of `X` that converges to `v`. -/
theorem exists_tendsto_of_tendsto_coe {X : Type*} [TopologicalSpace X] {f : ι → OnePoint X}
    {v : X} (hf : Tendsto f l (𝓝 (v : OnePoint X))) :
    ∃ y : ι → X, (∀ᶠ n in l, f n = y n) ∧ Tendsto y l (𝓝 v) := by
  have hev : ∀ᶠ n in l, f n = (((f n).elim v id : X) : OnePoint X) := by
    filter_upwards [hf (isOpen_range_coe.mem_nhds ⟨v, rfl⟩)] with n ⟨y, hy⟩
    rw [← hy, elim_some, id]
  refine ⟨fun n ↦ (f n).elim v id, hev, ?_⟩
  exact isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 (hf.congr' hev)

end Topology

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜] {ι : Type*} {l : Filter ι}

/-- Let `y n` and `y' n` be injective quadruples of points of `𝕜` that agree away from the
position `k`, with `y n` converging to `p` and `y' n k` to `q`. If the limits satisfy the
identities below, the quotient of the cross ratios of `y' n` and of `y n`, in the normalization
of `OnePoint.crossRatio_coe`, tends to `1`: the identities say that the factors of the quotient,
which all involve the position `k`, have equal nonzero limits. -/
private theorem tendsto_crossRatio_div_crossRatio {y y' : ι → Fin 4 → 𝕜} {p : Fin 4 → 𝕜} {q : 𝕜}
    {k : Fin 4} (hy : ∀ᶠ n in l, Injective (y n)) (hy' : ∀ᶠ n in l, Injective (y' n))
    (hyy' : ∀ᶠ n in l, ∀ j, j ≠ k → y' n j = y n j)
    (hp : ∀ j, Tendsto (fun n ↦ y n j) l (𝓝 (p j))) (hq : Tendsto (fun n ↦ y' n k) l (𝓝 q))
    (hpq : ∀ i j, i ≠ k → j ≠ k → (q - p i) * (p k - p j) = (q - p j) * (p k - p i))
    (hpq0 : ∀ i j, i ≠ k → j ≠ k → i ≠ j → (q - p j) * (p k - p i) ≠ 0) :
    Tendsto (fun n ↦ TauCeti.crossRatio (y' n 3) (y' n 1) (y' n 0) (y' n 2) /
      TauCeti.crossRatio (y n 3) (y n 1) (y n 0) (y n 2)) l (𝓝 1) := by
  have hT (i j : Fin 4) (hi : i ≠ k) (hj : j ≠ k) (hij : i ≠ j) :
      Tendsto (fun n ↦ (y' n k - y n i) * (y n k - y n j) / ((y' n k - y n j) * (y n k - y n i)))
        l (𝓝 1) := by
    have h := ((hq.sub (hp i)).mul ((hp k).sub (hp j))).div
      ((hq.sub (hp j)).mul ((hp k).sub (hp i))) (hpq0 i j hi hj hij)
    rwa [hpq i j hi hj, div_self (hpq0 i j hi hj hij)] at h
  have hev (i j : Fin 4) (hi : i ≠ k) (hj : j ≠ k) (hij : i ≠ j)
      (he : ∀ n, Injective (y n) → Injective (y' n) → (∀ j, j ≠ k → y' n j = y n j) →
        TauCeti.crossRatio (y' n 3) (y' n 1) (y' n 0) (y' n 2) /
          TauCeti.crossRatio (y n 3) (y n 1) (y n 0) (y n 2) =
        (y' n k - y n i) * (y n k - y n j) / ((y' n k - y n j) * (y n k - y n i))) :
      Tendsto (fun n ↦ TauCeti.crossRatio (y' n 3) (y' n 1) (y' n 0) (y' n 2) /
        TauCeti.crossRatio (y n 3) (y n 1) (y n 0) (y n 2)) l (𝓝 1) :=
    (hT i j hi hj hij).congr'
      (by filter_upwards [hy, hy', hyy'] with n h₁ h₂ h₃ using (he n h₁ h₂ h₃).symm)
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *
  · refine hev 3 1 (by decide) (by decide) (by decide) fun n h₁ h₂ h₃ ↦ ?_
    have h₄ (a b : Fin 4) (hab : a ≠ b) : y n a - y n b ≠ 0 := sub_ne_zero.2 (h₁.ne hab)
    have h₅ (a b : Fin 4) (hab : a ≠ b) : y' n a - y' n b ≠ 0 := sub_ne_zero.2 (h₂.ne hab)
    have := h₄ 0 1 (by decide); have := h₄ 0 2 (by decide); have := h₄ 0 3 (by decide)
    have := h₄ 1 2 (by decide); have := h₄ 1 3 (by decide); have := h₄ 2 3 (by decide)
    have := h₄ 1 0 (by decide); have := h₄ 2 0 (by decide); have := h₄ 3 0 (by decide)
    have := h₄ 2 1 (by decide); have := h₄ 3 1 (by decide); have := h₄ 3 2 (by decide)
    have := h₅ 0 1 (by decide); have := h₅ 0 2 (by decide); have := h₅ 0 3 (by decide)
    have := h₅ 1 2 (by decide); have := h₅ 1 3 (by decide); have := h₅ 2 3 (by decide)
    have := h₅ 1 0 (by decide); have := h₅ 2 0 (by decide); have := h₅ 3 0 (by decide)
    have := h₅ 2 1 (by decide); have := h₅ 3 1 (by decide); have := h₅ 3 2 (by decide)
    rw [TauCeti.crossRatio_def, TauCeti.crossRatio_def]
    simp only [h₃ 1 (by decide), h₃ 2 (by decide), h₃ 3 (by decide)] at *
    field_simp
    ring
  · refine hev 2 0 (by decide) (by decide) (by decide) fun n h₁ h₂ h₃ ↦ ?_
    have h₄ (a b : Fin 4) (hab : a ≠ b) : y n a - y n b ≠ 0 := sub_ne_zero.2 (h₁.ne hab)
    have h₅ (a b : Fin 4) (hab : a ≠ b) : y' n a - y' n b ≠ 0 := sub_ne_zero.2 (h₂.ne hab)
    have := h₄ 0 1 (by decide); have := h₄ 0 2 (by decide); have := h₄ 0 3 (by decide)
    have := h₄ 1 2 (by decide); have := h₄ 1 3 (by decide); have := h₄ 2 3 (by decide)
    have := h₄ 1 0 (by decide); have := h₄ 2 0 (by decide); have := h₄ 3 0 (by decide)
    have := h₄ 2 1 (by decide); have := h₄ 3 1 (by decide); have := h₄ 3 2 (by decide)
    have := h₅ 0 1 (by decide); have := h₅ 0 2 (by decide); have := h₅ 0 3 (by decide)
    have := h₅ 1 2 (by decide); have := h₅ 1 3 (by decide); have := h₅ 2 3 (by decide)
    have := h₅ 1 0 (by decide); have := h₅ 2 0 (by decide); have := h₅ 3 0 (by decide)
    have := h₅ 2 1 (by decide); have := h₅ 3 1 (by decide); have := h₅ 3 2 (by decide)
    rw [TauCeti.crossRatio_def, TauCeti.crossRatio_def]
    simp only [h₃ 0 (by decide), h₃ 2 (by decide), h₃ 3 (by decide)] at *
    field_simp
  · refine hev 1 3 (by decide) (by decide) (by decide) fun n h₁ h₂ h₃ ↦ ?_
    have h₄ (a b : Fin 4) (hab : a ≠ b) : y n a - y n b ≠ 0 := sub_ne_zero.2 (h₁.ne hab)
    have h₅ (a b : Fin 4) (hab : a ≠ b) : y' n a - y' n b ≠ 0 := sub_ne_zero.2 (h₂.ne hab)
    have := h₄ 0 1 (by decide); have := h₄ 0 2 (by decide); have := h₄ 0 3 (by decide)
    have := h₄ 1 2 (by decide); have := h₄ 1 3 (by decide); have := h₄ 2 3 (by decide)
    have := h₄ 1 0 (by decide); have := h₄ 2 0 (by decide); have := h₄ 3 0 (by decide)
    have := h₄ 2 1 (by decide); have := h₄ 3 1 (by decide); have := h₄ 3 2 (by decide)
    have := h₅ 0 1 (by decide); have := h₅ 0 2 (by decide); have := h₅ 0 3 (by decide)
    have := h₅ 1 2 (by decide); have := h₅ 1 3 (by decide); have := h₅ 2 3 (by decide)
    have := h₅ 1 0 (by decide); have := h₅ 2 0 (by decide); have := h₅ 3 0 (by decide)
    have := h₅ 2 1 (by decide); have := h₅ 3 1 (by decide); have := h₅ 3 2 (by decide)
    rw [TauCeti.crossRatio_def, TauCeti.crossRatio_def]
    simp only [h₃ 0 (by decide), h₃ 1 (by decide), h₃ 3 (by decide)] at *
    field_simp
    ring
  · refine hev 0 2 (by decide) (by decide) (by decide) fun n h₁ h₂ h₃ ↦ ?_
    have h₄ (a b : Fin 4) (hab : a ≠ b) : y n a - y n b ≠ 0 := sub_ne_zero.2 (h₁.ne hab)
    have h₅ (a b : Fin 4) (hab : a ≠ b) : y' n a - y' n b ≠ 0 := sub_ne_zero.2 (h₂.ne hab)
    have := h₄ 0 1 (by decide); have := h₄ 0 2 (by decide); have := h₄ 0 3 (by decide)
    have := h₄ 1 2 (by decide); have := h₄ 1 3 (by decide); have := h₄ 2 3 (by decide)
    have := h₄ 1 0 (by decide); have := h₄ 2 0 (by decide); have := h₄ 3 0 (by decide)
    have := h₄ 2 1 (by decide); have := h₄ 3 1 (by decide); have := h₄ 3 2 (by decide)
    have := h₅ 0 1 (by decide); have := h₅ 0 2 (by decide); have := h₅ 0 3 (by decide)
    have := h₅ 1 2 (by decide); have := h₅ 1 3 (by decide); have := h₅ 2 3 (by decide)
    have := h₅ 1 0 (by decide); have := h₅ 2 0 (by decide); have := h₅ 3 0 (by decide)
    have := h₅ 2 1 (by decide); have := h₅ 3 1 (by decide); have := h₅ 3 2 (by decide)
    rw [TauCeti.crossRatio_def, TauCeti.crossRatio_def]
    simp only [h₃ 0 (by decide), h₃ 1 (by decide), h₃ 2 (by decide)] at *
    field_simp

variable [ProperSpace 𝕜]

/-- If `r n` converges in `OnePoint 𝕜`, possibly to `∞`, and the quotient `s n / r n` tends to
`1`, then `s n` converges to the same limit. -/
theorem tendsto_coe_of_tendsto_coe_of_tendsto_div {r s : ι → 𝕜} {u : OnePoint 𝕜}
    (hr : Tendsto (fun n ↦ (r n : OnePoint 𝕜)) l (𝓝 u))
    (hrs : Tendsto (fun n ↦ s n / r n) l (𝓝 1)) :
    Tendsto (fun n ↦ (s n : OnePoint 𝕜)) l (𝓝 u) := by
  have hs : ∀ᶠ n in l, r n * (s n / r n) = s n := by
    filter_upwards [hrs.eventually_ne one_ne_zero] with n hn
    exact mul_div_cancel₀ _ (right_ne_zero_of_mul (by simpa [div_eq_mul_inv] using hn))
  induction u using OnePoint.rec with
  | infty =>
    rw [TauCeti.tendsto_coe_infty_iff_tendsto_cobounded,
      ← tendsto_norm_atTop_iff_cobounded] at hr ⊢
    refine (hr.atTop_mul_pos one_pos (by simpa using hrs.norm)).congr' ?_
    filter_upwards [hs] with n hn
    rw [← norm_div, ← norm_mul, hn]
  | coe v =>
    replace hr := isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 hr
    refine isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.1 ?_
    simpa using (hr.mul hrs).congr' hs

/-- If `N n` tends to a nonzero limit and `D n` tends to `0` without vanishing, then `N n / D n`
tends to `∞` in `OnePoint 𝕜`. -/
theorem tendsto_coe_div_infty {N D : ι → 𝕜} {ν : 𝕜} (hN : Tendsto N l (𝓝 ν)) (hν : ν ≠ 0)
    (hD : Tendsto D l (𝓝 0)) (hD0 : ∀ᶠ n in l, D n ≠ 0) :
    Tendsto (fun n ↦ ((N n / D n : 𝕜) : OnePoint 𝕜)) l (𝓝 ∞) := by
  rw [TauCeti.tendsto_coe_infty_iff_tendsto_cobounded]
  have h : Tendsto (fun n ↦ D n / N n) l (𝓝[≠] 0) := by
    have h0 := hD.div hN hν
    rw [zero_div] at h0
    refine tendsto_nhdsWithin_iff.2 ⟨h0, ?_⟩
    filter_upwards [hD0, hN.eventually_ne hν] with n h₁ h₂
    exact div_ne_zero h₁ h₂
  refine (tendsto_inv₀_nhdsNE_zero.comp h).congr fun n ↦ ?_
  simp [inv_div]

/-- The cross ratio of a family of injective quadruples of points of `𝕜` converging to `p`, where
`p i = p j` for positions `i < j` and the two other points of `p` differ from `p i`, tends to
`crossRatioOfPair 𝕜 i j`. -/
private theorem tendsto_coe_crossRatio_crossRatioOfPair {y : ι → Fin 4 → 𝕜} {p : Fin 4 → 𝕜}
    {i j : Fin 4} (hij : i < j) (hy : ∀ᶠ n in l, Injective (y n))
    (hp : ∀ m, Tendsto (fun n ↦ y n m) l (𝓝 (p m))) (hpij : p i = p j)
    (hne : ∀ m, m ≠ i → m ≠ j → p m ≠ p i) :
    Tendsto (fun n ↦ ((TauCeti.crossRatio (y n 3) (y n 1) (y n 0) (y n 2) : 𝕜) : OnePoint 𝕜)) l
      (𝓝 (crossRatioOfPair 𝕜 i j)) := by
  simp only [TauCeti.crossRatio_def]
  have hN := ((hp 3).sub (hp 0)).mul ((hp 1).sub (hp 2))
  have hD := ((hp 3).sub (hp 2)).mul ((hp 1).sub (hp 0))
  have hfin (h : (p 3 - p 2) * (p 1 - p 0) ≠ 0) :
      Tendsto (fun n ↦ (((y n 3 - y n 0) * (y n 1 - y n 2) /
        ((y n 3 - y n 2) * (y n 1 - y n 0)) : 𝕜) : OnePoint 𝕜)) l
        (𝓝 (((p 3 - p 0) * (p 1 - p 2) / ((p 3 - p 2) * (p 1 - p 0)) : 𝕜) : OnePoint 𝕜)) :=
    (continuous_coe.tendsto _).comp (hN.div hD h)
  have hinf (hN0 : (p 3 - p 0) * (p 1 - p 2) ≠ 0) (hD0 : (p 3 - p 2) * (p 1 - p 0) = 0) :
      Tendsto (fun n ↦ (((y n 3 - y n 0) * (y n 1 - y n 2) /
        ((y n 3 - y n 2) * (y n 1 - y n 0)) : 𝕜) : OnePoint 𝕜)) l (𝓝 ∞) :=
    tendsto_coe_div_infty hN hN0 (hD0 ▸ hD) (by
      filter_upwards [hy] with n hn
      exact mul_ne_zero (sub_ne_zero.2 (hn.ne (by decide))) (sub_ne_zero.2 (hn.ne (by decide))))
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *
  all_goals try exact absurd hij (by decide)
  · have h₂ := hne 2 (by decide) (by decide)
    have h₃ := hne 3 (by decide) (by decide)
    rw [crossRatioOfPair_zero_one]
    exact hinf (by grind) (by grind)
  · have h₁ := hne 1 (by decide) (by decide)
    have h₃ := hne 3 (by decide) (by decide)
    rw [crossRatioOfPair_zero_two]
    convert hfin (by grind) using 2
    rw [← hpij, div_self (by grind)]
  · have h₁ := hne 1 (by decide) (by decide)
    have h₂ := hne 2 (by decide) (by decide)
    rw [crossRatioOfPair_zero_three]
    convert hfin (by grind) using 2
    rw [hpij, sub_self, zero_mul, zero_div]
  · have h₀ := hne 0 (by decide) (by decide)
    have h₃ := hne 3 (by decide) (by decide)
    rw [crossRatioOfPair_one_two]
    convert hfin (by grind) using 2
    rw [hpij, sub_self, mul_zero, zero_div]
  · have h₀ := hne 0 (by decide) (by decide)
    have h₂ := hne 2 (by decide) (by decide)
    rw [crossRatioOfPair_one_three]
    convert hfin (by grind) using 2
    rw [← hpij, mul_comm (p 1 - p 0), div_self (by grind)]
  · have h₀ := hne 0 (by decide) (by decide)
    have h₁ := hne 1 (by decide) (by decide)
    rw [crossRatioOfPair_two_three]
    exact hinf (by grind) (by grind)

end NormedField

section ProperField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} {l : Filter ι}

variable [DecidableEq 𝕜] [IsAlgClosed 𝕜]

/-- **A Möbius transformation sends finitely many given points to finite points.** -/
theorem exists_psl_smul_ne_infty (S : Finset (OnePoint 𝕜)) :
    ∃ g : PSL(2, 𝕜), ∀ z ∈ S, g • z ≠ ∞ := by
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset S
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq PSL(2, 𝕜) e ∞
  refine ⟨g, fun z hz h ↦ he ?_⟩
  rwa [← smul_left_cancel_iff g |>.1 (h.trans hg.symm)]

omit [IsAlgClosed 𝕜] in
/-- Moving the points of an injective quadruple by a Möbius transformation onto finite points
`y j` gives an injective quadruple `y`, whose cross ratio is that of the original quadruple. -/
private theorem crossRatio_eq_coe_crossRatio {x : Fin 4 → OnePoint 𝕜} {g : PSL(2, 𝕜)}
    {y : Fin 4 → 𝕜} (hx : Injective x) (h : ∀ j, g • x j = y j) :
    Injective y ∧
      crossRatio (x 0) (x 1) (x 2) (x 3) = TauCeti.crossRatio (y 3) (y 1) (y 0) (y 2) := by
  have hy : Injective y := fun i j hij ↦
    hx <| MulAction.injective g <| (h i).trans ((congrArg _ hij).trans (h j).symm)
  refine ⟨hy, ?_⟩
  rw [← crossRatio_psl_smul g, h, h, h, h, TauCeti.crossRatio_def,
    crossRatio_coe (hy.ne (by decide)) (hy.ne (by decide)) (hy.ne (by decide))
      (hy.ne (by decide))]

variable [ProperSpace 𝕜]

/-- A Möbius transformation sends the limits of a family of quadruples and of a family of
points to finite points; after it, the families are eventually finite and converge in `𝕜`. -/
private theorem exists_psl_smul_eq_coe {x : ι → Fin 4 → OnePoint 𝕜} {z : ι → OnePoint 𝕜}
    {p : Fin 4 → OnePoint 𝕜} {q : OnePoint 𝕜} (hp : ∀ j, Tendsto (fun n ↦ x n j) l (𝓝 (p j)))
    (hq : Tendsto z l (𝓝 q)) :
    ∃ (g : PSL(2, 𝕜)) (y : ι → Fin 4 → 𝕜) (w : ι → 𝕜) (p' : Fin 4 → 𝕜) (q' : 𝕜),
      (∀ j, g • p j = p' j) ∧ g • q = q' ∧ (∀ᶠ n in l, ∀ j, g • x n j = y n j) ∧
      (∀ᶠ n in l, g • z n = w n) ∧ (∀ j, Tendsto (fun n ↦ y n j) l (𝓝 (p' j))) ∧
      Tendsto w l (𝓝 q') := by
  classical
  obtain ⟨g, hg⟩ := exists_psl_smul_ne_infty (insert q (Finset.univ.image p))
  choose p' hp' using fun j ↦ ne_infty_iff_exists.1 (hg (p j) (by simp))
  obtain ⟨q', hq'⟩ := ne_infty_iff_exists.1 (hg q (by simp))
  have hcont {f : ι → OnePoint 𝕜} {a : OnePoint 𝕜} (hf : Tendsto f l (𝓝 a)) :
      Tendsto (fun n ↦ g • f n) l (𝓝 (g • a)) :=
    ((continuous_const_smul g).tendsto a).comp hf
  choose y hy using fun j ↦ exists_tendsto_of_tendsto_coe (hp' j ▸ hcont (hp j))
  obtain ⟨w, hw, hw'⟩ := exists_tendsto_of_tendsto_coe (hq' ▸ hcont hq)
  exact ⟨g, fun n j ↦ y j n, w, p', q', fun j ↦ (hp' j).symm, hq'.symm,
    eventually_all.2 fun j ↦ (hy j).1, hw, fun j ↦ (hy j).2, hw'⟩

/-- The common step of `OnePoint.tendsto_crossRatio_update_of_tendsto_of_ne` and
`OnePoint.tendsto_crossRatio_update_of_tendsto_of_forall_ne`: replacing the point at the position
`k` of converging injective quadruples by points converging to `q` does not change the limit of
the cross ratio, provided that after every Möbius transformation that makes the limits finite,
they satisfy the identities of `tendsto_crossRatio_div_crossRatio`. -/
private theorem tendsto_crossRatio_update {x : ι → Fin 4 → OnePoint 𝕜} {z : ι → OnePoint 𝕜}
    {p : Fin 4 → OnePoint 𝕜} {q : OnePoint 𝕜} {k : Fin 4} {u : OnePoint 𝕜}
    (hx : ∀ᶠ n in l, Injective (x n)) (hxz : ∀ᶠ n in l, Injective (update (x n) k (z n)))
    (hp : ∀ j, Tendsto (fun n ↦ x n j) l (𝓝 (p j))) (hz : Tendsto z l (𝓝 q))
    (hpq : ∀ (g : PSL(2, 𝕜)) (p' : Fin 4 → 𝕜) (q' : 𝕜), (∀ j, g • p j = p' j) → g • q = q' →
      (∀ i j, i ≠ k → j ≠ k → (q' - p' i) * (p' k - p' j) = (q' - p' j) * (p' k - p' i)) ∧
        ∀ i j, i ≠ k → j ≠ k → i ≠ j → (q' - p' j) * (p' k - p' i) ≠ 0)
    (hu : Tendsto (fun n ↦ crossRatio (x n 0) (x n 1) (x n 2) (x n 3)) l (𝓝 u)) :
    Tendsto (fun n ↦ crossRatio (update (x n) k (z n) 0) (update (x n) k (z n) 1)
      (update (x n) k (z n) 2) (update (x n) k (z n) 3)) l (𝓝 u) := by
  obtain ⟨g, y, w, p', q', hgp, hgq, hy, hw, hyp, hwq⟩ := exists_psl_smul_eq_coe hp hz
  obtain ⟨h₁, h₂⟩ := hpq g p' q' hgp hgq
  have e₁ : ∀ᶠ n in l, Injective (y n) ∧
      crossRatio (x n 0) (x n 1) (x n 2) (x n 3) =
        TauCeti.crossRatio (y n 3) (y n 1) (y n 0) (y n 2) := by
    filter_upwards [hx, hy] with n hn hyn using crossRatio_eq_coe_crossRatio hn hyn
  have e₂ : ∀ᶠ n in l, Injective (update (y n) k (w n)) ∧
      crossRatio (update (x n) k (z n) 0) (update (x n) k (z n) 1) (update (x n) k (z n) 2)
        (update (x n) k (z n) 3) = TauCeti.crossRatio (update (y n) k (w n) 3)
          (update (y n) k (w n) 1) (update (y n) k (w n) 0) (update (y n) k (w n) 2) := by
    filter_upwards [hxz, hy, hw] with n hn hyn hwn
    refine crossRatio_eq_coe_crossRatio (g := g) hn fun j ↦ ?_
    rcases eq_or_ne j k with rfl | hj
    · simp [hwn]
    · simp [update_of_ne hj, hyn]
  exact (tendsto_coe_of_tendsto_coe_of_tendsto_div (hu.congr' (e₁.mono fun n h ↦ h.2))
    (tendsto_crossRatio_div_crossRatio (e₁.mono fun n h ↦ h.1) (e₂.mono fun n h ↦ h.1)
      (.of_forall fun n j hj ↦ update_of_ne hj _ _) hyp (by simpa using hwq) h₁ h₂)).congr'
    (e₂.mono fun n h ↦ h.2.symm)

/-- **Replacing a point of a cluster.** Let `x n` be injective quadruples of points of
`OnePoint 𝕜` converging to `p`, such that the limit `p k` at the position `k` differs from the
limits at the other positions (which may coincide with each other). Let `z n` be points
converging to `p k` that make `update (x n) k (z n)` injective. If the cross ratio of `x n` tends
to `u`, then so does the cross ratio of `update (x n) k (z n)`. -/
theorem tendsto_crossRatio_update_of_tendsto_of_ne {x : ι → Fin 4 → OnePoint 𝕜}
    {z : ι → OnePoint 𝕜} {p : Fin 4 → OnePoint 𝕜} {k : Fin 4} {u : OnePoint 𝕜}
    (hx : ∀ᶠ n in l, Injective (x n)) (hxz : ∀ᶠ n in l, Injective (update (x n) k (z n)))
    (hp : ∀ j, Tendsto (fun n ↦ x n j) l (𝓝 (p j))) (hz : Tendsto z l (𝓝 (p k)))
    (hne : ∀ j, j ≠ k → p j ≠ p k)
    (hu : Tendsto (fun n ↦ crossRatio (x n 0) (x n 1) (x n 2) (x n 3)) l (𝓝 u)) :
    Tendsto (fun n ↦ crossRatio (update (x n) k (z n) 0) (update (x n) k (z n) 1)
      (update (x n) k (z n) 2) (update (x n) k (z n) 3)) l (𝓝 u) := by
  refine tendsto_crossRatio_update hx hxz hp hz (fun g p' q' hgp hgq ↦ ?_) hu
  have hq : q' = p' k := coe_injective (hgq.symm.trans (hgp k))
  have hne' (j : Fin 4) (hj : j ≠ k) : p' k - p' j ≠ 0 := sub_ne_zero.2 fun h ↦
    hne j hj (smul_left_cancel g (by rw [hgp, hgp, h]))
  subst hq
  exact ⟨fun i j _ _ ↦ mul_comm _ _, fun i j hi hj _ ↦ mul_ne_zero (hne' j hj) (hne' i hi)⟩

/-- **Replacing a point away from a cluster of three.** Let `x n` be injective quadruples of
points of `OnePoint 𝕜` whose points other than the one at the position `k` converge to `a`, while
`x n k` converges to `b ≠ a`. Let `z n` be points converging to `c ≠ a` (possibly different from
`b`) that make `update (x n) k (z n)` injective. If the cross ratio of `x n` tends to `u`, then
so does the cross ratio of `update (x n) k (z n)`. -/
theorem tendsto_crossRatio_update_of_tendsto_of_forall_ne {x : ι → Fin 4 → OnePoint 𝕜}
    {z : ι → OnePoint 𝕜} {a b c : OnePoint 𝕜} {k : Fin 4} {u : OnePoint 𝕜}
    (hx : ∀ᶠ n in l, Injective (x n)) (hxz : ∀ᶠ n in l, Injective (update (x n) k (z n)))
    (ha : ∀ j, j ≠ k → Tendsto (fun n ↦ x n j) l (𝓝 a))
    (hb : Tendsto (fun n ↦ x n k) l (𝓝 b)) (hz : Tendsto z l (𝓝 c)) (hba : b ≠ a)
    (hca : c ≠ a)
    (hu : Tendsto (fun n ↦ crossRatio (x n 0) (x n 1) (x n 2) (x n 3)) l (𝓝 u)) :
    Tendsto (fun n ↦ crossRatio (update (x n) k (z n) 0) (update (x n) k (z n) 1)
      (update (x n) k (z n) 2) (update (x n) k (z n) 3)) l (𝓝 u) := by
  have hp (j : Fin 4) : Tendsto (fun n ↦ x n j) l (𝓝 (update (fun _ ↦ a) k b j)) := by
    rcases eq_or_ne j k with rfl | hj
    · simpa using hb
    · simpa [update_of_ne hj] using ha j hj
  refine tendsto_crossRatio_update hx hxz hp hz (fun g p' q' hgp hgq ↦ ?_) hu
  have hpa (j : Fin 4) (hj : j ≠ k) : g • a = p' j := by
    simpa [update_of_ne hj] using hgp j
  have hpb : g • b = p' k := by simpa using hgp k
  have hij (i j : Fin 4) (hi : i ≠ k) (hj : j ≠ k) : p' i = p' j :=
    coe_injective ((hpa i hi).symm.trans (hpa j hj))
  refine ⟨fun i j hi hj ↦ by rw [hij i j hi hj], fun i j hi hj _ ↦ mul_ne_zero ?_ ?_⟩
  · exact sub_ne_zero.2 fun h ↦ hca (smul_left_cancel g (by rw [hpa j hj, hgq, h]))
  · exact sub_ne_zero.2 fun h ↦ hba (smul_left_cancel g (by rw [hpa i hi, hpb, h]))

/-- **The cross ratio at a cluster of two points.** Let `x n` be injective quadruples of points
of `OnePoint 𝕜` converging to `p`, where `p i = p j` for positions `i ≠ j` and the two other
points of `p` differ from `p i` (they may coincide with each other). Then the cross ratio of
`x n` tends to `crossRatioOfPair 𝕜 i j`. -/
theorem tendsto_crossRatio_crossRatioOfPair_of_tendsto {x : ι → Fin 4 → OnePoint 𝕜}
    {p : Fin 4 → OnePoint 𝕜} {i j : Fin 4} (hij : i ≠ j) (hx : ∀ᶠ n in l, Injective (x n))
    (hp : ∀ m, Tendsto (fun n ↦ x n m) l (𝓝 (p m))) (hpij : p i = p j)
    (hne : ∀ m, m ≠ i → m ≠ j → p m ≠ p i) :
    Tendsto (fun n ↦ crossRatio (x n 0) (x n 1) (x n 2) (x n 3)) l
      (𝓝 (crossRatioOfPair 𝕜 i j)) := by
  wlog h : i < j generalizing i j
  · rw [crossRatioOfPair_comm]
    exact this hij.symm hpij.symm (fun m hm₁ hm₂ ↦ by rw [← hpij]; exact hne m hm₂ hm₁)
      (lt_of_le_of_ne (not_lt.1 h) hij.symm)
  obtain ⟨g, y, -, p', -, hgp, -, hy, -, hyp, -⟩ := exists_psl_smul_eq_coe hp (hp 0)
  have e : ∀ᶠ n in l, Injective (y n) ∧
      crossRatio (x n 0) (x n 1) (x n 2) (x n 3) =
        TauCeti.crossRatio (y n 3) (y n 1) (y n 0) (y n 2) := by
    filter_upwards [hx, hy] with n hn hyn using crossRatio_eq_coe_crossRatio hn hyn
  refine (tendsto_coe_crossRatio_crossRatioOfPair h (e.mono fun n h ↦ h.1) hyp ?_ ?_).congr'
    (e.mono fun n h ↦ h.2.symm)
  · exact coe_injective ((hgp i).symm.trans (by rw [hpij, hgp j]))
  · intro m hm₁ hm₂ h
    exact hne m hm₁ hm₂ (smul_left_cancel g (by rw [hgp, hgp, h]))

end ProperField

end OnePoint

end
