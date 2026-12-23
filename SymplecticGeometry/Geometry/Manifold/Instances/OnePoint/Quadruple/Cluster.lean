/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.Coincidence
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.Topology.Compactification.OnePoint.Nhds
import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.Algebra.Field.CrossRatio
import SymplecticGeometry.Topology.Separation.Hausdorff
import TauCeti.Logic.Function.Update

/-!
# Limits of cross ratios of quadruples with a cluster of points

Let `x n` be a family of injective quadruples of points of `OnePoint 𝕜`, over a proper
nontrivially normed field `𝕜` such as `ℂ`, converging pointwise along a filter, and such that
some of the four points come together in the limit. This file describes what happens to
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
  together (`OnePoint.tendsto_crossRatio_crossRatioOfPair_of_tendsto`). For the filter of
  neighbourhoods of the limit within the injective quadruples, this is
  `OnePoint.tendsto_crossRatio_crossRatioOfPair`.

As a consequence, `OnePoint.crossRatioExtend` is continuous in one point of a quadruple whose
three other points are distinct (`OnePoint.continuous_crossRatioExtend_update`), and in all four
points together at a quadruple that is injective away from one position
(`OnePoint.continuousAt_crossRatioExtend`).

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
(`OnePoint.tendsto_coe_div_infty`). These general facts about `OnePoint` are in
`SymplecticGeometry.Topology.Compactification.OnePoint.Nhds` and
`SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine`.

## Main results

* `OnePoint.tendsto_crossRatio_update_of_tendsto_of_ne`: replacing a point of a cluster.
* `OnePoint.tendsto_crossRatio_update_of_tendsto_of_forall_ne`: replacing a point away from a
  cluster of three.
* `OnePoint.tendsto_crossRatio_crossRatioOfPair_of_tendsto`: the limit at a cluster of two
  points.
* `OnePoint.tendsto_crossRatio_crossRatioOfPair`: the limit of the cross ratio of injective
  quadruples at a quadruple with one coincidence.
* `OnePoint.continuous_crossRatioExtend_update`: `crossRatioExtend` is continuous in one point
  while the three others are distinct.
* `OnePoint.continuousAt_crossRatioExtend`: `crossRatioExtend` is continuous in all four points
  at a quadruple that is injective away from one position.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Appendix D (the compactification of the moduli space of marked
  spheres by cross ratios).
-/

public section

open Filter Function Topology
open scoped MatrixGroups

namespace OnePoint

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
  on_goal 1 => refine hev 3 1 (by decide) (by decide) (by decide) fun n h₁ h₂ h₃ ↦ ?_
  on_goal 2 => refine hev 2 0 (by decide) (by decide) (by decide) fun n h₁ h₂ h₃ ↦ ?_
  on_goal 3 => refine hev 1 3 (by decide) (by decide) (by decide) fun n h₁ h₂ h₃ ↦ ?_
  on_goal 4 => refine hev 0 2 (by decide) (by decide) (by decide) fun n h₁ h₂ h₃ ↦ ?_
  all_goals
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
    simp (disch := decide) only [h₃] at *
    field_simp
  all_goals ring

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

variable [DecidableEq 𝕜]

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

/-- **The cross ratio at a quadruple with one coincidence.** At a quadruple `p` with `p i = p j`
for positions `i ≠ j`, whose two other points differ from `p i` (they may coincide with each
other), the cross ratio of injective quadruples `x` tends to `crossRatioOfPair 𝕜 i j` as `x`
tends to `p`. -/
theorem tendsto_crossRatio_crossRatioOfPair {p : Fin 4 → OnePoint 𝕜} {i j : Fin 4} (hij : i ≠ j)
    (hp : p i = p j) (hne : ∀ m, m ≠ i → m ≠ j → p m ≠ p i) :
    Tendsto (fun x : Fin 4 → OnePoint 𝕜 ↦ crossRatio (x 0) (x 1) (x 2) (x 3))
      (𝓝[{x | Injective x}] p) (𝓝 (crossRatioOfPair 𝕜 i j)) :=
  tendsto_crossRatio_crossRatioOfPair_of_tendsto hij self_mem_nhdsWithin
    (fun m ↦ (continuous_apply m).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hp hne

variable [IsAlgClosed 𝕜] in
/-- **`crossRatioExtend` is continuous in one point while the three others stay apart.** For a
quadruple `x` that is injective away from the position `k`, the value of `crossRatioExtend` at
the quadruple with `w` at the position `k` depends continuously on `w`. This holds also at the
points `w` that meet one of the three others: there the value `crossRatioOfPair` is the limit of
the cross ratios of the nearby injective quadruples. -/
theorem continuous_crossRatioExtend_update {x : Fin 4 → OnePoint 𝕜} {k : Fin 4}
    (hx : Set.InjOn x {k}ᶜ) : Continuous fun w ↦ crossRatioExtend (update x k w) := by
  have hc : Continuous fun w ↦ update x k w := continuous_const.update k continuous_id
  -- Away from the three other points, the quadruple is injective.
  have hinj {w : OnePoint 𝕜} (hw : ∀ j, j ≠ k → x j ≠ w) : Injective (update x k w) :=
    Set.injOn_univ.1 <| Set.injOn_update_of_injOn_diff
      (by simpa [Set.compl_eq_univ_sdiff] using hx) fun j _ hj ↦ hw j hj
  refine continuous_iff_continuousAt.2 fun w₀ ↦ ?_
  have hev : ∀ᶠ w in 𝓝[≠] w₀, Injective (update x k w) := by
    filter_upwards [nhdsNE_le_codiscrete w₀ (Set.finite_range x).compl_mem_codiscrete]
      with w hw using hinj fun j _ h ↦ hw ⟨j, h⟩
  have heq : (fun w ↦ crossRatio (update x k w 0) (update x k w 1) (update x k w 2)
      (update x k w 3)) =ᶠ[𝓝[≠] w₀] fun w ↦ crossRatioExtend (update x k w) :=
    hev.mono fun w hw ↦
      have ⟨h01, h02, h12⟩ := Fin.injOn_compl_singleton_three_iff.1 hw.injOn
      (crossRatioExtend_of_pairwise_ne h01 h02 h12).symm
  have hp (m : Fin 4) : Tendsto (fun w ↦ update x k w m) (𝓝[≠] w₀) (𝓝 (update x k w₀ m)) :=
    ((continuous_apply m).comp hc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
  refine Tendsto.congr' heq ?_
  by_cases hw₀ : ∃ j, j ≠ k ∧ x j = w₀
  · -- `w₀` meets the point at the position `j`: the limit is `crossRatioOfPair k j`.
    obtain ⟨j, hjk, hj⟩ := hw₀
    have hpkj : update x k w₀ k = update x k w₀ j := by rw [update_self, update_of_ne hjk, hj]
    have hinjOn : Set.InjOn (update x k w₀) {k}ᶜ :=
      hx.congr (Set.eqOn_update_of_notMem (Set.notMem_compl_iff.2 rfl) w₀)
    rw [crossRatioExtend_eq_crossRatioOfPair hjk.symm hpkj hinjOn]
    refine tendsto_crossRatio_crossRatioOfPair_of_tendsto hjk.symm hev hp hpkj fun m hmk hmj ↦ ?_
    rw [update_of_ne hmk, update_self, ← hj]
    exact fun h ↦ hmj (hx hmk hjk h)
  · -- `w₀` meets none of them: the cross ratio is continuous there.
    push Not at hw₀
    obtain ⟨h01, h02, h12⟩ := Fin.injOn_compl_singleton_three_iff.1 (hinj hw₀).injOn
    rw [crossRatioExtend_of_pairwise_ne h01 h02 h12]
    exact (continuousAt_crossRatio_of_pairwise_ne h01 h02 h12).tendsto.comp
      (tendsto_pi_nhds.2 hp)

variable [IsAlgClosed 𝕜] in
/-- **`crossRatioExtend` is continuous at a quadruple with at most one coincidence.** At a
quadruple `x` that is injective away from the position `k`, `crossRatioExtend` is continuous in
all four points together. Where `x` is injective, nearby quadruples are injective and it is the
cross ratio. Where `x k = x j`, the nearby quadruples are either injective, with cross ratios
close to `crossRatioOfPair 𝕜 k j`, or have the single coincidence at `k` and `j`, where
`crossRatioExtend` is `crossRatioOfPair 𝕜 k j`. -/
theorem continuousAt_crossRatioExtend {x : Fin 4 → OnePoint 𝕜} {k : Fin 4}
    (hx : Set.InjOn x {k}ᶜ) : ContinuousAt crossRatioExtend x := by
  have hev := hx.eventually_injOn (Set.toFinite _)
  by_cases hkj : ∃ j, j ≠ k ∧ x k = x j
  · obtain ⟨j, hjk, hj⟩ := hkj
    -- Near `x`, the point at `k` meets no point other than the one at `j`.
    have hne : ∀ᶠ y in 𝓝 x, ∀ m, m ≠ k → m ≠ j → y k ≠ y m := by
      refine eventually_all.2 fun m ↦ ?_
      by_cases hm : m ≠ k ∧ m ≠ j
      · filter_upwards [(isOpen_ne_fun (continuous_apply k) (continuous_apply m)).mem_nhds
          (show x k ≠ x m by rw [hj]; exact fun h ↦ hm.2 (hx hm.1 hjk h.symm))] with y hy _ _
          using hy
      · exact .of_forall fun _ h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hm
    rw [ContinuousAt, crossRatioExtend_eq_crossRatioOfPair hjk.symm hj hx,
      ← nhdsWithin_univ, ← Set.union_compl_self {y : Fin 4 → OnePoint 𝕜 | Injective y},
      nhdsWithin_union]
    refine Tendsto.sup ?_ ?_
    · refine (tendsto_crossRatio_crossRatioOfPair hjk.symm hj fun m hmk hmj h ↦
        hmj (hx hmk hjk (h.trans hj))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (crossRatioExtend_of_pairwise_ne (hy.ne (by decide)) (hy.ne (by decide))
        (hy.ne (by decide))).symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hev, nhdsWithin_le_nhds hne, self_mem_nhdsWithin]
        with y hy hyne hyinj
      -- The only coincidence of `y` is at `k` and `j`.
      have hykj : y k = y j := by
        by_contra hykj
        refine hyinj fun a b hab ↦ by_contra fun hab' ↦ ?_
        rcases eq_or_ne a k with rfl | hak
        · by_cases hbj : b = j
          · exact hykj (hbj ▸ hab)
          · exact hyne b (Ne.symm hab') hbj hab
        rcases eq_or_ne b k with rfl | hbk
        · by_cases haj : a = j
          · exact hykj (haj ▸ hab.symm)
          · exact hyne a hak haj hab.symm
        exact hab' (hy hak hbk hab)
      exact (crossRatioExtend_eq_crossRatioOfPair hjk.symm hykj hy).symm
  · -- `x` is injective, and so are the nearby quadruples.
    push Not at hkj
    have hinj : Injective x := fun a b hab ↦ by_contra fun hab' ↦ by
      rcases eq_or_ne a k with rfl | hak
      · exact hkj b (Ne.symm hab') hab
      rcases eq_or_ne b k with rfl | hbk
      · exact hkj a hab' hab.symm
      exact hab' (hx hak hbk hab)
    have h01 := hinj.ne (by decide : (0 : Fin 4) ≠ 1)
    have h02 := hinj.ne (by decide : (0 : Fin 4) ≠ 2)
    have h12 := hinj.ne (by decide : (1 : Fin 4) ≠ 2)
    refine (continuousAt_crossRatio_of_pairwise_ne h01 h02 h12).congr ?_
    filter_upwards [(isOpen_ne_fun (continuous_apply 0) (continuous_apply 1)).mem_nhds h01,
      (isOpen_ne_fun (continuous_apply 0) (continuous_apply 2)).mem_nhds h02,
      (isOpen_ne_fun (continuous_apply 1) (continuous_apply 2)).mem_nhds h12] with y hy01 hy02 hy12
    exact (crossRatioExtend_of_pairwise_ne hy01 hy02 hy12).symm

end ProperField

end OnePoint

end
