/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.DistinctTriples
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Basic
import SymplecticGeometry.Topology.Compactification.OnePoint.CrossRatio

/-!
# The cross ratio at a quadruple with one coincidence

Over a proper algebraically closed normed field `𝕜` such as `ℂ`, the cross ratio
`OnePoint.crossRatio a b c d`, the image of `d` under the Möbius transformation carrying `a`, `b`,
`c` to `0`, `1`, `∞`, depends continuously on the four points wherever `a`, `b`, `c` are pairwise
distinct, whatever `d` is (`OnePoint.continuousOn_crossRatio_of_pairwise_ne`). This extends Tau
Ceti's `OnePoint.continuousOn_crossRatio`, which covers quadruples of distinct points, and has the
same proof: the Möbius transformation depends continuously on `(a, b, c)` by
`OnePoint.pslHomeomorphDistinctTriples`, and the cross ratio is its inverse applied to `d`.

At a quadruple whose points are distinct except for one pair of positions `{i, j}`, the cross
ratio of distinct points nearby converges to `OnePoint.crossRatioOfPair i j`
(`OnePoint.tendsto_crossRatio_crossRatioOfPair`): `0` for `{0, 3}` and `{1, 2}`, `1` for `{1, 3}`
and `{0, 2}`, and `∞` for `{2, 3}` and `{0, 1}`. For the pairs that contain the last position this
is the value of the cross ratio there, by continuity. For the other pairs the convention
`crossRatio a b c d = ∞` for `a`, `b`, `c` not pairwise distinct gives the limit only for `{0, 1}`;
a double transposition of the four points (`OnePoint.crossRatio_swap_within_pairs_of_ne`,
`OnePoint.crossRatio_swap_pairs_of_ne`) leaves the cross ratio of distinct points unchanged and
moves the coincidence to a pair that contains the last position. So the values of
`crossRatioOfPair` on complementary pairs agree. The compactification of the moduli space of
marked spheres by cross ratios, as in McDuff–Salamon, uses this extension of the cross ratio to
quadruples with one coincidence; here it is written in the normalization of Tau Ceti's
`OnePoint.crossRatio`.

## Main definitions

* `OnePoint.crossRatioOfPair i j`: the limit of the cross ratio at a coincidence of the points at
  the positions `i` and `j`.

## Main results

* `OnePoint.continuousOn_crossRatio_of_pairwise_ne`: continuity of the cross ratio where its first
  three points are pairwise distinct.
* `OnePoint.tendsto_crossRatio_crossRatioOfPair`: the cross ratio of distinct points tends to
  `crossRatioOfPair i j` at a quadruple whose only coincidence is `p i = p j`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Appendix D (the compactification of the moduli space of marked
  spheres by cross ratios).
-/

public section

open Filter Function Set Topology
open scoped MatrixGroups

namespace OnePoint

section Field

variable {K : Type*} [Field K]

variable (K) in
/-- The limit of the cross ratio `crossRatio (x 0) (x 1) (x 2) (x 3)` of distinct points at a
coincidence of the points at the positions `i` and `j`, and nothing else
(`OnePoint.tendsto_crossRatio_crossRatioOfPair`): `0` for the pairs `{0, 3}` and `{1, 2}`, `1` for
`{1, 3}` and `{0, 2}`, and `∞` for `{2, 3}` and `{0, 1}`, as well as for `i = j`. -/
noncomputable def crossRatioOfPair (i j : Fin 4) : OnePoint K :=
  ![![∞, ∞, ((1 : K) : OnePoint K), ((0 : K) : OnePoint K)],
    ![∞, ∞, ((0 : K) : OnePoint K), ((1 : K) : OnePoint K)],
    ![((1 : K) : OnePoint K), ((0 : K) : OnePoint K), ∞, ∞],
    ![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞, ∞]] i j

/-- The values of `crossRatioOfPair`, as a table indexed by the two positions. -/
theorem crossRatioOfPair_def (i j : Fin 4) :
    crossRatioOfPair K i j =
      ![![∞, ∞, ((1 : K) : OnePoint K), ((0 : K) : OnePoint K)],
        ![∞, ∞, ((0 : K) : OnePoint K), ((1 : K) : OnePoint K)],
        ![((1 : K) : OnePoint K), ((0 : K) : OnePoint K), ∞, ∞],
        ![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞, ∞]] i j :=
  (rfl)

/-- `crossRatioOfPair` depends only on the pair of positions. -/
theorem crossRatioOfPair_comm (i j : Fin 4) :
    crossRatioOfPair K i j = crossRatioOfPair K j i := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem crossRatioOfPair_self (i : Fin 4) : crossRatioOfPair K i i = ∞ := by
  fin_cases i <;> rfl

@[simp] theorem crossRatioOfPair_zero_one : crossRatioOfPair K 0 1 = ∞ := (rfl)

@[simp] theorem crossRatioOfPair_one_zero : crossRatioOfPair K 1 0 = ∞ := (rfl)

@[simp] theorem crossRatioOfPair_zero_two : crossRatioOfPair K 0 2 = ((1 : K) : OnePoint K) :=
  (rfl)

@[simp] theorem crossRatioOfPair_two_zero : crossRatioOfPair K 2 0 = ((1 : K) : OnePoint K) :=
  (rfl)

@[simp] theorem crossRatioOfPair_one_two : crossRatioOfPair K 1 2 = ((0 : K) : OnePoint K) :=
  (rfl)

@[simp] theorem crossRatioOfPair_two_one : crossRatioOfPair K 2 1 = ((0 : K) : OnePoint K) :=
  (rfl)

@[simp] theorem crossRatioOfPair_zero_three : crossRatioOfPair K 0 3 = ((0 : K) : OnePoint K) :=
  (rfl)

@[simp] theorem crossRatioOfPair_three_zero : crossRatioOfPair K 3 0 = ((0 : K) : OnePoint K) :=
  (rfl)

@[simp] theorem crossRatioOfPair_one_three : crossRatioOfPair K 1 3 = ((1 : K) : OnePoint K) :=
  (rfl)

@[simp] theorem crossRatioOfPair_three_one : crossRatioOfPair K 3 1 = ((1 : K) : OnePoint K) :=
  (rfl)

@[simp] theorem crossRatioOfPair_two_three : crossRatioOfPair K 2 3 = ∞ := (rfl)

@[simp] theorem crossRatioOfPair_three_two : crossRatioOfPair K 3 2 = ∞ := (rfl)

end Field

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜] [DecidableEq 𝕜] [IsAlgClosed 𝕜]

/-- **The cross ratio is continuous where its first three points are pairwise distinct**, over a
proper algebraically closed normed field such as `ℂ`, whatever the fourth point is. -/
theorem continuousOn_crossRatio_of_pairwise_ne :
    ContinuousOn (fun p : Fin 4 → OnePoint 𝕜 ↦ crossRatio (p 0) (p 1) (p 2) (p 3))
      {p | p 0 ≠ p 1 ∧ p 0 ≠ p 2 ∧ p 1 ≠ p 2} := by
  set S := {p : Fin 4 → OnePoint 𝕜 | p 0 ≠ p 1 ∧ p 0 ≠ p 2 ∧ p 1 ≠ p 2}
  -- The first three points of a quadruple in `S`, as a triple of distinct points.
  let T : S → distinctTriples 𝕜 := fun p ↦ ⟨(p : Fin 4 → OnePoint 𝕜) ∘ Fin.castSucc,
    mem_distinctTriples.2 fun k l hkl ↦ by
      obtain ⟨h01, h02, h12⟩ := p.property
      fin_cases k <;> fin_cases l <;> simp_all [eq_comm]⟩
  have hT : Continuous T :=
    continuous_induced_rng.2 (continuous_pi fun k ↦
      (continuous_apply (Fin.castSucc k)).comp continuous_subtypeVal)
  -- The Möbius transformation carrying `0`, `1`, `∞` to the first three points.
  let g : S → PSL(2, 𝕜) := fun p ↦
    (pslHomeomorphDistinctTriples (zeroOneInftyDistinctTriples 𝕜)).symm (T p)
  have hg (p : S) (k : Fin 3) :
      g p • ![((0 : 𝕜) : OnePoint 𝕜), ((1 : 𝕜) : OnePoint 𝕜), ∞] k =
        (p : Fin 4 → OnePoint 𝕜) k.castSucc := by
    have h := pslHomeomorphDistinctTriples_symm_smul (zeroOneInftyDistinctTriples 𝕜) (T p) k
    rw [coe_zeroOneInftyDistinctTriples] at h
    exact h
  have heq : S.domRestrict (fun p : Fin 4 → OnePoint 𝕜 ↦ crossRatio (p 0) (p 1) (p 2) (p 3)) =
      fun p ↦ (g p)⁻¹ • (p : Fin 4 → OnePoint 𝕜) 3 := funext fun p ↦
    crossRatio_eq_psl_smul _ (inv_smul_eq_iff.2 (by simpa using (hg p 0).symm))
      (inv_smul_eq_iff.2 (by simpa using (hg p 1).symm))
      (inv_smul_eq_iff.2 (by simpa using (hg p 2).symm))
  rw [continuousOn_iff_continuous_domRestrict, heq]
  exact ((pslHomeomorphDistinctTriples _).symm.continuous.comp hT).inv.smul
    ((continuous_apply 3).comp continuous_subtypeVal)

/-- The cross ratio of distinct points converges, at a quadruple `p` whose first three points are
pairwise distinct, to the cross ratio of `p` taken after a reordering `σ` of the positions that
leaves the cross ratio of distinct points unchanged. -/
private theorem tendsto_crossRatio_of_perm {p : Fin 4 → OnePoint 𝕜} (σ : Fin 4 → Fin 4)
    (hσ : ∀ x : Fin 4 → OnePoint 𝕜, Injective x →
      crossRatio (x (σ 0)) (x (σ 1)) (x (σ 2)) (x (σ 3)) = crossRatio (x 0) (x 1) (x 2) (x 3))
    (hp : p (σ 0) ≠ p (σ 1) ∧ p (σ 0) ≠ p (σ 2) ∧ p (σ 1) ≠ p (σ 2)) :
    Tendsto (fun x : Fin 4 → OnePoint 𝕜 ↦ crossRatio (x 0) (x 1) (x 2) (x 3))
      (𝓝[{x | Injective x}] p)
      (𝓝 (crossRatio (p (σ 0)) (p (σ 1)) (p (σ 2)) (p (σ 3)))) := by
  have hc : ContinuousAt (fun x : Fin 4 → OnePoint 𝕜 ↦ x ∘ σ) p :=
    (continuous_pi fun k ↦ continuous_apply (σ k)).continuousAt
  have h := ((continuousOn_crossRatio_of_pairwise_ne (𝕜 := 𝕜)).continuousAt
    (((isOpen_ne_fun (continuous_apply 0) (continuous_apply 1)).inter
      ((isOpen_ne_fun (continuous_apply 0) (continuous_apply 2)).inter
        (isOpen_ne_fun (continuous_apply 1) (continuous_apply 2)))).mem_nhds hp)).comp hc
  exact (h.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_of_forall fun x hx ↦ hσ x hx)

/-- **The cross ratio at a quadruple with one coincidence.** At a quadruple `p` whose points are
distinct except that `p i = p j`, the cross ratio of distinct points `x` tends to
`crossRatioOfPair 𝕜 i j` as `x` tends to `p`. -/
theorem tendsto_crossRatio_crossRatioOfPair {p : Fin 4 → OnePoint 𝕜} {i j : Fin 4} (hij : i ≠ j)
    (hp : p i = p j) (hinj : InjOn p {i}ᶜ) :
    Tendsto (fun x : Fin 4 → OnePoint 𝕜 ↦ crossRatio (x 0) (x 1) (x 2) (x 3))
      (𝓝[{x | Injective x}] p) (𝓝 (crossRatioOfPair 𝕜 i j)) := by
  -- Two points of `p` differ unless their positions are `i` and `j`.
  have hd (k l : Fin 4) (hkl : k ≠ l) (h₁ : k ≠ i ∨ l ≠ j) (h₂ : k ≠ j ∨ l ≠ i) : p k ≠ p l := by
    intro h
    by_cases hk : k = i
    · have hl : l ≠ j := h₁.resolve_left (not_not.2 hk)
      have hli : l ≠ i := hk ▸ Ne.symm hkl
      exact hl (hinj (Ne.symm hij) hli (hp.symm.trans (hk ▸ h))).symm
    by_cases hl : l = i
    · have hk' : k ≠ j := h₂.resolve_right (not_not.2 hl)
      exact hk' (hinj hk (Ne.symm hij) (h.trans (hl ▸ hp)))
    exact hkl (hinj hk hl h)
  -- The two double transpositions that are used.
  have hσ₁ : ∀ x : Fin 4 → OnePoint 𝕜, Injective x →
      crossRatio (x 1) (x 0) (x 3) (x 2) = crossRatio (x 0) (x 1) (x 2) (x 3) := fun x hx ↦
    crossRatio_swap_within_pairs_of_ne (hx.ne (by decide)) (hx.ne (by decide)) (hx.ne (by decide))
      (hx.ne (by decide)) (hx.ne (by decide)) (hx.ne (by decide))
  have hσ₂ : ∀ x : Fin 4 → OnePoint 𝕜, Injective x →
      crossRatio (x 2) (x 3) (x 0) (x 1) = crossRatio (x 0) (x 1) (x 2) (x 3) := fun x hx ↦
    crossRatio_swap_pairs_of_ne (hx.ne (by decide)) (hx.ne (by decide)) (hx.ne (by decide))
      (hx.ne (by decide)) (hx.ne (by decide)) (hx.ne (by decide))
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *
  all_goals first
    | exact absurd rfl hij
    | convert tendsto_crossRatio_of_perm id (fun _ _ ↦ rfl) ⟨hd 0 1 (by decide) (by decide)
        (by decide), hd 0 2 (by decide) (by decide) (by decide), hd 1 2 (by decide) (by decide)
        (by decide)⟩ using 2; simp [hp, hd, crossRatioOfPair_def]
    | convert tendsto_crossRatio_of_perm ![1, 0, 3, 2] hσ₁ ⟨hd 1 0 (by decide) (by decide)
        (by decide), hd 1 3 (by decide) (by decide) (by decide), hd 0 3 (by decide) (by decide)
        (by decide)⟩ using 2; simp [hp, hd, crossRatioOfPair_def]
    | convert tendsto_crossRatio_of_perm ![2, 3, 0, 1] hσ₂ ⟨hd 2 3 (by decide) (by decide)
        (by decide), hd 2 0 (by decide) (by decide) (by decide), hd 3 0 (by decide) (by decide)
        (by decide)⟩ using 2; simp [hp, crossRatioOfPair_def]

end OnePoint

end
