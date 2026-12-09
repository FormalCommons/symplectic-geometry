/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
import SymplecticGeometry.Topology.MetricSpace.SeparatedSum
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# The rescaled Riemannian distance

On a manifold `M` with a Riemannian metric `g`, the estimates for the `k`-th powers of a line
bundle are stated in the distance `d_k = √(2π k) · d_g`, in which the rescaled unitary charts of
`RescaledChart/Unitary.lean` are close to isometries. This file names it, as an extended distance
`SymplecticGeometry.rescaledEDist I k x y` and as a real number
`SymplecticGeometry.rescaledDist I k x y`.

The real version is the `ENNReal.toReal` of the extended one, so it is `0` for two points at
infinite distance, that is, in different components: a bound of the form
`C * (1 + d) ^ N * exp (-c * d ^ 2)` in `d = rescaledDist I k x y` gives no decay there. On a
preconnected manifold, the case of the design, the Riemannian distance is finite
(`TauCeti.Manifold.riemannianEDist_ne_top`), and the two versions agree
(`SymplecticGeometry.ofReal_rescaledDist`). The triangle inequality holds for the extended
version on any manifold, but for the real version only on a preconnected one
(`SymplecticGeometry.rescaledDist_triangle`).

## Main definitions

* `SymplecticGeometry.rescaledEDist`: `√(2π k)` times the Riemannian extended distance.
* `SymplecticGeometry.rescaledDist`: the same as a real number.

## Main results

* `SymplecticGeometry.rescaledEDist_triangle` and `SymplecticGeometry.rescaledDist_triangle`: the
  triangle inequality, the latter on a preconnected manifold, where
  `SymplecticGeometry.rescaledDist_sub_rescaledDist_le` is the reverse one.
* `SymplecticGeometry.sqrt_mul_rescaledEDist` and `SymplecticGeometry.sqrt_mul_rescaledDist`:
  the rescaled distances for two powers are proportional.
* `SymplecticGeometry.ofReal_rescaledDist_of_ne_top`,
  `SymplecticGeometry.rescaledDist_lt_of_rescaledEDist_lt_ofReal`,
  `SymplecticGeometry.rescaledDist_le_of_rescaledEDist_le_ofReal` and
  `SymplecticGeometry.ofReal_le_rescaledEDist_iff_of_ne_top`: on any manifold, the real version
  recovers a finite extended distance, an upper bound `ENNReal.ofReal r` on the extended one,
  strict or not, gives the bound `r` on the real one, and so does a lower bound on a finite one.
* `SymplecticGeometry.filter_rescaledEDist_le_ofReal_subset` and
  `SymplecticGeometry.card_filter_rescaledEDist_le_of_card_filter_rescaledDist_le`: on any
  manifold, an upper bound `ENNReal.ofReal r` on the extended distance gives the bound `r` on the
  real one, so a counting bound in the real distance gives one in the extended distance.
* `SymplecticGeometry.ofReal_le_rescaledEDist_of_le` and
  `SymplecticGeometry.filter_ofReal_le_rescaledEDist_eq_self`: on any manifold, a lower bound `r`
  on the real distance gives the lower bound `ENNReal.ofReal r` on the extended one, so a finite
  set all of whose points lie at real distance at least `r` from `y` is its own tail in the
  extended distance.
* `SymplecticGeometry.rescaledEDist_ne_top` and `SymplecticGeometry.ofReal_rescaledDist`: on a
  preconnected manifold, the rescaled distance is finite, and its real version recovers it.
* `SymplecticGeometry.ofReal_le_rescaledEDist_iff`,
  `SymplecticGeometry.rescaledEDist_le_ofReal_iff` and
  `SymplecticGeometry.rescaledEDist_lt_ofReal_iff`: on a preconnected manifold, bounds by
  `ENNReal.ofReal r` on the extended distance are bounds by `r` on the real one.
  `SymplecticGeometry.filter_rescaledEDist_le_ofReal` and
  `SymplecticGeometry.filter_ofReal_le_rescaledEDist` say the same of the points of a finite set
  that such bounds select.
* `SymplecticGeometry.exists_sum_one_add_rescaledDist_pow_mul_exp_le`: over a finite set with
  polynomially many points in each rescaled ball about `y`, the sums of Gaussians in the rescaled
  distance to `y` are bounded uniformly in `k`, `y` and the set, with Gaussian decay for the part
  far from `y`. It applies `Metric.sum_one_add_dist_pow_mul_exp_le` and
  `Metric.sum_one_add_dist_pow_mul_exp_le_of_le_dist` to the pseudometric on `M` induced by
  `x ↦ rescaledDist I k x y`, so `M` need not be connected.
* `SymplecticGeometry.exists_sum_one_add_rescaledDist_pow_mul_exp_le_of_rescaledEDist`: the same
  for a counting bound in the extended distance, the sums running over the points at finite
  distance from `y`.
* `SymplecticGeometry.card_filter_rescaledDist_le_of_subset`: such a counting bound about `y` for
  a finite set passes to its subsets.

## References

* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002].
-/

public section

open scoped ENNReal
open Bundle

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The **rescaled distance** `d_k(x, y) = √(2π k) · d_g(x, y)` between two points of a
Riemannian manifold, as an extended nonnegative real: the Riemannian distance for the metric
`2π k g`. -/
noncomputable def rescaledEDist (k : ℕ) (x y : M) : ℝ≥0∞ :=
  ENNReal.ofReal √(2 * Real.pi * k) * Manifold.riemannianEDist I x y

theorem rescaledEDist_def (k : ℕ) (x y : M) :
    rescaledEDist I k x y = ENNReal.ofReal √(2 * Real.pi * k) * Manifold.riemannianEDist I x y :=
  (rfl)

/-- The **rescaled distance** `d_k(x, y) = √(2π k) · d_g(x, y)` between two points of a
Riemannian manifold, as a real number: the `ENNReal.toReal` of `rescaledEDist I k x y`, so `0`
when the two points are at infinite distance. -/
noncomputable def rescaledDist (k : ℕ) (x y : M) : ℝ :=
  (rescaledEDist I k x y).toReal

theorem rescaledDist_def (k : ℕ) (x y : M) :
    rescaledDist I k x y = (rescaledEDist I k x y).toReal :=
  (rfl)

variable {I}

variable (I) in
theorem rescaledDist_nonneg (k : ℕ) (x y : M) : 0 ≤ rescaledDist I k x y :=
  ENNReal.toReal_nonneg

@[simp]
theorem rescaledEDist_self (k : ℕ) (x : M) : rescaledEDist I k x x = 0 := by
  rw [rescaledEDist_def, Manifold.riemannianEDist_self, mul_zero]

@[simp]
theorem rescaledDist_self (k : ℕ) (x : M) : rescaledDist I k x x = 0 := by
  rw [rescaledDist_def, rescaledEDist_self, ENNReal.toReal_zero]

theorem rescaledEDist_comm (k : ℕ) (x y : M) : rescaledEDist I k x y = rescaledEDist I k y x := by
  rw [rescaledEDist_def, rescaledEDist_def, Manifold.riemannianEDist_comm]

theorem rescaledDist_comm (k : ℕ) (x y : M) : rescaledDist I k x y = rescaledDist I k y x := by
  rw [rescaledDist_def, rescaledDist_def, rescaledEDist_comm]

/-- **Changing the power in the rescaled distance.** The rescaled extended distances for two
powers `k` and `l` are proportional: `√l * d_k(x, y) = √k * d_l(x, y)`. -/
theorem sqrt_mul_rescaledEDist (k l : ℕ) (x y : M) :
    ENNReal.ofReal √l * rescaledEDist I k x y = ENNReal.ofReal √k * rescaledEDist I l x y := by
  simp only [rescaledEDist_def, ← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 2
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  ring_nf

/-- **Changing the power in the rescaled distance.** The real rescaled distances for two powers
`k` and `l` are proportional: `√l * d_k(x, y) = √k * d_l(x, y)`. -/
theorem sqrt_mul_rescaledDist (k l : ℕ) (x y : M) :
    √l * rescaledDist I k x y = √k * rescaledDist I l x y := by
  have h := congrArg ENNReal.toReal (sqrt_mul_rescaledEDist (I := I) k l x y)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ← rescaledDist_def, ← rescaledDist_def] at h

/-- The triangle inequality for the rescaled distance. -/
theorem rescaledEDist_triangle (k : ℕ) (x y z : M) :
    rescaledEDist I k x z ≤ rescaledEDist I k x y + rescaledEDist I k y z := by
  simp only [rescaledEDist_def, ← mul_add]
  gcongr
  exact Manifold.riemannianEDist_triangle

/-- The rescaled distance is finite on a preconnected manifold. -/
@[aesop (rule_sets := [finiteness]) safe apply, simp]
theorem rescaledEDist_ne_top [PreconnectedSpace M] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (k : ℕ) (x y : M) :
    rescaledEDist I k x y ≠ ∞ := by
  rw [rescaledEDist_def]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (TauCeti.Manifold.riemannianEDist_ne_top I x y)

/-- Where the rescaled extended distance is finite, the real rescaled distance recovers it. -/
theorem ofReal_rescaledDist_of_ne_top {k : ℕ} {x y : M} (h : rescaledEDist I k x y ≠ ∞) :
    ENNReal.ofReal (rescaledDist I k x y) = rescaledEDist I k x y := by
  rw [rescaledDist_def, ENNReal.ofReal_toReal h]

/-- A strict upper bound `ENNReal.ofReal r` on the rescaled extended distance gives the strict
upper bound `r` on the real rescaled distance, on any manifold. -/
theorem rescaledDist_lt_of_rescaledEDist_lt_ofReal {k : ℕ} {x y : M} {r : ℝ}
    (h : rescaledEDist I k x y < ENNReal.ofReal r) : rescaledDist I k x y < r := by
  rw [rescaledDist_def]
  exact ENNReal.toReal_lt_of_lt_ofReal h

/-- For `0 ≤ r`, an upper bound `ENNReal.ofReal r` on the rescaled extended distance gives the
upper bound `r` on the real rescaled distance, on any manifold. -/
theorem rescaledDist_le_of_rescaledEDist_le_ofReal {k : ℕ} {x y : M} {r : ℝ} (hr : 0 ≤ r)
    (h : rescaledEDist I k x y ≤ ENNReal.ofReal r) : rescaledDist I k x y ≤ r := by
  rw [rescaledDist_def]
  exact ENNReal.toReal_le_of_le_ofReal hr h

/-- Where the rescaled extended distance is finite, a lower bound `ENNReal.ofReal r` on it is the
lower bound `r` on the real rescaled distance. -/
theorem ofReal_le_rescaledEDist_iff_of_ne_top {k : ℕ} {x y : M} {r : ℝ}
    (h : rescaledEDist I k x y ≠ ∞) :
    ENNReal.ofReal r ≤ rescaledEDist I k x y ↔ r ≤ rescaledDist I k x y := by
  rw [rescaledDist_def, ENNReal.ofReal_le_iff_le_toReal h]

/-- A lower bound `r` on the real rescaled distance gives the lower bound `ENNReal.ofReal r` on
the rescaled extended distance, on any manifold. -/
theorem ofReal_le_rescaledEDist_of_le {k : ℕ} {x y : M} {r : ℝ}
    (h : r ≤ rescaledDist I k x y) : ENNReal.ofReal r ≤ rescaledEDist I k x y := by
  rw [rescaledDist_def] at h
  exact ENNReal.ofReal_le_of_le_toReal h

/-- For `0 ≤ ρ`, the points of a finite set `S` at rescaled extended distance at most
`ENNReal.ofReal ρ` from `y` are among those at rescaled distance at most `ρ`, on any manifold. -/
theorem filter_rescaledEDist_le_ofReal_subset {k : ℕ} (S : Finset M) (y : M) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    S.filter (fun x ↦ rescaledEDist I k x y ≤ ENNReal.ofReal ρ) ⊆
      S.filter fun x ↦ rescaledDist I k x y ≤ ρ :=
  Finset.monotone_filter_right S fun _ _ ↦ rescaledDist_le_of_rescaledEDist_le_ofReal hρ

/-- If every point of a finite set `T` is at rescaled distance at least `R` from `y`, then all of
`T` lies at rescaled extended distance at least `ENNReal.ofReal R` from `y`, on any manifold. -/
theorem filter_ofReal_le_rescaledEDist_eq_self {k : ℕ} {T : Finset M} {y : M} {R : ℝ}
    (hT : ∀ x ∈ T, R ≤ rescaledDist I k x y) :
    T.filter (fun x ↦ ENNReal.ofReal R ≤ rescaledEDist I k x y) = T :=
  Finset.filter_true_of_mem fun x hx ↦ ofReal_le_rescaledEDist_of_le (hT x hx)

/-- On a preconnected manifold, the real rescaled distance recovers the extended one. -/
theorem ofReal_rescaledDist [PreconnectedSpace M] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (k : ℕ) (x y : M) :
    ENNReal.ofReal (rescaledDist I k x y) = rescaledEDist I k x y :=
  ofReal_rescaledDist_of_ne_top (rescaledEDist_ne_top k x y)

/-- On a preconnected manifold, a lower bound `ENNReal.ofReal r` on the rescaled extended distance
is the lower bound `r` on the real rescaled distance. -/
theorem ofReal_le_rescaledEDist_iff [PreconnectedSpace M] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {k : ℕ} {x y : M} {r : ℝ} :
    ENNReal.ofReal r ≤ rescaledEDist I k x y ↔ r ≤ rescaledDist I k x y :=
  ofReal_le_rescaledEDist_iff_of_ne_top (rescaledEDist_ne_top k x y)

/-- On a preconnected manifold, for `0 ≤ r`, an upper bound `ENNReal.ofReal r` on the rescaled
extended distance is the upper bound `r` on the real rescaled distance. -/
theorem rescaledEDist_le_ofReal_iff [PreconnectedSpace M] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {k : ℕ} {x y : M} {r : ℝ}
    (hr : 0 ≤ r) :
    rescaledEDist I k x y ≤ ENNReal.ofReal r ↔ rescaledDist I k x y ≤ r := by
  rw [← ofReal_rescaledDist, ENNReal.ofReal_le_ofReal_iff hr]

/-- On a preconnected manifold, a strict upper bound `ENNReal.ofReal r` on the rescaled extended
distance is the strict upper bound `r` on the real rescaled distance. -/
theorem rescaledEDist_lt_ofReal_iff [PreconnectedSpace M] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {k : ℕ} {x y : M} {r : ℝ} :
    rescaledEDist I k x y < ENNReal.ofReal r ↔ rescaledDist I k x y < r := by
  rw [← ofReal_rescaledDist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (rescaledDist_nonneg I k x y)]

/-- On a preconnected manifold, for `0 ≤ ρ`, the points of a finite set `S` at rescaled extended
distance at most `ENNReal.ofReal ρ` from `y` are those at rescaled distance at most `ρ`. -/
theorem filter_rescaledEDist_le_ofReal [PreconnectedSpace M] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {k : ℕ} (S : Finset M) (y : M)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    S.filter (fun x ↦ rescaledEDist I k x y ≤ ENNReal.ofReal ρ) =
      S.filter fun x ↦ rescaledDist I k x y ≤ ρ :=
  Finset.filter_congr fun _ _ ↦ rescaledEDist_le_ofReal_iff hρ

/-- On a preconnected manifold, the points of a finite set `S` at rescaled extended distance at
least `ENNReal.ofReal R` from `y` are those at rescaled distance at least `R`. -/
theorem filter_ofReal_le_rescaledEDist [PreconnectedSpace M] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {k : ℕ} (S : Finset M) (y : M)
    (R : ℝ) :
    S.filter (fun x ↦ ENNReal.ofReal R ≤ rescaledEDist I k x y) =
      S.filter fun x ↦ R ≤ rescaledDist I k x y :=
  Finset.filter_congr fun _ _ ↦ ofReal_le_rescaledEDist_iff

/-- The triangle inequality for the real rescaled distance, on a preconnected manifold. Without
that hypothesis it can fail, since the real distance is `0` between points at infinite distance. -/
theorem rescaledDist_triangle [PreconnectedSpace M] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (k : ℕ) (x y z : M) :
    rescaledDist I k x z ≤ rescaledDist I k x y + rescaledDist I k y z := by
  simp only [rescaledDist_def]
  exact ENNReal.toReal_le_add (rescaledEDist_triangle k x y z) (rescaledEDist_ne_top k x y)
    (rescaledEDist_ne_top k y z)

/-- The reverse triangle inequality for the real rescaled distance, on a preconnected manifold:
`d_k(a, b) - d_k(b, y) ≤ d_k(a, y)`. -/
theorem rescaledDist_sub_rescaledDist_le [PreconnectedSpace M] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (k : ℕ) (a b y : M) :
    rescaledDist I k a b - rescaledDist I k b y ≤ rescaledDist I k a y := by
  have h := rescaledDist_triangle (I := I) k a y b
  rw [rescaledDist_comm (I := I) k y b] at h
  linarith

/-- **A subset keeps a counting bound.** If, for every `ρ ≥ 0`, at most `C * (1 + ρ) ^ m` points
of the finite set `S` lie at rescaled distance at most `ρ` from `y`, then the same holds for every
`T ⊆ S`. -/
theorem card_filter_rescaledDist_le_of_subset {k : ℕ} {S T : Finset M} (hT : T ⊆ S) {y : M}
    {C : ℝ} {m : ℕ}
    (hS : ∀ ρ : ℝ, 0 ≤ ρ →
      ((S.filter fun x ↦ rescaledDist I k x y ≤ ρ).card : ℝ) ≤ C * (1 + ρ) ^ m)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ((T.filter fun x ↦ rescaledDist I k x y ≤ ρ).card : ℝ) ≤ C * (1 + ρ) ^ m :=
  le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hT)) (hS ρ hρ)

/-- **A counting bound in the real distance gives one in the extended distance.** If, for every
`ρ ≥ 0`, at most `C * (1 + ρ) ^ m` points of the finite set `S` lie at rescaled distance at most
`ρ` from `y`, then for every `ρ ≥ 0`, at most `C * (1 + ρ) ^ m` points of `S` lie at rescaled
extended distance at most `ENNReal.ofReal ρ` from `y`, on any manifold. -/
theorem card_filter_rescaledEDist_le_of_card_filter_rescaledDist_le {k : ℕ} {S : Finset M} {y : M}
    {C : ℝ} {m : ℕ}
    (hS : ∀ ρ : ℝ, 0 ≤ ρ →
      ((S.filter fun x ↦ rescaledDist I k x y ≤ ρ).card : ℝ) ≤ C * (1 + ρ) ^ m)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ((S.filter fun x ↦ rescaledEDist I k x y ≤ ENNReal.ofReal ρ).card : ℝ) ≤ C * (1 + ρ) ^ m :=
  le_trans (by exact_mod_cast Finset.card_le_card (filter_rescaledEDist_le_ofReal_subset S y hρ))
    (hS ρ hρ)

open Finset in
variable (I) in
/-- **Gaussian sums in the rescaled distance.** Let `C₀` be a counting constant, `m` and `N`
natural numbers and `c > 0`. There is `K` such that for every `k`, every point `y` and every
finite set `S` with at most `C₀ * (1 + ρ) ^ m` points at rescaled distance at most `ρ` from `y`,
for every `ρ ≥ 0`, the sum over `S` of `(1 + d) ^ N * exp (-c * d ^ 2)`, with
`d = rescaledDist I k x y`, is at most `K`, and for every `R ≥ 0` the same sum over the points
with `R ≤ d` is at most `K * exp (-(c / 2) * R ^ 2)`. The manifold need not be connected. -/
theorem exists_sum_one_add_rescaledDist_pow_mul_exp_le (C₀ : ℝ) (m N : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, ∀ (k : ℕ) (y : M) (S : Finset M),
      (∀ ρ : ℝ, 0 ≤ ρ → (#{x ∈ S | rescaledDist I k x y ≤ ρ} : ℝ) ≤ C₀ * (1 + ρ) ^ m) →
      ∑ x ∈ S, (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2) ≤ K ∧
      ∀ R : ℝ, 0 ≤ R → ∑ x ∈ S with R ≤ rescaledDist I k x y,
        (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2) ≤
          K * Real.exp (-(c / 2) * R ^ 2) := by
  -- The constants of the Gaussian sums of `SeparatedSum.lean` depend only on `C₀`, `m`, `N` and
  -- `c`, not on the pseudometric, the set or the point.
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ (_ : PseudoMetricSpace M) (S : Finset M) (y : M),
      (∀ ρ : ℝ, 0 ≤ ρ → (#{x ∈ S | dist x y ≤ ρ} : ℝ) ≤ C₀ * (1 + ρ) ^ m) →
      ∑ x ∈ S, (1 + dist x y) ^ N * Real.exp (-c * dist x y ^ 2) ≤ K ∧
      ∀ R : ℝ, 0 ≤ R → ∑ x ∈ S with R ≤ dist x y,
        (1 + dist x y) ^ N * Real.exp (-c * dist x y ^ 2) ≤ K * Real.exp (-(c / 2) * R ^ 2) :=
    ⟨max _ _, fun _ _ _ hS ↦ ⟨(Metric.sum_one_add_dist_pow_mul_exp_le hS hc N).trans
      (le_max_left _ _), fun _ hR ↦ (Metric.sum_one_add_dist_pow_mul_exp_le_of_le_dist hS hc N
        hR).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩⟩
  refine ⟨K, fun k y S hS ↦ ?_⟩
  -- Only the rescaled distance to `y` enters: we apply these bounds to the pseudometric that
  -- `x ↦ rescaledDist I k x y` induces on `M` from `ℝ`.
  let inst : PseudoMetricSpace M := PseudoMetricSpace.induced (rescaledDist I k · y) inferInstance
  have hd : ∀ x, @dist M inst.toDist x y = rescaledDist I k x y := fun x ↦ by
    -- `dist x y` for the induced pseudometric is, by definition, the distance in `ℝ` of the
    -- images of `x` and `y`.
    change dist (rescaledDist I k x y) (rescaledDist I k y y) = _
    rw [rescaledDist_self, Real.dist_eq, sub_zero, abs_of_nonneg (rescaledDist_nonneg I k x y)]
  simpa only [hd] using hK inst S y fun ρ hρ ↦ by simpa only [hd] using hS ρ hρ

open Finset in
variable (I) in
/-- **Gaussian sums in the rescaled extended distance.** Let `C₀` be a counting constant, `m` and
`N` natural numbers and `c > 0`. There is `K` such that for every `k`, every point `y` and every
finite set `S` with at most `C₀ * (1 + ρ) ^ m` points at rescaled extended distance at most `ρ`
from `y`, for every `ρ ≥ 0`, the sum of `(1 + d) ^ N * exp (-c * d ^ 2)`, with
`d = rescaledDist I k x y`, over the points `x ∈ S` at finite distance from `y` is at most `K`,
and for every `R ≥ 0` the same sum over those of them with `R ≤ d` is at most
`K * exp (-(c / 2) * R ^ 2)`. The manifold need not be connected. -/
theorem exists_sum_one_add_rescaledDist_pow_mul_exp_le_of_rescaledEDist (C₀ : ℝ)
    (m N : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, ∀ (k : ℕ) (y : M) (S : Finset M),
      (∀ ρ : ℝ, 0 ≤ ρ →
        (#{x ∈ S | rescaledEDist I k x y ≤ ENNReal.ofReal ρ} : ℝ) ≤ C₀ * (1 + ρ) ^ m) →
      ∑ x ∈ S with rescaledEDist I k x y ≠ ∞,
          (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2) ≤ K ∧
      ∀ R : ℝ, 0 ≤ R →
        ∑ x ∈ S with ENNReal.ofReal R ≤ rescaledEDist I k x y ∧ rescaledEDist I k x y ≠ ∞,
          (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2) ≤
            K * Real.exp (-(c / 2) * R ^ 2) := by
  obtain ⟨K, hK⟩ := exists_sum_one_add_rescaledDist_pow_mul_exp_le (M := M) I C₀ m N hc
  refine ⟨K, fun k y S hS ↦ ?_⟩
  -- On the points at finite distance from `y`, bounds on the two distances agree.
  obtain ⟨h1, h2⟩ := hK k y {x ∈ S | rescaledEDist I k x y ≠ ∞} fun ρ hρ ↦ by
    refine le_trans ?_ (hS ρ hρ)
    rw [filter_filter]
    refine mod_cast card_le_card fun x hx ↦ ?_
    simp only [mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rw [← ofReal_rescaledDist_of_ne_top hx.2.1]
    exact ENNReal.ofReal_le_ofReal hx.2.2
  refine ⟨h1, fun R hR ↦ ?_⟩
  convert h2 R hR using 2
  rw [filter_filter]
  refine filter_congr fun x _ ↦ ?_
  exact ⟨fun h ↦ ⟨h.2, (ofReal_le_rescaledEDist_iff_of_ne_top h.2).1 h.1⟩,
    fun h ↦ ⟨(ofReal_le_rescaledEDist_iff_of_ne_top h.1).2 h.2, h.1⟩⟩

end SymplecticGeometry

end
