/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import TauCeti.Geometry.Convex.ConvexSpace.Defs
import TauCeti.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import TauCeti.Geometry.Convex.ConvexSpace.Topology

/-!
# The collar of the boundary of a standard simplex

Let `ι` be a nonempty finite linear order with `N` elements, and let `∂Δ`
(`Convexity.StdSimplex.boundary ι`) be the set of points of the standard simplex
`Convexity.StdSimplex ℝ ι` with some zero weight. For `x ∈ Δ` and a time `t` in the standard
`1`-simplex with `τ = t.weights 1`, put

`y v = min (x v) (max 0 (τ - ∑_{u > v} x u))`,  `κ (x, t) v = x v - y v / 2 + τ / (2 N)`.

So `y` takes the mass `τ` from the weights of `x`, from the largest vertex downwards, and `κ`
moves half of it to the barycenter. This is the map `Convexity.StdSimplex.boundaryCollar`. On
the product of the triangulations of `Δ` and of `Δ¹` that orders the vertices `(v, i)`
lexicographically, it is the affine map that sends the vertex `(v, i)` to `(1 - i / 2) v + i b / 2`,
with `b` the barycenter; here it is studied as a map of points, without triangulations.

We show that `κ (x, 0) = x` (`Convexity.StdSimplex.boundaryCollar_single_zero`), that `κ` is
continuous, that it is injective on `∂Δ × Δ¹` (`Convexity.StdSimplex.injective_boundaryCollar`),
and that it maps `∂Δ × [0, 1)` onto the open set of points with some weight below `1 / (2 N)`
(`Convexity.StdSimplex.boundaryCollar_image_Ico`). Read through the parametrization
`Convexity.StdSimplex.homeomorphI` of `Δ¹` by the unit interval, the restriction to `∂Δ × [0, 1)`
is therefore a collar of `∂Δ` in the sense of Tau Ceti
(`Convexity.StdSimplex.isCollar_boundaryCollar`).

The proofs rest on partial sums over upper sets of vertices. With `S = ∑_{u ≥ v} x u`, the
mass `y v` is `min τ S - min τ (S - x v)`, so the sums of `y` telescope
(`Finset.sum_sub_of_isUpperSet`), and the sum of `κ (x, t) - τ / (2 N)` over the vertices
`u ≥ v` is `S - min τ S / 2`, a strictly increasing function of `S`. Since `x` has a zero weight,
`τ` is `2 N` times the least weight of `κ (x, t)`, and the partial sums, hence `x`, are recovered
from `κ (x, t)`.

## Main definitions

* `Convexity.StdSimplex.boundary`: the points of the standard simplex with some zero weight.
* `Convexity.StdSimplex.boundaryCollar`: the map `κ`.

## Main results

* `Convexity.StdSimplex.boundaryCollar_single_zero`: `κ (x, 0) = x`.
* `Convexity.StdSimplex.continuous_boundaryCollar`: `κ` is continuous.
* `Convexity.StdSimplex.injective_boundaryCollar`: `κ` is injective on `∂Δ × Δ¹`.
* `Convexity.StdSimplex.boundaryCollar_image_Ico`: the image of `∂Δ × [0, 1)`.
* `Convexity.StdSimplex.isCollar_boundaryCollar`: the restriction of `κ` to `∂Δ × [0, 1)` is a
  collar of `∂Δ`.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

noncomputable section

open Set Topology

namespace Finset

variable {α M : Type*} [LinearOrder α] [AddCommGroup M]

/-- A telescoping sum over a finite subset `s` of a linear order: the differences of `g` between
the parts of `s` above `u` and strictly above `u` add up to `g s - g ∅`. -/
theorem sum_sub_filter_lt (g : Finset α → M) (s : Finset α) :
    ∑ u ∈ s, (g {x ∈ s | u ≤ x} - g {x ∈ s | u < x}) = g s - g ∅ := by
  classical
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have h1 : ∀ u ∈ s, {x ∈ insert a s | u ≤ x} = {x ∈ s | u ≤ x} := fun u hu => by
      simp [filter_insert, not_le.mpr (ha u hu)]
    have h2 : ∀ u ∈ s, {x ∈ insert a s | u < x} = {x ∈ s | u < x} := fun u hu => by
      simp [filter_insert, not_lt.mpr (ha u hu).le]
    have h3 : {x ∈ insert a s | a ≤ x} = insert a s :=
      filter_true_of_mem fun x hx => (mem_insert.mp hx).elim (fun h => h.ge) fun h => (ha x h).le
    have h4 : {x ∈ insert a s | a < x} = s := by
      simp [filter_insert, filter_true_of_mem ha]
    rw [sum_insert has, h3, h4, sum_congr rfl fun u hu => by rw [h1 u hu, h2 u hu], ih]
    abel

/-- A telescoping sum over an upper set `s` of a finite linear order: the differences of `g`
between the sets of elements above `u` and strictly above `u` add up to `g s - g ∅`. -/
theorem sum_sub_of_isUpperSet [Fintype α] (g : Finset α → M) {s : Finset α}
    (hs : IsUpperSet (s : Set α)) :
    ∑ u ∈ s, (g {x | u ≤ x} - g {x | u < x}) = g s - g ∅ := by
  rw [← sum_sub_filter_lt g s]
  refine sum_congr rfl fun u hu => ?_
  have h1 : ({x ∈ s | u ≤ x} : Finset α) = ({x | u ≤ x} : Finset α) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun h => hs h hu
  have h2 : ({x ∈ s | u < x} : Finset α) = ({x | u < x} : Finset α) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun h => hs h.le hu
  rw [h1, h2]

end Finset

namespace Convexity.StdSimplex

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-! ### The weights of the collar -/

/-- The part of the mass `τ` that the collar takes from the weight of `w` at `v`, taking it from
the largest vertices downwards: `min (w v) (max 0 (τ - ∑_{u > v} w u))`. -/
def collarUpperWeight (τ : ℝ) (w : ι → ℝ) (v : ι) : ℝ :=
  min (w v) (max 0 (τ - ∑ u ∈ ({u | v < u} : Finset ι), w u))

theorem collarUpperWeight_def (τ : ℝ) (w : ι → ℝ) (v : ι) :
    collarUpperWeight τ w v = min (w v) (max 0 (τ - ∑ u ∈ ({u | v < u} : Finset ι), w u)) :=
  (rfl)

/-- The sum of `w` over the vertices `u ≥ v` is `w v` plus its sum over the vertices `u > v`. -/
theorem sum_filter_le_eq_add (w : ι → ℝ) (v : ι) :
    ∑ u ∈ ({u | v ≤ u} : Finset ι), w u = w v + ∑ u ∈ ({u | v < u} : Finset ι), w u := by
  classical
  have h : ({u | v ≤ u} : Finset ι) = insert v ({u | v < u} : Finset ι) := by
    ext u
    simp [le_iff_eq_or_lt, eq_comm]
  rw [h, Finset.sum_insert (by simp)]

/-- For a nonnegative weight, the mass taken at `v` is the difference of the mass `τ` cut off at
the sums of the weights over the vertices `u ≥ v` and over the vertices `u > v`. -/
theorem collarUpperWeight_eq_sub {τ : ℝ} {w : ι → ℝ} {v : ι} (hw : 0 ≤ w v) :
    collarUpperWeight τ w v = min τ (∑ u ∈ ({u | v ≤ u} : Finset ι), w u) -
      min τ (∑ u ∈ ({u | v < u} : Finset ι), w u) := by
  rw [collarUpperWeight_def, sum_filter_le_eq_add]
  generalize ∑ u ∈ ({u | v < u} : Finset ι), w u = S
  rcases le_total τ S with h | h
  · rw [max_eq_left (by linarith), min_eq_right hw, min_eq_left (by linarith), min_eq_left h,
      sub_self]
  · rw [max_eq_right (by linarith), min_eq_right h, ← min_sub_sub_right, add_sub_cancel_right,
      min_comm]

/-- For nonnegative weights and `0 ≤ τ`, the masses taken over an upper set of vertices add up
to the mass `τ` cut off at the sum of the weights over that set. -/
theorem sum_collarUpperWeight_of_isUpperSet {τ : ℝ} {w : ι → ℝ} (hτ : 0 ≤ τ) (hw : ∀ v, 0 ≤ w v)
    {s : Finset ι} (hs : IsUpperSet (s : Set ι)) :
    ∑ v ∈ s, collarUpperWeight τ w v = min τ (∑ u ∈ s, w u) := by
  rw [Finset.sum_congr rfl fun v _ => collarUpperWeight_eq_sub (hw v),
    Finset.sum_sub_of_isUpperSet (fun t => min τ (∑ u ∈ t, w u)) hs, Finset.sum_empty,
    min_eq_right hτ, sub_zero]

/-- The weights of the collar: `w v - y v / 2 + τ / (2 N)`, with `y` the masses
`collarUpperWeight τ w`. -/
def collarWeight (τ : ℝ) (w : ι → ℝ) (v : ι) : ℝ :=
  w v - collarUpperWeight τ w v / 2 + τ / (2 * Fintype.card ι)

theorem collarWeight_def (τ : ℝ) (w : ι → ℝ) (v : ι) :
    collarWeight τ w v = w v - collarUpperWeight τ w v / 2 + τ / (2 * Fintype.card ι) :=
  (rfl)

/-- The function `S ↦ S - min τ S / 2`, which gives the sums of the weights of the collar, less
their part `τ / (2 N)`, over an upper set in terms of the sum `S` of the weights there. -/
private def shift (τ S : ℝ) : ℝ := S - min τ S / 2

private theorem strictMono_shift (τ : ℝ) : StrictMono (shift τ) := by
  intro a b hab
  have : min τ b - min τ a ≤ b - a := by
    rcases le_total τ a with h | h
    · rw [min_eq_left h, min_eq_left (h.trans hab.le)]; linarith
    · rw [min_eq_right h]; linarith [min_le_right τ b]
  simp only [shift]
  linarith

/-- The inverse of `shift τ`, for `0 ≤ τ`. -/
private def unshift (τ Z : ℝ) : ℝ := min (2 * Z) (Z + τ / 2)

private theorem shift_unshift {τ : ℝ} (Z : ℝ) : shift τ (unshift τ Z) = Z := by
  simp only [shift, unshift]
  rcases le_total Z (τ / 2) with h | h
  · rw [min_eq_left (by linarith), min_eq_right (by linarith)]; ring
  · rw [min_eq_right (by linarith), min_eq_left (by linarith)]; ring

private theorem monotone_unshift (τ : ℝ) : Monotone (unshift τ) := fun a b hab =>
  min_le_min (by linarith) (by linarith)

private theorem unshift_zero {τ : ℝ} (hτ : 0 ≤ τ) : unshift τ 0 = 0 := by
  rw [unshift, mul_zero, zero_add]
  exact min_eq_left (by positivity)

/-- Over an upper set of vertices, the sum of the weights of the collar, less `τ / (2 N)` each,
is `shift τ` of the sum of the weights. -/
private theorem sum_collarWeight_sub {τ : ℝ} {w : ι → ℝ} (hτ : 0 ≤ τ) (hw : ∀ v, 0 ≤ w v)
    {s : Finset ι} (hs : IsUpperSet (s : Set ι)) :
    ∑ v ∈ s, (collarWeight τ w v - τ / (2 * Fintype.card ι)) = shift τ (∑ v ∈ s, w v) := by
  simp only [collarWeight_def, add_sub_cancel_right, Finset.sum_sub_distrib, ← Finset.sum_div,
    sum_collarUpperWeight_of_isUpperSet hτ hw hs, shift]

theorem isUpperSet_filter_le (v : ι) : IsUpperSet (({u | v ≤ u} : Finset ι) : Set ι) :=
  fun _ _ hab ha => by simpa using (show v ≤ _ by simpa using ha).trans hab

theorem isUpperSet_filter_lt (v : ι) : IsUpperSet (({u | v < u} : Finset ι) : Set ι) :=
  fun _ _ hab ha => by simpa using (show v < _ by simpa using ha).trans_le hab

/-- The mass taken at a vertex is at most the weight there. -/
theorem collarUpperWeight_le (τ : ℝ) (w : ι → ℝ) (v : ι) : collarUpperWeight τ w v ≤ w v :=
  min_le_left _ _

/-- At a vertex of weight zero the collar takes no mass. -/
theorem collarUpperWeight_of_eq_zero (τ : ℝ) {w : ι → ℝ} {v : ι} (hv : w v = 0) :
    collarUpperWeight τ w v = 0 := by
  rw [collarUpperWeight_def, hv, min_eq_left (le_max_left _ _)]

/-- At time `0`, the collar takes no mass from nonnegative weights. -/
theorem collarUpperWeight_zero {w : ι → ℝ} (hw : ∀ v, 0 ≤ w v) (v : ι) :
    collarUpperWeight 0 w v = 0 := by
  rw [collarUpperWeight_def, max_eq_left
    (by linarith [Finset.sum_nonneg (s := ({u | v < u} : Finset ι)) fun u _ => hw u]),
    min_eq_right (hw v)]

/-- Every weight of the collar is at least `τ / (2 N)`. -/
theorem le_collarWeight {τ : ℝ} {w : ι → ℝ} {v : ι} (hw : 0 ≤ w v) :
    τ / (2 * Fintype.card ι) ≤ collarWeight τ w v := by
  rw [collarWeight_def]
  linarith [collarUpperWeight_le τ w v]

/-- At a vertex of weight zero, the weight of the collar is `τ / (2 N)`. -/
theorem collarWeight_of_eq_zero (τ : ℝ) {w : ι → ℝ} {v : ι} (hv : w v = 0) :
    collarWeight τ w v = τ / (2 * Fintype.card ι) := by
  rw [collarWeight_def, collarUpperWeight_of_eq_zero τ hv, hv]
  ring

/-- The weights of the collar, at a time `0 ≤ τ ≤ 1`, of a weight vector of the standard simplex
sum to `1`. -/
theorem sum_collarWeight [Nonempty ι] {τ : ℝ} {w : ι → ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1) : ∑ v, collarWeight τ w v = 1 := by
  have h := sum_collarWeight_sub hτ hw (s := Finset.univ)
    (by rw [Finset.coe_univ]; exact isUpperSet_univ)
  rw [Finset.sum_sub_distrib, hw1, shift, min_eq_left hτ1, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have : (Fintype.card ι : ℝ) * (τ / (2 * Fintype.card ι)) = τ / 2 := by field_simp
  linarith

/-! ### The collar -/

omit [LinearOrder ι] in
/-- The weights of a point of a finite standard simplex sum to `1`. -/
theorem sum_weights_eq_one (x : StdSimplex ℝ ι) : ∑ v, x.weights v = 1 :=
  (mem_range_toFun_comp_weights_iff.mp ⟨x, rfl⟩).2

omit [LinearOrder ι] [Fintype ι] in
variable (ι) in
/-- The **boundary** of the standard simplex: its points with some zero weight. -/
def boundary : Set (StdSimplex ℝ ι) :=
  {x | ∃ v, x.weights v = 0}

omit [LinearOrder ι] [Fintype ι] in
/-- A point lies in the boundary of the standard simplex when some weight of it is zero. -/
@[simp]
theorem mem_boundary_iff {x : StdSimplex ℝ ι} : x ∈ boundary ι ↔ ∃ v, x.weights v = 0 :=
  Iff.rfl

omit [LinearOrder ι] [Fintype ι] in
variable (ι) in
/-- The boundary of the standard simplex is closed. -/
theorem isClosed_boundary [Finite ι] : IsClosed (boundary ι) := by
  have : boundary ι = ⋃ v, {x : StdSimplex ℝ ι | x.weights v = 0} := by
    ext x
    simp
  rw [this]
  exact isClosed_iUnion_of_finite fun v => isClosed_eq (by fun_prop) continuous_const

variable [Nonempty ι]

/-- The **collar of the boundary of the standard simplex**: the point `κ (x, t)` with weights
`x v - y v / 2 + τ / (2 N)`, where `τ = t.weights 1`, `N` is the number of vertices, and
`y v = min (x v) (max 0 (τ - ∑_{u > v} x u))` (`collarUpperWeight`) takes the mass `τ` from the
weights of `x`, from the largest vertex downwards. It is defined on all of `Δ × Δ¹`; it is a
collar of the boundary on `∂Δ × [0, 1)` (`isCollar_boundaryCollar`). -/
def boundaryCollar (p : StdSimplex ℝ ι × StdSimplex ℝ (Fin 2)) : StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm (collarWeight (p.2.weights 1) p.1.weights)
  nonneg v := by
    simpa using (div_nonneg (p.2.nonneg 1) (by positivity)).trans (le_collarWeight (p.1.nonneg v))
  total := by
    have h2 := sum_weights_eq_one p.2
    rw [Fin.sum_univ_two] at h2
    have h0 : 0 ≤ p.2.weights 0 := p.2.nonneg 0
    simpa [Finsupp.sum_fintype] using sum_collarWeight (p.2.nonneg 1)
      (by linarith) p.1.nonneg (sum_weights_eq_one p.1)

/-- The weights of the collar. -/
@[simp]
theorem weights_boundaryCollar_apply (p : StdSimplex ℝ ι × StdSimplex ℝ (Fin 2)) (v : ι) :
    (boundaryCollar p).weights v = collarWeight (p.2.weights 1) p.1.weights v := by
  simp [boundaryCollar]

/-- At time `0`, the collar is the identity. -/
@[simp]
theorem boundaryCollar_single_zero (x : StdSimplex ℝ ι) : boundaryCollar (x, single 0) = x := by
  refine toFun_comp_weights_injective (funext fun v => ?_)
  simp [collarWeight_def, collarUpperWeight_zero x.nonneg]

/-- The collar is continuous. -/
@[fun_prop]
theorem continuous_boundaryCollar :
    Continuous (boundaryCollar : StdSimplex ℝ ι × StdSimplex ℝ (Fin 2) → StdSimplex ℝ ι) := by
  refine (isEmbedding_toFun_comp_weights ℝ ι).continuous_iff.mpr (continuous_pi fun v => ?_)
  simp only [Function.comp_apply, weights_boundaryCollar_apply, collarWeight_def,
    collarUpperWeight_def]
  fun_prop

/-! ### Injectivity, image and collar -/

/-- Over an upper set of vertices, the sum of the weights of `κ (x, t)`, less `τ / (2 N)` each,
is `shift τ` of the sum of the weights of `x`. -/
private theorem sum_weights_boundaryCollar_sub (x : StdSimplex ℝ ι) (t : StdSimplex ℝ (Fin 2))
    {s : Finset ι} (hs : IsUpperSet (s : Set ι)) :
    ∑ v ∈ s, ((boundaryCollar (x, t)).weights v - t.weights 1 / (2 * Fintype.card ι)) =
      shift (t.weights 1) (∑ v ∈ s, x.weights v) := by
  simp only [weights_boundaryCollar_apply]
  exact sum_collarWeight_sub (show 0 ≤ t.weights 1 from t.nonneg 1) x.nonneg hs

omit [Nonempty ι] in
/-- A weight is the difference of the sums over the vertices `u ≥ v` and `u > v`. -/
private theorem eq_sum_filter_le_sub (f : ι → ℝ) (v : ι) :
    f v = ∑ u ∈ ({u | v ≤ u} : Finset ι), f u - ∑ u ∈ ({u | v < u} : Finset ι), f u := by
  rw [sum_filter_le_eq_add]
  ring

/-- The time of a point of the image of `∂Δ × Δ¹` is determined by the point: it is `2 N` times
its least weight. -/
private theorem weights_one_eq_of_boundaryCollar_eq {x x' : StdSimplex ℝ ι} (hx : x ∈ boundary ι)
    (hx' : x' ∈ boundary ι) {t t' : StdSimplex ℝ (Fin 2)}
    (h : boundaryCollar (x, t) = boundaryCollar (x', t')) : t.weights 1 = t'.weights 1 := by
  obtain ⟨v, hv⟩ := hx
  obtain ⟨v', hv'⟩ := hx'
  have h1 := le_collarWeight (τ := t'.weights 1) (x'.nonneg v)
  have h2 := le_collarWeight (τ := t.weights 1) (x.nonneg v')
  rw [← weights_boundaryCollar_apply (x', t'), ← h, weights_boundaryCollar_apply,
    collarWeight_of_eq_zero _ hv] at h1
  rw [← weights_boundaryCollar_apply (x, t), h, weights_boundaryCollar_apply,
    collarWeight_of_eq_zero _ hv'] at h2
  have hN : (2 * Fintype.card ι : ℝ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact (div_left_inj₀ hN).mp (le_antisymm h2 h1)

/-- The collar is injective on `∂Δ × Δ¹`. -/
theorem injective_boundaryCollar :
    Function.Injective fun p : boundary ι × StdSimplex ℝ (Fin 2) =>
      boundaryCollar (p.1.val, p.2) := by
  rintro ⟨⟨x, hx⟩, t⟩ ⟨⟨x', hx'⟩, t'⟩ h
  dsimp only at h
  have hτ := weights_one_eq_of_boundaryCollar_eq hx hx' h
  have hS : ∀ s : Finset ι, IsUpperSet (s : Set ι) →
      ∑ v ∈ s, x.weights v = ∑ v ∈ s, x'.weights v := fun s hs =>
    (strictMono_shift _).injective <| by
      rw [← sum_weights_boundaryCollar_sub x t hs, h, hτ, sum_weights_boundaryCollar_sub x' t' hs]
  obtain rfl : x = x' := toFun_comp_weights_injective <| funext fun v => by
    simp only
    rw [eq_sum_filter_le_sub x.weights v, eq_sum_filter_le_sub x'.weights v,
      hS _ (isUpperSet_filter_le v), hS _ (isUpperSet_filter_lt v)]
  obtain rfl : t = t' := homeomorphI.injective
    (Subtype.ext (by rw [homeomorphI_apply_coe, homeomorphI_apply_coe]; exact hτ))
  rfl

/-- A point of the standard simplex with a weight below `1 / (2 N)` is `κ (x, t)` for a point `x`
of the boundary and a time `0 ≤ τ < 1`. -/
private theorem exists_boundaryCollar_eq {z : StdSimplex ℝ ι} {v : ι}
    (hv : z.weights v < 1 / (2 * Fintype.card ι)) :
    ∃ x ∈ boundary ι, ∃ τ : ℝ, ∃ (h0 : 0 ≤ τ) (h1 : τ < 1),
      boundaryCollar (x, homeomorphI.symm ⟨τ, h0, h1.le⟩) = z := by
  obtain ⟨v₀, -, hv₀⟩ := Finset.univ.exists_min_image (fun u => z.weights u) Finset.univ_nonempty
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  set τ := 2 * Fintype.card ι * z.weights v₀ with hτ
  have hc : τ / (2 * Fintype.card ι) = z.weights v₀ := by rw [hτ]; field_simp
  have hτ0 : 0 ≤ τ := mul_nonneg (by positivity) (z.nonneg v₀)
  have hτ1 : τ < 1 := by
    have := (hv₀ v (Finset.mem_univ v)).trans_lt hv
    rw [← hc, div_lt_div_iff_of_pos_right (by positivity)] at this
    exact this
  set a : ι → ℝ := fun u => z.weights u - z.weights v₀ with ha_def
  have ha : ∀ u, 0 ≤ a u := fun u => sub_nonneg.mpr (hv₀ u (Finset.mem_univ u))
  set w : ι → ℝ := fun u => unshift τ (∑ u' ∈ ({u' | u ≤ u'} : Finset ι), a u') -
    unshift τ (∑ u' ∈ ({u' | u < u'} : Finset ι), a u') with hw_def
  have hw0 : ∀ u, 0 ≤ w u := fun u => sub_nonneg.mpr <| monotone_unshift τ <| by
    rw [sum_filter_le_eq_add]
    linarith [ha u]
  have hwS : ∀ s : Finset ι, IsUpperSet (s : Set ι) → ∑ u ∈ s, w u = unshift τ (∑ u ∈ s, a u) :=
    fun s hs => (Finset.sum_sub_of_isUpperSet (fun s => unshift τ (∑ u ∈ s, a u)) hs).trans <| by
      rw [Finset.sum_empty, unshift_zero hτ0, sub_zero]
  have hA : ∑ u, a u = 1 - τ / 2 := by
    rw [Finset.sum_sub_distrib, sum_weights_eq_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hτ]
    ring
  have hw1 : ∑ u, w u = 1 := by
    rw [hwS Finset.univ (by rw [Finset.coe_univ]; exact isUpperSet_univ), hA, unshift,
      min_eq_right (by linarith)]
    ring
  let x : StdSimplex ℝ ι :=
    ⟨Finsupp.equivFunOnFinite.symm w, fun u => by simpa using hw0 u,
      by simpa [Finsupp.sum_fintype] using hw1⟩
  have hxw : ∀ u, x.weights u = w u := fun u => by simp [x]
  refine ⟨x, ⟨v₀, ?_⟩, τ, hτ0, hτ1, ?_⟩
  · rw [hxw, hw_def, sub_eq_zero, sum_filter_le_eq_add]
    simp only [ha_def, sub_self, zero_add]
  · refine toFun_comp_weights_injective (funext fun u => ?_)
    have key : ∀ s : Finset ι, IsUpperSet (s : Set ι) →
        ∑ v ∈ s, ((boundaryCollar (x, homeomorphI.symm ⟨τ, hτ0, hτ1.le⟩)).weights v -
          τ / (2 * Fintype.card ι)) = ∑ v ∈ s, a v := fun s hs => by
      have := sum_weights_boundaryCollar_sub x (homeomorphI.symm ⟨τ, hτ0, hτ1.le⟩) hs
      rw [homeomorphI_symm_weights_one] at this
      rw [this, Finset.sum_congr rfl fun u _ => hxw u, hwS s hs, shift_unshift]
    have h := eq_sum_filter_le_sub
      (fun v => (boundaryCollar (x, homeomorphI.symm ⟨τ, hτ0, hτ1.le⟩)).weights v -
        τ / (2 * Fintype.card ι)) u
    beta_reduce at h
    rw [key _ (isUpperSet_filter_le u), key _ (isUpperSet_filter_lt u), ← eq_sum_filter_le_sub a u,
      ha_def, hc] at h
    simp only
    linarith

/-- The collar maps `∂Δ × [0, 1)` onto the set of points of the standard simplex with some weight
below `1 / (2 N)`. -/
theorem range_boundaryCollar_Ico :
    range (fun p : boundary ι × Ico (0 : ℝ) 1 =>
      boundaryCollar (p.1.val, homeomorphI.symm (inclusion Ico_subset_Icc_self p.2))) =
      {z : StdSimplex ℝ ι | ∃ v, z.weights v < 1 / (2 * Fintype.card ι)} := by
  ext z
  constructor
  · rintro ⟨⟨⟨x, v, hv⟩, ⟨τ, hτ0, hτ1⟩⟩, rfl⟩
    refine ⟨v, ?_⟩
    simp only
    rw [weights_boundaryCollar_apply, collarWeight_of_eq_zero _ hv, homeomorphI_symm_weights_one]
    exact div_lt_div_of_pos_right hτ1 (mul_pos two_pos (Nat.cast_pos.mpr Fintype.card_pos))
  · rintro ⟨v, hv⟩
    obtain ⟨x, hx, τ, h0, h1, rfl⟩ := exists_boundaryCollar_eq hv
    exact ⟨⟨⟨x, hx⟩, ⟨τ, h0, h1⟩⟩, rfl⟩

/-- The image of `∂Δ × [0, 1)` under the collar is open. -/
theorem isOpen_range_boundaryCollar_Ico :
    IsOpen (range (fun p : boundary ι × Ico (0 : ℝ) 1 =>
      boundaryCollar (p.1.val, homeomorphI.symm (inclusion Ico_subset_Icc_self p.2)))) := by
  rw [range_boundaryCollar_Ico, ofPred_exists]
  exact isOpen_iUnion fun v => isOpen_lt (by fun_prop) continuous_const

/-- **The collar of the boundary of the standard simplex.** Read through the parametrization
`homeomorphI` of the standard `1`-simplex by the unit interval, the restriction of the collar to
`∂Δ × [0, 1)` is a collar of the inclusion of `∂Δ` in the sense of Tau Ceti: an open embedding
that is the inclusion at time `0`. -/
theorem isCollar_boundaryCollar :
    TauCeti.IsCollar (Subtype.val : boundary ι → StdSimplex ℝ ι) fun p =>
      boundaryCollar (p.1.val, homeomorphI.symm (inclusion Ico_subset_Icc_self p.2)) where
  isOpenEmbedding := by
    have : CompactSpace (boundary ι) :=
      isCompact_iff_compactSpace.mp (isClosed_boundary ι).isCompact
    have hK := (Continuous.isClosedEmbedding (by fun_prop : Continuous
      fun p : boundary ι × StdSimplex ℝ (Fin 2) => boundaryCollar (p.1.val, p.2))
      injective_boundaryCollar).isEmbedding
    exact ⟨hK.comp (IsEmbedding.id.prodMap
      (homeomorphI.symm.isEmbedding.comp (IsEmbedding.inclusion _))),
      isOpen_range_boundaryCollar_Ico⟩
  apply_zero x := by
    have h0 : (inclusion Ico_subset_Icc_self ⟨(0 : ℝ), by norm_num⟩ : unitInterval) = 0 :=
      Subtype.ext rfl
    simp only [h0, homeomorphI_symm_zero, boundaryCollar_single_zero]

end Convexity.StdSimplex
