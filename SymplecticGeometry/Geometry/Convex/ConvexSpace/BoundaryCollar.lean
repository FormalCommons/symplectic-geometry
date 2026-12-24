/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import SymplecticGeometry.Algebra.BigOperators.UpperSet
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Data.Finset.Basic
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
moves half of it to the barycenter `b`. This is the map `Convexity.StdSimplex.boundaryCollar`.
If `x v - y v` and `y v` are read as the weights of the vertices `(v, 0)` and `(v, 1)` of the
staircase triangulation of `Δ × Δ¹`, then `κ` is the map that is affine on its simplices and sends
`(v, i)` to `(1 - i / 2) v + i b / 2`. That comparison with triangulations is not made here: this
file studies `κ` as a map of points.

We show that `κ (x, 0) = x` (`Convexity.StdSimplex.boundaryCollar_single_zero`), that `κ` is
continuous, that it is injective on `∂Δ × Δ¹` (`Convexity.StdSimplex.injective_boundaryCollar`),
and that it maps `∂Δ × [0, 1)` onto the open set of points with some weight below `1 / (2 N)`
(`Convexity.StdSimplex.range_boundaryCollar_Ico`). Read through the parametrization
`Convexity.StdSimplex.homeomorphI` of `Δ¹` by the unit interval, the restriction to `∂Δ × [0, 1)`
is therefore a collar of `∂Δ` in the sense of Tau Ceti
(`Convexity.StdSimplex.isCollar_boundaryCollar`), by a criterion for any embedding of `A × Δ¹`
that maps the points of parameter less than `1` onto an open set
(`Convexity.StdSimplex.isCollar_of_isEmbedding`).

The proofs rest on partial sums over upper sets of vertices. With `S = ∑_{u ≥ v} x u`, the
mass `y v` is `min τ S - min τ (S - x v)`, so the sums of `y` telescope (Tau Ceti's
`TauCeti.sum_sub_sum_filter_le_filter_lt`, for the ranking `OrderDual.toDual`), and the sum
of `κ (x, t) - τ / (2 N)` over the vertices `u ≥ v` is `S - min τ S / 2`, a strictly increasing
function of `S`. Since `x` has a zero weight, `τ` is `2 N` times the least weight of
`κ (x, t)`, and the partial sums, hence `x` (`Finset.eq_of_forall_isUpperSet_sum_eq`), are
recovered from `κ (x, t)`. For surjectivity, the partial sums are given in closed form by the
inverse `Z ↦ min (2 Z) (Z + τ / 2)` of `S ↦ S - min τ S / 2`.

## Main definitions

* `Convexity.StdSimplex.boundary`: the points of the standard simplex with some zero weight.
* `Convexity.StdSimplex.boundaryCollar`: the map `κ`.

## Main results

* `Convexity.StdSimplex.boundaryCollar_single_zero`: `κ (x, 0) = x`.
* `Convexity.StdSimplex.continuous_boundaryCollar`: `κ` is continuous.
* `Convexity.StdSimplex.injective_boundaryCollar`: `κ` is injective on `∂Δ × Δ¹`.
* `Convexity.StdSimplex.range_boundaryCollar_Ico`: the image of `∂Δ × [0, 1)`.
* `Convexity.StdSimplex.isCollar_of_isEmbedding`: an embedding of `A × Δ¹` that maps the points
  of parameter less than `1` onto an open set is, on `A × [0, 1)`, a collar of its value at `0`.
* `Convexity.StdSimplex.isCollar_boundaryCollar`: the restriction of `κ` to `∂Δ × [0, 1)` is a
  collar of `∂Δ`.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

noncomputable section

open Set Topology

namespace Convexity.StdSimplex

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-! ### The weights of the collar -/

/-- The part of the mass `τ` that the collar takes from the weight of `w` at `v`, taking it from
the largest vertices downwards: `min (w v) (max 0 (τ - ∑_{u > v} w u))`. -/
def collarUpperWeight (τ : ℝ) (w : ι → ℝ) (v : ι) : ℝ :=
  min (w v) (max 0 (τ - ∑ u ∈ ({u | v < u} : Finset ι), w u))

/-- The definition of `collarUpperWeight`. -/
theorem collarUpperWeight_def (τ : ℝ) (w : ι → ℝ) (v : ι) :
    collarUpperWeight τ w v = min (w v) (max 0 (τ - ∑ u ∈ ({u | v < u} : Finset ι), w u)) :=
  (rfl)

/-- For a nonnegative weight, the mass taken at `v` is the difference of the mass `τ` cut off at
the sums of the weights over the vertices `u ≥ v` and over the vertices `u > v`. -/
theorem collarUpperWeight_eq_sub {τ : ℝ} {w : ι → ℝ} {v : ι} (hw : 0 ≤ w v) :
    collarUpperWeight τ w v = min τ (∑ u ∈ ({u | v ≤ u} : Finset ι), w u) -
      min τ (∑ u ∈ ({u | v < u} : Finset ι), w u) := by
  have hs : ({u | v ≤ u} : Finset ι) = insert v ({u | v < u} : Finset ι) :=
    Finset.filter_le_eq_insert_filter_lt (o := OrderDual.toDual) OrderDual.toDual.injective v
  rw [collarUpperWeight_def, hs, Finset.sum_insert (by simp)]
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
  rw [Finset.sum_congr rfl fun v _ => collarUpperWeight_eq_sub (hw v)]
  -- For the ranking `toDual`, the sets `{u | toDual u ≤ toDual v}` are `{u | v ≤ u}`.
  refine (TauCeti.sum_sub_sum_filter_le_filter_lt (min τ) (o := OrderDual.toDual)
    OrderDual.toDual.injective w s fun _ hl _ hk => lt_of_not_ge fun h => hl (hs h hk)).trans ?_
  rw [min_eq_right hτ, sub_zero]

/-- The weights of the collar: `w v - y v / 2 + τ / (2 N)`, with `y` the masses
`collarUpperWeight τ w`. -/
def collarWeight (τ : ℝ) (w : ι → ℝ) (v : ι) : ℝ :=
  w v - collarUpperWeight τ w v / 2 + τ / (2 * Fintype.card ι)

/-- The definition of `collarWeight`. -/
theorem collarWeight_def (τ : ℝ) (w : ι → ℝ) (v : ι) :
    collarWeight τ w v = w v - collarUpperWeight τ w v / 2 + τ / (2 * Fintype.card ι) :=
  (rfl)

/-- The function `S ↦ S - min τ S / 2`, which gives the sums of the weights of the collar, less
their part `τ / (2 N)`, over an upper set in terms of the sum `S` of the weights there, is
strictly increasing. -/
private theorem strictMono_sub_min_div_two (τ : ℝ) : StrictMono fun S : ℝ => S - min τ S / 2 := by
  intro a b hab
  have : min τ b - min τ a ≤ b - a := by
    rcases le_total τ a with h | h
    · rw [min_eq_left h, min_eq_left (h.trans hab.le)]; linarith
    · rw [min_eq_right h]; linarith [min_le_right τ b]
  dsimp only
  linarith

/-- The inverse of `S ↦ S - min τ S / 2`, for `0 ≤ τ`. -/
private def unshift (τ Z : ℝ) : ℝ := min (2 * Z) (Z + τ / 2)

private theorem unshift_sub_min_div_two {τ : ℝ} (Z : ℝ) :
    unshift τ Z - min τ (unshift τ Z) / 2 = Z := by
  simp only [unshift]
  rcases le_total Z (τ / 2) with h | h
  · rw [min_eq_left (by linarith), min_eq_right (by linarith)]; ring
  · rw [min_eq_right (by linarith), min_eq_left (by linarith)]; ring

private theorem monotone_unshift (τ : ℝ) : Monotone (unshift τ) := fun a b hab =>
  min_le_min (by linarith) (by linarith)

private theorem unshift_zero {τ : ℝ} (hτ : 0 ≤ τ) : unshift τ 0 = 0 := by
  rw [unshift, mul_zero, zero_add]
  exact min_eq_left (by positivity)

/-- Over an upper set of vertices, the sum of the weights of the collar, less `τ / (2 N)` each,
is `S - min τ S / 2`, where `S` is the sum of the weights `w` there. -/
theorem sum_collarWeight_sub_of_isUpperSet {τ : ℝ} {w : ι → ℝ} (hτ : 0 ≤ τ) (hw : ∀ v, 0 ≤ w v)
    {s : Finset ι} (hs : IsUpperSet (s : Set ι)) :
    ∑ v ∈ s, (collarWeight τ w v - τ / (2 * Fintype.card ι)) =
      ∑ v ∈ s, w v - min τ (∑ v ∈ s, w v) / 2 := by
  simp only [collarWeight_def, add_sub_cancel_right, Finset.sum_sub_distrib, ← Finset.sum_div,
    sum_collarUpperWeight_of_isUpperSet hτ hw hs]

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
  have h := sum_collarWeight_sub_of_isUpperSet hτ hw (s := Finset.univ)
    (by rw [Finset.coe_univ]; exact isUpperSet_univ)
  rw [Finset.sum_sub_distrib, hw1, min_eq_left hτ1, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have : (Fintype.card ι : ℝ) * (τ / (2 * Fintype.card ι)) = τ / 2 := by field_simp
  linarith

/-! ### The collar -/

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
    have h2 := p.2.total_fin_two
    have h0 : 0 ≤ p.2.weights 0 := p.2.nonneg 0
    simpa [Finsupp.sum_fintype] using sum_collarWeight (p.2.nonneg 1)
      (by linarith) p.1.nonneg p.1.total_of_fintype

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
is `S - min τ S / 2`, where `S` is the sum of the weights of `x` there. -/
theorem sum_weights_boundaryCollar_sub_of_isUpperSet (x : StdSimplex ℝ ι) (t : StdSimplex ℝ (Fin 2))
    {s : Finset ι} (hs : IsUpperSet (s : Set ι)) :
    ∑ v ∈ s, ((boundaryCollar (x, t)).weights v - t.weights 1 / (2 * Fintype.card ι)) =
      ∑ v ∈ s, x.weights v - min (t.weights 1) (∑ v ∈ s, x.weights v) / 2 := by
  simp only [weights_boundaryCollar_apply]
  exact sum_collarWeight_sub_of_isUpperSet (show 0 ≤ t.weights 1 from t.nonneg 1) x.nonneg hs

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
    (strictMono_sub_min_div_two (t.weights 1)).injective <| by
      rw [← sum_weights_boundaryCollar_sub_of_isUpperSet x t hs, h, hτ,
        sum_weights_boundaryCollar_sub_of_isUpperSet x' t' hs]
  obtain rfl : x = x' := toFun_comp_weights_injective (Finset.eq_of_forall_isUpperSet_sum_eq hS)
  obtain rfl : t = t' := homeomorphI.injective
    (Subtype.ext (by rw [homeomorphI_apply_coe, homeomorphI_apply_coe]; exact hτ))
  rfl

/-- A point of the standard simplex with a weight below `1 / (2 N)` is `κ (x, t)` for a point `x`
of the boundary and a time `0 ≤ τ < 1`. -/
private theorem exists_boundaryCollar_eq {z : StdSimplex ℝ ι} {v : ι}
    (hv : z.weights v < 1 / (2 * Fintype.card ι)) :
    ∃ x ∈ boundary ι, ∃ τ : ℝ, ∃ (h0 : 0 ≤ τ) (h1 : τ < 1),
      boundaryCollar (x, homeomorphI.symm ⟨τ, h0, h1.le⟩) = z := by
  -- The time: `2 N` times the least weight `z v₀` of `z`.
  obtain ⟨v₀, -, hv₀⟩ := Finset.univ.exists_min_image (fun u => z.weights u) Finset.univ_nonempty
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  set τ := 2 * Fintype.card ι * z.weights v₀ with hτ
  have hc : τ / (2 * Fintype.card ι) = z.weights v₀ := by rw [hτ]; field_simp
  have hτ0 : 0 ≤ τ := mul_nonneg (by positivity) (z.nonneg v₀)
  have hτ1 : τ < 1 := by
    have := (hv₀ v (Finset.mem_univ v)).trans_lt hv
    rw [← hc, div_lt_div_iff_of_pos_right (by positivity)] at this
    exact this
  -- The weights `a` of `z` less `τ / (2 N)`, which `κ (x, τ)` has over each upper set the sums
  -- `S - min τ S / 2` of the sums `S` of `x` there.
  set a : ι → ℝ := fun u => z.weights u - z.weights v₀ with ha_def
  have ha : ∀ u, 0 ≤ a u := fun u => sub_nonneg.mpr (hv₀ u (Finset.mem_univ u))
  -- The point `x`: its sums over the upper sets are `unshift τ` of those of `a`.
  set w : ι → ℝ := fun u => unshift τ (∑ u' ∈ ({u' | u ≤ u'} : Finset ι), a u') -
    unshift τ (∑ u' ∈ ({u' | u < u'} : Finset ι), a u') with hw_def
  have hw0 : ∀ u, 0 ≤ w u := fun u => sub_nonneg.mpr <| monotone_unshift τ <|
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.monotone_filter_right _ fun _ _ => le_of_lt)
      fun u' _ _ => ha u'
  have hwS : ∀ s : Finset ι, IsUpperSet (s : Set ι) → ∑ u ∈ s, w u = unshift τ (∑ u ∈ s, a u) :=
    fun s hs => (TauCeti.sum_sub_sum_filter_le_filter_lt (unshift τ) (o := OrderDual.toDual)
      OrderDual.toDual.injective a s fun _ hl _ hk => lt_of_not_ge fun h => hl (hs h hk)).trans
        (by rw [unshift_zero hτ0, sub_zero])
  have hA : ∑ u, a u = 1 - τ / 2 := by
    rw [Finset.sum_sub_distrib, total_of_fintype, Finset.sum_const, Finset.card_univ,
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
  · -- `x` lies in the boundary, since `a v₀ = 0`.
    have hs : ({u | v₀ ≤ u} : Finset ι) = insert v₀ ({u | v₀ < u} : Finset ι) :=
      Finset.filter_le_eq_insert_filter_lt (o := OrderDual.toDual) OrderDual.toDual.injective v₀
    rw [hxw, hw_def, sub_eq_zero, hs, Finset.sum_insert (by simp)]
    simp only [ha_def, sub_self, zero_add]
  · -- `κ (x, τ)` has the sums of `a` over the upper sets, so its weights are `z`.
    have key : ∀ s : Finset ι, IsUpperSet (s : Set ι) →
        ∑ v ∈ s, ((boundaryCollar (x, homeomorphI.symm ⟨τ, hτ0, hτ1.le⟩)).weights v -
          τ / (2 * Fintype.card ι)) = ∑ v ∈ s, a v := fun s hs => by
      have := sum_weights_boundaryCollar_sub_of_isUpperSet x
        (homeomorphI.symm ⟨τ, hτ0, hτ1.le⟩) hs
      rw [homeomorphI_symm_weights_one] at this
      rw [this, Finset.sum_congr rfl fun u _ => hxw u, hwS s hs, unshift_sub_min_div_two]
    refine toFun_comp_weights_injective (funext fun u => ?_)
    have h := congrFun (Finset.eq_of_forall_isUpperSet_sum_eq key) u
    rw [hc, ha_def] at h
    simpa using h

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
    rw [weights_boundaryCollar_apply, collarWeight_of_eq_zero _ hv, homeomorphI_symm_weights_one,
      coe_inclusion]
    exact div_lt_div_of_pos_right hτ1 (mul_pos two_pos (Nat.cast_pos.mpr Fintype.card_pos))
  · rintro ⟨v, hv⟩
    obtain ⟨x, hx, τ, h0, h1, rfl⟩ := exists_boundaryCollar_eq hv
    exact ⟨⟨⟨x, hx⟩, ⟨τ, h0, h1⟩⟩, by simp only [inclusion_mk]⟩

/-- The image of `∂Δ × [0, 1)` under the collar is open. -/
theorem isOpen_range_boundaryCollar_Ico :
    IsOpen (range (fun p : boundary ι × Ico (0 : ℝ) 1 =>
      boundaryCollar (p.1.val, homeomorphI.symm (inclusion Ico_subset_Icc_self p.2)))) := by
  rw [range_boundaryCollar_Ico, ofPred_exists]
  exact isOpen_iUnion fun v => isOpen_lt (by fun_prop) continuous_const

/-- The points of `Δ¹` that `Convexity.StdSimplex.homeomorphI` reads in `[0, 1)` are those of
parameter less than `1`. -/
theorem range_homeomorphI_symm_inclusion_Ico :
    range (fun t : Ico (0 : ℝ) 1 => homeomorphI.symm (inclusion Ico_subset_Icc_self t)) =
      {u | (homeomorphI u : ℝ) < 1} := by
  ext u
  refine ⟨?_, fun hu => ⟨⟨_, (homeomorphI u).property.1, hu⟩, ?_⟩⟩
  · rintro ⟨t, rfl⟩
    simpa only [mem_ofPred_eq, Homeomorph.apply_symm_apply, coe_inclusion] using t.property.2
  · exact (Homeomorph.symm_apply_eq _).mpr (Subtype.ext (coe_inclusion _ _))

/-- The image of `A × [0, 1)` under a map `f` on `A × Δ¹` read through
`Convexity.StdSimplex.homeomorphI` is the image under `f` of the points of `A × Δ¹` whose second
coordinate has parameter less than `1`. -/
theorem range_apply_homeomorphI_symm_inclusion_Ico {A Z : Type*}
    (f : A × StdSimplex ℝ (Fin 2) → Z) :
    (range fun p : A × Ico (0 : ℝ) 1 =>
      f (p.1, homeomorphI.symm (inclusion Ico_subset_Icc_self p.2))) =
      f '' (univ ×ˢ {u | (homeomorphI u : ℝ) < 1}) := by
  rw [← range_homeomorphI_symm_inclusion_Ico, ← range_id, ← range_prodMap, ← range_comp]
  -- The map read through the parametrization is `f ∘ Prod.map id _` by definition.
  rfl

/-- **A collar from an embedding of `A × Δ¹`.** Let `f : A × Δ¹ → Z` be an embedding that is `g`
at the time `0` and maps the points of parameter less than `1` onto an open set. Read through the
parametrization `Convexity.StdSimplex.homeomorphI` of `Δ¹` by the unit interval, the restriction
of `f` to `A × [0, 1)` is a collar of `g` in the sense of Tau Ceti. -/
theorem isCollar_of_isEmbedding {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z]
    {f : A × StdSimplex ℝ (Fin 2) → Z} {g : A → Z} (hf : IsEmbedding f)
    (ho : IsOpen (f '' (univ ×ˢ {u | (homeomorphI u : ℝ) < 1})))
    (h0 : ∀ x, f (x, single 0) = g x) :
    TauCeti.IsCollar g fun p : A × Ico (0 : ℝ) 1 =>
      f (p.1, homeomorphI.symm (inclusion Ico_subset_Icc_self p.2)) where
  isOpenEmbedding :=
    ⟨hf.comp (IsEmbedding.id.prodMap (homeomorphI.symm.isEmbedding.comp
      (IsEmbedding.inclusion _))), (range_apply_homeomorphI_symm_inclusion_Ico f).symm ▸ ho⟩
  apply_zero x := by
    have h0' : (inclusion Ico_subset_Icc_self ⟨(0 : ℝ), by norm_num⟩ : unitInterval) = 0 :=
      Subtype.ext (by rw [coe_inclusion, Subtype.coe_mk, Icc.coe_zero])
    rw [h0', homeomorphI_symm_zero, h0]

/-- **The collar of the boundary of the standard simplex.** Read through the parametrization
`homeomorphI` of the standard `1`-simplex by the unit interval, the restriction of the collar to
`∂Δ × [0, 1)` is a collar of the inclusion of `∂Δ` in the sense of Tau Ceti: an open embedding
that is the inclusion at time `0`. -/
theorem isCollar_boundaryCollar :
    TauCeti.IsCollar (Subtype.val : boundary ι → StdSimplex ℝ ι) fun p =>
      boundaryCollar (p.1.val, homeomorphI.symm (inclusion Ico_subset_Icc_self p.2)) := by
  have : CompactSpace (boundary ι) :=
    isCompact_iff_compactSpace.mp (isClosed_boundary ι).isCompact
  refine isCollar_of_isEmbedding (f := fun p : boundary ι × StdSimplex ℝ (Fin 2) =>
      boundaryCollar (p.1.val, p.2))
    (Continuous.isClosedEmbedding (by fun_prop) injective_boundaryCollar).isEmbedding ?_
    fun x => boundaryCollar_single_zero x.val
  rw [← range_apply_homeomorphI_symm_inclusion_Ico]
  exact isOpen_range_boundaryCollar_Ico

end Convexity.StdSimplex
