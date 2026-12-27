/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SphereCut.Basic
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SpherePinch
import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SphereCut.Level
import SymplecticGeometry.Combinatorics.ParentForest

/-!
# The disc piece of a sphere close to a tree of spheres

Let `X` be compact, `l` an equiconnecting map of `X` on `W`, and `e : X → F` a continuous injective
map into a metric space, through which closeness in `X` is measured. Let a finite rooted tree be
given by a parent map `parent : ι → Option ι` whose child relation is well founded and a root `r`,
the only index without a parent. At each index `i` sits a map `V i` from the Riemann sphere to `X`
and a point `ζ i` of `ℂ`; siblings have distinct points, and each child `j` of `i` is attached at
`V j ∞ = V i (ζ j)`.

This file iterates the step for one level of a bubble tree,
`SymplecticGeometry.exists_pos_sphericalClass_sphereCutDisc_spherePinch_eq_add_sum`, from the
leaves up to the root. Suppose that a map `w` is, at each level `i`, close to `V i` read through a
real affine map `y ↦ a i + κ i * y`, in the sense of the four hypotheses of that step, with one
radius `ρ` for the small discs of every level and the annuli `t i * ρ / 2 ≤ ‖y - p i‖ ≤ t i * ρ`
nested as the tree is (`p j = a i + κ i * ζ j` and `t j = κ i` for a child `j` of `i`). Then the
disc piece of `w` about `p r`, pinched to `V r ∞` on the annulus of the root and cut along its
middle circle, has the spherical class `∑ i, sphericalClass (V i)`
(`SymplecticGeometry.exists_pos_sphericalClass_sphereCutDisc_spherePinch_eq_sum`). This is how the
spherical class of a sequence of spheres passes to the classes of a bubble tree in its Gromov
limit, in McDuff and Salamon's proof of [McDuffSalamon2012], Theorem 5.3.1, stated for maps of
the Riemann sphere.

## Proof

By well-founded induction on the child relation, the disc piece about `p i` has the sum of the
classes of the descendants of `i`: the step for one level writes it as `sphericalClass (V i)` plus
the classes of the disc pieces about the points `a i + κ i * ζ j` of the children, which are the
disc pieces of the children at their own annuli, and a sum over the descendants of `i` splits
child by child (`SymplecticGeometry.sum_isAncestor_eq_add_sum_sum`). Every index descends from
the root, since it has an ancestor without a parent
(`SymplecticGeometry.exists_isAncestor_parent_eq_none`). The radius
`ρ₀` is the least of the radii that the step gives at the levels and of a third of the distances
between distinct sibling points, so that the closed discs of the children are disjoint, and `ε`
is the least of the levels' `ε`.

## Main results

* `SymplecticGeometry.exists_pos_sphericalClass_sphereCutDisc_spherePinch_eq_sum`

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Theorem 5.3.1.
-/

public section

noncomputable section

open Metric OnePoint Set

namespace SymplecticGeometry

variable {X : Type} [TopologicalSpace X] {W : Set (X × X)} {l : X × X → unitInterval → X}
  {F : Type*} [MetricSpace F] {e : X → F} {ι : Type*}

/-- **The disc piece of a sphere close to a tree of spheres.** Let `X` be compact, `l` an
equiconnecting map of `X` on `W`, and `e : X → F` a continuous injective map into a metric space.
Let `parent : ι → Option ι` be a parent map on a finite type whose child relation is well founded,
with `r` the only index without a parent, `V i` maps from the Riemann sphere to `X`, and `ζ i`
points of `ℂ`, distinct for siblings, with `V j ∞ = V i (ζ j)` whenever `j` is a child of `i`.

There are `ρ₀ > 0` and `ε > 0` with the following property. Take `0 < ρ ≤ ρ₀`, a map `w`, and at
each index `i` a centre `p i`, a scale `t i` and a real affine map `y ↦ a i + κ i * y` with
`κ i > 0`, such that `t r > 0` and `p j = a i + κ i * ζ j`, `t j = κ i` for every child `j` of `i`.
Suppose that at every index `i`, with the annulus `t i * ρ / 2 ≤ ‖y - p i‖ ≤ t i * ρ`,

* the closed discs `closedBall (a i + κ i * ζ j) (κ i * ρ)` of the children `j` lie in
  `closedBall (p i) (t i * ρ / 2)`;
* `dist (e (w (a i + κ i * y))) (e (V i y)) < ε` where `a i + κ i * y ∈ closedBall (p i) (t i * ρ)`
  and `y` is off the open discs `ball (ζ j) (ρ / 2)` of the children;
* `dist (e (w y)) (e (V i ∞)) < ε` on the annulus;
* `dist (e (V i y)) (e (V i ∞)) < ε` where `a i + κ i * y ∉ ball (p i) (t i * ρ / 2)`.

Then `w` is `W`-close to `V r ∞` on the annulus of the root, and the disc piece of `w` pinched to
`V r ∞` on that annulus, cut along its middle circle, has the spherical class
`∑ i, sphericalClass (V i)`. -/
theorem exists_pos_sphericalClass_sphereCutDisc_spherePinch_eq_sum [CompactSpace X] [Fintype ι]
    (h : TauCeti.IsEquiconnecting W l) (he : Continuous e) (he' : Function.Injective e)
    (parent : ι → Option ι) (hwf : WellFounded fun j i => parent j = Option.some i) (r : ι)
    (hroot : ∀ i, parent i = none → i = r) (V : ι → C(OnePoint ℂ, X)) (ζ : ι → ℂ)
    (hζ : ∀ i j k, parent j = Option.some i → parent k = Option.some i → ζ j = ζ k → j = k)
    (hV : ∀ i j, parent j = Option.some i → V j ∞ = V i (ζ j)) :
    ∃ ρ₀ > 0, ∃ ε > 0, ∀ ρ : ℝ, ∀ (hρ : 0 < ρ), ρ ≤ ρ₀ →
      ∀ (w : C(OnePoint ℂ, X)) (p : ι → ℂ) (t : ι → ℝ) (ht : 0 < t r) (a : ι → ℂ) (κ : ι → ℝ),
      (∀ i, 0 < κ i) →
      (∀ i j, parent j = Option.some i → p j = a i + κ i * ζ j) →
      (∀ i j, parent j = Option.some i → t j = κ i) →
      (∀ i j, parent j = Option.some i →
        closedBall (a i + κ i * ζ j) (κ i * ρ) ⊆ closedBall (p i) (t i * ρ / 2)) →
      (∀ i, ∀ y : ℂ, a i + κ i * y ∈ closedBall (p i) (t i * ρ) →
        (∀ j, parent j = Option.some i → y ∉ ball (ζ j) (ρ / 2)) →
        dist (e (w ↑(a i + κ i * y))) (e (V i y)) < ε) →
      (∀ i, ∀ y : ℂ, t i * ρ / 2 ≤ ‖y - p i‖ → ‖y - p i‖ ≤ t i * ρ →
        dist (e (w y)) (e (V i ∞)) < ε) →
      (∀ i, ∀ y : ℂ, a i + κ i * y ∉ ball (p i) (t i * ρ / 2) →
        dist (e (V i y)) (e (V i ∞)) < ε) →
      ∃ hw : ∀ y : ℂ, t r * ρ / 2 ≤ ‖y - p r‖ → ‖y - p r‖ ≤ t r * ρ → (w y, V r ∞) ∈ W,
        sphericalClass (sphereCutDisc (spherePinch h w (p r) (t r * ρ / 2) (t r * ρ) (V r ∞) hw)
          (p r) ((t r * ρ / 2 + t r * ρ) / 2) (V r ∞)
          (by linarith [mul_pos ht hρ]) fun _ hy =>
            spherePinch_apply_coe_of_mem_sphere h w hw (half_lt_self (mul_pos ht hρ)) hy) =
          ∑ i, sphericalClass (V i) := by
  classical
  -- the constants of the step for one level, at each level
  choose ρL hρL εL hεL H using fun i =>
    exists_pos_sphericalClass_sphereCutDisc_spherePinch_eq_add_sum h he he' (V i) rfl ζ
      {j | parent j = Option.some i}
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨r, Finset.mem_univ r⟩
  have hne₂ : (Finset.univ : Finset (ι × ι)).Nonempty := ⟨(r, r), Finset.mem_univ _⟩
  -- a third of the distance between two distinct points
  let sep : ι × ι → ℝ := fun q => if ζ q.1 = ζ q.2 then 1 else dist (ζ q.1) (ζ q.2) / 3
  have hsep : ∀ q, 0 < sep q := fun q => by
    dsimp only [sep]
    split_ifs with hq
    · exact one_pos
    · exact div_pos (dist_pos.2 hq) three_pos
  refine ⟨min (Finset.univ.inf' hne ρL) (Finset.univ.inf' hne₂ sep),
    lt_min ((Finset.lt_inf'_iff _).2 fun i _ => hρL i) ((Finset.lt_inf'_iff _).2 fun q _ => hsep q),
    Finset.univ.inf' hne εL, (Finset.lt_inf'_iff _).2 fun i _ => hεL i,
    fun ρ hρ hρ₀ w p t ht a κ hκ hp htκ h₁ h₂ h₃ h₄ => ?_⟩
  have hρL' : ∀ i, ρ ≤ ρL i := fun i =>
    hρ₀.trans ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i)))
  have hεL' : ∀ i, Finset.univ.inf' hne εL ≤ εL i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  have ht' : ∀ i, 0 < t i := fun i => by
    cases hi : parent i with
    | none => rw [hroot i hi]; exact ht
    | some m => rw [htκ m i hi]; exact hκ m
  -- the closed discs of the children of one index are disjoint
  have hd : ∀ i, (({j | parent j = Option.some i} : Finset ι) : Set ι).PairwiseDisjoint
      fun j => closedBall (ζ j) ((fun _ => ρ) j) := by
    intro i j hj j' hj' hjj'
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hj'
    have hζjj' : ζ j ≠ ζ j' := fun he => hjj' (hζ i j j' hj hj' he)
    have hle : ρ ≤ dist (ζ j) (ζ j') / 3 := by
      have := hρ₀.trans ((min_le_right _ _).trans (Finset.inf'_le sep (Finset.mem_univ (j, j'))))
      simpa [sep, hζjj'] using this
    exact closedBall_disjoint_closedBall (by
      have := dist_pos.2 hζjj'
      dsimp only
      linarith)
  -- the step for one level at `i`
  have step : ∀ i, _ := fun i => H i (fun _ => ρ / 2) (fun _ => ρ)
    (fun j _ => ⟨(half_pos hρ).le, half_lt_self hρ, hρL' i⟩) (hd i) w (a i) (hκ i) (p i)
    (by have := mul_pos (ht' i) hρ; positivity) (half_lt_self (mul_pos (ht' i) hρ))
    (fun j hj => h₁ i j (by simpa using hj))
    (fun y hy hy' => (h₂ i y hy fun j hj => hy' j (by simpa using hj)).trans_le (hεL' i))
    (fun y hy₁ hy₂ => (h₃ i y hy₁ hy₂).trans_le (hεL' i))
    (fun y hy => (h₄ i y hy).trans_le (hεL' i))
  -- the class of the disc piece at each index is the sum over its descendants
  have key : ∀ i, ∀ (q : ℂ) (r₁ r₂ : ℝ) (c : X)
      (hw : ∀ y : ℂ, r₁ ≤ ‖y - q‖ → ‖y - q‖ ≤ r₂ → (w y, c) ∈ W) (hr : r₁ < r₂)
      (h0 : 0 ≤ (r₁ + r₂) / 2), q = p i → r₁ = t i * ρ / 2 → r₂ = t i * ρ → c = V i ∞ →
      sphericalClass (sphereCutDisc (spherePinch h w q r₁ r₂ c hw) q ((r₁ + r₂) / 2) c h0
        fun _ hy => spherePinch_apply_coe_of_mem_sphere h w hw hr hy) =
        ∑ k with TauCeti.IsAncestor parent i k, sphericalClass (V k) := by
    intro i
    induction i using hwf.induction with
    | _ i IH =>
      intro q r₁ r₂ c hw hr h0 hq hr₁ hr₂ hc
      subst hq hr₁ hr₂ hc
      obtain ⟨_, hwj, hclass⟩ := step i
      rw [hclass, sum_isAncestor_eq_add_sum_sum hwf i fun k => sphericalClass (V k),
        ← Finset.sum_coe_sort _ fun b =>
          ∑ d with TauCeti.IsAncestor parent b d, sphericalClass (V d)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : parent j = Option.some i := (Finset.mem_filter.1 j.property).2
      exact IH j hj _ _ _ _ (hwj j j.property) (mul_lt_mul_of_pos_left (half_lt_self hρ) (hκ i))
        (by linarith [mul_pos (hκ i) (half_pos hρ)]) (hp i j hj).symm
        (by rw [htκ i j hj]; ring) (by rw [htκ i j hj]) (hV i j hj).symm
  obtain ⟨hw, -, -⟩ := step r
  refine ⟨hw, ?_⟩
  rw [key r _ _ _ _ hw (half_lt_self (mul_pos ht hρ)) (by linarith [mul_pos ht hρ]) rfl rfl rfl rfl,
    Finset.filter_true_of_mem fun k _ => ?_]
  -- every index lies below the root
  obtain ⟨r', hr', hr'k⟩ := exists_isAncestor_parent_eq_none hwf k
  rwa [← hroot r' hr']

end SymplecticGeometry

end
