/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientMorseSmale
import Mathlib.Geometry.Manifold.Metrizable
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov
import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike.Flow

/-!
# Breaking and sequential compactness of negative gradient trajectories

Let `M` be a compact boundaryless manifold, `g` any smooth Riemannian metric on `M` and `f` a `C²`
function, with its negative gradient flow `SymplecticGeometry.negGradientFlow g hf`. This file
shows that trajectories of this flow converge, up to time shifts and a subsequence, to broken
trajectories. No adaptedness of `g` to Morse charts and no Morse–Smale condition is assumed: the
critical points at which trajectories break are assumed isolated (for sequential compactness, `f`
has finitely many critical points).

The function `f` is a strict Lyapunov function of the flow: it never increases along the orbits
(`SymplecticGeometry.antitone_negGradientFlow`), and an orbit along which it is constant is a rest
point (`SymplecticGeometry.negGradientFlow_apply_eq_self_of_forall_apply_eq`), whose rest points
are the critical points of `f`. Each theorem here is then the case of the negative gradient flow
of the corresponding statement in `SymplecticGeometry/Dynamics/Flow/StrictLyapunov.lean`, which
holds for any flow with a strict Lyapunov function on a compact metrizable space; `M` is
metrizable by `Manifold.metrizableSpace`.

## Main declarations

* `SymplecticGeometry.mem_criticalPoints_of_forall_apply_negGradientFlow_eq`: a point along whose
  orbit `f` is constant is critical.
* `SymplecticGeometry.exists_mem_stableSet_negGradientFlow_of_forall_mem` and
  `SymplecticGeometry.exists_mem_unstableSet_negGradientFlow_of_forall_mem`: a trajectory trapped,
  in forward (respectively backward) time, in a closed set with finitely many critical points
  converges to one of them.
* `SymplecticGeometry.lt_of_mem_unstableSet_inter_stableSet_negGradientFlow`: along a trajectory
  between two distinct points, `f` drops strictly.
* `SymplecticGeometry.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet_negGradientFlow` and
  its time reversal
  `SymplecticGeometry.exists_tendsto_mem_stableSet_of_tendsto_mem_unstableSet_negGradientFlow`:
  a sequence converging into the stable set of an isolated critical point `x` from outside it has
  orbit points, at times tending to `+∞`, converging to a point of the unstable set of `x` other
  than `x`, and dually.
* `SymplecticGeometry.exists_subseq_tendsto_broken_negGradientFlow`: when `f` has finitely many
  critical points (for instance a Morse function, `TauCeti.IsMorse.finite_criticalPoints`), every
  sequence of points on trajectories from `p` to `r` converges, after a subsequence and ordered
  time shifts, to a broken trajectory from `p` to `r` along critical points of strictly decreasing
  value of `f`.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3
  (compactness of spaces of trajectories).
-/

public section

open Bundle Filter Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-! ### `f` is a strict Lyapunov function of the negative gradient flow -/

/-- **A point along whose orbit `f` is constant is critical**, since `-∇f` is gradient-like for
`-f` (`SymplecticGeometry.isGradientLike_mgradient`). -/
theorem mem_criticalPoints_of_forall_apply_negGradientFlow_eq (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {y : M} (hy : ∀ t, f (negGradientFlow g hf t y) = f y) : y ∈ criticalPoints 𝓘(ℝ, E) f := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hX : IsGradientLike (-f) (-mgradient 𝓘(ℝ, E) f) :=
    (funext fun _ ↦ mgradient_neg : mgradient 𝓘(ℝ, E) (-f) = -mgradient 𝓘(ℝ, E) f) ▸
      isGradientLike_mgradient g (-f)
  rw [← criticalPoints_neg]
  exact hX.mem_criticalPoints_of_forall_flow_apply_eq (isMIntegralCurve_negGradientFlow g hf y)
    (hf.neg.mdifferentiableAt (by norm_num)) fun t ↦ by simp only [Pi.neg_apply, hy t]

/-- **An orbit along which `f` is constant is a rest point** of the negative gradient flow. -/
theorem negGradientFlow_apply_eq_self_of_forall_apply_eq (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {y : M} (hy : ∀ t, f (negGradientFlow g hf t y) = f y) (t : ℝ) :
    negGradientFlow g hf t y = y :=
  negGradientFlow_eq_self g hf (mem_criticalPoints_of_forall_apply_negGradientFlow_eq g hf hy) t

/-- The rest points of the negative gradient flow are critical points of `f`. -/
theorem mem_criticalPoints_of_forall_negGradientFlow_apply_eq_self (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {y : M} (hy : ∀ t, negGradientFlow g hf t y = y) : y ∈ criticalPoints 𝓘(ℝ, E) f :=
  mem_criticalPoints_of_forall_apply_negGradientFlow_eq g hf fun t ↦ by rw [hy t]

/-! ### Trapped trajectories and the strict decrease of `f` -/

/-- **A trapped forward trajectory converges to a critical point.** If the forward orbit of `w`
under the negative gradient flow stays in a closed set `K` containing only finitely many critical
points of `f`, it converges to one of them. -/
theorem exists_mem_stableSet_negGradientFlow_of_forall_mem (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {K : Set M} (hK : IsClosed K) (hfin : (criticalPoints 𝓘(ℝ, E) f ∩ K).Finite) {w : M}
    (hw : ∀ t, 0 ≤ t → negGradientFlow g hf t w ∈ K) :
    ∃ p ∈ criticalPoints 𝓘(ℝ, E) f ∩ K, w ∈ (negGradientFlow g hf).stableSet p :=
  Flow.exists_mem_stableSet_of_forall_mem_of_antitone hf.continuous
    (antitone_negGradientFlow g hf w)
    (fun _ ↦ negGradientFlow_apply_eq_self_of_forall_apply_eq g hf)
    hK hfin (fun _ hx hfix ↦
      ⟨mem_criticalPoints_of_forall_negGradientFlow_apply_eq_self g hf hfix, hx⟩)
    hw

/-- **A trapped backward trajectory converges to a critical point.** If the backward orbit of `w`
under the negative gradient flow stays in a closed set `K` containing only finitely many critical
points of `f`, it converges in backward time to one of them. -/
theorem exists_mem_unstableSet_negGradientFlow_of_forall_mem (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {K : Set M} (hK : IsClosed K) (hfin : (criticalPoints 𝓘(ℝ, E) f ∩ K).Finite) {w : M}
    (hw : ∀ t, t ≤ 0 → negGradientFlow g hf t w ∈ K) :
    ∃ p ∈ criticalPoints 𝓘(ℝ, E) f ∩ K, w ∈ (negGradientFlow g hf).unstableSet p :=
  Flow.exists_mem_unstableSet_of_forall_mem_of_antitone hf.continuous
    (antitone_negGradientFlow g hf w)
    (fun _ ↦ negGradientFlow_apply_eq_self_of_forall_apply_eq g hf)
    hK hfin (fun _ hx hfix ↦
      ⟨mem_criticalPoints_of_forall_negGradientFlow_apply_eq_self g hf hfix, hx⟩)
    hw

/-- **A trajectory from a point back to itself is constant.** If the orbit of `y` converges to the
same point `x` in backward and in forward time, then `y = x`. -/
theorem eq_of_mem_unstableSet_inter_stableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x y : M}
    (hy : y ∈ (negGradientFlow g hf).unstableSet x ∩ (negGradientFlow g hf).stableSet x) :
    y = x :=
  Flow.eq_of_mem_unstableSet_inter_stableSet_of_antitone hf.continuous.continuousAt
    (antitone_negGradientFlow g hf) (fun _ ↦ negGradientFlow_apply_eq_self_of_forall_apply_eq g hf)
    hy

/-- **The function drops strictly along a trajectory between distinct points.** If the orbit of
`y` converges to `a` in backward time and to `b ≠ a` in forward time, then `f b < f a`. -/
theorem lt_of_mem_unstableSet_inter_stableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {a b y : M} (hab : a ≠ b)
    (hy : y ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) :
    f b < f a :=
  Flow.lt_of_mem_unstableSet_inter_stableSet_of_antitone hab hf.continuous.continuousAt
    hf.continuous.continuousAt (antitone_negGradientFlow g hf)
    (fun _ ↦ negGradientFlow_apply_eq_self_of_forall_apply_eq g hf) hy

/-! ### Breaking at an isolated critical point -/

/-- **Sequences converging into a stable set break at its critical point.** Let `x` be an
isolated critical point of `f` (the critical points of a Morse function all are), and `u` a
sequence converging to a point `y` of the stable set of `x` for the negative gradient flow, with
infinitely many terms off that stable set. Then along indices `n k → ∞` and times `t k → +∞` the
points of the orbits of the `u (n k)` at times `t k` converge to a point of the unstable set of
`x` other than `x`. -/
theorem exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x : M}
    (hx : ∀ᶠ y in 𝓝 x, y ∈ criticalPoints 𝓘(ℝ, E) f → y = x) {y : M}
    (hy : y ∈ (negGradientFlow g hf).stableSet x) {u : ℕ → M} (hu : Tendsto u atTop (𝓝 y))
    (hux : ∃ᶠ n in atTop, u n ∉ (negGradientFlow g hf).stableSet x) :
    ∃ z ∈ (negGradientFlow g hf).unstableSet x, z ≠ x ∧ ∃ (n : ℕ → ℕ) (t : ℕ → ℝ),
      Tendsto n atTop atTop ∧ Tendsto t atTop atTop ∧
        Tendsto (fun k ↦ negGradientFlow g hf (t k) (u (n k))) atTop (𝓝 z) :=
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  Flow.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet_of_antitone hf.continuous
    (antitone_negGradientFlow g hf) (fun _ ↦ negGradientFlow_apply_eq_self_of_forall_apply_eq g hf)
    (hx.mono fun _ hy hfix ↦
      hy (mem_criticalPoints_of_forall_negGradientFlow_apply_eq_self g hf hfix))
    hy hu hux

/-- **Sequences converging into an unstable set break at its critical point.** The time reversal
of `SymplecticGeometry.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet_negGradientFlow`:
if `u` converges to a point of the unstable set of an isolated critical point `x`, with infinitely
many terms off it, then along indices `n k → ∞` and times `t k → -∞` the points of the orbits of
the `u (n k)` at times `t k` converge to a point of the stable set of `x` other than `x`. -/
theorem exists_tendsto_mem_stableSet_of_tendsto_mem_unstableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x : M}
    (hx : ∀ᶠ y in 𝓝 x, y ∈ criticalPoints 𝓘(ℝ, E) f → y = x) {y : M}
    (hy : y ∈ (negGradientFlow g hf).unstableSet x) {u : ℕ → M} (hu : Tendsto u atTop (𝓝 y))
    (hux : ∃ᶠ n in atTop, u n ∉ (negGradientFlow g hf).unstableSet x) :
    ∃ z ∈ (negGradientFlow g hf).stableSet x, z ≠ x ∧ ∃ (n : ℕ → ℕ) (t : ℕ → ℝ),
      Tendsto n atTop atTop ∧ Tendsto t atTop atBot ∧
        Tendsto (fun k ↦ negGradientFlow g hf (t k) (u (n k))) atTop (𝓝 z) :=
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  Flow.exists_tendsto_mem_stableSet_of_tendsto_mem_unstableSet_of_antitone hf.continuous
    (antitone_negGradientFlow g hf) (fun _ ↦ negGradientFlow_apply_eq_self_of_forall_apply_eq g hf)
    (hx.mono fun _ hy hfix ↦
      hy (mem_criticalPoints_of_forall_negGradientFlow_apply_eq_self g hf hfix))
    hy hu hux

/-! ### Sequential compactness -/

/-- **Forward broken limits.** Let `f` have finitely many critical points, and let `v` be a
sequence of points of the stable set of `r` for the negative gradient flow, converging to a point
`y` of the stable set of `b`. Then a subsequence of `v` converges, after time shifts tending to
`+∞`, to a trajectory broken along a chain of critical points `b = x 0, x 1, …, x k = r` with
strictly decreasing values of `f`. The component from `x i` to `x (i + 1)` passes through `z i`,
the limit of the points of the orbits of the subsequence at the times `s i`, and `s i' - s i`
tends to `+∞` whenever `i < i'`. -/
theorem exists_subseq_tendsto_broken_of_tendsto_mem_stableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hfin : (criticalPoints 𝓘(ℝ, E) f).Finite) {b r y : M}
    (hy : y ∈ (negGradientFlow g hf).stableSet b) {v : ℕ → M} (hv : Tendsto v atTop (𝓝 y))
    (hvr : ∀ j, v j ∈ (negGradientFlow g hf).stableSet r) :
    ∃ (k : ℕ) (x : Fin (k + 1) → M) (z : Fin k → M) (s : Fin k → ℕ → ℝ) (n : ℕ → ℕ),
      StrictMono n ∧ x 0 = b ∧ x (Fin.last k) = r ∧
      (∀ i, x i ∈ criticalPoints 𝓘(ℝ, E) f) ∧ StrictAnti (fun i ↦ f (x i)) ∧
      (∀ i, z i ∈ (negGradientFlow g hf).unstableSet (x i.castSucc) ∩
        (negGradientFlow g hf).stableSet (x i.succ)) ∧
      (∀ i, Tendsto (s i) atTop atTop) ∧
      (∀ i i', i < i' → Tendsto (fun j ↦ s i' j - s i j) atTop atTop) ∧
      ∀ i, Tendsto (fun j ↦ negGradientFlow g hf (s i j) (v (n j))) atTop (𝓝 (z i)) := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  obtain ⟨k, x, z, s, n, hn, hx0, hxk, hxc, h⟩ :=
    Flow.exists_subseq_tendsto_broken_of_tendsto_mem_stableSet_of_antitone hf.continuous
      (antitone_negGradientFlow g hf)
      (fun _ ↦ negGradientFlow_apply_eq_self_of_forall_apply_eq g hf)
      (hfin.subset fun _ ↦ mem_criticalPoints_of_forall_negGradientFlow_apply_eq_self g hf)
      hy hv hvr
  exact ⟨k, x, z, s, n, hn, hx0, hxk,
    fun i ↦ mem_criticalPoints_of_forall_negGradientFlow_apply_eq_self g hf (hxc i), h⟩

/-- **Sequential compactness of negative gradient trajectories, with broken limits.** Let `f` have
finitely many critical points (for instance, a Morse function on the compact manifold `M`), and
`u` a sequence of points on trajectories of the negative gradient flow from `p` to `r`, for any
metric `g`. Then a subsequence of `u` converges, after time shifts, to a trajectory broken along a
chain of critical points `p = x 0, x 1, …, x k = r` with strictly decreasing values of `f`. The
component from `x i` to `x (i + 1)` passes through `z i`, the limit of the points of the orbits of
the subsequence at the times `s i`, and `s i' - s i` tends to `+∞` whenever `i < i'`.

Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_subseq_tendsto_broken` proves this
for an adapted Morse–Smale pseudo-gradient, with the Morse index strictly decreasing along the
chain; here neither adaptedness nor the Morse–Smale condition is assumed, and the chain is ordered
by the values of `f`. -/
theorem exists_subseq_tendsto_broken_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hfin : (criticalPoints 𝓘(ℝ, E) f).Finite) {p r : M} {u : ℕ → M}
    (hu : ∀ j, u j ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r) :
    ∃ (k : ℕ) (x : Fin (k + 1) → M) (z : Fin k → M) (s : Fin k → ℕ → ℝ) (n : ℕ → ℕ),
      StrictMono n ∧ x 0 = p ∧ x (Fin.last k) = r ∧
      (∀ i, x i ∈ criticalPoints 𝓘(ℝ, E) f) ∧ StrictAnti (fun i ↦ f (x i)) ∧
      (∀ i, z i ∈ (negGradientFlow g hf).unstableSet (x i.castSucc) ∩
        (negGradientFlow g hf).stableSet (x i.succ)) ∧
      (∀ i i', i < i' → Tendsto (fun j ↦ s i' j - s i j) atTop atTop) ∧
      ∀ i, Tendsto (fun j ↦ negGradientFlow g hf (s i j) (u (n j))) atTop (𝓝 (z i)) := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  obtain ⟨k, x, z, s, n, hn, hx0, hxk, hxc, h⟩ :=
    Flow.exists_subseq_tendsto_broken_of_antitone hf.continuous (antitone_negGradientFlow g hf)
      (fun _ ↦ negGradientFlow_apply_eq_self_of_forall_apply_eq g hf)
      (hfin.subset fun _ ↦ mem_criticalPoints_of_forall_negGradientFlow_apply_eq_self g hf) hu
  exact ⟨k, x, z, s, n, hn, hx0, hxk,
    fun i ↦ mem_criticalPoints_of_forall_negGradientFlow_apply_eq_self g hf (hxc i), h⟩

end SymplecticGeometry

end
