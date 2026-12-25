/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainAlong
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainBase
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Piece
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory

/-!
# The gluing through several boxes: the chain through box `0` near a broken chain that starts at
the critical point of box `0`

Let `P` be the chart through `n + 1` boxes of the induction along a broken trajectory
(`SymplecticGeometry.BoxChainData.IsGluingTower`), `P (0, s, v₀)` the chain broken along that
trajectory, and `u₀` the broken trajectory from `p` to `q` that it records. This file treats the
case `p = D.c 1`, which
`BoxChainData.IsGluingTower.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory`
leaves out: the broken trajectory starts at the critical point of box `0`. The case
`q = D.c 1`, where it ends there, is in `BoxZero/End.lean`.

Every broken trajectory `u` from `p` to `q` near `u₀` then gives a chain through box `0` of
`BoxChainData.paramChains`, with box parameter `0`, which runs along the orbits of `u` against
the piece of box `0` of `P (0, s, v₀)`
(`SymplecticGeometry.BoxChainData.RunsAlongBrokenTrajectory`).

The proof: the first point and the entrance point of `P (0, s, v₀)` lie at levels at
least `f p`, so the conditions on them are met by the chain with box parameter `0` that enters
box `0` at `(D.B 0).read (y₀, 0)`. Its exit point is the point of `u` on the level of the exit
point of `P (0, s, v₀)`, which lies in the unstable set of `D.c 1`, moved along its orbit to a
point that box `0` reads on its unstable factor
(`BoxChainData.eventually_exists_read_zero_eq_negGradientFlow_mem`).

## Main results

* `BoxChainData.IsGluingTower.eventually_exists_read_zero_mem_orbit_exit_zero`: when
  `p = D.c 1`, near `u₀`, a point of the unstable factor of box `0` near the exit point of
  `P (0, s, v₀)`, in the unstable set of `D.c 1` and on the orbit of the point of `u` on its level.
* `IsGluingTower.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory_of_start_eq_c`:
  when `p = D.c 1`, near `u₀`, a chain through box `0` with box parameter `0` along the orbits
  of `u`.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf} {n : ℕ}

open Filter Metric Topology

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a₀ : ℝ} {Y : Type _}
  [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type _}
  [TopologicalSpace X] {A : Set X} {m : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ} {ι : Type*} {lv : ι → ℝ}
  {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable} {s : Y}
  {v₀ : (D.B n).unstable} {p q : M}

/-- **Near the broken chain, a broken trajectory from the critical point of box `0` leaves the box
on its unstable factor.** Let the critical points of `f` be isolated, and let `P (0, s, v₀)` be
the chain broken along the trajectory of a gluing tower, whose points on the levels `lv` record a
broken trajectory `u₀` from `p = D.c 1` to `q`
(`BoxChainData.IsGluingTower.IsBrokenChainRecord`). Let `D.Φ` read the flow in the boxes
(`BoxChainData.ReadsFlow`), `0 < D.r 0`, and let the points of the box of radius `D.r 0` whose
reading lies in the unstable set of `D.c 1` lie on the unstable factor.

Then for every neighbourhood `V` of the exit point `o` of `P (0, s, v₀)` from box `0`, every
broken trajectory `u` from `p` to `q` near `u₀` has a point `(D.B 0).read (0, w)`, `‖w‖ ≤ D.r 0`,
in `V` and in the unstable set of `D.c 1`, which lies on the orbit of the point of `u` on the
level of `o` when that level lies in `[f q, f p]`. -/
theorem IsGluingTower.eventually_exists_read_zero_mem_orbit_exit_zero
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hp : p = D.c 1) (hΦ : D.ReadsFlow) (hr : 0 < D.r 0)
    (hUn : ∀ y ∈ closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ
        closedBall (0 : (D.B 0).unstable) (D.r 0),
      (D.B 0).read y ∈ (negGradientFlow g hf).unstableSet (D.c 1) → y.1 = 0)
    {V : Set M} (hV : V ∈ 𝓝 ((P (0, s, v₀)).2.2 0).2) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      ∃ w ∈ closedBall (0 : (D.B 0).unstable) (D.r 0), (D.B 0).read (0, w) ∈ V ∧
        (D.B 0).read (0, w) ∈ (negGradientFlow g hf).unstableSet (D.c 1) ∧
        (f ((P (0, s, v₀)).2.2 0).2 ∈ Icc (f q) (f p) →
          (D.B 0).read (0, w) ∈ (negGradientFlow g hf).orbit
            ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 0).2))) := by
  subst hp
  set φ := negGradientFlow g hf
  have hread : MapsTo (D.B 0).addL
      (closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ closedBall (0 : (D.B 0).unstable) (D.r 0))
      (D.B 0).q.target :=
    ht.r_zero ▸ ht.mapsTo_addL (Nat.zero_le n)
  have hcrit : D.c 1 ∈ criticalPoints 𝓘(ℝ, E) f := hb.c_mem_criticalPoints 0 (Nat.zero_le n)
  -- The broken chain leaves box `0` at a point `(D.B 0).read (0, v₁)` of the unstable factor, so
  -- the points of the unstable set of `D.c 1` near it have a point on their orbit read on the
  -- unstable factor in `V`. The type states the box index as `0 : ℕ` rather than the
  -- `↑(0 : Fin (n + 1))` of `exists_exit_eq_read`, so that `rw [← ho]` below finds it.
  obtain ⟨v₁, hv₁, ho⟩ : ∃ v₁ ∈ closedBall (0 : (D.B 0).unstable) (r 0),
      ((P (0, s, v₀)).2.2 0).2 = (D.B 0).read (0, v₁) := hb.exists_exit_eq_read 0
  have hexit := D.eventually_exists_read_zero_eq_negGradientFlow_mem hΦ hr le_rfl
    (ht.r_zero ▸ ht.isBoxFlow (Nat.zero_le n)) hread hUn
    ((mem_closedBall_zero_iff.1 hv₁).trans (ht.r_le 0)) (ho ▸ hV)
  rw [← ho] at hexit
  have hL : ∀ u, φ.brokenTrajectoryLevelPoint f (D.c 1) q
      ((lv ⁻¹' Ioo (f q) (f (D.c 1))).domRestrict lv) u (f (D.c 1)) = D.c 1 :=
    fun _ ↦ Flow.brokenTrajectoryLevelPoint_of_apply_le le_rfl
  by_cases hnq : 0 < n ∨ q ≠ D.c 1
  · -- The point of `u` on the level of the exit point comes from `D.c 1` and tends to the exit
    -- point, so a point of its orbit is read on the unstable factor.
    obtain ⟨hqo, hoc⟩ := hb.exit_zero_mem_Ioo hnq
    have hoI : f ((P (0, s, v₀)).2.2 0).2 ∈ Icc (f q) (f (D.c 1)) := ⟨hqo.le, hoc.le⟩
    have hz : ((P (0, s, v₀)).2.2 0).2 ∈ φ.orbit ((D.B 0).read (y₀, 0)) ∨
        (∃ j < n, ((P (0, s, v₀)).2.2 0).2 ∈ φ.orbit (x j)) ∨
        ((P (0, s, v₀)).2.2 0).2 ∈ φ.orbit ((D.B n).read (0, v₀)) ∨
        ∃ j ≤ n, D.c (j + 1) = ((P (0, s, v₀)).2.2 0).2 := by
      rcases hb.exit_zero_mem_orbit with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
    have htend :=
      IsGluingTower.tendsto_brokenTrajectoryLevelPoint_chainLevelPoints hb hisol hz hoI
    have hunst := eventually_brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet g hf hisol
      hb.dense hb.mem_brokenTrajectorySpace hcrit hoI hoc fun q' hq'c hq' hfq' ↦ by
        obtain ⟨j, hj, rfl⟩ :=
          IsGluingTower.exists_eq_c_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq hb hq'c
            ⟨hqo.trans_le hfq'.1, hfq'.2⟩ hq'
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact lt_irrefl _ hfq'.2
        · exact (hb.c_lt_exit_zero hj hj0).not_ge hfq'.1
    filter_upwards [hunst, htend.eventually hexit] with u hu hR
    obtain ⟨t, w, hw, hweq, hwV⟩ := hR (hu (hL u))
    exact ⟨w, hw, hwV, hweq ▸ Flow.isInvariant_unstableSet _ _ t (hu (hL u)),
      fun _ ↦ hweq ▸ (Flow.mem_orbit_iff _).2 ⟨t, rfl⟩⟩
  · -- A chain through box `0` alone that ends at `D.c 1 = q`: the exit level lies in
    -- `[f q, f p]` only if the exit point is `D.c 1`.
    push Not at hnq
    obtain ⟨-, rfl⟩ := hnq
    obtain ⟨t, w, hw, hweq, hwV⟩ := mem_of_mem_nhds hexit (hb.exit_mem_unstableSet 0)
    refine Eventually.of_forall fun u ↦ ⟨w, hw, hwV,
      hweq ▸ Flow.isInvariant_unstableSet _ _ t (hb.exit_mem_unstableSet 0), fun hoI ↦ ?_⟩
    have hoe : ((P (0, s, v₀)).2.2 0).2 = D.c 1 :=
      eq_of_mem_unstableSet_of_le_negGradientFlow g hf (hb.exit_mem_unstableSet 0) hoI.1
    rw [hweq, hoe, negGradientFlow_eq_self g hf hcrit, hL u]
    exact Flow.mem_orbit_self _ _

/-- **Near the broken chain, a chain through box `0` along a broken trajectory that starts at the
critical point of box `0`.** Let the critical points of `f` be isolated, let `P (0, s, v₀)` be the
chain broken along the trajectory of a gluing tower `ht`, whose points on the levels `lv` record a
broken trajectory `u₀` from `p` to `q` (`BoxChainData.IsGluingTower.IsBrokenChainRecord`), and
let `D'` be the data `D` with the fields `ρ₀`, `r`, `T` of the tower. Assume:
* `p = D.c 1`, so that the broken trajectory starts at the critical point of box `0`, and the
  entrance disc of box `0` is `BoxChainData.baseDisc`, with `‖y₀‖ ≤ D.r 0`;
* `D.Φ` reads the flow in the boxes (`BoxChainData.ReadsFlow`), `0 < D.r 0`, and the points of
  the box of radius `D.r 0` whose reading lies in the unstable set of `D.c 1` lie on the unstable
  factor.

Then for all `a ≥ 0` and every neighbourhood `V` of the exit point `o` of `P (0, s, v₀)` from
box `0`, every broken trajectory `u` from `p` to `q` near `u₀` has a chain `c` through box `0` in
`D'.paramChains Γ (Icc 0 a) 1` with box parameter `0`, whose entrance point is
`(D.B 0).read (y₀, 0)`, whose exit point lies in `V` and in the unstable set of `D.c 1`, and
which runs along the orbits of `u` against the piece of box `0` of `P (0, s, v₀)`
(`BoxChainData.RunsAlongBrokenTrajectory`). The entrance point of `P (0, s, v₀)` need not be
`(D.B 0).read (y₀, 0)`: it lies on its orbit, at a level at least `f p`. -/
theorem IsGluingTower.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory_of_start_eq_c
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hp : p = D.c 1) (hΓ : Γ 0 = D.baseDisc) (hy₀ : ‖y₀‖ ≤ D.r 0) (hΦ : D.ReadsFlow)
    (hr : 0 < D.r 0)
    (hUn : ∀ y ∈ closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ
        closedBall (0 : (D.B 0).unstable) (D.r 0),
      (D.B 0).read y ∈ (negGradientFlow g hf).unstableSet (D.c 1) → y.1 = 0)
    {a : ℝ} (ha : 0 ≤ a) {V : Set M} (hV : V ∈ 𝓝 ((P (0, s, v₀)).2.2 0).2) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      ∃ c : Chains M 1,
        c ∈ ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ (Icc 0 a) 1 ∧
        c.2.1 0 = 0 ∧ (c.2.2 0).1 = (D.B 0).read (y₀, 0) ∧ (c.2.2 0).2 ∈ V ∧
        (c.2.2 0).2 ∈ (negGradientFlow g hf).unstableSet (D.c 1) ∧
        D.RunsAlongBrokenTrajectory
          (((P (0, s, v₀)).1, fun _ ↦ (P (0, s, v₀)).2.1 0, fun _ ↦ (P (0, s, v₀)).2.2 0) :
            Chains M 1) lv p q u c := by
  filter_upwards [ht.eventually_exists_read_zero_mem_orbit_exit_zero hb hisol hp hΦ hr hUn hV]
    with u ⟨w, hw, hwV, hwU, hwo⟩
  subst hp
  set φ := negGradientFlow g hf
  set z := (D.B 0).read (y₀, 0)
  have hread : MapsTo (D.B 0).addL
      (closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ closedBall (0 : (D.B 0).unstable) (D.r 0))
      (D.B 0).q.target :=
    ht.r_zero ▸ ht.mapsTo_addL (Nat.zero_le n)
  have hzK : (y₀, (0 : (D.B 0).unstable)) ∈
      closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ closedBall (0 : (D.B 0).unstable) (D.r 0) :=
    ⟨mem_closedBall_zero_iff.2 hy₀, mem_closedBall_self hr.le⟩
  -- A point of the orbit of `z` at a level at most `f (D.c 1)` is `D.c 1`, and so is the point
  -- of `u` on its level: then the orbit of `z` is that of the point of `u`.
  have horb : ∀ y ∈ φ.orbit z, f y ≤ f (D.c 1) →
      φ.orbit z = φ.orbit (φ.brokenTrajectoryLevelPoint f (D.c 1) q
        ((lv ⁻¹' Ioo (f q) (f (D.c 1))).domRestrict lv) u (f y)) := by
    intro y hy hle
    obtain ⟨t, rfl⟩ := (Flow.mem_orbit_iff _).1 hy
    have hyc := eq_of_mem_stableSet_of_le_negGradientFlow g hf
      (Flow.isInvariant_stableSet _ _ t hb.read_mem_stableSet) hle
    rw [hyc, Flow.brokenTrajectoryLevelPoint_of_apply_le le_rfl, ← hyc, Flow.orbit_eq_iff]
    exact (Flow.mem_orbit_iff _).2 ⟨-t, Flow.map_neg_apply_map _ _ _⟩
  -- The chain with first point `x₀`, whose entrance disc of box `0` is the constant disc `y₀`.
  set x₀ := φ (-T 0) z with hx₀
  have hpiece : (z, (D.B 0).read (0, w)) ∈ D.boxPieces 0 (fun _ ↦ y₀) univ 0 := by
    rw [D.boxPieces_of_nonpos le_rfl]
    exact ⟨w, hw, mem_univ _, rfl⟩
  refine ⟨(x₀, fun _ ↦ 0, fun _ ↦ (z, (D.B 0).read (0, w))),
      BoxChainData.mem_paramChains_one_of_eq_baseDisc
        ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf)
        (hΓ.trans (D.baseDisc_eq_of_T_eq ht.T_zero).symm) (hread hzK) (I := Icc 0 a) ⟨le_rfl, ha⟩
        ((ht.boxPieces_zero _ _ _).symm ▸ hpiece),
      rfl, rfl, hwV, hwU,
      ⟨fun hI ↦ ?_, fun _ hI ↦ ?_, fun _ hI ↦ hwo hI, fun j _ _ _ ↦ ?_⟩⟩
  · -- The first point of `P (0, s, v₀)` lies on the orbit of `z`, at a level at least `f p`.
    rw [← horb _ hb.fst_mem_orbit hI.2, hx₀]
    exact (Flow.mem_orbit_iff _).2 ⟨_, rfl⟩
  · -- So does its entrance point into box `0`.
    rw [← horb _ hb.entrance_zero_mem_orbit hI.2]
    exact Flow.mem_orbit_self _ _
  · obtain rfl := Subsingleton.elim j 0
    exact ⟨hb.read_mem_stableSet, hwU, Flow.brokenTrajectoryLevelPoint_of_apply_le le_rfl⟩

end BoxChainData

end SymplecticGeometry

end
