/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainAlong
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainBase
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Level
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.BoxZero

/-!
# The gluing through several boxes: the chain through box `0` near a broken chain that ends at
the critical point of box `0`

Let `P` be the chart through `n + 1` boxes of the induction along a broken trajectory
(`SymplecticGeometry.BoxChainData.IsGluingTower`), `P (0, s, v₀)` the chain broken along that
trajectory, `u₀` the broken trajectory from `p` to `q` that it records, with `p ≠ D.c 1`, and let
the entrance point `e` of `P (0, s, v₀)` into box `0` be `(D.B 0).read (y₀, 0)`. This file treats
the case `q = D.c 1`, which
`BoxChainData.IsGluingTower.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory`
leaves out: the broken trajectory ends at the critical point of box `0` (and then the tower has
one box, since the critical values of its boxes decrease strictly), so the exit point `o` of
`P (0, s, v₀)` lies on or below the level of `q`.

As there, every broken trajectory `u` from `p` to `q` near `u₀` gives a chain through box `0` of
`BoxChainData.paramChains`, here with box parameter `0`, whose entrance point is read in the base
set `S₀` of the tower near `y₀`, whose exit point is `o` itself, and which runs along the orbits
of `u` against the piece of box `0` of `P (0, s, v₀)`
(`SymplecticGeometry.BoxChainData.RunsAlongBrokenTrajectory`).

The proof: `u` ends at `q = D.c 1`, so its point on the level of `e` lies in the stable set of
`D.c 1` (`SymplecticGeometry.eventually_brokenTrajectoryLevelPoint_negGradientFlow_mem_stableSet`),
and so does the point `(D.B 0).read z` of its orbit near `e` that
`BoxChainData.IsGluingTower.eventually_exists_read_mem_orbit_entrance_zero` gives; hence `z` lies
on the stable factor, and `((D.B 0).read z, o)` is a piece of box `0` at parameter `0`. The
clauses of `BoxChainData.RunsAlongBrokenTrajectory` on the exit point hold because `f o ≤ f q`,
with equality only when `o = q`.

## Main results

* `IsGluingTower.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory_of_eq`: near
  `u₀`, a chain through box `0` along the orbits of `u`, when `q = D.c 1`.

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

/-- **Near the broken chain, a chain through box `0` along a broken trajectory that ends at the
critical point of box `0`.** Let the critical points of `f` be isolated, let `P (0, s, v₀)` be the
chain broken along the trajectory of a gluing tower `ht`, whose points on the levels `lv` record a
broken trajectory `u₀` from `p` to `q` (`BoxChainData.IsGluingTower.IsBrokenChainRecord`), and let
`D'` be the data `D` with the fields `ρ₀`, `r`, `T` of the tower. Assume:
* `p ≠ D.c 1`, `q = D.c 1`, and the entrance point `e` of `P (0, s, v₀)` into box `0` is
  `(D.B 0).read (y₀, 0)`;
* the entrance disc of box `0` is `BoxChainData.baseDisc`;
* the velocity of the stable coordinate along the orbit of `e` is nonzero at `e`, `H₀` is a
  complement of its line, and the base set `S₀` of the tower is a neighbourhood of `y₀` in the
  slice `y₀ + H₀`, contained in the closed ball of radius `D.r 0`;
* `0 < D.ρ₀ 0 ≤ D.r 0`, and the points of the box of radius `D.r 0` whose reading lies in the
  stable set of `D.c 1` lie on the stable factor.

Then for all `a, δ > 0`, every neighbourhood `V` of the exit point `o` of `P (0, s, v₀)` from
box `0` and every neighbourhood `N` of `y₀`, every broken trajectory `u` from `p` to `q` near `u₀`
has a chain `c` through box `0` in `D'.paramChains Γ (Icc 0 a) 1` with box parameter `< δ`, whose
entrance point is read in `S₀ ∩ N`, whose exit point lies in `V`, and which runs along the orbits
of `u` against the piece of box `0` of `P (0, s, v₀)` (`BoxChainData.RunsAlongBrokenTrajectory`).
This is the conclusion of
`BoxChainData.IsGluingTower.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory` in
the case that it leaves out. -/
theorem IsGluingTower.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory_of_eq
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hp : p ≠ D.c 1) (hq : q = D.c 1) (he₀ : ((P (0, s, v₀)).2.2 0).1 = (D.B 0).read (y₀, 0))
    (hΓ : Γ 0 = D.baseDisc)
    (hd : deriv (fun t ↦ (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0 ≠
      0)
    {H₀ : Submodule ℝ (D.B 0).stable}
    (hH₀ : IsCompl (ℝ ∙ deriv (fun t ↦
      (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0) H₀)
    (hS₀ : S₀ ∈ 𝓝[{y | y - y₀ ∈ H₀}] y₀) (hS₀r : S₀ ⊆ closedBall 0 (D.r 0))
    (hρ₀ : 0 < D.ρ₀ 0) (hρ₀r : D.ρ₀ 0 ≤ D.r 0)
    (hSt : ∀ y ∈ closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ
        closedBall (0 : (D.B 0).unstable) (D.r 0),
      (D.B 0).read y ∈ (negGradientFlow g hf).stableSet (D.c 1) → y.2 = 0)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) {V : Set M} (hV : V ∈ 𝓝 ((P (0, s, v₀)).2.2 0).2)
    {N : Set (D.B 0).stable} (hN : N ∈ 𝓝 y₀) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      ∃ c : Chains M 1,
        c ∈ ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ (Icc 0 a) 1 ∧
        c.2.1 0 < δ ∧ (D.B 0).readStable (c.2.2 0).1 ∈ S₀ ∩ N ∧ (c.2.2 0).2 ∈ V ∧
        D.RunsAlongBrokenTrajectory
          (((P (0, s, v₀)).1, fun _ ↦ (P (0, s, v₀)).2.1 0, fun _ ↦ (P (0, s, v₀)).2.2 0) :
            Chains M 1) lv p q u c := by
  set φ := negGradientFlow g hf
  have hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y) :=
    fun _ ↦ strictAnti_negGradientFlow g hf
  have hread : MapsTo (D.B 0).addL
      (closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ closedBall (0 : (D.B 0).unstable) (D.r 0))
      (D.B 0).q.target :=
    ht.r_zero ▸ ht.mapsTo_addL (Nat.zero_le n)
  -- The broken chain leaves box `0` at a point read on the unstable factor.
  have hmem0 : ((0 : Fin (n + 1) → ℝ), s, v₀) ∈ (univ.pi fun _ ↦ Icc 0 a₀) ×ˢ
      (S ×ˢ closedBall (0 : (D.B n).unstable)
        (({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).r n)) :=
    ⟨fun _ _ ↦ ⟨le_rfl, ht.isGluingChart.isParamChart.pos.le⟩, hb.s_mem, hb.v₀_mem_closedBall⟩
  have hτP : (P (0, s, v₀)).2.1 = 0 := ht.isGluingChart.isParamChart.snd_fst _ hmem0
  obtain ⟨v₁, hv₁, hP0⟩ := BoxChainData.exists_apply_eq_of_mem_paramChains _
    (ht.isGluingChart.isParamChart.mem_paramChains _ hmem0) (j := 0) (by rw [hτP, Pi.zero_apply])
  have hfe := hb.entrance_zero_mem_Ioo hp
  have hc1 : D.c 1 ∈ criticalPoints 𝓘(ℝ, E) f := hb.c_mem_criticalPoints 0 (Nat.zero_le n)
  -- The exit point `o` lies on or below the level of `q`, and is `q` if it lies on that level.
  set o := ((P (0, s, v₀)).2.2 0).2
  have ho₁ : o = (D.B 0).read (0, v₁) := congrArg Prod.snd hP0
  have hoq : f o ≤ f q := hq ▸ hb.exit_le_c 0
  have ho_eq : f q ≤ f o → o = q := fun hqo ↦ by
    have hfo : f o ∈ Icc (f q) (f p) := ⟨hqo, hoq.trans (hb.le_entrance 0 |>.trans hfe.2.le)⟩
    have h₁ := IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_exit_eq hb 0 hfo
    rwa [Flow.brokenTrajectoryLevelPoint_of_le_apply hf.continuous hstrict
      (Flow.mem_brokenTrajectorySpace.1 hb.mem_brokenTrajectorySpace).2 hoq, eq_comm] at h₁
  -- The broken chain passes through no critical point strictly between `q` and `e`.
  have hnone : ∀ q' ∈ criticalPoints 𝓘(ℝ, E) f, φ.brokenTrajectoryLevelPoint f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) (D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p))
      (f q') = q' → f q' ∉ Ioc (f (D.c 1)) (f ((P (0, s, v₀)).2.2 0).1) := by
    intro q' hq'c hq' hI
    obtain ⟨j, hj, rfl⟩ :=
      IsGluingTower.exists_eq_c_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq
        hb hq'c ⟨hq ▸ hI.1, hI.2.trans_lt hfe.2⟩ hq'
    have hcj : f (D.c (j + 1)) ≤ f (D.c 1) := by
      simpa using hb.strictAnti_c.antitone (Fin.zero_le (⟨j, by omega⟩ : Fin (n + 1)))
    exact hcj.not_gt hI.1
  filter_upwards [ht.eventually_exists_read_mem_orbit_entrance_zero hb hisol hp he₀ hd hH₀ hS₀
      hS₀r hρ₀ hρ₀r univ_mem hN,
    eventually_brokenTrajectoryLevelPoint_negGradientFlow_mem_stableSet g hf hisol hb.dense
      hb.mem_brokenTrajectorySpace hc1 ⟨hb.le_entrance 0, hfe.2.le⟩ hfe.1 hnone,
    IsGluingTower.eventually_brokenTrajectoryLevelPoint_fst_mem_orbit hb hisol hp,
    self_mem_nhdsWithin]
    with u hz hstab hfst hu
  obtain ⟨z, hzK, -, -, hzo, hzS⟩ := hz
  -- The broken trajectory `u` ends at `q = D.c 1`.
  have hLq : ∀ {b : ℝ}, b ≤ f q →
      φ.brokenTrajectoryLevelPoint f p q ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u b = q :=
    fun hbq ↦ Flow.brokenTrajectoryLevelPoint_of_le_apply hf.continuous hstrict
      (Flow.mem_brokenTrajectorySpace.1 hu).2 hbq
  -- The entrance point `(D.B 0).read z` lies in the stable set of `D.c 1`, so `z` lies on the
  -- stable factor.
  have hzs : (D.B 0).read z ∈ φ.stableSet (D.c 1) := by
    obtain ⟨t', ht'⟩ := (Flow.mem_orbit_iff _).1 hzo
    exact ht' ▸ (Flow.apply_mem_stableSet_iff _ t').2 (hstab (hq ▸ hLq le_rfl))
  have hz2 : z.2 = 0 := hSt z hzK hzs
  -- The first point of the chain, and its entrance disc of box `0`, the constant disc `z.1`.
  set x₀ := φ (-T 0) ((D.B 0).read z) with hx₀
  have hx₀e : φ (T 0) x₀ = (D.B 0).read z := Flow.map_apply_map_neg _ _ _
  have hγ : ∀ (τ : Fin 0 → ℝ) (p' : Fin 0 → M × M) (t : ℝ),
      Γ 0 x₀ τ p' t = fun _ ↦ z.1 := by
    intro τ p' t
    rw [hΓ, D.baseDisc_eq_of_negGradientFlow_eq_read (hread hzK) (by rw [← ht.T_zero, hx₀e])]
  refine ⟨(x₀, fun _ ↦ 0, fun _ ↦ ((D.B 0).read z, o)), (mem_pieceChains_succ _).2
      ⟨mem_pieceChains_zero _ _, ⟨le_rfl, ha.le⟩, ?_, by rw [chainEnd_zero]; exact hx₀e.symm⟩,
      hδ, by rwa [(D.B 0).readStable_read (hread hzK)], mem_of_mem_nhds hV,
      ⟨fun hI ↦ ?_, fun _ _ ↦ hzo, fun j hI ↦ ?_, fun j _ _ _ ↦ ?_⟩⟩
  · -- The piece `((D.B 0).read z, o)` of box `0` at parameter `0`.
    dsimp only
    rw [hγ, ht.boxPieces_zero, D.boxPieces_of_nonpos le_rfl]
    refine ⟨v₁, (mem_closedBall_zero_iff.2 ((mem_closedBall_zero_iff.1 hv₁).trans (ht.r_le 0))),
      mem_univ _, Prod.ext ?_ ho₁⟩
    rw [← hz2]
  · -- The first point lies on the orbit of the point of `u` on the level of that of the chain.
    have h1 := hfst hI
    rw [← Flow.orbit_eq_iff] at h1
    rw [h1, ← (Flow.orbit_eq_iff _).2 hzo, hx₀]
    exact (Flow.mem_orbit_iff _).2 ⟨_, rfl⟩
  · -- On the level of `q`, the exit point is `q`, the point of `u` there.
    obtain rfl := Subsingleton.elim j 0
    have hoq' := ho_eq hI.1
    dsimp only
    rw [hLq hoq, hoq']
    exact Flow.mem_orbit_self _ _
  · obtain rfl := Subsingleton.elim j 0
    exact ⟨hzs, hb.exit_mem_unstableSet 0, hq ▸ hLq le_rfl⟩

end BoxChainData

end SymplecticGeometry

end
