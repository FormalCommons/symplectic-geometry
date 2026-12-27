/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.BreakTransition
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transition
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainOrbitLimit

/-!
# The gluing through several boxes: the point of a chain of the ends on an interior level

Let `φ = SymplecticGeometry.negGradientFlow g hf` be the negative gradient flow of `f`, let `ht`
be a tower of charts through `n + 1` boxes (`SymplecticGeometry.BoxChainData.IsGluingTower`) with
exit points `w`, transition times `T` and chart `P`, and let `e` be a chart of the chains of the
ends over it (`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`), so that
`e q = P (Fin.padEnds _ q.1, q.2)`. At a break `j < n` of the tower,
`SymplecticGeometry.BoxChainData.IsGluingTower.exists_flowTransition_level` gives, for every
time `t₁`, a neighbourhood of `w j` on which the exit point `p` from box `j` of every value of `P`
on its cube has a transition `R = flowTransition (-∇f) f t₁ (w j) p` to the level through
`φ t₁ (w j)` from which the transitions to the two sections at the break give back `p` and the
entrance point into box `j + 1`.

This file identifies `R` with the point that `SymplecticGeometry.BoxChainData.chainLevelPoints`
picks on that level for the chain `e q`, when the level is regular and lies strictly between the
values of `f` at the ends of the chains: `R` lies on the orbit of an exit point of `e q`, hence on
the orbits of `e q`, and those orbits meet such a level only once
(`SymplecticGeometry.BoxChainData.IsGluingTower.chainLevelPoints_eq_of_mem_chainOrbits`).

The same argument needs no section when one only asks for the point on the level: near any point
`o`, the transition to a regular level through `φ t₁ o` lands on it
(`SymplecticGeometry.eventually_flowTransition_neg_mgradient_mem_level`). This covers the levels
after the last box, where the chains leave box `n` near the exit point of the broken trajectory and
no box follows; applied to the entrance point into box `0` instead of an exit point, it covers
the levels before box `0` when the start is a maximum.

## Main results

* `SymplecticGeometry.BoxChainData.IsGluingTower.exists_chainLevelPoints_eq_flowTransition`:
  near `w j`, the point of `e q` on the level through `φ t₁ (w j)` lies on that level and is the
  transition of its exit point from box `j` to it, and that exit point and the entrance point of
  `e q` into box `j + 1` are the transitions of this point to the two sections at the break.
* `SymplecticGeometry.BoxChainData.IsGluingTower.`
  `exists_chainLevelPoints_eq_flowTransition_of_orbit_subset`: near any point `o`, the point of
  `e q` on a regular level through `φ t₁ o` is the transition to it of any point of `M`, picked
  from `e q`, whose orbit lies in the orbits of `e q`.
* `SymplecticGeometry.BoxChainData.IsGluingTower.exists_chainLevelPoints_eq_flowTransition_of_exit`
  and `SymplecticGeometry.BoxChainData.IsGluingTower.`
  `exists_chainLevelPoints_eq_flowTransition_of_entrance`: its cases for the exit point of `e q`
  from a box `j` and for its entrance point into box `j`; at a start that is a maximum, the
  second covers the levels before box `0`.
* `SymplecticGeometry.BoxChainData.IsGluingTower.tendsto_chainLevelPoints_of_orbit_subset`: for a
  choice of such a point that is continuous in `q` at `q₀` and equal to `o` there, the point of
  `e q` on the level tends to `φ t₁ o` as `q` tends to `q₀`.
* `SymplecticGeometry.BoxChainData.IsGluingTower.tendsto_chainLevelPoints_of_exit` and
  `SymplecticGeometry.BoxChainData.IsGluingTower.tendsto_chainLevelPoints_of_entrance`: its cases
  for the exit point from and the entrance point into a box `j`, when `e` is continuous.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 3, §1
  (transversal sections and flow boxes).
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Filter Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf} {n : ℕ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a₀ : ℝ}
  {Y : Type u} [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type u}
  [TopologicalSpace X] {A : Set X} {μ' : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ} {bs be : Bool} {k : ℕ} {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ}
  {K : Set (D.B n).unstable}

namespace IsGluingTower

/-- **The point of a chain of the ends on a regular level is the transition of any point whose
orbit the chain runs along.** Let `ht` be a chart of the induction through `n + 1` boxes
(`BoxChainData.IsGluingTower`) with exit points `w`, radii `r`, transition times `T` and chart
`P`, for the data `D'` of `D` with the fields `ρ₀`, `r` and `T`, where the maps `Φ j` of `D`
read the flow in their boxes and the boxes sit at critical points. Let `e` be a chart of the
chains of the ends `D'.brokenEndChains G bs be a K` (`BoxChainData.IsBrokenEndChainsChart`), for
the size `a₀` of the cube, put `xs' = D.c 1` if `bs` and `xs' = xs` otherwise,
`ye' = D.c (n + 1)` if `be` and `ye' = ye` otherwise, and let the level `lv i`, strictly between
`f ye'` and `f xs'`, not be a critical value of `f`.

Let `p` pick for each chain `c` a point whose orbit under `φ` lies in the orbits of `c`
(`BoxChainData.chainOrbits`), let `o` be a point of `M` and `t₁` a time with
`lv i = f (φ t₁ o)`. Then there is a neighbourhood `U` of `o` such that for every `q` with
`p (e q) ∈ U`, the point of `e q` on the level `lv i` (`BoxChainData.chainLevelPoints`) lies on
that level and is `flowTransition (-∇f) f t₁ o (p (e q))`.

The entrance and exit points of a chain into and from any box are such choices of `p`. -/
theorem exists_chainLevelPoints_eq_flowTransition_of_orbit_subset
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    {ι : Type*} {lv : ι → ℝ}
    {i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    (p : Chains M (n + 1) → M) (hp : ∀ c, (negGradientFlow g hf).orbit (p c) ⊆ D.chainOrbits c)
    (o : M) {t₁ : ℝ} (hi : lv i = f (negGradientFlow g hf t₁ o)) :
    ∃ U ∈ 𝓝 o,
      ∀ q, p (e q : Chains M (n + 1)) ∈ U →
        letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
        f (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)) i) = lv i ∧
        D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)) i =
          flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ o (p (e q : Chains M (n + 1))) := by
  -- The level through `φ t₁ o` is regular, so the transition to it lands on it, along the orbit.
  have hz : negGradientFlow g hf t₁ o ∉ criticalPoints 𝓘(ℝ, E) f := fun hz ↦ hlv _ hz hi.symm
  refine ⟨_, eventually_flowTransition_neg_mgradient_mem_level g hf t₁ hz,
    fun q ⟨hfR, hR⟩ ↦ ?_⟩
  -- The transition lies on the orbits of `e q`, on the level `lv i`, so it is the point there.
  rw [chainLevelPoints_eq_of_mem_chainOrbits D ht hΦ hcrit he hlv q (hp _ hR)
    (hfR.trans hi.symm)]
  exact ⟨hfR.trans hi.symm, rfl⟩

/-- **The point of a chain of the ends on a regular level after an exit is the transition of the
exit point.** In the setting of
`BoxChainData.IsGluingTower.exists_chainLevelPoints_eq_flowTransition_of_orbit_subset`, let `j` be
a box of the tower. Then there is a neighbourhood `U` of `o` such that for every `q` whose exit
point `p` from box `j` of `e q` lies in `U`, the point of `e q` on the level `lv i` lies on that
level and is `flowTransition (-∇f) f t₁ o p`.

No section at a break is needed, so this applies after the last box: take `j = Fin.last n`,
`be = false`, `o = (D.B n).read (0, z₀)` the point where the broken trajectory leaves box `n`,
and `t₁ > 0`. -/
theorem exists_chainLevelPoints_eq_flowTransition_of_exit
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    {ι : Type*} {lv : ι → ℝ}
    {i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i) (j : Fin (n + 1)) (o : M) {t₁ : ℝ}
    (hi : lv i = f (negGradientFlow g hf t₁ o)) :
    ∃ U ∈ 𝓝 o,
      ∀ q, ((e q : Chains M (n + 1)).2.2 j).2 ∈ U →
        letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
        f (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)) i) = lv i ∧
        D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)) i =
          flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ o ((e q : Chains M (n + 1)).2.2 j).2 :=
  exists_chainLevelPoints_eq_flowTransition_of_orbit_subset ht hΦ hcrit he hlv
    (fun c ↦ (c.2.2 j).2) (fun c ↦ D.orbit_exit_subset_chainOrbits c j) o hi

/-- **The point of a chain of the ends on an interior level is the transition of its exit point.**
In the setting of
`BoxChainData.IsGluingTower.exists_chainLevelPoints_eq_flowTransition_of_orbit_subset`, let
`j < n`, and let `pr`, `H`, `ℓ` and `hEnt = ℓ ∘ pr ∘ (D.B (j + 1)).readStable` be section data
at the break between box `j` and box `j + 1` with the properties assumed by
`BoxChainData.IsGluingTower.exists_flowTransition_level`, for the cube
`paramCube (Icc 0 a₀) S (r n)`. Let `t₁` be a time with
`lv i = f (φ t₁ (w j))`, and put `z = φ t₁ (w j)`. Then there is a neighbourhood `U` of `w j`
such that for every `q` whose exit point `p` from box `j` of `e q` lies in `U`, the point of
`e q` on the level `lv i` (`BoxChainData.chainLevelPoints`) lies on that level and is
`flowTransition (-∇f) f t₁ (w j) p`; the transition `flowTransition (-∇f) hEx (-t₁) z` to the exit
hypersurface `hEx = hEnt ∘ φ (T (j + 1))` carries it to `p`; and the transition
`flowTransition (-∇f) hEnt (T (j + 1) - t₁) z` to the entrance slice carries it to the entrance
point of `e q` into box `j + 1`. -/
theorem exists_chainLevelPoints_eq_flowTransition
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    {ι : Type*} {lv : ι → ℝ}
    {i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    {j : ℕ} (hj : j < n) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {pr : (D.B (j + 1)).stable → W} {H : Submodule ℝ W} {ℓ : W →L[ℝ] ℝ}
    (hℓH : ∀ y, ℓ (pr ((D.B (j + 1)).readStable y)) = 0 ↔ pr ((D.B (j + 1)).readStable y) ∈ H)
    (hℓ0 : ℓ (pr ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) (w j)))) = 0)
    (hℓ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ (pr ((D.B (j + 1)).readStable y)))
      (negGradientFlow g hf (T (j + 1)) (w j)))
    (hv : deriv (fun s ↦ ℓ (pr ((D.B (j + 1)).readStable
      (negGradientFlow g hf s (negGradientFlow g hf (T (j + 1)) (w j)))))) 0 ≠ 0)
    (hPk : ∀ q ∈ paramCube (Icc 0 a₀) S (r n),
      pr ((D.B (j + 1)).readStable ((P q).2.2 ⟨j + 1, by omega⟩).1) ∈ H)
    {t₁ : ℝ} (hi : lv i = f (negGradientFlow g hf t₁ (w j))) :
    ∃ U ∈ 𝓝 (w j),
      ∀ q, ((e q : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 ∈ U →
        letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
        f (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)) i) = lv i ∧
        D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)) i =
          flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ (w j)
            ((e q : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 ∧
        ((e q : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = flowTransition (-mgradient 𝓘(ℝ, E) f)
            (fun y ↦ ℓ (pr ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) y))))
            (-t₁) (negGradientFlow g hf t₁ (w j))
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i) ∧
        ((e q : Chains M (n + 1)).2.2 ⟨j + 1, by omega⟩).1 = flowTransition
            (-mgradient 𝓘(ℝ, E) f) (fun y ↦ ℓ (pr ((D.B (j + 1)).readStable y))) (T (j + 1) - t₁)
            (negGradientFlow g hf t₁ (w j))
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i) := by
  obtain ⟨U, hU, hUP⟩ := ht.exists_flowTransition_level hj hℓH hℓ0 hℓ hv hPk t₁
  -- The first two clauses are the case of the exit point from box `j`, near `w j`.
  obtain ⟨U', hU', hU'P⟩ :=
    ht.exists_chainLevelPoints_eq_flowTransition_of_exit hΦ hcrit he hlv ⟨j, by omega⟩ (w j) hi
  refine ⟨U ∩ U', inter_mem hU hU', fun q hq ↦ ?_⟩
  obtain ⟨hfR, hR⟩ := hU'P q hq.2
  -- The chain `e q` is the value of `P` at a point of its cube.
  have hPe : (e q : Chains M (n + 1)) = P (Fin.padEnds (Nat.le.intro hk.symm) q.val.1, q.val.2) :=
    (isPadEndsChart_def.1 he.isPadEndsChart q).1
  obtain ⟨hp, hent⟩ := hUP _
    (IsPadEndsChart.mem_cube (D := { D with ρ₀ := ρ₀, r := r, T := T }) he.le_size
        he.subset_closedBall he.isPadEndsChart q) (hPe ▸ hq.1)
  rw [← hPe] at hp hent
  -- The last two clauses are those of the transition, which is the point on the level.
  refine ⟨hfR, hR, ?_, ?_⟩ <;> rw [hR] <;> assumption

/-- **The point of a chain of the ends on a level is the transition of an entrance point to it.**
In the setting of
`BoxChainData.IsGluingTower.exists_chainLevelPoints_eq_flowTransition_of_orbit_subset`, let `j` be
a box of the tower. Then there is a neighbourhood `U` of `o` such that for every `q` whose
entrance point `p` into box `j` of `e q` lies in `U`, the point of `e q` on the level `lv i` lies
on that level and is `flowTransition (-∇f) f t₁ o p`.

At a start that is a maximum (`bs = false`), with `j = 0`, `o` the entrance point
`e₀ = (D.B 0).read (y₀, 0)` of the broken chain into box `0` and `t₁ = -t₀` for a time `t₀ > 0`,
this identifies the point of `e q` on a level before box `0` with the transition of its entrance
point into box `0`. -/
theorem exists_chainLevelPoints_eq_flowTransition_of_entrance
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    {ι : Type*} {lv : ι → ℝ}
    {i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i) (j : Fin (n + 1)) (o : M) {t₁ : ℝ}
    (hi : lv i = f (negGradientFlow g hf t₁ o)) :
    ∃ U ∈ 𝓝 o,
      ∀ q, ((e q : Chains M (n + 1)).2.2 j).1 ∈ U →
        letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
        f (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)) i) = lv i ∧
        D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)) i =
          flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ o ((e q : Chains M (n + 1)).2.2 j).1 :=
  exists_chainLevelPoints_eq_flowTransition_of_orbit_subset ht hΦ hcrit he hlv
    (fun c ↦ (c.2.2 j).1) (fun c ↦ D.orbit_entrance_subset_chainOrbits c j) o hi

/-- **The level points of a chart of the chains of the ends tend to the level point of a limit.**
In the setting of
`BoxChainData.IsGluingTower.exists_chainLevelPoints_eq_flowTransition_of_orbit_subset`, let `p`
pick for each chain a point whose orbit lies in the orbits of the chain, and let `q₀` be a point
at which `q ↦ p (e q)` is continuous and `p (e q₀) = o`. Then the point of `e q` on the level
`lv i` tends to `φ t₁ o` as `q` tends to `q₀`. -/
theorem tendsto_chainLevelPoints_of_orbit_subset
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    {ι : Type*} {lv : ι → ℝ}
    {i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    {p : Chains M (n + 1) → M} (hp : ∀ c, (negGradientFlow g hf).orbit (p c) ⊆ D.chainOrbits c)
    {o : M} {t₁ : ℝ} (hi : lv i = f (negGradientFlow g hf t₁ o))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hpc : ContinuousAt (fun q ↦ p (e q : Chains M (n + 1))) q₀)
    (hq₀ : p (e q₀ : Chains M (n + 1)) = o) :
    Tendsto (fun q ↦ D.chainLevelPoints (e q : Chains M (n + 1)) lv
      (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) i) (𝓝 q₀)
      (𝓝 (negGradientFlow g hf t₁ o)) := by
  obtain ⟨U, hU, hUR⟩ :=
    ht.exists_chainLevelPoints_eq_flowTransition_of_orbit_subset hΦ hcrit he hlv p hp o hi
  -- Near `q₀` the point `p (e q)` lies in `U`, where the level point is its transition.
  have hpU : ∀ᶠ q in 𝓝 q₀, p (e q : Chains M (n + 1)) ∈ U := hpc.preimage_mem_nhds (hq₀ ▸ hU)
  exact ((tendsto_flowTransition_neg_mgradient g hf f rfl).comp (hq₀ ▸ hpc.tendsto)).congr'
    (hpU.mono fun q hq ↦ (hUR q hq).2.symm)

/-- **The level points of a chart of the chains of the ends near a point, against an exit
point.** In the setting of
`BoxChainData.IsGluingTower.exists_chainLevelPoints_eq_flowTransition_of_exit`, let `e` be
continuous, and let `q₀` be a point at which the chain `e q₀` leaves box `j` at `o`. Then the
point of `e q` on the level `lv i` tends to `φ t₁ o` as `q` tends to `q₀`.

At a break `j < n` take `o = w j`; after the last box take `j = Fin.last n`. -/
theorem tendsto_chainLevelPoints_of_exit
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) {ι : Type*} {lv : ι → ℝ}
    {i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i) {j : Fin (n + 1)} {o : M} {t₁ : ℝ}
    (hi : lv i = f (negGradientFlow g hf t₁ o))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀ : ((e q₀ : Chains M (n + 1)).2.2 j).2 = o) :
    Tendsto (fun q ↦ D.chainLevelPoints (e q : Chains M (n + 1)) lv
      (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) i) (𝓝 q₀)
      (𝓝 (negGradientFlow g hf t₁ o)) :=
  ht.tendsto_chainLevelPoints_of_orbit_subset hΦ hcrit he hlv
    (fun c ↦ D.orbit_exit_subset_chainOrbits c j) hi
    (Chains.continuous_exit hec.subtypeVal j).continuousAt hq₀

/-- **The level points of a chart of the chains of the ends near a point, against an entrance
point.** In the setting of
`BoxChainData.IsGluingTower.exists_chainLevelPoints_eq_flowTransition_of_entrance`, let `e` be
continuous, and let `q₀` be a point at which the chain `e q₀` enters box `j` at `o`. Then the
point of `e q` on the level `lv i` tends to `φ t₁ o` as `q` tends to `q₀`.

Before box `0` take `j = 0` and `t₁ = -t₀`. -/
theorem tendsto_chainLevelPoints_of_entrance
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) {ι : Type*} {lv : ι → ℝ}
    {i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i) {j : Fin (n + 1)} {o : M} {t₁ : ℝ}
    (hi : lv i = f (negGradientFlow g hf t₁ o))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀ : ((e q₀ : Chains M (n + 1)).2.2 j).1 = o) :
    Tendsto (fun q ↦ D.chainLevelPoints (e q : Chains M (n + 1)) lv
      (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) i) (𝓝 q₀)
      (𝓝 (negGradientFlow g hf t₁ o)) :=
  ht.tendsto_chainLevelPoints_of_orbit_subset hΦ hcrit he hlv
    (fun c ↦ D.orbit_entrance_subset_chainOrbits c j) hi
    (Chains.continuous_entrance hec.subtypeVal j).continuousAt hq₀

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
