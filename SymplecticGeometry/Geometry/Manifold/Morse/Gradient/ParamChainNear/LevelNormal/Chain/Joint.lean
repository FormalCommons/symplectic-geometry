/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.BoundaryData
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelPoint
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.End
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.Chain.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.Chain.First
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.Chain.Free
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.Chain.Last
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.BoxEstimate

/-!
# The gluing through several boxes: the normal coordinates at the levels by the box estimate

Let `φ = SymplecticGeometry.negGradientFlow g hf` be the negative gradient flow of `f`, let `ht`
be a tower of charts through `n + 1` boxes (`SymplecticGeometry.BoxChainData.IsGluingTower`) with
exit points `w` and transition times `T`, and let `e` be a continuous chart of the chains of the
ends over it (`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`), with a point
`q₀ = (0, w₀)` of its cube whose chain leaves box `j` at `w j` for every break `j < n`.

At a break `j < n`, let `z = φ t₁ (w j)` lie on a regular level, let `R q` be the point of `e q`
on that level, and let `N` be the normal coordinates
`SymplecticGeometry.NegGradientBoxChart.levelNormalCoord` of the level at `z`. This file compares
two chains `e q` and `e q'` with the same box parameters: the normal coordinates of `R q` and
`R q'`, read in the extended chart at `z`, differ by at most `θ (F j + F (j + 1))`, where `F m` is
the sum of the distances of the stable readings of the entrance points and of the unstable
readings of the exit points of box `m` of the two chains, once the box parameters are small and
the other parameters are near `w₀`.

Near `q₀`, the normal coordinates at `R q` are the stable reading of the exit point of `e q` from
box `j`, the unstable reading of its entrance point into box `j + 1`, and `0`
(`BoxChainData.IsGluingTower.exists_forall_levelNormalCoord_chainLevelPoints_eq`).
The equal-time boundary estimate box by box
(`BoxChainData.IsGluingTower.exists_norm_readUnstable_sub_add_norm_readStable_sub_le`)
bounds the difference of the first readings by `θ F j`, and that of the second by
`θ F (j + 1)`. The bound on the box parameters and the neighbourhood of `w₀` are the smallest and
the intersection over the finitely many boxes, as in the proof of
`IsGluingTower.exists_forall_norm_readUnstable_exit_sub_le_and_readStable_entrance_sub_le`.

The same holds at the two end levels, a level before box `0` and a level after box `n`, with
the normal coordinates `SymplecticGeometry.NegGradientBoxChart.firstLevelNormalCoord` and
`SymplecticGeometry.NegGradientBoxChart.lastLevelNormalCoord` of the level. There only one box
takes part: near `q₀` the normal coordinates are the unstable reading of the entrance point into
box `0` and `0`
(`BoxChainData.IsGluingTower.exists_forall_firstLevelNormalCoord_chainLevelPoints_eq`), or the
stable reading of the exit point from box `n` and `0`
(`BoxChainData.IsGluingTower.exists_forall_lastLevelNormalCoord_chainLevelPoints_eq`), and the
box estimate at that one box bounds their difference by `θ F 0` or `θ F n`.

The last theorem puts these together over all levels: the breaks, the level before box `0`
exactly when `bs = false`, and the level after box `n` exactly when `be = false`. For every
`ε > 0`, once the box parameters are small and the other parameters near `w₀`, the normal
coordinates at every level differ by at most `ε c` for every `c` that bounds the distances of the
points of the two chains on all levels. Its proof runs through each box: the readings of the
entrance and exit points that the box estimate bounds vanish at a box whose parameter is fixed
(`IsGluingTower.readUnstable_entrance_eq_zero_and_readStable_exit_eq_zero_of_notMem_Ico`),
and at a box with a free parameter they are at most `θ` times the other two readings, which the
points on the levels next to the box bound by `L c`
(`IsGluingTower.exists_forall_norm_readUnstable_exit_sub_le_and_readStable_entrance_sub_le`,
`BoxChainData.IsGluingTower.exists_forall_norm_readStable_entrance_zero_sub_le` and
`BoxChainData.IsGluingTower.exists_forall_norm_readUnstable_exit_last_sub_le`). Every box with a
free parameter has a level on each side, since `bs = false` when box `0` has one and `be = false`
when box `n` has one. So `θ = ε / (2 L + 1)` gives the bound. The box estimate is assumed for
every `θ > 0`, because `θ` is chosen after `L`. All norms in it are those of `g`.

## Main results

* `BoxChainData.IsGluingTower.exists_forall_norm_levelNormalCoord_sub_le`: the bound above, at
  every break.
* `BoxChainData.IsGluingTower.exists_forall_norm_firstLevelNormalCoord_sub_le`: the bound at a
  level before box `0`, by `θ F 0`.
* `BoxChainData.IsGluingTower.exists_forall_norm_lastLevelNormalCoord_sub_le`: the bound at a
  level after box `n`, by `θ F n`.
* `BoxChainData.IsGluingTower.exists_forall_norm_levelNormalCoords_sub_le`: the normal
  coordinates at all levels, bounded by `ε` times a bound of the distances on all levels.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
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

/-- **The normal coordinates at the breaks, bounded by the box estimate.** Let `ht`, `D`, a
continuous chart `e` of the chains of the ends, and at every break `j < n` the section data
`pr j`, `H j`, `ℓ j`, the time `t j` and the regular level `lv (i j)` through
`z j = φ (t j) (w j)` be as in
`BoxChainData.IsGluingTower.exists_forall_levelNormalCoord_chainLevelPoints_eq`, with
`hEnt j = ℓ j ∘ pr j ∘ (D.B (j + 1)).readStable` and `hEx j = hEnt j ∘ φ (T (j + 1))`, and let
`q₀ = (0, w₀)` be a point of the cube of `e` with box parameters `0` whose chain leaves box `j`
at `w j` for every `j < n`. Let moreover the tower have the entrance disc `Γ 0 = D.baseDisc` over
a base set `S₀` in the closed ball of radius `D.r 0`, let `θ > 0`, and let every box `m ≤ n`
whose box parameter is free (`bs.toNat ≤ m < bs.toNat + k`) satisfy the equal-time boundary
estimate with factor `θ` at the radius `r m`
(`NegGradientBoxChart.HasEqualTimeEstimate`), as in
`BoxChainData.IsGluingTower.exists_norm_readUnstable_sub_add_norm_readStable_sub_le`.

Then there are `a₁ > 0` and a neighbourhood `N` of `w₀` such that for all points `q = (τ, w')`
and `q' = (τ, w'')` of the cube of `e` with the same box parameters `τ ∈ [0, a₁] ^ k` and with
`w', w'' ∈ N`, and every break `j < n`, with `R q` and `R q'` the points of `e q` and `e q'` on
the level `lv (i j)`, the normal coordinates
`(D.B j).levelNormalCoord (D.B (j + 1)) (hEx j) (hEnt j) (t j) (T (j + 1) - t j) (z j) (lv (i j))`
at the points of `R q` and `R q'` in the extended chart at `z j` differ by at most
`θ (F j + F (j + 1))`. Here `F m` is
`‖readStable pₘ - readStable pₘ'‖ + ‖readUnstable oₘ - readUnstable oₘ'‖` in the box chart
`D.B m`, for the entrance and exit points `(pₘ, oₘ)` and `(pₘ', oₘ')` of box `m` of `e q` and
`e q'`.

All norms, those of the hypotheses on the tower and on the boxes as well as those of the
conclusion, are the ones that the given `RiemannianBundle` instance puts on the tangent spaces;
the normal coordinates themselves take the gradient in `g`. At the instance
`⟨g.toRiemannianMetric⟩` the norms of the conclusion are those of `g`, as in
`IsGluingTower.exists_forall_norm_readUnstable_exit_sub_le_and_readStable_entrance_sub_le`. -/
theorem exists_forall_norm_levelNormalCoord_sub_le
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΓ : Γ 0 = D.baseDisc)
    (hS₀ : S₀ ⊆ closedBall 0 (D.r 0)) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) {ι : Type*} {lv : ι → ℝ}
    {i : ℕ → lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ j < n, ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv (i j))
    {W : ℕ → Type*} [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)]
    {pr : ∀ j, (D.B (j + 1)).stable → W j} {H : ∀ j, Submodule ℝ (W j)}
    {ℓ : ∀ j, W j →L[ℝ] ℝ}
    (hℓH : ∀ j < n, ∀ y,
      ℓ j (pr j ((D.B (j + 1)).readStable y)) = 0 ↔ pr j ((D.B (j + 1)).readStable y) ∈ H j)
    (hℓ0 : ∀ j < n,
      ℓ j (pr j ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) (w j)))) = 0)
    (hℓ : ∀ j < n, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ j (pr j ((D.B (j + 1)).readStable y)))
      (negGradientFlow g hf (T (j + 1)) (w j)))
    (hv : ∀ j < n, deriv (fun s ↦ ℓ j (pr j ((D.B (j + 1)).readStable
      (negGradientFlow g hf s (negGradientFlow g hf (T (j + 1)) (w j)))))) 0 ≠ 0)
    (hPk : ∀ j (hj : j < n), ∀ q ∈ paramCube (Icc 0 a₀) S (r n),
      pr j ((D.B (j + 1)).readStable ((P q).2.2 ⟨j + 1, by omega⟩).1) ∈ H j)
    {t : ℕ → ℝ} (hi : ∀ j < n, lv (i j) = f (negGradientFlow g hf (t j) (w j)))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0)
    (hq₀ : ∀ j (hj : j < n), ((e q₀ : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = w j)
    {θ : ℝ} (hθ : 0 < θ)
    (hest : ∀ m : Fin (n + 1), (m : ℕ) ∈ Ico bs.toNat (bs.toNat + k) →
      ∃ T₁ : ℝ, (D.B m).HasEqualTimeEstimate (r m) θ T₁) :
    ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 =
          (q' : (Fin k → ℝ) × Y × (D.B n).unstable).1 →
        (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
        (q' : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N → ∀ j (hj : j < n),
      ‖(D.B j).levelNormalCoord (D.B (j + 1))
          (fun y ↦ ℓ j (pr j ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) y))))
          (fun y ↦ ℓ j (pr j ((D.B (j + 1)).readStable y))) (t j) (T (j + 1) - t j)
          (negGradientFlow g hf (t j) (w j)) (lv (i j))
          (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) (i j))) -
        (D.B j).levelNormalCoord (D.B (j + 1))
          (fun y ↦ ℓ j (pr j ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) y))))
          (fun y ↦ ℓ j (pr j ((D.B (j + 1)).readStable y))) (t j) (T (j + 1) - t j)
          (negGradientFlow g hf (t j) (w j)) (lv (i j))
          (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
            (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) (i j)))‖ ≤
        θ * ((‖(D.B j).readStable ((e q : Chains M (n + 1)).2.2 ⟨j, by omega⟩).1 -
              (D.B j).readStable ((e q' : Chains M (n + 1)).2.2 ⟨j, by omega⟩).1‖ +
            ‖(D.B j).readUnstable ((e q : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 -
              (D.B j).readUnstable ((e q' : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2‖) +
          (‖(D.B (j + 1)).readStable ((e q : Chains M (n + 1)).2.2 ⟨j + 1, by omega⟩).1 -
              (D.B (j + 1)).readStable ((e q' : Chains M (n + 1)).2.2 ⟨j + 1, by omega⟩).1‖ +
            ‖(D.B (j + 1)).readUnstable ((e q : Chains M (n + 1)).2.2 ⟨j + 1, by omega⟩).2 -
              (D.B (j + 1)).readUnstable
                ((e q' : Chains M (n + 1)).2.2 ⟨j + 1, by omega⟩).2‖)) := by
  -- Near `q₀`, the normal coordinates at every break are readings of exit and entrance points.
  obtain ⟨a₂, ha₂, N₂, hN₂, hchain⟩ := ht.exists_forall_levelNormalCoord_chainLevelPoints_eq hΦ
    hcrit he hec hlv hℓH hℓ0 hℓ hv hPk hi hq₀τ hq₀
  -- The box estimate at every box, each with its own bound and neighbourhood.
  choose b hb U hU hbU using fun m : Fin (n + 1) ↦
    ht.exists_norm_readUnstable_sub_add_norm_readStable_sub_le hΓ hS₀ hΦ he
      (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2 m hθ (hest m)
  set b₀ := Finset.univ.inf' Finset.univ_nonempty b
  have hb₀ : 0 < b₀ := (Finset.lt_inf'_iff _).2 fun m _ ↦ hb m
  refine ⟨min a₂ b₀, lt_min ha₂ hb₀, N₂ ∩ ⋂ m, U m, inter_mem hN₂ (iInter_mem.2 hU),
    fun q q' hqq' hqτ hqN hq'N j hj ↦ ?_⟩
  -- The box parameters of `q` and `q'` lie in `[0, b m]` for every box `m`.
  have hτ : ∀ m, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 ∈ univ.pi fun _ ↦ Icc 0 (b m) :=
    fun m l _ ↦ ⟨(q.property.1 l (mem_univ l)).1, ((hqτ l).trans (min_le_right _ _)).trans
      (Finset.inf'_le _ (Finset.mem_univ m))⟩
  have hq'τ : ∀ l, (q' : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₂ :=
    fun l ↦ hqq' ▸ (hqτ l).trans (min_le_left _ _)
  obtain ⟨-, -, hNq⟩ := hchain q (fun l ↦ (hqτ l).trans (min_le_left _ _)) hqN.1 j hj
  obtain ⟨-, -, hNq'⟩ := hchain q' hq'τ hq'N.1 j hj
  rw [hNq, hNq']
  -- The two box estimates, at box `j` and at box `j + 1`.
  have h₁ := hbU ⟨j, by omega⟩ q q' hqq' (hτ _) (mem_iInter.1 hqN.2 _) (mem_iInter.1 hq'N.2 _)
  have h₂ := hbU ⟨j + 1, by omega⟩ q q' hqq' (hτ _) (mem_iInter.1 hqN.2 _)
    (mem_iInter.1 hq'N.2 _)
  have hex : ‖(D.B j).readStable ((e q : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 -
      (D.B j).readStable ((e q' : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2‖ ≤
      θ * (‖(D.B j).readStable ((e q : Chains M (n + 1)).2.2 ⟨j, by omega⟩).1 -
          (D.B j).readStable ((e q' : Chains M (n + 1)).2.2 ⟨j, by omega⟩).1‖ +
        ‖(D.B j).readUnstable ((e q : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 -
          (D.B j).readUnstable ((e q' : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2‖) :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans h₁
  have hent : ‖(D.B (j + 1)).readUnstable ((e q : Chains M (n + 1)).2.2 ⟨j + 1, by omega⟩).1 -
      (D.B (j + 1)).readUnstable ((e q' : Chains M (n + 1)).2.2 ⟨j + 1, by omega⟩).1‖ ≤
      θ * (‖(D.B (j + 1)).readStable ((e q : Chains M (n + 1)).2.2 ⟨j + 1, by omega⟩).1 -
          (D.B (j + 1)).readStable ((e q' : Chains M (n + 1)).2.2 ⟨j + 1, by omega⟩).1‖ +
        ‖(D.B (j + 1)).readUnstable ((e q : Chains M (n + 1)).2.2 ⟨j + 1, by omega⟩).2 -
          (D.B (j + 1)).readUnstable ((e q' : Chains M (n + 1)).2.2 ⟨j + 1, by omega⟩).2‖) :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans h₂
  -- The normal coordinates differ in their first two components only.
  rw [Prod.mk_sub_mk, Prod.mk_sub_mk, sub_zero, Prod.norm_def, Prod.norm_def, norm_zero, mul_add]
  refine max_le (max_le (hex.trans (le_add_of_nonneg_right ?_))
    (hent.trans (le_add_of_nonneg_left ?_))) (add_nonneg ?_ ?_) <;> positivity

/-- **The normal coordinates at a level before box `0`, bounded by the box estimate.** Let `ht`,
`D`, a continuous chart `e` of the chains of the ends, the regular level `lv i`, the point `o`,
the section `σ`, the time `t₀` and `z₀ = φ (-t₀) o` be as in
`BoxChainData.IsGluingTower.exists_forall_firstLevelNormalCoord_chainLevelPoints_eq`, with
`q₀ = (0, w₀)` a point of the cube of `e` with box parameters `0` whose chain enters box `0` at
`o`. Let moreover the tower have the entrance disc `Γ 0 = D.baseDisc` over a base set `S₀` in the
closed ball of radius `D.r 0`, let `θ > 0`, and, if the box parameter of box `0` is free
(`bs.toNat ≤ 0 < bs.toNat + k`), let box `0` satisfy the equal-time boundary estimate with factor
`θ` at the radius `r 0` (`NegGradientBoxChart.HasEqualTimeEstimate`), as in
`BoxChainData.IsGluingTower.exists_norm_readUnstable_sub_add_norm_readStable_sub_le`.

Then there are `a₁ > 0` and a neighbourhood `N` of `w₀` such that for all points `q = (τ, w')`
and `q' = (τ, w'')` of the cube of `e` with the same box parameters `τ ∈ [0, a₁] ^ k` and with
`w', w'' ∈ N`, with `R q` and `R q'` the points of `e q` and `e q'` on the level `lv i`, the
normal coordinates `(D.B 0).firstLevelNormalCoord σ t₀ z₀ (lv i)` at the points of `R q` and
`R q'` in the extended chart at `z₀` differ by at most `θ F 0`. Here `F 0` is
`‖readStable p - readStable p'‖ + ‖readUnstable u - readUnstable u'‖` in the box chart `D.B 0`,
for the entrance and exit points `(p, u)` and `(p', u')` of box `0` of `e q` and `e q'`.

All norms, those of the hypotheses on the tower and on box `0` as well as those of the
conclusion, are the ones that the given `RiemannianBundle` instance puts on the tangent spaces,
as in `BoxChainData.IsGluingTower.exists_forall_norm_levelNormalCoord_sub_le`; the normal
coordinates themselves take the gradient in `g`. -/
theorem exists_forall_norm_firstLevelNormalCoord_sub_le
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΓ : Γ 0 = D.baseDisc)
    (hS₀ : S₀ ⊆ closedBall 0 (D.r 0)) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) {ι : Type*} {lv : ι → ℝ}
    {i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i) {σ : M → ℝ} {o : M}
    (hσ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σ o)
    (hσv : deriv (fun s ↦ σ (negGradientFlow g hf s o)) 0 ≠ 0)
    {t₀ : ℝ} (hi : lv i = f (negGradientFlow g hf (-t₀) o))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0)
    (hq₀ : ((e q₀ : Chains M (n + 1)).2.2 0).1 = o)
    (hpσ : ∀ᶠ q in 𝓝 q₀, σ ((e q : Chains M (n + 1)).2.2 0).1 = σ o) {θ : ℝ} (hθ : 0 < θ)
    (hest : 0 ∈ Ico bs.toNat (bs.toNat + k) →
      ∃ T₁ : ℝ, (D.B 0).HasEqualTimeEstimate (r 0) θ T₁) :
    ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 =
          (q' : (Fin k → ℝ) × Y × (D.B n).unstable).1 →
        (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
        (q' : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
      ‖(D.B 0).firstLevelNormalCoord σ t₀ (negGradientFlow g hf (-t₀) o) (lv i)
          (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-t₀) o)
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i)) -
        (D.B 0).firstLevelNormalCoord σ t₀ (negGradientFlow g hf (-t₀) o) (lv i)
          (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-t₀) o)
            (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i))‖ ≤
        θ * (‖(D.B 0).readStable ((e q : Chains M (n + 1)).2.2 0).1 -
              (D.B 0).readStable ((e q' : Chains M (n + 1)).2.2 0).1‖ +
            ‖(D.B 0).readUnstable ((e q : Chains M (n + 1)).2.2 0).2 -
              (D.B 0).readUnstable ((e q' : Chains M (n + 1)).2.2 0).2‖) := by
  -- Near `q₀`, the normal coordinates are the unstable reading of the entrance point and `0`.
  obtain ⟨a₂, ha₂, N₂, hN₂, hchain⟩ := ht.exists_forall_firstLevelNormalCoord_chainLevelPoints_eq
    hΦ hcrit he hec hlv hσ hσv hi hq₀τ hq₀ hpσ
  -- The box estimate at box `0`.
  obtain ⟨b, hb, U, hU, hbU⟩ := ht.exists_norm_readUnstable_sub_add_norm_readStable_sub_le hΓ
    hS₀ hΦ he (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2 0 hθ hest
  refine ⟨min a₂ b, lt_min ha₂ hb, N₂ ∩ U, inter_mem hN₂ hU, fun q q' hqq' hqτ hqN hq'N ↦ ?_⟩
  obtain ⟨-, hNq⟩ := hchain q (fun l ↦ (hqτ l).trans (min_le_left _ _)) hqN.1
  obtain ⟨-, hNq'⟩ := hchain q' (fun l ↦ hqq' ▸ (hqτ l).trans (min_le_left _ _)) hq'N.1
  -- The normal coordinates differ in their first component only.
  rw [hNq, hNq', Prod.mk_sub_mk, sub_zero, Prod.norm_def, norm_zero]
  refine max_le ((le_add_of_nonneg_right (norm_nonneg _)).trans (hbU q q' hqq'
    (fun l _ ↦ ⟨(q.property.1 l (mem_univ l)).1, (hqτ l).trans (min_le_right _ _)⟩)
    hqN.2 hq'N.2)) ?_
  positivity

/-- **The normal coordinates at a level after box `n`, bounded by the box estimate.** Let `ht`,
`D`, a continuous chart `e` of the chains of the ends, the regular level `lv i`, the point `o`,
the section `σ`, the time `t₁` and `z₁ = φ t₁ o` be as in
`BoxChainData.IsGluingTower.exists_forall_lastLevelNormalCoord_chainLevelPoints_eq`, with
`q₀ = (0, w₀)` a point of the cube of `e` with box parameters `0` whose chain leaves box `n` at
`o`. Let moreover the tower have the entrance disc `Γ 0 = D.baseDisc` over a base set `S₀` in the
closed ball of radius `D.r 0`, let `θ > 0`, and, if the box parameter of box `n` is free
(`bs.toNat ≤ n < bs.toNat + k`), let box `n` satisfy the equal-time boundary estimate with factor
`θ` at the radius `r n` (`NegGradientBoxChart.HasEqualTimeEstimate`), as in
`BoxChainData.IsGluingTower.exists_norm_readUnstable_sub_add_norm_readStable_sub_le`.

Then there are `a₁ > 0` and a neighbourhood `N` of `w₀` such that for all points `q = (τ, w')`
and `q' = (τ, w'')` of the cube of `e` with the same box parameters `τ ∈ [0, a₁] ^ k` and with
`w', w'' ∈ N`, with `R q` and `R q'` the points of `e q` and `e q'` on the level `lv i`, the
normal coordinates `(D.B n).lastLevelNormalCoord σ t₁ z₁ (lv i)` at the points of `R q` and
`R q'` in the extended chart at `z₁` differ by at most `θ F n`. Here `F n` is
`‖readStable p - readStable p'‖ + ‖readUnstable u - readUnstable u'‖` in the box chart `D.B n`,
for the entrance and exit points `(p, u)` and `(p', u')` of box `n` of `e q` and `e q'`.

All norms, those of the hypotheses on the tower and on box `n` as well as those of the
conclusion, are the ones that the given `RiemannianBundle` instance puts on the tangent spaces,
as in `BoxChainData.IsGluingTower.exists_forall_norm_levelNormalCoord_sub_le`; the normal
coordinates themselves take the gradient in `g`. -/
theorem exists_forall_norm_lastLevelNormalCoord_sub_le
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΓ : Γ 0 = D.baseDisc)
    (hS₀ : S₀ ⊆ closedBall 0 (D.r 0)) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) {ι : Type*} {lv : ι → ℝ}
    {i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i) {σ : M → ℝ} {o : M}
    (hσ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σ o)
    (hσv : deriv (fun s ↦ σ (negGradientFlow g hf s o)) 0 ≠ 0)
    {t₁ : ℝ} (hi : lv i = f (negGradientFlow g hf t₁ o))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0)
    (hq₀ : ((e q₀ : Chains M (n + 1)).2.2 (Fin.last n)).2 = o)
    (hpσ : ∀ᶠ q in 𝓝 q₀, σ ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 = σ o)
    {θ : ℝ} (hθ : 0 < θ)
    (hest : n ∈ Ico bs.toNat (bs.toNat + k) →
      ∃ T₁ : ℝ, (D.B n).HasEqualTimeEstimate (r n) θ T₁) :
    ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 =
          (q' : (Fin k → ℝ) × Y × (D.B n).unstable).1 →
        (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
        (q' : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
      ‖(D.B n).lastLevelNormalCoord σ t₁ (negGradientFlow g hf t₁ o) (lv i)
          (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ o)
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i)) -
        (D.B n).lastLevelNormalCoord σ t₁ (negGradientFlow g hf t₁ o) (lv i)
          (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ o)
            (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i))‖ ≤
        θ * (‖(D.B n).readStable ((e q : Chains M (n + 1)).2.2 (Fin.last n)).1 -
              (D.B n).readStable ((e q' : Chains M (n + 1)).2.2 (Fin.last n)).1‖ +
            ‖(D.B n).readUnstable ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 -
              (D.B n).readUnstable ((e q' : Chains M (n + 1)).2.2 (Fin.last n)).2‖) := by
  -- Near `q₀`, the normal coordinates are the stable reading of the exit point and `0`.
  obtain ⟨a₂, ha₂, N₂, hN₂, hchain⟩ := ht.exists_forall_lastLevelNormalCoord_chainLevelPoints_eq
    hΦ hcrit he hec hlv hσ hσv hi hq₀τ hq₀ hpσ
  -- The box estimate at box `n`.
  obtain ⟨b, hb, U, hU, hbU⟩ := ht.exists_norm_readUnstable_sub_add_norm_readStable_sub_le hΓ
    hS₀ hΦ he (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2 (Fin.last n) hθ hest
  refine ⟨min a₂ b, lt_min ha₂ hb, N₂ ∩ U, inter_mem hN₂ hU, fun q q' hqq' hqτ hqN hq'N ↦ ?_⟩
  obtain ⟨-, hNq⟩ := hchain q (fun l ↦ (hqτ l).trans (min_le_left _ _)) hqN.1
  obtain ⟨-, hNq'⟩ := hchain q' (fun l ↦ hqq' ▸ (hqτ l).trans (min_le_left _ _)) hq'N.1
  -- The normal coordinates differ in their first component only.
  rw [hNq, hNq', Prod.mk_sub_mk, sub_zero, Prod.norm_def, norm_zero]
  refine max_le ((le_add_of_nonneg_left (norm_nonneg _)).trans (hbU q q' hqq'
    (fun l _ ↦ ⟨(q.property.1 l (mem_univ l)).1, (hqτ l).trans (min_le_right _ _)⟩)
    hqN.2 hq'N.2)) ?_
  positivity
/-- A step of `BoxChainData.IsGluingTower.exists_forall_norm_levelNormalCoords_sub_le`: in its
setting, the free coordinates of every box with a free parameter, the stable reading of the
entrance point and the unstable reading of the exit point, vary by at most `L c` between two
chains whose points on all levels are at distance at most `c`. -/
private theorem exists_forall_norm_readStable_entrance_sub_le_and_readUnstable_exit_sub_le
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀)
    (hg : ‹RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} (hb : ht.IsBrokenChain y₀ s v₀) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) {ι : Type*} {lv : ι → ℝ}
    {i : ℕ → lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ j < n, ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv (i j))
    {W : ℕ → Type*} [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)]
    {pr : ∀ j, (D.B (j + 1)).stable → W j} {H : ∀ j, Submodule ℝ (W j)}
    {ℓ : ∀ j, W j →L[ℝ] ℝ}
    (hℓH : ∀ j < n, ∀ y,
      ℓ j (pr j ((D.B (j + 1)).readStable y)) = 0 ↔ pr j ((D.B (j + 1)).readStable y) ∈ H j)
    (hℓ0 : ∀ j < n,
      ℓ j (pr j ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) (w j)))) = 0)
    (hℓ : ∀ j < n, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ j (pr j ((D.B (j + 1)).readStable y)))
      (negGradientFlow g hf (T (j + 1)) (w j)))
    (hv : ∀ j < n, deriv (fun s ↦ ℓ j (pr j ((D.B (j + 1)).readStable
      (negGradientFlow g hf s (negGradientFlow g hf (T (j + 1)) (w j)))))) 0 ≠ 0)
    (hPk : ∀ j (hj : j < n), ∀ q ∈ paramCube (Icc 0 a₀) S (r n),
      pr j ((D.B (j + 1)).readStable ((P q).2.2 ⟨j + 1, by omega⟩).1) ∈ H j)
    {t : ℕ → ℝ} (hi : ∀ j < n, lv (i j) = f (negGradientFlow g hf (t j) (w j)))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0)
    (hq₀ : ∀ j (hj : j < n), ((e q₀ : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = w j)
    {iₛ : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    {yₛ : (D.B 0).stable} {σₛ : M → ℝ} {tₛ : ℝ}
    (hfirst : bs = false → (∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv iₛ) ∧ ‖yₛ‖ ≤ r 0 ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σₛ ((D.B 0).read (yₛ, 0)) ∧
      deriv (fun s ↦ σₛ (negGradientFlow g hf s ((D.B 0).read (yₛ, 0)))) 0 ≠ 0 ∧
      lv iₛ = f (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0))) ∧
      ((e q₀ : Chains M (n + 1)).2.2 0).1 = (D.B 0).read (yₛ, 0) ∧
      ∀ᶠ q in 𝓝 q₀, σₛ ((e q : Chains M (n + 1)).2.2 0).1 = σₛ ((D.B 0).read (yₛ, 0)))
    {iₑ : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    {zₑ : (D.B n).unstable} {σₑ : M → ℝ} {tₑ : ℝ}
    (hlast : be = false → (∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv iₑ) ∧ ‖zₑ‖ ≤ r n ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σₑ ((D.B n).read (0, zₑ)) ∧
      deriv (fun s ↦ σₑ (negGradientFlow g hf s ((D.B n).read (0, zₑ)))) 0 ≠ 0 ∧
      lv iₑ = f (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ))) ∧
      ((e q₀ : Chains M (n + 1)).2.2 (Fin.last n)).2 = (D.B n).read (0, zₑ) ∧
      ∀ᶠ q in 𝓝 q₀,
        σₑ ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 = σₑ ((D.B n).read (0, zₑ))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
        (∀ l, (q' : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q' : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N → ∀ c : ℝ,
        (∀ j < n,
          ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
              (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) (i j)) -
            extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
              (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) (i j))‖ ≤ c) →
        (bs = false →
          ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))
              (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) iₛ) -
            extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))
              (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) iₛ)‖ ≤ c) →
        (be = false →
          ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))
              (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) iₑ) -
            extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))
              (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) iₑ)‖ ≤ c) →
        ∀ m : Fin (n + 1), (m : ℕ) ∈ Ico bs.toNat (bs.toNat + k) →
          ‖(D.B m).readStable ((e q : Chains M (n + 1)).2.2 m).1 -
              (D.B m).readStable ((e q' : Chains M (n + 1)).2.2 m).1‖ ≤ L * c ∧
          ‖(D.B m).readUnstable ((e q : Chains M (n + 1)).2.2 m).2 -
              (D.B m).readUnstable ((e q' : Chains M (n + 1)).2.2 m).2‖ ≤ L * c := by
  subst hg
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The free box coordinates at the breaks and, where these levels exist, at the end levels.
  obtain ⟨L₁, hL₁, a₂, ha₂, N₂, hN₂, hfree⟩ :=
    ht.exists_forall_norm_readUnstable_exit_sub_le_and_readStable_entrance_sub_le hΦ hcrit hb he
      hec hlv hℓH hℓ0 hℓ hv hPk hi hq₀τ hq₀
  choose Lₛ hLₛ aₛ haₛ Nₛ hNₛ hfreeₛ using fun hbs : bs = false ↦
    ht.exists_forall_norm_readStable_entrance_zero_sub_le hΦ hcrit he hec (hfirst hbs).1
      (hfirst hbs).2.1 (hfirst hbs).2.2.1 (hfirst hbs).2.2.2.1 (hfirst hbs).2.2.2.2.1 hq₀τ
      (hfirst hbs).2.2.2.2.2.1 (hfirst hbs).2.2.2.2.2.2
  choose Lₑ hLₑ aₑ haₑ Nₑ hNₑ hfreeₑ using fun hbe : be = false ↦
    ht.exists_forall_norm_readUnstable_exit_last_sub_le hΦ hcrit he hec (hlast hbe).1
      (hlast hbe).2.1 (hlast hbe).2.2.1 (hlast hbe).2.2.2.1 (hlast hbe).2.2.2.2.1 hq₀τ
      (hlast hbe).2.2.2.2.2.1 (hlast hbe).2.2.2.2.2.2
  -- One constant for all of them.
  have hLₛ' : 0 ≤ if hbs : bs = false then Lₛ hbs else 0 := by
    split_ifs with hbs
    exacts [hLₛ hbs, le_rfl]
  have hLₑ' : 0 ≤ if hbe : be = false then Lₑ hbe else 0 := by
    split_ifs with hbe
    exacts [hLₑ hbe, le_rfl]
  set L := L₁ + (if hbs : bs = false then Lₛ hbs else 0) + (if hbe : be = false then Lₑ hbe else 0)
  have hL₁L : L₁ ≤ L := by linarith
  have hLₛL : ∀ hbs : bs = false, Lₛ hbs ≤ L := fun hbs ↦ by
    have h : (if h : bs = false then Lₛ h else 0) = Lₛ hbs := by simp [hbs]
    linarith
  have hLₑL : ∀ hbe : be = false, Lₑ hbe ≤ L := fun hbe ↦ by
    have h : (if h : be = false then Lₑ h else 0) = Lₑ hbe := by simp [hbe]
    linarith
  have hL : 0 ≤ L := hL₁.trans hL₁L
  -- The smallest bound on the box parameters and the intersection of the neighbourhoods.
  set aₗ := if hbs : bs = false then aₛ hbs else 1
  set aᵣ := if hbe : be = false then aₑ hbe else 1
  have haₗ : 0 < aₗ := by
    simp only [aₗ]
    split_ifs with hbs
    exacts [haₛ hbs, one_pos]
  have haᵣ : 0 < aᵣ := by
    simp only [aᵣ]
    split_ifs with hbe
    exacts [haₑ hbe, one_pos]
  set Nₗ := if hbs : bs = false then Nₛ hbs else univ
  set Nᵣ := if hbe : be = false then Nₑ hbe else univ
  have hNₗ : Nₗ ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2 := by
    simp only [Nₗ]
    split_ifs with hbs
    exacts [hNₛ hbs, univ_mem]
  have hNᵣ : Nᵣ ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2 := by
    simp only [Nᵣ]
    split_ifs with hbe
    exacts [hNₑ hbe, univ_mem]
  have h₂ : min a₂ (min aₗ aᵣ) ≤ a₂ := min_le_left _ _
  have hₛ : ∀ hbs : bs = false, min a₂ (min aₗ aᵣ) ≤ aₛ hbs := fun hbs ↦ by
    have h : min a₂ (min aₗ aᵣ) ≤ aₗ := (min_le_right _ _).trans (min_le_left _ _)
    simpa only [aₗ, hbs, dite_true] using h
  have hₑ : ∀ hbe : be = false, min a₂ (min aₗ aᵣ) ≤ aₑ hbe := fun hbe ↦ by
    have h : min a₂ (min aₗ aᵣ) ≤ aᵣ := (min_le_right _ _).trans (min_le_right _ _)
    simpa only [aᵣ, hbe, dite_true] using h
  have nₛ : ∀ hbs : bs = false, N₂ ∩ (Nₗ ∩ Nᵣ) ⊆ Nₛ hbs := fun hbs p hp ↦ by
    simpa only [Nₗ, hbs, dite_true] using hp.2.1
  have nₑ : ∀ hbe : be = false, N₂ ∩ (Nₗ ∩ Nᵣ) ⊆ Nₑ hbe := fun hbe p hp ↦ by
    simpa only [Nᵣ, hbe, dite_true] using hp.2.2
  refine ⟨L, hL, min a₂ (min aₗ aᵣ), by positivity, N₂ ∩ (Nₗ ∩ Nᵣ),
    inter_mem hN₂ (inter_mem hNₗ hNᵣ), fun q q' hqτ hqN hq'τ hq'N c hc hcₛ hcₑ m hm ↦ ⟨?_, ?_⟩⟩
  · -- The stable reading of the entrance point, against the level before the box.
    obtain ⟨_ | j, hjn⟩ := m
    · have hbs : bs = false := by
        simp only [mem_Ico] at hm
        exact Bool.toNat_eq_zero.1 (by omega)
      exact (hfreeₛ hbs q q' (fun l ↦ (hqτ l).trans (hₛ hbs)) (nₛ hbs hqN)
        (fun l ↦ (hq'τ l).trans (hₛ hbs)) (nₛ hbs hq'N)).trans
        (mul_le_mul (hLₛL hbs) (hcₛ hbs) (norm_nonneg _) hL)
    · exact (hfree q q' (fun l ↦ (hqτ l).trans h₂) hqN.1 (fun l ↦ (hq'τ l).trans h₂)
        hq'N.1 j (by omega)).2.trans (mul_le_mul hL₁L (hc j (by omega)) (norm_nonneg _) hL)
  · -- The unstable reading of the exit point, against the level after the box.
    by_cases hmn : (m : ℕ) < n
    · exact (hfree q q' (fun l ↦ (hqτ l).trans h₂) hqN.1 (fun l ↦ (hq'τ l).trans h₂)
        hq'N.1 m hmn).1.trans (mul_le_mul hL₁L (hc m hmn) (norm_nonneg _) hL)
    · have hbe : be = false := by
        simp only [mem_Ico] at hm
        exact Bool.toNat_eq_zero.1 (by omega)
      obtain rfl : m = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      exact (hfreeₑ hbe q q' (fun l ↦ (hqτ l).trans (hₑ hbe)) (nₑ hbe hqN)
        (fun l ↦ (hq'τ l).trans (hₑ hbe)) (nₑ hbe hq'N)).trans
        (mul_le_mul (hLₑL hbe) (hcₑ hbe) (norm_nonneg _) hL)

/-- A step of `BoxChainData.IsGluingTower.exists_forall_norm_levelNormalCoords_sub_le`: in its
setting, the other two readings of every box, the unstable reading of the entrance point and the
stable reading of the exit point, vary by at most `ε c` between two chains with the same box
parameters whose points on all levels are at distance at most `c`. -/
private theorem exists_forall_norm_readUnstable_entrance_sub_le_and_readStable_exit_sub_le
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀)
    (hg : ‹RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hΓ : Γ 0 = D.baseDisc) (hS₀ : S₀ ⊆ closedBall 0 (D.r 0)) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} (hb : ht.IsBrokenChain y₀ s v₀) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) {ι : Type*} {lv : ι → ℝ}
    {i : ℕ → lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ j < n, ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv (i j))
    {W : ℕ → Type*} [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)]
    {pr : ∀ j, (D.B (j + 1)).stable → W j} {H : ∀ j, Submodule ℝ (W j)}
    {ℓ : ∀ j, W j →L[ℝ] ℝ}
    (hℓH : ∀ j < n, ∀ y,
      ℓ j (pr j ((D.B (j + 1)).readStable y)) = 0 ↔ pr j ((D.B (j + 1)).readStable y) ∈ H j)
    (hℓ0 : ∀ j < n,
      ℓ j (pr j ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) (w j)))) = 0)
    (hℓ : ∀ j < n, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ j (pr j ((D.B (j + 1)).readStable y)))
      (negGradientFlow g hf (T (j + 1)) (w j)))
    (hv : ∀ j < n, deriv (fun s ↦ ℓ j (pr j ((D.B (j + 1)).readStable
      (negGradientFlow g hf s (negGradientFlow g hf (T (j + 1)) (w j)))))) 0 ≠ 0)
    (hPk : ∀ j (hj : j < n), ∀ q ∈ paramCube (Icc 0 a₀) S (r n),
      pr j ((D.B (j + 1)).readStable ((P q).2.2 ⟨j + 1, by omega⟩).1) ∈ H j)
    {t : ℕ → ℝ} (hi : ∀ j < n, lv (i j) = f (negGradientFlow g hf (t j) (w j)))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0)
    (hq₀ : ∀ j (hj : j < n), ((e q₀ : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = w j)
    {iₛ : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    {yₛ : (D.B 0).stable} {σₛ : M → ℝ} {tₛ : ℝ}
    (hfirst : bs = false → (∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv iₛ) ∧ ‖yₛ‖ ≤ r 0 ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σₛ ((D.B 0).read (yₛ, 0)) ∧
      deriv (fun s ↦ σₛ (negGradientFlow g hf s ((D.B 0).read (yₛ, 0)))) 0 ≠ 0 ∧
      lv iₛ = f (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0))) ∧
      ((e q₀ : Chains M (n + 1)).2.2 0).1 = (D.B 0).read (yₛ, 0) ∧
      ∀ᶠ q in 𝓝 q₀, σₛ ((e q : Chains M (n + 1)).2.2 0).1 = σₛ ((D.B 0).read (yₛ, 0)))
    {iₑ : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    {zₑ : (D.B n).unstable} {σₑ : M → ℝ} {tₑ : ℝ}
    (hlast : be = false → (∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv iₑ) ∧ ‖zₑ‖ ≤ r n ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σₑ ((D.B n).read (0, zₑ)) ∧
      deriv (fun s ↦ σₑ (negGradientFlow g hf s ((D.B n).read (0, zₑ)))) 0 ≠ 0 ∧
      lv iₑ = f (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ))) ∧
      ((e q₀ : Chains M (n + 1)).2.2 (Fin.last n)).2 = (D.B n).read (0, zₑ) ∧
      ∀ᶠ q in 𝓝 q₀,
        σₑ ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 = σₑ ((D.B n).read (0, zₑ)))
    (hest : ∀ θ > 0, ∀ m : Fin (n + 1), (m : ℕ) ∈ Ico bs.toNat (bs.toNat + k) →
      ∃ T₁ : ℝ, (D.B m).HasEqualTimeEstimate (r m) θ T₁)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 =
          (q' : (Fin k → ℝ) × Y × (D.B n).unstable).1 →
        (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
        (q' : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N → ∀ c : ℝ,
        (∀ j < n,
          ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
              (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) (i j)) -
            extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
              (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) (i j))‖ ≤ c) →
        (bs = false →
          ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))
              (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) iₛ) -
            extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))
              (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) iₛ)‖ ≤ c) →
        (be = false →
          ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))
              (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) iₑ) -
            extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))
              (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) iₑ)‖ ≤ c) →
        ∀ m : Fin (n + 1),
          ‖(D.B m).readUnstable ((e q : Chains M (n + 1)).2.2 m).1 -
              (D.B m).readUnstable ((e q' : Chains M (n + 1)).2.2 m).1‖ ≤ ε * c ∧
          ‖(D.B m).readStable ((e q : Chains M (n + 1)).2.2 m).2 -
              (D.B m).readStable ((e q' : Chains M (n + 1)).2.2 m).2‖ ≤ ε * c := by
  -- The free coordinates are bounded by `L c`.
  obtain ⟨L, hL, a₂, ha₂, N₂, hN₂, hfree⟩ :=
    exists_forall_norm_readStable_entrance_sub_le_and_readUnstable_exit_sub_le ht hg hΦ hcrit hb
      he hec hlv hℓH hℓ0 hℓ hv hPk hi hq₀τ hq₀ hfirst hlast
  -- The factor `θ` of the box estimates, and the box estimate at every box.
  set θ := ε / (2 * L + 1)
  have hθ : 0 < θ := by positivity
  have hθL : θ * (2 * L + 1) = ε := div_mul_cancel₀ _ (by positivity)
  choose b hb U hU hbU using fun m : Fin (n + 1) ↦
    ht.exists_norm_readUnstable_sub_add_norm_readStable_sub_le hΓ hS₀ hΦ he
      (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2 m hθ (hest θ hθ m)
  set b₀ := Finset.univ.inf' Finset.univ_nonempty b
  have hb₀ : 0 < b₀ := (Finset.lt_inf'_iff _).2 fun m _ ↦ hb m
  refine ⟨min a₂ b₀, lt_min ha₂ hb₀, N₂ ∩ ⋂ m, U m, inter_mem hN₂ (iInter_mem.2 hU),
    fun q q' hqq' hqτ hqN hq'N c hc hcₛ hcₑ m ↦ ?_⟩
  have hq'τ : ∀ l, (q' : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ min a₂ b₀ :=
    fun l ↦ hqq' ▸ hqτ l
  -- Some level is present, so `c ≥ 0`, and then `θ (2 L c) ≤ ε c`.
  have hc0 : 0 ≤ c := by
    by_cases hbs : bs = false
    · exact (norm_nonneg _).trans (hcₛ hbs)
    by_cases hbe : be = false
    · exact (norm_nonneg _).trans (hcₑ hbe)
    have h₁ : bs.toNat = 1 := by simp [Bool.not_eq_false] at hbs; simp [hbs]
    have h₂ : be.toNat = 1 := by simp [Bool.not_eq_false] at hbe; simp [hbe]
    exact (norm_nonneg _).trans (hc 0 (by omega))
  have hθc : θ * (2 * L * c) ≤ ε * c :=
    calc θ * (2 * L * c) ≤ θ * (2 * L * c) + θ * c := le_add_of_nonneg_right (by positivity)
      _ = θ * (2 * L + 1) * c := by ring
      _ = ε * c := by rw [hθL]
  by_cases hm : (m : ℕ) ∈ Ico bs.toNat (bs.toNat + k)
  · -- A free parameter: the box estimate, with the bounds on the free coordinates.
    obtain ⟨hA, hB⟩ := hfree q q' (fun l ↦ (hqτ l).trans (min_le_left _ _)) hqN.1
      (fun l ↦ (hq'τ l).trans (min_le_left _ _)) hq'N.1 c hc hcₛ hcₑ m hm
    have h := (hbU m q q' hqq' (fun l _ ↦ ⟨(q.property.1 l (mem_univ l)).1,
      ((hqτ l).trans (min_le_right _ _)).trans (Finset.inf'_le _ (Finset.mem_univ m))⟩)
      (mem_iInter.1 hqN.2 m) (mem_iInter.1 hq'N.2 m)).trans
      (mul_le_mul_of_nonneg_left (add_le_add hA hB) hθ.le)
    rw [show θ * (L * c + L * c) = θ * (2 * L * c) by ring] at h
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans (h.trans hθc),
      (le_add_of_nonneg_left (norm_nonneg _)).trans (h.trans hθc)⟩
  · -- A fixed parameter: the two readings vanish.
    obtain ⟨h₁, h₂⟩ :=
      ht.readUnstable_entrance_eq_zero_and_readStable_exit_eq_zero_of_notMem_Ico hΓ hS₀ he hm q
    obtain ⟨h₁', h₂'⟩ :=
      ht.readUnstable_entrance_eq_zero_and_readStable_exit_eq_zero_of_notMem_Ico hΓ hS₀ he hm q'
    simp only [h₁, h₁', h₂, h₂', sub_self, norm_zero]
    exact ⟨by positivity, by positivity⟩

/-- **The normal coordinates at all levels, bounded jointly by the level points.** Let `ht`, `D`,
the chart `e` of the chains of the ends, the broken chain `P (0, s, v₀)` and, at every break
`j < n`, the section data `pr j`, `H j`, `ℓ j`, the time `t j` and the regular level `lv (i j)`
through `z j = φ (t j) (w j)` be as in
`IsGluingTower.exists_forall_norm_readUnstable_exit_sub_le_and_readStable_entrance_sub_le`,
with `q₀ = (0, w₀)` a point of the cube of `e` whose chain leaves box `j` at `w j` for every
`j < n`. If `bs = false`, let the level `lv iₛ` before box `0` with the section `σₛ` and the time
`tₛ` be as in `BoxChainData.IsGluingTower.exists_forall_norm_readStable_entrance_zero_sub_le`,
with base point `(D.B 0).read (yₛ, 0)`; if `be = false`, let the level `lv iₑ` after box `n` with
`σₑ` and `tₑ` be as in `IsGluingTower.exists_forall_norm_readUnstable_exit_last_sub_le`,
with base point `(D.B n).read (0, zₑ)`. Let moreover the tower have the entrance disc
`Γ 0 = D.baseDisc` over a base set `S₀` in the closed ball of radius `D.r 0`, and let every box
`m ≤ n` whose box parameter is free satisfy, for every factor `θ > 0`, the equal-time boundary
estimate with factor `θ` at the radius `r m` (`NegGradientBoxChart.HasEqualTimeEstimate`). All
of this is for the `RiemannianBundle` instance of `g`.

The levels are the breaks `j < n`, the level before box `0` exactly when `bs = false`, and the
level after box `n` exactly when `be = false`; write `R q` for the point of the chain `e q` on a
level, read in the extended chart at the base point of the level, and `Nₗ` for the normal
coordinates of the level `l` (`NegGradientBoxChart.levelNormalCoord` at a break,
`NegGradientBoxChart.firstLevelNormalCoord` and `NegGradientBoxChart.lastLevelNormalCoord` at
the two ends). Then for every `ε > 0` there are `a₁ > 0` and a neighbourhood `N` of `w₀` such
that for all points `q = (τ, w')` and `q' = (τ, w'')` of the cube of `e` with the same box
parameters `τ ∈ [0, a₁] ^ k` and with `w', w'' ∈ N`, and every `c` that bounds
`‖R q - R q'‖` at every level, `‖Nₗ (R q) - Nₗ (R q')‖ ≤ ε c` at every level `l`. Taking for `c`
the largest of the distances `‖R q - R q'‖` over the levels gives the bound by `ε` times that
largest distance. -/
theorem exists_forall_norm_levelNormalCoords_sub_le
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀)
    (hg : ‹RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hΓ : Γ 0 = D.baseDisc) (hS₀ : S₀ ⊆ closedBall 0 (D.r 0)) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} (hb : ht.IsBrokenChain y₀ s v₀) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) {ι : Type*} {lv : ι → ℝ}
    {i : ℕ → lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ j < n, ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv (i j))
    {W : ℕ → Type*} [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)]
    {pr : ∀ j, (D.B (j + 1)).stable → W j} {H : ∀ j, Submodule ℝ (W j)}
    {ℓ : ∀ j, W j →L[ℝ] ℝ}
    (hℓH : ∀ j < n, ∀ y,
      ℓ j (pr j ((D.B (j + 1)).readStable y)) = 0 ↔ pr j ((D.B (j + 1)).readStable y) ∈ H j)
    (hℓ0 : ∀ j < n,
      ℓ j (pr j ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) (w j)))) = 0)
    (hℓ : ∀ j < n, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ j (pr j ((D.B (j + 1)).readStable y)))
      (negGradientFlow g hf (T (j + 1)) (w j)))
    (hv : ∀ j < n, deriv (fun s ↦ ℓ j (pr j ((D.B (j + 1)).readStable
      (negGradientFlow g hf s (negGradientFlow g hf (T (j + 1)) (w j)))))) 0 ≠ 0)
    (hPk : ∀ j (hj : j < n), ∀ q ∈ paramCube (Icc 0 a₀) S (r n),
      pr j ((D.B (j + 1)).readStable ((P q).2.2 ⟨j + 1, by omega⟩).1) ∈ H j)
    {t : ℕ → ℝ} (hi : ∀ j < n, lv (i j) = f (negGradientFlow g hf (t j) (w j)))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0)
    (hq₀ : ∀ j (hj : j < n), ((e q₀ : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = w j)
    {iₛ : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    {yₛ : (D.B 0).stable} {σₛ : M → ℝ} {tₛ : ℝ}
    (hfirst : bs = false → (∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv iₛ) ∧ ‖yₛ‖ ≤ r 0 ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σₛ ((D.B 0).read (yₛ, 0)) ∧
      deriv (fun s ↦ σₛ (negGradientFlow g hf s ((D.B 0).read (yₛ, 0)))) 0 ≠ 0 ∧
      lv iₛ = f (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0))) ∧
      ((e q₀ : Chains M (n + 1)).2.2 0).1 = (D.B 0).read (yₛ, 0) ∧
      ∀ᶠ q in 𝓝 q₀, σₛ ((e q : Chains M (n + 1)).2.2 0).1 = σₛ ((D.B 0).read (yₛ, 0)))
    {iₑ : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    {zₑ : (D.B n).unstable} {σₑ : M → ℝ} {tₑ : ℝ}
    (hlast : be = false → (∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv iₑ) ∧ ‖zₑ‖ ≤ r n ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σₑ ((D.B n).read (0, zₑ)) ∧
      deriv (fun s ↦ σₑ (negGradientFlow g hf s ((D.B n).read (0, zₑ)))) 0 ≠ 0 ∧
      lv iₑ = f (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ))) ∧
      ((e q₀ : Chains M (n + 1)).2.2 (Fin.last n)).2 = (D.B n).read (0, zₑ) ∧
      ∀ᶠ q in 𝓝 q₀,
        σₑ ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 = σₑ ((D.B n).read (0, zₑ)))
    (hest : ∀ θ > 0, ∀ m : Fin (n + 1), (m : ℕ) ∈ Ico bs.toNat (bs.toNat + k) →
      ∃ T₁ : ℝ, (D.B m).HasEqualTimeEstimate (r m) θ T₁)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 =
          (q' : (Fin k → ℝ) × Y × (D.B n).unstable).1 →
        (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
        (q' : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N → ∀ c : ℝ,
        (∀ j < n,
          ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
              (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) (i j)) -
            extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
              (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) (i j))‖ ≤ c) →
        (bs = false →
          ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))
              (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) iₛ) -
            extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))
              (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) iₛ)‖ ≤ c) →
        (be = false →
          ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))
              (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) iₑ) -
            extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))
              (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                (f (cond bs (D.c 1) xs)) iₑ)‖ ≤ c) →
        (∀ j < n,
          ‖(D.B j).levelNormalCoord (D.B (j + 1))
              (fun y ↦ ℓ j (pr j ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) y))))
              (fun y ↦ ℓ j (pr j ((D.B (j + 1)).readStable y))) (t j) (T (j + 1) - t j)
              (negGradientFlow g hf (t j) (w j)) (lv (i j))
              (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
                (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                  (f (cond bs (D.c 1) xs)) (i j))) -
            (D.B j).levelNormalCoord (D.B (j + 1))
              (fun y ↦ ℓ j (pr j ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) y))))
              (fun y ↦ ℓ j (pr j ((D.B (j + 1)).readStable y))) (t j) (T (j + 1) - t j)
              (negGradientFlow g hf (t j) (w j)) (lv (i j))
              (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
                (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                  (f (cond bs (D.c 1) xs)) (i j)))‖ ≤ ε * c) ∧
        (bs = false →
          ‖(D.B 0).firstLevelNormalCoord σₛ tₛ
              (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0))) (lv iₛ)
              (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))
                (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                  (f (cond bs (D.c 1) xs)) iₛ)) -
            (D.B 0).firstLevelNormalCoord σₛ tₛ
              (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0))) (lv iₛ)
              (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0)))
                (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                  (f (cond bs (D.c 1) xs)) iₛ))‖ ≤ ε * c) ∧
        (be = false →
          ‖(D.B n).lastLevelNormalCoord σₑ tₑ
              (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ))) (lv iₑ)
              (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))
                (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                  (f (cond bs (D.c 1) xs)) iₑ)) -
            (D.B n).lastLevelNormalCoord σₑ tₑ
              (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ))) (lv iₑ)
              (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ)))
                (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
                  (f (cond bs (D.c 1) xs)) iₑ))‖ ≤ ε * c) := by
  -- The other two readings of every box are bounded by `ε c`.
  obtain ⟨a₂, ha₂, N₂, hN₂, hread⟩ :=
    exists_forall_norm_readUnstable_entrance_sub_le_and_readStable_exit_sub_le ht hg hΓ hS₀ hΦ
      hcrit hb he hec hlv hℓH hℓ0 hℓ hv hPk hi hq₀τ hq₀ hfirst hlast hest hε
  -- Near `q₀`, the normal coordinates are readings of exit and entrance points.
  obtain ⟨a₃, ha₃, N₃, hN₃, hchain⟩ := ht.exists_forall_levelNormalCoord_chainLevelPoints_eq hΦ
    hcrit he hec hlv hℓH hℓ0 hℓ hv hPk hi hq₀τ hq₀
  choose aₛ haₛ Nₛ hNₛ hchainₛ using fun hbs : bs = false ↦
    ht.exists_forall_firstLevelNormalCoord_chainLevelPoints_eq hΦ hcrit he hec (hfirst hbs).1
      (hfirst hbs).2.2.1 (hfirst hbs).2.2.2.1 (hfirst hbs).2.2.2.2.1 hq₀τ
      (hfirst hbs).2.2.2.2.2.1 (hfirst hbs).2.2.2.2.2.2
  choose aₑ haₑ Nₑ hNₑ hchainₑ using fun hbe : be = false ↦
    ht.exists_forall_lastLevelNormalCoord_chainLevelPoints_eq hΦ hcrit he hec (hlast hbe).1
      (hlast hbe).2.2.1 (hlast hbe).2.2.2.1 (hlast hbe).2.2.2.2.1 hq₀τ
      (hlast hbe).2.2.2.2.2.1 (hlast hbe).2.2.2.2.2.2
  -- The smallest bound on the box parameters and the intersection of the neighbourhoods.
  set aₗ := if hbs : bs = false then aₛ hbs else 1
  set aᵣ := if hbe : be = false then aₑ hbe else 1
  have haₗ : 0 < aₗ := by
    simp only [aₗ]
    split_ifs with hbs
    exacts [haₛ hbs, one_pos]
  have haᵣ : 0 < aᵣ := by
    simp only [aᵣ]
    split_ifs with hbe
    exacts [haₑ hbe, one_pos]
  set Nₗ := if hbs : bs = false then Nₛ hbs else univ
  set Nᵣ := if hbe : be = false then Nₑ hbe else univ
  have hNₗ : Nₗ ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2 := by
    simp only [Nₗ]
    split_ifs with hbs
    exacts [hNₛ hbs, univ_mem]
  have hNᵣ : Nᵣ ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2 := by
    simp only [Nᵣ]
    split_ifs with hbe
    exacts [hNₑ hbe, univ_mem]
  set a₁ := min (min a₂ a₃) (min aₗ aᵣ)
  have hₛ : ∀ hbs : bs = false, a₁ ≤ aₛ hbs := fun hbs ↦ by
    have h : a₁ ≤ aₗ := (min_le_right _ _).trans (min_le_left _ _)
    simpa only [aₗ, hbs, dite_true] using h
  have hₑ : ∀ hbe : be = false, a₁ ≤ aₑ hbe := fun hbe ↦ by
    have h : a₁ ≤ aᵣ := (min_le_right _ _).trans (min_le_right _ _)
    simpa only [aᵣ, hbe, dite_true] using h
  have nₛ : ∀ hbs : bs = false, (N₂ ∩ N₃) ∩ (Nₗ ∩ Nᵣ) ⊆ Nₛ hbs := fun hbs p hp ↦ by
    simpa only [Nₗ, hbs, dite_true] using hp.2.1
  have nₑ : ∀ hbe : be = false, (N₂ ∩ N₃) ∩ (Nₗ ∩ Nᵣ) ⊆ Nₑ hbe := fun hbe p hp ↦ by
    simpa only [Nᵣ, hbe, dite_true] using hp.2.2
  refine ⟨a₁, by positivity, (N₂ ∩ N₃) ∩ (Nₗ ∩ Nᵣ),
    inter_mem (inter_mem hN₂ hN₃) (inter_mem hNₗ hNᵣ),
    fun q q' hqq' hqτ hqN hq'N c hc hcₛ hcₑ ↦ ?_⟩
  have hq'τ : ∀ l, (q' : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁ := fun l ↦ hqq' ▸ hqτ l
  have h₃ : a₁ ≤ a₃ := (min_le_left _ _).trans (min_le_right _ _)
  have key := hread q q' hqq' (fun l ↦ (hqτ l).trans ((min_le_left _ _).trans (min_le_left _ _)))
    hqN.1.1 hq'N.1.1 c hc hcₛ hcₑ
  have hc0 : 0 ≤ ε * c := (norm_nonneg _).trans (key 0).1
  -- Near `q₀`, the normal coordinates are these readings and `0`.
  refine ⟨fun j hj ↦ ?_, fun hbs ↦ ?_, fun hbe ↦ ?_⟩
  · obtain ⟨-, -, hNq⟩ := hchain q (fun l ↦ (hqτ l).trans h₃) hqN.1.2 j hj
    obtain ⟨-, -, hNq'⟩ := hchain q' (fun l ↦ (hq'τ l).trans h₃) hq'N.1.2 j hj
    rw [hNq, hNq', Prod.mk_sub_mk, Prod.mk_sub_mk, sub_zero, Prod.norm_def, Prod.norm_def,
      norm_zero]
    exact max_le (max_le (key ⟨j, by omega⟩).2 (key ⟨j + 1, by omega⟩).1) hc0
  · obtain ⟨-, hNq⟩ := hchainₛ hbs q (fun l ↦ (hqτ l).trans (hₛ hbs)) (nₛ hbs hqN)
    obtain ⟨-, hNq'⟩ := hchainₛ hbs q' (fun l ↦ (hq'τ l).trans (hₛ hbs)) (nₛ hbs hq'N)
    rw [hNq, hNq', Prod.mk_sub_mk, sub_zero, Prod.norm_def, norm_zero]
    exact max_le (key 0).1 hc0
  · obtain ⟨-, hNq⟩ := hchainₑ hbe q (fun l ↦ (hqτ l).trans (hₑ hbe)) (nₑ hbe hqN)
    obtain ⟨-, hNq'⟩ := hchainₑ hbe q' (fun l ↦ (hq'τ l).trans (hₑ hbe)) (nₑ hbe hq'N)
    rw [hNq, hNq', Prod.mk_sub_mk, sub_zero, Prod.norm_def, norm_zero]
    exact max_le (key (Fin.last n)).2 hc0

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
