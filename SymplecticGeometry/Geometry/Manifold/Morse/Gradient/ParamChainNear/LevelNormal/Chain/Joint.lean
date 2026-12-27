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

## Main results

* `BoxChainData.IsGluingTower.exists_forall_norm_levelNormalCoord_sub_le`: the bound above, at
  every break.
* `BoxChainData.IsGluingTower.exists_forall_norm_firstLevelNormalCoord_sub_le`: the bound at a
  level before box `0`, by `θ F 0`.
* `BoxChainData.IsGluingTower.exists_forall_norm_lastLevelNormalCoord_sub_le`: the bound at a
  level after box `n`, by `θ F n`.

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

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
