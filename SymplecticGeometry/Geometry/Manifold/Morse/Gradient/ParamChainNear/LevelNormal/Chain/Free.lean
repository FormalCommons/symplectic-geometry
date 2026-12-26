/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelPoint
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainLevelPoints
import SymplecticGeometry.Analysis.Normed.Group.Pi
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.End
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.Chain.First
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.Chain.Last
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainStages
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transition

/-!
# The gluing through several boxes: the free box coordinates bounded by the level points

Let `φ = SymplecticGeometry.negGradientFlow g hf` be the negative gradient flow of `f`, let `ht`
be a tower of charts through `n + 1` boxes (`SymplecticGeometry.BoxChainData.IsGluingTower`) with
exit points `w` and transition times `T`, let `P (0, s, v₀)` be its chain broken along the
trajectory (`SymplecticGeometry.BoxChainData.IsGluingTower.IsBrokenChain`), and let `e` be a
continuous chart of the chains of the ends over the tower
(`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`) with a point `q₀` whose chain leaves
box `j` at `w j` for every break `j < n`.

At a break `j < n`, with `z = φ t₁ (w j)` on a regular level and `R q` the point of `e q` on that
level, the coordinates of a chain at the break that the boundary value problem of the two boxes
leaves free are the unstable coordinate of its exit point from box `j` and the stable coordinate
of its entrance point into box `j + 1`. This file bounds the differences of these coordinates for
two chains `e q`, `e q'` by a constant times the distance of `R q` and `R q'` read in the
extended chart at `z`, for all `q`, `q'` with small box parameters and other parameters near
those of `q₀`. The two chains need not have the same box parameters.

Near `q₀` both coordinates are components of the carried box coordinates
`SymplecticGeometry.NegGradientBoxChart.levelBoxCoord` at the chart image of `R q`
(`SymplecticGeometry.BoxChainData.IsGluingTower.exists_chainLevelPoints_eq_flowTransition`),
which are locally Lipschitz
(`SymplecticGeometry.NegGradientBoxChart.exists_norm_levelBoxCoord_sub_le`).
The broken chain gives the readings that this needs: `w j` is read on the unstable factor of box
`j` and its image `φ (T (j + 1)) (w j)` on the stable factor of box `j + 1`, both inside the
boxes that the charts read. As in the proof of
`SymplecticGeometry.BoxChainData.IsGluingTower.eventually_levelNormalCoord_chainLevelPoints_eq`,
`R q` tends to `z` as `q` tends to `q₀`.

At the two ends the same holds for the one free coordinate there: the stable coordinate in box
`0` of the entrance point into box `0`, read against the point of the chain on a level before
that box (in the setting of
`BoxChainData.IsGluingTower.eventually_firstLevelNormalCoord_chainLevelPoints_eq`),
and the unstable coordinate in box `n` of the exit point from box `n`, read against the point on a
level after it (in the setting of
`BoxChainData.IsGluingTower.eventually_lastLevelNormalCoord_chainLevelPoints_eq`).
There the carried coordinates of one box, `NegGradientBoxChart.carriedBoxCoord`,
take the place of `levelBoxCoord`, and the base points `(D.B 0).read (y₀, 0)` and
`(D.B n).read (0, z₀)` lie in the boxes of the charts once `‖y₀‖ ≤ r 0` and `‖z₀‖ ≤ r n`. The
three bounds come with their own constants and neighbourhoods; a user takes the largest constant,
the smallest bound on the box parameters and the intersection of the neighbourhoods.

## Main results

* `BoxChainData.IsGluingTower.exists_nhds_norm_readUnstable_exit_sub_le`: at one break, the
  bound for all `q`, `q'` in a neighbourhood of `q₀`.
* `BoxChainData.IsGluingTower.exists_forall_norm_readUnstable_exit_sub_le`: the bound at every
  break, for box parameters at most some `a₁ > 0` and the other parameters in a neighbourhood of
  those of `q₀`.
* `BoxChainData.IsGluingTower.exists_forall_norm_readStable_entrance_zero_sub_le`: the bound for
  the stable coordinate of the entrance point into box `0`, against a level before it.
* `BoxChainData.IsGluingTower.exists_forall_norm_readUnstable_exit_last_sub_le`: the bound for
  the unstable coordinate of the exit point from box `n`, against a level after it.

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

/-- **The free box coordinates of the chains of the ends at a break, near a point.** Let `ht`,
`D`, a continuous chart `e` of the chains of the ends, `lv i`, `j < n`, `pr`, `H`, `ℓ` and `t₁` be
as in `BoxChainData.IsGluingTower.eventually_levelNormalCoord_chainLevelPoints_eq`, so that
`z = φ t₁ (w j)` lies on the level `lv i`, let `P (0, s, v₀)` be the chain of the tower broken
along its trajectory, and let `q₀` be a point at which the chain `e q₀` leaves box `j` at `w j`.

Then there are `L ≥ 0` and a neighbourhood `U` of `q₀` such that for all `q, q' ∈ U`, with `R q`
and `R q'` the points of `e q` and `e q'` on the level `lv i`, the unstable coordinates in box
`j` of the exit points of `e q` and `e q'` from box `j`, and the stable coordinates in box
`j + 1` of their entrance points into box `j + 1`, differ by at most `L` times the distance of
the points of `R q` and `R q'` in the extended chart at `z`.
The norms on the stable and unstable spaces are those of `g`. -/
theorem exists_nhds_norm_readUnstable_exit_sub_le
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} (hb : ht.IsBrokenChain y₀ s v₀) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) {ι : Type*} {lv : ι → ℝ}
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
    {t₁ : ℝ} (hi : lv i = f (negGradientFlow g hf t₁ (w j)))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀ : ((e q₀ : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = w j) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ L : ℝ, 0 ≤ L ∧ ∃ U ∈ 𝓝 q₀, ∀ q ∈ U, ∀ q' ∈ U,
      ‖(D.B j).readUnstable ((e q : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 -
          (D.B j).readUnstable ((e q' : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2‖ ≤
        L * ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ (w j))
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i) -
          extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ (w j))
            (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i)‖ ∧
      ‖(D.B (j + 1)).readStable ((e q : Chains M (n + 1)).2.2 ⟨j + 1, by omega⟩).1 -
          (D.B (j + 1)).readStable ((e q' : Chains M (n + 1)).2.2 ⟨j + 1, by omega⟩).1‖ ≤
        L * ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ (w j))
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i) -
          extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ (w j))
            (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i)‖ := by
  set z := negGradientFlow g hf t₁ (w j)
  obtain ⟨U, hU, hUR⟩ := ht.exists_chainLevelPoints_eq_flowTransition hΦ hcrit he hlv hj hℓH hℓ0
    hℓ hv hPk hi
  -- The broken chain reads `w j` on the unstable factor of box `j`, and its image at the
  -- entrance of box `j + 1` on the stable factor of that box, inside the boxes of the charts.
  obtain ⟨v₁, hv₁, hexit⟩ := hb.exists_exit_eq_read ⟨j, by omega⟩
  have hwj : w j = (D.B j).read (0, v₁) := (hb.exit_eq ⟨j, hj⟩).symm.trans hexit
  obtain ⟨y₁, hy₁, hentr⟩ := hb.exists_entrance_succ_eq_read (k := j) (by omega)
  have hent' : negGradientFlow g hf (T (j + 1)) (w j) = (D.B (j + 1)).read (y₁, 0) :=
    (hb.entrance_succ_eq ⟨j, hj⟩).symm.trans hentr
  have hy : (D.B j).addL (0, v₁) ∈ (D.B j).q.target :=
    ht.mapsTo_addL hj.le
      ⟨mem_closedBall_self ((norm_nonneg _).trans (mem_closedBall_zero_iff.1 hv₁)), hv₁⟩
  have hy' : (D.B (j + 1)).addL (y₁, 0) ∈ (D.B (j + 1)).q.target :=
    ht.mapsTo_addL (j := j + 1) (by omega)
      ⟨mem_closedBall_zero_iff.2 hy₁, mem_closedBall_self ((norm_nonneg _).trans hy₁)⟩
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The carried box coordinates at `z` are Lipschitz near the point of `z`.
  obtain ⟨L, hL, V, hV, hLV⟩ := (D.B j).exists_norm_levelBoxCoord_sub_le (D.B (j + 1)) hy hy'
    (t := t₁) (t' := T (j + 1) - t₁) (z := z) (by rw [← hwj])
    (by rw [← hent', ← Flow.map_add, neg_sub, sub_add_cancel])
    (fun y ↦ ℓ (pr ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) y))))
    (fun y ↦ ℓ (pr ((D.B (j + 1)).readStable y)))
  -- The exit point from box `j` of `e q`, a continuous function of `q`.
  set p : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) → M :=
    fun q ↦ ((e q : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2
  have hp : Continuous p :=
    continuous_snd.comp ((continuous_apply _).comp
      (continuous_snd.comp (continuous_snd.comp (continuous_subtypeVal.comp hec))))
  -- The transition to the level tends to `z` at `w j`, so it carries a neighbourhood of `w j`
  -- into the source of the extended chart at `z`, and into the preimage of `V`.
  have hsrc : flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ (w j) ⁻¹'
      ((extChartAt 𝓘(ℝ, E) z).source ∩ extChartAt 𝓘(ℝ, E) z ⁻¹' V) ∈ 𝓝 (w j) :=
    (tendsto_flowTransition_neg_mgradient g hf f rfl).eventually_mem
      (inter_mem (extChartAt_source_mem_nhds _) ((continuousAt_extChartAt z).preimage_mem_nhds hV))
  have hpq₀ : p q₀ = w j := hq₀
  refine ⟨L, hL, p ⁻¹' (U ∩ flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ (w j) ⁻¹'
      ((extChartAt 𝓘(ℝ, E) z).source ∩ extChartAt 𝓘(ℝ, E) z ⁻¹' V)),
    hp.continuousAt.preimage_mem_nhds (by rw [hpq₀]; exact inter_mem hU hsrc), ?_⟩
  -- At such a point, both coordinates are components of the carried box coordinates.
  have key : ∀ q ∈ p ⁻¹' (U ∩ flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ (w j) ⁻¹'
      ((extChartAt 𝓘(ℝ, E) z).source ∩ extChartAt 𝓘(ℝ, E) z ⁻¹' V)),
      extChartAt 𝓘(ℝ, E) z (D.chainLevelPoints (e q : Chains M (n + 1)) lv
        (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) i) ∈ V ∧
      ((D.B j).levelBoxCoord (D.B (j + 1))
          (fun y ↦ ℓ (pr ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) y))))
          (fun y ↦ ℓ (pr ((D.B (j + 1)).readStable y))) t₁ (T (j + 1) - t₁) z
          (extChartAt 𝓘(ℝ, E) z (D.chainLevelPoints (e q : Chains M (n + 1)) lv
            (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) i))).1.2 =
        (D.B j).readUnstable ((e q : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 ∧
      ((D.B j).levelBoxCoord (D.B (j + 1))
          (fun y ↦ ℓ (pr ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) y))))
          (fun y ↦ ℓ (pr ((D.B (j + 1)).readStable y))) t₁ (T (j + 1) - t₁) z
          (extChartAt 𝓘(ℝ, E) z (D.chainLevelPoints (e q : Chains M (n + 1)) lv
            (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) i))).2.1 =
        (D.B (j + 1)).readStable ((e q : Chains M (n + 1)).2.2 ⟨j + 1, by omega⟩).1 := by
    intro q ⟨hqU, hqs, hqV⟩
    obtain ⟨-, hRq, hex, hent⟩ := hUR q hqU
    rw [← hRq] at hqs hqV
    have hinv := (extChartAt 𝓘(ℝ, E) z).left_inv hqs
    refine ⟨hqV, ?_, ?_⟩ <;> rw [NegGradientBoxChart.levelBoxCoord_def] <;> simp only [hinv]
    · rw [← hex]
    · rw [← hent]
  intro q hq q' hq'
  obtain ⟨hqV, hq1, hq2⟩ := key q hq
  obtain ⟨hq'V, hq'1, hq'2⟩ := key q' hq'
  have hQ := hLV _ hqV _ hq'V
  refine ⟨?_, ?_⟩
  · rw [← hq1, ← hq'1, ← Prod.snd_sub, ← Prod.fst_sub]
    exact (norm_snd_le _).trans ((norm_fst_le _).trans hQ)
  · rw [← hq2, ← hq'2, ← Prod.fst_sub, ← Prod.snd_sub]
    exact (norm_fst_le _).trans ((norm_snd_le _).trans hQ)

/-- **The free box coordinates of the chains of the ends at every break.** Let `ht`, `D`, a
continuous chart `e` of the chains of the ends and the broken chain `P (0, s, v₀)` be as in
`BoxChainData.IsGluingTower.exists_nhds_norm_readUnstable_exit_sub_le`, and take at every break
`j < n` the data of that theorem: section data `pr j`, `H j`, `ℓ j` at the break and a time `t j`
such that `z j = φ (t j) (w j)` lies on the regular level `lv (i j)`. Let `q₀ = (0, w₀)` be a
point of the cube of `e` with box parameters `0` whose chain leaves box `j` at `w j` for every
`j < n`.

Then there are `L ≥ 0`, `a₁ > 0` and a neighbourhood `N` of `w₀` such that for all points
`q = (τ, w')` and `q' = (τ', w'')` of the cube of `e` with `τ, τ' ∈ [0, a₁] ^ k` and
`w', w'' ∈ N`, and every break `j < n`, with `R q` and `R q'` the points of `e q` and `e q'` on
the level `lv (i j)`, the unstable coordinates in box `j` of the exit points of `e q` and `e q'`
from box `j`, and the stable coordinates in box `j + 1` of their entrance points into box
`j + 1`, differ by at most `L` times the distance of the points of `R q` and `R q'` in the
extended chart at `z j`.
The norms on the stable and unstable spaces are those of `g`. -/
theorem exists_forall_norm_readUnstable_exit_sub_le
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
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
    (hq₀ : ∀ j (hj : j < n), ((e q₀ : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = w j) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ L : ℝ, 0 ≤ L ∧ ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
        (∀ l, (q' : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q' : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N → ∀ j (hj : j < n),
      ‖(D.B j).readUnstable ((e q : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 -
          (D.B j).readUnstable ((e q' : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2‖ ≤
        L * ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) (i j)) -
          extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
            (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) (i j))‖ ∧
      ‖(D.B (j + 1)).readStable ((e q : Chains M (n + 1)).2.2 ⟨j + 1, by omega⟩).1 -
          (D.B (j + 1)).readStable ((e q' : Chains M (n + 1)).2.2 ⟨j + 1, by omega⟩).1‖ ≤
        L * ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) (i j)) -
          extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
            (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) (i j))‖ := by
  -- At every break, a constant and a neighbourhood of `q₀`.
  choose L hL U hU hLU using fun j : Fin n ↦
    ht.exists_nhds_norm_readUnstable_exit_sub_le hΦ hcrit hb he hec (hlv j j.isLt) j.isLt
      (hℓH j j.isLt) (hℓ0 j j.isLt) (hℓ j j.isLt) (hv j j.isLt) (hPk j j.isLt) (hi j j.isLt)
      (hq₀ j j.isLt)
  -- The neighbourhoods meet in a neighbourhood of `q₀`, which contains the points with small
  -- box parameters and the other parameters near those of `q₀`.
  obtain ⟨a₁, ha₁, N, hN, hqN⟩ := (show ∀ᶠ q in 𝓝 q₀, q ∈ ⋂ j, U j from
    iInter_mem.2 hU).exists_forall_le_of_nhds_subtype (fun _ hq l ↦ (hq.1 l (mem_univ l)).1)
    hq₀τ
  refine ⟨∑ j, L j, Finset.sum_nonneg fun j _ ↦ hL j, a₁, ha₁, N, hN,
    fun q q' hqτ hqN' hq'τ hq'N j hj ↦ ?_⟩
  have hLj : L ⟨j, hj⟩ ≤ ∑ j, L j :=
    Finset.single_le_sum (fun j _ ↦ hL j) (Finset.mem_univ _)
  obtain ⟨h₁, h₂⟩ := hLU ⟨j, hj⟩ q (mem_iInter.1 (hqN q hqτ hqN') _) q'
    (mem_iInter.1 (hqN q' hq'τ hq'N) _)
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hLj (norm_nonneg _)),
    h₂.trans (mul_le_mul_of_nonneg_right hLj (norm_nonneg _))⟩

/-- **The free box coordinate of the chains of the ends at the first level.** Let `ht`, `D`,
`S₀`, a continuous chart `e` of the chains of the ends, the regular level `lv i`,
`e₀ = (D.B 0).read (y₀, 0)`, `hEnt₀ = ℓ₀ ((D.B 0).readStable · - y₀)`, `t₀` and
`z₀ = φ (-t₀) e₀` be as in
`BoxChainData.IsGluingTower.eventually_firstLevelNormalCoord_chainLevelPoints_eq`, with
`‖y₀‖ ≤ r 0`, and let `q₀ = (0, w₀)` be a point of the cube of `e` with box parameters `0` whose
chain enters box `0` at `e₀`.

Then there are `L ≥ 0`, `a₁ > 0` and a neighbourhood `N` of `w₀` such that for all points
`q = (τ, w')` and `q' = (τ', w'')` of the cube of `e` with `τ, τ' ∈ [0, a₁] ^ k` and
`w', w'' ∈ N`, with `R q` and `R q'` the points of `e q` and `e q'` on the level `lv i`, the
stable coordinates in box `0` of the entrance points of `e q` and `e q'` into box `0` differ by
at most `L` times the distance of the points of `R q` and `R q'` in the extended chart at
`z₀`.
The norms on the stable and unstable spaces are those of `g`. -/
theorem exists_forall_norm_readStable_entrance_zero_sub_le
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) {ι : Type*} {lv : ι → ℝ}
    {i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i) {y₀ : (D.B 0).stable}
    (hy₀ : ‖y₀‖ ≤ r 0) {ℓ₀ : (D.B 0).stable →L[ℝ] ℝ}
    (hℓ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ₀ ((D.B 0).readStable y - y₀))
      ((D.B 0).read (y₀, 0)))
    (hv : deriv (fun s ↦ ℓ₀ ((D.B 0).readStable
      (negGradientFlow g hf s ((D.B 0).read (y₀, 0))) - y₀)) 0 ≠ 0)
    (hS₀ℓ : ∀ y ∈ S₀, ℓ₀ (y - y₀) = 0)
    {t₀ : ℝ} (hi : lv i = f (negGradientFlow g hf (-t₀) ((D.B 0).read (y₀, 0))))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0)
    (hq₀ : ((e q₀ : Chains M (n + 1)).2.2 0).1 = (D.B 0).read (y₀, 0)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ L : ℝ, 0 ≤ L ∧ ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
        (∀ l, (q' : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q' : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
      ‖(D.B 0).readStable ((e q : Chains M (n + 1)).2.2 0).1 -
          (D.B 0).readStable ((e q' : Chains M (n + 1)).2.2 0).1‖ ≤
        L * ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-t₀) ((D.B 0).read (y₀, 0)))
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i) -
          extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (-t₀) ((D.B 0).read (y₀, 0)))
            (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i)‖ := by
  set e₀ := (D.B 0).read (y₀, 0)
  set z₀ := negGradientFlow g hf (-t₀) e₀
  have hev := ht.eventually_firstLevelNormalCoord_chainLevelPoints_eq hΦ hcrit he hec hlv hℓ hv
    hS₀ℓ hi hq₀
  obtain ⟨U, hU, hUR⟩ :=
    ht.exists_chainLevelPoints_eq_flowTransition_of_entrance hΦ hcrit he hlv 0 e₀ hi
  -- The entrance point into box `0` of `e q`, a continuous function of `q`.
  set p : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) → M :=
    fun q ↦ ((e q : Chains M (n + 1)).2.2 0).1
  have hp : Continuous p :=
    continuous_fst.comp ((continuous_apply _).comp
      (continuous_snd.comp (continuous_snd.comp (continuous_subtypeVal.comp hec))))
  have hy : (D.B 0).addL (y₀, 0) ∈ (D.B 0).q.target :=
    ht.mapsTo_addL (Nat.zero_le n)
      ⟨mem_closedBall_zero_iff.2 hy₀, mem_closedBall_self ((norm_nonneg _).trans hy₀)⟩
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The carried box coordinates at `z₀` are Lipschitz near the point of `z₀`.
  obtain ⟨L, hL, V, hV, hLV⟩ := (D.B 0).exists_norm_carriedBoxCoord_sub_le hy (s := t₀) (z := z₀)
    (Flow.map_apply_map_neg _ _ _) (fun y ↦ ℓ₀ ((D.B 0).readStable y - y₀))
  -- The transition to the level carries a neighbourhood of `e₀` into the source of the extended
  -- chart at `z₀`, and into the preimage of `V`.
  have hsrc : flowTransition (-mgradient 𝓘(ℝ, E) f) f (-t₀) e₀ ⁻¹'
      ((extChartAt 𝓘(ℝ, E) z₀).source ∩ extChartAt 𝓘(ℝ, E) z₀ ⁻¹' V) ∈ 𝓝 e₀ :=
    (tendsto_flowTransition_neg_mgradient g hf f rfl).eventually_mem
      (inter_mem (extChartAt_source_mem_nhds _) ((continuousAt_extChartAt z₀).preimage_mem_nhds hV))
  have hpq₀ : p q₀ = e₀ := hq₀
  obtain ⟨a₁, ha₁, N, hN, hqN⟩ := (hev.and (hp.continuousAt.preimage_mem_nhds
    (by rw [hpq₀]; exact inter_mem hU hsrc))).exists_forall_le_of_nhds_subtype
    (fun _ hq l ↦ (hq.1 l (mem_univ l)).1) hq₀τ
  -- At such a point, the stable coordinate is a component of the carried box coordinates.
  have key : ∀ q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
      (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
      (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
      extChartAt 𝓘(ℝ, E) z₀ (D.chainLevelPoints (e q : Chains M (n + 1)) lv
        (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) i) ∈ V ∧
      ((D.B 0).carriedBoxCoord (fun y ↦ ℓ₀ ((D.B 0).readStable y - y₀)) t₀ z₀
          (extChartAt 𝓘(ℝ, E) z₀ (D.chainLevelPoints (e q : Chains M (n + 1)) lv
            (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) i))).1 =
        (D.B 0).readStable ((e q : Chains M (n + 1)).2.2 0).1 := by
    intro q hqτ hqN'
    obtain ⟨⟨hent, -⟩, hqU, hqs, hqV⟩ := hqN q hqτ hqN'
    obtain ⟨-, hRq⟩ := hUR q hqU
    rw [← hRq] at hqs hqV
    refine ⟨hqV, ?_⟩
    rw [NegGradientBoxChart.carriedBoxCoord_def]
    simp only [(extChartAt 𝓘(ℝ, E) z₀).left_inv hqs]
    rw [← hent]
  refine ⟨L, hL, a₁, ha₁, N, hN, fun q q' hqτ hqN' hq'τ hq'N ↦ ?_⟩
  obtain ⟨hqV, hq1⟩ := key q hqτ hqN'
  obtain ⟨hq'V, hq'1⟩ := key q' hq'τ hq'N
  rw [← hq1, ← hq'1, ← Prod.fst_sub]
  exact (norm_fst_le _).trans (hLV _ hqV _ hq'V)

/-- **The free box coordinate of the chains of the ends at the last level.** Let `ht`, `D`, a
continuous chart `e` of the chains of the ends with `be = false`, the regular level `lv i`,
`o₀ = (D.B n).read (0, z₀)`, `hEx = ℓ (ι ((D.B n).readUnstable · - z₀))`, `t₁` and
`z₁ = φ t₁ o₀` be as in
`BoxChainData.IsGluingTower.eventually_lastLevelNormalCoord_chainLevelPoints_eq`, with
`‖z₀‖ ≤ r n`, and let `q₀ = (0, w₀)` be a point of the cube of `e` with box parameters `0` whose
chain leaves box `n` at `o₀`.

Then there are `L ≥ 0`, `a₁ > 0` and a neighbourhood `N` of `w₀` such that for all points
`q = (τ, w')` and `q' = (τ', w'')` of the cube of `e` with `τ, τ' ∈ [0, a₁] ^ k` and
`w', w'' ∈ N`, with `R q` and `R q'` the points of `e q` and `e q'` on the level `lv i`, the
unstable coordinates in box `n` of the exit points of `e q` and `e q'` from box `n` differ by at
most `L` times the distance of the points of `R q` and `R q'` in the extended chart at `z₁`.
The norms on the stable and unstable spaces are those of `g`. -/
theorem exists_forall_norm_readUnstable_exit_last_sub_le
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {hk' : n + 1 = bs.toNat + k + false.toNat}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs false a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk'
      a₀ xs ye e)
    (hec : Continuous e) {ι : Type*} {lv : ι → ℝ}
    {i : lv ⁻¹' Ioo (f (cond false (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i) {z₀ : (D.B n).unstable}
    (hz₀ : ‖z₀‖ ≤ r n) {ℓ : LinearMap.ker ((D.B n).P : E →ₗ[ℝ] E) →L[ℝ] ℝ}
    (hℓ0 : ℓ ((D.B n).unstableEquivKer ((D.B n).readUnstable ((D.B n).read (0, z₀)) - z₀)) = 0)
    (hℓ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1
      (fun y ↦ ℓ ((D.B n).unstableEquivKer ((D.B n).readUnstable y - z₀))) ((D.B n).read (0, z₀)))
    (hv : deriv (fun s ↦ ℓ ((D.B n).unstableEquivKer
      ((D.B n).readUnstable (negGradientFlow g hf s ((D.B n).read (0, z₀))) - z₀))) 0 ≠ 0)
    (hKℓ : ∀ v ∈ K, ℓ ((D.B n).unstableEquivKer (v - z₀)) = 0)
    {t₁ : ℝ} (hi : lv i = f (negGradientFlow g hf t₁ ((D.B n).read (0, z₀))))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0)
    (hq₀ : ((e q₀ : Chains M (n + 1)).2.2 (Fin.last n)).2 = (D.B n).read (0, z₀)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ L : ℝ, 0 ≤ L ∧ ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
        (∀ l, (q' : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q' : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
      ‖(D.B n).readUnstable ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 -
          (D.B n).readUnstable ((e q' : Chains M (n + 1)).2.2 (Fin.last n)).2‖ ≤
        L * ‖extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ ((D.B n).read (0, z₀)))
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond false (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i) -
          extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ ((D.B n).read (0, z₀)))
            (D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond false (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i)‖ := by
  set o₀ := (D.B n).read (0, z₀)
  set z₁ := negGradientFlow g hf t₁ o₀
  have hev := ht.eventually_lastLevelNormalCoord_chainLevelPoints_eq hΦ hcrit he hec hlv hℓ0 hℓ
    hv hKℓ hi hq₀
  obtain ⟨U, hU, hUR⟩ :=
    ht.exists_chainLevelPoints_eq_flowTransition_of_exit hΦ hcrit he hlv (Fin.last n) o₀ hi
  -- The exit point from box `n` of `e q`, a continuous function of `q`.
  set p : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) → M :=
    fun q ↦ ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2
  have hp : Continuous p :=
    continuous_snd.comp ((continuous_apply _).comp
      (continuous_snd.comp (continuous_snd.comp (continuous_subtypeVal.comp hec))))
  have hy : (D.B n).addL (0, z₀) ∈ (D.B n).q.target :=
    ht.mapsTo_addL le_rfl
      ⟨mem_closedBall_self ((norm_nonneg _).trans hz₀), mem_closedBall_zero_iff.2 hz₀⟩
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The carried box coordinates at `z₁` are Lipschitz near the point of `z₁`.
  obtain ⟨L, hL, V, hV, hLV⟩ := (D.B n).exists_norm_carriedBoxCoord_sub_le hy (s := -t₁)
    (z := z₁) (Flow.map_neg_apply_map _ _ _)
    (fun y ↦ ℓ ((D.B n).unstableEquivKer ((D.B n).readUnstable y - z₀)))
  -- The transition to the level carries a neighbourhood of `o₀` into the source of the extended
  -- chart at `z₁`, and into the preimage of `V`.
  have hsrc : flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ o₀ ⁻¹'
      ((extChartAt 𝓘(ℝ, E) z₁).source ∩ extChartAt 𝓘(ℝ, E) z₁ ⁻¹' V) ∈ 𝓝 o₀ :=
    (tendsto_flowTransition_neg_mgradient g hf f rfl).eventually_mem
      (inter_mem (extChartAt_source_mem_nhds _) ((continuousAt_extChartAt z₁).preimage_mem_nhds hV))
  have hpq₀ : p q₀ = o₀ := hq₀
  obtain ⟨a₁, ha₁, N, hN, hqN⟩ := (hev.and (hp.continuousAt.preimage_mem_nhds
    (by rw [hpq₀]; exact inter_mem hU hsrc))).exists_forall_le_of_nhds_subtype
    (fun _ hq l ↦ (hq.1 l (mem_univ l)).1) hq₀τ
  -- At such a point, the unstable coordinate is a component of the carried box coordinates.
  have key : ∀ q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
      (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
      (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
      extChartAt 𝓘(ℝ, E) z₁ (D.chainLevelPoints (e q : Chains M (n + 1)) lv
        (f (cond false (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) i) ∈ V ∧
      ((D.B n).carriedBoxCoord (fun y ↦ ℓ ((D.B n).unstableEquivKer ((D.B n).readUnstable y - z₀)))
          (-t₁) z₁
          (extChartAt 𝓘(ℝ, E) z₁ (D.chainLevelPoints (e q : Chains M (n + 1)) lv
            (f (cond false (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) i))).2 =
        (D.B n).readUnstable ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 := by
    intro q hqτ hqN'
    obtain ⟨⟨hex, -⟩, hqU, hqs, hqV⟩ := hqN q hqτ hqN'
    obtain ⟨-, hRq⟩ := hUR q hqU
    rw [← hRq] at hqs hqV
    refine ⟨hqV, ?_⟩
    rw [NegGradientBoxChart.carriedBoxCoord_def]
    simp only [(extChartAt 𝓘(ℝ, E) z₁).left_inv hqs]
    rw [← hex]
  refine ⟨L, hL, a₁, ha₁, N, hN, fun q q' hqτ hqN' hq'τ hq'N ↦ ?_⟩
  obtain ⟨hqV, hq1⟩ := key q hqτ hqN'
  obtain ⟨hq'V, hq'1⟩ := key q' hq'τ hq'N
  rw [← hq1, ← hq'1, ← Prod.snd_sub]
  exact (norm_snd_le _).trans (hLV _ hqV _ hq'V)

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
