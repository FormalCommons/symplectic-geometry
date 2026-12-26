/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelPoint
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelNormal.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainOrbitLimit

/-!
# The gluing through several boxes: the normal coordinates of the chains of the ends

Let `φ = SymplecticGeometry.negGradientFlow g hf` be the negative gradient flow of `f`, let `ht`
be a tower of charts through `n + 1` boxes (`SymplecticGeometry.BoxChainData.IsGluingTower`) with
exit points `w` and transition times `T`, and let `e` be a continuous chart of the chains of the
ends over it (`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`), such as the
homeomorphism of `SymplecticGeometry.BoxChainData.exists_homeomorph_brokenEndChains`. Let `q₀` be
a point of the cube of `e` whose chain `e q₀` leaves box `j` at `w j` for every break `j < n`,
such as the point `(0, w₀)` of the broken chain.

At a break `j < n`, let `z = φ t₁ (w j)` be a point of the trajectory on a regular level `lv i`,
and let `R` be the point of `e q` on that level
(`SymplecticGeometry.BoxChainData.chainLevelPoints`).
For `q` near `q₀`, this file shows that the exit point of `e q` from box `j` and its entrance
point into box `j + 1` are the transitions of `R` from `z` to the exit hypersurface and to the
entrance slice of the break, and so that the normal coordinates
`SymplecticGeometry.NegGradientBoxChart.levelNormalCoord` of the level at `z`, read at the chart
image of `R`, are the stable coordinate of that exit point in box `j`, the unstable coordinate of
that entrance point in box `j + 1`, and `0`.

The first two facts are
`SymplecticGeometry.BoxChainData.IsGluingTower.exists_chainLevelPoints_eq_flowTransition`. It
gives them for the chains whose exit point from box `j` lies in some neighbourhood of `w j`, and
the exit point of `e q` is a continuous function of `q` equal to `w j` at `q₀`. For the third,
`R = flowTransition (-∇f) f t₁ (w j) p` for the exit point `p`, and this transition is
continuous at `w j` (`TauCeti.continuousAt_flowTransition`) with value `z` there. So for `q` near
`q₀`, `R` lies in the source of the extended chart at `z`; it lies on the level `lv i` by
`SymplecticGeometry.BoxChainData.IsGluingTower.exists_flowTransition_level`.

The last theorem gathers all the breaks: given section data for each break, as
`SymplecticGeometry.BoxChainData.IsGluingTower.exists_sections` provides, there are `a₁ > 0` and
a neighbourhood `N` of the parameters of `q₀` other than the box parameters, such that the three
facts hold at every break for every point of the cube with box parameters at most `a₁` and other
parameters in `N`.

## Main results

* `BoxChainData.IsGluingTower.eventually_levelNormalCoord_chainLevelPoints_eq`:
  near `q₀`, at one break, the exit and entrance points of `e q` are the transitions of its point
  on the level, and the normal coordinates read there are those of the exit and entrance points.
* `BoxChainData.IsGluingTower.exists_forall_levelNormalCoord_chainLevelPoints_eq`: the
  same at all breaks at once, for box parameters at most some `a₁ > 0` and the other
  parameters in a neighbourhood of those of `q₀`.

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

/-- **The exit and entrance points of the chains of the ends at a break, and the normal
coordinates of the level there.** Let `ht`, `D`, `e`, `lv i`, `j < n`, `pr`, `H`, `ℓ` and `t₁` be
as in `BoxChainData.IsGluingTower.exists_chainLevelPoints_eq_flowTransition`, so that
`hEnt = ℓ ∘ pr ∘ (D.B (j + 1)).readStable` is the entrance section of box `j + 1`,
`hEx = hEnt ∘ φ (T (j + 1))` the exit hypersurface of box `j`, and `z = φ t₁ (w j)` lies on the
level `lv i`; let moreover `e` be continuous, and let `q₀` be a point at which the chain `e q₀`
leaves box `j` at `w j`.

Then for every `q` near `q₀`, with `R` the point of `e q` on the level `lv i`
(`BoxChainData.chainLevelPoints`):
* the exit point of `e q` from box `j` is `flowTransition (-∇f) hEx (-t₁) z R`;
* its entrance point into box `j + 1` is `flowTransition (-∇f) hEnt (T (j + 1) - t₁) z R`, the
  time `T (j + 1) - t₁` being the time from `z` to the entrance point `φ (T (j + 1)) (w j)`;
* the normal coordinates `(D.B j).levelNormalCoord (D.B (j + 1)) hEx hEnt t₁ (T (j + 1) - t₁) z
  (lv i)` at the point of `R` in the extended chart at `z` are the stable coordinate of that exit
  point in box `j`, the unstable coordinate of that entrance point in box `j + 1`, and `0`. -/
theorem eventually_levelNormalCoord_chainLevelPoints_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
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
    (hPk : ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a₀) ×ˢ (S ×ˢ closedBall 0 (r n)),
      pr ((D.B (j + 1)).readStable ((P q).2.2 ⟨j + 1, by omega⟩).1) ∈ H)
    {t₁ : ℝ} (hi : lv i = f (negGradientFlow g hf t₁ (w j)))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀ : ((e q₀ : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = w j) :
    ∀ᶠ q in 𝓝 q₀,
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ((e q : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = flowTransition (-mgradient 𝓘(ℝ, E) f)
          (fun y ↦ ℓ (pr ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) y))))
          (-t₁) (negGradientFlow g hf t₁ (w j))
          (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)) i) ∧
      ((e q : Chains M (n + 1)).2.2 ⟨j + 1, by omega⟩).1 = flowTransition
          (-mgradient 𝓘(ℝ, E) f) (fun y ↦ ℓ (pr ((D.B (j + 1)).readStable y))) (T (j + 1) - t₁)
          (negGradientFlow g hf t₁ (w j))
          (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)) i) ∧
      (D.B j).levelNormalCoord (D.B (j + 1))
          (fun y ↦ ℓ (pr ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) y))))
          (fun y ↦ ℓ (pr ((D.B (j + 1)).readStable y))) t₁ (T (j + 1) - t₁)
          (negGradientFlow g hf t₁ (w j)) (lv i)
          (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ (w j))
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) i)) =
        (((D.B j).readStable ((e q : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2,
          (D.B (j + 1)).readUnstable ((e q : Chains M (n + 1)).2.2 ⟨j + 1, by omega⟩).1), 0) := by
  -- The exit point from box `j` of `e q`, a continuous function of `q`.
  set p : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) → M :=
    fun q ↦ ((e q : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2
  have hp : Continuous p :=
    continuous_snd.comp ((continuous_apply _).comp
      (continuous_snd.comp (continuous_snd.comp (continuous_subtypeVal.comp hec))))
  obtain ⟨U, hU, hUR⟩ := ht.exists_chainLevelPoints_eq_flowTransition hΦ hcrit he hlv hj hℓH hℓ0
    hℓ hv hPk hi
  obtain ⟨U', hU', hU'P⟩ := ht.exists_flowTransition_level hj hℓH hℓ0 hℓ hv hPk t₁
  -- The transition to the level is continuous at `w j`, with value `z = φ t₁ (w j)` there, so it
  -- carries a neighbourhood of `w j` into the source of the extended chart at `z`.
  have hsrc : (letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      ⟨g.toRiemannianMetric⟩
      flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ (w j) ⁻¹'
        (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ (w j))).source) ∈ 𝓝 (w j) := by
    let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    have hv' : CMDiff 1 (fun y ↦ (⟨y, (-mgradient 𝓘(ℝ, E) f) y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
      contMDiff_neg_mgradient_one hf
    have hR : ContinuousAt (flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ (w j)) (w j) :=
      continuousAt_flowTransition hv'
        ((isCompleteVectorField_of_compactSpace hv').mem_flowDomain t₁ (w j))
    have hRz : flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ (w j) (w j) =
        negGradientFlow g hf t₁ (w j) := by
      rw [flowTransition_self, flowOf_neg_mgradient_eq_negGradientFlow g hf]
    exact hR.preimage_mem_nhds (hRz ▸ extChartAt_source_mem_nhds _)
  have hpq₀ : p q₀ = w j := hq₀
  filter_upwards [hp.continuousAt.preimage_mem_nhds
    (by rw [hpq₀]; exact inter_mem (inter_mem hU hU') hsrc)]
    with q ⟨⟨hqU, hqU'⟩, hqs⟩
  obtain ⟨hRq, hex, hent⟩ := hUR q hqU
  -- The chain `e q` is the value of `P` at a point of its cube, so the transition of its exit
  -- point lies on the level `lv i`.
  have hPe : (e q : Chains M (n + 1)) = P (Fin.padEnds (Nat.le.intro hk.symm) q.val.1, q.val.2) :=
    (isPadEndsChart_def.1 he.isPadEndsChart q).1
  have hfR := (hU'P _ (IsPadEndsChart.mem_cube (D := { D with ρ₀ := ρ₀, r := r, T := T })
    he.le_size he.subset_closedBall he.isPadEndsChart q) (hPe ▸ hqU')).1
  rw [← hPe, ← hRq] at hfR
  refine ⟨hex, hent, ?_⟩
  have hsrc' : D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
      (f (cond bs (D.c 1) xs)) i ∈ (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ (w j))).source := by
    rw [hRq]
    exact hqs
  have hinv := (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf t₁ (w j))).left_inv hsrc'
  rw [NegGradientBoxChart.levelNormalCoord_def]
  simp only [hinv]
  rw [← hex, ← hent, hfR, hi, sub_self]

/-- **The exit and entrance points of the chains of the ends at every break, and the normal
coordinates of the levels there.** Let `ht`, `D` and a continuous chart `e` of the chains of the
ends be as in `BoxChainData.IsGluingTower.eventually_levelNormalCoord_chainLevelPoints_eq`, and
take at every break `j < n` the data of that theorem: section data `pr j`, `H j`, `ℓ j` at the
break, with `hEnt j = ℓ j ∘ pr j ∘ (D.B (j + 1)).readStable` and
`hEx j = hEnt j ∘ φ (T (j + 1))` (`BoxChainData.IsGluingTower.exists_sections` gives such data
for each break), and a time `t j` such that `z j = φ (t j) (w j)` lies on the regular level
`lv (i j)`. Let `q₀ = (0, w₀)` be a point of the cube of `e` with box parameters `0` whose chain
leaves box `j` at `w j` for every `j < n`.

Then there are `a₁ > 0` and a neighbourhood `N` of `w₀` such that for every point `q = (τ, w')`
of the cube of `e` with `τ ∈ [0, a₁] ^ k` and `w' ∈ N`, and every break `j < n`, with `R` the
point of `e q` on the level `lv (i j)`, the exit point of `e q` from box `j` is
`flowTransition (-∇f) (hEx j) (-t j) (z j) R`, its entrance point into box `j + 1` is
`flowTransition (-∇f) (hEnt j) (T (j + 1) - t j) (z j) R`, and the normal coordinates
`(D.B j).levelNormalCoord (D.B (j + 1)) (hEx j) (hEnt j) (t j) (T (j + 1) - t j) (z j) (lv (i j))`
at the point of `R` in the extended chart at `z j` are the stable coordinate of that exit point,
the unstable coordinate of that entrance point, and `0`. -/
theorem exists_forall_levelNormalCoord_chainLevelPoints_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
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
    (hPk : ∀ j (hj : j < n), ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a₀) ×ˢ (S ×ˢ closedBall 0 (r n)),
      pr j ((D.B (j + 1)).readStable ((P q).2.2 ⟨j + 1, by omega⟩).1) ∈ H j)
    {t : ℕ → ℝ} (hi : ∀ j < n, lv (i j) = f (negGradientFlow g hf (t j) (w j)))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0)
    (hq₀ : ∀ j (hj : j < n), ((e q₀ : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = w j) :
    ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N → ∀ j (hj : j < n),
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ((e q : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = flowTransition (-mgradient 𝓘(ℝ, E) f)
          (fun y ↦ ℓ j (pr j ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) y))))
          (-t j) (negGradientFlow g hf (t j) (w j))
          (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)) (i j)) ∧
      ((e q : Chains M (n + 1)).2.2 ⟨j + 1, by omega⟩).1 = flowTransition
          (-mgradient 𝓘(ℝ, E) f) (fun y ↦ ℓ j (pr j ((D.B (j + 1)).readStable y)))
          (T (j + 1) - t j) (negGradientFlow g hf (t j) (w j))
          (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)) (i j)) ∧
      (D.B j).levelNormalCoord (D.B (j + 1))
          (fun y ↦ ℓ j (pr j ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) y))))
          (fun y ↦ ℓ j (pr j ((D.B (j + 1)).readStable y))) (t j) (T (j + 1) - t j)
          (negGradientFlow g hf (t j) (w j)) (lv (i j))
          (extChartAt 𝓘(ℝ, E) (negGradientFlow g hf (t j) (w j))
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) (i j))) =
        (((D.B j).readStable ((e q : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2,
          (D.B (j + 1)).readUnstable ((e q : Chains M (n + 1)).2.2 ⟨j + 1, by omega⟩).1), 0) := by
  -- Near `q₀`, the conclusions hold at every break.
  have hall := eventually_all.2 fun j : Fin n ↦
    ht.eventually_levelNormalCoord_chainLevelPoints_eq hΦ hcrit he hec (hlv j j.isLt) j.isLt
      (hℓH j j.isLt) (hℓ0 j j.isLt) (hℓ j j.isLt) (hv j j.isLt) (hPk j j.isLt) (hi j j.isLt)
      (hq₀ j j.isLt)
  -- A neighbourhood of `q₀` in the cube contains the points with small box parameters and the
  -- other parameters near those of `q₀`.
  obtain ⟨u, hu, hus⟩ := (mem_nhds_subtype _ q₀ _).1 hall
  rw [← Prod.mk.eta (p := (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable)), hq₀τ] at hu
  obtain ⟨u₁, hu₁, N, hN, hu₁N⟩ := mem_nhds_prod_iff.1 hu
  obtain ⟨ε, hε, hεu₁⟩ := Metric.mem_nhds_iff.1 hu₁
  refine ⟨ε / 2, half_pos hε, N, hN, fun q hqτ hqN j hj ↦ hus (hu₁N ⟨hεu₁ ?_, hqN⟩) ⟨j, hj⟩⟩
  rw [mem_ball_zero_iff, pi_norm_lt_iff hε]
  intro l
  rw [Real.norm_of_nonneg (q.property.1 l (mem_univ l)).1]
  exact (hqτ l).trans_lt (half_lt_self hε)

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
