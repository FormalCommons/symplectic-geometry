/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainSetup
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainLevelPoints
public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Through
import SymplecticGeometry.Dynamics.Flow.Orbit.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory

/-!
# The chart of the ends at a broken trajectory

Let `f` be a Morse function whose negative gradient for `g` is Morse–Smale, and let a broken
trajectory `γ` from `x` to `y` be given by its critical points `c : Fin (k + 2) → M` and points
`z : Fin (k + 1) → M`, as in `SymplecticGeometry.BoxChainData.exists_isBrokenTrajectorySetup`,
with `n + 1 = bs.toNat + k + be.toNat` boxes. That theorem chooses boxes along `γ`, and
`SymplecticGeometry.BoxChainData.exists_homeomorph_brokenEndChains_isBrokenChainRecord` builds on
them a gluing tower and a homeomorphism of the cube `[0, a] ^ k × (S × K)` onto the chains of the
ends. This file chains the two theorems and bundles their output, stated for the base data of
the tower, together with each hypothesis of the later lemmas on the chart
(`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.exists_cornerCoords` and
`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.exists_isCompact_injOn_levelCoords_zero`)
that does not depend on the chart levels or on the maps read on them. It also identifies the
broken trajectory that the broken chain of the tower records with the given one: its points on
the levels `lv` are the record `Flow.brokenRecordThrough` through the points `z`.

## Main definitions

* `SymplecticGeometry.BrokenTrajectoryChart`: the data at a broken trajectory: the box data, the
  gluing tower, the homeomorphism onto the chains of the ends, the broken chain that records the
  given broken trajectory on the levels `lv`, and the facts on them that the later lemmas take.

## Main results

* `SymplecticGeometry.IsMorseSmaleGradient.nonempty_brokenTrajectoryChart`: such data exist at
  every broken trajectory with at least one box.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Filter Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

open BoxChainData (Chains)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

variable (g) in
/-- **The chart of the ends at a broken trajectory.** Data at a broken trajectory from `x` to `y`
with critical points `c : Fin (k + 2) → M` and points `z : Fin (k + 1) → M` on its pieces, with
`n + 1 = bs.toNat + k + be.toNat` boxes, for levels `lv`:
* box data `D`, a gluing tower through the `n + 1` boxes of `D` along points `xp j`, with
  radii `r`, and a homeomorphism `e` from the cube `[0, a] ^ k × (S × K)` onto the chains of the
  ends of the data of `D` with the fields `ρ₀`, `r`, `T` of the tower, which is a chart of the
  chains of the ends (`BoxChainData.IsBrokenEndChainsChart`), with `0 < a` and `S`
  compact, and which meets no chain twice up to the flow along its pieces (`uniq`);
* the chain `P (0, ι y₀, v₀)` broken along the trajectory, which records a broken trajectory on
  the levels `lv` from `cond bs (D.c 1) x` to `cond be (D.c (n + 1)) y`
  (`BoxChainData.IsGluingTower.IsBrokenChainRecord`), with its first entrance point
  `(D.B 0).read (y₀, 0)`; its points on the levels `lv` between `f (c (Fin.last _))` and `f (c 0)`
  are the record of the broken trajectory through the points `z` (`Flow.brokenRecordThrough`);
* the facts on the base set `S₀`, the slice `H₀`, the exit vector `v₀` and the set `K`, and on
  the radii of `D` and of the tower, that
  `BoxChainData.IsBrokenEndChainsChart.exists_cornerCoords` takes, and that `S₀` lies in the
  slice `y₀ + H₀` if `bs` is false;
* if `bs` is false, `x` is a nondegenerate critical point of index `finrank ℝ E`, and if `be` is
  false, `y` is one of index `0`;
* radii `R j > r j` on which box `j ≤ n` lies in the target of its chart and reads the invariant
  sets on its factors and conversely, and the equal-time estimates at the radii `r j`;
* the critical point of box `bs.toNat + j` is `c j.succ.castSucc`, and the ends of the record
  are `x` and `y`. -/
structure BrokenTrajectoryChart (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (bs be : Bool) {n k : ℕ}
    (hk : n + 1 = bs.toNat + k + be.toNat) {I : Type*} (lv : I → ℝ) (x y : M)
    (c : Fin (k + 2) → M) (z : Fin (k + 1) → M) where
  /-- The box data, with the entrance radius of box `0` of the tower. -/
  D : BoxChainData g hf
  /-- The entrance radii of the tower. -/
  ρ₀ : ℕ → ℝ
  /-- The radii of the tower. -/
  r : ℕ → ℝ
  /-- The transition times of the tower. -/
  T : ℕ → ℝ
  /-- The discs of the tower. -/
  Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable
  /-- The points between the boxes along which the tower runs. -/
  xp : ℕ → M
  /-- The exit points of the broken chain. -/
  w : ℕ → M
  /-- The base set of stable vectors of box `0`. -/
  S₀ : Set (D.B 0).stable
  /-- The type of the parameters of the tower. -/
  Y : Type u
  [instY : TopologicalSpace Y]
  /-- The set of parameters of the tower. -/
  S : Set Y
  /-- The parameter of a stable vector of box `0`. -/
  ι : (D.B 0).stable → Y
  /-- The size of the cube of the tower. -/
  b : ℝ
  /-- The set of chains of the tower. -/
  G : Set (Chains M (n + 1))
  /-- The chart of the tower. -/
  P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)
  /-- The type of the section data of the tower. -/
  X : Type u
  [instX : TopologicalSpace X]
  /-- The set of section data of the tower. -/
  A : Set X
  /-- The section data of a point of the cube. -/
  m : (Fin (n + 1) → ℝ) × Y → X
  /-- The section data of a chain. -/
  μ : Chains M (n + 1) → X
  /-- The discs of the last box. -/
  γ : X → (D.B n).unstable → (D.B n).stable
  /-- The flowed discs of the last box. -/
  h : X → ℝ → (D.B n).unstable → (D.B n).stable
  /-- The transition time of the last box. -/
  T₀ : ℝ
  /-- The size of the cube of the chart of the ends. -/
  a : ℝ
  /-- The set of exit vectors of the last box. -/
  K : Set (D.B n).unstable
  /-- The stable vector of the first entrance point of the broken chain. -/
  y₀ : (D.B 0).stable
  /-- The exit vector of the broken chain from the last box. -/
  v₀ : (D.B n).unstable
  /-- The slice of the stable space of box `0` through `y₀`. -/
  H₀ : Submodule ℝ (D.B 0).stable
  /-- The radii on which the boxes read the invariant sets. -/
  R : ℕ → ℝ
  isGluingTower : D.IsGluingTower xp S₀ w ρ₀ r T Γ n b S G P A m μ γ h T₀
  /-- The chart of the chains of the ends. -/
  e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) ≃ₜ
    ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K
  isBrokenEndChainsChart :
    ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk b x y
      e
  uniq : ∀ q q' (t : ℕ → ℝ), (bs = true → t 0 = 0) → (be = true → t (n + 1) = 0) →
    (e q' : Chains M (n + 1)) =
      (negGradientFlow g hf (t 0) (e q : Chains M (n + 1)).1,
        ((e q : Chains M (n + 1)).flowMove (negGradientFlow g hf) t).2) → q' = q
  a_pos : 0 < a
  isCompact_S : IsCompact S
  isBrokenChainRecord :
    isGluingTower.IsBrokenChainRecord y₀ (ι y₀) v₀ lv (cond bs (D.c 1) x) (cond be (D.c (n + 1)) y)
  fst_entrance_eq : ((P (0, ι y₀, v₀)).2.2 0).1 = (D.B 0).read (y₀, 0)
  chainLevelPoints_eq : D.chainLevelPoints (P (0, ι y₀, v₀)) lv (f (c (Fin.last (k + 1))))
      (f (c 0)) = Flow.brokenRecordThrough (negGradientFlow g hf) f lv c z
  Γ_zero : Γ 0 = D.baseDisc
  S₀_eq : bs = true → S₀ = {y₀}
  S₀_subset : S₀ ⊆ closedBall 0 (D.r 0)
  slice_start : bs = false →
    deriv (fun t ↦ (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0 ≠ 0 ∧
    IsCompl (ℝ ∙ deriv (fun t ↦
      (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0) H₀
  S₀_mem_nhdsWithin : bs = false → S₀ ∈ 𝓝[{y | y - y₀ ∈ H₀}] y₀
  S₀_subset_slice : bs = false → S₀ ⊆ {y | y - y₀ ∈ H₀}
  maximum_start : bs = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f x ∧
    manifoldMorseIndex 𝓘(ℝ, E) f x = Module.finrank ℝ E
  minimum_end : be = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f y ∧
    manifoldMorseIndex 𝓘(ℝ, E) f y = 0
  readsFlow : D.ReadsFlow
  ρ₀_pos : 0 < D.ρ₀ 0
  ρ₀_le : D.ρ₀ 0 ≤ D.r 0
  nondegenerate : ∀ j ≤ n, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1))
  v₀_eq : be = true → v₀ = 0
  K_eq : be = true → K = {0}
  exists_K_eq : be = false →
    ∃ (ρ : ℝ) (H : Submodule ℝ (LinearMap.ker ((D.B n).P : E →ₗ[ℝ] E))),
      (∀ v ∈ closedBall (0 : E) ρ, (D.B n).q.symm v ∈
        Flow.unstableSet (negGradientFlow g hf) (D.c (n + 1)) → (D.B n).P v = 0) ∧
      ‖v₀‖ < r n ∧ ‖((D.B n).unstableEquivKer v₀ : E)‖ < ρ ∧ v₀ ≠ 0 ∧
      IsCompl (ℝ ∙ deriv (fun t ↦ (D.B n).unstableEquivKer
        ((D.B n).readUnstable (negGradientFlow g hf t ((D.B n).read (0, v₀))) - v₀)) 0) H ∧
      ∃ ε > 0, K = {v | (D.B n).unstableEquivKer (v - v₀) ∈ H} ∩ closedBall v₀ ε
  apply_c_one_lt : bs = false → f (D.c 1) < f x
  lt_apply_c_last : be = false → f y < f (D.c (n + 1))
  r_lt : ∀ j ≤ n, r j < R j
  mapsTo_target : ∀ j ≤ n, MapsTo (D.B j).addL
    (closedBall (0 : (D.B j).stable) (R j) ×ˢ closedBall (0 : (D.B j).unstable) (R j))
    (D.B j).q.target
  stableSetOnFactor_R : ∀ j ≤ n, (D.B j).StableSetOnFactor (R j)
  unstableSetOnFactor_R : ∀ j ≤ n, (D.B j).UnstableSetOnFactor (R j)
  stableFactorInStableSet_R : ∀ j ≤ n, (D.B j).StableFactorInStableSet (R j)
  unstableFactorInUnstableSet_R : ∀ j ≤ n, (D.B j).UnstableFactorInUnstableSet (R j)
  hasEqualTimeEstimate : ∀ j ≤ n, ∀ θ : ℝ≥0, 0 < θ →
    ∃ T₁ : ℝ, (D.B j).HasEqualTimeEstimate (r j) θ T₁
  c_eq : ∀ j : Fin k, D.c (bs.toNat + j + 1) = c j.succ.castSucc
  cond_start : cond bs (D.c 1) x = x
  cond_end : cond be (D.c (n + 1)) y = y

attribute [instance] BrokenTrajectoryChart.instY BrokenTrajectoryChart.instX

/-- Each box `j ≤ n` of the data of a `BrokenTrajectoryChart` reads the stable set on its
stable factor at the tower radius `r j`. -/
theorem BrokenTrajectoryChart.stableSetOnFactor {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {bs be : Bool}
    {n k : ℕ} {hk : n + 1 = bs.toNat + k + be.toNat} {I : Type*} {lv : I → ℝ} {x y : M}
    {c : Fin (k + 2) → M} {z : Fin (k + 1) → M}
    (C : BrokenTrajectoryChart g hf bs be hk lv x y c z) :
    ∀ j ≤ n, (C.D.B j).StableSetOnFactor (C.r j) :=
  fun j hj ↦ (C.stableSetOnFactor_R j hj).mono (C.r_lt j hj).le

/-- Each box `j ≤ n` of the data of a `BrokenTrajectoryChart` reads the unstable set on its
unstable factor at the tower radius `r j`. -/
theorem BrokenTrajectoryChart.unstableSetOnFactor {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f}
    {bs be : Bool} {n k : ℕ} {hk : n + 1 = bs.toNat + k + be.toNat} {I : Type*} {lv : I → ℝ}
    {x y : M} {c : Fin (k + 2) → M} {z : Fin (k + 1) → M}
    (C : BrokenTrajectoryChart g hf bs be hk lv x y c z) :
    ∀ j ≤ n, (C.D.B j).UnstableSetOnFactor (C.r j) :=
  fun j hj ↦ (C.unstableSetOnFactor_R j hj).mono (C.r_lt j hj).le

/-- The set `K` of exit vectors of a `BrokenTrajectoryChart` is compact: it is `{0}` if `be`, and
a slice through `v₀` cut to a closed ball otherwise. -/
theorem BrokenTrajectoryChart.isCompact_K {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {bs be : Bool}
    {n k : ℕ} {hk : n + 1 = bs.toNat + k + be.toNat} {I : Type*} {lv : I → ℝ} {x y : M}
    {c : Fin (k + 2) → M} {z : Fin (k + 1) → M}
    (C : BrokenTrajectoryChart g hf bs be hk lv x y c z) :
    IsCompact C.K := by
  cases be with
  | true => rw [C.K_eq rfl]; exact isCompact_singleton
  | false =>
    obtain ⟨-, H, -, -, -, -, -, ε, -, hK⟩ := C.exists_K_eq rfl
    rw [hK]
    exact (C.D.B n).isCompact_setOf_unstableEquivKer_sub_mem_inter_closedBall H C.v₀ ε

/-- The exit vector `C.v₀` of a `BrokenTrajectoryChart` lies in its set `C.K` of exit vectors:
`K = {0}` and `v₀ = 0` if `be`, and `K` is a slice through `v₀` cut to a closed ball otherwise. -/
theorem BrokenTrajectoryChart.v₀_mem_K {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {bs be : Bool}
    {n k : ℕ} {hk : n + 1 = bs.toNat + k + be.toNat} {I : Type*} {lv : I → ℝ} {x y : M}
    {c : Fin (k + 2) → M} {z : Fin (k + 1) → M}
    (C : BrokenTrajectoryChart g hf bs be hk lv x y c z) :
    C.v₀ ∈ C.K := by
  cases be with
  | true => rw [C.K_eq rfl, C.v₀_eq rfl]; exact mem_singleton 0
  | false =>
    obtain ⟨-, H, -, -, -, -, -, ε, hε, hK⟩ := C.exists_K_eq rfl
    rw [hK]
    exact ⟨by simp, Metric.mem_closedBall_self hε.le⟩

/-- The base set `S₀` of a `BrokenTrajectoryChart` contains `y₀`. -/
theorem BrokenTrajectoryChart.y₀_mem {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {bs be : Bool}
    {n k : ℕ} {hk : n + 1 = bs.toNat + k + be.toNat} {I : Type*} {lv : I → ℝ} {x y : M}
    {c : Fin (k + 2) → M} {z : Fin (k + 1) → M}
    (C : BrokenTrajectoryChart g hf bs be hk lv x y c z) :
    C.y₀ ∈ C.S₀ := by
  rcases Bool.eq_false_or_eq_true bs with hbs | hbs
  · rw [C.S₀_eq hbs]; exact mem_singleton C.y₀
  · exact mem_of_mem_nhdsWithin (by simp) (C.S₀_mem_nhdsWithin hbs)

/-- **The chart of the ends at a broken trajectory exists.** Let `f` be a Morse function whose
negative gradient for `g` is Morse–Smale, with the Riemannian structure of `g`, and let a broken
trajectory from `x` to `y` be given by critical points `c : Fin (k + 2) → M`, consecutive ones
distinct, and points `z s ∈ W^u(c s) ∩ W^s(c (s + 1))`. Let `bs` say whether `x` is not a maximum
and `be` whether `y` is not a minimum, and `n + 1 = bs.toNat + k + be.toNat`, so that there is at
least one box. For levels `lv` dense between `f y` and `f x` of which none in between is a
critical value of `f`, there are data `SymplecticGeometry.BrokenTrajectoryChart` at this
trajectory, whose broken chain records this trajectory on the levels `lv`. -/
theorem IsMorseSmaleGradient.nonempty_brokenTrajectoryChart (hMS : IsMorseSmaleGradient g f)
    (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f}
    {k : ℕ} {c : Fin (k + 2) → M} {z : Fin (k + 1) → M} {x y : M} (hc₀ : c 0 = x)
    (hcl : c (Fin.last _) = y) (hcc : ∀ j : Fin (k + 1), c j.castSucc ≠ c j.succ)
    (hz : ∀ j : Fin (k + 1), z j ∈ (negGradientFlow g hf).unstableSet (c j.castSucc) ∩
      (negGradientFlow g hf).stableSet (c j.succ))
    (bs be : Bool) (hbs : bs = true ↔ manifoldMorseIndex 𝓘(ℝ, E) f x < Module.finrank ℝ E)
    (hbe : be = true ↔ 0 < manifoldMorseIndex 𝓘(ℝ, E) f y)
    {n : ℕ} (hk : n + 1 = bs.toNat + k + be.toNat)
    {I : Type*} {lv : I → ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f y) (f x), ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i) :
    Nonempty (BrokenTrajectoryChart g hf bs be hk lv x y c z) := by
  have hbs₁ := Bool.toNat_le bs
  have hbe₁ := Bool.toNat_le be
  obtain ⟨D, Γ, ρ, ρ', xp, y₀, H₀, R, hset, hDc, hxp, hy₀z⟩ :=
    BoxChainData.exists_isBrokenTrajectorySetup hMS hmorse hg hc₀ hcl hcc hz bs be hbs hbe hk
  have hD := hset.toIsBrokenEndChainsSetup
  -- The critical points of the boxes are those of the trajectory.
  have hcj : ∀ j : Fin k, D.c (bs.toNat + j + 1) = c j.succ.castSucc := fun j ↦ by
    have := j.isLt
    rw [hDc (bs.toNat + j) (by omega)]
    exact congrArg c (Fin.ext (by simp; omega))
  have hstart : cond bs (D.c 1) x = x := by
    cases bs
    · rfl
    · rw [Bool.cond_true, hDc 0 (Nat.zero_le _), ← hc₀]
      exact congrArg c (Fin.ext (by simp))
  have hend : cond be (D.c (n + 1)) y = y := by
    cases be
    · rfl
    · rw [Bool.cond_true, hDc n le_rfl, ← hcl]
      exact congrArg c (Fin.ext (by simp at hk ⊢; omega))
  -- `f` drops strictly along each piece of the trajectory.
  have hcf : ∀ j : Fin (k + 1), f (c j.succ) < f (c j.castSucc) := fun j ↦
    have h := mem_Ioo_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf (hcc j) (hz j)
    h.1.trans h.2
  have hxs : bs = false → f (D.c 1) < f x := fun hbs ↦ by
    rw [hDc 0 (Nat.zero_le _), ← hc₀]
    convert hcf 0 using 3 <;> ext <;> simp [hbs]
  have hye : be = false → f y < f (D.c (n + 1)) := fun hbe ↦ by
    rw [hDc n le_rfl, ← hcl]
    convert hcf (Fin.last k) using 3 <;> ext <;> simp [hbe] at hk ⊢
    omega
  obtain ⟨ρ₁, ρ₀', r', T', Γ', w, S₀, Y, _, S, ι, b, G, P, X, _, A, m, μ, γ, h, T₀, a, K, hρ₁,
      hρ₁le, ht, hΓ', -, hS₀r, hS₀t, hS₀f, hbr, -, ha, hSc, hK0, hKz, e, he, heq⟩ :=
    D.exists_homeomorph_brokenEndChains_isBrokenChainRecord hMS bs be hk hD
      (by rwa [hstart, hend]) (by rwa [hstart, hend])
  have hy₀S₀ : y₀ ∈ S₀ := by
    rcases Bool.eq_false_or_eq_true bs with hbs | hbs
    · rw [hS₀t hbs]; exact mem_singleton y₀
    · exact mem_of_mem_nhdsWithin (by simp) (hS₀f hbs).2
  -- The exit vector of the broken chain: `0` if `be`, and the vector `z₀` on the last orbit
  -- otherwise.
  obtain ⟨v₀, hv₀, hv₀K, hK, hv₀xp, hrec⟩ : ∃ v₀ : (D.B n).unstable, (be = true → v₀ = 0) ∧ v₀ ∈ K ∧
      (be = false →
        ∃ (ρ : ℝ) (H : Submodule ℝ (LinearMap.ker ((D.B n).P : E →ₗ[ℝ] E))),
          (∀ v ∈ closedBall (0 : E) ρ, (D.B n).q.symm v ∈
            Flow.unstableSet (negGradientFlow g hf) (D.c (n + 1)) → (D.B n).P v = 0) ∧
          ‖v₀‖ < r' n ∧ ‖((D.B n).unstableEquivKer v₀ : E)‖ < ρ ∧ v₀ ≠ 0 ∧
          IsCompl (ℝ ∙ deriv (fun t ↦ (D.B n).unstableEquivKer
            ((D.B n).readUnstable (negGradientFlow g hf t ((D.B n).read (0, v₀))) - v₀)) 0) H ∧
          ∃ ε > 0, K = {v | (D.B n).unstableEquivKer (v - v₀) ∈ H} ∩ closedBall v₀ ε) ∧
      (be = false → ∃ t, (D.B n).read (0, v₀) = negGradientFlow g hf t (xp n)) ∧
      ht.IsBrokenChainRecord y₀ (ι y₀) v₀ lv (cond bs (D.c 1) x) (cond be (D.c (n + 1)) y) := by
    cases be
    · obtain ⟨z₀, t₀, ε, H, hread, hz₀r, hz₀ρ, hz₀0, hε, hH, hK, hrec⟩ := hKz rfl
      refine ⟨z₀, nofun, by rw [hK]; exact ⟨by simp, mem_closedBall_self hε.le⟩, fun _ ↦
        ⟨ρ n, H, (hD.minimum_end rfl).2.2.2.2.2.1, hz₀r, hz₀ρ, hz₀0, hH, ε, hε, hK⟩,
        fun _ ↦ ⟨t₀, hread⟩, hrec⟩
    · obtain ⟨hK, hrec⟩ := hK0 rfl
      exact ⟨0, fun _ ↦ rfl, by simp [hK], nofun, nofun, hrec⟩
  -- The broken chain records the given trajectory: each point `z s` lies on an orbit of the
  -- broken chain, so it is the record through them.
  have hrec' := hrec
  rw [hstart, hend, ← hc₀, ← hcl] at hrec'
  have hzorb : ∀ s : Fin (k + 1), z s ∈ (negGradientFlow g hf).orbit ((D.B 0).read (y₀, 0)) ∨
      (∃ j < n, z s ∈ (negGradientFlow g hf).orbit (xp j)) ∨
      z s ∈ (negGradientFlow g hf).orbit ((D.B n).read (0, v₀)) ∨
      ∃ j ≤ n, D.c (j + 1) = z s := fun s ↦ by
    have hs := s.isLt
    by_cases h0 : (s : ℕ) + bs.toNat = 0
    · -- The first piece, when `x` has no box: `(D.B 0).read (y₀, 0)` lies on the orbit of `z 0`.
      obtain ⟨t, htz⟩ := hy₀z (Bool.toNat_eq_zero.1 (by omega))
      obtain rfl : s = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      rw [← htz]
      exact Or.inl ((Flow.mem_orbit_symm _).1 (Flow.mem_orbit _ _ t))
    -- Otherwise `z s` is the point `xp j` of the segment that follows box `j = s + bs.toNat - 1`.
    have hzx : z s = xp (s + bs.toNat - 1) := by
      rw [hxp _ (by omega)]
      exact congrArg z (Fin.ext (by simp only; omega))
    rw [hzx]
    by_cases hj : (s : ℕ) + bs.toNat - 1 < n
    · exact Or.inr (Or.inl ⟨_, hj, Flow.mem_orbit_self _ _⟩)
    · -- The last piece, when `y` has no box: `xp n` lies on the orbit of `(D.B n).read (0, v₀)`.
      obtain ⟨t, htz⟩ := hv₀xp (Bool.toNat_eq_zero.1 (by omega))
      rw [show (s : ℕ) + bs.toNat - 1 = n by omega, htz]
      exact Or.inr (Or.inr (Or.inl ((Flow.mem_orbit_symm _).1 (Flow.mem_orbit _ _ t))))
  have hr0 : 0 < D.r 0 := (norm_nonneg _).trans_lt hD.norm_y₀_lt
  exact ⟨{
    D := { D with ρ₀ := Function.update D.ρ₀ 0 ρ₁ }
    ρ₀ := ρ₀', r := r', T := T', Γ := Γ', xp := xp, w := w, S₀ := S₀, Y := Y, S := S, ι := ι,
    b := b, G := G, P := P, X := X, A := A, m := m, μ := μ, γ := γ, h := h, T₀ := T₀, a := a,
    K := K, y₀ := y₀, v₀ := v₀, H₀ := H₀, R := R
    isGluingTower := ht
    e := e
    isBrokenEndChainsChart := he
    uniq := heq
    a_pos := ha
    isCompact_S := hSc
    isBrokenChainRecord := hrec
    fst_entrance_eq := ((hbr y₀ hy₀S₀).2 v₀ (he.subset_closedBall hv₀K)).2.1
    chainLevelPoints_eq :=
      BoxChainData.IsGluingTower.chainLevelPoints_eq_brokenRecordThrough hrec' hcc hz hzorb
    Γ_zero := hΓ'
    S₀_eq := hS₀t
    S₀_subset := hS₀r
    slice_start := hD.slice_start
    S₀_mem_nhdsWithin := fun hbs ↦ (hS₀f hbs).2
    S₀_subset_slice := fun hbs ↦ (hS₀f hbs).1
    maximum_start := fun hbs ↦ ⟨(hD.maximum_start hbs).1, (hD.maximum_start hbs).2.1⟩
    minimum_end := fun hbe ↦ ⟨(hD.minimum_end hbe).1, (hD.minimum_end hbe).2.1⟩
    readsFlow := hD.readsFlow.of_le fun _ ↦ le_rfl
    ρ₀_pos := by simpa using hρ₁
    ρ₀_le := by simpa using hρ₁le.trans hD.ρ₀_le
    nondegenerate := hset.nondegenerate
    v₀_eq := hv₀
    K_eq := fun hbe ↦ (hK0 hbe).1
    exists_K_eq := hK
    apply_c_one_lt := hxs
    lt_apply_c_last := hye
    r_lt := fun j hj ↦ (ht.r_le j).trans_lt (hset.r_lt j hj)
    mapsTo_target := hset.mapsTo_target
    stableSetOnFactor_R := hset.stableSetOnFactor
    unstableSetOnFactor_R := hset.unstableSetOnFactor
    stableFactorInStableSet_R := hset.stableFactorInStableSet
    unstableFactorInUnstableSet_R := hset.unstableFactorInUnstableSet
    hasEqualTimeEstimate := fun j hj θ hθ ↦
      hset.hasEqualTimeEstimate j hj (r' j) ⟨ht.r_pos hr0 hj, ht.r_le j⟩ θ hθ
    c_eq := hcj
    cond_start := hstart
    cond_end := hend }⟩

end SymplecticGeometry

end
