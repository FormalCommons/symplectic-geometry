/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeHang.Necks
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeLevel.Basic
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AffineChart
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeSubsequence

/-!
# Sorting points onto the levels and into the necks of a tree of levels

Let `T : SymplecticGeometry.Floer.BubbleLevelTree w₀` carry maps `U` of its levels, and let
finitely many points of the Riemann sphere, eventually pairwise distinct, be read at the levels
of `T` by readings that are eventually injective on the finite points. Assume that along a
subsequence each point tends to `∞`, or lies on a level of `T` at a point that does not bubble,
or lies in the neck above a level with a parent. This file sorts the points, along one further
subsequence, into the three parts of `BubbleLevelTree.IsLevelsAndNecks` (`Necks.lean`), the data
that `BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees` takes.

The sorting uses nothing of where the tree comes from: it serves both the children of a sphere
component (`SphereBubbleTree/Children.lean`) and the root components at a bubbling point of a
limit cylinder (`BubblingPointRootComponents.lean`). For a tree of levels `S` itself
(`TauCeti.SmoothTwoForm.BubbleTreeLevels`), with points of the plane placed in it by
`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit` (`BubbleTreeLevel/Basic.lean`), the
points in the neck above the root are set apart and the others sorted, read by the level
coordinates of `S` with the centres `S.s'`; the readings of a point of a neck at the level above
that neck tend to `∞` in norm, the property that `BubbleLevelTree.IsLevelOrNeck` lets a neck
carry.

## Proof

All the properties hold eventually along the subsequence, the readings being eventually
injective and the points eventually distinct and finite, so they hold at every step once finitely
many steps are dropped. For a tree of levels, the level coordinates are eventually injective
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.eventually_injOn_levelCoord_affineChart`), and the
level or neck data of each point come from
`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit.exists_level_or_neck` with `f = id`.
The place of a point is then fixed by the limits of its readings, since a moving point is seen at
one place of one level at most, falls in no neck if it is seen so, and falls in one neck at most
(`BubbleTreeLevel/Basic.lean`), the tree being read along the subsequence
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.compStrictMono`).

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.IsLevelOrNeck`: the level or neck data of one point,
  read at the levels of a tree along a subsequence: on a level at a point that does not bubble,
  or in the neck above a level with a parent.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.exists_isLevelsAndNecks_of_isLevelOrNeck`: points
  with level or neck data (`IsLevelOrNeck`), sorted along one subsequence;
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.exists_isLevelsAndNecks_of_isLevelOrNeckLimit`:
  points placed in a tree of levels, sorted into those of the neck at the root and the level and
  neck data of the others;
* `exists_isLevelsAndNecks_of_isLevelOrNeckLimit_of_strictMono`, in the same namespace: along a
  strictly increasing subsequence, the same sorting, in which the limits of the readings of a
  point, along that subsequence or any further one, fix its place.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function OnePoint Set Topology
open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ : ℝ × ℝ} {T : BubbleLevelTree w₀}

/-- **The level or neck data of one point of the Riemann sphere in a tree of levels.** Let `R l`
read the points of the Riemann sphere at the level `l` of `T`, and `p` be the centres of the
levels. Along `φ`, the points `y n` with the value `v` either lie on a level `l`, their readings
at `l` tending to a point `q` that is the bubbling point of no child of `l`, with `v` the value of
`U l` at `q`; or lie in the neck above a level `m` with parent `l` and with the property `Q`,
their readings at `l` tending to `T.w m` and eventually differing from the centres `p m`, which
tend to `T.w m` too, with `v` the value of `U m` at `∞`. The property `Q` records what else is
known of the level of the neck, such as the divergence of the readings there
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.exists_isLevelsAndNecks_of_isLevelOrNeckLimit`); it is
`fun _ ↦ True` when nothing else is. -/
inductive IsLevelOrNeck {X : Type*} (T : BubbleLevelTree w₀) (U : T.ι → OnePoint ℂ → X)
    (R : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ) (p : T.ι → ℕ → ℝ × ℝ) (y : ℕ → OnePoint ℂ) (v : X)
    (φ : ℕ → ℕ) (Q : T.ι → Prop) : Prop
  /-- The points lie on the level `l`, at the limit `q` of their readings. -/
  | level (l : T.ι) (q : ℝ × ℝ) (tendsto : Tendsto (fun n ↦ R l (φ n) (y (φ n))) atTop (𝓝 q))
      (w_ne : ∀ c, T.parent c = Option.some l → T.w c ≠ q) (eq : v = U l (equivRealProdCLM.symm q))
  /-- The points lie in the neck above the level `m`, whose parent is `l`. -/
  | neck (m l : T.ι) (parent_eq : T.parent m = Option.some l)
      (tendsto : Tendsto (fun n ↦ R l (φ n) (y (φ n))) atTop (𝓝 (T.w m)))
      (eventually_ne : ∀ᶠ n in atTop, R l (φ n) (y (φ n)) ≠ p m (φ n))
      (tendsto_centre : Tendsto (fun n ↦ p m (φ n)) atTop (𝓝 (T.w m))) (eq : v = U m ∞)
      (prop : Q m)

/-- Level or neck data, written out as a disjunction. -/
theorem isLevelOrNeck_iff {X : Type*} {U : T.ι → OnePoint ℂ → X}
    {R : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ} {p : T.ι → ℕ → ℝ × ℝ} {y : ℕ → OnePoint ℂ} {v : X}
    {φ : ℕ → ℕ} {Q : T.ι → Prop} :
    T.IsLevelOrNeck U R p y v φ Q ↔
      (∃ l q, Tendsto (fun n ↦ R l (φ n) (y (φ n))) atTop (𝓝 q) ∧
        (∀ c, T.parent c = Option.some l → T.w c ≠ q) ∧ v = U l (equivRealProdCLM.symm q)) ∨
      ∃ m l, T.parent m = Option.some l ∧ Tendsto (fun n ↦ R l (φ n) (y (φ n))) atTop (𝓝 (T.w m)) ∧
        (∀ᶠ n in atTop, R l (φ n) (y (φ n)) ≠ p m (φ n)) ∧
        Tendsto (fun n ↦ p m (φ n)) atTop (𝓝 (T.w m)) ∧ v = U m ∞ ∧ Q m := by
  constructor
  · rintro (⟨l, q, h₁, h₂, h₃⟩ | ⟨m, l, h₁, h₂, h₃, h₄, h₅, h₆⟩)
    exacts [.inl ⟨l, q, h₁, h₂, h₃⟩, .inr ⟨m, l, h₁, h₂, h₃, h₄, h₅, h₆⟩]
  · rintro (⟨l, q, h₁, h₂, h₃⟩ | ⟨m, l, h₁, h₂, h₃, h₄, h₅, h₆⟩)
    exacts [.level l q h₁ h₂ h₃, .neck m l h₁ h₂ h₃ h₄ h₅ h₆]

/-- **Sorting points by their level or neck data.** Let `R` be readings of points at the levels
of `T`, eventually injective on the finite points, `p` centres of the levels, and `y k`, for `k`
in a finite type, points of the Riemann sphere, eventually pairwise distinct. Assume that along
`φ`, which tends to `∞`, each `y k` tends to `∞`, or is eventually finite and has level or neck
data with the value `v k`, the level of its neck, if it has one, having the property `Q k`
(`IsLevelOrNeck`).

Then there is a number `N` such that along `ν ↦ φ (ν + N)` the points split into three disjoint
parts (`IsLevelsAndNecks`): those outside `s` and `t`, tending to `∞`; those of `s`, on levels,
distinct points on one level having distinct readings at every step; and those of `t`, in necks,
the centre of a level and the readings of the points in its neck being pairwise distinct at every
step; and each `a` of `t` lies in the neck above a level `n a` with the property `Q a`. -/
theorem exists_isLevelsAndNecks_of_isLevelOrNeck {X : Type*} {U : T.ι → OnePoint ℂ → X}
    {R : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ} {p : T.ι → ℕ → ℝ × ℝ}
    (hRinj : ∀ᶠ n in atTop, ∀ l, InjOn (R l n) {y | y ≠ ∞}) {κ : Type*} [Finite κ]
    {y : κ → ℕ → OnePoint ℂ} {v : κ → X} (hy : ∀ᶠ ν in atTop, Injective (y · ν)) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {Q : κ → T.ι → Prop}
    (hk : ∀ k, Tendsto (fun n ↦ y k (φ n)) atTop (𝓝 ∞) ∨
      ((∀ᶠ n in atTop, y k (φ n) ≠ ∞) ∧ T.IsLevelOrNeck U R p (y k) (v k) φ (Q k))) :
    ∃ (N : ℕ) (s t : Set κ) (l : s → T.ι) (q : s → ℝ × ℝ) (n m : t → T.ι),
      T.IsLevelsAndNecks U R p y v (fun ν ↦ φ (ν + N)) s t l q n m ∧ ∀ a : t, Q a (n a) := by
  classical
  -- Sort the points: those tending to `∞`, those on a level, and those in a neck.
  let Inf (k : κ) : Prop := Tendsto (fun n ↦ y k (φ n)) atTop (𝓝 ∞)
  let Lev (k : κ) : Prop := ∃ l q, Tendsto (fun n ↦ R l (φ n) (y k (φ n))) atTop (𝓝 q) ∧
    (∀ c, T.parent c = Option.some l → T.w c ≠ q) ∧ v k = U l (equivRealProdCLM.symm q)
  let s : Set κ := {k | ¬ Inf k ∧ Lev k}
  let t : Set κ := {k | ¬ Inf k ∧ ¬ Lev k}
  have hs (b : s) : ¬ Inf b ∧ Lev b := b.property
  have ht (a : t) : ¬ Inf a ∧ ¬ Lev a := a.property
  have hfin (k : κ) (hk' : ¬ Inf k) : ∀ᶠ n in atTop, y k (φ n) ≠ ∞ :=
    ((hk k).resolve_left hk').1
  choose l q hlq using fun b : s ↦ (hs b).2
  choose n m hnm using fun a : t ↦
    (isLevelOrNeck_iff.1 ((hk a).resolve_left (ht a).1).2).resolve_left (ht a).2
  -- Along `φ`, from some step on, everything holds at every step.
  have hgood : ∀ᶠ ν in atTop, (∀ l, InjOn (R l (φ ν)) {y | y ≠ ∞}) ∧ Injective (y · (φ ν)) ∧
      (∀ k, ¬ Inf k → y k (φ ν) ≠ ∞) ∧ ∀ a : t, R (m a) (φ ν) (y a (φ ν)) ≠ p (n a) (φ ν) := by
    refine (hφ.eventually hRinj).and ((hφ.eventually hy).and
      ((eventually_all.2 fun k ↦ ?_).and (eventually_all.2 fun a ↦ (hnm a).2.2.1)))
    by_cases hk' : Inf k
    · exact .of_forall fun _ h ↦ (h hk').elim
    · exact (hfin k hk').mono fun _ h _ ↦ h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hgood
  have hN' (ν : ℕ) := hN (ν + N) (Nat.le_add_left N ν)
  have hshift := tendsto_add_atTop_nat N
  refine ⟨N, s, t, l, q, n, m, ⟨disjoint_left.2 fun k hs ht ↦ ht.2 hs.2, fun k hks hkt ↦ ?_,
    ⟨fun ν b b' hl heq ↦ ?_, fun b ↦ (hlq b).1.comp hshift, fun b ↦ (hlq b).2.1,
      fun b ↦ (hlq b).2.2⟩,
    fun a ↦ (hnm a).1, fun a ↦ (hnm a).2.2.2.2.1, ⟨fun j ν ↦ ?_,
      fun a ↦ (hnm a).2.2.2.1.comp hshift, fun a ↦ (hnm a).2.1.comp hshift⟩⟩,
    fun a ↦ (hnm a).2.2.2.2.2⟩
  · have hk' : Inf k := by_contra fun hk' ↦
      if hL : Lev k then hks ⟨hk', hL⟩ else hkt ⟨hk', hL⟩
    exact hk'.comp hshift
  · obtain ⟨hI, hyI, hF, -⟩ := hN' ν
    rw [← hl] at heq
    exact Subtype.ext (hyI (hI (l b) (hF b (hs b).1) (hF b' (hs b').1) heq))
  · obtain ⟨hI, hyI, hF, hne⟩ := hN' ν
    rintro (_ | ⟨a, ha⟩) (_ | ⟨a', rfl⟩) heq
    · rfl
    · exact (hne a' heq.symm).elim
    · exact (hne a (ha ▸ heq)).elim
    · have heq' : R (m a) (φ (ν + N)) (y a (φ (ν + N))) =
          R (m a') (φ (ν + N)) (y a' (φ (ν + N))) := heq
      have hm : m a = m a' :=
        Option.some_injective _ (by rw [← (hnm a).1, ← (hnm a').1, ha])
      rw [hm] at heq'
      exact congrArg Option.some (Subtype.ext (Subtype.ext
        (hyI (hI (m a') (hF a (ht a).1) (hF a' (ht a').1) heq'))))

end SymplecticGeometry.Floer.BubbleLevelTree

namespace TauCeti.SmoothTwoForm.BubbleTreeLevels

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F] {ω : SmoothTwoForm I M}
  {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M} {e : M → F}
  {u : ℕ → ℝ × ℝ → M} {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ}
  {ε₀ : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ}

/-- **Points placed in a tree of levels, sorted onto its levels and into its necks.** Let `S` be
a tree of levels whose scales are eventually nonzero, with maps `U` of its levels, and `Y l`,
for `l` in a finite type, points of the plane, eventually pairwise distinct, that converge along
`φ`, which tends to `∞`. Assume that along `φ` each `Y l` with the value `v l` is placed in `S`
(`IsLevelOrNeckLimit`, with `f = id`).

Then there is a number `N` such that along `ν ↦ φ (ν + N)`:

* the points of the set `r` fall in the neck above the root of `S`: their readings at the root
  tend to `∞`, and their values are the value of `U S.root` at `∞`;
* the others split into a set `s` and a set `t` with the data `BubbleLevelTree.IsLevelsAndNecks`
  of `S`, for the points `Y l` seen as finite points of the Riemann sphere, their readings
  `S.levelCoord` at the levels of `S`, and the centres `S.s'` of the levels;
* the readings of each point `a` of `t` at the level `nt a` above whose neck it falls tend to
  `∞`. -/
theorem exists_isLevelsAndNecks_of_isLevelOrNeckLimit
    (S : BubbleTreeLevels ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) {U : S.ι → OnePoint ℂ → M}
    (hε : ∀ i, ∀ᶠ n in atTop, S.ε i n ≠ 0) {κ : Type*} [Finite κ] {Y : κ → ℕ → ℝ × ℝ}
    {v : κ → M} (hY : ∀ᶠ n in atTop, Injective (Y · n)) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {c : κ → ℝ × ℝ}
    (hc : ∀ l, Tendsto (fun n ↦ Y l (φ n)) atTop (𝓝 (c l)))
    (h : ∀ l, S.IsLevelOrNeckLimit S.toBubbleLevelTree U id φ (Y l) (v l)) :
    ∃ N : ℕ, ∃ r : Set κ,
      (∀ l ∈ r, Tendsto (fun ν ↦ ‖S.levelCoord S.root (φ (ν + N)) (Y l (φ (ν + N)))‖) atTop
        atTop ∧ v l = U S.root ∞) ∧
      ∃ (s t : Set {l // l ∉ r}) (j : s → S.ι) (q : s → ℝ × ℝ) (nt mt : t → S.ι),
        (∀ k, k ∈ s ∨ k ∈ t) ∧
        S.toBubbleLevelTree.IsLevelsAndNecks U
          (fun i ν y ↦ S.levelCoord i ν (equivRealProdCLM (affineChart y))) S.s'
          (fun (k : {l // l ∉ r}) ν ↦ (equivRealProdCLM.symm (Y k ν) : OnePoint ℂ))
          (fun k : {l // l ∉ r} ↦ v k)
          (fun ν ↦ φ (ν + N)) s t j q nt mt ∧
        ∀ a : t, Tendsto (fun ν ↦ ‖S.levelCoord (nt a) (φ (ν + N)) (Y a (φ (ν + N)))‖) atTop
          atTop := by
  classical
  -- The points in the neck above the root.
  set r : Set κ := {l | Tendsto (fun n ↦ ‖S.levelCoord S.root (φ n) (Y l (φ n))‖) atTop atTop ∧
    v l = U S.root ∞}
  set R : S.ι → ℕ → OnePoint ℂ → ℝ × ℝ :=
    fun i n y ↦ S.levelCoord i n (equivRealProdCLM (affineChart y)) with hRdef
  have hR (i : S.ι) (n : ℕ) (y : ℝ × ℝ) :
      R i n (equivRealProdCLM.symm y : OnePoint ℂ) = S.levelCoord i n y := by
    simp only [hRdef, affineChart_coe, ContinuousLinearEquiv.apply_symm_apply]
  -- Eventually, every reading is injective on the finite points.
  have hRinj : ∀ᶠ n in atTop, ∀ i, InjOn (R i n) {y | y ≠ ∞} :=
    eventually_all.2 fun i ↦ S.eventually_injOn_levelCoord_affineChart (hε i)
  have hy : ∀ᶠ n in atTop,
      Injective fun l : {l // l ∉ r} ↦ (equivRealProdCLM.symm (Y l n) : OnePoint ℂ) :=
    hY.mono fun _ hn _ _ h ↦
      Subtype.ext (hn (isOpenEmbedding_coe_equivRealProdCLM_symm.injective h))
  -- Each point outside `r` is on a level or in the neck above a level with a parent, at which
  -- its readings tend to `∞`.
  have hk (l : {l // l ∉ r}) :
      Tendsto (fun n ↦ (equivRealProdCLM.symm (Y l (φ n)) : OnePoint ℂ)) atTop (𝓝 ∞) ∨
      ((∀ᶠ n in atTop, (equivRealProdCLM.symm (Y l (φ n)) : OnePoint ℂ) ≠ ∞) ∧
        S.IsLevelOrNeck U R S.s' (fun n ↦ equivRealProdCLM.symm (Y l n)) (v l) φ
          fun j ↦ Tendsto (fun n ↦ ‖S.levelCoord j (φ n) (Y l (φ n))‖) atTop atTop) := by
    refine .inr ⟨.of_forall fun _ ↦ coe_ne_infty _, ?_⟩
    -- With `f = id`, every child of a level of `S` is a child of that level.
    rcases (h l).exists_level_or_neck hφ (.refl S.toBubbleLevelTree) with
      ⟨i, q, hi, hq, hv⟩ | ⟨hroot, hv, -⟩ | ⟨i, j, hij, -, -, hi, hj, hne, hdiv, hv⟩
    · exact .level i q (by simpa only [hR] using hi) hq hv
    · exact (l.property ⟨hroot, hv⟩).elim
    · exact .neck j i hij (by simpa only [hR] using hi) (by simpa only [hR] using hne) hj hv
        hdiv
  obtain ⟨N, s, t, l', q, n, m, hD, hdiv⟩ :=
    SymplecticGeometry.Floer.BubbleLevelTree.exists_isLevelsAndNecks_of_isLevelOrNeck
      (T := S.toBubbleLevelTree) (U := U) (p := S.s') (v := fun l : {l // l ∉ r} ↦ v l)
      hRinj hy hφ hk
  have hshift := tendsto_add_atTop_nat N
  refine ⟨N, r, fun l hl ↦ ⟨hl.1.comp hshift, hl.2⟩, s, t, l', q, n, m, fun l ↦ ?_, hD,
    fun a ↦ (hdiv a).comp hshift⟩
  -- No point tends to `∞`, since every point converges in the plane.
  by_contra hst
  rw [not_or] at hst
  have hc' : Tendsto (fun ν ↦ (equivRealProdCLM.symm (Y l (φ (ν + N))) : OnePoint ℂ)) atTop
      (𝓝 (equivRealProdCLM.symm (c l) : OnePoint ℂ)) :=
    tendsto_coe_equivRealProdCLM_symm ((hc l).comp hshift)
  exact coe_ne_infty _ (tendsto_nhds_unique hc' (hD.tendsto_infty l hst.1 hst.2))

/-- **Points placed in a tree of levels are sorted by the limits of their readings.** Take the
setting of `exists_isLevelsAndNecks_of_isLevelOrNeckLimit`, with `φ` strictly increasing and the
property `P` of roots kept along subsequences. Then the number `N` and the sorting that it gives
can be chosen so that, moreover, the limits of the readings of a point along
`ν ↦ φ (ψ ν + N)`, for any strictly increasing `ψ`, fix its place:

* if its readings at a level `o` tend to a point `w ∉ S.Z o`, it is in `s`, on the level `o`
  at the point `w`;
* if its readings at the root of `S` tend to `∞`, it is in `r`;
* if its readings at the parent `p` of a level `o` tend to `S.w o`, and those at `o` to `∞`, it
  is in `t`, in the neck above `o`.

A moving point is seen at one place of one level at most
(`eq_and_eq_of_tendsto_levelCoord`), falls in no neck if it is seen so
(`not_tendsto_levelCoord_of_tendsto_norm_levelCoord`), and falls in one neck at most
(`eq_of_tendsto_norm_levelCoord`); these apply to the levels of `S` read along
`ν ↦ φ (ψ ν + N)` (`compStrictMono`), and the sorting along `ν ↦ φ (ν + N)` holds along this
further subsequence too. -/
theorem exists_isLevelsAndNecks_of_isLevelOrNeckLimit_of_strictMono
    (S : BubbleTreeLevels ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) {U : S.ι → OnePoint ℂ → M}
    (hP : ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ →
      ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w)
    (hε : ∀ i, ∀ᶠ n in atTop, S.ε i n ≠ 0) {κ : Type*} [Finite κ] {Y : κ → ℕ → ℝ × ℝ}
    {v : κ → M} (hY : ∀ᶠ n in atTop, Injective (Y · n)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {c : κ → ℝ × ℝ} (hc : ∀ l, Tendsto (fun n ↦ Y l (φ n)) atTop (𝓝 (c l)))
    (h : ∀ l, S.IsLevelOrNeckLimit S.toBubbleLevelTree U id φ (Y l) (v l)) :
    ∃ N : ℕ, ∃ r : Set κ,
      (∀ l ∈ r, Tendsto (fun ν ↦ ‖S.levelCoord S.root (φ (ν + N)) (Y l (φ (ν + N)))‖) atTop
        atTop ∧ v l = U S.root ∞) ∧
      ∃ (s t : Set {l // l ∉ r}) (j : s → S.ι) (q : s → ℝ × ℝ) (nt mt : t → S.ι),
        (∀ k, k ∈ s ∨ k ∈ t) ∧
        S.toBubbleLevelTree.IsLevelsAndNecks U
          (fun i ν y ↦ S.levelCoord i ν (equivRealProdCLM (affineChart y))) S.s'
          (fun (k : {l // l ∉ r}) ν ↦ (equivRealProdCLM.symm (Y k ν) : OnePoint ℂ))
          (fun k : {l // l ∉ r} ↦ v k)
          (fun ν ↦ φ (ν + N)) s t j q nt mt ∧
        (∀ a : t, Tendsto (fun ν ↦ ‖S.levelCoord (nt a) (φ (ν + N)) (Y a (φ (ν + N)))‖) atTop
          atTop) ∧
        (∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ l (o : S.ι) (w : ℝ × ℝ), w ∉ S.Z o →
          Tendsto (fun ν ↦ S.levelCoord o (φ (ψ ν + N)) (Y l (φ (ψ ν + N)))) atTop (𝓝 w) →
          ∃ (hl : l ∉ r) (hs : ⟨l, hl⟩ ∈ s), j ⟨_, hs⟩ = o ∧ q ⟨_, hs⟩ = w) ∧
        (∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ l,
          Tendsto (fun ν ↦ ‖S.levelCoord S.root (φ (ψ ν + N)) (Y l (φ (ψ ν + N)))‖) atTop
            atTop → l ∈ r) ∧
        ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ l (o p : S.ι), S.parent o = Option.some p →
          Tendsto (fun ν ↦ S.levelCoord p (φ (ψ ν + N)) (Y l (φ (ψ ν + N)))) atTop
            (𝓝 (S.w o)) →
          Tendsto (fun ν ↦ ‖S.levelCoord o (φ (ψ ν + N)) (Y l (φ (ψ ν + N)))‖) atTop atTop →
          ∃ (hl : l ∉ r) (ht : ⟨l, hl⟩ ∈ t), nt ⟨_, ht⟩ = o := by
  obtain ⟨N, r, hr, s, t, j, q, nt, mt, hst, hD, hdiv⟩ :=
    S.exists_isLevelsAndNecks_of_isLevelOrNeckLimit hε hY hφ.tendsto_atTop hc h
  refine ⟨N, r, hr, s, t, j, q, nt, mt, hst, hD, hdiv, ?_⟩
  -- The three places, for one further subsequence `ψ` and one point at a time.
  simp only [← imp_and, ← forall_and]
  intro ψ hψ
  -- The levels of `S` read along the further subsequence, to which the lemmas on the place of a
  -- moving point apply.
  have hφ' : StrictMono fun ν ↦ φ (ψ ν + N) :=
    (hφ.comp fun _ _ h ↦ Nat.add_lt_add_right h N).comp hψ
  have hψ' := hψ.tendsto_atTop
  let S' := S.compStrictMono hφ' (hP hφ')
  have hε' (i : S.ι) : ∀ᶠ ν in atTop, S'.ε i ν ≠ 0 := by
    simpa [S', compStrictMono_ε] using hφ'.tendsto_atTop.eventually (hε i)
  have hroot (Z : ℕ → ℝ × ℝ) (i : S.ι) (hi : S'.parent S.root = Option.some i) :
      Tendsto (fun ν ↦ S'.levelCoord i ν (Z ν)) atTop (𝓝 (S'.w S.root)) := by
    simp [S', SymplecticGeometry.Floer.BubbleLevelTree.parent_root] at hi
  -- The data of the points on levels, in necks and in the neck at the root, read by `S'`.
  have hsT (b : s) : Tendsto (fun ν ↦ S'.levelCoord (j b) ν (Y b (φ (ψ ν + N)))) atTop
      (𝓝 (q b)) := by
    simpa [S', affineChart_coe, comp_def] using (hD.isLevelData.tendsto b).comp hψ'
  have hsw (b : s) (c : S.ι) (hc : S'.parent c = Option.some (j b)) : S'.w c ≠ q b :=
    hD.isLevelData.w_ne b c (by simpa [S'] using hc)
  have htT (a : t) (i : S.ι) (hi : S'.parent (nt a) = Option.some i) :
      Tendsto (fun ν ↦ S'.levelCoord i ν (Y a (φ (ψ ν + N)))) atTop (𝓝 (S'.w (nt a))) := by
    have hi' : i = mt a := Option.some_injective _
      ((show Option.some i = S.parent (nt a) by simpa [S'] using hi.symm).trans (hD.parent_eq a))
    simpa [S', affineChart_coe, hi', comp_def] using (hD.isNeckData.tendsto a).comp hψ'
  have htn (a : t) :
      Tendsto (fun ν ↦ ‖S'.levelCoord (nt a) ν (Y a (φ (ψ ν + N)))‖) atTop atTop := by
    simpa [S', comp_def] using (hdiv a).comp hψ'
  have hrT (l : κ) (hl : l ∈ r) :
      Tendsto (fun ν ↦ ‖S'.levelCoord S.root ν (Y l (φ (ψ ν + N)))‖) atTop atTop := by
    simpa [S', comp_def] using (hr l hl).1.comp hψ'
  -- Each point falls in the neck at the root, on a level, or in a neck above a level.
  have hcases (l : κ) : l ∈ r ∨ ∃ hl : l ∉ r, (⟨l, hl⟩ : {l // l ∉ r}) ∈ s ∨ ⟨l, hl⟩ ∈ t := by
    by_cases hl : l ∈ r
    · exact .inl hl
    · exact .inr ⟨hl, hst ⟨l, hl⟩⟩
  refine fun l ↦ ⟨fun o w hw hlim ↦ ?_, fun hlim ↦ ?_, fun o p hop hlim hdiv' ↦ ?_⟩
  · -- A point seen at a level `o` off its bubbling points is on that level.
    have hlim' : Tendsto (fun ν ↦ S'.levelCoord o ν (Y l (φ (ψ ν + N)))) atTop (𝓝 w) := by
      simpa [S'] using hlim
    have hw' (c : S.ι) (hc : S'.parent c = Option.some o) : S'.w c ≠ w := fun e ↦
      hw (by simpa [S'] using e ▸ S'.mapsTo_w o hc)
    rcases hcases l with hl | ⟨hl, hs | ht⟩
    · exact (S'.not_tendsto_levelCoord_of_tendsto_norm_levelCoord hε' (hrT l hl) (hroot _) hw'
        hlim').elim
    · obtain ⟨h₁, h₂⟩ := S'.eq_and_eq_of_tendsto_levelCoord hε' (hsT ⟨_, hs⟩) hlim'
        (hsw ⟨_, hs⟩) hw'
      exact ⟨hl, hs, h₁, h₂⟩
    · exact (S'.not_tendsto_levelCoord_of_tendsto_norm_levelCoord hε' (htn ⟨_, ht⟩)
        (htT ⟨_, ht⟩) hw' hlim').elim
  · -- A point whose readings at the root tend to `∞` is in the neck at the root.
    have hlim' : Tendsto (fun ν ↦ ‖S'.levelCoord S.root ν (Y l (φ (ψ ν + N)))‖) atTop atTop := by
      simpa [S'] using hlim
    rcases hcases l with hl | ⟨hl, hs | ht⟩
    · exact hl
    · exact (S'.not_tendsto_levelCoord_of_tendsto_norm_levelCoord hε' hlim' (hroot _)
        (hsw ⟨_, hs⟩) (hsT ⟨_, hs⟩)).elim
    · have h := S'.eq_of_tendsto_norm_levelCoord hε' hlim' (hroot _) (htn ⟨_, ht⟩)
        (htT ⟨_, ht⟩)
      have hpar := hD.parent_eq ⟨_, ht⟩
      rw [← h, SymplecticGeometry.Floer.BubbleLevelTree.parent_root] at hpar
      exact (Option.some_ne_none _ hpar.symm).elim
  · -- A point in the neck above a level `o` with a parent is in that neck.
    have hlim' : Tendsto (fun ν ↦ S'.levelCoord p ν (Y l (φ (ψ ν + N)))) atTop (𝓝 (S'.w o)) := by
      simpa [S'] using hlim
    have hdiv'' : Tendsto (fun ν ↦ ‖S'.levelCoord o ν (Y l (φ (ψ ν + N)))‖) atTop atTop := by
      simpa [S'] using hdiv'
    have hp (i : S.ι) (hi : S'.parent o = Option.some i) :
        Tendsto (fun ν ↦ S'.levelCoord i ν (Y l (φ (ψ ν + N)))) atTop (𝓝 (S'.w o)) := by
      have hi' : i = p := Option.some_injective _
        ((show Option.some i = S.parent o by simpa [S'] using hi.symm).trans hop)
      exact hi' ▸ hlim'
    rcases hcases l with hl | ⟨hl, hs | ht⟩
    · have h := S'.eq_of_tendsto_norm_levelCoord hε' (hrT l hl) (hroot _) hdiv'' hp
      rw [← h, SymplecticGeometry.Floer.BubbleLevelTree.parent_root] at hop
      exact (Option.some_ne_none _ hop.symm).elim
    · exact (S'.not_tendsto_levelCoord_of_tendsto_norm_levelCoord hε' hdiv'' hp (hsw ⟨_, hs⟩)
        (hsT ⟨_, hs⟩)).elim
    · exact ⟨hl, ht, S'.eq_of_tendsto_norm_levelCoord hε' (htn ⟨_, ht⟩) (htT ⟨_, ht⟩) hdiv'' hp⟩

end TauCeti.SmoothTwoForm.BubbleTreeLevels

end
