/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.LevelOrNeck
public import SymplecticGeometry.Geometry.Symplectic.Floer.Rescaling.Tree.ConvergentRoot
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentChildren
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Centre
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint

/-!
# The level and neck data of all the children of a sphere component

Let `T : SymplecticGeometry.Floer.BubbleLevelTree w₀`, with spheres `U`, be the tree of a sphere
component's limit, with trees of levels `SA z` and `SB z` hanging from its root, embedded by maps
`fA z` and `fB z` of their levels, as `SphereBubbleTreeLimit.exists_bubbleLevelTree`
(`Graft.lean`) gives them. Let finitely many children of the sphere component have points `y k`,
each of which, along a subsequence `φ`, tends to `∞` or falls under one of the last three cases
of `Trajectory.exists_pos_forall_exists_strictMono_level_of_bubbleLevelTree`
(`SphereComponentChildren.lean`).

This file sorts the children into those whose points tend to `∞`, those on a level of `T` and
those in a neck of `T`, along one subsequence, with the data that
`BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees`
(`BubbleTreeHang/Necks.lean`) takes: the points of distinct children on one level are distinct at
every step, and so are, in a neck, the points of its children and its centre.

## Proof

The readings `R l` of points at the levels of `T` are defined by `Function.extend` along the
injective map from the levels of all `SA z` and `SB z` to those of `T`, with the affine chart at
the other levels, among them the root; the centres are one function `p` on the levels of `T`
(`exists_centre_sumElim_sigma`, `Centre.lean`). Each child gets its level or neck data from
`exists_level_or_neck` (`LevelOrNeck.lean`). At each step where the scales of the levels are
nonzero, every reading `R l` is injective on the finite points
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.levelCoord_injective`, `MovingPoint.lean`), since the
affine chart is injective there and the chart at `∞` is `w ↦ w⁻¹` on `ℂ`. The points of the
children other than those tending to `∞` are eventually finite, and the points of distinct
children are eventually distinct; and in a neck, the points eventually avoid its centre. All of
this holds after finitely many steps, which are dropped from `φ`.

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit`:

* `exists_reading_injOn`: readings of points at the levels of `T`, eventually injective on the
  finite points;
* `exists_levels_and_necks_of_level_or_neck`: children with level or neck data, sorted along one
  subsequence;
* `exists_levels_and_necks`: the children sorted into those tending to `∞`, those on a level and
  those in a neck of `T`, with the data of
  `BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees`.

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `exists_pos_forall_exists_strictMono_levels_and_necks`: the same from the setting of
  `exists_pos_forall_exists_strictMono_level_of_bubbleLevelTree`, for distinct children.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function OnePoint Set Topology
open Complex (equivRealProdCLM)
open SymplecticGeometry (IsConvergentRoot)
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure)

namespace SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
  {e : M → F} {uA uB : ℕ → ℝ × ℝ → M} {A B : Type*} {zA : A → ℝ × ℝ} {zB : B → ℝ × ℝ}
  {w₀ : ℝ × ℝ} {T : BubbleLevelTree w₀}

/-- **Readings of points at the levels of `T`.** Let trees `SA z` and `SB z`, whose levels
converge about their points (`IsConvergentRoot`), map to the levels of `T` by `fA z` and `fB z`,
the map from the levels of all of them being injective and missing the root of `T`. Then there are
readings `R l n` of the points of the Riemann sphere at the levels `l` of `T` and the steps `n`:
the affine chart at the root of `T`, the level coordinates of `i` of the reading in the affine
chart at `fA z i`, and those of the reading in the chart at `∞` at `fB z i`. From some step on,
every `R l n` is injective on the finite points. -/
theorem exists_reading_injOn {s₀A : A → ℕ → ℝ × ℝ} {ε₀A : A → ℕ → ℝ} {s₀B : B → ℕ → ℝ × ℝ}
    {ε₀B : B → ℕ → ℝ} {mA : A → ℝ} {mB : B → ℝ}
    (SA : (z : A) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uA (IsConvergentRoot (zA z))
      (s₀A z) (ε₀A z) (zA z) (mA z))
    (SB : (z : B) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uB (IsConvergentRoot (zB z))
      (s₀B z) (ε₀B z) (zB z) (mB z))
    {fA : ∀ z, (SA z).ι → T.ι} {fB : ∀ z, (SB z).ι → T.ι}
    (hinj : Injective (Sum.elim (fun x : Σ z, (SA z).ι ↦ fA x.1 x.2)
      fun x : Σ z, (SB z).ι ↦ fB x.1 x.2))
    (hroot : T.root ∉ range (Sum.elim (fun x : Σ z, (SA z).ι ↦ fA x.1 x.2)
      fun x : Σ z, (SB z).ι ↦ fB x.1 x.2)) :
    ∃ R : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ,
      (∀ n y, R T.root n y = equivRealProdCLM (affineChart y)) ∧
      (∀ z i n y, R (fA z i) n y = (SA z).levelCoord i n (equivRealProdCLM (affineChart y))) ∧
      (∀ z i n y, R (fB z i) n y = (SB z).levelCoord i n (equivRealProdCLM (invChart y))) ∧
      ∀ᶠ n in atTop, ∀ l, InjOn (R l n) {y | y ≠ ∞} := by
  classical
  set f := Sum.elim (fun x : Σ z, (SA z).ι ↦ fA x.1 x.2) fun x : Σ z, (SB z).ι ↦ fB x.1 x.2
  -- The readings of points at the levels of `T`.
  let R : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ := extend f (Sum.elim
    (fun x n y ↦ (SA x.1).levelCoord x.2 n (equivRealProdCLM (affineChart y)))
    fun x n y ↦ (SB x.1).levelCoord x.2 n (equivRealProdCLM (invChart y)))
    fun _ _ y ↦ equivRealProdCLM (affineChart y)
  have hR (n : ℕ) (y : OnePoint ℂ) : R T.root n y = equivRealProdCLM (affineChart y) := by
    rw [show R T.root = _ from extend_apply' _ _ _ fun ⟨x, hx⟩ ↦ hroot ⟨x, hx⟩]
  have hRA (z : A) (i : (SA z).ι) (n : ℕ) (y : OnePoint ℂ) :
      R (fA z i) n y = (SA z).levelCoord i n (equivRealProdCLM (affineChart y)) := by
    simp only [R]
    rw [show fA z i = f (.inl ⟨z, i⟩) from rfl, hinj.extend_apply, Sum.elim_inl]
  have hRB (z : B) (i : (SB z).ι) (n : ℕ) (y : OnePoint ℂ) :
      R (fB z i) n y = (SB z).levelCoord i n (equivRealProdCLM (invChart y)) := by
    simp only [R]
    rw [show fB z i = f (.inr ⟨z, i⟩) from rfl, hinj.extend_apply, Sum.elim_inr]
  -- Eventually, every reading is injective on the finite points.
  have haff : InjOn (fun y ↦ equivRealProdCLM (affineChart y)) {y | y ≠ ∞} := fun y hy y' hy' h ↦
    affineChart.injOn (by simpa using hy) (by simpa using hy') (equivRealProdCLM.injective h)
  have hinv : InjOn (fun y ↦ equivRealProdCLM (invChart y)) {y | y ≠ ∞} := fun y hy y' hy' h ↦
    haff hy hy' (by simp only [← inv_invChart, equivRealProdCLM.injective h])
  have hRinj : ∀ᶠ n in atTop, ∀ l, InjOn (R l n) {y | y ≠ ∞} := by
    refine eventually_all.2 fun l ↦ ?_
    by_cases hl : ∃ x, f x = l
    · obtain ⟨⟨z, i⟩ | ⟨z, i⟩, rfl⟩ := hl
      · filter_upwards [(SA z).eventually_ε_mul_ε'_ne_zero
          (((SA z).prop i).eventually_pos.mono fun _ h ↦ h.ne')] with n hn y hy y' hy' heq
        simp only [f, Sum.elim_inl, hRA] at heq
        exact haff hy hy' ((SA z).levelCoord_injective hn heq)
      · filter_upwards [(SB z).eventually_ε_mul_ε'_ne_zero
          (((SB z).prop i).eventually_pos.mono fun _ h ↦ h.ne')] with n hn y hy y' hy' heq
        simp only [f, Sum.elim_inr, hRB] at heq
        exact hinv hy hy' ((SB z).levelCoord_injective hn heq)
    · refine .of_forall fun n ↦ ?_
      rw [show R l = _ from extend_apply' _ _ _ hl]
      exact haff
  exact ⟨R, hR, hRA, hRB, hRinj⟩

/-- **Sorting the children by their level or neck data.** Let `R` be readings of points at the
levels of `T`, eventually injective on the finite points, `p` centres of the levels, and `y k`, for
`k` in a finite type, points of the Riemann sphere, eventually pairwise distinct. Assume that along
`φ`, which tends to `∞`, each `y k` tends to `∞`, or is eventually finite and either has readings
at a level `l` tending to a point `q` at which no child of `l` is found, with `v k` the value of
`U l` at `q`, or has readings at the parent `l` of a level `m` that tend, as the centres `p m` do,
to `T.w m` and eventually miss `p m`, with `v k = U m ∞`.

Then there is a number `N` such that along `ν ↦ φ (ν + N)` the children split into three disjoint
parts, as in `exists_levels_and_necks`: those outside `s` and `t`, tending to `∞`; those of `s`,
on levels, distinct children on one level having distinct readings at every step; and those of
`t`, in necks, the centre of a level and the readings of the children in its neck being pairwise
distinct at every step. -/
theorem exists_levels_and_necks_of_level_or_neck {X : Type*} {U : T.ι → OnePoint ℂ → X}
    {R : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ} {p : T.ι → ℕ → ℝ × ℝ}
    (hRinj : ∀ᶠ n in atTop, ∀ l, InjOn (R l n) {y | y ≠ ∞}) {κ : Type*} [Finite κ]
    {y : κ → ℕ → OnePoint ℂ} {v : κ → X} (hy : ∀ᶠ ν in atTop, Injective (y · ν)) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hk : ∀ k, Tendsto (fun n ↦ y k (φ n)) atTop (𝓝 ∞) ∨
      ((∀ᶠ n in atTop, y k (φ n) ≠ ∞) ∧
        ((∃ l q, Tendsto (fun n ↦ R l (φ n) (y k (φ n))) atTop (𝓝 q) ∧
          (∀ c, T.parent c = Option.some l → T.w c ≠ q) ∧ v k = U l (equivRealProdCLM.symm q)) ∨
        ∃ m l, T.parent m = Option.some l ∧
          Tendsto (fun n ↦ R l (φ n) (y k (φ n))) atTop (𝓝 (T.w m)) ∧
          (∀ᶠ n in atTop, R l (φ n) (y k (φ n)) ≠ p m (φ n)) ∧
          Tendsto (fun n ↦ p m (φ n)) atTop (𝓝 (T.w m)) ∧ v k = U m ∞))) :
    ∃ N : ℕ, ∃ s t : Set κ, Disjoint s t ∧
      (∀ k ∉ s, k ∉ t → Tendsto (fun ν ↦ y k (φ (ν + N))) atTop (𝓝 ∞)) ∧
      (∃ (l : s → T.ι) (q : s → ℝ × ℝ),
        (∀ ν (b b' : s), l b = l b' →
          R (l b) (φ (ν + N)) (y b (φ (ν + N))) = R (l b') (φ (ν + N)) (y b' (φ (ν + N))) →
          b = b') ∧
        (∀ b : s, Tendsto (fun ν ↦ R (l b) (φ (ν + N)) (y b (φ (ν + N)))) atTop (𝓝 (q b))) ∧
        (∀ (b : s) j, T.parent j = Option.some (l b) → T.w j ≠ q b) ∧
        ∀ b : s, v b = U (l b) (equivRealProdCLM.symm (q b))) ∧
      ∃ n m : t → T.ι, (∀ a : t, T.parent (n a) = Option.some (m a)) ∧
        (∀ j ν, Injective fun x : Option {a // n a = j} ↦
          x.elim (p j (φ (ν + N))) fun a ↦ R (m a.val) (φ (ν + N)) (y a.val (φ (ν + N)))) ∧
        (∀ a : t, Tendsto (fun ν ↦ p (n a) (φ (ν + N))) atTop (𝓝 (T.w (n a)))) ∧
        (∀ a : t, Tendsto (fun ν ↦ R (m a) (φ (ν + N)) (y a (φ (ν + N)))) atTop
          (𝓝 (T.w (n a)))) ∧
        ∀ a : t, v a = U (n a) ∞ := by
  classical
  -- The partition of the children.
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
  choose n m hnm using fun a : t ↦ ((hk a).resolve_left (ht a).1).2.resolve_left (ht a).2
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
  refine ⟨N, s, t,
    disjoint_left.2 fun k hs ht ↦ ht.2 hs.2, fun k hks hkt ↦ ?_, ⟨l, q, fun ν b b' hl heq ↦ ?_,
    fun b ↦ (hlq b).1.comp hshift, fun b ↦ (hlq b).2.1, fun b ↦ (hlq b).2.2⟩,
    n, m, fun a ↦ (hnm a).1, fun j ν ↦ ?_, fun a ↦ (hnm a).2.2.2.1.comp hshift,
    fun a ↦ (hnm a).2.1.comp hshift, fun a ↦ (hnm a).2.2.2.2⟩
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



/-- **The level and neck data of all the children of a sphere component.** Take the setting of
`exists_level_or_neck`, with trees `SA z` and `SB z` whose levels converge about their points
(`IsConvergentRoot`), the map from the levels of all of them to those of `T` being injective and
missing the root of `T`, and the point `zB z` of each `SB z` being nonzero. Let `y k`, for `k` in
a finite type, be points of the Riemann sphere, eventually pairwise distinct, each of which along
a subsequence `φ` tends to `∞`, or falls under one of the three cases of `exists_level_or_neck`,
the points in the last case tending to the point `1 / zB z`.

Then there are readings `R` of the points at the levels of `T` and centres `p`, as in
`exists_level_or_neck`, and a number `N` such that along the subsequence `ν ↦ φ (ν + N)`, which
drops the first `N` terms of `φ`, the children split into three disjoint parts:

* those outside `s` and `t`, whose points tend to `∞`;
* those `b` of `s`, on a level `l b` of `T`, whose readings at `l b` tend to a point `q b` at which
  no child of `l b` is found, distinct children on one level having distinct readings at every
  step, and `v b` being the value of the sphere of `l b` at `q b`;
* those `a` of `t`, in the neck above a level `n a` with parent `m a`, whose readings at `m a`
  and the centres `p (n a)` along it tend to `T.w (n a)`, where at every step the centre of a
  level and the readings of the children in its neck are pairwise distinct, and `v a` is the value
  of the sphere of `n a` at `∞`. -/
theorem exists_levels_and_necks {s₀A : A → ℕ → ℝ × ℝ} {ε₀A : A → ℕ → ℝ} {s₀B : B → ℕ → ℝ × ℝ}
    {ε₀B : B → ℕ → ℝ} {mA : A → ℝ} {mB : B → ℝ}
    (SA : (z : A) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uA (IsConvergentRoot (zA z))
      (s₀A z) (ε₀A z) (zA z) (mA z))
    (SB : (z : B) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uB (IsConvergentRoot (zB z))
      (s₀B z) (ε₀B z) (zB z) (mB z))
    {fA : ∀ z, (SA z).ι → T.ι} {fB : ∀ z, (SB z).ι → T.ι} {U : T.ι → OnePoint ℂ → M}
    (hinj : Injective (Sum.elim (fun x : Σ z, (SA z).ι ↦ fA x.1 x.2)
      fun x : Σ z, (SB z).ι ↦ fB x.1 x.2))
    (hroot : T.root ∉ range (Sum.elim (fun x : Σ z, (SA z).ι ↦ fA x.1 x.2)
      fun x : Σ z, (SB z).ι ↦ fB x.1 x.2))
    (hrA : ∀ z, T.parent (fA z (SA z).root) = Option.some T.root)
    (hrB : ∀ z, T.parent (fB z (SB z).root) = Option.some T.root)
    (hwA : ∀ z, T.w (fA z (SA z).root) = zA z)
    (hwA' : ∀ z, ∀ j ≠ (SA z).root, T.w (fA z j) = (SA z).w j)
    (hwB' : ∀ z, ∀ j ≠ (SB z).root, T.w (fB z j) = (SB z).w j)
    (hcA : ∀ z i c, T.parent c = Option.some (fA z i) →
      ∃ j, (SA z).parent j = Option.some i ∧ c = fA z j)
    (hcB : ∀ z i c, T.parent c = Option.some (fB z i) →
      ∃ j, (SB z).parent j = Option.some i ∧ c = fB z j)
    (htB₀ : ∀ z, Tendsto (fun n ↦ equivRealProdCLM (equivRealProdCLM.symm
      ((SB z).s (SB z).root n + (SB z).ε (SB z).root n • (SB z).s' (SB z).root n))⁻¹) atTop
      (𝓝 (T.w (fB z (SB z).root))))
    (hzB : ∀ z, equivRealProdCLM.symm (zB z) ≠ 0)
    {κ : Type*} [Finite κ] {y : κ → ℕ → OnePoint ℂ} {v : κ → M}
    (hy : ∀ᶠ ν in atTop, Injective (y · ν)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (h : ∀ k, Tendsto (fun n ↦ y k (φ n)) atTop (𝓝 ∞) ∨
      (∃ q : ℂ, (∀ c, T.parent c = Option.some T.root → T.w c ≠ equivRealProdCLM q) ∧
          Tendsto (fun n ↦ y k (φ n)) atTop (𝓝 (q : OnePoint ℂ)) ∧ v k = U T.root q) ∨
        (∃ z, Tendsto (fun n ↦ y k (φ n)) atTop (𝓝 (equivRealProdCLM.symm (zA z) : OnePoint ℂ)) ∧
          (SA z).IsLevelOrNeckLimit T U (fA z) φ (fun n ↦ equivRealProdCLM (affineChart (y k n)))
            (v k)) ∨
        ∃ z, Tendsto (fun n ↦ y k (φ n)) atTop (𝓝 (invChart.symm (equivRealProdCLM.symm (zB z)))) ∧
          (SB z).IsLevelOrNeckLimit T U (fB z) φ (fun n ↦ equivRealProdCLM (invChart (y k n)))
            (v k) ∧
          Tendsto (fun n ↦ equivRealProdCLM (affineChart (y k (φ n)))) atTop
            (𝓝 (T.w (fB z (SB z).root)))) :
    ∃ (R : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ) (p : T.ι → ℕ → ℝ × ℝ),
      (∀ n y, R T.root n y = equivRealProdCLM (affineChart y)) ∧
      (∀ z i n y, R (fA z i) n y = (SA z).levelCoord i n (equivRealProdCLM (affineChart y))) ∧
      (∀ z i n y, R (fB z i) n y = (SB z).levelCoord i n (equivRealProdCLM (invChart y))) ∧
      (∀ z, ∀ j ≠ (SA z).root, p (fA z j) = (SA z).s' j) ∧
      (∀ z ν, p (fA z (SA z).root) ν =
        (SA z).s (SA z).root ν + (SA z).ε (SA z).root ν • (SA z).s' (SA z).root ν) ∧
      (∀ z, ∀ j ≠ (SB z).root, p (fB z j) = (SB z).s' j) ∧
      (∀ z ν, p (fB z (SB z).root) ν = equivRealProdCLM (equivRealProdCLM.symm
        ((SB z).s (SB z).root ν + (SB z).ε (SB z).root ν • (SB z).s' (SB z).root ν))⁻¹) ∧
      ∃ N : ℕ, ∃ s t : Set κ, Disjoint s t ∧
        (∀ k ∉ s, k ∉ t → Tendsto (fun ν ↦ y k (φ (ν + N))) atTop (𝓝 ∞)) ∧
        (∃ (l : s → T.ι) (q : s → ℝ × ℝ),
          (∀ ν (b b' : s), l b = l b' →
            R (l b) (φ (ν + N)) (y b (φ (ν + N))) = R (l b') (φ (ν + N)) (y b' (φ (ν + N))) →
            b = b') ∧
          (∀ b : s, Tendsto (fun ν ↦ R (l b) (φ (ν + N)) (y b (φ (ν + N)))) atTop (𝓝 (q b))) ∧
          (∀ (b : s) j, T.parent j = Option.some (l b) → T.w j ≠ q b) ∧
          ∀ b : s, v b = U (l b) (equivRealProdCLM.symm (q b))) ∧
        ∃ n m : t → T.ι, (∀ a : t, T.parent (n a) = Option.some (m a)) ∧
          (∀ j ν, Injective fun x : Option {a // n a = j} ↦
            x.elim (p j (φ (ν + N))) fun a ↦ R (m a.val) (φ (ν + N)) (y a.val (φ (ν + N)))) ∧
          (∀ a : t, Tendsto (fun ν ↦ p (n a) (φ (ν + N))) atTop (𝓝 (T.w (n a)))) ∧
          (∀ a : t, Tendsto (fun ν ↦ R (m a) (φ (ν + N)) (y a (φ (ν + N)))) atTop
            (𝓝 (T.w (n a)))) ∧
          ∀ a : t, v a = U (n a) ∞ := by
  classical
  obtain ⟨p, hpA, hpA₀, hpB, hpB₀, -, -, htA₀⟩ := exists_centre_sumElim_sigma SA SB hinj hwA hwA'
    hwB'
  obtain ⟨R, hR, hRA, hRB, hRinj⟩ := exists_reading_injOn SA SB hinj hroot
  -- Each child tends to `∞`, or its points are eventually finite and it has level or neck data.
  have hk (k : κ) : Tendsto (fun n ↦ y k (φ n)) atTop (𝓝 ∞) ∨
      ((∀ᶠ n in atTop, y k (φ n) ≠ ∞) ∧
        ((∃ l q, Tendsto (fun n ↦ R l (φ n) (y k (φ n))) atTop (𝓝 q) ∧
          (∀ c, T.parent c = Option.some l → T.w c ≠ q) ∧ v k = U l (equivRealProdCLM.symm q)) ∨
        ∃ m l, T.parent m = Option.some l ∧
          Tendsto (fun n ↦ R l (φ n) (y k (φ n))) atTop (𝓝 (T.w m)) ∧
          (∀ᶠ n in atTop, R l (φ n) (y k (φ n)) ≠ p m (φ n)) ∧
          Tendsto (fun n ↦ p m (φ n)) atTop (𝓝 (T.w m)) ∧ v k = U m ∞)) := by
    have hL := fun h' ↦ exists_level_or_neck SA SB hrA hrB hwA hwA' hwB' hcA hcB hpA hpA₀ hpB
      hpB₀ htA₀ (fun z ↦ (htB₀ z).congr fun ν ↦ (hpB₀ z ν).symm) hR hRA hRB hφ.tendsto_atTop
      (U := U) (y := y k) (v := v k) h'
    rcases h k with h₁ | ⟨q, hqT, hq, hv⟩ | ⟨z, hz, hL'⟩ | ⟨z, hz, hL', hc⟩
    · exact .inl h₁
    · exact .inr ⟨hq.eventually_ne (coe_ne_infty q), hL (.inl ⟨q, hqT, hq, hv⟩)⟩
    · exact .inr ⟨hz.eventually_ne (coe_ne_infty _), hL (.inr (.inl ⟨z, hz, hL'⟩))⟩
    · refine .inr ⟨hz.eventually_ne ?_, hL (.inr (.inr ⟨z, hL', hc⟩))⟩
      rw [invChart_symm_of_ne_zero (hzB z)]
      exact coe_ne_infty _
  exact ⟨R, p, hR, hRA, hRB, hpA, hpA₀, hpB, hpB₀,
    exists_levels_and_necks_of_level_or_neck hRinj hy hφ.tendsto_atTop hk⟩

end SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

namespace SymplecticGeometry.Floer.Trajectory

open Metric TauCeti NodalGluing
open scoped Manifold TauCeti.ComplexManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (σ : JHSimplex ω n)
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

/-- **The children of a sphere component, on the levels and in the necks of the tree of its
limit.** Take the setting of `exists_pos_forall_exists_strictMono_level_of_bubbleLevelTree`, with
a positive function `δ₀` on the simplex, trajectories `x ν`, a sphere component `a ν` of each read
through `g ν`, and a limit `L` of these readings with a tree `T` of spheres `u` and trees `SA z`
and `SB z` embedded in it by `fA z` and `fB z`. Assume moreover that the children `b k ν` of
`a ν`, for `k` in a finite type, are distinct for each `ν`, that `fA z` and `fB z` are injective,
send the roots to children of the root of `T`, the root of `SA z` to a level at `z`, and that
every child in `T` of an image level is the image of a child of that level, as
`SphereBubbleTreeLimit.exists_bubbleLevelTree` gives.

Then for the points `y k ν` of the children on `a ν`, there are readings `R` of the points of the
Riemann sphere at the levels of `T` and centres `p` of its levels, both as in
`SphereBubbleTreeLimit.exists_level_or_neck`, and one subsequence `φ` along which the children
split into three disjoint parts:

* those outside `s` and `t`, whose points tend to `∞`;
* those `b` of `s`, on a level `l b` of `T`, whose readings at `l b` tend to a point `q b` at which
  no child of `l b` is found, distinct children on one level having distinct readings at every
  step, and the limit `v b` of `b` being the value of `u (l b)` at `q b`;
* those `a` of `t`, in the neck above a level `n a` with parent `m a`, whose readings at `m a`
  and the centres `p (n a)` along `φ` tend to `T.w (n a)`, the centre of a level and the readings
  of the children in its neck being pairwise distinct at every step, and `v a` being the value of
  `u (n a)` at `∞`.

These are the data that
`BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees` takes. -/
theorem exists_pos_forall_exists_strictMono_levels_and_necks {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃x : ℕ → Trajectory σ γx γy β⦄ ⦃a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄
      ⦃κ : Type⦄ [Finite κ] ⦃b : κ → ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄,
      (∀ ν, Injective (b · ν)) →
      (∀ k ν, (x ν).domain.parent (b k ν) = Option.some (a ν)) →
      ∀ ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ ν, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (g ν)) →
      ∀ ⦃g' : κ → ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ k ν, g' k ν ∞ = (flagPoint (x ν).domain.data ((x ν).domain.parentDart (b k ν))).2) →
      ∀ ⦃v : κ → M⦄, (∀ k, Tendsto (fun ν ↦ (x ν).sphereMap (b k ν).property (g' k ν ∞)) atTop
        (𝓝 (v k))) →
      ∀ ⦃δ η : ℝ⦄ (L : SphereBubbleTreeLimit (γx := fun _ ↦ γx) (γy := fun _ ↦ γy)
        (β := fun _ ↦ β) e δ η x a g), η < δ₀ L.b₀ → (0 : ℝ × ℝ) ∉ L.atInfty.Z →
      ∀ (T : BubbleLevelTree 0) ⦃u : T.ι → OnePoint ℂ → M⦄, u T.root = L.w₀ →
      ∀ (SA : (z : {z // z ∈ L.affine.Z ∧ ‖equivRealProdCLM.symm z‖ < L.r}) →
        SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
          (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (equivRealProdCLM.symm y)))
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.affine.m z.val)),
      (∀ z, (SA z).IsBalanced η) → (∀ z, (SA z).IsAttached (SA z).sphere) →
      ∀ (fA : ∀ z, (SA z).ι → T.ι), (∀ z, Injective (fA z)) →
      (∀ z, T.parent (fA z (SA z).root) = Option.some T.root) →
      (∀ z, T.w (fA z (SA z).root) = z.val) →
      (∀ z, ∀ j ≠ (SA z).root, T.w (fA z j) = (SA z).w j) →
      (∀ z i j, (SA z).parent j = Option.some i → T.parent (fA z j) = Option.some (fA z i)) →
      (∀ z i c, T.parent c = Option.some (fA z i) →
        ∃ j, (SA z).parent j = Option.some i ∧ c = fA z j) →
      (∀ z j, u (fA z j) = (SA z).sphere j) →
      ∀ (SB : (z : {z // z ∈ L.atInfty.Z ∧ ‖equivRealProdCLM.symm z‖ < L.r⁻¹}) →
        SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
          (fun ν y ↦ (x ν).sphereMap (a ν).property
            (g ν (invChart.symm (equivRealProdCLM.symm y))))
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.atInfty.m z.val)),
      (∀ z, (SB z).IsBalanced η) → (∀ z, (SB z).IsAttached (SB z).sphere) →
      ∀ (fB : ∀ z, (SB z).ι → T.ι), (∀ z, Injective (fB z)) →
      (∀ z, T.parent (fB z (SB z).root) = Option.some T.root) →
      (∀ z, T.w (fB z (SB z).root) = equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹) →
      (∀ z, ∀ j ≠ (SB z).root, T.w (fB z j) = (SB z).w j) →
      (∀ z i j, (SB z).parent j = Option.some i → T.parent (fB z j) = Option.some (fB z i)) →
      (∀ z i c, T.parent c = Option.some (fB z i) →
        ∃ j, (SB z).parent j = Option.some i ∧ c = fB z j) →
      (∀ z j, u (fB z j) = (SB z).sphere j) →
      (∀ c, T.parent c = Option.some T.root →
        (∃ z ∈ L.affine.Z, ‖equivRealProdCLM.symm z‖ < L.r ∧ T.w c = z) ∨
        ∃ z ∈ L.atInfty.Z, ‖equivRealProdCLM.symm z‖ < L.r⁻¹ ∧
          T.w c = equivRealProdCLM (equivRealProdCLM.symm z)⁻¹) →
      ∀ ⦃y : κ → ℕ → OnePoint ℂ⦄,
      (∀ k, ∀ᶠ ν in atTop, g ν (y k ν) = (x ν).domain.flagPointToward (a ν) (b k ν)) →
      ∃ (R : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ) (p : T.ι → ℕ → ℝ × ℝ),
        (∀ n y, R T.root n y = equivRealProdCLM (affineChart y)) ∧
        (∀ z i n y, R (fA z i) n y = (SA z).levelCoord i n (equivRealProdCLM (affineChart y))) ∧
        (∀ z i n y, R (fB z i) n y = (SB z).levelCoord i n (equivRealProdCLM (invChart y))) ∧
        (∀ z, ∀ j ≠ (SA z).root, p (fA z j) = (SA z).s' j) ∧
        (∀ z ν, p (fA z (SA z).root) ν =
          (SA z).s (SA z).root ν + (SA z).ε (SA z).root ν • (SA z).s' (SA z).root ν) ∧
        (∀ z, ∀ j ≠ (SB z).root, p (fB z j) = (SB z).s' j) ∧
        (∀ z ν, p (fB z (SB z).root) ν = equivRealProdCLM (equivRealProdCLM.symm
          ((SB z).s (SB z).root ν + (SB z).ε (SB z).root ν • (SB z).s' (SB z).root ν))⁻¹) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ s t : Set κ, Disjoint s t ∧
          (∀ k ∉ s, k ∉ t → Tendsto (fun ν ↦ y k (φ ν)) atTop (𝓝 ∞)) ∧
          (∃ (l : s → T.ι) (q : s → ℝ × ℝ),
            (∀ ν (b b' : s), l b = l b' →
              R (l b) (φ ν) (y b (φ ν)) = R (l b') (φ ν) (y b' (φ ν)) → b = b') ∧
            (∀ b : s, Tendsto (fun ν ↦ R (l b) (φ ν) (y b (φ ν))) atTop (𝓝 (q b))) ∧
            (∀ (b : s) j, T.parent j = Option.some (l b) → T.w j ≠ q b) ∧
            ∀ b : s, v b = u (l b) (equivRealProdCLM.symm (q b))) ∧
          ∃ n m : t → T.ι, (∀ a : t, T.parent (n a) = Option.some (m a)) ∧
            (∀ j ν, Injective fun x : Option {a // n a = j} ↦
              x.elim (p j (φ ν)) fun a ↦ R (m a.val) (φ ν) (y a.val (φ ν))) ∧
            (∀ a : t, Tendsto (fun ν ↦ p (n a) (φ ν)) atTop (𝓝 (T.w (n a)))) ∧
            (∀ a : t, Tendsto (fun ν ↦ R (m a) (φ ν) (y a (φ ν))) atTop (𝓝 (T.w (n a)))) ∧
            ∀ a : t, v a = u (n a) ∞ := by
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_exists_strictMono_level_of_bubbleLevelTree σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hb hab g hg g' hg' v hv δ η L hη hL0 T u hu SA hSAb hSAa fA hfA
    hrA hwA hfAw hfAp hcA hfAu SB hSBb hSBa fB hfB hrB hfBr hfBw hfBp hcB hfBu hTr y hy ↦ ?_⟩
  obtain ⟨htB₀, H'⟩ := H hab hg hg' hv L hη hL0 T hu SA hSAb hSAa fA hfAw hfAp hfAu SB hSBb hSBa
    fB hfBr hfBw hfBp hfBu hTr
  obtain ⟨φ, hφ, hφk⟩ := H' hy
  -- The points of distinct children are eventually distinct.
  have hyinj : ∀ᶠ ν in atTop, Injective (y · ν) :=
    (eventually_all.2 hy).mono fun ν hν ↦
      TrajectoryDomain.injective_of_apply_eq_flagPointToward (hb ν) (hab · ν) hν
  have hzB (z : {z // z ∈ L.atInfty.Z ∧ ‖equivRealProdCLM.symm z‖ < L.r⁻¹}) :
      equivRealProdCLM.symm z.val ≠ 0 :=
    equivRealProdCLM.symm.map_ne_zero_iff.2 (ne_of_mem_of_not_mem z.property.1 hL0)
  obtain ⟨R, p, hR, hRA, hRB, hpA, hpA₀, hpB, hpB₀, N, s, t, hst, hinf, hlev, hneck⟩ :=
    SphereBubbleTreeLimit.exists_levels_and_necks (zA := Subtype.val) (zB := Subtype.val)
      (fun z ↦ (SA z).toBubbleTreeLevels) (fun z ↦ (SB z).toBubbleTreeLevels) (U := u)
      (SphereBubbleTreeLimit.injective_sumElim_sigma hfA hfB hfAp hfBp hrA hrB
        Subtype.val_injective Subtype.val_injective (fun z ↦ z.property.2)
        (fun z ↦ z.property.2) hzB hwA hfBr)
      (SphereBubbleTreeLimit.root_notMem_range_sumElim_sigma hfAp hfBp hrA hrB)
      hrA hrB hwA hfAw hfBw hcA hcB htB₀ hzB hyinj hφ hφk
  exact ⟨R, p, hR, hRA, hRB, hpA, hpA₀, hpB, hpB₀, fun ν ↦ φ (ν + N),
    hφ.comp fun _ _ h ↦ Nat.add_lt_add_right h N, s, t, hst, hinf, hlev, hneck⟩

end SymplecticGeometry.Floer.Trajectory

end
