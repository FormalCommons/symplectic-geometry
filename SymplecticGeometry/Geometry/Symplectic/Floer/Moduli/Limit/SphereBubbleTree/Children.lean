/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.LevelOrNeck
public import SymplecticGeometry.Geometry.Symplectic.Floer.Rescaling.Tree.ConvergentRoot
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Centre
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint

/-!
# The level and neck data of all the children of a sphere component

Let `T : SymplecticGeometry.Floer.BubbleLevelTree w₀`, with spheres `U`, be the tree of a sphere
component's limit, with trees of levels `SA z` and `SB z` hanging from its root, embedded by maps
`fA z` and `fB z` of their levels, as `SphereBubbleTreeLimit.exists_bubbleLevelTree`
(`Graft.lean`) gives them. Let finitely many children of the sphere component have points `y k`,
each of which, along a subsequence `φ`, tends to `∞` or is placed as one of the last three cases
of `Trajectory.exists_pos_forall_exists_strictMono_level_of_bubbleLevelTree`
(`SphereComponentChildren.lean`) says.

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

* `exists_levels_and_necks`: the children sorted into those tending to `∞`, those on a level and
  those in a neck of `T`, with the data of
  `BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees`.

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

/-- **The level and neck data of all the children of a sphere component.** Take the setting of
`exists_level_or_neck`, with trees `SA z` and `SB z` whose levels converge about their points
(`IsConvergentRoot`), the map from the levels of all of them to those of `T` being injective and
missing the root of `T`, and the point `zB z` of each `SB z` being nonzero. Let `y k`, for `k` in
a finite type, be points of the Riemann sphere, eventually pairwise distinct, each of which along
a subsequence `φ` tends to `∞`, or is placed as one of the three cases of `exists_level_or_neck`
says, the points in the last case tending to the point `1 / zB z`.

Then there are readings `R` of the points at the levels of `T` and centres `p`, as in
`exists_level_or_neck`, and a subsequence `ψ` of `φ` that drops its first `N` terms, along which
the children split into three disjoint parts:

* those outside `s` and `t`, whose points tend to `∞`;
* those `b` of `s`, on a level `l b` of `T`, whose readings at `l b` tend to a point `q b` at which
  no child of `l b` is found, distinct children on one level having distinct readings at every
  step, and `v b` being the value of the sphere of `l b` at `q b`;
* those `a` of `t`, in the neck above a level `n a` with parent `m a`, whose readings at `m a`
  and the centres `p (n a)` along `ψ` tend to `T.w (n a)`, where at every step the centre of a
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
            x.elim (p j (φ (ν + N))) fun a ↦ R (m a.1) (φ (ν + N)) (y a.1 (φ (ν + N)))) ∧
          (∀ a : t, Tendsto (fun ν ↦ p (n a) (φ (ν + N))) atTop (𝓝 (T.w (n a)))) ∧
          (∀ a : t, Tendsto (fun ν ↦ R (m a) (φ (ν + N)) (y a (φ (ν + N)))) atTop
            (𝓝 (T.w (n a)))) ∧
          ∀ a : t, v a = U (n a) ∞ := by
  classical
  set f := Sum.elim (fun x : Σ z, (SA z).ι ↦ fA x.1 x.2) fun x : Σ z, (SB z).ι ↦ fB x.1 x.2
  obtain ⟨p, hpA, hpA₀, hpB, hpB₀, -, -, htA₀⟩ := exists_centre_sumElim_sigma SA SB hinj hwA hwA'
    hwB'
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
  have hinv : InjOn (fun y ↦ equivRealProdCLM (invChart y)) {y | y ≠ ∞} := by
    rintro y hy y' hy' h
    obtain ⟨w, rfl⟩ := ne_infty_iff_exists.1 hy
    obtain ⟨w', rfl⟩ := ne_infty_iff_exists.1 hy'
    have h' := equivRealProdCLM.injective h
    rw [invChart_coe, invChart_coe] at h'
    rw [inv_injective h']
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
  -- The partition of the children.
  let Inf (k : κ) : Prop := Tendsto (fun n ↦ y k (φ n)) atTop (𝓝 ∞)
  let Lev (k : κ) : Prop := ∃ l q, Tendsto (fun n ↦ R l (φ n) (y k (φ n))) atTop (𝓝 q) ∧
    (∀ c, T.parent c = Option.some l → T.w c ≠ q) ∧ v k = U l (equivRealProdCLM.symm q)
  let s : Set κ := {k | ¬ Inf k ∧ Lev k}
  let t : Set κ := {k | ¬ Inf k ∧ ¬ Lev k}
  have hs (b : s) : ¬ Inf b ∧ Lev b := b.2
  have ht (a : t) : ¬ Inf a ∧ ¬ Lev a := a.2
  have hfin (k : κ) (hk' : ¬ Inf k) : ∀ᶠ n in atTop, y k (φ n) ≠ ∞ :=
    ((hk k).resolve_left hk').1
  choose l q hlq using fun b : s ↦ (hs b).2
  choose n m hnm using fun a : t ↦ ((hk a).resolve_left (ht a).1).2.resolve_left (ht a).2
  -- Along `φ`, from some step on, everything holds at every step.
  have hgood : ∀ᶠ ν in atTop, (∀ l, InjOn (R l (φ ν)) {y | y ≠ ∞}) ∧ Injective (y · (φ ν)) ∧
      (∀ k, ¬ Inf k → y k (φ ν) ≠ ∞) ∧ ∀ a : t, R (m a) (φ ν) (y a (φ ν)) ≠ p (n a) (φ ν) := by
    refine (hφ.tendsto_atTop.eventually hRinj).and ((hφ.tendsto_atTop.eventually hy).and
      ((eventually_all.2 fun k ↦ ?_).and (eventually_all.2 fun a ↦ (hnm a).2.2.1)))
    by_cases hk' : Inf k
    · exact .of_forall fun _ h ↦ (h hk').elim
    · exact (hfin k hk').mono fun _ h _ ↦ h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hgood
  have hN' (ν : ℕ) := hN (ν + N) (Nat.le_add_left N ν)
  have hshift := tendsto_add_atTop_nat N
  refine ⟨R, p, hR, hRA, hRB, hpA, hpA₀, hpB, hpB₀, N, s, t,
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

end SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

end
