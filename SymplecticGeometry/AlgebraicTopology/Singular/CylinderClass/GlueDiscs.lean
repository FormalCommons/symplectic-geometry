/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.AsymptoticDisc
import Mathlib.Topology.LocallyFinite

/-!
# Gluing maps on discs into a cylinder with asymptotic ends

Read `ℝ × ℝ` as `ℂ` through `(s, t) ↦ s + t i`, as in
`SymplecticGeometry/AlgebraicTopology/Singular/CylinderClass/AsymptoticDisc.lean`. Let
`w : ℝ × ℝ → X` be a cylinder, `1`-periodic in `t`, let `closedBall (z i) (r i)` be finitely many
pairwise disjoint closed discs in one open strip `c < im < c + 1`, and let `g i` be maps on these
discs. The cylinder `SymplecticGeometry.CylinderClass.glueDiscs w z r g` is `g i` on each
translate `closedBall (z i + k i) (r i)`, `k : ℤ`, of the disc `i` (read through the translation by
`-k i`), and `w` elsewhere.

When `w` is continuous and each `g i` is continuous on its disc and agrees with `w` on its circle,
the glued cylinder is continuous and `1`-periodic in `t`; it agrees with `w` for large `|s|`, so
its loops tend to the same loops as those of `w`. Its class `ofAsymptotic` then differs from that
of `w` by the sum of the spherical classes of the doubled discs, by
`coe_ofAsymptotic_vsub_ofAsymptotic_eq_sum_sphericalClass_doubledDisc` (in the same namespace).

Continuity is that of a map that is continuous on each set of a locally finite family of closed
sets (`LocallyFinite.continuousOn_iUnion`), here the translates of the discs, and on the closure
of the complement of their union, where it is `w`.

## Main definitions and results

All in the namespace `SymplecticGeometry.CylinderClass`.

* `glueDiscs`: the cylinder that is `g i` on the translates of the disc `i` and `w` elsewhere.
* `glueDiscs_apply_of_mem`, `glueDiscs_apply_of_notMem`: its values on and off the discs.
* `continuous_glueDiscs`, `glueDiscs_apply_add_one`, `exists_forall_glueDiscs_eq`,
  `tendsto_glueDiscs_atBot`, `tendsto_glueDiscs_atTop`: it is continuous, `1`-periodic in `t`,
  and equal to `w` for large `|s|`, so its loops have the limits of those of `w`.
* `coe_ofAsymptotic_vsub_ofAsymptotic_glueDiscs`: the classes of `w` and of the glued cylinder
  differ by the sum of the spherical classes of the doubled discs.
-/

public section

noncomputable section

open Metric Set Filter Topology TauCeti
open scoped unitInterval

namespace SymplecticGeometry

namespace CylinderClass

section Glue

variable {X : Type*} {ι : Type*} {w : ℝ × ℝ → X} {z : ι → ℂ} {r : ι → ℝ} {g : ι → ℂ → X}

/-- The cylinder obtained from `w : ℝ × ℝ → X` by putting `g i` on the translates
`closedBall (z i + k i) (r i)`, `k : ℤ`, of the discs `closedBall (z i) (r i)`: at a point `(s, t)`
with `s + (t - k) i` in the disc `i`, its value is `g i (s + (t - k) i)`; elsewhere it is `w`.
It is meant for pairwise disjoint discs in one open strip `c < im < c + 1`, where at most one
pair `(i, k)` fits each point (`glueDiscs_apply_of_mem`). -/
def glueDiscs (w : ℝ × ℝ → X) (z : ι → ℂ) (r : ι → ℝ) (g : ι → ℂ → X) (q : ℝ × ℝ) : X :=
  open Classical in
  if h : ∃ ik : ι × ℤ, (⟨q.1, q.2 - ik.2⟩ : ℂ) ∈ closedBall (z ik.1) (r ik.1) then
    g h.choose.1 ⟨q.1, q.2 - h.choose.2⟩
  else w q

theorem glueDiscs_def (q : ℝ × ℝ) :
    glueDiscs w z r g q =
      open Classical in
      if h : ∃ ik : ι × ℤ, (⟨q.1, q.2 - ik.2⟩ : ℂ) ∈ closedBall (z ik.1) (r ik.1) then
        g h.choose.1 ⟨q.1, q.2 - h.choose.2⟩
      else w q :=
  (rfl)

/-- Off every translate of the discs, the glued cylinder is `w`. -/
theorem glueDiscs_apply_of_forall_notMem {q : ℝ × ℝ}
    (h : ∀ i (k : ℤ), (⟨q.1, q.2 - k⟩ : ℂ) ∉ closedBall (z i) (r i)) :
    glueDiscs w z r g q = w q := by
  rw [glueDiscs_def, dite_eq_right]
  rintro ⟨⟨i, k⟩, hk⟩
  exact h i k hk

/-- For pairwise disjoint discs in one open strip `c < im < c + 1`, a point lies in at most one of
their translates by integer multiples of `i`. -/
private theorem eq_of_mem_closedBall_of_mem_closedBall {c : ℝ}
    (hD : ∀ i, closedBall (z i) (r i) ⊆ Complex.im ⁻¹' Ioo c (c + 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (closedBall (z i) (r i)) (closedBall (z j) (r j)))
    {s t : ℝ} {i j : ι} {k l : ℤ} (hk : (⟨s, t - k⟩ : ℂ) ∈ closedBall (z i) (r i))
    (hl : (⟨s, t - l⟩ : ℂ) ∈ closedBall (z j) (r j)) : i = j ∧ k = l := by
  have hki := hD i hk
  have hlj := hD j hl
  simp only [mem_preimage, mem_Ioo] at hki hlj
  have h₁ : k < l + 1 := by exact_mod_cast (by linarith : (k : ℝ) < l + 1)
  have h₂ : l < k + 1 := by exact_mod_cast (by linarith : (l : ℝ) < k + 1)
  obtain rfl : k = l := by omega
  refine ⟨?_, rfl⟩
  by_contra hij
  exact (hdisj hij).ne_of_mem hk hl rfl

/-- On the translate of the disc `i` by `k i`, the glued cylinder is `g i` read through the
translation by `-k i`. -/
theorem glueDiscs_apply_of_mem {c : ℝ}
    (hD : ∀ i, closedBall (z i) (r i) ⊆ Complex.im ⁻¹' Ioo c (c + 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (closedBall (z i) (r i)) (closedBall (z j) (r j)))
    {q : ℝ × ℝ} {i : ι} {k : ℤ} (h : (⟨q.1, q.2 - k⟩ : ℂ) ∈ closedBall (z i) (r i)) :
    glueDiscs w z r g q = g i ⟨q.1, q.2 - k⟩ := by
  have hex : ∃ ik : ι × ℤ, (⟨q.1, q.2 - ik.2⟩ : ℂ) ∈ closedBall (z ik.1) (r ik.1) := ⟨(i, k), h⟩
  rw [glueDiscs_def, dite_eq_left hex]
  obtain ⟨hi, hk⟩ := eq_of_mem_closedBall_of_mem_closedBall hD hdisj hex.choose_spec h
  rw [hi, hk]

/-- On the disc `i` itself, the glued cylinder is `g i`. -/
theorem glueDiscs_apply_of_mem_closedBall {c : ℝ}
    (hD : ∀ i, closedBall (z i) (r i) ⊆ Complex.im ⁻¹' Ioo c (c + 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (closedBall (z i) (r i)) (closedBall (z j) (r j)))
    {p : ℂ} {i : ι} (h : p ∈ closedBall (z i) (r i)) :
    glueDiscs w z r g (p.re, p.im) = g i p := by
  rw [glueDiscs_apply_of_mem (k := 0) hD hdisj (by simpa using h)]
  simp

/-- At a point of the closed strip `c ≤ im ≤ c + 1` in none of the discs, the glued cylinder is
`w`. -/
theorem glueDiscs_apply_of_notMem {c : ℝ}
    (hD : ∀ i, closedBall (z i) (r i) ⊆ Complex.im ⁻¹' Ioo c (c + 1)) {p : ℂ}
    (hp : p.im ∈ Icc c (c + 1)) (h : ∀ i, p ∉ closedBall (z i) (r i)) :
    glueDiscs w z r g (p.re, p.im) = w (p.re, p.im) := by
  refine glueDiscs_apply_of_forall_notMem fun i k hk ↦ ?_
  obtain rfl | hk0 := eq_or_ne k 0
  · exact h i (by simpa using hk)
  have him := hD i hk
  simp only [mem_preimage, mem_Ioo] at him
  rcases lt_or_gt_of_ne hk0 with hk0 | hk0
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
    linarith [hp.1, hp.2]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    linarith [hp.1, hp.2]

/-- For pairwise disjoint discs in one open strip `c < im < c + 1` and `w` that is `1`-periodic
in `t`, the glued cylinder is `1`-periodic in `t`. -/
theorem glueDiscs_apply_add_one {c : ℝ}
    (hD : ∀ i, closedBall (z i) (r i) ⊆ Complex.im ⁻¹' Ioo c (c + 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (closedBall (z i) (r i)) (closedBall (z j) (r j)))
    (hper : ∀ s t, w (s, t + 1) = w (s, t)) (s t : ℝ) :
    glueDiscs w z r g (s, t + 1) = glueDiscs w z r g (s, t) := by
  by_cases h : ∃ ik : ι × ℤ, (⟨s, t - ik.2⟩ : ℂ) ∈ closedBall (z ik.1) (r ik.1)
  · obtain ⟨⟨i, k⟩, hk⟩ := h
    have hk' : (⟨(s, t + 1).1, (s, t + 1).2 - ((k + 1 : ℤ) : ℝ)⟩ : ℂ) ∈ closedBall (z i) (r i) := by
      convert hk using 2
      push_cast
      ring
    rw [glueDiscs_apply_of_mem hD hdisj hk', glueDiscs_apply_of_mem (q := (s, t)) hD hdisj hk]
    congr 2
    push_cast
    ring
  · push Not at h
    rw [glueDiscs_apply_of_forall_notMem fun i k hk ↦ h (i, k - 1) ?_,
      glueDiscs_apply_of_forall_notMem fun i k ↦ h (i, k), hper]
    convert hk using 2
    push_cast
    ring

/-- The glued cylinder closes up: its values at `t = 0` and `t = 1` agree. -/
theorem glueDiscs_apply_zero_eq_apply_one {c : ℝ}
    (hD : ∀ i, closedBall (z i) (r i) ⊆ Complex.im ⁻¹' Ioo c (c + 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (closedBall (z i) (r i)) (closedBall (z j) (r j)))
    (hper : ∀ s t, w (s, t + 1) = w (s, t)) (s : ℝ) :
    glueDiscs w z r g (s, 0) = glueDiscs w z r g (s, 1) := by
  simpa using (glueDiscs_apply_add_one (g := g) hD hdisj hper s 0).symm

/-- Where no disc meets the line `re = s`, the glued cylinder is `w`. -/
theorem glueDiscs_apply_of_forall_re_ne {q : ℝ × ℝ}
    (h : ∀ i, ∀ p ∈ closedBall (z i) (r i), p.re ≠ q.1) :
    glueDiscs w z r g q = w q :=
  glueDiscs_apply_of_forall_notMem fun i _ hk ↦ h i _ hk rfl

/-- For finitely many discs, the glued cylinder is `w` for large `|s|`. -/
theorem exists_forall_glueDiscs_eq [Finite ι] :
    ∃ R : ℝ, ∀ q : ℝ × ℝ, R ≤ |q.1| → glueDiscs w z r g q = w q := by
  obtain ⟨R, hR⟩ := (Bornology.isBounded_iUnion.2 fun i ↦ isBounded_closedBall (x := z i)
    (r := r i)).subset_closedBall 0
  refine ⟨R + 1, fun q hq ↦ glueDiscs_apply_of_forall_re_ne fun i p hp hre ↦ ?_⟩
  have hpR : ‖p‖ ≤ R := by simpa using hR (mem_iUnion_of_mem i hp)
  have := Complex.abs_re_le_norm p
  rw [hre] at this
  linarith

/-- For finitely many discs, the glued cylinder has the limits of `w` as `s → -∞`. -/
theorem tendsto_glueDiscs_atBot [Finite ι] {l : Filter ℝ} {F : Filter X}
    (h : Tendsto w (atBot ×ˢ l) F) : Tendsto (glueDiscs w z r g) (atBot ×ˢ l) F := by
  obtain ⟨R, hR⟩ := exists_forall_glueDiscs_eq (w := w) (z := z) (r := r) (g := g)
  exact h.congr' (((eventually_le_atBot (-R)).prod_inl l).mono fun q hq ↦
    (hR q ((le_neg.1 hq).trans (neg_le_abs _))).symm)

/-- For finitely many discs, the glued cylinder has the limits of `w` as `s → +∞`. -/
theorem tendsto_glueDiscs_atTop [Finite ι] {l : Filter ℝ} {F : Filter X}
    (h : Tendsto w (atTop ×ˢ l) F) : Tendsto (glueDiscs w z r g) (atTop ×ˢ l) F := by
  obtain ⟨R, hR⟩ := exists_forall_glueDiscs_eq (w := w) (z := z) (r := r) (g := g)
  exact h.congr' (((eventually_ge_atTop R).prod_inl l).mono fun q hq ↦
    (hR q (hq.trans (le_abs_self _))).symm)

/-- The translates of finitely many discs of one open strip `c < im < c + 1` by integer multiples
of `i`, read in `ℝ × ℝ`, form a locally finite family. -/
private theorem locallyFinite_translates [Finite ι] {c : ℝ}
    (hD : ∀ i, closedBall (z i) (r i) ⊆ Complex.im ⁻¹' Ioo c (c + 1)) :
    LocallyFinite fun ik : ι × ℤ ↦
      {q : ℝ × ℝ | (⟨q.1, q.2 - ik.2⟩ : ℂ) ∈ closedBall (z ik.1) (r ik.1)} := by
  intro q₀
  refine ⟨{q | |q.2 - q₀.2| < 1}, (isOpen_lt (by fun_prop) continuous_const).mem_nhds
    (by simp), ?_⟩
  set n := ⌊q₀.2 - c⌋
  refine ((finite_univ (α := ι)).prod (finite_Icc (n - 2) (n + 1))).subset ?_
  rintro ⟨i, k⟩ ⟨q, hq, hq'⟩
  have him := hD i hq
  simp only [mem_preimage, mem_Ioo, mem_ofPred_eq] at him hq'
  have hn₁ := Int.floor_le (q₀.2 - c)
  have hn₂ := Int.lt_floor_add_one (q₀.2 - c)
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hq'
  refine ⟨mem_univ _, ?_, ?_⟩
  · have : ((n - 2 : ℤ) : ℝ) < k + 1 := by push_cast; linarith
    have := Int.cast_lt.1 (by exact_mod_cast this : ((n - 2 : ℤ) : ℝ) < ((k + 1 : ℤ) : ℝ))
    omega
  · have : (k : ℝ) < ((n + 2 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 this
    omega

/-- **The glued cylinder is continuous**, for a continuous `w` that is `1`-periodic in `t`,
finitely many pairwise disjoint discs in one open strip `c < im < c + 1`, and maps `g i`
continuous on their discs that agree with `w` on their circles. -/
theorem continuous_glueDiscs [TopologicalSpace X] [Finite ι] (hw : Continuous w)
    (hper : ∀ s t, w (s, t + 1) = w (s, t)) {c : ℝ}
    (hD : ∀ i, closedBall (z i) (r i) ⊆ Complex.im ⁻¹' Ioo c (c + 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (closedBall (z i) (r i)) (closedBall (z j) (r j)))
    (hg : ∀ i, ContinuousOn (g i) (closedBall (z i) (r i)))
    (hgw : ∀ i, EqOn (g i) (fun p ↦ w (p.re, p.im)) (sphere (z i) (r i))) :
    Continuous (glueDiscs w z r g) := by
  set T : ι × ℤ → Set (ℝ × ℝ) := fun ik ↦
    {q | (⟨q.1, q.2 - ik.2⟩ : ℂ) ∈ closedBall (z ik.1) (r ik.1)}
  -- The map `(s, t) ↦ s + (t - k) i` is continuous.
  have continuous_mk_sub (k : ℝ) : Continuous fun q : ℝ × ℝ ↦ (⟨q.1, q.2 - k⟩ : ℂ) := by
    have : (fun q : ℝ × ℝ ↦ (⟨q.1, q.2 - k⟩ : ℂ)) =
        fun q ↦ (q.1 : ℂ) + ((q.2 - k : ℝ) : ℂ) * Complex.I := by
      funext q
      apply Complex.ext <;> simp
    rw [this]
    fun_prop
  have hlf : LocallyFinite T := locallyFinite_translates hD
  have hcl : ∀ ik, IsClosed (T ik) := fun ik ↦ isClosed_closedBall.preimage (continuous_mk_sub _)
  have hS : ContinuousOn (glueDiscs w z r g) (⋃ ik, T ik) :=
    hlf.continuousOn_iUnion hcl fun ik ↦
      ((hg ik.1).comp (continuous_mk_sub _).continuousOn fun _ hq ↦ hq).congr fun _ hq ↦
        glueDiscs_apply_of_mem hD hdisj hq
  have hC : ContinuousOn (glueDiscs w z r g) (closure (⋃ ik, T ik)ᶜ) := by
    refine hw.continuousOn.congr fun q hq ↦ ?_
    by_cases hqS : q ∈ ⋃ ik, T ik
    · obtain ⟨⟨i, k⟩, hk⟩ := mem_iUnion.1 hqS
      have hk' : (⟨q.1, q.2 - k⟩ : ℂ) ∈ closedBall (z i) (r i) := hk
      -- The point is on the circle of its disc: inside the open disc it would be an interior
      -- point of the union of the translates.
      have hsph : (⟨q.1, q.2 - k⟩ : ℂ) ∈ sphere (z i) (r i) := by
        rcases (mem_closedBall.1 hk').lt_or_eq with hlt | heq
        · obtain ⟨q', hq'U, hq'S⟩ := mem_closure_iff.1 hq _
            (isOpen_ball.preimage (continuous_mk_sub k)) (mem_ball.2 hlt)
          exact absurd (mem_iUnion_of_mem (i, k) (ball_subset_closedBall hq'U)) hq'S
        · exact mem_sphere.2 heq
      rw [glueDiscs_apply_of_mem hD hdisj hk', hgw i hsph]
      simpa using (show Function.Periodic (fun t ↦ w (q.1, t)) 1 from hper q.1).sub_int_mul_eq k
    · exact glueDiscs_apply_of_forall_notMem fun i k hk ↦ hqS (mem_iUnion_of_mem (i, k) hk)
  refine continuousOn_univ.1 ((hS.union_of_isClosed hC (hlf.isClosed_iUnion hcl)
    isClosed_closure).mono fun q _ ↦ ?_)
  by_cases hq : q ∈ ⋃ ik, T ik
  · exact Or.inl hq
  · exact Or.inr (subset_closure hq)

end Glue

section Class

variable {X : Type} [TopologicalSpace X] {x y : C(AddCircle (1 : ℝ), X)} {w : ℝ × ℝ → X}
  {hw : Continuous w} {hloop : ∀ s, w (s, 0) = w (s, 1)}
  {h₀ : ∀ t : I, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t))}
  {h₁ : ∀ t : I, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y.toLoop t))}

/-- **Gluing maps on discs into a cylinder with asymptotic ends shifts its class by the sum of the
classes of the doubled discs.** Read `ℝ × ℝ` as `ℂ` through `(s, t) ↦ s + t i`. Let
`w : ℝ × ℝ → X` be a continuous cylinder, `1`-periodic in `t`, that tends to the loop of `x` as
`s → -∞` and to the loop of `y` as `s → +∞`. Let `closedBall (z i) (r i)`, with `0 < r i`, be a
finite family of pairwise disjoint closed discs in one open strip `c < im < c + 1`, and let `g i`
be continuous on the disc `i` and agree with `w` on its circle. Then the class `ofAsymptotic` of
`w`, minus that of the glued cylinder `glueDiscs w z r g`, is the sum over `i` of the spherical
classes of the doubled discs with `g i` on the disc and `w` on its image under the inversion in
the circle. -/
theorem coe_ofAsymptotic_vsub_ofAsymptotic_glueDiscs
    (hper : ∀ s t, w (s, t + 1) = w (s, t)) {ι : Type*} [Fintype ι] {z : ι → ℂ} {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) {c : ℝ}
    (hD : ∀ i, closedBall (z i) (r i) ⊆ Complex.im ⁻¹' Ioo c (c + 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (closedBall (z i) (r i)) (closedBall (z j) (r j)))
    {g : ι → ℂ → X} (hg : ∀ i, ContinuousOn (g i) (closedBall (z i) (r i)))
    (hgw : ∀ i, EqOn (g i) (fun p ↦ w (p.re, p.im)) (sphere (z i) (r i))) :
    ↑(ofAsymptotic hw hloop h₀ h₁ -ᵥ
        ofAsymptotic (continuous_glueDiscs hw hper hD hdisj hg hgw)
          (glueDiscs_apply_zero_eq_apply_one hD hdisj hper)
          (fun t ↦ tendsto_glueDiscs_atBot (h₀ t)) (fun t ↦ tendsto_glueDiscs_atTop (h₁ t)) :
        torusClasses (ZerothHomotopy.mk x)) =
      ((∑ i, sphericalClass
        (doubledDisc (z i) (hr i) (g i) (fun p ↦ w (p.re, p.im)) (hg i)
          (hw.comp (Complex.continuous_re.prodMk Complex.continuous_im)).continuousOn (hgw i)) :
          sphericalClasses X 1) :
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) :=
  coe_ofAsymptotic_vsub_ofAsymptotic_eq_sum_sphericalClass_doubledDisc hper
    (glueDiscs_apply_add_one hD hdisj hper) hr hD hdisj
    (fun p hp hnot ↦ (glueDiscs_apply_of_notMem hD hp hnot).symm)
    (fun _ ↦ (hw.comp (by fun_prop)).continuousOn) hg (fun i ↦ (hgw i).symm) (fun _ _ _ ↦ rfl)
    (fun i _ hp ↦ glueDiscs_apply_of_mem_closedBall hD hdisj hp)

end Class

end CylinderClass

end SymplecticGeometry

end
