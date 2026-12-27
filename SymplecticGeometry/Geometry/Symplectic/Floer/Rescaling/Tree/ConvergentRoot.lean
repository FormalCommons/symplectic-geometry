/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Topology.Algebra.Module.AddSMul

/-!
# Converging roots of rescalings

The root `(sₙ, εₙ, w₀)` of the rescalings `w ↦ uₙ(sₙ + εₙ w)` of a bubble tree
(`TauCeti.SmoothTwoForm.IsBubbleTree`) is a *converging root about `c₀`* when its scales are
eventually positive and converge and its point `sₙ + εₙ w₀` tends to `c₀`. These are the
hypotheses under which Tau Ceti builds a level at the root
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_isBubbleLevel`), and they pass
from a level to the roots of its children. This file names the property, so that the theorems on
bubble trees take it as one hypothesis.

## Main results

In the namespace `SymplecticGeometry`:

* `IsConvergentRoot`: a root of rescalings with eventually positive converging scales, whose
  point at the root tends to a given `c₀`;
* `IsConvergentRoot.zero_one`: the trivial root `(0, 1, z)` is a converging root about `z`;
* `IsConvergentRoot.comp_tendsto`: a converging root stays one along a subsequence;
* `IsConvergentRoot.comp_strictMono`: the same for a strictly increasing `φ`, in the form that
  `TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono` takes.

In the namespace `TauCeti.SmoothTwoForm`:

* `IsBubbleLevel.eventually_norm_sub_lt_and_mul_lt`: for any level with eventually positive
  scales `εₙ`, eventually the composed centres are close to the point `sₙ + εₙ w₀` at which it is
  found, and the composed scales are small, both at the scale `εₙ`;
* `IsBubbleLevel.tendsto_mul_scale_and_tendsto_add_smul`: below a level whose root is an
  `IsConvergentRoot` for `c₀`, the composed scales tend to `0⁺` and the composed centres tend to
  `c₀`;
* `IsBubbleLevel.isConvergentRoot`: the root of every child of such a level is an
  `IsConvergentRoot` for `c₀` too.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (the soft rescaling) and the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Topology

namespace SymplecticGeometry

/-- **A converging root about a point.** The root `(sₙ, εₙ, w₀)` of the rescalings
`w ↦ uₙ(sₙ + εₙ w)` has eventually positive scales `εₙ`, which converge, and its point
`sₙ + εₙ w₀` tends to `c₀`. Below a level whose root has this property, the root of every child
has it too (`TauCeti.SmoothTwoForm.IsBubbleLevel.isConvergentRoot`). -/
structure IsConvergentRoot (c₀ : ℝ × ℝ) (s : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w₀ : ℝ × ℝ) : Prop where
  /-- The scales are eventually positive. -/
  eventually_pos : ∀ᶠ n in atTop, 0 < ε n
  /-- The scales converge. -/
  exists_tendsto : ∃ ε₀, Tendsto ε atTop (𝓝 ε₀)
  /-- The point at the root tends to `c₀`. -/
  tendsto : Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 c₀)

/-- The trivial root `(0, 1, z)`, with constant centres `0` and constant scales `1`, is a
converging root about its point `z`. -/
theorem IsConvergentRoot.zero_one (z : ℝ × ℝ) : IsConvergentRoot z (fun _ ↦ 0) (fun _ ↦ 1) z :=
  ⟨.of_forall fun _ ↦ one_pos, ⟨1, tendsto_const_nhds⟩, by simp⟩

/-- A converging root about `c₀` stays one along every sequence of indices tending to infinity,
such as a subsequence. -/
theorem IsConvergentRoot.comp_tendsto {c₀ : ℝ × ℝ} {s : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w₀ : ℝ × ℝ}
    (h : IsConvergentRoot c₀ s ε w₀) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    IsConvergentRoot c₀ (s ∘ φ) (ε ∘ φ) w₀ :=
  ⟨hφ.eventually h.eventually_pos, h.exists_tendsto.imp fun _ h₀ ↦ h₀.comp hφ, h.tendsto.comp hφ⟩

/-- A converging root about `c₀` stays one along a strictly increasing `φ`. With `hφ` first and
the root strict-implicit, `IsConvergentRoot.comp_strictMono hφ` is the hypothesis on the property
of the roots under which a tree of spheres is read along `φ`
(`TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono`). -/
theorem IsConvergentRoot.comp_strictMono {c₀ : ℝ × ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ (h : IsConvergentRoot c₀ s ε w₀) :
    IsConvergentRoot c₀ (s ∘ φ) (ε ∘ φ) w₀ :=
  h.comp_tendsto hφ.tendsto_atTop

end SymplecticGeometry

open SymplecticGeometry (IsConvergentRoot)

namespace TauCeti.SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
  {e : M → F} {u : ℕ → ℝ × ℝ → M} {s s' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w₀ : ℝ × ℝ}
  {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {q : M} {m' : ℝ × ℝ → ℝ} {a : ℝ}

/-- **The scales and centres below a level about one point.** Let
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level whose root is an `IsConvergentRoot` for
`c₀`: it has eventually positive scales `εₙ → ε₀` and centres with `sₙ + εₙ w₀ → c₀`. Then its
composed scales `κₙ = εₙ ε'ₙ` tend to `0` from above, and its composed centres
`cₙ = sₙ + εₙ s'ₙ` tend to `c₀`. -/
theorem IsBubbleLevel.tendsto_mul_scale_and_tendsto_add_smul
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) {c₀ : ℝ × ℝ}
    (hP : IsConvergentRoot c₀ s ε w₀) :
    Tendsto (fun n ↦ ε n * ε' n) atTop (𝓝[>] 0) ∧
      Tendsto (fun n ↦ s n + ε n • s' n) atTop (𝓝 c₀) := by
  obtain ⟨hε, ⟨_, hε₀⟩, hsw⟩ := hP
  exact ⟨h.tendsto_mul_scale hε hε₀, tendsto_add_smul_of_tendsto_add_smul hε₀ hsw h.tendsto_center⟩

/-- For a level found in the rescaling `(s, ε)` with eventually positive scales `εₙ`, any `R` and
any `r > 0`, eventually the composed centres `sₙ + εₙ s'ₙ` lie within `εₙ r / 2` of
`sₙ + εₙ w₀`, and the composed scales `κₙ = εₙ ε'ₙ` satisfy `κₙ R < εₙ r / 2`. -/
theorem IsBubbleLevel.eventually_norm_sub_lt_and_mul_lt
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) (hε : ∀ᶠ n in atTop, 0 < ε n)
    (R : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop,
      ‖s n + ε n • s' n - (s n + ε n • w₀)‖ < ε n * r / 2 ∧ ε n * ε' n * R < ε n * r / 2 := by
  have hε'R : Tendsto (fun n ↦ ε' n * R) atTop (𝓝 0) := by
    simpa using (tendsto_nhds_of_tendsto_nhdsWithin h.tendsto_scale).mul_const R
  filter_upwards [hε, h.tendsto_center (Metric.ball_mem_nhds w₀ (half_pos hr)),
    hε'R.eventually (gt_mem_nhds (half_pos hr))]
    with n hεn (hs'n : dist (s' n) w₀ < r / 2) (hRn : ε' n * R < r / 2)
  refine ⟨?_, ?_⟩
  · rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hεn.le,
      ← dist_eq_norm, mul_div_assoc]
    exact mul_lt_mul_of_pos_left hs'n hεn
  · rw [mul_assoc, mul_div_assoc]
    exact mul_lt_mul_of_pos_left hRn hεn

/-- **The roots of the children of a level about one point.** Let
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level whose root is an `IsConvergentRoot` for
`c₀`. Then for every point `z`, the root `(cₙ, κₙ, z)` of a child at `z`, with composed centres
`cₙ = sₙ + εₙ s'ₙ` and composed scales `κₙ = εₙ ε'ₙ`, is an `IsConvergentRoot` for `c₀` too: the
scales `κₙ` are eventually positive and tend to `0`, and `cₙ + κₙ z → c₀`. -/
theorem IsBubbleLevel.isConvergentRoot
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) {c₀ : ℝ × ℝ}
    (hP : IsConvergentRoot c₀ s ε w₀) (z : ℝ × ℝ) :
    IsConvergentRoot c₀ (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z := by
  obtain ⟨hε, ⟨_, hε₀⟩, hsw⟩ := hP
  have hκ := h.tendsto_mul_scale hε hε₀
  exact ⟨hκ.eventually self_mem_nhdsWithin, ⟨0, tendsto_nhds_of_tendsto_nhdsWithin hκ⟩,
    h.tendsto_add_smul hε₀ hsw z⟩

end TauCeti.SmoothTwoForm

end
