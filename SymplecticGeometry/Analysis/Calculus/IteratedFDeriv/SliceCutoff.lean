/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.IteratedFDeriv.SliceLimit

/-!
# Cutting off the slices of a smooth map

Let `f : Q → E → G` be such that `(q, x) ↦ f q x` is `C^n` on an open set `U ⊆ Q × E`, let
`K ⊆ E` be compact with `{q₀} × K ⊆ U`, and let `q i → q₀`. The slices `f (q i)` and `f q₀` need
not be defined, or smooth, away from `U`. This file replaces them by maps that are `C^n` on all of
`E`, that agree with them on a fixed open neighbourhood `W` of `K` (for `i` eventually), and whose
derivatives of every order up to `n` converge uniformly on `E`. Moreover `{a} × W ⊆ U` for every
parameter `a` near `q₀`, so callers need not apply the tube lemma again.

The construction multiplies the slices by a smooth cut-off `χ` that is `1` near `K` and whose
topological support is compact and lies in the slice of `U` over `q₀`. By the tube lemma the
support then lies in the slice of `U` over every parameter near `q₀`. On the support, the
derivatives converge uniformly by Tau Ceti's `ContDiffOn.tendstoUniformlyOn_iteratedFDeriv_slice`
applied to `(q, x) ↦ χ x • f q x`; off the support, all the maps vanish near the point.

## Main results

* `ContDiffOn.exists_contDiff_cutoff_slice`: the cut-off family and its limit.
-/

public section

open Filter Set Topology

namespace ContDiffOn

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Cutting off the slices of a smooth map along a convergent family of parameters.** Let
`(q, x) ↦ f q x` be `C^n` on an open set `U ⊆ Q × E`, with `E` finite-dimensional, let `K ⊆ E`
be compact with `{q₀} × K ⊆ U`, and let `q i → q₀` along `l`. Then there are an open
neighbourhood `W` of `K`, with `{a} × W ⊆ U` for every `a` near `q₀`, and maps `g₀` and `g i`,
all `C^n` on `E`, such that `g₀ = f q₀` on `W`, eventually `g i = f (q i)` on `W`, and for every
`k ≤ n` the `k`-th derivatives of `g i` converge uniformly on `E` to that of `g₀`. -/
theorem exists_contDiff_cutoff_slice {n : ℕ∞} {f : Q → E → G} {U : Set (Q × E)}
    (hf : ContDiffOn ℝ n (fun r : Q × E ↦ f r.1 r.2) U) (hU : IsOpen U) {K : Set E}
    (hK : IsCompact K) {q₀ : Q} (hKU : {q₀} ×ˢ K ⊆ U) {ι : Type*} {l : Filter ι}
    {q : ι → Q} (hq : Tendsto q l (𝓝 q₀)) :
    ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ (∀ᶠ a in 𝓝 q₀, ∀ x ∈ W, (a, x) ∈ U) ∧
      ∃ (g₀ : E → G) (g : ι → E → G),
      ContDiff ℝ n g₀ ∧ (∀ i, ContDiff ℝ n (g i)) ∧ EqOn g₀ (f q₀) W ∧
      (∀ᶠ i in l, EqOn (g i) (f (q i)) W) ∧
      ∀ k : ℕ, (k : ℕ∞) ≤ n →
        TendstoUniformly (fun i ↦ iteratedFDeriv ℝ k (g i)) (iteratedFDeriv ℝ k g₀) l := by
  classical
  -- A cut-off `χ`, equal to `1` near `K`, with compact support in the slice of `U` over `q₀`.
  have hS : IsOpen {x | (q₀, x) ∈ U} := hU.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨χ, hχ, -, hχ1, hχc, hχS⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one hS fun x hx ↦ hKU (mk_mem_prod rfl hx)
  -- The tube lemma: the support lies in the slice of `U` over every parameter in `N`.
  obtain ⟨N, V, hN, hV, hq₀N, hχV, hNV⟩ := generalized_tube_lemma isCompact_singleton
    hχc.isCompact hU (by rintro ⟨a, x⟩ ⟨rfl, hx⟩; exact hχS hx)
  have hq₀N : q₀ ∈ N := hq₀N rfl
  have hχn : ContDiff ℝ n χ := hχ.of_le (by exact_mod_cast le_top)
  -- Off the support of `χ`, the derivatives of every cut-off slice vanish.
  have hzero' (a : Q) (k : ℕ) {x : E} (hx : x ∉ tsupport χ) :
      iteratedFDeriv ℝ k (fun y ↦ χ y • f a y) x = 0 :=
    Function.notMem_support.1 fun h ↦
      hx (tsupport_smul_subset_left _ _ (support_iteratedFDeriv_subset k h))
  -- For a parameter in `N`, the cut-off slice is `C^n` on all of `E`.
  have hsmooth {a : Q} (ha : a ∈ N) : ContDiff ℝ n fun x ↦ χ x • f a x :=
    ((hf.mono hNV).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx ↦ mk_mem_prod ha hx
      ).contDiff_smul_of_tsupport_subset hV hχn.contDiffOn hχV
  let g₀ : E → G := fun x ↦ χ x • f q₀ x
  let g : Q → E → G := fun a ↦ if a ∈ N then fun x ↦ χ x • f a x else g₀
  have hgN {a : Q} (ha : a ∈ N) : g a = fun x ↦ χ x • f a x := by simp [g, ha]
  have hg (a : Q) : ContDiff ℝ n (g a) := by
    dsimp only [g]
    split_ifs with ha
    exacts [hsmooth ha, hsmooth hq₀N]
  have hW : ∀ x ∈ interior {x | χ x = 1}, ∀ a, χ x • f a x = f a x := fun x hx a ↦ by
    rw [interior_subset hx, one_smul]
  have hNl : ∀ᶠ i in l, q i ∈ N := hq (hN.mem_nhds hq₀N)
  -- The interior of `{χ = 1}` lies in the support of `χ`, hence in the tube's factor `V`.
  have hWV : interior {x | χ x = 1} ⊆ V := fun x hx ↦
    hχV (subset_tsupport χ (by rw [Function.mem_support, interior_subset hx]; exact one_ne_zero))
  refine ⟨interior {x | χ x = 1}, isOpen_interior,
    fun x hx ↦ mem_interior_iff_mem_nhds.2 (hχ1 x hx),
    mem_of_superset (hN.mem_nhds hq₀N) fun a ha x hx ↦ hNV (mk_mem_prod ha (hWV hx)), g₀,
    fun i ↦ g (q i), hsmooth hq₀N, fun i ↦ hg (q i), fun x hx ↦ hW x hx q₀, ?_, fun k hk ↦ ?_⟩
  · filter_upwards [hNl] with i hi x hx
    rw [hgN hi]
    exact hW x hx (q i)
  -- On the support of `χ`, the derivatives converge uniformly by the slice lemma.
  have hF : ContDiffOn ℝ k (fun r : Q × E ↦ χ r.2 • f r.1 r.2) (N ×ˢ V) :=
    ((hχn.comp contDiff_snd).contDiffOn.smul (hf.mono hNV)).of_le (by exact_mod_cast hk)
  have h₁ := Metric.tendstoUniformlyOn_iff.1 (hF.tendstoUniformlyOn_iteratedFDeriv_slice
    (hN.prod hV) hχc.isCompact (fun x hx ↦ mk_mem_prod hq₀N (hχV hx)) le_rfl (g := g)
    (by filter_upwards [hN.mem_nhds hq₀N] with a ha x _ using congrFun (hgN ha) x))
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  filter_upwards [hq (h₁ ε hε), hNl] with i hi hiN x
  by_cases hx : x ∈ tsupport χ
  · exact hi x hx
  · rw [hgN hiN, hzero' q₀ k hx, hzero' (q i) k hx, dist_self]
    exact hε

end ContDiffOn

end
