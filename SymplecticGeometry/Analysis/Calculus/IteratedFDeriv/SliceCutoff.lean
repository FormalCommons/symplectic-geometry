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
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Cutting off the slices of a smooth map

Let `f : Q → E → G` be such that `(q, x) ↦ f q x` is `C^n` on `U ∩ (S × E)`, where `U ⊆ Q × E` is
open and `S ⊆ Q` has unique derivatives, such as the range of a model with corners. Let `K ⊆ E` be
compact with `{q₀} × K ⊆ U` and `q₀ ∈ S`, and let `q i → q₀` within `S`. The slices `f (q i)` and
`f q₀` need not be defined, or smooth, away from `U`. This file replaces them by maps that are
`C^n` on all of `E`, that agree with them on a fixed open neighbourhood `W` of `K` (for `i`
eventually), and whose derivatives of every order up to `n` converge uniformly on `E`. Moreover
`{a} × W ⊆ U` for every parameter `a` near `q₀`, so callers need not apply the tube lemma again.

The first step is the convergence itself. By the tube lemma, `U` contains a box `N × V` around
`{q₀} × K` with `N` and `V` open, and `(S ∩ N) × V` has unique derivatives. On that set the
derivatives of the slices are jointly continuous, by Tau Ceti's
`ContDiffOn.continuousOn_iteratedFDerivWithin_prod_right`, and joint continuity on a product with
the compact set `K` gives uniform convergence on `K` along parameters converging within `S`
(`IsCompact.mem_uniformity_of_prod`). The proof adapts that of Tau Ceti's
`ContDiffOn.tendstoUniformlyOn_iteratedFDeriv_slice`, which is the case of an open domain and of
parameters converging in all of `Q`.

The cut-off multiplies the slices by a smooth cut-off `χ` that is `1` near `K` and whose
topological support is compact and lies in the slice of `U` over `q₀`. By the tube lemma the
support then lies in the slice of `U` over every parameter near `q₀`. On the support, the
derivatives converge uniformly by the first step applied to `(q, x) ↦ χ x • f q x`; off the
support, all the maps vanish near the point.

## Main results

* `ContDiffOn.tendstoUniformlyOn_iteratedFDeriv_slice_of_uniqueDiffOn`: the derivatives of the
  slices converge uniformly on `K` along parameters converging within `S`.
* `ContDiffOn.exists_contDiff_cutoff_slice_of_uniqueDiffOn`: the cut-off family and its limit,
  for parameters converging within `S`.
* `ContDiffOn.exists_contDiff_cutoff_slice`: the same for a map that is `C^n` on an open set and
  parameters converging in `Q`.
-/

public section

open Filter Set Topology

namespace ContDiffOn

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Uniform convergence of the derivatives of slices, for parameters in a set.** Let `D ⊆ P × E`
be open, let `S ⊆ P` have unique derivatives, and let `f` be `C^i` on `D ∩ (S × E)`. Let `K` be
compact with `{a₀} × K ⊆ D` and `a₀ ∈ S`, and let `g a` agree with the slice `x ↦ f (a, x)`
wherever `(a, x) ∈ D`, for `a` eventually along a filter `l ≤ 𝓝[S] a₀`. Then the `i`-th
derivatives of `g a` converge to those of `x ↦ f (a₀, x)` uniformly on `K` along `l`.

For `S = univ` this is Tau Ceti's `ContDiffOn.tendstoUniformlyOn_iteratedFDeriv_slice`. -/
theorem tendstoUniformlyOn_iteratedFDeriv_slice_of_uniqueDiffOn {f : P × E → F}
    {D : Set (P × E)} {S : Set P} {i : ℕ} (hf : ContDiffOn 𝕜 i f (D ∩ S ×ˢ univ))
    (hD : IsOpen D) (hS : UniqueDiffOn 𝕜 S) {a₀ : P} (ha₀ : a₀ ∈ S) {K : Set E}
    (hK : IsCompact K) (hKD : ∀ x ∈ K, (a₀, x) ∈ D) {l : Filter P} (hl : l ≤ 𝓝[S] a₀)
    {g : P → E → F} (hg : ∀ᶠ a in l, ∀ x, (a, x) ∈ D → g a x = f (a, x)) :
    TendstoUniformlyOn (fun a ↦ iteratedFDeriv 𝕜 i (g a))
      (iteratedFDeriv 𝕜 i fun x ↦ f (a₀, x)) l K := by
  -- A box `N × V ⊆ D` around `{a₀} × K`, with `N` and `V` open.
  obtain ⟨N, V, hN, hV, ha₀N, hKV, hNV⟩ := generalized_tube_lemma isCompact_singleton hK hD
    (by rintro ⟨a, x⟩ ⟨rfl, hx⟩; exact hKD x hx)
  have ha₀N : a₀ ∈ N := ha₀N rfl
  -- On `(S ∩ N) × V` the derivatives of the slices are jointly continuous.
  have hsub : (S ∩ N) ×ˢ V ⊆ D ∩ S ×ˢ univ := fun r hr ↦
    ⟨hNV ⟨hr.1.2, hr.2⟩, hr.1.1, mem_univ _⟩
  have hc := (hf.mono hsub).continuousOn_iteratedFDerivWithin_prod_right
    ((hS.inter hN).prod hV.uniqueDiffOn) i le_rfl
  have hΦ : ContinuousOn (Function.uncurry fun a y ↦ iteratedFDeriv 𝕜 i (fun z ↦ f (a, z)) y)
      ((S ∩ N) ×ˢ K) :=
    (hc.mono (prod_mono_right hKV)).congr fun r hr ↦
      (iteratedFDerivWithin_of_isOpen i hV (hKV hr.2)).symm
  have hSN : 𝓝[S ∩ N] a₀ = 𝓝[S] a₀ :=
    nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hN.mem_nhds ha₀N))
  have h : TendstoUniformlyOn (fun a ↦ iteratedFDeriv 𝕜 i fun z ↦ f (a, z))
      (iteratedFDeriv 𝕜 i fun x ↦ f (a₀, x)) l K := fun u hu ↦ by
    obtain ⟨v, hv, hvu⟩ := hK.mem_uniformity_of_prod hΦ ⟨ha₀, ha₀N⟩ (symm_le_uniformity hu)
    rw [hSN] at hv
    filter_upwards [hl hv] with a ha x hx using hvu a ha x hx
  refine h.congr ?_
  -- Eventually `a ∈ S ∩ N`, and then `g a` agrees with the slice of `f` on the open set `V`.
  filter_upwards [hl (hSN ▸ self_mem_nhdsWithin), hg] with a ha hga x hx
  refine (EventuallyEq.iteratedFDeriv 𝕜 ?_ i).eq_of_nhds
  filter_upwards [hV.mem_nhds (hKV hx)] with y hy
  exact (hga y (hNV ⟨ha.2, hy⟩)).symm

end NontriviallyNormedField

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Cutting off the slices of a smooth map along parameters converging within a set.** Let
`U ⊆ Q × E` be open, with `E` finite-dimensional, let `S ⊆ Q` have unique derivatives, and let
`(q, x) ↦ f q x` be `C^n` on `U ∩ (S × E)`. Let `K ⊆ E` be compact with `{q₀} × K ⊆ U` and
`q₀ ∈ S`, and let `q i → q₀` within `S` along `l`. Then there are an open neighbourhood `W` of
`K`, with `{a} × W ⊆ U` for every `a` near `q₀`, and maps `g₀` and `g i`, all `C^n` on `E`, such
that `g₀ = f q₀` on `W`, eventually `g i = f (q i)` on `W`, and for every `k ≤ n` the `k`-th
derivatives of `g i` converge uniformly on `E` to that of `g₀`. -/
theorem exists_contDiff_cutoff_slice_of_uniqueDiffOn {n : ℕ∞} {f : Q → E → G}
    {U : Set (Q × E)} {S : Set Q}
    (hf : ContDiffOn ℝ n (fun r : Q × E ↦ f r.1 r.2) (U ∩ S ×ˢ univ)) (hU : IsOpen U)
    (hS : UniqueDiffOn ℝ S) {K : Set E} (hK : IsCompact K) {q₀ : Q} (hq₀ : q₀ ∈ S)
    (hKU : {q₀} ×ˢ K ⊆ U) {ι : Type*} {l : Filter ι} {q : ι → Q}
    (hq : Tendsto q l (𝓝[S] q₀)) :
    ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ (∀ᶠ a in 𝓝 q₀, ∀ x ∈ W, (a, x) ∈ U) ∧
      ∃ (g₀ : E → G) (g : ι → E → G),
      ContDiff ℝ n g₀ ∧ (∀ i, ContDiff ℝ n (g i)) ∧ EqOn g₀ (f q₀) W ∧
      (∀ᶠ i in l, EqOn (g i) (f (q i)) W) ∧
      ∀ k : ℕ, (k : ℕ∞) ≤ n →
        TendstoUniformly (fun i ↦ iteratedFDeriv ℝ k (g i)) (iteratedFDeriv ℝ k g₀) l := by
  classical
  -- A cut-off `χ`, equal to `1` near `K`, with compact support in the slice of `U` over `q₀`.
  have hU₀ : IsOpen {x | (q₀, x) ∈ U} := hU.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨χ, hχ, -, hχ1, hχc, hχS⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one hU₀ fun x hx ↦ hKU (mk_mem_prod rfl hx)
  -- The tube lemma: the support lies in the slice of `U` over every parameter in `N`.
  obtain ⟨N, V, hN, hV, hq₀N, hχV, hNV⟩ := generalized_tube_lemma isCompact_singleton
    hχc.isCompact hU (by rintro ⟨a, x⟩ ⟨rfl, hx⟩; exact hχS hx)
  have hq₀N : q₀ ∈ N := hq₀N rfl
  have hχn : ContDiff ℝ n χ := hχ.of_le (by exact_mod_cast le_top)
  have hNVS : N ×ˢ V ∩ S ×ˢ univ ⊆ U ∩ S ×ˢ univ := fun _ hr ↦ ⟨hNV hr.1, hr.2⟩
  -- Off the support of `χ`, the derivatives of every cut-off slice vanish.
  have hzero' (a : Q) (k : ℕ) {x : E} (hx : x ∉ tsupport χ) :
      iteratedFDeriv ℝ k (fun y ↦ χ y • f a y) x = 0 :=
    Function.notMem_support.1 fun h ↦
      hx (tsupport_smul_subset_left _ _ (support_iteratedFDeriv_subset k h))
  -- For a parameter in `S ∩ N`, the cut-off slice is `C^n` on all of `E`.
  have hsmooth {a : Q} (ha : a ∈ S ∩ N) : ContDiff ℝ n fun x ↦ χ x • f a x :=
    ((hf.mono hNVS).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx ↦
      ⟨mk_mem_prod ha.2 hx, mk_mem_prod ha.1 (mem_univ _)⟩
      ).contDiff_smul_of_tsupport_subset hV hχn.contDiffOn hχV
  let g₀ : E → G := fun x ↦ χ x • f q₀ x
  let g : Q → E → G := fun a ↦ if a ∈ S ∩ N then fun x ↦ χ x • f a x else g₀
  have hgN {a : Q} (ha : a ∈ S ∩ N) : g a = fun x ↦ χ x • f a x := by simp only [g, ha, ite_true]
  have hg (a : Q) : ContDiff ℝ n (g a) := by
    dsimp only [g]
    split_ifs with ha
    exacts [hsmooth ha, hsmooth ⟨hq₀, hq₀N⟩]
  have hW : ∀ x ∈ interior {x | χ x = 1}, ∀ a, χ x • f a x = f a x := fun x hx a ↦ by
    rw [interior_subset hx, one_smul]
  have hNS : S ∩ N ∈ 𝓝[S] q₀ := inter_mem_nhdsWithin S (hN.mem_nhds hq₀N)
  have hNl : ∀ᶠ i in l, q i ∈ S ∩ N := hq hNS
  -- The interior of `{χ = 1}` lies in the support of `χ`, hence in the tube's factor `V`.
  have hWV : interior {x | χ x = 1} ⊆ V := fun x hx ↦
    hχV (subset_tsupport χ (by rw [Function.mem_support, interior_subset hx]; exact one_ne_zero))
  refine ⟨interior {x | χ x = 1}, isOpen_interior,
    fun x hx ↦ mem_interior_iff_mem_nhds.2 (hχ1 x hx),
    mem_of_superset (hN.mem_nhds hq₀N) fun a ha x hx ↦ hNV (mk_mem_prod ha (hWV hx)), g₀,
    fun i ↦ g (q i), hsmooth ⟨hq₀, hq₀N⟩, fun i ↦ hg (q i), fun x hx ↦ hW x hx q₀, ?_,
    fun k hk ↦ ?_⟩
  · filter_upwards [hNl] with i hi x hx
    rw [hgN hi]
    exact hW x hx (q i)
  -- On the support of `χ`, the derivatives converge uniformly by the slice lemma.
  have hF : ContDiffOn ℝ k (fun r : Q × E ↦ χ r.2 • f r.1 r.2) (N ×ˢ V ∩ S ×ˢ univ) :=
    ((hχn.comp contDiff_snd).contDiffOn.smul (hf.mono hNVS)).of_le (by exact_mod_cast hk)
  have h₁ := Metric.tendstoUniformlyOn_iff.1
    (hF.tendstoUniformlyOn_iteratedFDeriv_slice_of_uniqueDiffOn (hN.prod hV) hS hq₀
      hχc.isCompact (fun x hx ↦ mk_mem_prod hq₀N (hχV hx)) le_rfl (g := g)
      (by filter_upwards [hNS] with a ha x _ using congrFun (hgN ha) x))
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  filter_upwards [hq (h₁ ε hε), hNl] with i hi hiN x
  by_cases hx : x ∈ tsupport χ
  · exact hi x hx
  · rw [hgN hiN, hzero' q₀ k hx, hzero' (q i) k hx, dist_self]
    exact hε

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
        TendstoUniformly (fun i ↦ iteratedFDeriv ℝ k (g i)) (iteratedFDeriv ℝ k g₀) l :=
  exists_contDiff_cutoff_slice_of_uniqueDiffOn (hf.mono inter_subset_left) hU uniqueDiffOn_univ
    hK (mem_univ q₀) hKU (by rwa [nhdsWithin_univ])

end ContDiffOn

end
