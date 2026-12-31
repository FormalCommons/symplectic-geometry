/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.Regularity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import SymplecticGeometry.Analysis.Normed.Operator.Bilinear
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Regularity of a differential applied to a field along a map

Let `f : M → F` be a map from a manifold to a normed space, `g : N → M` a map between
manifolds, and `V` a field of tangent vectors along `g`, so that `V q` lies in the tangent space
of `M` at `g q`. This file gives the regularity at a point of `q ↦ df_{g q} (V q)`, from that of
`f` at `g p` and that of the map `q ↦ ⟨g q, V q⟩` into the tangent bundle at `p`.

Tau Ceti states the regularity of the differential applied to tangent vectors on the tangent
bundle itself (`ContMDiffAt.contMDiffAt_mvfderiv_apply`), and the differentiable form for a
vector field along the identity (`TauCeti.mdifferentiableAt_mvfderiv_apply`). The lemmas here
compose the first with a map into the tangent bundle, as the proof of the second does.
Along the identity, for a vector field on `M`, the `C^m` statement is Mathlib's
`ContMDiffAt.mvfderiv` (globally, `ContMDiff.mvfderiv`); use those in that case.

## Main results

* `ContMDiffAt.mvfderiv_apply`: if `f` is `C^n` at `g p` and `q ↦ ⟨g q, V q⟩` is `C^m` at `p`,
  with `m + 1 ≤ n`, then `q ↦ df_{g q} (V q)` is `C^m` at `p`;
* `ContMDiffAt.continuousAt_mvfderiv_apply`: its case `m = 0`, with continuity as conclusion;
* `MDifferentiableAt.mvfderiv_apply`: if `f` is `C^n` at `g p` with `2 ≤ n` and
  `q ↦ ⟨g q, V q⟩` is differentiable at `p`, then so is `q ↦ df_{g q} (V q)`. This extends
  `TauCeti.mdifferentiableAt_mvfderiv_apply` from vector fields to fields along a map;
* `ContMDiffAt.contMDiffAt_mvfderiv_uncurry_apply`: for a family `G : N → M → F` jointly
  `C^(n+1)` at `(p, g p)` and a field `V` along `g` which is `C^n` at `p`, the map
  `q ↦ d(G q)_{g q} (V q)` is `C^n` at `p`;
* `ContMDiffAt.continuousAt_mvfderiv_uncurry_apply`: for a family `G : N → M → F` jointly `C¹`
  at `(p, g p)` and a field `V` along `g` continuous at `p`, `q ↦ d(G q)_{g q} (V q)` is
  continuous at `p`. Both apply Tau Ceti's `ContMDiffAt.contMDiffAt_totalSpaceMk_mvfderiv_uncurry`
  along the graph of `g`;
* `ContMDiffAt.continuousAt_mfderiv_comp_mfderiv_of_mem_maximalAtlas`: for a family
  `G : N → M → M'` jointly `C¹` at `(p, x)` and a chart `e` of the maximal `C¹` atlas of `M'` at
  `G p x`, the differential of `G q` at `x` read in `e` is continuous in `q` at `p`;
* `continuousOn_mfderiv_comp_mfderiv_comp_inverse_of_mem_maximalAtlas`: for a family
  `G : N → M' → M'` and a chart `e` of the maximal `C¹` atlas of `M'`, the differential of `G q`
  at `x`, read in `e` at both ends, is continuous in `q` on any set of parameters at which `G` is
  jointly `C¹` at `(q, x)` and `G q x` lies in the source of `e`;
* `mfderiv_comp_inverse_mfderiv_chart_eq_fderiv_comp_symm`: for a chart `q` of the maximal `C¹`
  atlas of a manifold modelled on `E`, the differential of a map `f` at `z`, composed with the
  inverse of the differential of `q` at `z`, is the derivative of `f ∘ q.symm` at `q z`;
* `ContMDiffAt.continuousAt_mfderiv_comp_inverse_mfderiv_chart`: so if `f` is `C¹` at a point
  `z₀` of the source of `q`, this map `E →L F` depends continuously on `z` at `z₀`. Its proof
  follows that of Tau Ceti's
  `TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_mvfderiv_comp_unstableFrame`, which reads
  a derivative in a chart in the same way;
* `ContMDiffAt.tendsto_mvfderiv_apply_of_tendsto_mfderiv_chart_apply`: so, along points
  `y a → z₀` and tangent vectors `X a` at `y a` whose readings in `q` converge to that of `X₀`,
  `df_{y a} (X a)` tends to `df_{z₀} X₀`;
* `ContMDiffAt.continuousAt_mfderiv_comp_mfderiv_comp_inverse_mfderiv_chart`: the same for the
  differential of a composite `f ∘ k`, written as `df_{k z} ∘ dk_z`, when `k` is `C¹` at `z₀` and
  `f` at `k z₀`;
* `ContMDiffAt.tendsto_mfderiv_comp_mfderiv_comp_of_tendsto_mfderiv_chart_comp`: so, along points
  `y a → z₀` and maps `L a` into the tangent spaces at `y a` whose readings in `q` converge,
  `df_{k (y a)} ∘ dk_{y a} ∘ L a` converges;
* `mfderiv_comp_comp_inverse_mfderiv_chart_eq_comp_fderiv`: the chain rule in this form, for a
  composite `a ∘ b` read in a chart `q` at a point `y` and in a chart `q'` of another manifold
  at `b y`.
-/

public section

open scoped ContDiff Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n m : ℕ∞ω} {f : M → F} {g : N → M} {V : ∀ q : N, TangentSpace I (g q)} {p : N}

/-- If `f` is `C^n` at `g p` and the field `V` along `g` is `C^m` at `p`, as a map into the
tangent bundle, with `m + 1 ≤ n`, then `q ↦ df_{g q} (V q)` is `C^m` at `p`. -/
theorem ContMDiffAt.mvfderiv_apply (hf : ContMDiffAt I 𝓘(𝕜, F) n f (g p))
    (hV : ContMDiffAt J I.tangent m (fun q ↦ (⟨g q, V q⟩ : TangentBundle I M)) p)
    (hmn : m + 1 ≤ n) :
    ContMDiffAt J 𝓘(𝕜, F) m (fun q ↦ mvfderiv I f (g q) (V q)) p :=
  (ContMDiffAt.contMDiffAt_mvfderiv_apply (p := (⟨g p, V p⟩ : TangentBundle I M)) hf hmn).comp
    p hV

/-- If `f` is `C^n` at `g p` with `1 ≤ n`, and the field `V` along `g` is `C^0` at `p`, as a map
into the tangent bundle, then `q ↦ df_{g q} (V q)` is continuous at `p`. -/
theorem ContMDiffAt.continuousAt_mvfderiv_apply (hf : ContMDiffAt I 𝓘(𝕜, F) n f (g p))
    (hV : ContMDiffAt J I.tangent 0 (fun q ↦ (⟨g q, V q⟩ : TangentBundle I M)) p)
    (hn : 1 ≤ n) :
    ContinuousAt (fun q ↦ mvfderiv I f (g q) (V q)) p :=
  (hf.mvfderiv_apply hV (by simpa using hn)).continuousAt

/-- If `f` is `C^n` at `g p` with `2 ≤ n`, and the field `V` along `g` is differentiable at `p`,
as a map into the tangent bundle, then `q ↦ df_{g q} (V q)` is differentiable at `p`. -/
theorem MDifferentiableAt.mvfderiv_apply (hf : ContMDiffAt I 𝓘(𝕜, F) n f (g p)) (hn : 2 ≤ n)
    (hV : MDifferentiableAt J I.tangent (fun q ↦ (⟨g q, V q⟩ : TangentBundle I M)) p) :
    MDifferentiableAt J 𝓘(𝕜, F) (fun q ↦ mvfderiv I f (g q) (V q)) p :=
  ((ContMDiffAt.contMDiffAt_mvfderiv_apply (p := (⟨g p, V p⟩ : TangentBundle I M)) (m := 1) hf
    (by simpa [one_add_one_eq_two] using hn)).mdifferentiableAt one_ne_zero).comp p hV

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {G : N → M → F} {g : N → M} {V : ∀ q : N, TangentSpace I (g q)} {p : N}

/-- If the family `G : N → M → F` is jointly `C^(n+1)` at `(p, g p)`, and the field `V` along `g`
is `C^n` at `p`, as a map into the tangent bundle, then `q ↦ d(G q)_{g q} (V q)` is `C^n` at
`p`. -/
theorem ContMDiffAt.contMDiffAt_mvfderiv_uncurry_apply
    (hG : ContMDiffAt (J.prod I) 𝓘(ℝ, F) (n + 1) (Function.uncurry G) (p, g p))
    (hV : ContMDiffAt J I.tangent n (fun q ↦ (⟨g q, V q⟩ : TangentBundle I M)) p) :
    ContMDiffAt J 𝓘(ℝ, F) n (fun q ↦ mvfderiv I (G q) (g q) (V q)) p := by
  have hg : ContMDiffAt J I n g p := (Bundle.contMDiffAt_proj (TangentSpace I)).comp p hV
  have hd : ContMDiffAt J (I.prod 𝓘(ℝ, E →L[ℝ] F)) n (fun q ↦ Bundle.TotalSpace.mk' (E →L[ℝ] F)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] F) (g q) (mvfderiv I (G q) (g q))) p :=
    ContMDiffAt.comp (f := fun q ↦ (q, g q)) p hG.contMDiffAt_totalSpaceMk_mvfderiv_uncurry
      (contMDiffAt_id.prodMk hg)
  exact (Bundle.contMDiffAt_totalSpace_iff.1
    (ContMDiffAt.clm_bundle_apply (F₂ := F) (E₂ := Bundle.Trivial M F) (b := g) (v := V) hd
      hV)).2

/-- If the family `G : N → M → F` is jointly `C¹` at `(p, g p)`, and the field `V` along `g` is
continuous at `p`, as a map into the tangent bundle, then `q ↦ d(G q)_{g q} (V q)` is continuous
at `p`. -/
theorem ContMDiffAt.continuousAt_mvfderiv_uncurry_apply
    (hG : ContMDiffAt (J.prod I) 𝓘(ℝ, F) 1 (Function.uncurry G) (p, g p))
    (hV : ContinuousAt (fun q ↦ (⟨g q, V q⟩ : TangentBundle I M)) p) :
    ContinuousAt (fun q ↦ mvfderiv I (G q) (g q) (V q)) p := by
  have hgraph : ContinuousAt (fun q ↦ (q, g q)) p :=
    continuousAt_id.prodMk ((FiberBundle.continuous_proj E _).continuousAt.comp hV)
  have hd : ContinuousAt (fun q ↦ Bundle.TotalSpace.mk' (E →L[ℝ] F)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] F) (g q) (mvfderiv I (G q) (g q))) p :=
    ContinuousAt.comp (f := fun q ↦ (q, g q))
      (hG.contMDiffAt_totalSpaceMk_mvfderiv_uncurry (n := 0)).continuousAt hgraph
  exact (Bundle.Trivial.isInducing_toProd M F).continuous.continuousAt.comp
    (ContinuousAt.clm_bundle_apply (b := g) (v := V) hd hV) |>.snd

/-- If the family `G : N → M → M'` is jointly `C¹` at `(p, x)`, where `M` is modelled on a
finite-dimensional space `E` and `M'` on `F`, and `e` is a chart of the maximal `C¹` atlas of
`M'` whose source contains `G p x`, then the differential of `G q` at `x`, read in `e` at
`G q x`, depends continuously on `q` at `p`. -/
theorem ContMDiffAt.continuousAt_mfderiv_comp_mfderiv_of_mem_maximalAtlas [FiniteDimensional ℝ E]
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace F M'] [IsManifold 𝓘(ℝ, F) 1 M']
    {G : N → M → M'} {e : OpenPartialHomeomorph M' F} {x : M}
    (hG : ContMDiffAt (J.prod I) 𝓘(ℝ, F) 1 (Function.uncurry G) (p, x))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) 1 M') (hx : G p x ∈ e.source) :
    ContinuousAt (Y := E →L[ℝ] F)
      (fun q ↦ (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) e (G q x)).comp (mfderiv I 𝓘(ℝ, F) (G q) x)) p := by
  have hpx : ContinuousAt (fun q : N ↦ (q, x)) p := continuousAt_id.prodMk continuousAt_const
  have hev : ∀ᶠ q in 𝓝 p,
      ContMDiffAt (J.prod I) 𝓘(ℝ, F) 1 (Function.uncurry G) (q, x) ∧ G q x ∈ e.source :=
    (hpx.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hG)).and
      ((hG.continuousAt.comp (f := fun q : N ↦ (q, x)) hpx).preimage_mem_nhds
        (e.open_source.mem_nhds hx))
  have hF : ContMDiffAt (J.prod I) 𝓘(ℝ, F) 1 (Function.uncurry fun q z ↦ e (G q z)) (p, x) :=
    (contMDiffAt_of_mem_maximalAtlas he hx).comp (p, x) hG
  have hc : ContinuousAt (Y := E →L[ℝ] F) (fun q ↦ mvfderiv I (fun z ↦ e (G q z)) x) p :=
    (continuousAt_clm_apply (𝕜 := ℝ) (E := E) (F := F)).2 fun v ↦
      hF.continuousAt_mvfderiv_uncurry_apply (g := fun _ ↦ x) (V := fun _ ↦ v) continuousAt_const
  refine hc.congr (hev.mono fun q hq ↦ (mvfderiv_eq_mfderiv _ x).trans ?_)
  exact mfderiv_comp x (mdifferentiableAt_of_mem_maximalAtlas he hq.2)
    ((hq.1.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero)

/-- Let `G : N → M' → M'` be a family of maps of a manifold `M'` modelled on a finite-dimensional
space `F`, `e` a chart of the maximal `C¹` atlas of `M'`, `x` a point and `T` a set of parameters
`q` such that `G` is jointly `C¹` at `(q, x)` and `G q x` lies in the source of `e`. Then the
differential of `G q` at `x`, read in `e` at `x` and at `G q x`, depends continuously on
`q ∈ T`. -/
theorem continuousOn_mfderiv_comp_mfderiv_comp_inverse_of_mem_maximalAtlas
    [FiniteDimensional ℝ F] {M' : Type*} [TopologicalSpace M'] [ChartedSpace F M']
    [IsManifold 𝓘(ℝ, F) 1 M'] {G : N → M' → M'} {e : OpenPartialHomeomorph M' F} {x : M'}
    {T : Set N} (hG : ∀ q ∈ T, ContMDiffAt (J.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) 1 (Function.uncurry G) (q, x))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) 1 M') (hx : ∀ q ∈ T, G q x ∈ e.source) :
    ContinuousOn (fun q ↦ (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) e (G q x) ∘L
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (G q) x ∘L (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) e x).inverse :
        F →L[ℝ] F)) T := fun q hq ↦ by
  convert (((hG q hq).continuousAt_mfderiv_comp_mfderiv_of_mem_maximalAtlas he
    (hx q hq)).clm_comp continuousAt_const).continuousWithinAt using 1
  exact funext fun q' ↦ (ContinuousLinearMap.comp_assoc _ _ _).symm

end Family

section ChartInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {q : OpenPartialHomeomorph M E} {f : M → F}

/-- For a chart `q` of the maximal `C¹` atlas of a manifold modelled on `E` and a point `z` of its
source, the differential of `f` at `z`, composed with the inverse of the differential of `q` at
`z`, is the derivative of `f ∘ q.symm` at `q z`. -/
theorem mfderiv_comp_inverse_mfderiv_chart_eq_fderiv_comp_symm
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M) {z : M} (hz : z ∈ q.source) :
    (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f z ∘L (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q z).inverse : E →L[𝕜] F) =
      fderiv 𝕜 (f ∘ q.symm) (q z) := by
  have h := TauCeti.mfderiv_eq_fderiv_comp_of_eqOn (f := f) (h := f ∘ q.symm) hq
    (fun y hy ↦ by simp [hy]) hz
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv := congrArg (fun L ↦ L ((mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q z).inverse v)) h
  exact hv.trans (congrArg (fderiv 𝕜 (f ∘ q.symm) (q z))
    ((TauCeti.isInvertible_mfderiv_chart hq hz).self_apply_inverse v))

/-- If `f` is `C¹` at a point `z₀` of the source of a chart `q` of the maximal `C¹` atlas of a
manifold modelled on `E`, then the differential of `f` at `z`, composed with the inverse of the
differential of `q` at `z`, is a map `E →L F` that depends continuously on `z` at `z₀`. -/
theorem ContMDiffAt.continuousAt_mfderiv_comp_inverse_mfderiv_chart {z₀ : M}
    (hf : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, F) 1 f z₀) (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M)
    (hz₀ : z₀ ∈ q.source) :
    ContinuousAt (fun z ↦
      (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f z ∘L (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q z).inverse : E →L[𝕜] F)) z₀ :=
  (((hf.contDiffAt_comp_symm_of_mem_maximalAtlas hq hz₀).continuousAt_fderiv one_ne_zero).comp
    (q.continuousAt hz₀)).congr <| Filter.eventually_of_mem (q.open_source.mem_nhds hz₀)
      fun _ hz ↦ (mfderiv_comp_inverse_mfderiv_chart_eq_fderiv_comp_symm hq hz).symm

/-- Let `f` be `C¹` at a point `z₀` of the source of a chart `q` of the maximal `C¹` atlas of a
manifold modelled on `E`. If `y a → z₀` and the readings through the differential of `q` of
tangent vectors `X a` at `y a` tend to the reading of a tangent vector `X₀` at `z₀`, then
`df_{y a} (X a)` tends to `df_{z₀} X₀`. -/
theorem ContMDiffAt.tendsto_mvfderiv_apply_of_tendsto_mfderiv_chart_apply {z₀ : M}
    (hf : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, F) 1 f z₀) (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M)
    (hz₀ : z₀ ∈ q.source) {α : Type*} {l : Filter α} {y : α → M}
    (hy : Filter.Tendsto y l (𝓝 z₀)) {X : ∀ a, TangentSpace 𝓘(𝕜, E) (y a)}
    {X₀ : TangentSpace 𝓘(𝕜, E) z₀}
    (hX : Filter.Tendsto (fun a ↦ mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q (y a) (X a)) l
      (𝓝 (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q z₀ X₀))) :
    Filter.Tendsto (fun a ↦ mvfderiv 𝓘(𝕜, E) f (y a) (X a)) l (𝓝 (mvfderiv 𝓘(𝕜, E) f z₀ X₀)) := by
  -- On the source of `q`, `df_z v` is `df_z ∘ dq_z⁻¹` applied to the reading `dq_z v`.
  have hread {z : M} (hz : z ∈ q.source) (v : TangentSpace 𝓘(𝕜, E) z) :
      (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f z ∘L (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q z).inverse : E →L[𝕜] F)
        (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q z v) = mvfderiv 𝓘(𝕜, E) f z v := by
    rw [mvfderiv_eq_mfderiv_apply]
    exact congrArg (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f z)
      ((TauCeti.isInvertible_mfderiv_chart hq hz).inverse_apply_self v)
  have hlim := (isBoundedBilinearMap_apply.continuous.tendsto _).comp
    (((hf.continuousAt_mfderiv_comp_inverse_mfderiv_chart hq hz₀).tendsto.comp hy).prodMk_nhds hX)
  rw [hread hz₀] at hlim
  exact hlim.congr' ((hy.eventually (q.open_source.mem_nhds hz₀)).mono fun a ha ↦ hread ha (X a))

/-- If `k : M → M'` is `C¹` at a point `z₀` of the source of a chart `q` of the maximal `C¹` atlas
of a manifold modelled on `E`, and `f : M' → F` is `C¹` at `k z₀`, then the differential of `k`
at `z`, followed by that of `f` at `k z` and composed with the inverse of the differential of `q`
at `z`, is a map `E →L F` that depends continuously on `z` at `z₀`. -/
theorem ContMDiffAt.continuousAt_mfderiv_comp_mfderiv_comp_inverse_mfderiv_chart
    [IsManifold 𝓘(𝕜, E) 1 M] {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace G M'] [IsManifold 𝓘(𝕜, G) 1 M']
    {f : M' → F} {k : M → M'} {z₀ : M} (hf : ContMDiffAt 𝓘(𝕜, G) 𝓘(𝕜, F) 1 f (k z₀))
    (hk : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, G) 1 k z₀) (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M)
    (hz₀ : z₀ ∈ q.source) :
    ContinuousAt (fun z ↦ (mfderiv 𝓘(𝕜, G) 𝓘(𝕜, F) f (k z) ∘L mfderiv 𝓘(𝕜, E) 𝓘(𝕜, G) k z ∘L
      (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q z).inverse : E →L[𝕜] F)) z₀ := by
  refine ((hf.comp z₀ hk).continuousAt_mfderiv_comp_inverse_mfderiv_chart hq hz₀).congr ?_
  filter_upwards [hk.continuousAt.preimage_mem_nhds
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf),
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hk] with z hfz hkz
  rw [mfderiv_comp z (hfz.mdifferentiableAt one_ne_zero) (hkz.mdifferentiableAt one_ne_zero)]
  exact ContinuousLinearMap.comp_assoc _ _ _

/-- Let `k : M → M'` be `C¹` at a point `z₀` of the source of a chart `q` of the maximal `C¹` atlas
of a manifold modelled on `E`, and `f : M' → F` be `C¹` at `k z₀`. If `y a → z₀` and the maps
`L a : C →L T_{y a} M`, read through the differential of `q` at `y a`, tend to the reading of
`L₀ : C →L T_{z₀} M`, then `df_{k (y a)} ∘ dk_{y a} ∘ L a` tends to `df_{k z₀} ∘ dk_{z₀} ∘ L₀`. -/
theorem ContMDiffAt.tendsto_mfderiv_comp_mfderiv_comp_of_tendsto_mfderiv_chart_comp
    [IsManifold 𝓘(𝕜, E) 1 M] {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace G M'] [IsManifold 𝓘(𝕜, G) 1 M']
    {C : Type*} [NormedAddCommGroup C] [NormedSpace 𝕜 C]
    {f : M' → F} {k : M → M'} {z₀ : M} (hf : ContMDiffAt 𝓘(𝕜, G) 𝓘(𝕜, F) 1 f (k z₀))
    (hk : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, G) 1 k z₀) (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M)
    (hz₀ : z₀ ∈ q.source) {α : Type*} {l : Filter α} {y : α → M}
    (hy : Filter.Tendsto y l (𝓝 z₀)) {L : ∀ a, C →L[𝕜] TangentSpace 𝓘(𝕜, E) (y a)}
    {L₀ : C →L[𝕜] TangentSpace 𝓘(𝕜, E) z₀}
    (hL : Filter.Tendsto (fun a ↦ (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q (y a) ∘L L a : C →L[𝕜] E)) l
      (𝓝 (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q z₀ ∘L L₀ : C →L[𝕜] E))) :
    Filter.Tendsto (fun a ↦ (mfderiv 𝓘(𝕜, G) 𝓘(𝕜, F) f (k (y a)) ∘L
      mfderiv 𝓘(𝕜, E) 𝓘(𝕜, G) k (y a) ∘L L a : C →L[𝕜] F)) l
      (𝓝 (mfderiv 𝓘(𝕜, G) 𝓘(𝕜, F) f (k z₀) ∘L mfderiv 𝓘(𝕜, E) 𝓘(𝕜, G) k z₀ ∘L L₀ :
        C →L[𝕜] F)) := by
  -- On the source of `q`, `dq_z⁻¹ ∘ dq_z` is the identity, so the composite is the reading of the
  -- first result followed by the reading of `L`.
  have hread {z : M} (hz : z ∈ q.source) (L' : C →L[𝕜] TangentSpace 𝓘(𝕜, E) z) :
      ((mfderiv 𝓘(𝕜, G) 𝓘(𝕜, F) f (k z) ∘L mfderiv 𝓘(𝕜, E) 𝓘(𝕜, G) k z ∘L
        (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q z).inverse : E →L[𝕜] F) ∘L
          (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q z ∘L L' : C →L[𝕜] E)) =
        mfderiv 𝓘(𝕜, G) 𝓘(𝕜, F) f (k z) ∘L mfderiv 𝓘(𝕜, E) 𝓘(𝕜, G) k z ∘L L' := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    -- `ContinuousLinearMap.comp_apply` is stated on tangent spaces, which `rw` does not see as `E`.
    exact congrArg (fun w ↦ mfderiv 𝓘(𝕜, G) 𝓘(𝕜, F) f (k z) (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, G) k z w))
      ((TauCeti.isInvertible_mfderiv_chart hq hz).inverse_apply_self (L' v))
  have hlim := (((hf.continuousAt_mfderiv_comp_mfderiv_comp_inverse_mfderiv_chart hk hq
    hz₀).tendsto.comp hy).clm_comp hL).congr' <|
        (hy.eventually (q.open_source.mem_nhds hz₀)).mono fun a ha ↦ hread ha (L a)
  exact hread hz₀ L₀ ▸ hlim

/-- For a chart `q` of the maximal `C¹` atlas of a manifold `M` modelled on `E`, a point `y` of its
source, a chart `q'` of the maximal `C¹` atlas of a manifold `N` modelled on `G`, a map
`b : M → N` differentiable at `y` with `b y` in the source of `q'`, and a map `a : N → M'`
differentiable at `b y`: the differential of `a ∘ b` at `y`, composed with the inverse of the
differential of `q` at `y`, is the derivative of `q' ∘ b ∘ q.symm` at `q y` followed by the
differential of `a` at `b y` composed with the inverse of the differential of `q'` at `b y`. -/
theorem mfderiv_comp_comp_inverse_mfderiv_chart_eq_comp_fderiv
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace F M'] {q' : OpenPartialHomeomorph N G}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M)
    (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(𝕜, G) 1 N) {a : N → M'} {b : M → N} {y : M}
    (hy : y ∈ q.source) (hby : b y ∈ q'.source)
    (ha : MDifferentiableAt 𝓘(𝕜, G) 𝓘(𝕜, F) a (b y))
    (hb : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, G) b y) :
    (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) (a ∘ b) y ∘L (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q y).inverse : E →L[𝕜] F) =
      (mfderiv 𝓘(𝕜, G) 𝓘(𝕜, F) a (b y) ∘L
        (mfderiv 𝓘(𝕜, G) 𝓘(𝕜, G) q' (b y)).inverse : G →L[𝕜] F) ∘L
          fderiv 𝕜 (q' ∘ b ∘ q.symm) (q y) := by
  rw [← Function.comp_assoc, ← mfderiv_comp_inverse_mfderiv_chart_eq_fderiv_comp_symm hq hy,
    mfderiv_comp y ha hb, mfderiv_comp y (mdifferentiableAt_of_mem_maximalAtlas hq' hby) hb]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  -- `ContinuousLinearMap.comp_apply` is stated on tangent spaces, which `rw` does not see as `G`.
  exact congrArg (mfderiv 𝓘(𝕜, G) 𝓘(𝕜, F) a (b y))
    ((TauCeti.isInvertible_mfderiv_chart hq' hby).inverse_apply_self _).symm

end ChartInverse

end
