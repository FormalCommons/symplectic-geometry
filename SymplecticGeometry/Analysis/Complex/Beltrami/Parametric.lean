/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.Beltrami.Linear
import SymplecticGeometry.Analysis.Calculus.ContDiff.TendstoAt
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Family
import TauCeti.Analysis.Complex.Beltrami.Convergence
import SymplecticGeometry.Logic.Equiv.PartialEquiv

/-!
# Isothermal charts of a `C¹` family of planar complex structures

Let `J : B → ℂ → AlmostComplexStructure ℂ` be a family of fields of almost complex structures on
the plane, parametrized by a real normed space `B`, which is `C¹` jointly in `(b, z)` at a point
`(b₀, w₀)` where `J b₀ w₀` is tamed by the standard area form. This file shows that on a small
disc around `w₀`, and for parameters `b` near `b₀`, the structures `J b` stay tame, their scalar
Beltrami coefficients (`TauCeti.Beltrami.coefficientEquiv`) are Lipschitz with one constant, and
they converge to the coefficient of `J b₀` uniformly on the disc as `b → b₀`.

These are the hypotheses of Tau Ceti's
`TauCeti.Beltrami.exists_isothermal_charts_tendstoUniformlyOn` with Hölder exponent `1`
(a Lipschitz function is `1`-Hölder, `LipschitzOnWith.holderOnWith`), which then gives
isothermal charts for `J b` that converge in `C¹` as `b → b₀`. The inverses of these charts are
defined and `C¹` on a common neighbourhood of `e w₀`, where they converge in `C¹` too.
The charts can be taken inside any given neighbourhood of `w₀`, and conjugation by complex
conjugation removes the hypothesis that `J b₀ w₀` is tame. The same then holds for a `C¹` family
of real-linear endomorphisms of the plane that squares to `-1` near `(b₀, w₀)`.

## Main results

* `TauCeti.Beltrami.exists_lipschitzOnWith_tendstoUniformlyOn_coefficient`: for a `C¹` family
  tame at `(b₀, w₀)` and parameters `bs m → b₀` along a filter, the coefficients of `J (bs m)` are
  eventually uniformly Lipschitz on a disc around `w₀` and converge uniformly there to that of
  `J b₀`.
* `TauCeti.Beltrami.exists_isothermal_charts_tendstoUniformlyOn_of_contDiffAt_of_tames`: for such
  a family, a neighbourhood `s` of `w₀` and a nontrivial filter, isothermal charts `es m` for
  `J (bs m)` and `e` for `J b₀` on a common open neighbourhood `V ⊆ s` of `w₀`, with `es m → e` in
  `C¹` uniformly there, and with inverses that are `C¹` on a common open neighbourhood of `e w₀`
  and converge to `e.symm` in `C¹` uniformly there.
* `TauCeti.Beltrami.exists_isothermal_charts_tendstoUniformlyOn_of_contDiffAt`: the same without
  the hypothesis that `J b₀ w₀` is tame.
* `TauCeti.Beltrami.exists_isothermal_charts_tendstoUniformlyOn_of_mul_self_eq_neg_one`: the same
  for a family `j : B → ℂ → ℂ →L[ℝ] ℂ` of real-linear endomorphisms that is `C¹` at `(b₀, w₀)` and
  squares to `-1` near that point.

## Implementation notes

The proof of the first result adapts that of Tau Ceti's private
`TauCeti.Beltrami.exists_isothermal_chart_of_contDiffAt_of_tames`
(`TauCeti/Analysis/Complex/Beltrami/Isothermal.lean`) from one field to a family: the Cayley
coordinate `(b, z) ↦ cayley (J b z) 1` is `C¹` at `(b₀, w₀)`
(`SymplecticForm.Tames.contMDiffAt_cayley`), hence Lipschitz on a neighbourhood of that point
(`ContDiffAt.exists_lipschitzOnWith`), which contains a product of balls on which tameness also
holds (`SymplecticForm.Tames.eventually_of_continuousAt`). There the Cayley coordinate is the
scalar coefficient (`TauCeti.Beltrami.coefficientEquiv_apply`). Its Lipschitz bound in `z` gives
the uniform Lipschitz constant, and its uniform continuity on the product of balls the uniform
convergence (`UniformContinuousOn.tendstoUniformlyOn`).

For the inverses, the uniform convergence of the charts and of their derivatives is `C¹`
convergence at every point of the common source
(`TauCeti.tendstoContDiffAt_one_iff_tendstoLocallyUniformlyOn`), so Tau Ceti's inverse function
theorem for families, `TauCeti.exists_openPartialHomeomorph_tendstoContDiffAt_symm`, gives
partial homeomorphisms with the same maps on a smaller source, whose inverses are `C¹` and
converge in `C¹` on a common open set. These inverses agree with those of the charts there, by
injectivity on the source, and locally uniform convergence gives uniform convergence on a closed
ball inside that set.

If `J b₀ w₀` is not tame, then its conjugate by complex conjugation is
(`TauCeti.stdComplexSymplecticForm_tames_or_tames_transport_conj`). The untamed case then applies
the tame one to the conjugated family `(b, z) ↦ conj ∘ J b (conj z) ∘ conj` at `(b₀, conj w₀)`
and precomposes its charts with `conj`, which keeps the uniform convergence of the maps and of
their derivatives, as precomposition with an isometry. This adapts, from one chart to a family,
the proof of Tau Ceti's `TauCeti.Beltrami.exists_isothermal_chart_of_contDiffAt` and of its private
step `TauCeti.Beltrami.exists_isothermal_chart_of_transport_conj`
(`TauCeti/Analysis/Complex/Beltrami/Isothermal.lean`). A field of endomorphisms that squares to
`-1` near `(b₀, w₀)` agrees there with a family of almost complex structures, and the charts are
taken inside that neighbourhood.
-/

public section

open Complex Filter Metric Topology
open scoped ComplexConjugate
open scoped NNReal

namespace TauCeti.Beltrami

/-- Let `J` be a family of fields of almost complex structures on the plane, parametrized by a
real normed space `B`, which is `C¹` in `(b, z)` at `(b₀, w₀)` as a map into `ℂ →L[ℝ] ℂ`, with
`J b₀ w₀` tamed by the standard area form, and let `bs m → b₀` along a filter `l`. Then there are
a radius `ρ > 0`, a constant `K` and a function `μ : B → ℂ → ℂ` such that, on `ball w₀ ρ`:

* `J b₀` is tame, with scalar Beltrami coefficient `μ b₀`;
* eventually in `l`, `J (bs m)` is tame, with scalar Beltrami coefficient `μ (bs m)`;
* eventually in `l`, `μ (bs m)` is `K`-Lipschitz;
* `μ (bs m) → μ b₀` uniformly as `m` tends along `l`. -/
theorem exists_lipschitzOnWith_tendstoUniformlyOn_coefficient {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] {J : B → ℂ → AlmostComplexStructure ℂ} {b₀ : B}
    {w₀ : ℂ}
    (hJ : ContDiffAt ℝ 1
      (fun p : B × ℂ ↦ LinearMap.toContinuousLinearMap (J p.1 p.2).toLinearMap) (b₀, w₀))
    (hJ₀ : stdComplexSymplecticForm.Tames (J b₀ w₀)) {ι : Type*} {l : Filter ι} {bs : ι → B}
    (hbs : Tendsto bs l (𝓝 b₀)) :
    ∃ ρ > 0, ∃ (K : ℝ≥0) (μ : B → ℂ → ℂ)
      (hJρ : ∀ z ∈ ball w₀ ρ, stdComplexSymplecticForm.Tames (J b₀ z)),
      (∀ z (hz : z ∈ ball w₀ ρ), μ b₀ z = (coefficientEquiv ⟨J b₀ z, hJρ z hz⟩).val) ∧
      (∀ᶠ m in l, ∀ z ∈ ball w₀ ρ, ∃ hz : stdComplexSymplecticForm.Tames (J (bs m) z),
        μ (bs m) z = (coefficientEquiv ⟨J (bs m) z, hz⟩).val) ∧
      (∀ᶠ m in l, LipschitzOnWith K (μ (bs m)) (ball w₀ ρ)) ∧
      TendstoUniformlyOn (fun m ↦ μ (bs m)) (μ b₀) l (ball w₀ ρ) := by
  set μ : B → ℂ → ℂ := fun b z ↦ (AlmostComplexStructure.ofComplexModule ℂ).cayley (J b z) 1
  -- The coefficient is `C¹` at `(b₀, w₀)`, hence Lipschitz near `(b₀, w₀)`.
  have hμ : ContDiffAt ℝ 1 (fun p : B × ℂ ↦ μ p.1 p.2) (b₀, w₀) := contMDiffAt_iff_contDiffAt.mp
    ((stdComplexSymplecticForm_tames.contMDiffAt_cayley (J := fun p : B × ℂ ↦ J p.1 p.2) hJ₀
      hJ.contMDiffAt).clm_apply (contMDiffAt_const (c := (1 : ℂ))))
  obtain ⟨K, t, ht, hK⟩ := hμ.exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hρt⟩ := Metric.mem_nhds_iff.mp
    (inter_mem ht (SymplecticForm.Tames.eventually_of_continuousAt hJ.continuousAt hJ₀))
  rw [← ball_prod_same] at hρt
  have hmem {b : B} (hb : b ∈ ball b₀ ρ) {z : ℂ} (hz : z ∈ ball w₀ ρ) :
      (b, z) ∈ t ∧ stdComplexSymplecticForm.Tames (J b z) :=
    hρt (Set.mk_mem_prod hb hz)
  have hcoe {b : B} (hb : b ∈ ball b₀ ρ) {z : ℂ} (hz : z ∈ ball w₀ ρ) :
      μ b z = (coefficientEquiv ⟨J b z, (hmem hb hz).2⟩).val :=
    (coefficientEquiv_apply (J b z) (hmem hb hz).2).symm
  have hb₀ : b₀ ∈ ball b₀ ρ := mem_ball_self hρ
  have hbsρ : ∀ᶠ m in l, bs m ∈ ball b₀ ρ := hbs.eventually (isOpen_ball.mem_nhds hb₀)
  refine ⟨ρ, hρ, K, μ, fun z hz ↦ (hmem hb₀ hz).2, fun z hz ↦ hcoe hb₀ hz, ?_, ?_, ?_⟩
  · filter_upwards [hbsρ] with m hm z hz
    exact ⟨(hmem hm hz).2, hcoe hm hz⟩
  · -- In `z`, the coefficient is the restriction of a `K`-Lipschitz function along `Prod.mk b`.
    filter_upwards [hbsρ] with m hm
    simpa [Function.comp_def] using hK.comp (LipschitzWith.prodMk_left (bs m)).lipschitzOnWith
      fun z hz ↦ (hmem hm hz).1
  · -- In `b`, uniform continuity on the product gives uniform convergence.
    have hU : UniformContinuousOn (Function.uncurry μ) (ball b₀ ρ ×ˢ ball w₀ ρ) :=
      (hK.mono fun p hp ↦ (hρt hp).1).uniformContinuousOn
    exact (hU.tendstoUniformlyOn hb₀).filter_mono (tendsto_nhdsWithin_iff.mpr ⟨hbs, hbsρ⟩)

/-- **Isothermal charts of a `C¹` tame family, with their inverses.** Let `J` be a family of
fields of almost complex structures on the plane, parametrized by a real normed space `B`, which
is `C¹` in `(b, z)` at `(b₀, w₀)` as a map into `ℂ →L[ℝ] ℂ`, with `J b₀ w₀` tamed by the standard
area form, let `s` be a neighbourhood of `w₀`, and let `bs m → b₀` along a nontrivial filter `l`.
Then there are an open neighbourhood `V ⊆ s` of `w₀`, a chart `e` with source `V`, `C¹` on `V`
with invertible derivatives and isothermal for `J b₀` (`de_z (J b₀ z v) = i · de_z v`), and
charts `es m` which eventually have the same properties for `J (bs m)`, such that:

* `es m → e` and `d(es m) → de` uniformly on `V`;
* there is an open neighbourhood `T` of `e w₀`, contained in the target of `e` and eventually in
  that of `es m`, on which the inverses `e.symm` and, eventually, `(es m).symm` are `C¹`, and
  `(es m).symm → e.symm` and `d(es m).symm → d(e.symm)` uniformly on `T`. -/
theorem exists_isothermal_charts_tendstoUniformlyOn_of_contDiffAt_of_tames {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] {J : B → ℂ → AlmostComplexStructure ℂ} {b₀ : B}
    {w₀ : ℂ}
    (hJ : ContDiffAt ℝ 1
      (fun p : B × ℂ ↦ LinearMap.toContinuousLinearMap (J p.1 p.2).toLinearMap) (b₀, w₀))
    (hJ₀ : stdComplexSymplecticForm.Tames (J b₀ w₀)) {s : Set ℂ} (hs : s ∈ 𝓝 w₀) {ι : Type*}
    {l : Filter ι} [l.NeBot] {bs : ι → B} (hbs : Tendsto bs l (𝓝 b₀)) :
    ∃ V : Set ℂ, IsOpen V ∧ w₀ ∈ V ∧ V ⊆ s ∧
      ∃ (e : OpenPartialHomeomorph ℂ ℂ) (es : ι → OpenPartialHomeomorph ℂ ℂ),
        e.source = V ∧ ContDiffOn ℝ 1 e V ∧ (∀ z ∈ V, (fderiv ℝ e z).IsInvertible) ∧
        (∀ z ∈ V, ∀ v, fderiv ℝ e z (J b₀ z v) = I * fderiv ℝ e z v) ∧
        (∀ᶠ m in l, (es m).source = V ∧ ContDiffOn ℝ 1 (es m) V ∧
          (∀ z ∈ V, (fderiv ℝ (es m) z).IsInvertible) ∧
          ∀ z ∈ V, ∀ v, fderiv ℝ (es m) z (J (bs m) z v) = I * fderiv ℝ (es m) z v) ∧
        TendstoUniformlyOn (fun m ↦ ⇑(es m)) e l V ∧
        TendstoUniformlyOn (fun m ↦ fderiv ℝ (es m)) (fderiv ℝ e) l V ∧
        ∃ T : Set ℂ, IsOpen T ∧ e w₀ ∈ T ∧ T ⊆ e.target ∧ ContDiffOn ℝ 1 e.symm T ∧
          (∀ᶠ m in l, T ⊆ (es m).target ∧ ContDiffOn ℝ 1 (es m).symm T) ∧
          TendstoUniformlyOn (fun m ↦ ⇑(es m).symm) e.symm l T ∧
          TendstoUniformlyOn (fun m ↦ fderiv ℝ (es m).symm) (fderiv ℝ e.symm) l T := by
  obtain ⟨ρ, hρ, K, μ, hJρ, hμ₀, hμs, hK, hconv⟩ :=
    exists_lipschitzOnWith_tendstoUniformlyOn_coefficient hJ hJ₀ hbs
  -- Shrink the disc into `s`; the charts then have their source inside `s`.
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp hs
  have hρδ : ball w₀ (min ρ δ) ⊆ ball w₀ ρ := ball_subset_ball (min_le_left _ _)
  obtain ⟨V, hVo, hw₀V, hVρ, e, es, heV, he1, heinv, heiso, hes, hconvV, hconvD⟩ :=
    exists_isothermal_charts_tendstoUniformlyOn (Js := fun m ↦ J (bs m))
      (μs := fun m ↦ μ (bs m)) one_pos le_rfl (lt_min hρ hδ) (fun z hz ↦ hJρ z (hρδ hz))
      (fun z hz ↦ hμ₀ z (hρδ hz)) (hμs.mono fun _ h z hz ↦ h z (hρδ hz))
      (hK.mono fun _ h ↦ (h.mono hρδ).holderOnWith) (hconv.mono hρδ)
  -- The charts converge in `C¹` at every point of `V`.
  have hconvAt : ∀ x ∈ V, TendstoContDiffAt ℝ 1 (fun m ↦ ⇑(es m)) e l x :=
    (tendstoContDiffAt_one_iff_tendstoLocallyUniformlyOn hVo he1).2
      ⟨hconvV.tendstoLocallyUniformlyOn, hconvD.tendstoLocallyUniformlyOn⟩
  obtain ⟨e₀, e', T₀, hT₀o, hT₀, he₀eq, -, he₀V, hT₀e₀, he₀s, hev, hsymm⟩ :=
    exists_openPartialHomeomorph_tendstoContDiffAt_symm (Φ := fun m ↦ ⇑(es m)) hVo hw₀V le_rfl
      (hes.mono fun _ h ↦ h.2.1) he1 hconvAt (heinv w₀ hw₀V)
  -- `e` and the `es m` have the functions of `e₀` and the `e' m` on larger sources, so their
  -- targets contain `T₀`, and their inverses agree with those of `e₀` and the `e' m` there.
  have heT₀ : ∀ y ∈ T₀, y ∈ e.target ∧ e.symm y = e₀.symm y := by
    have hs : e₀.source ⊆ e.source := heV.symm ▸ he₀V
    have h : Set.EqOn e₀ e e₀.source := fun x _ ↦ congrFun he₀eq x
    exact fun y hy ↦ ⟨e₀.toPartialEquiv.target_subset_of_eqOn_of_source_subset h hs (hT₀e₀ hy),
      e₀.toPartialEquiv.symm_eqOn_of_eqOn_of_source_subset h hs (hT₀e₀ hy)⟩
  have hesT₀ : ∀ᶠ m in l, ∀ y ∈ T₀, y ∈ (es m).target ∧ (es m).symm y = (e' m).symm y := by
    filter_upwards [hev, hes] with m hm hm'
    have hs : (e' m).source ⊆ (es m).source := by rw [hm.2.1, hm'.1]; exact he₀V
    have h : Set.EqOn (e' m) (es m) (e' m).source := fun x _ ↦ congrFun hm.1 x
    exact fun y hy ↦ ⟨(e' m).toPartialEquiv.target_subset_of_eqOn_of_source_subset h hs
      (hm.2.2.1 hy), (e' m).toPartialEquiv.symm_eqOn_of_eqOn_of_source_subset h hs (hm.2.2.1 hy)⟩
  -- The inverses converge locally uniformly with their derivatives on `T₀`.
  obtain ⟨hlu, hluD⟩ := (tendstoContDiffAt_one_iff_tendstoLocallyUniformlyOn hT₀o
    (he₀s.mono hT₀e₀)).1 hsymm
  -- On a ball around `e w₀` whose closure lies in `T₀`, they converge uniformly.
  obtain ⟨r, hr, hrT₀⟩ := nhds_basis_closedBall.mem_iff.1 (hT₀o.mem_nhds hT₀)
  have hTT₀ : ball (e w₀) r ⊆ T₀ := ball_subset_closedBall.trans hrT₀
  have hunif {β : Type} [UniformSpace β] {F : ι → ℂ → β} {f : ℂ → β}
      (h : TendstoLocallyUniformlyOn F f l T₀) : TendstoUniformlyOn F f l (ball (e w₀) r) :=
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall _ _)).1
      (h.mono hrT₀)).mono ball_subset_closedBall
  have hfd {f g : ℂ → ℂ} (h : ∀ y ∈ T₀, f y = g y) :
      ∀ y ∈ ball (e w₀) r, fderiv ℝ f y = fderiv ℝ g y := fun y hy ↦
    (eventuallyEq_of_mem (hT₀o.mem_nhds (hTT₀ hy)) h).fderiv_eq
  refine ⟨V, hVo, hw₀V, hVρ.trans ((ball_subset_ball (min_le_right _ _)).trans hδs), e, es,
    heV, he1, heinv, heiso, hes, hconvV, hconvD, ball (e w₀) r, isOpen_ball, mem_ball_self hr,
    fun y hy ↦ (heT₀ y (hTT₀ hy)).1,
    (he₀s.mono (hTT₀.trans hT₀e₀)).congr fun y hy ↦ (heT₀ y (hTT₀ hy)).2, ?_, ?_, ?_⟩
  · filter_upwards [hesT₀, hev] with m hm hm'
    exact ⟨fun y hy ↦ (hm y (hTT₀ hy)).1,
      (hm'.2.2.2.mono (hTT₀.trans hm'.2.2.1)).congr fun y hy ↦ (hm y (hTT₀ hy)).2⟩
  · refine ((hunif hlu).congr ?_).congr_right fun y hy ↦ (heT₀ y (hTT₀ hy)).2.symm
    filter_upwards [hesT₀] with m hm y hy using (hm y (hTT₀ hy)).2.symm
  · refine ((hunif hluD).congr ?_).congr_right (hfd fun y hy ↦ (heT₀ y hy).2.symm)
    filter_upwards [hesT₀] with m hm using hfd fun y hy ↦ (hm y hy).2.symm

/-- **Isothermal charts of a `C¹` family, with their inverses.** The conclusion of
`exists_isothermal_charts_tendstoUniformlyOn_of_contDiffAt_of_tames` without the hypothesis that
`J b₀ w₀` is tamed by the standard area form: let `J` be a family of fields of almost complex
structures on the plane, parametrized by a real normed space `B`, which is `C¹` in `(b, z)` at
`(b₀, w₀)` as a map into `ℂ →L[ℝ] ℂ`, let `s` be a neighbourhood of `w₀`, and let `bs m → b₀`
along a nontrivial filter `l`. Then there are an open neighbourhood `V ⊆ s` of `w₀`, a chart `e`
with source `V`, `C¹` on `V` with invertible derivatives and isothermal for `J b₀`
(`de_z (J b₀ z v) = i · de_z v`), and charts `es m` which eventually have the same properties for
`J (bs m)`, such that:

* `es m → e` and `d(es m) → de` uniformly on `V`;
* there is an open neighbourhood `T` of `e w₀`, contained in the target of `e` and eventually in
  that of `es m`, on which the inverses `e.symm` and, eventually, `(es m).symm` are `C¹`, and
  `(es m).symm → e.symm` and `d(es m).symm → d(e.symm)` uniformly on `T`. -/
theorem exists_isothermal_charts_tendstoUniformlyOn_of_contDiffAt {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] {J : B → ℂ → AlmostComplexStructure ℂ} {b₀ : B}
    {w₀ : ℂ}
    (hJ : ContDiffAt ℝ 1
      (fun p : B × ℂ ↦ LinearMap.toContinuousLinearMap (J p.1 p.2).toLinearMap) (b₀, w₀))
    {s : Set ℂ} (hs : s ∈ 𝓝 w₀) {ι : Type*} {l : Filter ι} [l.NeBot] {bs : ι → B}
    (hbs : Tendsto bs l (𝓝 b₀)) :
    ∃ V : Set ℂ, IsOpen V ∧ w₀ ∈ V ∧ V ⊆ s ∧
      ∃ (e : OpenPartialHomeomorph ℂ ℂ) (es : ι → OpenPartialHomeomorph ℂ ℂ),
        e.source = V ∧ ContDiffOn ℝ 1 e V ∧ (∀ z ∈ V, (fderiv ℝ e z).IsInvertible) ∧
        (∀ z ∈ V, ∀ v, fderiv ℝ e z (J b₀ z v) = I * fderiv ℝ e z v) ∧
        (∀ᶠ m in l, (es m).source = V ∧ ContDiffOn ℝ 1 (es m) V ∧
          (∀ z ∈ V, (fderiv ℝ (es m) z).IsInvertible) ∧
          ∀ z ∈ V, ∀ v, fderiv ℝ (es m) z (J (bs m) z v) = I * fderiv ℝ (es m) z v) ∧
        TendstoUniformlyOn (fun m ↦ ⇑(es m)) e l V ∧
        TendstoUniformlyOn (fun m ↦ fderiv ℝ (es m)) (fderiv ℝ e) l V ∧
        ∃ T : Set ℂ, IsOpen T ∧ e w₀ ∈ T ∧ T ⊆ e.target ∧ ContDiffOn ℝ 1 e.symm T ∧
          (∀ᶠ m in l, T ⊆ (es m).target ∧ ContDiffOn ℝ 1 (es m).symm T) ∧
          TendstoUniformlyOn (fun m ↦ ⇑(es m).symm) e.symm l T ∧
          TendstoUniformlyOn (fun m ↦ fderiv ℝ (es m).symm) (fderiv ℝ e.symm) l T := by
  rcases stdComplexSymplecticForm_tames_or_tames_transport_conj (J b₀ w₀) with hJ₀ | hJ₀
  · exact exists_isothermal_charts_tendstoUniformlyOn_of_contDiffAt_of_tames hJ hJ₀ hs hbs
  -- Otherwise the conjugated family `J'` is `C¹` and tame at `(b₀, conj w₀)`.
  set σ : ℂ ≃L[ℝ] ℂ := conjCLE
  have hσ (z : ℂ) : σ z = conj z := conjCLE_apply z
  have hσσ (z : ℂ) : σ (σ z) = z := by rw [hσ, hσ, conj_conj]
  set J' : B → ℂ → AlmostComplexStructure ℂ := fun b z ↦ (J b (σ z)).transport σ.toLinearEquiv
  have hJ'eq : (fun p : B × ℂ ↦ LinearMap.toContinuousLinearMap (J' p.1 p.2).toLinearMap) =
      fun p ↦ (σ : ℂ →L[ℝ] ℂ) ∘L LinearMap.toContinuousLinearMap (J p.1 (σ p.2)).toLinearMap ∘L
        (σ : ℂ →L[ℝ] ℂ) := by
    funext p
    ext1 v
    simp only [J', σ, AlmostComplexStructure.transport_conjCLE_apply,
      LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, conjCLE_apply]
  have hJ' : ContDiffAt ℝ 1
      (fun p : B × ℂ ↦ LinearMap.toContinuousLinearMap (J' p.1 p.2).toLinearMap) (b₀, σ w₀) := by
    have hm : ContDiff ℝ 1 fun p : B × ℂ ↦ (p.1, σ p.2) :=
      contDiff_fst.prodMk (σ.contDiff.comp contDiff_snd)
    have hJ2 : ContDiffAt ℝ 1
        (fun p : B × ℂ ↦ LinearMap.toContinuousLinearMap (J p.1 p.2).toLinearMap)
        (b₀, σ (σ w₀)) := by rwa [hσσ]
    have h1 : ContDiffAt ℝ 1
        (fun p : B × ℂ ↦ LinearMap.toContinuousLinearMap (J p.1 (σ p.2)).toLinearMap)
        (b₀, σ w₀) := hJ2.comp (f := fun p : B × ℂ ↦ (p.1, σ p.2)) (b₀, σ w₀) hm.contDiffAt
    rw [hJ'eq]
    exact contDiffAt_const.clm_comp (h1.clm_comp contDiffAt_const)
  have hJ'₀ : stdComplexSymplecticForm.Tames (J' b₀ (σ w₀)) := by
    simpa only [J', hσσ] using hJ₀
  have hs' : σ ⁻¹' s ∈ 𝓝 (σ w₀) :=
    σ.continuous.continuousAt.preimage_mem_nhds (by rwa [hσσ])
  obtain ⟨V', hV'o, hw₀V', hV's, e', es', he'V, he'1, he'inv, he'iso, hes', hconvV, hconvD, T, hTo,
    hT, hTe', he'T, hes'T, hconvS, hconvSD⟩ :=
    exists_isothermal_charts_tendstoUniformlyOn_of_contDiffAt_of_tames hJ' hJ'₀ hs' hbs
  -- Precompose the charts with `σ = conj`.
  set C : OpenPartialHomeomorph ℂ ℂ → OpenPartialHomeomorph ℂ ℂ :=
    σ.toHomeomorph.transOpenPartialHomeomorph
  have hCcoe (f : OpenPartialHomeomorph ℂ ℂ) : ⇑(C f) = f ∘ σ := by
    simp [C, Homeomorph.transOpenPartialHomeomorph_apply]
  have hCsrc (f : OpenPartialHomeomorph ℂ ℂ) : (C f).source = σ ⁻¹' f.source := by
    simp [C, Homeomorph.transOpenPartialHomeomorph_source]
  have hCtgt (f : OpenPartialHomeomorph ℂ ℂ) : (C f).target = f.target := by
    simp [C, Homeomorph.transOpenPartialHomeomorph_target]
  have hCsymm (f : OpenPartialHomeomorph ℂ ℂ) : ⇑(C f).symm = σ.symm ∘ f.symm := by
    funext y
    simp [C]
  have hCd (f : OpenPartialHomeomorph ℂ ℂ) (z : ℂ) :
      fderiv ℝ (C f) z = (fderiv ℝ f (σ z)).comp (σ : ℂ →L[ℝ] ℂ) := by
    rw [hCcoe]
    exact σ.comp_right_fderiv
  have hCsd (f : OpenPartialHomeomorph ℂ ℂ) (y : ℂ) :
      fderiv ℝ (C f).symm y = (σ.symm : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f.symm y) := by
    rw [hCsymm]
    exact σ.symm.comp_fderiv
  have hCsrcV {f : OpenPartialHomeomorph ℂ ℂ} (hf : f.source = V') : (C f).source = σ ⁻¹' V' := by
    rw [hCsrc, hf]
  have hC1 {f : OpenPartialHomeomorph ℂ ℂ} (hf : ContDiffOn ℝ 1 f V') :
      ContDiffOn ℝ 1 (C f) (σ ⁻¹' V') := by
    rw [hCcoe]
    exact hf.comp σ.contDiff.contDiffOn fun _ ↦ id
  have hCinv {f : OpenPartialHomeomorph ℂ ℂ} (hf : ∀ z ∈ V', (fderiv ℝ f z).IsInvertible) :
      ∀ z ∈ σ ⁻¹' V', (fderiv ℝ (C f) z).IsInvertible := fun z hz ↦ by
    rw [hCd]
    exact (hf _ hz).comp ContinuousLinearMap.isInvertible_equiv
  -- `σ (J b z v)` is the conjugated structure at `σ z` applied to `σ v`.
  have hCiso {b : B} {f : OpenPartialHomeomorph ℂ ℂ}
      (hf : ∀ z ∈ V', ∀ v, fderiv ℝ f z (J' b z v) = I * fderiv ℝ f z v) :
      ∀ z ∈ σ ⁻¹' V', ∀ v, fderiv ℝ (C f) z (J b z v) = I * fderiv ℝ (C f) z v := by
    intro z hz v
    have hJ'z : σ (J b z v) = J' b (σ z) (σ v) := by
      simp only [J', σ, AlmostComplexStructure.transport_conjCLE_apply, conjCLE_apply, conj_conj]
    rw [hCd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hJ'z, hf _ hz]
  have hCe : C e' w₀ = e' (σ w₀) := by rw [hCcoe, Function.comp_apply]
  have hCT {f : OpenPartialHomeomorph ℂ ℂ} (hf : ContDiffOn ℝ 1 f.symm T) :
      ContDiffOn ℝ 1 (C f).symm T := by
    rw [hCsymm]
    exact σ.symm.contDiff.comp_contDiffOn hf
  refine ⟨σ ⁻¹' V', hV'o.preimage σ.continuous, hw₀V', fun z hz ↦ by simpa [hσσ] using hV's hz,
    C e', C ∘ es', hCsrcV he'V, hC1 he'1, hCinv he'inv, hCiso he'iso, ?_, ?_, ?_, T, hTo,
    hCe ▸ hT, (hCtgt e').symm ▸ hTe', hCT he'T, ?_, ?_, ?_⟩
  · filter_upwards [hes'] with m hm
    exact ⟨hCsrcV hm.1, hC1 hm.2.1, hCinv hm.2.2.1, hCiso hm.2.2.2⟩
  · exact hconvV.comp σ
  · -- Precomposition with `σ` is uniformly continuous on operators.
    have h := ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip (σ : ℂ →L[ℝ] ℂ)).uniformContinuous
      |>.comp_tendstoUniformlyOn (hconvD.comp σ)
    convert h using 1
    · funext m z
      exact hCd (es' m) z
    · funext z
      exact hCd e' z
  · filter_upwards [hes'T] with m hm
    exact ⟨(hCtgt (es' m)).symm ▸ hm.1, hCT hm.2⟩
  · rw [hCsymm]
    simp_rw [Function.comp_apply, hCsymm]
    exact (σ.symm : ℂ →L[ℝ] ℂ).uniformContinuous.comp_tendstoUniformlyOn hconvS
  · have h := (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ (σ.symm : ℂ →L[ℝ] ℂ)).uniformContinuous
      |>.comp_tendstoUniformlyOn hconvSD
    convert h using 1
    · funext m y
      exact hCsd (es' m) y
    · funext y
      exact hCsd e' y

/-- **Isothermal charts of a `C¹` family of linear complex structures, with their inverses.** Let
`j : B → ℂ → ℂ →L[ℝ] ℂ` be a family of real-linear endomorphisms of the plane, parametrized by a
real normed space `B`, which is `C¹` in `(b, z)` at `(b₀, w₀)` and squares to `-1` near
`(b₀, w₀)`, let `s` be a neighbourhood of `w₀`, and let `bs m → b₀` along a nontrivial filter `l`.
No orientation condition is asked of `j b₀ w₀`. Then there are an open neighbourhood `V ⊆ s` of
`w₀`, a chart `e` with source `V`, `C¹` on `V` with invertible derivatives and isothermal for
`j b₀` (`de_z (j b₀ z v) = i · de_z v`), and charts `es m` which eventually have the same
properties for `j (bs m)`, such that:

* `es m → e` and `d(es m) → de` uniformly on `V`;
* there is an open neighbourhood `T` of `e w₀`, contained in the target of `e` and eventually in
  that of `es m`, on which the inverses `e.symm` and, eventually, `(es m).symm` are `C¹`, and
  `(es m).symm → e.symm` and `d(es m).symm → d(e.symm)` uniformly on `T`. -/
theorem exists_isothermal_charts_tendstoUniformlyOn_of_mul_self_eq_neg_one {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] {j : B → ℂ → ℂ →L[ℝ] ℂ} {b₀ : B} {w₀ : ℂ}
    (hj : ContDiffAt ℝ 1 (fun p : B × ℂ ↦ j p.1 p.2) (b₀, w₀))
    (hj2 : ∀ᶠ p in 𝓝 (b₀, w₀), j p.1 p.2 * j p.1 p.2 = -1)
    {s : Set ℂ} (hs : s ∈ 𝓝 w₀) {ι : Type*} {l : Filter ι} [l.NeBot] {bs : ι → B}
    (hbs : Tendsto bs l (𝓝 b₀)) :
    ∃ V : Set ℂ, IsOpen V ∧ w₀ ∈ V ∧ V ⊆ s ∧
      ∃ (e : OpenPartialHomeomorph ℂ ℂ) (es : ι → OpenPartialHomeomorph ℂ ℂ),
        e.source = V ∧ ContDiffOn ℝ 1 e V ∧ (∀ z ∈ V, (fderiv ℝ e z).IsInvertible) ∧
        (∀ z ∈ V, ∀ v, fderiv ℝ e z (j b₀ z v) = I * fderiv ℝ e z v) ∧
        (∀ᶠ m in l, (es m).source = V ∧ ContDiffOn ℝ 1 (es m) V ∧
          (∀ z ∈ V, (fderiv ℝ (es m) z).IsInvertible) ∧
          ∀ z ∈ V, ∀ v, fderiv ℝ (es m) z (j (bs m) z v) = I * fderiv ℝ (es m) z v) ∧
        TendstoUniformlyOn (fun m ↦ ⇑(es m)) e l V ∧
        TendstoUniformlyOn (fun m ↦ fderiv ℝ (es m)) (fderiv ℝ e) l V ∧
        ∃ T : Set ℂ, IsOpen T ∧ e w₀ ∈ T ∧ T ⊆ e.target ∧ ContDiffOn ℝ 1 e.symm T ∧
          (∀ᶠ m in l, T ⊆ (es m).target ∧ ContDiffOn ℝ 1 (es m).symm T) ∧
          TendstoUniformlyOn (fun m ↦ ⇑(es m).symm) e.symm l T ∧
          TendstoUniformlyOn (fun m ↦ fderiv ℝ (es m).symm) (fderiv ℝ e.symm) l T := by
  classical
  obtain ⟨δ, hδ, hδj⟩ := Metric.mem_nhds_iff.mp hj2
  rw [← ball_prod_same] at hδj
  -- Where `j` squares to `-1` it is an almost complex structure; elsewhere take the standard one.
  have hsq {b : B} {z : ℂ} (h : j b z * j b z = -1) (v : ℂ) : j b z (j b z v) = -v := by
    simpa using congr($h v)
  set J : B → ℂ → AlmostComplexStructure ℂ := fun b z ↦
    if h : j b z * j b z = -1 then AlmostComplexStructure.ofLinearMap (j b z) (hsq h)
    else AlmostComplexStructure.ofComplexModule ℂ
  have hJj {b : B} {z : ℂ} (h : j b z * j b z = -1) (v : ℂ) : J b z v = j b z v := by
    simp only [J, h, ↓reduceDIte, AlmostComplexStructure.ofLinearMap_apply]
  have hJ : ContDiffAt ℝ 1
      (fun p : B × ℂ ↦ LinearMap.toContinuousLinearMap (J p.1 p.2).toLinearMap) (b₀, w₀) := by
    refine hj.congr_of_eventuallyEq ?_
    filter_upwards [hj2] with p hp
    ext1 v
    exact hJj hp v
  obtain ⟨V, hVo, hw₀V, hVs, e, es, heV, he1, heinv, heiso, hes, hrest⟩ :=
    exists_isothermal_charts_tendstoUniformlyOn_of_contDiffAt hJ
      (inter_mem hs (ball_mem_nhds w₀ hδ)) hbs
  have hjV {b : B} (hb : b ∈ ball b₀ δ) {z : ℂ} (hz : z ∈ V) (v : ℂ) : J b z v = j b z v :=
    hJj (hδj (Set.mk_mem_prod hb (hVs hz).2)) v
  refine ⟨V, hVo, hw₀V, fun z hz ↦ (hVs hz).1, e, es, heV, he1, heinv,
    fun z hz v ↦ hjV (mem_ball_self hδ) hz v ▸ heiso z hz v, ?_, hrest⟩
  filter_upwards [hes, hbs.eventually (isOpen_ball.mem_nhds (mem_ball_self hδ))] with m hm hmδ
  exact ⟨hm.1, hm.2.1, hm.2.2.1, fun z hz v ↦ hjV hmδ hz v ▸ hm.2.2.2 z hz v⟩

end TauCeti.Beltrami
