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

## Main results

* `TauCeti.Beltrami.exists_lipschitzOnWith_tendstoUniformlyOn_coefficient`: for a `C¹` family
  tame at `(b₀, w₀)` and parameters `bs m → b₀` along a filter, the coefficients of `J (bs m)` are
  eventually uniformly Lipschitz on a disc around `w₀` and converge uniformly there to that of
  `J b₀`.
* `TauCeti.Beltrami.exists_isothermal_charts_tendstoUniformlyOn_of_contDiffAt`: for such a family
  and a nontrivial filter, isothermal charts `es m` for `J (bs m)` and `e` for `J b₀` on a common
  open neighbourhood of `w₀`, with `es m → e` in `C¹` uniformly there, and with inverses that are
  `C¹` on a common open neighbourhood of `e w₀` and converge to `e.symm` in `C¹` uniformly there.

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
-/

public section

open Complex Filter Metric Topology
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

/-- **Isothermal charts of a `C¹` family, with their inverses.** Let `J` be a family of fields of
almost complex structures on the plane, parametrized by a real normed space `B`, which is `C¹` in
`(b, z)` at `(b₀, w₀)` as a map into `ℂ →L[ℝ] ℂ`, with `J b₀ w₀` tamed by the standard area form,
and let `bs m → b₀` along a nontrivial filter `l`. Then there are an open neighbourhood `V` of
`w₀`, a chart `e` with source `V`, `C¹` on `V` with invertible derivatives and isothermal for
`J b₀` (`de_z (J b₀ z v) = i · de_z v`), and charts `es m` which eventually have the same
properties for `J (bs m)`, such that:

* `es m → e` and `d(es m) → de` uniformly on `V`;
* there is an open neighbourhood `T` of `e w₀`, contained in the target of `e` and eventually in
  that of `es m`, on which the inverses `e.symm` and, eventually, `(es m).symm` are `C¹`, and
  `(es m).symm → e.symm` and `d(es m).symm → d(e.symm)` uniformly on `T`. -/
theorem exists_isothermal_charts_tendstoUniformlyOn_of_contDiffAt {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] {J : B → ℂ → AlmostComplexStructure ℂ} {b₀ : B}
    {w₀ : ℂ}
    (hJ : ContDiffAt ℝ 1
      (fun p : B × ℂ ↦ LinearMap.toContinuousLinearMap (J p.1 p.2).toLinearMap) (b₀, w₀))
    (hJ₀ : stdComplexSymplecticForm.Tames (J b₀ w₀)) {ι : Type*} {l : Filter ι} [l.NeBot]
    {bs : ι → B} (hbs : Tendsto bs l (𝓝 b₀)) :
    ∃ V : Set ℂ, IsOpen V ∧ w₀ ∈ V ∧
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
  obtain ⟨V, hVo, hw₀V, -, e, es, heV, he1, heinv, heiso, hes, hconvV, hconvD⟩ :=
    exists_isothermal_charts_tendstoUniformlyOn (Js := fun m ↦ J (bs m))
      (μs := fun m ↦ μ (bs m)) one_pos le_rfl hρ hJρ hμ₀ hμs
      (hK.mono fun _ h ↦ h.holderOnWith) hconv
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
  refine ⟨V, hVo, hw₀V, e, es, heV, he1, heinv, heiso, hes, hconvV, hconvD, ball (e w₀) r,
    isOpen_ball, mem_ball_self hr, fun y hy ↦ (heT₀ y (hTT₀ hy)).1,
    (he₀s.mono (hTT₀.trans hT₀e₀)).congr fun y hy ↦ (heT₀ y (hTT₀ hy)).2, ?_, ?_, ?_⟩
  · filter_upwards [hesT₀, hev] with m hm hm'
    exact ⟨fun y hy ↦ (hm y (hTT₀ hy)).1,
      (hm'.2.2.2.mono (hTT₀.trans hm'.2.2.1)).congr fun y hy ↦ (hm y (hTT₀ hy)).2⟩
  · refine ((hunif hlu).congr ?_).congr_right fun y hy ↦ (heT₀ y (hTT₀ hy)).2.symm
    filter_upwards [hesT₀] with m hm y hy using (hm y (hTT₀ hy)).2.symm
  · refine ((hunif hluD).congr ?_).congr_right (hfd fun y hy ↦ (heT₀ y hy).2.symm)
    filter_upwards [hesT₀] with m hm using hfd fun y hy ↦ (hm y hy).2.symm

end TauCeti.Beltrami
