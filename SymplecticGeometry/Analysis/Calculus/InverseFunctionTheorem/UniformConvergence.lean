/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.UniformSpace.UniformApproximation
import SymplecticGeometry.Analysis.Calculus.ContDiff.TendstoAt
import SymplecticGeometry.Logic.Equiv.PartialEquiv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Family

/-!
# Uniform convergence of the inverses of converging `C¹` partial homeomorphisms

Let `es m` and `e` be open partial homeomorphisms between normed spaces over `ℝ` or `ℂ`, of class
`C¹` on a common open set `V` contained in their sources, such that `es m → e` and
`fderiv (es m) → fderiv e` locally uniformly on `V`, and let the derivative of `e` be invertible
at `x₀ ∈ V`. Then the inverses `(es m).symm` and `e.symm` are eventually defined and `C¹` on a
common open neighbourhood `T` of `e x₀`, and they converge there uniformly together with their
derivatives (`OpenPartialHomeomorph.exists_tendstoUniformlyOn_symm`).

## Main results

* `OpenPartialHomeomorph.exists_tendstoUniformlyOn_symm`: the statement above.

## Implementation notes

Locally uniform convergence of the maps and of their derivatives on `V` is `C¹` convergence at
every point of `V` (`TauCeti.tendstoContDiffAt_one_iff_tendstoLocallyUniformlyOn`). Tau Ceti's
inverse function theorem for families,
`TauCeti.exists_openPartialHomeomorph_tendstoContDiffAt_symm`, then gives partial homeomorphisms
with the same maps on a smaller source, whose inverses are `C¹` and converge in `C¹` on a common
open set `T₀`. Their inverses agree on `T₀` with those of `e` and `es m`, by injectivity on the
sources (`PartialEquiv.symm_eqOn_of_eqOn_of_source_subset`). Since the target space is proper,
locally uniform convergence on `T₀` is uniform convergence on a closed ball inside `T₀`, and `T`
is the open ball.
-/

public section

open Filter Metric Topology

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [ProperSpace F]
  {ι : Type*} {l : Filter ι}

/-- **Uniform convergence of inverses.** Let `es m` and `e` be open partial homeomorphisms
between normed spaces over `ℝ` or `ℂ`, with `E` complete and `F` proper, let `V` be an open set
contained in the source of `e` and eventually in that of `es m`, on which `e` and eventually
`es m` are `C¹`, and suppose that `es m → e` and `fderiv (es m) → fderiv e` locally uniformly on
`V`. If `fderiv e x₀` is invertible at some `x₀ ∈ V`, then there is an open neighbourhood `T` of
`e x₀`, contained in the target of `e` and eventually in that of `es m`, on which `e.symm` and
eventually `(es m).symm` are `C¹`, and on which `(es m).symm → e.symm` and
`fderiv (es m).symm → fderiv e.symm` uniformly. -/
theorem exists_tendstoUniformlyOn_symm {e : OpenPartialHomeomorph E F}
    {es : ι → OpenPartialHomeomorph E F} {V : Set E} {x₀ : E} (hV : IsOpen V) (hx₀ : x₀ ∈ V)
    (hVe : V ⊆ e.source) (he : ContDiffOn 𝕜 1 e V)
    (hes : ∀ᶠ m in l, V ⊆ (es m).source ∧ ContDiffOn 𝕜 1 (es m) V)
    (hconv : TendstoLocallyUniformlyOn (fun m ↦ ⇑(es m)) e l V)
    (hconvD : TendstoLocallyUniformlyOn (fun m ↦ fderiv 𝕜 (es m)) (fderiv 𝕜 e) l V)
    (hinv : (fderiv 𝕜 e x₀).IsInvertible) :
    ∃ T : Set F, IsOpen T ∧ e x₀ ∈ T ∧ T ⊆ e.target ∧ ContDiffOn 𝕜 1 e.symm T ∧
      (∀ᶠ m in l, T ⊆ (es m).target ∧ ContDiffOn 𝕜 1 (es m).symm T) ∧
      TendstoUniformlyOn (fun m ↦ ⇑(es m).symm) e.symm l T ∧
      TendstoUniformlyOn (fun m ↦ fderiv 𝕜 (es m).symm) (fderiv 𝕜 e.symm) l T := by
  have hconvAt : ∀ x ∈ V, TauCeti.TendstoContDiffAt 𝕜 1 (fun m ↦ ⇑(es m)) e l x :=
    (TauCeti.tendstoContDiffAt_one_iff_tendstoLocallyUniformlyOn hV he).2 ⟨hconv, hconvD⟩
  obtain ⟨e₀, e', T₀, hT₀o, hT₀, he₀eq, -, he₀V, hT₀e₀, he₀s, hev, hsymm⟩ :=
    TauCeti.exists_openPartialHomeomorph_tendstoContDiffAt_symm (Φ := fun m ↦ ⇑(es m)) hV hx₀
      le_rfl (hes.mono fun _ h ↦ h.2) he hconvAt hinv
  -- `e` and the `es m` have the functions of `e₀` and the `e' m` on larger sources, so their
  -- targets contain `T₀`, and their inverses agree with those of `e₀` and the `e' m` there.
  have heT₀ : ∀ y ∈ T₀, y ∈ e.target ∧ e.symm y = e₀.symm y := by
    have hs : e₀.source ⊆ e.source := he₀V.trans hVe
    have h : Set.EqOn e₀ e e₀.source := fun x _ ↦ congrFun he₀eq x
    exact fun y hy ↦ ⟨e₀.toPartialEquiv.target_subset_of_eqOn_of_source_subset h hs (hT₀e₀ hy),
      e₀.toPartialEquiv.symm_eqOn_of_eqOn_of_source_subset h hs (hT₀e₀ hy)⟩
  have hesT₀ : ∀ᶠ m in l, ∀ y ∈ T₀, y ∈ (es m).target ∧ (es m).symm y = (e' m).symm y := by
    filter_upwards [hev, hes] with m hm hm'
    have hs : (e' m).source ⊆ (es m).source := hm.2.1 ▸ he₀V.trans hm'.1
    have h : Set.EqOn (e' m) (es m) (e' m).source := fun x _ ↦ congrFun hm.1 x
    exact fun y hy ↦ ⟨(e' m).toPartialEquiv.target_subset_of_eqOn_of_source_subset h hs
      (hm.2.2.1 hy), (e' m).toPartialEquiv.symm_eqOn_of_eqOn_of_source_subset h hs (hm.2.2.1 hy)⟩
  -- The inverses converge locally uniformly with their derivatives on `T₀`.
  obtain ⟨hlu, hluD⟩ := (TauCeti.tendstoContDiffAt_one_iff_tendstoLocallyUniformlyOn hT₀o
    (he₀s.mono hT₀e₀)).1 hsymm
  -- On a ball around `e x₀` whose closure lies in `T₀`, they converge uniformly.
  obtain ⟨r, hr, hrT₀⟩ := nhds_basis_closedBall.mem_iff.1 (hT₀o.mem_nhds hT₀)
  have hTT₀ : ball (e x₀) r ⊆ T₀ := ball_subset_closedBall.trans hrT₀
  have hunif : TendstoUniformlyOn (fun m ↦ ⇑(e' m).symm) e₀.symm l (ball (e x₀) r) :=
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall _ _)).1
      (hlu.mono hrT₀)).mono ball_subset_closedBall
  have hunifD : TendstoUniformlyOn (fun m ↦ fderiv 𝕜 (e' m).symm) (fderiv 𝕜 e₀.symm) l
      (ball (e x₀) r) :=
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall _ _)).1
      (hluD.mono hrT₀)).mono ball_subset_closedBall
  have hfd {f g : F → E} (h : ∀ y ∈ T₀, f y = g y) :
      ∀ y ∈ ball (e x₀) r, fderiv 𝕜 f y = fderiv 𝕜 g y := fun y hy ↦
    (eventuallyEq_of_mem (hT₀o.mem_nhds (hTT₀ hy)) h).fderiv_eq
  refine ⟨ball (e x₀) r, isOpen_ball, mem_ball_self hr, fun y hy ↦ (heT₀ y (hTT₀ hy)).1,
    (he₀s.mono (hTT₀.trans hT₀e₀)).congr fun y hy ↦ (heT₀ y (hTT₀ hy)).2, ?_, ?_, ?_⟩
  · filter_upwards [hesT₀, hev] with m hm hm'
    exact ⟨fun y hy ↦ (hm y (hTT₀ hy)).1,
      (hm'.2.2.2.mono (hTT₀.trans hm'.2.2.1)).congr fun y hy ↦ (hm y (hTT₀ hy)).2⟩
  · refine (hunif.congr ?_).congr_right fun y hy ↦ (heT₀ y (hTT₀ hy)).2.symm
    filter_upwards [hesT₀] with m hm y hy using (hm y (hTT₀ hy)).2.symm
  · refine (hunifD.congr ?_).congr_right (hfd fun y hy ↦ (heT₀ y hy).2.symm)
    filter_upwards [hesT₀] with m hm using hfd fun y hy ↦ (hm y hy).2.symm

end OpenPartialHomeomorph

end
