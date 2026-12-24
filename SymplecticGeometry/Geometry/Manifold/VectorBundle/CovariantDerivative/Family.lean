/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame

/-!
# Covariant derivatives of a family of sections along a continuous map

Let `cov` be a continuous connection on a vector bundle `V` over `M`, let `X p` be a family of
sections of `V` depending on a parameter `p` in a manifold `P`, jointly `C¹` in `(p, y)`, let
`g : P → M` be continuous and let `v p ∈ T_{g p} M` depend continuously on `p`. This file shows
that `p ↦ cov (X p) (g p) (v p)` is continuous, as a map into the total space of `V`.

In the trivializations `e` of `V` and `eT` of `TM` at `g p₀`, the covariant derivative of the
section with coordinates `G p` along the vector with coordinates `u p` has coordinates
`d(G p)(v p) + Γ(G p, u p)` (Tau Ceti's `covariantDerivative_symm_comp_apply_symm_bundle`). The
first term is continuous in `p` by `ContMDiffAt.continuousAt_mvfderiv_uncurry_apply`, and the
Christoffel map `Γ` of a continuous connection is continuous by Tau Ceti's
`contMDiffOn_bundleChristoffelMap`.

## Main results

* `CovariantDerivative.continuousAt_family_apply`: continuity at a point of the parameter.
* `CovariantDerivative.continuous_family_apply`: continuity in the parameter.
-/

public section

open Bundle Filter Function Set
open scoped Manifold Topology ContDiff

namespace CovariantDerivative

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J 1 P]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov 0]
  {X : P → Π y : M, V y} {g : P → M} {v : Π p : P, TangentSpace I (g p)}

/-- **Continuity of the covariant derivative of a family along a map, at a point.** Let `cov` be a
continuous connection on `V`, and `X p` a family of sections of `V` which is jointly `C¹` at
`(p₀, g p₀)` as a map `P × M → V`. If `p ↦ v p ∈ T_{g p} M` is continuous at `p₀` as a map into
the tangent bundle, then `p ↦ cov (X p) (g p) (v p)` is continuous at `p₀` as a map into the
total space of `V`. -/
theorem continuousAt_family_apply {p₀ : P}
    (hX : ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, F)) 1
      (fun q : P × M ↦ TotalSpace.mk' F q.2 (X q.1 q.2)) (p₀, g p₀))
    (hv : ContinuousAt (fun p ↦ (⟨g p, v p⟩ : TangentBundle I M)) p₀) :
    ContinuousAt (fun p ↦ TotalSpace.mk' F (g p) (cov (X p) (g p) (v p))) p₀ := by
  have hg : ContinuousAt g p₀ := (FiberBundle.continuous_proj E _).continuousAt.comp hv
  set y₀ := g p₀
  set e := trivializationAt F V y₀
  set eT := trivializationAt E (TangentSpace I : M → Type _) y₀
  set b := Module.finBasis ℝ F
  have hcov : IsCovariantDerivativeOn F cov e.baseSet := cov.isCovariantDerivativeOn
  have he : y₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' y₀
  have heT : y₀ ∈ eT.baseSet := FiberBundle.mem_baseSet_trivializationAt' y₀
  -- The coordinates `G p` of `X p` in `e`, and the coordinates `u p` of `v p` in `eT`.
  set G : P → M → F := fun p y ↦ (e (TotalSpace.mk' F y (X p y))).2
  have hG : ContMDiffAt (J.prod I) 𝓘(ℝ, F) 1 (uncurry G) (p₀, y₀) :=
    (contMDiffAt_totalSpace_iff.mp hX).2
  set u : P → E := fun p ↦ (eT ⟨g p, v p⟩).2
  have hgraph : ContinuousAt (fun p ↦ (p, g p)) p₀ := continuousAt_id.prodMk hg
  -- The three terms of the coordinate formula are continuous at `p₀`.
  have hd : ContinuousAt (fun p ↦ mvfderiv I (G p) (g p) (v p)) p₀ :=
    hG.continuousAt_mvfderiv_uncurry_apply hv
  have hΓ : ContinuousAt (bundleChristoffelMap b eT hcov) y₀ := by
    have : ContMDiffCovariantDerivativeOn F 0 cov.toFun e.baseSet :=
      cov.contMDiffCovariantDerivativeOn_of_isOpen e.open_baseSet
    have : ContMDiffVectorBundle (0 + 1) F V I := by rwa [zero_add]
    exact (TauCeti.Manifold.contMDiffOn_bundleChristoffelMap b eT hcov (n := 0)).continuousOn
      |>.continuousAt ((e.open_baseSet.inter eT.open_baseSet).mem_nhds ⟨he, heT⟩)
  have hGg : ContinuousAt (fun p ↦ G p (g p)) p₀ :=
    ContinuousAt.comp (f := fun p ↦ (p, g p)) hG.continuousAt hgraph
  have hu : ContinuousAt u p₀ :=
    ((eT.continuousOn.continuousAt (eT.open_source.mem_nhds (eT.mem_source.2 heT))).comp
      (x := p₀) hv).snd
  have hw : ContinuousAt (fun p ↦ (g p, mvfderiv I (G p) (g p) (v p) +
      bundleChristoffelMap b eT hcov (g p) (G p (g p)) (u p))) p₀ :=
    hg.prodMk (hd.add (((hΓ.comp (x := p₀) hg).clm_apply hGg).clm_apply hu))
  -- Near `p₀`, the covariant derivative is given by the coordinate formula.
  have hX1 := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp hX
  have hnear : ∀ᶠ p in 𝓝 p₀, TotalSpace.mk' F (g p) (cov (X p) (g p) (v p)) =
      TotalSpace.mk' F (g p) (e.symm (g p) (mvfderiv I (G p) (g p) (v p) +
        bundleChristoffelMap b eT hcov (g p) (G p (g p)) (u p))) := by
    filter_upwards [hg.eventually (e.open_baseSet.mem_nhds he),
      hg.eventually (eT.open_baseSet.mem_nhds heT), hgraph.eventually hX1] with p hpe hpT hpX
    have hσ : MDiffAt (T% (X p)) (g p) :=
      (hpX.comp (g p) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
    have hGp : MDifferentiableAt I 𝓘(ℝ, F) (G p) (g p) :=
      (e.mdifferentiableAt_section_iff I _ hpe).1 hσ
    have hσ' : MDiffAt (T% (fun y ↦ e.symm y (G p y))) (g p) :=
      (e.mdifferentiableAt_section_iff I _ hpe).2 (hGp.congr_of_eventuallyEq
        (eventually_of_mem (e.open_baseSet.mem_nhds hpe) fun y hy ↦ by
          simp only [e.apply_mk_symm hy]))
    have hsymm : ∀ᶠ y in 𝓝 (g p), X p y = e.symm y (G p y) :=
      eventually_of_mem (e.open_baseSet.mem_nhds hpe) fun y hy ↦
        (e.symm_apply_apply_mk hy _).symm
    have hvp : eT.symm (g p) (u p) = v p := eT.symm_apply_apply_mk hpT (v p)
    rw [hcov.congr_of_eventuallyEq hσ hσ' (e.open_baseSet.mem_nhds hpe) hsymm, ← hvp,
      covariantDerivative_symm_comp_apply_symm_bundle b eT hcov hpe hpT hGp (u p)]
  refine ContinuousAt.congr ?_ (hnear.mono fun p hp ↦ hp.symm)
  exact (e.continuousOn_symm.continuousAt (prod_mem_nhds (e.open_baseSet.mem_nhds he)
    univ_mem)).comp (x := p₀) hw

/-- **Continuity of the covariant derivative of a family along a map.** Let `cov` be a continuous
connection on `V`, and `X p` a family of sections of `V` which is jointly `C¹` as a map
`P × M → V`. If `p ↦ v p ∈ T_{g p} M` is continuous as a map into the tangent bundle, then
`p ↦ cov (X p) (g p) (v p)` is continuous as a map into the total space of `V`. -/
theorem continuous_family_apply
    (hX : ContMDiff (J.prod I) (I.prod 𝓘(ℝ, F)) 1
      (fun q : P × M ↦ TotalSpace.mk' F q.2 (X q.1 q.2)))
    (hv : Continuous (fun p ↦ (⟨g p, v p⟩ : TangentBundle I M))) :
    Continuous (fun p ↦ TotalSpace.mk' F (g p) (cov (X p) (g p) (v p))) :=
  continuous_iff_continuousAt.2 fun _ ↦
    cov.continuousAt_family_apply (hX _) hv.continuousAt

end CovariantDerivative

end
