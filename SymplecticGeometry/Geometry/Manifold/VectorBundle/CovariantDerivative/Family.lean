/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Regularity
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.ChristoffelMap

/-!
# Covariant derivatives of a family of sections along a map

Let `cov` be a connection on a vector bundle `V` over `M`, let `X p` be a family of sections of
`V` depending on a parameter `p` in a manifold `P`, let `g : P → M` be a map and let
`v p ∈ T_{g p} M` be a field along `g`. This file shows that `p ↦ cov (X p) (g p) (v p)`, as a
map into the total space of `V`, is continuous when `cov` is continuous, `X` is jointly `C¹` in
`(p, y)` and `p ↦ v p` is continuous; and that it is `C^n` when `cov` is `C^n` on a `C^(n+1)`
bundle, `X` is jointly `C^(n+1)` and `p ↦ v p` is `C^n`.

In the trivializations `e` of `V` and `eT` of `TM` at `g p₀`, the covariant derivative of the
section with coordinates `G p` along the vector with coordinates `u p` has coordinates
`d(G p)(v p) + Γ(G p, u p)` (Tau Ceti's `covariantDerivative_symm_comp_apply_symm_bundle`). The
first term is continuous in `p` by `ContMDiffAt.continuousAt_mvfderiv_uncurry_apply`, and `C^n`
by `ContMDiffAt.contMDiffAt_mvfderiv_uncurry_apply`. The Christoffel map `Γ` of a continuous
connection is continuous by `CovariantDerivative.continuousAt_bundleChristoffelMap`, and that of
a `C^n` connection is `C^n` by `CovariantDerivative.contMDiffAt_bundleChristoffelMap_of_leInfty`.
Both proofs use the same identity near `p₀`, `eventually_family_apply_eq_symm_bundle`. Continuity
in the whole parameter space is then the order-`0` case of the `C^n` result.

## Main results

* `TauCeti.Manifold.covariantDerivative_apply_eq_symm_bundle`: the coordinate formula for the
  covariant derivative of any section differentiable at the point.
* `CovariantDerivative.eventually_family_apply_eq_symm_bundle`: the coordinate formula for the
  covariant derivative of a family along a map, at the parameters near a point.
* `CovariantDerivative.continuousAt_family_apply`: continuity at a point of the parameter.
* `CovariantDerivative.continuous_family_apply`: continuity in the parameter, the order-`0` case
  of `contMDiff_family_apply`.
* `CovariantDerivative.contMDiffAt_family_apply`: `C^n` regularity at a point of the parameter.
* `CovariantDerivative.contMDiff_family_apply`: `C^n` regularity in the parameter.
-/

public section

open Bundle Filter Function Set
open scoped Manifold Topology ContDiff

namespace TauCeti.Manifold

section Coordinates

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
  {ι : Type*} [Fintype ι] (b : Module.Basis ι 𝕜 F)
  {e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)} [MemTrivializationAtlas e]
  (eT : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas eT]
  {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)} {x : M}

/-- **The coordinate formula for the covariant derivative of an arbitrary section.** Let `σ` be a
section of `V` that is differentiable at `x ∈ e.baseSet ∩ eT.baseSet`, with coordinates
`y ↦ (e ⟨y, σ y⟩).2` in `e`. Then the covariant derivative of `σ` at `x` along `w` is the point
of `V x` whose coordinates in `e` are the derivative of these coordinates along `w` plus
`Γ((e ⟨x, σ x⟩).2, (eT ⟨x, w⟩).2)`, where `Γ = bundleChristoffelMap b eT hcov`.

This extends `covariantDerivative_symm_comp_apply_symm_bundle`, which takes a section already
written as `y ↦ e.symm y (g y)` and a vector written as `eT.symm x u`. -/
theorem covariantDerivative_apply_eq_symm_bundle
    (hcov : IsCovariantDerivativeOn F cov e.baseSet) (hx : x ∈ e.baseSet) (hxT : x ∈ eT.baseSet)
    {σ : Π x : M, V x} (hσ : MDiffAt (T% σ) x) (w : TangentSpace I x) :
    cov σ x w = e.symm x (mvfderiv I (fun y ↦ (e ⟨y, σ y⟩).2) x w +
      bundleChristoffelMap b eT hcov x (e ⟨x, σ x⟩).2 (eT ⟨x, w⟩).2) := by
  set G : M → F := fun y ↦ (e ⟨y, σ y⟩).2
  have hG : MDifferentiableAt I 𝓘(𝕜, F) G x := (e.mdifferentiableAt_section_iff I _ hx).1 hσ
  have hσ' : MDiffAt (T% (fun y ↦ e.symm y (G y))) x :=
    (e.mdifferentiableAt_section_iff I _ hx).2 (hG.congr_of_eventuallyEq
      (eventually_of_mem (e.open_baseSet.mem_nhds hx) fun y hy ↦ by
        simp only [e.apply_mk_symm hy]))
  have hsymm : ∀ᶠ y in 𝓝 x, σ y = e.symm y (G y) :=
    eventually_of_mem (e.open_baseSet.mem_nhds hx) fun y hy ↦ (e.symm_apply_apply_mk hy _).symm
  have hw : eT.symm x (eT ⟨x, w⟩).2 = w := eT.symm_apply_apply_mk hxT w
  rw [hcov.congr_of_eventuallyEq hσ hσ' (e.open_baseSet.mem_nhds hx) hsymm, ← hw,
    covariantDerivative_symm_comp_apply_symm_bundle b eT hcov hx hxT hG, hw]

end Coordinates

end TauCeti.Manifold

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
  (cov : CovariantDerivative I F V)
  {X : P → Π y : M, V y} {g : P → M} {v : Π p : P, TangentSpace I (g p)}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **The coordinate formula for the covariant derivative of a family along a map, near a point.**
Let `X p` be a family of sections of `V` which is jointly `C¹` at `(p₀, g p₀)` as a map
`P × M → V`, and let `g` be continuous at `p₀`. Write `e` and `eT` for the trivializations of
`V` and of `TM` at `g p₀`. Then for `p` near `p₀`, `cov (X p) (g p) (v p)` is the point of
`V (g p)` whose coordinates in `e` are `d(G p)_{g p}(v p) + Γ(G p (g p), u p)`, where
`G p y = (e ⟨y, X p y⟩).2` are the coordinates of `X p`, `u p = (eT ⟨g p, v p⟩).2` those of
`v p`, and `Γ` is the Christoffel map of `cov` in the frame of `e` and `b`. -/
theorem eventually_family_apply_eq_symm_bundle {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ F)
    {p₀ : P} (hX : ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, F)) 1
      (fun q : P × M ↦ TotalSpace.mk' F q.2 (X q.1 q.2)) (p₀, g p₀))
    (hg : ContinuousAt g p₀) :
    ∀ᶠ p in 𝓝 p₀, cov (X p) (g p) (v p) =
      (trivializationAt F V (g p₀)).symm (g p)
        (mvfderiv I (fun y ↦ (trivializationAt F V (g p₀) (TotalSpace.mk' F y (X p y))).2)
            (g p) (v p) +
          bundleChristoffelMap b (trivializationAt E (TangentSpace I : M → Type _) (g p₀))
            (cov.isCovariantDerivativeOn (s := (trivializationAt F V (g p₀)).baseSet)) (g p)
            (trivializationAt F V (g p₀) (TotalSpace.mk' F (g p) (X p (g p)))).2
            (trivializationAt E (TangentSpace I : M → Type _) (g p₀) ⟨g p, v p⟩).2) := by
  set e := trivializationAt F V (g p₀)
  set eT := trivializationAt E (TangentSpace I : M → Type _) (g p₀)
  have he : g p₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (g p₀)
  have heT : g p₀ ∈ eT.baseSet := FiberBundle.mem_baseSet_trivializationAt' (g p₀)
  have hX1 := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp hX
  have hgraph : ContinuousAt (fun p ↦ (p, g p)) p₀ := continuousAt_id.prodMk hg
  filter_upwards [hg.eventually (e.open_baseSet.mem_nhds he),
    hg.eventually (eT.open_baseSet.mem_nhds heT), hgraph.eventually hX1] with p hpe hpT hpX
  exact covariantDerivative_apply_eq_symm_bundle b eT cov.isCovariantDerivativeOn hpe hpT
    ((hpX.comp (g p) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero) _

section Continuous

variable [ContMDiffCovariantDerivative cov 0]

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
  have hΓ : ContinuousAt (bundleChristoffelMap b eT hcov) y₀ :=
    cov.continuousAt_bundleChristoffelMap b e eT he heT
  have hGg : ContinuousAt (fun p ↦ G p (g p)) p₀ :=
    ContinuousAt.comp (f := fun p ↦ (p, g p)) hG.continuousAt hgraph
  have hu : ContinuousAt u p₀ :=
    ((eT.continuousOn.continuousAt (eT.open_source.mem_nhds (eT.mem_source.2 heT))).comp
      (x := p₀) hv).snd
  have hw : ContinuousAt (fun p ↦ (g p, mvfderiv I (G p) (g p) (v p) +
      bundleChristoffelMap b eT hcov (g p) (G p (g p)) (u p))) p₀ :=
    hg.prodMk (hd.add (((hΓ.comp (x := p₀) hg).clm_apply hGg).clm_apply hu))
  -- Near `p₀`, the covariant derivative is given by the coordinate formula.
  have hnear : ∀ᶠ p in 𝓝 p₀, TotalSpace.mk' F (g p) (cov (X p) (g p) (v p)) =
      TotalSpace.mk' F (g p) (e.symm (g p) (mvfderiv I (G p) (g p) (v p) +
        bundleChristoffelMap b eT hcov (g p) (G p (g p)) (u p))) :=
    (cov.eventually_family_apply_eq_symm_bundle b hX hg).mono fun p hp ↦ by rw [hp]
  refine ContinuousAt.congr ?_ (hnear.mono fun p hp ↦ hp.symm)
  exact (e.continuousOn_symm.continuousAt (prod_mem_nhds (e.open_baseSet.mem_nhds he)
    univ_mem)).comp (x := p₀) hw

end Continuous

section Smooth

variable {n : ℕ∞ω} [ENat.LEInfty n] [ContMDiffVectorBundle (n + 1) F V I]
  [ContMDiffCovariantDerivative cov n]

/-- **Regularity of the covariant derivative of a family along a map, at a point.** Let `cov` be a
`C^n` connection on a `C^(n+1)` vector bundle `V`, and `X p` a family of sections of `V` which is
jointly `C^(n+1)` at `(p₀, g p₀)` as a map `P × M → V`. If `p ↦ v p ∈ T_{g p} M` is `C^n` at
`p₀` as a map into the tangent bundle, then `p ↦ cov (X p) (g p) (v p)` is `C^n` at `p₀` as a
map into the total space of `V`. -/
theorem contMDiffAt_family_apply {p₀ : P}
    (hX : ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, F)) (n + 1)
      (fun q : P × M ↦ TotalSpace.mk' F q.2 (X q.1 q.2)) (p₀, g p₀))
    (hv : ContMDiffAt J I.tangent n (fun p ↦ (⟨g p, v p⟩ : TangentBundle I M)) p₀) :
    ContMDiffAt J (I.prod 𝓘(ℝ, F)) n
      (fun p ↦ TotalSpace.mk' F (g p) (cov (X p) (g p) (v p))) p₀ := by
  have hg : ContMDiffAt J I n g p₀ := (contMDiffAt_proj (TangentSpace I)).comp p₀ hv
  set y₀ := g p₀
  set e := trivializationAt F V y₀
  set eT := trivializationAt E (TangentSpace I : M → Type _) y₀
  set b := Module.finBasis ℝ F
  have hcov : IsCovariantDerivativeOn F cov e.baseSet := cov.isCovariantDerivativeOn
  have he : y₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' y₀
  have heT : y₀ ∈ eT.baseSet := FiberBundle.mem_baseSet_trivializationAt' y₀
  -- The coordinates `G p` of `X p` in `e`, and the coordinates `u p` of `v p` in `eT`.
  set G : P → M → F := fun p y ↦ (e (TotalSpace.mk' F y (X p y))).2
  have hG : ContMDiffAt (J.prod I) 𝓘(ℝ, F) (n + 1) (uncurry G) (p₀, y₀) :=
    (contMDiffAt_totalSpace_iff.mp hX).2
  set u : P → E := fun p ↦ (eT ⟨g p, v p⟩).2
  have hu : ContMDiffAt J 𝓘(ℝ, E) n u p₀ := (contMDiffAt_totalSpace_iff.mp hv).2
  -- The three terms of the coordinate formula are `C^n` at `p₀`.
  have hd : ContMDiffAt J 𝓘(ℝ, F) n (fun p ↦ mvfderiv I (G p) (g p) (v p)) p₀ :=
    hG.contMDiffAt_mvfderiv_uncurry_apply hv
  have hΓ : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] E →L[ℝ] F) n (bundleChristoffelMap b eT hcov) y₀ :=
    cov.contMDiffAt_bundleChristoffelMap_of_leInfty b e eT he heT
  have hGg : ContMDiffAt J 𝓘(ℝ, F) n (fun p ↦ G p (g p)) p₀ :=
    ContMDiffAt.comp (g := uncurry G) (f := fun p ↦ (p, g p)) p₀ (hG.of_le le_self_add)
      (contMDiffAt_id.prodMk hg)
  have hw : ContMDiffAt J 𝓘(ℝ, F) n (fun p ↦ mvfderiv I (G p) (g p) (v p) +
      bundleChristoffelMap b eT hcov (g p) (G p (g p)) (u p)) p₀ :=
    hd.add (((hΓ.comp p₀ hg).clm_apply hGg).clm_apply hu)
  -- Near `p₀`, the covariant derivative is given by the coordinate formula.
  have hnear : ∀ᶠ p in 𝓝 p₀, TotalSpace.mk' F (g p) (cov (X p) (g p) (v p)) =
      TotalSpace.mk' F (g p) (e.symm (g p) (mvfderiv I (G p) (g p) (v p) +
        bundleChristoffelMap b eT hcov (g p) (G p (g p)) (u p))) :=
    (cov.eventually_family_apply_eq_symm_bundle b (hX.of_le le_add_self) hg.continuousAt).mono
      fun p hp ↦ by rw [hp]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hnear
  refine contMDiffAt_totalSpace_iff.mpr ⟨hg, hw.congr_of_eventuallyEq ?_⟩
  filter_upwards [hg.continuousAt.eventually (e.open_baseSet.mem_nhds he)] with p hp
  exact congrArg Prod.snd (e.apply_mk_symm hp _)

/-- **Regularity of the covariant derivative of a family along a map.** Let `cov` be a `C^n`
connection on a `C^(n+1)` vector bundle `V`, and `X p` a family of sections of `V` which is
jointly `C^(n+1)` as a map `P × M → V`. If `p ↦ v p ∈ T_{g p} M` is `C^n` as a map into the
tangent bundle, then `p ↦ cov (X p) (g p) (v p)` is `C^n` as a map into the total space of
`V`. -/
theorem contMDiff_family_apply
    (hX : ContMDiff (J.prod I) (I.prod 𝓘(ℝ, F)) (n + 1)
      (fun q : P × M ↦ TotalSpace.mk' F q.2 (X q.1 q.2)))
    (hv : ContMDiff J I.tangent n (fun p ↦ (⟨g p, v p⟩ : TangentBundle I M))) :
    ContMDiff J (I.prod 𝓘(ℝ, F)) n (fun p ↦ TotalSpace.mk' F (g p) (cov (X p) (g p) (v p))) :=
  fun _ ↦ cov.contMDiffAt_family_apply (hX _) (hv _)

end Smooth

/-- **Continuity of the covariant derivative of a family along a map.** Let `cov` be a continuous
connection on `V`, and `X p` a family of sections of `V` which is jointly `C¹` as a map
`P × M → V`. If `p ↦ v p ∈ T_{g p} M` is continuous as a map into the tangent bundle, then
`p ↦ cov (X p) (g p) (v p)` is continuous as a map into the total space of `V`. This is the
order-`0` case of `contMDiff_family_apply`. -/
theorem continuous_family_apply [ContMDiffCovariantDerivative cov 0]
    (hX : ContMDiff (J.prod I) (I.prod 𝓘(ℝ, F)) 1
      (fun q : P × M ↦ TotalSpace.mk' F q.2 (X q.1 q.2)))
    (hv : Continuous (fun p ↦ (⟨g p, v p⟩ : TangentBundle I M))) :
    Continuous (fun p ↦ TotalSpace.mk' F (g p) (cov (X p) (g p) (v p))) := by
  -- The standing `C¹` bundle is the `C^(0 + 1)` bundle of `contMDiff_family_apply` only up to
  -- `zero_add`.
  have : ContMDiffVectorBundle (0 + 1) F V I := by rwa [zero_add]
  exact (cov.contMDiff_family_apply (n := 0) (by rwa [zero_add])
    (contMDiff_zero_iff.2 hv)).continuous

end CovariantDerivative

end
