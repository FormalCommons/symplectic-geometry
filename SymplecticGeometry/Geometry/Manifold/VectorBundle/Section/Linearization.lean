/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Map
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback

import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.VectorBundle.Trivialization
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Geometry.Manifold.Submersion.Family
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Pullback
import SymplecticGeometry.Topology.DiscreteSubset
import SymplecticGeometry.Topology.FiberBundle.Basic
import SymplecticGeometry.Topology.VectorBundle.Coordinates
import SymplecticGeometry.Topology.VectorBundle.ZeroSet

/-!
# The linearization of a section: continuity along zeros, isolated zeros, direct sums, charts

Let `s` be a `C^n` section, `1 ≤ n`, of a vector bundle `E' → X`, and let `g : Y → X` be a
continuous map whose image lies in the zero set of `s`. On the pull-back along `g` of the tangent
bundle of `X`, the map `(y, v) ↦ (g y, L_{g y} v)` into the total space of `E'` is continuous,
where `L_x = TauCeti.sectionLinearization J id s x` is the intrinsic linearization of `s` at the
zero `x` (`SymplecticGeometry.continuous_sectionLinearization_pullback`).

In a trivialization `e` of `E'`, the fibre coordinate of `L_x v` at a zero `x` is the derivative
at `x` of the fibre coordinate of `s` in `e` (Tau Ceti's
`TauCeti.continuousLinearMapAt_comp_sectionLinearization`), and the differentials of a function
that is `C^1` at a point are continuous there on the pulled-back tangent bundle
(`Bundle.Pullback.continuousAt_mfderiv_apply`). The fibre coordinate of `L_x v` is
`TauCeti.snd_trivialization_sectionLinearization_apply`. For a `C^m` section of a `C^m` bundle
and a `C^k` map `g`, with `k + 1 ≤ m`, the same argument with
`Bundle.Pullback.contMDiffAt_mfderiv_apply` in place of the continuity lemma shows that the map
is `C^k` (`SymplecticGeometry.contMDiff_sectionLinearization_pullback`), and so is the same map
read in the pull-back `g *ᵖ E'`, by Tau Ceti's `Bundle.Pullback.contMDiff_iff`
(`SymplecticGeometry.contMDiff_sectionLinearization_pullbackBundle`).

Along a map continuous at `x`, the linearization at `x` is linear in the section: it commutes
with scalars and with negation for any section (`TauCeti.sectionLinearization_smul`,
`TauCeti.sectionLinearization_neg`), and is additive on sections whose fibre coordinates in the
preferred trivialization at `b x` are differentiable at `x` (`TauCeti.sectionLinearization_add`),
since the trivialization is linear on fibres over its base set and these coordinates are
differentiated in one fixed trivialization. Two sections whose difference has a fibre coordinate
with derivative zero at `x` have the same linearization there, neither of them being assumed
differentiable (`TauCeti.sectionLinearization_eq_of_hasMFDerivAt_sub`, by
`mvfderiv_eq_of_hasMFDerivAt_sub_zero`). The proofs follow that of Tau Ceti's
`TauCeti.sectionLinearization_zero`, which rewrites the fibre coordinate near `x` in the same way.

On a manifold whose model `I` has no boundary, the fibre coordinate of a section near a zero can
also be read in the extended chart of `I`: its derivative there is the linearization read in the
trivialization (`TauCeti.hasFDerivAt_comp_extChartAt_symm_sectionLinearization`, which follows
Tau Ceti's `TauCeti.hasFDerivAt_comp_chartAt_symm_sectionLinearization`). Following the chart
with `I` and with a linear equivalence `Λ` that agrees with the linearization gives a chart in
which this derivative is the identity
(`Bundle.Trivialization.hasFDerivAt_comp_extChartAt_transHomeomorph_symm_sectionLinearization_id`,
which follows Tau Ceti's
`Bundle.Trivialization.hasFDerivAt_comp_chartAt_transHomeomorph_symm_sectionLinearization_id`,
stated there for the model `𝓘(𝕜, X)`).

Since an invertible derivative keeps a function away from its value near the point (Mathlib's
`HasFDerivAt.eventually_ne`), a zero at which the linearization is a linear isomorphism is
isolated (`TauCeti.eventually_ne_zero_of_coe_eq_sectionLinearization`), and on a compact manifold
a section with only such zeros has finitely many
(`TauCeti.finite_setOfPred_eq_zero_of_coe_eq_sectionLinearization`, with
`IsClosed.finite_inter_of_forall_eventually_notMem`). When the model space and the fibre have the
same finite dimension, a surjective linearization is invertible (Tau Ceti's
`TauCeti.exists_continuousLinearEquiv_eq_sectionLinearization_of_surjective`), so surjectivity at
each zero also suffices (`TauCeti.finite_setOfPred_eq_zero_of_surjective_sectionLinearization`).
Tau Ceti's
`TauCeti.finite_sectionZero_of_contMDiff` proves finiteness for manifolds charted on
`𝓘(𝕜, X)`.

For a family of sections along a continuous map with finite-dimensional fibre whose fibre
coordinate is jointly `C¹` at a zero, surjectivity of the linearization at that zero persists to
the nearby zeros (`TauCeti.eventually_surjective_sectionLinearization_uncurry`): at a zero, in the
trivialization at it, the linearization is onto exactly when the differential of the fibre
coordinate is (Tau Ceti's `TauCeti.surjective_sectionLinearization_iff`), and surjective
differentials persist in `C¹` families (`ContMDiffAt.eventually_surjective_mfderiv`). For a single
section this is `TauCeti.eventually_surjective_sectionLinearization`.

Any section of a pull-back `g *ᵖ E` along a continuous map `g`, not only the pull-back of a
section of `E`, has the linearization of the same vectors read as a section of `E` along `g`
(`TauCeti.sectionLinearization_id_pullback`), since the preferred trivialization of the
pull-back at `y` is the pull-back of that of `E` at `g y`; this extends Tau Ceti's
`TauCeti.sectionLinearization_pullback`, whose proof it follows.

The linearization of a section of a direct sum `E₁ ×ᵇ E₂` is the pair of the linearizations of
its two components, when their fibre coordinates are differentiable
(`TauCeti.sectionLinearization_prod`): the preferred trivialization of `E₁ ×ᵇ E₂` is the product
of those of `E₁` and `E₂` (Tau Ceti's `FiberBundle.trivializationAt_prod`), and the derivative of
a pair of functions is the pair of their derivatives.

At a zero `x` of a section `t` of `E₁` along `b`, a field `Φ y : E₁ (b y) →L E₂ (b y)` of linear
maps that is only continuous at `x`, as a section of the bundle of linear maps, keeps the fibre
coordinate of the section differentiable at `x`
(`TauCeti.mdifferentiableAt_trivializationAt_clm_apply_of_eq_zero`), and composes the
linearization with `Φ x` (`TauCeti.sectionLinearization_clm_apply_of_eq_zero`). Read in the
trivializations at `b x`, the section `y ↦ Φ y (t y)` is `Φ` in coordinates applied to `t` in
coordinates near `x`
(`ContinuousLinearMap.eventuallyEq_inCoordinates_apply_trivializationAt`), and Tau
Ceti's `TauCeti.mdifferentiableAt_of_eventuallyEq_clm_apply` and
`TauCeti.mvfderiv_eq_comp_of_eventuallyEq_clm_apply` differentiate such a product at a zero of its
second factor.

The same holds for a field `Φ y : E₁ (b₁ y) →L[𝕜] E₂ (b₂ y)` between bundles along two maps
`b₁` and `b₂`, continuous at `x` when read in the trivializations at `b₁ x` and `b₂ x`
(`TauCeti.mdifferentiableAt_trivializationAt_clm_apply_of_continuousAt_inCoordinates`,
`TauCeti.sectionLinearization_clm_apply_of_continuousAt_inCoordinates`), such as the
differential of a map between manifolds along a section of the tangent bundle; the forms along
one map follow from these.

## Main results

* `SymplecticGeometry.continuous_sectionLinearization_pullback`: the linearization of a section
  along a continuous map into its zero set is continuous on the pulled-back tangent bundle.
* `SymplecticGeometry.contMDiff_sectionLinearization_pullback`: along a `C^k` map into the zero
  set of a `C^m` section, `k + 1 ≤ m`, it is `C^k` there.
* `SymplecticGeometry.contMDiff_sectionLinearization_pullbackBundle`: the same map, with values
  in the pull-back of the bundle along that map, is `C^k`.
* `TauCeti.sectionLinearization_congr`: the linearization depends only on the germ of the
  section.
* `TauCeti.sectionLinearization_add`, `TauCeti.sectionLinearization_smul`,
  `TauCeti.sectionLinearization_neg`: the linearization is linear in the section, additivity
  needing differentiable fibre coordinates.
* `TauCeti.sectionLinearization_eq_of_hasMFDerivAt_sub`: two sections whose difference has a
  fibre coordinate with derivative zero have the same linearization.
* `TauCeti.snd_trivialization_sectionLinearization_apply`: at a zero, the linearization read in
  a trivialization is the derivative of the fibre coordinate of the section.
* `TauCeti.hasFDerivAt_comp_extChartAt_symm_sectionLinearization`: at a zero, the fibre
  coordinate of a section read in the extended chart of a boundaryless model has derivative the
  linearization read in the trivialization.
* `Bundle.Trivialization.hasFDerivAt_comp_extChartAt_transHomeomorph_symm_sectionLinearization_id`:
  in the chart of a boundaryless model followed by a linear equivalence that agrees with the
  linearization, the fibre coordinate of the section has derivative the identity at the zero.
* `TauCeti.eventually_ne_zero_of_coe_eq_sectionLinearization`,
  `TauCeti.finite_setOfPred_eq_zero_of_coe_eq_sectionLinearization`: on a boundaryless model, zeros
  with invertible linearization are isolated, and finitely many on a compact manifold.
* `TauCeti.finite_setOfPred_eq_zero_of_surjective_sectionLinearization`: the same finiteness for
  zeros with surjective linearization, the model space and the fibre having equal finite
  dimension.
* `TauCeti.sectionLinearization_id_pullback`: the linearization of any section of a pull-back
  `g *ᵖ E` is that of the same vectors read as a section of `E` along `g`.
* `TauCeti.sectionLinearization_prod`: the linearization of a section of a direct sum is the
  pair of the linearizations of its components.
* `TauCeti.mdifferentiableAt_trivializationAt_clm_apply_of_eq_zero`: at a zero of a section,
  applying a field of linear maps continuous there keeps the fibre coordinate differentiable.
* `TauCeti.mdifferentiableAt_trivializationAt_clm_apply_of_continuousAt_inCoordinates`: the same
  for a field of linear maps between bundles along two maps, continuous there in coordinates.
* `TauCeti.sectionLinearization_clm_apply_of_eq_zero`: at a zero of a section, applying a field
  of linear maps continuous there composes the linearization with its value.
* `TauCeti.sectionLinearization_clm_apply_of_continuousAt_inCoordinates`: the same for a field
  of linear maps between bundles along two maps, continuous there in coordinates.
* `TauCeti.sectionLinearization_tangentSpaceCast_mfderiv`: let `ι` embed a manifold `Z` into
  `X`, and let a continuous linear map `L` from the normal space of `ι` at `z` to the fibre of
  `E'` at `ι z` send normal classes to the linearization of `s`. For an embedding `j` of `Z`
  into a manifold `Y` and a map `Φ : Y → X` with `Φ ∘ j = ι` near `z`, the linearization of
  `s` at `ι z` after `D Φ (j z)` is `L` after Tau Ceti's normal map
  `TauCeti.SmoothEmbedding.normalMap` of the square, on normal classes along `j`. It is Tau Ceti's
  `TauCeti.SmoothEmbedding.normalMap_normalClass` followed by the hypothesis on `L`. For the zero
  set of a transverse section, `L` is `SymplecticGeometry.normalSpaceEquivOfTransverseSection`
  and the hypothesis is `SymplecticGeometry.normalSpaceEquivOfTransverseSection_normalClass`,
  which is where transversality enters; this instance is the step of [Giroux2017], Section A,
  where the derivative of the section along the zero set vanishes on its tangent space.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A
-/

public section

open Bundle Function Set
open scoped ContDiff Manifold Topology

open TauCeti

namespace TauCeti

section Derivative

variable {𝕜 EM HM M B F : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM]
  {I : ModelWithCorners 𝕜 EM HM} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace B]
  [∀ a, TopologicalSpace (E a)] [TopologicalSpace (TotalSpace F E)]
  [∀ a, AddCommGroup (E a)] [∀ a, Module 𝕜 (E a)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {e : Trivialization F (π F E)} [MemTrivializationAtlas e]

omit [I.Boundaryless] in
/-- **The linearization depends only on the germ.** If two sections `s` and `s'` along `b` agree
near `x`, their linearizations at `x` are equal. -/
theorem sectionLinearization_congr {b : M → B} {s s' : ∀ y, E (b y)} {x : M}
    (h : ∀ᶠ y in 𝓝 x, s y = s' y) :
    sectionLinearization (F := F) I b s x = sectionLinearization (F := F) I b s' x := by
  have hc : (fun y ↦ (trivializationAt F E (b x) ⟨b y, s y⟩).2) =ᶠ[𝓝 x]
      fun y ↦ (trivializationAt F E (b x) ⟨b y, s' y⟩).2 :=
    h.mono fun y hy ↦ by simp only [hy]
  rw [sectionLinearization_def, sectionLinearization_def, hc.mvfderiv_eq]

omit [I.Boundaryless] in
/-- **The linearization is additive.** Along a map `b` continuous at `x`, if the fibre coordinates
of two sections `s` and `s'` in the preferred trivialization at `b x` are differentiable at `x`,
the linearization of `s + s'` at `x` is the sum of their linearizations. -/
theorem sectionLinearization_add [∀ a, ContinuousAdd (E a)] {b : M → B} {s s' : ∀ y, E (b y)}
    {x : M} (hb : ContinuousAt b x)
    (hs : MDifferentiableAt I 𝓘(𝕜, F) (fun y ↦ (trivializationAt F E (b x) ⟨b y, s y⟩).2) x)
    (hs' : MDifferentiableAt I 𝓘(𝕜, F) (fun y ↦ (trivializationAt F E (b x) ⟨b y, s' y⟩).2) x) :
    sectionLinearization (F := F) I b (fun y ↦ s y + s' y) x =
      sectionLinearization (F := F) I b s x + sectionLinearization (F := F) I b s' x := by
  set e := trivializationAt F E (b x)
  have hc : (fun y ↦ (e ⟨b y, s y + s' y⟩).2) =ᶠ[𝓝 x]
      (fun y ↦ (e ⟨b y, s y⟩).2) + fun y ↦ (e ⟨b y, s' y⟩).2 := by
    filter_upwards [hb.eventually_mem_baseSet_trivializationAt F E] with y hy
    exact (e.linear 𝕜 hy).map_add _ _
  rw [sectionLinearization_def, sectionLinearization_def, sectionLinearization_def,
    hc.mvfderiv_eq, mvfderiv_add hs hs', ContinuousLinearMap.comp_add]

omit [I.Boundaryless] in
/-- Along a map `b` continuous at `x`, if the fibre coordinate of `s - s'` in the preferred
trivialization at `b x` has derivative zero at `x`, the sections `s` and `s'` have the same
linearization at `x`. Neither section need have a differentiable fibre coordinate there. -/
theorem sectionLinearization_eq_of_hasMFDerivAt_sub {b : M → B} {s s' : ∀ y, E (b y)} {x : M}
    (hb : ContinuousAt b x)
    (h : HasMFDerivAt I 𝓘(𝕜, F)
      (fun y ↦ (trivializationAt F E (b x) ⟨b y, s y - s' y⟩).2) x 0) :
    sectionLinearization (F := F) I b s x = sectionLinearization (F := F) I b s' x := by
  set e := trivializationAt F E (b x)
  have hc : (fun y ↦ (e ⟨b y, s y⟩).2 - (e ⟨b y, s' y⟩).2) =ᶠ[𝓝 x]
      fun y ↦ (e ⟨b y, s y - s' y⟩).2 := by
    filter_upwards [hb.eventually_mem_baseSet_trivializationAt F E] with y hy
    exact ((e.linear 𝕜 hy).map_sub _ _).symm
  rw [sectionLinearization_def, sectionLinearization_def,
    mvfderiv_eq_of_hasMFDerivAt_sub_zero (h.congr_of_eventuallyEq hc)]

omit [I.Boundaryless] in
/-- **The linearization commutes with scalars.** Along a map `b` continuous at `x`, the
linearization of `c • s` at `x` is `c` times that of `s`, for any section `s`, differentiable or
not. -/
theorem sectionLinearization_smul [∀ a, ContinuousConstSMul 𝕜 (E a)] {b : M → B}
    {s : ∀ y, E (b y)} {x : M} (hb : ContinuousAt b x) (c : 𝕜) :
    sectionLinearization (F := F) I b (fun y ↦ c • s y) x =
      c • sectionLinearization (F := F) I b s x := by
  set e := trivializationAt F E (b x)
  have hc : (fun y ↦ (e ⟨b y, c • s y⟩).2) =ᶠ[𝓝 x] c • fun y ↦ (e ⟨b y, s y⟩).2 := by
    filter_upwards [hb.eventually_mem_baseSet_trivializationAt F E] with y hy
    exact (e.linear 𝕜 hy).map_smul _ _
  rw [sectionLinearization_def, sectionLinearization_def, hc.mvfderiv_eq,
    mvfderiv_const_smul_field, ContinuousLinearMap.comp_smul]

omit [I.Boundaryless] in
/-- Along a map `b` continuous at `x`, the linearization of `-s` at `x` is minus that of `s`, for
any section `s`. -/
theorem sectionLinearization_neg [∀ a, IsTopologicalAddGroup (E a)] {b : M → B}
    {s : ∀ y, E (b y)} {x : M} (hb : ContinuousAt b x) :
    sectionLinearization (F := F) I b (fun y ↦ -s y) x =
      -sectionLinearization (F := F) I b s x := by
  set e := trivializationAt F E (b x)
  have hc : (fun y ↦ (e ⟨b y, -s y⟩).2) =ᶠ[𝓝 x] -fun y ↦ (e ⟨b y, s y⟩).2 := by
    filter_upwards [hb.eventually_mem_baseSet_trivializationAt F E] with y hy
    exact (e.linear 𝕜 hy).map_neg _
  rw [sectionLinearization_def, sectionLinearization_def, hc.mvfderiv_eq, mvfderiv_neg,
    ContinuousLinearMap.comp_neg]

omit [I.Boundaryless] in
/-- At a zero `x` of a section `s` along `b`, the fibre coordinate in a trivialization `e` of the
linearization of `s` applied to a tangent vector `w` is the derivative at `x`, applied to `w`, of
the fibre coordinate of `s` in `e`. -/
theorem snd_trivialization_sectionLinearization_apply {b : M → B} {s : ∀ y, E (b y)} {x : M}
    (hb : ContinuousAt b x) (he : b x ∈ e.baseSet)
    (hs : MDifferentiableAt I 𝓘(𝕜, F) (fun y ↦ (e ⟨b y, s y⟩).2) x) (hzero : s x = 0)
    (w : TangentSpace I x) :
    (e ⟨b x, sectionLinearization (F := F) I b s x w⟩).2 =
      mfderiv I 𝓘(𝕜, F) (fun y ↦ (e ⟨b y, s y⟩).2) x w := by
  have hL := DFunLike.congr_fun (continuousLinearMapAt_comp_sectionLinearization hb he hs hzero) w
  simp only [ContinuousLinearMap.comp_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
  NormedSpace.fromTangentSpace_apply] at hL
  rwa [e.continuousLinearMapAt_apply_of_mem 𝕜 he] at hL

/-- On a manifold with a boundaryless model `I`, the fibre coordinates of a section along `b` at a
zero `x`, read in the extended chart of `I` at `x`, have Fréchet derivative the linearization of
the section read in the trivialization. -/
theorem hasFDerivAt_comp_extChartAt_symm_sectionLinearization {b : M → B} {s : ∀ y, E (b y)}
    {x : M} (hb : ContinuousAt b x) (he : b x ∈ e.baseSet)
    (hs : MDifferentiableAt I 𝓘(𝕜, F) (fun y ↦ (e ⟨b y, s y⟩).2) x) (hzero : s x = 0) :
    HasFDerivAt ((fun y ↦ (e ⟨b y, s y⟩).2) ∘ (extChartAt I x).symm)
      ((e.continuousLinearMapAt 𝕜 (b x)).comp (sectionLinearization (F := F) I b s x))
      (extChartAt I x x) := by
  have h := hs.differentiableAt_comp_extChartAt_symm.hasFDerivAt
  rwa [← mvfderiv_eq_fderiv_comp_extChartAt_symm,
    ← continuousLinearMapAt_comp_sectionLinearization hb he hs hzero] at h

/-- **Zeros with invertible linearization are isolated.** On a manifold with a boundaryless
model `I`, let `z` be a zero of a section `s` along `b : M → B`, with `b` continuous at `z` and the
fibre coordinate of `s` in the trivialization at `b z` differentiable at `z`. If the linearization
of `s` at `z` is a linear isomorphism `D : T_z M ≃ E (b z)`, then `s` has no other zero near
`z`. -/
theorem eventually_ne_zero_of_coe_eq_sectionLinearization {b : M → B} {s : ∀ y, E (b y)} {z : M}
    (hb : ContinuousAt b z) (hz : s z = 0)
    (hs : MDifferentiableAt I 𝓘(𝕜, F) (fun y ↦ (trivializationAt F E (b z) ⟨b y, s y⟩).2) z)
    (D : TangentSpace I z ≃L[𝕜] E (b z))
    (hD : (D : TangentSpace I z →L[𝕜] E (b z)) = sectionLinearization (F := F) I b s z) :
    ∀ᶠ y in 𝓝[≠] z, s y ≠ 0 := by
  set e := trivializationAt F E (b z)
  have hze : b z ∈ e.baseSet := mem_baseSet_trivializationAt F E (b z)
  -- In the extended chart at `z`, the fibre coordinate of `s` has the invertible derivative
  -- `Λ = e_{b z} ∘ D`, so it does not vanish near `extChartAt I z z` except there.
  let Λ : EM ≃L[𝕜] F := D.trans (e.continuousLinearEquivAt 𝕜 (b z) hze)
  have hA := (hasFDerivAt_comp_extChartAt_symm_sectionLinearization hb hze hs hz).congr_fderiv
    (g' := (Λ : EM →L[𝕜] F)) (ContinuousLinearMap.ext fun v ↦ by
      rw [← hD]
      exact (congrFun (e.coe_continuousLinearEquivAt_eq hze) (D v)).symm)
  have h1 := hA.eventually_ne (c := 0) ⟨_, Λ.antilipschitzWith⟩
  filter_upwards [(I.tendsto_extChartAt_nhdsNE z).eventually h1,
    nhdsWithin_le_nhds (extChartAt_source_mem_nhds (I := I) z),
    nhdsWithin_le_nhds (hb.eventually_mem_baseSet_trivializationAt F E)]
    with y hy hys hye hsy
  refine hy ?_
  -- The point is the base of a dependent pair; stating it lets `rw` move both occurrences.
  change (e ⟨b ((extChartAt I z).symm (extChartAt I z y)), s _⟩).2 = 0
  rw [(extChartAt I z).left_inv hys]
  by_contra h
  exact (e.snd_apply_ne_zero_iff 𝕜 (v := ⟨b y, s y⟩) hye).1 h hsy

/-- **A section whose zeros have invertible linearization has finitely many zeros**, on a
compact manifold with a boundaryless model `I`: let `s` be a continuous section along
`b : M → B` such that at each zero `z` its fibre coordinate in the trivialization at `b z` is
differentiable at `z` and its linearization is a linear isomorphism. Then the zero set of `s` is
finite. -/
theorem finite_setOfPred_eq_zero_of_coe_eq_sectionLinearization [CompactSpace M] {b : M → B}
    {s : ∀ y, E (b y)} (hs : Continuous fun y ↦ (⟨b y, s y⟩ : TotalSpace F E))
    (hsd : ∀ z, s z = 0 →
      MDifferentiableAt I 𝓘(𝕜, F) (fun y ↦ (trivializationAt F E (b z) ⟨b y, s y⟩).2) z)
    (hD : ∀ z, s z = 0 → ∃ D : TangentSpace I z ≃L[𝕜] E (b z),
      (D : TangentSpace I z →L[𝕜] E (b z)) = sectionLinearization (F := F) I b s z) :
    {x | s x = 0}.Finite := by
  have hb : Continuous b := (FiberBundle.continuous_proj F E).comp hs
  simpa using
    (VectorBundle.isClosed_setOfPred_eq_zero 𝕜 hs).finite_inter_of_forall_eventually_notMem
      isCompact_univ fun z ⟨hz, _⟩ ↦ by
        obtain ⟨D, hD⟩ := hD z hz
        exact eventually_ne_zero_of_coe_eq_sectionLinearization hb.continuousAt hz (hsd z hz) D hD

/-- **A section whose zeros have surjective linearization has finitely many zeros**, on a
compact manifold with a boundaryless model `I` on a finite-dimensional space `EM` of the same
dimension as the fibre `F`: let `s` be a continuous section along `b : M → B` such that at each
zero `z` its fibre coordinate in the trivialization at `b z` is differentiable at `z` and its
linearization is surjective. Then the zero set of `s` is finite. -/
theorem finite_setOfPred_eq_zero_of_surjective_sectionLinearization [CompactSpace M]
    [CompleteSpace 𝕜] [FiniteDimensional 𝕜 EM] [FiniteDimensional 𝕜 F]
    (hfin : Module.finrank 𝕜 EM = Module.finrank 𝕜 F) {b : M → B} {s : ∀ y, E (b y)}
    (hs : Continuous fun y ↦ (⟨b y, s y⟩ : TotalSpace F E))
    (hsd : ∀ z, s z = 0 →
      MDifferentiableAt I 𝓘(𝕜, F) (fun y ↦ (trivializationAt F E (b z) ⟨b y, s y⟩).2) z)
    (hreg : ∀ z, s z = 0 → Surjective (sectionLinearization (F := F) I b s z)) :
    {x | s x = 0}.Finite :=
  finite_setOfPred_eq_zero_of_coe_eq_sectionLinearization hs hsd fun z hz ↦
    exists_continuousLinearEquiv_eq_sectionLinearization_of_surjective hfin (hreg z hz)

omit [I.Boundaryless] in
/-- **Surjective linearizations persist near a zero, in a family.** Let `s` be a family of
sections along a continuous map `b : M → B` of a vector bundle with finite-dimensional fibre, over
a complete field, parametrized by a manifold `N`, whose fibre coordinate in the trivialization at
`b x` is jointly `C¹` at `(a, x)`. If `s a x = 0` and the linearization of `s a` at `x` is onto,
then for `(a', y)` near `(a, x)` with `s a' y = 0`, the linearization of `s a'` at `y` is onto. -/
theorem eventually_surjective_sectionLinearization_uncurry [CompleteSpace 𝕜] [IsManifold I 1 M]
    [FiniteDimensional 𝕜 F] {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN]
    [TopologicalSpace HN] {IN : ModelWithCorners 𝕜 EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] [IsManifold IN 1 N] {b : M → B} {s : N → ∀ y, E (b y)} {a : N} {x : M}
    (hb : Continuous b)
    (hs : ContMDiffAt (IN.prod I) 𝓘(𝕜, F) 1
      (fun q : N × M ↦ (trivializationAt F E (b x) ⟨b q.2, s q.1 q.2⟩).2) (a, x))
    (hx : s a x = 0) (hsurj : Surjective (sectionLinearization (F := F) I b (s a) x)) :
    ∀ᶠ q : N × M in 𝓝 (a, x), s q.1 q.2 = 0 →
      Surjective (sectionLinearization (F := F) I b (s q.1) q.2) := by
  set e := trivializationAt F E (b x)
  -- The fibre coordinate of each section of the family is differentiable near `(a, x)`.
  have hdiff : ∀ᶠ q : N × M in 𝓝 (a, x),
      MDifferentiableAt I 𝓘(𝕜, F) (fun y ↦ (e ⟨b y, s q.1 y⟩).2) q.2 := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hs] with q hq
    exact (hq.comp q.2 (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
  -- At a zero over the base set of `e`, the linearization is onto exactly when the differential
  -- of the fibre coordinate is.
  have hiff (q : N × M) (hq : b q.2 ∈ e.baseSet)
      (hqd : MDifferentiableAt I 𝓘(𝕜, F) (fun y ↦ (e ⟨b y, s q.1 y⟩).2) q.2)
      (hq0 : s q.1 q.2 = 0) :
      Surjective (sectionLinearization (F := F) I b (s q.1) q.2) ↔
        Surjective (mfderiv I 𝓘(𝕜, F) (fun y ↦ (e ⟨b y, s q.1 y⟩).2) q.2) := by
    rw [surjective_sectionLinearization_iff (e := e) hb.continuousAt hq hqd hq0, mvfderiv,
      ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, EquivLike.comp_surjective]
  filter_upwards [ContMDiffAt.eventually_surjective_mfderiv
      (F := fun a' y ↦ (e ⟨b y, s a' y⟩).2) hs le_rfl
      ((hiff (a, x) (mem_baseSet_trivializationAt F E (b x)) hdiff.self_of_nhds hx).1 hsurj),
    (hb.comp continuous_snd).continuousAt.eventually_mem_baseSet_trivializationAt F E, hdiff]
    with q hq hqb hqd hq0
  exact (hiff q hqb hqd hq0).2 hq

omit [I.Boundaryless] in
/-- **Surjective linearizations persist near a zero.** Let `s` be a section along a continuous map
`b : M → B` of a vector bundle with finite-dimensional fibre, over a complete field, whose fibre
coordinate in the trivialization at `b x` is `C¹` at `x`. If `s x = 0` and the linearization of
`s` at `x` is onto, then so is the linearization of `s` at every zero of `s` near `x`. -/
theorem eventually_surjective_sectionLinearization [CompleteSpace 𝕜] [IsManifold I 1 M]
    [FiniteDimensional 𝕜 F] {b : M → B} {s : ∀ y, E (b y)} {x : M} (hb : Continuous b)
    (hs : ContMDiffAt I 𝓘(𝕜, F) 1 (fun y ↦ (trivializationAt F E (b x) ⟨b y, s y⟩).2) x)
    (hx : s x = 0) (hsurj : Surjective (sectionLinearization (F := F) I b s x)) :
    ∀ᶠ y in 𝓝 x, s y = 0 → Surjective (sectionLinearization (F := F) I b s y) :=
  ((continuous_const.prodMk continuous_id).tendsto x).eventually
    (eventually_surjective_sectionLinearization_uncurry (IN := 𝓘(𝕜, 𝕜)) (s := fun (_ : 𝕜) ↦ s)
      (a := 0) hb (hs.comp (f := Prod.snd) (0, x) contMDiffAt_snd) hx hsurj)

end Derivative

section Pullback

variable {𝕜 EM HM M B F K : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM]
  {I : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace B]
  [∀ a, TopologicalSpace (E a)] [TopologicalSpace (TotalSpace F E)]
  [∀ a, AddCommGroup (E a)] [∀ a, Module 𝕜 (E a)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [FunLike K M B] [ContinuousMapClass K M B]

/-- **The linearization of a section of a pull-back.** For a continuous map `g : M → B` and any
section `s` of the pull-back `g *ᵖ E`, the linearization of `s` is that of the same family of
vectors read as a section of `E` along `g`. Unlike Tau Ceti's
`TauCeti.sectionLinearization_pullback`, the section need not be the pull-back of a section of
`E`, and no smoothness is assumed. -/
theorem sectionLinearization_id_pullback (g : K) (s : ∀ y, ((g : M → B) *ᵖ E) y) (y : M) :
    sectionLinearization (F := F) I _root_.id s y =
      sectionLinearization (F := F) I g (fun z ↦ (s z : E (g z))) y := by
  refine sectionLinearization_def.trans (Eq.trans ?_
    (sectionLinearization_def (F := F) (E := E) (b := g) (s := fun z ↦ (s z : E (g z)))).symm)
  ext v
  simp only [ContinuousLinearMap.comp_apply, trivializationAt,
    FiberBundle.pullback_trivializationAt', Trivialization.pullback_apply,
    Trivialization.pullback_symmL_apply, id_eq]
  -- Both sides use the trivialization at `g y`; they differ only in how the pull-back fibre and
  -- the fibre `E (g y)` are written, which agree by definition of the pull-back bundle.
  rfl

end Pullback

end TauCeti

namespace Bundle.Trivialization

section LinearizationChart

variable {𝕜 X M F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {I : ModelWithCorners 𝕜 X X} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace X M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : M → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {s : ∀ x, E x}

/-- **A section has derivative the identity in the chart given by its linearization**, for a
boundaryless model `I`. Let `z` be a zero of `s` whose fibre coordinate in a trivialization `e` is
differentiable at `z` with respect to `I`, and let `Λ : X ≃ F` agree with the linearization of
`s` at `z` read in `e`. Then in the chart `Λ ∘ I ∘ chartAt X z` the fibre coordinate of `s` has
derivative the identity at the image of `z`. -/
theorem hasFDerivAt_comp_extChartAt_transHomeomorph_symm_sectionLinearization_id
    (e : Trivialization F (π F E)) [MemTrivializationAtlas e] {z : M} (hze : z ∈ e.baseSet)
    (hz : s z = 0) (hg : MDifferentiableAt I 𝓘(𝕜, F) (fun y ↦ (e ⟨y, s y⟩).2) z)
    (Λ : X ≃L[𝕜] F)
    (hΛ : ∀ v, Λ v = e.continuousLinearMapAt 𝕜 z (sectionLinearization (F := F) I id s z v)) :
    HasFDerivAt (fun y ↦ (e (TotalSpace.mk' F
        (((chartAt X z).transHomeomorph (I.toHomeomorph.trans Λ.toHomeomorph)).symm y)
        (s (((chartAt X z).transHomeomorph (I.toHomeomorph.trans Λ.toHomeomorph)).symm y)))).2)
      (ContinuousLinearMap.id 𝕜 F)
      ((chartAt X z).transHomeomorph (I.toHomeomorph.trans Λ.toHomeomorph) z) := by
  set φ := (chartAt X z).transHomeomorph (I.toHomeomorph.trans Λ.toHomeomorph)
  -- The derivative in the extended chart at `z` is the linearization read in `e`, that is `Λ`,
  -- so precomposing with `Λ⁻¹` gives the identity.
  have h1 : Λ.symm (φ z) = extChartAt I z z := by simp [φ]
  have h := (hasFDerivAt_comp_extChartAt_symm_sectionLinearization (I := I) (b := id)
    continuousAt_id hze hg hz).congr_fderiv (g' := (Λ : X →L[𝕜] F))
    (ContinuousLinearMap.ext fun v ↦ (hΛ v).symm)
  rw [← h1] at h
  have hfun : (fun y ↦ (e (TotalSpace.mk' F (φ.symm y) (s (φ.symm y)))).2) =
      ((fun y ↦ (e ⟨id y, s y⟩).2) ∘ (extChartAt I z).symm) ∘ Λ.symm := by
    funext y
    have hy : φ.symm y = (extChartAt I z).symm (Λ.symm y) := by
      simp [φ, OpenPartialHomeomorph.transHomeomorph_symm_apply]
    -- The point is the base of a dependent pair, so `hy` is used by `rw`; what is left unfolds
    -- `Function.comp` and `id`.
    rw [hy]
    rfl
  rw [hfun, ← ContinuousLinearEquiv.coe_comp_coe_symm Λ]
  exact h.comp (φ z) Λ.symm.hasFDerivAt

end LinearizationChart

end Bundle.Trivialization

namespace SymplecticGeometry

variable {𝕜 V G X F' Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [TopologicalSpace G] {J : ModelWithCorners 𝕜 V G}
  [TopologicalSpace X] [ChartedSpace G X]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {E' : X → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ x, AddCommGroup (E' x)]
  [∀ x, Module 𝕜 (E' x)] [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E']
  [VectorBundle 𝕜 F' E'] [TopologicalSpace Y]
  {n : ℕ∞ω} [IsManifold J 1 X] [ContMDiffVectorBundle n F' E' J] {s : ∀ x, E' x}

/-- **The linearization of a section along its zeros is continuous.** For a `C^n` section `s`,
`1 ≤ n`, and a continuous map `g : Y → X` into the zero set of `s`, the map
`(y, v) ↦ (g y, L_{g y} v)` from the pull-back along `g` of the tangent bundle of `X` to the total
space of `E'` is continuous, where `L_x` is the linearization of `s` at `x`. -/
theorem continuous_sectionLinearization_pullback (hn : 1 ≤ n)
    (hs : ContMDiff J (J.prod 𝓘(𝕜, F')) n fun x ↦ TotalSpace.mk' F' x (s x))
    {g : Y → X} (hg : Continuous g) (hgs : ∀ y, s (g y) = 0) :
    Continuous fun p : TotalSpace V (g *ᵖ (TangentSpace J)) ↦
      TotalSpace.mk' F' (g p.proj)
        (sectionLinearization (F := F') J _root_.id s (g p.proj) p.snd) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  have hproj : Continuous fun p : TotalSpace V (g *ᵖ (TangentSpace J)) ↦ g p.proj :=
    hg.comp (Pullback.continuous_proj V (TangentSpace J) g)
  refine (FiberBundle.continuousAt_totalSpace F' _).2 ⟨hproj.continuousAt, ?_⟩
  set e := trivializationAt F' E' (g p₀.proj)
  -- In `e`, the fibre coordinate of `L_x v` is the derivative at `x` of the fibre coordinate `t`
  -- of `s`, a `C^n` function on the base set of `e`.
  set t : X → F' := fun x ↦ (e ⟨x, s x⟩).2
  have ht (x : X) (hx : x ∈ e.baseSet) : ContMDiffAt J 𝓘(𝕜, F') n t x :=
    ((e.contMDiffAt_iff (f := fun y ↦ TotalSpace.mk' F' y (s y)) (e.mem_source.2 hx)).1
      (hs x)).2
  have heq : (fun p : TotalSpace V (g *ᵖ (TangentSpace J)) ↦ (e (TotalSpace.mk' F'
      (g p.proj) (sectionLinearization (F := F') J _root_.id s (g p.proj) p.snd))).2) =ᶠ[𝓝 p₀]
      fun p ↦ mfderiv J 𝓘(𝕜, F') t (g p.proj) p.snd := by
    filter_upwards [hproj.continuousAt.eventually_mem_baseSet_trivializationAt F' E'] with p hp
    exact snd_trivialization_sectionLinearization_apply (b := _root_.id) continuousAt_id hp
      ((ht _ hp).mdifferentiableAt (zero_lt_one.trans_le hn).ne') (hgs _) p.snd
  exact (Pullback.continuousAt_mfderiv_apply g
    (ht _ (mem_baseSet_trivializationAt F' E' _)) hn).congr heq.symm

/-- **The linearization of a section along its zeros is smooth.** For a `C^m` section `s` of a
`C^m` vector bundle `E'` over `X` and a `C^k` map `g : Y → X` into the zero set of `s`, with
`k + 1 ≤ m`, the map `(y, v) ↦ (g y, L_{g y} v)` from the pull-back along `g` of the tangent
bundle of `X` to the total space of `E'` is `C^k`, where `L_x` is the linearization of `s` at
`x`. -/
theorem contMDiff_sectionLinearization_pullback {EY HY K : Type*} [NormedAddCommGroup EY]
    [NormedSpace 𝕜 EY] [TopologicalSpace HY] {IY : ModelWithCorners 𝕜 EY HY} [ChartedSpace HY Y]
    [FunLike K Y X] [ContinuousMapClass K Y X] {k m : ℕ∞ω} [ContMDiffVectorBundle m F' E' J]
    (hkm : k + 1 ≤ m) (hs : ContMDiff J (J.prod 𝓘(𝕜, F')) m fun x ↦ TotalSpace.mk' F' x (s x))
    (g : K) (hg : ContMDiff IY J k g) (hgs : ∀ y, s (g y) = 0) :
    ContMDiff (IY.prod 𝓘(𝕜, V)) (J.prod 𝓘(𝕜, F')) k
      fun p : TotalSpace V ((g : Y → X) *ᵖ (TangentSpace J)) ↦
        TotalSpace.mk' F' (g p.proj)
          (sectionLinearization (F := F') J _root_.id s (g p.proj) p.snd) := by
  have hm : m ≠ 0 := (lt_of_lt_of_le (by simp) hkm).ne'
  intro p₀
  have hproj : ContMDiff (IY.prod 𝓘(𝕜, V)) J k
      fun p : TotalSpace V ((g : Y → X) *ᵖ (TangentSpace J)) ↦ g p.proj :=
    hg.comp (contMDiff_proj _)
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨hproj p₀, ?_⟩
  set e := trivializationAt F' E' (g p₀.proj)
  -- In `e`, the fibre coordinate of `L_x v` is the derivative at `x` of the fibre coordinate `t`
  -- of `s`, a `C^m` function on the base set of `e`.
  set t : X → F' := fun x ↦ (e ⟨x, s x⟩).2
  have ht (x : X) (hx : x ∈ e.baseSet) : ContMDiffAt J 𝓘(𝕜, F') m t x :=
    ((e.contMDiffAt_iff (f := fun y ↦ TotalSpace.mk' F' y (s y)) (e.mem_source.2 hx)).1
      (hs x)).2
  have heq : (fun p : TotalSpace V ((g : Y → X) *ᵖ (TangentSpace J)) ↦ (e (TotalSpace.mk' F'
      (g p.proj) (sectionLinearization (F := F') J _root_.id s (g p.proj) p.snd))).2) =ᶠ[𝓝 p₀]
      fun p ↦ mfderiv J 𝓘(𝕜, F') t (g p.proj) p.snd := by
    filter_upwards [(hproj p₀).continuousAt.eventually_mem_baseSet_trivializationAt F' E']
      with p hp
    exact snd_trivialization_sectionLinearization_apply (b := _root_.id) continuousAt_id hp
      ((ht _ hp).mdifferentiableAt hm) (hgs _) p.snd
  exact (Pullback.contMDiffAt_mfderiv_apply g (hg p₀.proj)
    (ht _ (mem_baseSet_trivializationAt F' E' _)) hkm).congr_of_eventuallyEq heq

/-- **The linearization of a section along its zeros is smooth into the pull-back.** For a `C^m`
section `s` of a `C^m` vector bundle `E'` over `X` and a `C^k` map `g : Y → X` into the zero set
of `s`, with `k + 1 ≤ m`, the map `(y, v) ↦ (y, L_{g y} v)` from the pull-back along `g` of the
tangent bundle of `X` to the pull-back `g *ᵖ E'` is `C^k`, where `L_x` is the linearization of `s`
at `x`. -/
theorem contMDiff_sectionLinearization_pullbackBundle {EY HY K : Type*} [NormedAddCommGroup EY]
    [NormedSpace 𝕜 EY] [TopologicalSpace HY] {IY : ModelWithCorners 𝕜 EY HY} [ChartedSpace HY Y]
    [FunLike K Y X] [ContinuousMapClass K Y X] {k m : ℕ∞ω} [ContMDiffVectorBundle m F' E' J]
    (hkm : k + 1 ≤ m) (hs : ContMDiff J (J.prod 𝓘(𝕜, F')) m fun x ↦ TotalSpace.mk' F' x (s x))
    (g : K) (hg : ContMDiff IY J k g) (hgs : ∀ y, s (g y) = 0) :
    ContMDiff (IY.prod 𝓘(𝕜, V)) (IY.prod 𝓘(𝕜, F')) k
      fun p : TotalSpace V ((g : Y → X) *ᵖ (TangentSpace J)) ↦
        TotalSpace.mk' F' (E := (g : Y → X) *ᵖ E') p.proj
          (sectionLinearization (F := F') J _root_.id s (g p.proj) p.snd) :=
  (Pullback.contMDiff_iff g hg).2
    ⟨contMDiff_proj _, contMDiff_sectionLinearization_pullback hkm hs g hg hgs⟩

end SymplecticGeometry

namespace TauCeti

variable {𝕜 EM HM M B F₁ F₂ : Type*} {E₁ E₂ : B → Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace B]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [∀ a, TopologicalSpace (E₁ a)] [TopologicalSpace (TotalSpace F₁ E₁)]
  [∀ a, AddCommGroup (E₁ a)] [∀ a, Module 𝕜 (E₁ a)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [∀ a, TopologicalSpace (E₂ a)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ a, AddCommGroup (E₂ a)] [∀ a, Module 𝕜 (E₂ a)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {b : M → B} {s : ∀ y, E₁ (b y) × E₂ (b y)} {x : M}

/-- **The linearization of a section of a direct sum.** If the fibre coordinates of the two
components of a section `s` of `E₁ ×ᵇ E₂` along `b`, in the preferred trivializations at `b x`,
are differentiable at `x`, then the linearization of `s` at `x` is the pair of the linearizations
of its components. -/
theorem sectionLinearization_prod
    (h₁ : MDifferentiableAt IM 𝓘(𝕜, F₁)
      (fun y ↦ (trivializationAt F₁ E₁ (b x) ⟨b y, (s y).1⟩).2) x)
    (h₂ : MDifferentiableAt IM 𝓘(𝕜, F₂)
      (fun y ↦ (trivializationAt F₂ E₂ (b x) ⟨b y, (s y).2⟩).2) x) :
    sectionLinearization (F := F₁ × F₂) (E := E₁ ×ᵇ E₂) IM b s x =
      (sectionLinearization (F := F₁) IM b (fun y ↦ (s y).1) x).prod
        (sectionLinearization (F := F₂) IM b (fun y ↦ (s y).2) x) := by
  rw [sectionLinearization_def, sectionLinearization_def, sectionLinearization_def]
  -- The preferred trivialization of `E₁ ×ᵇ E₂` reads the two components in their own preferred
  -- trivializations; Mathlib states this only through the definition of
  -- `Bundle.Trivialization.prod`.
  have hcoord : (fun y ↦ (trivializationAt (F₁ × F₂) (E₁ ×ᵇ E₂) (b x) ⟨b y, s y⟩).2) =
      fun y ↦ ((trivializationAt F₁ E₁ (b x) ⟨b y, (s y).1⟩).2,
        (trivializationAt F₂ E₂ (b x) ⟨b y, (s y).2⟩).2) := rfl
  ext v <;>
  rw [ContinuousLinearMap.comp_apply, hcoord, h₁.mvfderiv_prodMk_apply h₂,
    Trivialization.symmL_apply _ (mem_baseSet_trivializationAt _ _ _),
    FiberBundle.trivializationAt_prod, Trivialization.prod_symm_apply' _ _
      ⟨mem_baseSet_trivializationAt _ _ _, mem_baseSet_trivializationAt _ _ _⟩,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,
    Trivialization.symmL_apply _ (mem_baseSet_trivializationAt _ _ _),
    Trivialization.symmL_apply _ (mem_baseSet_trivializationAt _ _ _)]

section TwoBases

variable {B' : Type*} [TopologicalSpace B'] {E₂ : B' → Type*}
  [∀ a, TopologicalSpace (E₂ a)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ a, AddCommGroup (E₂ a)] [∀ a, Module 𝕜 (E₂ a)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {b₁ : M → B} {b₂ : M → B'}

/-- **A section composed with a field of linear maps along two maps is differentiable at a
zero.** Let `b₁ : M → B` and `b₂ : M → B'` be continuous at `x`, let
`Φ y : E₁ (b₁ y) →L[𝕜] E₂ (b₂ y)` be a field of continuous linear maps that is continuous at `x`
when read in the preferred trivializations at `b₁ x` and `b₂ x`, and let `t` be a section of `E₁`
along `b₁` that vanishes at `x` and whose fibre coordinate in the preferred trivialization at
`b₁ x` is differentiable at `x`. Then the fibre coordinate of the section `y ↦ Φ y (t y)` of `E₂`
along `b₂` in the preferred trivialization at `b₂ x` is differentiable at `x`. -/
theorem mdifferentiableAt_trivializationAt_clm_apply_of_continuousAt_inCoordinates
    {Φ : ∀ y, E₁ (b₁ y) →L[𝕜] E₂ (b₂ y)} {t : ∀ y, E₁ (b₁ y)}
    (hb₁ : ContinuousAt b₁ x) (hb₂ : ContinuousAt b₂ x)
    (hΦ : ContinuousAt (fun y ↦ ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ (b₁ x) (b₁ y)
      (b₂ x) (b₂ y) (Φ y)) x)
    (ht : MDifferentiableAt IM 𝓘(𝕜, F₁)
      (fun y ↦ (trivializationAt F₁ E₁ (b₁ x) ⟨b₁ y, t y⟩).2) x)
    (hx : t x = 0) :
    MDifferentiableAt IM 𝓘(𝕜, F₂)
      (fun y ↦ (trivializationAt F₂ E₂ (b₂ x) ⟨b₂ y, Φ y (t y)⟩).2) x := by
  refine mdifferentiableAt_of_eventuallyEq_clm_apply
    (ContinuousLinearMap.eventuallyEq_inCoordinates_apply_trivializationAt hb₁ hb₂ Φ t) hΦ ht ?_
  exact ((trivializationAt F₁ E₁ (b₁ x)).snd_apply_eq_zero_iff 𝕜
    (mem_baseSet_trivializationAt _ _ _)).2 hx

/-- **The linearization of a section composed with a field of linear maps along two maps, at a
zero.** Let `b₁ : M → B` and `b₂ : M → B'` be continuous at `x`, let
`Φ y : E₁ (b₁ y) →L[𝕜] E₂ (b₂ y)` be a field of continuous linear maps that is continuous at `x`
when read in the preferred trivializations at `b₁ x` and `b₂ x`, and let `t` be a section of `E₁`
along `b₁` that vanishes at `x` and whose fibre coordinate in the preferred trivialization at
`b₁ x` is differentiable at `x`. Then the linearization at `x` of the section `y ↦ Φ y (t y)` of
`E₂` along `b₂` is `Φ x` composed with the linearization of `t` at `x`. -/
theorem sectionLinearization_clm_apply_of_continuousAt_inCoordinates
    {Φ : ∀ y, E₁ (b₁ y) →L[𝕜] E₂ (b₂ y)} {t : ∀ y, E₁ (b₁ y)}
    (hb₁ : ContinuousAt b₁ x) (hb₂ : ContinuousAt b₂ x)
    (hΦ : ContinuousAt (fun y ↦ ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ (b₁ x) (b₁ y)
      (b₂ x) (b₂ y) (Φ y)) x)
    (ht : MDifferentiableAt IM 𝓘(𝕜, F₁)
      (fun y ↦ (trivializationAt F₁ E₁ (b₁ x) ⟨b₁ y, t y⟩).2) x)
    (hx : t x = 0) :
    sectionLinearization (F := F₂) IM b₂ (fun y ↦ Φ y (t y)) x =
      (Φ x).comp (sectionLinearization (F := F₁) IM b₁ t x) := by
  have h₁ := mem_baseSet_trivializationAt F₁ E₁ (b₁ x)
  have h₂ := mem_baseSet_trivializationAt F₂ E₂ (b₂ x)
  have ht0 : (trivializationAt F₁ E₁ (b₁ x) ⟨b₁ x, t x⟩).2 = 0 :=
    ((trivializationAt F₁ E₁ (b₁ x)).snd_apply_eq_zero_iff 𝕜 h₁).2 hx
  rw [sectionLinearization_def, sectionLinearization_def,
    mvfderiv_eq_comp_of_eventuallyEq_clm_apply
      (ContinuousLinearMap.eventuallyEq_inCoordinates_apply_trivializationAt hb₁ hb₂ Φ t)
      hΦ ht ht0]
  ext v
  rw [ContinuousLinearMap.inCoordinates_eq h₁ h₂]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Trivialization.continuousLinearEquivAt_apply, Trivialization.continuousLinearEquivAt_symm_apply,
    Trivialization.symmL_apply _ h₁, Trivialization.symmL_apply _ h₂,
    Trivialization.symm_apply_apply_mk _ h₂]

end TwoBases

/-- **A section composed with a field of linear maps is differentiable at a zero.** Let
`Φ y : E₁ (b y) →L[𝕜] E₂ (b y)` be a field of continuous linear maps along `b`, continuous at `x`
as a section of the bundle of continuous linear maps from `E₁` to `E₂`, and let `t` be a section
of `E₁` along `b` that vanishes at `x` and whose fibre coordinate in the preferred trivialization
at `b x` is differentiable at `x`. Then the fibre coordinate of the section `y ↦ Φ y (t y)` of
`E₂` in the preferred trivialization at `b x` is differentiable at `x`. -/
theorem mdifferentiableAt_trivializationAt_clm_apply_of_eq_zero
    [∀ a, IsTopologicalAddGroup (E₂ a)] [∀ a, ContinuousSMul 𝕜 (E₂ a)]
    {Φ : ∀ y, E₁ (b y) →L[𝕜] E₂ (b y)} {t : ∀ y, E₁ (b y)}
    (hΦ : ContinuousAt (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun a ↦ E₁ a →L[𝕜] E₂ a) (b y) (Φ y)) x)
    (ht : MDifferentiableAt IM 𝓘(𝕜, F₁)
      (fun y ↦ (trivializationAt F₁ E₁ (b x) ⟨b y, t y⟩).2) x)
    (hx : t x = 0) :
    MDifferentiableAt IM 𝓘(𝕜, F₂)
      (fun y ↦ (trivializationAt F₂ E₂ (b x) ⟨b y, Φ y (t y)⟩).2) x := by
  have hΦ' := (continuousAt_hom_bundle (RingHom.id 𝕜) _).1 hΦ
  exact mdifferentiableAt_trivializationAt_clm_apply_of_continuousAt_inCoordinates hΦ'.1 hΦ'.1
    hΦ'.2 ht hx

/-- **The linearization of a section composed with a field of linear maps, at a zero.** Let
`Φ y : E₁ (b y) →L[𝕜] E₂ (b y)` be a field of continuous linear maps along `b`, continuous at `x`
as a section of the bundle of continuous linear maps from `E₁` to `E₂`, and let `t` be a section
of `E₁` along `b` that vanishes at `x` and whose fibre coordinate in the preferred trivialization
at `b x` is differentiable at `x`. Then the linearization at `x` of the section `y ↦ Φ y (t y)`
of `E₂` is `Φ x` composed with the linearization of `t` at `x`. -/
theorem sectionLinearization_clm_apply_of_eq_zero
    [∀ a, IsTopologicalAddGroup (E₂ a)] [∀ a, ContinuousSMul 𝕜 (E₂ a)]
    {Φ : ∀ y, E₁ (b y) →L[𝕜] E₂ (b y)} {t : ∀ y, E₁ (b y)}
    (hΦ : ContinuousAt (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun a ↦ E₁ a →L[𝕜] E₂ a) (b y) (Φ y)) x)
    (ht : MDifferentiableAt IM 𝓘(𝕜, F₁)
      (fun y ↦ (trivializationAt F₁ E₁ (b x) ⟨b y, t y⟩).2) x)
    (hx : t x = 0) :
    sectionLinearization (F := F₂) IM b (fun y ↦ Φ y (t y)) x =
      (Φ x).comp (sectionLinearization (F := F₁) IM b t x) := by
  have hΦ' := (continuousAt_hom_bundle (RingHom.id 𝕜) _).1 hΦ
  exact sectionLinearization_clm_apply_of_continuousAt_inCoordinates hΦ'.1 hΦ'.1 hΦ'.2 ht hx


section Extension

variable {𝕜 V G X F' V' G' Y EZ HZ Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [TopologicalSpace G] {J : ModelWithCorners 𝕜 V G}
  [TopologicalSpace X] [ChartedSpace G X]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {E' : X → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ x, AddCommGroup (E' x)]
  [∀ x, Module 𝕜 (E' x)] [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E']
  [VectorBundle 𝕜 F' E'] {s : ∀ x, E' x}
  [NormedAddCommGroup V'] [NormedSpace 𝕜 V']
  [TopologicalSpace G'] {I' : ModelWithCorners 𝕜 V' G'} [TopologicalSpace Y] [ChartedSpace G' Y]
  [NormedAddCommGroup EZ] [NormedSpace 𝕜 EZ] [TopologicalSpace HZ]
  {IZ : ModelWithCorners 𝕜 EZ HZ} [TopologicalSpace Z] [ChartedSpace HZ Z] {n n' : ℕ∞ω}

/-- **The linearization along an extension of an embedded manifold factors through the normal
space.** Let `ι` embed `Z` into `X`, and let `L` be a continuous linear map from the normal
space of `ι` at `z` to the fibre of `E'` at `ι z` that sends the normal class of each tangent
vector `v` at `ι z` to the linearization of `s` at `ι z` applied to `v`. Let `j` embed `Z`
into a manifold `Y`, and let `Φ : Y → X` satisfy `Φ ∘ j = ι` near `z`. Then the linearization
of `s` at `ι z` applied to `D Φ (j z) w`, carried to `ι z`, is the image under `L` of the
normal class of `w` along `j` under the normal map `TauCeti.SmoothEmbedding.normalMap` of the
square `Φ ∘ j = ι`. For the zero set of a transverse section, `L` can be
`SymplecticGeometry.normalSpaceEquivOfTransverseSection`, by
`SymplecticGeometry.normalSpaceEquivOfTransverseSection_normalClass`. -/
theorem sectionLinearization_tangentSpaceCast_mfderiv (hn : n ≠ 0) (hn' : n' ≠ 0)
    {ι : SmoothEmbedding IZ J n' Z X} {z : Z}
    {L : ι.isImmersion.NormalSpace z hn' →L[𝕜] E' (ι z)}
    (hL : ∀ v : TangentSpace J (ι z),
      L (ι.isImmersion.normalClass z hn' v) =
        sectionLinearization (F := F') J _root_.id s (ι z) v)
    {Φ : Y → X} (j : SmoothEmbedding IZ I' n Z Y) (hΦ : Φ ∘ j =ᶠ[𝓝 z] ι)
    (w : TangentSpace I' (j z)) :
    sectionLinearization (F := F') J _root_.id s (ι z)
        (tangentSpaceCast J (Φ (j z)) (ι z) (mfderiv I' J Φ (j z) w)) =
      L (j.normalMap ι (u := _root_.id) hn hn' hΦ (j.isImmersion.normalClass z hn w)) := by
  rw [SmoothEmbedding.normalMap_normalClass]
  exact (hL _).symm

end Extension

end TauCeti

end
