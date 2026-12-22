/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Sections read through a local inverse, extended by zero

Let `h` be the local inverse of a local diffeomorphism `f` from a disjoint union `Σ i, D i` of
manifolds into a finite-dimensional normed space `E'`, and let `s z : T_z D →L T_{u z} M` be a
section along a map `u : (Σ i, D i) → M`. Reading `s` through `h` and through a trivialization
`Φ₀` of `TM` gives the map `w ↦ Φ₀ (u (h w)) ∘ s (h w) ∘ dh_w` on the source of `h`. This file
extends that map by zero off the source of `h`.

## Main results

* `IsLocalDiffeomorphAt.support_indicator_section_comp_localInverse_subset`: if `s` vanishes off
  `K`, the extended map vanishes off `f '' K`.
* `IsLocalDiffeomorphAt.contDiff_indicator_section_comp_localInverse`: if moreover `s` is smooth,
  `K` is compact, lies in the target of `h`, and is sent by `u` into the base set of `Φ₀`, the
  extended map is smooth on all of `E'`.

Smoothness on the source of `h` comes from the library's
`ContMDiffOn.contDiffOn_continuousLinearMapAt_comp_section_comp_mfderiv`, and smoothness across
the edge of the source from Tau Ceti's extension by zero
`ContDiffOn.contDiff_indicator_of_isClosed`. That `f '' K` is compact comes from Tau Ceti's
`IsLocalDiffeomorphAt.eqOn_localInverse_symm`.
-/

public section

open Set Bundle
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] {EC HC : Type*} [NormedAddCommGroup EC] [NormedSpace 𝕜 EC]
  [TopologicalSpace HC] {J : ModelWithCorners 𝕜 EC HC} {κ : Type*} {D : κ → Type*}
  [∀ i, TopologicalSpace (D i)] [∀ i, ChartedSpace HC (D i)]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {m n : WithTop ℕ∞} {f : (Σ i, D i) → E'} {x : Σ i, D i} {u : (Σ i, D i) → M} {K : Set (Σ i, D i)}

/-- Let `h` be the local inverse of a local diffeomorphism `f` from `Σ i, D i` to a normed space
`E'`, and `s` a section along `u : (Σ i, D i) → M` that vanishes off `K`. The map
`w ↦ Φ₀ (u (h w)) ∘ s (h w) ∘ dh_w`, extended by zero off the source of `h`, vanishes off
`f '' K`. -/
theorem IsLocalDiffeomorphAt.support_indicator_section_comp_localInverse_subset
    (hf : IsLocalDiffeomorphAt J 𝓘(𝕜, E') n f x)
    (s : ∀ z : Σ i, D i, TangentSpace J z →L[𝕜] TangentSpace I (u z))
    (Φ₀ : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas Φ₀]
    (hsK : ∀ z ∉ K, s z = 0) :
    Function.support (hf.localInverse.source.indicator fun w ↦
      (Φ₀.continuousLinearMapAt 𝕜 (u (hf.localInverse w)) ∘L s (hf.localInverse w) ∘L
        mfderiv 𝓘(𝕜, E') J hf.localInverse w : E' →L[𝕜] E)) ⊆ f '' K := by
  intro w hw
  rw [Function.mem_support, indicator_apply_ne_zero] at hw
  obtain ⟨hws, hw⟩ := hw
  refine ⟨hf.localInverse w, by_contra fun hK ↦ hw ?_, hf.localInverse_right_inv hws⟩
  dsimp only
  rw [hsK _ hK]
  -- The composite is typed through `TangentSpace`, which `rw` with `zero_comp` does not see
  -- through, so the two lemmas are applied by `exact`.
  exact (congrArg (_ ∘L ·) (ContinuousLinearMap.zero_comp _)).trans
    (ContinuousLinearMap.comp_zero _)

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E'] [∀ i, IsManifold J 1 (D i)]
  [IsManifold I (m + 1) M]

/-- **A section read through a local inverse, extended by zero, is smooth.** Let `h` be the local
inverse of a `Cⁿ` local diffeomorphism `f` from `Σ i, D i` to a finite-dimensional normed space
`E'`, and `s z : T_z D →L T_{u z} M` a section along `u : (Σ i, D i) → M` whose map of total
spaces on each component is `C^m`, with `m + 1 ≤ n`. Let `Φ₀` be a trivialization in the atlas
of `TM`, and suppose that `s` vanishes off a compact set `K` contained in the target of `h` and
sent by `u` into the base set of `Φ₀`. Then the map `w ↦ Φ₀ (u (h w)) ∘ s (h w) ∘ dh_w`, extended
by zero off the source of `h`, is `C^m` on all of `E'`. It vanishes off `f '' K`
(`IsLocalDiffeomorphAt.support_indicator_section_comp_localInverse_subset`). -/
theorem IsLocalDiffeomorphAt.contDiff_indicator_section_comp_localInverse
    (hf : IsLocalDiffeomorphAt J 𝓘(𝕜, E') n f x) (hmn : m + 1 ≤ n)
    (s : ∀ z : Σ i, D i, TangentSpace J z →L[𝕜] TangentSpace I (u z))
    (hs : ∀ i, ContMDiff J.tangent I.tangent m fun p : TangentBundle J (D i) ↦
      (⟨u ⟨i, p.proj⟩, s ⟨i, p.proj⟩ p.snd⟩ : TangentBundle I M))
    (Φ₀ : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas Φ₀]
    (hK : IsCompact K) (hKh : K ⊆ hf.localInverse.target) (hKu : K ⊆ u ⁻¹' Φ₀.baseSet)
    (hsK : ∀ z ∉ K, s z = 0) :
    ContDiff 𝕜 m (hf.localInverse.source.indicator fun w ↦
      (Φ₀.continuousLinearMapAt 𝕜 (u (hf.localInverse w)) ∘L s (hf.localInverse w) ∘L
        mfderiv 𝓘(𝕜, E') J hf.localInverse w : E' →L[𝕜] E)) := by
  set h := hf.localInverse
  set F := fun w ↦ (Φ₀.continuousLinearMapAt 𝕜 (u (h w)) ∘L s (h w) ∘L
    mfderiv 𝓘(𝕜, E') J h w : E' →L[𝕜] E)
  -- `u` is continuous: on each component it is the projection of the image of the zero section.
  have hu : Continuous u := continuous_sigma fun i ↦
    (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp
      ((hs i).continuous.comp
        (Trivialization.continuous_zeroSection 𝕜 (F := EC) (E := TangentSpace J)))
  set U := h.source ∩ {w | u (h w) ∈ Φ₀.baseSet}
  have hU : IsOpen U :=
    (hu.comp_continuousOn h.contMDiffOn.continuousOn).isOpen_inter_preimage h.open_source
      Φ₀.open_baseSet
  -- `f '' K` is compact, as the image of `K` under the inverse of `h`, which agrees with `f`.
  have hfK : f '' K = h.symm '' K := (hf.eqOn_localInverse_symm.mono hKh).image_eq
  have hC : IsClosed (f '' K) := by
    rw [hfK]
    exact (hK.image_of_continuousOn (h.symm.contMDiffOn.continuousOn.mono hKh)).isClosed
  have hCU : f '' K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    have hzs : f z ∈ h.source := by
      rw [hf.eqOn_localInverse_symm (hKh hz)]
      exact h.map_target (hKh hz)
    refine ⟨hzs, ?_⟩
    rw [mem_ofPred_eq, hf.localInverse_left_inv (hKh hz)]
    exact hKu hz
  have hFU : U ∩ Function.support F ⊆ f '' K := fun w hw ↦
    hf.support_indicator_section_comp_localInverse_subset s Φ₀ hsK
      (by rw [Function.mem_support, indicator_of_mem hw.1.1]; exact hw.2)
  have heq : h.source.indicator F = U.indicator F := by
    funext w
    by_cases hw : w ∈ U
    · rw [indicator_of_mem hw, indicator_of_mem hw.1]
    · rw [indicator_of_notMem hw, indicator_apply_eq_zero]
      -- A nonzero value at a point of the source lies in `f '' K ⊆ U`, by the support lemma.
      exact fun hws ↦ Function.notMem_support.1 fun hF ↦ hw (hCU
        (hf.support_indicator_section_comp_localInverse_subset s Φ₀ hsK
          (by rwa [Function.mem_support, indicator_of_mem hws])))
  rw [heq]
  exact (h.contMDiffOn.contDiffOn_continuousLinearMapAt_comp_section_comp_mfderiv hmn
    h.open_source s hs Φ₀).contDiff_indicator_of_isClosed hU hC hCU hFU

end
