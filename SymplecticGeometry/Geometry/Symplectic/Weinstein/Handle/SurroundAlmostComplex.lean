/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.LocalPullback
import TauCeti.Geometry.Symplectic.Manifold.Opens

/-!
# An almost complex structure on the whole manifold after the conjugation

Let `(ωE, XE, fE)` be a Weinstein structure on `M`. Suppose that on an open set `R`, the
restrictions of `ωE`, `XE` and a function `θ` form a Stein structure for the pullback of a
structure `J'` along a local diffeomorphism `h : R → W` onto an open set `W`, and that
`{x ∈ R | θ x ≤ c}` is compact. This is what
`SymplecticGeometry.IsWeinsteinStructure.exists_isSteinStructureOn_conjugation`
(`Handle/SurroundConjugation.lean`) returns. Let `F` be a function equal to `θ` near that
sublevel set, such as the end function of
`SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_sublevel_of_isRegularValue`
(`Handle/SurroundFunction.lean`).

`SymplecticGeometry.IsWeinsteinStructure.exists_isSteinStructureOn_restrictOpen_localPullback`
gives a smooth almost complex structure `J₉` on all of `M`, compatible with `ωE`, and an open set
`O ⊆ R` around the sublevel set on which `(ωE, XE, F)` is a Stein structure for `J₉`. Where `h` is
the identity near a set `L` of the sublevel set and `J'` agrees there with a structure `J`, `J₉`
agrees with `J` near `L`.

The form `ωE` is compatible with the pulled back structure on `R`, by
`SymplecticGeometry.IsSteinStructureOn.compatible`. So
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible_restrictOpen_eq_of_isCompact`
(`Manifold/AlmostComplex/LocalPullback.lean`) gives `J₉` equal to it near the compact sublevel
set, and `SymplecticGeometry.IsSteinStructureOn.of_restrictOpen` reads the Stein structure of `R`
on `M` there. Near `L`, the pullback along `h` is the restriction of `J'`, by
`TauCeti.SmoothAlmostComplexStructure.localPullback_restrictOpen_toEndomorphism_of_eventuallyEq`.

This is the step of the library's proof of Proposition 13.12 of [CieliebakEliashberg2012] that
puts an almost complex structure on the whole manifold after the conjugation and the change of
the function.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Set Filter TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **An almost complex structure on the whole manifold, Stein near a compact sublevel set of the
conjugation.** Let `(ωE, XE, fE)` be a Weinstein structure on `M`, `h : R → W` a local
diffeomorphism between open sets of `M`, and `J'` a smooth almost complex structure on `M`, such
that the restrictions of `ωE`, `XE` and `θ` to `R` form a Stein structure for the pullback of
`J'|W` along `h`. Let `{x ∈ R | θ x ≤ c}` be compact, `F = θ` near it, and `L` a subset of it
near which `h` is the identity and `J'` agrees with a structure `J`.

Then there are a smooth almost complex structure `J₉` on `M` compatible with `ωE` and an open set
`O ⊆ R` containing `{x ∈ R | θ x ≤ c}` on which `(ωE, XE, F)` is a Stein structure for `J₉`, and
`J₉` agrees with `J` near `L`. -/
theorem IsWeinsteinStructure.exists_isSteinStructureOn_restrictOpen_localPullback
    {ωE : SmoothTwoForm 𝓘(ℝ, E) M} {XE : (x : M) → TangentSpace 𝓘(ℝ, E) x} {fE : M → ℝ}
    (hE : IsWeinsteinStructure ωE XE fE) {J J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    {R W : Opens M} {h : R → W} (hh : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h) {θ F : M → ℝ}
    (hS : IsSteinStructureOn (SmoothAlmostComplexStructure.localPullback hh (J'.restrictOpen W))
      (SmoothForm.mpullback (Subtype.val : R → M) contMDiff_subtypeVal ωE)
      (fun y : R ↦ XE y) (θ ∘ Subtype.val) ⊤)
    {c : ℝ} (hK : IsCompact {x | x ∈ R ∧ θ x ≤ c}) (hF : F =ᶠ[𝓝ˢ {x | x ∈ R ∧ θ x ≤ c}] θ)
    {L : Set M} (hL : L ⊆ {x | x ∈ R ∧ θ x ≤ c})
    (hLJ : ∀ᶠ x in 𝓝ˢ L, ∃ hx : x ∈ R, (h ⟨x, hx⟩ : M) = x ∧
      J'.toEndomorphism x = J.toEndomorphism x) :
    ∃ J₉ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M, ωE.Compatible J₉ ∧
      (∃ O : Opens M, O ≤ R ∧ {x | x ∈ R ∧ θ x ≤ c} ⊆ O ∧
        IsSteinStructureOn J₉ ωE XE F O) ∧
      ∀ᶠ x in 𝓝ˢ L, J₉.toEndomorphism x = J.toEndomorphism x := by
  have : SigmaCompactSpace M := hE.isProperMap.sigmaCompactSpace
  have hσ := hE.isSymplectic.isNondegenerate
  set K := SmoothAlmostComplexStructure.localPullback hh (J'.restrictOpen W)
  -- The sublevel set, as a compact subset of `R`.
  have himage : Subtype.val '' {y : R | θ y ≤ c} = {x | x ∈ R ∧ θ x ≤ c} := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨y.property, hy⟩, fun ⟨hx, hxc⟩ ↦ ⟨⟨x, hx⟩, hxc, rfl⟩⟩
  have hA : IsCompact {y : R | θ y ≤ c} := Subtype.isCompact_iff.2 (himage ▸ hK)
  -- `ωE` is compatible with `K` at every point of `R`.
  obtain ⟨J₉, hJ₉, B, hBo, hAB, hBR, hJB⟩ := hσ.exists_compatible_restrictOpen_eq_of_isCompact K hA
    (.of_forall fun y ↦ by
      have hc := hS.compatible (hσ.mpullback_subtype_val R) (mem_univ y)
      refine ⟨fun v w ↦ ?_, fun v hv ↦ ?_⟩
      · have := hc.invariant_apply v w
        simpa only [SmoothTwoForm.eval₂_mpullback_subtype_val,
          SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
          SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
          Manifold.tangentSpaceOpenEquiv_apply] using this
      · have := hc.associated_pos hv
        simpa only [SmoothTwoForm.eval₂_mpullback_subtype_val,
          SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
          SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
          Manifold.tangentSpaceOpenEquiv_apply] using this)
  rw [himage] at hAB
  obtain ⟨U, hUo, hSU, hFU⟩ := mem_nhdsSet_iff_exists.1 hF
  refine ⟨J₉, hJ₉, ⟨⟨B ∩ U, hBo.inter hUo⟩, fun x hx ↦ hBR hx.1, fun x hx ↦ ⟨hAB hx, hSU hx⟩,
    IsSteinStructureOn.of_restrictOpen (fun x hx ↦ hBR hx.1) hS (fun x hx ↦ hJB x hx.1)
      (fun x _ ↦ (SmoothForm.coe_mpullback_subtype_val_apply ωE x).symm) (fun _ _ ↦ rfl)
      fun x hx ↦ hFU hx.2⟩, ?_⟩
  -- Near `L`, `J₉` is `K`, which is the restriction of `J'` where `h` is the identity near the
  -- point.
  filter_upwards [hLJ.eventually_nhdsSet, hBo.mem_nhdsSet.2 (hL.trans hAB)] with x hx hxB
  obtain ⟨hxR, -, hJ'x⟩ := hx.self_of_nhds
  have hev : (fun y : R ↦ (h y : M)) =ᶠ[𝓝 ⟨x, hxR⟩] Subtype.val :=
    ((continuous_subtypeVal.tendsto ⟨x, hxR⟩).eventually hx).mono fun _ ⟨_, hz, _⟩ ↦ hz
  have hK' := (hJB ⟨x, hxR⟩ hxB).trans
    (SmoothAlmostComplexStructure.localPullback_restrictOpen_toEndomorphism_of_eventuallyEq hh J'
      hev)
  -- The tangent spaces of `R` at `⟨x, hxR⟩` and of `M` at `x` are both the model space.
  have hres (J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M)
      (w : TangentSpace 𝓘(ℝ, E) (⟨x, hxR⟩ : R)) : J₀.restrictOpen R ⟨x, hxR⟩ w = J₀ x w := by
    have h₀ := SmoothAlmostComplexStructure.restrictOpen_apply J₀ R ⟨x, hxR⟩ w
    rw [Manifold.tangentSpaceOpenEquiv_apply, Manifold.tangentSpaceOpenEquiv_symm_apply] at h₀
    exact h₀
  ext v
  exact (hres J₉ v).symm.trans
    ((DFunLike.congr_fun hK' v).trans ((hres J' v).trans (DFunLike.congr_fun hJ'x v)))

end SymplecticGeometry

end
