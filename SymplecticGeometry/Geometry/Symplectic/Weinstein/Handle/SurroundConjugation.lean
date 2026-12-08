/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Conjugation
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Geometry.Symplectic.Manifold.Opens
import SymplecticGeometry.Geometry.Symplectic.Manifold.SymplecticMap
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Metrizable

/-!
# Conjugating a Weinstein structure onto a Stein structure that agrees with it near its stable sets

Let `E = (ωE, XE, fE)` be a Weinstein structure on `M`, and `(σS, XS, ψ')` a Stein structure for
an almost complex structure `J'` on an open set `W` of `M`, with `{x ∈ W | ψ' x ≤ c₀}` compact.
Suppose that the two structures agree over an open set `O ⊆ W`, that every critical point of `ψ'`
in `W` below `c₀` is a critical point of `fE` whose stable set for `E` lies in `O`, and that for a
level `a'` the sublevel `{fE < a'}` lies in `O` and is the sublevel `{ψ' < a'}` of `W`.

`SymplecticGeometry.IsWeinsteinStructure.exists_isSteinStructureOn_conjugation` gives an open set
`R` of `M`, a smooth open embedding `h : R → W`, which is a local diffeomorphism, and a function
`θ : M → ℝ` with `θ = ψ' ∘ h` on `R`, such that

* the restrictions of `ωE`, `XE` and `θ` to `R` form a Stein structure for the pullback of `J'`
  along `h`, and `h^* σS = ωE` and `dh (XE y) = XS (h y)` on `R`;
* `XE` is gradient-like for `θ` on `R`;
* `{fE < a'}` lies in `R`, where `h` is the identity and `θ = fE`;
* at each critical point `y` of `θ` on `R` with `θ y ≤ c₀`, `h y = y`, and `θ = fE` near `y`;
* `a' ≤ θ` wherever `a' ≤ fE` on `R`;
* for each `c ≤ c₀`, `{x ∈ R | θ x ≤ c}` is compact.

The map `h` comes from `SymplecticGeometry.IsWeinsteinStructure.exists_conjugation`, run with the
flow of a complete field equal to `XS` near `{ψ' ≤ c₀}`, which
`IsCompact.exists_isCompleteVectorField_eventuallyEq` gives. As `h` pulls the symplectic form
`σS` back to the restriction of `ωE`, which is nondegenerate, its differentials are injective, so
`h` is a local diffeomorphism (`SymplecticGeometry.IsSymplecticMap.isLocalDiffeomorphAt`), and the
Stein structure moves along it by `SymplecticGeometry.IsSteinStructureOn.pullback`. A point of
`{fE < a'}` stays there under the backward flow of `XE`, since `fE` decreases along it, so `h`
fixes it; a point `x ∈ R` with `θ x < a'` is sent by `h` into `{ψ' < a'} = {fE < a'}`, where `h`
is the identity, so `x = h x` by injectivity. A critical point `y` of `θ` with `θ y ≤ c₀` is a
zero of `XE`, so `h y` is a zero of `XS` with `ψ' (h y) ≤ c₀`, hence a critical point of `fE` in
`O`, which `h` fixes; again `y = h y`, and `h` is the identity near `y`, on the open set of points
whose backward orbit of length `T` stays in `O`.

This is the conjugation step of the library's proof of Proposition 13.12 of
[CieliebakEliashberg2012], applied after the relative surrounding of
`SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_eqOn_steinSurround`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

noncomputable section

open Set Filter Bundle TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **Conjugating a Weinstein structure onto a Stein structure that agrees with it near its stable
sets.** Let `(ωE, XE, fE)` be a Weinstein structure on `M`, with flow `φ`, and `(σS, XS, ψ')` a
Stein structure for `J'` on an open set `W`, with `{x ∈ W | ψ' x ≤ c₀}` compact. Let `O ⊆ W` be
open, with `σS = ωE`, `XS = XE` and `ψ' = fE` over `O`, such that each critical point `q` of `ψ'`
on `W` with `ψ' q ≤ c₀` is a critical point of `fE` with `φ.stableSet q ⊆ O`. Let `a'` be a level
with `{fE < a'} ⊆ O` and `{x ∈ W | ψ' x < a'} = W ∩ {fE < a'}`.

Then there are an open set `R` of `M`, a smooth local diffeomorphism `h : R → W` that is an open
embedding, and `θ : M → ℝ` with `θ y = ψ' (h y)` on `R`, such that
* the restrictions of `ωE`, `XE` and `θ` to `R` form a Stein structure for the pullback of
  `J'|W` along `h` (in particular `θ` is smooth on `R`), and `XE` is gradient-like for `θ` there;
* `h` pulls `σS` back to the restriction of `ωE`, and `dh (XE y) = XS (h y)` on `R`;
* each `x` with `fE x < a'` lies in `R`, with `h x = x` and `θ x = fE x`;
* each critical point `y` of `θ` on `R` with `θ y ≤ c₀` has `h y = y`, and `θ = fE` near `y`;
* `a' ≤ θ x` at each `x ∈ R` with `a' ≤ fE x`;
* for each `c ≤ c₀`, the set of `x ∈ R` with `θ x ≤ c` is compact. -/
theorem IsWeinsteinStructure.exists_isSteinStructureOn_conjugation
    {ωE : SmoothTwoForm 𝓘(ℝ, E) M} {XE : (x : M) → TangentSpace 𝓘(ℝ, E) x} {fE : M → ℝ}
    (hE : IsWeinsteinStructure ωE XE fE) {J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    {W : Opens M} {σS : SmoothTwoForm 𝓘(ℝ, E) W} {XS : (x : W) → TangentSpace 𝓘(ℝ, E) x}
    {ψ' : M → ℝ} (hS : IsSteinStructureOn (J'.restrictOpen W) σS XS (ψ' ∘ Subtype.val) ⊤)
    {c₀ : ℝ} (hK : IsCompact {x : W | ψ' x ≤ c₀}) {O : Set M} (hO : IsOpen O) (hOW : O ⊆ W)
    (hSE : ∀ x : W, (x : M) ∈ O → σS.val x = ωE.val x ∧ XS x = XE x ∧ ψ' x = fE x)
    (hcrit : ∀ q ∈ criticalPoints 𝓘(ℝ, E) (ψ' ∘ Subtype.val : W → ℝ) ∩ {x | ψ' x ≤ c₀},
      (q : M) ∈ criticalPoints 𝓘(ℝ, E) fE ∧ hE.flow.stableSet q ⊆ O)
    {a' : ℝ} (ha' : {x : W | ψ' x < a'} = Subtype.val ⁻¹' {x | fE x < a'})
    (ha'O : {x | fE x < a'} ⊆ O) :
    ∃ (R : Opens M) (h : R → W) (hh : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h) (θ : M → ℝ),
      Topology.IsOpenEmbedding h ∧ (∀ y : R, θ y = ψ' (h y)) ∧
      IsSteinStructureOn (SmoothAlmostComplexStructure.localPullback hh (J'.restrictOpen W))
        (SmoothForm.mpullback (Subtype.val : R → M) contMDiff_subtypeVal ωE)
        (fun y : R ↦ XE y) (θ ∘ Subtype.val) ⊤ ∧
      mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) h σS.val =
        mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : R → M) ωE.val ∧
      (∀ y : R, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h y (XE y) = XS (h y)) ∧
      (∀ y : R, IsGradientLikeAt (θ ∘ Subtype.val) (fun y : R ↦ XE y) y) ∧
      (∀ x, fE x < a' → ∃ hx : x ∈ R, (h ⟨x, hx⟩ : M) = x ∧ θ x = fE x) ∧
      (∀ y ∈ criticalPoints 𝓘(ℝ, E) (θ ∘ Subtype.val : R → ℝ), θ y ≤ c₀ →
        (h y : M) = y ∧ θ =ᶠ[𝓝 (y : M)] fE) ∧
      (∀ x ∈ R, a' ≤ fE x → a' ≤ θ x) ∧
      ∀ c ≤ c₀, IsCompact {x | x ∈ R ∧ θ x ≤ c} := by
  have : SigmaCompactSpace M := hE.isProperMap.sigmaCompactSpace
  have : SigmaCompactSpace W := TauCeti.Manifold.sigmaCompactSpace_opens 𝓘(ℝ, E) W
  -- A flow on `W` of a complete field equal to `XS` near the compact sublevel.
  obtain ⟨Y, hY, hYc, hYK, -⟩ := hK.exists_isCompleteVectorField_eventuallyEq le_rfl isOpen_univ
    (hS.contMDiff_tangent.of_le (by simp)).contMDiffOn (subset_univ _)
  obtain ⟨T₀, hT₀⟩ := hE.exists_conjugation hS.contMDiff_tangent hS.isLiouvilleVectorField
    (hS.contMDiff.mdifferentiable (by simp)) (fun x _ ↦ hS.isGradientLikeAt (mem_univ x)) hK hO
    (fun x hx ↦ (hSE x hx).1) (fun x hx ↦ (hSE x hx).2.1) hcrit
    (Φ := globalFlow Y hY hYc) (isMIntegralCurve_globalFlow hY hYc)
    (fun x hx ↦ (eventually_nhdsSet_iff_forall.1 hYK) x hx)
  set T := max T₀ 0
  have hT0 : 0 ≤ T := le_max_right _ _
  obtain ⟨R, h, hsm, hemb, hpull, hfield, hfix, -, hcpt⟩ := hT₀ T (le_max_left _ _)
  -- `h` pulls `σS` back to the nondegenerate restriction of `ωE`, so it is a local
  -- diffeomorphism.
  have hpullS : SmoothForm.mpullback h hsm σS =
      SmoothForm.mpullback (Subtype.val : R → M) contMDiff_subtypeVal ωE :=
    Subtype.ext (by simpa only [SmoothForm.coe_mpullback] using hpull)
  have hnd :
      SmoothTwoForm.IsNondegenerate
        (SmoothForm.mpullback (Subtype.val : R → M) contMDiff_subtypeVal ωE) :=
    SmoothTwoForm.isNondegenerate_mpullback_subtypeVal_iff.2 fun x _ ↦
      hE.isSymplectic.isNondegenerate.nondegenerate_bilinFormAt x
  have hh : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h := fun y ↦
    ((SmoothTwoForm.isSymplecticMap_iff_mpullback_eq hsm).2 hpullS).isLocalDiffeomorphAt hnd hsm
      rfl BoundarylessManifold.isInteriorPoint
  classical
  let θ : M → ℝ := fun x ↦ if hx : x ∈ R then ψ' (h ⟨x, hx⟩) else fE x
  have hθ (y : R) : θ y = ψ' (h y) := by simp [θ, y.property]
  -- The inverse differentials of `h` carry `XS` back to `XE`.
  have hXE (y : R) : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) h XS y = XE y := by
    rw [VectorField.mpullback_apply, ← hfield y,
      ← (hh y).mfderivToContinuousLinearEquiv_coe (by simp), ContinuousLinearMap.inverse_equiv]
    exact ((hh y).mfderivToContinuousLinearEquiv (by simp)).symm_apply_apply _
  have hSR := ((hS.pullback hh).mono (O' := ⊤) fun _ _ ↦ trivial).congr
    (σ' := SmoothForm.mpullback (Subtype.val : R → M) contMDiff_subtypeVal ωE)
    (X' := fun y : R ↦ XE y) (f' := θ ∘ Subtype.val) (fun _ _ ↦ rfl)
    (fun _ _ ↦ by rw [hpullS]) (fun y _ ↦ (hXE y).symm) (fun y _ ↦ hθ y)
  have : SigmaCompactSpace R := TauCeti.Manifold.sigmaCompactSpace_opens 𝓘(ℝ, E) R
  have hgrad (y : R) : IsGradientLikeAt (θ ∘ Subtype.val) (fun y : R ↦ XE y) y :=
    hSR.isGradientLikeAt (mem_univ y)
  -- The backward orbit of length `T` of a point of `{fE < a'}` stays there, so in `O ∩ W`.
  have hlow (x : M) (hx : fE x < a') : ∃ hx' : x ∈ R, (h ⟨x, hx'⟩ : M) = x :=
    hfix x fun s hs ↦ by
      -- `MapsTo` states the goal through the flow's underlying function.
      change hE.flow s x ∈ O ∩ W
      rw [uIcc_of_le (neg_nonpos.2 hT0)] at hs
      have hle := hE.monotone_comp_flow x hs.2
      simp only [Flow.map_zero_apply] at hle
      exact ⟨ha'O (hle.trans_lt hx), hOW (ha'O (hle.trans_lt hx))⟩
  -- A point of `R` whose image is fixed by `h` is that image, as `h` is injective.
  have hinj (y : R) (hz : ∃ hz : (h y : M) ∈ R, (h ⟨h y, hz⟩ : M) = h y) : (h y : M) = y := by
    obtain ⟨hz, hhz⟩ := hz
    exact congrArg Subtype.val (hemb.injective (Subtype.ext hhz : h ⟨h y, hz⟩ = h y))
  refine ⟨R, h, hh, θ, hemb, hθ, hSR, hpull, hfield, hgrad, fun x hx ↦ ?_, fun y hy hyc ↦ ?_,
    fun x hxR hx ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨hxR, hhx⟩ := hlow x hx
    refine ⟨hxR, hhx, ?_⟩
    rw [hθ ⟨x, hxR⟩, hhx]
    exact (hSE ⟨x, hOW (ha'O hx)⟩ (ha'O hx)).2.2
  · -- `y` is a zero of `XE`, so `h y` one of `XS`, a critical point of `ψ'` below `c₀`, which is a
    -- critical point of `fE` in `O`, fixed by the flow of `XE`.
    have hXy : XS (h y) = 0 := by rw [← hfield y, (hgrad y).eq_zero_iff.2 hy, map_zero]
    have hcy := hcrit (h y) ⟨(hS.isGradientLikeAt (mem_univ (h y))).eq_zero_iff.1 hXy,
      (hθ y).symm.trans_le hyc⟩
    have hyO : (h y : M) ∈ O := hcy.2 (hE.mem_stableSet_self hcy.1)
    have hhy : (h y : M) = y := hinj y (hfix _ fun s _ ↦ by
      -- As above, `MapsTo` states the goal through the underlying function.
      change hE.flow s (h y) ∈ O ∩ W
      rw [hE.flow_apply_of_mem_criticalPoints hcy.1]
      exact ⟨hyO, (h y).property⟩)
    refine ⟨hhy, ?_⟩
    -- Near `y`, the backward orbits of length `T` stay in the open set `O ∩ W`.
    have hnhds : ∀ᶠ z in 𝓝 (y : M), ∀ s ∈ uIcc (-T) 0, hE.flow s z ∈ O ∩ W :=
      isCompact_uIcc.eventually_forall_of_forall_eventually fun s _ ↦
        (hE.flow.continuous continuous_snd continuous_fst).continuousAt.preimage_mem_nhds
          ((hO.inter W.isOpen).mem_nhds (by
            simp only [hE.flow_apply_of_mem_criticalPoints (hhy ▸ hcy.1)]
            exact ⟨hhy ▸ hyO, hOW (hhy ▸ hyO)⟩))
    filter_upwards [hnhds] with z hz
    obtain ⟨hzR, hhz⟩ := hfix z hz
    have hzO : z ∈ O := by simpa using (hz 0 (by simp [hT0])).1
    rw [hθ ⟨z, hzR⟩, hhz]
    exact (hSE ⟨z, hOW hzO⟩ hzO).2.2
  · refine le_of_not_gt fun hlt ↦ ?_
    rw [hθ ⟨x, hxR⟩] at hlt
    have hmem : h ⟨x, hxR⟩ ∈ {x : W | ψ' x < a'} := by rwa [mem_ofPred_eq]
    rw [ha'] at hmem
    have hfx : fE x < a' := by
      have := hinj ⟨x, hxR⟩ (hlow _ hmem)
      simp only [mem_preimage, mem_ofPred_eq] at hmem
      rwa [this] at hmem
    exact (not_lt.2 hx) hfx
  · have hset : {x | x ∈ R ∧ θ x ≤ c} = Subtype.val '' {y : R | ψ' (h y) ≤ c} := by
      ext x
      constructor
      · rintro ⟨hxR, hx⟩
        exact ⟨⟨x, hxR⟩, by rwa [mem_ofPred_eq, ← hθ], rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.property, by rwa [hθ]⟩
    rw [hset]
    exact (hcpt c hc).1.image continuous_subtypeVal

end SymplecticGeometry

end
