/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.Function
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Changing the function after the conjugation, with a marked regular level

Let `(ωE, XE, fE)` be a Weinstein structure, and let `θ` be the function, smooth on an open set
`R`, that `SymplecticGeometry.IsWeinsteinStructure.exists_isSteinStructureOn_conjugation`
(`Handle/SurroundConjugation.lean`) returns: `θ = fE` on `{fE < a'}` and near the critical points
of `θ` of low value, `θ ≥ a'` where `fE ≥ a'`, and the sublevel sets of `θ` in `R` are compact up
to some level. By `SymplecticGeometry.IsSteinConjugation.isGradientLikeAt`, `XE` is moreover
gradient-like for `θ` on `R`.

`SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_sublevel_of_isRegularValue`
changes `fE`, with the form and the field fixed, into a function `F 1` whose sublevel set `c₁` is
`{x ∈ R | θ x ≤ c₁}`, for levels `a < a' < c₁ < c₂ < c₄ < m`, where `m` is a regular value of
`fE` and `fE` has no critical point with value in `[a', m]` other than a point `p ∈ R` with
`θ p = fE p < c₁`.
Besides the conclusions of
`SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_function_eq_nhdsSet_sublevel`
(`Handle/Homotopy/Function.lean`), which it applies with these levels, it gives that `m` stays a
regular value of every function of the homotopy, that `F 1` has no critical value in `[c₁, m]`,
and that `F 1 p = fE p`. These conclusions are bundled in the predicate
`SymplecticGeometry.IsSublevelHomotopy` on the family of functions `F`.

The field is fixed and gradient-like for every function of the homotopy, so the critical points
of `F 1` are those of `fE` (`SymplecticGeometry.IsGradientLike.criticalPoints_eq`). Below `a'`
such a point lies in `{θ ≤ c₁}`, where `F 1 = θ = fE < c₁`; in `[a', m]` it is `p`, where again
`F 1 = θ`; above `m` its value is above `c₄`, so `F 1 = fE > m` there. The level `m` lies outside
`(a, c₄)`, so it stays regular.

This is the change of the function in the library's proof of Proposition 13.12 of
[CieliebakEliashberg2012], after the conjugation onto the Stein structure of the surrounding;
the change itself follows the proof of their Theorem 13.6.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Set Filter TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **A change of the function with a marked sublevel set and regular level.** Let
`(ωE, XE, fE)` be a structure on `M`, `R` an open set, `θ : M → ℝ`, `a`, `c₁`, `c₄` and `m`
levels and `p` a point. A family of functions `F : [0, 1] → M → ℝ` is such a change if
* `(ωE, XE, F t)` is a Weinstein homotopy, with the form and the field fixed, and `F 0 = fE`;
* every `F t` equals `fE` on `{fE ≤ a}`, is greater than `a` on `{fE > a}`, and equals `fE` at
  each critical point `x` of `fE` with `c₄ ≤ fE x` and off a compact set that does not depend
  on `t`;
* every regular value of `fE` outside `(a, c₄)` is a regular value of every `F t`, and so is the
  marked level `m`;
* `F 1 = θ` near `{x ∈ R | θ x ≤ c₁}`, and this set is the sublevel set `{F 1 ≤ c₁}`;
* no critical point of `F 1` has its value in `[c₁, m]`, and `F 1 p = fE p`. -/
structure IsSublevelHomotopy (ωE : SmoothTwoForm 𝓘(ℝ, E) M)
    (XE : (x : M) → TangentSpace 𝓘(ℝ, E) x) (fE : M → ℝ) (R : Opens M) (θ : M → ℝ)
    (a c₁ c₄ m : ℝ) (p : M) (F : unitInterval → M → ℝ) : Prop where
  isWeinsteinHomotopy : IsWeinsteinHomotopy (fun _ ↦ ωE) (fun _ ↦ XE) F
  apply_zero : F 0 = fE
  apply_of_le (t : unitInterval) (x : M) : fE x ≤ a → F t x = fE x
  lt_apply (t : unitInterval) (x : M) : a < fE x → a < F t x
  apply_of_mem_criticalPoints (t : unitInterval) (x : M) :
    x ∈ criticalPoints 𝓘(ℝ, E) fE → c₄ ≤ fE x → F t x = fE x
  exists_isCompact_eqOn_compl : ∃ C : Set M, IsCompact C ∧ ∀ t, EqOn (F t) fE Cᶜ
  isRegularValue (c : ℝ) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) fE c → c ∉ Ioo a c₄ →
    ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (F t) c
  isRegularValue_marked (t : unitInterval) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (F t) m
  apply_one_eventuallyEq : F 1 =ᶠ[𝓝ˢ {x | x ∈ R ∧ θ x ≤ c₁}] θ
  sublevel_apply_one : {x | F 1 x ≤ c₁} = {x | x ∈ R ∧ θ x ≤ c₁}
  apply_one_notMem_Icc (x : M) : x ∈ criticalPoints 𝓘(ℝ, E) (F 1) → F 1 x ∉ Icc c₁ m
  apply_one_apply_eq : F 1 p = fE p

omit [T2Space M] in
/-- Every function `F t` of a family with `IsSublevelHomotopy` has the critical points of `fE`,
since the field `XE` is gradient-like for all of them. -/
theorem IsSublevelHomotopy.criticalPoints_eq {ωE : SmoothTwoForm 𝓘(ℝ, E) M}
    {XE : (x : M) → TangentSpace 𝓘(ℝ, E) x} {fE : M → ℝ} {R : Opens M} {θ : M → ℝ}
    {a c₁ c₄ m : ℝ} {p : M} {F : unitInterval → M → ℝ}
    (h : IsSublevelHomotopy ωE XE fE R θ a c₁ c₄ m p F) (t : unitInterval) :
    criticalPoints 𝓘(ℝ, E) (F t) = criticalPoints 𝓘(ℝ, E) fE := by
  have h0 := h.isWeinsteinHomotopy.isWeinsteinStructure 0
  rw [h.apply_zero] at h0
  exact (h.isWeinsteinHomotopy.isWeinsteinStructure t).isGradientLike.criticalPoints_eq
    h0.isGradientLike

/-- **Changing the function after the conjugation, keeping a marked regular level.** Let
`(ωE, XE, fE)` be a Weinstein structure on a Hausdorff manifold, `R` an open set and `θ` a
function smooth on `R`, with `XE` gradient-like for `θ` on `R` near each point where `θ ≤ c₂`.
Let `a < a' < c₁ < c₂ < c₄ < m`, with `m` a regular value of `fE`, such that every `x` with
`fE x < a'` lies in `R` with `θ x = fE x`, `a' ≤ θ` wherever `a' ≤ fE` on `R`,
`{x ∈ R | θ x ≤ c₂}` is compact, and `θ = fE` near every critical point `y` of `θ` on `R` with
`θ y ≤ c₂`. Let `p ∈ R`, with `θ p = fE p < c₁`, be the only critical point of `fE` with value
in `[a', m]`, if there is one.

Then there is a family of functions `F` with `IsSublevelHomotopy ωE XE fE R θ a c₁ c₄ m p F`: a
Weinstein homotopy from `fE`, with the form and the field fixed, that changes `fE` only at
points of a compact set where `fE > a` and keeps `m` regular, and whose end `F 1` equals `θ` near
`{x ∈ R | θ x ≤ c₁}`, which is its sublevel set `c₁`, has no critical value in `[c₁, m]`, and
has `F 1 p = fE p`. -/
theorem IsWeinsteinStructure.exists_isWeinsteinHomotopy_sublevel_of_isRegularValue
    {ωE : SmoothTwoForm 𝓘(ℝ, E) M} {XE : (x : M) → TangentSpace 𝓘(ℝ, E) x} {fE : M → ℝ}
    (hE : IsWeinsteinStructure ωE XE fE) {R : Opens M} {θ : M → ℝ}
    (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (θ ∘ Subtype.val : R → ℝ)) {a a' c₁ c₂ c₄ m : ℝ}
    (hgrad : ∀ y : R, θ y ≤ c₂ → IsGradientLikeAt (θ ∘ Subtype.val) (fun y : R ↦ XE y) y)
    (haa' : a < a') (ha'c₁ : a' < c₁) (hc₁₂ : c₁ < c₂) (hc₂₄ : c₂ < c₄) (hc₄m : c₄ < m)
    (hm : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) fE m) (hlow : ∀ x, fE x < a' → x ∈ R ∧ θ x = fE x)
    (ha' : ∀ x ∈ R, a' ≤ fE x → a' ≤ θ x) (hK : IsCompact {x | x ∈ R ∧ θ x ≤ c₂})
    (hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) (θ ∘ Subtype.val : R → ℝ), θ y ≤ c₂ →
      θ =ᶠ[𝓝 (y : M)] fE)
    {p : M} (hpR : p ∈ R) (hθp : θ p = fE p) (hpc₁ : fE p < c₁)
    (hp : ∀ x ∈ criticalPoints 𝓘(ℝ, E) fE, fE x ∈ Icc a' m → x = p) :
    ∃ F : unitInterval → M → ℝ, IsSublevelHomotopy ωE XE fE R θ a c₁ c₄ m p F := by
  have : SigmaCompactSpace M := hE.isProperMap.sigmaCompactSpace
  -- `XE` is gradient-like for `θ`, seen on `M`, at the points of `R` where `θ ≤ c₂`.
  have hgradM (x : M) (hx : x ∈ R) (hxc : θ x ≤ c₂) : IsGradientLikeAt θ XE x :=
    (hgrad ⟨x, hx⟩ hxc).of_isLocalDiffeomorphAt (isLocalDiffeomorph_subtype_val _)
      (.of_forall fun _ ↦ rfl) (.of_forall fun y ↦ Manifold.mfderiv_subtype_val_apply y (XE y))
  obtain ⟨F, hF, hF0, hFa, hFa', hFc₄, hFC, hF1, hF1s, hFreg⟩ :=
    hE.exists_isWeinsteinHomotopy_function_eq_nhdsSet_sublevel R.isOpen
      (fun x hx ↦ (contMDiffAt_subtype_iff.1 (hθ ⟨x, hx⟩)).contMDiffWithinAt) hgradM
      haa' ha'c₁ hc₁₂ hc₂₄ hK (fun x hx ↦ (hlow x hx).1) (fun x hx ↦ (hlow x hx).2)
      (fun x hx hax ↦ (lt_or_ge (fE x) a').elim (fun h ↦ (hlow x h).2 ▸ hax)
        fun h ↦ haa'.trans_le (ha' x hx h))
      fun x hx hxc hxcrit ↦ hcrit ⟨x, hx⟩ (mem_criticalPoints_comp_subtypeVal.2 hxcrit) hxc
  have hmreg (t : unitInterval) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (F t) m :=
    hFreg m hm (fun h ↦ (not_lt.2 h.2.le) hc₄m) t
  -- On the sublevel set `{x ∈ R | θ x ≤ c₁}`, `F 1 = θ`.
  have hsub {x : M} (hx : x ∈ R) (hxc : θ x ≤ c₁) : F 1 x = θ x :=
    hF1.self_of_nhdsSet ⟨hx, hxc⟩
  have hFp : F 1 p = fE p := (hsub hpR (hθp.trans_le hpc₁.le)).trans hθp
  refine ⟨F,
    { isWeinsteinHomotopy := hF
      apply_zero := hF0
      apply_of_le := hFa
      lt_apply := hFa'
      apply_of_mem_criticalPoints := hFc₄
      exists_isCompact_eqOn_compl := hFC
      isRegularValue := hFreg
      isRegularValue_marked := hmreg
      apply_one_eventuallyEq := hF1
      sublevel_apply_one := hF1s
      apply_one_notMem_Icc := fun x hx ↦ ?_
      apply_one_apply_eq := hFp }⟩
  -- The field is fixed, so the critical points of `F 1` are those of `fE`.
  have hxE : x ∈ criticalPoints 𝓘(ℝ, E) fE :=
    ((hF.isWeinsteinStructure 1).isGradientLike.criticalPoints_eq hE.isGradientLike).subset hx
  rcases lt_or_ge (fE x) a' with hxa' | hxa'
  · -- Below `a'`, `F 1 = θ = fE < c₁`.
    obtain ⟨hxR, hθx⟩ := hlow x hxa'
    rw [hsub hxR (by linarith), hθx]
    exact fun h ↦ (not_lt.2 h.1) (by linarith)
  rcases le_or_gt (fE x) m with hxm | hxm
  · -- In `[a', m]`, the only critical point is `p`.
    rw [hp x hxE ⟨hxa', hxm⟩, hFp]
    exact fun h ↦ (not_lt.2 h.1) hpc₁
  · -- Above `m`, `F 1 = fE` at the critical points.
    rw [hFc₄ 1 x hxE (hc₄m.le.trans hxm.le)]
    exact fun h ↦ (not_lt.2 h.2) hxm

end SymplecticGeometry

end
