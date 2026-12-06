/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import SymplecticGeometry.Geometry.Manifold.ContMDiff.TimeExtension
import SymplecticGeometry.Geometry.Manifold.Flow.LevelCrossing
import SymplecticGeometry.Geometry.Manifold.Flow.LevelExtension
import SymplecticGeometry.Geometry.Manifold.VectorField.TimeExtension
import SymplecticGeometry.Geometry.Manifold.VectorField.VerticalFamily
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Flow.Parametric
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Extending a family of functions along the collar of an outward-pointing family of fields

Let `ρ` be a smooth function on a boundaryless manifold `M` whose sublevel `K = {ρ ≤ 0}` is
compact, and let `Z r`, for `r ∈ [0, 1]`, be a family of vector fields, jointly smooth on
`[0, 1] × U` for an open `U ⊇ K`, each pointing out of `K` along the level `{ρ = 0}`. Given a
jointly smooth family `f r` of functions, this file builds a jointly smooth family `g r` that
agrees with `f r` on `{ρ = 0}`, whose derivative along `Z r` has absolute value less than `1`
on `K`, and that vanishes for each `r` at which `f r` vanishes on `{ρ = 0}`
(`SymplecticGeometry.exists_contMDiffMap_family_eq_abs_mvfderiv_lt_one`).

The proof works on `ℝ × M`, so that the family becomes one field and one flow on a boundaryless
manifold. The family `Z` is extended over `ℝ` by Seeley's operator
(`SymplecticGeometry.timeExtendVectorField`), cut off outside a compact neighbourhood of `K` in
`M`, and turned into the vertical field `(t, x) ↦ (0, Z t x)` of Tau Ceti
(`TauCeti.verticalField`), which is complete since each slice is compactly supported. Its flow
keeps the time coordinate (`TauCeti.flowOf_verticalField`), so the sets `A × M` are invariant.
Outward pointing along `{ρ = 0}` is an open condition in the time, which by compactness of the
level holds for the times of an open set `A ⊇ [0, 1]`. The time extension of `f`, cut off in
the time inside `A`, is then extended off the level `{ρ ∘ snd = 0}` of `ℝ × M` inside
`A × M` by `TauCeti.exists_contMDiffMap_eq_abs_mvfderiv_lt_of_level`, with `ε = 1`, and `g` is its
restriction to the times of `[0, 1]`.

With `f = log μ`, the functions `w r = exp (-(g r))` are the positive factors by which the proof
of Corollary 18 of [Giroux2017] rescales a path of Liouville forms so that they agree along the
boundary of `K`.

## Main results

* `SymplecticGeometry.exists_contMDiffMap_family_eq_abs_mvfderiv_lt_one`: the extension.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017]
* R. T. Seeley, *Extension of $C^\infty$ functions defined in a half space*,
  Proc. Amer. Math. Soc. 15 (1964), 625–626.
-/

public section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- **Extending a family of functions along the collar of an outward-pointing family of
fields.** Let `ρ` be a smooth function on a boundaryless manifold `M` with compact sublevel
`K = ρ ⁻¹' Iic 0`, and let `Z r`, for `r ∈ unitInterval`, be vector fields on `M`, jointly smooth
on `unitInterval × U` for an open `U ⊇ K`, with `dρ (Z r) > 0` on the level `{ρ = 0}`. For every
jointly smooth family `f r` of functions on `M` there is a jointly smooth family `g r` of smooth
functions such that
* `g r = f r` on the level `{ρ = 0}`;
* `|dg r (Z r)| < 1` on `K`;
* `g r` vanishes for each `r` such that `f r` vanishes on the level `{ρ = 0}`. -/
theorem exists_contMDiffMap_family_eq_abs_mvfderiv_lt_one
    {ρ : C^∞⟮I, M; ℝ⟯} (hK : IsCompact (ρ ⁻¹' Iic 0))
    {Z : unitInterval → Π x : M, TangentSpace I x} {U : Set M} (hU : IsOpen U)
    (hKU : ρ ⁻¹' Iic 0 ⊆ U)
    (hZ : ContMDiffOn ((𝓡∂ 1).prod I) I.tangent ∞
      (fun q : unitInterval × M ↦ (⟨q.2, Z q.1 q.2⟩ : TangentBundle I M)) (univ ×ˢ U))
    (hout : ∀ r x, ρ x = 0 → 0 < mvfderiv I ρ x (Z r x))
    {f : unitInterval → M → ℝ} (hf : ContMDiff ((𝓡∂ 1).prod I) 𝓘(ℝ) ∞ (uncurry f)) :
    ∃ g : unitInterval → C^∞⟮I, M; ℝ⟯,
      ContMDiff ((𝓡∂ 1).prod I) 𝓘(ℝ) ∞ (fun p : unitInterval × M ↦ g p.1 p.2) ∧
      (∀ r x, ρ x = 0 → g r x = f r x) ∧
      (∀ r x, ρ x ≤ 0 → |mvfderiv I (g r) x (Z r x)| < 1) ∧
      ∀ r, (∀ x, ρ x = 0 → f r x = 0) → ∀ x, g r x = 0 := by
  have hρc : Continuous ρ := ρ.contMDiff.continuous
  have hL : IsCompact (ρ ⁻¹' {(0 : ℝ)}) :=
    hK.of_isClosed_subset (isClosed_singleton.preimage hρc)
      (preimage_mono (singleton_subset_iff.2 (mem_Iic.2 le_rfl)))
  -- A cutoff `ψ` on `M`, equal to `1` on `K`, with compact support in `U`.
  obtain ⟨ψ, hψ, hψ1, hψc, hψU, -⟩ := hK.exists_contMDiff_one_nhds_tsupport_subset I hU hKU
  have hψK (x : M) (hx : ρ x ≤ 0) : ψ x = 1 := hψ1.self_of_nhdsSet x hx
  -- The extended and cut-off family `Y`, and its vertical field `V` on `ℝ × M`.
  set Y : ℝ → Π x : M, TangentSpace I x := fun t x ↦ ψ x • timeExtendVectorField Z t x
  have hYK (r : unitInterval) (x : M) (hx : ρ x ≤ 0) : Y r x = Z r x := by
    simp only [Y, hψK x hx, one_smul, timeExtendVectorField_coe]
  set V := verticalField 𝓘(ℝ) Y
  have hV : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
      (fun z : ℝ × M ↦ (⟨z, V z⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M))) := by
    have hVeq : V = (ψ ∘ Prod.snd : ℝ × M → ℝ) • verticalField 𝓘(ℝ) (timeExtendVectorField Z) :=
      funext fun z ↦ by
        rw [Pi.smul_apply']
        exact verticalField_smul (ψ ∘ Prod.snd) (timeExtendVectorField Z) z
    rw [hVeq]
    have hZ' := hZ.timeExtendVectorField hU
    refine ContMDiffOn.smul_section_of_tsupport (u := univ ×ˢ U)
      (hψ.comp contMDiff_snd).contMDiffOn (isOpen_univ.prod hU)
      ((tsupport_comp_subset_preimage _ continuous_snd).trans fun z hz ↦ ⟨trivial, hψU hz⟩)
      fun z hz ↦ (contMDiffAt_verticalField
        (hZ'.contMDiffAt ((isOpen_univ.prod hU).mem_nhds hz))).contMDiffWithinAt
  have hY (t : ℝ) : CMDiff ∞ (fun y ↦ (⟨y, Y t y⟩ : TangentBundle I M)) :=
    (contMDiff_verticalField_iff.1 hV).comp (contMDiff_const.prodMk contMDiff_id)
  have hV1 := hV.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hcomplete : IsCompleteVectorField V :=
    isCompleteVectorField_verticalField fun t ↦
      isCompleteVectorField_of_isCompact_of_eq_zero_off ((hY t).of_le (by simp)) hψc
        fun x hx ↦ by simp [Y, image_eq_zero_of_notMem_tsupport hx]
  set Φ := globalFlow V hV1 hcomplete
  have hΦ : flowOf V = ⇑Φ := flowOf_eq_globalFlow hV1 hcomplete
  -- The flow keeps the time coordinate.
  have hΦfst (t : ℝ) (z : ℝ × M) : (Φ t z).1 = z.1 := by
    rw [← hΦ, flowOf_verticalField ((hY z.1).of_le (by simp))]
  have hinv (A : Set ℝ) : IsInvariant Φ (A ×ˢ univ) := fun t z hz ↦
    ⟨by simpa only [mem_preimage, hΦfst] using hz.1, trivial⟩
  -- The derivative of `ρ ∘ snd` along `V`, a continuous function on `ℝ × M`.
  set G : ℝ × M → ℝ := ρ ∘ Prod.snd
  have hG : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ G := ρ.contMDiff.comp contMDiff_snd
  have hGV (z : ℝ × M) : mvfderiv (𝓘(ℝ).prod I) G z (V z) = mvfderiv I ρ z.2 (Y z.1 z.2) :=
    mvfderiv_comp_snd_verticalField
  have hcont : Continuous fun z : ℝ × M ↦ mvfderiv (𝓘(ℝ).prod I) G z (V z) :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp
      ((hG.continuous_tangentMap (by simp)).comp hV.continuous))
  -- The open set `A ⊇ [0, 1]` of times at which `V` points out of `ℝ × K`.
  set A : Set ℝ := {t | ∀ x ∈ ρ ⁻¹' {(0 : ℝ)}, 0 < mvfderiv (𝓘(ℝ).prod I) G (t, x) (V (t, x))}
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun t ht ↦
    hL.eventually_forall_of_forall_eventually fun x hx ↦
      hcont.continuousAt.eventually (lt_mem_nhds (ht x hx))
  have hIA : Icc (0 : ℝ) 1 ⊆ A := fun t ht x hx ↦ by
    rw [hGV]
    lift t to unitInterval using ht
    rw [hYK t x (le_of_eq hx)]
    exact hout t x hx
  have hrI (r : unitInterval) : (r : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨unitInterval.nonneg r, unitInterval.le_one r⟩
  -- A cutoff `φ` in the time, equal to `1` on `[0, 1]`, with compact support in `A`, and the
  -- function `F` on `ℝ × M` to extend off the level.
  obtain ⟨φ, hφ, hφ1, hφc, hφA, -⟩ :=
    isCompact_Icc.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ) hA hIA
  have hφI (r : unitInterval) : φ r = 1 := hφ1.self_of_nhdsSet _ (hrI r)
  set F : ℝ × M → ℝ := fun z ↦ φ z.1 * timeExtend (uncurry f) z
  have hF : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ F := (hφ.comp contMDiff_fst).mul hf.timeExtend
  have hFI (r : unitInterval) (x : M) : F (r, x) = f r x := by
    simp only [F, hφI, one_mul, timeExtend_apply_coe, uncurry_apply_pair]
  have hFsupp : tsupport F ∩ G ⁻¹' {(0 : ℝ)} ⊆ tsupport φ ×ˢ (ρ ⁻¹' {(0 : ℝ)}) := fun z hz ↦
    ⟨tsupport_comp_subset_preimage φ continuous_fst (tsupport_mul_subset_left hz.1), hz.2⟩
  obtain ⟨g', hg'eq, hg'd, hg'S⟩ := exists_contMDiffMap_eq_abs_mvfderiv_lt_of_level hV hcomplete
    hΦ hG hF (hA.prod isOpen_univ) (hinv A) (fun z hz hz0 ↦ hz.1 z.2 hz0)
    ((hφc.prod hL).of_isClosed_subset ((isClosed_tsupport F).inter
      (isClosed_singleton.preimage hG.continuous)) hFsupp)
    (hFsupp.trans (prod_mono hφA (subset_univ _))) one_pos
  -- The family `g` is `g'` on the slices `{r} × M`.
  refine ⟨fun r ↦ ⟨fun x ↦ g' (r, x), g'.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)⟩,
    g'.contMDiff.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd),
    fun r x hx ↦ ?_, fun r x hx ↦ ?_, fun r hr ↦ ?_⟩
  · rw [ContMDiffMap.coeFn_mk, hg'eq ((r : ℝ), x) ⟨hIA (hrI r), trivial⟩ hx, hFI]
  · have h := mvfderiv_comp_apply (g := ⇑g') (f := Prod.mk (r : ℝ)) x
      (g'.contMDiff.mdifferentiableAt (by simp)) (mdifferentiable_const.prodMk
        mdifferentiable_id x) (Y r x)
    rw [mfderiv_prodMk_apply_verticalField] at h
    rw [ContMDiffMap.coeFn_mk, ← hYK r x hx]
    exact h ▸ hg'd _
  · intro x
    exact hg'S (({(r : ℝ)} : Set ℝ) ×ˢ (univ : Set M)) (hinv _) (fun z hz hz0 ↦ by
      obtain ⟨hz1, -⟩ := hz
      rw [mem_singleton_iff] at hz1
      rw [← Prod.mk.eta (p := z), hz1, hFI]
      exact hr z.2 hz0) (r, x) ⟨rfl, trivial⟩

end SymplecticGeometry

end
