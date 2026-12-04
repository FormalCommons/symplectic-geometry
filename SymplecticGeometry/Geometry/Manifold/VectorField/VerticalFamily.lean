/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.Flow.Parametric
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import SymplecticGeometry.Geometry.Manifold.VectorField.ModelChart
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorField.Normalized

/-!
# A smooth family of unit-speed fields for a family of functions

Let `G : ℝ × M → ℝ` be smooth, and let `L ⊆ ℝ × M` be a compact set at whose points `(t, x)` the
slice `G t = G (t, ·)` has a nonzero differential. This file builds a time-dependent vector field
`W` on `M`, jointly smooth in `(t, x)` and vanishing off a compact subset of any prescribed open
neighbourhood `O` of `L`, along which every slice grows at unit speed near `L`:
`d(G t)(W t) = 1` on an open neighbourhood of `L`
(`SymplecticGeometry.exists_timeDependentVectorField_mvfderiv_eq_one`).

The construction adapts the proof of Tau Ceti's `TauCeti.exists_vectorField_mvfderiv_eq_neg_one`
to the parametric setting, working on `ℝ × M` with vertical fields `(0, Y)`. At each point
`(t, x)` of `L`, the library's `TauCeti.exists_vectorField_mvfderiv_eq_neg_one_of_boundaryless`,
applied to the slice `G t`, gives a field `Y` on `M` along which `G t` decreases at unit speed
near `x`; along its vertical field `G` then decreases near `(t, x)`. A finite partition of unity on
`L` (`IsCompact.exists_finset_contMDiff_sum_eq_one`), subordinate to these neighbourhoods inside
`O`, glues the vertical fields into one along which `G` decreases on `L`
(`SymplecticGeometry.exists_verticalField_mvfderiv_lt_zero`). Tau Ceti's
`TauCeti.exists_vectorField_eq_inv_smul_of_mvfderiv_lt_zero` then normalizes it. The normalized
field is a multiple of a vertical field, so it is vertical, and the opposite of its component
along `M` is `W`.

Some facts about Tau Ceti's vertical fields support this: a family is jointly smooth exactly when
its vertical field is smooth (`TauCeti.contMDiff_verticalField_iff`); under
`TauCeti.Manifold.tangentSpaceProdEquiv` the vertical field is the pair `(0, v a x)`
(`TauCeti.tangentSpaceProdEquiv_verticalField`); and taking vertical fields commutes with scaling
by a function on `N × M`, with negation and with finite sums (`TauCeti.verticalField_smul`,
`TauCeti.verticalField_neg`, `TauCeti.verticalField_sum`).

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.1.
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N]
  [ChartedSpace G N]

/-- **A family is smooth exactly when its vertical field is.** The vertical field
`(a, x) ↦ (0, v a x)` on `N × M` is `C^n` if and only if the family `v` is jointly `C^n`. -/
theorem contMDiff_verticalField_iff [IsManifold J 1 N] [IsManifold I 1 M] {n : ℕ∞ω}
    {v : N → (x : M) → TangentSpace I x} :
    ContMDiff (J.prod I) (J.prod I).tangent n
        (fun z : N × M ↦ (⟨z, verticalField J v z⟩ : TangentBundle (J.prod I) (N × M))) ↔
      ContMDiff (J.prod I) I.tangent n
        (fun z : N × M ↦ (⟨z.2, v z.1 z.2⟩ : TangentBundle I M)) :=
  ⟨fun h ↦ (contMDiff_snd.comp (contMDiff_equivTangentBundleProd.comp h)).congr fun z ↦ by
    simp [equivTangentBundleProd_apply], contMDiff_verticalField⟩

/-- Under the identification of the tangent space of `N × M` with the product of the tangent
spaces, the vertical field at `(a, x)` is the pair `(0, v a x)`. -/
theorem tangentSpaceProdEquiv_verticalField (v : N → (x : M) → TangentSpace I x) (z : N × M) :
    Manifold.tangentSpaceProdEquiv z (verticalField J v z) = (0, v z.1 z.2) :=
  (Manifold.tangentSpaceProdEquiv_apply z _).trans (verticalField_apply v z)

/-- The vertical field of a family scaled by a function on `N × M` is the scaled vertical field. -/
@[simp]
theorem verticalField_smul (f : N × M → ℝ) (v : N → (x : M) → TangentSpace I x) (z : N × M) :
    verticalField J (fun a x ↦ f (a, x) • v a x) z = f z • verticalField J v z := by
  apply (Manifold.tangentSpaceProdEquiv z).injective
  rw [map_smul, tangentSpaceProdEquiv_verticalField, tangentSpaceProdEquiv_verticalField,
    Prod.smul_mk, smul_zero]

/-- The vertical field of the negated family is the negated vertical field. -/
@[simp]
theorem verticalField_neg (v : N → (x : M) → TangentSpace I x) (z : N × M) :
    verticalField J (fun a x ↦ -v a x) z = -verticalField J v z := by
  apply (Manifold.tangentSpaceProdEquiv z).injective
  rw [map_neg, tangentSpaceProdEquiv_verticalField, tangentSpaceProdEquiv_verticalField,
    Prod.neg_mk, neg_zero]

/-- The vertical field of a finite sum of families is the sum of their vertical fields. -/
@[simp]
theorem verticalField_sum {ι : Type*} (s : Finset ι) (v : ι → N → (x : M) → TangentSpace I x)
    (z : N × M) :
    verticalField J (fun a x ↦ ∑ i ∈ s, v i a x) z = ∑ i ∈ s, verticalField J (v i) z := by
  apply (Manifold.tangentSpaceProdEquiv z).injective
  rw [map_sum, tangentSpaceProdEquiv_verticalField]
  simp only [tangentSpaceProdEquiv_verticalField]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

end TauCeti

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [I.Boundaryless]
  [IsManifold I ∞ M]

/-- **A smooth family of slice-decreasing fields near a compact set of regular slices.** Let
`G : ℝ × M → ℝ` be smooth, `L ⊆ ℝ × M` compact and contained in an open set `O`, and suppose that
the slice `G (t, ·)` has a nonzero differential at `x` for every `(t, x) ∈ L`. Then there is a
time-dependent vector field `Y` on `M`, jointly smooth in `(t, x)` and vanishing outside a compact
subset of `O`, such that `G` decreases along the vertical field `(t, x) ↦ (0, Y t x)` at every
point of `L`. -/
theorem exists_verticalField_mvfderiv_lt_zero
    {G : ℝ × M → ℝ} (hG : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ G)
    {L : Set (ℝ × M)} (hL : IsCompact L) {O : Set (ℝ × M)} (hO : IsOpen O) (hLO : L ⊆ O)
    (hreg : ∀ p ∈ L, mfderiv I 𝓘(ℝ) (fun y ↦ G (p.1, y)) p.2 ≠ 0) :
    ∃ Y : ℝ → (x : M) → TangentSpace I x,
      ContMDiff (𝓘(ℝ).prod I) I.tangent ∞
        (fun p : ℝ × M ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M)) ∧
      (∀ p ∈ L, mvfderiv (𝓘(ℝ).prod I) G p (TauCeti.verticalField 𝓘(ℝ) Y p) < 0) ∧
      ∃ C ⊆ O, IsCompact C ∧ ∀ p ∉ C, Y p.1 p.2 = 0 := by
  classical
  -- At each point `p` of `L`, a field `Y p` on `M` along which the slice decreases at unit speed
  -- near `p.2`.
  have hY : ∀ p : L, ∃ Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)) ∧
        mvfderiv I (fun y ↦ G (p.val.1, y)) p.val.2 (Y p.val.2) = -1 := fun p ↦ by
    obtain ⟨Y, hYs, -, ⟨U, -, hpU, hYU⟩, -⟩ :=
      TauCeti.exists_vectorField_mvfderiv_eq_neg_one_of_boundaryless
        (hG.comp (contMDiff_const.prodMk contMDiff_id)) isCompact_singleton
        (by rintro x rfl; exact hreg p.val p.property)
    exact ⟨Y, hYs, hYU _ (hpU rfl)⟩
  choose Y hYs hY1 using hY
  -- The vertical fields of the `Y p`, and the derivatives of `G` along them.
  set V : L → (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod I) q :=
    fun p ↦ TauCeti.verticalField 𝓘(ℝ) (fun _ ↦ Y p) with hV
  have hVs (p : L) : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
      (fun q ↦ (⟨q, V p q⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M))) :=
    TauCeti.contMDiff_verticalField ((hYs p).comp contMDiff_snd)
  have hcont (p : L) : Continuous fun q ↦ mvfderiv (𝓘(ℝ).prod I) G q (V p q) :=
    ((hG.contMDiff_mvfderiv_apply (by simp)).comp (hVs p)).continuous
  -- Near each point `p` of `L`, inside `O`, `G` decreases along `V p`.
  set U : L → Set (ℝ × M) := fun p ↦ O ∩ {q | mvfderiv (𝓘(ℝ).prod I) G q (V p q) < 0}
  have hUo (p : L) : IsOpen (U p) := hO.inter (isOpen_lt (hcont p) continuous_const)
  have hpU (p : L) : p.val ∈ U p := by
    refine ⟨hLO p.property, ?_⟩
    rw [mem_ofPred_eq,
      ((hG p.val).mdifferentiableAt (by simp)).mvfderiv_prod_eq_apply_of_fst_eq_zero
        (TauCeti.verticalField_fst _ _), TauCeti.verticalField_snd, hY1]
    norm_num
  obtain ⟨s, ρ, hρU, hρc, hρ0, -, hρ1⟩ :=
    hL.exists_finset_contMDiff_sum_eq_one (𝓘(ℝ).prod I) (n := (∞ : ℕ∞ω)) le_rfl hUo
      fun q hq ↦ ⟨⟨q, hq⟩, hpU ⟨q, hq⟩⟩
  -- The glued family, whose vertical field is the sum of the `ρ p • V p`.
  have hZ (q : ℝ × M) : TauCeti.verticalField 𝓘(ℝ) (fun t x ↦ ∑ p ∈ s, ρ p (t, x) • Y p x) q =
      ∑ p ∈ s, ρ p q • V p q := by
    simp only [hV, TauCeti.verticalField_sum s (fun p t x ↦ ρ p (t, x) • Y p x),
      TauCeti.verticalField_smul]
  refine ⟨fun t x ↦ ∑ p ∈ s, ρ p (t, x) • Y p x, ?_, fun q hq ↦ ?_, ⋃ p ∈ s, tsupport (ρ p),
    iUnion₂_subset fun p _ ↦ (hρU p).trans inter_subset_left,
    s.isCompact_biUnion fun p _ ↦ hρc p, fun q hq ↦ Finset.sum_eq_zero fun p hp ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hq (mem_biUnion hp h), zero_smul]⟩
  · refine (TauCeti.contMDiff_verticalField_iff (v := fun t x ↦ ∑ p ∈ s, ρ p (t, x) • Y p x)).1 ?_
    simp_rw [hZ]
    exact ContMDiff.sum_section fun p _ ↦ (ρ p).contMDiff.smul_section (hVs p)
  · rw [hZ, map_sum, ← neg_pos, ← Finset.sum_neg_distrib]
    -- Every term is nonnegative, and one is positive since the `ρ p` sum to `1` at `q`.
    have hterm (p : L) (hp : ρ p q ≠ 0) : mvfderiv (𝓘(ℝ).prod I) G q (V p q) < 0 :=
      (hρU p (subset_tsupport _ hp)).2
    obtain ⟨p, hps, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := s) (f := fun p ↦ ρ p q)
      (by rw [hρ1 q hq]; exact one_ne_zero)
    refine Finset.sum_pos' (fun p _ ↦ ?_) ⟨p, hps, ?_⟩
    · rw [map_smul, smul_eq_mul, ← mul_neg]
      by_cases h : ρ p q = 0
      · rw [h, zero_mul]
      · exact mul_nonneg (hρ0 p q) (neg_nonneg.2 (hterm p h).le)
    · rw [map_smul, smul_eq_mul, ← mul_neg]
      exact mul_pos ((hρ0 p q).lt_of_ne' hp) (neg_pos.2 (hterm p hp))

/-- **A smooth family of unit-speed fields near a compact set of regular slices.** Let
`G : ℝ × M → ℝ` be smooth, `L ⊆ ℝ × M` compact and contained in an open set `O`, and suppose that
the slice `G (t, ·)` has a nonzero differential at `x` for every `(t, x) ∈ L`. Then there is a
time-dependent vector field `W` on `M`, jointly smooth in `(t, x)` and vanishing outside a compact
subset of `O`, such that `d(G (t, ·))_x (W t x) = 1` for all `(t, x)` in an open neighbourhood
of `L`. -/
theorem exists_timeDependentVectorField_mvfderiv_eq_one
    {G : ℝ × M → ℝ} (hG : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ G)
    {L : Set (ℝ × M)} (hL : IsCompact L) {O : Set (ℝ × M)} (hO : IsOpen O) (hLO : L ⊆ O)
    (hreg : ∀ p ∈ L, mfderiv I 𝓘(ℝ) (fun y ↦ G (p.1, y)) p.2 ≠ 0) :
    ∃ W : ℝ → (x : M) → TangentSpace I x,
      ContMDiff (𝓘(ℝ).prod I) I.tangent ∞
        (fun p : ℝ × M ↦ (⟨p.2, W p.1 p.2⟩ : TangentBundle I M)) ∧
      (∃ U, IsOpen U ∧ L ⊆ U ∧
        ∀ p ∈ U, mvfderiv I (fun y ↦ G (p.1, y)) p.2 (W p.1 p.2) = 1) ∧
      ∃ C ⊆ O, IsCompact C ∧ ∀ p ∉ C, W p.1 p.2 = 0 := by
  obtain ⟨Y, hYs, hYL, C, hCO, hC, hYC⟩ := exists_verticalField_mvfderiv_lt_zero hG hL hO hLO hreg
  -- Normalize the vertical field of `Y`; the normalized field `X` is a multiple of it.
  obtain ⟨X, hXs, hXZ, -, ⟨U, hUo, hLU, hXU⟩, -⟩ :=
    TauCeti.exists_vectorField_eq_inv_smul_of_mvfderiv_lt_zero hG
      (TauCeti.contMDiff_verticalField hYs) hL hYL
  choose c _ hc using hXZ
  -- `-X` is the vertical field of `W`.
  set W : ℝ → (x : M) → TangentSpace I x := fun t x ↦ -(c (t, x) • Y t x) with hW
  have hXW (q : ℝ × M) : -X q = TauCeti.verticalField 𝓘(ℝ) W q := by
    rw [hc, hW, TauCeti.verticalField_neg, TauCeti.verticalField_smul]
  have hWs : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞ (fun q ↦
      (⟨q, TauCeti.verticalField 𝓘(ℝ) W q⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M))) := by
    simp_rw [← hXW]
    exact hXs.neg_section
  refine ⟨W, TauCeti.contMDiff_verticalField_iff.1 hWs,
    ⟨U, hUo, hLU, fun q hq ↦ ?_⟩, C, hCO, hC, fun q hq ↦ by simp [hW, hYC q hq]⟩
  obtain ⟨hZq, hXq⟩ := hXU q hq
  rw [← TauCeti.verticalField_snd (J := 𝓘(ℝ)) W q,
    ← ((hG q).mdifferentiableAt (by simp)).mvfderiv_prod_eq_apply_of_fst_eq_zero
      (TauCeti.verticalField_fst _ _), ← hXW, map_neg, hXq, map_smul, smul_eq_mul, inv_neg,
    neg_mul, neg_neg, inv_mul_cancel₀ hZq.ne]

end SymplecticGeometry

end
