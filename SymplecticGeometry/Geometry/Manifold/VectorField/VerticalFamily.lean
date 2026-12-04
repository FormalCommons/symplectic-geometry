/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import SymplecticGeometry.Geometry.Manifold.VectorField.ModelChart
import TauCeti.Geometry.Manifold.Flow.Parametric
import TauCeti.Geometry.Manifold.MFDeriv.Prod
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
`O`, glues the vertical fields into one along which `G` decreases on `L`, and Tau Ceti's
`TauCeti.exists_vectorField_eq_inv_smul_of_mvfderiv_lt_zero` normalizes it. The normalized field
is a multiple of a vertical field, so it is vertical, and the opposite of its component along `M`
is `W`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.1.
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [I.Boundaryless]
  [IsManifold I ∞ M]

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
  classical
  -- The derivative of a slice along `v` is that of `G` along the vertical vector `(0, v)`.
  have hslice (q : ℝ × M) (v : TangentSpace I q.2) :
      mvfderiv I (fun y ↦ G (q.1, y)) q.2 v =
        mvfderiv (𝓘(ℝ).prod I) G q ((0 : ℝ), v) := by
    have h := TauCeti.mvfderiv_curry_right (I := 𝓘(ℝ)) (J := I) q.1 q.2
      ((hG q).mdifferentiableAt (by simp))
    exact DFunLike.congr_fun h v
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
  obtain ⟨V, hV⟩ : ∃ V : L → (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod I) q,
      ∀ p, V p = TauCeti.verticalField 𝓘(ℝ) (fun _ ↦ Y p) := ⟨_, fun _ ↦ rfl⟩
  have hVs (p : L) : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
      (fun q ↦ (⟨q, V p q⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M))) :=
    hV p ▸ TauCeti.contMDiff_verticalField ((hYs p).comp contMDiff_snd)
  have hVfst (p : L) (q : ℝ × M) : (V p q).1 = 0 := by
    rw [hV]; exact TauCeti.verticalField_fst _ _
  have hdG : ContMDiff (𝓘(ℝ).prod I).tangent 𝓘(ℝ) ∞
      (fun v : TangentBundle (𝓘(ℝ).prod I) (ℝ × M) ↦ mvfderiv (𝓘(ℝ).prod I) G v.proj v.snd) :=
    hG.contMDiff_mvfderiv_apply (by simp)
  have hcont (p : L) : Continuous fun q ↦ mvfderiv (𝓘(ℝ).prod I) G q (V p q) :=
    (hdG.comp (hVs p)).continuous
  -- Near each point `p` of `L`, inside `O`, `G` decreases along `V p`.
  set U : L → Set (ℝ × M) := fun p ↦ O ∩ {q | mvfderiv (𝓘(ℝ).prod I) G q (V p q) < 0}
  have hUo (p : L) : IsOpen (U p) := hO.inter (isOpen_lt (hcont p) continuous_const)
  have hpU (p : L) : p.val ∈ U p := by
    refine ⟨hLO p.property, ?_⟩
    -- Unfold membership in the set-builder half of `U p`.
    change mvfderiv (𝓘(ℝ).prod I) G p.val (V p p.val) < 0
    rw [hV, TauCeti.verticalField_apply]
    refine lt_of_eq_of_lt (b := -1) ?_ (by norm_num)
    rw [← hY1, hslice]
    -- Both sides apply the differential of `G` to the vector `(0, Y p p.2)`.
    rfl
  obtain ⟨s, ρ, hρU, hρc, hρ0, -, hρ1⟩ :=
    hL.exists_finset_contMDiff_sum_eq_one (𝓘(ℝ).prod I) (n := (∞ : ℕ∞ω)) le_rfl hUo
      fun q hq ↦ ⟨⟨q, hq⟩, hpU ⟨q, hq⟩⟩
  -- The glued field `Z`, vertical, along which `G` decreases on `L`.
  obtain ⟨Z, hZ⟩ : ∃ Z : (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod I) q,
      Z = fun q ↦ ∑ p ∈ s, ρ p q • V p q := ⟨_, rfl⟩
  have hZs : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
      (fun q ↦ (⟨q, Z q⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M))) :=
    hZ ▸ ContMDiff.sum_section fun p _ ↦ (ρ p).contMDiff.smul_section (hVs p)
  -- The tangent space of `ℝ × M` is a synonym of `ℝ × E`, so its components are those of a pair.
  have hfst_smul {q : ℝ × M} (c : ℝ) (v : TangentSpace (𝓘(ℝ).prod I) q) : (c • v).1 = c • v.1 :=
    rfl
  have hZfst (q : ℝ × M) : (Z q).1 = 0 := by
    rw [hZ, show (∑ p ∈ s, ρ p q • V p q).1 = ∑ p ∈ s, (ρ p q • V p q).1 from Prod.fst_sum ..]
    exact Finset.sum_eq_zero fun p _ ↦ by rw [hfst_smul, hVfst, smul_zero]
  have hZneg : ∀ q ∈ L, mvfderiv (𝓘(ℝ).prod I) G q (Z q) < 0 := fun q hq ↦ by
    rw [hZ, map_sum, ← neg_pos, ← Finset.sum_neg_distrib]
    -- Every term is nonnegative, and one is positive since the `ρ p` sum to `1` at `q`.
    have hterm (p : L) (hp : ρ p q ≠ 0) : mvfderiv (𝓘(ℝ).prod I) G q (V p q) < 0 :=
      (hρU p (subset_tsupport _ hp)).2
    obtain ⟨p, hps, hp⟩ : ∃ p ∈ s, ρ p q ≠ 0 := by
      by_contra! h
      have := hρ1 q hq
      rw [Finset.sum_eq_zero h] at this
      exact zero_ne_one this
    refine Finset.sum_pos' (fun p _ ↦ ?_) ⟨p, hps, ?_⟩
    · rw [map_smul, smul_eq_mul, ← mul_neg]
      by_cases h : ρ p q = 0
      · rw [h, zero_mul]
      · exact mul_nonneg (hρ0 p q) (neg_nonneg.2 (hterm p h).le)
    · rw [map_smul, smul_eq_mul, ← mul_neg]
      exact mul_pos ((hρ0 p q).lt_of_ne' hp) (neg_pos.2 (hterm p hp))
  -- Normalize `Z`; the normalized field `X` is a multiple of `Z`, hence vertical.
  obtain ⟨X, hXs, hXZ, -, ⟨U', hU'o, hLU', hXU'⟩, -⟩ :=
    TauCeti.exists_vectorField_eq_inv_smul_of_mvfderiv_lt_zero hG hZs hL hZneg
  have hXfst (q : ℝ × M) : (X q).1 = 0 := by
    obtain ⟨c, -, hc⟩ := hXZ q
    rw [hc, hfst_smul, hZfst, smul_zero]
  -- `W` is the component along `M` of `-X`.
  have hWs : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
      (fun q ↦ (⟨q, (-X) q⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M))) :=
    hXs.neg_section
  refine ⟨fun t x ↦ ((-X) (t, x) : ℝ × E).2,
    contMDiff_snd.comp ((contMDiff_equivTangentBundleProd (n := ∞)).comp hWs),
    ⟨U', hU'o, hLU', fun q hq ↦ ?_⟩, ⋃ p ∈ s, tsupport (ρ p),
    iUnion₂_subset fun p _ ↦ (hρU p).trans inter_subset_left,
    s.isCompact_biUnion fun p _ ↦ hρc p, fun q hq ↦ ?_⟩
  · obtain ⟨hZq, hXq⟩ := hXU' q hq
    have hv : (((0 : ℝ), ((-X) q : ℝ × E).2) : TangentSpace (𝓘(ℝ).prod I) q) = (-X) q :=
      Prod.ext (by rw [Pi.neg_apply, show (-X q).1 = -(X q).1 from rfl, hXfst, neg_zero]) rfl
    refine (hslice q _).trans ?_
    rw [hv, Pi.neg_apply, map_neg, hXq, map_smul, smul_eq_mul]
    rw [inv_neg, neg_mul, neg_neg, inv_mul_cancel₀ hZq.ne]
  · have hZq : Z q = 0 := by
      rw [hZ]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hq (mem_biUnion hp h), zero_smul]
    obtain ⟨c, -, hc⟩ := hXZ q
    simp only [Pi.neg_apply, hc, hZq, smul_zero, neg_zero]
    -- The second component of the zero of the synonym `TangentSpace` of `ℝ × E` is zero.
    rfl

end SymplecticGeometry

end
