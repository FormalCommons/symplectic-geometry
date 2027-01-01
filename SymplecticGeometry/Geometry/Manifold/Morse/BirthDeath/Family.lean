/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.BirthDeath.Basic
public import TauCeti.Geometry.Manifold.Morse.Cerf.Generic
import SymplecticGeometry.Geometry.Manifold.Morse.BirthDeath.OfCubic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph

/-!
# Generalized Morse perturbations of a family with Morse ends

Let `F : ℝ × M → ℝ` be a smooth family of functions `F t = F (t, ·)` on a boundaryless
finite-dimensional Hausdorff manifold `M`, and `K ⊆ ℝ × M` compact, with slices
`K_t = {x | (t, x) ∈ K}`. Suppose that for every `t` outside `(ε, 1 - ε)` the function `F t` is
Morse on an open set containing `K_t`. Then `F` can be perturbed, as little as we like in the
weak Whitney topology, to a family `G (t, x) = F (t, x) - χ t * P x` which is unchanged for `t`
near `(-∞, ε / 2] ∪ [1 - ε / 2, ∞)` and whose slice `G t` is a generalized Morse function
(`SymplecticGeometry.IsGeneralizedMorse`) on every open subset of `K_t`
(`SymplecticGeometry.exists_isGeneralizedMorse_family`).

## Main results

* `SymplecticGeometry.exists_isGeneralizedMorse_family`: the perturbation.

## Implementation notes

The statement is Tau Ceti's Cerf perturbation
`ContMDiffMap.exists_hasManifoldBirthDeathCriticalPointsOn_sub_mul`
(`TauCeti.Geometry.Manifold.Morse.Cerf.Generic`), applied with a smooth cutoff `χ` equal to `0`
for `t ≤ 3ε/4` and for `t ≥ 1 - 3ε/4`, and to `1` on `[ε, 1 - ε]`. At the points of `K` where `χ`
is not locally `1`, the slices are Morse near `K_t`, which gives Tau Ceti's hypothesis by
`TauCeti.hasManifoldBirthDeathCriticalPointsOn_of_isManifoldNondegenerateCriticalPoint`. Every
critical point of a slice `G t` in `K_t` is then nondegenerate or a birth–death point
(`TauCeti.HasManifoldBirthDeathCriticalPointsOn.isManifoldNondegenerateCriticalPoint_or`), and a
birth–death point is the centre of a birth–death chart
(`SymplecticGeometry.nonempty_birthDeathChart_of_isManifoldBirthDeathPoint`). These are moved
to an open subset `V ⊆ K_t` along the inclusion, a local diffeomorphism
(`TauCeti.isLocalDiffeomorph_subtype_val`), as in
`SymplecticGeometry.IsGeneralizedMorse.comp_isLocalDiffeomorph`.

The conclusion holds on the open subsets of `K_t`, that is, on its interior: Tau Ceti's theorem
controls the degeneracies of `G` only at the points of `K`.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS 39 (1970), 5–173, Chapter III.
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Function Set Filter Topology
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney
open TauCeti

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **Generalized Morse perturbation of a family with Morse ends.** Let `F` be a smooth family
`ℝ × M → ℝ` on a boundaryless finite-dimensional Hausdorff manifold `M`, `K ⊆ ℝ × M` compact, with
projection to `M` inside an open set `U`, and `ε > 0`. Suppose that for every `t ∉ (ε, 1 - ε)` the
function `F t` is Morse on an open set containing the slice `K_t = {x | (t, x) ∈ K}`. Then every
weak Whitney neighbourhood of `F` contains a family `G (t, x) = F (t, x) - χ t * P x`, with `P`
smooth with compact support in `U` and `χ` smooth and vanishing on a neighbourhood of
`(-∞, ε / 2] ∪ [1 - ε / 2, ∞)`, such that for every `t` the function `G t` is generalized Morse
on every open subset of `K_t`. -/
theorem exists_isGeneralizedMorse_family (F : C^∞⟮𝓘(ℝ).prod 𝓘(ℝ, E), ℝ × M; 𝓘(ℝ), ℝ⟯)
    {K : Set (ℝ × M)} {U : Set M} {ε : ℝ} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : ∀ z ∈ K, z.2 ∈ U) (hε : 0 < ε)
    (hF : ∀ t ∉ Ioo ε (1 - ε), ∃ V : Set M, IsOpen V ∧ {x | (t, x) ∈ K} ⊆ V ∧
      IsMorseOn 𝓘(ℝ, E) (fun x ↦ F (t, x)) V)
    {𝒰 : Set C^∞⟮𝓘(ℝ).prod 𝓘(ℝ, E), ℝ × M; 𝓘(ℝ), ℝ⟯} (h𝒰 : 𝒰 ∈ 𝓝 F) :
    ∃ G ∈ 𝒰, ∃ P : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ P ∧ HasCompactSupport P ∧ tsupport P ⊆ U ∧
      ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ χ =ᶠ[𝓝ˢ (Iic (ε / 2) ∪ Ici (1 - ε / 2))] 0 ∧
        (∀ t x, G (t, x) = F (t, x) - χ t * P x) ∧
        ∀ (t : ℝ) (V : TopologicalSpace.Opens M), (V : Set M) ⊆ {x | (t, x) ∈ K} →
          IsGeneralizedMorse E (fun x : V ↦ G (t, x)) := by
  -- The cutoff: `0` for `t ≤ 3ε/4` and for `t ≥ 1 - 3ε/4`, and `1` on `[ε, 1 - ε]`.
  have hd : Disjoint (Iic (3 * ε / 4) ∪ Ici (1 - 3 * ε / 4)) (Icc ε (1 - ε)) := by
    rw [Set.disjoint_left]
    rintro t (ht | ht) ⟨ht₁, ht₂⟩ <;> simp only [mem_Iic, mem_Ici] at ht <;> linarith
  obtain ⟨χ, hχ, -, hχ₀, hχ₁⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (isClosed_Iic.union isClosed_Ici) isClosed_Icc hd
  have hχs : ContDiff ℝ ∞ χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
  have hint : Ioo ε (1 - ε) ⊆ interior {t | χ t = 1} := by
    rw [← interior_Icc]
    exact interior_mono fun t ht ↦ (hχ₁ t).1 ht
  -- At the points of `K` where `χ` is not locally `1`, the family has only birth–death
  -- degeneracies, since its slices are Morse there.
  have hFK : HasManifoldBirthDeathCriticalPointsOn 𝓘(ℝ, E) (fun t x ↦ F (t, x))
      (K ∩ {z | z.1 ∉ interior {t | χ t = 1}}) := by
    refine hasManifoldBirthDeathCriticalPointsOn_of_isManifoldNondegenerateCriticalPoint
      (fun z _ _ ↦ (F.contMDiff.of_le (by norm_cast)).contMDiffAt) ?_
    rintro ⟨t, x⟩ ⟨hz, hzχ⟩ hc
    obtain ⟨V, -, hKV, hV⟩ := hF t fun ht ↦ hzχ (hint ht)
    exact (isMorseOn_iff.1 hV).2 x (hKV hz)
      (mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero.mp hc)
  obtain ⟨G, hG𝒰, hGK, P, hP, hPc, hPU, hGF⟩ :=
    F.exists_hasManifoldBirthDeathCriticalPointsOn_sub_mul (by norm_cast) hχs hK
      hU hKU hFK h𝒰
  refine ⟨G, hG𝒰, P, hP, hPc, hPU, χ, hχs, ?_, hGF, fun t V hVK ↦ ?_⟩
  · -- `χ` vanishes on the open set `{t < 3ε/4} ∪ {t > 1 - 3ε/4}`.
    refine eventuallyEq_iff_exists_mem.2 ⟨Iio (3 * ε / 4) ∪ Ioi (1 - 3 * ε / 4),
      (isOpen_Iio.union isOpen_Ioi).mem_nhdsSet.2 ?_, fun t ht ↦ (hχ₀ t).1 ?_⟩
    · exact union_subset_union (Iic_subset_Iio.2 (by linarith))
        (Ici_subset_Ioi.2 (by linarith))
    · exact ht.imp le_of_lt le_of_lt
  -- The slice `G t` on `V`, through the inclusion `ι : V → M`.
  have hι : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : V → M) :=
    isLocalDiffeomorph_subtype_val
  have hGt : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ fun x ↦ G (t, x) :=
    G.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  refine isGeneralizedMorse_iff.2 ⟨hGt.comp hι.contMDiff, fun y hy ↦ ?_⟩
  -- Read the slice on `V` as a composite with the inclusion, to move critical points along it.
  change y ∈ criticalPoints 𝓘(ℝ, E) ((fun x ↦ G (t, x)) ∘ Subtype.val) at hy
  rw [(hι y).mem_criticalPoints_comp_iff (by simp)] at hy
  rcases hGK.isManifoldNondegenerateCriticalPoint_or
      (fun z _ ↦ (G.contMDiff.of_le (by norm_cast)).contMDiffAt)
      (z := (t, y.val)) (hVK y.property) hy with hnd | ⟨hbd, -⟩
  · exact .inl (((hι y).isManifoldNondegenerateCriticalPoint_comp_iff (by simp)).2 hnd)
  · obtain ⟨φ⟩ : Nonempty (BirthDeathChart E (fun x ↦ G (t, x)) (Subtype.val y)) :=
      nonempty_birthDeathChart_of_isManifoldBirthDeathPoint
        (Eventually.of_forall fun x ↦ hGt.contMDiffAt) hbd
    exact .inr ⟨φ.pullback (E' := E) (hι y) ((hι y).mfderivToContinuousLinearEquiv (by simp))⟩

end SymplecticGeometry

end
