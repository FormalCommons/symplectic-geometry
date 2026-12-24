/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.GluingChart
import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.NodeChart
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Moduli
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Gluing coordinates of the genus-zero chart

For `1 ≤ r` and every point `b₀` of the base of the genus-zero chart
`SymplecticGeometry.StableCurve.genusZeroChart r`, this file gives the gluing coordinates that the
field `exists_gluingCoordinates` of `SymplecticGeometry.CurveChart.IsGluingChart` asks for.

Let `C = genusZeroTree b₀`, a stable tree whose point of `Moduli (Fin 2 ⊕ Fin r)` is `b₀`, and
number its flags by `Fin k`. The nodes of the fibre over `b₀` are the images of the nodes of the
flags (`CurveChart.bijOn_fibreHomeomorph_nodeOfFlag`). At the node of a flag `f` there is a node
chart whose gluing parameter is `ε_f⁻²` times the cross ratio at `coordQuad (.node _ f)`
(`exists_isNodeChart_genusZeroFibreHomeomorph_nodeOfFlag`). These rescaled cross ratios, with the
stratum coordinates of the cross-ratio chart of `C`, have a bijective differential at
`C.toModuli` (`TreeCurve.exists_bijective_mfderiv_stratum_mul_nodeCrossRatio`). The base
`GenusZeroBase r` is `Moduli (Fin 2 ⊕ Fin r)` re-modelled along a linear isometry, whose
dimension is `curveChartDim 0 2 r` by `genusZeroChartDim_eq`, and renumbering the flags by
`Fin k` is a linear equivalence; neither changes the bijectivity of the differential.

## Main result

* `SymplecticGeometry.StableCurve.exists_gluingCoordinates_genusZeroChart`: the gluing
  coordinates of the genus-zero chart at every point of its base, in the form of the field
  `exists_gluingCoordinates` of `CurveChart.IsGluingChart`.

## References

* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], §4.
* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  AMS (2012)][McDuffSalamon2012], Appendix D.
-/

public section

noncomputable section

open TauCeti TauCeti.NodalGluing
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

namespace StableCurve

open TreeCurve
open scoped Moduli

variable (r : ℕ) [Fact (1 ≤ r)]

/-- **Gluing coordinates of the genus-zero chart.** For every point `b₀` of the base of
`genusZeroChart r`, there are an enumeration `x : Fin k → X` of the nodes of the fibre over `b₀`,
node charts of the family at the points `x j` with gluing parameters `t j`, and a map `s` to
`EuclideanSpace ℝ (Fin (curveChartDim 0 2 r - 2 * k))`, smooth on a neighbourhood of `b₀`, such
that `b ↦ (s b, fun j ↦ t j b)` has a bijective differential at `b₀`. This is the field
`exists_gluingCoordinates` of `CurveChart.IsGluingChart` for the genus-zero chart. -/
theorem exists_gluingCoordinates_genusZeroChart (b₀ : (genusZeroChart r).B) :
    ∃ (k : ℕ) (x : Fin k → (genusZeroChart r).X) (t : Fin k → (genusZeroChart r).B → ℂ),
      Set.BijOn x Set.univ ((genusZeroChart r).family.nodes ∩ (genusZeroChart r).family.fibre b₀) ∧
      (∀ j, ∃ (U : Set (genusZeroChart r).X) (V : Set (genusZeroChart r).B)
          (φ : (genusZeroChart r).X → (genusZeroChart r).B × ℂ × ℂ),
        IsNodeChart 𝓘(ℝ, CurveChartModel 0 2 r) (genusZeroChart r).family.proj
          (genusZeroChart r).family.incl (genusZeroChart r).family.verticalStructure
          (x j) U V (t j) φ) ∧
      ∃ s : (genusZeroChart r).B → EuclideanSpace ℝ (Fin (curveChartDim 0 2 r - 2 * k)),
        ∃ W ∈ 𝓝 b₀,
        ContMDiffOn 𝓘(ℝ, CurveChartModel 0 2 r)
          𝓘(ℝ, EuclideanSpace ℝ (Fin (curveChartDim 0 2 r - 2 * k))) ∞ s W ∧
        Function.Bijective (mfderiv 𝓘(ℝ, CurveChartModel 0 2 r)
          𝓘(ℝ, EuclideanSpace ℝ (Fin (curveChartDim 0 2 r - 2 * k)) × (Fin k → ℂ))
          (fun b ↦ (s b, fun j ↦ t j b)) b₀) := by
  -- The base of the chart is `GenusZeroBase r` by definition; the maps below read `b₀` there.
  change GenusZeroBase r at b₀
  set C := genusZeroTree b₀
  set hC := isStable_genusZeroTree b₀
  set H := remodelHomeomorph (genusZeroBaseModelDiffeomorph r) (Moduli (Fin 2 ⊕ Fin r))
  set e : Fin (Fintype.card C.Flag) ≃ C.Flag := (Fintype.equivFin C.Flag).symm
  choose ε hε U V φ hφ using exists_isNodeChart_genusZeroFibreHomeomorph_nodeOfFlag b₀
  obtain ⟨s, W, hW, hs, hbij⟩ := C.exists_bijective_mfderiv_stratum_mul_nodeCrossRatio hC
    (fun f ↦ ((ε f : ℂ) ^ 2)⁻¹) fun f ↦ by
      simpa using (Complex.ofReal_ne_zero.2 (hε f).ne')
  refine ⟨Fintype.card C.Flag, fun j ↦ ((genusZeroChart r).fibreHomeomorph b₀
    (nodeOfFlag ((genusZeroChart r).fibre b₀).data (e j)) : (genusZeroChart r).X), _,
    (genusZeroChart r).bijOn_fibreHomeomorph_nodeOfFlag b₀ e,
    fun j ↦ ⟨U (e j), V (e j), φ (e j), hφ (e j)⟩, ?_⟩
  -- Renumber the stratum coordinates along `genusZeroChartDim_eq` and the flags along `e`.
  have hdim : 2 * Fintype.card (Fin 2 ⊕ Fin r) - 6 - 2 * Fintype.card C.Flag =
      curveChartDim 0 2 r - 2 * Fintype.card C.Flag := by
    rw [genusZeroChartDim_eq r]
  set P := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim)
  set L := P.toContinuousLinearEquiv.prodCongr
    (LinearEquiv.funCongrLeft ℝ ℂ e).toContinuousLinearEquiv
  refine ⟨fun b ↦ P (s (H.symm b)),
    H.symm ⁻¹' W, H.symm.continuous.continuousAt.preimage_mem_nhds ?_, ?_, ?_⟩
  · exact toModuli_genusZeroTree b₀ ▸ hW
  · have hH : ContMDiff 𝓘(ℝ, CurveChartModel 0 2 r)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))) ∞ H.symm := by
      rw [← coe_remodelDiffeomorph_symm]
      exact (remodelDiffeomorph _ _).symm.contMDiff
    exact P.contDiff.contMDiff.comp_contMDiffOn
      (hs.comp hH.contMDiffOn (Set.mapsTo_preimage _ _))
  · set F := fun w : Moduli (Fin 2 ⊕ Fin r) ↦ (s w, fun f ↦ ((ε f : ℂ) ^ 2)⁻¹ *
      OnePoint.affineChart
        ((w : (Fin 4 ↪ Fin 2 ⊕ Fin r) → OnePoint ℂ) ((C.chartLabels hC).coordQuad (.node _ f))))
      with hF
    have key : Function.Bijective (mfderiv 𝓘(ℝ, CurveChartModel 0 2 r)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (curveChartDim 0 2 r - 2 * Fintype.card C.Flag)) ×
          (Fin (Fintype.card C.Flag) → ℂ)) (L.toDiffeomorph ∘ F ∘ H.symm) b₀) := by
      rw [L.toDiffeomorph.mfderiv_diffeomorph_comp (by simp), mfderiv_comp_remodelHomeomorph_symm
        (by simp) (ContinuousLinearEquiv.modelWithCornersSelf_toDiffeomorph _)]
      rw [toModuli_genusZeroTree] at hbij
      simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe]
      exact (L.toDiffeomorph.isInvertible_mfderiv (by simp)).bijective.comp (hbij.comp
        ((ContinuousLinearEquiv.bijective _).comp ((ContinuousLinearEquiv.bijective _).comp
          (ContinuousLinearEquiv.bijective _))))
    have hpt (b : GenusZeroBase r) : L.toDiffeomorph (F (H.symm b)) =
        (P (s (H.symm b)),
          fun j ↦ ((ε (e j) : ℂ) ^ 2)⁻¹ * OnePoint.affineChart
            ((H.symm b : (Fin 4 ↪ Fin 2 ⊕ Fin r) → OnePoint ℂ)
              ((C.chartLabels hC).coordQuad (.node _ (e j))))) := by
      simp only [L, hF, ContinuousLinearEquiv.coe_toDiffeomorph,
        ContinuousLinearEquiv.prodCongr_apply, LinearEquiv.coe_toContinuousLinearEquiv',
        LinearEquiv.funCongrLeft_apply]
      ext j
      · simp
      · simp [LinearMap.funLeft_apply]
    refine (congrArg (fun g ↦ Function.Bijective (mfderiv _ _ g b₀)) ?_).mpr key
    funext b
    exact (hpt b).symm

end StableCurve

end SymplecticGeometry

end
