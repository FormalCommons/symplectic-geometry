/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Cylinder
import SymplecticGeometry.Analysis.Convex.OrderPolytope.Basic
import SymplecticGeometry.Analysis.Convex.OrderPolytope.FaceDirections
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.CurveFamily
import TauCeti.Analysis.Calculus.Deriv.BoundedReparametrization

/-!
# Vector fields along a thickened trajectory as variations

Let `x` be a thickened Floer trajectory. A variation `v` of `x`
(`Floer.ThickenedTrajectory.Variation`) has first-order data: the variation of the map
`v.mapVariation`, a vector field along `x.u` that is smooth on each cylinder and each sphere
component and tends to the zero section at the ends of the cylinders; the velocity
`deriv v.χ 0` of the starting points of the flow lines, which lies in `x.flowLineDirections`
(`Floer.ThickenedTrajectory.Variation.deriv_χ_zero_mem_flowLineDirections`); and the velocity
`deriv v.e 0` of the vectors of the obstruction spaces. This file proves the converse: every
such triple is the first-order data of a variation
(`Floer.ThickenedTrajectory.exists_variation_of_contMDiff`), so that these properties
characterize the first-order data of the variations
(`Floer.ThickenedTrajectory.exists_variation_iff_contMDiff`).

The construction is that of `StableMap.isRealizedAt_of_contMDiff` for stable maps. With a
smooth map `F : ℝ × TM → M` whose curves `t ↦ F (t, w)` leave the base point of `w` with
velocity `w` (`exists_contMDiff_tangentBundle_curves`), the maps are `u τ z = F (τ, V z)`, and
the vectors of the obstruction spaces are `x.e + τ • ė`. The starting points of the flow lines
cannot be `x.flowLine i 0 + τ • d i` for every `τ`, since a variation stays in the order
polytope and keeps the start and end vertices of its flow lines for all `τ`. They are
`x.flowLine i 0 + φ τ • d i` instead, for a smooth `φ` with `φ 0 = 0`, `φ' 0 = 1` and
`|φ| < ε` (Tau Ceti's `TauCeti.exists_contDiff_hasDerivAt_abs_le`), where `ε` is so small that
the segments `x.flowLine i 0 + t • d i` with `|t| < ε` stay in the order polytope with the
same coordinates equal to `0` and to `1` (`exists_pos_add_smul_mem_orderPolytope`); then the
vertices do not move (`Floer.SimplexFlowLine.startVertex_eq_startVertex_iff`,
`Floer.SimplexFlowLine.endVertex_eq_endVertex_iff`).

## Main results

* `Floer.ThickenedTrajectory.exists_variation_of_contMDiff`: a vector field along `x.u` that is
  smooth on each cylinder and each sphere component and decays at the ends of the cylinders,
  a vector of `x.flowLineDirections` and vectors of the obstruction spaces are the variation of
  the map, the velocity of the starting points of the flow lines and the velocity of the
  vectors of the obstruction spaces of a variation of `x`.
* `Floer.ThickenedTrajectory.exists_variation_iff_contMDiff`: a triple is the first-order data
  of a variation of `x` if and only if it has these properties.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open Bundle Filter Set TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

/-- For a direction `d` in `x.flowLineDirections`, there is `ε > 0` such that for `|t| < ε` and
each cylinder `i`, the point `x.flowLine i 0 + t • d i` lies in the order polytope, and its
coordinates equal to `0`, or to `1`, are those of `x.flowLine i 0`. -/
private theorem exists_pos_flowLine_add_smul_mem_orderPolytope
    {d : Fin (x.domain.length + 1) → Fin n → ℝ} (hd : d ∈ x.flowLineDirections) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → ∀ i, x.flowLine i 0 + t • d i ∈ orderPolytope (Fin n) ∧
      ∀ k, (x.flowLine i 0 k + t * d i k = 0 ↔ x.flowLine i 0 k = 0) ∧
        (x.flowLine i 0 k + t * d i k = 1 ↔ x.flowLine i 0 k = 1) := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, x.flowLine i 0 + t • d i ∈ orderPolytope (Fin n) ∧
      ∀ k, (x.flowLine i 0 k + t * d i k = 0 ↔ x.flowLine i 0 k = 0) ∧
        (x.flowLine i 0 k + t * d i k = 1 ↔ x.flowLine i 0 k = 1) := by
    refine eventually_all.2 fun i ↦ ?_
    rw [flowLineDirections_def] at hd
    obtain ⟨ε, hε, hseg⟩ := exists_pos_add_smul_mem_orderPolytope
      ((x.flowLine i).apply_mem_orderPolytope 0) (Submodule.mem_pi.1 hd i (mem_univ i))
    exact Metric.eventually_nhds_iff.2
      ⟨ε, hε, fun t ht ↦ hseg t (by rwa [Real.dist_eq, sub_zero] at ht)⟩
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨ε, hε, fun t ht ↦ h (by rwa [Real.dist_eq, sub_zero])⟩

/-- **Vector fields along a thickened trajectory are variations.** Let `V` be a vector field
along the map `x.u` of a thickened Floer trajectory `x` that is smooth on each cylinder and on
each sphere component, as a map into the tangent bundle of `M`, and that tends to the zero
section as `|s| → ∞` on each cylinder. Let `d ∈ x.flowLineDirections` and let `ė` be vectors
of the obstruction spaces. Then there is a variation `v` of `x` whose variation of the map is
`V`, whose starting points of the flow lines have velocity `d` at `τ = 0`, and whose vectors of
the obstruction spaces have velocity `ė` there.

Conversely, the variation of the map of a variation has these properties
(`Variation.contMDiff_cylinderVariation`, `Variation.tendsto_cylinderVariation`,
`Variation.contMDiff_mapVariation_spherePoint`) and the velocity of the starting points lies in
`x.flowLineDirections` (`Variation.deriv_χ_zero_mem_flowLineDirections`); the two directions
together are `exists_variation_iff_contMDiff`. -/
theorem exists_variation_of_contMDiff (V : ∀ z : x.domain.punctured, TangentSpace I (x.u z))
    (hcyl : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞) fun z : ℝ × ℝ ↦
      (⟨x.u (x.domain.cylinderPoint i z), V (x.domain.cylinderPoint i z)⟩ : TangentBundle I M))
    (htend : ∀ i, Tendsto (fun z : ℝ × ℝ ↦
      (⟨x.u (x.domain.cylinderPoint i z), V (x.domain.cylinderPoint i z)⟩ : TangentBundle I M))
        (comap (fun z : ℝ × ℝ ↦ |z.1|) atTop) (𝓝ˢ (range (zeroSection E (TangentSpace I)))))
    (hsph : ∀ a : {w : x.domain.V // w ∉ range x.domain.cylinders},
      ContMDiff 𝓘(ℝ, ℂ) I.tangent (⊤ : ℕ∞) fun y : OnePoint ℂ ↦
        (⟨x.u (x.domain.spherePoint a.prop y), V (x.domain.spherePoint a.prop y)⟩ :
          TangentBundle I M))
    {d : Fin (x.domain.length + 1) → Fin n → ℝ} (hd : d ∈ x.flowLineDirections)
    (ė : ∀ α : A, α.val.2.E) :
    ∃ v : x.Variation, v.mapVariation = V ∧ deriv v.χ 0 = d ∧ deriv v.e 0 = ė := by
  obtain ⟨F, hF, hF0, hF1⟩ := exists_contMDiff_tangentBundle_curves (I := I) (M := M)
  obtain ⟨ε, hε, hseg⟩ := exists_pos_flowLine_add_smul_mem_orderPolytope hd
  obtain ⟨φ, hφ, hφ0, hφ', hφε⟩ := exists_contDiff_hasDerivAt_abs_le (half_pos hε)
  have hφlt (τ : ℝ) : |φ τ| < ε := (hφε τ).trans_lt (half_lt_self hε)
  let u : ℝ → x.domain.punctured → M := fun τ z ↦ F (τ, ⟨x.u z, V z⟩)
  have hV : familyVariationField I u 0 = V :=
    funext fun z ↦ (familyVariationField_apply ..).trans (hF1 _)
  let χ : ℝ → Fin (x.domain.length + 1) → Fin n → ℝ :=
    fun τ ↦ (fun i ↦ x.flowLine i 0) + φ τ • d
  have hmem (τ : ℝ) (i) : χ τ i ∈ orderPolytope (Fin n) := (hseg _ (hφlt τ) i).1
  -- the coordinates of `χ τ i` that are `0`, or `1`, are those of `x.flowLine i 0`
  have hzero (τ : ℝ) (i) (k : Fin n) : χ τ i k = 0 ↔ x.flowLine i 0 k = 0 :=
    ((hseg _ (hφlt τ) i).2 k).1
  have hone (τ : ℝ) (i) (k : Fin n) : χ τ i k = 1 ↔ x.flowLine i 0 k = 1 :=
    ((hseg _ (hφlt τ) i).2 k).2
  refine ⟨
    { u
      u_zero := funext fun z ↦ hF0 _
      contMDiff_cylinder := fun i ↦ hF.comp (contMDiff_fst.prodMk ((hcyl i).comp contMDiff_snd))
      isSmoothFamily_sphere := StableMap.isSmoothFamily_iff.2 fun a ↦
        hF.comp (contMDiff_fst.prodMk ((hsph a).comp contMDiff_snd))
      e := fun τ ↦ x.e + τ • ė
      contDiff_e := by fun_prop
      e_zero := by simp
      χ
      contDiff_χ := contDiff_const.add ((hφ.of_le le_top).smul contDiff_const)
      χ_zero := by simp [χ, hφ0]
      mem_orderPolytope := hmem
      startVertex_through := fun τ i ↦ by
        refine SimplexFlowLine.startVertex_eq_startVertex_iff.2 fun k ↦ ?_
        rw [SimplexFlowLine.through_apply_zero,
          (apply_mem_Icc_of_mem_orderPolytope (hmem τ i) k).1.lt_iff_ne',
          ((x.flowLine i).apply_mem_Icc 0 k).1.lt_iff_ne', ne_eq, ne_eq, hzero]
      endVertex_through := fun τ i ↦ by
        refine SimplexFlowLine.endVertex_eq_endVertex_iff.2 fun k ↦ ?_
        rw [SimplexFlowLine.through_apply_zero, hone]
      tendsto_cylinder := fun i ↦ by rw [hV]; exact htend i }, ?_, ?_, ?_⟩
  · exact (Variation.mapVariation_def _).trans hV
  · exact ((hφ'.smul_const d).const_add _).deriv.trans (one_smul _ _)
  · exact (((hasDerivAt_id (0 : ℝ)).smul_const ė).const_add x.e).deriv.trans (one_smul _ _)

/-- **The first-order data of the variations of a thickened trajectory.** Let `V` be a vector
field along the map `x.u` of a thickened Floer trajectory `x`, `d` a velocity of the starting
points of the flow lines and `ė` vectors of the obstruction spaces. There is a variation `v` of
`x` whose variation of the map is `V`, whose starting points of the flow lines have velocity `d`
at `τ = 0` and whose vectors of the obstruction spaces have velocity `ė` there if and only if
`V` is smooth on each cylinder, as a map into the tangent bundle of `M`, tends to the zero
section as `|s| → ∞` on each cylinder, is smooth on each sphere component, and
`d ∈ x.flowLineDirections`. -/
theorem exists_variation_iff_contMDiff (V : ∀ z : x.domain.punctured, TangentSpace I (x.u z))
    (d : Fin (x.domain.length + 1) → Fin n → ℝ) (ė : ∀ α : A, α.val.2.E) :
    (∃ v : x.Variation, v.mapVariation = V ∧ deriv v.χ 0 = d ∧ deriv v.e 0 = ė) ↔
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞) fun z : ℝ × ℝ ↦
        (⟨x.u (x.domain.cylinderPoint i z), V (x.domain.cylinderPoint i z)⟩ :
          TangentBundle I M)) ∧
      (∀ i, Tendsto (fun z : ℝ × ℝ ↦
        (⟨x.u (x.domain.cylinderPoint i z), V (x.domain.cylinderPoint i z)⟩ :
          TangentBundle I M))
          (comap (fun z : ℝ × ℝ ↦ |z.1|) atTop) (𝓝ˢ (range (zeroSection E (TangentSpace I))))) ∧
      (∀ a : {w : x.domain.V // w ∉ range x.domain.cylinders},
        ContMDiff 𝓘(ℝ, ℂ) I.tangent (⊤ : ℕ∞) fun y : OnePoint ℂ ↦
          (⟨x.u (x.domain.spherePoint a.prop y), V (x.domain.spherePoint a.prop y)⟩ :
            TangentBundle I M)) ∧
      d ∈ x.flowLineDirections := by
  refine ⟨?_, fun ⟨hcyl, htend, hsph, hd⟩ ↦ exists_variation_of_contMDiff V hcyl htend hsph hd ė⟩
  rintro ⟨v, rfl, rfl, -⟩
  exact ⟨fun i ↦ by simpa only [Variation.mapVariation_cylinderPoint]
      using v.contMDiff_cylinderVariation i,
    fun i ↦ by simpa only [Variation.mapVariation_cylinderPoint]
      using v.tendsto_cylinderVariation i,
    v.contMDiff_mapVariation_spherePoint, v.deriv_χ_zero_mem_flowLineDirections⟩

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
