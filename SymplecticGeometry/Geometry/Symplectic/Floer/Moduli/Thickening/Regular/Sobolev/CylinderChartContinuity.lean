/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import SymplecticGeometry.Analysis.Normed.Module.FiniteDimension
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderFrozenTerm
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderMarkDeriv
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.FlowHamiltonianDeriv
import SymplecticGeometry.Topology.VectorBundle.Basic

/-!
# Continuity in tangent coordinates of the Floer vector on a cylinder along a variation

Let `v` be a variation of a thickened Floer trajectory `x`, `i` a cylinder of its domain and `z`
a point of it, and `γ τ = v.u τ (x.domain.cylinderPoint i z)`. At the parameter `τ`, the vector
`∂ₜ(v.u τ) - X_{H_τ}(γ τ) + S_τ (0, 1)` of `T_{γ τ} M` is the one to which the structure of the flow
line of the cylinder is applied in the thickened operator on that cylinder: `∂ₜ(v.u τ)` is the
velocity in the circle coordinate, `X_{H_τ}` the Hamiltonian vector field of the flow line of the
cylinder at `τ`, and `S_τ` the sum of the regular terms of the data for `v.e τ`, `v.u τ` and the
simplex coordinate of the flow lines at `τ`. Splitting off the motion of the structure by the
product rule `HasFDerivWithinAt.clm_apply_of_eq_zero` asks that this vector, read in the
trivialization of `TM` at `γ 0`, be continuous at `τ = 0`. This file proves it
(`continuousAt_trivializationAt_curveVelocity_sub_hamiltonianVectorField_add_regCylinderTerm`
in `Floer.ThickenedTrajectory.Variation`), term by term:

* the velocity, since the velocities of the variation in the circle coordinate form a smooth
  curve in the tangent bundle
  (`Floer.ThickenedTrajectory.Variation.contMDiff_curveVelocity_cylinder`);
* the Hamiltonian vector field, which is jointly smooth in the parameter and the point
  (`Floer.ThickenedTrajectory.Variation.contMDiff_hamiltonianVectorField_flowLine`);
* the perturbation term of each datum, which depends on the map only through its value at the
  point (`Floer.ThickeningDatum.cylinderPerturbation_eq_const`), is smooth in that value
  (`Floer.ThickeningDatum.contMDiff_cylinderPerturbation_tangentBundle`) and linear in the vector
  (`Floer.ThickeningDatum.cylinderPerturbationLinearMap`), which moves smoothly
  (`Floer.ThickenedTrajectory.Variation.contDiff_e`), so that
  `ContinuousAt.linearMap_apply` applies;
* the mark term of each datum, which has a derivative at `0`
  (`Floer.ThickenedTrajectory.Variation.hasDerivAt_trivializationAt_segmentCylinderTerm`).

It is the counterpart on the cylinders of `Sobolev/SphereChartContinuity.lean`, whose proof it
follows.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open AlgebraicTopology HomotopyGroup Set TauCeti TauCeti.Manifold Filter Bundle
open scoped Manifold Topology

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory.Variation

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A} (v : x.Variation)
  (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ)

/-- The perturbation term of a datum on the cylinder `i` along a variation, on the vector
`(0, 1)` and read in the trivialization at `v.u 0 (cylinderPoint i z)`, is continuous at `0`. -/
private theorem continuousAt_cylinderPerturbation (α : A) :
    ContinuousAt (fun τ ↦ (trivializationAt E (TangentSpace I)
      (v.u 0 (x.domain.cylinderPoint i z))).continuousLinearMapAt ℝ
        (v.u τ (x.domain.cylinderPoint i z))
        (α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) (v.e τ α) (x.φ α) (v.u τ)
          i z (0, 1))) 0 := by
  set γ : ℝ → M := fun τ ↦ v.u τ (x.domain.cylinderPoint i z)
  set e := trivializationAt E (TangentSpace I) (γ 0)
  set T : ∀ q : M, TangentSpace I q →L[ℝ] E := fun q ↦ e.continuousLinearMapAt ℝ q
  have hγ : Continuous γ := (v.contMDiff_u_apply _).continuous
  -- The term of a vector `f` at the constant map with value `q`, on `(0, 1)`, read through `T q`.
  set G : α.val.2.E → M → E := fun f q ↦ T q
    (α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) f (x.φ α) (fun _ ↦ q) i z
      (0, 1))
  have hG (f : α.val.2.E) : ContinuousAt (fun τ ↦ G f (γ τ)) 0 := by
    have hf : Continuous fun τ ↦ (⟨γ τ, α.val.2.cylinderPerturbation (x.start_lt_stop α)
        (x.marking α) f (x.φ α) (fun _ ↦ γ τ) i z (0, 1)⟩ : TangentBundle I M) :=
      (α.val.2.contMDiff_cylinderPerturbation_tangentBundle (x.start_lt_stop α) (x.marking α) f
        (x.φ α) i z (0, 1)).continuous.comp hγ
    exact hf.continuousAt.continuousLinearMapAt_trivializationAt
  -- The family of linear maps `f ↦ G f (γ τ)`, continuous at `0` on each vector.
  let c : ℝ → α.val.2.E →ₗ[ℝ] E := fun τ ↦ (T (γ τ)).toLinearMap ∘ₗ
    (α.val.2.cylinderPerturbationLinearMap (x.start_lt_stop α) (x.marking α) (x.φ α)
      (fun _ ↦ γ τ) i z).flip (0, 1)
  refine (ContinuousAt.linearMap_apply (L := c) (fun f ↦ (hG f).congr (Eventually.of_forall
    fun τ ↦ by simp only [c, G, LinearMap.comp_apply, LinearMap.flip_apply,
      ContinuousLinearMap.coe_coe, ThickeningDatum.cylinderPerturbationLinearMap_apply]))
    ((continuous_apply α).comp v.contDiff_e.continuous).continuousAt).congr
    (Eventually.of_forall fun τ ↦ ?_)
  -- The term at `v.u τ` is that at the constant map with value `γ τ`.
  simp only [c, LinearMap.comp_apply, LinearMap.flip_apply, ContinuousLinearMap.coe_coe,
    ThickeningDatum.cylinderPerturbationLinearMap_apply, Function.comp_apply]
  rw [ThickeningDatum.cylinderPerturbation_eq_const _ _ _ _ (v.u τ)]

/-- **Continuity in tangent coordinates of the Floer vector on a cylinder along a variation.**
Let `v` be a variation of a thickened trajectory `x`, `i` a cylinder of its domain, `z` a point of
it and `γ τ = v.u τ (x.domain.cylinderPoint i z)`. Let `W τ` be the vector of `T_{γ τ} M`
obtained from the velocity at `z.2` of `t ↦ v.u τ (x.domain.cylinderPoint i (z.1, t))`, minus the
Hamiltonian vector field at `γ τ` of the Hamiltonian along the flow line `v.flowLine τ i` at `z`,
plus the sum over the data `α` of the regular terms
`x.regCylinderTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) i z` on `(0, 1)`.
Then the fibre coordinate of `W τ` in the trivialization of the tangent bundle of `M` at `γ 0` is
continuous at `τ = 0`. -/
theorem continuousAt_trivializationAt_curveVelocity_sub_hamiltonianVectorField_add_regCylinderTerm :
    ContinuousAt (fun τ ↦ (trivializationAt E (TangentSpace I)
      (v.u 0 (x.domain.cylinderPoint i z))
        ⟨v.u τ (x.domain.cylinderPoint i z),
          curveVelocity I (fun t ↦ v.u τ (x.domain.cylinderPoint i (z.1, t))) z.2 -
            ω.hamiltonianVectorField (σ.flowLineHamiltonian (v.flowLine τ i) z)
              (v.u τ (x.domain.cylinderPoint i z)) +
            (∑ α, x.regCylinderTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ))
              i z) (0, 1)⟩).2) 0 := by
  have hγ : ContinuousAt (fun τ ↦ v.u τ (x.domain.cylinderPoint i z)) 0 :=
    (v.contMDiff_u_apply _).continuous.continuousAt
  have hS := tendsto_finsetSum (Finset.univ : Finset A) fun α _ ↦
    (continuousAt_cylinderPerturbation v i z α).add
      ((v.hasDerivAt_trivializationAt_segmentCylinderTerm w i z α).1.continuousAt.clm_apply
        (continuousAt_const (y := ((0, 1) : ℝ × ℝ))))
  -- The velocity and the Hamiltonian vector field are smooth curves in the tangent bundle.
  have hV : ContinuousAt (fun τ ↦ (trivializationAt E (TangentSpace I)
      (v.u 0 (x.domain.cylinderPoint i z))).continuousLinearMapAt ℝ
        (v.u τ (x.domain.cylinderPoint i z))
        (curveVelocity I (fun t ↦ v.u τ (x.domain.cylinderPoint i (z.1, t))) z.2)) 0 :=
    ((v.contMDiff_curveVelocity_cylinder i (φ := fun t ↦ (z.1, t))
      (contDiff_const.prodMk contDiff_id) z.2).continuous.continuousAt
        (x := 0)).continuousLinearMapAt_trivializationAt
  have hX : ContinuousAt (fun τ ↦ (trivializationAt E (TangentSpace I)
      (v.u 0 (x.domain.cylinderPoint i z))).continuousLinearMapAt ℝ
        (v.u τ (x.domain.cylinderPoint i z))
        (ω.hamiltonianVectorField (σ.flowLineHamiltonian (v.flowLine τ i) z)
          (v.u τ (x.domain.cylinderPoint i z)))) 0 :=
    (((v.contMDiff_hamiltonianVectorField_flowLine i z.1 z.2).continuous.comp
      (continuous_id.prodMk (v.contMDiff_u_apply _).continuous)).continuousAt
        (x := 0)).continuousLinearMapAt_trivializationAt
  refine ((hV.sub hX).add hS).congr ?_
  filter_upwards [hγ.preimage_mem_nhds ((trivializationAt E (TangentSpace I)
    (v.u 0 (x.domain.cylinderPoint i z))).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' _))] with τ hτ
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hτ]
  simp only [map_add, map_sub, LinearMap.coe_sum, Finset.sum_apply, map_sum, regCylinderTerm_def,
    LinearMap.add_apply, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']

end ThickenedTrajectory.Variation

end Floer

end SymplecticGeometry

end
