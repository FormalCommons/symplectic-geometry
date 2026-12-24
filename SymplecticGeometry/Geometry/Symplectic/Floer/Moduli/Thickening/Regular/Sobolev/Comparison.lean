/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderFrozenDeriv
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderMarkDeriv
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderStructureSplit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SphereFiniteTerm
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.LinearMap
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.SectionLinearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderFrozenTerm
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Basic

/-!
# The cylinder linearization as the covariant Floer linearization plus lower-order terms

Let `x` be a thickened Floer trajectory, `i` a cylinder of its domain, `z` a point of it, and `cov`
a torsion-free connection on `M`. Along a variation `v` of `x`, the linearization
`x.cylinderLinearization w v i z` of the thickened operator is intrinsic, since the operator
vanishes at `x`. This file compares it with Tau Ceti's covariant linearization
`TauCeti.SmoothTwoForm.floerLinearization` of the Floer operator, for the structure and the
Hamiltonian of the flow line `x.flowLine i`: the difference is a term of order zero, applied to
the variation of the map at the point, plus a term of finite rank, applied to the variation at
the extra marks and to the derivatives of the starting points of the flow lines and of the
vectors of the obstruction spaces.

## Main definitions and results

* `Floer.ThickenedTrajectory.cylinderFiniteTerm`: the term of finite rank, a continuous linear
  map, the sum of `cylinderStructureL` (`Sobolev/CylinderStructureTerm.lean`), of the frozen
  perturbation field `cylinderFrozenField` and of `cylinderMarkL`
  (`Sobolev/CylinderMarkDeriv.lean`).
* `Floer.ThickenedTrajectory.cylinderLinearization_eq_floerLinearization_add`: the cylinder
  linearization is `floerLinearization cov` applied to `v.cylinderVariation i`, plus the term of
  order zero `x.cylinderFrozenDeriv i z cov` applied to `v.cylinderVariation i z`, plus
  `cylinderFiniteTerm` of the variation at the extra marks, `deriv v.c 0` and `deriv v.e 0`.

The term of order zero is the covariant derivative in the target point of the frozen
perturbation terms. It depends on `cov`, as `floerLinearization cov` does at a map that does not
solve the unperturbed Floer equation; their sum does not, since the left side does not. No term
from a change of connection is needed.

## Proof

The cylinder linearization is the linearization of the family with the structure and the
Hamiltonian frozen at those of `x.flowLine i`, plus `Variation.cylinderStructureTerm`
(`Variation.cylinderLinearization_eq_sectionLinearization_add`). The frozen family is the Floer
operator of the maps `v.u τ` on the cylinder, plus the frozen perturbation terms, plus the mark
terms. The mark terms vanish at `τ = 0`, and their linearization is
`Variation.sectionLinearization_cylinderMarkTerms`. The sum of the first two vanishes at `τ = 0`
too, so its linearization is its covariant derivative for `cov`
(`CovariantDerivative.sectionLinearization_one_eq_alongCurve`), which splits into
`floerLinearization cov` (Tau Ceti's `TauCeti.SmoothTwoForm.alongCurve_floerOperator`) and the
derivative of the frozen perturbation terms (`alongCurve_cylinderFrozen_variation`). The
differentiability that these splittings ask for comes from Tau Ceti's
`TauCeti.SmoothTwoForm.mdifferentiableAt_floerOperator`, from
`CovariantDerivative.differentiableAt_sectionCoord_linearMap_apply_apply` for the frozen
perturbation terms, and from `Variation.hasDerivAt_trivializationAt_cylinderMarkTerms`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open AlgebraicTopology HomotopyGroup Set TauCeti TauCeti.Manifold Filter Bundle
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
  {β : CylinderClass (periodicSolutionLoop q.fst.val) (periodicSolutionLoop p.fst.val)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q β h 𝔰 A) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- **The term of finite rank of the cylinder linearization**, on the cylinder `i` at the point
of coordinates `z`, with `y = x.u (cylinderPoint i z)`: the continuous linear map of tangent
vectors `vs` of `M` at the values of `x.u` at the extra marks, directions `ċ` of the starting
points of the flow lines and directions `ė` of the vectors of the obstruction spaces whose value
is the sum of the motion of the structure and the Hamiltonian of the flow line in the direction
`ċ i` (`cylinderStructureL`), of the frozen perturbation field `x.cylinderFrozenField i z ė` at
`y`, and of the mark terms in the direction of the velocity of the marks (`cylinderMarkL`)
(`cylinderFiniteTerm_apply`). The vectors `vs` and the value are read in `E`, which is each
tangent space of `M` by definition, so that the map has an operator norm. -/
def cylinderFiniteTerm (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    (((x.extraMarks → E) × (Fin (x.domain.length + 1) → Fin n → ℝ)) × (∀ α : A, α.val.2.E)) →L[ℝ]
      E :=
  (x.cylinderStructureL w i z).comp
      ((ContinuousLinearMap.proj i).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))) +
    -- The field is valued in the tangent spaces, which are `E` only by definition, so the type of
    -- its value at `y` is given.
    (LinearMap.toContinuousLinearMap (show (∀ α : A, α.val.2.E) →ₗ[ℝ] E from
      LinearMap.proj (φ := fun y : M ↦ TangentSpace I y) (x.u (x.domain.cylinderPoint i z)) ∘ₗ
        x.cylinderFrozenField i z)).comp (ContinuousLinearMap.snd ℝ _ _) +
    (x.cylinderMarkL w i z).comp (ContinuousLinearMap.fst ℝ _ _)

/-- The value of the term of finite rank on a cylinder at `((vs, ċ), ė)`. -/
@[simp]
theorem cylinderFiniteTerm_apply (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ)
    (Q : ((x.extraMarks → E) × (Fin (x.domain.length + 1) → Fin n → ℝ)) × (∀ α : A, α.val.2.E)) :
    x.cylinderFiniteTerm w i z Q =
      -- The frozen field is valued in the tangent space, which `+` does not identify with `E` by
      -- itself, so the type of the first sum is given.
      HAdd.hAdd (α := E) (β := E) (x.cylinderStructureL w i z (Q.1.2 i))
          (x.cylinderFrozenField i z Q.2 (x.u (x.domain.cylinderPoint i z))) +
        x.cylinderMarkL w i z Q.1 :=
  (rfl)

variable {x}

/-! ### The comparison -/

namespace Variation

variable (v : x.Variation) (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ)

/-- The Floer part of the family with the frozen structure and Hamiltonian. -/
private def floerPart : ∀ τ, TangentSpace I (v.u τ (x.domain.cylinderPoint i z)) := fun τ ↦
  ω.floerOperator (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
    (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
    (fun z' ↦ v.u τ (x.domain.cylinderPoint i z')) z

/-- The frozen perturbation part of the family with the frozen structure and Hamiltonian. -/
private def frozenPart : ∀ τ, TangentSpace I (v.u τ (x.domain.cylinderPoint i z)) := fun τ ↦
  (∑ α : A, α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) (v.e τ α)
      (x.φ α) (v.u τ) i z) (1, 0) +
    (σ.J ((x.flowLine i).curve z.1)).toEndomorphism (v.u τ (x.domain.cylinderPoint i z))
      ((∑ α : A, α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α)
        (v.e τ α) (x.φ α) (v.u τ) i z) (0, 1))

/-- The mark part of the family with the frozen structure and Hamiltonian. -/
private def markPart : ∀ τ, TangentSpace I (v.u τ (x.domain.cylinderPoint i z)) := fun τ ↦
  (∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
      (x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
        (v.u τ (x.domain.cylinderPoint i z))).toLinearMap) i z) (1, 0) +
    (σ.J ((x.flowLine i).curve z.1)).toEndomorphism (v.u τ (x.domain.cylinderPoint i z))
      ((∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
        (x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
          (v.u τ (x.domain.cylinderPoint i z))).toLinearMap) i z) (0, 1))

/-- The family with the frozen structure and Hamiltonian is the sum of its three parts. -/
private theorem cylinderOperatorOfTerms_eq_parts :
    (fun τ ↦ x.domain.cylinderOperatorOfTerms σ (v.u τ) x.flowLine i z fun α ↦
      x.regCylinderTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) i z) =
      fun τ ↦ (v.floerPart i z τ + v.frozenPart i z τ) + v.markPart w i z τ := by
  funext τ
  simp only [TrajectoryDomain.cylinderOperatorOfTerms_def, regCylinderTerm_def,
    Finset.sum_add_distrib, LinearMap.add_apply, map_add, floerPart, frozenPart, markPart]
  abel

/-- The family of maps on the cylinder is `C²` at `(0, z)`. -/
private theorem contMDiffAt_uncurry_cylinder :
    ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2
      (Function.uncurry fun a z' ↦ v.u a (x.domain.cylinderPoint i z')) (0, z) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact ((v.contMDiff_cylinder i) (0, z)).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)

/-- The Floer part has a differentiable coordinate reading at `0`, and its covariant derivative
there is the covariant Floer linearization on the cylinder variation. -/
private theorem floerPart_spec
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y)) (htor : cov.IsTorsionFree) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E) (fun τ ↦ v.u τ (x.domain.cylinderPoint i z))
        (v.floerPart i z) (v.u 0 (x.domain.cylinderPoint i z))) 0 ∧
      CovariantDerivative.alongCurve cov (fun τ ↦ v.u τ (x.domain.cylinderPoint i z))
          (v.floerPart i z) 0 =
        ω.floerLinearization cov (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
          (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
          (fun z' ↦ x.u (x.domain.cylinderPoint i z')) (v.cylinderVariation i) z := by
  have hKs : MDifferentiableAt I I.tangent (fun y : M ↦
      (⟨y, ω.hamiltonianVectorField (fun _ ↦ (0 : ℝ)) y⟩ : TangentBundle I M))
      (v.u 0 (x.domain.cylinderPoint i z)) := by
    simp only [SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply]
    exact mdifferentiableAt_zeroSection ℝ (TangentSpace I : M → Type)
  have hξ : (fun w ↦ curveVelocity I (fun a ↦ v.u a (x.domain.cylinderPoint i w)) 0) =
      v.cylinderVariation i :=
    funext fun w ↦ (v.cylinderVariation_apply i w).symm
  have hu := v.contMDiffAt_uncurry_cylinder i z
  have hJ := (σ.J ((x.flowLine i).curve z.1)).mdifferentiableAt_toEndomorphism
    (v.u 0 (x.domain.cylinderPoint i z))
  have hKt := (σ.contMDiff_hamiltonianVectorField_flowLineHamiltonian (x.flowLine i) z
    (v.u 0 (x.domain.cylinderPoint i z))).mdifferentiableAt (by simp)
  unfold floerPart
  refine ⟨differentiableAt_sectionCoord _ _ (ω.mdifferentiableAt_floerOperator _ _ _ hu hJ hKs hKt)
    (FiberBundle.mem_baseSet_trivializationAt' _), ?_⟩
  rw [ω.alongCurve_floerOperator cov htor _ _ _ hu hJ hKs hKt, hξ, v.u_zero]

/-- The frozen perturbation part has a differentiable coordinate reading at `0`. -/
private theorem differentiableAt_sectionCoord_frozenPart :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E) (fun τ ↦ v.u τ (x.domain.cylinderPoint i z))
      (v.frozenPart i z) (v.u 0 (x.domain.cylinderPoint i z))) 0 := by
  have h : v.frozenPart i z =
      fun τ ↦ x.cylinderFrozenField i z (v.e τ) (v.u τ (x.domain.cylinderPoint i z)) := by
    funext τ
    simp only [frozenPart, cylinderFrozenField_apply,
      ThickeningDatum.cylinderPerturbation_eq_const _ _ _ _ (v.u τ)]
  rw [h]
  exact CovariantDerivative.differentiableAt_sectionCoord_linearMap_apply_apply _
    (fun e ↦ x.mdifferentiableAt_cylinderFrozenField i z e _)
    ((v.contMDiff_u_apply (x.domain.cylinderPoint i z)).mdifferentiableAt (by simp))
    ((v.contDiff_e.differentiable (by simp)) 0)

/-- The covariant derivative of the frozen perturbation part
(`alongCurve_cylinderFrozen_variation`). -/
private theorem alongCurve_frozenPart
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y)) :
    CovariantDerivative.alongCurve cov (fun τ ↦ v.u τ (x.domain.cylinderPoint i z))
        (v.frozenPart i z) 0 =
      x.cylinderFrozenDeriv i z cov (v.cylinderVariation i z) +
        x.cylinderFrozenField i z (deriv v.e 0) (x.u (x.domain.cylinderPoint i z)) := by
  unfold frozenPart
  exact x.alongCurve_cylinderFrozen_variation i z v cov

/-- The linearization of the mark part (`sectionLinearization_cylinderMarkTerms`). -/
private theorem sectionLinearization_markPart :
    sectionLinearization 𝓘(ℝ) (F := E) (E := fun y : M ↦ TangentSpace I y)
        (fun τ ↦ v.u τ (x.domain.cylinderPoint i z)) (v.markPart w i z) 0 (1 : ℝ) =
      x.cylinderMarkL w i z (fun p ↦ v.mapVariation p, deriv v.c 0) := by
  unfold markPart
  exact v.sectionLinearization_cylinderMarkTerms w i z

/-- The marks do not move at `x`, so the mark part vanishes at `0`. -/
private theorem markPart_zero : v.markPart w i z 0 = 0 := by
  have hm0 (α : A) z' (y : M) :
      x.markTerm w α (v.e 0 α) (v.u 0) (x.domain.simplexCoord (v.flowLine 0)) z' y = 0 := by
    rw [v.u_zero, v.flowLine_zero, markTerm_self]
  simp only [markPart, hm0, ContinuousLinearMap.toLinearMap_zero,
    TrajectoryDomain.segmentCylinderTerm_zero, Finset.sum_const_zero, LinearMap.zero_apply,
    map_zero, add_zero]

include w in
/-- The Floer part plus the frozen perturbation part vanishes at `0`. -/
private theorem floerPart_add_frozenPart_zero : v.floerPart i z 0 + v.frozenPart i z 0 = 0 := by
  have h := congrFun (v.cylinderOperatorOfTerms_eq_parts w i z) 0
  rw [v.markPart_zero, add_zero, v.flowLine_zero, v.u_zero, v.e_zero,
    x.cylinderOperatorOfTerms_regCylinderTerm_eq_zero w i z] at h
  exact h.symm

end Variation

/-- **The cylinder linearization is the covariant Floer linearization plus a term of order zero
and a term of finite rank.** Let `v` be a variation of `x`, `i` a cylinder of its domain, `z` a
point of it, and `cov` a torsion-free connection on `M`. Then `x.cylinderLinearization w v i z` is
`ω.floerLinearization cov`, for the structure and the Hamiltonian of the flow line `x.flowLine i`,
of the map `x.u` on the cylinder, applied to the cylinder variation `v.cylinderVariation i`, at
`z`, plus `x.cylinderFrozenDeriv i z cov` applied to `v.cylinderVariation i z`, plus
`x.cylinderFiniteTerm w i z` of the variation of the map at the extra marks, of `deriv v.c 0` and
of `deriv v.e 0`. -/
theorem cylinderLinearization_eq_floerLinearization_add (v : x.Variation)
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y)) (htor : cov.IsTorsionFree)
    (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    x.cylinderLinearization w v i z =
      -- The term of finite rank is valued in `E`, which `+` does not identify with the tangent
      -- space by itself, so the type of the last sum is given.
      HAdd.hAdd (α := E) (β := E)
        (ω.floerLinearization cov (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
            (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
            (fun z' ↦ x.u (x.domain.cylinderPoint i z')) (v.cylinderVariation i) z +
          x.cylinderFrozenDeriv i z cov (v.cylinderVariation i z))
        (x.cylinderFiniteTerm w i z ((fun p ↦ v.mapVariation p, deriv v.c 0), deriv v.e 0)) := by
  set γ : ℝ → M := fun τ ↦ v.u τ (x.domain.cylinderPoint i z)
  have hγ : MDifferentiableAt 𝓘(ℝ) I γ 0 :=
    (v.contMDiff_u_apply (x.domain.cylinderPoint i z)).mdifferentiableAt (by simp)
  have hbase : γ 0 ∈ (trivializationAt E (TangentSpace I) (γ 0)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' (γ 0)
  -- Differentiability of the three parts, read in the trivialization at `γ 0`.
  have toTriv (V : ∀ τ, TangentSpace I (γ τ))
      (hV : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ 0)) 0) :
      MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E)
        (fun τ ↦ (trivializationAt E (TangentSpace I) (γ 0) ⟨γ τ, V τ⟩).2) 0 :=
    ((mdifferentiableAt_totalSpace_iff _ _).1
      ((differentiableAt_sectionCoord_iff γ V hγ hbase).1 hV)).2
  have hFlc := (v.floerPart_spec i z cov htor).1
  have hPc := v.differentiableAt_sectionCoord_frozenPart i z
  have hFPc : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ
      (fun τ ↦ v.floerPart i z τ + v.frozenPart i z τ) (γ 0)) 0 := by
    rw [sectionCoord_fun_add]
    exact hFlc.add hPc
  have hMkd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E)
      (fun τ ↦ (trivializationAt E (TangentSpace I) (γ 0) ⟨γ τ, v.markPart w i z τ⟩).2) 0 :=
    (v.hasDerivAt_trivializationAt_cylinderMarkTerms w i z).differentiableAt.mdifferentiableAt
  have hMkc : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (v.markPart w i z) (γ 0)) 0 :=
    (differentiableAt_sectionCoord_iff γ _ hγ hbase).2
      ((mdifferentiableAt_totalSpace_iff _ _).2 ⟨hγ, hMkd⟩)
  have hd := toTriv _ (by rw [sectionCoord_fun_add]; exact hFPc.add hMkc)
  simp only [← congrFun (v.cylinderOperatorOfTerms_eq_parts w i z)] at hd
  -- The linearization of the frozen family splits along its parts.
  rw [v.cylinderLinearization_eq_sectionLinearization_add w i z hd,
    v.cylinderOperatorOfTerms_eq_parts w i z,
    sectionLinearization_add hγ.continuousAt (toTriv _ hFPc) hMkd]
  -- The sum of the two linearizations is applied to the unit vector of the tangent space of `ℝ`,
  -- which `rw` does not identify with `1 : ℝ`.
  erw [add_apply]
  rw [CovariantDerivative.sectionLinearization_one_eq_alongCurve cov hγ.continuousAt
      (v.floerPart_add_frozenPart_zero w i z),
    CovariantDerivative.alongCurve_add cov γ _ _ hFlc hPc, (v.floerPart_spec i z cov htor).2,
    v.alongCurve_frozenPart i z cov, v.sectionLinearization_markPart w i z,
    cylinderFiniteTerm_apply,
    ← v.cylinderStructureTerm_def]
  abel

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
