/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderFrozenDeriv
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderStructureSplit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.SphereFiniteTerm
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.LinearMap
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.SectionLinearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderFrozenTerm
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderMarkDeriv
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.FlowHamiltonianDeriv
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

* `Floer.ThickenedTrajectory.cylinderStructureL`: the motion of the structure and the Hamiltonian
  of the flow line, as a linear map of the direction of its starting point;
  `Floer.ThickenedTrajectory.Variation.cylinderStructureTerm` is its value along a variation.
* `Floer.ThickenedTrajectory.cylinderMarkL`: the mark terms in the direction of the velocity of
  the extra marks, as a linear map of the vectors at the extra marks and of the directions of the
  starting points of the flow lines.
* `Floer.ThickenedTrajectory.cylinderFiniteTerm`: the term of finite rank, the sum of
  `cylinderStructureL`, of the frozen perturbation field `cylinderFrozenField` and of
  `cylinderMarkL`.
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
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y (SmoothForm.isSmoothForm_of_leInfty ω 1)
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a}
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q β h 𝔰 A) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- **The motion of the structure and the Hamiltonian of a flow line, as a linear map.** On the
cylinder `i` at the point of coordinates `z`, with `y = x.u (cylinderPoint i z)`: the linear map
`ċ ↦ J̇ (∂ₜ u - X_H(y) + S (0, 1)) - J_y Ẋ` of the directions `ċ` of the starting point of the flow
line `x.flowLine i`, with `J̇ = σ.flowStructureDeriv z.1 y (x.flowLine i 0) ċ` and
`Ẋ = σ.flowHamiltonianVectorFieldDeriv z.1 z.2 y (x.flowLine i 0) ċ` the derivatives of the
structure and of the Hamiltonian vector field at `y`, `J_y` and `X_H` the structure and the
Hamiltonian vector field of `x.flowLine i` at `z`, `∂ₜ u` the velocity of
`t ↦ x.u (cylinderPoint i (z.1, t))` at `z.2`, and `S` the sum of the regular terms of `x` at `z`.
Along a variation `v` it gives `v.cylinderStructureTerm w i z` on `deriv v.c 0 i`
(`Variation.cylinderStructureTerm_eq_cylinderStructureL`). -/
def cylinderStructureL (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    (Fin n → ℝ) →L[ℝ] E :=
  (ContinuousLinearMap.apply ℝ E
      (show E from curveVelocity I (fun t ↦ x.u (x.domain.cylinderPoint i (z.1, t))) z.2 -
        ω.hamiltonianVectorField (σ.flowLineHamiltonian (x.flowLine i) z)
          (x.u (x.domain.cylinderPoint i z)) +
        (∑ α, x.regCylinderTerm w α (x.e α) x.u (x.domain.simplexCoord x.flowLine) i z)
          (0, 1))).comp
      (σ.flowStructureDeriv z.1 (x.u (x.domain.cylinderPoint i z)) (x.flowLine i 0)) -
    (show (Fin n → ℝ) →L[ℝ] E from
      ((σ.J ((x.flowLine i).curve z.1)).toEndomorphism (x.u (x.domain.cylinderPoint i z))).comp
      (σ.flowHamiltonianVectorFieldDeriv z.1 z.2 (x.u (x.domain.cylinderPoint i z))
        (x.flowLine i 0)))

/-- The value of the motion of the structure and the Hamiltonian of a flow line in a direction
`ċ`. -/
theorem cylinderStructureL_apply (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) (ċ : Fin n → ℝ) :
    x.cylinderStructureL w i z ċ =
      -- `J̇` is valued in `E` and `J_y` in the tangent space, so the type of the difference is
      -- given.
      HSub.hSub (α := TangentSpace I (x.u (x.domain.cylinderPoint i z)))
        (σ.flowStructureDeriv z.1 (x.u (x.domain.cylinderPoint i z)) (x.flowLine i 0) ċ
          (curveVelocity I (fun t ↦ x.u (x.domain.cylinderPoint i (z.1, t))) z.2 -
            ω.hamiltonianVectorField (σ.flowLineHamiltonian (x.flowLine i) z)
              (x.u (x.domain.cylinderPoint i z)) +
            (∑ α, x.regCylinderTerm w α (x.e α) x.u (x.domain.simplexCoord x.flowLine) i z)
              (0, 1)))
        ((σ.J ((x.flowLine i).curve z.1)).toEndomorphism (x.u (x.domain.cylinderPoint i z))
          (σ.flowHamiltonianVectorFieldDeriv z.1 z.2 (x.u (x.domain.cylinderPoint i z))
            (x.flowLine i 0) ċ)) :=
  (rfl)

variable {x} in
/-- Along a variation `v`, the motion of the structure and the Hamiltonian on a cylinder is
`x.cylinderStructureL w i z` on the derivative of the starting point of the flow line. -/
theorem Variation.cylinderStructureTerm_eq_cylinderStructureL (v : x.Variation)
    (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    v.cylinderStructureTerm w i z = x.cylinderStructureL w i z (deriv v.c 0 i) := by
  rw [cylinderStructureTerm_def, cylinderStructureL_apply]

/-- **The mark terms in the direction of the velocity of the marks, as a linear map.** On the
cylinder `i` at the point of coordinates `z`, with `y = x.u (cylinderPoint i z)` and `J_y` the
structure of `x.flowLine i` at `z.1` there: the linear map of the tangent vectors `vs` of `M` at
the values of `x.u` at the extra marks and of the directions `ċ` of the starting points of the
flow lines whose value is `T (1, 0) + J_y (T (0, 1))`, where `T` is the sum over the data `α` of
the readings on the cylinder of the mark terms of `x.e α` in the directions
`markVelocity x α (vs, ċ)`. -/
def cylinderMarkL (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    ((∀ z : x.extraMarks, TangentSpace I (x.u z)) × (Fin (x.domain.length + 1) → Fin n → ℝ))
      →ₗ[ℝ] TangentSpace I (x.u (x.domain.cylinderPoint i z)) where
  toFun P :=
    (∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
        (x.markTermIn w α (x.e α) z' (x.u (x.domain.cylinderPoint i z))
          (x.markVelocity α P)).toLinearMap) i z) (1, 0) +
      (σ.J ((x.flowLine i).curve z.1)).toEndomorphism (x.u (x.domain.cylinderPoint i z))
        ((∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
          (x.markTermIn w α (x.e α) z' (x.u (x.domain.cylinderPoint i z))
            (x.markVelocity α P)).toLinearMap) i z) (0, 1))
  map_add' P P' := by
    simp only [map_add, ContinuousLinearMap.toLinearMap_add,
      TrajectoryDomain.segmentCylinderTerm_add, Finset.sum_add_distrib, LinearMap.add_apply]
    abel
  map_smul' t P := by
    simp only [map_smul, ContinuousLinearMap.toLinearMap_smul,
      TrajectoryDomain.segmentCylinderTerm_smul, ← Finset.smul_sum, LinearMap.smul_apply,
      RingHom.id_apply, smul_add]

/-- The value of the mark terms in the direction of the velocity of the marks on a cylinder. -/
@[simp]
theorem cylinderMarkL_apply (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ)
    (P : (∀ z : x.extraMarks, TangentSpace I (x.u z)) × (Fin (x.domain.length + 1) → Fin n → ℝ)) :
    x.cylinderMarkL w i z P =
      (∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
          (x.markTermIn w α (x.e α) z' (x.u (x.domain.cylinderPoint i z))
            (x.markVelocity α P)).toLinearMap) i z) (1, 0) +
        (σ.J ((x.flowLine i).curve z.1)).toEndomorphism (x.u (x.domain.cylinderPoint i z))
          ((∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
            (x.markTermIn w α (x.e α) z' (x.u (x.domain.cylinderPoint i z))
              (x.markVelocity α P)).toLinearMap) i z) (0, 1)) :=
  (rfl)

/-- **The term of finite rank of the cylinder linearization**, on the cylinder `i` at the point
of coordinates `z`, with `y = x.u (cylinderPoint i z)`: the linear map of tangent vectors `vs` of
`M` at the values of `x.u` at the extra marks, directions `ċ` of the starting points of the flow
lines and directions `ė` of the vectors of the obstruction spaces whose value is the sum of the
motion of the structure and the Hamiltonian of the flow line in the direction `ċ i`
(`cylinderStructureL`), of the frozen perturbation field `x.cylinderFrozenField i z ė` at `y`, and
of the mark terms in the direction of the velocity of the marks (`cylinderMarkL`)
(`cylinderFiniteTerm_apply`). -/
def cylinderFiniteTerm (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    (((∀ z : x.extraMarks, TangentSpace I (x.u z)) × (Fin (x.domain.length + 1) → Fin n → ℝ)) ×
      (∀ α : A, α.val.2.E)) →ₗ[ℝ] TangentSpace I (x.u (x.domain.cylinderPoint i z)) :=
  (x.cylinderStructureL w i z).toLinearMap ∘ₗ LinearMap.proj i ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ
      LinearMap.fst ℝ _ _ +
    (LinearMap.proj (φ := fun y : M ↦ TangentSpace I y) (x.u (x.domain.cylinderPoint i z)) ∘ₗ
      x.cylinderFrozenField i z) ∘ₗ LinearMap.snd ℝ _ _ +
    x.cylinderMarkL w i z ∘ₗ LinearMap.fst ℝ _ _

/-- The value of the term of finite rank on a cylinder at `((vs, ċ), ė)`. -/
@[simp]
theorem cylinderFiniteTerm_apply (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ)
    (Q : ((∀ z : x.extraMarks, TangentSpace I (x.u z)) ×
      (Fin (x.domain.length + 1) → Fin n → ℝ)) × (∀ α : A, α.val.2.E)) :
    x.cylinderFiniteTerm w i z Q =
      -- The first term is valued in `E` and the others in the tangent space, so the type of the
      -- sum is given.
      HAdd.hAdd (α := TangentSpace I (x.u (x.domain.cylinderPoint i z)))
        (β := TangentSpace I (x.u (x.domain.cylinderPoint i z)))
        (x.cylinderStructureL w i z (Q.1.2 i))
        (x.cylinderFrozenField i z Q.2 (x.u (x.domain.cylinderPoint i z))) +
        x.cylinderMarkL w i z Q.1 :=
  (rfl)

variable {x}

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
      ω.floerLinearization cov (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
          (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
          (fun z' ↦ x.u (x.domain.cylinderPoint i z')) (v.cylinderVariation i) z +
        x.cylinderFrozenDeriv i z cov (v.cylinderVariation i z) +
        x.cylinderFiniteTerm w i z ((fun p ↦ v.mapVariation p, deriv v.c 0), deriv v.e 0) := by
  set γ : ℝ → M := fun τ ↦ v.u τ (x.domain.cylinderPoint i z) with hγ_def
  have hγ : MDifferentiableAt 𝓘(ℝ) I γ 0 :=
    (v.contMDiff_u_apply (x.domain.cylinderPoint i z)).mdifferentiableAt (by simp)
  have hbase : γ 0 ∈ (trivializationAt E (TangentSpace I) (γ 0)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' (γ 0)
  -- The three parts of the family with the frozen structure and Hamiltonian.
  set Fl : ∀ τ, TangentSpace I (γ τ) := fun τ ↦
    ω.floerOperator (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
      (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
      (fun z' ↦ v.u τ (x.domain.cylinderPoint i z')) z with hFl_def
  set P : ∀ τ, TangentSpace I (γ τ) := fun τ ↦
    (∑ α : A, α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) (v.e τ α)
        (x.φ α) (v.u τ) i z) (1, 0) +
      (σ.J ((x.flowLine i).curve z.1)).toEndomorphism (γ τ)
        ((∑ α : A, α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α)
          (v.e τ α) (x.φ α) (v.u τ) i z) (0, 1)) with hP_def
  set Mk : ∀ τ, TangentSpace I (γ τ) := fun τ ↦
    (∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
        (x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
          (γ τ)).toLinearMap) i z) (1, 0) +
      (σ.J ((x.flowLine i).curve z.1)).toEndomorphism (γ τ)
        ((∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z' ↦
          (x.markTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) z'
            (γ τ)).toLinearMap) i z) (0, 1)) with hMk_def
  have hsplit : (fun τ ↦ x.domain.cylinderOperatorOfTerms σ (v.u τ) x.flowLine i z fun α ↦
      x.regCylinderTerm w α (v.e τ α) (v.u τ) (x.domain.simplexCoord (v.flowLine τ)) i z) =
      fun τ ↦ (Fl τ + P τ) + Mk τ := by
    funext τ
    simp only [TrajectoryDomain.cylinderOperatorOfTerms_def, regCylinderTerm_def,
      Finset.sum_add_distrib, LinearMap.add_apply, map_add, Fl, P, Mk, γ]
    abel
  -- The Floer part is differentiable along `γ`.
  have hu : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2
      (Function.uncurry fun a z' ↦ v.u a (x.domain.cylinderPoint i z')) (0, z) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact ((v.contMDiff_cylinder i) (0, z)).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)
  have hJ := (σ.J ((x.flowLine i).curve z.1)).mdifferentiableAt_toEndomorphism (γ 0)
  have hKs : MDifferentiableAt I I.tangent (fun y : M ↦
      (⟨y, ω.hamiltonianVectorField (fun _ ↦ (0 : ℝ)) y⟩ : TangentBundle I M)) (γ 0) := by
    simp only [SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply]
    exact mdifferentiableAt_zeroSection ℝ (TangentSpace I : M → Type)
  have hKt : MDifferentiableAt I I.tangent (fun y : M ↦
      (⟨y, ω.hamiltonianVectorField (σ.flowLineHamiltonian (x.flowLine i) z) y⟩ :
        TangentBundle I M)) (γ 0) := by
    have h := ((v.contMDiff_hamiltonianVectorField_flowLine i z.1 z.2).comp
      ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id) (γ 0)).mdifferentiableAt (by simp)
    simpa only [Function.comp_def, v.flowLine_zero, id, Prod.mk.eta] using h
  have hFl : MDifferentiableAt 𝓘(ℝ) I.tangent (fun τ ↦ TotalSpace.mk' E (γ τ) (Fl τ)) 0 :=
    ω.mdifferentiableAt_floerOperator _ _ _ hu hJ hKs hKt
  -- Differentiability of the three parts, read in the trivialization at `γ 0`.
  have toTriv (V : ∀ τ, TangentSpace I (γ τ))
      (hV : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ 0)) 0) :
      MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E)
        (fun τ ↦ (trivializationAt E (TangentSpace I) (γ 0) ⟨γ τ, V τ⟩).2) 0 :=
    ((mdifferentiableAt_totalSpace_iff _ _).1
      ((differentiableAt_sectionCoord_iff γ V hγ hbase).1 hV)).2
  have hFlc : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ Fl (γ 0)) 0 :=
    differentiableAt_sectionCoord γ Fl hFl hbase
  have hPeq : P = fun τ ↦ x.cylinderFrozenField i z (v.e τ) (γ τ) := by
    funext τ
    simp only [P, γ, cylinderFrozenField_apply, ThickeningDatum.cylinderPerturbation_eq_const _ _ _ _
      (v.u τ)]
  have hPc : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ P (γ 0)) 0 := by
    rw [hPeq]
    exact CovariantDerivative.differentiableAt_sectionCoord_linearMap_apply_apply _
      (fun e ↦ x.mdifferentiableAt_cylinderFrozenField i z e _) hγ
      ((v.contDiff_e.differentiable (by simp)) 0)
  have hFPc : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun τ ↦ Fl τ + P τ) (γ 0)) 0 := by
    rw [sectionCoord_fun_add]
    exact hFlc.add hPc
  have hMkd := v.hasDerivAt_trivializationAt_cylinderMarkTerms w i z
  have hMkc : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ Mk (γ 0)) 0 :=
    (differentiableAt_sectionCoord_iff γ Mk hγ hbase).2
      ((mdifferentiableAt_totalSpace_iff _ _).2 ⟨hγ, hMkd.differentiableAt.mdifferentiableAt⟩)
  have hFrozenc : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ (fun τ ↦ (Fl τ + P τ) + Mk τ) (γ 0)) 0 := by
    rw [sectionCoord_fun_add]
    exact hFPc.add hMkc
  -- The marks do not move at `x`, so the mark part vanishes at `τ = 0`; so does the family.
  have hMk0 : Mk 0 = 0 := by
    have hm0 (α : A) z' (y : M) :
        x.markTerm w α (v.e 0 α) (v.u 0) (x.domain.simplexCoord (v.flowLine 0)) z' y = 0 := by
      rw [v.u_zero, v.flowLine_zero, markTerm_self]
    simp only [Mk, hm0, ContinuousLinearMap.toLinearMap_zero,
      TrajectoryDomain.segmentCylinderTerm_zero, Finset.sum_const_zero, LinearMap.zero_apply,
      map_zero, add_zero]
  have hF0 : (Fl 0 + P 0) + Mk 0 = 0 := by
    rw [← congrFun hsplit 0, v.flowLine_zero, v.u_zero, v.e_zero]
    exact x.cylinderOperatorOfTerms_regCylinderTerm_eq_zero w i z
  rw [hMk0, add_zero] at hF0
  have hd := toTriv _ hFrozenc
  simp only [← congrFun hsplit] at hd
  rw [v.cylinderLinearization_eq_sectionLinearization_add w i z hd, hsplit,
    sectionLinearization_add hγ.continuousAt (toTriv _ hFPc) hMkd.differentiableAt.mdifferentiableAt]
  -- The sum of the two linearizations is applied to the unit vector of the tangent space of `ℝ`,
  -- which `rw` does not identify with `1 : ℝ`.
  erw [add_apply]
  rw [CovariantDerivative.sectionLinearization_one_eq_alongCurve cov hγ.continuousAt hF0,
    CovariantDerivative.alongCurve_add cov γ Fl P hFlc hPc,
    ω.alongCurve_floerOperator cov htor _ _ _ hu hJ hKs hKt,
    x.alongCurve_cylinderFrozen_variation i z v cov, v.sectionLinearization_cylinderMarkTerms w i z]
  -- Collect the terms: the velocity field of the family is the cylinder variation, and the
  -- velocity of the marks is `markVelocity` of the variation at the extra marks.
  have hξ : (fun w ↦ curveVelocity I (fun a ↦ v.u a (x.domain.cylinderPoint i w)) 0) =
      v.cylinderVariation i :=
    funext fun w ↦ (v.cylinderVariation_apply i w).symm
  simp only [v.markVelocity_eq]
  rw [hξ, v.u_zero, cylinderFiniteTerm_apply, cylinderMarkL_apply,
    ← v.cylinderStructureTerm_eq_cylinderStructureL]
  abel

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
