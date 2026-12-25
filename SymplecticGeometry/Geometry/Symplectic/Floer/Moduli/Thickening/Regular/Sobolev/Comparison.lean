/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderFrozenDeriv
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderMarkDeriv
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderStructureSplit
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.LinearMap
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.SectionLinearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderFrozenTerm
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.Manifold
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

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
  perturbation field at the point, `cylinderFrozenFieldL`, and of `cylinderMarkL`
  (`Sobolev/CylinderMarkDeriv.lean`).
* `Floer.ThickenedTrajectory.cylinderLinearization_eq_floerLinearization_add`: the cylinder
  linearization is `floerLinearization cov` applied to `v.cylinderVariation i`, plus the term of
  order zero `x.cylinderFrozenDeriv i z cov` applied to `v.cylinderVariation i z`, plus
  `cylinderFiniteTerm` of the variation at the extra marks, `deriv v.χ 0` and `deriv v.e 0`.
* `Floer.ThickenedTrajectory.exists_cylinderFiniteTerm_eq_zero`: the term of finite rank is the
  zero map for `|s|` large; it has period one in `t` (`cylinderFiniteTerm_add_one`) and is smooth
  along the cylinder into the tangent bundle on each vector
  (`contMDiff_cylinderFiniteTerm_tangentBundle`).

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
`differentiableAt_sectionCoord_cylinderFrozen_variation` for the frozen perturbation terms, and
from `Variation.hasDerivAt_trivializationAt_cylinderMarkTerms`.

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
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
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
    (x.cylinderFrozenFieldL i z).comp (ContinuousLinearMap.snd ℝ _ _) +
    (x.cylinderMarkL w i z).comp (ContinuousLinearMap.fst ℝ _ _)

/-- The value of the term of finite rank on a cylinder at `((vs, ċ), ė)`. -/
@[simp]
theorem cylinderFiniteTerm_apply (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ)
    (Q : ((x.extraMarks → E) × (Fin (x.domain.length + 1) → Fin n → ℝ)) × (∀ α : A, α.val.2.E)) :
    x.cylinderFiniteTerm w i z Q =
      x.cylinderStructureL w i z (Q.1.2 i) + x.cylinderFrozenFieldL i z Q.2 +
        x.cylinderMarkL w i z Q.1 :=
  (rfl)

/-- The term of finite rank on a cylinder has period one in `t`, as each of its three parts
does. -/
@[simp]
theorem cylinderFiniteTerm_add_one (i : Fin (x.domain.length + 1)) (s t : ℝ) :
    x.cylinderFiniteTerm w i (s, t + 1) = x.cylinderFiniteTerm w i (s, t) := by
  refine ContinuousLinearMap.ext fun Q ↦ ?_
  rw [cylinderFiniteTerm_apply, cylinderFiniteTerm_apply, cylinderStructureL_add_one,
    cylinderFrozenFieldL_add_one, cylinderMarkL_add_one]

/-- The term of finite rank on a cylinder is the zero map at every point where its three parts
are. -/
theorem cylinderFiniteTerm_eq_zero {i : Fin (x.domain.length + 1)} {z : ℝ × ℝ}
    (hJ : x.cylinderStructureL w i z = 0) (hP : x.cylinderFrozenField i z = 0)
    (hm : x.cylinderMarkL w i z = 0) : x.cylinderFiniteTerm w i z = 0 := by
  refine ContinuousLinearMap.ext fun Q ↦ ?_
  rw [cylinderFiniteTerm_apply, hJ, hm, cylinderFrozenFieldL_apply, hP]
  simp only [zero_apply, LinearMap.zero_apply, Pi.zero_apply]
  -- The zeros are those of the tangent space at the point and of `E`, which agree by definition.
  exact (add_zero _).trans (add_zero _)

/-- **The term of finite rank vanishes near `+∞`**: for `s` large,
`x.cylinderFiniteTerm w i (s, t)` is the zero map for every `t`, since its three parts are
(`eventually_cylinderStructureL_eq_zero_atTop`, `eventually_cylinderFrozenField_eq_zero_atTop`,
`eventually_cylinderMarkL_eq_zero_atTop`). -/
theorem eventually_cylinderFiniteTerm_eq_zero_atTop (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s in atTop, ∀ t, x.cylinderFiniteTerm w i (s, t) = 0 := by
  filter_upwards [x.eventually_cylinderStructureL_eq_zero_atTop w i,
    x.eventually_cylinderFrozenField_eq_zero_atTop i,
    x.eventually_cylinderMarkL_eq_zero_atTop w i] with s hJ hP hm t
  exact x.cylinderFiniteTerm_eq_zero w (hJ t) (hP t) (hm t)

/-- **The term of finite rank vanishes near `-∞`**: for `-s` large,
`x.cylinderFiniteTerm w i (s, t)` is the zero map for every `t`. -/
theorem eventually_cylinderFiniteTerm_eq_zero_atBot (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s in atBot, ∀ t, x.cylinderFiniteTerm w i (s, t) = 0 := by
  filter_upwards [x.eventually_cylinderStructureL_eq_zero_atBot w i,
    x.eventually_cylinderFrozenField_eq_zero_atBot i,
    x.eventually_cylinderMarkL_eq_zero_atBot w i] with s hJ hP hm t
  exact x.cylinderFiniteTerm_eq_zero w (hJ t) (hP t) (hm t)

/-- **The term of finite rank vanishes outside a compact part of the cylinder**: there is `R` such
that `x.cylinderFiniteTerm w i z` is the zero map whenever `R ≤ |z.1|`. -/
theorem exists_cylinderFiniteTerm_eq_zero (i : Fin (x.domain.length + 1)) :
    ∃ R : ℝ, ∀ z : ℝ × ℝ, R ≤ |z.1| → x.cylinderFiniteTerm w i z = 0 := by
  obtain ⟨R₁, h₁⟩ := eventually_atTop.1 (x.eventually_cylinderFiniteTerm_eq_zero_atTop w i)
  obtain ⟨R₂, h₂⟩ := eventually_atBot.1 (x.eventually_cylinderFiniteTerm_eq_zero_atBot w i)
  refine ⟨max R₁ (-R₂), fun z hz ↦ ?_⟩
  rcases le_abs'.1 hz with h | h
  · exact h₂ z.1 (by linarith [le_max_right R₁ (-R₂)]) z.2
  · exact h₁ z.1 (le_of_max_le_left h) z.2

/-- **The term of finite rank is smooth along the cylinder.** For fixed `Q = ((vs, ċ), ė)`, the
map that sends coordinates `z` on the cylinder `i` to the vector `x.cylinderFiniteTerm w i z Q` at
the point `x.u (cylinderPoint i z)` is smooth from `ℝ × ℝ` to the tangent bundle of `M`. -/
theorem contMDiff_cylinderFiniteTerm_tangentBundle (i : Fin (x.domain.length + 1))
    (Q : ((x.extraMarks → E) × (Fin (x.domain.length + 1) → Fin n → ℝ)) ×
      (∀ α : A, α.val.2.E)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞) fun z : ℝ × ℝ ↦
      (⟨x.u (x.domain.cylinderPoint i z), x.cylinderFiniteTerm w i z Q⟩ :
        TangentBundle I M) := by
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) fun z ↦ x.u (x.domain.cylinderPoint i z) := by
    simpa only [PreTrajectory.cylinderMap_def] using x.contMDiff_cylinderMap i
  have hP := (x.contMDiff_uncurry_cylinderFrozenField i Q.2).comp (contMDiff_id.prodMk hu)
  refine ((ContMDiff.add_sectionAlong (x.contMDiff_cylinderStructureL_tangentBundle w i (Q.1.2 i))
    hP).add_sectionAlong (x.contMDiff_cylinderMarkL_tangentBundle w i Q.1)).congr fun z ↦ ?_
  rw [cylinderFiniteTerm_apply, cylinderFrozenFieldL_apply]
  -- The frozen field is read at the components of `(z, x.u (cylinderPoint i z))`, and the sums are
  -- taken in the tangent space on one side and in `E` on the other, which agree by definition.
  rfl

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
  have hKs := (ω.contMDiff_hamiltonianVectorField_const 0 (n := 1)
    (v.u 0 (x.domain.cylinderPoint i z))).mdifferentiableAt (by simp)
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
      x.cylinderMarkL w i z (fun p ↦ v.mapVariation p, deriv v.χ 0) := by
  unfold markPart
  exact v.sectionLinearization_cylinderMarkTerms w i z

/-- The Floer part plus the frozen perturbation part vanishes at `0`. -/
private theorem floerPart_add_frozenPart_zero : v.floerPart i z 0 + v.frozenPart i z 0 = 0 := by
  have h := x.floerOperator_add_cylinderFrozenField_eq_zero i z
  rw [← v.u_zero, ← v.e_zero, cylinderFrozenField_apply_cylinderPoint] at h
  exact h

end Variation

/-- **The cylinder linearization is the covariant Floer linearization plus a term of order zero
and a term of finite rank.** Let `v` be a variation of `x`, `i` a cylinder of its domain, `z` a
point of it, and `cov` a torsion-free connection on `M`. Then `x.cylinderLinearization w v i z` is
`ω.floerLinearization cov`, for the structure and the Hamiltonian of the flow line `x.flowLine i`,
of the map `x.u` on the cylinder, applied to the cylinder variation `v.cylinderVariation i`, at
`z`, plus `x.cylinderFrozenDeriv i z cov` applied to `v.cylinderVariation i z`, plus
`x.cylinderFiniteTerm w i z` of the variation of the map at the extra marks, of `deriv v.χ 0` and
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
        (x.cylinderFiniteTerm w i z ((fun p ↦ v.mapVariation p, deriv v.χ 0), deriv v.e 0)) := by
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
  have hPc : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (v.frozenPart i z) (γ 0)) 0 := by
    unfold Variation.frozenPart
    exact differentiableAt_sectionCoord_cylinderFrozen_variation i z v
  have hFPc : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ
      (fun τ ↦ v.floerPart i z τ + v.frozenPart i z τ) (γ 0)) 0 := by
    rw [sectionCoord_fun_add]
    exact hFlc.add hPc
  have hMkd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E)
      (fun τ ↦ (trivializationAt E (TangentSpace I) (γ 0) ⟨γ τ, v.markPart w i z τ⟩).2) 0 :=
    (v.hasDerivAt_trivializationAt_cylinderMarkTerms w i z).differentiableAt.mdifferentiableAt
  -- The linearization of the frozen family splits along its parts.
  rw [v.cylinderLinearization_eq_sectionLinearization_add w i z,
    v.cylinderOperatorOfTerms_eq_parts w i z,
    sectionLinearization_add hγ.continuousAt (toTriv _ hFPc) hMkd]
  -- The sum of the two linearizations is applied to the unit vector of the tangent space of `ℝ`,
  -- which `rw` does not identify with `1 : ℝ`.
  erw [add_apply]
  rw [CovariantDerivative.sectionLinearization_one_eq_alongCurve cov hγ.continuousAt
      (v.floerPart_add_frozenPart_zero i z),
    CovariantDerivative.alongCurve_add cov γ _ _ hFlc hPc, (v.floerPart_spec i z cov htor).2,
    v.alongCurve_frozenPart i z cov, v.sectionLinearization_markPart w i z,
    cylinderFiniteTerm_apply, cylinderFrozenFieldL_apply,
    ← v.cylinderStructureTerm_def]
  abel

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
