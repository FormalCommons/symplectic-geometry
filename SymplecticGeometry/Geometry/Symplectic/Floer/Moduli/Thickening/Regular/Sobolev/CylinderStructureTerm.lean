/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.HamiltonianDeriv
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.StructureDeriv
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.ChartRegularity
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineHamiltonian
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderFrozenTerm
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The motion of the structure and the Hamiltonian on a cylinder of a variation

Let `v` be a variation of a thickened Floer trajectory `x`. On the cylinder `i`, the thickened
operator `TrajectoryDomain.cylinderOperatorOfTerms` of `v` at time `τ` uses the structure
`J_τ = σ.J ((v.flowLine τ i).curve s)` and the Hamiltonian `σ.flowLineHamiltonian (v.flowLine τ i)`
of the flow line of the cylinder at that time, both of which move with `τ`. Differentiating the
operator at `τ = 0`, the motion of these two data contributes, at the point of coordinates
`z = (s, t)` and with `q = x.u (cylinderPoint i z)`, the vector
`J̇ (∂ₜ u - X_H(q) + S (0, 1)) - J_q Ẋ`, where `J̇` and `Ẋ` are the derivatives at `τ = 0` of the
structure at `q` and of the Hamiltonian vector field at `q`
(`Floer.ThickenedTrajectory.Variation.hasDerivAt_toEndomorphism_J_flowLine`,
`Floer.ThickenedTrajectory.Variation.hasDerivAt_hamiltonianVectorField_flowLine`), `S` is the sum
of the regular terms of `x` and `J_q`, `X_H` are the structure and the Hamiltonian vector field of
`x.flowLine i`. This file names this vector and shows that it vanishes near both ends of the
cylinder.

## Main definitions

* `Floer.ThickenedTrajectory.cylinderStructureL`: the vector above as a continuous linear map of
  the direction `ċ` of the starting point of the flow line, in place of `deriv v.χ 0 i`, written
  with the structure, the Hamiltonian and the velocity `∂ₜ` as
  `TauCeti.SmoothTwoForm.floerOperator` writes them in `TrajectoryDomain.cylinderOperatorOfTerms`.
* `Floer.ThickenedTrajectory.Variation.cylinderStructureTerm`: the vector above, the value of
  `cylinderStructureL` on `deriv v.χ 0 i`.

## Main results

* `Floer.ThickenedTrajectory.cylinderStructureL_eq_zero`: the map is `0` at every point where
  `J̇` and `Ẋ` both vanish in every direction.
* `Floer.ThickenedTrajectory.eventually_cylinderStructureL_eq_zero_atTop`,
  `Floer.ThickenedTrajectory.eventually_cylinderStructureL_eq_zero_atBot`: the map is `0` at
  `(s, t)` for `s` (respectively `-s`) large, uniformly in `t`, since `J̇` and `Ẋ` vanish there in
  every direction (`Floer.JHSimplex.eventually_flowStructureDeriv_eq_zero_atTop`,
  `Floer.JHSimplex.eventually_flowHamiltonianVectorFieldDeriv_eq_zero_atTop` and their versions
  at `-∞`). The vector `Floer.ThickenedTrajectory.Variation.cylinderStructureTerm` is a value
  of this map, so it vanishes there too.
* `Floer.ThickenedTrajectory.contMDiff_cylinderStructureL_tangentBundle`: for a fixed direction
  `ċ`, the vector `x.cylinderStructureL w i z ċ` at `x.u (cylinderPoint i z)` is smooth in `z` as
  a map into the tangent bundle of `M`. Each factor moves smoothly with `z`: the velocity `∂ₜ u`
  (`ContMDiffAt.contMDiffAt_curveVelocity_snd`), the Hamiltonian vector field of the flow line
  (`Floer.JHSimplex.contMDiff_uncurry_hamiltonianVectorField_flowLineHamiltonian`), the regular
  terms on a fixed vector, whose mark terms vanish along `x.u`
  (`Floer.ThickenedTrajectory.regCylinderTerm_self`,
  `Floer.ThickeningDatum.contMDiff_uncurry_cylinderPerturbation_tangentBundle`), the structure
  of the flow line (`Floer.JHSimplex.contMDiff_toEndomorphism_J_flowLine`), and the two
  derivatives, jointly in the time and the point
  (`Floer.JHSimplex.contMDiff_flowStructureDeriv_prod`,
  `Floer.JHSimplex.contMDiff_flowHamiltonianVectorFieldDeriv`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open AlgebraicTopology HomotopyGroup Filter TauCeti TauCeti.Manifold
open scoped Manifold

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
  (x : ThickenedTrajectory σ p q β h 𝔰 A)

/-- **The motion of the structure and the Hamiltonian of a flow line, as a linear map.** On the
cylinder `i` at the point of coordinates `z`, with `y = x.u (cylinderPoint i z)`: the continuous
linear map `ċ ↦ J̇ (∂ₜ u - X_H(y) + S (0, 1)) - J_y Ẋ` of the directions `ċ` of the starting point
of the flow line `x.flowLine i`, with `J̇ = σ.flowStructureDeriv z.1 y (x.flowLine i 0) ċ` and
`Ẋ = σ.flowHamiltonianVectorFieldDeriv z.1 z.2 y (x.flowLine i 0) ċ` the derivatives of the
structure and of the Hamiltonian vector field at `y`, `J_y` and `X_H` the structure and the
Hamiltonian vector field of `x.flowLine i` at `z`, `∂ₜ u` the velocity of
`t ↦ x.u (cylinderPoint i (z.1, t))` at `z.2`, and `S` the sum of the regular terms of `x` at
`z`. It is valued in `E`, which is the tangent space of `M` at `y` by definition, so that it has
an operator norm. -/
def cylinderStructureL (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
    (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) : (Fin n → ℝ) →L[ℝ] E :=
  (ContinuousLinearMap.apply ℝ E
      -- The velocity lies in the tangent space at another expression of the point, and the
      -- tangent spaces are `E` only by definition, so the type of the vector is given.
      (show E from curveVelocity I (fun t ↦ x.u (x.domain.cylinderPoint i (z.1, t))) z.2 -
        ω.hamiltonianVectorField (σ.flowLineHamiltonian (x.flowLine i) z)
          (x.u (x.domain.cylinderPoint i z)) +
        (∑ α, x.regCylinderTerm w α (x.e α) x.u (x.domain.simplexCoord x.flowLine) i z)
          (0, 1))).comp
      (σ.flowStructureDeriv z.1 (x.u (x.domain.cylinderPoint i z)) (x.flowLine i 0)) -
    -- `J_y` maps the tangent space at `y` to itself, which is `E` only by definition, so the
    -- type of the composite is given.
    (show (Fin n → ℝ) →L[ℝ] E from
      ((σ.J ((x.flowLine i).curve z.1)).toEndomorphism (x.u (x.domain.cylinderPoint i z))).comp
        (σ.flowHamiltonianVectorFieldDeriv z.1 z.2 (x.u (x.domain.cylinderPoint i z))
          (x.flowLine i 0)))

/-- The value of the motion of the structure and the Hamiltonian of a flow line in a direction
`ċ`. -/
theorem cylinderStructureL_apply (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
    (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) (ċ : Fin n → ℝ) :
    x.cylinderStructureL w i z ċ =
      -- `J_y` is valued in the tangent space, which `-` does not identify with `E` by itself, so
      -- the type of the difference is given.
      HSub.hSub (α := E) (β := E)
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

/-- The motion of the structure and the Hamiltonian of a flow line is the zero map at every point
where both the derivative of the structure and that of the Hamiltonian vector field are the zero
map. -/
theorem cylinderStructureL_eq_zero (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
    {i : Fin (x.domain.length + 1)} {z : ℝ × ℝ}
    (hJ : σ.flowStructureDeriv z.1 (x.u (x.domain.cylinderPoint i z)) (x.flowLine i 0) = 0)
    (hX : σ.flowHamiltonianVectorFieldDeriv z.1 z.2 (x.u (x.domain.cylinderPoint i z))
      (x.flowLine i 0) = 0) :
    x.cylinderStructureL w i z = 0 := by
  ext ċ
  rw [cylinderStructureL_apply, hJ, hX, zero_apply, zero_apply]
  -- The zero vectors of `E` and of the tangent space agree only by definition, so the last
  -- step is not a rewrite.
  exact sub_eq_zero.2 ((zero_apply _).trans (map_zero _).symm)

/-- **The motion of the structure and the Hamiltonian vanishes near `+∞`, in every direction.**
For `s` large, the linear map `x.cylinderStructureL w i (s, t)` is `0`, for every `t`. -/
theorem eventually_cylinderStructureL_eq_zero_atTop
    (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s in atTop, ∀ t, x.cylinderStructureL w i (s, t) = 0 := by
  filter_upwards [σ.eventually_flowStructureDeriv_eq_zero_atTop (x.flowLine i),
    σ.eventually_flowHamiltonianVectorFieldDeriv_eq_zero_atTop (x.flowLine i)] with s hJ hX t
  exact x.cylinderStructureL_eq_zero w (hJ _) (hX _ _)

/-- **The motion of the structure and the Hamiltonian vanishes near `-∞`, in every direction.**
For `-s` large, the linear map `x.cylinderStructureL w i (s, t)` is `0`, for every `t`. -/
theorem eventually_cylinderStructureL_eq_zero_atBot
    (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) (i : Fin (x.domain.length + 1)) :
    ∀ᶠ s in atBot, ∀ t, x.cylinderStructureL w i (s, t) = 0 := by
  filter_upwards [σ.eventually_flowStructureDeriv_eq_zero_atBot (x.flowLine i),
    σ.eventually_flowHamiltonianVectorFieldDeriv_eq_zero_atBot (x.flowLine i)] with s hJ hX t
  exact x.cylinderStructureL_eq_zero w (hJ _) (hX _ _)

/-- **The motion of the structure and the Hamiltonian has period one in `t`**: so do the map of
the cylinder, its velocity in `t`, the Hamiltonian of the flow line and its derivative in the
starting point (`JHSimplex.flowHamiltonianVectorFieldDeriv_add_one`), and the regular terms of
`x`, while the structure of the flow line depends only on `s`. -/
@[simp]
theorem cylinderStructureL_add_one (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
    (i : Fin (x.domain.length + 1)) (s t : ℝ) :
    x.cylinderStructureL w i (s, t + 1) = x.cylinderStructureL w i (s, t) := by
  have hu : Function.Periodic (fun t ↦ x.u (x.domain.cylinderPoint i (s, t))) 1 :=
    fun t ↦ congrArg x.u (x.domain.cylinderPoint_add_one i s t)
  have hV : @Eq E (curveVelocity I (fun t ↦ x.u (x.domain.cylinderPoint i (s, t))) (t + 1))
      (curveVelocity I (fun t ↦ x.u (x.domain.cylinderPoint i (s, t))) t) :=
    hu.curveVelocity_add
  -- The values lie in the tangent spaces at `x.u` of the points `(s, t + 1)` and `(s, t)`, which
  -- are `E` only by definition; rewriting along the equality of these points makes the kernel
  -- compare the two tangent spaces by unfolding the points. So the formula is written as a
  -- function `F` of the point of `M` and of vectors of `E`, and the arguments are compared.
  let T : ℝ → M → E := fun t' y ↦
    (∑ α : A, x.domain.segmentCylinderTerm (x.start_lt_stop α) (fun z ↦
      α.val.2.chart.pullback (α.val.2.perturbation (x.e α)).val (x.φ α) (fun _ ↦ y) z) i (s, t'))
      (0, 1)
  have hS (t' : ℝ) : @Eq E
      ((∑ α, x.regCylinderTerm w α (x.e α) x.u (x.domain.simplexCoord x.flowLine) i (s, t'))
        (0, 1)) (T t' (x.u (x.domain.cylinderPoint i (s, t')))) := by
    simp only [T, regCylinderTerm_self, ThickeningDatum.cylinderPerturbation_def]
    -- The sums are taken in the tangent space and in `E`, which agree by definition.
    rfl
  have hT (y : M) : T (t + 1) y = T t y := by
    simp only [T, TrajectoryDomain.segmentCylinderTerm_add_one]
    -- The sums are taken in the tangent space and in `E`, which agree by definition.
    rfl
  refine ContinuousLinearMap.ext fun ċ ↦ ?_
  let F : ℝ → M → E → E → E := fun t' y V S ↦
    HSub.hSub (α := E) (β := E)
      (σ.flowStructureDeriv s y (x.flowLine i 0) ċ
        (HSub.hSub (α := E) (β := E) V
          (ω.hamiltonianVectorField (σ.flowLineHamiltonian (x.flowLine i) (s, t')) y) + S))
      ((σ.J ((x.flowLine i).curve s)).toEndomorphism y
        (σ.flowHamiltonianVectorFieldDeriv s t' y (x.flowLine i 0) ċ))
  have key (t' : ℝ) : x.cylinderStructureL w i (s, t') ċ =
      F t' (x.u (x.domain.cylinderPoint i (s, t')))
        (curveVelocity I (fun t ↦ x.u (x.domain.cylinderPoint i (s, t))) t')
        (T t' (x.u (x.domain.cylinderPoint i (s, t')))) := by
    rw [cylinderStructureL_apply, ← hS]
    -- The two sides differ only by the projections of `(s, t')` and the types of the sums.
    rfl
  have hF (y : M) (V S : E) : F (t + 1) y V S = F t y V S := by
    simp only [F, σ.flowLineHamiltonian_add_one, JHSimplex.flowHamiltonianVectorFieldDeriv_add_one]
  rw [key (t + 1), key t]
  refine ((hF _ _ _).trans ?_).trans
    (congrArg (fun y ↦ F t y _ (T t y)) (hu t))
  rw [hT]
  exact congrArg (fun V ↦ F t _ V _) hV

/-- **The motion of the structure and the Hamiltonian is smooth along the cylinder.** For a fixed
direction `ċ`, the map that sends coordinates `z` on the cylinder `i` to the vector
`x.cylinderStructureL w i z ċ` at the point `x.u (cylinderPoint i z)` is smooth from `ℝ × ℝ` to
the tangent bundle of `M`; in particular it is continuous. -/
theorem contMDiff_cylinderStructureL_tangentBundle
    (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α)) (i : Fin (x.domain.length + 1))
    (ċ : Fin n → ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞) fun z : ℝ × ℝ ↦
      (⟨x.u (x.domain.cylinderPoint i z), x.cylinderStructureL w i z ċ⟩ :
        TangentBundle I M) := by
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) fun z ↦ x.u (x.domain.cylinderPoint i z) := by
    simpa only [PreTrajectory.cylinderMap_def] using x.contMDiff_cylinderMap i
  -- The velocity `∂ₜ u` of the map of the cylinder.
  have hV : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞) fun z : ℝ × ℝ ↦
      (⟨x.u (x.domain.cylinderPoint i z),
        curveVelocity I (fun t ↦ x.u (x.domain.cylinderPoint i (z.1, t))) z.2⟩ :
          TangentBundle I M) := fun z ↦
    (hu z).contMDiffAt_curveVelocity_snd (f := fun s t ↦ x.u (x.domain.cylinderPoint i (s, t)))
      (by simp)
  -- The Hamiltonian vector field of the flow line at the point of the cylinder.
  have hX := (σ.contMDiff_uncurry_hamiltonianVectorField_flowLineHamiltonian (x.flowLine i)).comp
    (contMDiff_id.prodMk hu)
  -- The sum of the regular terms on the vector `(0, 1)`.
  have hS : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞) fun z : ℝ × ℝ ↦
      (⟨x.u (x.domain.cylinderPoint i z),
        (∑ α, x.regCylinderTerm w α (x.e α) x.u (x.domain.simplexCoord x.flowLine) i z)
          (0, 1)⟩ : TangentBundle I M) := by
    simp only [LinearMap.sum_apply, regCylinderTerm_self,
      ThickeningDatum.cylinderPerturbation_eq_const _ _ _ _ x.u]
    exact ContMDiff.sum_sectionAlong Finset.univ _ hu fun α _ ↦
      (α.val.2.contMDiff_uncurry_cylinderPerturbation_tangentBundle (x.start_lt_stop α)
        (x.marking α) (x.e α) (x.φ α) i (0, 1)).comp (contMDiff_id.prodMk hu)
  -- The derivative of the structure, applied to `∂ₜ u - X_H + S (0, 1)`.
  have hJ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (⊤ : ℕ∞) fun z : ℝ × ℝ ↦
      Bundle.TotalSpace.mk' (E →L[ℝ] E) (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        (x.u (x.domain.cylinderPoint i z))
        (σ.flowStructureDeriv z.1 (x.u (x.domain.cylinderPoint i z)) (x.flowLine i 0) ċ) :=
    (σ.contMDiff_flowStructureDeriv_prod (x.flowLine i 0) ċ).comp
      (contDiff_fst.contMDiff.prodMk hu)
  have hJ' := ContMDiff.clm_bundle_apply (F₂ := E) (E₂ := TangentSpace I) hJ
    ((hV.sub_sectionAlong hX).add_sectionAlong hS)
  -- The structure of the flow line, applied to the derivative of the Hamiltonian vector field.
  have hJc := x.contMDiff_toEndomorphism_J_cylinderMap i
  rw [PreTrajectory.cylinderMap_def] at hJc
  have hJX := hJc.clm_bundle_apply
    ((σ.contMDiff_flowHamiltonianVectorFieldDeriv (x.flowLine i 0) ċ).comp
      (contMDiff_id.prodMk hu))
  refine (hJ'.sub_sectionAlong hJX).congr fun z ↦ ?_
  rw [cylinderStructureL_apply]
  -- The two sides differ only in the subtraction, taken in the tangent space on the left and in
  -- `E` on the right; these agree by definition, which `rw` does not see through.
  rfl

namespace Variation

variable {x} (v : x.Variation) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- **The motion of the structure and the Hamiltonian on a cylinder of a variation.** At the point
of coordinates `z` of the cylinder `i`, the vector `x.cylinderStructureL w i z (deriv v.χ 0 i)`
of `T_q M`, `q = x.u (cylinderPoint i z)`: that is, `J̇ (∂ₜ u - X_H(q) + S (0, 1)) - J_q Ẋ`, where
`J̇ = σ.flowStructureDeriv z.1 q (x.flowLine i 0) (deriv v.χ 0 i)` is the derivative of the
structure at `q` along the variation, `Ẋ` the derivative
`σ.flowHamiltonianVectorFieldDeriv z.1 z.2 q (x.flowLine i 0) (deriv v.χ 0 i)` of the Hamiltonian
vector field at `q`, `J_q` and `X_H` the structure and the Hamiltonian vector field of
`x.flowLine i` at `z`, `∂ₜ u` the velocity of `t ↦ x.u (cylinderPoint i (z.1, t))` at `z.2`, and
`S` the sum of the regular terms of `x` at `z`. It is typed in the tangent space at
`v.u 0 (cylinderPoint i z)`, which is `q` (`Variation.u_zero`), as the linearizations along the
curve `τ ↦ v.u τ (cylinderPoint i z)` to which it is added are. -/
def cylinderStructureTerm (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    TangentSpace I (v.u 0 (x.domain.cylinderPoint i z)) :=
  x.cylinderStructureL w i z (deriv v.χ 0 i)

theorem cylinderStructureTerm_def (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    v.cylinderStructureTerm w i z = x.cylinderStructureL w i z (deriv v.χ 0 i) :=
  (rfl)

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
