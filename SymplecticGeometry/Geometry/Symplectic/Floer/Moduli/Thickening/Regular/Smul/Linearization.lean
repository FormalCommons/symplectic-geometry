/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Linearization
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Smul.MarkTerm

/-!
# Regularity of thickened trajectories under the action of the groups of the data

A family `γ : (α : A) → Equiv.Perm (Fin α.val.2.r)` acts on thickened Floer trajectories
(`Floer/Moduli/Thickening/Action.lean`): `γ • x` has the pre-trajectory of `x`
(`ThickenedTrajectory.smul_toPreTrajectory`), and its vector of the datum `α` is
`α.val.2.ρ (γ α) (x.e α)` (`ThickenedTrajectory.smul_e`). A family `w` of unfoldings at the points
`x.b α` gives the family `w' = fun α ↦ (w α).smul (α.val.2.permEquiv.symm (γ α))` at the points
`(γ • x).b α`. This file shows that `γ • x` is regular for `w'` exactly when `x` is regular for
`w`, a step towards the invariance of the regular locus of the thickened spaces under the action
of the groups of the data ([Pardon2016], §10 and Appendix C).

Since the pre-trajectories agree, a variation of `x` is a variation of `γ • x` with the same maps
and flow lines once its vectors are moved by `α.val.2.ρ (γ α)`, and conversely; the thickened
operators of the two agree on corresponding data, since their regular terms do
(`ThickenedTrajectory.smul_regCylinderTerm`, `ThickenedTrajectory.smul_regSphereTerm`), and so do
their linearizations. The targets of the two regularity conditions are the same, the domain, the
map and the flow lines being those of `x`.

## Main definitions and results

* `Floer.ThickenedTrajectory.Variation.smul γ v`: the variation of `γ • x` given by a variation
  `v` of `x`; `Floer.ThickenedTrajectory.Variation.ofSmul γ v` the converse, and
  `Floer.ThickenedTrajectory.Variation.smulEquiv γ` the correspondence.
* `Floer.ThickenedTrajectory.smul_cylinderOperator`,
  `Floer.ThickenedTrajectory.smul_sphereOperator`: the thickened operators of `γ • x` for `w'`
  at the moved vectors are those of `x` for `w`.
* `Floer.ThickenedTrajectory.smul_cylinderLinearization`,
  `Floer.ThickenedTrajectory.smul_sphereLinearization`: so are the linearizations along
  corresponding variations.
* `Floer.ThickenedTrajectory.isRegularAt_smul_iff`: `γ • x` is regular for `w'` exactly when `x`
  is regular for `w`.

This is the Floer analogue of
`SymplecticGeometry.StableMap.ThickenedMap.isRegularAt_smul_regPerturbation_iff`
(`StableMap/Thickening/RegularSMul/Regular.lean`). There the regularity condition is a condition on
the perturbation term at the vectors of the obstruction spaces, read through the action on them;
here it is a condition on the linearizations along variations, so the variations themselves are
carried, as `ThickenedTrajectory.Variation.map` carries them along an isomorphism
(`Regular/Hom/Variation.lean`, used by `ThickenedTrajectory.isRegularAt_iff_of_hom`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, the regular loci of thickened moduli spaces of
  Floer trajectories, and Appendix C, the regular locus of the setup for gluing.
-/

public noncomputable section

open AlgebraicTopology HomotopyGroup Set TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer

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
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) {x : ThickenedTrajectory σ p q h 𝔰 A}

/-! ### Variations under the action -/

namespace Variation

/-- **A variation of `x` as a variation of `γ • x`**: the same maps and points of the simplex,
the pre-trajectory of `γ • x` being that of `x`, and the vector of the datum `α` moved by
`α.val.2.ρ (γ α)`, as the vector of `x` is in `γ • x`. -/
def smul (v : x.Variation) : (γ • x).Variation where
  u := v.u
  u_zero := v.u_zero
  contMDiff_cylinder := v.contMDiff_cylinder
  isSmoothFamily_sphere := v.isSmoothFamily_sphere
  e τ α := α.val.2.ρ (γ α) (v.e τ α)
  contDiff_e := contDiff_pi.2 fun α ↦
    (LinearMap.toContinuousLinearMap (α.val.2.ρ (γ α))).contDiff.comp
      (contDiff_pi.1 v.contDiff_e α)
  e_zero := funext fun α ↦ by rw [v.e_zero, smul_e]
  c := v.c
  contDiff_c := v.contDiff_c
  c_zero := v.c_zero
  mem_orderPolytope := v.mem_orderPolytope
  startVertex_through := v.startVertex_through
  endVertex_through := v.endVertex_through
  tendsto_cylinder := v.tendsto_cylinder

/-- **A variation of `γ • x` as a variation of `x`**: the same maps and points of the simplex,
and the vector of the datum `α` moved back by `α.val.2.ρ (γ α)⁻¹`. -/
def ofSmul (v : (γ • x).Variation) : x.Variation where
  u := v.u
  u_zero := v.u_zero
  contMDiff_cylinder := v.contMDiff_cylinder
  isSmoothFamily_sphere := v.isSmoothFamily_sphere
  e τ α := α.val.2.ρ (γ α)⁻¹ (v.e τ α)
  contDiff_e := contDiff_pi.2 fun α ↦
    (LinearMap.toContinuousLinearMap (α.val.2.ρ (γ α)⁻¹)).contDiff.comp
      (contDiff_pi.1 v.contDiff_e α)
  e_zero := funext fun α ↦ by
    rw [v.e_zero, smul_e, Representation.inv_self_apply]
  c := v.c
  contDiff_c := v.contDiff_c
  c_zero := v.c_zero
  mem_orderPolytope := v.mem_orderPolytope
  startVertex_through := v.startVertex_through
  endVertex_through := v.endVertex_through
  tendsto_cylinder := v.tendsto_cylinder

variable (v : x.Variation) (v' : (γ • x).Variation)

@[simp]
theorem smul_u (τ : ℝ) : (v.smul γ).u τ = v.u τ :=
  (rfl)

@[simp]
theorem smul_e (τ : ℝ) (α : A) : (v.smul γ).e τ α = α.val.2.ρ (γ α) (v.e τ α) :=
  (rfl)

@[simp]
theorem smul_c (τ : ℝ) : (v.smul γ).c τ = v.c τ :=
  (rfl)

/-- The flow lines of `v.smul γ` are those of `v`. -/
@[simp]
theorem flowLine_smul (τ : ℝ) : (v.smul γ).flowLine τ = v.flowLine τ :=
  funext fun i ↦ ((v.smul γ).flowLine_def τ i).trans (v.flowLine_def τ i).symm

@[simp]
theorem ofSmul_u (τ : ℝ) : (ofSmul γ v').u τ = v'.u τ :=
  (rfl)

@[simp]
theorem ofSmul_e (τ : ℝ) (α : A) : (ofSmul γ v').e τ α = α.val.2.ρ (γ α)⁻¹ (v'.e τ α) :=
  (rfl)

@[simp]
theorem ofSmul_c (τ : ℝ) : (ofSmul γ v').c τ = v'.c τ :=
  (rfl)

/-- The flow lines of `ofSmul γ v'` are those of `v'`. -/
@[simp]
theorem flowLine_ofSmul (τ : ℝ) : (ofSmul γ v').flowLine τ = v'.flowLine τ :=
  funext fun i ↦ ((ofSmul γ v').flowLine_def τ i).trans (v'.flowLine_def τ i).symm

@[simp]
theorem ofSmul_smul : ofSmul γ (v.smul γ) = v := by
  ext τ
  · rfl
  · rw [ofSmul_e, smul_e, Representation.inv_self_apply]
  · rfl

@[simp]
theorem smul_ofSmul : (ofSmul γ v').smul γ = v' := by
  ext τ
  · rfl
  · rw [smul_e, ofSmul_e, Representation.self_inv_apply]
  · rfl

/-- **Variations of `x` and of `γ • x` correspond**, by `Variation.smul γ` and
`Variation.ofSmul γ`. -/
def smulEquiv : x.Variation ≃ (γ • x).Variation where
  toFun := smul γ
  invFun := ofSmul γ
  left_inv := ofSmul_smul γ
  right_inv := smul_ofSmul γ

@[simp]
theorem smulEquiv_apply : smulEquiv γ v = v.smul γ :=
  (rfl)

@[simp]
theorem smulEquiv_symm_apply : (smulEquiv γ).symm v' = ofSmul γ v' :=
  (rfl)

end Variation

/-! ### The thickened operators and their linearizations -/

variable (x) (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- The thickened operator on a cylinder for given terms depends on `x` only through its
pre-trajectory, which `γ • x` shares. -/
theorem smul_cylinderOperatorOfTerms (u : x.domain.punctured → M)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) (S : A → (ℝ × ℝ) →ₗ[ℝ] TangentSpace I (u (x.domain.cylinderPoint i z))) :
    (γ • x).cylinderOperatorOfTerms u ℓ i z S = x.cylinderOperatorOfTerms u ℓ i z S :=
  ((γ • x).cylinderOperatorOfTerms_def u ℓ i z S).trans
    (x.cylinderOperatorOfTerms_def u ℓ i z S).symm

/-- The thickened operator on a sphere for given terms depends on `x` only through its
pre-trajectory, which `γ • x` shares. -/
theorem smul_sphereOperatorOfTerms (u : x.domain.punctured → M)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) {a : x.domain.V}
    (ha : a ∉ range x.domain.cylinders) (z : OnePoint ℂ)
    (S : A → TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace I (u (x.domain.spherePoint ha z))) :
    (γ • x).sphereOperatorOfTerms u ℓ ha z S = x.sphereOperatorOfTerms u ℓ ha z S :=
  ((γ • x).sphereOperatorOfTerms_def u ℓ ha z S).trans
    (x.sphereOperatorOfTerms_def u ℓ ha z S).symm

/-- **The thickened operator on a cylinder under the action.** For a family `w` of unfoldings at
the points `x.b α`, the operator of `γ • x` for the unfoldings
`(w α).smul (α.val.2.permEquiv.symm (γ α))` at the vectors `α.val.2.ρ (γ α) (e α)` is that of `x`
for `w` at `e`, for every map `u` and flow lines `ℓ`. -/
theorem smul_cylinderOperator (u : x.domain.punctured → M) (e : ∀ α : A, α.val.2.E)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) :
    (γ • x).cylinderOperator (fun α ↦ (w α).smul (α.val.2.permEquiv.symm (γ α))) u
        (fun α ↦ α.val.2.ρ (γ α) (e α)) ℓ i z =
      x.cylinderOperator w u e ℓ i z := by
  refine ((γ • x).cylinderOperator_def _ u _ ℓ i z).trans ?_
  refine (smul_cylinderOperatorOfTerms γ x u ℓ i z _).trans ?_
  rw [x.cylinderOperator_def w u e ℓ i z]
  exact congrArg (x.cylinderOperatorOfTerms u ℓ i z)
    (funext fun α ↦ smul_regCylinderTerm γ x α w (e α) u _ i z)

/-- **The thickened operator on a sphere under the action.** For a family `w` of unfoldings at
the points `x.b α`, the operator of `γ • x` for the unfoldings
`(w α).smul (α.val.2.permEquiv.symm (γ α))` at the vectors `α.val.2.ρ (γ α) (e α)` is that of `x`
for `w` at `e`, for every map `u` and flow lines `ℓ`. -/
theorem smul_sphereOperator (u : x.domain.punctured → M) (e : ∀ α : A, α.val.2.E)
    (ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n) {a : x.domain.V}
    (ha : a ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    (γ • x).sphereOperator (fun α ↦ (w α).smul (α.val.2.permEquiv.symm (γ α))) u
        (fun α ↦ α.val.2.ρ (γ α) (e α)) ℓ ha z =
      x.sphereOperator w u e ℓ ha z := by
  refine ((γ • x).sphereOperator_def _ u _ ℓ ha z).trans ?_
  refine (smul_sphereOperatorOfTerms γ x u ℓ ha z _).trans ?_
  rw [x.sphereOperator_def w u e ℓ ha z]
  exact congrArg (x.sphereOperatorOfTerms u ℓ ha z)
    (funext fun α ↦ smul_regSphereTerm γ x α w (e α) u _ ha z)

/-- **The linearization on a cylinder under the action.** For a family `w` of unfoldings at the
points `x.b α` and a variation `v` of `x`, the linearization of `γ • x` for the unfoldings
`(w α).smul (α.val.2.permEquiv.symm (γ α))` along `v.smul γ` is that of `x` for `w` along `v`. -/
theorem smul_cylinderLinearization (v : x.Variation) (i : Fin (x.domain.length + 1))
    (z : ℝ × ℝ) :
    (γ • x).cylinderLinearization (fun α ↦ (w α).smul (α.val.2.permEquiv.symm (γ α)))
        (v.smul γ) i z =
      x.cylinderLinearization w v i z := by
  refine ((γ • x).cylinderLinearization_def _ (v.smul γ) i z).trans ?_
  rw [x.cylinderLinearization_def w v i z]
  -- the maps and the vectors of `v.smul γ` are those of `Variation.smul`, its flow lines those
  -- of `v` (`Variation.flowLine_smul`)
  refine congrArg (fun s ↦ sectionLinearization 𝓘(ℝ) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (fun τ ↦ v.u τ (x.domain.cylinderPoint i z)) s 0 (1 : ℝ))
    (funext fun τ ↦ ?_)
  rw [Variation.flowLine_smul]
  exact smul_cylinderOperator γ x w (v.u τ) (v.e τ) (v.flowLine τ) i z

/-- **The linearization on a sphere under the action.** For a family `w` of unfoldings at the
points `x.b α` and a variation `v` of `x`, the linearization of `γ • x` for the unfoldings
`(w α).smul (α.val.2.permEquiv.symm (γ α))` along `v.smul γ` is that of `x` for `w` along `v`. -/
theorem smul_sphereLinearization (v : x.Variation) {a : x.domain.V}
    (ha : a ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    (γ • x).sphereLinearization (fun α ↦ (w α).smul (α.val.2.permEquiv.symm (γ α)))
        (v.smul γ) ha z =
      x.sphereLinearization w v ha z := by
  refine ((γ • x).sphereLinearization_def _ (v.smul γ) ha z).trans ?_
  rw [x.sphereLinearization_def w v ha z]
  refine congrArg (fun s ↦ StableMap.sectionDeriv (I := I)
      (C := fun _ : {a // a ∉ range x.domain.cylinders} ↦ OnePoint ℂ)
      (fun τ z ↦ v.u τ (x.domain.spherePoint z.1.prop z.2)) s ⟨⟨a, ha⟩, z⟩)
    (funext fun τ ↦ funext fun z ↦ ?_)
  rw [Variation.flowLine_smul]
  exact smul_sphereOperator γ x w (v.u τ) (v.e τ) (v.flowLine τ) z.1.prop z.2

/-! ### Regularity -/

/-- **Regularity under the action of the groups of the data.** For a family `w` of unfoldings at
the points `x.b α`, `γ • x` is regular for the unfoldings
`(w α).smul (α.val.2.permEquiv.symm (γ α))` exactly when `x` is regular for `w`. -/
theorem isRegularAt_smul_iff :
    (γ • x).IsRegularAt (fun α ↦ (w α).smul (α.val.2.permEquiv.symm (γ α))) ↔
      x.IsRegularAt w := by
  -- the targets of `γ • x` are those of `x`: the domain, the map and the flow lines agree
  -- (`smul_toPreTrajectory`), and occur in the types of the targets
  constructor
  · intro hr
    refine (isRegularAt_iff x w).2 fun η ζ hηs hηp hηc hζs hζa ↦ ?_
    obtain ⟨v, hvc, hvs⟩ := (isRegularAt_iff (γ • x) _).1 hr η ζ hηs hηp hηc hζs hζa
    refine ⟨Variation.ofSmul γ v, fun i z ↦ ?_, fun a z ↦ ?_⟩
    · have hl := smul_cylinderLinearization γ x w (Variation.ofSmul γ v) i z
      rw [Variation.smul_ofSmul] at hl
      exact hl.symm.trans (hvc i z)
    · have hl := smul_sphereLinearization γ x w (Variation.ofSmul γ v) a.prop z
      rw [Variation.smul_ofSmul] at hl
      exact hl.symm.trans (hvs a z)
  · intro hr
    refine (isRegularAt_iff (γ • x) _).2 fun η ζ hηs hηp hηc hζs hζa ↦ ?_
    obtain ⟨v, hvc, hvs⟩ := (isRegularAt_iff x w).1 hr η ζ hηs hηp hηc hζs hζa
    exact ⟨v.smul γ, fun i z ↦ (smul_cylinderLinearization γ x w v i z).trans (hvc i z),
      fun a z ↦ (smul_sphereLinearization γ x w v a.prop z).trans (hvs a z)⟩

end ThickenedTrajectory

end SymplecticGeometry.Floer

end
