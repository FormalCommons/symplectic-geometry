/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Linearization
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Hom.Variation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Hom.MarkTerm
import SymplecticGeometry.Geometry.Symplectic.StableMap.NodalIso

/-!
# The thickened operators and their linearizations under an isomorphism

TODO
-/

public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Filter HomotopyGroup Set TauCeti TauCeti.NodalGluing
open scoped Manifold Topology TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- **The Floer operator commutes with translations of the domain**: translating the map and the
data by `v` translates the Floer operator by `v`. -/
theorem floerOperator_comp_add_right (ω : SmoothTwoForm I M)
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (Ks Kt : ℝ × ℝ → M → ℝ) (u : ℝ × ℝ → M) (v z : ℝ × ℝ) :
    ω.floerOperator (fun w ↦ J (w + v)) (fun w ↦ Ks (w + v)) (fun w ↦ Kt (w + v))
        (fun w ↦ u (w + v)) z =
      ω.floerOperator J Ks Kt u (z + v) := by
  have hs : Manifold.curveVelocity I (fun s ↦ u ((s, z.2) + v)) z.1 =
      Manifold.curveVelocity I (fun s ↦ u (s, (z + v).2)) (z + v).1 :=
    Manifold.curveVelocity_comp_add_right I (fun s ↦ u (s, (z + v).2)) z.1 v.1
  have ht : Manifold.curveVelocity I (fun t ↦ u ((z.1, t) + v)) z.2 =
      Manifold.curveVelocity I (fun t ↦ u ((z + v).1, t)) (z + v).2 :=
    Manifold.curveVelocity_comp_add_right I (fun t ↦ u ((z + v).1, t)) z.2 v.2
  rw [floerOperator_def, floerOperator_def, hs, ht]

end TauCeti.SmoothTwoForm

namespace SymplecticGeometry.Floer

namespace PreTrajectory.Iso

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {x y : PreTrajectory σ p q}

/-- **Translated flow lines give the same simplex coordinate through an isomorphism.** For an
isomorphism `e : x ⟶ y` of pre-trajectories and flow lines `ℓ` of the cylinders of `x` and `ℓ'` of
those of `y` such that `ℓ' i`, translated by `cylinderShift e i`, is `ℓ i`, the simplex coordinate
of `ℓ'` at the image of a point of the punctured domain of `x` is that of `ℓ` at the point. -/
theorem simplexCoord_puncturedHomeomorph_of_cylinderShift_vadd (e : x ⟶ y)
    {ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n}
    {ℓ' : Fin (y.domain.length + 1) → SimplexFlowLine n}
    (hℓ : ∀ i, e.cylinderShift i +ᵥ
      ℓ' (Fin.cast (congrArg (· + 1) (TrajectoryDomain.length_eq_of_iso e.domainIso)) i) = ℓ i)
    (w : x.domain.punctured) :
    y.domain.simplexCoord ℓ' (TrajectoryDomain.puncturedHomeomorph e.domainIso w) =
      x.domain.simplexCoord ℓ w := by
  obtain ⟨w, hw⟩ := w
  induction w using Quotient.inductionOn with
  | h z =>
    have hw' := (TrajectoryDomain.puncturedHomeomorph e.domainIso ⟨_, hw⟩).property
    rw [TrajectoryDomain.coe_puncturedHomeomorph_apply, Iso.gluedCurveHomeomorph_mk] at hw'
    rw [TrajectoryDomain.simplexCoord_def, TrajectoryDomain.simplexCoord_def]
    dsimp only
    rw [TrajectoryDomain.coe_puncturedHomeomorph_apply]
    dsimp only
    rw [TrajectoryDomain.alongCylinders_mk_eq _ _ hw, Iso.gluedCurveHomeomorph_mk,
      TrajectoryDomain.alongCylinders_mk_eq _ _ hw', ← Iso.gluedCurveHomeomorph_mk,
      TrajectoryDomain.cylinderCoord_gluedCurveHomeomorph_mk _ hw, ← hℓ]
    rw [SimplexFlowLine.curve_vadd, ← TrajectoryDomain.attachedIndex_vertexEquiv, Iso.fst_apply,
      cylinderCoord_cylinderScaling, Prod.fst_add]

end PreTrajectory.Iso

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
  {x y : ThickenedTrajectory σ p q h 𝔰 A}

/-- **The thickened operator on a cylinder under an isomorphism.** For an isomorphism `f : x ⟶ y`
of thickened trajectories, with homeomorphism of punctured domains `ι`, a family `w` of unfoldings
at the points `y.b α`, transported along `Iso.b_eq` to the points `x.b α`, a map `u` on the
punctured domain of `y`, vectors `e` of the obstruction spaces, and flow lines `ℓ` of the cylinders
of `x` and `ℓ'` of those of `y` such that `ℓ' i` translated by `cylinderShift f i` is `ℓ i`, the
thickened operator of `x` for `u ∘ ι`, `e` and `ℓ` on the cylinder `i` at `z` is that of `y` for
`u`, `e` and `ℓ'` on the cylinder of the same index at `(z.1 + cylinderShift f i, z.2)`. -/
theorem cylinderOperator_comp_puncturedHomeomorph (f : x ⟶ y)
    (w : ∀ α : A, α.val.2.chart.Unfolding (y.b α)) (u : y.domain.punctured → M)
    (e : ∀ α : A, α.val.2.E) {ℓ : Fin (x.domain.length + 1) → SimplexFlowLine n}
    {ℓ' : Fin (y.domain.length + 1) → SimplexFlowLine n}
    (hℓ : ∀ i, f.val.hom.cylinderShift i +ᵥ ℓ' (Fin.cast (congrArg (· + 1)
      (TrajectoryDomain.length_eq_of_iso f.val.hom.domainIso)) i) = ℓ i)
    (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    x.cylinderOperator (fun α ↦ Iso.b_eq f α ▸ w α)
        (u ∘ TrajectoryDomain.puncturedHomeomorph f.val.hom.domainIso) e ℓ i z =
      y.cylinderOperator w u e ℓ'
        (Fin.cast (congrArg (· + 1) (TrajectoryDomain.length_eq_of_iso f.val.hom.domainIso)) i)
        (z.1 + f.val.hom.cylinderShift i, z.2) := by
  set i' := Fin.cast (congrArg (· + 1) (TrajectoryDomain.length_eq_of_iso f.val.hom.domainIso)) i
  set c := f.val.hom.cylinderShift i
  have hs : x.domain.simplexCoord ℓ =
      y.domain.simplexCoord ℓ' ∘ TrajectoryDomain.puncturedHomeomorph f.val.hom.domainIso :=
    funext fun w ↦ (PreTrajectory.Iso.simplexCoord_puncturedHomeomorph_of_cylinderShift_vadd
      f.val.hom hℓ w).symm
  have hreg : ∑ α : A, x.regCylinderTerm (fun α ↦ Iso.b_eq f α ▸ w α) α (e α)
      (u ∘ TrajectoryDomain.puncturedHomeomorph f.val.hom.domainIso)
      (x.domain.simplexCoord ℓ) i z =
      ∑ α : A, y.regCylinderTerm w α (e α) u (y.domain.simplexCoord ℓ') i' (z.1 + c, z.2) := by
    rw [hs]
    exact Finset.sum_congr rfl fun α _ ↦ regCylinderTerm_comp_puncturedHomeomorph f w α _ u _ i z
  have hJ (s : ℝ) : (ℓ i).curve s = (ℓ' i').curve (s + c) := by
    rw [← hℓ, SimplexFlowLine.curve_vadd]
  have hu (z : ℝ × ℝ) : (u ∘ TrajectoryDomain.puncturedHomeomorph f.val.hom.domainIso)
      (x.domain.cylinderPoint i z) = u (y.domain.cylinderPoint i' (z + (c, 0))) := by
    rw [Function.comp_apply, PreTrajectory.Iso.puncturedHomeomorph_cylinderPoint]
    exact congrArg (fun p ↦ u (y.domain.cylinderPoint i' p)) (Prod.ext rfl (add_zero _).symm)
  have hz : (z.1 + c, z.2) = z + (c, 0) := Prod.ext rfl (add_zero _).symm
  have hF := ω.floerOperator_comp_add_right
    (fun z y ↦ (σ.J ((ℓ' i').curve z.1)).toEndomorphism y) (fun _ _ ↦ 0)
    (σ.flowLineHamiltonian (ℓ' i')) (fun z ↦ u (y.domain.cylinderPoint i' z)) (c, 0) z
  rw [cylinderOperator_def, cylinderOperator_def, hreg]
  congr 1
  · rw [hz, ← hF]
    congr 1
    · funext w y
      rw [hJ, Prod.fst_add]
    · funext w
      simp only [JHSimplex.flowLineHamiltonian_def, hJ, Prod.fst_add, Prod.snd_add, add_zero]
    · exact funext hu
  · rw [hJ, hu, ← hz]

/-- **The linearization on a cylinder under an isomorphism.** For an isomorphism `f : x ⟶ y` of
thickened trajectories, a family `w` of unfoldings at the points `y.b α` and a variation `v` of
`x`, the linearization of `y` for `w` along the variation `Variation.map f v` carried along `f`,
on the cylinder `i` at `(s + cylinderShift f i, t)`, is that of `x` for the unfoldings transported
along `Iso.b_eq` along `v`, on the cylinder `i` at `(s, t)`. -/
theorem cylinderLinearization_map (f : x ⟶ y) (w : ∀ α : A, α.val.2.chart.Unfolding (y.b α))
    (v : x.Variation) (i : Fin (x.domain.length + 1)) (s t : ℝ) :
    y.cylinderLinearization w (v.map f)
        (Fin.cast (congrArg (· + 1) (TrajectoryDomain.length_eq_of_iso f.val.hom.domainIso)) i)
        (s + f.val.hom.cylinderShift i, t) =
      x.cylinderLinearization (fun α ↦ Iso.b_eq f α ▸ w α) v i (s, t) := by
  have hu (τ : ℝ) : (v.map f).u τ ∘ TrajectoryDomain.puncturedHomeomorph f.val.hom.domainIso =
      v.u τ :=
    funext (Variation.map_u_puncturedHomeomorph f v τ)
  have hop : (fun τ ↦ y.cylinderOperator w ((v.map f).u τ) ((v.map f).e τ)
      ((v.map f).flowLine τ)
      (Fin.cast (congrArg (· + 1) (TrajectoryDomain.length_eq_of_iso f.val.hom.domainIso)) i)
      (s + f.val.hom.cylinderShift i, t)) =
      fun τ ↦ x.cylinderOperator (fun α ↦ Iso.b_eq f α ▸ w α) (v.u τ) (v.e τ) (v.flowLine τ) i
        (s, t) := by
    funext τ
    rw [← hu τ, cylinderOperator_comp_puncturedHomeomorph f w _ _
      (Variation.cylinderShift_vadd_flowLine_map f v τ), Variation.map_e]
  have hγ : (fun τ ↦ (v.map f).u τ (y.domain.cylinderPoint
      (Fin.cast (congrArg (· + 1) (TrajectoryDomain.length_eq_of_iso f.val.hom.domainIso)) i)
      (s + f.val.hom.cylinderShift i, t))) = fun τ ↦ v.u τ (x.domain.cylinderPoint i (s, t)) :=
    funext fun τ ↦ Variation.map_u_cylinderPoint f v τ i s t
  rw [cylinderLinearization_def, cylinderLinearization_def, hop]
  rw [hγ]
  -- the instance arguments of the two sides are those of the tangent spaces at points that agree
  -- only propositionally; both are `E`
  rfl

end ThickenedTrajectory

end SymplecticGeometry.Floer

end
