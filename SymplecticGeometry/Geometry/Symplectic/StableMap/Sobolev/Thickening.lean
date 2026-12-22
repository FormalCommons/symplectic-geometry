/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Sobolev.Regularity
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.FrozenTerm
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.RegLocus
public import SymplecticGeometry.Geometry.Symplectic.StableMap.InhomogeneousLinearizedOperator
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MarkTerm.ContMDiff
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MarkTerm.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The splitting of the linearization at a thickened map

For a thickened map `x` and unfoldings `w` of the charts of its data at the points `x.b α`, the
regular locus tests the vertical linearization of the perturbation term
`SymplecticGeometry.StableMap.ThickenedMap.regPerturbation x w` at `(x.u, x.e)`. This file writes
that linearization as a `SymplecticGeometry.StableMap.LinearizationSplitting`, so that the
Sobolev theory of `StableMap/Sobolev/Basic.lean` and `StableMap/Sobolev/Regularity.lean` applies
to it.

## Main definitions and results

* `SymplecticGeometry.StableMap.ThickenedMap.extraMarks x`: the finite set of the extra marks of
  all the data of `x`.
* `SymplecticGeometry.StableMap.ThickenedMap.markVelocity x α`: the linear map that sends values
  of a variation at the extra marks to the velocity of the auxiliary marks of the fibre over
  `x.b α`, entrywise `ThickenedMap.markDirectionL` of the value at the extra mark that `x.φ α`
  carries to that auxiliary mark.
* `SymplecticGeometry.StableMap.ThickenedMap.splittingTerm x w z`: the part of finite rank at the
  point `z`. On values `vs` at the extra marks and a parameter direction `ė` it is the frozen term
  of `ė` at `x.u` plus the sum over the data `α` of the mark terms of `x.e α` in the direction
  `markVelocity x α vs` (`ThickenedMap.markTermIn`).
* `SymplecticGeometry.StableMap.ThickenedMap.linearization_regPerturbation_eq`: along a smooth
  family through `(x.u, x.e)`, the vertical linearization of `regPerturbation x w` on the component
  `X i` is the linearized operator of the inhomogeneous equation of the frozen term at `x.e`
  (`SymplecticGeometry.inhomogeneousLinearizedCauchyRiemannOperator` of
  `ThickenedMap.frozenInhomogeneousTerm`), applied to the variation, plus `splittingTerm` of the
  values of the variation at the extra marks and of the parameter direction.
* `SymplecticGeometry.StableMap.ThickenedMap.linearizationSplitting x G w`: the splitting at
  `(x.u, x.e)`, with `D i` that operator on `X i`, the extra marks as points, and `K i` the term
  `splittingTerm` read in the complex bundle `(x.u|_{X i})^*(TM, J)`.
* `SymplecticGeometry.StableMap.mk_mem_regLocus_iff_surjective_sobolevL`: the class of `x` is in
  the regular locus exactly when its automorphism group is trivial and, for some family `w`, the
  Sobolev realization of `x.linearizationSplitting G w` from `W^{k+1,p}` to `W^{k,p}` is onto, for
  `1 < p < ∞` and `2 < (k + 1) p`. For `k = 0` this is the `W^{1,p}` condition of [Pardon2016],
  Definition 9.2.5.

The proof of `linearization_regPerturbation_eq` splits the derivative of
`regPerturbation x w = frozen + mark` along a smooth family into three pieces: the derivative
of `∂bar_J` and of the frozen term at the parameter `x.e`, which is the inhomogeneous
linearized operator
(`StableMap.linearization_eq_fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_add`);
the frozen term of `∂_t e t`; and the derivative of the mark term, which is linear in the
variation at the extra marks (`ThickenedMap.sectionDeriv_markPerturbation_eq_sum_variation`).
The operators `D i` are real Cauchy–Riemann operators since `x.u` solves the inhomogeneous
equation of the frozen term on each component
(`ThickenedMap.solvesInhomogeneousCauchyRiemannAt_frozenInhomogeneousTerm`). Each `D i` is defined
by its formula in charts, not as the linearization minus `K i`, since the linearization is only
defined along smooth families; it is the operator `D_u` of McDuff–Salamon, Proposition 3.1.1, with
the extra term of the inhomogeneous equation.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.5 and the proof of Lemma 9.2.9.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Proposition 3.1.1.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold VectorBundle.ComplexToReal

namespace SymplecticGeometry

namespace StableMap

open TauCeti

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M}
  {β : secondHomology M} {A : Finset (Datum I M g n)}

namespace ThickenedMap

variable (x : ThickenedMap Jfam β A)

open Classical in
/-- **The extra marks** of a thickened map `x`: the finite set of the points
`(x.marking α).point (.inr k)` of the curve, over all data `α` and all indices `k`. -/
def extraMarks : Finset (Σ i, x.curve.X i) :=
  Finset.univ.biUnion fun α : A ↦ Finset.univ.image fun k ↦ (x.marking α).point (.inr k)

/-- A point lies in the extra marks of `x` exactly when it is the `k`-th extra mark of some datum
`α`. -/
@[simp]
theorem mem_extraMarks_iff (z : Σ i, x.curve.X i) :
    z ∈ x.extraMarks ↔ ∃ (α : A) (k : Fin α.val.r), (x.marking α).point (.inr k) = z := by
  classical
  simp [extraMarks]

/-- The `k`-th extra mark of a datum lies in the extra marks of `x`. -/
theorem marking_point_inr_mem_extraMarks (α : A) (k : Fin α.val.r) :
    (x.marking α).point (.inr k) ∈ x.extraMarks :=
  (x.mem_extraMarks_iff _).2 ⟨α, k, rfl⟩

variable [FiniteDimensional ℝ F]

/-- **The velocity of the auxiliary marks of a datum, from values at the extra marks.** For a
family `vs` of tangent vectors of `M` at the images under `x.u` of the extra marks, the tuple
whose `j`-th entry is `ThickenedMap.markDirectionL α σⱼ` applied to the vector at the extra mark
`x_σⱼ`, where `σⱼ = (x.φ α).perm.symm j` is the extra mark that `x.φ α` carries to the `j`-th
auxiliary mark of the fibre. Along a smooth family with variation `vs` at the extra marks, this is
the velocity of the motion of the marks
(`ThickenedMap.mfderiv_markDirection_comp_apply_one`). -/
def markVelocity (α : A) : (∀ z : x.extraMarks, TangentSpace I (x.u z)) →ₗ[ℝ] Fin α.val.r → ℂ :=
  LinearMap.pi fun j ↦ (x.markDirectionL α ((x.φ α).perm.symm j)).toLinearMap ∘ₗ
    LinearMap.proj (R := ℝ) (φ := fun z : x.extraMarks ↦ TangentSpace I (x.u z))
      ⟨_, x.marking_point_inr_mem_extraMarks α ((x.φ α).perm.symm j)⟩

@[simp]
theorem markVelocity_apply (α : A) (vs : ∀ z : x.extraMarks, TangentSpace I (x.u z))
    (j : Fin α.val.r) :
    x.markVelocity α vs j = x.markDirectionL α ((x.φ α).perm.symm j)
      (vs ⟨_, x.marking_point_inr_mem_extraMarks α ((x.φ α).perm.symm j)⟩) :=
  (rfl)

variable (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ F = 2 * Module.finrank ℂ G)] (w : ∀ α : A, α.val.chart.Unfolding (x.b α))

/-- **The part of finite rank of the linearization at a thickened map**, at a point `z`: on values
`vs` of a variation at the extra marks and a parameter direction `ė`, the frozen term of `ė` at
`x.u` and `z`, plus the sum over the data `α` of the mark terms of `x.e α` at `z` and `x.u z`
(`ThickenedMap.markTermIn`) in the direction `ThickenedMap.markVelocity x α vs`. -/
def splittingTerm (z : Σ i, x.curve.X i) :
    ((∀ z : x.extraMarks, TangentSpace I (x.u z)) × ((α : A) → α.val.E)) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (x.u z) :=
  (x.frozenPerturbation.toFun x.u z).toLinearMap ∘ₗ LinearMap.snd ℝ _ _ +
    ∑ α : A, ((x.markTermIn w α z (x.u z)).flip (x.e α)) ∘ₗ x.markVelocity α ∘ₗ
      LinearMap.fst ℝ _ _

@[simp]
theorem splittingTerm_apply (z : Σ i, x.curve.X i)
    (q : (∀ z : x.extraMarks, TangentSpace I (x.u z)) × ((α : A) → α.val.E)) :
    x.splittingTerm w z q = x.frozenPerturbation.toFun x.u z q.2 +
      ∑ α : A, x.markTermIn w α z (x.u z) (x.markVelocity α q.1) (x.e α) := by
  simp [splittingTerm]

/-- The part of finite rank is smooth on each component of the curve: for fixed `q`, the map
`v ↦ (x.u z, splittingTerm x w z q v)` from the tangent bundle of `X i` to that of `M`, with `z`
the base point of `v`, is smooth. -/
theorem contMDiff_splittingTerm (i : x.curve.ι)
    (q : (∀ z : x.extraMarks, TangentSpace I (x.u z)) × ((α : A) → α.val.E)) :
    ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞ fun v : TangentBundle 𝓘(ℝ, ℂ) (x.curve.X i) ↦
      (⟨x.u ⟨i, v.proj⟩, x.splittingTerm w ⟨i, v.proj⟩ q v.snd⟩ : TangentBundle I M) := by
  have hu := x.contMDiff i
  refine ((x.contMDiff_frozenPerturbation_toFun_comp w hu q.2).add_sectionAlong
    (ContMDiff.sum_sectionAlong Finset.univ _ (hu.comp (contMDiff_proj _)) fun α _ ↦
      x.contMDiff_markTermIn_comp w α hu (x.markVelocity α q.1) (x.e α))).congr fun v ↦ ?_
  rw [splittingTerm_apply]
  simp

/-- The values of the part of finite rank are complex antilinear, for the structure of the curve
at `z` and `Jfam x.p` at `x.u z`. -/
theorem isComplexAntilinear_splittingTerm (z : Σ i, x.curve.X i)
    (q : (∀ z : x.extraMarks, TangentSpace I (x.u z)) × ((α : A) → α.val.E)) :
    IsComplexAntilinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
        z.2).toLinearMap
      ((Jfam x.p).almostComplexStructureAt (x.u z)).toLinearMap
      (x.splittingTerm w z q).toLinearMap := by
  rw [splittingTerm_apply, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_sum]
  refine (x.frozenPerturbation.isComplexAntilinear x.u z q.2).add <|
    Finset.sum_induction _ _ (fun _ _ ↦ IsComplexAntilinear.add) isComplexAntilinear_zero
      fun α _ ↦ ?_
  rw [markTermIn_apply, LinearMap.coe_toContinuousLinearMap]
  exact isComplexAntilinear_complexAntilinearPart (AlmostComplexStructure.square_neg _)
    (AlmostComplexStructure.square_neg _) _

variable [T2Space M] [I.Boundaryless]

/-- **The linearization at a thickened map.** Let `t ↦ (u t, e t)` be a smooth family through
`(x.u, x.e)`, `f` a smooth map that agrees with `u 0` on the component `X i`, and `ξ` the section
of `f^*(TM, J)`, for `J = Jfam x.p`, given by the variation `∂_t u t` at `t = 0` along `X i`. Then
at `⟨i, y⟩` the vertical linearization of the perturbation term `ThickenedMap.regPerturbation x w`
along the family is the linearized operator of the inhomogeneous equation of the frozen term at
`x.e` (`ThickenedMap.frozenInhomogeneousTerm`), applied to `ξ` and read in `TM`, plus the part of
finite rank `ThickenedMap.splittingTerm` of the values of the variation at the extra marks and of
`∂_t e t` at `t = 0`. No condition at the nodes is needed. -/
theorem linearization_regPerturbation_eq {u : ℝ → (Σ i, x.curve.X i) → M}
    {e : ℝ → (α : A) → α.val.E} (hu : IsSmoothFamily I u) (he : ContDiff ℝ ∞ e) (hu0 : u 0 = x.u)
    (he0 : e 0 = x.e) {i : x.curve.ι} {f : C^∞⟮𝓘(ℝ, ℂ), x.curve.X i; I, M⟯}
    (hf : ∀ y, f y = u 0 ⟨i, y⟩) {ξ : ∀ y, ((Jfam x.p).pullbackComplexStructure f).Fiber y}
    (hξ : ∀ y, ((Jfam x.p).pullbackComplexStructure f).fiberEquiv y (ξ y) = variation I u ⟨i, y⟩)
    (y : x.curve.X i) (v : TangentSpace 𝓘(ℝ, ℂ) y) :
    linearization (x.regPerturbation w) u e ⟨i, y⟩ v =
      HAdd.hAdd (α := TangentSpace I (u 0 ⟨i, y⟩)) (β := TangentSpace I (u 0 ⟨i, y⟩))
        (((Jfam x.p).pullbackComplexStructure f).fiberEquiv y
          (inhomogeneousLinearizedCauchyRiemannOperator f (Jfam x.p)
            (x.frozenInhomogeneousTerm w i x.e) ξ y v))
        (x.splittingTerm w ⟨i, y⟩ (fun z ↦ variation I u z, deriv e 0) v) := by
  have hc : ContinuousAt (fun t ↦ u t ⟨i, y⟩) 0 := (hu.continuous _).continuousAt
  -- The derivative of the perturbation term is that of the frozen term plus that of the mark
  -- term.
  have hsplit : sectionDeriv u (fun t z ↦ (x.regPerturbation w).toFun (u t) z (e t)) ⟨i, y⟩ =
      sectionDeriv u (fun t z ↦ x.frozenPerturbation.toFun (u t) z (e t)) ⟨i, y⟩ +
        sectionDeriv u (fun t z ↦ (x.markPerturbation w).toFun (u t) z (e t)) ⟨i, y⟩ := by
    simp only [regPerturbation_toFun_apply, add_apply]
    exact sectionDeriv_add hc (x.frozenPerturbation.differentiableAt_sectionInChart u e _ hu he)
      ((x.markPerturbation w).differentiableAt_sectionInChart u e _ hu he)
  rw [linearization_eq_add _ hu he, hsplit, ← add_assoc, ← linearization_eq_add _ hu he,
    sectionDeriv_markPerturbation_eq_sum_variation hu hu0 he.continuous.continuousAt,
    IsAddApply.add_apply,
    linearization_eq_fiberEquiv_inhomogeneousLinearizedCauchyRiemannOperator_add le_top
      (x.frozenInhomogeneousTerm w i x.e) x.frozenPerturbation hu he
      (fun w' ↦ he0 ▸ x.frozenPerturbation_toFun_eq_frozenInhomogeneousTerm w w' i y _) hf hξ v]
  refine (add_assoc (G := TangentSpace I (u 0 ⟨i, y⟩)) _ _ _).trans ?_
  congr 1
  rw [splittingTerm_apply]
  -- The terms at `u 0` are those at `x.u`; they are rewritten one by one, since `u 0` also
  -- appears in the types of the tangent spaces.
  have h1 : x.frozenPerturbation.toFun (u 0) ⟨i, y⟩ = x.frozenPerturbation.toFun x.u ⟨i, y⟩ := by
    rw [hu0]
  have h2 (α : A) (d : Fin α.val.r → ℂ) :
      x.markTermIn w α ⟨i, y⟩ (u 0 ⟨i, y⟩) d (x.e α) =
        x.markTermIn w α ⟨i, y⟩ (x.u ⟨i, y⟩) d (x.e α) := by
    rw [hu0]
  simp only [he0, h1, h2, add_apply]
  -- The directions of the mark terms are `markVelocity` of the variation, by its definition.
  rfl

/-- **The splitting of the linearization at a thickened map.** Let `x` be a thickened map and
`w α` unfoldings of the charts of its data at the points `x.b α`. At `(x.u, x.e)`, the vertical
linearization of the perturbation term `ThickenedMap.regPerturbation x w` of the regular locus
splits with
* `D i` the linearized operator of the inhomogeneous Cauchy–Riemann equation
  `∂bar_J f + ν(·, f) = 0` at the restriction `f` of `x.u` to `X i`, for `J = Jfam x.p` and `ν`
  the frozen term at the parameters `x.e` (`ThickenedMap.frozenInhomogeneousTerm`), which `f`
  solves;
* the extra marks of all the data as points (`ThickenedMap.extraMarks`);
* `K i` the part of finite rank `ThickenedMap.splittingTerm` on `X i`, read in the complex bundle
  `f^*(TM, J)`: the frozen term of the parameter direction, plus the mark terms in the direction
  of the velocity of the auxiliary marks given by the values of the variation at the extra marks.

This is the form of the linearization in Pardon's proof of Lemma 9.2.9, with the motion of the
extra marks entering through finitely many values of the variation. -/
def linearizationSplitting :
    LinearizationSplitting G x.curve.data (x.regPerturbation w) x.u x.e x.contMDiff :=
  -- On each component, the restriction of `x.u` solves the equation of the frozen term.
  have hf (i : x.curve.ι) (y : x.curve.X i) : SolvesInhomogeneousCauchyRiemannAt
      (x.frozenInhomogeneousTerm w i x.e) (componentMap x.contMDiff i) y := by
    rw [show ⇑(componentMap x.contMDiff i) = fun y ↦ x.u ⟨i, y⟩ from
      funext (componentMap_apply x.contMDiff i)]
    exact x.solvesInhomogeneousCauchyRiemannAt_frozenInhomogeneousTerm w i y
  { D i := inhomogeneousLinearizedCauchyRiemannOperator (componentMap x.contMDiff i) (Jfam x.p)
      (x.frozenInhomogeneousTerm w i x.e)
    isRealCauchyRiemannOperator i :=
      isRealCauchyRiemannOperator_inhomogeneousLinearizedCauchyRiemannOperator (G := G)
        (f := componentMap x.contMDiff i) (J := Jfam x.p) (ν := x.frozenInhomogeneousTerm w i x.e)
        (hn := le_top) (hf := hf i)
    contMDiffCovariantDerivativeOn i :=
      contMDiffCovariantDerivativeOn_inhomogeneousLinearizedCauchyRiemannOperator (G := G)
        (f := componentMap x.contMDiff i) (J := Jfam x.p) (ν := x.frozenInhomogeneousTerm w i x.e)
        (hf := hf i)
    point := x.extraMarks
    K i :=
      { toFun q := ⟨_, ((Jfam x.p).contMDiff_hom_pullback_fiberEquiv_symm_comp_iff G
            (componentMap x.contMDiff i).contMDiff fun y ↦ x.splittingTerm w ⟨i, y⟩ q).2
            ((x.contMDiff_splittingTerm w i q).congr fun v ↦ by rw [componentMap_apply])⟩
        map_add' q q' := ContMDiffSection.ext fun y ↦ by
          simp only [map_add]
          exact ContinuousLinearMap.comp_add _ _ _
        map_smul' c q := ContMDiffSection.ext fun y ↦ by
          simp only [map_smul]
          exact ContinuousLinearMap.ext fun v ↦ map_smul ((((Jfam x.p).pullbackComplexStructure
            (componentMap x.contMDiff i)).fiberEquiv y).symm) c _ }
    isZeroOneForm i q y :=
      ((Jfam x.p).isZeroOneForm_pullback_fiberEquiv_symm_comp_iff _ (componentMap x.contMDiff i)
        _).2 (componentMap_apply x.contMDiff i y ▸ x.isComplexAntilinear_splittingTerm w ⟨i, y⟩ q)
    linearization_eq u e hu0 he0 hu he _hn i ξ hξ y v := by
      rw [x.linearization_regPerturbation_eq w hu he hu0 he0
        (fun y' ↦ by rw [componentMap_apply, hu0]) hξ, map_add]
      congr 1
      exact ((((Jfam x.p).pullbackComplexStructure (componentMap x.contMDiff i)).fiberEquiv
        y).apply_symm_apply _).symm }

/-- The operators of `linearizationSplitting` are the linearized operators of the inhomogeneous
equation of the frozen term at `x.e`, at the restrictions of `x.u`. -/
@[simp]
theorem linearizationSplitting_D (i : x.curve.ι) :
    (x.linearizationSplitting G w).D i =
      inhomogeneousLinearizedCauchyRiemannOperator (componentMap x.contMDiff i) (Jfam x.p)
        (x.frozenInhomogeneousTerm w i x.e) :=
  (rfl)

/-- The points of `linearizationSplitting` are the extra marks. -/
@[simp]
theorem linearizationSplitting_point : (x.linearizationSplitting G w).point = x.extraMarks :=
  (rfl)

/-- The part of finite rank of `linearizationSplitting`, read in `TM`, is
`ThickenedMap.splittingTerm`. -/
@[simp]
theorem fiberEquiv_linearizationSplitting_K_apply (i : x.curve.ι)
    (q : (∀ z : (x.linearizationSplitting G w).point, TangentSpace I (x.u z)) ×
      ((α : A) → α.val.E))
    (y : x.curve.X i) (v : TangentSpace 𝓘(ℝ, ℂ) y) :
    ((Jfam x.p).pullbackComplexStructure (componentMap x.contMDiff i)).fiberEquiv y
        ((x.linearizationSplitting G w).K i q y v) =
      x.splittingTerm w ⟨i, y⟩
        (fun z ↦ q.1 ⟨z, (x.linearizationSplitting_point G w).symm ▸ z.property⟩, q.2) v :=
  (((Jfam x.p).pullbackComplexStructure (componentMap x.contMDiff i)).fiberEquiv
    y).apply_symm_apply _

end ThickenedMap

variable [FiniteDimensional ℝ F] [T2Space M] [I.Boundaryless] {G : Type*} [NormedAddCommGroup G]
  [NormedSpace ℂ G] [FiniteDimensional ℂ G] [Fact (Module.finrank ℝ F = 2 * Module.finrank ℂ G)]

open MeasureTheory in
/-- **The regular locus is the Sobolev surjectivity condition.** Let `x` be a thickened map with
finite automorphism group, and let `𝒜 i` be finite bundle atlases of the complex bundles
`(x.u|_{X i})^*(TM, J)`, `J = Jfam x.p`, on the components of its curve. For `1 < p < ∞` and
`2 < (k + 1) p`, the class of `x` is in the regular locus exactly when the automorphism group of
`x` is trivial and, for some family `w` of unfoldings of the charts at the points `x.b α`, the
Sobolev realization (`LinearizationSplitting.sobolevL`) of `ThickenedMap.linearizationSplitting`,
from the pairs of Sobolev sections of order `k + 1` that agree at the nodes and parameter
directions to the Sobolev `(0,1)`-forms of order `k`, is onto. For `k = 0` this is the `W^{1,p}`
condition, `p > 2`, of [Pardon2016], Definition 9.2.5, except that the linearized
term is `regPerturbation x w`, which has the derivative of Pardon's term with moving marks along
smooth families (`ThickenedMap.sectionDeriv_movingPullback_eq`). -/
theorem mk_mem_regLocus_iff_surjective_sobolevL [SigmaCompactSpace M] (x : ThickenedMap Jfam β A)
    (hx : Finite (CategoryTheory.Aut x))
    (𝒜 : ∀ i, FiniteBundleAtlas ℂ (x.curve.X i) G
      ((Jfam x.p).pullbackComplexStructure (componentMap x.contMDiff i)).Fiber)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hkp : 2 < ((k + 1 : ℕ) : ℝ≥0∞) * p) :
    thickened.mk x hx ∈ regLocus Jfam β A ↔ Subsingleton (CategoryTheory.Aut x) ∧
      ∃ w : ∀ α : A, α.val.chart.Unfolding (x.b α),
        Function.Surjective ((x.linearizationSplitting G w).sobolevL 𝒜 p k hkp) := by
  rw [mk_mem_regLocus_iff]
  exact and_congr_right fun _ ↦ exists_congr fun w ↦
    (x.linearizationSplitting G w).isRegularAt_iff_surjective_sobolevL 𝒜 p k hp hp_top hkp
      (x.delbar_add_regPerturbation_eq_zero w) x.apply_fstPoint

end StableMap

end SymplecticGeometry

end
