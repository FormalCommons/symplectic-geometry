/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Action
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv

/-!
# The regular terms of thickened trajectories under the action of the groups of the data

A family `γ : (α : A) → Equiv.Perm (Fin α.val.2.r)` acts on thickened Floer trajectories
(`Floer/Moduli/Thickening/Action.lean`): `γ • x` keeps the pre-trajectory of `x`, relabels the
extra marks of each datum `α` by `γ α`, moves `x.b α` by `g = α.val.2.permEquiv.symm (γ α)`,
follows `x.φ α` by the isomorphism of fibres `ε = α.val.2.chart.fibreIso g (x.b α)`, and sends
`x.e α` to `α.val.2.ρ (γ α) (x.e α)`. A family `w` of unfoldings at the points `x.b α` gives the
family `fun α ↦ (w α).smul g` at the points `(γ • x).b α = g • x.b α`. This file shows that the
regular terms of the regular locus ([Pardon2016], §10 and Appendix C) of `γ • x`, for these
moved unfoldings and the vector `α.val.2.ρ (γ α) e`, are those of `x` for `w` and `e`, for every
map `u` and simplex coordinate `s` on the punctured domain: a step towards the invariance of the
regular locus under the action of the groups of the data.

## Main results

* `Floer.ThickenedTrajectory.smul_extraMarkPoint` and
  `Floer.ThickenedTrajectory.smul_markCorrection`:
  the `k`-th extra mark of `γ • x` and its correction are the extra mark of label `(γ α).symm k`
  of `x` and its correction. On a cylinder the corrections agree by
  `ThickenedTrajectory.cylinderMarkCorrection_eq_of_mfderiv_eq`; on a sphere both are the normal
  correction of the same transverse map at the same point.
* `Floer.ThickenedTrajectory.mfderiv_smul_φ`: the real derivative of `(γ • x).φ α` is that of
  `x.φ α` followed by that of `ε`, since the relabelling `AuxiliaryIso.reindexPerm` acts as the
  identity (`Floer.ThickenedTrajectory.coe_smul_φ`).
* `Floer.ThickenedTrajectory.smul_markDirection_apply`: the `k`-th entry of the motion of the
  extra marks of `γ • x` is the entry of label `(γ α).symm k` for `x`, moved by the derivative of
  `ε`; and `Floer.ThickenedTrajectory.mfderiv_mapPosition_inv_fibreIso_smul_markDirection`: the
  differential of `AuxiliaryIso.mapPosition` for `ε⁻¹` carries the motion of the marks of `γ • x`
  back to that of `x`, the permutation `γ α` of `ε` undoing the relabelling.
* `Floer.ThickenedTrajectory.smul_markTerm`: the mark terms agree. The perturbation of
  `α.val.2.ρ (γ α) e` is `g` acting on that of `e`
  (`ThickeningDatum.coe_perturbation_ρ_permEquiv`), so
  `CurveChart.pullbackIsoDeriv_smul_unfolding_apply` reads the derivative of the pullback along
  `(w α).smul g` as the one along `w α` in the direction of the previous result, composed with
  the derivative of `ε⁻¹`, which cancels the derivative of `ε` in that of `(γ • x).φ α`.
* `Floer.ThickenedTrajectory.smul_regCylinderTerm` and
  `Floer.ThickenedTrajectory.smul_regSphereTerm`: the regular terms agree; their frozen parts
  agree by `ThickenedTrajectory.cylinderPerturbation_smul` and
  `ThickenedTrajectory.spherePerturbation_smul` (`Thickening/Action.lean`), and their mark parts
  by `smul_markTerm`.

The proofs adapt those of the stable-map analogues
`SymplecticGeometry.StableMap.ThickenedMap.mfderiv_smul_φ`,
`SymplecticGeometry.StableMap.ThickenedMap.smul_markDirection_apply`,
`SymplecticGeometry.StableMap.ThickenedMap.mfderiv_mapPosition_inv_fibreIso_smul_markDirection`
and `SymplecticGeometry.StableMap.ThickenedMap.smul_markTerm`
(`StableMap/Thickening/RegularSMul/MarkTerm.lean`), and
`SymplecticGeometry.StableMap.ThickenedMap.smul_frozenPerturbation`
(`StableMap/Thickening/RegularSMul/Frozen.lean`) for the regular terms. Unlike there, the action
relabels the extra marks, so the entries of the motion of the marks are permuted, and no
antilinear part is taken in the terms.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, the regular loci of thickened moduli spaces of
  Floer trajectories, and Appendix C.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory HomotopyGroup Set TauCeti TauCeti.NodalGluing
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
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) (x : ThickenedTrajectory σ p q β h 𝔰 A) (α : A)


/-! ### The extra marks and their corrections -/

/-- The `k`-th extra mark of `α` for `γ • x` is the extra mark of label `(γ α).symm k` of `x`. -/
@[simp]
theorem smul_extraMarkPoint (k : Fin α.val.2.r) :
    (γ • x).extraMarkPoint α k = x.extraMarkPoint α ((γ α).symm k) := by
  refine Subtype.ext ?_
  rw [coe_extraMarkPoint, coe_extraMarkPoint, point_smul_marking, Sum.map_inr]
  -- the domain and the punctures of `γ • x` are those of `x` (`smul_toPreTrajectory`,
  -- `smul_start`, `smul_stop`); they occur in the types of the points, so `rw` cannot use them
  rfl

/-- On a cylinder, the correction of the `k`-th extra mark of `α` for `γ • x` is that of the extra
mark of label `(γ α).symm k` of `x`. -/
private theorem smul_markCorrection_of_mem_range (k : Fin α.val.2.r)
    (hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr ((γ α).symm k)))).1 ∈ range x.domain.cylinders)
    (d : TangentSpace I (x.u (x.extraMarkPoint α ((γ α).symm k))) × (Fin n → ℝ)) :
    (γ • x).markCorrection α k d = x.markCorrection α ((γ α).symm k) d := by
  obtain ⟨i, hk⟩ := hv
  replace hk := hk.symm
  obtain ⟨y, hy⟩ := x.exists_cylinderPoint_eq_extraMarkPoint α ((γ α).symm k) hk
  have hk' : ((γ • x).domain.segmentIncl ((γ • x).start α) ((γ • x).stop α)
      ((γ • x).start_lt_stop α) (((γ • x).marking α).point (.inr k))).1 =
        (γ • x).domain.cylinders i := by
    rw [point_smul_marking, Sum.map_inr]
    exact hk
  have hy' : (γ • x).domain.cylinderPoint i y = (γ • x).extraMarkPoint α k := by
    rw [smul_extraMarkPoint]
    exact hy
  -- by uniqueness, the corrections in the coordinates `(s, t)` agree: the maps read through the
  -- face are those of `x`
  have hC := (γ • x).cylinderMarkCorrection_eq_of_mfderiv_eq hk' hy' hk hy rfl rfl d
  rw [(γ • x).markCorrection_eq_of_cylinderPoint_eq α k hk' hy' d,
    x.markCorrection_eq_of_cylinderPoint_eq α ((γ α).symm k) hk hy d]
  exact congrArg (OnePoint.cylinderExpDeriv y) hC

/-- On a component that is not a cylinder, the correction of the `k`-th extra mark of `α` for
`γ • x` is that of the extra mark of label `(γ α).symm k` of `x`. -/
private theorem smul_markCorrection_of_notMem_range (k : Fin α.val.2.r)
    (hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr ((γ α).symm k)))).1 ∉ range x.domain.cylinders)
    (d : TangentSpace I (x.u (x.extraMarkPoint α ((γ α).symm k))) × (Fin n → ℝ)) :
    (γ • x).markCorrection α k d = x.markCorrection α ((γ α).symm k) d := by
  have hpt : ((γ • x).marking α).point (.inr k) = (x.marking α).point (.inr ((γ α).symm k)) := by
    rw [point_smul_marking, Sum.map_inr]
  have hv' : ((γ • x).domain.segmentIncl ((γ • x).start α) ((γ • x).stop α)
      ((γ • x).start_lt_stop α) (((γ • x).marking α).point (.inr k))).1 ∉
        range (γ • x).domain.cylinders := by
    rw [hpt]
    exact hv
  -- the mark `P` is generalized, so that it can be replaced by the mark of `x`, on which the
  -- transversality, the membership in the divisor and the component depend
  have key : ∀ P, P = (x.marking α).point (.inr ((γ α).symm k)) →
      ∀ (hvP : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) P).1 ∉
          range x.domain.cylinders)
        (ht : IsTransverseAt 𝓘(ℝ, ℂ) I α.val.2.divisor
          (fun z ↦ x.faceMap α.val.fst.val.e (x.domain.spherePoint hvP z))
          (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) P).2)
        (hz : x.faceMap α.val.fst.val.e (x.domain.spherePoint hvP
          (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α) P).2) ∈
            simplexIncl M _ '' α.val.2.divisor) (V : _),
        (ht.normalCorrection α.val.2.isDivisorModel_divisor hz Complex.finrank_real_complex V :
          ℂ) =
          (x.isTransverseAt_sphere_extraMark hv).normalCorrection
            α.val.2.isDivisorModel_divisor (x.faceMap_spherePoint_mem_divisor hv)
            Complex.finrank_real_complex V := by
    rintro _ rfl _ _ _ _
    rfl
  refine ((γ • x).markCorrection_of_notMem_range α k hv' d).trans ?_
  refine ((γ • x).sphereMarkCorrection_eq_normalCorrection_apply hv' d).trans ?_
  refine (key _ hpt hv' _ _ _).trans ?_
  rw [x.markCorrection_of_notMem_range α _ hv d,
    x.sphereMarkCorrection_eq_normalCorrection_apply hv d]
  -- the displacements read through the face are `(v, 0, L w)` for both trajectories
  obtain ⟨v, w⟩ := d
  exact congrArg _
    (((γ • x).markDisplacement_apply α ((γ • x).domain.spherePoint hv' _) v w).trans
      (x.markDisplacement_apply α (x.domain.spherePoint hv _) v w).symm)

/-- The correction of the `k`-th extra mark of `α` for `γ • x` is that of the extra mark of
label `(γ α).symm k` of `x`: the two marks are the same point of the same pre-trajectory. -/
@[simp]
theorem smul_markCorrection (k : Fin α.val.2.r)
    (d : TangentSpace I (x.u (x.extraMarkPoint α ((γ α).symm k))) × (Fin n → ℝ)) :
    (γ • x).markCorrection α k d = x.markCorrection α ((γ α).symm k) d := by
  by_cases hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr ((γ α).symm k)))).1 ∈ range x.domain.cylinders
  · exact smul_markCorrection_of_mem_range γ x α k hv d
  · exact smul_markCorrection_of_notMem_range γ x α k hv d

/-! ### The motion of the extra marks -/

/-- The isomorphism `(γ • x).φ α` acts as `x.φ α` followed by the isomorphism of fibres
`α.val.2.chart.fibreIso (α.val.2.permEquiv.symm (γ α)) (x.b α)`: the relabelling
`AuxiliaryIso.reindexPerm` before it is the identity of the segment. -/
theorem coe_smul_φ :
    ⇑((γ • x).φ α) =
      ⇑((x.φ α).trans (α.val.2.chart.fibreIso (α.val.2.permEquiv.symm (γ α)) (x.b α))) := by
  funext z
  refine (AuxiliaryIso.trans_apply _ _ z).trans ?_
  exact congrArg _ (AuxiliaryIso.reindexPerm_symm_apply _ _ z)

/-- **The differential of `(γ • x).φ α`**: the real derivative of `x.φ α` at `z` followed by that
of `α.val.2.chart.fibreIso (α.val.2.permEquiv.symm (γ α)) (x.b α)` at `x.φ α z`. -/
theorem mfderiv_smul_φ
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((γ • x).φ α) z =
      ((α.val.2.chart.fibreIso (α.val.2.permEquiv.symm (γ α)) (x.b α)).toIso.realMFDeriv
          (x.φ α z)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z) := by
  rw [coe_smul_φ, Iso.realMFDeriv_def]
  exact AuxiliaryIso.mfderiv_trans _ _ z

/-- **The motion of the extra marks of `γ • x`.** Its `k`-th entry is the entry of label
`(γ α).symm k` of the motion of the extra marks of `x`, moved by the real derivative of
`α.val.2.chart.fibreIso (α.val.2.permEquiv.symm (γ α)) (x.b α)` at the image of that mark under
`x.φ α`. -/
theorem smul_markDirection_apply (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) (k : Fin α.val.2.r) :
    (γ • x).markDirection α u s k =
      (α.val.2.chart.fibreIso (α.val.2.permEquiv.symm (γ α)) (x.b α)).toIso.realMFDeriv
        (x.φ α ((x.marking α).point (.inr ((γ α).symm k))))
        (x.markDirection α u s ((γ α).symm k)) := by
  have hpt : ((γ • x).marking α).point (.inr k) = (x.marking α).point (.inr ((γ α).symm k)) := by
    rw [point_smul_marking, Sum.map_inr]
  have hd := congrArg (fun P : x.domain.punctured ↦
      ((chartDisplacement I (x.u P) (u P) : E), s P - x.domain.simplexCoord x.flowLine P))
    (smul_extraMarkPoint γ x α k)
  -- the mark `P` is generalized, so that it can be replaced by the mark of `x`, through which the
  -- tangent spaces of the derivatives are typed
  have key : ∀ P, P = (x.marking α).point (.inr ((γ α).symm k)) → ∀ V : ℂ,
      (α.val.2.chart.fibreIso (α.val.2.permEquiv.symm (γ α)) (x.b α)).toIso.realMFDeriv
          (x.φ α P) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) P V) =
        (α.val.2.chart.fibreIso (α.val.2.permEquiv.symm (γ α)) (x.b α)).toIso.realMFDeriv
          (x.φ α ((x.marking α).point (.inr ((γ α).symm k))))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) ((x.marking α).point (.inr ((γ α).symm k))) V) := by
    rintro _ rfl _
    rfl
  refine (markDirection_apply (γ • x) α k u s).trans ?_
  refine (DFunLike.congr_fun (mfderiv_smul_φ γ x α _) _).trans ?_
  refine (key _ hpt _).trans ?_
  rw [markDirection_apply]
  exact congrArg _ (congrArg _ ((smul_markCorrection γ x α k _).trans (congrArg _ hd)))

/-- **The motion of the extra marks of `γ • x`, read over the base point of `x`.** The
differential of `AuxiliaryIso.mapPosition` for the inverse of
`ε = α.val.2.chart.fibreIso (α.val.2.permEquiv.symm (γ α)) (x.b α)`, at the present position of
the auxiliary marks of the fibre over `(γ • x).b α`, carries the motion of the extra marks of
`γ • x` to that of `x`: it moves each entry back by the derivative of `ε⁻¹`, and permutes the
entries by the permutation `γ α` of `ε`, which undoes the relabelling. -/
theorem mfderiv_mapPosition_inv_fibreIso_smul_markDirection (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) :
    mfderiv (ModelWithCorners.pi fun _ : Fin α.val.2.r ↦ 𝓘(ℝ, ℂ))
        (ModelWithCorners.pi fun _ : Fin α.val.2.r ↦ 𝓘(ℝ, ℂ))
        (Groupoid.inv (α.val.2.chart.fibreIso (α.val.2.permEquiv.symm (γ α)) (x.b α))).mapPosition
        ((α.val.2.chart.fibre (α.val.2.permEquiv.symm (γ α) • x.b α)).marking.point ∘ Sum.inr)
        ((γ • x).markDirection α u s) =
      x.markDirection α u s := by
  set ε := α.val.2.chart.fibreIso (α.val.2.permEquiv.symm (γ α)) (x.b α)
  funext j
  have hperm : (Groupoid.inv ε).perm.symm j = γ α j := by
    rw [AuxiliaryMarkedCurve.inv_def, AuxiliaryIso.perm_symm, Equiv.symm_symm,
      α.val.2.perm_fibreIso, MulEquiv.apply_symm_apply]
  have hpt : (α.val.2.chart.fibre (α.val.2.permEquiv.symm (γ α) • x.b α)).marking.point
      (.inr (γ α j)) = ε.toIso (x.φ α ((x.marking α).point (.inr j))) := by
    rw [AuxiliaryIso.coe_toIso, AuxiliaryIso.apply_inr, AuxiliaryIso.apply_inr, x.perm_φ_eq_one,
      Equiv.Perm.one_apply, α.val.2.perm_fibreIso, MulEquiv.apply_symm_apply]
  rw [AuxiliaryIso.mfderiv_mapPosition_apply, hperm]
  simp only [Function.comp_apply]
  rw [smul_markDirection_apply, Equiv.symm_apply_apply, hpt]
  have h := DFunLike.congr_fun (AuxiliaryMarkedCurve.realMFDeriv_inv_comp_realMFDeriv ε
    (x.φ α ((x.marking α).point (.inr j)))) (x.markDirection α u s j)
  rw [Iso.realMFDeriv_def (e := (Groupoid.inv ε).toIso),
    AuxiliaryIso.coe_toIso (Groupoid.inv ε)] at h
  exact h

/-! ### The mark terms and the regular terms -/

variable (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- **The mark terms under the action of the groups of the data.** For a family `w` of unfoldings
at the points `x.b α`, the mark term of `γ • x` for the unfoldings
`(w α).smul (α.val.2.permEquiv.symm (γ α))` at the vector `α.val.2.ρ (γ α) e` is the mark term of
`x` for `w` at `e`, for every map `u` and simplex coordinate `s`. -/
theorem smul_markTerm (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (y : M) :
    (γ • x).markTerm (fun α ↦ (w α).smul (α.val.2.permEquiv.symm (γ α))) α (α.val.2.ρ (γ α) e)
        u s z y =
      x.markTerm w α e u s z y := by
  set ε := α.val.2.chart.fibreIso (α.val.2.permEquiv.symm (γ α)) (x.b α)
  have hz : (γ • x).φ α z = ε.toIso (x.φ α z) := by
    rw [coe_smul_φ, AuxiliaryIso.trans_apply, AuxiliaryIso.coe_toIso]
  have hρ : α.val.2.ρ (γ α) e =
      α.val.2.ρ (α.val.2.permEquiv (α.val.2.permEquiv.symm (γ α))) e := by
    rw [MulEquiv.apply_symm_apply]
  refine ((γ • x).markTerm_def _ α _ u s z y).trans ?_
  rw [x.markTerm_def, hz, hρ, α.val.2.coe_perturbation_ρ_permEquiv]
  have h1 := CurveChart.pullbackIsoDeriv_smul_unfolding_apply (w α)
    (α.val.2.chart.perturbationForms_le_smoothRelativeForms (α.val.2.perturbation e).property)
    (α.val.2.permEquiv.symm (γ α)) (x.φ α z) y ((γ • x).markDirection α u s)
  rw [mfderiv_mapPosition_inv_fibreIso_smul_markDirection,
    ← Iso.realMFDeriv_def (Groupoid.inv ε).toIso] at h1
  -- the derivative of `(γ • x).φ α` is that of `x.φ α` followed by that of `ε`
  -- (`mfderiv_smul_φ`), which the derivative of `ε⁻¹` in `h1` cancels
  -- (`AuxiliaryMarkedCurve.realMFDeriv_inv_comp_realMFDeriv`); `rw` cannot use them, since the
  -- derivative of `(γ • x).φ α` is typed through the segment of `γ • x`
  refine DFunLike.ext (F := ℂ →L[ℝ] E) _ _ fun V ↦ ?_
  exact (congrArg₂ (fun (P : ℂ →L[ℝ] E) (D : ℂ →L[ℝ] ℂ) ↦ P (D V)) h1
      (mfderiv_smul_φ γ x α z)).trans
    (congrArg _ (DFunLike.congr_fun (AuxiliaryMarkedCurve.realMFDeriv_inv_comp_realMFDeriv ε _) _))

/-- **The regular terms on a cylinder under the action of the groups of the data.** For a family
`w` of unfoldings at the points `x.b α`, the regular term of `γ • x` on a cylinder for the
unfoldings `(w α).smul (α.val.2.permEquiv.symm (γ α))` at the vector `α.val.2.ρ (γ α) e` is that
of `x` for `w` at `e`, for every map `u` and simplex coordinate `s`. -/
theorem smul_regCylinderTerm (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) (i : Fin (x.domain.length + 1)) (p : ℝ × ℝ) :
    (γ • x).regCylinderTerm (fun α ↦ (w α).smul (α.val.2.permEquiv.symm (γ α))) α
        (α.val.2.ρ (γ α) e) u s i p =
      x.regCylinderTerm w α e u s i p := by
  refine ((γ • x).regCylinderTerm_def _ α _ u s i p).trans ?_
  rw [x.regCylinderTerm_def]
  -- the frozen terms agree by `cylinderPerturbation_smul`, the mark terms by `smul_markTerm`
  exact congrArg₂ (· + ·) (cylinderPerturbation_smul γ x α e u i p)
    (congrArg (fun T ↦ x.domain.segmentCylinderTerm (x.start_lt_stop α) T i p)
      (funext fun z ↦ congrArg ContinuousLinearMap.toLinearMap (smul_markTerm γ x α w e u s z _)))

/-- **The regular terms on a sphere under the action of the groups of the data.** For a family
`w` of unfoldings at the points `x.b α`, the regular term of `γ • x` on a component that is not a
cylinder for the unfoldings `(w α).smul (α.val.2.permEquiv.symm (γ α))` at the vector
`α.val.2.ρ (γ α) e` is that of `x` for `w` at `e`, for every map `u` and simplex coordinate
`s`. -/
theorem smul_regSphereTerm (e : α.val.2.E) (u : x.domain.punctured → M)
    (s : x.domain.punctured → Fin n → ℝ) {v : x.domain.V} (hv : v ∉ range x.domain.cylinders)
    (z : OnePoint ℂ) :
    (γ • x).regSphereTerm (fun α ↦ (w α).smul (α.val.2.permEquiv.symm (γ α))) α
        (α.val.2.ρ (γ α) e) u s hv z =
      x.regSphereTerm w α e u s hv z := by
  refine ((γ • x).regSphereTerm_def _ α _ u s hv z).trans ?_
  rw [x.regSphereTerm_def]
  -- the frozen terms agree by `spherePerturbation_smul`, the mark terms by `smul_markTerm`
  exact congrArg₂ (· + ·) (spherePerturbation_smul γ x α e u hv z)
    (congrArg (fun T ↦ x.domain.segmentSphereTerm (x.start_lt_stop α) T v z)
      (funext fun z' ↦ congrArg ContinuousLinearMap.toLinearMap (smul_markTerm γ x α w e u s z' _)))

end ThickenedTrajectory

end SymplecticGeometry.Floer

end
