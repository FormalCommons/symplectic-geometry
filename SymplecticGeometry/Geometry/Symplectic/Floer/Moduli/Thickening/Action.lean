/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
import SymplecticGeometry.CategoryTheory.Endomorphism
import SymplecticGeometry.Geometry.Symplectic.StableMap.FibreIso

/-!
# The action of the symmetric groups on thickened trajectories

For a finite set `A` of indices of thickening data, the group
`Γ_A = (α : A) → Equiv.Perm (Fin α.val.2.r)` acts on the `A`-thickened Floer trajectories
([Pardon2016], Definition 10.3.2) by relabelling the extra marks of each datum: `γ • x`
(`SymplecticGeometry.Floer.ThickenedTrajectory.smul`) keeps the pre-trajectory and the punctures
of `x`, and at each index `α`

* relabels the extra marks of `marking α` by `γ α`, through `Marking.reindex`: the mark of label
  `j` gets the label `γ α j`;
* moves the point `b α` of the base of the chart by `α.val.2.permEquiv.symm (γ α)`;
* replaces the identification `φ α` with the fibre by `φ α` followed by the matching
  `fibreIso`, read from the relabelled marking through the identity of the segment
  (`TauCeti.NodalGluing.AuxiliaryIso.reindexPerm`); the two permutations of labels cancel
  (`ThickeningDatum.perm_fibreIso`), so that the composite still keeps every label;
* sends the vector `e α` to `α.val.2.ρ (γ α) (e α)`.

The perturbed equations still hold, since the perturbation terms do not change: for any vector
`e` and any map `u`, the terms of `γ • x` at `α.val.2.ρ (γ α) e` are those of `x` at `e`
(`ThickenedTrajectory.cylinderPerturbation_smul`,
`ThickenedTrajectory.spherePerturbation_smul`, from
`ThickeningDatum.cylinderPerturbation_eq_of_coe_eq_trans_fibreIso` and
`ThickeningDatum.spherePerturbation_eq_of_coe_eq_trans_fibreIso`).

## Main definitions and results

* `ThickenedTrajectory.smul` and the `SMul` instance, with the lemmas `smul_toPreTrajectory`,
  `smul_start`, `smul_stop`, `smul_marking`, `point_smul_marking`, `smul_e`, `smul_b` and
  `smul_φ`.
* `ThickenedTrajectory.smulHom γ f`: an arrow `f : x ⟶ y` gives an arrow `γ • x ⟶ γ • y` with
  the same isomorphism of pre-trajectories; it is functorial (`smulHom_id`, `smulHom_comp`, the
  functor `ThickenedTrajectory.smulFunctor γ`), and fully faithful
  (`ThickenedTrajectory.fullyFaithfulSmulFunctor`), with inverse
  `ThickenedTrajectory.homOfSmulHom`.
* The `MulAction` instance: the action laws hold as equalities, since the relabellings of the
  markings compose (`TauCeti.NodalGluing.Marking.reindex_eq_iff`), `permEquiv` and the
  representations `ρ` are multiplicative, and the arrows `fibreIso` are the identity for `1` and
  multiplicative up to the transport along the action laws on the base
  (`SymplecticGeometry.CurveChart.fibreIso_one_comp_eqToHom`,
  `SymplecticGeometry.CurveChart.fibreIso_mul_comp_eqToHom`). The isomorphisms `φ α` are compared
  pointwise (`ThickenedTrajectory.smul_φ_apply`,
  `TauCeti.NodalGluing.AuxiliaryIso.heq_of_apply_eq`).
* Since the functor `smulFunctor γ` is full and faithful, the action keeps the finiteness and the
  triviality of automorphism groups (`ThickenedTrajectory.finite_aut_smul_iff`,
  `ThickenedTrajectory.subsingleton_aut_smul_iff`, from
  `CategoryTheory.Functor.FullyFaithful.finite_aut_iff` and
  `CategoryTheory.Functor.FullyFaithful.subsingleton_aut_iff`), and stability
  (`ThickenedTrajectory.isStable_smul_iff`).

The construction follows the action of the groups of the data on thickened stable maps,
`SymplecticGeometry.StableMap.ThickenedMap.smulHom` and
`SymplecticGeometry.StableMap.ThickenedMap.homOfSmulHom`, whose proofs these follow; there the
group acts through the isomorphisms `φ α`, here it relabels the marks. Both actions are
`MulAction`s, and the proof of the laws follows the `MulAction` instance on
`SymplecticGeometry.CurveChart.Presentation`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.3.2.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory HomotopyGroup TauCeti TauCeti.NodalGluing
open scoped Manifold

namespace SymplecticGeometry

namespace Floer

namespace ThickenedTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
  {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.fst.val) (periodicSolutionLoop p.fst.val)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}

/-! ### The action on thickened trajectories -/

/-- The perturbation term of a datum on a cylinder, for any vector `e` and any map `u`, does not
change under the relabelling by `γ`, written with the expanded fields of `γ • x`: a step of
`ThickenedTrajectory.smul` and of `ThickenedTrajectory.cylinderPerturbation_smul`. -/
private theorem cylinderPerturbation_reindex_trans_fibreIso
    (γ : (α : A) → Equiv.Perm (Fin α.val.2.r))
    (x : ThickenedTrajectory σ p q β h 𝔰 A) (α : A) (e : α.val.2.E) (u : x.domain.punctured → M)
    (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    α.val.2.cylinderPerturbation (x.start_lt_stop α)
        ((x.marking α).reindex (Equiv.sumCongr (Equiv.refl _) (γ α).symm).toEmbedding)
        (α.val.2.ρ (γ α) e)
        ((AuxiliaryIso.reindexPerm 𝓘(ℂ) (⊤ : ℕ∞) (x.marking α) (γ α)).symm.trans
          ((x.φ α).trans (α.val.2.chart.fibreIso (α.val.2.permEquiv.symm (γ α)) (x.b α))))
        u i z =
      α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) u i z := by
  have key := α.val.2.cylinderPerturbation_eq_of_coe_eq_trans_fibreIso (x.start_lt_stop α)
    (α.val.2.permEquiv.symm (γ α)) e (x.φ α)
    (ψ := (AuxiliaryIso.reindexPerm 𝓘(ℂ) (⊤ : ℕ∞) (x.marking α) (γ α)).symm.trans
      ((x.φ α).trans (α.val.2.chart.fibreIso (α.val.2.permEquiv.symm (γ α)) (x.b α))))
    (AuxiliaryIso.coe_reindexPerm_symm_trans _ _ _) u i z
  rwa [MulEquiv.apply_symm_apply] at key

/-- The perturbation term of a datum on a sphere, for any vector `e` and any map `u`, does not
change under the relabelling by `γ`, written with the expanded fields of `γ • x`: a step of
`ThickenedTrajectory.smul` and of `ThickenedTrajectory.spherePerturbation_smul`. -/
private theorem spherePerturbation_reindex_trans_fibreIso
    (γ : (α : A) → Equiv.Perm (Fin α.val.2.r))
    (x : ThickenedTrajectory σ p q β h 𝔰 A) (α : A) (e : α.val.2.E) (u : x.domain.punctured → M)
    {v : x.domain.V} (hv : v ∉ Set.range x.domain.cylinders) (z : OnePoint ℂ) :
    α.val.2.spherePerturbation (x.start_lt_stop α)
        ((x.marking α).reindex (Equiv.sumCongr (Equiv.refl _) (γ α).symm).toEmbedding)
        (α.val.2.ρ (γ α) e)
        ((AuxiliaryIso.reindexPerm 𝓘(ℂ) (⊤ : ℕ∞) (x.marking α) (γ α)).symm.trans
          ((x.φ α).trans (α.val.2.chart.fibreIso (α.val.2.permEquiv.symm (γ α)) (x.b α))))
        u hv z =
      α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) u hv z := by
  have key := α.val.2.spherePerturbation_eq_of_coe_eq_trans_fibreIso (x.start_lt_stop α)
    (α.val.2.permEquiv.symm (γ α)) e (x.φ α)
    (ψ := (AuxiliaryIso.reindexPerm 𝓘(ℂ) (⊤ : ℕ∞) (x.marking α) (γ α)).symm.trans
      ((x.φ α).trans (α.val.2.chart.fibreIso (α.val.2.permEquiv.symm (γ α)) (x.b α))))
    (AuxiliaryIso.coe_reindexPerm_symm_trans _ _ _) u hv z
  rwa [MulEquiv.apply_symm_apply] at key

/-- **The action of `Γ_A` on thickened trajectories.** A family `γ` of permutations of the extra
marks of the data of `A` keeps the pre-trajectory and the punctures, and at each index `α`
relabels the extra marks of `marking α` by `γ α` (the mark of label `j` gets the label `γ α j`),
moves `b α` by `α.val.2.permEquiv.symm (γ α)`, follows `φ α` by the matching `fibreIso`, read
from the relabelled marking, and sends `e α` to `α.val.2.ρ (γ α) (e α)`. It is a `MulAction`
(the instance below). -/
-- Exposed, as `ThickenedTrajectory.restrict` is, so that the pre-trajectory of `γ • x` is that of
-- `x` in the types of its fields and arrows.
@[expose] def smul (γ : (α : A) → Equiv.Perm (Fin α.val.2.r))
    (x : ThickenedTrajectory σ p q β h 𝔰 A) : ThickenedTrajectory σ p q β h 𝔰 A where
  toPreTrajectory := x.toPreTrajectory
  isBrokenAtLeast := x.isBrokenAtLeast
  start := x.start
  stop := x.stop
  start_lt_stop := x.start_lt_stop
  orbit_start := x.orbit_start
  orbit_stop := x.orbit_stop
  marking α := (x.marking α).reindex (Equiv.sumCongr (Equiv.refl _) (γ α).symm).toEmbedding
  marking_point_inl α l := by simpa using x.marking_point_inl α l
  isTransverse_cylinder := x.isTransverse_cylinder
  isTransverse_sphere := x.isTransverse_sphere
  mem_divisor_iff α z hz := (x.mem_divisor_iff α z hz).trans
    ⟨fun ⟨k, hk⟩ ↦ ⟨γ α k, by simpa using hk⟩, fun ⟨k, hk⟩ ↦ ⟨(γ α).symm k, by simpa using hk⟩⟩
  disjoint_closure_essBoundary := x.disjoint_closure_essBoundary
  e α := α.val.2.ρ (γ α) (x.e α)
  b α := α.val.2.permEquiv.symm (γ α) • x.b α
  φ α := (AuxiliaryIso.reindexPerm 𝓘(ℂ) (⊤ : ℕ∞) (x.marking α) (γ α)).symm.trans
    ((x.φ α).trans (α.val.2.chart.fibreIso (α.val.2.permEquiv.symm (γ α)) (x.b α)))
  perm_φ_eq_one α := by
    simp [x.perm_φ_eq_one, α.val.2.perm_fibreIso, Equiv.Perm.one_def]
  cylinderOperatorOfTerms_eq_zero i z := by
    simp only [cylinderPerturbation_reindex_trans_fibreIso]
    exact x.cylinderOperatorOfTerms_eq_zero i z
  sphereOperatorOfTerms_eq_zero v hv z := by
    simp only [spherePerturbation_reindex_trans_fibreIso]
    exact x.sphereOperatorOfTerms_eq_zero v hv z

instance : SMul ((α : A) → Equiv.Perm (Fin α.val.2.r)) (ThickenedTrajectory σ p q β h 𝔰 A) :=
  ⟨smul⟩

theorem smul_def (γ : (α : A) → Equiv.Perm (Fin α.val.2.r))
    (x : ThickenedTrajectory σ p q β h 𝔰 A) :
    γ • x = smul γ x :=
  (rfl)

section Fields

variable (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) (x : ThickenedTrajectory σ p q β h 𝔰 A)

@[simp]
theorem smul_toPreTrajectory : (γ • x).toPreTrajectory = x.toPreTrajectory :=
  (rfl)

@[simp]
theorem smul_start (α : A) : (γ • x).start α = x.start α :=
  (rfl)

@[simp]
theorem smul_stop (α : A) : (γ • x).stop α = x.stop α :=
  (rfl)

/-- The marking of a datum of `γ • x` is that of `x` relabelled by `γ α` on the extra marks. -/
theorem smul_marking (α : A) :
    (γ • x).marking α =
      (x.marking α).reindex (Equiv.sumCongr (Equiv.refl _) (γ α).symm).toEmbedding :=
  (rfl)

/-- The mark of label `l` of the marking of a datum of `γ • x` is the mark of `x` of label
`Sum.map id (γ α).symm l`: the extra mark of label `j` of `x` has the label `γ α j` in `γ • x`. -/
@[simp]
theorem point_smul_marking (α : A) (l : Fin 2 ⊕ Fin α.val.2.r) :
    ((γ • x).marking α).point l = (x.marking α).point (Sum.map id (γ α).symm l) := by
  rw [smul_marking, Marking.point_reindex, Equiv.coe_toEmbedding, Equiv.sumCongr_apply,
    Equiv.coe_refl]

@[simp]
theorem smul_e (α : A) : (γ • x).e α = α.val.2.ρ (γ α) (x.e α) :=
  (rfl)

@[simp]
theorem smul_b (α : A) : (γ • x).b α = α.val.2.permEquiv.symm (γ α) • x.b α :=
  (rfl)

@[simp]
theorem smul_φ (α : A) :
    (γ • x).φ α = (AuxiliaryIso.reindexPerm 𝓘(ℂ) (⊤ : ℕ∞) (x.marking α) (γ α)).symm.trans
      ((x.φ α).trans (α.val.2.chart.fibreIso (α.val.2.permEquiv.symm (γ α)) (x.b α))) :=
  (rfl)

/-- The isomorphism `φ α` of `γ • x` sends a point `z` of the segment to the image of `x.φ α z`
under the matching `fibreIso`. -/
theorem smul_φ_apply (α : A)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    (γ • x).φ α z =
      ((x.φ α).trans (α.val.2.chart.fibreIso (α.val.2.permEquiv.symm (γ α)) (x.b α))) z :=
  -- The isomorphism of `γ • x` is the expanded one (`smul_φ`); its source marking is that of
  -- `γ • x`, so `rw [smul_φ]` cannot rewrite it at the point `z` of the segment of `x`.
  congrFun (AuxiliaryIso.coe_reindexPerm_symm_trans (x.marking α) (γ α) _) z

/-- **The perturbation term on a cylinder under the action.** For any vector `e` and any map `u`,
the term of the datum `α` on a cylinder for the marking and the isomorphism of `γ • x` at the
vector `α.val.2.ρ (γ α) e` is the term for the marking and the isomorphism of `x` at `e`. -/
theorem cylinderPerturbation_smul (α : A) (e : α.val.2.E) (u : x.domain.punctured → M)
    (i : Fin (x.domain.length + 1)) (z : ℝ × ℝ) :
    α.val.2.cylinderPerturbation ((γ • x).start_lt_stop α) ((γ • x).marking α)
        (α.val.2.ρ (γ α) e) ((γ • x).φ α) u i z =
      α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) u i z :=
  -- The marking and the isomorphism of `γ • x` are the expanded ones (`smul_marking`, `smul_φ`);
  -- the domain of `x` occurs in the types of `u` and `i`, so `rw` cannot use these.
  cylinderPerturbation_reindex_trans_fibreIso γ x α e u i z

/-- **The perturbation term on a sphere under the action.** For any vector `e` and any map `u`,
the term of the datum `α` on a component that is not a cylinder, for the marking and the
isomorphism of `γ • x` at the vector `α.val.2.ρ (γ α) e`, is the term for the marking and the
isomorphism of `x` at `e`. -/
theorem spherePerturbation_smul (α : A) (e : α.val.2.E) (u : x.domain.punctured → M)
    {v : x.domain.V} (hv : v ∉ Set.range x.domain.cylinders) (z : OnePoint ℂ) :
    α.val.2.spherePerturbation ((γ • x).start_lt_stop α) ((γ • x).marking α)
        (α.val.2.ρ (γ α) e) ((γ • x).φ α) u hv z =
      α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α) u hv z :=
  -- The marking and the isomorphism of `γ • x` are the expanded ones (`smul_marking`, `smul_φ`);
  -- the domain of `x` occurs in the types of `u` and `hv`, so `rw` cannot use these.
  spherePerturbation_reindex_trans_fibreIso γ x α e u hv z

end Fields

/-- **The action of `Γ_A` on thickened trajectories is a `MulAction`.** The markings, the vectors
and the points of the bases satisfy the laws since relabelling is functorial and `ρ` and
`permEquiv` are multiplicative; the isomorphisms `φ α` satisfy them since the arrows `fibreIso`
are the identity for `1` and multiplicative, up to the transport along the laws on the base
(`CurveChart.fibreIso_one_comp_eqToHom`, `CurveChart.fibreIso_mul_comp_eqToHom`). -/
instance : MulAction ((α : A) → Equiv.Perm (Fin α.val.2.r))
    (ThickenedTrajectory σ p q β h 𝔰 A) where
  one_smul x := by
    have hm : ((1 : (α : A) → Equiv.Perm (Fin α.val.2.r)) • x).marking = x.marking :=
      funext fun α ↦ Marking.reindex_eq_iff.2 fun l ↦ by cases l <;> simp [Equiv.Perm.one_def]
    refine ext (smul_toPreTrajectory _ x) (heq_of_eq (funext (smul_start _ x)))
      (heq_of_eq (funext (smul_stop _ x))) (heq_of_eq hm) (funext fun α ↦ by simp)
      (funext fun α ↦ by simp) fun α ↦ ?_
    have key : ∀ g (_ : g = 1) (hg : g • x.b α = x.b α),
        α.val.2.chart.fibreIso g (x.b α) ≫ eqToHom (congrArg α.val.2.chart.fibre hg) =
          𝟙 _ := by
      rintro _ rfl _
      exact CurveChart.fibreIso_one_comp_eqToHom _ _
    have hb : α.val.2.permEquiv.symm ((1 : (α : A) → Equiv.Perm (Fin α.val.2.r)) α) •
        x.b α = x.b α := by simp
    rw [smul_φ]
    refine (AuxiliaryMarkedCurve.trans_eqToHom_heq (congrArg α.val.2.chart.fibre hb) _).symm.trans
      (AuxiliaryIso.heq_of_apply_eq (congrFun hm α) rfl fun z ↦ ?_)
    rw [AuxiliaryIso.trans_assoc, AuxiliaryIso.trans_assoc, ← AuxiliaryMarkedCurve.comp_def,
      key _ (by simp) hb, AuxiliaryMarkedCurve.id_def, AuxiliaryIso.trans_refl,
      AuxiliaryIso.coe_reindexPerm_symm_trans]
  mul_smul γ δ x := by
    have hm : ((γ * δ) • x).marking = (γ • δ • x).marking :=
      funext fun α ↦ Marking.reindex_eq_iff.2 fun l ↦ by cases l <;> simp [Equiv.Perm.mul_def]
    refine ext (smul_toPreTrajectory _ x) (heq_of_eq (funext (smul_start _ x)))
      (heq_of_eq (funext (smul_stop _ x))) (heq_of_eq hm) (funext fun α ↦ by simp)
      (funext fun α ↦ by simp [mul_smul]) fun α ↦ ?_
    have key : ∀ g (_ : g = α.val.2.permEquiv.symm (γ α) * α.val.2.permEquiv.symm (δ α))
        (hg : g • x.b α = α.val.2.permEquiv.symm (γ α) • α.val.2.permEquiv.symm (δ α) • x.b α),
        α.val.2.chart.fibreIso g (x.b α) ≫ eqToHom (congrArg α.val.2.chart.fibre hg) =
          α.val.2.chart.fibreIso (α.val.2.permEquiv.symm (δ α)) (x.b α) ≫
            α.val.2.chart.fibreIso (α.val.2.permEquiv.symm (γ α))
              (α.val.2.permEquiv.symm (δ α) • x.b α) := by
      rintro _ rfl _
      exact CurveChart.fibreIso_mul_comp_eqToHom _ _ _ _
    have hb : α.val.2.permEquiv.symm ((γ * δ) α) • x.b α =
        α.val.2.permEquiv.symm (γ α) • α.val.2.permEquiv.symm (δ α) • x.b α := by
      simp [mul_smul]
    rw [smul_φ]
    -- The targets are the markings of the fibres over `(γ • δ • x).b α` and over its expanded
    -- form (`smul_b`), which occurs in the types of these markings, so `rw` cannot prove this.
    refine (AuxiliaryMarkedCurve.trans_eqToHom_heq (congrArg α.val.2.chart.fibre hb) _).symm.trans
      (AuxiliaryIso.heq_of_apply_eq (congrFun hm α) rfl fun z ↦ ?_)
    conv_lhs => rw [AuxiliaryIso.trans_assoc, AuxiliaryIso.trans_assoc,
      ← AuxiliaryMarkedCurve.comp_def, key _ (by simp) hb, AuxiliaryMarkedCurve.comp_def]
    simp only [AuxiliaryIso.trans_apply, AuxiliaryIso.reindexPerm_symm_apply]
    exact ((smul_φ_apply γ (δ • x) α z).trans ((AuxiliaryIso.trans_apply _ _ _).trans
      (congrArg _ ((smul_φ_apply δ x α z).trans (AuxiliaryIso.trans_apply _ _ _))))).symm

/-! ### The action on arrows -/

section Arrows

variable {x y z : ThickenedTrajectory σ p q β h 𝔰 A}

/-- **The action on arrows**: an arrow `f : x ⟶ y` of thickened trajectories gives an arrow
`γ • x ⟶ γ • y` with the same isomorphism of pre-trajectories, which keeps the relabelled data
since the relabelling is the same on both sides. -/
def smulHom (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) (f : x ⟶ y) : γ • x ⟶ γ • y :=
  ⟨⟨(f : x.Iso y).val.hom⟩, mem_isoSubgroupoid_arrows_iff.2
    { val_start := (Iso.keepsThickening f).val_start
      val_stop := (Iso.keepsThickening f).val_stop
      e_eq α := by rw [smul_e, smul_e, (Iso.keepsThickening f).e_eq α]
      domainIso_segmentIncl_marking_point_inr α k := by
        simp only [point_smul_marking, Sum.map_inr]
        exact (Iso.keepsThickening f).domainIso_segmentIncl_marking_point_inr α ((γ α).symm k) }⟩

/-- The arrow `smulHom γ f` has the isomorphism of pre-trajectories of `f`. -/
@[simp]
theorem val_hom_smulHom (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) (f : x ⟶ y) :
    (smulHom γ f).val.hom = (f : x.Iso y).val.hom :=
  (rfl)

@[simp]
theorem smulHom_id (γ : (α : A) → Equiv.Perm (Fin α.val.2.r))
    (x : ThickenedTrajectory σ p q β h 𝔰 A) : smulHom γ (𝟙 x) = 𝟙 (γ • x) :=
  InducedWideGroupoid.hom_ext (by
    rw [val_hom_smulHom, InducedWideGroupoid.val_hom_id, InducedWideGroupoid.val_hom_id]
    -- The identity of `x.toPreTrajectory` is that of `(γ • x).toPreTrajectory`
    -- (`smul_toPreTrajectory`); the pre-trajectory occurs in the type of the identity, so
    -- `smul_toPreTrajectory` cannot rewrite it.
    rfl)

@[simp]
theorem smulHom_comp (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) (f : x ⟶ y) (f' : y ⟶ z) :
    smulHom γ (f ≫ f') = smulHom γ f ≫ smulHom γ f' :=
  InducedWideGroupoid.hom_ext (by
    rw [val_hom_smulHom, InducedWideGroupoid.val_hom_comp, InducedWideGroupoid.val_hom_comp,
      val_hom_smulHom, val_hom_smulHom]
    -- The left composite is taken between the pre-trajectories of `x`, `y` and `z`, the right one
    -- between those of `γ • x`, `γ • y` and `γ • z`; these are the same
    -- (`smul_toPreTrajectory`), and occur in the types of the arrows, so `smul_toPreTrajectory`
    -- cannot rewrite them.
    rfl)

/-- **The action of `γ` as a functor** of the groupoid of thickened trajectories: it sends `x` to
`γ • x` and an arrow `f` to `smulHom γ f`. -/
-- Exposed, as `StableMap.ThickenedMap.smulFunctor` is, so that `simps` can prove its `obj` and
-- `map` lemmas by `rfl`.
@[expose, simps]
def smulFunctor (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) :
    ThickenedTrajectory σ p q β h 𝔰 A ⥤ ThickenedTrajectory σ p q β h 𝔰 A where
  obj x := γ • x
  map := smulHom γ
  map_id := smulHom_id γ
  map_comp := smulHom_comp γ

/-- **An arrow between the images under `γ` comes from an arrow**: an arrow `f : γ • x ⟶ γ • y`
is an arrow `x ⟶ y`, with the same isomorphism of pre-trajectories. -/
def homOfSmulHom (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) (f : γ • x ⟶ γ • y) : x ⟶ y :=
  ⟨⟨(f : (γ • x).Iso (γ • y)).val.hom⟩, mem_isoSubgroupoid_arrows_iff.2
    { val_start := (Iso.keepsThickening f).val_start
      val_stop := (Iso.keepsThickening f).val_stop
      e_eq α := by
        simpa using congrArg (α.val.2.ρ (γ α)⁻¹) ((Iso.keepsThickening f).e_eq α)
      domainIso_segmentIncl_marking_point_inr α k := by
        have key := (Iso.keepsThickening f).domainIso_segmentIncl_marking_point_inr α (γ α k)
        simp only [point_smul_marking, Sum.map_inr, Equiv.symm_apply_apply] at key
        exact key }⟩

/-- The arrow `homOfSmulHom γ f` has the isomorphism of pre-trajectories of `f`. -/
@[simp]
theorem val_hom_homOfSmulHom (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) (f : γ • x ⟶ γ • y) :
    (homOfSmulHom γ f).val.hom = (f : (γ • x).Iso (γ • y)).val.hom :=
  (rfl)

@[simp]
theorem smulHom_homOfSmulHom (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) (f : γ • x ⟶ γ • y) :
    smulHom γ (homOfSmulHom γ f) = f :=
  InducedWideGroupoid.hom_ext (by rw [val_hom_smulHom, val_hom_homOfSmulHom])

@[simp]
theorem homOfSmulHom_smulHom (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) (f : x ⟶ y) :
    homOfSmulHom γ (smulHom γ f) = f :=
  InducedWideGroupoid.hom_ext (by rw [val_hom_homOfSmulHom, val_hom_smulHom])

/-- The functor `smulFunctor γ` is fully faithful: an arrow `f : γ • x ⟶ γ • y` is the image of
exactly one arrow `x ⟶ y`, namely `homOfSmulHom γ f`. -/
def fullyFaithfulSmulFunctor (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) :
    (smulFunctor (σ := σ) (p := p) (q := q) (β := β) (h := h) γ).FullyFaithful where
  preimage := homOfSmulHom γ
  map_preimage := smulHom_homOfSmulHom γ
  preimage_map := homOfSmulHom_smulHom γ

/-- **The action keeps the finiteness of the automorphism group**: `γ • x` has a finite
automorphism group exactly when `x` has, since `smulFunctor γ` is full and faithful. -/
theorem finite_aut_smul_iff (γ : (α : A) → Equiv.Perm (Fin α.val.2.r))
    (x : ThickenedTrajectory σ p q β h 𝔰 A) : Finite (Aut (γ • x)) ↔ Finite (Aut x) := by
  rw [← smulFunctor_obj γ x]
  exact (fullyFaithfulSmulFunctor γ).finite_aut_iff x

/-- **The action keeps the triviality of the automorphism group**: `γ • x` has a trivial
automorphism group exactly when `x` has, since `smulFunctor γ` is full and faithful. -/
theorem subsingleton_aut_smul_iff (γ : (α : A) → Equiv.Perm (Fin α.val.2.r))
    (x : ThickenedTrajectory σ p q β h 𝔰 A) :
    Subsingleton (Aut (γ • x)) ↔ Subsingleton (Aut x) := by
  rw [← smulFunctor_obj γ x]
  exact (fullyFaithfulSmulFunctor γ).subsingleton_aut_iff x

/-- **The action keeps stability**: `γ • x` is stable exactly when `x` is, since `smulFunctor γ`
identifies their groups of automorphisms (`finite_aut_smul_iff`). -/
@[simp]
theorem isStable_smul_iff (γ : (α : A) → Equiv.Perm (Fin α.val.2.r))
    (x : ThickenedTrajectory σ p q β h 𝔰 A) : (γ • x).IsStable ↔ x.IsStable := by
  rw [isStable_def, isStable_def]
  exact finite_aut_smul_iff γ x

end Arrows

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
