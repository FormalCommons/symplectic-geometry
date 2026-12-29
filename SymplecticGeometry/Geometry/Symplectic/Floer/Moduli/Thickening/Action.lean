/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
import SymplecticGeometry.CategoryTheory.Endomorphism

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
* `ThickenedTrajectory.smulFunctor γ`: the action of `γ` as a functor, built by
  `ThickenedTrajectory.keepPreTrajectoryFunctor` since the action keeps the pre-trajectory
  (`ThickenedTrajectory.keepsPreTrajectory_smul`). Its value `ThickenedTrajectory.smulHom γ f` on
  an arrow `f : x ⟶ y` is the arrow `γ • x ⟶ γ • y` with the same isomorphism of
  pre-trajectories. It is fully faithful (`ThickenedTrajectory.fullyFaithfulSmulFunctor`), since
  the action also reflects arrows (`ThickenedTrajectory.keepsPreTrajectory_smul_reflectsArrows`).
* The `MulAction` instance: the action laws hold as equalities. The markings satisfy them since
  their relabellings compose (`TauCeti.NodalGluing.Marking.reindex_eq_iff`), and the vectors
  since the representations `ρ` are multiplicative; these fields fix the points `b α` and the
  isomorphisms `φ α` (`ThickenedTrajectory.ext`).
* Since the functor `smulFunctor γ` is full and faithful, the action keeps the finiteness and the
  triviality of automorphism groups (`ThickenedTrajectory.finite_aut_smul_iff`,
  `ThickenedTrajectory.subsingleton_aut_smul_iff`, from
  `CategoryTheory.Functor.FullyFaithful.finite_aut_iff` and
  `CategoryTheory.Functor.FullyFaithful.subsingleton_aut_iff`), and stability
  (`ThickenedTrajectory.isStable_smul_iff`).

The construction follows the action of the groups of the data on thickened stable maps, the
fully faithful functor `SymplecticGeometry.StableMap.ThickenedMap.smulFunctor`
(`SymplecticGeometry.StableMap.ThickenedMap.fullyFaithfulSmulFunctor`); there the group acts
through the isomorphisms `φ α`, here it relabels the marks. Both actions are `MulAction`s.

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
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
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

/-- **The action of `Γ_A` on thickened trajectories is a `MulAction`.** The markings satisfy the
laws since relabelling is functorial, and the vectors since `ρ` is multiplicative; by
`ThickenedTrajectory.ext`, these fields fix the rest. -/
instance : MulAction ((α : A) → Equiv.Perm (Fin α.val.2.r))
    (ThickenedTrajectory σ p q β h 𝔰 A) where
  one_smul x := ext rfl HEq.rfl HEq.rfl
    (heq_of_eq (funext fun α ↦ Marking.reindex_eq_iff.2 fun l ↦ by
      cases l <;> simp [Equiv.Perm.one_def])) (funext fun α ↦ by simp)
  mul_smul γ δ x := ext rfl HEq.rfl HEq.rfl
    (heq_of_eq (funext fun α ↦ Marking.reindex_eq_iff.2 fun l ↦ by
      cases l <;> simp [Equiv.Perm.mul_def])) (funext fun α ↦ by simp)

/-! ### The action on arrows -/

section Arrows

variable {x y z : ThickenedTrajectory σ p q β h 𝔰 A}

/-- Read through the action of `γ`, which keeps the pre-trajectory, the isomorphism of
pre-trajectories of an arrow `f : x ⟶ y` is that of `f`. -/
theorem keepPreTrajectoryHom_smul (γ : (α : A) → Equiv.Perm (Fin α.val.2.r))
    (hG : ∀ x : ThickenedTrajectory σ p q β h 𝔰 A,
      (γ • x).toPreTrajectory = ((𝟭 _).obj x).toPreTrajectory) (f : x ⟶ y) :
    keepPreTrajectoryHom (Φ := 𝟭 _) hG f = (f : x.Iso y).val.hom := by
  rw [keepPreTrajectoryHom_def, Functor.id_map]
  -- `eqToHom_refl` applies only up to unfolding `smul`, whose pre-trajectory is that of `x`.
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The isomorphism of pre-trajectories of an arrow `γ • x ⟶ γ • y`, read as one between the
pre-trajectories of `x` and `y`, is that of the arrow. -/
theorem eqToHom_comp_val_hom_comp_eqToHom_smul (γ : (α : A) → Equiv.Perm (Fin α.val.2.r))
    (hG : ∀ x : ThickenedTrajectory σ p q β h 𝔰 A,
      (γ • x).toPreTrajectory = ((𝟭 _).obj x).toPreTrajectory) (f : γ • x ⟶ γ • y) :
    eqToHom (hG x).symm ≫ (f : (γ • x).Iso (γ • y)).val.hom ≫ eqToHom (hG y) =
      (f : (γ • x).Iso (γ • y)).val.hom := by
  -- `eqToHom_refl` applies only up to unfolding `smul`, whose pre-trajectory is that of `x`.
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **The action of `γ` keeps the pre-trajectory**: the isomorphism of pre-trajectories of an arrow
`x ⟶ y` keeps the relabelled data of `γ • x` and `γ • y`, since the relabelling is the same on
both sides. -/
theorem keepsPreTrajectory_smul (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) :
    KeepsPreTrajectory (𝟭 _) fun x : ThickenedTrajectory σ p q β h 𝔰 A ↦ γ • x where
  toPreTrajectory_eq x := smul_toPreTrajectory γ x
  keepsThickening {x y} f := by
    rw [keepPreTrajectoryHom_smul]
    exact
      { val_start := (Iso.keepsThickening f).val_start
        val_stop := (Iso.keepsThickening f).val_stop
        e_eq α := by rw [smul_e, smul_e, (Iso.keepsThickening f).e_eq α]
        domainIso_segmentIncl_marking_point_inr α k := by
          simp only [point_smul_marking, Sum.map_inr]
          exact (Iso.keepsThickening f).domainIso_segmentIncl_marking_point_inr α ((γ α).symm k) }

/-- **The action of `γ` reflects arrows**: the isomorphism of pre-trajectories of an arrow
`γ • x ⟶ γ • y` keeps the data of `x` and `y`, by relabelling back with `γ⁻¹`. -/
theorem keepsPreTrajectory_smul_reflectsArrows (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) :
    (keepsPreTrajectory_smul (σ := σ) (p := p) (q := q) (β := β) (h := h) γ).ReflectsArrows where
  keepsThickening {x y} f := by
    rw [eqToHom_comp_val_hom_comp_eqToHom_smul]
    exact
      { val_start := (Iso.keepsThickening f).val_start
        val_stop := (Iso.keepsThickening f).val_stop
        e_eq α := by
          simpa using congrArg (α.val.2.ρ (γ α)⁻¹) ((Iso.keepsThickening f).e_eq α)
        domainIso_segmentIncl_marking_point_inr α k := by
          have key := (Iso.keepsThickening f).domainIso_segmentIncl_marking_point_inr α (γ α k)
          simp only [point_smul_marking, Sum.map_inr, Equiv.symm_apply_apply] at key
          exact key }

/-- **The action of `γ` as a functor** of the groupoid of thickened trajectories
(`keepPreTrajectoryFunctor`): it sends `x` to `γ • x` and an arrow to the arrow with the same
isomorphism of pre-trajectories. -/
@[expose, reducible]
def smulFunctor (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) :
    ThickenedTrajectory σ p q β h 𝔰 A ⥤ ThickenedTrajectory σ p q β h 𝔰 A :=
  keepPreTrajectoryFunctor (keepsPreTrajectory_smul γ)

@[simp]
theorem smulFunctor_obj (γ : (α : A) → Equiv.Perm (Fin α.val.2.r))
    (x : ThickenedTrajectory σ p q β h 𝔰 A) : (smulFunctor γ).obj x = γ • x :=
  (rfl)

/-- **The action on arrows**: an arrow `f : x ⟶ y` of thickened trajectories gives an arrow
`γ • x ⟶ γ • y` with the same isomorphism of pre-trajectories (`smulFunctor`). -/
def smulHom (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) (f : x ⟶ y) : γ • x ⟶ γ • y :=
  (smulFunctor γ).map f

@[simp]
theorem smulFunctor_map (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) (f : x ⟶ y) :
    (smulFunctor γ).map f = smulHom γ f :=
  (rfl)

/-- The arrow `smulHom γ f` has the isomorphism of pre-trajectories of `f`. -/
@[simp]
theorem val_hom_smulHom (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) (f : x ⟶ y) :
    (smulHom γ f).val.hom = (f : x.Iso y).val.hom := by
  rw [smulHom, val_hom_keepPreTrajectoryFunctor_map, keepPreTrajectoryHom_smul]

@[simp]
theorem smulHom_id (γ : (α : A) → Equiv.Perm (Fin α.val.2.r))
    (x : ThickenedTrajectory σ p q β h 𝔰 A) : smulHom γ (𝟙 x) = 𝟙 (γ • x) :=
  (smulFunctor γ).map_id x

@[simp]
theorem smulHom_comp (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) (f : x ⟶ y) (f' : y ⟶ z) :
    smulHom γ (f ≫ f') = smulHom γ f ≫ smulHom γ f' :=
  (smulFunctor γ).map_comp f f'

/-- The functor `smulFunctor γ` is fully faithful, since the action keeps the pre-trajectory and
reflects arrows (`KeepsPreTrajectory.ReflectsArrows.fullyFaithful`): an arrow
`f : γ • x ⟶ γ • y` is the image of exactly one arrow `x ⟶ y`, the one with the same isomorphism
of pre-trajectories. -/
def fullyFaithfulSmulFunctor (γ : (α : A) → Equiv.Perm (Fin α.val.2.r)) :
    (smulFunctor (σ := σ) (p := p) (q := q) (β := β) (h := h) γ).FullyFaithful :=
  (keepsPreTrajectory_smul_reflectsArrows γ).fullyFaithful (Functor.FullyFaithful.id _)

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
