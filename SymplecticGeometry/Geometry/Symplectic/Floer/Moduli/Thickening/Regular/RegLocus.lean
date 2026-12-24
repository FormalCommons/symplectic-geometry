/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Atlas
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Linearization
import SymplecticGeometry.CategoryTheory.Conj
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.ChangeOfUnfolding
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Invariance
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Smul.Linearization

/-!
# The regular locus of the thickened spaces of Floer trajectories

For a finite set `A` of indices of thickening data, the regular locus
`SymplecticGeometry.Floer.thickenedModuli.regLocus σ p q β h 𝔰 A` is the set of points of the
thickened space `SymplecticGeometry.Floer.thickenedModuli σ p q β h 𝔰 A` whose thickened
trajectories `x` have a trivial automorphism group and are regular
(`SymplecticGeometry.Floer.ThickenedTrajectory.IsRegularAt`) for some family `w` of unfoldings
of the charts at the points `x.b α` ([Pardon2016], the paragraph after Definition 10.3.2;
Definition 9.2.5 for stable maps).
Regularity is asked of smooth variations that decay and of smooth targets of compact support in
`s`, as in `IsRegularAt`, and not on Pardon's weighted Sobolev completions.

## Main results

* `SymplecticGeometry.Floer.thickenedModuli.mk_mem_regLocus_iff`: the class of a thickened
  trajectory lies in the regular locus exactly when its automorphism group is trivial and it is
  regular for some family of unfoldings. The set is well defined on classes by
  `ThickenedTrajectory.exists_isRegularAt_iff_of_hom`.
* `SymplecticGeometry.Floer.thickenedModuli.mem_regLocus_iff_forall`: when the chart of every
  datum of `A` has unfoldings (`SymplecticGeometry.CurveChart.HasUnfoldings`), the same with every
  family of unfoldings in place of some family, by
  `ThickenedTrajectory.isRegularAt_iff_of_unfoldings`.
* `SymplecticGeometry.Floer.thickenedModuli.act_mem_regLocus`: the regular locus is invariant
  under the action of the groups of the data. An unfolding at `x.b α` is carried to one at the
  point `(γ • x).b α` by `CurveChart.Unfolding.smul`, and regularity is kept by
  `ThickenedTrajectory.isRegularAt_smul_iff`.

The file follows the regular locus of the thickened spaces of stable maps: `regLocus`,
`mk_mem_regLocus_iff`, `mem_regLocus_iff_forall` and `act_mem_regLocus` adapt
`SymplecticGeometry.StableMap.regLocus`, `SymplecticGeometry.StableMap.mk_mem_regLocus_iff`,
`SymplecticGeometry.StableMap.mem_regLocus_iff_forall` and
`SymplecticGeometry.StableMap.act_mem_regLocus`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], the paragraph after Definition 10.3.2 (the thickened
  moduli spaces of Floer trajectories), Definition 9.2.5, and Appendix C.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory HomotopyGroup TauCeti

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

namespace thickenedModuli

open ObjectProperty.IsoClasses

variable (σ : JHSimplex ω n) (p : DiscCappedOrbit ω (σ.vertexH 0))
  (q : DiscCappedOrbit ω (σ.vertexH (Fin.last n)))
  (β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution))
  (h : TrajectoryActionLT hω harea σ p q)
  (𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h))
  (A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰))

/-- **The regular locus** of the thickened space of a finite set `A` of indices of thickening
data: the classes of the stable thickened trajectories `x` whose automorphism group is trivial
and which are regular (`ThickenedTrajectory.IsRegularAt`: the linearization of the thickened
operator, with the domain fixed, is onto) for some family `w` of unfoldings of the charts at the
points `x.b α`. It is meant for sets `A` whose charts have unfoldings
(`CurveChart.HasUnfoldings`): then such families exist, and regularity for one of them is
regularity for all (`thickenedModuli.mem_regLocus_iff_forall`); a class with an index whose chart
has no unfolding at the point `x.b α` is never in the regular locus. Unlike [Pardon2016], §10,
which asks for surjectivity on weighted Sobolev completions, this asks it of smooth variations
that decay and of smooth targets of compact support.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@5`), the regular
loci. -/
def regLocus : Set (thickenedModuli σ p q β h 𝔰 A) :=
  {c | lift (fun x _ ↦ Subsingleton (Aut x) ∧
      ∃ w : ∀ α : A, α.val.2.chart.Unfolding (x.b α), x.IsRegularAt w)
    (fun _ _ _ _ f ↦ propext <| and_congr (Iso.subsingleton_aut_iff (asIso f))
      (ThickenedTrajectory.exists_isRegularAt_iff_of_hom f)) c}

variable {σ p q β h 𝔰 A}

/-- The class of a stable thickened trajectory `x` is in the regular locus exactly when the
automorphism group of `x` is trivial and `x` is regular for some family `w` of unfoldings at the
points `x.b α`. -/
theorem mk_mem_regLocus_iff (x : ThickenedTrajectory σ p q β h 𝔰 A) (hx : x.IsStable) :
    mk x hx ∈ regLocus σ p q β h 𝔰 A ↔ Subsingleton (Aut x) ∧
      ∃ w : ∀ α : A, α.val.2.chart.Unfolding (x.b α), x.IsRegularAt w := by
  rw [regLocus, Set.mem_ofPred_eq, lift_mk]

/-- **Regularity in the regular locus holds for every family of unfoldings.** If the chart of
every index of `A` has unfoldings (`CurveChart.HasUnfoldings`), the class of a stable thickened
trajectory `x` is in the regular locus exactly when the automorphism group of `x` is trivial and
`x` is regular for every family `w` of unfoldings at the points `x.b α`. -/
theorem mem_regLocus_iff_forall (hA : ∀ α : A, α.val.2.chart.HasUnfoldings)
    (x : ThickenedTrajectory σ p q β h 𝔰 A) (hx : x.IsStable) :
    mk x hx ∈ regLocus σ p q β h 𝔰 A ↔ Subsingleton (Aut x) ∧
      ∀ w : ∀ α : A, α.val.2.chart.Unfolding (x.b α), x.IsRegularAt w := by
  rw [mk_mem_regLocus_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨w, hw⟩ w' ↦
    (ThickenedTrajectory.isRegularAt_iff_of_unfoldings w w').1 hw, fun hw ↦ ?_⟩
  exact ⟨fun α ↦ (hA α).unfolding (x.b α), hw _⟩

/-- **The regular locus is invariant under the action of the groups of the data**: a family `γ`
of permutations of the extra marks of the data of `A` maps the regular locus into itself. For a
stable thickened trajectory `x` regular for the unfoldings `w`, the thickened trajectory `γ • x`
is regular for the unfoldings `(w α).smul (α.val.2.permEquiv.symm (γ α))` at the points
`(γ • x).b α`. This is the form of the field `TauCeti.ImplicitAtlas.Core.act_mem_regLocus`. -/
theorem act_mem_regLocus (γ : (α : A) → Equiv.Perm (Fin α.val.2.r))
    {c : thickenedModuli σ p q β h 𝔰 A} (hc : c ∈ regLocus σ p q β h 𝔰 A) :
    γ • c ∈ regLocus σ p q β h 𝔰 A := by
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  rw [smul_mk, mk_mem_regLocus_iff]
  obtain ⟨hs, w, hw⟩ := (mk_mem_regLocus_iff x hx).1 hc
  exact ⟨(ThickenedTrajectory.subsingleton_aut_smul_iff γ x).2 hs,
    fun α ↦ (w α).smul (α.val.2.permEquiv.symm (γ α)),
    (ThickenedTrajectory.isRegularAt_smul_iff γ x w).2 hw⟩

end thickenedModuli

end SymplecticGeometry.Floer

end
