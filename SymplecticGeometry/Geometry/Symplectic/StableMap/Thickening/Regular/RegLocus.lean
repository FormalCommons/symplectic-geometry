/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.FootprintMap
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MarkTerm.Basic
import SymplecticGeometry.CategoryTheory.Conj
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.ChangeOfUnfolding
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.RegularHom.Regular
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.RegularSMul.Regular

/-!
# The regular locus of a thickened space

For a finite set `A` of thickening data, the regular locus
`SymplecticGeometry.StableMap.regLocus Jfam β A` is the set of points of the thickened space
`SymplecticGeometry.StableMap.thickened Jfam g n β A` whose thickened maps `x` have a trivial
automorphism group and are regular points (`SymplecticGeometry.StableMap.IsRegularAt`) of the
perturbation term `SymplecticGeometry.StableMap.ThickenedMap.regPerturbation x w` for some family
`w` of unfoldings of the charts at the points `(x.presentation α).b`, for the structure `Jfam x.p`
([Pardon2016], Definition 9.2.5). The linearization behind `IsRegularAt` varies the map, with the
curve fixed, and the vectors `e α`; it does not vary the parameter `x.p`, also when the
structures form a path.

## Main results

* `SymplecticGeometry.StableMap.mk_mem_regLocus_iff`: the class of a thickened map lies in the
  regular locus exactly when its automorphism group is trivial and it is regular for some family
  of unfoldings. The set is well defined on classes by
  `ThickenedMap.exists_isRegularAt_regPerturbation_iff_of_hom`.
* `SymplecticGeometry.StableMap.mem_regLocus_iff_forall`: when the chart of every datum of `A` has
  unfoldings (`SymplecticGeometry.CurveChart.HasUnfoldings`), the same with every family of
  unfoldings in place of some family, by `ThickenedMap.isRegularAt_regPerturbation_iff`.
* `SymplecticGeometry.StableMap.act_mem_regLocus`: the regular locus is invariant under the action
  of the groups of the data. An unfolding at `(x.presentation α).b` is carried to one at
  `γ α • (x.presentation α).b` by `CurveChart.Unfolding.smul`, which moves it along `fibreIso` and
  reorders the auxiliary marks, and regularity is kept by
  `ThickenedMap.isRegularAt_smul_regPerturbation_iff`.
* `SymplecticGeometry.StableMap.eq_one_of_act_eq`: for `A ⊆ B`, the groups of the data of `B`
  that are trivial on `A` act freely on the points of the zero set whose footprint over `A` lies in
  the regular locus, by `ThickenedMap.eq_one_of_hom_smul`.

Pardon asks for the surjectivity of the linearization on Sobolev completions; here it is asked of
smooth variations, as in `IsRegularAt`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.4 and 9.2.5, and the proof of
  Theorem 9.2.10.
-/

public noncomputable section

open scoped Manifold ContDiff

open CategoryTheory TauCeti

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} [FiniteDimensional ℝ F] [T2Space M]
  {P : Type}

variable (Jfam : P → SmoothAlmostComplexStructure I M) (β : secondHomology M)
  (A : Finset (Datum I M g n))

/-- **The regular locus** of the thickened space of a finite set `A` of thickening data: the classes
of the thickened maps `x` whose automorphism group is trivial and whose map and vectors are a
regular point (`StableMap.IsRegularAt`, for the structure `Jfam x.p`, with the curve and the
parameter fixed) of the perturbation term `ThickenedMap.regPerturbation x w` for some family `w` of
unfoldings of the charts at the points `(x.presentation α).b`. It is meant for sets `A` of data
whose charts have unfoldings (`CurveChart.HasUnfoldings`): then such families exist, and regularity
for one of them is regularity for all (`StableMap.mem_regLocus_iff_forall`); a class with a datum
whose chart has no unfolding at its point `(x.presentation α).b` is never in the regular locus.
Unlike [Pardon2016], Definition 9.2.5, which tests the linearization on Sobolev completions, this
tests it on smooth variations.

Milestone: *Thickened moduli spaces of stable maps* (`Q40JG`, `KS994@1`), the regular loci. -/
def regLocus : Set (thickened Jfam g n β A) :=
  {c | ObjectProperty.IsoClasses.lift (fun x _ ↦ Subsingleton (Aut x) ∧
      ∃ w : ∀ α : A, α.val.chart.Unfolding (x.presentation α).b,
        IsRegularAt x.curve.data (x.regPerturbation w) x.u x.e)
    (fun _ _ _ _ f ↦ propext <| and_congr (Iso.subsingleton_aut_iff (asIso f))
      (ThickenedMap.exists_isRegularAt_regPerturbation_iff_of_hom f)) c}

variable {Jfam β A}

/-- The class of a thickened map `x` is in the regular locus exactly when the automorphism group of
`x` is trivial and the map and the vectors of `x` are a regular point of the perturbation term
`ThickenedMap.regPerturbation x w` for some family `w` of unfoldings at the points
`(x.presentation α).b`. -/
theorem mk_mem_regLocus_iff (x : ThickenedMap Jfam β A) (hx : Finite (Aut x)) :
    ObjectProperty.IsoClasses.mk x hx ∈ regLocus Jfam β A ↔ Subsingleton (Aut x) ∧
      ∃ w : ∀ α : A, α.val.chart.Unfolding (x.presentation α).b,
        IsRegularAt x.curve.data (x.regPerturbation w) x.u x.e := by
  rw [regLocus, Set.mem_ofPred_eq, ObjectProperty.IsoClasses.lift_mk]

/-- **Regularity in the regular locus holds for every family of unfoldings.** If the chart of
every datum of `A` has unfoldings (`CurveChart.HasUnfoldings`), the class of a thickened map `x`
is in the regular locus exactly when the automorphism group of `x` is trivial and the map and the
vectors of `x` are a regular point of `ThickenedMap.regPerturbation x w` for every family `w` of
unfoldings at the points `(x.presentation α).b`. -/
theorem mem_regLocus_iff_forall (hA : ∀ α : A, α.val.chart.HasUnfoldings)
    (x : ThickenedMap Jfam β A) (hx : Finite (Aut x)) :
    ObjectProperty.IsoClasses.mk x hx ∈ regLocus Jfam β A ↔ Subsingleton (Aut x) ∧
      ∀ w : ∀ α : A, α.val.chart.Unfolding (x.presentation α).b,
        IsRegularAt x.curve.data (x.regPerturbation w) x.u x.e := by
  rw [mk_mem_regLocus_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨w, hw⟩ w' ↦
    (ThickenedMap.isRegularAt_regPerturbation_iff w w' _).1 hw, fun h ↦ ?_⟩
  exact ⟨fun α ↦ (hA α).unfolding (x.presentation α).b, h _⟩

/-- **The regular locus is invariant under the action of the groups of the data**: a family `γ`
of elements of the groups of the data of `A` maps the regular locus into itself. For a thickened
map `x` regular for the unfoldings `w`, the thickened map `γ • x` is regular for the unfoldings
`(w α).smul (γ α)` at the points `γ α • (x.presentation α).b`. This is the form of the field
`TauCeti.ImplicitAtlas.Core.act_mem_regLocus`. -/
theorem act_mem_regLocus (γ : (α : A) → α.val.Γ) {c : thickened Jfam g n β A}
    (hc : c ∈ regLocus Jfam β A) : γ • c ∈ regLocus Jfam β A := by
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  rw [thickened.smul_mk, mk_mem_regLocus_iff]
  obtain ⟨hs, w, hw⟩ := (mk_mem_regLocus_iff x hx).1 hc
  -- `γ • x` keeps the curve and the map of `x`, and its points `b α` are
  -- `γ α • (x.presentation α).b`, by the definition of the action, so the statement for `γ • x` is
  -- read on the fields of `x`.
  exact ⟨(ThickenedMap.subsingleton_aut_smul_iff γ x).2 hs, fun α ↦ (w α).smul (γ α),
    (ThickenedMap.isRegularAt_smul_regPerturbation_iff γ x w _).2 hw⟩

/-- **The groups of the forgotten data act freely over the regular locus**: for `A ⊆ B` and a point
`c` of the zero set of the Kuranishi maps of the data of `B \ A` whose footprint lies in the
regular locus of `A`, a family `γ` of elements of the groups of the data of `B` that is trivial
at the data of `A` and fixes `c` is trivial. The restriction to `A` of a thickened map in the
class `c` has trivial automorphism group (`mk_mem_regLocus_iff`), which is what
`ThickenedMap.eq_one_of_hom_smul` asks ([Pardon2016], proof of Theorem 9.2.10). This is the form
of the field `TauCeti.ImplicitAtlas.Core.eq_one_of_act_eq`. -/
theorem eq_one_of_act_eq {B : Finset (Datum I M g n)} (h : A ⊆ B)
    (c : kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B)
    (hc : footprintMap h c ∈ regLocus Jfam β A) (γ : (α : B) → α.val.Γ)
    (hγ : Finset.restrict₂ (π := fun α : Datum I M g n ↦ α.Γ) h γ = 1) (hγc : γ • c.val = c.val) :
    γ = 1 := by
  obtain ⟨c, hcB⟩ := c
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  rw [footprintMap_mk, mk_mem_regLocus_iff] at hc
  rw [thickened.smul_mk, ObjectProperty.IsoClasses.mk_eq_mk_iff] at hγc
  obtain ⟨f⟩ := hγc
  exact ThickenedMap.eq_one_of_hom_smul h _ hc.1 hγ (inv f)

end StableMap

end SymplecticGeometry

end
