/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
public import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
public import SymplecticGeometry.Logic.Embedding.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Sigma
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.FiniteAutomorphisms
import SymplecticGeometry.AlgebraicTopology.Singular.SurfaceGenus
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma

/-!
# A chart of stable curves over a point: the thrice-marked sphere

This file gives a chart of stable curves (`SymplecticGeometry.CurveChart`) with a nonempty base,
which checks the fields of a chart together on an actual curve. Over the point `ℝ^0`, with the
trivial group, its family is the trivial family of the Riemann sphere and its curve is the sphere
with the three ordered marks `0`, `1`, `∞`, built as the one-component curve
`SymplecticGeometry.StableCurve.TreeCurve.ofConfig` of Tau Ceti's triple
`OnePoint.zeroOneInftyTriple`. This curve has no automorphism but the identity, by
`TauCeti.NodalGluing.AuxiliaryAut.subsingleton_ordered_of_forall_two_lt_encard`, since it has one
component, no node and three special points. It is a stable curve of genus `0` as every stable
tree of spheres is (`SymplecticGeometry.StableCurve.TreeCurve.IsStable.isStableDomainCurve`).

No auxiliary mark is used: with two or more auxiliary marks among three, the Möbius maps that
permute them are further automorphisms, and the trivial group could not act as the stabilizer.

## Main definitions

* `SymplecticGeometry.threePointedSphere`: the Riemann sphere with the three ordered marks `0`,
  `1`, `∞`.
* `SymplecticGeometry.threePointedSphereChart`: a chart of stable curves of genus `0` with three
  marks over a point, whose family is the trivial family of the Riemann sphere.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.IsStable.isStableDomainCurve`: a stable tree of
  spheres, with its labels split into ordered and auxiliary ones, is a stable curve of genus `0`.
* `SymplecticGeometry.isStableDomainCurve_threePointedSphere`: the Riemann sphere with the marks
  `0`, `1`, `∞` is a stable curve of genus `0`; an instance gives that its automorphism group is
  trivial.
* `SymplecticGeometry.threePointedSphere_marking_point_inl`: the marks of `threePointedSphere`
  are `0`, `1`, `∞`.
* Instances give that the base of `threePointedSphereChart` is nonempty and has at most one
  point.
* `SymplecticGeometry.classify_threePointedSphereChart`,
  `SymplecticGeometry.card_stabilizer_threePointedSphereChart`: the classifying map of
  `threePointedSphereChart` sends its point to the class of `threePointedSphere`, and its
  stabilizer is trivial.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.1 and Definition 9.2.1.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], §3.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.NodalGluing
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

/-- **A stable tree of spheres is a stable curve of genus `0`.** A stable tree of spheres whose
labels are split into `n` ordered and `r` auxiliary ones, seen as a marked nodal curve with these
labels, is a stable domain curve of arithmetic genus `0`. -/
theorem StableCurve.TreeCurve.IsStable.isStableDomainCurve {n r : ℕ}
    {C : StableCurve.TreeCurve (Fin n ⊕ Fin r)} (hC : C.IsStable) :
    IsStableDomainCurve 0 (⟨C.V, C.Flag, fun _ ↦ OnePoint ℂ, C.data, C.marking⟩ :
      AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)) := by
  refine .mk ?_ ?_
  · simpa only [surfaceGenus_onePoint_complex] using C.arithmeticGenus_dualGraph
  · rw [AuxiliaryAut.finite_ordered_iff_forall_two_lt_encard (by simp)
      (fun _ ↦ Diffeomorph.refl _ _ _)]
    exact (C.isStable_iff_forall_two_lt_encard).1 hC

/-- **The Riemann sphere with the three ordered marks `0`, `1`, `∞`** and no auxiliary mark: the
curve (`SymplecticGeometry.StableCurve.TreeCurve.ofConfig`) of Tau Ceti's triple
`OnePoint.zeroOneInftyTriple`, with one component and no node. It is reducible, so that the
instances of `OnePoint ℂ` and of the curve of a configuration apply to its components and nodes. -/
abbrev threePointedSphere : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin 3) (Fin 0) :=
  let C := StableCurve.TreeCurve.ofConfig ((Equiv.sumEmpty (Fin 3) (Fin 0)).toEmbedding.trans
    (Equiv.subtypeInjectiveEquivEmbedding _ _ (OnePoint.zeroOneInftyTriple ℂ)))
  ⟨C.V, C.Flag, fun _ ↦ OnePoint ℂ, C.data, C.marking⟩

/-- The marks of `threePointedSphere` are `0`, `1` and `∞`, in this order, on its only
component. -/
theorem threePointedSphere_marking_point_inl (k : Fin 3) :
    threePointedSphere.marking.point (.inl k) =
      ⟨default, ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty] k⟩ := by
  simp

/-- The only component of `threePointedSphere` carries more than two special points: the curve
of a configuration of three points is stable. -/
private theorem two_lt_encard_specialPoints_threePointedSphere (i : threePointedSphere.ι) :
    2 < (threePointedSphere.marking.specialPoints i).encard :=
  (StableCurve.TreeCurve.isStable_iff_forall_two_lt_encard _).1
    (StableCurve.TreeCurve.isStable_ofConfig _ (by simp)) i

/-- **The thrice-marked Riemann sphere is a stable curve of genus `0`.** -/
theorem isStableDomainCurve_threePointedSphere : IsStableDomainCurve 0 threePointedSphere :=
  (StableCurve.TreeCurve.isStable_ofConfig _ (by simp)).isStableDomainCurve

/-- **The thrice-marked Riemann sphere has no automorphism but the identity.** An automorphism
fixes the marks, since there are no auxiliary marks, and the curve has one component, no node and
three special points (`AuxiliaryAut.subsingleton_ordered_of_forall_two_lt_encard`). -/
instance : Subsingleton (AuxiliaryAut 𝓘(ℂ) ∞ threePointedSphere.marking) := by
  have := AuxiliaryAut.subsingleton_ordered_of_forall_two_lt_encard (by simp)
    (fun _ ↦ Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞) two_lt_encard_specialPoints_threePointedSphere
  have hord (e : AuxiliaryAut 𝓘(ℂ) ∞ threePointedSphere.marking) :
      e ∈ AuxiliaryAut.ordered 𝓘(ℂ) ∞ threePointedSphere.marking :=
    (AuxiliaryAut.mem_ordered_iff e).2 (Subsingleton.elim _ _)
  exact ⟨fun e f ↦ congrArg Subtype.val
    (Subsingleton.elim (⟨e, hord e⟩ : AuxiliaryAut.ordered _ _ _) ⟨f, hord f⟩)⟩

/-- The trivial family of the Riemann sphere over the point `CurveChartModel 0 3 0`. -/
local notation "pointFamily" =>
  NodalCurveFamily.trivial 𝓘(ℝ, CurveChartModel 0 3 0) (CurveChartModel 0 3 0) (OnePoint ℂ)

/-- The map from the glued curve of `threePointedSphere` to the fibre over `b` of the trivial
family, induced by `z ↦ (b, z)` on the normalization. -/
private def threePointedSphereLift (b : CurveChartModel 0 3 0) :
    GluedCurve threePointedSphere.data → (pointFamily).fibre b :=
  GluedCurve.lift threePointedSphere.data (fun z ↦ ⟨(b, z.2), by simp⟩) (fun f ↦ isEmptyElim f)

private theorem bijective_threePointedSphereLift (b : CurveChartModel 0 3 0) :
    Function.Bijective (threePointedSphereLift b) := by
  refine ⟨fun x y ↦ ?_, fun x ↦
    ⟨Quotient.mk _ ⟨default, x.val.2⟩, Subtype.ext <| by
      rw [threePointedSphereLift, GluedCurve.lift_mk]
      refine Prod.ext ?_ rfl
      have hx := ((pointFamily).mem_fibre_iff).1 x.property
      rw [NodalCurveFamily.trivial_proj] at hx
      exact hx.symm⟩⟩
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  intro h
  simp only [threePointedSphereLift, GluedCurve.lift_mk] at h
  exact congrArg _ (Sigma.ext (Subsingleton.elim _ _) (heq_of_eq
    (congrArg (fun p : CurveChartModel 0 3 0 × OnePoint ℂ ↦ p.2) (congrArg Subtype.val h))))

/-- The homeomorphism from the glued curve of `threePointedSphere`, which has no node, onto the
fibre over `b` of the trivial family of the Riemann sphere. It is a bijection and continuous, the
glued curve is compact and the fibre is Hausdorff (`Continuous.homeoOfEquivCompactToT2`). -/
def threePointedSphereHomeomorph (b : CurveChartModel 0 3 0) :
    GluedCurve threePointedSphere.data ≃ₜ (pointFamily).fibre b :=
  @Continuous.homeoOfEquivCompactToT2 _ _ _ _ _ _
    (Equiv.ofBijective _ (bijective_threePointedSphereLift b))
    (GluedCurve.continuous_lift _ _ (fun f ↦ isEmptyElim f) (continuous_sigma fun _ ↦
      (continuous_const.prodMk continuous_id).subtype_mk _))

/-- The homeomorphism `threePointedSphereHomeomorph b` sends the class of a point `z` of the
normalization to `(b, z)`. -/
@[simp]
theorem coe_threePointedSphereHomeomorph_mk (b : CurveChartModel 0 3 0)
    (z : Σ i, threePointedSphere.X i) :
    (threePointedSphereHomeomorph b (Quotient.mk _ z) : CurveChartModel 0 3 0 × OnePoint ℂ) =
      (b, z.2) := by
  simp [threePointedSphereHomeomorph, Continuous.homeoOfEquivCompactToT2, threePointedSphereLift]

/-- **A chart of stable curves with a nonempty base**: the thrice-marked Riemann sphere
`threePointedSphere` over the point `CurveChartModel 0 3 0`, of dimension `6 · 0 - 6 + 2 · 3 = 0`,
with the trivial group `Unit`. The family is the trivial family of the Riemann sphere
(`NodalCurveFamily.trivial`), the marks are the constant sections at `0`, `1`, `∞`, and the arrows
`fibreIso` are identities. -/
def threePointedSphereChart : CurveChart 0 3 0 where
  Γ := Unit
  B := CurveChartModel 0 3 0
  mulActionB := inferInstance
  contMDiff_smul _ := contMDiff_id
  X := CurveChartModel 0 3 0 × OnePoint ℂ
  Y := CurveChartModel 0 3 0 × OnePoint ℂ
  family := pointFamily
  fibre _ := threePointedSphere
  isStableDomainCurve_fibre _ := isStableDomainCurve_threePointedSphere
  fibreHomeomorph := threePointedSphereHomeomorph
  fibreHomeomorph_mem_nodes_iff b z := by
    simp [NodalCurveFamily.trivial_nodes, nodeSet_eq_range_nodeOfFlag]
  exists_normalizationLift b := by
    refine ⟨fun z ↦ (b, z.2), fun ⟨i, x⟩ _ ↦
      ⟨by rw [NodalCurveFamily.trivial_incl]; exact (coe_threePointedSphereHomeomorph_mk b _).symm,
        ?_, fun v hv ↦ ?_⟩⟩
    · exact (TauCeti.contMDiffAt_sigma_iff.mpr
        ((contMDiff_const.prodMk contMDiff_id : ContMDiff _ _ ∞ _) x)).mdifferentiableAt (by simp)
    · have hD (w : ℂ) : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel 0 3 0).prod 𝓘(ℝ, ℂ))
          (fun z : Σ i, threePointedSphere.X i ↦
            ((b, z.2) : CurveChartModel 0 3 0 × OnePoint ℂ)) ⟨i, x⟩ w = (0, w) := by
        rw [TauCeti.mfderiv_sigma]
        exact mfderiv_prodMk_right_apply w
      simp only [NodalCurveFamily.trivial_verticalStructure_apply, hD]
      -- The two sides agree by `smul_eq_mul`, but their zeros lie in the tangent space of the base
      -- and in `CurveChartModel 0 3 0`, which agree by definition only, so `simp` cannot close it.
      rfl
  markSection k b := (b, (threePointedSphere.marking.point k).2)
  contMDiff_markSection _ :=
    contMDiff_id.prodMk (contMDiff_const (I := 𝓘(ℝ, CurveChartModel 0 3 0)) (I' := 𝓘(ℝ, ℂ)))
  incl_markSection _ b := by
    rw [NodalCurveFamily.trivial_incl]
    exact (coe_threePointedSphereHomeomorph_mk b _).symm
  mulActionX := inferInstance
  continuousConstSMulX := ⟨fun _ ↦ continuous_id⟩
  proj_smul _ _ := rfl
  exists_contMDiff_smul_incl _ := ⟨id, contMDiff_id, fun _ ↦ rfl⟩
  fibreIso _ _ := 𝟙 _
  smul_fibreHomeomorph γ b z := by
    simp [AuxiliaryMarkedCurve.id_def]
  isIsomorphic_fibre_iff b b' :=
    ⟨fun _ ↦ ⟨(), Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩, fun _ ↦ ⟨Iso.refl _⟩⟩
  bijective_fibreIso b := ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦
    ⟨⟨(), rfl⟩, Subsingleton.elim (α := AuxiliaryAut 𝓘(ℂ) ∞ threePointedSphere.marking) _ _⟩⟩

/-- The base of `threePointedSphereChart` is nonempty. -/
instance : Nonempty threePointedSphereChart.B :=
  ⟨(0 : CurveChartModel 0 3 0)⟩

/-- The base of `threePointedSphereChart` has at most one point. -/
instance : Subsingleton threePointedSphereChart.B :=
  inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))

/-- The curve over every point of `threePointedSphereChart` is `threePointedSphere`. -/
@[simp]
theorem threePointedSphereChart_fibre (b : threePointedSphereChart.B) :
    threePointedSphereChart.fibre b = threePointedSphere :=
  (rfl)

/-- **The classifying map of `threePointedSphereChart`** sends its point to the class of the
thrice-marked Riemann sphere. -/
@[simp]
theorem classify_threePointedSphereChart (b : threePointedSphereChart.B) :
    threePointedSphereChart.classify b =
      curveModuli.mk threePointedSphere isStableDomainCurve_threePointedSphere := by
  simp only [CurveChart.classify_def, threePointedSphereChart_fibre]

/-- **The stabilizer of the point of `threePointedSphereChart`** has one element. -/
theorem card_stabilizer_threePointedSphereChart (b : threePointedSphereChart.B) :
    Nat.card (MulAction.stabilizer threePointedSphereChart.Γ b) = 1 := by
  rw [CurveChart.card_stabilizer, threePointedSphereChart_fibre]
  exact Nat.card_unique

end SymplecticGeometry

end
