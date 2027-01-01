/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.BubbleNodeSeminorm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.CylinderCoreSeminorm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.CylinderNeckSeminorm
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.SphereCore
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Basic

/-!
# The norms of the glued domain

Let `x` be a thickened trajectory, `g : x.GluingParam` a gluing parameter, `ρ₀` a radius, `r` an
exponent with `1 ≤ r` and `δ` a weight rate for the bubble necks (in the applications
`2 < r < ∞` and `δ = 1 - 2 / r`). This file puts together the seminorms of the pieces of the glued
domain, each in the coordinates of its piece, into one seminorm on sections and one on
`(0,1)`-forms. The pieces are:

* the core of each sphere `a` of `x.domain` (`Gluing/SphereCore.lean`), measured in a finite
  bundle atlas `𝒜 a`, in `TauCeti.SobolevSection (𝒜 a) volume r 1` for sections and
  `TauCeti.zeroOneSobolevSections (𝒜 a) volume r 0` for `(0,1)`-forms;
* the core `g.cylinderCore ρ₀ i` of each cylinder `i` of `x.domain`
  (`Gluing/CylinderCoreSeminorm.lean`), in `TauCeti.CylinderSobolev.W1p F r` for sections and
  `Lp F r stripMeasure` for one-forms;
* the necks and ends `g.glueCylinderEnds ρ₀ i` of each cylinder of the glued domain
  (`Gluing/CylinderNeckSeminorm.lean`), in the same spaces, where the representatives carry the
  glued admissible weight. A cylinder of the glued domain is the class of several cylinders of
  `x.domain`; it is counted once, through the first cylinder `i` of its run, the one with
  `g.deformCylinderIndex i` equal to the start `TrajectoryDomain.glueRunStart` of its class;
* the neck of each bubble node `f` with `g.nodeParam f ≠ 0` (`Gluing/BubbleNodeSeminorm.lean`),
  of length `g.neckLength ρ₀ f`, in `SymplecticGeometry.anchoredNeckSpace F r δ` with the anchored
  neck seminorm for sections, and in `SymplecticGeometry.neckFormSpace F r δ` with the weighted
  neck seminorm for one-forms;
* each bubble node `f` with `g.nodeParam f = 0`, in `SymplecticGeometry.anchoredNodeSpace F r δ`
  with the anchored node seminorm for sections, the anchor counted once for the two branches, and
  in two copies of `SymplecticGeometry.endFormSpace F r δ`, one for each branch, for one-forms.

A bubble node is a flag of `x.domain` that is not a break (`TrajectoryDomain.breakNode`).

As the design of the gluing says, these are seminorms on the product over the pieces of their
spaces, `GluingParam.GluedSectionProduct` and `GluingParam.GluedFormProduct`, and not on sections
of the glued domain themselves: a section or a one-form is measured through a family of
representatives, one on each piece, which agree almost everywhere on the piece with its read-back,
read in the frames of the piece and weighted as the piece says. On the bubble necks and at the
unsmoothed bubble nodes, a one-form is measured by its framed read-back itself. The seminorm of a
family depends only on its values on each piece, up to null sets
(`GluingParam.gluedSectionSeminorm_congr`, `GluingParam.gluedFormSeminorm_congr`); with the lemmas
of the files above that read the
read-backs on each piece (such as `GluingParam.sphereCoreSeminorm_congr_coreSection`,
`GluingParam.w1pRestrictSeminorm_cylinderCore_eq_of_cylinderCoreSection`,
`GluingParam.w1pRestrictSeminorm_glueCylinderEnds_eq_of_glueCylinderSection`,
`GluingParam.anchoredNeckSeminorm_eq_of_neckFrameSection` and
`GluingParam.anchoredNodeSeminorm_eq_of_neckFrameSection`), this says that the seminorm measures
the section or one-form and not the choice of representatives.

Each seminorm is the sum of the seminorms of its pieces (`GluingParam.gluedSectionSeminorm_apply`,
`GluingParam.gluedFormSeminorm_apply`), and bounds the seminorm of each piece (the lemmas
`…_le_gluedSectionSeminorm` and `…_le_gluedFormSeminorm`).

Following [Pardon2016], §C.4, each old component keeps its own scale in the glued curve, and the
necks carry exponential weights as in §C.6.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.GluedSectionProduct`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.gluedSectionSeminorm`: the product of
  the spaces of the pieces for sections, and the seminorm of the glued domain on it.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.GluedFormProduct`,
  `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.gluedFormSeminorm`: the same for
  `(0,1)`-forms.

## Main results

* `GluingParam.gluedSectionSeminorm_apply`, `GluingParam.gluedFormSeminorm_apply`: the seminorms
  are the sums of the seminorms of the pieces.
* `GluingParam.sphereCoreSeminorm_le_gluedSectionSeminorm`,
  `GluingParam.w1pRestrictSeminorm_cylinderCore_le_gluedSectionSeminorm`,
  `GluingParam.w1pRestrictSeminorm_glueCylinderEnds_le_gluedSectionSeminorm`,
  `GluingParam.anchoredNeckSeminorm_le_gluedSectionSeminorm`,
  `GluingParam.anchoredNodeSeminorm_le_gluedSectionSeminorm` and their analogues for
  `(0,1)`-forms, such as `GluingParam.lpRestrictSeminorm_cylinderCore_le_gluedFormSeminorm` and
  `GluingParam.lpRestrictSeminorm_glueCylinderEnds_le_gluedFormSeminorm`: the seminorm of each
  piece is at most the seminorm of the glued domain.
* `GluingParam.gluedSectionSeminorm_congr`, `GluingParam.gluedFormSeminorm_congr`: the seminorms
  depend only on the values of the representatives on each piece, up to null sets.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6.
-/

public noncomputable section

open MeasureTheory Set TauCeti Bundle
open StripSobolev (stripMeasure)
open scoped ENNReal Manifold TauCeti.ComplexManifold VectorBundle.ComplexToReal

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
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

namespace GluingParam

variable (g : x.GluingParam)
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {V : {a : x.domain.V // a ∉ range x.domain.cylinders} → OnePoint ℂ → Type*}
  [∀ a, TopologicalSpace (TotalSpace G (V a))] [∀ a z, AddCommGroup (V a z)]
  [∀ a z, Module ℂ (V a z)] [∀ a z, TopologicalSpace (V a z)] [∀ a, FiberBundle G (V a)]
  [∀ a, VectorBundle ℂ G (V a)]
  (𝒜 : ∀ a, FiniteBundleAtlas ℂ (OnePoint ℂ) G (V a)) (r : ℝ≥0∞) [Fact (1 ≤ r)] (δ ρ₀ : ℝ)

/-- The step shared by the bounds of the pieces below: a real number that is at most one of five
nonnegative reals is at most their sum. -/
private theorem le_add_add_add_add_of_le {t a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (h : t ≤ a ∨ t ≤ b ∨ t ≤ c ∨ t ≤ d ∨ t ≤ e) :
    t ≤ a + b + c + d + e := by
  rcases h with h | h | h | h | h <;> linarith

/-! ### Sections -/

open Classical in
/-- **The product of the spaces of the pieces of the glued domain, for sections**: an element
`(ξ, ζ, ζ', υ, υ')` is made of a Sobolev section `ξ a` in `SobolevSection (𝒜 a) volume r 1` for
each sphere `a` of `x.domain`, to be measured on its core; an element `ζ i` of `W1p F r` for each
cylinder `i`, to be measured on its core; an element `ζ' i` of `W1p F r` for the first cylinder
`i` of each cylinder of the glued domain, to be measured on its necks and ends; an element `υ f` of
the anchored neck space of length `g.neckLength ρ₀ f` for each bubble node `f` with
`g.nodeParam f ≠ 0`; and a triple `υ' f` of the anchored node space for each bubble node `f` with
`g.nodeParam f = 0`. -/
abbrev GluedSectionProduct :=
  (∀ a, SobolevSection (𝒜 a) volume r 1) ×
    (Fin (x.domain.length + 1) → CylinderSobolev.W1p F r) ×
    ({i : Fin (x.domain.length + 1) // g.deformCylinderIndex i =
        g.deformDomain.glueRunStart g.glueBreakParam g.nodeParam (g.cylinderClass i)} →
      CylinderSobolev.W1p F r) ×
    (∀ f : {f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ g.nodeParam f ≠ 0},
      anchoredNeckSpace F r δ (g.neckLength ρ₀ f)) ×
    ({f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ g.nodeParam f = 0} →
      anchoredNodeSpace F r δ)

open Classical in
/-- **The seminorm of the glued domain on sections**: on a family `(ξ, ζ, ζ', υ, υ')` of
representatives on the pieces, the sum of the seminorms of the sphere cores
`GluingParam.sphereCoreSeminorm` of the `ξ a`, of the `W^{1,r}` seminorms on the cylinder cores
of the `ζ i`, of the `W^{1,r}` seminorms on the necks and ends of the glued cylinders of the
`ζ' i`, of the anchored neck seminorms of the `υ f` and of the anchored node seminorms of the
`υ' f`. -/
def gluedSectionSeminorm : Seminorm ℝ (g.GluedSectionProduct F 𝒜 r δ ρ₀) :=
  (∑ a, (g.sphereCoreSeminorm (𝒜 a) r ρ₀ a.val).comp
      ((LinearMap.proj a).comp (LinearMap.fst ℝ _ _))) +
    (∑ i, (CylinderSobolev.W1p.restrictSeminorm F r (g.cylinderCore ρ₀ i)).comp
      ((LinearMap.proj i).comp ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)))) +
    (∑ i, (CylinderSobolev.W1p.restrictSeminorm F r (g.glueCylinderEnds ρ₀ i.val)).comp
      ((LinearMap.proj i).comp ((LinearMap.fst ℝ _ _).comp
        ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _))))) +
    (∑ f : {f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ g.nodeParam f ≠ 0},
      (anchoredNeckSeminorm r δ (g.neckLength ρ₀ f)).comp
      ((LinearMap.proj f).comp ((LinearMap.fst ℝ _ _).comp ((LinearMap.snd ℝ _ _).comp
        ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)))))) +
    (∑ f : {f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ g.nodeParam f = 0},
      (anchoredNodeSeminorm r δ).comp
      ((LinearMap.proj f).comp ((LinearMap.snd ℝ _ _).comp ((LinearMap.snd ℝ _ _).comp
        ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _))))))

open Classical in
/-- The seminorm of the glued domain on sections is the sum of the seminorms of the pieces. -/
theorem gluedSectionSeminorm_apply (w : g.GluedSectionProduct F 𝒜 r δ ρ₀) :
    g.gluedSectionSeminorm F 𝒜 r δ ρ₀ w =
      ∑ a, g.sphereCoreSeminorm (𝒜 a) r ρ₀ a.val (w.1 a) +
        ∑ i, CylinderSobolev.W1p.restrictSeminorm F r (g.cylinderCore ρ₀ i) (w.2.1 i) +
        ∑ i, CylinderSobolev.W1p.restrictSeminorm F r (g.glueCylinderEnds ρ₀ i.val) (w.2.2.1 i) +
        ∑ f : {f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ g.nodeParam f ≠ 0},
          anchoredNeckSeminorm r δ (g.neckLength ρ₀ f) (w.2.2.2.1 f) +
        ∑ f, anchoredNodeSeminorm r δ (w.2.2.2.2 f) := by
  simp [gluedSectionSeminorm, Seminorm.comp_apply]

variable {g F 𝒜 r δ ρ₀}

/-- The seminorm of the core of a sphere `a` is at most the seminorm of the glued domain. -/
theorem sphereCoreSeminorm_le_gluedSectionSeminorm (w : g.GluedSectionProduct F 𝒜 r δ ρ₀)
    (a : {a : x.domain.V // a ∉ range x.domain.cylinders}) :
    g.sphereCoreSeminorm (𝒜 a) r ρ₀ a.val (w.1 a) ≤ g.gluedSectionSeminorm F 𝒜 r δ ρ₀ w := by
  classical
  have hk := Finset.single_le_sum (f := fun b ↦ g.sphereCoreSeminorm (𝒜 b) r ρ₀ b.val (w.1 b))
    (fun _ _ ↦ apply_nonneg _ _) (Finset.mem_univ a)
  rw [gluedSectionSeminorm_apply]
  exact le_add_add_add_add_of_le (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (by tauto)

/-- The `W^{1,r}` seminorm on the core of a cylinder `i` is at most the seminorm of the glued
domain. -/
theorem w1pRestrictSeminorm_cylinderCore_le_gluedSectionSeminorm
    (w : g.GluedSectionProduct F 𝒜 r δ ρ₀)
    (i : Fin (x.domain.length + 1)) :
    CylinderSobolev.W1p.restrictSeminorm F r (g.cylinderCore ρ₀ i) (w.2.1 i) ≤
      g.gluedSectionSeminorm F 𝒜 r δ ρ₀ w := by
  classical
  have hk := Finset.single_le_sum
    (f := fun j ↦ CylinderSobolev.W1p.restrictSeminorm F r (g.cylinderCore ρ₀ j) (w.2.1 j))
    (fun _ _ ↦ apply_nonneg _ _) (Finset.mem_univ i)
  rw [gluedSectionSeminorm_apply]
  exact le_add_add_add_add_of_le (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (by tauto)

/-- The weighted `W^{1,r}` seminorm on the necks and ends of a cylinder of the glued domain is at
most the seminorm of the glued domain. -/
theorem w1pRestrictSeminorm_glueCylinderEnds_le_gluedSectionSeminorm
    (w : g.GluedSectionProduct F 𝒜 r δ ρ₀)
    (i : {i : Fin (x.domain.length + 1) // g.deformCylinderIndex i =
      g.deformDomain.glueRunStart g.glueBreakParam g.nodeParam (g.cylinderClass i)}) :
    CylinderSobolev.W1p.restrictSeminorm F r (g.glueCylinderEnds ρ₀ i.val) (w.2.2.1 i) ≤
      g.gluedSectionSeminorm F 𝒜 r δ ρ₀ w := by
  classical
  have hk := Finset.single_le_sum (f := fun j : {i : Fin (x.domain.length + 1) //
      g.deformCylinderIndex i =
        g.deformDomain.glueRunStart g.glueBreakParam g.nodeParam (g.cylinderClass i)} ↦
      CylinderSobolev.W1p.restrictSeminorm F r (g.glueCylinderEnds ρ₀ j.val) (w.2.2.1 j))
    (fun _ _ ↦ apply_nonneg _ _) (Finset.mem_univ i)
  rw [gluedSectionSeminorm_apply]
  exact le_add_add_add_add_of_le (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (by tauto)

/-- The anchored seminorm of the neck of a bubble node `f` with `g.nodeParam f ≠ 0` is at most the
seminorm of the glued domain. -/
theorem anchoredNeckSeminorm_le_gluedSectionSeminorm (w : g.GluedSectionProduct F 𝒜 r δ ρ₀)
    (f : {f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ g.nodeParam f ≠ 0}) :
    anchoredNeckSeminorm r δ (g.neckLength ρ₀ f) (w.2.2.2.1 f) ≤
      g.gluedSectionSeminorm F 𝒜 r δ ρ₀ w := by
  classical
  have hk := Finset.single_le_sum (f := fun e : {f : x.domain.Flag //
      f ∉ range x.domain.breakNode ∧ g.nodeParam f ≠ 0} ↦
      anchoredNeckSeminorm r δ (g.neckLength ρ₀ e) (w.2.2.2.1 e))
    (fun _ _ ↦ apply_nonneg _ _) (Finset.mem_univ f)
  rw [gluedSectionSeminorm_apply]
  exact le_add_add_add_add_of_le (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (by tauto)

/-- The anchored seminorm of a bubble node `f` with `g.nodeParam f = 0` is at most the seminorm of
the glued domain. -/
theorem anchoredNodeSeminorm_le_gluedSectionSeminorm (w : g.GluedSectionProduct F 𝒜 r δ ρ₀)
    (f : {f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ g.nodeParam f = 0}) :
    anchoredNodeSeminorm r δ (w.2.2.2.2 f) ≤ g.gluedSectionSeminorm F 𝒜 r δ ρ₀ w := by
  classical
  have hk := Finset.single_le_sum (f := fun e : {f : x.domain.Flag //
      f ∉ range x.domain.breakNode ∧ g.nodeParam f = 0} ↦ anchoredNodeSeminorm r δ (w.2.2.2.2 e))
    (fun _ _ ↦ apply_nonneg _ _) (Finset.mem_univ f)
  rw [gluedSectionSeminorm_apply]
  exact le_add_add_add_add_of_le (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (by tauto)

/-- **The seminorm of the glued domain on sections depends only on the values on each piece**:
two families `w`, `w'` of representatives have the same seminorm if their Sobolev sections on
each sphere `a` are represented by sections that agree on its core, if on the core of each
cylinder, and on the necks and ends of each cylinder of the glued domain, their elements of
`W1p F r` have values that agree almost everywhere, if each bubble neck has positive length
and their elements agree almost everywhere on it for the neck measure, and if at each unsmoothed
bubble node their anchors agree and their two maps agree almost everywhere on the end. The
derivatives that the `W^{1,r}` pieces also measure then agree almost everywhere too. So two
families of
representatives of one section of the glued domain, which agree on each piece with its
read-back, have the same seminorm. -/
theorem gluedSectionSeminorm_congr [CompleteSpace F] {w w' : g.GluedSectionProduct F 𝒜 r δ ρ₀}
    {s s' : ∀ a z, V a z} (hs : ∀ a, (w.1 a).Represents (s a))
    (hs' : ∀ a, (w'.1 a).Represents (s' a))
    (hss' : ∀ a, ∀ z ∈ g.deformDomain.core ρ₀ a.val, s a z = s' a z)
    (hcore : ∀ i, ∀ᵐ q ∂stripMeasure.restrict (g.cylinderCore ρ₀ i),
      ((w.2.1 i : Lp (F × F × F) r stripMeasure) q).1 =
        ((w'.2.1 i : Lp (F × F × F) r stripMeasure) q).1)
    (hends : ∀ i : {i : Fin (x.domain.length + 1) // g.deformCylinderIndex i =
        g.deformDomain.glueRunStart g.glueBreakParam g.nodeParam (g.cylinderClass i)},
      ∀ᵐ q ∂stripMeasure.restrict (g.glueCylinderEnds ρ₀ i.val),
        ((w.2.2.1 i : Lp (F × F × F) r stripMeasure) q).1 =
          ((w'.2.2.1 i : Lp (F × F × F) r stripMeasure) q).1)
    (hL : ∀ f : {f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ g.nodeParam f ≠ 0},
      0 < g.neckLength ρ₀ f)
    (hneck : ∀ f : {f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ g.nodeParam f ≠ 0},
      (w.2.2.2.1 f : ℝ × ℝ → F) =ᵐ[neckMeasure (g.neckLength ρ₀ f)] w'.2.2.2.1 f)
    (hnode₀ : ∀ f, (w.2.2.2.2 f : F × (ℝ × ℝ → F) × (ℝ × ℝ → F)).1 =
      (w'.2.2.2.2 f : F × (ℝ × ℝ → F) × (ℝ × ℝ → F)).1)
    (hnode₁ : ∀ f, (w.2.2.2.2 f : F × (ℝ × ℝ → F) × (ℝ × ℝ → F)).2.1 =ᵐ[cylinderEndMeasure]
      (w'.2.2.2.2 f : F × (ℝ × ℝ → F) × (ℝ × ℝ → F)).2.1)
    (hnode₂ : ∀ f, (w.2.2.2.2 f : F × (ℝ × ℝ → F) × (ℝ × ℝ → F)).2.2 =ᵐ[cylinderEndMeasure]
      (w'.2.2.2.2 f : F × (ℝ × ℝ → F) × (ℝ × ℝ → F)).2.2) :
    g.gluedSectionSeminorm F 𝒜 r δ ρ₀ w = g.gluedSectionSeminorm F 𝒜 r δ ρ₀ w' := by
  classical
  rw [gluedSectionSeminorm_apply, gluedSectionSeminorm_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun a _ ↦ sphereCoreSeminorm_congr (hs a) (hs' a) (hss' a))
    (Finset.sum_congr rfl fun i _ ↦ CylinderSobolev.W1p.restrictSeminorm_eq_of_fst_ae_eq
      (hcore i) (ae_of_all _ fun _ ↦ rfl)))
    (Finset.sum_congr rfl fun i _ ↦ CylinderSobolev.W1p.restrictSeminorm_eq_of_fst_ae_eq
      (hends i) (ae_of_all _ fun _ ↦ rfl)))
    (Finset.sum_congr rfl fun f _ ↦ anchoredNeckSeminorm_congr_ae (hL f) (hneck f)))
    (Finset.sum_congr rfl fun f _ ↦ anchoredNodeSeminorm_congr_ae (hnode₀ f) (hnode₁ f)
      (hnode₂ f))

/-! ### `(0,1)`-forms -/

variable (g F 𝒜 r δ ρ₀) [∀ a z, IsTopologicalAddGroup (V a z)] [∀ a z, ContinuousSMul ℂ (V a z)]

open Classical in
/-- **The product of the spaces of the pieces of the glued domain, for `(0,1)`-forms**: an
element `(θ, f, f', υ, υ')` is made of a Sobolev `(0,1)`-form `θ a` in
`zeroOneSobolevSections (𝒜 a) volume r 0` for each sphere `a` of `x.domain`, to be measured on its
core; an element `f i` of `Lp F r stripMeasure` for each cylinder `i`, to be measured on its core;
an element `f' i` of `Lp F r stripMeasure` for the first cylinder `i` of each cylinder of the
glued domain, to be measured on its necks and ends; a one-form `υ e` of the neck form space of
length `g.neckLength ρ₀ e` for each bubble node `e` with `g.nodeParam e ≠ 0`; and a pair `υ' e` of
one-forms of the end form space, one for each branch, for each bubble node `e` with
`g.nodeParam e = 0`. -/
abbrev GluedFormProduct :=
  (∀ a, zeroOneSobolevSections (𝒜 a) volume r 0) ×
    (Fin (x.domain.length + 1) → Lp F r stripMeasure) ×
    ({i : Fin (x.domain.length + 1) // g.deformCylinderIndex i =
        g.deformDomain.glueRunStart g.glueBreakParam g.nodeParam (g.cylinderClass i)} →
      Lp F r stripMeasure) ×
    (∀ e : {f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ g.nodeParam f ≠ 0},
      neckFormSpace F r δ (g.neckLength ρ₀ e)) ×
    ({f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ g.nodeParam f = 0} →
      endFormSpace F r δ × endFormSpace F r δ)

/-! The additive group and real module structures of the product are those of its factors. They
are stated here, since the search for them through the product and the family over the spheres
does not end within the default limits when it starts from the seminorms below. -/

instance : AddCommGroup (g.GluedFormProduct F 𝒜 r δ ρ₀) := inferInstance

instance : Module ℝ (g.GluedFormProduct F 𝒜 r δ ρ₀) := inferInstance

open Classical in
/-- **The seminorm of the glued domain on `(0,1)`-forms**: on a family `(θ, f, f', υ, υ')` of
representatives on the pieces, the sum of the seminorms of the sphere cores
`GluingParam.sphereCoreFormSeminorm` of the `θ a`, of the `L^r` seminorms on the cylinder cores
of the `f i`, of the `L^r` seminorms on the necks and ends of the glued cylinders of the `f' i`,
of the weighted neck seminorms of the `υ e`, and of the weighted end seminorms of the two
components of each `υ' e`. -/
def gluedFormSeminorm : Seminorm ℝ (g.GluedFormProduct F 𝒜 r δ ρ₀) :=
  -- The identity fixes the domain of each composite of projections as the product, with the
  -- instances above; with the domain left to unification, the search for its additive group
  -- structure goes through the factors and does not end within the default limits.
  let idL : g.GluedFormProduct F 𝒜 r δ ρ₀ →ₗ[ℝ] g.GluedFormProduct F 𝒜 r δ ρ₀ := LinearMap.id
  (∑ a, (g.sphereCoreFormSeminorm (𝒜 a) r ρ₀ a.val).comp
      (LinearMap.proj a ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ idL)) +
    (∑ i, (Lp.restrictSeminorm ℝ (g.cylinderCore ρ₀ i)).comp
      (LinearMap.proj i ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ idL)) +
    (∑ i, (Lp.restrictSeminorm ℝ (g.glueCylinderEnds ρ₀ i.val)).comp
      (LinearMap.proj i ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ
        idL)) +
    (∑ e : {f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ g.nodeParam f ≠ 0},
      (neckFormSeminorm r δ (g.neckLength ρ₀ e)).comp
        (LinearMap.proj e ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ
          LinearMap.snd ℝ _ _ ∘ₗ idL)) +
    (∑ e : {f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ g.nodeParam f = 0},
      ((endFormSeminorm r δ).comp (LinearMap.fst ℝ _ _ ∘ₗ LinearMap.proj e ∘ₗ
          LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ
          LinearMap.snd ℝ _ _ ∘ₗ idL) +
        (endFormSeminorm r δ).comp (LinearMap.snd ℝ _ _ ∘ₗ LinearMap.proj e ∘ₗ
          LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ
          LinearMap.snd ℝ _ _ ∘ₗ idL)))

open Classical in
/-- The seminorm of the glued domain on `(0,1)`-forms is the sum of the seminorms of the
pieces. -/
theorem gluedFormSeminorm_apply (w : g.GluedFormProduct F 𝒜 r δ ρ₀) :
    g.gluedFormSeminorm F 𝒜 r δ ρ₀ w =
      ∑ a, g.sphereCoreFormSeminorm (𝒜 a) r ρ₀ a.val (w.1 a) +
        ∑ i, Lp.restrictSeminorm ℝ (g.cylinderCore ρ₀ i) (w.2.1 i) +
        ∑ i, Lp.restrictSeminorm ℝ (g.glueCylinderEnds ρ₀ i.val) (w.2.2.1 i) +
        ∑ e : {f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ g.nodeParam f ≠ 0},
          neckFormSeminorm r δ (g.neckLength ρ₀ e) (w.2.2.2.1 e) +
        ∑ e, (endFormSeminorm r δ (w.2.2.2.2 e).1 + endFormSeminorm r δ (w.2.2.2.2 e).2) := by
  simp [gluedFormSeminorm, Seminorm.comp_apply]

variable {g F 𝒜 r δ ρ₀}

/-- The seminorm of the core of a sphere `a` on `(0,1)`-forms is at most the seminorm of the glued
domain. -/
theorem sphereCoreFormSeminorm_le_gluedFormSeminorm (w : g.GluedFormProduct F 𝒜 r δ ρ₀)
    (a : {a : x.domain.V // a ∉ range x.domain.cylinders}) :
    g.sphereCoreFormSeminorm (𝒜 a) r ρ₀ a.val (w.1 a) ≤ g.gluedFormSeminorm F 𝒜 r δ ρ₀ w := by
  classical
  have hk := Finset.single_le_sum (f := fun b ↦ g.sphereCoreFormSeminorm (𝒜 b) r ρ₀ b.val (w.1 b))
    (fun _ _ ↦ apply_nonneg _ _) (Finset.mem_univ a)
  rw [gluedFormSeminorm_apply]
  exact le_add_add_add_add_of_le (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (by tauto)

/-- The `L^r` seminorm on the core of a cylinder `i` is at most the seminorm of the glued domain
on `(0,1)`-forms. -/
theorem lpRestrictSeminorm_cylinderCore_le_gluedFormSeminorm
    (w : g.GluedFormProduct F 𝒜 r δ ρ₀)
    (i : Fin (x.domain.length + 1)) :
    Lp.restrictSeminorm ℝ (g.cylinderCore ρ₀ i) (w.2.1 i) ≤ g.gluedFormSeminorm F 𝒜 r δ ρ₀ w := by
  classical
  have hk := Finset.single_le_sum
    (f := fun j ↦ Lp.restrictSeminorm ℝ (g.cylinderCore ρ₀ j) (w.2.1 j))
    (fun _ _ ↦ apply_nonneg _ _) (Finset.mem_univ i)
  rw [gluedFormSeminorm_apply]
  exact le_add_add_add_add_of_le (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (by tauto)

/-- The weighted `L^r` seminorm on the necks and ends of a cylinder of the glued domain is at most
the seminorm of the glued domain on `(0,1)`-forms. -/
theorem lpRestrictSeminorm_glueCylinderEnds_le_gluedFormSeminorm
    (w : g.GluedFormProduct F 𝒜 r δ ρ₀)
    (i : {i : Fin (x.domain.length + 1) // g.deformCylinderIndex i =
      g.deformDomain.glueRunStart g.glueBreakParam g.nodeParam (g.cylinderClass i)}) :
    Lp.restrictSeminorm ℝ (g.glueCylinderEnds ρ₀ i.val) (w.2.2.1 i) ≤
      g.gluedFormSeminorm F 𝒜 r δ ρ₀ w := by
  classical
  have hk := Finset.single_le_sum (f := fun j : {i : Fin (x.domain.length + 1) //
      g.deformCylinderIndex i =
        g.deformDomain.glueRunStart g.glueBreakParam g.nodeParam (g.cylinderClass i)} ↦
      Lp.restrictSeminorm ℝ (g.glueCylinderEnds ρ₀ j.val) (w.2.2.1 j))
    (fun _ _ ↦ apply_nonneg _ _) (Finset.mem_univ i)
  rw [gluedFormSeminorm_apply]
  exact le_add_add_add_add_of_le (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (by tauto)

/-- The weighted seminorm of the neck of a bubble node `e` with `g.nodeParam e ≠ 0` is at most the
seminorm of the glued domain on `(0,1)`-forms. -/
theorem neckFormSeminorm_le_gluedFormSeminorm (w : g.GluedFormProduct F 𝒜 r δ ρ₀)
    (e : {f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ g.nodeParam f ≠ 0}) :
    neckFormSeminorm r δ (g.neckLength ρ₀ e) (w.2.2.2.1 e) ≤
      g.gluedFormSeminorm F 𝒜 r δ ρ₀ w := by
  classical
  have hk := Finset.single_le_sum (f := fun e : {f : x.domain.Flag //
      f ∉ range x.domain.breakNode ∧ g.nodeParam f ≠ 0} ↦
      neckFormSeminorm r δ (g.neckLength ρ₀ e) (w.2.2.2.1 e))
    (fun _ _ ↦ apply_nonneg _ _) (Finset.mem_univ e)
  rw [gluedFormSeminorm_apply]
  exact le_add_add_add_add_of_le (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (by tauto)

/-- The sum of the weighted seminorms of the two ends of a bubble node `e` with
`g.nodeParam e = 0` is at most the seminorm of the glued domain on `(0,1)`-forms. -/
theorem endFormSeminorm_add_le_gluedFormSeminorm (w : g.GluedFormProduct F 𝒜 r δ ρ₀)
    (e : {f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ g.nodeParam f = 0}) :
    endFormSeminorm r δ (w.2.2.2.2 e).1 + endFormSeminorm r δ (w.2.2.2.2 e).2 ≤
      g.gluedFormSeminorm F 𝒜 r δ ρ₀ w := by
  classical
  have hk := Finset.single_le_sum (f := fun e : {f : x.domain.Flag //
      f ∉ range x.domain.breakNode ∧ g.nodeParam f = 0} ↦
      endFormSeminorm r δ (w.2.2.2.2 e).1 + endFormSeminorm r δ (w.2.2.2.2 e).2)
    (fun _ _ ↦ add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) (Finset.mem_univ e)
  rw [gluedFormSeminorm_apply]
  exact le_add_add_add_add_of_le (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (by tauto)

/-- **The seminorm of the glued domain on `(0,1)`-forms depends only on the values on each
piece**: two families `w`, `w'` of representatives have the same seminorm if their Sobolev
`(0,1)`-forms on each sphere `a` are represented by one-forms that agree on its core, if on the
core of each cylinder, and on the necks and ends of each cylinder of the glued domain, their
elements of `Lp F r stripMeasure` agree almost everywhere, if their one-forms on each bubble neck
agree almost everywhere on it for the neck measure, and if at each unsmoothed bubble node their
one-forms on each branch agree almost everywhere on the end. On these last pieces the weighted
norms integrate over the piece only, so a one-form of the glued domain is measured there by its
framed read-back itself, and two families that measure one one-form agree there up to null
sets. -/
theorem gluedFormSeminorm_congr {w w' : g.GluedFormProduct F 𝒜 r δ ρ₀}
    {η η' : ∀ a z, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] V a z}
    (hη : ∀ a, ((w.1 a : zeroOneSobolevSections (𝒜 a) volume r 0) :
      SobolevSection (𝒜 a).tangentHom volume r 0).Represents (η a))
    (hη' : ∀ a, ((w'.1 a : zeroOneSobolevSections (𝒜 a) volume r 0) :
      SobolevSection (𝒜 a).tangentHom volume r 0).Represents (η' a))
    (hηη' : ∀ a, ∀ z ∈ g.deformDomain.core ρ₀ a.val, η a z = η' a z)
    (hcore : ∀ i, ∀ᵐ q ∂stripMeasure.restrict (g.cylinderCore ρ₀ i), w.2.1 i q = w'.2.1 i q)
    (hends : ∀ i : {i : Fin (x.domain.length + 1) // g.deformCylinderIndex i =
        g.deformDomain.glueRunStart g.glueBreakParam g.nodeParam (g.cylinderClass i)},
      ∀ᵐ q ∂stripMeasure.restrict (g.glueCylinderEnds ρ₀ i.val), w.2.2.1 i q = w'.2.2.1 i q)
    (hneck : ∀ e : {f : x.domain.Flag // f ∉ range x.domain.breakNode ∧ g.nodeParam f ≠ 0},
      (w.2.2.2.1 e : ℝ × ℝ → (ℝ × ℝ →L[ℝ] F)) =ᵐ[neckMeasure (g.neckLength ρ₀ e)] w'.2.2.2.1 e)
    (hnode₁ : ∀ e, ((w.2.2.2.2 e).1 : ℝ × ℝ → (ℝ × ℝ →L[ℝ] F)) =ᵐ[cylinderEndMeasure]
      (w'.2.2.2.2 e).1)
    (hnode₂ : ∀ e, ((w.2.2.2.2 e).2 : ℝ × ℝ → (ℝ × ℝ →L[ℝ] F)) =ᵐ[cylinderEndMeasure]
      (w'.2.2.2.2 e).2) :
    g.gluedFormSeminorm F 𝒜 r δ ρ₀ w = g.gluedFormSeminorm F 𝒜 r δ ρ₀ w' := by
  classical
  rw [gluedFormSeminorm_apply, gluedFormSeminorm_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun a _ ↦ sphereCoreFormSeminorm_congr (hη a) (hη' a) (hηη' a))
    (Finset.sum_congr rfl fun i _ ↦ Lp.restrictSeminorm_eq_of_ae_eq ℝ (hcore i)
      (ae_of_all _ fun _ ↦ rfl)))
    (Finset.sum_congr rfl fun i _ ↦ Lp.restrictSeminorm_eq_of_ae_eq ℝ (hends i)
      (ae_of_all _ fun _ ↦ rfl)))
    (Finset.sum_congr rfl fun e _ ↦ neckFormSeminorm_congr_ae (hneck e)))
    (Finset.sum_congr rfl fun e _ ↦ congrArg₂ (· + ·) (endFormSeminorm_congr_ae (hnode₁ e))
      (endFormSeminorm_congr_ae (hnode₂ e)))

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
