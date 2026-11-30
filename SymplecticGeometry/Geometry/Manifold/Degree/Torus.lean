/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Covering.Quotient
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ChernNumber.Axioms
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Manifold.Degree.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Manifold.Instances.Torus
import all TauCeti.Geometry.Manifold.Instances.Torus
import SymplecticGeometry.AlgebraicTopology.Cohomology.CompactSupport.Duality.CupPairing
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import SymplecticGeometry.Geometry.Manifold.DeRham.Circle
import SymplecticGeometry.Geometry.Manifold.Instances.EuclideanProd
import SymplecticGeometry.Geometry.Manifold.Instances.Sphere
import SymplecticGeometry.Topology.Circle.PowerCover
import TauCeti.Geometry.Manifold.Degree.Homological
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.Instances.EuclideanProd
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# The torus and maps to it

This file makes the torus `Circle × Circle` a closed connected oriented surface,
`SymplecticGeometry.ClosedConnectedOrientedSurface.torus`. Its charts are Tau Ceti's
`TauCeti.torusChartedSpace`, the products of the charts of the two circles followed by the
identification of `ℝ¹ × ℝ¹` with `EuclideanSpace ℝ (Fin 2)`; they make it a smooth surface by
`TauCeti.isManifold_prodEuclideanChartedSpace`. It is oriented by the area form
`SymplecticGeometry.torusAreaForm`, the wedge `pr₁^* dθ ∧ pr₂^* dθ` of the pull-backs of Tau Ceti's
angular form `TauCeti.circleAngularForm` of the circle along the two projections, through
`TauCeti.Manifold.Orientation.ofTopForm`.

The area form vanishes nowhere (`SymplecticGeometry.torusAreaForm_ne_zero`): the identity of
`Circle × Circle`, from these charts to Mathlib's product charts, is a diffeomorphism (Tau Ceti's
`TauCeti.prodEuclideanDiffeomorph`), so its differential is onto. A tangent vector `u` that it
sends to `(a, 0)` and a vector `w` that it sends to `(0, b)` give
`(pr₁^* dθ ∧ pr₂^* dθ)(u, w) = dθ(a) dθ(b)`, which is not zero when `dθ(a)` and `dθ(b)` are not.

The two projections `torus → Circle` are smooth, and so is the pair `w ↦ (w₁, w₂) ∈ ℂ × ℂ` of
the coordinates in `ℂ`
(`SymplecticGeometry.ClosedConnectedOrientedSurface.contMDiff_coe_prod_torus`). So is the pair
`x ↦ (f x, g x)` of smooth maps `f g : M → Circle`, as a map into the torus
(`SymplecticGeometry.ClosedConnectedOrientedSurface.contMDiff_prodMk_torus`). For `n ≠ 0`, the
power map `w ↦ w ^ n` of the torus is a local diffeomorphism
(`SymplecticGeometry.ClosedConnectedOrientedSurface.isLocalDiffeomorph_npowTorus`): in the
product charts it is the product of the power maps of the circles, `Circle.isLocalDiffeomorph_npow`
(`Instances/Sphere.lean`), by Tau Ceti's `IsLocalDiffeomorph.prodMap`. For `n ≠ 0` the power map
`SymplecticGeometry.ClosedConnectedOrientedSurface.npowTorus n : Circle × Circle → torus` is also
a quotient covering map onto `torus` for its kernel
(`SymplecticGeometry.ClosedConnectedOrientedSurface.isQuotientCoveringMap_npowTorus`, from
`Circle.isQuotientCoveringMap_prod_npow` of `Topology/Circle/PowerCover.lean`). The last section
maps every closed connected oriented surface of positive genus onto the torus with degree `±1`.

## Other models of the torus

The library's `SymplecticGeometry.EuclideanTorus` (`Instances/Surface/Genus.lean`) is the torus
`Fin 2 → AddCircle 1`, re-modelled on the Euclidean plane, the summand of the closed surfaces of
higher genus; Tau Ceti's `TauCeti.torusOrientation` orients `Fin 2 → AddCircle 1` with its product
model. Neither is used here: the torus of this file is the target of maps `x ↦ (u x, v x)` built
from circle-valued maps `u v : S → Circle`, whose periods Tau Ceti describes by
`TauCeti.circlePeriodHom`, and it carries the angular form of `Circle` on each factor. It is
diffeomorphic to `EuclideanTorus` through `AddCircle.toCircle` on each factor, but nothing here
needs that.

## A map of degree ±1 onto the torus

For a closed connected oriented surface `S` of positive genus there is a smooth map
`f : S → torus` with `|deg f| = 1`
(`SymplecticGeometry.ClosedConnectedOrientedSurface.exists_contMDiff_torus_natAbs_degree_eq_one`).
Integral Poincaré duality gives `α, β ∈ H¹(S; ℤ)` with `⟨α ⌣ β, [S]_ℤ⟩ = 1`
(`TauCeti.Manifold.Orientation.exists_singularCupPairing_intFundamentalClass_eq_one`). By
`ContMDiffMap.exists_singularCohomologyMap_angularClass_eq` (`DeRham/Circle.lean`),
`α = u^* θ` and `β = v^* θ` for smooth `u v : S → Circle`; put `f x = (u x, v x)`. Then
`α = f^* (pr₁^* θ)` and `β = f^* (pr₂^* θ)`, and the degree formula over `ℤ`,
`singularCupPairing_singularCohomologyMap_intFundamentalClass_eq_degree_mul` in the namespace
`TauCeti.HomologicalOrientation` (`LocalHomology/FundamentalClass.lean`), gives
`1 = deg f * ⟨pr₁^* θ ⌣ pr₂^* θ, [T²]_ℤ⟩`, so `deg f` is a unit of `ℤ`. The degree there is the
homological one, which is the mapping degree of the smooth map `f` by
`TauCeti.Manifold.Orientation.degree_toHomologicalOrientation_eq_degree`.

## References

* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Exercise 6.2.9, which works out a flat bundle over this torus.
-/

public section

noncomputable section

open CategoryTheory TauCeti
open scoped Manifold ContDiff

-- Cohomology with coefficients `ℤ` below has the structure `ModuleCat.instLinear`, as Tau Ceti's
-- cup pairing and its degree formula have. See the implementation notes of
-- `SymplecticGeometry/AlgebraicTopology/Cohomology/LinearCongr.lean`.
attribute [local instance 1100] ModuleCat.instLinear

namespace SymplecticGeometry

attribute [local instance] torusChartedSpace

/-- Tau Ceti's charts `TauCeti.torusChartedSpace` are `TauCeti.prodEuclideanChartedSpace` for two
circles, so they make `Circle × Circle` a `C^r` surface. This is a local instance, since these
charts are; it is not private, because the public statements below need it. -/
local instance instIsManifoldTorusChartedSpace (r : WithTop ℕ∞) :
    IsManifold (𝓡 2) r (Circle × Circle) :=
  isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := 1) (m := 1) (M := Circle) (N := Circle) r

/-- The identity of `Circle × Circle`, from the charts `TauCeti.torusChartedSpace` to Mathlib's
product charts, as a `C^m` diffeomorphism. -/
private abbrev torusProdDiffeomorph (m : ℕ∞ω) :
    (Circle × Circle) ≃ₘ^m⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle) :=
  prodEuclideanDiffeomorph (𝕜 := ℝ) (n := 1) (m := 1) (M := Circle) (N := Circle) m

/-- The **area form** `pr₁^* dθ ∧ pr₂^* dθ` of the torus `Circle × Circle`, charted by
`TauCeti.torusChartedSpace`: the wedge of the pull-backs of the angular form
`TauCeti.circleAngularForm` of the circle along the two projections. -/
def torusAreaForm : RoughForm (𝓡 2) (Circle × Circle) ℝ 2 :=
  (mpullback (𝓡 2) (𝓡 1) Prod.fst circleAngularForm).wedge
    (mpullback (𝓡 2) (𝓡 1) Prod.snd circleAngularForm)

/-- The area form of the torus is `pr₁^* dθ ∧ pr₂^* dθ`. -/
theorem torusAreaForm_def :
    torusAreaForm =
      (mpullback (𝓡 2) (𝓡 1) Prod.fst circleAngularForm).wedge
        (mpullback (𝓡 2) (𝓡 1) Prod.snd circleAngularForm) :=
  (rfl)

/- `TauCeti.contMDiff_fst_prodEuclideanChartedSpace` and its sibling for two circles, with the
model `EuclideanSpace ℝ (Fin (1 + 1))` of their statements written as `𝓡 2`. -/
private theorem contMDiff_fst_torusChartedSpace {n : WithTop ℕ∞} :
    ContMDiff (𝓡 2) (𝓡 1) n (Prod.fst : Circle × Circle → Circle) :=
  contMDiff_fst_prodEuclideanChartedSpace (𝕜 := ℝ) (n := 1) (m := 1) (M := Circle) (N := Circle)

private theorem contMDiff_snd_torusChartedSpace {n : WithTop ℕ∞} :
    ContMDiff (𝓡 2) (𝓡 1) n (Prod.snd : Circle × Circle → Circle) :=
  contMDiff_snd_prodEuclideanChartedSpace (𝕜 := ℝ) (n := 1) (m := 1) (M := Circle) (N := Circle)

/-- The area form of the torus is smooth. -/
theorem isSmoothForm_torusAreaForm : IsSmoothForm (𝓡 2) ∞ torusAreaForm :=
  (isSmoothForm_circleAngularForm.mpullback contMDiff_fst_torusChartedSpace).wedge
    (isSmoothForm_circleAngularForm.mpullback contMDiff_snd_torusChartedSpace)

/-- The area form of the torus vanishes nowhere. -/
theorem torusAreaForm_ne_zero (x : Circle × Circle) : torusAreaForm x ≠ 0 := by
  have hθ (z : Circle) : ∃ a : TangentSpace (𝓡 1) z, circleAngularForm z ![a] ≠ 0 := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp (circleAngularForm_ne_zero z)
    refine ⟨v 0, ?_⟩
    convert hv
    ext i
    fin_cases i
    rfl
  obtain ⟨a, ha⟩ := hθ x.1
  obtain ⟨b, hb⟩ := hθ x.2
  set D := mfderiv (𝓡 2) ((𝓡 1).prod (𝓡 1)) (torusProdDiffeomorph ∞) x
  have hsurj : Function.Surjective D := by
    have h := ((torusProdDiffeomorph ∞).mfderivToContinuousLinearEquiv (by simp) x).surjective
    rwa [← ContinuousLinearEquiv.coe_coe, Diffeomorph.mfderivToContinuousLinearEquiv_coe] at h
  obtain ⟨u, hu⟩ := hsurj (a, 0)
  obtain ⟨w, hw⟩ := hsurj (0, b)
  have hfst := mfderiv_fst_prodEuclideanChartedSpace_apply
    (𝕜 := ℝ) (n := 1) (m := 1) (M := Circle) (N := Circle)
    (r := ∞) (by simp) x
  have hsnd := mfderiv_snd_prodEuclideanChartedSpace_apply
    (𝕜 := ℝ) (n := 1) (m := 1) (M := Circle) (N := Circle)
    (r := ∞) (by simp) x
  intro h
  have h2 := congrArg (fun φ ↦ φ ![u, w]) h
  simp only [torusAreaForm_def, RoughForm.wedge_apply_one_one, mpullback_apply,
    hfst, hsnd] at h2
  have e1 : (fun i ↦ (D (![u] i)).1) = ![a] := by
    ext i; fin_cases i; simp [hu]
  have e2 : (fun i ↦ (D (![w] i)).2) = ![b] := by
    ext i; fin_cases i; simp [hw]
  have e3 : circleAngularForm x.1 (fun i ↦ (D (![w] i)).1) = 0 :=
    (circleAngularForm x.1).map_coord_zero 0 (by
      -- the zeros of `TangentSpace (𝓡 1) x.1` and `EuclideanSpace ℝ (Fin 1)` agree by unfolding
      simp [hw]; rfl)
  rw [e1, e2, e3, zero_mul, sub_zero] at h2
  exact mul_ne_zero ha hb h2

/-- The **torus** `Circle × Circle` as a closed connected oriented surface: charted by
`TauCeti.torusChartedSpace`, and oriented by its area form `pr₁^* dθ ∧ pr₂^* dθ`. -/
@[expose]
def ClosedConnectedOrientedSurface.torus : ClosedConnectedOrientedSurface where
  carrier := Circle × Circle
  o := Manifold.Orientation.ofTopForm finrank_euclideanSpace_fin torusAreaForm
    (isSmoothForm_torusAreaForm.of_le zero_le) torusAreaForm_ne_zero

namespace ClosedConnectedOrientedSurface

/-- The orientation of the torus is the one on which its area form `pr₁^* dθ ∧ pr₂^* dθ` is
positive. -/
@[simp]
theorem torus_o :
    torus.o = Manifold.Orientation.ofTopForm finrank_euclideanSpace_fin torusAreaForm
      (isSmoothForm_torusAreaForm.of_le zero_le) torusAreaForm_ne_zero :=
  (rfl)

/-- The first projection of the torus onto the circle is `C^n`. -/
theorem contMDiff_fst_torus {n : WithTop ℕ∞} : ContMDiff (M := torus) (𝓡 2) (𝓡 1) n Prod.fst :=
  contMDiff_fst_torusChartedSpace

/-- The second projection of the torus onto the circle is `C^n`. -/
theorem contMDiff_snd_torus {n : WithTop ℕ∞} : ContMDiff (M := torus) (𝓡 2) (𝓡 1) n Prod.snd :=
  contMDiff_snd_torusChartedSpace

attribute [local instance] finrank_real_complex_fact' in
/-- The pair `w ↦ (w₁, w₂) ∈ ℂ × ℂ` of the coordinates of a point of the torus is `C^n`. -/
theorem contMDiff_coe_prod_torus {n : WithTop ℕ∞} :
    ContMDiff (M := torus) (𝓡 2) 𝓘(ℝ, ℂ × ℂ) n fun w : Circle × Circle ↦ ((w.1 : ℂ), (w.2 : ℂ)) :=
  ((contMDiff_coe_sphere (m := n)).comp contMDiff_fst_torus).prodMk_space
    ((contMDiff_coe_sphere (m := n)).comp contMDiff_snd_torus)

/-- The power map `w ↦ w ^ n` of `Circle × Circle`, with values in the surface `torus`.

The fibres of a bundle associated with the covering `isQuotientCoveringMap_npowTorus n` mention
this constant, whose type is `Circle × Circle → torus` at every transparency. The power of
`Circle × Circle` itself has type `torus` only once `torus` is unfolded, and inside a fibre it
stops `simp` and `dsimp` from rewriting. Its value is `npowTorus_apply`. -/
def npowTorus (n : ℕ) (w : Circle × Circle) : torus :=
  HPow.hPow (γ := torus) w n

/-- The value of `npowTorus n` at `w` is the power `w ^ n` of `Circle × Circle`.

It is not a `simp` lemma: rewriting with it brings back the power of `Circle × Circle` as a term
of type `torus`, which `npowTorus` exists to hide. -/
theorem npowTorus_apply (n : ℕ) (w : Circle × Circle) :
    npowTorus n w = HPow.hPow (γ := torus) w n :=
  (rfl)

/-- The first coordinate of `npowTorus n w` is the power `w.1 ^ n` of the first coordinate of
`w`. -/
@[simp]
theorem npowTorus_fst (n : ℕ) (w : Circle × Circle) : (npowTorus n w).1 = w.1 ^ n :=
  Prod.pow_fst w n

/-- The second coordinate of `npowTorus n w` is the power `w.2 ^ n` of the second coordinate of
`w`. -/
@[simp]
theorem npowTorus_snd (n : ℕ) (w : Circle × Circle) : (npowTorus n w).2 = w.2 ^ n :=
  Prod.pow_snd w n

/-- The power map `npowTorus n`, `w ↦ w ^ n`, of `Circle × Circle`, charted as the torus, to the
torus is a `C^m` local diffeomorphism for `n ≠ 0`. -/
theorem isLocalDiffeomorph_npowTorus {m : ℕ∞ω} {n : ℕ} (hn : n ≠ 0) :
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) m (npowTorus n) := by
  -- In the product charts it is the product of the power maps of the two circles.
  let D := torusProdDiffeomorph m
  have hprod := (Circle.isLocalDiffeomorph_npow (m := m) hn).prodMap
    (Circle.isLocalDiffeomorph_npow hn)
  have heq : npowTorus n = D.symm ∘ Prod.map (· ^ n) (· ^ n) ∘ D := by
    have h₁ :=
      coe_prodEuclideanDiffeomorph (𝕜 := ℝ) (n := 1) (m := 1) (M := Circle) (N := Circle) m
    have h₂ :=
      coe_prodEuclideanDiffeomorph_symm (𝕜 := ℝ) (n := 1) (m := 1) (M := Circle) (N := Circle) m
    funext w
    simp only [D, Function.comp_apply, h₁, h₂, id, Prod.map]
    exact Prod.ext (npowTorus_fst n w) (npowTorus_snd n w)
  rw [heq]
  exact fun x ↦ ((D.isLocalDiffeomorph x).comp (hg := hprod _)).comp
    (hg := D.symm.isLocalDiffeomorph _)

/-- The power map `npowTorus n`, `w ↦ w ^ n`, of `Circle × Circle` onto the surface `torus`, for
`n ≠ 0`, is a quotient covering map for its kernel.

The map has type `Circle × Circle → torus`: with codomain `Circle × Circle`, instance search on
the fibres of a bundle associated with a specialization, such as
`isQuotientCoveringMap_npowTorus 2`, fails to unify the map. -/
theorem isQuotientCoveringMap_npowTorus (n : ℕ) [NeZero n] :
    IsQuotientCoveringMap (X := torus) (npowTorus n)
      (powMonoidHom (α := Circle × Circle) n).ker := by
  rw [funext (npowTorus_apply n)]
  exact Circle.isQuotientCoveringMap_prod_npow n

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}

/-- A pair of `C^n` maps `f g : M → Circle` is a `C^n` map `x ↦ (f x, g x)` into the torus. -/
theorem contMDiff_prodMk_torus {f g : M → Circle} (hf : ContMDiff I (𝓡 1) n f)
    (hg : ContMDiff I (𝓡 1) n g) :
    ContMDiff (M' := torus) I (𝓡 2) n (fun x ↦ (f x, g x)) :=
  contMDiff_prodMk_prodEuclideanChartedSpace
    (𝕜 := ℝ) (n := 1) (m := 1) (M := Circle) (N := Circle) hf hg

/-- **A map of degree ±1 onto the torus.** A closed connected oriented surface `S` of positive
genus has a smooth map `f : S → torus` of mapping degree `±1`, for the orientation of `S` and the
orientation of the torus by its area form. -/
theorem exists_contMDiff_torus_natAbs_degree_eq_one (S : ClosedConnectedOrientedSurface)
    (hg : 0 < surfaceGenus S) :
    ∃ f : S → torus, ContMDiff (𝓡 2) (𝓡 2) ∞ f ∧ (degree S.o torus.o f).natAbs = 1 := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1 := finrank_euclideanSpace_fin
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  -- Classes `α, β ∈ H¹(S; ℤ)` with `⟨α ⌣ β, [S]_ℤ⟩ = 1`, read as `u^* θ` and `v^* θ`.
  obtain ⟨α, β, hαβ⟩ := S.o.exists_singularCupPairing_intFundamentalClass_eq_one hn hg
  obtain ⟨u, rfl⟩ := ContMDiffMap.exists_singularCohomologyMap_angularClass_eq (I := 𝓡 2) α
  obtain ⟨v, rfl⟩ := ContMDiffMap.exists_singularCohomologyMap_angularClass_eq (I := 𝓡 2) β
  have hf := contMDiff_prodMk_torus (n := ∞) u.contMDiff v.contMDiff
  refine ⟨_, hf, ?_⟩
  let F : C(S, torus) := ⟨_, hf.continuous⟩
  -- `F^* (pr₁^* θ) = u^* θ` and `F^* (pr₂^* θ) = v^* θ`.
  have hcomp (g : C(torus, Circle)) (w : C(S, Circle)) (hw : ∀ x, g (u x, v x) = w x) :
      TopCat.singularCohomologyMap (TopCat.ofHom F) 1
          (TopCat.singularCohomologyMap (TopCat.ofHom g) 1 Circle.angularClass) =
        TopCat.singularCohomologyMap (TopCat.ofHom w) 1 Circle.angularClass := by
    rw [← TopCat.singularCohomologyMap_comp_apply, ← TopCat.ofHom_comp,
      show g.comp F = w from ContinuousMap.ext hw]
  have key : (TopCat.of S).singularCupPairing ℤ rfl
        ((S.o.toHomologicalOrientation hn).intFundamentalClass hn)
        (TopCat.singularCohomologyMap (TopCat.ofHom ⟨u, u.contMDiff.continuous⟩) 1
          Circle.angularClass)
        (TopCat.singularCohomologyMap (TopCat.ofHom ⟨v, v.contMDiff.continuous⟩) 1
          Circle.angularClass) =
      degree S.o torus.o F * (TopCat.of torus).singularCupPairing ℤ rfl
        ((torus.o.toHomologicalOrientation hn).intFundamentalClass hn)
        (TopCat.singularCohomologyMap (TopCat.ofHom ContinuousMap.fst) 1 Circle.angularClass)
        (TopCat.singularCohomologyMap (TopCat.ofHom ContinuousMap.snd) 1 Circle.angularClass) := by
    rw [← hcomp ContinuousMap.fst _ fun _ ↦ rfl, ← hcomp ContinuousMap.snd _ fun _ ↦ rfl,
      ← Manifold.Orientation.degree_toHomologicalOrientation_eq_degree hn S.o torus.o
        (hf.of_le (by simp)) F.continuous.isProperMap]
    exact (S.o.toHomologicalOrientation hn)
      |>.singularCupPairing_singularCohomologyMap_intFundamentalClass_eq_degree_mul hn
        (torus.o.toHomologicalOrientation hn) hn rfl F _ _
  rw [hαβ] at key
  exact Int.isUnit_iff_natAbs_eq.mp (.of_mul_eq_one _ key.symm)

end ClosedConnectedOrientedSurface

end SymplecticGeometry
