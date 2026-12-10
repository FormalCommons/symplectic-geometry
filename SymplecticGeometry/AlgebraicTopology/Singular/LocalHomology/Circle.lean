/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.AddCircle
public import TauCeti.AlgebraicTopology.Singular.Circle
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Topology.Circle.Loop
import SymplecticGeometry.AlgebraicTopology.Singular.Circle
import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.One
import TauCeti.AlgebraicTopology.Singular.LocalHomology.AddCircle
import TauCeti.Geometry.Manifold.Degree.Homological

/-!
# The fundamental class of the counterclockwise circle

The generator of `H₁(Circle; ℤ)` that `Circle.singularHomologyOneIso` picks is the fundamental
class of the circle for the homological orientation of the counterclockwise orientation
`TauCeti.circleOrientation`, on which the angular form `dθ` is positive
(`Circle.fundamentalClass_toHomologicalOrientation_circleOrientation`). There is no sign.

Consequently, a positively oriented parametrization `φ : Circle ≃ M` of a compact oriented
one-manifold, such as the one of
`TauCeti.exists_diffeomorph_circle_apply_one_eq_and_isOrientationPreservingAt`, carries the
generator to the fundamental class of `M`
(`Diffeomorph.map_singularHomologyOneIso_inv_eq_fundamentalClass`), and a loop
`t ↦ j (φ (exp (2πit)))`, for a map `j : M → X`, read as a map from the circle by
`Path.toCircle`, carries it to the push-forward of the fundamental class of `M` along `j`
(`Path.map_toCircle_singularHomologyOneIso_inv_eq_mapFundamentalClass`). The last form is the
one that `TauCeti.HomologicalOrientation.boundaryMaslovIndex_eq_sum` asks of its loops.

## Proof

The identification `AddCircle.diffeomorphCircle 1 : ℝ / ℤ ≃ Circle`, `[t] ↦ exp (2πit)`, carries
the positive orientation of `ℝ / ℤ` to `circleOrientation`
(`AddCircle.isOrientationPreservingAt_toCircle`), hence fundamental class to fundamental class
(`Diffeomorph.mapFundamentalClass_toHomologicalOrientation`). Tau Ceti computes the fundamental
class of `ℝ / ℤ` as minus the class of the circuit `t ↦ [t]`
(`AddCircle.fundamentalClass_toHomologicalOrientation_orientation`). The circuit is carried to the
loop `Circle.expLoop`, `t ↦ exp (2πit)`, whose class is minus the generator
(`Circle.ιHomology₁_simplex₁_expLoop`, read on `ℝ / ℤ` as
`AddCircle.ιHomology₁_circuitSimplex_comp_map_toCircle`). The two signs cancel.

## Main results

* `AddCircle.ιHomology₁_circuitSimplex_comp_map_toCircle`: the circuit `t ↦ [t]` of `ℝ / ℤ`,
  carried to the circle, has class minus the generator of `H₁(Circle; A)`.
* `Circle.fundamentalClass_toHomologicalOrientation_circleOrientation`: the generator of
  `H₁(Circle; ℤ)` is the fundamental class of `circleOrientation`.
* `Diffeomorph.map_singularHomologyOneIso_inv_eq_fundamentalClass`: an orientation-preserving
  diffeomorphism from the circle carries the generator to the fundamental class.
* `Path.map_toCircle_singularHomologyOneIso_inv_eq_mapFundamentalClass`: the same for a loop
  traced by such a diffeomorphism and pushed forward along a map.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3 (orientations
  and fundamental classes).
-/

public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Module
open scoped Manifold

namespace AddCircle

/-- The circuit `t ↦ [t]` of `ℝ / ℤ`, carried to the circle by `AddCircle.toCircle`, has class
`-(Circle.singularHomologyOneIso A).inv`: its image is the loop `Circle.expLoop`, whose class is
minus the generator. -/
theorem ιHomology₁_circuitSimplex_comp_map_toCircle (A : ModuleCat.{0} ℤ) :
    SSet.ιHomology₁ A _ (circuitSimplex 1) (δ_zero_circuitSimplex_eq_δ_one 1) ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj A).map
        (TopCat.ofHom ⟨toCircle, continuous_toCircle⟩) =
      -(Circle.singularHomologyOneIso A).inv := by
  refine (SSet.ιHomology₁_homologyMap _ _ _ _).trans ?_
  rw [← Circle.ιHomology₁_simplex₁_expLoop]
  congr 1
  rw [circuitSimplex_def, TopCat.toSSet_map_app_simplex₁]
  congr 1
  refine ContinuousMap.ext fun t ↦ ?_
  simp only [ContinuousMap.comp_apply, TopCat.hom_ofHom, ContinuousMap.coe_mk,
    Path.coe_toContinuousMap, zsmulLoop_zero_apply_eq_coe, toCircle_apply_mk,
    Circle.expLoop_apply]
  congr 1
  push_cast
  ring

end AddCircle

namespace Circle

/-- **The generator of `H₁(Circle)` is the fundamental class of the counterclockwise circle.** The
class `(Circle.singularHomologyOneIso _).inv 1` of `H₁(Circle; ℤ)` is the fundamental class of the
circle for the homological orientation of `TauCeti.circleOrientation`, the orientation on which
the angular form `dθ` is positive. -/
theorem fundamentalClass_toHomologicalOrientation_circleOrientation
    (hE : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 0 + 1) :
    (circleOrientation.toHomologicalOrientation hE).fundamentalClass hE =
      (singularHomologyOneIso (ModuleCat.of ℤ (ULift.{0} ℤ))).inv.hom (ULift.up 1) := by
  -- The circuit `t ↦ [t]` of `ℝ / ℤ`, carried to the circle, is minus the generator.
  have key := AddCircle.ιHomology₁_circuitSimplex_comp_map_toCircle (ModuleCat.of ℤ (ULift.{0} ℤ))
  have hφ : (AddCircle.diffeomorphCircle 1 1).toHomeomorph.toContinuousMap =
      ⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩ :=
    ContinuousMap.ext fun x ↦ by
      rw [Homeomorph.coe_toContinuousMap, Diffeomorph.coe_toHomeomorph,
        AddCircle.coe_diffeomorphCircle, ContinuousMap.coe_mk]
  rw [← hφ] at key
  rw [← Diffeomorph.mapFundamentalClass_toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1) hE
    (AddCircle.orientation 1) circleOrientation (AddCircle.diffeomorphCircle 1 1) one_ne_zero
    (fun x ↦ by simpa using AddCircle.isOrientationPreservingAt_toCircle 1 x),
    HomologicalOrientation.mapFundamentalClass_def,
    AddCircle.fundamentalClass_toHomologicalOrientation_orientation]
  have := congr(($key).hom (ULift.up (1 : ℤ)))
  -- `erw`: the fundamental class of `ℝ / ℤ` lives in `SSet.homology`, and the map it is applied
  -- to is stated on `singularHomologyFunctor`, in degree `0 + 1` against `1`; the two agree
  -- only after unfolding.
  erw [map_neg, this]
  exact neg_neg _

end Circle

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [ChartedSpace E M] [IsManifold I 1 M]
  [CompactSpace M] [PreconnectedSpace M]
  (hE : finrank ℝ E = 0 + 1) {o : Manifold.Orientation I M (Fin 1)}

/-- **A positive parametrization by the circle carries the generator to the fundamental class.**
Let `M` be a compact preconnected oriented one-manifold and `φ : Circle ≃ M` a diffeomorphism that
preserves orientation from `TauCeti.circleOrientation` to `o` at every point. Then `φ` carries the
generator `(Circle.singularHomologyOneIso _).inv 1` of `H₁(Circle; ℤ)` to the fundamental class
of `M` for the homological orientation of `o`. -/
theorem Diffeomorph.map_singularHomologyOneIso_inv_eq_fundamentalClass {k : WithTop ℕ∞}
    (φ : Circle ≃ₘ^k⟮𝓡 1, I⟯ M) (hk : k ≠ 0)
    (hφ : ∀ z, Manifold.Orientation.IsOrientationPreservingAt circleOrientation o φ z) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom φ.toHomeomorph.toContinuousMap)).hom
        ((Circle.singularHomologyOneIso (ModuleCat.of ℤ (ULift.{0} ℤ))).inv.hom (ULift.up 1)) =
      (o.toHomologicalOrientation hE).fundamentalClass hE := by
  have hS : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 0 + 1 := by simp
  rw [← φ.mapFundamentalClass_toHomologicalOrientation hS hE circleOrientation o hk hφ,
    HomologicalOrientation.mapFundamentalClass_def,
    Circle.fundamentalClass_toHomologicalOrientation_circleOrientation]

/-- **The class of a positively traversed loop.** Let `M` be a compact preconnected oriented
one-manifold, `φ : Circle ≃ M` a diffeomorphism that preserves orientation from
`TauCeti.circleOrientation` to `o` at every point, and `j : M → X` continuous. If the loop `γ`
of `X` is `t ↦ j (φ (exp (2πit)))`, then `γ`, read as a map from the circle by `Path.toCircle`,
carries the generator `(Circle.singularHomologyOneIso _).inv 1` of `H₁(Circle; ℤ)` to the
push-forward along `j` of the fundamental class of `M` for the homological orientation of `o`. -/
theorem Path.map_toCircle_singularHomologyOneIso_inv_eq_mapFundamentalClass {k : WithTop ℕ∞}
    (φ : Circle ≃ₘ^k⟮𝓡 1, I⟯ M) (hk : k ≠ 0)
    (hφ : ∀ z, Manifold.Orientation.IsOrientationPreservingAt circleOrientation o φ z)
    {X : Type} [TopologicalSpace X] (j : C(M, X)) {x : X} (γ : Path x x)
    (hγ : ∀ t, γ t = j (φ (Circle.exp (2 * Real.pi * t)))) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom γ.toCircle)).hom
        ((Circle.singularHomologyOneIso (ModuleCat.of ℤ (ULift.{0} ℤ))).inv.hom (ULift.up 1)) =
      (o.toHomologicalOrientation hE).mapFundamentalClass hE j := by
  have hγφ : γ.toCircle = j.comp φ.toHomeomorph.toContinuousMap :=
    ContinuousMap.ext_unitToCircle fun t ↦ by
      rw [Path.toCircle_unitToCircle, hγ, ContinuousMap.comp_apply, unitToCircle_apply,
        Homeomorph.coe_toContinuousMap, Diffeomorph.coe_toHomeomorph]
  rw [HomologicalOrientation.mapFundamentalClass_def,
    ← φ.map_singularHomologyOneIso_inv_eq_fundamentalClass hE hk hφ, hγφ, TopCat.ofHom_comp,
    Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
