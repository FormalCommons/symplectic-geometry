/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Orientation
public import TauCeti.AlgebraicTopology.Singular.Cubical.Triangulation.CoordinateClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Cube
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import SymplecticGeometry.Topology.Homotopy.CubeToSphere
import SymplecticGeometry.AlgebraicTopology.Singular.Cubical.Triangulation
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coefficients
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace

/-!
# The triangulated square in the local homology of `ℂ`

This file defines the map of pairs `SymplecticGeometry.squareToComplZero` from `(I², ∂I²)` to
`(ℂ, ℂ ∖ {0})`, `y ↦ (2 y₀ - 1) + (2 y₁ - 1) i`: Tau Ceti's affine map
`TauCeti.cubeBoundaryPairToComplZero 2` of the square onto `[-1, 1]²`, followed by the reading
`x ↦ x₀ + x₁ i` of the Euclidean plane as `ℂ` (`TauCeti.euclideanULiftComplexEquiv`). It computes
the image under this map of the coordinate cube class `TauCeti.coordinateCubeClass k 1`, the class
of the positive ordered triangulation `TauCeti.SingularCube.orderedChain` of the identity square:
it is the **negative** of the generator of `H₂(ℂ, ℂ ∖ {0}; k)` selected by `Complex.orientation`.

The map preserves orientation, so classically the image would be `+` the generator. The minus
sign is Tau Ceti's orientation convention: in the plane, the local orientation it selects is minus
the class of the positively oriented standard simplex
(`TopPair.relClass_fullSimplex_eq_neg_euclideanSpace`; `ERRATA.md`, *Real first Chern classes are
Chern–Weil de Rham classes*). In the proof it shows up as the factor `(-1) ^ 3` between the
coordinate cube class of `I²` and the selected generator of `H₂(I², ∂I²; k)`
(`TauCeti.singularHomologyCubeBoundaryPairIso_inv_apply_one`); the affine map carries that
generator to the standard generator of the Euclidean plane
(`singularHomologyCubeBoundaryPairIso_inv_comp_singularHomologyMap_cubeBoundaryPairToComplZero`),
which is the generator of `Complex.orientation` read in `ℂ`
(`TauCeti.localHomologyIso_complexOrientation_inv`). The pointwise description of the map follows
the private lemma `ofSubsetMap_squareAffine` of Tau Ceti's
`TauCeti.Geometry.Manifold.Instances.OnePoint.FundamentalClass`, and the change of coefficients
from `ULift ℤ` to `ℤ` follows the private lemma
`uliftIntSingularHomologyIso_hom_complexHomologicalOrientation_zero` of the same file.

At a point `p` of the open unit square `SymplecticGeometry.openSquare`, the singular square
`SymplecticGeometry.complexUnitSquare`, `(s, t) ↦ s + t i`, sends the boundary of `I²` into
`ℂ ∖ {p}`, and the class of its positive ordered triangulation in `H₂(ℂ, ℂ ∖ {p})` is again the
**negative** of the local orientation `TauCeti.complexHomologicalOrientation ℂ p`
(`SymplecticGeometry.homologyπ_orderedCycleOfCube_complexUnitSquare`). The square is the image of
the identity square under the map of pairs it defines
(`TauCeti.singularHomologyMap_cubeBoundaryPairHom_coordinateCubeClass`). On the cube pair this map
is joined to `squareToComplZero` followed by the affine map `z ↦ z / 2 + p` by the straight-line
homotopy, which misses `p` on the boundary of the square; this follows the proofs of Tau Ceti's
`TauCeti.singularHomologyMap_cubeBoundaryPairToComplZero` and of the private lemma
`singularHomologyMap_cubeBoundaryPairToComplZero_eq_cubeCentredMap` of
`TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical.Cube`. The affine map is a holomorphic
diffeomorphism, so it carries the local orientation at `0` to the one at `p`
(`TauCeti.comap_complexHomologicalOrientation`).

## Main definitions

* `SymplecticGeometry.squareToComplZero`: the map of pairs `y ↦ (2 y₀ - 1) + (2 y₁ - 1) i` from
  `(I², ∂I²)` to `(ℂ, ℂ ∖ {0})`.
* `SymplecticGeometry.complexUnitSquare`: the singular square `(s, t) ↦ s + t i` of `ℂ`.

## Main results

* `SymplecticGeometry.squareToComplZero_fst_apply`: its value at a point of the square.
* `SymplecticGeometry.singularHomologyMap_squareToComplZero_coordinateCubeClass`: over any ring
  `k`, it carries the coordinate cube class to minus the generator of `H₂(ℂ, ℂ ∖ {0}; k)`
  selected by `Complex.orientation`.
* `SymplecticGeometry.singularHomologyMap_squareToComplZero_coordinateCubeClass_int`: with integer
  coefficients, the image is minus the local orientation
  `Complex.orientation.localOrientation`, read with coefficients `ℤ`; this is the local
  orientation `TauCeti.complexHomologicalOrientation ℂ 0` of `ℂ` as a complex manifold
  (`TauCeti.complexHomologicalOrientation_complex_zero`).
* `SymplecticGeometry.homologyπ_orderedCycleOfCube_complexUnitSquare`: at a point `p` of the open
  unit square, the class of the triangulated square `(s, t) ↦ s + t i` in `H₂(ℂ, ℂ ∖ {p}; ℤ)` is
  minus the local orientation `TauCeti.complexHomologicalOrientation ℂ p`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3: local orientations of
  a manifold.
-/

public section

noncomputable section

open CategoryTheory TauCeti

namespace SymplecticGeometry

/-- The map of pairs `(I², ∂I²) ⟶ (ℂ, ℂ ∖ {0})`, `y ↦ (2 y₀ - 1) + (2 y₁ - 1) i`
(`SymplecticGeometry.squareToComplZero_fst_apply`): the affine map
`TauCeti.cubeBoundaryPairToComplZero 2` of the square onto `[-1, 1]²`, read in `ℂ` through
`x ↦ x₀ + x₁ i`. -/
def squareToComplZero : cubeBoundaryPair.{0} 2 ⟶ TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ)) :=
  cubeBoundaryPairToComplZero.{0} 2 ≫ euclideanULiftComplexEquiv.{0}.complZeroPairIso.hom

theorem squareToComplZero_def :
    squareToComplZero =
      cubeBoundaryPairToComplZero.{0} 2 ≫ euclideanULiftComplexEquiv.{0}.complZeroPairIso.hom :=
  (rfl)

/-- `SymplecticGeometry.squareToComplZero` sends `y` to `(2 y₀ - 1) + (2 y₁ - 1) i`. -/
theorem squareToComplZero_fst_apply (y : (cubeBoundaryPair.{0} 2).fst) :
    (TopPair.Hom.fst squareToComplZero y : ℂ) =
      ((2 * (y.down 0 : ℝ) - 1 : ℝ) : ℂ) + ((2 * (y.down 1 : ℝ) - 1 : ℝ) : ℂ) * Complex.I := by
  simp only [squareToComplZero_def, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  -- The point of `[-1, 1]²` is typed in the ambient space of the pair, which is the Euclidean
  -- plane only after unfolding `TopPair.ofSubset`; `rw` does not match through this unfolding.
  erw [ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply, euclideanULiftComplexEquiv_apply,
    cubeBoundaryPairToComplZero_fst_apply_ofLp, cubeBoundaryPairToComplZero_fst_apply_ofLp]

/-- **The triangulated square at the centre is minus the complex orientation.** Over any ring `k`,
the map of pairs `y ↦ (2 y₀ - 1) + (2 y₁ - 1) i` from `(I², ∂I²)` to `(ℂ, ℂ ∖ {0})` carries the
coordinate cube class `TauCeti.coordinateCubeClass k 1`, the class of the positive ordered
triangulation of the identity square, to the negative of the generator of `H₂(ℂ, ℂ ∖ {0}; k)`
selected by `Complex.orientation`. The map preserves orientation; the minus sign is Tau Ceti's
orientation convention, under which the local orientation of the plane is minus the class of the
positively oriented standard simplex (`TopPair.relClass_fullSimplex_eq_neg_euclideanSpace`; see
`ERRATA.md`, *Real first Chern classes are Chern–Weil de Rham classes*). -/
theorem singularHomologyMap_squareToComplZero_coordinateCubeClass (k : Type) [Ring k] :
    TopPair.singularHomologyMap squareToComplZero (ModuleCat.of k k) 2 (coordinateCubeClass k 1) =
      -(Complex.orientation.localHomologyIso (ModuleCat.of k k) Complex.finrank_real_complex).inv
        (1 : k) := by
  -- The selected generator of `H₂(I², ∂I²; k)` is `(-1) ^ 3` times the coordinate cube class.
  have hgen := singularHomologyCubeBoundaryPairIso_inv_apply_one k 1
  norm_num at hgen
  rw [localHomologyIso_complexOrientation_inv,
    ← singularHomologyCubeBoundaryPairIso_inv_comp_singularHomologyMap_cubeBoundaryPairToComplZero,
    Category.assoc, ← TopPair.singularHomologyMap_comp, ← squareToComplZero_def,
    ConcreteCategory.comp_apply, hgen, map_neg, neg_neg]

/-- **The triangulated square at the centre, with integer coefficients.** The map of pairs
`y ↦ (2 y₀ - 1) + (2 y₁ - 1) i` from `(I², ∂I²)` to `(ℂ, ℂ ∖ {0})` carries the integral
coordinate cube class `TauCeti.coordinateCubeClass ℤ 1` to the negative of the local orientation
of `ℂ` at `0` selected by `Complex.orientation`, read with coefficients `ℤ`. By
`TauCeti.complexHomologicalOrientation_complex_zero`, that local orientation is the one of `ℂ` as
a complex manifold. -/
theorem singularHomologyMap_squareToComplZero_coordinateCubeClass_int :
    TopPair.singularHomologyMap squareToComplZero (ModuleCat.of ℤ ℤ) 2 (coordinateCubeClass ℤ 1) =
      (TopPair.uliftIntSingularHomologyIso _ 2).hom
        (-(Complex.orientation.localOrientation Complex.finrank_real_complex).val) := by
  rw [singularHomologyMap_squareToComplZero_coordinateCubeClass, map_neg,
    ← Orientation.localHomologyIso_inv_one, TopPair.uliftIntSingularHomologyIso_hom,
    ← ConcreteCategory.comp_apply, Orientation.localHomologyIso_inv_coefficient_naturality,
    ConcreteCategory.comp_apply, uliftIntIso_hom_apply, ULift.one_down]


/-! ### The square `(s, t) ↦ s + t i` at an interior point -/

open Set
open scoped unitInterval Topology Manifold ContDiff

/-- The singular square `(s, t) ↦ s + t i` of `ℂ`, which reads `I × I` as the unit square of `ℂ`
with the first coordinate as the real part. -/
def complexUnitSquare : SingularCube (TopCat.of ℂ) 2 :=
  ⟨fun v ↦ ((v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I, by fun_prop⟩

theorem complexUnitSquare_apply (v : I^(Fin 2)) :
    complexUnitSquare v = ((v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I :=
  (rfl)

/-- The square `(s, t) ↦ s + t i` sends the boundary of `I²` off every point of the open unit
square of `ℂ`. -/
theorem complexUnitSquare_ne_of_mem_boundary {p : ℂ} (hp : p ∈ openSquare) {v : I^(Fin 2)}
    (hv : v ∈ Cube.boundary (Fin 2)) : complexUnitSquare v ≠ p := by
  intro h
  rw [mem_openSquare_iff] at hp
  rw [complexUnitSquare_apply] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.mul_im] at hre him
  obtain ⟨i, hi | hi⟩ := hv <;> fin_cases i <;> simp_all

/-- For `p` in the open unit square, the square `(s, t) ↦ s + t i` is a singular cube of the pair
`(ℂ, ℂ ∖ {p})`: it sends the boundary of `I²` into `ℂ ∖ {p}`. -/
theorem mapsTo_complexUnitSquare_boundary {p : ℂ} (hp : p ∈ openSquare) :
    MapsTo complexUnitSquare (Cube.boundary (Fin 2))
      (range (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of ℂ))).map) := by
  rw [TopPair.range_ofSubset_map]
  exact fun v hv ↦ complexUnitSquare_ne_of_mem_boundary hp hv

/-- The affine diffeomorphism `z ↦ z / 2 + p` of `ℂ`, which takes the square `[-1, 1]²` to the
square of side `1` centred at `p`. -/
private def halfAdd (p : ℂ) : ℂ ≃ₘ^1⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ ℂ :=
  Diffeomorph.smulAdd 1 (1 / 2 : ℂ) p (by norm_num)

private theorem halfAdd_apply (p z : ℂ) : halfAdd p z = z / 2 + p := by
  rw [halfAdd, Diffeomorph.smulAdd_apply, smul_eq_mul]
  ring

private theorem mapsTo_halfAdd (p : ℂ) :
    MapsTo (TopCat.ofHom (halfAdd p).toHomeomorph.toContinuousMap : TopCat.of ℂ ⟶ TopCat.of ℂ)
      ({0}ᶜ : Set ℂ) ({p}ᶜ : Set ℂ) := by
  intro z hz h
  apply hz
  have : z / 2 + p = p := (halfAdd_apply p z).symm.trans h
  simpa using this

/-- The map of pairs `z ↦ z / 2 + p` from `(ℂ, ℂ ∖ {0})` to `(ℂ, ℂ ∖ {p})` carries the local
orientation of `ℂ` at `0` to the one at `p`: it is a holomorphic diffeomorphism. -/
private theorem singularHomologyMap_halfAdd_complexHomologicalOrientation (p : ℂ) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap _ (mapsTo_halfAdd p))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 (complexHomologicalOrientation ℂ 0).val =
      (complexHomologicalOrientation ℂ p).val := by
  have hj := (halfAdd p).toHomeomorph.isOpenEmbedding
  have h := congrArg Subtype.val (HomologicalOrientation.localOrientationEquiv_comap_apply
    (complexHomologicalOrientation ℂ) hj 0)
  rw [comap_complexHomologicalOrientation hj (halfAdd p).isLocalDiffeomorph,
    Topology.IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom,
    localHomologyMap_def] at h
  -- `h` is stated at the image `halfAdd p 0` of the origin, which is `p` only propositionally;
  -- generalize that point.
  have key : ∀ (z : ℂ) (_ : (halfAdd p).toHomeomorph 0 = z)
      (hm : MapsTo (TopCat.ofHom (halfAdd p).toHomeomorph.toContinuousMap :
        TopCat.of ℂ ⟶ TopCat.of ℂ) ({0}ᶜ : Set ℂ) ({z}ᶜ : Set ℂ)),
      TopPair.singularHomologyMap (TopPair.ofSubsetMap _ hm)
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 (complexHomologicalOrientation ℂ 0).val =
      (complexHomologicalOrientation ℂ z).val := by
    rintro z rfl _
    exact h
  exact key p (by simp [halfAdd_apply]) (mapsTo_halfAdd p)

/-- On the cube pair, the square `y ↦ y₀ + y₁ i`, read in `(ℂ, ℂ ∖ {p})`, and the composite of
`squareToComplZero` with `z ↦ z / 2 + p` induce the same map on relative homology: the
straight-line homotopy between them takes the value `y₀ + y₁ i + τ (p - (1 + i) / 2)` at time `τ`,
which is `p` only if `y₀ + y₁ i` lies on the segment from `p` to the centre `(1 + i) / 2`, inside
the open square; so it misses `p` on the boundary of the square. -/
private theorem singularHomologyMap_cubeBoundaryPairHom_complexUnitSquare {p : ℂ}
    (hp : p ∈ openSquare) (k : Type) [Ring k] :
    TopPair.singularHomologyMap (cubeBoundaryPairHom (P := TopPair.ofSubset
        ({p}ᶜ : Set (TopCat.of ℂ))) (m := 2) complexUnitSquare
        (mapsTo_complexUnitSquare_boundary hp)) (ModuleCat.of k k) 2 =
      TopPair.singularHomologyMap (squareToComplZero ≫ TopPair.ofSubsetMap _ (mapsTo_halfAdd p))
        (ModuleCat.of k k) 2 := by
  set g := cubeBoundaryPairHom (P := TopPair.ofSubset ({p}ᶜ : Set (TopCat.of ℂ))) (m := 2)
    complexUnitSquare (mapsTo_complexUnitSquare_boundary hp)
  set φ := squareToComplZero ≫ TopPair.ofSubsetMap _ (mapsTo_halfAdd p)
  let f₀ : C(ULift.{0} (I^(Fin 2)), ℂ) := (TopPair.Hom.fst g).hom
  let f₁ : C(ULift.{0} (I^(Fin 2)), ℂ) := (TopPair.Hom.fst φ).hom
  have hf₀ : MapsTo (TopCat.ofHom f₀) (ULift.down ⁻¹' Cube.boundary (Fin 2)) {p}ᶜ :=
    fun y hy ↦ TopPair.mapsTo_range_map_of_hom g (by rwa [TopPair.range_ofSubset_map])
  have hf₁ : MapsTo (TopCat.ofHom f₁) (ULift.down ⁻¹' Cube.boundary (Fin 2)) {p}ᶜ :=
    fun y hy ↦ TopPair.mapsTo_range_map_of_hom φ (by rwa [TopPair.range_ofSubset_map])
  have hg : g = TopPair.ofSubsetMap (TopCat.ofHom f₀) hf₀ :=
    TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _).symm
  have hφ : φ = TopPair.ofSubsetMap (TopCat.ofHom f₁) hf₁ :=
    TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _).symm
  rw [hg, hφ]
  refine (TopPair.ofSubsetHomotopy (ContinuousMap.Homotopy.affine f₀ f₁)
    ?_).congr_singularHomologyMap _ _
  intro τ y hy h0
  have h0' : AffineMap.lineMap (f₀ y) (f₁ y) (τ : ℝ) = p :=
    (ContinuousMap.Homotopy.affine_apply _ _ (τ, y)).symm.trans (mem_singleton_iff.1 h0)
  have e₀ : f₀ y = complexUnitSquare y.down := cubeBoundaryPairHom_fst_apply _ _ y
  have e₁ : f₁ y = (((2 * (y.down 0 : ℝ) - 1 : ℝ) : ℂ) +
      ((2 * (y.down 1 : ℝ) - 1 : ℝ) : ℂ) * Complex.I) / 2 + p := by
    rw [← squareToComplZero_fst_apply]
    simp only [f₁, φ, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
    -- The point is typed in the ambient space of the pair `(ℂ, ℂ ∖ {0})`, which is `ℂ` only after
    -- unfolding `TopPair.ofSubset`; `rw` does not match through this unfolding.
    erw [TopPair.ofSubsetMap_fst_apply]
    exact halfAdd_apply _ _
  rw [e₀, e₁, complexUnitSquare_apply, AffineMap.lineMap_apply_module] at h0'
  rw [mem_openSquare_iff] at hp
  have hre := congrArg Complex.re h0'
  have him := congrArg Complex.im h0'
  simp only [Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.div_re, Complex.I_re, Complex.I_im, Complex.add_im,
    Complex.mul_im, Complex.div_im] at hre him
  have hτ := unitInterval.nonneg τ
  have hτ' := unitInterval.le_one τ
  obtain ⟨i, hi | hi⟩ := hy <;> fin_cases i <;> simp_all <;> nlinarith

/-- **The square `(s, t) ↦ s + t i` at an interior point is minus the complex orientation.** Let
`p` lie in the open unit square of `ℂ`. The positive ordered triangulation of the singular square
`(s, t) ↦ s + t i` is a relative cycle of `(ℂ, ℂ ∖ {p})`, and its class with integer coefficients
is the negative of the local orientation of `ℂ` at `p` given by its complex structure,
`TauCeti.complexHomologicalOrientation ℂ p`, read with coefficients `ℤ`. The square preserves
orientation; the minus sign is Tau Ceti's orientation convention, as in
`SymplecticGeometry.singularHomologyMap_squareToComplZero_coordinateCubeClass`. -/
theorem homologyπ_orderedCycleOfCube_complexUnitSquare {p : ℂ} (hp : p ∈ openSquare) :
    ((TopPair.ofSubset ({p}ᶜ : Set (TopCat.of ℂ))).singularChainComplex
        (ModuleCat.of ℤ ℤ)).homologyπ 2
        (TopPair.orderedCycleOfCube ℤ complexUnitSquare (mapsTo_complexUnitSquare_boundary hp)) =
      (TopPair.uliftIntSingularHomologyIso _ 2).hom
        (-(complexHomologicalOrientation ℂ p).val) := by
  rw [← singularHomologyMap_cubeBoundaryPairHom_coordinateCubeClass,
    singularHomologyMap_cubeBoundaryPairHom_complexUnitSquare hp ℤ,
    TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply,
    singularHomologyMap_squareToComplZero_coordinateCubeClass_int,
    ← complexHomologicalOrientation_complex_zero, ← ConcreteCategory.comp_apply,
    ← TopPair.singularHomologyMap_comp_uliftIntSingularHomologyIso_hom,
    ConcreteCategory.comp_apply, map_neg,
    singularHomologyMap_halfAdd_complexHomologicalOrientation]

end SymplecticGeometry

end
