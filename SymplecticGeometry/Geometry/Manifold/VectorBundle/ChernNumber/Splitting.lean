/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ChernNumber.Basic
public import TauCeti.Analysis.Complex.NormalizedDeterminant
public import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
public import SymplecticGeometry.Geometry.Manifold.RegularValue.SublevelBoundaryDegree
public import SymplecticGeometry.Topology.Algebra.SymplecticGroup
public import SymplecticGeometry.Analysis.Matrix.SymplecticGroup.FundamentalGroup
public import TauCeti.Topology.Algebra.Group.Basic
public import SymplecticGeometry.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Topology.Circle.Loop
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Orientation
public import SymplecticGeometry.Geometry.Manifold.RegularValue.SublevelBoundary
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.Orientation
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Circle
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
import SymplecticGeometry.Analysis.Matrix.SymplecticGroup.Maslov
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.ArgumentPrinciple
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Symplectic.ComplexStructure.UnitaryFrame
import SymplecticGeometry.Topology.VectorBundle.DetBundle.Frame
import SymplecticGeometry.Geometry.Manifold.RegularValue.SublevelInterior
import TauCeti.Geometry.Manifold.ModelTransport.Finrank
import TauCeti.Geometry.Manifold.Boundary.Interior

/-!
# The first Chern number through a splitting of the surface

We work in the setting of the boundary degree
(`TauCeti.HomologicalOrientation.boundaryDegree`): `X` is a compact Hausdorff space, `ι : M → X`
is an open embedding of a surface oriented by `o`, and the complement `∂X = X ∖ ι(M)` is the image
of a collared map.

The *boundary Maslov index* of a continuous map `Ψ : ∂X → Sp(2n)` is the boundary degree of
`ρ ∘ Ψ`, where `ρ = TauCeti.GLSymplectic.maslovPhase` is the complex determinant of the unitary
polar factor. When the components of `∂X` are parametrized by loops that represent the boundary
class, it adds up the Maslov indices of `Ψ` along these loops. It is additive under
pointwise products, although `ρ` is not multiplicative on `Sp(2n)`, because `ρ(A B)` and
`ρ(A) ρ(B)` are homotopic as functions of `(A, B)`
(`TauCeti.GLSymplectic.maslovPhase_mul_homotopic`). It vanishes on maps that extend continuously
over `X`, since the boundary class vanishes in the homology of `X`.

A compact surface `S` with boundary, modelled on the half-plane `EuclideanHalfSpace 2`, is a case
of this setting: `X = S`, `M` is Tau Ceti's charted interior `(𝓡∂ 2).interior S` over `ℝ²`,
`ι` is its inclusion, an open embedding
(`ModelWithCorners.isOpen_interior_of_finiteDimensional`) whose range is the complement of the
boundary (`ModelWithCorners.range_subtypeVal_interior`), the collared map is the
inclusion of the boundary (`TauCeti.isCollared_subtypeVal_boundary_of_compactSpace`), and the
homological orientation comes from a smooth orientation of the interior
(`TauCeti.Manifold.Orientation.toHomologicalOrientation`). In this case the boundary Maslov
index is defined for maps on the boundary `(𝓡∂ 2).boundary S` itself.

When the orientation of the interior is the restriction of an orientation `o` of all of `S`,
loops that run once around the components of `∂S` in the direction of the boundary orientation
represent the boundary class, so the boundary Maslov index adds up the Maslov indices along them
(`TauCeti.Manifold.Orientation.boundaryMaslovIndex_restrict_eq_sum`). On a surface the boundary
class `∂[S, ∂S]` is the fundamental class of the smooth boundary orientation
(`TauCeti.Manifold.Orientation.boundaryClass_eq_mapFundamentalClass_of_surface`). Cut into the
ranges of the loops
(`TauCeti.HomologicalOrientation.fundamentalClass_eq_sum_mapFundamentalClass_comap`),
it is the sum of the images of the fundamental classes of the circles, oriented by pulling back
the boundary orientation; that pull-back is `circleOrientation`
(`TauCeti.Manifold.Orientation.comap_toHomologicalOrientation`), whose fundamental class is the
generator of `H₁(Circle; ℤ)`
(`Circle.fundamentalClass_toHomologicalOrientation_circleOrientation`). So the loops satisfy the
hypothesis of `TauCeti.HomologicalOrientation.boundaryMaslovIndex_eq_sum`.

A smooth `g : M → ℝ` with regular value `0` on a closed oriented surface `M` gives an instance of
this setting: `X = Σ₁ = {g ≤ 0}`, with interior `{g < 0}`
(`TauCeti.range_inclusion_eq_compl_range_levelInclusion`) and collared boundary the level set
`g⁻¹(0)` (`TauCeti.isCollared_levelInclusion_of_compactSpace`). When the orientation of `M` is
smooth, the boundary Maslov index there is also that of `{g ≤ 0}` as a smooth surface with
boundary, with Tau Ceti's atlas `TauCeti.scalarRegularSublevelChartedSpace` and the induced
orientation `TauCeti.Manifold.Orientation.scalarRegularSublevel`
(`TauCeti.Manifold.Orientation.sublevelBoundaryMaslovIndex_toHomologicalOrientation`). The two
interiors, both `{g < 0}`, are charted on different models, `ℝ²` and the model of `M`; the proof
reads both orientations on `ℝ²` (`TauCeti.HomologicalOrientation.changeModel`), where the
invariance under homeomorphisms applies. For a complex vector bundle
`E` over `M` with a frame `Φ₁` over `Σ₁` and a frame `Φ₂` over `Σ₂ = {g ≥ 0}`, the first Chern
number of `E` is the boundary degree on `Σ₁` of the normalized complex determinant of the transition
`Φ₁⁻¹ ∘ Φ₂` (`SymplecticGeometry.Bundle.chernNumber_eq_boundaryDegree_normalizedDet`). Indeed the
determinants of the two frames (`TauCeti.DetBundle.ofFrame`) are nowhere-zero sections of the
determinant line `TauCeti.DetBundle ℂ G E` over `Σ₁` and over `Σ₂`, and on `g⁻¹(0)` the second is
the first times the determinant of the transition (`TauCeti.DetBundle.ofFrame_eq_det_smul`). The
first Chern class is the Euler class of the determinant line, so the argument principle on a split
surface (`TauCeti.VectorBundleOrientation.evalFundamentalClass_complexEulerClass_eq_boundaryDegree`)
gives the formula.

For a two-form `σ` on a vector bundle `V`, with symplectic frames `Φ₁` over `Σ₁` and `Φ₂` over
`Σ₂` and a map `Ψ` from `g⁻¹(0)` to `Sp(2n)` with `Φ₂ = Φ₁ ∘ Ψ`, the first Chern number of
`(V, σ)` is the boundary Maslov index of `Ψ` on `Σ₁`
(`SymplecticGeometry.Bundle.symplecticChernNumber_eq_boundaryMaslovIndex`). The proof is that of
`SymplecticGeometry.Bundle.symplecticChernNumber_eq_sum_maslovIndex_clutching` in
`ChernNumber/Clutching.lean`, with the complex splitting formula in place of the clutching one.
The frames give a complex structure `J` compatible with `σ`, and changes of frame `P` over `Σ₁` and
`P'` over `Σ₂`, with values in `Sp(2n)`, turn them into complex frames of `(V, J)`, whose
transition on `g⁻¹(0)` has `ρ(P⁻¹ Ψ P')` as normalized determinant. By the product formula the
index of `P⁻¹ Ψ P'` is the sum of those of `P⁻¹`, `Ψ` and `P'`. The first vanishes as `P⁻¹` is
defined on all of `Σ₁`, and the last as `P'` is defined on all of `Σ₂`
(`TauCeti.HomologicalOrientation.sublevelBoundaryMaslovIndex_eq_zero_of_extend_Ici`, from the
argument principle for the trivial line bundle,
`TauCeti.HomologicalOrientation.sublevelBoundaryDegree_eq_zero_of_extend_Ici`).
When the orientation of `M` is smooth, the comparison with `{g ≤ 0}` as a smooth surface with
boundary and the sum over boundary loops on such a surface turn this into the sum of the Maslov
indices of `Ψ` along loops that run positively around the components of `g⁻¹(0)`
(`SymplecticGeometry.Bundle.symplecticChernNumber_eq_sum_maslovIndex`).

## Main definitions

* `TauCeti.HomologicalOrientation.boundaryMaslovIndex`: the boundary degree of `ρ ∘ Ψ` for
  `Ψ : ∂X → Sp(2n)`.
* `TauCeti.Manifold.Orientation.boundaryMaslovIndex`: the boundary Maslov index of a map
  `Ψ : ∂S → Sp(2n)` on a compact surface `S` with boundary, for an orientation of its interior.
* `TauCeti.HomologicalOrientation.sublevelBoundaryMaslovIndex`: the boundary Maslov index on
  `Σ₁ = {g ≤ 0}` of a map from its boundary to `Sp(2n)`, for a smooth `g` with regular value `0`
  on a closed oriented surface.

## Main results

* `TauCeti.HomologicalOrientation.boundaryMaslovIndex_eq_sum`: along loops that represent the
  boundary class, the boundary Maslov index is the sum of the Maslov indices
  (`TauCeti.GLSymplectic.maslovIndex`) of `Ψ` along them.
* `TauCeti.HomologicalOrientation.boundaryMaslovIndex_mul`: the pointwise product of two maps has
  the sum of their boundary Maslov indices.
* `TauCeti.HomologicalOrientation.boundaryMaslovIndex_eq_zero_of_extend`: a map that extends
  continuously over `X` has boundary Maslov index `0`.
* `TauCeti.HomologicalOrientation.boundaryMaslovIndex_eq_of_homotopy`: homotopic maps have the
  same boundary Maslov index.
* `TauCeti.HomologicalOrientation.boundaryMaslovIndex_comp_homeomorph`: invariance under a
  homeomorphism of the setting that restricts to a homeomorphism `φ` of the interiors, for the
  pulled-back orientation `o'.comap φ`.
* `TauCeti.HomologicalOrientation.boundaryMaslovIndex_reindex`: reindexing the matrices keeps the
  boundary Maslov index.
* `TauCeti.HomologicalOrientation.boundaryMaslovIndex_changeModel`: the boundary Maslov index does
  not depend on the model.
* `TauCeti.Manifold.Orientation.boundaryMaslovIndex_mul`,
  `TauCeti.Manifold.Orientation.boundaryMaslovIndex_eq_zero_of_extend`,
  `TauCeti.Manifold.Orientation.boundaryMaslovIndex_eq_of_homotopy`: the same properties for a
  compact surface with boundary; `TauCeti.Manifold.Orientation.boundaryMaslovIndex_reindex`:
  reindexing the matrices keeps the index.
* `TauCeti.Manifold.Orientation.boundaryMaslovIndex_restrict_eq_sum`: for an orientation of `S`
  and loops `φ i : Circle → ∂S` that run once around the components of `∂S` in the direction of
  the boundary orientation `TauCeti.boundaryOrientation`, the boundary Maslov index adds up the
  Maslov indices of the loops `Ψ ∘ φ i`.
* `TauCeti.Manifold.Orientation.exists_boundaryMaslovIndex_eq_sum`: the same sum for any
  orientation of the interior, which comes from an orientation of `S`
  (`TauCeti.Manifold.Orientation.exists_toInterior_restrict_eq`).
* `TauCeti.HomologicalOrientation.sublevelBoundaryMaslovIndex_mul`,
  `TauCeti.HomologicalOrientation.sublevelBoundaryMaslovIndex_eq_of_homotopy`,
  `TauCeti.HomologicalOrientation.sublevelBoundaryMaslovIndex_eq_zero_of_extend_Iic`: the product
  formula, homotopy invariance and the vanishing for maps that extend over `Σ₁`, on a split closed
  surface.
* `TauCeti.HomologicalOrientation.sublevelBoundaryMaslovIndex_eq_zero_of_extend_Ici`: on a split
  closed surface, a map on `g⁻¹(0)` that extends continuously over `Σ₂` has boundary Maslov index
  `0` on `Σ₁`.
* `TauCeti.Manifold.Orientation.sublevelBoundaryMaslovIndex_toHomologicalOrientation`: for a
  smooth orientation of the closed surface, the boundary Maslov index on `Σ₁` is that of `Σ₁` as
  a smooth surface with boundary, for the induced orientation restricted to its interior.
* `SymplecticGeometry.Bundle.chernNumber_eq_boundaryDegree_normalizedDet`: the first Chern number
  of a complex bundle with frames over the two sides of a splitting is the boundary degree of the
  normalized determinant of the transition.
* `SymplecticGeometry.Bundle.symplecticChernNumber_eq_boundaryMaslovIndex`: the first Chern number
  of a symplectic bundle with symplectic frames over the two sides of a splitting is the boundary
  Maslov index of the transition.
* `SymplecticGeometry.Bundle.symplecticChernNumber_eq_sum_maslovIndex`: for a smooth orientation
  of the surface, the same number adds up the Maslov indices of the transition along loops
  that run once around the components of `g⁻¹(0)` in the direction of the boundary orientation of
  `{g ≤ 0}`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], Section 2.7:
  Theorem 2.7.1 and Lemma 2.7.3, where the first Chern number of a bundle over a split surface is
  the degree of `ρ` along the transition map on the dividing curves.
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14: the first Chern class through the determinant line.
-/

public section

noncomputable section

open Set Topology TauCeti.GLSymplectic
open scoped Manifold ContDiff

namespace TauCeti.HomologicalOrientation

variable {X M : Type} {N : Type*} [TopologicalSpace X] [TopologicalSpace N] [TopologicalSpace M]
  [T2Space X] [CompactSpace X] [T2Space M] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] {ι : M → X} {f : N → X}
  {n : Type*} [Fintype n] [DecidableEq n]

variable (o : HomologicalOrientation M E 2) (hn : Module.finrank ℝ E = 2) (hι : IsOpenEmbedding ι)
  (hιf : range ι = (range f)ᶜ) (hf : IsCollared f)

/-- **The boundary Maslov index.** For a compact surface `X` with collared boundary `∂X`, the
complement of `ι(M)`, and a continuous map `Ψ : ∂X → Sp(2n)`: the boundary degree of the circle
map `ρ ∘ Ψ`, where `ρ = TauCeti.GLSymplectic.maslovPhaseMap`. -/
def boundaryMaslovIndex (Ψ : C(↥((range ι)ᶜ : Set X), GLSymplectic n ℝ)) : ℤ :=
  o.boundaryDegree hn hι hιf hf (maslovPhaseMap.comp Ψ)

theorem boundaryMaslovIndex_def (Ψ : C(↥((range ι)ᶜ : Set X), GLSymplectic n ℝ)) :
    o.boundaryMaslovIndex hn hι hιf hf Ψ =
      o.boundaryDegree hn hι hιf hf (maslovPhaseMap.comp Ψ) :=
  (rfl)

/-- Homotopic maps `∂X → Sp(2n)` have the same boundary Maslov index. -/
theorem boundaryMaslovIndex_eq_of_homotopy {Ψ Ψ' : C(↥((range ι)ᶜ : Set X), GLSymplectic n ℝ)}
    (F : Ψ.Homotopy Ψ') :
    o.boundaryMaslovIndex hn hι hιf hf Ψ = o.boundaryMaslovIndex hn hι hιf hf Ψ' := by
  obtain ⟨G⟩ := (ContinuousMap.Homotopic.refl maslovPhaseMap).comp ⟨F⟩
  rw [boundaryMaslovIndex_def, boundaryMaslovIndex_def]
  exact o.boundaryDegree_eq_of_homotopy hn hι hιf hf G

/-- Reversing the orientation negates the boundary Maslov index. -/
@[simp]
theorem boundaryMaslovIndex_neg_orientation (Ψ : C(↥((range ι)ᶜ : Set X), GLSymplectic n ℝ)) :
    (-o).boundaryMaslovIndex hn hι hιf hf Ψ = -o.boundaryMaslovIndex hn hι hιf hf Ψ := by
  simp [boundaryMaslovIndex_def]

/-- The boundary Maslov index does not depend on the model: it is the same for `o` and for `o` read
on a model `F` of the same dimension. -/
@[simp]
theorem boundaryMaslovIndex_changeModel {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [ChartedSpace F M] (h : Module.finrank ℝ E = Module.finrank ℝ F)
    (hF : Module.finrank ℝ F = 2) (Ψ : C(↥((range ι)ᶜ : Set X), GLSymplectic n ℝ)) :
    (o.changeModel F h).boundaryMaslovIndex hF hι hιf hf Ψ =
      o.boundaryMaslovIndex (h.trans hF) hι hιf hf Ψ := by
  rw [boundaryMaslovIndex_def, boundaryMaslovIndex_def, boundaryDegree_changeModel]

/-- **The boundary Maslov index along loops.** Suppose that loops `γ i` in `∂X` represent the
boundary class: the sum of their classes in `H₁(∂X; ℤ)`, the push-forwards along
`(γ i).toCircle` of the generator of `Circle.singularHomologyOneIso`, is `∂[X, ∂X]`. Then the
boundary Maslov index of `Ψ` adds up the Maslov indices of the loops `Ψ ∘ γ i`. -/
theorem boundaryMaslovIndex_eq_sum {κ : Type*} [Fintype κ] {x : κ → ↥((range ι)ᶜ : Set X)}
    (γ : ∀ i, Path (x i) (x i))
    (hγ : ∑ i, (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (γ i).toCircle)).hom
          ((Circle.singularHomologyOneIso (ModuleCat.of ℤ (ULift.{0} ℤ))).inv.hom (ULift.up 1)) =
      o.boundaryClass hn hι hιf hf)
    (Ψ : C(↥((range ι)ᶜ : Set X), GLSymplectic n ℝ)) :
    o.boundaryMaslovIndex hn hι hιf hf Ψ = ∑ i, maslovIndex ((γ i).map Ψ.continuous) := by
  rw [boundaryMaslovIndex_def, o.boundaryDegree_eq_sum_degree hn hι hιf hf γ hγ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [maslovIndex_def]
  exact Circle.degree_congr _ _ fun t ↦ by simp

/-- **The product formula.** The pointwise product of two maps `∂X → Sp(2n)` has the sum of their
boundary Maslov indices. -/
theorem boundaryMaslovIndex_mul (Ψ Ψ' : C(↥((range ι)ᶜ : Set X), GLSymplectic n ℝ)) :
    o.boundaryMaslovIndex hn hι hιf hf (Ψ * Ψ') =
      o.boundaryMaslovIndex hn hι hιf hf Ψ + o.boundaryMaslovIndex hn hι hιf hf Ψ' := by
  rw [boundaryMaslovIndex_def, boundaryMaslovIndex_def, boundaryMaslovIndex_def,
    ← o.boundaryDegree_mul]
  obtain ⟨F⟩ := maslovPhaseMap_comp_mul_homotopic Ψ Ψ'
  exact o.boundaryDegree_eq_of_homotopy hn hι hιf hf F

/-- A map `∂X → Sp(2n)` that extends continuously over `X` has boundary Maslov index `0`. -/
theorem boundaryMaslovIndex_eq_zero_of_extend {Ψ : C(↥((range ι)ᶜ : Set X), GLSymplectic n ℝ)}
    (Φ : C(X, GLSymplectic n ℝ)) (hΦ : ∀ z : ↥((range ι)ᶜ : Set X), Φ z = Ψ z) :
    o.boundaryMaslovIndex hn hι hιf hf Ψ = 0 :=
  o.boundaryDegree_eq_zero_of_extend hn hι hιf hf (maslovPhaseMap.comp Φ)
    fun z ↦ by simp [hΦ z]

/-- The constant map `1 : ∂X → Sp(2n)` has boundary Maslov index `0`. -/
@[simp]
theorem boundaryMaslovIndex_one :
    o.boundaryMaslovIndex hn hι hιf hf (1 : C(↥((range ι)ᶜ : Set X), GLSymplectic n ℝ)) = 0 :=
  o.boundaryMaslovIndex_eq_zero_of_extend hn hι hιf hf 1 fun _ ↦ rfl

/-- The pointwise inverse of a map `∂X → Sp(2n)` has the negative of its boundary Maslov
index. -/
theorem boundaryMaslovIndex_inv (Ψ : C(↥((range ι)ᶜ : Set X), GLSymplectic n ℝ)) :
    o.boundaryMaslovIndex hn hι hιf hf Ψ⁻¹ = -o.boundaryMaslovIndex hn hι hιf hf Ψ := by
  have h := o.boundaryMaslovIndex_mul hn hι hιf hf Ψ⁻¹ Ψ
  rw [inv_mul_cancel, boundaryMaslovIndex_one] at h
  lia

/-- Reindexing a map `∂X → Sp(2n)` along an equivalence of index types keeps its boundary Maslov
index. -/
@[simp]
theorem boundaryMaslovIndex_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : n ≃ κ)
    (Ψ : C(↥((range ι)ᶜ : Set X), GLSymplectic n ℝ)) :
    o.boundaryMaslovIndex hn hι hιf hf
        ((reindexContinuousMulEquiv ℝ e).toContinuousMap.comp Ψ) =
      o.boundaryMaslovIndex hn hι hιf hf Ψ := by
  rw [boundaryMaslovIndex_def, boundaryMaslovIndex_def]
  congr 1
  ext1 z
  simp

/-- **Boundary Maslov indices under homeomorphisms.** Let `h : X ≃ₜ X'` and `φ : M ≃ₜ M'` be
homeomorphisms with `h ∘ ι = ι' ∘ φ`, for two instances of the setting of the boundary Maslov
index, and let `g : ∂X → ∂X'` be the restriction of `h`. For an orientation `o'` of `M'` and every
`Ψ : ∂X' → Sp(2n)`, the boundary Maslov index of `Ψ ∘ g` for the pull-back `o'.comap φ` is the
boundary Maslov index of `Ψ` for `o'`. -/
theorem boundaryMaslovIndex_comp_homeomorph {X' M' : Type} {N' : Type*} [TopologicalSpace X']
    [TopologicalSpace N'] [TopologicalSpace M'] [T2Space X'] [CompactSpace X'] [T2Space M']
    [ChartedSpace E M'] {ι' : M' → X'} {f' : N' → X'} (o' : HomologicalOrientation M' E 2)
    (hι' : IsOpenEmbedding ι') (hιf' : range ι' = (range f')ᶜ) (hf' : IsCollared f')
    (h : X ≃ₜ X') (φ : M ≃ₜ M') (hφ : h ∘ ι = ι' ∘ φ)
    (g : C(↥((range ι)ᶜ : Set X), ↥((range ι')ᶜ : Set X'))) (hg : ∀ z, (g z : X') = h z)
    (Ψ : C(↥((range ι')ᶜ : Set X'), GLSymplectic n ℝ)) :
    (o'.comap φ.isOpenEmbedding).boundaryMaslovIndex hn hι hιf hf (Ψ.comp g) =
      o'.boundaryMaslovIndex hn hι' hιf' hf' Ψ := by
  rw [boundaryMaslovIndex_def, boundaryMaslovIndex_def, ← ContinuousMap.comp_assoc]
  exact boundaryDegree_comp_homeomorph hn hι hιf hf o' hι' hιf' hf' h φ hφ g hg _

end TauCeti.HomologicalOrientation

/-! ### Compact surfaces with boundary -/

namespace TauCeti.Manifold.Orientation

open SymplecticGeometry

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] {n : Type*} [Fintype n] [DecidableEq n]
  (o : Manifold.Orientation (𝓡 2) ((𝓡∂ 2).interior S) (Fin 2))

/-- **The boundary Maslov index on a compact surface with boundary.** Let `S` be a compact surface
with boundary, modelled on the half-plane, and `o` an orientation of its interior, re-modelled on
`ℝ²`. For a continuous map `Ψ : ∂S → Sp(2n)`, this is the boundary Maslov index of `Ψ` in the
setting where `X = S`, `ι` is the inclusion of the interior, oriented by `o`, and the boundary is
collared by `TauCeti.isCollared_subtypeVal_boundary_of_compactSpace`. -/
def boundaryMaslovIndex (Ψ : C((𝓡∂ 2).boundary S, GLSymplectic n ℝ)) : ℤ :=
  (o.toHomologicalOrientation finrank_euclideanSpace_fin).boundaryMaslovIndex
    finrank_euclideanSpace_fin
    ((𝓡∂ 2).isOpen_interior_of_finiteDimensional S).isOpenEmbedding_subtypeVal
    (𝓡∂ 2).range_subtypeVal_interior isCollared_subtypeVal_boundary_of_compactSpace
    (Ψ.comp (.inclusion (𝓡∂ 2).compl_range_subtypeVal_interior.subset))

theorem boundaryMaslovIndex_def (Ψ : C((𝓡∂ 2).boundary S, GLSymplectic n ℝ)) :
    o.boundaryMaslovIndex Ψ =
      (o.toHomologicalOrientation finrank_euclideanSpace_fin).boundaryMaslovIndex
        finrank_euclideanSpace_fin
        ((𝓡∂ 2).isOpen_interior_of_finiteDimensional S).isOpenEmbedding_subtypeVal
        (𝓡∂ 2).range_subtypeVal_interior isCollared_subtypeVal_boundary_of_compactSpace
        (Ψ.comp (.inclusion (𝓡∂ 2).compl_range_subtypeVal_interior.subset)) :=
  (rfl)

/-- Homotopic maps `∂S → Sp(2n)` have the same boundary Maslov index. -/
theorem boundaryMaslovIndex_eq_of_homotopy {Ψ Ψ' : C((𝓡∂ 2).boundary S, GLSymplectic n ℝ)}
    (F : Ψ.Homotopy Ψ') : o.boundaryMaslovIndex Ψ = o.boundaryMaslovIndex Ψ' := by
  rw [boundaryMaslovIndex_def, boundaryMaslovIndex_def]
  exact HomologicalOrientation.boundaryMaslovIndex_eq_of_homotopy _ _ _ _ _
    (F.compContinuousMap _)

/-- Reversing the orientation negates the boundary Maslov index. -/
@[simp]
theorem boundaryMaslovIndex_neg_orientation (Ψ : C((𝓡∂ 2).boundary S, GLSymplectic n ℝ)) :
    (-o).boundaryMaslovIndex Ψ = -o.boundaryMaslovIndex Ψ := by
  simp [boundaryMaslovIndex_def]

/-- **The product formula on a surface with boundary.** The pointwise product of two maps
`∂S → Sp(2n)` has the sum of their boundary Maslov indices. -/
theorem boundaryMaslovIndex_mul (Ψ Ψ' : C((𝓡∂ 2).boundary S, GLSymplectic n ℝ)) :
    o.boundaryMaslovIndex (Ψ * Ψ') = o.boundaryMaslovIndex Ψ + o.boundaryMaslovIndex Ψ' := by
  simp only [boundaryMaslovIndex_def, ContinuousMap.mul_comp,
    HomologicalOrientation.boundaryMaslovIndex_mul]

/-- A map `∂S → Sp(2n)` that extends continuously over `S` has boundary Maslov index `0`. -/
theorem boundaryMaslovIndex_eq_zero_of_extend {Ψ : C((𝓡∂ 2).boundary S, GLSymplectic n ℝ)}
    (Φ : C(S, GLSymplectic n ℝ)) (hΦ : ∀ z : (𝓡∂ 2).boundary S, Φ z = Ψ z) :
    o.boundaryMaslovIndex Ψ = 0 :=
  HomologicalOrientation.boundaryMaslovIndex_eq_zero_of_extend _ _ _ _ _ Φ fun z ↦ by
    simpa using hΦ (ContinuousMap.inclusion (𝓡∂ 2).compl_range_subtypeVal_interior.subset z)

/-- The constant map `1 : ∂S → Sp(2n)` has boundary Maslov index `0`. -/
@[simp]
theorem boundaryMaslovIndex_one :
    o.boundaryMaslovIndex (1 : C((𝓡∂ 2).boundary S, GLSymplectic n ℝ)) = 0 := by
  simp [boundaryMaslovIndex_def]

/-- The pointwise inverse of a map `∂S → Sp(2n)` has the negative of its boundary Maslov
index. -/
theorem boundaryMaslovIndex_inv (Ψ : C((𝓡∂ 2).boundary S, GLSymplectic n ℝ)) :
    o.boundaryMaslovIndex Ψ⁻¹ = -o.boundaryMaslovIndex Ψ := by
  simp only [boundaryMaslovIndex_def, ContinuousMap.inv_comp,
    HomologicalOrientation.boundaryMaslovIndex_inv]

/-- Reindexing a map `∂S → Sp(2n)` along an equivalence of index types keeps its boundary Maslov
index. -/
@[simp]
theorem boundaryMaslovIndex_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : n ≃ κ)
    (Ψ : C((𝓡∂ 2).boundary S, GLSymplectic n ℝ)) :
    o.boundaryMaslovIndex
        ((reindexContinuousMulEquiv ℝ e).toContinuousMap.comp Ψ) =
      o.boundaryMaslovIndex Ψ := by
  simp only [boundaryMaslovIndex_def, ContinuousMap.comp_assoc,
    HomologicalOrientation.boundaryMaslovIndex_reindex]

end TauCeti.Manifold.Orientation

/-! ### Sums over loops that run positively around the boundary -/

namespace TauCeti.Manifold.Orientation

open SymplecticGeometry

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The boundary Maslov index as a sum over boundary loops.** Let `S` be a compact smooth
surface with boundary, modelled on the half-plane and oriented by `o`, and orient its interior by
the restriction of `o`. Let `φ i : Circle → ∂S` be finitely many open embeddings with pairwise
disjoint ranges that cover `∂S`, each preserving orientation from the counterclockwise orientation
`circleOrientation` to the outward-first boundary orientation `boundaryOrientation o` at every
point: the loops `φ i` run once, positively, around the components of `∂S`. Then the boundary
Maslov index of `Ψ : ∂S → Sp(2n)` is `∑ i, maslovIndex γᵢ`, where `γᵢ` is the loop
`t ↦ Ψ (φ i (exp (2πit)))`. -/
theorem boundaryMaslovIndex_restrict_eq_sum (o : Manifold.Orientation (𝓡∂ 2) S (Fin 2))
    {κ : Type*} [Fintype κ] (φ : κ → C(Circle, (𝓡∂ 2).boundary S))
    (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hφo : ∀ i z, IsOrientationPreservingAt circleOrientation (boundaryOrientation o) (φ i) z)
    (hdisj : Pairwise fun i k ↦ Disjoint (range (φ i)) (range (φ k)))
    (hcover : ∀ z, ∃ i, z ∈ range (φ i))
    (Ψ : C((𝓡∂ 2).boundary S, GLSymplectic n ℝ)) :
    (o.restrict ((𝓡∂ 2).interiorOpens S)).toInterior.boundaryMaslovIndex Ψ =
      ∑ i, maslovIndex (Ψ.comp (φ i)).toBasedLoop := by
  let j : C((𝓡∂ 2).boundary S, ↥((range (Subtype.val : (𝓡∂ 2).interior S → S))ᶜ)) :=
    .inclusion (𝓡∂ 2).compl_range_subtypeVal_interior.symm.subset
  rw [boundaryMaslovIndex_def, HomologicalOrientation.boundaryMaslovIndex_eq_sum _ _ _ _ _
    (fun i ↦ (j.comp (φ i)).toBasedLoop) ?_]
  · exact Finset.sum_congr rfl fun i _ ↦ maslovIndex_congr _ _ fun t ↦ by
      simp only [Path.map_coe, Function.comp_apply]
      rw [ContinuousMap.toBasedLoop_apply, ContinuousMap.toBasedLoop_apply]
      exact congrArg Ψ (Subtype.ext (by simp [j]))
  -- The boundary class is the image of the fundamental class of the smooth boundary orientation,
  -- which is the sum of the images of the fundamental classes of the circles.
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 0 + 1 := finrank_euclideanSpace_fin
  have hcl : ((o.restrict ((𝓡∂ 2).interiorOpens S)).toInterior.toHomologicalOrientation
      finrank_euclideanSpace_fin).boundaryClass finrank_euclideanSpace_fin
      ((𝓡∂ 2).isOpen_interior_of_finiteDimensional S).isOpenEmbedding_subtypeVal
      (𝓡∂ 2).range_subtypeVal_interior isCollared_subtypeVal_boundary_of_compactSpace =
      ((boundaryOrientation o).toHomologicalOrientation hE).mapFundamentalClass hE j :=
    boundaryClass_eq_mapFundamentalClass_of_surface o
  rw [hcl, HomologicalOrientation.mapFundamentalClass_def,
    HomologicalOrientation.fundamentalClass_eq_sum_mapFundamentalClass_comap _ _ hφ hdisj hcover,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- The boundary orientation pulls back along `φ i` to the counterclockwise orientation, whose
  -- fundamental class is the generator.
  have hc : ((boundaryOrientation o).toHomologicalOrientation hE).comap
      (hφ i) = circleOrientation.toHomologicalOrientation hE :=
    comap_toHomologicalOrientation hE (hφ i) (hφo i)
  rw [ContinuousMap.toBasedLoop_toCircle, HomologicalOrientation.mapFundamentalClass_def, hc,
    Circle.fundamentalClass_toHomologicalOrientation_circleOrientation hE]
  simp

/-- **The boundary Maslov index for any orientation of the interior, as a sum.** Let `S` be a
compact smooth surface with boundary, modelled on the half-plane, and `o` any orientation of its
interior. Then `o` comes from an orientation `oS` of `S` (`exists_toInterior_restrict_eq`), and
for finitely many open embeddings `φ i : Circle → ∂S` with pairwise disjoint ranges that cover
`∂S`, each preserving orientation from `circleOrientation` to `boundaryOrientation oS`, the
boundary Maslov index of `Ψ : ∂S → Sp(2n)` for `o` is `∑ i, maslovIndex γᵢ`, where `γᵢ` is the
loop `t ↦ Ψ (φ i (exp (2πit)))`. This is `boundaryMaslovIndex_restrict_eq_sum` for `oS`. -/
theorem exists_boundaryMaslovIndex_eq_sum
    (o : Manifold.Orientation (𝓡 2) ((𝓡∂ 2).interior S) (Fin 2)) :
    ∃ oS : Manifold.Orientation (𝓡∂ 2) S (Fin 2),
      (oS.restrict ((𝓡∂ 2).interiorOpens S)).toInterior = o ∧
      ∀ {κ : Type*} [Fintype κ] (φ : κ → C(Circle, (𝓡∂ 2).boundary S)),
        (∀ i, IsOpenEmbedding (φ i)) →
        (∀ i z, IsOrientationPreservingAt circleOrientation (boundaryOrientation oS) (φ i) z) →
        (Pairwise fun i k ↦ Disjoint (range (φ i)) (range (φ k))) →
        (∀ z, ∃ i, z ∈ range (φ i)) →
        ∀ Ψ : C((𝓡∂ 2).boundary S, GLSymplectic n ℝ),
          o.boundaryMaslovIndex Ψ = ∑ i, maslovIndex (Ψ.comp (φ i)).toBasedLoop := by
  obtain ⟨oS, hoS⟩ := exists_toInterior_restrict_eq o
  refine ⟨oS, hoS, fun φ hφ hφo hdisj hcover Ψ ↦ ?_⟩
  rw [← hoS]
  exact boundaryMaslovIndex_restrict_eq_sum oS φ hφ hφo hdisj hcover Ψ

end TauCeti.Manifold.Orientation

/-! ### Split surfaces -/

namespace TauCeti.HomologicalOrientation

open SymplecticGeometry

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type} [TopologicalSpace M] [ChartedSpace EM M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ, EM) ∞ M] {g : M → ℝ} {n : Type*} [Fintype n] [DecidableEq n]
  (oM : HomologicalOrientation M EM 2) (hn : Module.finrank ℝ EM = 2)
  (hg : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ) ∞ g) (h0 : IsRegularValue 𝓘(ℝ, EM) 𝓘(ℝ) g 0)

/-- **The boundary Maslov index on a sublevel set.** Let `M` be a closed smooth surface oriented
by `oM`, and `g : M → ℝ` smooth with regular value `0`. For a continuous `Ψ` from the boundary
`sublevelBoundary` of `{g ≤ 0}` to `Sp(2n)`, this is the boundary Maslov index of `Ψ` on the
compact surface `{g ≤ 0}`, whose interior `{g < 0}` carries the orientation restricted from `oM`
and whose boundary is collared by `TauCeti.isCollared_levelInclusion_of_compactSpace`. -/
def sublevelBoundaryMaslovIndex (Ψ : C(↥(hg.continuous.sublevelBoundary 0), GLSymplectic n ℝ)) :
    ℤ :=
  haveI := hg.continuous.compactSpace_setOfPred_le 0
  (oM.comap (TopologicalSpace.Opens.isOpenEmbedding' _)).boundaryMaslovIndex hn
    (hg.continuous.isOpenEmbedding_inclusion_preimage_Iio 0)
    (range_inclusion_eq_compl_range_levelInclusion (fun _ ↦ hg.continuous.mem_sublevelOpens) _)
    (isCollared_levelInclusion_of_compactSpace hg h0) Ψ

theorem sublevelBoundaryMaslovIndex_def
    (Ψ : C(↥(hg.continuous.sublevelBoundary 0), GLSymplectic n ℝ)) :
    haveI := hg.continuous.compactSpace_setOfPred_le 0
    oM.sublevelBoundaryMaslovIndex hn hg h0 Ψ =
      (oM.comap (TopologicalSpace.Opens.isOpenEmbedding' _)).boundaryMaslovIndex hn
        (hg.continuous.isOpenEmbedding_inclusion_preimage_Iio 0)
        (range_inclusion_eq_compl_range_levelInclusion (fun _ ↦ hg.continuous.mem_sublevelOpens) _)
        (isCollared_levelInclusion_of_compactSpace hg h0) Ψ :=
  (rfl)

/-- The boundary Maslov index of `Ψ` on `{g ≤ 0}` is the boundary degree there of `ρ ∘ Ψ`, where
`ρ = TauCeti.GLSymplectic.maslovPhase`. -/
theorem sublevelBoundaryMaslovIndex_eq_sublevelBoundaryDegree
    (Ψ : C(↥(hg.continuous.sublevelBoundary 0), GLSymplectic n ℝ)) :
    oM.sublevelBoundaryMaslovIndex hn hg h0 Ψ =
      oM.sublevelBoundaryDegree hn hg h0 (maslovPhaseMap.comp Ψ) := by
  have := hg.continuous.compactSpace_setOfPred_le 0
  rw [sublevelBoundaryMaslovIndex_def, sublevelBoundaryDegree_def, boundaryMaslovIndex_def]

/-- The pointwise product of two maps from the boundary of `{g ≤ 0}` to `Sp(2n)` has the sum of
their boundary Maslov indices on `{g ≤ 0}`. -/
theorem sublevelBoundaryMaslovIndex_mul
    (Ψ Ψ' : C(↥(hg.continuous.sublevelBoundary 0), GLSymplectic n ℝ)) :
    oM.sublevelBoundaryMaslovIndex hn hg h0 (Ψ * Ψ') =
      oM.sublevelBoundaryMaslovIndex hn hg h0 Ψ + oM.sublevelBoundaryMaslovIndex hn hg h0 Ψ' := by
  have := hg.continuous.compactSpace_setOfPred_le 0
  simp only [sublevelBoundaryMaslovIndex_def, boundaryMaslovIndex_mul]

/-- Homotopic maps from the boundary of `{g ≤ 0}` to `Sp(2n)` have the same boundary Maslov
index on `{g ≤ 0}`. -/
theorem sublevelBoundaryMaslovIndex_eq_of_homotopy
    {Ψ Ψ' : C(↥(hg.continuous.sublevelBoundary 0), GLSymplectic n ℝ)} (F : Ψ.Homotopy Ψ') :
    oM.sublevelBoundaryMaslovIndex hn hg h0 Ψ = oM.sublevelBoundaryMaslovIndex hn hg h0 Ψ' := by
  have := hg.continuous.compactSpace_setOfPred_le 0
  rw [sublevelBoundaryMaslovIndex_def, sublevelBoundaryMaslovIndex_def]
  exact boundaryMaslovIndex_eq_of_homotopy _ _ _ _ _ F

/-- A map from the boundary of `{g ≤ 0}` to `Sp(2n)` that is the restriction of a continuous map
`Φ : {g ≤ 0} → Sp(2n)` has boundary Maslov index `0` on `{g ≤ 0}`. -/
theorem sublevelBoundaryMaslovIndex_eq_zero_of_extend_Iic
    {Ψ : C(↥(hg.continuous.sublevelBoundary 0), GLSymplectic n ℝ)}
    (Φ : C({x | g x ≤ 0}, GLSymplectic n ℝ))
    (hΦ : ∀ z : ↥(hg.continuous.sublevelBoundary 0), Φ z = Ψ z) :
    oM.sublevelBoundaryMaslovIndex hn hg h0 Ψ = 0 := by
  rw [sublevelBoundaryMaslovIndex_eq_sublevelBoundaryDegree]
  exact oM.sublevelBoundaryDegree_eq_zero_of_extend_Iic hn hg h0 (maslovPhaseMap.comp Φ)
    fun z ↦ by rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hΦ]

/-- Let `M` be a closed smooth surface oriented by `oM`, and `g : M → ℝ` smooth with regular
value `0`, splitting `M` into `Σ₁ = {g ≤ 0}` and `Σ₂ = {g ≥ 0}`. A map `Ψ` from the boundary of
`Σ₁` to `Sp(2n)` that is the restriction of a continuous map `Φ : Σ₂ → Sp(2n)` has boundary
Maslov index `0` on `Σ₁`, whose interior `{g < 0}` carries the orientation restricted from
`oM`. -/
theorem sublevelBoundaryMaslovIndex_eq_zero_of_extend_Ici
    {Ψ : C(↥(hg.continuous.sublevelBoundary 0), GLSymplectic n ℝ)}
    (Φ : C(g ⁻¹' Ici 0, GLSymplectic n ℝ))
    (hΦ : ∀ z, Φ ⟨_, hg.continuous.mem_preimage_Ici_of_mem_sublevelBoundary z.property⟩ = Ψ z) :
    oM.sublevelBoundaryMaslovIndex hn hg h0 Ψ = 0 := by
  rw [sublevelBoundaryMaslovIndex_eq_sublevelBoundaryDegree]
  exact oM.sublevelBoundaryDegree_eq_zero_of_extend_Ici hn hg h0 (maslovPhaseMap.comp Φ)
    fun z ↦ by rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hΦ]

end TauCeti.HomologicalOrientation

/-! ### The sublevel set as a smooth surface with boundary -/

namespace TauCeti.Manifold.Orientation

open SymplecticGeometry

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type} [TopologicalSpace M] [ChartedSpace EM M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ, EM) ∞ M] {g : M → ℝ} {n : Type*} [Fintype n] [DecidableEq n]

/-- **The boundary Maslov index on a sublevel set, as a surface with boundary.** Let `M` be a
closed smooth surface oriented by `o`, and `g : M → ℝ` smooth with regular value `0`. For a
continuous `Ψ` from the boundary `sublevelBoundary` of `{g ≤ 0}` to `Sp(2n)`, the boundary Maslov
index of `Ψ` on `{g ≤ 0}` for the homological orientation of `o` is the boundary Maslov index of
`Ψ` on `{g ≤ 0}` as a smooth surface with boundary, with Tau Ceti's atlas
`TauCeti.scalarRegularSublevelChartedSpace`, for the restriction to its interior of the induced
orientation `o.scalarRegularSublevel`; there `Ψ` is read on the manifold boundary, which is
`sublevelBoundary` (`TauCeti.boundary_scalarRegularSublevel_eq_sublevelBoundary`). -/
theorem sublevelBoundaryMaslovIndex_toHomologicalOrientation
    (o : Manifold.Orientation 𝓘(ℝ, EM) M (Fin 2)) (hn : Module.finrank ℝ EM = 2)
    (hg : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ) ∞ g) (h0 : IsRegularValue 𝓘(ℝ, EM) 𝓘(ℝ) g 0)
    (Ψ : C(↥(hg.continuous.sublevelBoundary 0), GLSymplectic n ℝ)) :
    letI := scalarRegularSublevelChartedSpace (hg.of_le (by simp)) h0 hn
    haveI := isManifold_scalarRegularSublevel h0 hn (m := ∞) (by simp) hg
    haveI := hg.continuous.compactSpace_setOfPred_le 0
    (o.toHomologicalOrientation hn).sublevelBoundaryMaslovIndex hn hg h0 Ψ =
      ((o.scalarRegularSublevel (hg.of_le (by simp)) h0 hn).restrict
          ((𝓡∂ 2).interiorOpens _)).toInterior.boundaryMaslovIndex
        (Ψ.comp (.inclusion
          (boundary_scalarRegularSublevel_eq_sublevelBoundary h0 hn (by simp) hg).subset)) := by
  let := scalarRegularSublevelChartedSpace (hg.of_le (by simp)) h0 hn
  have := isManifold_scalarRegularSublevel h0 hn (m := ∞) (by simp) hg
  have := hg.continuous.compactSpace_setOfPred_le 0
  let S := {x | g x ≤ 0}
  let U : TopologicalSpace.Opens M := hg.continuous.sublevelOpens 0
  have hint := interior_scalarRegularSublevel_eq_range_inclusion h0 hn (m := ∞) (by simp) hg
  -- The charted interior of `{g ≤ 0}` is the open set `{g < 0}` of `M`.
  let φ : (𝓡∂ 2).interior S ≃ₜ U :=
    (Homeomorph.setCongr hint).trans
      (hg.continuous.isOpenEmbedding_inclusion_preimage_Iio 0).isEmbedding.toHomeomorph.symm
  have hφ (p : (𝓡∂ 2).interior S) : ((φ p : M)) = ((p : S) : M) :=
    congrArg (fun z ↦ (((z : range _) : S) : M))
      ((hg.continuous.isOpenEmbedding_inclusion_preimage_Iio 0).isEmbedding.toHomeomorph
        |>.apply_symm_apply (Homeomorph.setCongr hint p))
  -- The interior is charted on `ℝ²` and `U` on `EM`; to compare the orientations on one model,
  -- chart `U` on `ℝ²` as well, through a linear isomorphism `EM ≃L[ℝ] ℝ²`. Any such atlas
  -- will do, since the statement does not mention it.
  have hn2 : Module.finrank ℝ EM = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) :=
    hn.trans finrank_euclideanSpace_fin.symm
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) U := ChartedSpace.ofFinrankEq U hn2
  -- The orientation of `U` restricted from `o`, read on `ℝ²`, pulls back along `φ` to that of
  -- the interior, since `φ` followed by the inclusion of `U` is the inclusion of the interior.
  have hA : (((o.toHomologicalOrientation hn).comap U.isOpenEmbedding').changeModel _ hn2).comap
      φ.isOpenEmbedding = ((o.scalarRegularSublevel (hg.of_le (by simp)) h0 hn).restrict
        ((𝓡∂ 2).interiorOpens _)).toInterior.toHomologicalOrientation
          finrank_euclideanSpace_fin := by
    rw [comap_toHomologicalOrientation hn U.isOpenEmbedding'
      (o.isOrientationPreservingAt_restrict U)]
    refine comap_changeModel_toHomologicalOrientation _ hn φ.isOpenEmbedding (fun x ↦ ?_) hn2
    refine (isOrientationPreservingAt_restrict_iff_subtype_val_comp _ _ _ _).2 ?_
    rw [show Subtype.val ∘ φ = (Subtype.val : S → M) ∘ Subtype.val from funext hφ]
    exact (isOrientationPreservingAt_scalarRegularSublevel _ _ _ _ _).comp
      (isOrientationPreservingAt_subtypeVal_toInterior _ x)
  -- Both sides are the boundary Maslov index on `{g ≤ 0}`, for interiors identified by `φ`.
  rw [HomologicalOrientation.sublevelBoundaryMaslovIndex_def, boundaryMaslovIndex_def, ← hA,
    ← HomologicalOrientation.boundaryMaslovIndex_changeModel (h := hn2)
      (hF := finrank_euclideanSpace_fin)]
  refine (HomologicalOrientation.boundaryMaslovIndex_comp_homeomorph (h := Homeomorph.refl S)
    (φ := φ) (hφ := ?_) (g := .inclusion fun z hz ↦ ?_) (hg := fun _ ↦ rfl) (Ψ := Ψ) ..).symm
  · exact funext fun p ↦ Subtype.ext (hφ p).symm
  · -- The identity of `{g ≤ 0}` maps the complement of one interior to that of the other.
    rwa [← hint, ← Subtype.range_coe (s := (𝓡∂ 2).interior S)]

end TauCeti.Manifold.Orientation

/-! ### The splitting formula for complex frames -/

namespace SymplecticGeometry.Bundle

open _root_.Bundle Module TauCeti
open scoped Manifold ContDiff

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type} [TopologicalSpace M] [ChartedSpace EM M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ, EM) ∞ M] {g : M → ℝ}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace G E)] [FiberBundle G E] [VectorBundle ℂ G E]

/-- **The splitting formula for the first Chern number.** Let `M` be a closed smooth surface
oriented by `oM`, and `g : M → ℝ` smooth with regular value `0`, splitting `M` into
`Σ₁ = {g ≤ 0}` and `Σ₂ = {g ≥ 0}`. Let `E` be a complex vector bundle over `M` with model `G`,
`Φ₁` a frame of `E` over `Σ₁` and `Φ₂` a frame over `Σ₂` (continuous families of isomorphisms
`G ≃L[ℂ] E x`). Then the first Chern number of `E` is the boundary degree on `Σ₁`, whose interior
`{g < 0}` carries the orientation restricted from `oM`, of any continuous `u` from the boundary
`Σ₁ ∖ {g < 0}` of `Σ₁` to the circle equal there to the normalized complex determinant of the
transition `(Φ₁ x)⁻¹ ∘ Φ₂ x`. -/
theorem chernNumber_eq_boundaryDegree_normalizedDet
    (oM : HomologicalOrientation M EM 2) (hn : finrank ℝ EM = 2)
    (hg : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ) ∞ g) (h0 : IsRegularValue 𝓘(ℝ, EM) 𝓘(ℝ) g 0)
    {Φ₁ : ∀ x : {x | g x ≤ 0}, G ≃L[ℂ] E x}
    (hΦ₁ : Continuous fun q : {x | g x ≤ 0} × G ↦ TotalSpace.mk' G (q.1 : M) (Φ₁ q.1 q.2))
    {Φ₂ : ∀ x : g ⁻¹' Ici 0, G ≃L[ℂ] E x}
    (hΦ₂ : Continuous fun q : g ⁻¹' Ici 0 × G ↦ TotalSpace.mk' G (q.1 : M) (Φ₂ q.1 q.2))
    {u : C(↥(hg.continuous.sublevelBoundary 0), Circle)}
    (hu : ∀ (z : ↥(hg.continuous.sublevelBoundary 0))
      (hz : ((z : {x | g x ≤ 0}) : M) ∈ g ⁻¹' Ici 0),
      u z = ((Φ₂ ⟨_, hz⟩).trans (Φ₁ z).symm).normalizedDet) :
    chernNumber oM hn G E = oM.sublevelBoundaryDegree hn hg h0 u := by
  let j₁ : ↥(hg.continuous.sublevelBoundary 0) → {x | g x ≤ 0} := Subtype.val
  let j₂ : ↥(hg.continuous.sublevelBoundary 0) → g ⁻¹' Ici 0 :=
    fun z ↦ ⟨_, hg.continuous.mem_preimage_Ici_of_mem_sublevelBoundary z.property⟩
  -- The determinants of the two frames are nowhere vanishing sections of the determinant line
  -- over `{g ≤ 0}` and over `{g ≥ 0}`; on the boundary the second is the first times the
  -- determinant of the transition.
  rw [chernNumber_def, firstChernClass_def, lineFirstChernClass_def]
  refine VectorBundleOrientation.evalFundamentalClass_complexEulerClass_eq_boundaryDegree
    (finrank_self ℂ) oM hn hg h0
    (σ := fun x ↦ DetBundle.ofFrame (Φ₁ x : G ≃ₗ[ℂ] E x))
    (DetBundle.continuous_totalSpaceMk_ofFrame hΦ₁) (fun x ↦ DetBundle.ofFrame_ne_zero _)
    (s := fun x ↦ DetBundle.ofFrame (Φ₂ x : G ≃ₗ[ℂ] E x))
    (DetBundle.continuous_totalSpaceMk_ofFrame hΦ₂) (fun x ↦ DetBundle.ofFrame_ne_zero _)
    (c := fun z ↦ LinearMap.det
      (((Φ₂ (j₂ z)).trans (Φ₁ (j₁ z)).symm).toLinearEquiv : G →ₗ[ℂ] G))
    (fun z _ ↦ DetBundle.ofFrame_eq_det_smul _ _) fun z ↦ ?_
  rw [hu z (hg.continuous.mem_preimage_Ici_of_mem_sublevelBoundary z.property),
    ContinuousLinearEquiv.coe_normalizedDet]

/-! ### The splitting formula for symplectic frames -/

section Symplectic

open Matrix

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] {n : ℕ∞}
  [ContMDiffVectorBundle n F V 𝓘(ℝ, EM)] {σ : ContMDiffTwoForm 𝓘(ℝ, EM) n F V}
  {κ : Type*} [Fintype κ] [DecidableEq κ]

variable (G) in
/-- **The splitting formula for symplectic frames.** Let `M` be a closed smooth surface oriented
by `oM`, and `g : M → ℝ` smooth with regular value `0`, splitting `M` into `Σ₁ = {g ≤ 0}` and
`Σ₂ = {g ≥ 0}`. Let `σ` be a two-form on a smooth vector bundle `V` over `M`, and `Φ₁`, `Φ₂`
symplectic frames of `V` over `Σ₁` and over `Σ₂`: linear isomorphisms `StdSpace κ ≃ V x`,
continuous as maps to the total space, with `σ(Φ v, Φ w) = σ₀(v, w)` for the standard form
`σ₀ = stdForm κ`. Let `Ψ` be a continuous map from the boundary of `Σ₁` to the symplectic group
with `Φ₂ = Φ₁ ∘ Ψ` there. Then the first Chern number of `(V, σ)` is the boundary Maslov index
of `Ψ` on `Σ₁`, whose interior `{g < 0}` carries the orientation restricted from `oM`.

Milestone: *First Chern number of symplectic vector bundles over surfaces*. -/
theorem symplecticChernNumber_eq_boundaryMaslovIndex
    [Fact (finrank ℝ F = 2 * finrank ℂ G)]
    (oM : HomologicalOrientation M EM 2) (hn : finrank ℝ EM = 2)
    (hg : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ) ∞ g) (h0 : IsRegularValue 𝓘(ℝ, EM) 𝓘(ℝ) g 0)
    {Φ₁ : ∀ x : {x | g x ≤ 0}, StdSpace κ ≃L[ℝ] V x}
    (hΦ₁ : Continuous fun q : {x | g x ≤ 0} × StdSpace κ ↦
      TotalSpace.mk' F (q.1 : M) (Φ₁ q.1 q.2))
    (hΦ₁σ : ∀ (x : {x | g x ≤ 0}) v w, σ.bilinFormAt x (Φ₁ x v) (Φ₁ x w) = stdForm κ v w)
    {Φ₂ : ∀ x : g ⁻¹' Ici 0, StdSpace κ ≃L[ℝ] V x}
    (hΦ₂ : Continuous fun q : g ⁻¹' Ici 0 × StdSpace κ ↦
      TotalSpace.mk' F (q.1 : M) (Φ₂ q.1 q.2))
    (hΦ₂σ : ∀ (x : g ⁻¹' Ici 0) v w, σ.bilinFormAt x (Φ₂ x v) (Φ₂ x w) = stdForm κ v w)
    (Ψ : C(↥(hg.continuous.sublevelBoundary 0), GLSymplectic κ ℝ))
    (hΨ : ∀ (z : ↥(hg.continuous.sublevelBoundary 0)) v,
      Φ₂ ⟨_, hg.continuous.mem_preimage_Ici_of_mem_sublevelBoundary z.property⟩ v =
      Φ₁ z (toEuclideanLin (Ψ z : GL (κ ⊕ κ) ℝ) v)) :
    symplecticChernNumber oM hn G σ = oM.sublevelBoundaryMaslovIndex hn hg h0 Ψ := by
  -- Every fibre carries one of the symplectic frames.
  have hframe (x : M) : ∃ Θ : StdSpace κ ≃L[ℝ] V x,
      ∀ v w, σ.bilinFormAt x (Θ v) (Θ w) = stdForm κ v w := by
    by_cases hx : g x ≤ 0
    · exact ⟨Φ₁ ⟨x, hx⟩, hΦ₁σ ⟨x, hx⟩⟩
    · exact ⟨Φ₂ ⟨x, (not_le.1 hx).le⟩, hΦ₂σ ⟨x, (not_le.1 hx).le⟩⟩
  rcases isEmpty_or_nonempty M with hM | hM
  · -- Over the empty surface any frames will do.
    obtain ⟨J, hJ⟩ := (ContMDiffTwoForm.isNondegenerate_of_forall_exists (stdForm κ)
      fun x ↦ (hframe x).elim fun Θ hΘ ↦ ⟨Θ.toLinearEquiv, hΘ⟩).exists_compatible
    rw [HomologicalOrientation.sublevelBoundaryMaslovIndex_eq_sublevelBoundaryDegree,
      symplecticChernNumber_eq_chernNumber oM hn G hJ.tames]
    exact chernNumber_eq_boundaryDegree_normalizedDet oM hn hg h0
      (Φ₁ := fun x ↦ isEmptyElim (x : M)) (Φ₂ := fun x ↦ isEmptyElim (x : M))
      continuous_of_discreteTopology continuous_of_discreteTopology
      fun z ↦ isEmptyElim ((z : {x | g x ≤ 0}) : M)
  -- Otherwise `σ` is compatible with some `J`, and `κ → ℂ` is a complex model of `(V, J)`.
  obtain ⟨J, _, hJ, hJσ⟩ := exists_compatible_symplecticChernNumber_eq_chernNumber oM hn G hframe
  -- Complex frames of `(V, J)` from the symplectic frames, by changes of frame `P` and `P'`.
  obtain ⟨P, Θ₁, hP, hΘ₁, hΘ₁Φ⟩ :=
    hJ.exists_continuous_GLSymplectic_complexFrame (f := ((↑) : {x | g x ≤ 0} → M)) hΦ₁ hΦ₁σ
  obtain ⟨P', Θ₂, hP', hΘ₂, hΘ₂Φ⟩ :=
    hJ.exists_continuous_GLSymplectic_complexFrame (f := ((↑) : g ⁻¹' Ici 0 → M)) hΦ₂ hΦ₂σ
  -- On the boundary the new transition is `P⁻¹ Ψ P'`.
  let Pinv : C(↥(hg.continuous.sublevelBoundary 0), GLSymplectic κ ℝ) :=
    ((⟨P, hP⟩ : C({x | g x ≤ 0}, GLSymplectic κ ℝ))⁻¹).comp
      ⟨Subtype.val, continuous_subtypeVal⟩
  let Pout : C(↥(hg.continuous.sublevelBoundary 0), GLSymplectic κ ℝ) :=
    (⟨P', hP'⟩ : C(g ⁻¹' Ici 0, GLSymplectic κ ℝ)).comp
      ⟨fun z ↦ ⟨_, hg.continuous.mem_preimage_Ici_of_mem_sublevelBoundary z.property⟩,
        (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  -- By the complex formula, the number is the boundary Maslov index of `P⁻¹ Ψ P'`. The term of
  -- `P⁻¹` vanishes since `P⁻¹` is defined on all of `Σ₁`, and that of `P'` since `P'` is defined
  -- on all of `Σ₂`.
  rw [hJσ, chernNumber_eq_boundaryDegree_normalizedDet oM hn hg h0 hΘ₁ hΘ₂
      (u := maslovPhaseMap.comp (Pinv * Ψ * Pout)) fun z hz ↦ ?_,
    ← HomologicalOrientation.sublevelBoundaryMaslovIndex_eq_sublevelBoundaryDegree,
    HomologicalOrientation.sublevelBoundaryMaslovIndex_mul,
    HomologicalOrientation.sublevelBoundaryMaslovIndex_mul,
    oM.sublevelBoundaryMaslovIndex_eq_zero_of_extend_Iic hn hg h0
      ((⟨P, hP⟩ : C({x | g x ≤ 0}, GLSymplectic κ ℝ))⁻¹) fun _ ↦ by
        simp only [Pinv, ContinuousMap.comp_apply, ContinuousMap.coe_mk],
    oM.sublevelBoundaryMaslovIndex_eq_zero_of_extend_Ici hn hg h0 (Ψ := Pout) ⟨P', hP'⟩ fun _ ↦ by
      simp only [Pout, ContinuousMap.comp_apply, ContinuousMap.coe_mk],
    zero_add, add_zero]
  -- The Maslov phase of the transition is the normalized determinant of the complex transition.
  simp only [Pinv, Pout, ContinuousMap.comp_apply, maslovPhaseMap_apply, mul_apply,
    inv_apply, ContinuousMap.coe_mk]
  exact J.toContinuousComplexStructure.maslovPhase_inv_mul_mul_eq_normalizedDet (hΘ₁Φ z)
    (hΘ₂Φ ⟨_, hz⟩) (hΨ z)

variable (G) in
/-- **The splitting formula as a sum over boundary loops.** Let `M` be a closed smooth surface
with a smooth orientation `o`, and `g : M → ℝ` smooth with regular value `0`, splitting `M` into
`Σ₁ = {g ≤ 0}` and `Σ₂ = {g ≥ 0}`. Let `σ` be a two-form on a smooth vector bundle `V` over `M`,
`Φ₁`, `Φ₂` symplectic frames of `V` over `Σ₁` and over `Σ₂`, and `Ψ` a continuous map from the
boundary of `Σ₁` to the symplectic group with `Φ₂ = Φ₁ ∘ Ψ` there, as in
`symplecticChernNumber_eq_boundaryMaslovIndex`. Give `Σ₁` Tau Ceti's structure of a smooth
surface with boundary, oriented by `o.scalarRegularSublevel`, and let `φ i : Circle → ∂Σ₁` be
finitely many open embeddings with pairwise disjoint ranges that cover `∂Σ₁`, each preserving
orientation from `circleOrientation` to the boundary orientation of `Σ₁`: the loops `φ i` run
once around the components of `g⁻¹(0)` in the direction that `Σ₁` induces. Then the first Chern
number of `(V, σ)`, for the homological orientation of `o`, is `∑ i, maslovIndex γᵢ`, where `γᵢ`
is the loop `t ↦ Ψ (φ i (exp (2πit)))`.

Such loops exist (`TauCeti.exists_circle_parametrization_boundary_isOrientationPreservingAt`).

Milestone: *First Chern number of symplectic vector bundles over surfaces*. -/
theorem symplecticChernNumber_eq_sum_maslovIndex
    [Fact (finrank ℝ F = 2 * finrank ℂ G)]
    (o : Manifold.Orientation 𝓘(ℝ, EM) M (Fin 2)) (hn : finrank ℝ EM = 2)
    (hg : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ) ∞ g) (h0 : IsRegularValue 𝓘(ℝ, EM) 𝓘(ℝ) g 0)
    {Φ₁ : ∀ x : {x | g x ≤ 0}, StdSpace κ ≃L[ℝ] V x}
    (hΦ₁ : Continuous fun q : {x | g x ≤ 0} × StdSpace κ ↦
      TotalSpace.mk' F (q.1 : M) (Φ₁ q.1 q.2))
    (hΦ₁σ : ∀ (x : {x | g x ≤ 0}) v w, σ.bilinFormAt x (Φ₁ x v) (Φ₁ x w) = stdForm κ v w)
    {Φ₂ : ∀ x : g ⁻¹' Ici 0, StdSpace κ ≃L[ℝ] V x}
    (hΦ₂ : Continuous fun q : g ⁻¹' Ici 0 × StdSpace κ ↦
      TotalSpace.mk' F (q.1 : M) (Φ₂ q.1 q.2))
    (hΦ₂σ : ∀ (x : g ⁻¹' Ici 0) v w, σ.bilinFormAt x (Φ₂ x v) (Φ₂ x w) = stdForm κ v w)
    (Ψ : C(↥(hg.continuous.sublevelBoundary 0), GLSymplectic κ ℝ))
    (hΨ : ∀ (z : ↥(hg.continuous.sublevelBoundary 0)) v,
      Φ₂ ⟨_, hg.continuous.mem_preimage_Ici_of_mem_sublevelBoundary z.property⟩ v =
      Φ₁ z (toEuclideanLin (Ψ z : GL (κ ⊕ κ) ℝ) v))
    {ι : Type*} [Fintype ι] :
    letI := scalarRegularSublevelChartedSpace (hg.of_le (by simp)) h0 hn
    haveI := isManifold_scalarRegularSublevel h0 hn (m := ∞) (by simp) hg
    ∀ φ : ι → C(Circle, (𝓡∂ 2).boundary {x | g x ≤ 0}), (∀ i, IsOpenEmbedding (φ i)) →
      (∀ i z, Manifold.Orientation.IsOrientationPreservingAt circleOrientation
        (boundaryOrientation (o.scalarRegularSublevel (hg.of_le (by simp)) h0 hn)) (φ i) z) →
      (Pairwise fun i k ↦ Disjoint (range (φ i)) (range (φ k))) →
      (∀ z, ∃ i, z ∈ range (φ i)) →
      symplecticChernNumber (o.toHomologicalOrientation hn) hn G σ =
        ∑ i, maslovIndex ((Ψ.comp (.inclusion
          (boundary_scalarRegularSublevel_eq_sublevelBoundary h0 hn (by simp) hg).subset)).comp
            (φ i)).toBasedLoop := by
  let := scalarRegularSublevelChartedSpace (hg.of_le (by simp)) h0 hn
  have := isManifold_scalarRegularSublevel h0 hn (m := ∞) (by simp) hg
  have := hg.continuous.compactSpace_setOfPred_le 0
  intro φ hφ hφo hdisj hcover
  rw [symplecticChernNumber_eq_boundaryMaslovIndex G _ hn hg h0 hΦ₁ hΦ₁σ hΦ₂ hΦ₂σ Ψ hΨ,
    Manifold.Orientation.sublevelBoundaryMaslovIndex_toHomologicalOrientation]
  exact Manifold.Orientation.boundaryMaslovIndex_restrict_eq_sum _ φ hφ hφo hdisj hcover _

end Symplectic

end SymplecticGeometry.Bundle

end
