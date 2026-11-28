/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.DeRham.RiemannSphere
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.MapFiber
public import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import SymplecticGeometry.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import TauCeti.Topology.CWComplex.Classical.Sphere.Basic

/-!
# De Rham cohomology of oriented 2-sphere bundles

Let `proj : M → B` be a map with a smooth atlas `A` of trivializations with model fibre the
Riemann sphere `OnePoint ℂ`, and let `Θ` be a closed `2`-form on `M` whose integral over every
fibre is `1`: its pull-back along the fibre inclusion `Bundle.Trivialization.fiberInclusionMap` of
every chart of `A`, over every point of the chart's base set, has integral `1` for the orientation
`complexCurveOrientation ℂ (OnePoint ℂ)`. This file proves the hypotheses on the fibre of the
de Rham Leray–Hirsch theorem `TopCat.lerayHirsch_deRhamHom_bijective` for such a bundle, in
degrees `d ≤ 2`, for the family of classes `sphereBundleClasses Θ`: the class of the constant `1`
in degree `0`, no class in degree `1`, and the class of `Θ` in degree `2`.

* The hypothesis `hF`, that the real singular homology of the fibre is finite-dimensional, is
  Tau Ceti's `TauCeti.finite_singularHomology_of_finiteCWType` for `OnePoint ℂ`, which has finite
  CW type by Tau Ceti's instance `TauCeti.finiteCWType_onePoint`; the `example` at the end of the
  file checks that it has the form `TopCat.lerayHirsch_deRhamHom_bijective` asks for.
* The hypothesis `hc` is
  `linearIndependent_map_fiberInclusionMap_sphereBundleClasses_and_top_le_span`. It follows from
  `linearIndependent_map_sphereBundleClasses_and_top_le_span`, which holds for every smooth map
  `f : OnePoint ℂ → M` along which `Θ` pulls back to a form of nonzero integral: the class of `1`
  pulls back to that of `1` (`TauCeti.deRhamCohomology.map_const`), which spans the line
  `H⁰_dR(OnePoint ℂ)`; `H¹_dR(OnePoint ℂ)` vanishes (`TauCeti.rank_deRhamCohomology_onePoint`);
  and a class of nonzero integral spans the line `H²_dR(OnePoint ℂ)`
  (`TauCeti.span_singleton_mk_eq_top_of_integralTopForm_ne_zero_onePoint`).

The fibre condition is asked of each chart and each point. When the coordinate changes of the
atlas preserve the orientation, it holds for all of them once it holds for one chart over each
point (`Bundle.Trivialization.map_fiberInclusionMap_eq_comp`); that is not needed here.

## Main definitions

* `sphereBundleClasses Θ`: the classes `1` and `[Θ]`, indexed by degree.

## Main results

* `linearIndependent_map_sphereBundleClasses_and_top_le_span`: along a smooth map from
  `OnePoint ℂ` that pulls `Θ` back to a form of nonzero integral, the classes
  `sphereBundleClasses Θ` pull back to a basis of `H^d_dR(OnePoint ℂ)` for every `d ≤ 2`.
* `linearIndependent_map_fiberInclusionMap_sphereBundleClasses_and_top_le_span`: the same along
  every fibre inclusion of a smooth atlas, when `Θ` has integral `1` over every fibre; this is
  the hypothesis `hc` of `TopCat.lerayHirsch_deRhamHom_bijective`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Theorem 4D.1
  (Leray–Hirsch).
* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §14.
* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.2.
-/

public section

open Module Bundle CategoryTheory MonoidalCategory TauCeti
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold IM 2 M]

/-- The de Rham classes of an oriented `2`-sphere bundle `M` with a closed `2`-form `Θ` that enter
the Leray–Hirsch theorem, indexed by degree: in degree `0` the class of the constant `1`, in
degree `2` the class of `Θ`, and none in the other degrees. -/
noncomputable def sphereBundleClasses (Θ : closedForms IM M 2) :
    ∀ d, Fin (if d = 0 ∨ d = 2 then 1 else 0) → deRhamCohomology IM M d
  | 0, _ => deRhamCohomology.const IM M 1
  | 1, i => i.elim0
  | 2, _ => deRhamCohomology.mk IM 2 Θ
  | _ + 3, i => i.elim0

/-- In degree `0`, `sphereBundleClasses Θ` is the class of the constant `1`. -/
@[simp]
theorem sphereBundleClasses_zero (Θ : closedForms IM M 2) (i) :
    sphereBundleClasses Θ 0 i = deRhamCohomology.const IM M 1 :=
  (rfl)

/-- In degree `2`, `sphereBundleClasses Θ` is the class of `Θ`. -/
@[simp]
theorem sphereBundleClasses_two (Θ : closedForms IM M 2) (i) :
    sphereBundleClasses Θ 2 i = deRhamCohomology.mk IM 2 Θ :=
  (rfl)

/-- Let `f : OnePoint ℂ → M` be smooth, and `Θ` a closed `2`-form on `M` whose pull-back along `f`
has nonzero integral over the Riemann sphere, oriented by its complex structure. Then in every
degree `d ≤ 2` the classes `sphereBundleClasses Θ d` pull back along `f` to a basis of
`H^d_dR(OnePoint ℂ)`. -/
theorem linearIndependent_map_sphereBundleClasses_and_top_le_span {f : OnePoint ℂ → M}
    (hf : ContMDiff 𝓘(ℝ, ℂ) IM ∞ f) (Θ : closedForms IM M 2)
    (hΘ : integralTopForm (complexCurveOrientation ℂ (OnePoint ℂ))
      (SmoothForm.mpullback f hf Θ.val).val ≠ 0) {d : ℕ} (hd : d ≤ 2) :
    LinearIndependent ℝ (fun i ↦ deRhamCohomology.map f hf d (sphereBundleClasses Θ d i)) ∧
      ⊤ ≤ Submodule.span ℝ
        (Set.range fun i ↦ deRhamCohomology.map f hf d (sphereBundleClasses Θ d i)) := by
  interval_cases d
  · have hne : deRhamCohomology.const 𝓘(ℝ, ℂ) (OnePoint ℂ) 1 ≠ 0 := by
      rw [← map_zero (deRhamCohomology.const 𝓘(ℝ, ℂ) (OnePoint ℂ))]
      exact deRhamCohomology.const_injective.ne one_ne_zero
    have : Unique (Fin (if 0 = 0 ∨ 0 = 2 then 1 else 0)) := by
      simp only [true_or, ↓reduceIte]
      infer_instance
    simp only [sphereBundleClasses_zero, deRhamCohomology.map_const]
    refine ⟨(linearIndependent_subsingleton_index_iff _).2 fun _ ↦ hne, ?_⟩
    rw [Set.range_const,
      (finrank_eq_one_iff_of_ne_zero _ hne).1 (finrank_deRhamCohomology_zero _ _)]
  · have : IsEmpty (Fin (if 1 = 0 ∨ 1 = 2 then 1 else 0)) := by
      simp only [one_ne_zero, OfNat.one_ne_ofNat, or_self, ↓reduceIte]
      infer_instance
    have : Subsingleton (deRhamCohomology 𝓘(ℝ, ℂ) (OnePoint ℂ) 1) :=
      rank_zero_iff.1 (by rw [rank_deRhamCohomology_onePoint]; simp)
    exact ⟨linearIndependent_empty_type, by simp [Subsingleton.elim _ ⊥]⟩
  · have hne : deRhamCohomology.mk 𝓘(ℝ, ℂ) 2 (closedForms.mpullback f hf 2 Θ) ≠ 0 := by
      intro h
      apply hΘ
      simpa [deRhamCohomology.integral_mk] using
        congrArg (deRhamCohomology.integral (complexCurveOrientation ℂ (OnePoint ℂ))) h
    have : Unique (Fin (if 2 = 0 ∨ 2 = 2 then 1 else 0)) := by
      simp only [OfNat.ofNat_ne_zero, or_true, ↓reduceIte]
      infer_instance
    simp only [sphereBundleClasses_two, deRhamCohomology.map_mk]
    refine ⟨(linearIndependent_subsingleton_index_iff _).2 fun _ ↦ hne, ?_⟩
    rw [Set.range_const, span_singleton_mk_eq_top_of_integralTopForm_ne_zero_onePoint _
      (by simpa using hΘ)]

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B] {proj : M → B} {A : MapFiber.Atlas (OnePoint ℂ) proj}

/-- **The fibre hypothesis of Leray–Hirsch for an oriented `2`-sphere bundle.** Let `A` be a
smooth atlas of `proj : M → B` with model fibre `OnePoint ℂ`, and `Θ` a closed `2`-form on `M`
whose pull-back along the fibre inclusion of every chart of `A`, over every point of its base
set, has integral `1` over the Riemann sphere, oriented by its complex structure. Then along each
of these fibre inclusions, the classes `sphereBundleClasses Θ d` pull back to a basis of
`H^d_dR(OnePoint ℂ)` for every `d ≤ 2`. This is the hypothesis `hc` of
`TopCat.lerayHirsch_deRhamHom_bijective` for the trivializations of `A`. -/
theorem linearIndependent_map_fiberInclusionMap_sphereBundleClasses_and_top_le_span
    (hA : A.IsContMDiff ∞ IB 𝓘(ℝ, ℂ) IM) (Θ : closedForms IM M 2)
    (hΘ : ∀ j x (hx : x ∈ (A.trivAt j).baseSet),
      integralTopForm (complexCurveOrientation ℂ (OnePoint ℂ))
        (SmoothForm.mpullback _ ((A.trivAt j).contMDiff_fiberInclusionMap
          (hA.contMDiffOn_trivAt_symm j) hx) Θ.val).val = 1)
    (j : B) {x : B} (hx : x ∈ (A.trivAt j).baseSet) {d : ℕ} (hd : d ≤ 2) :
    LinearIndependent ℝ (fun i ↦ deRhamCohomology.map ((A.trivAt j).fiberInclusionMap hx)
        ((A.trivAt j).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm j) hx) d
        (sphereBundleClasses Θ d i)) ∧
      ⊤ ≤ Submodule.span ℝ (Set.range fun i ↦ deRhamCohomology.map
        ((A.trivAt j).fiberInclusionMap hx)
        ((A.trivAt j).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm j) hx) d
        (sphereBundleClasses Θ d i)) :=
  linearIndependent_map_sphereBundleClasses_and_top_le_span _ Θ
    (by rw [hΘ j x hx]; exact one_ne_zero) hd

/-- The hypothesis `hF` of `TopCat.lerayHirsch_deRhamHom_bijective` for the fibre `OnePoint ℂ`:
its real singular homology is finite-dimensional in every degree, since it has finite CW type. -/
example (d : ℕ) : Module.Finite ℝ
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) d).obj
      (𝟙_ (ModuleCat.{0} ℝ))).obj (TopCat.of (OnePoint ℂ))) :=
  finite_singularHomology_of_finiteCWType _ _ d

end SymplecticGeometry

end
