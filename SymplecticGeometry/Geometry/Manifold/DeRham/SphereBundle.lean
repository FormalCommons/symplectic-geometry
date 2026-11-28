/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.DeRham.RiemannSphere
public import TauCeti.Geometry.Manifold.DeRham.DegreeZero
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.MapFiber
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Defs
public import TauCeti.Geometry.Manifold.SmoothSingular.SingularCohomology
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.StructureGroup
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.FiberIntegral.Basic
import SymplecticGeometry.Geometry.Manifold.FiberBundle.LerayHirsch
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.FiberIntegral.Calculus
import SymplecticGeometry.Geometry.Manifold.DeRham.Integration.Bijective
import SymplecticGeometry.Geometry.Manifold.DeRham.Basic
import SymplecticGeometry.Geometry.Manifold.DeRham.DegreeZero
import SymplecticGeometry.Geometry.Manifold.SmoothSingular.DeRham.DegreeZero
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv
import TauCeti.Geometry.Manifold.Topology
public import SymplecticGeometry.Geometry.Manifold.DeRham.GoodCover.Basic
import SymplecticGeometry.Geometry.Manifold.DeRham.Map
import SymplecticGeometry.Geometry.Manifold.DeRham.PoincarePairing.Nondegenerate
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Integration.Prod
import SymplecticGeometry.Geometry.Manifold.FiberBundle.Integration
import TauCeti.Geometry.Manifold.DeRham.Integration.Surjective
import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
import TauCeti.Geometry.Manifold.DeRham.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Geometry.Manifold.DifferentialForm.Support
import TauCeti.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.Orientation.OpenSubset

/-!
# De Rham cohomology of oriented 2-sphere bundles

Let `proj : M → B` be a map with a smooth atlas `A` of trivializations with model fibre the
Riemann sphere `OnePoint ℂ`, and let `Θ` be a closed `2`-form on `M`. This file proves the
hypotheses on the fibre of the de Rham Leray–Hirsch theorem `TopCat.lerayHirsch_deRhamHom_bijective`
for such a bundle, in degrees `d ≤ 2`, for the family of classes `sphereBundleClasses Θ`: the class
of the constant `1` in degree `0`, no class in degree `1`, and the class of `Θ` in degree `2`.

* The hypothesis `hF`, that the real singular homology of the fibre is finite-dimensional, is
  Tau Ceti's `TauCeti.finite_singularHomology_of_finiteCWType` for `OnePoint ℂ`, which has finite
  CW type by Tau Ceti's instance `TauCeti.finiteCWType_onePoint`; the `example` that follows
  `linearIndependent_map_sphereBundleClasses_and_top_le_span` checks that it has the form
  `TopCat.lerayHirsch_deRhamHom_bijective` asks for.
* The hypothesis `hc`, at a chart of `A` and a point of its base set, is
  `linearIndependent_map_sphereBundleClasses_and_top_le_span` applied to the fibre inclusion
  `Bundle.Trivialization.fiberInclusionMap` of that chart at that point, whenever `Θ` pulls back
  along it to a form of nonzero integral for the orientation
  `complexCurveOrientation ℂ (OnePoint ℂ)`. That lemma holds for every smooth map
  `f : OnePoint ℂ → M` along which `Θ` pulls back to a form of nonzero integral: the class of `1`
  pulls back to that of `1` (`TauCeti.deRhamCohomology.map_const`), which spans the line
  `H⁰_dR(OnePoint ℂ)`; `H¹_dR(OnePoint ℂ)` vanishes (`TauCeti.rank_deRhamCohomology_onePoint`);
  and a class of nonzero integral spans the line `H²_dR(OnePoint ℂ)`
  (`TauCeti.span_singleton_mk_eq_top_of_integralTopForm_ne_zero_onePoint`).

Over a compact connected base `B`, and for `Θ` of integral `1` along every fibre inclusion of a
chart of `A` (`HasFiberIntegralOne hA Θ`), the file then computes `H²_dR(M)`. Finitely many
charts of `A` cover `B`, and `TopCat.lerayHirsch_deRhamHom_bijective` gives the bijectivity of
the Leray–Hirsch map in degrees `≤ 2`
(`bijective_lerayHirsch_deRhamHom_sphereBundleClasses`). In degree `2` it identifies `H²(M; ℝ)` with
`H²(B; ℝ) ⊕ H⁰(B; ℝ)`, through `a ⊕ b ↦ proj^* a + proj^* b ⌣ deRhamHom [Θ]`, as the class of
`1` is the unit (`TauCeti.deRhamHom_const_one`,
`TopCat.singularCup_singularCohomologyZeroOne_right`). As `B` is connected, `H⁰(B; ℝ)` is spanned
by the unit
(`TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne`), and the de Rham theorem
on `M` and on `B` (`TauCeti.bijective_deRhamHom`, `TauCeti.deRhamHom_map`) shows that every class
of `H²_dR(M)` is `c • [Θ] + proj^* y`. Restricting to a fibre, where `proj^* y` vanishes
(`TauCeti.deRhamCohomology.map_const_eq_zero`), gives `c` as an integral over the fibre, and the
pull-back is injective, since the Leray–Hirsch map is injective in degree `2` and the class of
`1` is among the classes
(`TauCeti.deRhamCohomology.map_injective_of_lerayHirsch_injective`). Together these
make `(c, y) ↦ c • [Θ] + proj^* y : ℝ × H²_dR(B) → H²_dR(M)` a bijection
(`bijective_toSpanSingleton_coprod_map`). When `B` is moreover a boundaryless oriented surface,
of dimension `2`, a class of `H²_dR(B)` is determined by its integral
(`TauCeti.deRhamCohomology.injective_integral`), and `H²_dR(B)` is a line
(`TauCeti.finrank_deRhamCohomology_top`).

Finally, for `M` compact and oriented by an `oM` that a chart of `A` carries to the product of
an orientation `oB` of the surface `B` and `complexCurveOrientation ℂ (OnePoint ℂ)`, the file
computes `∫_M Θ ∧ proj^* β = c ∫_B β` when `Θ` has integral `c` along the fibre inclusions of
that chart. Since
`H²_dR(B)` is detected by integration, and the left side only sees the class of `β`
(`TauCeti.integralTopForm_wedge_eq_of_sub_mem_exactForms_right`), it is enough to take for `β` a
form of integral `1` (`TauCeti.exists_compactlySupportedClosedForms_integralTopForm_eq_one`)
supported in a smoothly contractible open set `U` of a base set
(`exists_mem_subset_isSmoothlyContractible`). The integral over `M` is then one over `U × F`
(`Bundle.Trivialization.integralTopForm_mpullback_symm_comp_prodMap`). There the pull-back of `Θ`
differs by an exact form from the pull-back of its restriction to one fibre
(`TauCeti.SmoothForm.sub_mpullback_snd_mpullback_prodMk_mem_exactForms`), which does not change
the integral (`TauCeti.integralTopForm_wedge_eq_zero_of_mem_exactForms`), and the integral of the
remaining product form splits (`TauCeti.integralTopForm_wedge_mpullback_fst_snd`).

## Main definitions

* `sphereBundleClasses Θ`: the classes `1` and `[Θ]`, indexed by degree.
* `fiberInclusionIntegral hA hb α`: the integral of a `2`-form `α` along the fibre inclusion
  of the chart of `A` at `x` at a point `b` of its base set.
* `HasFiberIntegralAt hA x c Θ`: `Θ` has integral `c` along the fibre inclusion of the chart of
  `A` at `x` at every point of its base set.
* `HasFiberIntegralOne hA Θ`: `Θ` has fibre integral `1` at every chart of `A`.
* `HasFiberIntegralOne.deRhamCohomologyTwoEquiv hΘ`: the linear equivalence
  `ℝ × H²_dR(B) ≃ₗ[ℝ] H²_dR(M)`, `(c, y) ↦ c • [Θ] + proj^* y`.

## Main results

* `linearIndependent_map_sphereBundleClasses_and_top_le_span`: along a smooth map from
  `OnePoint ℂ` that pulls `Θ` back to a form of nonzero integral, the classes
  `sphereBundleClasses Θ` pull back to a basis of `H^d_dR(OnePoint ℂ)` for every `d ≤ 2`.
  Along the fibre inclusion of a chart of a smooth atlas at a point, this is the hypothesis `hc`
  of `TopCat.lerayHirsch_deRhamHom_bijective` at that chart and point.
* `hasFiberIntegralOne_of_fiberInclusionIntegral_eq_one`: over a preconnected boundaryless
  base, for an atlas whose coordinate changes preserve the orientation of the fibre, `Θ` has fibre
  integral `1` once it has integral `1` along one fibre inclusion of one chart. The integrals
  along all fibre inclusions agree (`fiberInclusionIntegral_eq_fiberInclusionIntegral`), since
  they are the values of the fibre integral `TauCeti.MapFiber.Atlas.fiberIntegral` of `Θ`
  (`fiberIntegral_val_apply_zero`), a closed `0`-form on `B`
  (`TauCeti.MapFiber.Atlas.fiberIntegral_mem_closedForms`), hence
  locally constant (`TauCeti.mem_closedForms_zero_iff`).
* `bijective_lerayHirsch_deRhamHom_sphereBundleClasses`: over a compact base, the Leray–Hirsch
  map for the classes `sphereBundleClasses Θ` is bijective in every degree `m ≤ 2`.
* `injective_map_two_of_integralTopForm_fiberInclusionMap_eq_one`: `proj^*` is injective on
  `H²_dR(B)`.
* `integral_map_fiberInclusionMap_smul_mk_add_map`: the class `c • [Θ] + proj^* y` has integral
  `c` along a fibre inclusion of a chart of `A` along which `Θ` has integral `1`.
* `bijective_toSpanSingleton_coprod_map`: `(c, y) ↦ c • [Θ] + proj^* y` is a bijection
  `ℝ × H²_dR(B) → H²_dR(M)`.
* `exists_eq_smul_mk_add_map`: every class of `H²_dR(M)` is `c • [Θ] + proj^* y`.
* `exists_sub_mem_exactForms_smul_add_mpullback`: every closed `2`-form `α` on `M` differs by an
  exact form from `c • Θ + proj^* β`, with `c` the integral of `α` along any fibre inclusion.
* `mpullback_mem_exactForms_iff_integralTopForm_eq_zero`: `proj^* β` is exact if and only if
  `β` has integral zero.
* `finrank_deRhamCohomology_two_sphereBundle`: `H²_dR(M)` has dimension `2`.
* `integralTopForm_wedge_mpullback_of_tsupport_subset`: `∫_M Θ ∧ proj^* β = c ∫_B β` for `β`
  supported in a smoothly contractible open subset of the base set of one chart.
* `integralTopForm_wedge_mpullback`: `∫_M Θ ∧ proj^* β = c ∫_B β` for every `2`-form `β`, over a
  compact preconnected base.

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

section Fiber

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

/-- The hypothesis `hF` of `TopCat.lerayHirsch_deRhamHom_bijective` for the fibre `OnePoint ℂ`:
its real singular homology is finite-dimensional in every degree, since it has finite CW type. -/
example (d : ℕ) : Module.Finite ℝ
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) d).obj
      (𝟙_ (ModuleCat.{0} ℝ))).obj (TopCat.of (OnePoint ℂ))) :=
  finite_singularHomology_of_finiteCWType _ _ d

end Fiber

section LerayHirsch

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B] [CompactSpace B]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] {HM : Type}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M]
  [ChartedSpace HM M] [T2Space M] [SigmaCompactSpace M] [IsManifold IM ∞ M]
  {proj : M → B} {A : MapFiber.Atlas (OnePoint ℂ) proj} (hA : A.IsContMDiff ∞ IB 𝓘(ℝ, ℂ) IM)
  {Θ : closedForms IM M 2}

omit [FiniteDimensional ℝ EB] [T2Space B] [CompactSpace B] [FiniteDimensional ℝ EM] [T2Space M]
  [SigmaCompactSpace M] in
/-- The integral of a `2`-form `α` on `M` along the fibre inclusion of the chart of the smooth
atlas `A` at `x` at a point `b` of its base set: the integral over the Riemann sphere, oriented by
its complex structure, of the pull-back of `α` along that fibre inclusion. -/
noncomputable def fiberInclusionIntegral {x b : B} (hb : b ∈ (A.trivAt x).baseSet)
    (α : SmoothForm IM M ℝ 2) : ℝ :=
  integralTopForm (complexCurveOrientation ℂ (OnePoint ℂ))
    (SmoothForm.mpullback ((A.trivAt x).fiberInclusionMap hb)
      ((A.trivAt x).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm x) hb) α).val

omit [FiniteDimensional ℝ EB] [T2Space B] [CompactSpace B] [FiniteDimensional ℝ EM] [T2Space M]
  [SigmaCompactSpace M] [IsManifold IB ∞ B] in
theorem fiberInclusionIntegral_def {x b : B} (hb : b ∈ (A.trivAt x).baseSet)
    (α : SmoothForm IM M ℝ 2) :
    fiberInclusionIntegral hA hb α =
      integralTopForm (complexCurveOrientation ℂ (OnePoint ℂ))
        (SmoothForm.mpullback ((A.trivAt x).fiberInclusionMap hb)
          ((A.trivAt x).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm x) hb) α).val :=
  (rfl)

omit [FiniteDimensional ℝ EB] [T2Space B] [CompactSpace B] [FiniteDimensional ℝ EM] [T2Space M]
  [SigmaCompactSpace M] [IsManifold IB ∞ B] in
/-- The de Rham class of a closed `2`-form `α` on `M`, pulled back along the fibre inclusion of
the chart of `A` at `x` at a point `b` of its base set, has integral over the Riemann sphere,
oriented by its complex structure, equal to `fiberInclusionIntegral hA hb α`. -/
theorem integral_map_fiberInclusionMap_mk {x b : B} (hb : b ∈ (A.trivAt x).baseSet)
    (α : closedForms IM M 2) :
    deRhamCohomology.integral (complexCurveOrientation ℂ (OnePoint ℂ))
      (deRhamCohomology.map ((A.trivAt x).fiberInclusionMap hb)
        ((A.trivAt x).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm x) hb) 2
        (deRhamCohomology.mk IM 2 α)) =
      fiberInclusionIntegral hA hb α.val := by
  rw [deRhamCohomology.map_mk, deRhamCohomology.integral_mk, closedForms.coe_mpullback,
    fiberInclusionIntegral_def]

omit [FiniteDimensional ℝ EB] [T2Space B] [CompactSpace B] [FiniteDimensional ℝ EM] [T2Space M]
  [SigmaCompactSpace M] in
/-- A closed `2`-form `Θ` on `M` has fibre integral `c` at the chart of the smooth atlas `A` at
`x` when, for every point `b` of the base set of that chart, the pull-back of `Θ` along the fibre
inclusion of the chart at `b` has integral `c` over the Riemann sphere, oriented by its complex
structure (`fiberInclusionIntegral`). -/
def HasFiberIntegralAt (x : B) (c : ℝ) (Θ : closedForms IM M 2) : Prop :=
  ∀ b (hb : b ∈ (A.trivAt x).baseSet), fiberInclusionIntegral hA hb Θ.val = c

omit [FiniteDimensional ℝ EB] [T2Space B] [CompactSpace B] [FiniteDimensional ℝ EM] [T2Space M]
  [SigmaCompactSpace M] [IsManifold IB ∞ B] in
variable {hA} in
theorem hasFiberIntegralAt_def {x : B} {c : ℝ} :
    HasFiberIntegralAt hA x c Θ ↔
      ∀ b (hb : b ∈ (A.trivAt x).baseSet), fiberInclusionIntegral hA hb Θ.val = c :=
  Iff.rfl

omit [FiniteDimensional ℝ EB] [T2Space B] [CompactSpace B] [FiniteDimensional ℝ EM] [T2Space M]
  [SigmaCompactSpace M] [IsManifold IB ∞ B] in
variable {hA} in
/-- If `Θ` has fibre integral `c` at the chart of `A` at `x`, then its integral along the fibre
inclusion of that chart at any point `b` of its base set is `c`. -/
theorem HasFiberIntegralAt.fiberInclusionIntegral_eq {x b : B} {c : ℝ}
    (hΘ : HasFiberIntegralAt hA x c Θ) (hb : b ∈ (A.trivAt x).baseSet) :
    fiberInclusionIntegral hA hb Θ.val = c :=
  hasFiberIntegralAt_def.1 hΘ b hb

omit [FiniteDimensional ℝ EB] [T2Space B] [CompactSpace B] [FiniteDimensional ℝ EM] [T2Space M]
  [SigmaCompactSpace M] in
/-- A closed `2`-form `Θ` on `M` has fibre integral `1` for the smooth atlas `A` when it has fibre
integral `1` at every chart of `A`, in the sense of `HasFiberIntegralAt`. -/
def HasFiberIntegralOne (Θ : closedForms IM M 2) : Prop :=
  ∀ x, HasFiberIntegralAt hA x 1 Θ

omit [FiniteDimensional ℝ EB] [T2Space B] [CompactSpace B] [FiniteDimensional ℝ EM] [T2Space M]
  [SigmaCompactSpace M] [IsManifold IB ∞ B] in
variable {hA} in
theorem hasFiberIntegralOne_def :
    HasFiberIntegralOne hA Θ ↔ ∀ x, HasFiberIntegralAt hA x 1 Θ :=
  Iff.rfl

omit [FiniteDimensional ℝ EB] [T2Space B] [CompactSpace B] [FiniteDimensional ℝ EM] [T2Space M]
  [SigmaCompactSpace M] [IsManifold IB ∞ B] in
variable {hA} in
/-- A closed `2`-form of fibre integral `1` for `A` has fibre integral `1` at each chart of `A`. -/
theorem HasFiberIntegralOne.hasFiberIntegralAt (hΘ : HasFiberIntegralOne hA Θ) (x : B) :
    HasFiberIntegralAt hA x 1 Θ :=
  hasFiberIntegralOne_def.1 hΘ x

omit [FiniteDimensional ℝ EB] [T2Space B] [CompactSpace B] [FiniteDimensional ℝ EM] [T2Space M]
  [SigmaCompactSpace M] [IsManifold IB ∞ B] in
variable {hA} in
/-- A closed `2`-form of fibre integral `1` for `A` has integral `1` along every fibre inclusion
of a chart of `A`. -/
theorem HasFiberIntegralOne.fiberInclusionIntegral_eq_one (hΘ : HasFiberIntegralOne hA Θ)
    {x b : B} (hb : b ∈ (A.trivAt x).baseSet) :
    fiberInclusionIntegral hA hb Θ.val = 1 :=
  (hΘ.hasFiberIntegralAt x).fiberInclusionIntegral_eq hb

omit [T2Space B] [CompactSpace B] [FiniteDimensional ℝ EM] [T2Space M] [SigmaCompactSpace M] in
variable {hA} in
/-- For a smooth atlas `A` whose coordinate changes preserve the complex orientation of the
Riemann sphere, the fibre integral `TauCeti.MapFiber.Atlas.fiberIntegral` of a `2`-form `α` on
`M`, a `0`-form on `B`, takes at a point `b` of the base set of a chart of `A` the value of the
integral of `α` along the fibre inclusion of that chart at `b`. -/
theorem fiberIntegral_val_apply_zero {hn : (∞ : ℕ∞ω) ≠ 0}
    (ho : A.HasStructureGroup
      (Diffeomorph.orientationPreservingSubgroup hn (complexCurveOrientation ℂ (OnePoint ℂ))))
    {x b : B} (hb : b ∈ (A.trivAt x).baseSet) (α : SmoothForm IM M ℝ 2) :
    (A.fiberIntegral hA ho (r := 0) α).val b 0 = fiberInclusionIntegral hA hb α := by
  rw [MapFiber.Atlas.fiberIntegral_apply_zero _ hA ho _ hb, fiberInclusionIntegral_def,
    SmoothForm.coe_mpullback, Trivialization.coe_fiberInclusionMap, SmoothForm.cast_refl]

omit [T2Space B] [CompactSpace B] [FiniteDimensional ℝ EM] [T2Space M] [SigmaCompactSpace M] in
variable {hA} in
/-- Over a preconnected boundaryless base `B`, for a smooth atlas `A` whose coordinate changes
preserve the complex orientation of the Riemann sphere, a closed `2`-form `Θ` on `M` has the same
integral along all fibre inclusions of all charts of `A`. -/
theorem fiberInclusionIntegral_eq_fiberInclusionIntegral [PreconnectedSpace B]
    [BoundarylessManifold IB B] {hn : (∞ : ℕ∞ω) ≠ 0}
    (ho : A.HasStructureGroup
      (Diffeomorph.orientationPreservingSubgroup hn (complexCurveOrientation ℂ (OnePoint ℂ))))
    {x b x' b' : B} (hb : b ∈ (A.trivAt x).baseSet) (hb' : b' ∈ (A.trivAt x').baseSet) :
    fiberInclusionIntegral hA hb Θ.val = fiberInclusionIntegral hA hb' Θ.val := by
  -- The fibre integral of `Θ` is a closed `0`-form on `B`, whose value at a point of the base set
  -- of any chart is the integral along the fibre inclusion of that chart there.
  have hlc := (mem_closedForms_zero_iff IB _).1
    (MapFiber.Atlas.fiberIntegral_mem_closedForms (r := 0) hA ho Θ.prop)
  rw [← fiberIntegral_val_apply_zero ho hb, ← fiberIntegral_val_apply_zero ho hb']
  exact hlc.apply_eq_of_preconnectedSpace b b'

omit [T2Space B] [CompactSpace B] [FiniteDimensional ℝ EM] [T2Space M] [SigmaCompactSpace M] in
variable {hA} in
/-- Over a preconnected boundaryless base `B`, for a smooth atlas `A` whose coordinate changes
preserve the complex orientation of the Riemann sphere, a closed `2`-form `Θ` on `M` has fibre
integral `1` for `A` as soon as its integral along a single fibre inclusion of a single chart of
`A` is `1`. -/
theorem hasFiberIntegralOne_of_fiberInclusionIntegral_eq_one [PreconnectedSpace B]
    [BoundarylessManifold IB B] {hn : (∞ : ℕ∞ω) ≠ 0}
    (ho : A.HasStructureGroup
      (Diffeomorph.orientationPreservingSubgroup hn (complexCurveOrientation ℂ (OnePoint ℂ))))
    {x b : B} (hb : b ∈ (A.trivAt x).baseSet) (h : fiberInclusionIntegral hA hb Θ.val = 1) :
    HasFiberIntegralOne hA Θ :=
  hasFiberIntegralOne_def.2 fun _ ↦ hasFiberIntegralAt_def.2 fun _ hb' ↦
    (fiberInclusionIntegral_eq_fiberInclusionIntegral ho hb' hb).trans h

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [T2Space B] in
/-- **The Leray–Hirsch map of an oriented `2`-sphere bundle.** Let `proj : M → B` be a map over a
compact manifold `B`, with a smooth atlas `A` of trivializations with model fibre the Riemann
sphere, and `Θ` a closed `2`-form on `M` of fibre integral `1` for `A`. Then in every degree
`m ≤ 2` the Leray–Hirsch map of `proj` for the singular images of the classes
`sphereBundleClasses Θ` is bijective. -/
theorem bijective_lerayHirsch_deRhamHom_sphereBundleClasses (hΘ : HasFiberIntegralOne hA Θ) :
    ∀ m ≤ 2, Function.Bijective (TopCat.lerayHirsch
      (TopCat.ofHom ⟨proj, hA.contMDiff_proj.continuous⟩) m
      fun d i ↦ deRhamHom IM M d (sphereBundleClasses Θ d i)) := by
  -- Finitely many charts of `A` cover the compact base.
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ (fun x ↦ (A.trivAt x).open_baseSet)
    A.iUnion_baseSet_trivAt.ge
  exact TopCat.lerayHirsch_deRhamHom_bijective hA.contMDiff_proj.continuous s A.trivAt
    (Set.univ_subset_iff.1 hs) (fun x _ ↦ hA.contMDiffOn_trivAt_symm x) 2
    (fun d _ ↦ finite_singularHomology_of_finiteCWType _ _ d) (sphereBundleClasses Θ)
    (fun x _ b hb _ hd ↦ linearIndependent_map_sphereBundleClasses_and_top_le_span _ Θ
      (by rw [← fiberInclusionIntegral_def hA hb, hΘ.fiberInclusionIntegral_eq_one hb]
          exact one_ne_zero)
      hd)

/-- Let `proj : M → B` be a map over a compact manifold `B`, with a smooth atlas `A` of
trivializations with model fibre the Riemann sphere, and `Θ` a closed `2`-form on `M` of fibre
integral `1` for `A`. Then the de Rham pull-back `proj^* : H²_dR(B) → H²_dR(M)` is injective. -/
theorem injective_map_two_of_integralTopForm_fiberInclusionMap_eq_one
    (hΘ : HasFiberIntegralOne hA Θ) :
    Function.Injective (deRhamCohomology.map proj hA.contMDiff_proj 2) :=
  deRhamCohomology.map_injective_of_lerayHirsch_injective hA.contMDiff_proj 2 _
    (bijective_lerayHirsch_deRhamHom_sphereBundleClasses hA hΘ 2 le_rfl).1 ⟨0, by simp⟩
    (sphereBundleClasses_zero Θ _)

omit [FiniteDimensional ℝ EB] [T2Space B] [CompactSpace B] [FiniteDimensional ℝ EM] [T2Space M]
  [SigmaCompactSpace M] in
/-- Let `proj : M → B` be a map with a smooth atlas `A` of trivializations with model fibre the
Riemann sphere, and `Θ` a closed `2`-form on `M` whose integral over the fibre inclusion of the
chart of `A` at `x` at a point `b` of its base set is `1`. Then the class `c • [Θ] + proj^* y`
pulls back along this fibre inclusion to a class of integral `c` over the Riemann sphere. -/
theorem integral_map_fiberInclusionMap_smul_mk_add_map {x b : B}
    (hb : b ∈ (A.trivAt x).baseSet)
    (hΘ : fiberInclusionIntegral hA hb Θ.val = 1) (c : ℝ) (y : deRhamCohomology IB B 2) :
    deRhamCohomology.integral (complexCurveOrientation ℂ (OnePoint ℂ))
      (deRhamCohomology.map ((A.trivAt x).fiberInclusionMap hb)
        ((A.trivAt x).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm x) hb) 2
        (c • deRhamCohomology.mk IM 2 Θ + deRhamCohomology.map proj hA.contMDiff_proj 2 y)) =
      c := by
  -- The fibre inclusion followed by `proj` is constant, so `proj^* y` restricts to zero.
  have hcomp : proj ∘ (A.trivAt x).fiberInclusionMap hb = fun _ ↦ b :=
    funext ((A.trivAt x).proj_fiberInclusionMap hb)
  rw [map_add, map_smul,
    ← LinearMap.comp_apply (deRhamCohomology.map ((A.trivAt x).fiberInclusionMap hb) _ 2)
      (deRhamCohomology.map proj hA.contMDiff_proj 2),
    ← deRhamCohomology.map_comp, deRhamCohomology.map_congr _ contMDiff_const hcomp,
    deRhamCohomology.map_const_eq_zero two_ne_zero, LinearMap.zero_apply, add_zero, map_smul,
    integral_map_fiberInclusionMap_mk hA hb, smul_eq_mul, hΘ, mul_one]

/-- **Leray–Hirsch for an oriented `2`-sphere bundle, in de Rham form.** Let `proj : M → B` be
a map over a compact connected manifold `B`, with a smooth atlas `A` of trivializations with
model fibre the Riemann sphere, and `Θ` a closed `2`-form on `M` whose integral over every fibre
inclusion of a chart of `A` is `1`. Then `(c, y) ↦ c • [Θ] + proj^* y` is a linear bijection
`ℝ × H²_dR(B) → H²_dR(M)`. -/
theorem bijective_toSpanSingleton_coprod_map [ConnectedSpace B]
    (hΘ : HasFiberIntegralOne hA Θ) :
    Function.Bijective ((LinearMap.toSpanSingleton ℝ _ (deRhamCohomology.mk IM 2 Θ)).coprod
      (deRhamCohomology.map proj hA.contMDiff_proj 2)) := by
  classical
  set Φ := (LinearMap.toSpanSingleton ℝ _ (deRhamCohomology.mk IM 2 Θ)).coprod
    (deRhamCohomology.map proj hA.contMDiff_proj 2)
  refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨c, y⟩ h ↦ ?_, fun a ↦ ?_⟩
  · -- The integral over a fibre recovers `c`, and then `proj^*` is injective.
    obtain ⟨b⟩ := ‹ConnectedSpace B›.toNonempty
    have hc := integral_map_fiberInclusionMap_smul_mk_add_map hA (A.mem_baseSet_trivAt b)
      (hΘ.fiberInclusionIntegral_eq_one _) c y
    simp only [Φ, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply] at h
    rw [h, map_zero, map_zero] at hc
    subst hc
    rw [zero_smul, zero_add,
      map_eq_zero_iff _ (injective_map_two_of_integralTopForm_fiberInclusionMap_eq_one hA hΘ)] at h
    rw [h, Prod.mk_zero_zero]
  have hbij := bijective_lerayHirsch_deRhamHom_sphereBundleClasses hA hΘ 2 le_rfl
  -- Each summand of the Leray–Hirsch map lands in the image of `Φ`, read in singular cohomology.
  have hmem : ∀ v, TopCat.lerayHirsch (TopCat.ofHom ⟨proj, hA.contMDiff_proj.continuous⟩) 2
      (fun d i ↦ deRhamHom IM M d (sphereBundleClasses Θ d i)) v ∈
        LinearMap.range (deRhamHom IM M 2 ∘ₗ Φ) := by
    intro v
    induction v using DirectSum.induction_on with
    | zero => simp
    | add v w hv hw => rw [map_add]; exact add_mem hv hw
    | of j u =>
      obtain ⟨⟨⟨d, q⟩, h⟩, i⟩ := j
      rw [← DirectSum.lof_eq_of ℝ, TopCat.lerayHirsch_lof]
      dsimp only at h i u ⊢
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
          d = 0 ∧ q = 2 ∨ d = 1 ∧ q = 1 ∨ d = 2 ∧ q = 0 := by omega
      · obtain ⟨y, rfl⟩ := (bijective_deRhamHom IB B 2).2 u
        refine ⟨(0, y), ?_⟩
        simp only [Φ, LinearMap.comp_apply, LinearMap.coprod_apply, map_zero, zero_add,
          deRhamHom_map, sphereBundleClasses_zero, deRhamHom_const_one]
        exact (TopCat.singularCup_singularCohomologyZeroOne_right _ _ _).symm
      · exact absurd i.isLt (by simp)
      · have := IB.pathConnectedSpace B
        rw [eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne
          (Classical.arbitrary B) u]
        refine ⟨(singularCohomologyZeroEval (Classical.arbitrary B) u, 0), ?_⟩
        simp [Φ]
  obtain ⟨v, hv⟩ := hbij.2 (deRhamHom IM M 2 a)
  obtain ⟨w, hw⟩ := hmem v
  exact ⟨w, (bijective_deRhamHom IM M 2).1 (by rw [← LinearMap.comp_apply, hw, hv])⟩

variable {hA} in
/-- Under the hypotheses of `bijective_toSpanSingleton_coprod_map`, the linear equivalence
`ℝ × H²_dR(B) ≃ₗ[ℝ] H²_dR(M)` that sends `(c, y)` to `c • [Θ] + proj^* y`. -/
noncomputable def HasFiberIntegralOne.deRhamCohomologyTwoEquiv [ConnectedSpace B]
    (hΘ : HasFiberIntegralOne hA Θ) :
    (ℝ × deRhamCohomology IB B 2) ≃ₗ[ℝ] deRhamCohomology IM M 2 :=
  LinearEquiv.ofBijective _ (bijective_toSpanSingleton_coprod_map hA hΘ)

variable {hA} in
@[simp]
theorem HasFiberIntegralOne.deRhamCohomologyTwoEquiv_apply [ConnectedSpace B]
    (hΘ : HasFiberIntegralOne hA Θ) (p : ℝ × deRhamCohomology IB B 2) :
    hΘ.deRhamCohomologyTwoEquiv p =
      p.1 • deRhamCohomology.mk IM 2 Θ + deRhamCohomology.map proj hA.contMDiff_proj 2 p.2 := by
  rw [HasFiberIntegralOne.deRhamCohomologyTwoEquiv, LinearEquiv.ofBijective_apply,
    LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply]

/-- Under the hypotheses of `bijective_toSpanSingleton_coprod_map`, every class in `H²_dR(M)` is
`c • [Θ] + proj^* y` for a real `c` and a class `y ∈ H²_dR(B)`. -/
theorem exists_eq_smul_mk_add_map [ConnectedSpace B]
    (hΘ : HasFiberIntegralOne hA Θ)
    (a : deRhamCohomology IM M 2) :
    ∃ (c : ℝ) (y : deRhamCohomology IB B 2),
      a = c • deRhamCohomology.mk IM 2 Θ + deRhamCohomology.map proj hA.contMDiff_proj 2 y :=
  ⟨(hΘ.deRhamCohomologyTwoEquiv.symm a).1, (hΘ.deRhamCohomologyTwoEquiv.symm a).2, by
    rw [← hΘ.deRhamCohomologyTwoEquiv_apply, LinearEquiv.apply_symm_apply]⟩

/-- **Closed `2`-forms on an oriented `2`-sphere bundle.** Under the hypotheses of
`bijective_toSpanSingleton_coprod_map`, every closed `2`-form `α` on `M` differs by an exact form
from `c • Θ + proj^* β` for a closed `2`-form `β` on `B`, where `c` is the integral of `α` over
any of the fibre inclusions of the charts of `A`. -/
theorem exists_sub_mem_exactForms_smul_add_mpullback [ConnectedSpace B]
    (hΘ : HasFiberIntegralOne hA Θ)
    (α : closedForms IM M 2) :
    ∃ β : closedForms IB B 2, ∀ x b (hb : b ∈ (A.trivAt x).baseSet),
      α.val - (fiberInclusionIntegral hA hb α.val • Θ.val +
        SmoothForm.mpullback proj hA.contMDiff_proj β.val) ∈ exactForms IM M 2 := by
  obtain ⟨c, y, h⟩ := exists_eq_smul_mk_add_map hA hΘ (deRhamCohomology.mk IM 2 α)
  obtain ⟨β, rfl⟩ := deRhamCohomology.mk_surjective IB 2 y
  refine ⟨β, fun x b hb ↦ ?_⟩
  have hc := integral_map_fiberInclusionMap_smul_mk_add_map hA hb
    (hΘ.fiberInclusionIntegral_eq_one hb) c (deRhamCohomology.mk IB 2 β)
  rw [← h, integral_map_fiberInclusionMap_mk hA hb] at hc
  have h0 : deRhamCohomology.mk IM 2 α =
      deRhamCohomology.mk IM 2 (c • Θ + closedForms.mpullback proj hA.contMDiff_proj 2 β) := by
    rw [map_add, map_smul, h, deRhamCohomology.map_mk]
  rw [deRhamCohomology.mk_eq_mk_iff] at h0
  rw [hc]
  simpa [closedForms.coe_mpullback] using h0

/-- Let `proj : M → B` be a map over a boundaryless compact surface `B` (of dimension `2`) with an
orientation `o`, with a smooth atlas `A` of trivializations with model fibre the Riemann sphere,
and `Θ` a closed `2`-form on `M` whose integral over every fibre inclusion of a chart of `A` is
`1`. If `B` is preconnected, then the pull-back `proj^* β` of a closed `2`-form `β` on `B` is
exact if and only if `β` has integral zero over `B`. -/
theorem mpullback_mem_exactForms_iff_integralTopForm_eq_zero [PreconnectedSpace B]
    [BoundarylessManifold IB B] (o : Manifold.Orientation IB B (Fin 2))
    (hΘ : HasFiberIntegralOne hA Θ)
    (β : closedForms IB B 2) :
    SmoothForm.mpullback proj hA.contMDiff_proj β.val ∈ exactForms IM M 2 ↔
      integralTopForm o β.val.val = 0 := by
  rw [← closedForms.coe_mpullback, ← deRhamCohomology.mk_eq_zero_iff,
    ← deRhamCohomology.map_mk, ← deRhamCohomology.integral_mk o,
    map_eq_zero_iff _ (injective_map_two_of_integralTopForm_fiberInclusionMap_eq_one hA hΘ),
    map_eq_zero_iff _ (deRhamCohomology.injective_integral o)]

/-- **Degree-two de Rham cohomology of an oriented `2`-sphere bundle.** Under the hypotheses of
`bijective_toSpanSingleton_coprod_map`, if `B` is moreover a boundaryless surface (of dimension
`2`) with an orientation `o`, then `H²_dR(M)` has dimension `2`. -/
theorem finrank_deRhamCohomology_two_sphereBundle [ConnectedSpace B]
    [BoundarylessManifold IB B] (o : Manifold.Orientation IB B (Fin 2))
    (hΘ : HasFiberIntegralOne hA Θ) :
    finrank ℝ (deRhamCohomology IM M 2) = 2 := by
  have h1 := finrank_deRhamCohomology_top o
  have : Module.Finite ℝ (deRhamCohomology IB B 2) := Module.finite_of_finrank_eq_succ h1
  rw [← hΘ.deRhamCohomologyTwoEquiv.finrank_eq, Module.finrank_prod, finrank_self, h1]

end LerayHirsch

section Integral

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless] {B : Type}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B] [SigmaCompactSpace B]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] {HM : Type}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold IM ∞ M]
  {proj : M → B} {A : MapFiber.Atlas (OnePoint ℂ) proj} (hA : A.IsContMDiff ∞ IB 𝓘(ℝ, ℂ) IM)
  {Θ : closedForms IM M 2}

/-- **The integral of `Θ ∧ proj^* β` over a trivialized piece.** Let `e = A.trivAt x` be a chart
of a smooth atlas of trivializations of `proj : M → B` with model fibre the Riemann sphere, and
let `oM` be an orientation of `M` that `e` carries to the product of an orientation `oB` of the
surface `B` and the complex orientation of the fibre. Let `Θ` be a closed `2`-form on `M` whose
integral along each fibre inclusion of `e` is `c`, and `β` a `2`-form on `B` with compact support
in a smoothly contractible open set `U` of the base set of `e`. Then
`∫_M Θ ∧ proj^* β = c ∫_B β`. -/
theorem integralTopForm_wedge_mpullback_of_tsupport_subset
    (oB : Manifold.Orientation IB B (Fin 2)) (oM : Manifold.Orientation IM M (Fin (2 + 2)))
    {x : B} (hoM : ∀ p ∈ (A.trivAt x).source, Manifold.Orientation.IsOrientationPreservingAt oM
      (oB.prod (complexCurveOrientation ℂ (OnePoint ℂ))) (A.trivAt x) p)
    {U : TopologicalSpace.Opens B} (hU : (U : Set B) ⊆ (A.trivAt x).baseSet)
    (hUc : IsSmoothlyContractible IB U) {c : ℝ}
    (hΘ : HasFiberIntegralAt hA x c Θ)
    {β : SmoothForm IB B ℝ 2} (hβc : IsCompact (tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) β.val))
    (hβU : tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) β.val ⊆ U) :
    integralTopForm oM
        (SmoothForm.wedge Θ.val (SmoothForm.mpullback proj hA.contMDiff_proj β)).val =
      c * integralTopForm oB β.val := by
  have : SecondCountableTopology HB := IB.isClosedEmbedding.isEmbedding.secondCountableTopology
  have : SecondCountableTopology B := ChartedSpace.secondCountable_of_sigmaCompact HB B
  have : LocallyCompactSpace B := Manifold.locallyCompact_of_finiteDimensional IB
  have : SigmaCompactSpace (U × OnePoint ℂ) := inferInstance
  set e := A.trivAt x
  set oF := complexCurveOrientation ℂ (OnePoint ℂ)
  have he' := hA.contMDiffOn_trivAt_symm x
  obtain ⟨u₀, G, hG, hG₀, hG₁⟩ := isSmoothlyContractible_def.1 hUc
  have hrange : Set.range (Subtype.val : U → B) = U := Subtype.range_coe
  -- The chart `Φ (u, y) = e⁻¹ (u, y)` of `M` over `U`.
  set Φ : U × OnePoint ℂ → M := fun p ↦ e.toOpenPartialHomeomorph.symm (p.1, p.2)
  have hΦ : ContMDiff (IB.prod 𝓘(ℝ, ℂ)) IM ∞ Φ := e.contMDiff_symm_val_prod he' hU
  set γ := SmoothForm.mpullback (Subtype.val : U → B) contMDiff_subtypeVal β
  set α := SmoothForm.mpullback (I := IB.prod 𝓘(ℝ, ℂ)) (Prod.fst : U × OnePoint ℂ → U)
    contMDiff_fst γ
  have hι : ContMDiff 𝓘(ℝ, ℂ) (IB.prod 𝓘(ℝ, ℂ)) ∞ fun y : OnePoint ℂ ↦ (u₀, y) :=
    contMDiff_const.prodMk contMDiff_id
  set θ := SmoothForm.mpullback (fun y : OnePoint ℂ ↦ (u₀, y)) hι (SmoothForm.mpullback Φ hΦ Θ.val)
  -- Supports: `β` pulls back to a form of compact support on `U`, and then on `U × F`.
  have hK : IsCompact ((Subtype.val : U → B) ⁻¹' tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) β.val) :=
    U.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hβc (hβU.trans hrange.ge)
  have hγc : IsCompact (tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) γ.val) := by
    refine hK.of_isClosed_subset (isClosed_tsupport _) ?_
    rw [SmoothForm.coe_mpullback]
    exact RoughForm.tsupport_mpullback_subset_preimage continuous_subtypeVal β.val
  have hαc : α ∈ compactlySupportedForms (IB.prod 𝓘(ℝ, ℂ)) (U × OnePoint ℂ) 2 := by
    rw [mem_compactlySupportedForms, SmoothForm.coe_mpullback]
    exact RoughForm.isCompact_tsupport_mpullback isProperMap_fst_of_compactSpace hγc
  have hαcc : α ∈ compactlySupportedClosedForms (IB.prod 𝓘(ℝ, ℂ)) (U × OnePoint ℂ) 2 :=
    (mem_compactlySupportedClosedForms _).2 ⟨hαc, SmoothForm.mpullback_mem_closedForms _ _
      (SmoothForm.mpullback_mem_closedForms _ _
        (mem_closedForms_of_finrank_le IB (by simpa using oB.card_eq.ge) β))⟩
  -- Step 1: compute the integral through `Φ`.
  have hsupp : tsupport (α := EM [⋀^Fin (2 + 2)]→L[ℝ] ℝ)
      (SmoothForm.wedge Θ.val (SmoothForm.mpullback proj hA.contMDiff_proj β)).val ⊆
        proj ⁻¹' Set.range (Subtype.val : U → B) := by
    rw [SmoothForm.coe_wedge, RoughForm.wedge_def, hrange, SmoothForm.coe_mpullback]
    exact (RoughForm.tsupport_wedgeWith_subset_right _ _ _).trans
      ((RoughForm.tsupport_mpullback_subset_preimage hA.contMDiff_proj.continuous β.val).trans
        (Set.preimage_mono hβU))
  rw [← e.integralTopForm_mpullback_symm_comp_prodMap (φ := (Subtype.val : U → B))
    (oU := oB.restrict U) (he'.mdifferentiableOn (by simp))
    hoM U.isOpen.isOpenEmbedding_subtypeVal
    (Manifold.Orientation.isOrientationPreservingAt_restrict oB U) (hrange.le.trans hU) hsupp,
    ← SmoothForm.coe_mpullback _ hΦ, SmoothForm.mpullback_wedge, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_congr (f := proj ∘ Φ) _ (contMDiff_subtypeVal.comp contMDiff_fst)
      (funext fun p ↦ e.proj_symm_apply' (hU p.1.property)),
    ← SmoothForm.mpullback_mpullback (I := IB.prod 𝓘(ℝ, ℂ)) (I' := IB) Prod.fst Subtype.val
      contMDiff_fst contMDiff_subtypeVal]
  -- Step 2: replace `Φ^* Θ` by the pull-back of its restriction `θ` to the fibre over `u₀`.
  have hex := SmoothForm.sub_mpullback_snd_mpullback_prodMk_mem_exactForms (J := 𝓘(ℝ, ℂ))
    (G := fun p : U × Set.Icc (0 : ℝ) 1 ↦ G (p.1, unitInterval.symm p.2))
    (hG.comp (contMDiff_fst.prodMk (unitInterval.contMDiff_symm.comp contMDiff_snd)))
    (fun u ↦ by simpa using hG₁ u) (fun u ↦ by simpa using hG₀ u)
    (SmoothForm.mpullback_mem_closedForms Φ hΦ Θ.prop)
  have hsplit := integralTopForm_wedge_eq_zero_of_mem_exactForms
    ((oB.restrict U).prod oF) hex hαcc
  rw [map_sub, LinearMap.sub_apply,
    integralTopForm_sub_of_mem_compactlySupportedForms _
      (SmoothForm.wedge_mem_compactlySupportedForms _ hαc)
      (SmoothForm.wedge_mem_compactlySupportedForms _ hαc), sub_eq_zero] at hsplit
  rw [hsplit, SmoothForm.wedge_comm_of_even even_two, SmoothForm.coe_wedge,
    SmoothForm.coe_mpullback (Prod.fst : U × OnePoint ℂ → U) contMDiff_fst,
    SmoothForm.coe_mpullback (Prod.snd : U × OnePoint ℂ → OnePoint ℂ) contMDiff_snd,
    integralTopForm_wedge_mpullback_fst_snd (oB.restrict U) oF (γ.isSmoothForm.of_le bot_le)
      (θ.isSmoothForm.of_le bot_le) hγc (isClosed_tsupport _).isCompact,
    SmoothForm.coe_mpullback,
    Topology.IsOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt
      (f := (Subtype.val : U → B)) U.isOpen.isOpenEmbedding_subtypeVal
      (Manifold.Orientation.isOrientationPreservingAt_restrict oB U) (hβU.trans hrange.ge),
    mul_comm]
  -- Step 3: `θ` is the pull-back of `Θ` along the fibre inclusion of `e` over `u₀`.
  congr 1
  simp only [θ]
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_congr (f := Φ ∘ fun y ↦ (u₀, y)) _
    (e.contMDiff_fiberInclusionMap he' (hU u₀.property))
    (funext fun y ↦ (e.fiberInclusionMap_apply (hU u₀.property) y).symm)]
  rw [← fiberInclusionIntegral_def hA (hU u₀.property)]
  exact hΘ.fiberInclusionIntegral_eq (hU u₀.property)

omit [SigmaCompactSpace B] in
/-- **The integral of `Θ ∧ proj^* β` over an oriented `2`-sphere bundle.** Let `proj : M → B` be a
map from a compact boundaryless manifold `M` to a compact preconnected boundaryless surface `B`
with an orientation `oB`, with a smooth atlas `A` of trivializations with model fibre the Riemann
sphere. Let `oM` be an orientation of `M` that the chart `A.trivAt x` of `A` carries to the
product of `oB` and of the complex orientation `complexCurveOrientation ℂ (OnePoint ℂ)` of the
fibre. If `Θ` is a closed `2`-form on `M` whose integral along every fibre inclusion of that
chart is `c`, then for every `2`-form `β` on `B`, `∫_M Θ ∧ proj^* β = c ∫_B β`. -/
theorem integralTopForm_wedge_mpullback [CompactSpace B] [PreconnectedSpace B] [T2Space M]
    [CompactSpace M] [BoundarylessManifold IM M]
    (oB : Manifold.Orientation IB B (Fin 2)) (oM : Manifold.Orientation IM M (Fin (2 + 2)))
    (x : B) (hoM : ∀ p ∈ (A.trivAt x).source, Manifold.Orientation.IsOrientationPreservingAt oM
      (oB.prod (complexCurveOrientation ℂ (OnePoint ℂ))) (A.trivAt x) p)
    {c : ℝ} (hΘ : HasFiberIntegralAt hA x c Θ)
    (β : SmoothForm IB B ℝ 2) :
    integralTopForm oM
        (SmoothForm.wedge Θ.val (SmoothForm.mpullback proj hA.contMDiff_proj β)).val =
      c * integralTopForm oB β.val := by
  -- Every `2`-form on the surface `B` is closed.
  have hcl (φ : SmoothForm IB B ℝ 2) : φ ∈ closedForms IB B 2 :=
    mem_closedForms_of_finrank_le IB (by simpa using oB.card_eq.ge) φ
  -- A form `β₀` of integral `1` supported in a contractible open set over which `A` is trivial.
  obtain ⟨U, hxU, hUe, hUc⟩ := exists_mem_subset_isSmoothlyContractible (I := IB)
    ((A.trivAt x).open_baseSet.mem_nhds (A.mem_baseSet_trivAt x))
  obtain ⟨β₀, hβ₀U, hβ₀⟩ :=
    exists_compactlySupportedClosedForms_integralTopForm_eq_one oB x (U.isOpen.mem_nhds hxU)
  have hβ₀c : IsCompact (tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) β₀.val.val) :=
    (mem_compactlySupportedForms IB).1 ((mem_compactlySupportedClosedForms IB).1 β₀.prop).1
  have hloc := integralTopForm_wedge_mpullback_of_tsupport_subset hA oB oM hoM hUe hUc hΘ hβ₀c
    hβ₀U
  -- `β` is cohomologous to `(∫ β) • β₀`, as both have the same integral.
  set t := integralTopForm oB β.val
  have hex : β - t • β₀.val ∈ exactForms IB B 2 := by
    have h := deRhamCohomology.injective_integral oB
      (a₁ := deRhamCohomology.mk IB 2 ⟨β, hcl β⟩)
      (a₂ := deRhamCohomology.mk IB 2 ⟨t • β₀.val, hcl _⟩) (by
        rw [deRhamCohomology.integral_mk, deRhamCohomology.integral_mk, Submodule.coe_smul,
          integralTopForm_smul, hβ₀, mul_one])
    rwa [deRhamCohomology.mk_eq_mk_iff] at h
  have hpb : SmoothForm.mpullback proj hA.contMDiff_proj β -
      SmoothForm.mpullback proj hA.contMDiff_proj (t • β₀.val) ∈ exactForms IM M 2 := by
    rw [← map_sub, ← closedForms.coe_mpullback (φ := ⟨_, hcl _⟩)]
    exact closedForms.mpullback_mem_exactForms proj hA.contMDiff_proj 2 ⟨_, hcl _⟩ hex
  rw [SmoothForm.coe_wedge, integralTopForm_wedge_eq_of_sub_mem_exactForms_right oM Θ.prop
      (SmoothForm.mpullback_mem_closedForms _ _ (hcl β)) hpb, ← SmoothForm.coe_wedge, map_smul,
    map_smul, Submodule.coe_smul, integralTopForm_smul, hloc, hβ₀, mul_one, mul_comm]

end Integral

end SymplecticGeometry

end
