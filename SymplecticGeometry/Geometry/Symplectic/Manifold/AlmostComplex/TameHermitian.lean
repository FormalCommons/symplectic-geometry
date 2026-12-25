/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.LinearAlgebra.Symplectic.TameHermitian
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Hermitian products on the tangent bundle of a tame almost complex structure

Let `ω` be a smooth two-form on a manifold `M` that tames a smooth almost complex structure `J`.
At each point `x`, the tangent space `T_x M` is a complex vector space for `J_x`
(`TauCeti.AlmostComplexStructure.complexModule`), and the linear construction
`TauCeti.SymplecticForm.Tames.hermitianCore` gives it the Hermitian product
`h_x(v, w) = (ω(v, J w) + ω(w, J v)) / 2 + i (ω(v, w) + ω(J v, J w)) / 2`.
This file gives these products and shows that they depend smoothly on the point and on `J`, for
a family of tame structures `J p` that depends on a parameter `p`.

The products depend on `J`, so `TM` with a varying `J` is not one Hermitian vector bundle as
Mathlib's classes describe it. A complex Gram–Schmidt process done point by point needs instead
two facts about sections `v`, `w` of `TM` along a map `y ↦ (p y, b y)`, both of which this file
proves within a set at a point: the products `h_{p y, b y}(v y, w y)` are as regular as `v`, `w`
and the endomorphisms `J (p y)` at `b y`, and so are the multiples `c y • v y` for the complex
structures `J (p y)` at `b y` and a regular `c : N → ℂ`. Gram–Schmidt is built from these two
operations, sums, and real functions of the products such as the norms.

The regularity of the structures is asked for as that of the section `y ↦ J (p y)` at `b y` of
the bundle of endomorphisms of `TM`. A family whose readings in the charts of `M`
(`TauCeti.Floer.almostComplexInChartAt`) are `Cⁿ`, as in `Floer.JHSimplex`, gives such sections
by `TauCeti.Floer.contMDiffAt_inCoordinates_of_contDiffWithinAt_almostComplexInChartAt`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Chart.lean`); for the structures of
`Floer.JHSimplex` along a smooth map this is `Floer.JHSimplex.contMDiff_toEndomorphism_J_comp`.

## Main definitions and results

* `TauCeti.SmoothTwoForm.Tames.hermitianCoreAt`: the Hermitian product on `T_x M` of a tame
  pair `(ω, J)`, with `TauCeti.SmoothTwoForm.Tames.hermitianCoreAt_inner` its formula.
* `TauCeti.SmoothTwoForm.Tames.re_hermitianCoreAt_inner`,
  `TauCeti.SmoothTwoForm.Tames.im_hermitianCoreAt_inner`: its real and imaginary parts, and
  `TauCeti.SmoothTwoForm.Tames.im_hermitianCoreAt_inner_of_invariant`: where `J_x` preserves
  `ω_x`, so that `J_x` is compatible with `ω_x`, the imaginary part is `ω`.
* `TauCeti.SmoothTwoForm.Tames.hermitianCoreAt_inner_apply_right` and
  `TauCeti.SmoothTwoForm.Tames.hermitianCoreAt_inner_apply_left`: it is complex linear in its
  second argument and conjugate linear in its first, for `J_x`.
* `TauCeti.SmoothTwoForm.contMDiffWithinAt_hermitianCoreAt_inner`: for a family of tame
  structures, the product of two sections along a map is as regular as the sections and the
  structures.
* `TauCeti.SmoothAlmostComplexStructure.contMDiffWithinAt_complexModule_smul`: so is the complex
  multiple of a section for a family of structures.

Both rest on `TauCeti.SmoothBundleForm.contMDiffWithinAt_eval₂`, with its scalar form
`TauCeti.SmoothTwoForm.contMDiffWithinAt_eval₂`: evaluating a smooth two-form on two sections
along a map is as regular as the sections, within a set at a point. Its statement and proof are
adapted from Tau Ceti's `TauCeti.SmoothBundleForm.contMDiffAt_eval₂`, which is stated at a point.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5, (2.5.23): the metric `(ω(v, J w) + ω(w, J v)) / 2` of a tame pair.
-/

public section

open Bundle
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

namespace SmoothBundleForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

/-- Evaluating a smooth bundle-valued two-form on two tangent fields along a map, both `C^n`
within a set at a point, is `C^n` within that set at that point. -/
theorem contMDiffWithinAt_eval₂ {n : WithTop ℕ∞} [ENat.LEInfty n]
    (φ : SmoothBundleForm I F V 2) {b : N → M} {U W : ∀ y : N, TangentSpace I (b y)}
    {s : Set N} {y₀ : N}
    (hU : ContMDiffWithinAt I' I.tangent n (fun y ↦ TotalSpace.mk' E (b y) (U y)) s y₀)
    (hW : ContMDiffWithinAt I' I.tangent n (fun y ↦ TotalSpace.mk' E (b y) (W y)) s y₀) :
    ContMDiffWithinAt I' (I.prod 𝓘(ℝ, F)) n
      (fun y ↦ TotalSpace.mk' F (b y) (φ.eval₂ (b y) (U y) (W y))) s y₀ := by
  have hb : ContMDiffWithinAt I' I n b s y₀ :=
    (contMDiff_proj (TangentSpace I)).contMDiffAt.comp_contMDiffWithinAt y₀ hU
  have hφ := ((φ.toContMDiffSection.contMDiff.of_le ENat.LEInfty.out) (b y₀)).comp_contMDiffWithinAt
    y₀ hb
  have hφ' : ContMDiffWithinAt I' (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] F)
        (E := fun x ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] V x) (b y)
        (φ.toContMDiffSection (b y))) s y₀ := by
    simpa only [Function.comp_def] using hφ
  have happly := ContMDiffWithinAt.continuousAlternatingMap_bundle_apply
    (b := b) (v := fun i ↦ ![U, W] i) hφ'
    (fun i ↦ by
      fin_cases i
      · exact hU
      · exact hW)
  convert happly using 1
  funext y
  congr 1
  rw [eval₂_apply, SmoothBundleForm.toContMDiffSection_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

end SmoothBundleForm

namespace SmoothTwoForm

namespace Tames

variable {ω : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- The Hermitian product on the tangent space `T_x M` of a pair `(ω, J)` such that `ω` tames `J`,
as an `InnerProductSpace.Core ℂ (TangentSpace I x)` for the complex structure `J_x`: the
Hermitian product `SymplecticForm.Tames.hermitianCore` of the tame linear pair `(ω_x, J_x)`. -/
@[irreducible]
noncomputable def hermitianCoreAt (h : ω.Tames J) (x : M) :
    letI := (J.almostComplexStructureAt x).complexModule
    InnerProductSpace.Core ℂ (TangentSpace I x) :=
  (h.isNondegenerate.tames_iff.1 h x).hermitianCore

/-- `Tames.hermitianCoreAt` is the Hermitian product of the tame linear pair at the point. -/
lemma hermitianCoreAt_def (h : ω.Tames J) (x : M) :
    h.hermitianCoreAt x = (h.isNondegenerate.tames_iff.1 h x).hermitianCore := by
  rw [hermitianCoreAt]

/-- **The Hermitian product on `T_x M` of a tame pair**, in terms of `ω` and `J`: it is
`(ω(v, J w) + ω(w, J v)) / 2 + i (ω(v, w) + ω(J v, J w)) / 2`. -/
@[simp]
lemma hermitianCoreAt_inner (h : ω.Tames J) (x : M) (v w : TangentSpace I x) :
    letI := (J.almostComplexStructureAt x).complexModule
    @inner ℂ _ (h.hermitianCoreAt x).toInner v w =
      (((ω.eval₂ x v (J x w) + ω.eval₂ x w (J x v)) / 2 : ℝ) : ℂ) +
        Complex.I * (((ω.eval₂ x v w + ω.eval₂ x (J x v) (J x w)) / 2 : ℝ) : ℂ) := by
  rw [hermitianCoreAt_def, SymplecticForm.Tames.hermitianCore_inner]
  simp only [IsNondegenerate.symplecticFormAt_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply]

/-- The real part of the Hermitian product on `T_x M` of a tame pair is the symmetrization
`(ω(v, J w) + ω(w, J v)) / 2` of `ω(·, J ·)`. -/
lemma re_hermitianCoreAt_inner (h : ω.Tames J) (x : M) (v w : TangentSpace I x) :
    letI := (J.almostComplexStructureAt x).complexModule
    (@inner ℂ _ (h.hermitianCoreAt x).toInner v w).re =
      (ω.eval₂ x v (J x w) + ω.eval₂ x w (J x v)) / 2 := by
  simp

/-- The imaginary part of the Hermitian product on `T_x M` of a tame pair is the `J_x`-invariant
part `(ω(v, w) + ω(J v, J w)) / 2` of `ω`. -/
lemma im_hermitianCoreAt_inner (h : ω.Tames J) (x : M) (v w : TangentSpace I x) :
    letI := (J.almostComplexStructureAt x).complexModule
    (@inner ℂ _ (h.hermitianCoreAt x).toInner v w).im =
      (ω.eval₂ x v w + ω.eval₂ x (J x v) (J x w)) / 2 := by
  simp

/-- Where `J_x` preserves `ω_x`, so that `J_x` is compatible with `ω_x`, the imaginary part of
the Hermitian product on `T_x M` of a tame pair is `ω`. -/
lemma im_hermitianCoreAt_inner_of_invariant (h : ω.Tames J) {x : M}
    (hinv : ∀ v w : TangentSpace I x, ω.eval₂ x (J x v) (J x w) = ω.eval₂ x v w)
    (v w : TangentSpace I x) :
    letI := (J.almostComplexStructureAt x).complexModule
    (@inner ℂ _ (h.hermitianCoreAt x).toInner v w).im = ω.eval₂ x v w := by
  rw [im_hermitianCoreAt_inner, hinv]
  ring

/-- The Hermitian product on `T_x M` of a tame pair is complex linear in its second argument for
`J_x`: `h(v, J w) = i h(v, w)`. -/
lemma hermitianCoreAt_inner_apply_right (h : ω.Tames J) (x : M) (v w : TangentSpace I x) :
    letI := (J.almostComplexStructureAt x).complexModule
    @inner ℂ _ (h.hermitianCoreAt x).toInner v (J x w) =
      Complex.I * @inner ℂ _ (h.hermitianCoreAt x).toInner v w := by
  let := (J.almostComplexStructureAt x).complexModule
  let := h.hermitianCoreAt x
  rw [← SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    ← AlmostComplexStructure.complexModule_I_smul]
  exact InnerProductSpace.Core.inner_smul_right v w

/-- The Hermitian product on `T_x M` of a tame pair is conjugate linear in its first argument for
`J_x`: `h(J v, w) = -i h(v, w)`. -/
lemma hermitianCoreAt_inner_apply_left (h : ω.Tames J) (x : M) (v w : TangentSpace I x) :
    letI := (J.almostComplexStructureAt x).complexModule
    @inner ℂ _ (h.hermitianCoreAt x).toInner (J x v) w =
      -Complex.I * @inner ℂ _ (h.hermitianCoreAt x).toInner v w := by
  let := (J.almostComplexStructureAt x).complexModule
  let := h.hermitianCoreAt x
  rw [← SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    ← AlmostComplexStructure.complexModule_I_smul, InnerProductSpace.Core.inner_smul_left]
  simp

end Tames

section Regularity

variable {P : Type*} {J : P → SmoothAlmostComplexStructure I M} {q : N → P} {b : N → M}
  {s : Set N} {y₀ : N} {n : WithTop ℕ∞}

/-- Evaluating a smooth two-form on two tangent fields along a map, both `C^n` within a set at a
point, gives a real function that is `C^n` within that set at that point. -/
theorem contMDiffWithinAt_eval₂ [ENat.LEInfty n] (σ : SmoothTwoForm I M)
    {U W : ∀ y : N, TangentSpace I (b y)}
    (hU : ContMDiffWithinAt I' I.tangent n (fun y ↦ TotalSpace.mk' E (b y) (U y)) s y₀)
    (hW : ContMDiffWithinAt I' I.tangent n (fun y ↦ TotalSpace.mk' E (b y) (W y)) s y₀) :
    ContMDiffWithinAt I' 𝓘(ℝ) n (fun y ↦ σ.eval₂ (b y) (U y) (W y)) s y₀ := by
  have h := SmoothBundleForm.contMDiffWithinAt_eval₂ σ hU hW
  rw [Bundle.contMDiffWithinAt_totalSpace_iff] at h
  simpa using h.2

/-- **Regularity of the Hermitian products of a family of tame structures.** Let `J p` be smooth
almost complex structures, depending on a parameter `p`, each tamed by `ω`, and let `v`, `w` be
tangent fields along a map `y ↦ (q y, b y)`. If `v`, `w` and the endomorphisms `J (q y)` at
`b y` are `C^n` within `s` at `y₀`, then so is the Hermitian product `h_{q y, b y}(v y, w y)` of
`Tames.hermitianCoreAt`. -/
theorem contMDiffWithinAt_hermitianCoreAt_inner [ENat.LEInfty n] {ω : SmoothTwoForm I M}
    (hτ : ∀ p, ω.Tames (J p)) {v w : ∀ y : N, TangentSpace I (b y)}
    (hJ : ContMDiffWithinAt I' (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        (b y) ((J (q y)).toEndomorphism (b y))) s y₀)
    (hv : ContMDiffWithinAt I' I.tangent n (fun y ↦ TotalSpace.mk' E (b y) (v y)) s y₀)
    (hw : ContMDiffWithinAt I' I.tangent n (fun y ↦ TotalSpace.mk' E (b y) (w y)) s y₀) :
    ContMDiffWithinAt I' 𝓘(ℝ, ℂ) n
      (fun y ↦
        letI := ((J (q y)).almostComplexStructureAt (b y)).complexModule
        @inner ℂ _ ((hτ (q y)).hermitianCoreAt (b y)).toInner (v y) (w y)) s y₀ := by
  have hJv := hJ.clm_bundle_apply hv
  have hJw := hJ.clm_bundle_apply hw
  have hre := ((ω.contMDiffWithinAt_eval₂ hv hJw).add (ω.contMDiffWithinAt_eval₂ hw hJv)).div_const
    (2 : ℝ)
  have him := ((ω.contMDiffWithinAt_eval₂ hv hw).add (ω.contMDiffWithinAt_eval₂ hJv hJw)).div_const
    (2 : ℝ)
  have hofReal {f : N → ℝ} (hf : ContMDiffWithinAt I' 𝓘(ℝ) n f s y₀) :
      ContMDiffWithinAt I' 𝓘(ℝ, ℂ) n (fun y ↦ (f y : ℂ)) s y₀ :=
    Complex.ofRealCLM.contMDiff.contMDiffAt.comp_contMDiffWithinAt y₀ hf
  simp only [Tames.hermitianCoreAt_inner]
  have hIm := (Complex.I • Complex.ofRealCLM).contMDiff.contMDiffAt.comp_contMDiffWithinAt y₀ him
  refine ((hofReal hre).add hIm).congr (fun y _ ↦ ?_) ?_ <;> simp

end Regularity

end SmoothTwoForm

namespace SmoothAlmostComplexStructure

variable {P : Type*} {J : P → SmoothAlmostComplexStructure I M} {q : N → P} {b : N → M}
  {s : Set N} {y₀ : N} {n : WithTop ℕ∞}

/-- **Regularity of complex multiples for a family of structures.** Let `J p` be smooth almost
complex structures depending on a parameter `p`, `v` a tangent field along a map
`y ↦ (q y, b y)` and `c` a complex function. If `c`, `v` and the endomorphisms `J (q y)` at
`b y` are `C^n` within `s` at `y₀`, then so is the multiple `c y • v y` for the complex structure
of `J (q y)` on the tangent space at `b y`. -/
theorem contMDiffWithinAt_complexModule_smul {c : N → ℂ} {v : ∀ y : N, TangentSpace I (b y)}
    (hc : ContMDiffWithinAt I' 𝓘(ℝ, ℂ) n c s y₀)
    (hJ : ContMDiffWithinAt I' (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        (b y) ((J (q y)).toEndomorphism (b y))) s y₀)
    (hv : ContMDiffWithinAt I' I.tangent n (fun y ↦ TotalSpace.mk' E (b y) (v y)) s y₀) :
    ContMDiffWithinAt I' I.tangent n
      (fun y ↦ TotalSpace.mk' E (b y)
        (letI := ((J (q y)).almostComplexStructureAt (b y)).complexModule
        c y • v y)) s y₀ := by
  have hre : ContMDiffWithinAt I' 𝓘(ℝ) n (fun y ↦ (c y).re) s y₀ :=
    Complex.reCLM.contMDiff.contMDiffAt.comp_contMDiffWithinAt y₀ hc
  have him : ContMDiffWithinAt I' 𝓘(ℝ) n (fun y ↦ (c y).im) s y₀ :=
    Complex.imCLM.contMDiff.contMDiffAt.comp_contMDiffWithinAt y₀ hc
  refine (ContMDiffWithinAt.add_sectionAlong (s := fun y ↦ (c y).re • v y)
    (t := fun y ↦ (c y).im • J (q y) (b y) (v y)) (hre.smul_totalSpace hv)
    (him.smul_totalSpace (hJ.clm_bundle_apply hv))).congr (fun y _ ↦ ?_) ?_ <;>
  simp [AlmostComplexStructure.complexModule_smul_def]

end SmoothAlmostComplexStructure

end TauCeti
