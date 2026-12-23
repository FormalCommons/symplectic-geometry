/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

/-!
# Smooth families of tame almost complex structures

Let `σ` be a smooth two-form on a manifold `M`, and `P` a manifold of parameters. A function
`Jfam : P → TauCeti.SmoothAlmostComplexStructure I M` is a smooth family of `σ`-tame structures,
`TauCeti.SmoothTwoForm.TamesSmoothFamily σ IP Jfam`, when

* it is jointly smooth in the parameter and the point: it is `K.freezeSmooth` for a smooth
  domain-dependent structure `K : TauCeti.ContMDiffAlmostComplexStructureFamily I M IP P ⊤` of
  Tau Ceti, a smooth section over `P × M` of the endomorphisms of the pulled-back tangent bundle
  of `M`;
* `σ` tames `Jfam p` for every `p : P` (Tau Ceti's `TauCeti.SmoothTwoForm.Tames`).

Joint smoothness is a property of `Jfam`: the family `K` is determined by its frozen structures
(`TauCeti.ContMDiffAlmostComplexStructureFamily.ext_of_freeze`), so the predicate records only
that such a `K` exists.

## Main results

* `TauCeti.SmoothTwoForm.tamesSmoothFamily_freezeSmooth_iff`: the frozen structures of a smooth
  domain-dependent family form a smooth family of tame structures exactly when each of them is
  tame.
* `TauCeti.SmoothTwoForm.tamesSmoothFamily_const_iff`: a constant family over a nonempty
  parameter space is a smooth family of tame structures exactly when its value is tame; with
  `P = PUnit` these are the single tame structures.
* `TauCeti.SmoothTwoForm.TamesSmoothFamily.comp`: reparametrizing by a smooth map of parameter
  spaces, such as the inclusion of a point or of an interval, gives a smooth family of tame
  structures again.
* `TauCeti.ContMDiffAlmostComplexStructureFamily.
  contDiffOn_almostComplexInChartAt_freezeSmooth_extChartAt_symm`:
  over a parameter manifold with any model, possibly with boundary, the frozen structures of a
  smooth domain-dependent structure, with the parameter read in an extended chart, are smooth
  in the chart form of Tau Ceti's Floer theory, `TauCeti.Floer.almostComplexInChartAt`, on the
  product of the two chart targets, with no tameness assumed. Its proof adapts that of Tau
  Ceti's `TauCeti.ContMDiffAlmostComplexStructureFamily.contDiffOn_inChart_freezeSmooth`, which
  is stated over a normed space of parameters, to a parameter manifold with any model, and then
  passes to the chart form by
  `TauCeti.Floer.almostComplexInChartAt_almostComplexStructureAt`.
* `TauCeti.ContMDiffAlmostComplexStructureFamily.contDiffOn_almostComplexInChartAt_freezeSmooth`:
  its special case over a normed space of parameters, where the chart is the identity and the
  set is the product of the parameter space with the target of each chart.
* `TauCeti.SmoothTwoForm.TamesSmoothFamily.contDiffOn_almostComplexInChartAt`: the special
  case of a smooth family of tame structures.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012]
  (tameness of almost complex structures and their smooth families).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], Section 9.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E H M EP HP P EQ HQ Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]

namespace ContMDiffAlmostComplexStructureFamily

/-- Freezing a reparametrized smooth family at `q` gives the smooth structure of the original
family at `g q`. -/
@[simp]
theorem freezeSmooth_comp (K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤)
    (g : C^∞⟮IQ, Q; IP, P⟯) (q : Q) : (K.comp g).freezeSmooth q = K.freezeSmooth (g q) :=
  SmoothAlmostComplexStructure.toEndomorphism_injective <| by
    rw [freezeSmooth_toEndomorphism, freezeSmooth_toEndomorphism, freeze_comp]

/-- Over a parameter manifold `P` with any model `IP`, possibly with boundary, the frozen
structures of a smooth domain-dependent structure, with the parameter read in the extended chart
of `P` at `p₀` and the point in the chart of `M` at `α`, are smooth on the product of the two
extended chart targets. -/
theorem contDiffOn_almostComplexInChartAt_freezeSmooth_extChartAt_symm [FiniteDimensional ℝ E]
    [IsManifold IP ∞ P] (K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤) (p₀ : P) (α : M) :
    ContDiffOn ℝ ∞
      (fun z : EP × E ↦ Floer.almostComplexInChartAt I α
        (fun p ↦ (K.freezeSmooth p).almostComplexStructureAt) ((extChartAt IP p₀).symm z.1, z.2))
      ((extChartAt IP p₀).target ×ˢ (extChartAt I α).target) := by
  have h := K.contDiffOn_inChart (p₀, α)
  rw [extChartAt_prod_target] at h
  refine h.congr fun z _ ↦ ?_
  rw [Floer.almostComplexInChartAt_almostComplexStructureAt, inChart_mk]
  simp only [extChartAt_coe_symm, Function.comp_apply, SmoothAlmostComplexStructure.inChart_def,
    ContMDiffAlmostComplexStructure.inChart_def, freezeSmooth_toEndomorphism,
    freeze_toEndomorphism_apply]

/-- Over a normed space `F` of parameters, the frozen structures of a smooth domain-dependent
structure, read in the chart at any point `α` of `M`, are smooth on the product of `F` with the
chart target: this is the joint smoothness that Tau Ceti's Floer theory on manifolds asks of its
families of almost complex structures. -/
theorem contDiffOn_almostComplexInChartAt_freezeSmooth [FiniteDimensional ℝ E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, F) F ⊤) (α : M) :
    ContDiffOn ℝ ∞
      (Floer.almostComplexInChartAt I α fun p ↦ (K.freezeSmooth p).almostComplexStructureAt)
      (Set.univ ×ˢ (extChartAt I α).target) := by
  simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_target,
    PartialEquiv.refl_coe, id] using
    K.contDiffOn_almostComplexInChartAt_freezeSmooth_extChartAt_symm (0 : F) α

end ContMDiffAlmostComplexStructureFamily

namespace SmoothTwoForm

variable (σ : SmoothTwoForm I M) (IP)

/-- A family `Jfam` of smooth almost complex structures on `M` over a manifold `P` with model
`IP` is a smooth family of `σ`-tame structures when it is jointly smooth on `P × M`, that is,
the family of frozen structures of a smooth domain-dependent structure over `P`, and `σ` tames
each of its members. -/
structure TamesSmoothFamily (Jfam : P → SmoothAlmostComplexStructure I M) : Prop where
  /-- The family is jointly smooth: it freezes a smooth domain-dependent structure. -/
  exists_freezeSmooth_eq :
    ∃ K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤, K.freezeSmooth = Jfam
  /-- Every member of the family is tamed by `σ`. -/
  tames (p : P) : σ.Tames (Jfam p)

variable {σ IP}

/-- A smooth family of `σ`-tame structures is a jointly smooth family each of whose members `σ`
tames. -/
theorem tamesSmoothFamily_iff {Jfam : P → SmoothAlmostComplexStructure I M} :
    σ.TamesSmoothFamily IP Jfam ↔
      (∃ K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤, K.freezeSmooth = Jfam) ∧
        ∀ p, σ.Tames (Jfam p) :=
  ⟨fun h ↦ ⟨h.exists_freezeSmooth_eq, h.tames⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The frozen structures of a smooth domain-dependent structure form a smooth family of
`σ`-tame structures exactly when `σ` tames each of them. -/
@[simp]
theorem tamesSmoothFamily_freezeSmooth_iff
    (K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤) :
    σ.TamesSmoothFamily IP K.freezeSmooth ↔ ∀ p, σ.Tames (K.freezeSmooth p) :=
  ⟨TamesSmoothFamily.tames, fun h ↦ ⟨⟨K, rfl⟩, h⟩⟩

/-- The constant family at an `σ`-tame structure is a smooth family of `σ`-tame structures. -/
theorem tamesSmoothFamily_const {J : SmoothAlmostComplexStructure I M} (hJ : σ.Tames J) :
    σ.TamesSmoothFamily IP fun _ : P ↦ J :=
  ⟨⟨.const (J.toContMDiff ⊤), funext fun p ↦
    ContMDiffAlmostComplexStructureFamily.freezeSmooth_const J p⟩, fun _ ↦ hJ⟩

/-- Over a nonempty parameter space, the constant family at `J` is a smooth family of `σ`-tame
structures exactly when `σ` tames `J`. -/
@[simp]
theorem tamesSmoothFamily_const_iff [Nonempty P] {J : SmoothAlmostComplexStructure I M} :
    σ.TamesSmoothFamily IP (fun _ : P ↦ J) ↔ σ.Tames J :=
  ⟨fun h ↦ h.tames (Classical.arbitrary P), tamesSmoothFamily_const⟩

/-- Reparametrizing a smooth family of `σ`-tame structures by a smooth map of parameter spaces
gives a smooth family of `σ`-tame structures. -/
theorem TamesSmoothFamily.comp {Jfam : P → SmoothAlmostComplexStructure I M}
    (h : σ.TamesSmoothFamily IP Jfam) (g : C^∞⟮IQ, Q; IP, P⟯) :
    σ.TamesSmoothFamily IQ (Jfam ∘ g) := by
  obtain ⟨⟨K, rfl⟩, hK⟩ := h
  exact ⟨⟨K.comp g, funext fun q ↦ K.freezeSmooth_comp g q⟩, fun q ↦ hK (g q)⟩

/-- Over a normed space `F` of parameters, a smooth family of `σ`-tame structures, read in the
chart at any point `α` of `M`, is smooth on the product of `F` with the chart target. Only the
joint smoothness of the family is used; see
`ContMDiffAlmostComplexStructureFamily.contDiffOn_almostComplexInChartAt_freezeSmooth`. -/
theorem TamesSmoothFamily.contDiffOn_almostComplexInChartAt [FiniteDimensional ℝ E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Jfam : F → SmoothAlmostComplexStructure I M}
    (h : σ.TamesSmoothFamily 𝓘(ℝ, F) Jfam) (α : M) :
    ContDiffOn ℝ ∞ (Floer.almostComplexInChartAt I α fun p ↦ (Jfam p).almostComplexStructureAt)
      (Set.univ ×ˢ (extChartAt I α).target) := by
  obtain ⟨⟨K, rfl⟩, -⟩ := h
  exact K.contDiffOn_almostComplexInChartAt_freezeSmooth α

end SmoothTwoForm

end TauCeti

end
