/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import SymplecticGeometry.Geometry.Manifold.Algebra.Inv
import SymplecticGeometry.Geometry.Manifold.Algebra.Structures
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Differentiability of the ratio of two proportional sections of a vector bundle

Let `L` be a vector bundle over `𝕜` with model fibre `F`, whose fibres are also modules over a
larger field `𝕜'` (such as a complex vector bundle seen as a real vector bundle), and let `e` be a
trivialization of `L` in its atlas that is linear over `𝕜'`. Let `σ` and `τ` be sections of `L`
and `q : B → 𝕜'` a function with `τ p = q p • σ p` wherever `σ p ≠ 0`. If `σ` and `τ` are
differentiable, or `C^n`, over `𝕜` at a point `x` of `e.baseSet`, and some continuous
`𝕜'`-linear functional `φ` on `F` does not vanish at the coordinates of `σ x` in `e`, then `q`
is differentiable, or `C^n`, over `𝕜` at `x`: near `x` it is the quotient of the coordinate
functions of `τ` and `σ` in `e`, both composed with `φ`. The `C^n` case divides with Mathlib's
`ContMDiffAt.div₀`, using that multiplication and inversion in `𝕜'` are `C^n` over `𝕜` (the
instances of `SymplecticGeometry.Geometry.Manifold.Algebra.Structures` and
`SymplecticGeometry.Geometry.Manifold.Algebra.Inv`). No condition on the rank of `L` is needed.

When the model fibre is `𝕜'` itself, Tau Ceti's `Bundle.Trivialization.coordRatio` gives at each
point `p` the scalar `e.coordRatio (σ p) (τ p)`, over `e.baseSet` the quotient of the coordinates
of `τ p` and `σ p` in `e`, as `Bundle.Trivialization.coordRatio_eq_div_of_mem` states. Taking
`φ` to be the identity, this function is differentiable over `𝕜`, or `C^n` over `𝕜`, at every
point of `e.baseSet` at which `σ` and `τ` are and `σ` does not vanish.

The proofs follow the differentiability step of Tau Ceti's
`TauCeti.IsRealCauchyRiemannOperator.exists_mdifferentiableOn_eq_smul`.

## Main results

* `Bundle.Trivialization.coordRatio_eq_div_of_mem`: over the base set of `e`, the ratio is the
  quotient of the coordinates of the two vectors in `e`.
* `Bundle.Trivialization.eventuallyEq_div_of_eventually_eq_smul`: near `x`, a function `q` with
  `τ = q • σ` where `σ ≠ 0` is the quotient of the coordinates of `τ` and `σ` composed with `φ`.
* `Bundle.Trivialization.mdifferentiableAt_of_eventually_eq_smul`,
  `Bundle.Trivialization.contMDiffAt_of_eventually_eq_smul`: such a `q` is differentiable, or
  `C^n`, at `x`.
* `Bundle.Trivialization.mdifferentiableAt_coordRatio`: the ratio of two differentiable sections,
  read in a trivialization, is differentiable where the denominator does not vanish.
* `Bundle.Trivialization.contMDiffAt_coordRatio`: the same for `C^n` sections.
-/

public section

open Bundle Filter Set
open scoped Manifold Topology ContDiff

namespace Bundle.Trivialization

section Div

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B : Type*} [TopologicalSpace B]
  {L : B → Type*} [TopologicalSpace (TotalSpace 𝕜 L)] [∀ x, TopologicalSpace (L x)]
  [∀ x, AddCommMonoid (L x)] [∀ x, Module 𝕜 (L x)] [FiberBundle 𝕜 L]
  (e : Trivialization 𝕜 (π 𝕜 L)) [e.IsLinear 𝕜]

/-- Over the base set of a trivialization `e` of a bundle with model fibre `𝕜`, the ratio of
`w` to `v` read in `e` is the quotient of the coordinates of `w` and `v` in `e`. -/
theorem coordRatio_eq_div_of_mem {x : B} (hx : x ∈ e.baseSet) (v w : L x) :
    e.coordRatio v w = (e ⟨x, w⟩).2 / (e ⟨x, v⟩).2 := by
  rw [coordRatio_def, e.continuousLinearMapAt_apply_of_mem (R := 𝕜) hx,
    e.continuousLinearMapAt_apply_of_mem (R := 𝕜) hx]

end Div

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
  {L : B → Type*} [TopologicalSpace (TotalSpace F L)] [∀ x, TopologicalSpace (L x)]
  [∀ x, AddCommMonoid (L x)] [∀ x, Module 𝕜 (L x)] [∀ x, Module 𝕜' (L x)] [FiberBundle F L]
  [VectorBundle 𝕜 F L]
  (e : Trivialization F (π F L)) [e.IsLinear 𝕜'] [MemTrivializationAtlas e]

omit [∀ x, TopologicalSpace (L x)] [FiberBundle F L] [MemTrivializationAtlas e] in
/-- Let `x` be a point of `e.baseSet` and `φ` a continuous `𝕜'`-linear functional on `F` such
that `p ↦ φ (e ⟨p, σ p⟩).2` is continuous at `x` and nonzero at `x`. If near `x` the function
`q` satisfies `τ p = q p • σ p` wherever `σ p ≠ 0`, then near `x` it is the quotient
`p ↦ φ (e ⟨p, τ p⟩).2 / φ (e ⟨p, σ p⟩).2`. -/
theorem eventuallyEq_div_of_eventually_eq_smul {σ τ : Π x, L x} {q : B → 𝕜'} {x : B}
    (hx : x ∈ e.baseSet) (φ : F →L[𝕜'] 𝕜')
    (hcont : ContinuousAt (fun p ↦ φ (e ⟨p, σ p⟩).2) x) (hφ : φ (e ⟨x, σ x⟩).2 ≠ 0)
    (hq : ∀ᶠ p in 𝓝 x, σ p ≠ 0 → τ p = q p • σ p) :
    q =ᶠ[𝓝 x] fun p ↦ φ (e ⟨p, τ p⟩).2 / φ (e ⟨p, σ p⟩).2 := by
  filter_upwards [e.open_baseSet.mem_nhds hx, hcont.eventually_ne hφ, hq] with p hp h0 hqp
  have hσp : σ p ≠ 0 :=
    (e.snd_apply_ne_zero_iff 𝕜' (v := ⟨p, σ p⟩) hp).1 fun h ↦ h0 (by rw [h, map_zero])
  rw [hqp hσp, e.snd_apply_mk_smul hp, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ h0]

/-- Let `e` be a trivialization of a bundle `L` with model fibre `F`, linear over `𝕜'`, let `σ`
and `τ` be sections of `L` that are differentiable over `𝕜` at a point `x` of `e.baseSet`, and
let `φ` be a continuous `𝕜'`-linear functional on `F` that does not vanish on the coordinates
`(e ⟨x, σ x⟩).2` of `σ x`. If near `x` the function `q : B → 𝕜'` satisfies `τ p = q p • σ p`
wherever `σ p ≠ 0`, then `q` is differentiable over `𝕜` at `x`: near `x` it is the quotient of
the coordinates of `τ` and `σ` in `e`, both composed with `φ`. -/
theorem mdifferentiableAt_of_eventually_eq_smul [ContMDiffVectorBundle 1 F L IB]
    {σ τ : Π x, L x} {q : B → 𝕜'} {x : B} (hx : x ∈ e.baseSet)
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(𝕜, F)) (fun p ↦ TotalSpace.mk' F p (σ p)) x)
    (hτ : MDifferentiableAt IB (IB.prod 𝓘(𝕜, F)) (fun p ↦ TotalSpace.mk' F p (τ p)) x)
    (φ : F →L[𝕜'] 𝕜') (hφ : φ (e ⟨x, σ x⟩).2 ≠ 0)
    (hq : ∀ᶠ p in 𝓝 x, σ p ≠ 0 → τ p = q p • σ p) :
    MDifferentiableAt IB 𝓘(𝕜, 𝕜') q x := by
  have hφd := (φ.restrictScalars 𝕜).mdifferentiable
  have hnum := (hφd _).comp x ((e.mdifferentiableAt_section_iff IB τ hx).1 hτ)
  have hden := (hφd _).comp x ((e.mdifferentiableAt_section_iff IB σ hx).1 hσ)
  exact (hnum.div hden hφ).congr_of_eventuallyEq
    (e.eventuallyEq_div_of_eventually_eq_smul hx φ hden.continuousAt hφ hq)

/-- Let `e` be a trivialization of a bundle `L` with model fibre `F`, linear over `𝕜'`, let `σ`
and `τ` be sections of `L` that are `C^n` over `𝕜` at a point `x` of `e.baseSet`, and let `φ`
be a continuous `𝕜'`-linear functional on `F` that does not vanish on the coordinates
`(e ⟨x, σ x⟩).2` of `σ x`. If near `x` the function `q : B → 𝕜'` satisfies `τ p = q p • σ p`
wherever `σ p ≠ 0`, then `q` is `C^n` over `𝕜` at `x`. -/
theorem contMDiffAt_of_eventually_eq_smul [ContMDiffVectorBundle n F L IB]
    {σ τ : Π x, L x} {q : B → 𝕜'} {x : B} (hx : x ∈ e.baseSet)
    (hσ : ContMDiffAt IB (IB.prod 𝓘(𝕜, F)) n (fun p ↦ TotalSpace.mk' F p (σ p)) x)
    (hτ : ContMDiffAt IB (IB.prod 𝓘(𝕜, F)) n (fun p ↦ TotalSpace.mk' F p (τ p)) x)
    (φ : F →L[𝕜'] 𝕜') (hφ : φ (e ⟨x, σ x⟩).2 ≠ 0)
    (hq : ∀ᶠ p in 𝓝 x, σ p ≠ 0 → τ p = q p • σ p) :
    ContMDiffAt IB 𝓘(𝕜, 𝕜') n q x := by
  have hφd := (φ.restrictScalars 𝕜).contMDiff (n := n)
  have hnum := (hφd.contMDiffAt).comp x ((e.contMDiffAt_section_iff hx).1 hτ)
  have hden := (hφd.contMDiffAt).comp x ((e.contMDiffAt_section_iff hx).1 hσ)
  exact (hnum.div₀ hden hφ).congr_of_eventuallyEq
    (e.eventuallyEq_div_of_eventually_eq_smul hx φ hden.continuousAt hφ hq)

end General

section Differentiable

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {L : B → Type*} [TopologicalSpace (TotalSpace 𝕜' L)] [∀ x, TopologicalSpace (L x)]
  [∀ x, AddCommMonoid (L x)] [∀ x, Module 𝕜 (L x)] [∀ x, Module 𝕜' (L x)] [FiberBundle 𝕜' L]
  [VectorBundle 𝕜 𝕜' L] [ContMDiffVectorBundle 1 𝕜' L IB]
  (e : Trivialization 𝕜' (π 𝕜' L)) [e.IsLinear 𝕜'] [MemTrivializationAtlas e]

/-- Let `e` be a trivialization of a bundle `L` with model fibre `𝕜'`, linear over `𝕜'`, and
let `σ` and `τ` be sections of `L` that are differentiable over `𝕜` at a point `x` of
`e.baseSet`, with `σ x ≠ 0`. Then the ratio `p ↦ e.coordRatio (σ p) (τ p)` of `τ` to `σ`, read
in `e`, is differentiable over `𝕜` at `x`. -/
theorem mdifferentiableAt_coordRatio {σ τ : Π x, L x} {x : B} (hx : x ∈ e.baseSet)
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(𝕜, 𝕜')) (fun p ↦ TotalSpace.mk' 𝕜' p (σ p)) x)
    (hτ : MDifferentiableAt IB (IB.prod 𝓘(𝕜, 𝕜')) (fun p ↦ TotalSpace.mk' 𝕜' p (τ p)) x)
    (hσx : σ x ≠ 0) :
    MDifferentiableAt IB 𝓘(𝕜, 𝕜') (fun p ↦ e.coordRatio (σ p) (τ p)) x := by
  refine e.mdifferentiableAt_of_eventually_eq_smul hx hσ hτ (.id 𝕜' 𝕜')
    ((e.snd_apply_ne_zero_iff 𝕜' hx).2 hσx) ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with p hp hσp using e.eq_coordRatio_smul hp hσp _

end Differentiable

section ContMDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {n : ℕ∞ω}
  {L : B → Type*} [TopologicalSpace (TotalSpace 𝕜' L)] [∀ x, TopologicalSpace (L x)]
  [∀ x, AddCommMonoid (L x)] [∀ x, Module 𝕜 (L x)] [∀ x, Module 𝕜' (L x)] [FiberBundle 𝕜' L]
  [VectorBundle 𝕜 𝕜' L] [ContMDiffVectorBundle n 𝕜' L IB]
  (e : Trivialization 𝕜' (π 𝕜' L)) [e.IsLinear 𝕜'] [MemTrivializationAtlas e]

/-- Let `e` be a trivialization of a bundle `L` with model fibre `𝕜'`, linear over `𝕜'`, and
let `σ` and `τ` be sections of `L` that are `C^n` over `𝕜` at a point `x` of `e.baseSet`, with
`σ x ≠ 0`. Then the ratio `p ↦ e.coordRatio (σ p) (τ p)` of `τ` to `σ`, read in `e`, is `C^n`
over `𝕜` at `x`. -/
theorem contMDiffAt_coordRatio {σ τ : Π x, L x} {x : B} (hx : x ∈ e.baseSet)
    (hσ : ContMDiffAt IB (IB.prod 𝓘(𝕜, 𝕜')) n (fun p ↦ TotalSpace.mk' 𝕜' p (σ p)) x)
    (hτ : ContMDiffAt IB (IB.prod 𝓘(𝕜, 𝕜')) n (fun p ↦ TotalSpace.mk' 𝕜' p (τ p)) x)
    (hσx : σ x ≠ 0) :
    ContMDiffAt IB 𝓘(𝕜, 𝕜') n (fun p ↦ e.coordRatio (σ p) (τ p)) x := by
  refine e.contMDiffAt_of_eventually_eq_smul hx hσ hτ (.id 𝕜' 𝕜')
    ((e.snd_apply_ne_zero_iff 𝕜' hx).2 hσx) ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with p hp hσp using e.eq_coordRatio_smul hp hσp _

end ContMDiff

end Bundle.Trivialization

end
