/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder
public import TauCeti.Topology.PathComponent
import SymplecticGeometry.Geometry.Manifold.SmoothApprox.ZerothHomotopy
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern

/-!
# Reference loops with symplectic frames

To cap the one-periodic orbits of a free homotopy class `c` of loops in a symplectic manifold
`(M, ω)` by classes of cylinders, one fixes a reference loop in `c`, and to grade them, a
symplectic trivialization of `TM` along it. This file packages such a choice for every class.

A free homotopy class of loops is a path component
`c : ZerothHomotopy C(AddCircle (1 : ℝ), M)` of the free loop space.
`SymplecticGeometry.Floer.ReferenceLoops I ω` extends Tau Ceti's
`TauCeti.PathComponentBasepoints` of the free loop space, and chooses, for every such `c`,

* a smooth loop `point c : C(AddCircle 1, M)` in `c`, the basepoint of `c`;
* a symplectic frame `frame c t : G ≃L[ℝ] T_(point c t) M` along it, for `t ∈ [0, 1]`, with
  model `G = EuclideanSpace ℂ (Fin (finrank ℝ E / 2))` and its form `Im ⟪·, ·⟫_ℂ`, taking the same
  value at `t = 0` and `t = 1`. This is the model of Tau Ceti's
  `IsSmoothBasedCap.conleyZehnderIndex`, and the frame is of the kind that Tau Ceti's
  `TauCeti.IsSmoothCylinder.conleyZehnderIndex` and `TauCeti.SmoothTwoForm.frameConleyZehnderIndex`
  read: a frame along the periodic extension `s ↦ point c s` of the loop, on the unit interval,
  with `φ₀ 0 v = φ₀ 1 v`;
* when `c` contains a constant loop, the loop and the frame are both constant.

`SymplecticGeometry.Floer.ReferenceLoops.nonempty` shows that such a choice exists for a
fiberwise nondegenerate two-form `ω` when `M` is Hausdorff, σ-compact and boundaryless: a smooth
loop in each class comes from `ZerothHomotopy.exists_contMDiff_mk_eq`, a consequence of Tau
Ceti's Whitney approximation that applies since the circle is compact, and a periodic frame
along it from Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_isSymplecticFrame_loop`, which takes a periodic
unitary frame for a compatible almost complex structure.

## Main definitions

* `SymplecticGeometry.Floer.ReferenceLoops`: a smooth reference loop in every free homotopy class
  of loops, with a periodic symplectic frame along it, both constant on the classes of constant
  loops.

## Main results

* `SymplecticGeometry.Floer.ReferenceLoops.nonempty`: reference loops exist on a Hausdorff
  σ-compact manifold without boundary with a fiberwise nondegenerate two-form.
* `SymplecticGeometry.Floer.ReferenceLoops.contMDiff_point_coe`: the periodic extension
  `s ↦ point c s` of a reference loop to `ℝ` is smooth.
* `SymplecticGeometry.Floer.ReferenceLoops.point_eq_const`: on a class that contains a constant
  loop, the reference loop is constant.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1 and §3.2 (a reference loop in each free
  homotopy class, with a symplectic trivialization along it)
-/

public section

noncomputable section

open Module TauCeti TauCeti.SmoothTwoForm
open scoped Manifold

namespace SymplecticGeometry.Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]

/-- **Reference loops with symplectic frames** for a smooth two-form `ω` on `M`: a choice of a
basepoint `point c` in each path component `c` of the free loop space of `M`, smooth, with a
symplectic frame `frame c t : G ≃L[ℝ] T_(point c t) M` along it, for `t` in the unit interval,
with model `G = ℂⁿ`, `n = finrank ℝ E / 2`, and its form `Im ⟪·, ·⟫_ℂ`, taking the same value at
the two ends. When `c` contains a constant loop, `point c` and `frame c` are constant. -/
@[ext]
structure ReferenceLoops (ω : SmoothTwoForm I M)
    extends PathComponentBasepoints C(AddCircle (1 : ℝ), M) where
  /-- The reference loops are smooth. -/
  contMDiff_point (c : ZerothHomotopy C(AddCircle (1 : ℝ), M)) :
    ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (point c)
  /-- The frame along the reference loop of `c`, on the unit interval. -/
  frame (c : ZerothHomotopy C(AddCircle (1 : ℝ), M)) (t : unitInterval) :
    EuclideanSpace ℂ (Fin (finrank ℝ E / 2)) ≃L[ℝ] TangentSpace I (point c (t : ℝ))
  /-- The frame along a reference loop is a symplectic frame with model `Im ⟪·, ·⟫_ℂ`. -/
  isSymplecticFrame (c : ZerothHomotopy C(AddCircle (1 : ℝ), M)) :
    IsSymplecticFrame ω (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))))
      (fun t : unitInterval ↦ point c (t : ℝ)) (frame c)
  /-- The frame along a reference loop is periodic. -/
  frame_zero (c : ZerothHomotopy C(AddCircle (1 : ℝ), M)) (v) : frame c 0 v = frame c 1 v
  /-- On a class that contains a constant loop, the reference loop is constant. -/
  point_apply_eq_of_const (c : ZerothHomotopy C(AddCircle (1 : ℝ), M))
    (hc : ∃ m : M, ZerothHomotopy.mk (ContinuousMap.const _ m) = c) (t : AddCircle (1 : ℝ)) :
    point c t = point c 0
  /-- On a class that contains a constant loop, the frame along the reference loop is
  constant. -/
  frame_apply_eq_of_const (c : ZerothHomotopy C(AddCircle (1 : ℝ), M))
    (hc : ∃ m : M, ZerothHomotopy.mk (ContinuousMap.const _ m) = c) (t : unitInterval) (v) :
    frame c t v = frame c 0 v

namespace ReferenceLoops

variable {I} {ω : SmoothTwoForm I M}

/-- The periodic extension `s ↦ point c s` of a reference loop to the real line is smooth. -/
theorem contMDiff_point_coe (R : ReferenceLoops I ω)
    (c : ZerothHomotopy C(AddCircle (1 : ℝ), M)) :
    ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) fun s : ℝ ↦ R.point c s :=
  (R.contMDiff_point c).comp (AddCircle.contMDiff_coe 1 _)

/-- On a class `c` that contains a constant loop, the reference loop of `c` is the constant loop at
its value at `0`. -/
theorem point_eq_const (R : ReferenceLoops I ω) {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
    (hc : ∃ m : M, ZerothHomotopy.mk (ContinuousMap.const _ m) = c) :
    R.point c = ContinuousMap.const _ (R.point c 0) :=
  ContinuousMap.ext (R.point_apply_eq_of_const c hc)

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- A reference loop and a frame for one free homotopy class `c`: a smooth loop in `c`, constant
if `c` contains a constant loop, with a periodic symplectic frame along it, constant if the loop
is. -/
private theorem exists_loop_frame (hω : ω.IsNondegenerate)
    (c : ZerothHomotopy C(AddCircle (1 : ℝ), M)) :
    ∃ (γ : C(AddCircle (1 : ℝ), M))
      (φ : ∀ t : unitInterval,
        EuclideanSpace ℂ (Fin (finrank ℝ E / 2)) ≃L[ℝ] TangentSpace I (γ (t : ℝ))),
      ZerothHomotopy.mk γ = c ∧ ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) γ ∧
      IsSymplecticFrame ω (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))))
        (fun t : unitInterval ↦ γ (t : ℝ)) φ ∧ (∀ v, φ 0 v = φ 1 v) ∧
      ((∃ m : M, ZerothHomotopy.mk (ContinuousMap.const _ m) = c) →
        (∀ t, γ t = γ 0) ∧ ∀ t v, φ t v = φ 0 v) := by
  refine ZerothHomotopy.rec (fun f ↦ ?_) c
  -- The model `ℂⁿ` has the real dimension of `M`.
  have hW : finrank ℝ (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) = finrank ℝ E :=
    (finrank_real_of_complex _).trans (hω.two_mul_finrank_euclideanSpace (f 0)).symm
  by_cases hc : ∃ m : M, ZerothHomotopy.mk (ContinuousMap.const _ m) = ZerothHomotopy.mk f
  · -- The constant loop, with a constant frame.
    obtain ⟨m, hm⟩ := hc
    obtain ⟨φ, hφ, -⟩ := hω.exists_isSymplecticFrame_loop
      (ω₀ := imInnerSymplecticForm (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) hW
      (f := fun _ : unitInterval ↦ m) continuous_const rfl
    exact ⟨ContinuousMap.const _ m, fun _ ↦ φ 0, hm, contMDiff_const,
      hφ.comp (g := fun _ : unitInterval ↦ (0 : unitInterval)) continuous_const,
      fun _ ↦ rfl, fun _ ↦ ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
  · -- A smooth loop homotopic to `f`, with a periodic frame.
    obtain ⟨g, hg, hgf⟩ :=
      ZerothHomotopy.exists_contMDiff_mk_eq (I := 𝓘(ℝ)) (J := I) ⊤ (ZerothHomotopy.mk f)
    obtain ⟨φ, hφ, hφ₀₁⟩ := hω.exists_isSymplecticFrame_loop
      (ω₀ := imInnerSymplecticForm (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) hW
      (f := fun t : unitInterval ↦ g (t : ℝ))
      (g.continuous.comp ((AddCircle.continuous_mk' 1).comp continuous_subtypeVal))
      (by simp [AddCircle.coe_period])
    exact ⟨g, φ, hgf, hg, hφ, hφ₀₁, fun h ↦ (hc h).elim⟩

/-- **Reference loops exist** when `ω` is fiberwise nondegenerate and `M` is a Hausdorff
σ-compact manifold without boundary, with a finite-dimensional model space. -/
theorem nonempty (hω : ω.IsNondegenerate) : Nonempty (ReferenceLoops I ω) := by
  choose γ φ hγ hγω hφ hφ₀₁ hconst using exists_loop_frame (I := I) hω
  exact ⟨⟨⟨γ, hγ⟩, hγω, φ, hφ, hφ₀₁, fun c hc ↦ (hconst c hc).1, fun c hc ↦ (hconst c hc).2⟩⟩

end ReferenceLoops

end SymplecticGeometry.Floer

end
