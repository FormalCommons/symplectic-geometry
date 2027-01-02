/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Basic
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.TameUnitaryNormalization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ContinuousLinearMapAt

/-!
# Unitary normalization of a complex frame along a cylinder of a thickened trajectory

Let `x` be a thickened Floer trajectory, `i` one of its cylinders, and `F` a complex inner
product space with an orthonormal basis `e`. Along the cylinder, the almost complex structure is
that of the flow line, `σ.J ((x.flowLine i).curve s)` at the time `s`, and it is tamed by `ω`
(`σ.tames`). For a family `Φ₀ z : F → T_(x.cylinderMap i z) M` of real-linear maps, this file
defines its unitary normalization `x.cylinderUnitaryNormalization i e Φ₀`: at each point `z` of
the cylinder, the unitary normalization
`TauCeti.SmoothTwoForm.Tames.unitaryNormalizationAt` of `Φ₀ z` for the Hermitian product of the
tame structure at `z`.

When `Φ₀` is a complex frame, that is, invertible at each point, smooth into the tangent bundle on
each vector, of period one in `t`, and carrying multiplication by `Complex.I` to the structure of
the flow line, its normalization keeps these four properties, carries the inner product of `F` to
the Hermitian product of the tame structure, and is a symplectic frame for `Im ⟪·, ·⟫` far enough
along both ends of the cylinder: there the structure of the flow line is that of a vertex
(`Floer.PreTrajectory.eventually_J_curve_eq_atTop`, `eventually_J_curve_eq_atBot`), hence
compatible with `ω` (`Floer.JHSimplex.compatible_vertexJ`), and then the imaginary part of the
Hermitian product is `ω`, so that the normalization carries `Im ⟪·, ·⟫` to `ω`
(`TauCeti.SmoothTwoForm.Tames.eval₂_unitaryNormalizationAt_of_invariant`).
These are the facts that the fields of `Floer.ThickenedTrajectory.CylinderFrame` other than the
limits at the ends ask for.

## Main definitions and results

* `Floer.ThickenedTrajectory.cylinderUnitaryNormalization`: the unitary normalization of a family
  of real-linear maps along the cylinder `i`.
* `cylinderUnitaryNormalization_eq_unitaryNormalizationAt`: its value at a point where the
  structure of the flow line, the point of the cylinder and `Φ₀` are given.
* `cylinderUnitaryNormalization_apply_I_smul`, `isInvertible_cylinderUnitaryNormalization`,
  `contMDiff_cylinderUnitaryNormalization`, `cylinderUnitaryNormalization_add_one`: it is complex
  linear for the structure of the flow line, invertible, smooth into the tangent bundle on each
  vector, and of period one in `t`, when `Φ₀` is so.
* `hermitianCoreAt_inner_cylinderUnitaryNormalization`: it carries the inner product of `F` to
  the Hermitian product of the tame structure.
* `exists_isSymplecticFrame_cylinderUnitaryNormalization`: for some `R`, it is a symplectic frame
  for `Im ⟪·, ·⟫` on `R ≤ |s|`, in the form of the field `exists_isSymplecticFrame'` of
  `Floer.ThickenedTrajectory.CylinderFrame`.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5, (2.5.23): the metric `(ω(v, J w) + ω(w, J v)) / 2` of a tame pair.
* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (unitary trivializations
  along Floer cylinders).
-/

public noncomputable section

open TauCeti Filter
open scoped Manifold

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M]

variable [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}

variable (x : ThickenedTrajectory σ p q β h 𝔰 A) (i : Fin (x.domain.length + 1))
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]
  (e : OrthonormalBasis ι ℂ F) (Φ₀ : ℝ × ℝ → F →L[ℝ] E)

/-- **The unitary normalization of a family of real-linear maps along a cylinder.** For maps
`Φ₀ z : F → E`, read as maps into the tangent spaces at the points `x.cylinderMap i z`, its value
at `z` is the unitary normalization `Tames.unitaryNormalizationAt` of `Φ₀ z`, for the orthonormal
basis `e` and the Hermitian product at `x.cylinderMap i z` of `ω` and the structure
`σ.J ((x.flowLine i).curve z.1)` of the flow line, which `ω` tames. -/
def cylinderUnitaryNormalization (z : ℝ × ℝ) : F →L[ℝ] E :=
  (σ.tames ((x.flowLine i).curve z.1)).unitaryNormalizationAt e (x.cylinderMap i z) (Φ₀ z)

theorem cylinderUnitaryNormalization_def (z : ℝ × ℝ) :
    x.cylinderUnitaryNormalization i e Φ₀ z =
      (σ.tames ((x.flowLine i).curve z.1)).unitaryNormalizationAt e (x.cylinderMap i z)
        (Φ₀ z) :=
  (rfl)

variable {x i Φ₀}

/-- **The unitary normalization along a cylinder, for a given structure, point and map.** At a
point `z` where the structure of the flow line is `J`, the cylinder map is `y` and `Φ₀ z = L`, the
unitary normalization at `z` is that of `L` at `y` for `J`, with any proof that `ω` tames `J`. -/
theorem cylinderUnitaryNormalization_eq_unitaryNormalizationAt
    {J : SmoothAlmostComplexStructure I M} (hJ : ω.Tames J) {z : ℝ × ℝ}
    (hz : σ.J ((x.flowLine i).curve z.1) = J) {y : M} (hy : x.cylinderMap i z = y)
    {L : F →L[ℝ] E} (hL : Φ₀ z = L) :
    x.cylinderUnitaryNormalization i e Φ₀ z = hJ.unitaryNormalizationAt e y L := by
  rw [cylinderUnitaryNormalization_def]
  exact SmoothTwoForm.Tames.unitaryNormalizationAt_congr rfl hz _ _ e hy hL

/-- The unitary normalization along a cylinder carries multiplication by `Complex.I` to the
almost complex structure of the flow line. -/
theorem cylinderUnitaryNormalization_apply_I_smul (z : ℝ × ℝ) (v : F) :
    x.cylinderUnitaryNormalization i e Φ₀ z (Complex.I • v) =
      σ.J ((x.flowLine i).curve z.1) (x.cylinderMap i z)
        (x.cylinderUnitaryNormalization i e Φ₀ z v) := by
  rw [cylinderUnitaryNormalization_def]
  exact SmoothTwoForm.Tames.unitaryNormalizationAt_I_smul _ e _ _ v

/-- If `Φ₀ z` is invertible and carries multiplication by `Complex.I` to the structure of the flow
line, its unitary normalization at `z` is invertible. -/
theorem isInvertible_cylinderUnitaryNormalization {z : ℝ × ℝ} (hinv : (Φ₀ z).IsInvertible)
    (hI : ∀ v, Φ₀ z (Complex.I • v) = σ.J ((x.flowLine i).curve z.1) (x.cylinderMap i z) (Φ₀ z v)) :
    (x.cylinderUnitaryNormalization i e Φ₀ z).IsInvertible := by
  rw [cylinderUnitaryNormalization_def]
  exact SmoothTwoForm.Tames.isInvertible_unitaryNormalizationAt _ e hinv hI

/-- If `Φ₀ z` is injective and carries multiplication by `Complex.I` to the structure of the flow
line, its unitary normalization at `z` carries the inner product of `F` to the Hermitian product
`Tames.hermitianCoreAt` of the tame structure at `x.cylinderMap i z`. -/
theorem hermitianCoreAt_inner_cylinderUnitaryNormalization {z : ℝ × ℝ}
    (hinj : Function.Injective (Φ₀ z))
    (hI : ∀ v, Φ₀ z (Complex.I • v) = σ.J ((x.flowLine i).curve z.1) (x.cylinderMap i z) (Φ₀ z v))
    (u v : F) :
    letI := ((σ.J ((x.flowLine i).curve z.1)).almostComplexStructureAt
      (x.cylinderMap i z)).complexModule
    @inner ℂ (TangentSpace I (x.cylinderMap i z))
        ((σ.tames ((x.flowLine i).curve z.1)).hermitianCoreAt (x.cylinderMap i z)).toInner
        (x.cylinderUnitaryNormalization i e Φ₀ z u) (x.cylinderUnitaryNormalization i e Φ₀ z v) =
      inner ℂ u v := by
  simp only [cylinderUnitaryNormalization_def]
  exact SmoothTwoForm.Tames.hermitianCoreAt_inner_unitaryNormalizationAt _ e hinj hI u v

/-- If `Φ₀` has period one in `t` then so has its unitary normalization along the cylinder. -/
theorem cylinderUnitaryNormalization_add_one (hper : ∀ s t, Φ₀ (s, t + 1) = Φ₀ (s, t))
    (s t : ℝ) :
    x.cylinderUnitaryNormalization i e Φ₀ (s, t + 1) =
      x.cylinderUnitaryNormalization i e Φ₀ (s, t) := by
  rw [cylinderUnitaryNormalization_def, cylinderUnitaryNormalization_def, hper,
    x.cylinderMap_add_one]

/-- If `Φ₀` is smooth into the tangent bundle on each vector, injective at each point, and carries
multiplication by `Complex.I` to the structure of the flow line, then its unitary normalization
along the cylinder is smooth into the tangent bundle on each vector. -/
theorem contMDiff_cylinderUnitaryNormalization
    (hΦ₀ : ∀ v, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞)
      fun z ↦ (⟨x.cylinderMap i z, Φ₀ z v⟩ : TangentBundle I M))
    (hinj : ∀ z, Function.Injective (Φ₀ z))
    (hI : ∀ z v,
      Φ₀ z (Complex.I • v) = σ.J ((x.flowLine i).curve z.1) (x.cylinderMap i z) (Φ₀ z v))
    (v : F) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞)
      fun z ↦ (⟨x.cylinderMap i z, x.cylinderUnitaryNormalization i e Φ₀ z v⟩ :
        TangentBundle I M) := by
  have hJ := x.contMDiff_toEndomorphism_J_cylinderMap i
  simp only [cylinderUnitaryNormalization_def]
  rw [← contMDiffOn_univ] at hJ ⊢
  exact SmoothTwoForm.contMDiffOn_unitaryNormalizationAt σ.tames e (q := fun z ↦
    (x.flowLine i).curve z.1) hJ (fun w ↦ (hΦ₀ w).contMDiffOn) (fun z _ ↦ hinj z)
    (fun z _ ↦ hI z) v

/-- **The unitary normalization is symplectic near the ends.** Let `Φ₀` be a family of
invertible real-linear maps along the cylinder, smooth into the tangent bundle on each vector and
carrying multiplication by `Complex.I` to the structure of the flow line. Then there is `R` such
that on `R ≤ |s|` its unitary normalization carries `Im ⟪·, ·⟫` to `ω`, as a symplectic frame
along the cylinder map. -/
theorem exists_isSymplecticFrame_cylinderUnitaryNormalization
    (hinv : ∀ z, (Φ₀ z).IsInvertible)
    (hΦ₀ : ∀ v, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞)
      fun z ↦ (⟨x.cylinderMap i z, Φ₀ z v⟩ : TangentBundle I M))
    (hI : ∀ z v,
      Φ₀ z (Complex.I • v) = σ.J ((x.flowLine i).curve z.1) (x.cylinderMap i z) (Φ₀ z v)) :
    ∃ R : ℝ, SmoothTwoForm.IsSymplecticFrame ω (imInnerSymplecticForm F)
      (fun z : {z : ℝ × ℝ // R ≤ |z.1|} ↦ x.cylinderMap i z)
      fun z ↦ (isInvertible_cylinderUnitaryNormalization e (hinv z) (hI z)).toContinuousLinearEquiv
  := by
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (x.eventually_J_curve_eq_atTop i)
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.1 (x.eventually_J_curve_eq_atBot i)
  -- On `R ≤ |s|`, the structure of the flow line is that of a vertex, hence compatible with `ω`.
  have hcomp : ∀ s : ℝ, max R₁ (-R₂) ≤ |s| → ω.Compatible (σ.J ((x.flowLine i).curve s)) := by
    intro s hs
    rcases le_abs'.1 hs with hs | hs
    · rw [hR₂ s (by linarith [le_max_right R₁ (-R₂)])]
      exact σ.compatible_vertexJ _
    · rw [hR₁ s ((le_max_left _ _).trans hs)]
      exact σ.compatible_vertexJ _
  have := Module.Finite.of_basis e.toBasis
  have hjoint := Bundle.contMDiff_totalSpace_mk_apply_of_contMDiff (IB := I) (F := E)
    (V := TangentSpace I) (G := F) (f := x.cylinderMap i)
    (L := fun z ↦ x.cylinderUnitaryNormalization i e Φ₀ z)
    (contMDiff_cylinderUnitaryNormalization e hΦ₀ (fun z ↦ (hinv z).bijective.1) hI)
  exact ⟨max R₁ (-R₂), SmoothTwoForm.isSymplecticFrame_unitaryNormalizationAt σ.tames e
    (p := fun z : {z : ℝ × ℝ // max R₁ (-R₂) ≤ |z.1|} ↦ (x.flowLine i).curve z.val.1)
    (fun z ↦ hinv z) (fun z ↦ hI z) (fun z ↦ (hcomp z.val.1 z.property).invariant)
    (hjoint.continuous.comp (continuous_subtypeVal.prodMap continuous_id))⟩

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
