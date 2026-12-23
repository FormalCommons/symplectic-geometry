/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.ConleyZehnder
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.Cylinder

/-!
# The Conley–Zehnder index of a smooth based cap read through a cylinder

Tau Ceti grades a loop `γ` in two ways. A smooth based cap `u` of `γ`
(`TauCeti.Floer.IsSmoothBasedCap`) gives the index
`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex` of a family `Φ` of symplectic maps along
`γ`, read in a frame over `u` that is constant on the three edges `s = 1`, `t = 0`, `t = 1` of
the unit square. A smooth cylinder `u` from `γ` to a
reference loop `γ₀` (`TauCeti.IsSmoothCylinder`) with a periodic symplectic frame `φ₀` along `γ₀`
gives the index `TauCeti.IsSmoothCylinder.conleyZehnderIndex`, read in a frame of the cylinder
that extends `φ₀`.

A smooth based cap runs from its loop to the constant loop at its centre `x`, so it is a smooth
cylinder to that constant loop (`TauCeti.Floer.IsSmoothBasedCap.isSmoothCylinder`). This file
shows that the two indices then agree for every constant reference frame `φ₀` along the constant
loop (`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_isSmoothBasedCap_conleyZehnderIndex`). A
frame over the cap that is constant on the three edges is a frame of the cylinder extending its
own constant value at the centre; that value and `φ₀` differ by one linear symplectomorphism of
the models, which does not change the index through the cylinder
(`TauCeti.IsSmoothCylinder.conleyZehnderIndex_trans`). Equivalently, the change of frame between
two constant reference frames is a constant loop, of Maslov index zero.

## Main results

* `TauCeti.SmoothTwoForm.frameConleyZehnderIndex_congr`: the index in a frame depends only on the
  values of the frame and of the family, not on the loop they are written along.
* `TauCeti.Floer.IsSmoothBasedCap.isSmoothCylinder`: a smooth based cap is a smooth cylinder to
  the constant loop at its centre.
* `TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_isSmoothBasedCap_conleyZehnderIndex`: through a
  smooth based cap, read as a cylinder, the index in a constant reference frame is the index of
  the cap.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (the Conley–Zehnder index of
  a capped periodic orbit, in a trivialization that extends over the cap)
* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1 (the Conley–Zehnder index in a
  trivialization along a reference loop extended over a capping cylinder)
-/

public section

open Set Module
open scoped Manifold ContDiff Topology.Homotopy

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ω₀ : SymplecticForm W}

namespace SmoothTwoForm

/-- **The index in a frame only depends on values.** Let `χ`, `Φ` be a symplectic frame and a
family of linear maps preserving `σ` along `γ`, and `χ'`, `Φ'` the same along `γ'`. If `χ` and `χ'`
take the same values in the common model `E` of the tangent spaces, and so do `Φ` and `Φ'`, then
the Conley–Zehnder indices of `Φ` in `χ` and of `Φ'` in `χ'` agree. -/
theorem frameConleyZehnderIndex_congr [FiniteDimensional ℝ W] {γ γ' : unitInterval → M}
    {χ : ∀ t, W ≃L[ℝ] TangentSpace I (γ t)} {χ' : ∀ t, W ≃L[ℝ] TangentSpace I (γ' t)}
    (hχ : IsSymplecticFrame σ ω₀ γ χ) (hχ' : IsSymplecticFrame σ ω₀ γ' χ')
    {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    {Φ' : ∀ t, TangentSpace I (γ' 0) ≃L[ℝ] TangentSpace I (γ' t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v)
    (hΦ' : Continuous fun q : unitInterval × TangentSpace I (γ' 0) ↦
      (⟨γ' q.1, Φ' q.1 q.2⟩ : TangentBundle I M))
    (hΦ'σ : ∀ t u v, σ.eval₂ (γ' t) (Φ' t u) (Φ' t v) = σ.eval₂ (γ' 0) u v)
    (hχχ' : ∀ t v, χ t v = χ' t v) (hΦΦ' : ∀ t v, Φ t v = Φ' t v) :
    frameConleyZehnderIndex ω₀ hχ hΦ hΦσ = frameConleyZehnderIndex ω₀ hχ' hΦ' hΦ'σ := by
  rw [frameConleyZehnderIndex_def, frameConleyZehnderIndex_def]
  refine ω₀.conleyZehnderIndex_congr _ _ _ fun t ↦ ContinuousLinearMap.ext fun v ↦ ?_
  have hsymm : ∀ w : TangentSpace I (γ t), (χ t).symm w = (χ' t).symm w := fun w ↦
    (χ t).injective <| ((χ t).apply_symm_apply w).trans
      ((hχχ' t _).trans ((χ' t).apply_symm_apply w)).symm
  rw [framePath_apply, framePath_apply, hχχ' 0]
  exact (hsymm _).trans (congrArg (χ' t).symm (hΦΦ' t _))

end SmoothTwoForm

open SmoothTwoForm

namespace Floer

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **A smooth based cap is a smooth cylinder to the constant loop.** A smooth based cap `u` of a
loop `γ` at `x` is a smooth cylinder from the loop `t ↦ u (0, t)`, the periodic extension of `γ`,
to the constant loop at `x`. -/
theorem IsSmoothBasedCap.isSmoothCylinder {x : M} {γ : Ω M x} {u : ℝ × ℝ → M}
    (hu : IsSmoothBasedCap I γ u) : IsSmoothCylinder I (fun t ↦ u (0, t)) (fun _ ↦ x) u :=
  IsSmoothCylinder.mk hu.contMDiff (fun _ ↦ rfl)
    (fun t ht ↦ (hu.apply_one ⟨t, ht⟩).trans (Path.refl_apply _ _))
    (fun s hs ↦ (hu.apply_seam_one ⟨s, hs⟩).trans (hu.apply_seam ⟨s, hs⟩).symm)

end Floer

/-- **The index through a based cap is the index of the cap.** Let `σ` be fiberwise
nondegenerate and `u` a smooth based cap of a loop `γ` at `x` that is also a smooth cylinder from a
loop `γ'` to a loop `γ₀`, as it is from `t ↦ u (0, t)` to the constant loop at `x`
(`TauCeti.Floer.IsSmoothBasedCap.isSmoothCylinder`). Let `φ₀` be a constant symplectic frame along
`γ₀`, which is the constant loop at `x` on the unit interval. Then the Conley–Zehnder index of a
family `Φ` along `γ'` through the cylinder `u` in the reference frame `φ₀` is the index of the cap
`u` of a family `Ψ` along `γ` with the same values as `Φ`. -/
theorem IsSmoothCylinder.conleyZehnderIndex_eq_isSmoothBasedCap_conleyZehnderIndex
    [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ W]
    (h : σ.IsNondegenerate) {x : M} {γ : Ω M x} {γ' γ₀ : ℝ → M} {u : ℝ × ℝ → M}
    (hu : IsSmoothCylinder I γ' γ₀ u) (hcap : Floer.IsSmoothBasedCap I γ u)
    {φ₀ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (γ₀ t)}
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀)
    (hφ₀c : ∀ t v, φ₀ t v = φ₀ 0 v)
    {Φ : ∀ t : unitInterval, TangentSpace I (γ' 0) ≃L[ℝ] TangentSpace I (γ' t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ' 0) ↦
      (⟨γ' q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ' t) (Φ t u) (Φ t v) = σ.eval₂ (γ' 0) u v)
    {Ψ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΨ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Ψ q.1 q.2⟩ : TangentBundle I M))
    (hΨσ : ∀ t u v, σ.eval₂ (γ t) (Ψ t u) (Ψ t v) = σ.eval₂ (γ 0) u v)
    (hΦΨ : ∀ t v, Φ t v = Ψ t v) :
    hu.conleyZehnderIndex h hφ₀ (fun v ↦ (hφ₀c 1 v).symm) hΦ hΦσ =
      hcap.conleyZehnderIndex h hΨ hΨσ := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) :=
    ⟨h.two_mul_finrank_euclideanSpace x⟩
  -- A frame over the cap, constant on the three edges `s = 1`, `t = 0`, `t = 1`.
  obtain ⟨χ, hχ, -, hχ₀⟩ :=
    hcap.exists_unitary_isSymplecticFrame_eq_on_edges
      (G := EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) h.exists_compatible.choose_spec
  -- The change of model that carries the reference frame to the value of `χ` at the centre.
  have hx : γ₀ 0 = u (1, 0) := (hu.apply_one 0 ⟨le_rfl, zero_le_one⟩).symm
  set e : EuclideanSpace ℂ (Fin (finrank ℝ E / 2)) ≃L[ℝ] W := (χ (1, 0)).trans (φ₀ 0).symm
  have hev : ∀ v, φ₀ 0 (e v) = χ (1, 0) v := fun v ↦ (φ₀ 0).apply_symm_apply _
  have he : ∀ v w, ω₀ (e v) (e w) = imInnerSymplecticForm _ v w := fun v w ↦ by
    rw [← hφ₀.apply_apply 0, ← hχ.apply_apply (1, 0), hev, hev, Set.Icc.coe_zero, hx]
  -- Restricted to the unit square, `χ` is a frame of the cylinder extending `e` followed by `φ₀`.
  have hχc : IsCylinderFrame σ (imInnerSymplecticForm _) u (fun t ↦ e.trans (φ₀ t))
      (fun z ↦ χ (z.1, z.2)) :=
    { isSymplecticFrame :=
        hχ.comp (g := fun z : unitInterval × unitInterval ↦ ((z.1 : ℝ), (z.2 : ℝ))) (by fun_prop)
      seam := fun s v ↦
        (hχ₀ s 1 s.property ⟨zero_le_one, le_rfl⟩ (Or.inr (Or.inr rfl)) v).trans
          (hχ₀ s 0 s.property ⟨le_rfl, zero_le_one⟩ (Or.inr (Or.inl rfl)) v).symm
      apply_one := fun t v ↦
        (hχ₀ 1 t ⟨zero_le_one, le_rfl⟩ t.property (Or.inl rfl) v).trans
          ((hev v).symm.trans (hφ₀c t (e v)).symm) }
  refine (hu.conleyZehnderIndex_trans h hφ₀ (fun v ↦ (hφ₀c 1 v).symm) e he hΦ hΦσ).symm.trans ?_
  refine (hu.conleyZehnderIndex_eq h _ _ hχc hΦ hΦσ).trans
    (Eq.trans ?_ (hcap.conleyZehnderIndex_eq h hχ hχ₀ hΨ hΨσ).symm)
  exact frameConleyZehnderIndex_congr _ _ _ _ _ _ (fun _ _ ↦ rfl) hΦΨ

end TauCeti

end
