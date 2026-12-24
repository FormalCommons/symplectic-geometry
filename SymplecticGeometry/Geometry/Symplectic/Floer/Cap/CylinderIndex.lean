/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.ConleyZehnder
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.Cylinder
import SymplecticGeometry.Geometry.Symplectic.Manifold.ConleyZehnder.CylinderTrans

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
cylinder to that constant loop (`TauCeti.Floer.IsSmoothBasedCap.isSmoothCylinder`); by
periodicity it is at `x` on the whole line `s = 1`
(`TauCeti.Floer.IsSmoothBasedCap.apply_one_eq`). This file
shows that the two indices then agree for every constant reference frame `φ₀` along the constant
loop (`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_isSmoothBasedCap_conleyZehnderIndex`). A
frame over the cap that is constant on the three edges is a frame of the cylinder extending its
own constant value at the centre; that value and `φ₀` differ by one linear symplectomorphism of
the models, which does not change the index through the cylinder
(`TauCeti.IsSmoothCylinder.conleyZehnderIndex_trans`). Equivalently, the change of frame between
two constant reference frames is a constant loop, of Maslov index zero.

The same holds when the cap is followed by the cylinder `(s, t) ↦ ℓ s` swept by a smooth curve `ℓ`
from the centre `x` to another point `m`, read in a constant frame along the constant loop at `m`
(`TauCeti.IsSmoothCylinder.conleyZehnderIndex_trans_eq_isSmoothBasedCap_conleyZehnderIndex`).
A frame of that cylinder extending the reference frame can be made independent of `t`, by
freezing it at its values on the edge `t = 0`. The index through the concatenation is then the
index through the cap in the constant frame that it gives at the centre
(`TauCeti.IsSmoothCylinder.conleyZehnderIndex_trans_of_isCylinderFrame`).

## Main results

* `TauCeti.Floer.IsSmoothBasedCap.isSmoothCylinder`: a smooth based cap is a smooth cylinder to
  the constant loop at its centre.
* `TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_isSmoothBasedCap_conleyZehnderIndex`: through a
  smooth based cap, read as a cylinder, the index in a constant reference frame is the index of
  the cap.
* `TauCeti.IsSmoothCylinder.conleyZehnderIndex_trans_eq_isSmoothBasedCap_conleyZehnderIndex`:
  the same through the cap followed by the cylinder swept by a smooth curve from its centre.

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

open SmoothTwoForm

namespace Floer

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **A smooth based cap stays at its centre on the whole line `s = 1`.** For a smooth based cap
`u` of a loop at `x`, `u (1, t) = x` for every `t : ℝ`, not only for `t ∈ [0, 1]`, since `u` is
`1`-periodic in `t`. -/
theorem IsSmoothBasedCap.apply_one_eq {x : M} {γ : Ω M x} {u : ℝ × ℝ → M}
    (hu : IsSmoothBasedCap I γ u) (t : ℝ) : u (1, t) = x :=
  hu.apply_one_eq_apply_zero (isSmoothBasedCap_refl x) t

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
  exact frameConleyZehnderIndex_reparam _ _ _ continuous_id rfl rfl _ _ _ (fun _ _ ↦ rfl) hΦΨ

/-- **The index through a based cap followed by a curve is the index of the cap.** Let `σ` be
fiberwise nondegenerate and `u` a smooth based cap of a loop `γ` at `x` that is also a smooth
cylinder from a loop `γ'` to the constant loop at `x`. Let `ℓ` be a curve such that
`(s, t) ↦ ℓ s` is a smooth cylinder from the constant loop at `x` to the constant loop at `m`, as
it is when `ℓ` is smooth with `ℓ 0 = x` and `ℓ 1 = m`, and let `φ₀` be a constant symplectic frame
along the constant loop at `m`. Then the Conley–Zehnder index of a family `Φ` along `γ'` through
the concatenation `rectangleTrans u (ℓ ∘ Prod.fst)` in the reference frame `φ₀` is the index of
the cap `u` of a family `Ψ` along `γ` with the same values as `Φ`. -/
theorem IsSmoothCylinder.conleyZehnderIndex_trans_eq_isSmoothBasedCap_conleyZehnderIndex
    [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ W]
    (h : σ.IsNondegenerate) {x m : M} {γ : Ω M x} {γ' : ℝ → M} {u : ℝ × ℝ → M} {ℓ : ℝ → M}
    (hu : IsSmoothCylinder I γ' (fun _ ↦ x) u) (hcap : Floer.IsSmoothBasedCap I γ u)
    (hv : IsSmoothCylinder I (fun _ ↦ x) (fun _ ↦ m) (ℓ ∘ Prod.fst))
    (huv : ∀ t, u (1, t) = (ℓ ∘ Prod.fst) (0, t))
    {φ₀ : unitInterval → W ≃L[ℝ] TangentSpace I m}
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun _ : unitInterval ↦ m) φ₀)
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
    (hu.trans hv huv).conleyZehnderIndex h hφ₀ (fun v ↦ (hφ₀c 1 v).symm) hΦ hΦσ =
      hcap.conleyZehnderIndex h hΨ hΨσ := by
  -- A frame of the cylinder swept by `ℓ` extending `φ₀`, frozen at its value on the edge `t = 0`.
  obtain ⟨χ', hχ'⟩ := hv.exists_isCylinderFrame h hφ₀ (fun v ↦ (hφ₀c 1 v).symm)
  -- Neither the cylinder nor `φ₀` depends on `t`, so the frozen frame is still a frame of the
  -- cylinder extending `φ₀`, and it is constant along the edge `s = 0`.
  have hχ : IsCylinderFrame σ ω₀ (γ₀ := fun _ ↦ m) (ℓ ∘ Prod.fst) φ₀ fun z ↦ χ' (z.1, 0) :=
    { isSymplecticFrame := hχ'.isSymplecticFrame.comp
        (g := fun z : unitInterval × unitInterval ↦ (z.1, 0)) (by fun_prop)
      seam := fun _ v ↦ (ContinuousLinearEquiv.refl_apply _ _ _).symm
      apply_one := fun t v ↦ (hχ'.apply_one 0 v).trans (hφ₀c t v).symm }
  rw [hu.conleyZehnderIndex_trans_of_isCylinderFrame h hv huv hφ₀ _ hχ hΦ hΦσ]
  exact hu.conleyZehnderIndex_eq_isSmoothBasedCap_conleyZehnderIndex h hcap
    (hχ.isSymplecticFrame_apply_zero hv) (fun _ _ ↦ rfl) hΦ hΦσ hΨ hΨσ hΦΨ

end TauCeti

end
