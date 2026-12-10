/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.VectorBundle.DetBundle.Frame

/-!
# The determinant transport between different models, on frames

Tau Ceti's `TauCeti.DetBundle.congrModelEquiv e x` transports the fibre over `x` of the
determinant line `TauCeti.DetBundle 𝕜 F E` to that of `TauCeti.DetBundle 𝕜 F' E'`, for a family
of continuous linear equivalences `e x : E x ≃L[𝕜] E' x` between vector bundles whose models `F`
and `F'` may differ. Tau Ceti has the isomorphisms of total spaces for one model
(`TauCeti.DetBundle.congrHomeomorph`) and for two (`TauCeti.DetBundle.congrModelHomeomorph`).
This file computes the transport on frames, and compares the two homeomorphisms:

* `TauCeti.DetBundle.congrModelEquiv_ofFrame`: the transport sends the determinant of a frame
  `φ : F ≃ E x` to the determinant of the frame `e x ∘ φ ∘ L` of `E' x`, where `L : F' ≃ F`
  sends the basis `Module.finBasis 𝕜 F'` to `Module.finBasis 𝕜 F`;
* `TauCeti.DetBundle.congrModelHomeomorph_eq_congrHomeomorph`: for one model, Tau Ceti's
  `TauCeti.DetBundle.congrModelHomeomorph` is `TauCeti.DetBundle.congrHomeomorph`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, §3.
-/

public section

open Bundle Module

namespace TauCeti.DetBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
  {E' : B → Type*} [∀ x, AddCommGroup (E' x)] [∀ x, Module 𝕜 (E' x)]
  [∀ x, TopologicalSpace (E' x)] [TopologicalSpace (TotalSpace F' E')]
  [FiberBundle F' E'] [VectorBundle 𝕜 F' E']

/-- **The transport of the determinant of a frame.** For `h : finrank 𝕜 F' = finrank 𝕜 F`, let
`L : F' ≃ F` send `Module.finBasis 𝕜 F'` to `Module.finBasis 𝕜 F` along `finCongr h`. Then the
transport `congrModelEquiv e x` sends the determinant of a frame `φ : F ≃ E x` to that of the
frame `e x ∘ φ ∘ L : F' ≃ E' x`. -/
theorem congrModelEquiv_ofFrame (e : ∀ x, E x ≃L[𝕜] E' x) (x : B)
    (h : finrank 𝕜 F' = finrank 𝕜 F) (φ : F ≃ₗ[𝕜] E x) :
    congrModelEquiv (F₁ := F) (F' := F') e x (ofFrame φ) =
      ofFrame (((finBasis 𝕜 F').equiv (finBasis 𝕜 F) (finCongr h)).trans
        (φ.trans (e x).toLinearEquiv)) := by
  rw [ofFrame_def, ofFrame_def, congrModelEquiv_ιMulti e x h.symm]
  congr 2
  ext i
  simp [Module.Basis.equiv_apply]

variable [CompleteSpace 𝕜]

section SameModel

variable {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F E₂)]
  [FiberBundle F E₂] [VectorBundle 𝕜 F E₂]

/-- For bundles with the same model, Tau Ceti's homeomorphism `congrModelHomeomorph` is
`TauCeti.DetBundle.congrHomeomorph`. -/
@[simp]
theorem congrModelHomeomorph_eq_congrHomeomorph (e : ∀ x, E x ≃L[𝕜] E₂ x)
    (he : Continuous (fun p : TotalSpace F E ↦ TotalSpace.mk' F p.proj (e p.proj p.snd))) :
    congrModelHomeomorph e he = congrHomeomorph e he := by
  refine Homeomorph.ext fun p ↦ ?_
  rw [congrModelHomeomorph_apply, congrHomeomorph_apply, congrModelEquiv_eq_congrEquiv]

end SameModel

end TauCeti.DetBundle

end
