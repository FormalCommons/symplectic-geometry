/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Normed.Module.ContinuousInverse
public import TauCeti.Topology.VectorBundle.Contractible
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import SymplecticGeometry.Topology.VectorBundle.Basic
import TauCeti.Topology.VectorBundle.Hom

/-!
# Transition maps of frames of a vector bundle

For two frames `Φ Φ' : ∀ x, W ≃L[R] V x` of a bundle `V` with model fibre `W`, over any semiring
`R`, `SymplecticGeometry.Bundle.frameTransition Φ Φ' x : W ≃L[R] W` is the transition map
`(Φ' x)⁻¹ ∘ Φ x`, in the order of Mathlib's `Bundle.Trivialization.coordChangeL`. It is the
identity from a frame to itself, transition maps compose, and inverting one swaps the two frames.
Pulling two frames back along a map `f` gives, at `y`, their transition map at `f y`
(`SymplecticGeometry.Bundle.frameTransition_pullback`).

Let `E` be a vector bundle over `X` with model fibre `F`, let `f : B → X` be a map and let
`ψ y : F ≃L[R] E (f y)` be a frame of `E` along `f`. Given a linear trivialization `e` of `E`,
`Bundle.Trivialization.frameTransition e ψ y : F ≃L[R] F` is the frame `ψ y` followed by the
fibre equivalence of `e` at `f y`, at the points where `f y` lies in the base set of `e`, and
the identity elsewhere. Over the base set it is the transition map from `ψ` to any frame whose
value at `y` is the inverse of the fibre equivalence of `e`
(`Bundle.Trivialization.frameTransition_eq_frameTransition`).

When the frame is continuous, as a map `B × F → TotalSpace F E`, and `F` is finite-dimensional,
the transition and its inverse are continuous on the preimage of the base set
(`Bundle.Trivialization.continuousOn_frameTransition`,
`Bundle.Trivialization.continuousOn_frameTransition_symm`), for fibres that are groups. Over the
base set the transition is the frame read in `e`, which is continuous there by Tau Ceti's
`TauCeti.continuousOn_continuousLinearMapAt_comp`. More generally, a family of linear maps
`L y : G → E (f y)` from a finite-dimensional space that is continuous into the total space is,
read in `e`, continuous on the preimage of the base set
(`Bundle.Trivialization.continuousOn_continuousLinearMapAt_comp`). It is the case of Tau Ceti's
`TauCeti.continuousOn_continuousLinearMapAt_comp_symmL` whose source is the trivial bundle with
fibre `G`. Composing the inverse of a frame with such a family gives a continuous family of
maps `G → F` (`SymplecticGeometry.Bundle.continuous_frame_symm_comp`), since by Tau Ceti's
`TauCeti.continuous_symm_apply_of_continuous_frame` it is continuous at each vector of `G`.

A pointwise version of that Tau Ceti lemma holds for any finite-dimensional source `G`, along any
filter: if isomorphisms `A x : G ≃L[R] E (f x)` have each vector `A x v` tending in the total
space to `A₀ v`, for an isomorphism `A₀ : G ≃L[R] E b₀`, and a point `s x` of `E (f x)` tends to
`s₀ ∈ E b₀` there, then `(A x)⁻¹ (s x)` tends to `A₀⁻¹ s₀`
(`Bundle.tendsto_continuousLinearEquiv_symm_apply`); in particular `(A x)⁻¹ (s x)` is continuous
at `x₀` when `A x v` and `s x` are (`Bundle.continuousAt_continuousLinearEquiv_symm_apply`). The
proof follows the route of `TauCeti.continuous_symm_apply_of_continuous_frame`: read `A x` in the
trivialization at `b₀` (Tau Ceti's `Bundle.Trivialization.tendsto_mk_nhds_mk_iff`), which gives
a family of maps `G →L[R] F` that converges by Tau Ceti's
`ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional`; its members
and its limit are invertible, so their inverses converge by Tau Ceti's
`ContinuousWithinAt.clm_inverse_of_eventually_isInvertible`, applied within the set of invertible
maps; apply them to the reading of `s x`. Tau Ceti's lemma asks for a frame with the model fibre
as its source that is continuous jointly in the point and the vector, and concludes continuity
everywhere.

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §2 (local trivializations and frames of vector bundles).
-/

public section

noncomputable section

open Bundle

namespace SymplecticGeometry.Bundle

/-! ### Transition maps between two frames -/

section FrameTransition

variable {R : Type*} [Semiring R] {M W : Type*} [AddCommMonoid W] [Module R W] [TopologicalSpace W]
  {V : M → Type*} [∀ x, AddCommMonoid (V x)] [∀ x, Module R (V x)] [∀ x, TopologicalSpace (V x)]
  (Φ Φ' Φ'' : ∀ x, W ≃L[R] V x) (x : M)

/-- The transition map `Φ'ₓ⁻¹ ∘ Φₓ` at the point `x` from a frame `Φ` of a bundle with model fibre
`W` to a frame `Φ'`. As a map it is in the order of Mathlib's `Trivialization.coordChangeL`. -/
def frameTransition : W ≃L[R] W :=
  (Φ x).trans (Φ' x).symm

/-- The transition map is the composite of `Φ x` with the inverse of `Φ' x`. -/
theorem frameTransition_def : frameTransition Φ Φ' x = (Φ x).trans (Φ' x).symm :=
  (rfl)

/-- The transition map sends `v` to `Φ'ₓ⁻¹ (Φₓ v)`. -/
@[simp]
theorem frameTransition_apply (v : W) : frameTransition Φ Φ' x v = (Φ' x).symm (Φ x v) :=
  (rfl)

/-- The transition map from a frame to itself is the identity. -/
@[simp]
theorem frameTransition_self : frameTransition Φ Φ x = ContinuousLinearEquiv.refl R W := by
  ext v
  simp

/-- Transition maps compose: going from `Φ` to `Φ'` and then to `Φ''` is going from `Φ` to
`Φ''`. -/
@[simp]
theorem frameTransition_trans :
    (frameTransition Φ Φ' x).trans (frameTransition Φ' Φ'' x) = frameTransition Φ Φ'' x := by
  ext v
  simp

/-- The inverse of the transition map from `Φ` to `Φ'` is the transition map from `Φ'` to `Φ`. -/
@[simp]
theorem frameTransition_symm : (frameTransition Φ Φ' x).symm = frameTransition Φ' Φ x := by
  ext v
  simp [frameTransition_def, ContinuousLinearEquiv.symm_trans_apply]

/-- The transition map between the pull-backs `y ↦ Φ (f y)` and `y ↦ Φ' (f y)` of two frames along
a map `f : N → M` is the transition map between `Φ` and `Φ'` at `f y`. -/
@[simp]
theorem frameTransition_pullback {N : Type*} (f : N → M) (y : N) :
    frameTransition (V := f *ᵖ V) (fun y ↦ Φ (f y)) (fun y ↦ Φ' (f y)) y =
      frameTransition Φ Φ' (f y) :=
  (rfl)

end FrameTransition

end SymplecticGeometry.Bundle

namespace Bundle.Trivialization

variable {R : Type*} [NontriviallyNormedField R] {B X : Type*} [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace R F]
  {E : X → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  {f : B → X} (e : Trivialization F (π F E)) [e.IsLinear R]

open Classical in
/-- A frame `ψ y : F ≃ E (f y)` of `E` along a map `f`, read in the trivialization `e`: at a
point `y` with `f y` in the base set of `e`, the automorphism `e ∘ ψ y` of the model fibre `F`;
at the other points, the identity. -/
def frameTransition (ψ : ∀ y, F ≃L[R] E (f y)) (y : B) : F ≃L[R] F :=
  if h : f y ∈ e.baseSet then (ψ y).trans (e.continuousLinearEquivAt R (f y) h)
  else ContinuousLinearEquiv.refl R F

variable {e} {ψ : ∀ y, F ≃L[R] E (f y)}

theorem frameTransition_of_mem {y : B} (h : f y ∈ e.baseSet) :
    e.frameTransition ψ y = (ψ y).trans (e.continuousLinearEquivAt R (f y) h) :=
  dite_eq_left h

theorem frameTransition_of_notMem {y : B} (h : f y ∉ e.baseSet) :
    e.frameTransition ψ y = ContinuousLinearEquiv.refl R F :=
  dite_eq_right h

/-- At a point over the base set, the transition sends `v` to the coordinate in `e` of the
vector `ψ y v`. -/
theorem frameTransition_apply_of_mem {y : B} (h : f y ∈ e.baseSet) (v : F) :
    e.frameTransition ψ y v = (e ⟨f y, ψ y v⟩).2 := by
  simp [frameTransition_of_mem h]

/-- Over the base set, the transition of the frame `ψ` in `e` is the transition map from `ψ` to
any frame `Φ'` along `f` whose value at `y` is the inverse of the fibre equivalence of `e` at
`f y`. -/
theorem frameTransition_eq_frameTransition {y : B} (h : f y ∈ e.baseSet)
    {Φ' : ∀ y, F ≃L[R] E (f y)} (hΦ' : Φ' y = (e.continuousLinearEquivAt R (f y) h).symm) :
    e.frameTransition ψ y = SymplecticGeometry.Bundle.frameTransition ψ Φ' y := by
  rw [frameTransition_of_mem h, SymplecticGeometry.Bundle.frameTransition_def, hΦ',
    ContinuousLinearEquiv.symm_symm]

end Bundle.Trivialization

namespace Bundle.Trivialization

variable {R : Type*} [NontriviallyNormedField R] [CompleteSpace R] {B X : Type*}
  [TopologicalSpace B] [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace R F]
  [FiniteDimensional R F] {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module R (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  {f : B → X} {ψ : ∀ y, F ≃L[R] E (f y)}
  (hψ : Continuous fun q : B × F ↦ TotalSpace.mk' F (f q.1) (ψ q.1 q.2))

include hψ in
/-- The transition of a continuous frame in a trivialization is continuous on the preimage of
the base set. -/
theorem continuousOn_frameTransition (e : Trivialization F (π F E)) [e.IsLinear R] :
    ContinuousOn (fun y ↦ (e.frameTransition ψ y : F →L[R] F)) (f ⁻¹' e.baseSet) := by
  refine (TauCeti.continuousOn_continuousLinearMapAt_comp hψ e).congr
    fun y (hy : f y ∈ e.baseSet) ↦ ?_
  ext v
  simp [frameTransition_apply_of_mem hy, e.coe_linearMapAt_of_mem hy]

include hψ in
/-- The inverse of the transition of a continuous frame in a trivialization is continuous on the
preimage of the base set. -/
theorem continuousOn_frameTransition_symm (e : Trivialization F (π F E)) [e.IsLinear R] :
    ContinuousOn (fun y ↦ ((e.frameTransition ψ y).symm : F →L[R] F)) (f ⁻¹' e.baseSet) :=
  fun y hy ↦ (continuousOn_frameTransition hψ e y hy).continuousLinearEquiv_symm

end Bundle.Trivialization

namespace Bundle.Trivialization

variable {R : Type*} [NontriviallyNormedField R] [CompleteSpace R] {B X : Type*}
  [TopologicalSpace B] [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace R F]
  {E : X → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] {f : B → X}

/-- Let `L y : G → E (f y)` be linear maps from a finite-dimensional space `G`, continuous as a
map `B × G → TotalSpace F E`. Read in a linear trivialization `e`, they form a family of maps
`G → F` that is continuous on the preimage of the base set of `e`. -/
theorem continuousOn_continuousLinearMapAt_comp {G : Type*} [NormedAddCommGroup G]
    [NormedSpace R G] [FiniteDimensional R G] {L : ∀ y, G →L[R] E (f y)}
    (hL : Continuous fun q : B × G ↦ TotalSpace.mk' F (f q.1) (L q.1 q.2))
    (e : Trivialization F (π F E)) [e.IsLinear R] :
    ContinuousOn (fun y ↦ (e.continuousLinearMapAt R (f y)).comp (L y)) (f ⁻¹' e.baseSet) := by
  simpa using TauCeti.continuousOn_continuousLinearMapAt_comp_symmL (E' := Bundle.Trivial B G)
    (g := f) (φ := L) (hL.comp (Bundle.Trivial.homeomorphProd B G).continuous) e
    (Bundle.Trivial.trivialization B G)

end Bundle.Trivialization

namespace SymplecticGeometry.Bundle

variable {R : Type*} [NontriviallyNormedField R] [CompleteSpace R] {B X : Type*}
  [TopologicalSpace B] [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace R F]
  [FiniteDimensional R F] {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module R (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle R F E] {f : B → X}

/-- Let `φ y : F ≃ E (f y)` be a continuous frame of a finite-rank vector bundle `E` along `f`,
with the model fibre as its source, and let `L y : G → E (f y)` be linear maps from a
finite-dimensional space `G`, continuous as a map `B × G → TotalSpace F E`. Then the maps
`(φ y)⁻¹ ∘ L y : G → F` depend continuously on `y`. -/
theorem continuous_frame_symm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace R G]
    [FiniteDimensional R G] {φ : ∀ y, F ≃L[R] E (f y)}
    (hφ : Continuous fun q : B × F ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2))
    {L : ∀ y, G →L[R] E (f y)}
    (hL : Continuous fun q : B × G ↦ TotalSpace.mk' F (f q.1) (L q.1 q.2)) :
    Continuous fun y ↦ ((φ y).symm : E (f y) →L[R] F).comp (L y) :=
  continuous_clm_apply.2 fun v ↦
    TauCeti.continuous_symm_apply_of_continuous_frame hφ (hL.comp (Continuous.prodMk_left v))

end SymplecticGeometry.Bundle

namespace Bundle

open Filter Topology

variable {R : Type*} [NontriviallyNormedField R] {B X : Type*}
  [TopologicalSpace B] [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace R F]
  {E : B → Type*} [∀ b, AddCommMonoid (E b)] [∀ b, Module R (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle R F E]

omit [TopologicalSpace X] in
/-- **A point of the fibres read in a converging frame.** Let `A x : G ≃ E (f x)` be isomorphisms
from a finite-dimensional space onto the fibres of a vector bundle along a map `f : X → B`, and
`s x ∈ E (f x)`. If along a filter `l` each vector `A x v` tends in the total space to `A₀ v`,
for an isomorphism `A₀ : G ≃ E b₀`, and `s x` tends to `s₀ ∈ E b₀`, then the coordinates
`(A x)⁻¹ (s x) ∈ G` tend to `A₀⁻¹ s₀`. -/
theorem tendsto_continuousLinearEquiv_symm_apply {G : Type*} [NormedAddCommGroup G]
    [NormedSpace R G] [FiniteDimensional R G] {l : Filter X} {f : X → B}
    {A : ∀ x, G ≃L[R] E (f x)} {s : ∀ x, E (f x)} {b₀ : B} {A₀ : G ≃L[R] E b₀} {s₀ : E b₀}
    (hA : ∀ v, Tendsto (fun x ↦ TotalSpace.mk' F (f x) (A x v)) l
      (𝓝 (TotalSpace.mk' F b₀ (A₀ v))))
    (hs : Tendsto (fun x ↦ TotalSpace.mk' F (f x) (s x)) l (𝓝 (TotalSpace.mk' F b₀ s₀))) :
    Tendsto (fun x ↦ (A x).symm (s x)) l (𝓝 (A₀.symm s₀)) := by
  set e := trivializationAt F E b₀
  have hb₀ : b₀ ∈ e.baseSet := mem_baseSet_trivializationAt F E b₀
  have hf : ∀ᶠ x in l, f x ∈ e.baseSet :=
    ((e.tendsto_mk_nhds_mk_iff R hb₀).1 hs).1 (e.open_baseSet.mem_nhds hb₀)
  -- The frames read in `e` converge, and are invertible, so their inverses converge.
  have hL : Tendsto (fun x ↦ e.continuousLinearMapAt R (f x) ∘L (A x : G →L[R] E (f x))) l
      (𝓝[{T | T.IsInvertible}] (e.continuousLinearMapAt R b₀ ∘L (A₀ : G →L[R] E b₀))) :=
    tendsto_nhdsWithin_iff.2
      ⟨ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional.1 fun v ↦
        ((e.tendsto_mk_nhds_mk_iff R hb₀).1 (hA v)).2,
      hf.mono fun x hx ↦
        (e.isInvertible_continuousLinearMapAt_comp_iff hx).2 ContinuousLinearMap.isInvertible_equiv⟩
  have hinv := ((continuousWithinAt_id.clm_inverse_of_eventually_isInvertible
    ((e.isInvertible_continuousLinearMapAt_comp_iff hb₀).2 ContinuousLinearMap.isInvertible_equiv)
    (eventually_nhdsWithin_of_forall fun _ h ↦ h)).tendsto.comp hL)
  have h := (isBoundedBilinearMap_apply.continuous.tendsto _).comp
    (hinv.prodMk_nhds ((e.tendsto_mk_nhds_mk_iff R hb₀).1 hs).2)
  rw [← e.inverse_continuousLinearMapAt_comp_apply hb₀ A₀ s₀]
  refine h.congr' ?_
  filter_upwards [hf] with x hx
  exact e.inverse_continuousLinearMapAt_comp_apply hx (A x) (s x)

/-- **A point of the fibres read in a moving frame.** Let `A x : G ≃ E (f x)` be isomorphisms from
a finite-dimensional space onto the fibres of a vector bundle along a map `f : X → B`, and
`s x ∈ E (f x)`, such that each vector `A x v`, and the point `s x`, move continuously in the
total space at `x₀`. Then the coordinates `(A x)⁻¹ (s x) ∈ G` are continuous at `x₀`. -/
theorem continuousAt_continuousLinearEquiv_symm_apply {G : Type*} [NormedAddCommGroup G]
    [NormedSpace R G] [FiniteDimensional R G] {f : X → B} {A : ∀ x, G ≃L[R] E (f x)}
    {s : ∀ x, E (f x)} {x₀ : X}
    (hA : ∀ v, ContinuousAt (fun x ↦ TotalSpace.mk' F (f x) (A x v)) x₀)
    (hs : ContinuousAt (fun x ↦ TotalSpace.mk' F (f x) (s x)) x₀) :
    ContinuousAt (fun x ↦ (A x).symm (s x)) x₀ :=
  tendsto_continuousLinearEquiv_symm_apply hA hs

end Bundle
