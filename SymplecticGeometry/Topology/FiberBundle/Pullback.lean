/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.FiberBundle.Pullback
public import TauCeti.Topology.FiberBundle.Pullback.Section
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.VectorBundle.Constructions

/-!
# Maps into a pull-back bundle

For a map `f : X → B` and a bundle `V` over `B` with model fibre `F`, a family of maps
`φ y : F → V (f y)` defines a fibrewise map from the trivial bundle `Bundle.Trivial X F` to the
pull-back `f *ᵖ V`. This file shows that this map is continuous on total spaces as soon as the
family is continuous from `X × F` to the total space of `V`. This is how a frame of `V` along
`f` becomes a continuous fibrewise isomorphism onto the pull-back.

It also gives the pointwise form of Tau Ceti's `Bundle.Pullback.continuous_iff`: a map into the
total space of `f *ᵖ V` is continuous at a point exactly when its projection to the base and its
lift to the total space of `V` are. The proof is that of `Bundle.Pullback.continuous_iff`, with
`ContinuousAt` in place of `Continuous`.

## Main results

* `Bundle.Pullback.continuousAt_iff`: continuity at a point of a map into the total space of a
  pull-back bundle, through its projection and its lift.
* `Bundle.Pullback.continuous_totalSpaceMk_trivial`: a family of maps from the model fibre `F` to
  the fibres of `V` along `f : X → B`, continuous on `X × F`, is continuous from the trivial
  bundle `Bundle.Trivial X F` to the pull-back `f *ᵖ V`.
* `Bundle.Pullback.continuous_sectionPullback`: the pull-back `TauCeti.sectionPullback f σ` of a
  continuous section along a continuous map is continuous, by Tau Ceti's
  `Bundle.Pullback.continuous_section_comp`.
* `Bundle.Pullback.instIsModuleTopologySMul`: a fibre of `f *ᵖ E` carries the module topology
  for Tau Ceti's scalar action `Bundle.Pullback.instSMul` when the fibre of `E` it comes from
  does.
* `Bundle.Pullback.instContinuousConstSMulSMul`: multiplication by each scalar is continuous on a
  fibre of `f *ᵖ E`, for Tau Ceti's scalar action `Bundle.Pullback.instSMul`, when it is on the
  fibre of `E` it comes from.
* `Bundle.Pullback.instContinuousConstSMul`: the same for the scalar action of the fibre's module
  structure.

Tau Ceti's `Bundle.Pullback.instSMul` gives the fibres of `f *ᵖ E` a scalar action of their own,
which agrees with the action of their module structure only once instances are unfolded. Which of
the two `IsModuleTopology R ((f *ᵖ E) y)` is elaborated with depends on the instances of the
fibres of `E` and on what is imported. `Bundle.Pullback.instIsModuleTopologySMul` is for Tau
Ceti's action, and `Bundle.Pullback.instIsModuleTopology` of
`SymplecticGeometry/Topology/VectorBundle/Pullback.lean`, which imports this file, for the other;
together they cover both. Likewise `Bundle.Pullback.instContinuousConstSMulSMul` is for Tau Ceti's
action, and `Bundle.Pullback.instContinuousConstSMul` for the other. The latter is here, in a file
that imports Tau Ceti's action, because once `Bundle.Pullback.instSMul` is in scope, Mathlib's
`ContinuousSMul.continuousConstSMul` resolves its scalar action to it, so that
`ContinuousConstSMul R ((f *ᵖ E) y)` for the module's action is no longer found that way. Sums of
sections of bundles built on pull-backs, such as Mathlib's `ContMDiffSection.instAddCommGroup`
on bundles of linear maps out of a pull-back, need that instance. So that it stays in scope,
every library file through whose public imports `TauCeti.Topology.FiberBundle.Pullback` is
re-exported also re-exports this file. Tau Ceti's action can enter the library directly, through
`TauCeti.Topology.FiberBundle.Pullback` or `TauCeti.Topology.FiberBundle.MapFiber`, or through
another Tau Ceti module that publicly imports one of them, such as
`TauCeti.Topology.FiberBundle.Principal.Basic` or
`TauCeti.Geometry.Manifold.FiberBundle.Pullback.Basic`. This file is publicly imported at the
outermost library files where such a Tau Ceti module comes in, that is, where no other public
library import already passes this file on; the library files that import those receive it from
them. The rule is about the transitive closure of public imports, not about which modules a file
names, so it is to be checked on that closure, over the library and the pinned Tau Ceti; nothing
in CI checks it. This file and the files it imports are exempt.
-/

public section

open Bundle

namespace Bundle.Pullback

variable {B F : Type*} {V : B → Type*} [TopologicalSpace F]
  [TopologicalSpace (TotalSpace F V)] {X : Type*} [TopologicalSpace X]

omit [TopologicalSpace F] in
/-- A map `g` into the total space of a pull-back bundle `f *ᵖ V` is continuous at `z` exactly
when its projection to the base `X` and its lift to the total space of `V` are continuous at
`z`. -/
theorem continuousAt_iff {Z : Type*} [TopologicalSpace Z] {f : X → B}
    {g : Z → TotalSpace F (f *ᵖ V)} {z : Z} :
    ContinuousAt g z ↔
      ContinuousAt (fun z ↦ (g z).proj) z ∧ ContinuousAt (fun z ↦ Pullback.lift f (g z)) z :=
  (inducing_pullbackTotalSpaceEmbedding F V f).continuousAt_iff.trans (Prod.tendsto_iff _ _)

/-- A family of maps `φ y : F → V (f y)` along `f : X → B`, continuous as a map from `X × F` to
the total space of `V`, is continuous as a fibrewise map from the trivial bundle `X × F` to the
pull-back `f *ᵖ V`. -/
theorem continuous_totalSpaceMk_trivial {f : X → B} {φ : ∀ y, F → V (f y)}
    (hφ : Continuous fun q : X × F ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2)) :
    Continuous fun p : TotalSpace F (Trivial X F) ↦
      TotalSpace.mk' F (E := f *ᵖ V) p.proj (φ p.proj p.snd) :=
  Pullback.continuous_iff.2 ⟨FiberBundle.continuous_proj F _,
    hφ.comp (Trivial.homeomorphProd X F).continuous⟩

omit [TopologicalSpace F] in
/-- The pull-back `TauCeti.sectionPullback f σ` of a continuous section `σ` of `V` along a
continuous map `f : X → B` is a continuous section of `f *ᵖ V`. This is Tau Ceti's
`Bundle.Pullback.continuous_section_comp`, stated for `TauCeti.sectionPullback`, whose
definition is not exposed. -/
theorem continuous_sectionPullback [TopologicalSpace B] {σ : ∀ b, V b}
    (hσ : Continuous fun b ↦ TotalSpace.mk' F b (σ b)) {f : X → B} (hf : Continuous f) :
    Continuous fun y ↦ TotalSpace.mk' F y (TauCeti.sectionPullback f σ y) := by
  simpa only [TauCeti.sectionPullback_apply] using continuous_section_comp hσ hf

/-- A fibre of the pull-back `f *ᵖ E` carries the module topology, for Tau Ceti's scalar action
`Bundle.Pullback.instSMul`, when the fibre of `E` it comes from does. The instance for the action
of the fibre's module structure is `Bundle.Pullback.instIsModuleTopology`. -/
instance instIsModuleTopologySMul {R : Type*} [Semiring R] [TopologicalSpace R] {E : B → Type*}
    [∀ b, AddCommMonoid (E b)] [∀ b, Module R (E b)] [∀ b, TopologicalSpace (E b)]
    (f : X → B) (y : X) [IsModuleTopology R (E (f y))] :
    @IsModuleTopology R _ ((f *ᵖ E) y) _ (Bundle.Pullback.instSMul f y) _ :=
  inferInstanceAs (IsModuleTopology R (E (f y)))

/-- Multiplication by each scalar on a fibre of the pull-back `f *ᵖ E` is continuous, for Tau
Ceti's scalar action `Bundle.Pullback.instSMul`, when it is on the fibre of `E` it comes from.
The instance for the action of the fibre's module structure is
`Bundle.Pullback.instContinuousConstSMul`. -/
instance instContinuousConstSMulSMul {R : Type*} {E : B → Type*} [∀ b, SMul R (E b)]
    [∀ b, TopologicalSpace (E b)] (f : X → B) (y : X) [ContinuousConstSMul R (E (f y))] :
    ContinuousConstSMul R ((f *ᵖ E) y) :=
  inferInstanceAs (ContinuousConstSMul R (E (f y)))

/-- Multiplication by each scalar on a fibre of the pull-back `f *ᵖ E` is continuous when it is
on the fibre of `E` it comes from. The action is that of the module structure of the fibre; the
instance for Tau Ceti's action `Bundle.Pullback.instSMul` is
`Bundle.Pullback.instContinuousConstSMulSMul`. -/
instance instContinuousConstSMul {R : Type*} [Semiring R] {E : B → Type*}
    [∀ b, AddCommMonoid (E b)] [∀ b, Module R (E b)] [∀ b, TopologicalSpace (E b)] (f : X → B)
    (y : X) [ContinuousConstSMul R (E (f y))] : ContinuousConstSMul R ((f *ᵖ E) y) :=
  inferInstanceAs (ContinuousConstSMul R (E (f y)))

end Bundle.Pullback

end
