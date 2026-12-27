/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import SymplecticGeometry.Geometry.Symplectic.JHolomorphic.Energy.Surface
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

/-!
# Sums over a family of spheres of functions that vanish on constant maps

In the limit of a sequence of Floer trajectories, the spheres that bubble off are arranged in
trees, and these trees are built from smaller ones by joining, hanging, grafting and contracting.
Each such construction may add or remove constant spheres, which carry no energy and no homology
class. What the construction keeps is therefore the sum, over the spheres, of any quantity that
vanishes on constant maps.

This file names that statement. For a finite family of maps `U : ι → OnePoint ℂ → M` and a
functional `D`, `SymplecticGeometry.Floer.HasSphereSum U D` says that every function `f` on maps
`OnePoint ℂ → M`, with values in an additive commutative monoid, that vanishes on the constant
maps has `∑ x, f (U x) = D f`. Over the empty family, it says that `D f = 0` for every such `f`:
this is how the constructions say that a piece carries nothing, such as a component of a limit
that has no tree of spheres.

## Main definitions

* `SymplecticGeometry.Floer.HasSphereSum`: every function that vanishes on constant maps sums
  over the spheres `U` to `D f`.

## Main results

* `SymplecticGeometry.Floer.HasSphereSum.sum_eq`: the identity for one function `f`.
* `SymplecticGeometry.Floer.HasSphereSum.trans`: two such identities chained through a second
  family of spheres.
* `SymplecticGeometry.Floer.hasSphereSum_sumElim_iff`: a sum over one family of spheres together
  with several more families, indexed by `ι ⊕ Σ k, α k`, splits into the sums over each family.
* `SymplecticGeometry.Floer.HasSphereSum.sum_energy`: the energies of the spheres add up to the
  value of `D` at the energy, which vanishes on constant maps
  (`TauCeti.SmoothTwoForm.energy_const`).
* `SymplecticGeometry.Floer.hasSphereSum_iff_of_isEmpty`: over an empty family, the predicate says
  that `D f = 0` for every function `f` that vanishes on constant maps.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open scoped Manifold TauCeti.ComplexManifold

universe u

namespace SymplecticGeometry.Floer

variable {M ι κ : Type*}

/-- `HasSphereSum U D`: every function `f` on maps `OnePoint ℂ → M`, with values in an additive
commutative monoid `β : Type u`, that vanishes on the constant maps sums over the spheres `U` to
`D f`. The universe of `β` is a parameter `u` of the predicate. -/
def HasSphereSum [Fintype ι] (U : ι → OnePoint ℂ → M)
    (D : ∀ {β : Type u} [AddCommMonoid β], ((OnePoint ℂ → M) → β) → β) : Prop :=
  ∀ {β : Type u} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β), (∀ m, f (fun _ ↦ m) = 0) →
    ∑ x, f (U x) = D f

/-- `HasSphereSum U D` unfolded. -/
theorem hasSphereSum_iff [Fintype ι] {U : ι → OnePoint ℂ → M}
    {D : ∀ {β : Type u} [AddCommMonoid β], ((OnePoint ℂ → M) → β) → β} :
    HasSphereSum U D ↔ ∀ {β : Type u} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β),
      (∀ m, f (fun _ ↦ m) = 0) → ∑ x, f (U x) = D f :=
  Iff.rfl

/-- `HasSphereSum` for the spheres `u` together with the spheres `V k` of finitely many
families, indexed by `ι ⊕ Σ k, α k`: every function `f` that vanishes on constant maps has its
sum over `u` plus its sums over each family `V k` equal to `D f`. -/
theorem hasSphereSum_sumElim_iff [Fintype ι] [Fintype κ] {α : κ → Type*} [∀ k, Fintype (α k)]
    {u : ι → OnePoint ℂ → M} {V : (k : κ) → α k → OnePoint ℂ → M}
    {D : ∀ {β : Type u} [AddCommMonoid β], ((OnePoint ℂ → M) → β) → β} :
    HasSphereSum (Sum.elim u (Sigma.uncurry V)) D ↔
      ∀ {β : Type u} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β),
        (∀ m, f (fun _ ↦ m) = 0) → ∑ c, f (u c) + ∑ k, ∑ j, f (V k j) = D f := by
  simp only [hasSphereSum_iff, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_sigma, Sigma.uncurry]

namespace HasSphereSum

variable [Fintype ι] {U : ι → OnePoint ℂ → M}
  {D : ∀ {β : Type u} [AddCommMonoid β], ((OnePoint ℂ → M) → β) → β}

/-- The identity of `HasSphereSum U D` for one function `f` that vanishes on constant maps. -/
theorem sum_eq (h : HasSphereSum U D) {β : Type u} [AddCommMonoid β]
    (f : (OnePoint ℂ → M) → β) (hf : ∀ m, f (fun _ ↦ m) = 0) : ∑ x, f (U x) = D f :=
  h f hf

/-- If every function vanishing on constant maps has the same sum over the spheres `U` as over
the spheres `V`, and sums over `V` to `D f`, then it sums over `U` to `D f`. -/
theorem trans [Fintype κ] {V : κ → OnePoint ℂ → M}
    (hUV : HasSphereSum.{u} U fun f ↦ ∑ y, f (V y)) (hV : HasSphereSum V D) : HasSphereSum U D :=
  fun f hf ↦ (hUV f hf).trans (hV f hf)

/-- The energies of the spheres `U`, for any almost complex structures on `M` and on the sphere
and any orientation of the sphere, add up to the value of `D` at the energy, since a constant map
has energy zero. -/
theorem sum_energy {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (⊤ : ℕ∞) M] {D' : ∀ {β : Type} [AddCommMonoid β], ((OnePoint ℂ → M) → β) → β}
    (h : HasSphereSum U D') (ω : TauCeti.SmoothTwoForm I M)
    (J : TauCeti.SmoothAlmostComplexStructure I M)
    (j : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) (OnePoint ℂ))
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) (OnePoint ℂ) (Fin 2)) :
    ∑ x, ω.energy J j o (U x) = D' (ω.energy J j o) :=
  h.sum_eq _ TauCeti.SmoothTwoForm.energy_const

end HasSphereSum

/-- Over an empty family of spheres, `HasSphereSum U D` says that `D f = 0` for every function `f`
that vanishes on constant maps. -/
theorem hasSphereSum_iff_of_isEmpty [Fintype ι] [IsEmpty ι] {U : ι → OnePoint ℂ → M}
    {D : ∀ {β : Type u} [AddCommMonoid β], ((OnePoint ℂ → M) → β) → β} :
    HasSphereSum U D ↔ ∀ {β : Type u} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β),
      (∀ m, f (fun _ ↦ m) = 0) → D f = 0 := by
  simp only [hasSphereSum_iff, Finset.univ_eq_empty, Finset.sum_empty, eq_comm]

/-- Over an empty family of spheres, `D f = 0` for every function `f` that vanishes on constant
maps. -/
theorem HasSphereSum.eq_zero_of_isEmpty [Fintype ι] [IsEmpty ι] {U : ι → OnePoint ℂ → M}
    {D : ∀ {β : Type u} [AddCommMonoid β], ((OnePoint ℂ → M) → β) → β} (h : HasSphereSum U D)
    {β : Type u} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β) (hf : ∀ m, f (fun _ ↦ m) = 0) :
    D f = 0 :=
  hasSphereSum_iff_of_isEmpty.1 h f hf

end SymplecticGeometry.Floer

end
