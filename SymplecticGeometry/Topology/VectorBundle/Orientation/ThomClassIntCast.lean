/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntCast
public import SymplecticGeometry.AlgebraicTopology.Cohomology.PairIntCast
public import SymplecticGeometry.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-!
# The Thom class over a commutative ring of an oriented bundle

Let `K` be a commutative ring and `o` an orientation of a real vector bundle `E` of rank `r`
over a base `B`, with `B`, the bundle and `K` in one universe `w`. The *canonical Thom class
over `K`*, `TauCeti.VectorBundleOrientation.canonicalThomClassIntCast K o hr`, is the image over
`K` (`TopPair.singularCohomologyIntCast`) of the integral canonical Thom class
`o.canonicalThomClass hr`: a class of `Hʳ(E, E₀; K)`, with chains and values in `K`. It is a
Thom class with coefficients `K`
(`TauCeti.VectorBundleOrientation.isThomClass_canonicalThomClassIntCast`), so that Tau Ceti's
Thom isomorphism and `TauCeti.IsThomClass.exists_eq_smul` apply to it. Its Euler class is the
image over `K` of Tau Ceti's integral Euler class of the orientation
(`TauCeti.VectorBundleOrientation.eulerClass_canonicalThomClassIntCast`). For `K = ℝ` it is the
real Thom class used for the real dual classes of submanifolds.

The key fact is about the model pair `(P, P ∖ {0})` of a real normed space `P` of dimension `r`:
the image over `K` of the integral generator `Orientation.modelThomGenerator ω hP` generates
`Hʳ(P, P ∖ {0}; K)` (`Orientation.span_singularCohomologyIntCast_modelThomGenerator`), in every
rank, `r = 0` included. The integral generator pairs to `1` with a class of
`Hᵣ(P, P ∖ {0}; ℤ)`; read through integral chains, its image over `K` pairs as the integral
class does, followed by the cast `ℤ → K`
(`TopPair.singularKronecker_singularCohomologyIntCast`), so it pairs to `1` as well. Since Tau
Ceti's `TauCeti.singularCohomologyComplSingletonFinrankEquivSelf` identifies
`Hʳ(P, P ∖ {0}; K)` with `K`, and a vector of `K` that some linear form sends to `1` is a unit,
it generates. The bundle statement then follows on each fibre from the naturality of the image
over `K` (`TopPair.singularCohomologyIntCast_naturality`) and the fibre restrictions of the
integral class
(`TauCeti.VectorBundleOrientation.singularCohomologyMap_fiberThomPairMap_canonicalThomClass`),
by `TauCeti.isThomClass_of_forall_span_fiber`, as for the integral class. The Euler class
statement follows from the compatibility of the image over `K` with
`TopPair.singularCohomologyπ` and with pull-backs, and from
`TauCeti.VectorBundleOrientation.canonicalThomClass_eq_thomClass`.

## Main definitions

* `TauCeti.VectorBundleOrientation.canonicalThomClassIntCast`: the image over `K` of the
  canonical Thom class.

## Main results

* `Orientation.span_singularCohomologyIntCast_modelThomGenerator`: the image over `K` of the
  generator of the model pair selected by an orientation generates its local cohomology over `K`.
* `singularCohomologyMap_fiberThomPairMap_canonicalThomClassIntCast`, in the namespace
  `TauCeti.VectorBundleOrientation`:
  the restriction of the canonical Thom class over `K` to each fibre pair is the image over `K` of
  the generator selected there.
* `TauCeti.VectorBundleOrientation.isThomClass_canonicalThomClassIntCast`: the canonical Thom
  class over `K` is a Thom class with coefficients `K`.
* `TauCeti.VectorBundleOrientation.canonicalThomClassIntCast_neg`: reversing the orientation
  negates it.
* `singularCohomologyMap_thomPairMapOfFiberwise_canonicalThomClassIntCast`, in the namespace
  `TauCeti.VectorBundleOrientation`: an orientation-preserving fibrewise isomorphism pulls it
  back to the canonical Thom class over `K`.
* `TauCeti.VectorBundleOrientation.eulerClass_canonicalThomClassIntCast`: in positive rank, its
  Euler class is the image over `K` of the integral Euler class of the orientation.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 and §10 (the Thom class with coefficients in a ring).
* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.1 (change of
  coefficients).
-/

public section

noncomputable section

open Bundle CategoryTheory Module TauCeti

universe w

namespace Orientation

variable (K : Type w) [CommRing K] {P : Type w} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]

/-- The generator of the model pair selected by an orientation pairs to `1` with a class of the
integral local homology `Hᵣ(P, P ∖ {0}; ℤ)`, in every rank `r`. -/
private theorem exists_singularKronecker_modelThomGenerator_eq_one {r : ℕ}
    (ω : Orientation ℝ P (Fin r)) (hP : finrank ℝ P = r) :
    ∃ z, ((TopPair.ofSubset (X := TopCat.of P) ({0}ᶜ : Set P)).singularKronecker ℤ r
      (ω.modelThomGenerator hP)).hom z = 1 := by
  cases r with
  | zero => exact ⟨_, kronecker_modelThomGenerator_zero ω hP⟩
  | succ n => exact ⟨_, (modelThomGenerator_eq_localCohomologyClass ω hP).symm ▸
    kronecker_localCohomologyClass ω hP⟩

/-- **The image over `K` of the model generator generates.** For a commutative ring `K` and an
orientation `ω` of a real normed space `P` of dimension `r`, the image over `K` of the integral
generator `ω.modelThomGenerator hP` generates the local cohomology `Hʳ(P, P ∖ {0}; K)` as a
`K`-module, in every rank, `r = 0` included. -/
theorem span_singularCohomologyIntCast_modelThomGenerator {r : ℕ}
    (ω : Orientation ℝ P (Fin r)) (hP : finrank ℝ P = r) :
    Submodule.span K
      {((TopPair.ofSubset (X := TopCat.of P) ({0}ᶜ : Set P)).singularCohomologyIntCast
      K r (ω.modelThomGenerator hP) : (TopPair.ofSubset (X := TopCat.of P)
        ({0}ᶜ : Set P)).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r)} = ⊤ := by
  set Q := TopPair.ofSubset (X := TopCat.of P) ({0}ᶜ : Set P)
  set x : Q.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r :=
    Q.singularCohomologyIntCast K r (ω.modelThomGenerator hP)
  obtain ⟨z, hz⟩ := exists_singularKronecker_modelThomGenerator_eq_one ω hP
  -- The `K`-linear form `φ` evaluating a class over `K` on `z` cast to `K` sends `x` to `1`.
  let zK : Q.singularHomology (C := ModuleCat.{w} K) (ModuleCat.of K K) r :=
    (SSetPair.intCastHomologyMap K (TopPair.toSSetPair.obj Q) r).hom z
  let φ : Q.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r →ₗ[K] K :=
    { toFun y := (Q.singularKronecker K r y).hom zK
      map_add' a b := by simp
      map_smul' c a := by simp }
  have hφ : φ x = 1 := by
    have hk := congrArg (fun f ↦ f.hom z)
      (TopPair.singularKronecker_singularCohomologyIntCast K _ r (ω.modelThomGenerator hP))
    have hk' := congrArg (fun f ↦ f.hom z)
      (Q.singularKronecker_singularCohomologyIntChainsIso_hom K r x)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hk hk'
    refine Eq.trans ?_ ((hk'.symm.trans hk).trans (by simp [hz]))
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    -- The identification of `K` with the restricted `K`-module `K`, and the restriction of
    -- scalars of a morphism, are the identity on elements, but their evaluation lemmas are stated
    -- for the underlying types, which `rw` does not identify with the carriers here.
    erw [ModuleCat.restrictScalarsAlgebraMapIso_hom_apply,
      ModuleCat.restrictScalars.map_apply (algebraMap ℤ K)]
  -- `Hʳ(P, P ∖ {0}; K)` is a copy of `K`, where a vector that a `K`-linear form sends to `1` is a
  -- unit, so it generates.
  subst hP
  let e := singularCohomologyComplSingletonFinrankEquivSelf (ModuleCat.of K K)
    (OpenPartialHomeomorph.refl P) (Set.mem_univ 0)
  refine e.span_singleton_eq_top_iff_isUnit.2 (IsUnit.of_mul_eq_one (φ (e.symm 1)) ?_)
  have hx : e.symm (e x) = e x • e.symm 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [← smul_eq_mul, ← map_smul, ← hx, e.symm_apply_apply, hφ]

end Orientation

namespace TauCeti.VectorBundleOrientation

variable (K : Type w) [CommRing K] {B : Type w} [TopologicalSpace B] {F : Type w}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] {r : ℕ}
  (o : VectorBundleOrientation F E (Fin r)) (hr : finrank ℝ F = r)

/-- **The canonical Thom class over a commutative ring of an oriented vector bundle.** For a
commutative ring `K` and an orientation `o` of a real vector bundle `E` of rank `r`, this is the
class of `Hʳ(E, E₀; K)`, with chains and values in `K`, that is the image over `K` of the
canonical Thom class `o.canonicalThomClass hr`. -/
def canonicalThomClassIntCast :
    (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r :=
  (thomPair F E).singularCohomologyIntCast K r (o.canonicalThomClass hr)

/-- The canonical Thom class over `K` is the image over `K` of the canonical Thom class. -/
theorem canonicalThomClassIntCast_def :
    o.canonicalThomClassIntCast K hr =
      (thomPair F E).singularCohomologyIntCast K r (o.canonicalThomClass hr) :=
  (rfl)

/-- The canonical Thom class over `K` restricts on the fibre pair over every point `b` to the
image over `K` of the generator selected by the orientation of `E_b`, read in any linear
trivialization `e` at `b`. -/
theorem singularCohomologyMap_fiberThomPairMap_canonicalThomClassIntCast
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet) :
    TopPair.singularCohomologyMap (fiberThomPairMap F E b) r (o.canonicalThomClassIntCast K hr) =
      TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
        (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom r
        (((TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomologyIntCast K r
          ((e.mapOrientation (Fin r) hb (o b)).modelThomGenerator hr)) :
            (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology
              (ModuleCat.of K K) K (ModuleCat.of K K) r) := by
  rw [canonicalThomClassIntCast_def,
    ← TopPair.singularCohomologyIntCast_naturality_apply,
    o.singularCohomologyMap_fiberThomPairMap_canonicalThomClass hr e hb,
    TopPair.singularCohomologyIntCast_naturality_apply]

/-- **The canonical Thom class over `K` is a Thom class** with coefficients `K`: transported to
the degree `finrank ℝ F = r`, it restricts to a generator of the cohomology over `K` of every
fibre pair. -/
theorem isThomClass_canonicalThomClassIntCast :
    IsThomClass F E (hr ▸ o.canonicalThomClassIntCast K hr :
      (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F)) :=
  isThomClass_of_forall_span_fiber hr _ fun _ ↦
    ⟨_, Orientation.span_singularCohomologyIntCast_modelThomGenerator K _ hr,
      o.singularCohomologyMap_fiberThomPairMap_canonicalThomClassIntCast K hr _ _⟩

/-- Reversing the orientation negates the canonical Thom class over `K`. -/
@[simp]
theorem canonicalThomClassIntCast_neg :
    (-o).canonicalThomClassIntCast K hr = -o.canonicalThomClassIntCast K hr := by
  rw [canonicalThomClassIntCast_def, canonicalThomClassIntCast_def, canonicalThomClass_neg,
    TopPair.singularCohomologyIntCast_neg]

/-- **The Euler class of the canonical Thom class over `K`.** For an orientation `o` of a real
vector bundle of rank `n + 1`, the Euler class (`TauCeti.eulerClass`, with coefficients `K`) of
the canonical Thom class over `K` is the image over `K` of the integral Euler class
`o.eulerClass hF ∈ Hⁿ⁺¹(B; ℤ)`. -/
theorem eulerClass_canonicalThomClassIntCast {n : ℕ}
    (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1) :
    TauCeti.eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E (n + 1)
        (o.canonicalThomClassIntCast K hF) =
      ((TopCat.of B).singularCohomologyIntCast K (n + 1) (o.eulerClass hF) :
        (TopCat.of B).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (n + 1)) := by
  rw [canonicalThomClassIntCast_def, canonicalThomClass_eq_thomClass, eulerClass_def,
    TauCeti.eulerClass_def, TauCeti.eulerClass_def, ConcreteCategory.comp_apply,
    TopCat.singularCohomologyIntCast_naturality_apply,
    TopPair.singularCohomologyπ_singularCohomologyIntCast_apply]
  -- The right side applies the same two maps, through the restriction of scalars along
  -- `ℤ → K`, which is the identity on elements (`ModuleCat.restrictScalars.map_apply`); `rw`
  -- does not see it, since the two sides read the classes in different carriers.
  rfl

section BaseMap

variable {B' : Type w} [TopologicalSpace B'] {F' : Type w} [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {E' : B' → Type w}
  [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)]
  [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  (o' : VectorBundleOrientation F' E' (Fin r)) (hr' : finrank ℝ F' = r) {g : C(B', B)}
  {φ : ∀ b', E' b' ≃L[ℝ] E (g b')}
  (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))

/-- **Naturality of the canonical Thom class over `K` under orientation-preserving bundle maps.**
For a fibrewise isomorphism `φ b' : E'_{b'} ≃ E_{g b'}` over `g` carrying the orientation `o' b'`
to `o (g b')` for every `b'`, the map of Thom pairs of `φ` pulls the canonical Thom class over `K`
of `(E, o)` back to the canonical Thom class over `K` of `(E', o')`. -/
theorem singularCohomologyMap_thomPairMapOfFiberwise_canonicalThomClassIntCast
    (ho : ∀ b', Orientation.map (Fin r) (φ b').toLinearEquiv (o' b') = o (g b')) :
    TopPair.singularCohomologyMap (thomPairMapOfFiberwise hφ) r
        (o.canonicalThomClassIntCast K hr) =
      o'.canonicalThomClassIntCast K hr' := by
  rw [canonicalThomClassIntCast_def, canonicalThomClassIntCast_def,
    ← o.singularCohomologyMap_thomPairMapOfFiberwise_canonicalThomClass hr o' hr' hφ ho,
    TopPair.singularCohomologyIntCast_naturality_apply]

end BaseMap

end TauCeti.VectorBundleOrientation

end
