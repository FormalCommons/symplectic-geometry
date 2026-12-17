/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Projectivization.Hypersurface.Basic
public import SymplecticGeometry.LinearAlgebra.Projectivization.ZeroLocus
public import TauCeti.Geometry.Manifold.Projectivization.HypersurfaceSection
import SymplecticGeometry.AlgebraicTopology.Singular.HomologyMap
import SymplecticGeometry.RingTheory.MvPolynomial.Jacobian
import SymplecticGeometry.Topology.ComplexProjectiveSpace.SimplyConnected
import SymplecticGeometry.Topology.Homotopy.HomotopyGroup.ConnectedMap.PathConnected
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The Lefschetz hyperplane theorems for smooth projective hypersurfaces

Let `X ⊆ ℂℙⁿ⁺¹` be a smooth projective hypersurface of degree `d ≠ 0`. The inclusion
`X → ℂℙⁿ⁺¹` is `n`-connected: it induces bijections `π_k(X) → π_k(ℂℙⁿ⁺¹)` for `k < n` and a
surjection for `k = n`, and isomorphisms on singular homology `H_k(X; R) → H_k(ℂℙⁿ⁺¹; R)` for
`k < n`, with coefficients in any object `R` of an abelian category with coproducts. Hence `X` is
connected for `n ≠ 0` and simply connected for `2 ≤ n`.

These are Tau Ceti's Lefschetz theorems for a transverse hypersurface section
(`TauCeti.exists_joined_complexProjectiveZeroLocus_hypersurface`,
`TauCeti.bijective_homotopyGroupMap_complexProjectiveZeroLocus_hypersurface`,
`TauCeti.surjective_homotopyGroupMap_complexProjectiveZeroLocus_hypersurface`,
`TauCeti.isIso_homologyMap_complexProjectiveZeroLocus_hypersurface`), applied to the zero locus
of the empty family of polynomials, which is all of `ℂℙⁿ⁺¹`, cut by the hypersurface
`{X.poly = 0}`. They are carried to the inclusion `X → ℂℙⁿ⁺¹` along the homeomorphisms
`SmoothProjectiveHypersurface.homeomorphSection` and
`TauCeti.complexProjectiveZeroLocusHomeomorphOfIsEmpty`.

## Main results

* `SymplecticGeometry.SmoothProjectiveHypersurface.isNConnected_subtypeVal`: the inclusion is
  `n`-connected.
* `SymplecticGeometry.SmoothProjectiveHypersurface.bijective_homotopyGroupMap_subtypeVal` and
  `isIso_homologyMap_subtypeVal`: the inclusion induces bijections on `π_k` and isomorphisms on
  `H_k` for `k < n`.
* `SymplecticGeometry.SmoothProjectiveHypersurface.connectedSpace` (`n ≠ 0`) and
  `simplyConnectedSpace` (`2 ≤ n`).

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton (1963), §7.
* [A. Andreotti, T. Frankel, *The Lefschetz theorem on hyperplane sections*][AndreottiFrankel1959].
-/

public section

open CategoryTheory Limits Function Set Projectivization TauCeti
open scoped LinearAlgebra.Projectivization

namespace SymplecticGeometry

namespace SmoothProjectiveHypersurface

variable {n d : ℕ} (X : SmoothProjectiveHypersurface n d)

/-- A smooth hypersurface `X` is homeomorphic to the section of the zero locus of the empty
family, which is all of `ℂℙⁿ⁺¹`, by the hypersurface `{X.poly = 0}`. -/
noncomputable def homeomorphSection :
    X ≃ₜ (Subtype.val ⁻¹' complexProjectiveZeroLocus fun _ : Unit ↦ X.poly :
      Set (complexProjectiveZeroLocus (Empty.elim : Empty → MvPolynomial (Fin (n + 2)) ℂ))) :=
  (Homeomorph.setCongr X.carrier_def).trans (Homeomorph.Set.preimageVal (by simp)).symm

@[simp]
theorem coe_homeomorphSection_apply (x : X) :
    ((X.homeomorphSection x : complexProjectiveZeroLocus
      (Empty.elim : Empty → MvPolynomial (Fin (n + 2)) ℂ)) : ℙ ℂ (Fin (n + 2) → ℂ)) = x := by
  simp [homeomorphSection]

@[simp]
theorem coe_homeomorphSection_symm_apply
    (x : (Subtype.val ⁻¹' complexProjectiveZeroLocus fun _ : Unit ↦ X.poly :
      Set (complexProjectiveZeroLocus (Empty.elim : Empty → MvPolynomial (Fin (n + 2)) ℂ)))) :
    (X.homeomorphSection.symm x : ℙ ℂ (Fin (n + 2) → ℂ)) = x := by
  simp [homeomorphSection]

/-- The square relating the inclusion of `X` into `ℂℙⁿ⁺¹` to the inclusion of the hypersurface
section into the zero locus of the empty family. -/
theorem complexProjectiveZeroLocusHomeomorphOfIsEmpty_symm_comp_subtypeVal :
    (complexProjectiveZeroLocusHomeomorphOfIsEmpty
        (Empty.elim : Empty → MvPolynomial (Fin (n + 2)) ℂ)).symm.toContinuousMap.comp
        (ContinuousMap.subtypeVal X.carrier) =
      (ContinuousMap.subtypeVal
        (Subtype.val ⁻¹' complexProjectiveZeroLocus fun _ : Unit ↦ X.poly :
          Set (complexProjectiveZeroLocus
            (Empty.elim : Empty → MvPolynomial (Fin (n + 2)) ℂ)))).comp
        X.homeomorphSection.toContinuousMap :=
  ContinuousMap.ext fun _ ↦ Subtype.ext (by simp)

/-- The cone Jacobian of the empty family enlarged by the polynomial of `X` is surjective at
every point of its zero locus: the hypersurface `{X.poly = 0}` is transverse to `ℂℙⁿ⁺¹`. -/
theorem surjective_jacobiMatrixAt_sumElim :
    ∀ L ∈ complexProjectiveZeroLocus
        (Sum.elim (Empty.elim : Empty → MvPolynomial (Fin (n + 2)) ℂ) fun _ : Unit ↦ X.poly),
      Surjective (jacobiMatrixAt
        (Sum.elim (Empty.elim : Empty → MvPolynomial (Fin (n + 2)) ℂ) fun _ : Unit ↦ X.poly)
          L.rep).mulVec :=
  fun L hL ↦
    letI : Unique (Empty ⊕ Unit) := { default := .inr (), uniq := by rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩); rfl }
    mulVec_surjective_jacobiMatrixAt_iff_exists_eval_pderiv_ne_zero.2
      (X.smooth L (mem_complexProjectiveZeroLocus.2 fun _ v hv ↦
        mem_complexProjectiveZeroLocus.1 hL (.inr ()) v hv))

/-- **The Lefschetz hyperplane theorem in homotopy, for hypersurfaces.** For `d ≠ 0`, the
inclusion of a smooth hypersurface `X ⊆ ℂℙⁿ⁺¹` is `n`-connected: it induces injections
`π_k(X) → π_k(ℂℙⁿ⁺¹)` for `k < n` and surjections for `k ≤ n`, and every point of `ℂℙⁿ⁺¹` is
joined to a point of `X`. -/
theorem isNConnected_subtypeVal (hd : d ≠ 0) :
    (ContinuousMap.subtypeVal X.carrier).IsNConnected n := by
  rw [← X.homeomorphSection.isWeakHomotopyEquivalence.isNConnected_iff_of_comp_eq
    (complexProjectiveZeroLocusHomeomorphOfIsEmpty _).symm.isWeakHomotopyEquivalence
    X.complexProjectiveZeroLocusHomeomorphOfIsEmpty_symm_comp_subtypeVal]
  refine ⟨fun y ↦ ?_, fun k hk a ↦ ?_, fun k hk a ↦ ?_⟩
  · exact exists_joined_complexProjectiveZeroLocus_hypersurface (d := Empty.elim) isEmptyElim
      X.isHomogeneous hd (fun L _ _ ↦ mulVec_surjective_jacobiMatrixAt_of_isEmpty _ L.rep)
      X.surjective_jacobiMatrixAt_sumElim (by simp) y
  · exact (bijective_homotopyGroupMap_complexProjectiveZeroLocus_hypersurface (d := Empty.elim)
      isEmptyElim X.isHomogeneous hd
      (fun L _ _ ↦ mulVec_surjective_jacobiMatrixAt_of_isEmpty _ L.rep)
      X.surjective_jacobiMatrixAt_sumElim (by simpa using hk) a).injective
  · exact surjective_homotopyGroupMap_complexProjectiveZeroLocus_hypersurface (d := Empty.elim)
      isEmptyElim X.isHomogeneous hd
      (fun L _ _ ↦ mulVec_surjective_jacobiMatrixAt_of_isEmpty _ L.rep)
      X.surjective_jacobiMatrixAt_sumElim (by simpa [Nat.lt_succ_iff] using hk) a

/-- For `d ≠ 0`, the inclusion of a smooth hypersurface `X ⊆ ℂℙⁿ⁺¹` induces a bijection
`π_k(X, x) → π_k(ℂℙⁿ⁺¹, x)` for `k < n`, at every point `x` of `X`. Here `π_k` is indexed by
any finite type `J` of `k` cube directions. -/
theorem bijective_homotopyGroupMap_subtypeVal (hd : d ≠ 0) {J : Type*} [Finite J]
    (hJ : Nat.card J < n) (x : X) :
    Bijective (HomotopyGroup.map (N := J) (ContinuousMap.subtypeVal X.carrier)
      (rfl : (x : ℙ ℂ (Fin (n + 2) → ℂ)) = x)) :=
  ⟨(X.isNConnected_subtypeVal hd).map_injective J hJ x,
    (X.isNConnected_subtypeVal hd).map_surjective J hJ.le x⟩

/-- **The Lefschetz hyperplane theorem in homology, for hypersurfaces.** For `d ≠ 0`, the
inclusion of a smooth hypersurface `X ⊆ ℂℙⁿ⁺¹` induces isomorphisms on singular homology
`H_k(X; R) → H_k(ℂℙⁿ⁺¹; R)` for `k < n`, with coefficients in any object `R` of an abelian
category with coproducts. -/
theorem isIso_homologyMap_subtypeVal (hd : d ≠ 0) {C : Type*} [Category* C] [Abelian C]
    [HasCoproducts.{0} C] (R : C) {k : ℕ} (hk : k < n) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.subtypeVal X.carrier))) R k) := by
  have hj := isIso_homologyMap_complexProjectiveZeroLocus_hypersurface (d := Empty.elim)
    isEmptyElim X.isHomogeneous hd
    (fun L _ _ ↦ mulVec_surjective_jacobiMatrixAt_of_isEmpty _ L.rep)
    X.surjective_jacobiMatrixAt_sumElim R (k := k) (by simpa using hk)
  exact (ContinuousMap.isIso_homologyMap_iff_of_comp_eq R k
    (X.homeomorphSection.toHomotopyEquiv.isIso_homologyMap R k)
    ((complexProjectiveZeroLocusHomeomorphOfIsEmpty _).symm.toHomotopyEquiv.isIso_homologyMap R k)
    X.complexProjectiveZeroLocusHomeomorphOfIsEmpty_symm_comp_subtypeVal).1 hj

/-- For `d ≠ 0` and `n ≠ 0`, a smooth hypersurface `X ⊆ ℂℙⁿ⁺¹` is path-connected. -/
theorem pathConnectedSpace (hd : d ≠ 0) (hn : n ≠ 0) : PathConnectedSpace X :=
  ((X.isNConnected_subtypeVal hd).pathConnectedSpace_iff (Nat.one_le_iff_ne_zero.2 hn)).2
    inferInstance

/-- For `d ≠ 0` and `n ≠ 0`, a smooth hypersurface `X ⊆ ℂℙⁿ⁺¹` is connected. -/
theorem connectedSpace (hd : d ≠ 0) (hn : n ≠ 0) : ConnectedSpace X :=
  have := X.pathConnectedSpace hd hn
  inferInstance

/-- For `d ≠ 0` and `2 ≤ n`, a smooth hypersurface `X ⊆ ℂℙⁿ⁺¹` is simply connected, as
`ℂℙⁿ⁺¹` is. -/
theorem simplyConnectedSpace (hd : d ≠ 0) (hn : 2 ≤ n) : SimplyConnectedSpace X :=
  ((X.isNConnected_subtypeVal hd).simplyConnectedSpace_iff hn).2 inferInstance

end SmoothProjectiveHypersurface

end SymplecticGeometry

end
