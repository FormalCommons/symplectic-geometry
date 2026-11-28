/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.VectorBundle.Complex.FirstChernClass
public import SymplecticGeometry.Topology.VectorBundle.Complex.Structure
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SmoothZero
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree
public import SymplecticGeometry.Topology.VectorBundle.Complex.RestrictScalars
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.ComplexStructure
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.TransverseZeroCount
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import SymplecticGeometry.LinearAlgebra.Complex.Finrank

/-!
# The first Chern number as a count of zeros

Over a compact oriented surface, the first Chern number of a complex line bundle `L` is the number
of zeros of a section of `L`, counted with signs.

* `chernNumber_eq_sum_sectionIndex`, the topological form: for a continuous section with finitely
  many zeros of a complex line bundle over a compact homologically oriented surface, not
  necessarily connected, `chernNumber` is the sum over the zeros of Tau Ceti's local index
  `TauCeti.VectorBundleOrientation.sectionIndex`, for the orientation of `L` as a complex line.
  For a line bundle the first Chern class is the Euler class of the bundle
  (`firstChernClass_eq_complexEulerClass`), and Tau Ceti evaluates the Euler class on the
  fundamental class as the sum of the local indices
  (`TauCeti.VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex`).
* `chernNumber_eq_sum_sign_of_transverse`, the smooth form: let `M` be a closed `C¹` surface with
  an orientation `o`, `V` a real `C¹` vector bundle of rank two over `M` with a continuous complex
  structure `J`, so that `J.Fiber` is a complex line bundle, and `s` a `C¹` section of `V`
  transverse to the zero section: its linearization `TauCeti.sectionLinearization` is onto at
  every zero. Then `s` has finitely many zeros (`TauCeti.finite_sectionZero_of_contMDiff`), and
  the first Chern number of `J.Fiber` is the sum over the zeros of `1` where the linearization
  carries the orientation of the tangent plane to the complex orientation of the fibre and `-1`
  where it does not.

At a zero `z`, the local index is that of `s` seen as a section `x ↦ (J.fiberEquiv x).symm (s x)`
of the oriented real bundle `J.Fiber`, so the library's
`TauCeti.VectorBundleOrientation.sectionIndex_toHomologicalOrientation_eq_ite_of_boundaryless`
gives it as the orientation sign of the linearization of that section. The trivialization of
`J.Fiber` is that of `V` followed by a family of linear maps that is only continuous; since the
section vanishes at `z`, it is still differentiable at `z`
(`TauCeti.Bundle.ContinuousComplexStructure.mdifferentiableAt_trivializationAt_fiberEquiv_symm`),
and its linearization at `z` is that of `s` followed by `(J.fiberEquiv z).symm`
(`TauCeti.Bundle.ContinuousComplexStructure.sectionLinearization_fiberEquiv_symm`).

## Implementation notes

The complex structure is Tau Ceti's continuous one, `TauCeti.Bundle.ContinuousComplexStructure`;
a `C^n` complex structure `SymplecticGeometry.Bundle.ContMDiffComplexStructure` gives one through
`toContinuousComplexStructure`. The fibres of `J.Fiber` are those of `V`, and a section `s` of `V`
is read as the section `x ↦ (J.fiberEquiv x).symm (s x)` of `J.Fiber`. The sign at a zero is
stated directly, as `1` or `-1` according as a continuous linear equivalence equal to the
linearization carries the orientation `o.orientationAt z` to the canonical orientation of the
fibre (`TauCeti.VectorBundleOrientation.complex`), with no new definition.

This form of the sign follows Tau Ceti's
`TauCeti.VectorBundleOrientation.sectionIndex_toHomologicalOrientation_eq_ite` and
`TauCeti.VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sign`, in Tau Ceti's
`TauCeti/Geometry/Manifold/VectorBundle/Section/EulerNumber.lean`, through their versions for a
boundaryless model in the library's `Section/TransverseZeroCount.lean`; here the bundle is
`J.Fiber` with its complex orientation.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.7,
  Theorem 2.7.5.
* [R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §11 (the Euler
  class as a count of zeros of a section).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §§11 and 14.
-/

public section

open Bundle Module Set TauCeti TauCeti.Bundle
open scoped Manifold

namespace SymplecticGeometry

namespace Bundle

section Topological

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [ChartedSpace EM M] (o : HomologicalOrientation M EM 2) (hn : finrank ℝ EM = 2)
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  [FiniteDimensional ℂ G]
  {L : M → Type} [TopologicalSpace (TotalSpace G L)] [∀ x, AddCommGroup (L x)]
  [∀ x, Module ℝ (L x)] [∀ x, Module ℂ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
  [∀ x, TopologicalSpace (L x)] [FiberBundle G L] [VectorBundle ℂ G L]

open scoped VectorBundle.ComplexToReal

/-- **The first Chern number as a sum of local indices.** Let `L` be a complex line bundle, with
model `G` of complex dimension one, over a compact surface `M` with a homological orientation `o`,
and let `s` be a continuous section of `L` with finitely many zeros. Then the first Chern number
of `L` is the sum over the zeros of `s` of the local index of `s`, for the orientation of `L` as a
complex line. -/
theorem chernNumber_eq_sum_sectionIndex (hG : finrank ℂ G = 1) {s : ∀ x, L x}
    (hs : Continuous fun x ↦ TotalSpace.mk' G x (s x)) (hZ : {x | s x = 0}.Finite) :
    chernNumber o hn G L = ∑ z ∈ hZ.toFinset,
      (VectorBundleOrientation.reindex (finCongr (by rw [hG]))
        (VectorBundleOrientation.complex G L)).sectionIndex
        (by rw [finrank_real_eq_two_mul_finrank_complex, hG]) o hs z := by
  rw [chernNumber_def, firstChernClass_eq_complexEulerClass L (hG.trans (zero_add 1).symm),
    complexEulerClass_def]
  exact VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex _ _ o hs hn hZ

end Topological
section Smooth

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) 1 M] (hn : finrank ℝ EM = 2)
  (o : Manifold.Orientation 𝓘(ℝ, EM) M (Fin 2))
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V 𝓘(ℝ, EM)]
  (J : ContinuousComplexStructure F V) [Fact (finrank ℝ F = 2 * finrank ℂ ℂ)]

open scoped VectorBundle.ComplexToReal

omit [CompactSpace M] [ContMDiffVectorBundle 1 F V 𝓘(ℝ, EM)] in
open scoped Classical in
/-- **The local index at a transverse zero.** At a zero `z` of a `C¹` section `s` where the
linearization of `s` is onto, the local index of `s` for the complex orientation of `J.Fiber`
is `1` or `-1` according as the linearization carries the orientation of the tangent plane to
the complex orientation of the fibre or not. -/
private theorem sectionIndex_eq_ite {s : ∀ x, V x}
    (hs : ContMDiff 𝓘(ℝ, EM) (𝓘(ℝ, EM).prod 𝓘(ℝ, F)) 1 fun x ↦ TotalSpace.mk' F x (s x))
    (hs' : Continuous fun x ↦ TotalSpace.mk' ℂ x ((J.fiberEquiv x).symm (s x))) {z : M}
    (hz : s z = 0)
    (hsurj : Function.Surjective (sectionLinearization (F := F) 𝓘(ℝ, EM) id s z)) :
    (VectorBundleOrientation.reindex (finCongr Complex.two_mul_finrank_self)
        (VectorBundleOrientation.complex ℂ J.Fiber)).sectionIndex (n := 1)
        Complex.finrank_real_complex (o.toHomologicalOrientation hn) hs' z =
      if ∃ e : TangentSpace 𝓘(ℝ, EM) z ≃L[ℝ] J.Fiber z,
          (e : TangentSpace 𝓘(ℝ, EM) z →L[ℝ] J.Fiber z) =
            ((J.fiberEquiv z).symm : V z →L[ℝ] J.Fiber z).comp
              (sectionLinearization (F := F) 𝓘(ℝ, EM) id s z) ∧
          (o.orientationAt z).map (Fin 2) e.toLinearEquiv =
            VectorBundleOrientation.reindex (finCongr Complex.two_mul_finrank_self)
              (VectorBundleOrientation.complex ℂ J.Fiber) z
      then 1 else -1 := by
  have hhd : MDifferentiableAt 𝓘(ℝ, EM) 𝓘(ℝ, F) (fun x ↦ (trivializationAt F V z ⟨x, s x⟩).2) z :=
    ((contMDiffAt_totalSpace_iff.mp (hs z)).2).mdifferentiableAt one_ne_zero
  -- Seen as a section of `J.Fiber`, `s` is differentiable at `z`, with linearization that of `s`
  -- followed by `(J.fiberEquiv z).symm`.
  have hlin : sectionLinearization (F := ℂ) 𝓘(ℝ, EM) id (fun x ↦ (J.fiberEquiv x).symm (s x)) z =
      ((J.fiberEquiv z).symm : V z →L[ℝ] J.Fiber z).comp
        (sectionLinearization (F := F) 𝓘(ℝ, EM) id s z) :=
    J.sectionLinearization_fiberEquiv_symm ℂ (b := id) continuousAt_id hhd hz
  have hsd : MDifferentiableAt 𝓘(ℝ, EM) (𝓘(ℝ, EM).prod 𝓘(ℝ, ℂ))
      (fun x ↦ TotalSpace.mk' ℂ x ((J.fiberEquiv x).symm (s x))) z :=
    (mdifferentiableAt_totalSpace _ _).2 ⟨mdifferentiableAt_id,
      J.mdifferentiableAt_trivializationAt_fiberEquiv_symm ℂ (b := id) continuousAt_id hhd hz⟩
  have hreg : Function.Surjective (sectionLinearization (F := ℂ) 𝓘(ℝ, EM) id
      (fun x ↦ (J.fiberEquiv x).symm (s x)) z) := by
    rw [hlin]
    exact (J.fiberEquiv z).symm.surjective.comp hsurj
  rw [VectorBundleOrientation.sectionIndex_toHomologicalOrientation_eq_ite_of_boundaryless hn _
    Complex.finrank_real_complex o hs' (by rw [hz, map_zero]) hsd hreg, hlin]

open scoped Classical in
/-- **The first Chern number counts the zeros of a transverse section.** Let `M` be a closed `C¹`
surface with an orientation `o`, `V` a real `C¹` vector bundle of rank two over `M` with a
continuous complex structure `J`, and `s` a `C¹` section of `V` transverse to the zero section:
at every zero `z`, the linearization `Lz : T_z M → V_z` of `s` is onto. Then `s` has finitely many
zeros, and the first Chern number of the complex line bundle `J.Fiber` is the sum over the zeros
of `s` of `1` where `Lz` carries the orientation of `T_z M` to the complex orientation of the
fibre, and of `-1` where it does not.

Milestone: *First Chern number as an Euler number*. -/
theorem chernNumber_eq_sum_sign_of_transverse {s : ∀ x, V x}
    (hs : ContMDiff 𝓘(ℝ, EM) (𝓘(ℝ, EM).prod 𝓘(ℝ, F)) 1 fun x ↦ TotalSpace.mk' F x (s x))
    (htr : ∀ z, s z = 0 → Function.Surjective (sectionLinearization (F := F) 𝓘(ℝ, EM) id s z)) :
    {z | s z = 0}.Finite ∧
      chernNumber (o.toHomologicalOrientation hn) hn ℂ J.Fiber =
        ∑ᶠ z ∈ {z | s z = 0},
          if ∃ e : TangentSpace 𝓘(ℝ, EM) z ≃L[ℝ] J.Fiber z,
              (e : TangentSpace 𝓘(ℝ, EM) z →L[ℝ] J.Fiber z) =
                ((J.fiberEquiv z).symm : V z →L[ℝ] J.Fiber z).comp
                  (sectionLinearization (F := F) 𝓘(ℝ, EM) id s z) ∧
              (o.orientationAt z).map (Fin 2) e.toLinearEquiv =
                VectorBundleOrientation.reindex (finCongr Complex.two_mul_finrank_self)
                  (VectorBundleOrientation.complex ℂ J.Fiber) z
          then 1 else -1 := by
  have hF : finrank ℝ F = 2 := (Fact.out : finrank ℝ F = 2 * finrank ℂ ℂ).trans
    Complex.two_mul_finrank_self
  have : ∀ x, T2Space (V x) := FiberBundle.t2Space F V
  have : ∀ x, FiniteDimensional ℝ (V x) := fun x ↦ VectorBundle.finiteDimensional ℝ F V x
  have hZ : {z | s z = 0}.Finite :=
    finite_sectionZero_of_contMDiff (b := id) one_ne_zero hs
      (fun _ _ ↦ ContinuousLinearMap.isFredholm_of_finiteDimensional _) htr
      (fun _ _ ↦ by rw [index_sectionLinearization_of_finiteDimensional, hn, hF, sub_self])
  refine ⟨hZ, ?_⟩
  have hs' : Continuous fun x ↦ TotalSpace.mk' ℂ x ((J.fiberEquiv x).symm (s x)) :=
    ((J.totalSpaceHomeomorph ℂ).symm.continuous.comp hs.continuous).congr fun x ↦ by simp
  have hset : {x | (J.fiberEquiv x).symm (s x) = 0} = {x | s x = 0} := by
    ext x
    exact (J.fiberEquiv x).symm.map_eq_zero_iff
  rw [chernNumber_eq_sum_sectionIndex _ hn (finrank_self ℂ) hs' (hset ▸ hZ),
    finsum_mem_eq_finite_toFinset_sum _ hZ]
  refine Finset.sum_congr (by simp) fun z hz ↦ ?_
  have hz' : s z = 0 := hZ.mem_toFinset.1 (by simpa [hset] using hz)
  exact sectionIndex_eq_ite hn o J hs hs' hz' (htr z hz')

end Smooth

end Bundle

end SymplecticGeometry
