/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic
public import SymplecticGeometry.Topology.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Topology.FiberBundle.Pullback

/-!
# Domain-dependent hom sections along a moving base point

Tau Ceti's `TauCeti.DomainDependentHomSection I M IP P n` are `Cⁿ` sections over a product
`P × M` of the bundle of real-linear maps `T_x P → T_y M`. This file reads such a section `A`
along a moving point of `P × M`, with the value read in a fixed trivialization of the tangent
bundle of `M`:

* `TauCeti.DomainDependentHomSection.contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp`:
  for `b : N → P × M` that is `Cⁿ` at `p₀`, a moving point `zf : N → Q` and linear maps
  `D p : T_{zf p} Q → T_{(b p).1} P` that are `Cⁿ` at `p₀` in tangent coordinates, the map
  `p ↦ T_{q₀}((b p).2) ∘ A (b p) ∘ D p ∘ S(zf p)` is `Cⁿ` at `p₀`, where `T_{q₀}` is the
  trivialization at `q₀`, `S` is the inverse of the trivialization of `TQ` at `zf p₀`, and
  `(b p₀).2` lies in the chart source at `q₀`.
* `TauCeti.DomainDependentHomSection.contMDiffOn_continuousLinearMapAt_comp_tangentHom`: its
  case at a fixed point `x : P`, with `D` the identity: the map `y ↦ T_{y₀}(y) ∘ A (x, y)` is
  `Cⁿ` on the chart source at `y₀`.

The fibre maps of a finite sum of sections are the sums of their fibre maps
(`TauCeti.DomainDependentHomSection.tangentHom_sum`).

The sum and the other additive operations come from Mathlib's
`ContMDiffSection.instAddCommGroup`, which needs multiplication by a real scalar to be
continuous on the fibres `(ContMDiffMap.snd *ᵖ TangentSpace I) q` of the vertical tangent
bundle, for the action of their module structure. Without other instances this is found through
Tau Ceti's `Bundle.Pullback.instContinuousSMul`. Once Tau Ceti's `Bundle.Pullback.instSMul` of
`TauCeti/Topology/FiberBundle/Pullback.lean` is in scope, as it is in every file that imports
`TauCeti.Topology.FiberBundle.MapFiber` (for example through
`SymplecticGeometry/Topology/FiberBundle/Trivialization.lean`), instance search takes that
action instead of the module's, the two agree only after their instances are unfolded, and the
search fails. This file therefore imports `SymplecticGeometry/Topology/VectorBundle/Pullback.lean`
publicly, whose `Bundle.Pullback.instContinuousConstSMul` gives the continuity for the module's
action directly; the two examples after `tangentHom_sum` check the additive structure with Tau
Ceti's action in scope. A lower priority for Tau Ceti's `Bundle.Pullback.instSMul`, or its
definition through the module structure where the fibres have one, would remove the conflict in
Tau Ceti itself.

It also builds such a section from a map of total spaces:

* `TauCeti.DomainDependentHomSection.ofContMDiffTangentBundle`: for `P` of finite dimension, a
  family of linear maps `T (x, y) : T_x P → T_y M` such that `(v, y) ↦ (y, T (x, y) v)` is a
  `Cⁿ` map `TP × M → TM`, as a section, with fibre maps `T`
  (`TauCeti.DomainDependentHomSection.tangentHom_ofContMDiffTangentBundle`).
* `TauCeti.mem_inhomogeneousTerms_iff_tangentHom_isComplexAntilinear`: such a section is an
  inhomogeneous term exactly when its fibre maps are complex antilinear, for the structure of `P`
  and the frozen structures on `M`. Tau Ceti has the direction from terms to antilinear maps.
* `SymplecticGeometry.contMDiff_complexAntilinearPart_tangentBundle`: when such a family is `Cⁿ`
  as a map `TP × M → TM`, so is its complex-antilinear part for almost complex structures of `P`
  and of `M`. The antilinear part `½ (T v + J (T (j v)))` is assembled with Tau Ceti's
  `ContMDiff.add_sectionAlong` and `ContMDiff.smul_totalSpace`, and Mathlib's
  `ContMDiff.clm_bundle_apply`.

On the chart source at `q₀`, the trivialization `T_{q₀}` is the derivative of the extended chart
(`TangentBundle.continuousLinearMapAt_trivializationAt`). The first result is Tau Ceti's
`TauCeti.DomainDependentHomSection.contMDiffOn_inCoordinates` composed with `b` and with `D`
in tangent coordinates, with the trivialization of the tangent bundle of `P` at `(b p₀).1`
undone. The smoothness of the section of a map of total spaces
(`TauCeti.DomainDependentHomSection.contMDiff_totalSpace_mk_of_contMDiff_tangentBundle`) adapts
the proof of Tau Ceti's `TauCeti.InhomogeneousTerm.contMDiff_compField`: by
`TauCeti.contMDiff_hom_bundle_iff` it is the smoothness of a map from the horizontal to the
vertical tangent bundle of `P × M`, read through `Bundle.Pullback.contMDiff_lift` and
`Bundle.Pullback.contMDiff_iff`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012]
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.DomainDependentHomSection

variable {E H M EP HP P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P] {n : ℕ∞}

variable {EN HN N EQ HQ Q : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ 1 Q]

/-- The fibre maps of a finite sum of sections are the sums of their fibre maps. -/
@[simp]
theorem tangentHom_sum {κ : Type*} (s : Finset κ) (A : κ → DomainDependentHomSection I M IP P n)
    (q : P × M) : (∑ k ∈ s, A k).tangentHom q = ∑ k ∈ s, (A k).tangentHom q :=
  map_sum (AddMonoidHom.mk' (fun B : DomainDependentHomSection I M IP P n ↦ B.tangentHom q)
    fun B B' ↦ tangentHom_add B B' q) A s

/- The additive structure of the sections is found with Tau Ceti's scalar action
`Bundle.Pullback.instSMul` on the fibres of pull-backs in scope, which this file imports. -/
noncomputable example : AddCommGroup (DomainDependentHomSection I M IP P n) := inferInstance

noncomputable example : AddCommMonoid (DomainDependentHomSection I M IP P n) := inferInstance

/-- A `Cⁿ` section `A` over `P × M` of the bundle of linear maps `T_x P → T_y M`, read along a
moving base point `b p` of `P × M` and composed on the domain side with linear maps
`D p : T_{zf p} Q → T_{(b p).1} P` from the tangent spaces along a moving point `zf p` of `Q`, is
`Cⁿ` at `p₀` when `b` and `D` are, `D` in tangent coordinates. The value at `p` is read on the
source in the trivialization of the tangent bundle of `Q` at `zf p₀`, and on the target in the
trivialization of the tangent bundle of `M` at `q₀`, which is the derivative of the extended chart
at `q₀` on its source (`TangentBundle.continuousLinearMapAt_trivializationAt`); `(b p₀).2` lies in
that source. -/
theorem contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp
    (A : DomainDependentHomSection I M IP P n) {b : N → P × M} {zf : N → Q}
    {D : ∀ p, TangentSpace IQ (zf p) →L[ℝ] TangentSpace IP (b p).1} {p₀ : N} {q₀ : M}
    (hb : ContMDiffAt IN (IP.prod I) n b p₀)
    (hD : ContMDiffAt IN 𝓘(ℝ, EQ →L[ℝ] EP) n
      (inTangentCoordinates IQ IP zf (fun p ↦ (b p).1) D p₀) p₀)
    (hq : (b p₀).2 ∈ (chartAt H q₀).source) :
    ContMDiffAt (M' := EQ →L[ℝ] E) IN 𝓘(ℝ, EQ →L[ℝ] E) n
      (fun p ↦ ((trivializationAt E (TangentSpace I) q₀).continuousLinearMapAt ℝ (b p).2).comp
        ((A.tangentHom (b p)).comp ((D p).comp
          ((trivializationAt EQ (TangentSpace IQ) (zf p₀)).symmL ℝ (zf p))))) p₀ := by
  set Tx := trivializationAt EP (TangentSpace IP) (b p₀).1
  -- The reading of `A` at `b p` in the coordinates at `((b p₀).1, q₀)`, after `D p` in tangent
  -- coordinates.
  have h := (((A.contMDiffOn_inCoordinates (b p₀).1 q₀).contMDiffAt
    (prod_mem_nhds (chart_source_mem_nhds _ _) ((chartAt H q₀).open_source.mem_nhds hq))).comp
      p₀ hb).clm_comp hD
  refine h.congr_of_eventuallyEq ?_
  have hb₁ : ContinuousAt (fun p ↦ (b p).1) p₀ := continuousAt_fst.comp hb.continuousAt
  filter_upwards [hb₁.preimage_mem_nhds (chart_source_mem_nhds HP (b p₀).1)] with p hp
  ext v
  have hx : (b p).1 ∈ Tx.baseSet := by rwa [TangentBundle.trivializationAt_baseSet]
  set w := (trivializationAt EQ (TangentSpace IQ) (zf p₀)).symmL ℝ (zf p) v
  have hT : Tx.symmL ℝ (b p).1 (Tx.continuousLinearMapAt ℝ (b p).1 (D p w)) = D p w :=
    Tx.symmL_continuousLinearMapAt (R := ℝ) hx (D p w)
  -- Both sides are the trivialization at `q₀` applied to `A (b p) (D p w)`; the right side is
  -- that by the definitions of `inCoordinates` and `inTangentCoordinates`.
  exact congrArg _ ((tangentHom_apply A (b p) _).trans (congrArg (A (b p)) hT.symm))

/-- A `Cⁿ` section `A` over `P × M` of the bundle of linear maps `T_x P → T_y M`, at a fixed
point `x` of `P` and read in the trivialization of the tangent bundle of `M` at `y₀`, is `Cⁿ` on
the chart source at `y₀`. On that set the trivialization is the derivative of the extended chart
at `y₀` (`TangentBundle.continuousLinearMapAt_trivializationAt`). It is the case `b = (x, ·)`,
`zf = x`, `D = id` of `contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp`, where the inverse
of the trivialization at `x`, taken over `x` itself, is the identity
(`TauCeti.Manifold.symmL_trivializationAt_self`). -/
theorem contMDiffOn_continuousLinearMapAt_comp_tangentHom
    (A : DomainDependentHomSection I M IP P n) (x : P) (y₀ : M) :
    ContMDiffOn (M' := EP →L[ℝ] E) I 𝓘(ℝ, EP →L[ℝ] E) n
      (fun y : M ↦ ((trivializationAt E (TangentSpace I) y₀).continuousLinearMapAt ℝ y).comp
        (A.tangentHom (x, y)))
      (chartAt H y₀).source := fun y hy ↦ by
  -- With `D` constant at a fixed point, its reading in tangent coordinates is constant.
  have hD : ContMDiffAt I 𝓘(ℝ, EP →L[ℝ] EP) n (inTangentCoordinates IP IP (fun _ ↦ x)
      (fun y : M ↦ (x, y).1) (fun _ ↦ ContinuousLinearMap.id ℝ (TangentSpace IP x)) y) y := by
    simp +unfoldPartialApp only [inTangentCoordinates]
    exact contMDiffAt_const
  have h := A.contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp
    (contMDiffAt_const.prodMk contMDiffAt_id) hD hy
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' ↦ ?_)).contMDiffWithinAt
  -- The source change, the inverse of the trivialization at `x` taken over `x`, is the identity.
  ext v
  exact congrArg _ (Manifold.symmL_trivializationAt_self (I := IP) x v).symm

section OfTotalSpace

variable [FiniteDimensional ℝ EP]

/-- A family of real-linear maps `T (x, y) : T_x P → T_y M` is a `Cⁿ` section over `P × M` of
the bundle of linear maps from the horizontal to the vertical tangent bundle when the map
`(v, y) ↦ (y, T (x, y) v)` from `TP × M` to `TM`, with `x` the base point of `v`, is `Cⁿ`. -/
theorem contMDiff_totalSpace_mk_of_contMDiff_tangentBundle
    {T : ∀ q : P × M, TangentSpace IP q.1 →L[ℝ] TangentSpace I q.2}
    (hT : ContMDiff (IP.tangent.prod I) I.tangent n fun p : TangentBundle IP P × M ↦
      (⟨p.2, T (p.1.proj, p.2) p.1.snd⟩ : TangentBundle I M)) :
    ContMDiff (IP.prod I) ((IP.prod I).prod 𝓘(ℝ, EP →L[ℝ] E)) n
      (fun q : P × M ↦ TotalSpace.mk' (EP →L[ℝ] E)
        (E := fun q : P × M ↦ horizontalTangentBundle I M IP P q →L[ℝ]
          verticalTangentBundle I M IP P q) q (T q)) := by
  refine (TauCeti.contMDiff_hom_bundle_iff (E₁ := horizontalTangentBundle I M IP P)
    (E₂ := verticalTangentBundle I M IP P) T).2 ?_
  -- A horizontal vector at `(x, y)` is a tangent vector at `x`, together with `y`.
  have hS : ContMDiff ((IP.prod I).prod 𝓘(ℝ, EP)) (IP.tangent.prod I) n
      (fun p : TotalSpace EP (horizontalTangentBundle I M IP P) ↦
        ((Pullback.lift (ContMDiffMap.fst : C^∞⟮IP.prod I, P × M; IP, P⟯) p :
          TangentBundle IP P), p.proj.2)) :=
    (Pullback.contMDiff_lift (ContMDiffMap.fst : C^∞⟮IP.prod I, P × M; IP, P⟯)
      contMDiff_fst).prodMk (contMDiff_snd.comp (contMDiff_proj _))
  exact (Pullback.contMDiff_iff (ContMDiffMap.snd : C^∞⟮IP.prod I, P × M; I, M⟯)
    contMDiff_snd).2 ⟨contMDiff_proj _, hT.comp hS⟩

/-- **The section of a smooth map of total spaces.** A family of real-linear maps
`T (x, y) : T_x P → T_y M` such that `(v, y) ↦ (y, T (x, y) v)` is a `Cⁿ` map from `TP × M` to
`TM`, with `x` the base point of `v`, as a `Cⁿ` section over `P × M`. -/
def ofContMDiffTangentBundle (T : ∀ q : P × M, TangentSpace IP q.1 →L[ℝ] TangentSpace I q.2)
    (hT : ContMDiff (IP.tangent.prod I) I.tangent n fun p : TangentBundle IP P × M ↦
      (⟨p.2, T (p.1.proj, p.2) p.1.snd⟩ : TangentBundle I M)) :
    DomainDependentHomSection I M IP P n :=
  ⟨T, contMDiff_totalSpace_mk_of_contMDiff_tangentBundle hT⟩

/-- The section of a smooth map of total spaces has the given fibre maps. -/
@[simp]
theorem tangentHom_ofContMDiffTangentBundle
    (T : ∀ q : P × M, TangentSpace IP q.1 →L[ℝ] TangentSpace I q.2)
    (hT : ContMDiff (IP.tangent.prod I) I.tangent n fun p : TangentBundle IP P × M ↦
      (⟨p.2, T (p.1.proj, p.2) p.1.snd⟩ : TangentBundle I M)) (q : P × M) :
    (ofContMDiffTangentBundle T hT).tangentHom q = T q :=
  ContinuousLinearMap.ext fun v ↦ tangentHom_apply _ q v

end OfTotalSpace

/-- **Inhomogeneous terms by antilinearity in the tangent spaces.** A `Cⁿ` section `A` over
`P × M` of the bundle of linear maps `T_x P → T_y M` is an inhomogeneous term for `j` and `J`
exactly when each fibre map `A (x, y)` is complex antilinear from `j x` on `T_x P` to the
structure `J (x, ·)` frozen at `x`, at `y`. Tau Ceti's
`TauCeti.InhomogeneousTerm.tangentHom_isComplexAntilinear` gives one direction. -/
theorem _root_.TauCeti.mem_inhomogeneousTerms_iff_tangentHom_isComplexAntilinear
    (j : ContMDiffAlmostComplexStructure IP n P)
    (J : ContMDiffAlmostComplexStructureFamily I M IP P n)
    (A : DomainDependentHomSection I M IP P n) :
    A ∈ inhomogeneousTerms j J ↔ ∀ q : P × M,
      IsComplexAntilinear (j.almostComplexStructureAt q.1).toLinearMap
        ((J.freeze q.1).almostComplexStructureAt q.2).toLinearMap (A.tangentHom q).toLinearMap := by
  refine ⟨fun hA q ↦ InhomogeneousTerm.tangentHom_isComplexAntilinear ⟨A, hA⟩ q,
    fun hA ↦ (mem_inhomogeneousTerms_iff_tangentHom j J A).2 fun ⟨x, y⟩ v ↦ ?_⟩
  have h := (hA (x, y)).apply v
  rw [ContMDiffAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    ContMDiffAlmostComplexStructure.almostComplexStructureAt_toLinearMap] at h
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [← ContMDiffAlmostComplexStructureFamily.freeze_apply]
  exact h

end TauCeti.DomainDependentHomSection

namespace SymplecticGeometry

open TauCeti

variable {E H M EP HP P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P] {n : ℕ∞}

/-- **The antilinear part of a smooth family of linear maps is smooth.** Let `T z q` be real
linear maps from `T_z P` to `T_q M` such that `(v, q) ↦ (q, T z q v)`, with `z` the base point of
`v`, is a `Cⁿ` map from `TP × M` to `TM`. Then the same holds for the complex-antilinear part of
`T z q` for an almost complex structure `j` of `P` at `z` and an almost complex structure `J` of
`M` at `q`. -/
theorem contMDiff_complexAntilinearPart_tangentBundle (j : SmoothAlmostComplexStructure IP P)
    (J : SmoothAlmostComplexStructure I M)
    (T : ∀ (z : P) (q : M), TangentSpace IP z →ₗ[ℝ] TangentSpace I q)
    (hT : ContMDiff (IP.tangent.prod I) I.tangent n
      fun p : TangentBundle IP P × M ↦ (⟨p.2, T p.1.proj p.2 p.1.snd⟩ : TangentBundle I M)) :
    ContMDiff (IP.tangent.prod I) I.tangent n
      fun p : TangentBundle IP P × M ↦
        (⟨p.2, complexAntilinearPart (j.almostComplexStructureAt p.1.proj).toLinearMap
          (J.almostComplexStructureAt p.2).toLinearMap (T p.1.proj p.2) p.1.snd⟩ :
            TangentBundle I M) := by
  -- The structure `j`, applied to the tangent vectors, is `Cⁿ` on `TP`.
  have hj : ContMDiff IP.tangent IP.tangent n
      fun v : TangentBundle IP P ↦ (⟨v.proj, j v.proj v.snd⟩ : TangentBundle IP P) :=
    ((j.toEndomorphism.contMDiff.of_le (by exact_mod_cast le_top)).comp
      (contMDiff_proj (TangentSpace IP))).clm_bundle_apply contMDiff_id
  -- The family on the rotated vector, and `J` at `q` applied to it.
  have h2 : ContMDiff (IP.tangent.prod I) I.tangent n
      fun p : TangentBundle IP P × M ↦
        (⟨p.2, T p.1.proj p.2 (j p.1.proj p.1.snd)⟩ : TangentBundle I M) :=
    hT.comp ((hj.comp contMDiff_fst).prodMk contMDiff_snd)
  have hJ := ((J.toEndomorphism.contMDiff.of_le (by exact_mod_cast le_top)).comp
    contMDiff_snd).clm_bundle_apply h2
  refine ((contMDiff_const (c := (2⁻¹ : ℝ))).smul_totalSpace (hT.add_sectionAlong hJ)).congr
    fun p ↦ ?_
  rw [complexAntilinearPart_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  simp only [ContinuousLinearMap.coe_coe]

end SymplecticGeometry

end
