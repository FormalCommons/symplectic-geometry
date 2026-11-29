/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.HorizontalDistribution
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.StructureGroup
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import Mathlib.Topology.Maps.Proper.Basic
import SymplecticGeometry.Geometry.Symplectic.Fibration.Connection
import SymplecticGeometry.Geometry.Manifold.Submersion.RadialTrivialization
import SymplecticGeometry.Topology.FiberBundle.Basic

/-!
# Fibrations with symplectic fibres

Let `proj : M → B` be a map with a smooth atlas `A` with model fibre `F`, where `M` is compact and
connected, and let `τ` be a two-form on `M` that is vertically closed and nondegenerate on the
vertical spaces. Then the fibres of `proj`, with the forms that `τ` induces on them, are all
symplectomorphic to one symplectic manifold `(F, σ)`, and `proj` has a smooth atlas whose charts
carry `τ` to `σ` on every fibre. Its coordinate changes then preserve `σ`: it is a symplectic
atlas. For a symplectic form `ω` on `M` for which every fibre is a symplectic submanifold, this
makes `proj` a symplectic fibration compatible with `ω`.

The proof is by parallel transport for the connection `τ.horizontalDistribution proj` of `τ`
(McDuff–Salamon, Lemma 6.1.3; Seidel, Lemma 7.2). Since `M` is compact, `proj` is proper and
transport exists, and the base, the image of the connected `M`, is connected. Fix a point `b₀`
and let `σ` be the form on `F` that `τ` induces through the chart of `A` at `b₀`. Every point
of `B` lies in the base set of a smooth trivialization whose fibre inclusions are transport,
along smooth curves from `b₀`, of the fibre inclusion of that chart over `b₀`
(`TauCeti.IsEhresmannConnection.exists_trivialization_fiberInclusionMap_eq_parallelTransport`).
Since `τ` is vertically closed, transport preserves the forms on the fibres
(`TauCeti.SmoothTwoForm.IsVerticallyClosed.mpullback_parallelTransportIn`), so every fibre
inclusion of these trivializations pulls `τ` back to `σ`: they are the charts of the new atlas.

## Main results

* `TauCeti.SmoothTwoForm.exists_hasStructureGroup_restrictsTo_of_isVerticallyClosed`: for compact
  connected `M` and a vertically closed, vertically nondegenerate `τ`, there are a symplectic form
  `σ` on `F` and a smooth atlas with structure group the stabilizer of `σ` along which `τ`
  restricts to `σ`.
* `TauCeti.SmoothTwoForm.exists_hasStructureGroup_restrictsTo`: the case of a symplectic form
  that is nondegenerate on the fibres; the new atlas is a reduction of `A` to the stabilizer.
* `TauCeti.MapFiber.Atlas.IsOrientedCompatible.exists_hasStructureGroup_restrictsTo`: the same
  for a form compatible with an oriented atlas.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.1, Lemma 6.1.3.
* [P. Seidel, *Floer homology and the symplectic isotopy problem*][Seidel1997Thesis], Lemma 7.2.
* [V. Guillemin, E. Lerman, S. Sternberg, *Symplectic Fibrations and Multiplicity
  Diagrams*][GuilleminLermanSternberg1996], §1.2, Theorem 1.2.4.
-/

public section

noncomputable section

open Bundle Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace SmoothTwoForm

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [IM.Boundaryless]
  [T2Space M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [IB.Boundaryless]
  [T2Space B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  {proj : M → B} {A : MapFiber.Atlas F proj} {τ : SmoothTwoForm IM M}

/-- **Vertically closed forms that are nondegenerate on the fibres give symplectic atlases.** Let
`A` be a smooth atlas of `proj : M → B` with model fibre `F`, where `M` is compact and connected,
and let `τ` be a two-form on `M` that is vertically closed and vertically nondegenerate for
`proj`. Then there are a symplectic form `σ` on `F` and a smooth atlas `A'` of `proj` with
structure group the stabilizer of `σ`, along which `τ` restricts to `σ`: every chart of `A'` pulls
`τ` back to `σ` on every fibre. -/
theorem exists_hasStructureGroup_restrictsTo_of_isVerticallyClosed [CompactSpace M]
    [ConnectedSpace M] (hA : A.IsContMDiff ∞ IB IF IM) (h : IsVerticallyClosed IB proj τ)
    (hnd : IsVerticallyNondegenerate IB proj τ) :
    ∃ σ : SmoothTwoForm IF F, σ.IsSymplectic ∧ ∃ A' : MapFiber.Atlas F proj,
      A'.IsContMDiff ∞ IB IF IM ∧ A'.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ) ∧
        A'.RestrictsTo σ τ := by
  have hproj := hA.contMDiff_proj.continuous
  have hfp : IsProperMap proj := hproj.isProperMap
  have hD := hnd.isEhresmannConnection (hA.isSubmersion ENat.LEInfty.out)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  -- `proj` is onto, since the model fibre is nonempty, so `B` is connected.
  have : Nonempty F := ⟨(A.trivAt (proj x₀) x₀).2⟩
  have hsurj := A.surjective_proj
  have : ConnectedSpace B := hsurj.connectedSpace hproj
  -- The model form is the fibre form over a chosen point `b₀`.
  set b₀ := proj x₀
  have hι₀ := (A.trivAt b₀).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm b₀)
    (A.mem_baseSet_trivAt b₀)
  set σ : SmoothTwoForm IF F :=
    SmoothForm.mpullback ((A.trivAt b₀).fiberInclusionMap (A.mem_baseSet_trivAt b₀)) hι₀ τ
  have hσ : σ.IsSymplectic :=
    ⟨h.isClosed_mpullback_fiberInclusionMap (hA.contMDiffOn_trivAt b₀)
        (hA.contMDiffOn_trivAt_symm b₀) _,
      hnd.isNondegenerate_mpullback_fiberInclusionMap (hA.contMDiffOn_trivAt b₀)
        (hA.contMDiffOn_trivAt_symm b₀) _⟩
  have hb₀ := A.mem_baseSet_trivAt b₀
  choose e he hb q hq hq0 hq1 hqe using fun b ↦
    IsEhresmannConnection.exists_trivialization_fiberInclusionMap_eq_parallelTransport
      (hD := hD) hfp hA b₀ b
  -- The chart at `b` is a trivialization whose fibre inclusions are transport from `b₀`.
  let A' : MapFiber.Atlas F proj := ⟨e, hb⟩
  have hA' : A'.IsContMDiff ∞ IB IF IM :=
    MapFiber.Atlas.isContMDiff_iff_forall_isContMDiff_trivAt.2 he
  have hτ : A'.RestrictsTo σ τ := MapFiber.Atlas.restrictsTo_iff.2 fun b b' hb' ↦ by
    dsimp only [A'] at hb' ⊢
    have hs : q b b' hb' 0 ∈ (A.trivAt b₀).baseSet := (hq0 b b' hb').symm ▸ hb₀
    have ht : q b b' hb' 1 ∈ (A.trivAt b').baseSet :=
      (hq1 b b' hb').symm ▸ A.mem_baseSet_trivAt b'
    -- The fibre inclusion of `e b` over `b'` is transport after the fibre inclusion over `b₀`.
    have hι : ⇑((e b).fiberInclusionMap hb') =
        hD.parallelTransport (q b b' hb') 0 1 ∘ (A.trivAt b₀).fiberInclusionMap hs :=
      funext fun v ↦ by
        rw [comp_apply, hqe, (A.trivAt b₀).fiberInclusionMap_congr hs hb₀ (hq0 b b' hb')]
    rw [hι, IsEhresmannConnection.mpullback_comp_fiberInclusionMap_of_eqOn_parallelTransport hfp
      hA ((hq b b' hb').of_le (by simp)) hs ht (fun _ _ ↦ rfl),
      h.mpullback_parallelTransportIn hfp hA hD (hq b b' hb') hs ht,
      (A.trivAt b₀).fiberInclusionMap_congr hs hb₀ (hq0 b b' hb'), SmoothForm.coe_mpullback]
  exact ⟨σ, hσ, A', hA', hτ.hasStructureGroup hA', hτ⟩

/-- **Fibrations with symplectic fibres are symplectic fibrations.** Let `A` be a smooth atlas of
`proj : M → B` with model fibre `F`, where `M` is compact and connected, and let `τ` be a
symplectic form on `M` that is nondegenerate on the vertical spaces of `proj`, so that every
fibre is a symplectic submanifold. Then there are a symplectic form `σ` on `F` and a smooth atlas
`A'` of `proj`, compatible with `A`, with structure group the stabilizer of `σ`, along which `τ`
restricts to `σ` on every fibre: a reduction of the structure group of `A` to the symplectomorphisms
of `(F, σ)` that is compatible with `τ`.

Milestone: *Fibrations with symplectic fibres are symplectic fibrations*. -/
theorem exists_hasStructureGroup_restrictsTo [CompactSpace M] [ConnectedSpace M]
    (hA : A.IsContMDiff ∞ IB IF IM) (hτ : τ.IsSymplectic)
    (hnd : IsVerticallyNondegenerate IB proj τ) :
    ∃ σ : SmoothTwoForm IF F, σ.IsSymplectic ∧ ∃ A' : MapFiber.Atlas F proj,
      A'.IsContMDiff ∞ IB IF IM ∧ A.CoordChangeMem A' (⊤ : Subgroup (F ≃ₘ⟮IF, IF⟯ F)) ∧
        A'.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ) ∧ A'.RestrictsTo σ τ := by
  obtain ⟨σ, hσ, A', hA', hH, hR⟩ :=
    exists_hasStructureGroup_restrictsTo_of_isVerticallyClosed hA
      hτ.isClosed.isVerticallyClosed hnd
  exact ⟨σ, hσ, A', hA', MapFiber.Atlas.coordChangeMem_top hA hA', hH, hR⟩

end SmoothTwoForm

namespace MapFiber.Atlas.IsOrientedCompatible

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [IM.Boundaryless]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [IB.Boundaryless]
  [T2Space B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  {proj : M → B} {A : MapFiber.Atlas F proj} {hA : A.IsContMDiff ∞ IB IF IM} {m k : ℕ}
  {oB : TauCeti.Manifold.Orientation IB B (Fin m)} {oF : TauCeti.Manifold.Orientation IF F (Fin k)}
  {τ : SmoothTwoForm IM M}

/-- **Oriented compatible forms give symplectic atlases.** For a compact connected `M` and a form
`τ` compatible with an oriented smooth atlas `A` of `proj`, there are a symplectic form `σ` on the
model fibre and a smooth atlas compatible with `A`, with structure group the stabilizer of `σ`,
along which `τ` restricts to `σ`. -/
theorem exists_hasStructureGroup_restrictsTo (h : A.IsOrientedCompatible hA oB oF τ) :
    ∃ σ : SmoothTwoForm IF F, σ.IsSymplectic ∧ ∃ A' : MapFiber.Atlas F proj,
      A'.IsContMDiff ∞ IB IF IM ∧ A.CoordChangeMem A' (⊤ : Subgroup (F ≃ₘ⟮IF, IF⟯ F)) ∧
        A'.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ) ∧ A'.RestrictsTo σ τ :=
  SmoothTwoForm.exists_hasStructureGroup_restrictsTo hA h.isSymplectic h.isVerticallyNondegenerate

end MapFiber.Atlas.IsOrientedCompatible

end TauCeti

end
