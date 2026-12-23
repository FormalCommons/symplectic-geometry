/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import SymplecticGeometry.Analysis.Convex.OrderedSimplex
public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import SymplecticGeometry.Analysis.Convex.OrderPolytope
import SymplecticGeometry.Geometry.Manifold.ContMDiff.PartialFDerivWithin
import SymplecticGeometry.Order.ConditionallyCompleteLattice.Indexed
import SymplecticGeometry.Topology.Compactness.Periodic
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import TauCeti.Geometry.Manifold.Morse.Generic.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit.Manifold
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar

/-!
# The simplicial set of Floer data

The thickened moduli spaces of Floer trajectories are indexed by families of Floer data over
simplices, written in the ordered coordinates of
`SymplecticGeometry.Analysis.Convex.OrderedSimplex`, in which the `n`-simplex is Tau Ceti's order
polytope `TauCeti.orderPolytope (Fin n)`.

A family of Floer data over the `n`-simplex, `Floer.JHSimplex ω n`, consists of a family `J` of
smooth almost complex structures tamed by `ω` and a family `H` of `1`-periodic time-dependent
Hamiltonians, both indexed by the points of `orderPolytope (Fin n)`, jointly smooth and
constant near
the vertices, with `J` compatible with `ω` and `H` nondegenerate at each vertex: every
`1`-periodic orbit there, contractible or not, is nondegenerate, in the form of the hypothesis of
Tau Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.finite_periodicSolutions_hamiltonianVectorField`.
Joint smoothness of `J` is written in the charts of `M` through Tau Ceti's
`TauCeti.Floer.almostComplexInChartAt`, in the form in which Tau Ceti's Floer theory on manifolds
asks for it, so that the data can be handed to Tau Ceti's theorems. Tau Ceti's
`TauCeti.ContMDiffAlmostComplexStructureFamily` is not used, since it is a family over a whole
manifold of parameters. Since the families are indexed by
the simplex alone, two families are equal exactly when their data are (`Floer.JHSimplex.ext`);
smoothness is asked of an extension to `Fin n → ℝ`, which `ContDiffOn` sees only on the simplex.
A family pulls back along `simplexCoordsMap f.toOrderHom`, for a morphism `f` of
`SimplexCategory` (`Floer.JHSimplex.pullback`), functorially,
and the families form the simplicial set `Floer.jh ω`. The number `Floer.JHSimplex.variation σ`
is the sum over the coordinates of the suprema of the partial derivatives of `H` along the
simplex.

The constant family `Floer.JHSimplex.const` carries one compatible structure and one
nondegenerate Hamiltonian at every point of the simplex. On a compact boundaryless Hausdorff
manifold with a nondegenerate two-form such data exist (`Floer.JHSimplex.nonempty`): a compatible
structure by Tau Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible`, and a
Hamiltonian `-(ε • F)`, for a Morse function `F` given by Tau Ceti's `TauCeti.exists_isMorse`
and a small `ε > 0`, by
`exists_pos_forall_isNondegenerateFixedPt_timeDependentFlowOf_smul` of Tau Ceti, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`.

The rest of the theory of these families is in the sibling files: the extension of the
Hamiltonians of the faces to the simplex in
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Extension`, and the steps that make
the Hamiltonians and the almost complex structures constant near the vertices in
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Vertex`. The flow lines on the
simplex that index broken trajectories do not involve Floer data, and are in
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Flow` and
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLine`.

## Main definitions

* `Floer.JHSimplex ω n`, its data at the vertices `Floer.JHSimplex.vertexJ`,
  `Floer.JHSimplex.vertexH`, and its pullback `Floer.JHSimplex.pullback f`;
* `Floer.JHSimplex.variation σ`;
* `Floer.JHSimplex.const`, the constant family;
* `Floer.jh ω`, the simplicial set of families of Floer data, and the equivalence
  `Floer.jhObjEquiv ω n` of its `n`-simplices with `Floer.JHSimplex ω n`.

## Main results

* `Floer.JHSimplex.nonempty`: on a compact boundaryless Hausdorff manifold with a nondegenerate
  two-form there is a family of Floer data over every simplex, in particular a `0`-simplex of
  `Floer.jh ω`.
* `Floer.JHSimplex.isCompact_range_abs_fderivWithin_extend_H`: on a compact manifold the values
  whose suprema `Floer.JHSimplex.variation` sums form a compact set, so they are bounded above
  (`Floer.JHSimplex.bddAbove_range_abs_fderivWithin_extend_H`), each supremum is their least
  upper bound (`Floer.JHSimplex.abs_fderivWithin_extend_H_le_iSup`), and, when `M` is nonempty,
  it is attained (`Floer.JHSimplex.exists_abs_fderivWithin_extend_H_eq_iSup`). The partial
  derivative is continuous on the simplex times `ℝ × M`
  (`Floer.JHSimplex.continuous_fderivWithin_extend_H`, from
  `ContMDiffOn.continuousOn_fderivWithin_fst`) and periodic in time, so its values are those it
  takes over one period (`Function.Periodic.isCompact_range_uncurry`).
* `Floer.JHSimplex.contMDiffOn_extend_H`, `Floer.JHSimplex.contMDiff_H`: the Hamiltonians are
  smooth along smooth maps into the simplex, the time and `M`, read through the extension of
  `H` by `0` off the simplex or for a map with values in the simplex.
* `Floer.JHSimplex.continuousAt_inCoordinates_toEndomorphism_J`: for maps `c` into the simplex
  and `γ` into `M`, both continuous at `x₀`, the structure `σ.J (c x)` at `γ x`, read in the
  tangent coordinates at `γ x₀`, is continuous at `x₀`, through the smooth extension of `σ.J`
  read in the chart at `γ x₀`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, whose Floer data are indexed by simplices.
-/

public section

open CategoryTheory Finset Set TauCeti

namespace SymplecticGeometry

namespace Floer

/-! ### Families of Floer data over a simplex -/

section JHSimplex

open scoped Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

/-- A **family of Floer data over the `n`-simplex**, for a two-form `ω` on `M`: a family `J` of
smooth almost complex structures on `M` tamed by `ω` and a family `H` of time-dependent
Hamiltonians on `M`, `1`-periodic in time, both indexed by the points of
`orderPolytope (Fin n)`, such
that

* both are smooth jointly in the point of the simplex and the point of `M` (and the time, for
  `H`). Smoothness of `J` is read in the charts of `M` through Tau Ceti's
  `TauCeti.Floer.almostComplexInChartAt`, as in Tau Ceti's Floer theory on manifolds; since
  `ContDiffOn` only sees values on the set, it is stated for an extension of the family to the
  whole of `Fin n → ℝ`, and likewise for `H`;
* both are constant near each vertex;
* `J` is compatible with `ω` at each vertex;
* at each vertex, every `1`-periodic orbit of `X_{H_t}`, contractible or not, is nondegenerate:
  its starting point is a nondegenerate fixed point of the time-one map. The field
  `X_{H_t}` is Tau Ceti's `ω.hamiltonianVectorField (-H_t)`, so that `ι(X_{H_t}) ω = -dH_t`, the
  sign convention of the capped orbits `SymplecticGeometry.Floer.DiscCappedOrbit`. -/
@[ext]
structure JHSimplex (ω : SmoothTwoForm I M) (n : ℕ) where
  /-- The almost complex structures, indexed by the points of the simplex. -/
  J : orderPolytope (Fin n) → SmoothAlmostComplexStructure I M
  /-- The time-dependent Hamiltonians, indexed by the points of the simplex. -/
  H : orderPolytope (Fin n) → ℝ → M → ℝ
  tames : ∀ x, ω.Tames (J x)
  periodic : ∀ x t, H x (t + 1) = H x t
  exists_contDiffOn_J : ∃ J' : (Fin n → ℝ) → SmoothAlmostComplexStructure I M,
    (∀ x : orderPolytope (Fin n), J' x = J x) ∧
    ∀ α : M, ContDiffOn ℝ (⊤ : ℕ∞)
      (Floer.almostComplexInChartAt I α fun z ↦ (J' z).almostComplexStructureAt)
      (orderPolytope (Fin n) ×ˢ (extChartAt I α).target)
  exists_contMDiffOn_H : ∃ H' : (Fin n → ℝ) → ℝ → M → ℝ,
    (∀ x : orderPolytope (Fin n), H' x = H x) ∧
    ContMDiffOn (𝓘(ℝ, (Fin n → ℝ) × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun p : ((Fin n → ℝ) × ℝ) × M ↦ H' p.1.1 p.1.2 p.2)
      ((orderPolytope (Fin n) ×ˢ univ) ×ˢ univ)
  eventually_J_eq : ∀ i, ∀ᶠ x in 𝓝 (simplexVertexPt n i), J x = J (simplexVertexPt n i)
  eventually_H_eq : ∀ i, ∀ᶠ x in 𝓝 (simplexVertexPt n i), H x = H (simplexVertexPt n i)
  compatible : ∀ i, ω.Compatible (J (simplexVertexPt n i))
  nondegenerate : ∀ i, ∀ γ ∈ periodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (-H (simplexVertexPt n i) t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (-H (simplexVertexPt n i) t)) 0 1)
      (γ 0)

namespace JHSimplex

variable {ω : SmoothTwoForm I M} {m n p : ℕ}

/-- The almost complex structure of a family at the vertex `i`. -/
def vertexJ (σ : JHSimplex ω n) (i : Fin (n + 1)) : SmoothAlmostComplexStructure I M :=
  σ.J (simplexVertexPt n i)

/-- The Hamiltonian of a family at the vertex `i`. -/
def vertexH (σ : JHSimplex ω n) (i : Fin (n + 1)) : ℝ → M → ℝ :=
  σ.H (simplexVertexPt n i)

theorem vertexJ_def (σ : JHSimplex ω n) (i : Fin (n + 1)) :
    σ.vertexJ i = σ.J (simplexVertexPt n i) :=
  (rfl)

theorem vertexH_def (σ : JHSimplex ω n) (i : Fin (n + 1)) :
    σ.vertexH i = σ.H (simplexVertexPt n i) :=
  (rfl)

/-- Along a filter on which a map to the simplex tends to the vertex `i`, the almost complex
structure of a family at the image is eventually that of the vertex. -/
theorem eventually_J_eq_vertexJ_of_tendsto (σ : JHSimplex ω n) {α : Type*} {l : Filter α}
    {f : α → orderPolytope (Fin n)} {i : Fin (n + 1)}
    (h : Filter.Tendsto f l (𝓝 (simplexVertexPt n i))) :
    ∀ᶠ a in l, σ.J (f a) = σ.vertexJ i := by
  rw [vertexJ_def]
  exact h.eventually (σ.eventually_J_eq i)

/-- Along a filter on which a map to the simplex tends to the vertex `i`, the Hamiltonian of a
family at the image is eventually that of the vertex. -/
theorem eventually_H_eq_vertexH_of_tendsto (σ : JHSimplex ω n) {α : Type*} {l : Filter α}
    {f : α → orderPolytope (Fin n)} {i : Fin (n + 1)}
    (h : Filter.Tendsto f l (𝓝 (simplexVertexPt n i))) :
    ∀ᶠ a in l, σ.H (f a) = σ.vertexH i := by
  rw [vertexH_def]
  exact h.eventually (σ.eventually_H_eq i)

theorem compatible_vertexJ (σ : JHSimplex ω n) (i : Fin (n + 1)) :
    ω.Compatible (σ.vertexJ i) :=
  σ.compatible i

theorem tames_vertexJ (σ : JHSimplex ω n) (i : Fin (n + 1)) : ω.Tames (σ.vertexJ i) :=
  σ.tames _

theorem periodic_vertexH (σ : JHSimplex ω n) (i : Fin (n + 1)) :
    Function.Periodic (σ.vertexH i) 1 :=
  σ.periodic _

/-- A two-form that carries a family of Floer data is nondegenerate, since it tames the almost
complex structures of the family. -/
theorem isNondegenerate (σ : JHSimplex ω n) : ω.IsNondegenerate :=
  (σ.tames (simplexVertexPt n 0)).isNondegenerate

/-- At each point of `M`, the linear symplectic form of `ω`, which is nondegenerate by
`JHSimplex.isNondegenerate`, tames the almost complex structure of a family at any point of the
simplex. -/
theorem tames_symplecticFormAt_J (σ : JHSimplex ω n) (b : orderPolytope (Fin n)) (y : M) :
    (σ.isNondegenerate.symplecticFormAt y).Tames ((σ.J b).almostComplexStructureAt y) :=
  σ.isNondegenerate.tames_iff.1 (σ.tames b) y

/-- At each point of `M`, the linear symplectic form of `ω`, which is nondegenerate by
`JHSimplex.isNondegenerate`, tames the almost complex structure of a family at a vertex. -/
theorem tames_symplecticFormAt_vertexJ (σ : JHSimplex ω n) (i : Fin (n + 1)) (y : M) :
    (σ.isNondegenerate.symplecticFormAt y).Tames ((σ.vertexJ i).almostComplexStructureAt y) :=
  σ.vertexJ_def i ▸ σ.tames_symplecticFormAt_J _ y

section Smooth

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {s : Set N}
  {k : WithTop ℕ∞} {g : N → Fin n → ℝ} {τ : N → ℝ} {f : N → M}

/-- The Hamiltonians of a family, extended by `0` off the simplex, are smooth jointly in the point
of the simplex, the time and the point of `M`, along maps into the simplex: if `g`, `τ` and `f`
are `C^k` on `s`, for `k ≤ ∞`, and `g` maps `s` into `orderPolytope (Fin n)`, then
`p ↦ H (g p) (τ p) (f p)`, for `H` this extension, is `C^k` on `s`. -/
theorem contMDiffOn_extend_H (σ : JHSimplex ω n) (hk : k ≤ (⊤ : ℕ∞))
    (hg : ContMDiffOn I' 𝓘(ℝ, Fin n → ℝ) k g s) (hτ : ContMDiffOn I' 𝓘(ℝ) k τ s)
    (hf : ContMDiffOn I' I k f s) (hgs : MapsTo g s (orderPolytope (Fin n))) :
    ContMDiffOn I' 𝓘(ℝ) k (fun p ↦ Function.extend Subtype.val σ.H 0 (g p) (τ p) (f p)) s := by
  obtain ⟨H', hH', hH⟩ := σ.exists_contMDiffOn_H
  refine ((hH.of_le hk).comp ((hg.prodMk_space hτ).prodMk hf) fun p hp ↦
    ⟨⟨hgs hp, mem_univ _⟩, mem_univ _⟩).congr fun p hp ↦ ?_
  rw [Function.comp_apply, Subtype.val_injective.extend_apply σ.H 0 ⟨g p, hgs hp⟩, ← hH']

/-- Extending the Hamiltonians of a family by `0` off the simplex commutes with evaluating them at
a time `t` and a point `y` of `M`. -/
theorem extend_eval_H (σ : JHSimplex ω n) (t : ℝ) (y : M) :
    Function.extend Subtype.val (fun z ↦ σ.H z t y) 0 =
      fun z ↦ Function.extend Subtype.val σ.H 0 z t y := by
  funext z
  rw [Function.apply_extend (fun h : ℝ → M → ℝ ↦ h t y)]
  simp only [Function.comp_def, Pi.zero_def]

/-- The Hamiltonians of a family are smooth jointly in the point of the simplex, the time and the
point of `M`, along maps into the simplex: if `g : N → orderPolytope (Fin n)`, `τ` and `f` are
`C^k`, for `k ≤ ∞`, then `p ↦ σ.H (g p) (τ p) (f p)` is `C^k`. -/
theorem contMDiff_H (σ : JHSimplex ω n) (hk : k ≤ (⊤ : ℕ∞)) {g : N → orderPolytope (Fin n)}
    (hg : ContMDiff I' 𝓘(ℝ, Fin n → ℝ) k fun p ↦ (g p : Fin n → ℝ))
    (hτ : ContMDiff I' 𝓘(ℝ) k τ) (hf : ContMDiff I' I k f) :
    ContMDiff I' 𝓘(ℝ) k fun p ↦ σ.H (g p) (τ p) (f p) := by
  refine contMDiffOn_univ.1 ((σ.contMDiffOn_extend_H hk hg.contMDiffOn hτ.contMDiffOn
    hf.contMDiffOn fun p _ ↦ (g p).property).congr fun p _ ↦ ?_)
  rw [Subtype.val_injective.extend_apply]

end Smooth

/-- **Continuity in tangent coordinates of the structures of a family over the simplex.** Let
`c : X → orderPolytope (Fin n)` and `γ : X → M` be continuous at `x₀`. Then the structure of the
point `c x` of the simplex at the point `γ x` of `M`, read in the tangent coordinates at `γ x₀`, is
continuous at `x₀`. -/
theorem continuousAt_inCoordinates_toEndomorphism_J (σ : JHSimplex ω n) {X : Type*}
    [TopologicalSpace X] {c : X → orderPolytope (Fin n)} {γ : X → M} {x₀ : X}
    (hc : ContinuousAt c x₀) (hγ : ContinuousAt γ x₀) :
    ContinuousAt (fun x ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
      (γ x₀) (γ x) (γ x₀) (γ x) ((σ.J (c x)).toEndomorphism (γ x))) x₀ := by
  obtain ⟨J', hJ'σ, hJ'⟩ := σ.exists_contDiffOn_J
  have hsrc : ∀ᶠ x in 𝓝 x₀, γ x ∈ (extChartAt I (γ x₀)).source :=
    hγ.preimage_mem_nhds (extChartAt_source_mem_nhds (γ x₀))
  -- The reading of the extension `J'` in the chart at `γ x₀`, at the point of `γ x` in the chart,
  -- is continuous at `x₀` ...
  have hcont : ContinuousAt (fun x ↦ Floer.almostComplexInChartAt I (γ x₀)
      (fun z ↦ (J' z).almostComplexStructureAt) ((c x : Fin n → ℝ), extChartAt I (γ x₀) (γ x)))
      x₀ :=
    (continuousWithinAt_univ _ _).1 <| ((hJ' (γ x₀)).continuousOn.continuousWithinAt
      ⟨(c x₀).property, mem_extChartAt_target (γ x₀)⟩).comp_of_preimage_mem_nhdsWithin
      ((continuous_subtypeVal.continuousAt.comp hc).prodMk
        ((continuousAt_extChartAt (γ x₀)).comp hγ)).continuousWithinAt
      (by
        rw [nhdsWithin_univ]
        filter_upwards [hsrc] with x hx
        exact ⟨(c x).property, (extChartAt I (γ x₀)).map_source hx⟩)
  -- ... and near `x₀`, where `γ x` lies in the chart, it is the structure in tangent coordinates.
  refine hcont.congr ?_
  filter_upwards [hsrc] with x hx
  ext v
  rw [← SmoothAlmostComplexStructure.toContinuousLinearMap_almostComplexStructureAt,
    Floer.almostComplexInChartAt_apply, (extChartAt I (γ x₀)).left_inv hx, hJ'σ,
    ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']

/-- The Hamiltonian of a family at a vertex is smooth jointly in the time and the point of `M`. -/
theorem contMDiff_uncurry_vertexH (σ : JHSimplex ω n) (i : Fin (n + 1)) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (Function.uncurry (σ.vertexH i)) :=
  (σ.contMDiff_H le_rfl (g := fun _ ↦ simplexVertexPt n i) contMDiff_const contMDiff_fst
    contMDiff_snd).congr fun _ ↦ by rw [Function.uncurry_def, vertexH_def]

/-- The Hamiltonian of a family at a vertex is `C^k` on `M` at each time, for every `k ≤ ∞`. -/
theorem contMDiff_vertexH {k : WithTop ℕ∞} [ENat.LEInfty k] (σ : JHSimplex ω n)
    (i : Fin (n + 1)) (t : ℝ) : ContMDiff I 𝓘(ℝ) k (σ.vertexH i t) :=
  (σ.contMDiff_uncurry_vertexH i).curry_right.of_le ENat.LEInfty.out

/-- The Hamiltonian vector fields `X_{H_t}` of a family at a vertex, with the sign convention of
`JHSimplex`, are smooth jointly in the time and the point of `M`. -/
theorem contMDiff_hamiltonianVectorField_neg_vertexH (σ : JHSimplex ω n) (i : Fin (n + 1)) :
    ContMDiff (𝓘(ℝ).prod I) I.tangent (⊤ : ℕ∞) (fun p : ℝ × M ↦
      (⟨p.2, ω.hamiltonianVectorField ((-σ.vertexH i) p.1) p.2⟩ : TangentBundle I M)) :=
  σ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl
    ((σ.contMDiff_uncurry_vertexH i).neg.of_le (by simp))

/-- On a compact manifold, the suspension of the Hamiltonian vector fields `X_{H_t}` of a family
at a vertex is a complete vector field on `ℝ × M`. -/
theorem isCompleteVectorField_timeDependentSuspensionField_neg_vertexH [CompactSpace M]
    [BoundarylessManifold I M] [T2Space M] (σ : JHSimplex ω n) (i : Fin (n + 1)) :
    IsCompleteVectorField (timeDependentSuspensionField fun t ↦
      ω.hamiltonianVectorField ((-σ.vertexH i) t)) :=
  isCompleteVectorField_timeDependentSuspensionField_of_compactSpace
    ((σ.contMDiff_hamiltonianVectorField_neg_vertexH i).of_le (by simp))

/-- The **pullback** of a family of Floer data over the `n`-simplex along the affine map
`simplexCoordsMap f.toOrderHom` of a morphism `f : ⦋m⦌ ⟶ ⦋n⦌` of `SimplexCategory`: the family
over the `m`-simplex whose data at `x` are those of `σ` at `simplexCoordsMap f.toOrderHom x`. Its
vertex `i` carries the data of `σ` at the vertex `f i` (`vertexJ_pullback`, `vertexH_pullback`). -/
noncomputable def pullback (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (σ : JHSimplex ω n) :
    JHSimplex ω m where
  J x := σ.J (simplexCoordsRestrict f.toOrderHom x)
  H x := σ.H (simplexCoordsRestrict f.toOrderHom x)
  tames x := σ.tames _
  periodic x := σ.periodic _
  exists_contDiffOn_J := by
    obtain ⟨J', hJ', hJ⟩ := σ.exists_contDiffOn_J
    refine ⟨fun z ↦ J' (simplexCoordsMap f.toOrderHom z), fun x ↦ ?_, fun α ↦ ?_⟩
    · simpa only [coe_simplexCoordsRestrict] using
        hJ' (simplexCoordsRestrict f.toOrderHom x)
    exact Floer.contDiffOn_almostComplexInChartAt_comp
      (J := fun z ↦ (J' z).almostComplexStructureAt) (hJ α)
      (contDiff_simplexCoordsMap f.toOrderHom) fun q hq ↦
        ⟨mapsTo_simplexCoordsMap f.toOrderHom hq.1, hq.2⟩
  exists_contMDiffOn_H := by
    refine ⟨fun z ↦ Function.extend Subtype.val σ.H 0 (simplexCoordsMap f.toOrderHom z),
      fun x ↦ ?_, σ.contMDiffOn_extend_H le_rfl ?_ ?_ contMDiffOn_snd fun q hq ↦
        mapsTo_simplexCoordsMap f.toOrderHom hq.1.1⟩
    · dsimp only
      rw [← coe_simplexCoordsRestrict, Subtype.val_injective.extend_apply]
    · exact ((contDiff_simplexCoordsMap f.toOrderHom).comp contDiff_fst).contMDiff.comp
        contMDiff_fst |>.contMDiffOn
    · exact (contDiff_snd.contMDiff.comp contMDiff_fst).contMDiffOn
  eventually_J_eq i := by
    simpa only [simplexCoordsRestrict_vertex] using
      (tendsto_simplexCoordsRestrict_vertex f.toOrderHom i).eventually (σ.eventually_J_eq _)
  eventually_H_eq i := by
    simpa only [simplexCoordsRestrict_vertex] using
      (tendsto_simplexCoordsRestrict_vertex f.toOrderHom i).eventually (σ.eventually_H_eq _)
  compatible i := by
    simpa only [simplexCoordsRestrict_vertex] using σ.compatible (f.toOrderHom i)
  nondegenerate i := by
    simpa only [simplexCoordsRestrict_vertex] using σ.nondegenerate (f.toOrderHom i)

@[simp]
theorem pullback_J (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (σ : JHSimplex ω n)
    (x : orderPolytope (Fin m)) :
    (σ.pullback f).J x = σ.J (simplexCoordsRestrict f.toOrderHom x) :=
  (rfl)

@[simp]
theorem pullback_H (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (σ : JHSimplex ω n)
    (x : orderPolytope (Fin m)) :
    (σ.pullback f).H x = σ.H (simplexCoordsRestrict f.toOrderHom x) :=
  (rfl)

@[simp]
theorem vertexJ_pullback (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (σ : JHSimplex ω n)
    (i : Fin (m + 1)) : (σ.pullback f).vertexJ i = σ.vertexJ (f.toOrderHom i) := by
  rw [vertexJ_def, pullback_J, simplexCoordsRestrict_vertex, vertexJ_def]

@[simp]
theorem vertexH_pullback (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (σ : JHSimplex ω n)
    (i : Fin (m + 1)) : (σ.pullback f).vertexH i = σ.vertexH (f.toOrderHom i) := by
  rw [vertexH_def, pullback_H, simplexCoordsRestrict_vertex, vertexH_def]

@[simp]
theorem pullback_id (σ : JHSimplex ω n) : σ.pullback (𝟙 (SimplexCategory.mk n)) = σ := by
  ext : 1 <;> funext x <;> simp

theorem pullback_comp (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (g : SimplexCategory.mk n ⟶ SimplexCategory.mk p) (σ : JHSimplex ω p) :
    σ.pullback (f ≫ g) = (σ.pullback g).pullback f := by
  ext : 1 <;> funext x <;> simp [simplexCoordsRestrict_comp]

/-- The **variation** `c(σ)` of a family of Floer data: the sum over the coordinates `j` of the
supremum, over the points `x` of the simplex, the times `t` and the points `y` of `M`, of the
absolute value of the partial derivative `∂H/∂x_j (x, t, y)`, taken within
`orderPolytope (Fin n)`.
When `M` is compact and nonempty the suprema are maxima
(`Floer.JHSimplex.exists_abs_fderivWithin_extend_H_eq_iSup`); where a supremum is not finite, it
is read as `0`. -/
noncomputable def variation (σ : JHSimplex ω n) : ℝ :=
  ∑ j : Fin n, ⨆ (x : orderPolytope (Fin n)) (t : ℝ) (y : M),
    |fderivWithin ℝ (Function.extend Subtype.val (fun z ↦ σ.H z t y) 0)
      (orderPolytope (Fin n)) x (Pi.single j 1)|

theorem variation_def (σ : JHSimplex ω n) :
    σ.variation = ∑ j : Fin n, ⨆ (x : orderPolytope (Fin n)) (t : ℝ) (y : M),
      |fderivWithin ℝ (Function.extend Subtype.val (fun z ↦ σ.H z t y) 0)
        (orderPolytope (Fin n)) x (Pi.single j 1)| :=
  (rfl)

/-- For fixed `t` and `y`, the function `x ↦ σ.H x t y`, extended by `0` off the simplex, is
smooth on `orderPolytope (Fin n)`. The partial derivatives within the simplex that
`Floer.JHSimplex.variation` takes are thus those of a smooth function on it. -/
theorem contDiffOn_extend_H (σ : JHSimplex ω n) (t : ℝ) (y : M) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.extend Subtype.val (fun z ↦ σ.H z t y) 0)
      (orderPolytope (Fin n)) := by
  rw [extend_eval_H]
  exact (σ.contMDiffOn_extend_H le_rfl contMDiffOn_id (contMDiffOn_const (c := t))
    (contMDiffOn_const (c := y)) fun _ hx ↦ hx).contDiffOn

theorem variation_nonneg (σ : JHSimplex ω n) : 0 ≤ σ.variation :=
  sum_nonneg fun _ _ ↦ Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
    Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- For each coordinate `j`, the partial derivative `∂_j H (x, t, y)` within the simplex that
`Floer.JHSimplex.variation` takes is continuous jointly in the point `x` of the simplex, the time
`t` and the point `y` of `M`. -/
theorem continuous_fderivWithin_extend_H (σ : JHSimplex ω n) (j : Fin n) :
    Continuous fun p : orderPolytope (Fin n) × ℝ × M ↦
      fderivWithin ℝ (Function.extend Subtype.val (fun z ↦ σ.H z p.2.1 p.2.2) 0)
        (orderPolytope (Fin n)) p.1 (Pi.single j 1) := by
  -- The family extended by `0`, as a function of a point of `Fin n → ℝ` and of `ℝ × M`.
  have hH₂ : ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ).prod I)) 𝓘(ℝ) (⊤ : ℕ∞)
      (Function.uncurry fun (z : Fin n → ℝ) (q : ℝ × M) ↦
        Function.extend Subtype.val σ.H 0 z q.1 q.2)
      (orderPolytope (Fin n) ×ˢ univ) :=
    σ.contMDiffOn_extend_H le_rfl contMDiffOn_fst (contMDiff_fst.comp contMDiff_snd).contMDiffOn
      (contMDiff_snd.comp contMDiff_snd).contMDiffOn fun _ hp ↦ hp.1
  have hc := (hH₂.continuousOn_fderivWithin_fst
    (uniqueDiffOn_convex convex_orderPolytope interior_orderPolytope_nonempty) (by simp)).clm_apply
    (continuousOn_const (c := (Pi.single j 1 : Fin n → ℝ)))
  simp only [extend_eval_H]
  exact hc.comp_continuous (continuous_subtypeVal.comp continuous_fst |>.prodMk
    continuous_snd) fun p ↦ ⟨p.1.property, mem_univ _⟩

/-- On a compact manifold, the absolute values `|∂_j H (x, t, y)|` of the partial derivatives
within the simplex that `Floer.JHSimplex.variation` takes the supremum of form a compact set, as
`x` runs over the simplex, `t` over the times and `y` over `M`: the partial derivative is
continuous (`Floer.JHSimplex.continuous_fderivWithin_extend_H`) and `1`-periodic in time. -/
theorem isCompact_range_abs_fderivWithin_extend_H [CompactSpace M] (σ : JHSimplex ω n)
    (j : Fin n) :
    IsCompact (range fun p : orderPolytope (Fin n) × ℝ × M ↦
      |fderivWithin ℝ (Function.extend Subtype.val (fun z ↦ σ.H z p.2.1 p.2.2) 0)
        (orderPolytope (Fin n)) p.1 (Pi.single j 1)|) := by
  have h := Function.Periodic.isCompact_range_uncurry (X := orderPolytope (Fin n) × M) (c := 1)
    (f := fun t q ↦ |fderivWithin ℝ (Function.extend Subtype.val (fun z ↦ σ.H z t q.2) 0)
      (orderPolytope (Fin n)) q.1 (Pi.single j 1)|)
    (fun t ↦ funext fun q ↦ by simp only [σ.periodic]) one_ne_zero
    ((σ.continuous_fderivWithin_extend_H j).abs.comp (continuous_snd.fst.prodMk
      (continuous_fst.prodMk continuous_snd.snd)))
  convert h using 1
  ext v
  exact ⟨fun ⟨⟨x, t, y⟩, hv⟩ ↦ ⟨(t, x, y), hv⟩, fun ⟨⟨t, x, y⟩, hv⟩ ↦ ⟨(x, t, y), hv⟩⟩

/-- On a compact manifold, the absolute values `|∂_j H (x, t, y)|` of the partial derivatives
within the simplex that `Floer.JHSimplex.variation` takes the supremum of are bounded above, over
all points `x` of the simplex, times `t` and points `y` of `M`: each supremum in
`Floer.JHSimplex.variation` is the least upper bound of these values. -/
theorem bddAbove_range_abs_fderivWithin_extend_H [CompactSpace M] (σ : JHSimplex ω n)
    (j : Fin n) :
    BddAbove (range fun p : orderPolytope (Fin n) × ℝ × M ↦
      |fderivWithin ℝ (Function.extend Subtype.val (fun z ↦ σ.H z p.2.1 p.2.2) 0)
        (orderPolytope (Fin n)) p.1 (Pi.single j 1)|) :=
  (σ.isCompact_range_abs_fderivWithin_extend_H j).bddAbove

/-- On a compact manifold, each value `|∂_j H (x, t, y)|` is at most the supremum of these values
in `Floer.JHSimplex.variation`. -/
theorem abs_fderivWithin_extend_H_le_iSup [CompactSpace M] (σ : JHSimplex ω n) (j : Fin n)
    (x : orderPolytope (Fin n)) (t : ℝ) (y : M) :
    |fderivWithin ℝ (Function.extend Subtype.val (fun z ↦ σ.H z t y) 0) (orderPolytope (Fin n))
        x (Pi.single j 1)| ≤
      ⨆ (x : orderPolytope (Fin n)) (t : ℝ) (y : M),
        |fderivWithin ℝ (Function.extend Subtype.val (fun z ↦ σ.H z t y) 0)
          (orderPolytope (Fin n)) x (Pi.single j 1)| :=
  le_ciSup₃_of_bddAbove (f := fun (x : orderPolytope (Fin n)) (t : ℝ) (y : M) ↦
    |fderivWithin ℝ (Function.extend Subtype.val (fun z ↦ σ.H z t y) 0) (orderPolytope (Fin n)) x
      (Pi.single j 1)|) (σ.bddAbove_range_abs_fderivWithin_extend_H j) x t y

/-- On a nonempty compact manifold, each supremum in `Floer.JHSimplex.variation` is a maximum:
for each coordinate `j`, some point `x` of the simplex, time `t` and point `y` of `M` attain it,
`|∂_j H (x, t, y)| = ⨆ x t y, |∂_j H (x, t, y)|`. On an empty `M` the supremum is that of the
empty set, which is read as `0` and is not attained. -/
theorem exists_abs_fderivWithin_extend_H_eq_iSup [CompactSpace M] [Nonempty M]
    (σ : JHSimplex ω n) (j : Fin n) :
    ∃ (x : orderPolytope (Fin n)) (t : ℝ) (y : M),
      |fderivWithin ℝ (Function.extend Subtype.val (fun z ↦ σ.H z t y) 0)
          (orderPolytope (Fin n)) x (Pi.single j 1)| =
        ⨆ (x : orderPolytope (Fin n)) (t : ℝ) (y : M),
          |fderivWithin ℝ (Function.extend Subtype.val (fun z ↦ σ.H z t y) 0)
            (orderPolytope (Fin n)) x (Pi.single j 1)| := by
  obtain ⟨_, ⟨⟨x, t, y⟩, rfl⟩, hmax⟩ :=
    (σ.isCompact_range_abs_fderivWithin_extend_H j).exists_isGreatest (range_nonempty _)
  refine ⟨x, t, y, le_antisymm (σ.abs_fderivWithin_extend_H_le_iSup j x t y) ?_⟩
  exact ciSup_le fun x' ↦ ciSup_le fun t' ↦ ciSup_le fun y' ↦ hmax ⟨(x', t', y'), rfl⟩

/-- The **constant family** of Floer data over the `n`-simplex: the structure `J` and the
time-dependent Hamiltonian `H` at every point. It asks of `J` that it be compatible with `ω`, and
of `H` that it be smooth jointly in time and space, `1`-periodic in time, and that every
`1`-periodic orbit of `X_{H_t} = ω.hamiltonianVectorField (-H_t)` start at a nondegenerate fixed
point of the time-one map. -/
noncomputable def const (n : ℕ) (J : SmoothAlmostComplexStructure I M) (H : ℝ → M → ℝ)
    (hJ : ω.Compatible J) (hper : ∀ t, H (t + 1) = H t)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (Function.uncurry H))
    (hnd : ∀ γ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (-H t)) 0 1)
        (γ 0)) :
    JHSimplex ω n where
  J _ := J
  H _ := H
  tames _ := hJ.tames
  periodic _ := hper
  exists_contDiffOn_J := ⟨fun _ ↦ J, fun _ ↦ rfl, fun α ↦
    (Floer.contDiffOn_almostComplexInChartAt_const J α).mono (prod_mono (subset_univ _) subset_rfl)⟩
  exists_contMDiffOn_H := by
    refine ⟨fun _ ↦ H, fun _ ↦ rfl, ?_⟩
    have hg : ContMDiff (𝓘(ℝ, (Fin n → ℝ) × ℝ).prod I) (𝓘(ℝ).prod I) (⊤ : ℕ∞)
        (fun p : ((Fin n → ℝ) × ℝ) × M ↦ (p.1.2, p.2)) :=
      (contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact (hH.comp hg).contMDiffOn
  eventually_J_eq _ := Filter.Eventually.of_forall fun _ ↦ rfl
  eventually_H_eq _ := Filter.Eventually.of_forall fun _ ↦ rfl
  compatible _ := hJ
  nondegenerate _ := hnd

section const

variable (J : SmoothAlmostComplexStructure I M) (H : ℝ → M → ℝ) (hJ : ω.Compatible J)
  (hper : ∀ t, H (t + 1) = H t) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (Function.uncurry H))
  (hnd : ∀ γ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1,
    IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (-H t)) 0 1)
      (γ 0))

@[simp]
theorem const_J (x : orderPolytope (Fin n)) : (const n J H hJ hper hH hnd).J x = J :=
  (rfl)

@[simp]
theorem const_H (x : orderPolytope (Fin n)) : (const n J H hJ hper hH hnd).H x = H :=
  (rfl)

@[simp]
theorem vertexJ_const (i : Fin (n + 1)) : (const n J H hJ hper hH hnd).vertexJ i = J :=
  (rfl)

@[simp]
theorem vertexH_const (i : Fin (n + 1)) : (const n J H hJ hper hH hnd).vertexH i = H :=
  (rfl)

/-- The pullback of a constant family along any morphism of `SimplexCategory` is the constant
family with the same data. -/
@[simp]
theorem pullback_const (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    (const n J H hJ hper hH hnd).pullback f = const m J H hJ hper hH hnd := by
  ext : 1 <;> funext x <;> simp

/-- A constant family has variation `0`: its Hamiltonian does not depend on the point of the
simplex. -/
@[simp]
theorem variation_const : (const n J H hJ hper hH hnd).variation = 0 := by
  rw [variation_def]
  refine sum_eq_zero fun j _ ↦ ?_
  have h (x : orderPolytope (Fin n)) (t : ℝ) (y : M) :
      fderivWithin ℝ (Function.extend Subtype.val
        (fun _ : orderPolytope (Fin n) ↦ H t y) 0) (orderPolytope (Fin n)) x = 0 := by
    rw [fderivWithin_congr (f := fun _ ↦ H t y)
      (fun z hz ↦ Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩)
      (Subtype.val_injective.extend_apply _ _ x), fderivWithin_const_apply]
  simp [h]

end const

/-- **Families of Floer data exist** over every simplex, in particular a `0`-simplex of
`Floer.jh ω`, for a nondegenerate two-form `ω` on a compact boundaryless Hausdorff manifold: the
constant family of a compatible structure and of the Hamiltonian `-(ε • F)`, constant in time, for
a Morse function `F` and a small `ε > 0`. -/
theorem nonempty [I.Boundaryless] [T2Space M] [CompactSpace M] (hω : ω.IsNondegenerate) (n : ℕ) :
    Nonempty (JHSimplex ω n) := by
  obtain ⟨J, hJ⟩ := hω.exists_compatible
  obtain ⟨F, hF⟩ := exists_isMorse (I := I) (M := M)
  obtain ⟨ε, hε, hnd⟩ := hω.exists_pos_forall_isNondegenerateFixedPt_timeDependentFlowOf_smul hF
  have hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (Function.uncurry fun (_ : ℝ) ↦ -(ε • F)) :=
    ((contDiff_id.const_smul ε).neg.contMDiff.comp hF.contMDiff).comp contMDiff_snd
  refine ⟨const n J (fun _ ↦ -(ε • F)) hJ (fun _ ↦ rfl) hH fun γ hγ ↦ ?_⟩
  simp only [neg_neg] at hγ ⊢
  exact hnd ε hε le_rfl γ hγ

end JHSimplex

end JHSimplex

/-! ### The simplicial set of Floer data -/

section jh

open Opposite

universe uE uH uM

variable {E : Type uE} {H : Type uH} {M : Type uM} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- The **simplicial set of Floer data** of a two-form `ω`: its `n`-simplices are the families
`JHSimplex ω n` of Floer data over the `n`-simplex, and a morphism `f` of `SimplexCategory` acts
by `JHSimplex.pullback f`. -/
@[expose] noncomputable def jh (ω : SmoothTwoForm I M) : SSet.{max uE uM} where
  obj x := JHSimplex ω x.unop.len
  map {x _} f := TypeCat.ofHom fun σ : JHSimplex ω x.unop.len ↦ σ.pullback f.unop
  map_id _ := ConcreteCategory.hom_ext _ _ fun σ ↦ JHSimplex.pullback_id σ
  map_comp f g := ConcreteCategory.hom_ext _ _ fun σ ↦ JHSimplex.pullback_comp g.unop f.unop σ

variable (ω : SmoothTwoForm I M)

/-- The `n`-simplices of `jh ω` are the families `JHSimplex ω n`. The equivalence is the
identity; `simp` states the action of `jh ω` through it (`jhObjEquiv_map_apply`), at the type
`JHSimplex ω n`, as Mathlib does for the singular simplicial set with `TopCat.toSSetObjEquiv`. -/
noncomputable def jhObjEquiv (n : ℕ) : (jh ω).obj (op (SimplexCategory.mk n)) ≃ JHSimplex ω n :=
  Equiv.refl _

/-- A morphism `f` of `SimplexCategory` acts on the simplices of `jh ω` by
`JHSimplex.pullback f`. -/
@[simp]
theorem jhObjEquiv_map_apply {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (σ : (jh ω).obj (op (SimplexCategory.mk n))) :
    jhObjEquiv ω m ((jh ω).map f.op σ) = (jhObjEquiv ω n σ).pullback f :=
  (rfl)

end jh

end Floer

end SymplecticGeometry

end
