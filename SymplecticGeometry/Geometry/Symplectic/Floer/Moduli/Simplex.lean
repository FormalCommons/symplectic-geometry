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
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import SymplecticGeometry.Analysis.Convex.OrderPolytope
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.CayleyBallOpen
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.CayleyFamily
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Tames
import SymplecticGeometry.Order.Interval.Finset.Fin
import SymplecticGeometry.Topology.VectorBundle.Coordinates
import TauCeti.Algebra.Algebra.NatCast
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

The Hamiltonians of families over the faces of the `(n + 1)`-simplex that agree where the faces
meet extend to a periodic family over the simplex that is smooth there
(`Floer.JHSimplex.exists_extension_H`). On a compact manifold, their almost complex structures
extend to a tame family over the simplex that is smooth there in the charts
(`Floer.JHSimplex.exists_extension_J`). Tame structures form no vector space, so the extension
is made in Cayley coordinates relative to a compatible structure `J₀`, in which the tame
structures are the fields of the Cayley balls of `ω` at `J₀`, as in [McDuffSalamon2017], §2.5.
The coordinates of the faces are extended by `simplexBoundaryExtension`, which leaves the balls in
general but not near the boundary of the simplex, uniformly over `M`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_isOpen_forall_mem_cayleyBall_of_compactSpace`).
A cutoff that is `1` on the boundary and vanishes away from it brings the extension back into the
balls, which are convex and contain `0`, and the Cayley parametrization turns it into structures
(`TauCeti.SmoothTwoForm.Compatible.exists_cayleyParam_family`).

The flow lines on the simplex that index broken Floer trajectories are those of the vector field
`Floer.simplexFlowField n`, `x ↦ (-π sin (π x i))_i`, which vanishes on the simplex exactly at
the vertices (`Floer.simplexFlowField_eq_zero_iff`). Each coordinate of a flow line solves
`ẏ = -π sin (π y)`, whose solution with `y 0 = y₀ ∈ [0, 1)` is
`y s = (2 / π) arctan (exp (-π² s) tan (π y₀ / 2))`, as differentiation checks, and the constant
`1` for `y₀ = 1`. So the flow `Floer.simplexFlow n` is written down coordinatewise
(`Floer.simplexFlowCoord`), without an existence theorem for ODEs; it is defined for all times,
it preserves the simplex and the order of the coordinates, and so each face of the simplex.
The field is smooth (`Floer.contMDiff_simplexFlowField`), so by uniqueness of integral curves the
explicit flow agrees on the simplex with Tau Ceti's maximal flow `TauCeti.flowOf`
(`Floer.flowOf_simplexFlowField`, proved as Tau Ceti proves `TauCeti.flowOf_dilation`, by
`TauCeti.flowOf_eq_of_isMIntegralCurve`), and it inherits from Tau Ceti's
`TauCeti.contMDiffOn_flowOf` its joint continuity in the time and the point
(`Floer.continuousOn_simplexFlow`). As the time
goes to `∞` each coordinate below `1` tends to `0`, and as it goes to `-∞` each coordinate above
`0` tends to `1` (`Floer.tendsto_simplexFlowCoord_atTop`, `Floer.tendsto_simplexFlowCoord_atBot`).

A flow line on the simplex, `Floer.SimplexFlowLine n`, is the curve `s ↦ simplexFlow n s x` of a
point `x` of the simplex; it is determined by its point at time `0`
(`Floer.SimplexFlowLine.equivOrderPolytope`), and `ℝ` acts on flow lines by translation of time,
`(a +ᵥ ℓ) s = ℓ (s + a)`. Its start vertex `Floer.SimplexFlowLine.startVertex ℓ` counts the
positive coordinates of its points and its end vertex `Floer.SimplexFlowLine.endVertex ℓ` the
coordinates equal to `1`; neither depends on the point, and the line runs from the first of these
vertices at time `-∞` to the second at time `∞`. Counting rests on
`Fin.mem_iff_le_card_add_of_isUpperSet`, as the coordinates of a point of the simplex increase.

The coordinates that move along a non-constant line are those strictly between `0` and `1`, a
block of consecutive coordinates. Along the line each `tan (π x_k / 2)` is multiplied by the same
factor `exp (-π² s)` (`Floer.SimplexFlowLine.tan_pi_mul_apply_div_two`), so the quotient
`Floer.SimplexFlowLine.ratio ℓ j = tan (π x_j / 2) / tan (π x_{j+1} / 2)` does not depend on the
point `x` of the line. It lies in `[0, 1]`, and is positive exactly when both coordinates `j` and
`j + 1` move. The end vertices and the ratios determine a line up to translation
(`Floer.SimplexFlowLine.exists_vadd_eq_iff`), and translation acts freely on the non-constant
lines: the first moving coordinate fixes the time, and the ratios carry it to the next ones. Any
ratios in `(0, 1]` at the places between moving coordinates occur, on the line whose point has
`tan (π x_k / 2)` equal to the product of the ratios from `k` to the last moving coordinate.

## Main definitions

* `Floer.JHSimplex ω n`, its data at the vertices `Floer.JHSimplex.vertexJ`,
  `Floer.JHSimplex.vertexH`, and its pullback `Floer.JHSimplex.pullback f`;
* `Floer.JHSimplex.variation σ`;
* `Floer.JHSimplex.const`, the constant family;
* `Floer.jh ω`, the simplicial set of families of Floer data, and the equivalence
  `Floer.jhObjEquiv ω n` of its `n`-simplices with `Floer.JHSimplex ω n`;
* `Floer.simplexFlowField n` and its flow `Floer.simplexFlow n`;
* `Floer.SimplexFlowLine n`, the line `Floer.SimplexFlowLine.through x hx` through a point of the
  simplex, and the action `AddAction ℝ (Floer.SimplexFlowLine n)` of translations;
* `Floer.SimplexFlowLine.startVertex ℓ` and `Floer.SimplexFlowLine.endVertex ℓ`;
* `Floer.SimplexFlowLine.ratio ℓ j`, the ratio of a flow line at the place between the
  coordinates `j` and `j + 1`.

## Main results

* `Floer.JHSimplex.nonempty`: on a compact boundaryless Hausdorff manifold with a nondegenerate
  two-form there is a family of Floer data over every simplex, in particular a `0`-simplex of
  `Floer.jh ω`.
* `Floer.JHSimplex.exists_extension_H`: the Hamiltonians of families over the faces of a simplex
  that agree where the faces meet extend to a smooth periodic family over the simplex.
* `Floer.JHSimplex.exists_extension_J`: so do their almost complex structures, to a smooth tame
  family, on a compact manifold.
* `Floer.flowOf_simplexFlowField`: on the simplex, the maximal flow of `Floer.simplexFlowField n`
  is `Floer.simplexFlow n`.
* `Floer.SimplexFlowLine.tendsto_atBot`, `Floer.SimplexFlowLine.tendsto_atTop`: a flow line
  tends to its start vertex at `-∞` and to its end vertex at `∞`; it is constant exactly when
  the two agree (`Floer.SimplexFlowLine.startVertex_eq_endVertex_iff_forall_apply_eq`).
* `Floer.SimplexFlowLine.existsUnique_vadd_eq`: two non-constant flow lines with the same end
  vertices and the same ratios differ by exactly one translation.
* `Floer.SimplexFlowLine.exists_startVertex_eq_endVertex_eq_ratio_eq`: for `b < a`, any ratios in
  `(0, 1]` at the places between the coordinates that move are those of a line from `a` to `b`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, whose Floer data are indexed by simplices.
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5 (the Cayley ball of tame complex structures).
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

theorem compatible_vertexJ (σ : JHSimplex ω n) (i : Fin (n + 1)) :
    ω.Compatible (σ.vertexJ i) :=
  σ.compatible i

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
    obtain ⟨H', hH', hH⟩ := σ.exists_contMDiffOn_H
    refine ⟨fun z ↦ H' (simplexCoordsMap f.toOrderHom z), fun x ↦ ?_, ?_⟩
    · simpa only [coe_simplexCoordsRestrict] using
        hH' (simplexCoordsRestrict f.toOrderHom x)
    have hg : ContMDiff (𝓘(ℝ, (Fin m → ℝ) × ℝ).prod I) (𝓘(ℝ, (Fin n → ℝ) × ℝ).prod I)
        (⊤ : ℕ∞)
        (fun q : ((Fin m → ℝ) × ℝ) × M ↦
          ((simplexCoordsMap f.toOrderHom q.1.1, q.1.2), q.2)) :=
      ((contDiff_simplexCoordsMap f.toOrderHom).prodMap contDiff_id).contMDiff.prodMap
        contMDiff_id
    exact hH.comp hg.contMDiffOn fun q hq ↦
      ⟨⟨mapsTo_simplexCoordsMap f.toOrderHom hq.1.1, mem_univ _⟩, mem_univ _⟩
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
When `M` is compact the suprema are maxima; where a supremum is not finite, it is read as `0`. -/
noncomputable def variation (σ : JHSimplex ω n) : ℝ :=
  ∑ j : Fin n, ⨆ (x : orderPolytope (Fin n)) (t : ℝ) (y : M),
    |fderivWithin ℝ (Function.extend Subtype.val (fun z ↦ σ.H z t y) 0)
      (orderPolytope (Fin n)) x (Pi.single j 1)|

theorem variation_def (σ : JHSimplex ω n) :
    σ.variation = ∑ j : Fin n, ⨆ (x : orderPolytope (Fin n)) (t : ℝ) (y : M),
      |fderivWithin ℝ (Function.extend Subtype.val (fun z ↦ σ.H z t y) 0)
        (orderPolytope (Fin n)) x (Pi.single j 1)| :=
  (rfl)

theorem variation_nonneg (σ : JHSimplex ω n) : 0 ≤ σ.variation :=
  sum_nonneg fun _ _ ↦ Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
    Real.iSup_nonneg fun _ ↦ abs_nonneg _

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

/-- **The Hamiltonians of the faces extend to the simplex.** Let `σ i`, for `i : Fin (n + 2)`, be
families of Floer data over the faces of the `(n + 1)`-simplex whose Hamiltonians agree where two
faces meet. Then there is a family `H'` of time-dependent Hamiltonians indexed by
`Fin (n + 1) → ℝ`, `1`-periodic in time, smooth on the simplex times `ℝ × M` in the form of
`JHSimplex.exists_contMDiffOn_H`, whose value on the face `i` is the Hamiltonian of `σ i`. -/
theorem exists_extension_H (σ : Fin (n + 2) → JHSimplex ω n)
    (hσ : ∀ a b (y z : orderPolytope (Fin n)),
      simplexCoordsMap a.succAbove y = simplexCoordsMap b.succAbove z → (σ a).H y = (σ b).H z) :
    ∃ H' : (Fin (n + 1) → ℝ) → ℝ → M → ℝ, (∀ x t, H' x (t + 1) = H' x t) ∧
      ContMDiffOn (𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun p : ((Fin (n + 1) → ℝ) × ℝ) × M ↦ H' p.1.1 p.1.2 p.2)
        ((orderPolytope (Fin (n + 1)) ×ˢ univ) ×ˢ univ) ∧
      ∀ i (y : orderPolytope (Fin n)), H' (simplexCoordsMap i.succAbove y) = (σ i).H y := by
  classical
  choose G hGH hG using fun i ↦ (σ i).exists_contMDiffOn_H
  set Hb := simplexBoundaryExtension fun i (y : orderPolytope (Fin n)) ↦ (σ i).H y
  refine ⟨fun x ↦ if hx : x ∈ orderPolytope (Fin (n + 1)) then Hb ⟨x, hx⟩ else 0, ?_, ?_, ?_⟩
  · intro x t
    dsimp only
    split_ifs with hx
    · simp only [Hb, simplexBoundaryExtension_def, Finset.sum_apply, Pi.smul_apply,
        (σ _).periodic]
    · simp only [Pi.zero_apply]
  · -- the face extensions, with the time and the point of `M` as one parameter in `ℝ × M`
    have hG' (i : Fin (n + 2)) : ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ).prod I)) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun q : (Fin n → ℝ) × (ℝ × M) ↦ G i q.1 q.2.1 q.2.2)
        (orderPolytope (Fin n) ×ˢ Set.univ) := by
      have hm : ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ, (Fin n → ℝ) × ℝ).prod I)
          (⊤ : ℕ∞) (fun q : (Fin n → ℝ) × (ℝ × M) ↦ ((q.1, q.2.1), q.2.2)) :=
        (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)).prodMk
          (contMDiff_snd.comp contMDiff_snd)
      exact (hG i).comp hm.contMDiffOn fun q hq ↦ ⟨⟨hq.1, mem_univ _⟩, mem_univ _⟩
    have hF := contMDiffOn_simplexBoundaryExtensionFamily
      (G := fun i y (q : ℝ × M) ↦ G i y q.1 q.2) hG'
    have hm : ContMDiff (𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ).prod I)
        (𝓘(ℝ, Fin (n + 1) → ℝ).prod (𝓘(ℝ).prod I)) (⊤ : ℕ∞)
        (fun p : ((Fin (n + 1) → ℝ) × ℝ) × M ↦ (p.1.1, (p.1.2, p.2))) :=
      (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk
        ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
    refine (hF.comp (s := (orderPolytope (Fin (n + 1)) ×ˢ Set.univ) ×ˢ Set.univ) hm.contMDiffOn
      fun p hp ↦ ⟨hp.1.1, mem_univ _⟩).congr fun p hp ↦ ?_
    simp only [Function.comp_apply, hp.1.1, ↓reduceDIte, Hb]
    rw [simplexBoundaryExtensionFamily_coe (x := ⟨p.1.1, hp.1.1⟩), simplexBoundaryExtension_def,
      simplexBoundaryExtension_def]
    simp only [Finset.sum_apply, Pi.smul_apply, ← hGH]
  · intro i y
    rw [← coe_simplexCoordsRestrict]
    simp only [Subtype.coe_prop, ↓reduceDIte, Subtype.coe_eta, Hb]
    exact simplexBoundaryExtension_simplexCoordsRestrict_succAbove hσ i y

/-- **The almost complex structures of the faces extend to the simplex.** Let `σ i`, for
`i : Fin (n + 2)`, be families of Floer data over the faces of the `(n + 1)`-simplex whose almost
complex structures agree where two faces meet, on a compact manifold. Then there is a family `J`
of smooth almost complex structures tamed by `ω`, indexed by the points of the simplex, with an
extension `J'` to `Fin (n + 1) → ℝ` that is smooth on the simplex in the charts of `M`, in the
form of `JHSimplex.exists_contDiffOn_J`, whose value on the face `i` is the structure of `σ i`. -/
theorem exists_extension_J [CompactSpace M] (σ : Fin (n + 2) → JHSimplex ω n)
    (hσ : ∀ a b (y z : orderPolytope (Fin n)),
      simplexCoordsMap a.succAbove y = simplexCoordsMap b.succAbove z → (σ a).J y = (σ b).J z) :
    ∃ (J : orderPolytope (Fin (n + 1)) → SmoothAlmostComplexStructure I M)
      (J' : (Fin (n + 1) → ℝ) → SmoothAlmostComplexStructure I M),
      (∀ x, ω.Tames (J x)) ∧ (∀ x : orderPolytope (Fin (n + 1)), J' x = J x) ∧
      (∀ α : M, ContDiffOn ℝ (⊤ : ℕ∞)
        (Floer.almostComplexInChartAt I α fun z ↦ (J' z).almostComplexStructureAt)
        (orderPolytope (Fin (n + 1)) ×ˢ (extChartAt I α).target)) ∧
      ∀ i (y : orderPolytope (Fin n)), J (simplexCoordsRestrict i.succAbove y) = (σ i).J y := by
  classical
  set S := orderPolytope (Fin (n + 1))
  set J₀ := (σ 0).vertexJ 0
  have h₀ : ω.Compatible J₀ := (σ 0).compatible_vertexJ 0
  have hω := h₀.isNondegenerate
  -- the Cayley coordinates of the faces, and their extension `η` to the simplex
  set g : Fin (n + 2) → orderPolytope (Fin n) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x :=
    fun i y x ↦ cayleyCoord (J₀.toEndomorphism x) (((σ i).J y).toEndomorphism x)
  have hg : ∀ a b (y z : orderPolytope (Fin n)),
      simplexCoordsMap a.succAbove y = simplexCoordsMap b.succAbove z → g a y = g b z :=
    fun a b y z h ↦ by simp only [g, hσ a b y z h]
  have hgball (i : Fin (n + 2)) (y : orderPolytope (Fin n)) (x : M) : (g i y x).toLinearMap ∈
      (hω.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x) :=
    h₀.cayleyCoord_mem_cayleyBall ((σ i).tames y) x
  set η : (Fin (n + 1) → ℝ) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x :=
    fun z ↦ if hz : z ∈ S then simplexBoundaryExtension g ⟨z, hz⟩ else 0
  have hηS (z : Fin (n + 1) → ℝ) (hz : z ∈ S) (x : M) : η z x = ∑ j, simplexExtCoeff j z •
      g (simplexExtFace j) ⟨simplexExtMap j z, mapsTo_simplexExtMap j hz⟩ x := by
    simp only [η, hz, ↓reduceDIte, simplexBoundaryExtension_def, Finset.sum_apply, Pi.smul_apply]
  have hηface (i : Fin (n + 2)) (y : orderPolytope (Fin n)) :
      η (simplexCoordsRestrict i.succAbove y) = g i y := by
    simp only [η, Subtype.coe_prop, ↓reduceDIte, Subtype.coe_eta]
    exact simplexBoundaryExtension_simplexCoordsRestrict_succAbove hg i y
  -- `η` is smooth on the simplex in the charts
  choose G hGJ hG using fun i ↦ (σ i).exists_contDiffOn_J
  have hηc (α : M) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (Fin (n + 1) → ℝ) × E ↦
      ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) α
        ((extChartAt I α).symm p.2) α ((extChartAt I α).symm p.2)
        (η p.1 ((extChartAt I α).symm p.2)))
      (S ×ˢ (extChartAt I α).target) := by
    have hG' (i : Fin (n + 2)) := Floer.contDiffOn_inCoordinates_cayleyCoord (J₀ := J₀)
      (hG i α) fun z hz x _ ↦ by
        rw [show G i z = (σ i).J ⟨z, hz⟩ from hGJ i ⟨z, hz⟩]
        exact h₀.tames.isUnit_toEndomorphism_add ((σ i).tames _) x
    refine (contDiffOn_simplexBoundaryExtensionFamily (G := fun i w y ↦
      ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) α
        ((extChartAt I α).symm y) α ((extChartAt I α).symm y)
        (cayleyCoord (J₀.toEndomorphism ((extChartAt I α).symm y))
          ((G i w).toEndomorphism ((extChartAt I α).symm y)))) hG').congr fun p hp ↦ ?_
    rw [simplexBoundaryExtensionFamily_def, hηS p.1 hp.1, ContinuousLinearMap.inCoordinates_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousLinearMap.inCoordinates_smul, show G (simplexExtFace j) (simplexExtMap j p.1) =
      (σ (simplexExtFace j)).J ⟨simplexExtMap j p.1, mapsTo_simplexExtMap j hp.1⟩ from
        hGJ _ ⟨_, mapsTo_simplexExtMap j hp.1⟩]
  -- on the boundary `K` of the simplex, `η` lies in the Cayley balls
  set K : Set (Fin (n + 1) → ℝ) :=
    ⋃ i : Fin (n + 2), simplexCoordsMap i.succAbove '' orderPolytope (Fin n)
  have hKS : K ⊆ S := iUnion_subset fun i ↦ (mapsTo_simplexCoordsMap _).image_subset
  have hK : IsCompact K := isCompact_iUnion fun i ↦
    isCompact_orderPolytope.image (simplexCoordsMap _).continuous_of_finiteDimensional
  have hηK (z : Fin (n + 1) → ℝ) (hz : z ∈ K) :
      ∃ i, ∃ y : orderPolytope (Fin n), η z = g i y := by
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hz
    exact ⟨i, ⟨y, hy⟩, by simpa only [coe_simplexCoordsRestrict] using hηface i ⟨y, hy⟩⟩
  have hanti (z : Fin (n + 1) → ℝ) (hz : z ∈ S) (x : M) :
      (η z x).toLinearMap * (J₀.almostComplexStructureAt x).toLinearMap =
        -((J₀.almostComplexStructureAt x).toLinearMap * (η z x).toLinearMap) := by
    simp only [hηS z hz, ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_smul,
      Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Finset.sum_neg_distrib,
      ← smul_neg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(SymplecticForm.mem_cayleyBall.1 (hgball _ _ x)).1]
  obtain ⟨J', hJ'eq, hJ'tame, hJ'c⟩ :=
    h₀.exists_cayleyParam_family_of_isClosed hK.isClosed hKS hηc hanti fun z hz x ↦ by
      obtain ⟨i, y, hy⟩ := hηK z hz
      rw [hy]
      exact hgball i y x
  refine ⟨fun x ↦ J' x, J', fun x ↦ hJ'tame x x.property, fun _ ↦ rfl, hJ'c, fun i y ↦ ?_⟩
  have hz : (simplexCoordsRestrict i.succAbove y : Fin (n + 1) → ℝ) ∈ K :=
    mem_iUnion.2 ⟨i, y, y.property, (coe_simplexCoordsRestrict _ y).symm⟩
  refine SmoothAlmostComplexStructure.toEndomorphism_injective (ContMDiffSection.ext fun x ↦ ?_)
  rw [hJ'eq _ hz x]
  simp only [hηface, g]
  have hsq (J : SmoothAlmostComplexStructure I M) :
      J.toEndomorphism x * J.toEndomorphism x = -1 := by
    simpa only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply] using
      (J.toContMDiff ⊤).toEndomorphism_mul_self x
  exact cayleyParam_cayleyCoord (IsUnit.ofNat_of_algebra (K := ℝ) two_ne_zero.isUnit) (hsq J₀)
    (hsq _) (h₀.tames.isUnit_toEndomorphism_add ((σ i).tames y) x)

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

/-! ### The flow on a simplex -/

section Flow

open Real Filter
open scoped Manifold Topology

variable {n : ℕ}

/-- The **flow field on the simplex**: the vector field on `Fin n → ℝ` whose coordinate `i` at
`x` is `-π sin (π x i)`. On `orderPolytope (Fin n)` it vanishes exactly at the vertices
(`simplexFlowField_eq_zero_iff`), and its flow is `simplexFlow n` (`hasDerivAt_simplexFlow`). -/
noncomputable def simplexFlowField (n : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ -π * sin (π * x i)

@[simp]
theorem simplexFlowField_apply (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    simplexFlowField n x i = -π * sin (π * x i) :=
  (rfl)

/-- The coordinate `i` of the flow field vanishes where `x i` is `0` or `1`. -/
theorem simplexFlowField_apply_eq_zero {x : Fin n → ℝ} {i : Fin n} (h : x i = 0 ∨ x i = 1) :
    simplexFlowField n x i = 0 := by
  rcases h with h | h <;> simp [simplexFlowField_apply, h]

/-- On the simplex `orderPolytope (Fin n)`, the flow field vanishes exactly at the vertices. -/
theorem simplexFlowField_eq_zero_iff {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n)) :
    simplexFlowField n x = 0 ↔ ∃ i, simplexVertex n i = x := by
  rw [exists_simplexVertex_eq_iff, funext_iff]
  refine ⟨fun h ↦ ⟨hx, fun k ↦ ?_⟩, fun h k ↦ simplexFlowField_apply_eq_zero (h.2 k)⟩
  have hk := (mem_orderPolytope.1 hx).1 k
  by_contra! hne
  -- strictly between `0` and `1`, the sine of `π x k` is positive
  have hsin : 0 < sin (π * x k) :=
    sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (lt_of_le_of_ne hk.1 (Ne.symm hne.1)))
      (by nlinarith [pi_pos, lt_of_le_of_ne hk.2 hne.2])
  have := h k
  rw [simplexFlowField_apply, Pi.zero_apply] at this
  nlinarith [pi_pos]

/-- For `0 ≤ u`, the number `(2 / π) arctan u` lies in `[0, 1)`. -/
theorem two_div_pi_mul_arctan_mem_Ico {u : ℝ} (hu : 0 ≤ u) :
    2 / π * arctan u ∈ Ico (0 : ℝ) 1 := by
  have hpi := pi_pos
  have h2 := arctan_lt_pi_div_two u
  refine ⟨mul_nonneg (by positivity) (arctan_nonneg.2 hu), ?_⟩
  rw [div_mul_eq_mul_div, div_lt_one hpi]
  linarith

/-- The map `y ↦ tan (π y / 2)` takes `(2 / π) arctan u` to `u`. -/
theorem tan_pi_mul_two_div_pi_mul_arctan_div_two (u : ℝ) :
    tan (π * (2 / π * arctan u) / 2) = u := by
  rw [show π * (2 / π * arctan u) / 2 = arctan u by field_simp, tan_arctan]

/-- The coordinates of the flow on the simplex: the solution at time `s` of `ẏ = -π sin (π y)`
with initial value `y ∈ [0, 1]` (`hasDerivAt_simplexFlowCoord`). It is
`(2 / π) arctan (exp (-π² s) tan (π y / 2))` for `y ≠ 1`, and the constant `1` for `y = 1`, where
the tangent is not finite. Outside `[0, 1]` its values have no meaning. -/
noncomputable def simplexFlowCoord (s y : ℝ) : ℝ :=
  if y = 1 then 1 else 2 / π * arctan (exp (-π ^ 2 * s) * tan (π * y / 2))

theorem simplexFlowCoord_def (s y : ℝ) : simplexFlowCoord s y =
    if y = 1 then 1 else 2 / π * arctan (exp (-π ^ 2 * s) * tan (π * y / 2)) :=
  (rfl)

@[simp]
theorem simplexFlowCoord_one_right (s : ℝ) : simplexFlowCoord s 1 = 1 := by
  simp [simplexFlowCoord_def]

theorem simplexFlowCoord_of_ne_one (s : ℝ) {y : ℝ} (hy : y ≠ 1) :
    simplexFlowCoord s y = 2 / π * arctan (exp (-π ^ 2 * s) * tan (π * y / 2)) := by
  simp [simplexFlowCoord_def, hy]

@[simp]
theorem simplexFlowCoord_zero_right (s : ℝ) : simplexFlowCoord s 0 = 0 := by
  simp [simplexFlowCoord_of_ne_one]

theorem simplexFlowCoord_mem_Ico (s : ℝ) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    simplexFlowCoord s y ∈ Ico (0 : ℝ) 1 := by
  have hpi := pi_pos
  rw [simplexFlowCoord_of_ne_one s hy.2.ne]
  exact two_div_pi_mul_arctan_mem_Ico (mul_nonneg (exp_pos _).le
    (tan_nonneg_of_nonneg_of_le_pi_div_two (by nlinarith [hy.1]) (by nlinarith [hy.2])))

theorem simplexFlowCoord_mem_Icc (s : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    simplexFlowCoord s y ∈ Icc (0 : ℝ) 1 := by
  rcases eq_or_ne y 1 with rfl | h1
  · simp
  exact Ico_subset_Icc_self (simplexFlowCoord_mem_Ico s ⟨hy.1, lt_of_le_of_ne hy.2 h1⟩)

/-- Along the flow, `tan (π y / 2)` is multiplied by `exp (-π² s)`. -/
theorem tan_pi_mul_simplexFlowCoord_div_two (s : ℝ) {y : ℝ} (hy : y ≠ 1) :
    tan (π * simplexFlowCoord s y / 2) = exp (-π ^ 2 * s) * tan (π * y / 2) := by
  rw [simplexFlowCoord_of_ne_one s hy, tan_pi_mul_two_div_pi_mul_arctan_div_two]

theorem simplexFlowCoord_zero_left {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    simplexFlowCoord 0 y = y := by
  rcases eq_or_ne y 1 with rfl | h1
  · exact simplexFlowCoord_one_right 0
  have hpi := pi_pos
  have hy1 := lt_of_le_of_ne hy.2 h1
  rw [simplexFlowCoord_of_ne_one 0 h1, mul_zero, exp_zero, one_mul,
    arctan_tan (by nlinarith [hy.1]) (by nlinarith)]
  field_simp

/-- Following the flow for time `t` and then for time `s` is following it for time `s + t`. -/
theorem simplexFlowCoord_simplexFlowCoord (s t : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    simplexFlowCoord s (simplexFlowCoord t y) = simplexFlowCoord (s + t) y := by
  rcases eq_or_ne y 1 with rfl | h1
  · simp
  rw [simplexFlowCoord_of_ne_one s
      (simplexFlowCoord_mem_Ico t ⟨hy.1, lt_of_le_of_ne hy.2 h1⟩).2.ne,
    tan_pi_mul_simplexFlowCoord_div_two t h1, simplexFlowCoord_of_ne_one _ h1, ← mul_assoc,
    ← exp_add]
  ring_nf

/-- At each time, the flow is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_simplexFlowCoord (s : ℝ) :
    StrictMonoOn (simplexFlowCoord s) (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have ha' : a ∈ Ico (0 : ℝ) 1 := ⟨ha.1, hab.trans_le hb.2⟩
  rcases eq_or_ne b 1 with rfl | hb1
  · rw [simplexFlowCoord_one_right]
    exact (simplexFlowCoord_mem_Ico s ha').2
  have hpi := pi_pos
  have hb1' := lt_of_le_of_ne hb.2 hb1
  rw [simplexFlowCoord_of_ne_one s ha'.2.ne, simplexFlowCoord_of_ne_one s hb1]
  refine mul_lt_mul_of_pos_left (arctan_strictMono (mul_lt_mul_of_pos_left ?_ (exp_pos _)))
    (by positivity)
  exact strictMonoOn_tan ⟨by nlinarith [ha.1], by nlinarith [ha'.2]⟩
    ⟨by nlinarith [hb.1], by nlinarith⟩ (by nlinarith)

theorem simplexFlowCoord_eq_zero_iff (s : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    simplexFlowCoord s y = 0 ↔ y = 0 := by
  simpa using (strictMonoOn_simplexFlowCoord s).injOn.eq_iff hy
    (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)

theorem simplexFlowCoord_eq_one_iff (s : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    simplexFlowCoord s y = 1 ↔ y = 1 := by
  simpa using (strictMonoOn_simplexFlowCoord s).injOn.eq_iff hy
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)

/-- The flow of an initial value in `[0, 1]` solves `ẏ = -π sin (π y)`. -/
theorem hasDerivAt_simplexFlowCoord {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (fun s ↦ simplexFlowCoord s y) (-π * sin (π * simplexFlowCoord s y)) s := by
  rcases eq_or_ne y 1 with rfl | h1
  · simpa using hasDerivAt_const s (1 : ℝ)
  simp only [simplexFlowCoord_of_ne_one _ h1]
  set T := tan (π * y / 2)
  set w := exp (-π ^ 2 * s) * T
  have hd := ((((hasDerivAt_id s).const_mul (-π ^ 2)).exp.mul_const T).arctan).const_mul (2 / π)
  simp only [id] at hd
  convert hd using 1
  -- `sin (2 arctan w) = 2 w / (1 + w²)`
  have hw : 0 < 1 + w ^ 2 := by positivity
  have h2 : π * (2 / π * arctan w) = 2 * arctan w := by field_simp
  rw [h2, sin_two_mul, sin_arctan, cos_arctan]
  field_simp
  rw [sq_sqrt hw.le]
  simp only [w, neg_mul]
  ring

/-- The **flow on the simplex**: the flow of `simplexFlowField n` for time `s`, which acts on each
coordinate by `simplexFlowCoord s`. It is the flow at the points of `orderPolytope (Fin n)`
(`hasDerivAt_simplexFlow`, `simplexFlow_zero`, `simplexFlow_simplexFlow`), which it preserves
(`simplexFlow_mem_orderPolytope`) together with each of its faces, where some coordinates are
`0`, `1` or equal to each other (`simplexFlow_apply_eq_zero_iff`,
`simplexFlow_apply_eq_one_iff`, `simplexFlow_apply_eq_apply_iff`). -/
noncomputable def simplexFlow (n : ℕ) (s : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ simplexFlowCoord s (x i)

@[simp]
theorem simplexFlow_apply (n : ℕ) (s : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    simplexFlow n s x i = simplexFlowCoord s (x i) :=
  (rfl)

theorem simplexFlow_zero {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n)) :
    simplexFlow n 0 x = x :=
  funext fun i ↦ simplexFlowCoord_zero_left ((mem_orderPolytope.1 hx).1 i)

theorem simplexFlow_simplexFlow (s t : ℝ) {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n)) :
    simplexFlow n s (simplexFlow n t x) = simplexFlow n (s + t) x :=
  funext fun i ↦ simplexFlowCoord_simplexFlowCoord s t ((mem_orderPolytope.1 hx).1 i)

/-- The flow line of a point of the simplex solves the equation of `simplexFlowField n`. -/
theorem hasDerivAt_simplexFlow {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n)) (s : ℝ) :
    HasDerivAt (fun s ↦ simplexFlow n s x) (simplexFlowField n (simplexFlow n s x)) s :=
  hasDerivAt_pi.2 fun i ↦ hasDerivAt_simplexFlowCoord ((mem_orderPolytope.1 hx).1 i) s

/-- The flow on the simplex preserves the order of the coordinates of a point of the simplex. -/
theorem simplexFlow_apply_le_apply_iff (s : ℝ) {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n))
    (i j : Fin n) : simplexFlow n s x i ≤ simplexFlow n s x j ↔ x i ≤ x j :=
  (strictMonoOn_simplexFlowCoord s).le_iff_le ((mem_orderPolytope.1 hx).1 i)
    ((mem_orderPolytope.1 hx).1 j)

theorem simplexFlow_apply_lt_apply_iff (s : ℝ) {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n))
    (i j : Fin n) : simplexFlow n s x i < simplexFlow n s x j ↔ x i < x j :=
  (strictMonoOn_simplexFlowCoord s).lt_iff_lt ((mem_orderPolytope.1 hx).1 i)
    ((mem_orderPolytope.1 hx).1 j)

theorem simplexFlow_apply_eq_apply_iff (s : ℝ) {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n))
    (i j : Fin n) : simplexFlow n s x i = simplexFlow n s x j ↔ x i = x j :=
  (strictMonoOn_simplexFlowCoord s).injOn.eq_iff ((mem_orderPolytope.1 hx).1 i)
    ((mem_orderPolytope.1 hx).1 j)

theorem simplexFlow_apply_eq_zero_iff (s : ℝ) {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n))
    (i : Fin n) : simplexFlow n s x i = 0 ↔ x i = 0 :=
  simplexFlowCoord_eq_zero_iff s ((mem_orderPolytope.1 hx).1 i)

theorem simplexFlow_apply_eq_one_iff (s : ℝ) {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n))
    (i : Fin n) : simplexFlow n s x i = 1 ↔ x i = 1 :=
  simplexFlowCoord_eq_one_iff s ((mem_orderPolytope.1 hx).1 i)

/-- The flow on the simplex preserves the simplex `orderPolytope (Fin n)`. -/
theorem simplexFlow_mem_orderPolytope (s : ℝ) {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n)) :
    simplexFlow n s x ∈ orderPolytope (Fin n) :=
  mem_orderPolytope.2 ⟨fun i ↦ simplexFlowCoord_mem_Icc s ((mem_orderPolytope.1 hx).1 i),
    fun i j hij ↦ (simplexFlow_apply_le_apply_iff s hx i j).2 ((mem_orderPolytope.1 hx).2 hij)⟩

theorem mapsTo_simplexFlow (n : ℕ) (s : ℝ) :
    MapsTo (simplexFlow n s) (orderPolytope (Fin n)) (orderPolytope (Fin n)) :=
  fun _ hx ↦ simplexFlow_mem_orderPolytope s hx

/-- The vertices of the simplex are fixed by the flow. -/
@[simp]
theorem simplexFlow_simplexVertex (n : ℕ) (s : ℝ) (i : Fin (n + 1)) :
    simplexFlow n s (simplexVertex n i) = simplexVertex n i := by
  ext k
  simp [simplexVertex_apply, apply_ite]

/-- As the time goes to `∞`, the flow of an initial value in `[0, 1)` tends to `0`. -/
theorem tendsto_simplexFlowCoord_atTop {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun s ↦ simplexFlowCoord s y) atTop (𝓝 0) := by
  simp only [simplexFlowCoord_of_ne_one _ hy.2.ne]
  have hexp : Tendsto (fun s : ℝ ↦ exp (-π ^ 2 * s)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [pi_pos]))
  have h := ((continuous_arctan.tendsto _).comp (hexp.mul_const (tan (π * y / 2)))).const_mul
    (2 / π)
  rwa [zero_mul, arctan_zero, mul_zero] at h

/-- As the time goes to `-∞`, the flow of an initial value in `(0, 1]` tends to `1`. -/
theorem tendsto_simplexFlowCoord_atBot {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun s ↦ simplexFlowCoord s y) atBot (𝓝 1) := by
  rcases eq_or_ne y 1 with rfl | h1
  · simp
  simp only [simplexFlowCoord_of_ne_one _ h1]
  have hpi := pi_pos
  have hT : 0 < tan (π * y / 2) :=
    tan_pos_of_pos_of_lt_pi_div_two (by nlinarith [hy.1]) (by nlinarith [lt_of_le_of_ne hy.2 h1])
  have hexp : Tendsto (fun s : ℝ ↦ exp (-π ^ 2 * s) * tan (π * y / 2)) atBot atTop :=
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atBot_of_neg (by nlinarith))).atTop_mul_const hT
  have h := (tendsto_nhds_of_tendsto_nhdsWithin (tendsto_arctan_atTop.comp hexp)).const_mul (2 / π)
  rwa [div_mul_div_comm, mul_comm 2 π, div_self (by positivity)] at h

/-! #### The flow on the simplex as a maximal flow -/

/-- The flow field on the simplex is smooth. -/
theorem contDiff_simplexFlowField (n : ℕ) (k : WithTop ℕ∞) : ContDiff ℝ k (simplexFlowField n) :=
  contDiff_pi.2 fun i ↦ contDiff_const.mul
    (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ ↦ ℝ) i)))

/-- The flow field on the simplex is a smooth section of the tangent bundle of `Fin n → ℝ`. -/
theorem contMDiff_simplexFlowField (n : ℕ) (k : WithTop ℕ∞) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ).tangent k
      (fun x ↦ (⟨x, simplexFlowField n x⟩ : TangentBundle 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ))) :=
  contMDiff_vectorSpace_iff_contDiff.2 (contDiff_simplexFlowField n k)

/-- The flow line of a point of the simplex is an integral curve of `simplexFlowField n`. -/
theorem isMIntegralCurve_simplexFlow {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n)) :
    IsMIntegralCurve (I := 𝓘(ℝ, Fin n → ℝ)) (fun s ↦ simplexFlow n s x)
      (simplexFlowField n) :=
  fun s ↦ (hasDerivAt_simplexFlow hx s).hasFDerivAt.hasMFDerivAt

/-- At the points of the simplex, Tau Ceti's maximal flow `flowOf` of `simplexFlowField n` is the
explicit flow `simplexFlow n`, at every time. -/
theorem flowOf_simplexFlowField (s : ℝ) {x : Fin n → ℝ} (hx : x ∈ orderPolytope (Fin n)) :
    flowOf (I := 𝓘(ℝ, Fin n → ℝ)) (simplexFlowField n) s x = simplexFlow n s x := by
  simpa only [simplexFlow_zero hx] using
    flowOf_eq_of_isMIntegralCurve (contMDiff_simplexFlowField n 1)
      (isMIntegralCurve_simplexFlow hx) s

/-- The flow on the simplex is jointly continuous in the time and the point of the simplex. -/
theorem continuousOn_simplexFlow (n : ℕ) :
    ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ simplexFlow n p.1 p.2)
      (univ ×ˢ orderPolytope (Fin n)) := by
  -- the maximal flow is continuous on its domain, which contains `ℝ × orderPolytope (Fin n)`
  refine ((contMDiffOn_flowOf (n := 1) le_rfl (contMDiff_simplexFlowField n 1)).continuousOn.mono
    fun p hp ↦ mem_flowDomain.2 ?_).congr fun p hp ↦ (flowOf_simplexFlowField p.1 hp.2).symm
  rw [(isMIntegralCurve_simplexFlow hp.2).maximalIntegralCurveInterval_eq_univ
    (simplexFlow_zero hp.2)]
  exact mem_univ _

end Flow

/-! ### Flow lines on the simplex -/

section FlowLine

open Filter
open scoped Topology

variable {n : ℕ}

/-- A **flow line on the simplex**: a curve `ℝ → Fin n → ℝ` that is the flow line
`s ↦ simplexFlow n s x` of `simplexFlowField n` of some point `x` of `orderPolytope (Fin n)`.
It is constant when `x` is a vertex (`simplexFlow_simplexVertex`). -/
structure SimplexFlowLine (n : ℕ) where
  /-- The curve. -/
  toFun : ℝ → Fin n → ℝ
  exists_eq_simplexFlow' : ∃ x ∈ orderPolytope (Fin n), toFun = fun s ↦ simplexFlow n s x

namespace SimplexFlowLine

instance : FunLike (SimplexFlowLine n) ℝ (Fin n → ℝ) where
  coe := toFun
  coe_injective ℓ₁ ℓ₂ h := by cases ℓ₁; cases ℓ₂; congr

@[simp]
theorem coe_mk (f : ℝ → Fin n → ℝ) (h) : ⇑(⟨f, h⟩ : SimplexFlowLine n) = f :=
  (rfl)

@[ext]
theorem ext {ℓ₁ ℓ₂ : SimplexFlowLine n} (h : ∀ s, ℓ₁ s = ℓ₂ s) : ℓ₁ = ℓ₂ :=
  DFunLike.ext _ _ h

theorem exists_eq_simplexFlow (ℓ : SimplexFlowLine n) :
    ∃ x ∈ orderPolytope (Fin n), ∀ s, ℓ s = simplexFlow n s x := by
  obtain ⟨x, hx, h⟩ := ℓ.exists_eq_simplexFlow'
  exact ⟨x, hx, fun s ↦ congrFun h s⟩

/-- Every point of a flow line lies in the simplex. -/
theorem apply_mem_orderPolytope (ℓ : SimplexFlowLine n) (s : ℝ) :
    ℓ s ∈ orderPolytope (Fin n) := by
  obtain ⟨x, hx, h⟩ := ℓ.exists_eq_simplexFlow
  exact h s ▸ simplexFlow_mem_orderPolytope s hx

/-- A flow line is the flow line of its point at time `0`. -/
theorem apply_eq_simplexFlow (ℓ : SimplexFlowLine n) (s : ℝ) :
    ℓ s = simplexFlow n s (ℓ 0) := by
  obtain ⟨x, hx, h⟩ := ℓ.exists_eq_simplexFlow
  rw [h, h, simplexFlow_simplexFlow s 0 hx, add_zero]

theorem coe_eq_simplexFlow (ℓ : SimplexFlowLine n) : ⇑ℓ = fun s ↦ simplexFlow n s (ℓ 0) :=
  funext ℓ.apply_eq_simplexFlow

/-- A flow line on the simplex is a flow line of `simplexFlowField n`. -/
theorem hasDerivAt (ℓ : SimplexFlowLine n) (s : ℝ) :
    HasDerivAt ℓ (simplexFlowField n (ℓ s)) s := by
  have h := hasDerivAt_simplexFlow (ℓ.apply_mem_orderPolytope 0) s
  rwa [← ℓ.apply_eq_simplexFlow, ← ℓ.coe_eq_simplexFlow] at h

/-- A flow line is differentiable. -/
@[fun_prop]
theorem differentiable (ℓ : SimplexFlowLine n) : Differentiable ℝ ℓ :=
  fun s ↦ (ℓ.hasDerivAt s).differentiableAt

/-- A flow line is continuous. -/
@[fun_prop]
theorem continuous (ℓ : SimplexFlowLine n) : Continuous ℓ :=
  ℓ.differentiable.continuous

/-- A flow line is determined by its point at time `0`. -/
theorem ext_apply_zero {ℓ₁ ℓ₂ : SimplexFlowLine n} (h : ℓ₁ 0 = ℓ₂ 0) : ℓ₁ = ℓ₂ :=
  ext fun s ↦ by rw [apply_eq_simplexFlow, h, ← apply_eq_simplexFlow]

theorem ext_apply_zero_iff {ℓ₁ ℓ₂ : SimplexFlowLine n} : ℓ₁ = ℓ₂ ↔ ℓ₁ 0 = ℓ₂ 0 :=
  ⟨fun h ↦ h ▸ rfl, ext_apply_zero⟩

/-- The flow line of `simplexFlowField n` through a point `x` of the simplex, which is at `x` at
time `0` (`through_apply_zero`). -/
noncomputable def through (x : Fin n → ℝ) (hx : x ∈ orderPolytope (Fin n)) :
    SimplexFlowLine n :=
  ⟨fun s ↦ simplexFlow n s x, x, hx, rfl⟩

@[simp]
theorem through_apply (x : Fin n → ℝ) (hx : x ∈ orderPolytope (Fin n)) (s : ℝ) :
    through x hx s = simplexFlow n s x :=
  (rfl)

@[simp high]
theorem through_apply_zero (x : Fin n → ℝ) (hx : x ∈ orderPolytope (Fin n)) :
    through x hx 0 = x := by
  rw [through_apply, simplexFlow_zero hx]

@[simp]
theorem through_apply_zero_self (ℓ : SimplexFlowLine n) :
    through (ℓ 0) (ℓ.apply_mem_orderPolytope 0) = ℓ :=
  ext_apply_zero (through_apply_zero _ _)

/-- Flow lines on the simplex correspond to their points at time `0`. -/
noncomputable def equivOrderPolytope : SimplexFlowLine n ≃ orderPolytope (Fin n) where
  toFun ℓ := ⟨ℓ 0, ℓ.apply_mem_orderPolytope 0⟩
  invFun x := through x x.property
  left_inv := through_apply_zero_self
  right_inv x := Subtype.ext (through_apply_zero x.val x.property)

@[simp]
theorem coe_equivOrderPolytope_apply (ℓ : SimplexFlowLine n) :
    (equivOrderPolytope ℓ : Fin n → ℝ) = ℓ 0 :=
  (rfl)

@[simp]
theorem equivOrderPolytope_symm_apply (x : orderPolytope (Fin n)) :
    equivOrderPolytope.symm x = through x x.property :=
  (rfl)

/-! #### Translations -/

/-- The translate `a +ᵥ ℓ` of a flow line by a time `a`, `s ↦ ℓ (s + a)`. -/
instance : VAdd ℝ (SimplexFlowLine n) where
  vadd a ℓ := ⟨fun s ↦ ℓ (s + a), ℓ a, ℓ.apply_mem_orderPolytope a, funext fun s ↦ by
    rw [apply_eq_simplexFlow, ← simplexFlow_simplexFlow s a (ℓ.apply_mem_orderPolytope 0),
      ← apply_eq_simplexFlow]⟩

@[simp]
theorem vadd_apply (a : ℝ) (ℓ : SimplexFlowLine n) (s : ℝ) : (a +ᵥ ℓ) s = ℓ (s + a) :=
  (rfl)

/-- The point at time `0` of the translate `a +ᵥ ℓ` is the point of `ℓ` at time `a`. -/
theorem vadd_apply_zero (a : ℝ) (ℓ : SimplexFlowLine n) : (a +ᵥ ℓ) 0 = ℓ a := by
  simp

instance : AddAction ℝ (SimplexFlowLine n) where
  zero_vadd ℓ := ext fun s ↦ by simp
  add_vadd a b ℓ := ext fun s ↦ by simp [add_assoc]

theorem vadd_through (a : ℝ) (x : Fin n → ℝ) (hx : x ∈ orderPolytope (Fin n)) :
    a +ᵥ through x hx = through (simplexFlow n a x) (simplexFlow_mem_orderPolytope a hx) :=
  ext fun s ↦ by simp [simplexFlow_simplexFlow s a hx]

/-! #### The end vertices of a flow line -/

/-- Along a flow line, a coordinate is positive at one time exactly when it is positive at time
`0`. -/
theorem apply_pos_iff (ℓ : SimplexFlowLine n) (s : ℝ) (k : Fin n) : 0 < ℓ s k ↔ 0 < ℓ 0 k := by
  have h0 := ((mem_orderPolytope.1 (ℓ.apply_mem_orderPolytope s)).1 k).1
  have h0' := ((mem_orderPolytope.1 (ℓ.apply_mem_orderPolytope 0)).1 k).1
  rw [h0.lt_iff_ne', h0'.lt_iff_ne', ne_eq, ne_eq, ℓ.apply_eq_simplexFlow s,
    simplexFlow_apply_eq_zero_iff s (ℓ.apply_mem_orderPolytope 0)]

/-- Along a flow line, a coordinate is `1` at one time exactly when it is `1` at time `0`. -/
theorem apply_eq_one_iff (ℓ : SimplexFlowLine n) (s : ℝ) (k : Fin n) : ℓ s k = 1 ↔ ℓ 0 k = 1 := by
  rw [ℓ.apply_eq_simplexFlow s, simplexFlow_apply_eq_one_iff s (ℓ.apply_mem_orderPolytope 0)]

/-- The **start vertex** of a flow line on the simplex: the number of positive coordinates of its
points, which does not depend on the point (`val_startVertex`). The line tends to the vertex
`simplexVertex n ℓ.startVertex` as the time goes to `-∞` (`tendsto_atBot`). -/
noncomputable def startVertex (ℓ : SimplexFlowLine n) : Fin (n + 1) :=
  ⟨#{k | 0 < ℓ 0 k}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin n))⟩

/-- The **end vertex** of a flow line on the simplex: the number of coordinates of its points
that are equal to `1`, which does not depend on the point (`val_endVertex`). The line tends to
the vertex `simplexVertex n ℓ.endVertex` as the time goes to `∞` (`tendsto_atTop`). -/
noncomputable def endVertex (ℓ : SimplexFlowLine n) : Fin (n + 1) :=
  ⟨#{k | ℓ 0 k = 1}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin n))⟩

/-- The start vertex of a flow line is the number of positive coordinates of any of its
points. -/
theorem val_startVertex (ℓ : SimplexFlowLine n) (s : ℝ) :
    (ℓ.startVertex : ℕ) = #{k | 0 < ℓ s k} := by
  simp only [apply_pos_iff]
  rfl

/-- The end vertex of a flow line is the number of coordinates equal to `1` of any of its
points. -/
theorem val_endVertex (ℓ : SimplexFlowLine n) (s : ℝ) :
    (ℓ.endVertex : ℕ) = #{k | ℓ s k = 1} := by
  simp only [apply_eq_one_iff]
  rfl

/-- The coordinate `k` of a point of a flow line is positive exactly when the coordinate `k` of
the start vertex is `1`. -/
theorem apply_pos_iff_le_startVertex_add (ℓ : SimplexFlowLine n) (s : ℝ) (k : Fin n) :
    0 < ℓ s k ↔ n ≤ ℓ.startVertex + k := by
  have hx := mem_orderPolytope.1 (ℓ.apply_mem_orderPolytope s)
  rw [val_startVertex ℓ s, ← Fin.mem_iff_le_card_add_of_isUpperSet, mem_filter]
  · simp
  · intro i j hij hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    exact hi.trans_le (hx.2 hij)

/-- The coordinate `k` of a point of a flow line is `1` exactly when the coordinate `k` of the
end vertex is `1`. -/
theorem apply_eq_one_iff_le_endVertex_add (ℓ : SimplexFlowLine n) (s : ℝ) (k : Fin n) :
    ℓ s k = 1 ↔ n ≤ ℓ.endVertex + k := by
  have hx := mem_orderPolytope.1 (ℓ.apply_mem_orderPolytope s)
  rw [val_endVertex ℓ s, ← Fin.mem_iff_le_card_add_of_isUpperSet, mem_filter]
  · simp
  · intro i j hij hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    exact le_antisymm (hx.1 j).2 (hi ▸ hx.2 hij)

/-- As the time goes to `-∞`, a flow line tends to the vertex `simplexVertex n ℓ.startVertex`. -/
theorem tendsto_atBot (ℓ : SimplexFlowLine n) :
    Tendsto ℓ atBot (𝓝 (simplexVertex n ℓ.startVertex)) := by
  refine tendsto_pi_nhds.2 fun k ↦ ?_
  rw [ℓ.coe_eq_simplexFlow]
  simp only [simplexFlow_apply, simplexVertex_apply,
    ← ℓ.apply_pos_iff_le_startVertex_add 0 k]
  have hk := (mem_orderPolytope.1 (ℓ.apply_mem_orderPolytope 0)).1 k
  split_ifs with h
  · exact tendsto_simplexFlowCoord_atBot ⟨h, hk.2⟩
  · rw [le_antisymm (not_lt.1 h) hk.1]
    simp

/-- As the time goes to `∞`, a flow line tends to the vertex `simplexVertex n ℓ.endVertex`. -/
theorem tendsto_atTop (ℓ : SimplexFlowLine n) :
    Tendsto ℓ atTop (𝓝 (simplexVertex n ℓ.endVertex)) := by
  refine tendsto_pi_nhds.2 fun k ↦ ?_
  rw [ℓ.coe_eq_simplexFlow]
  simp only [simplexFlow_apply, simplexVertex_apply,
    ← ℓ.apply_eq_one_iff_le_endVertex_add 0 k]
  have hk := (mem_orderPolytope.1 (ℓ.apply_mem_orderPolytope 0)).1 k
  split_ifs with h
  · simp [h]
  · exact tendsto_simplexFlowCoord_atTop ⟨hk.1, lt_of_le_of_ne hk.2 h⟩

/-- A flow line ends at a vertex no larger than the one it starts from. -/
theorem endVertex_le_startVertex (ℓ : SimplexFlowLine n) : ℓ.endVertex ≤ ℓ.startVertex := by
  rw [Fin.le_iff_val_le_val, val_endVertex ℓ 0, val_startVertex ℓ 0]
  exact card_le_card fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk ▸ one_pos

@[simp]
theorem startVertex_vadd (a : ℝ) (ℓ : SimplexFlowLine n) :
    (a +ᵥ ℓ).startVertex = ℓ.startVertex :=
  Fin.ext <| by rw [val_startVertex _ 0, val_startVertex ℓ a, vadd_apply, zero_add]

@[simp]
theorem endVertex_vadd (a : ℝ) (ℓ : SimplexFlowLine n) :
    (a +ᵥ ℓ).endVertex = ℓ.endVertex :=
  Fin.ext <| by rw [val_endVertex _ 0, val_endVertex ℓ a, vadd_apply, zero_add]

/-- The two end vertices of a flow line agree exactly when a point of it, or equivalently each
point of it, is a vertex of the simplex. -/
theorem startVertex_eq_endVertex_iff_exists_simplexVertex_eq (ℓ : SimplexFlowLine n) (s : ℝ) :
    ℓ.startVertex = ℓ.endVertex ↔ ∃ i, simplexVertex n i = ℓ s := by
  have hx := mem_orderPolytope.1 (ℓ.apply_mem_orderPolytope s)
  rw [exists_simplexVertex_eq_iff, Fin.ext_iff]
  simp only [ℓ.apply_mem_orderPolytope s, true_and]
  constructor
  · intro h k
    by_contra! hk
    have := (ℓ.apply_pos_iff_le_startVertex_add s k).1 (lt_of_le_of_ne (hx.1 k).1 hk.1.symm)
    rw [h, ← ℓ.apply_eq_one_iff_le_endVertex_add s k] at this
    exact hk.2 this
  · intro h
    refine Nat.le_antisymm ?_ (Fin.le_iff_val_le_val.1 ℓ.endVertex_le_startVertex)
    rw [val_endVertex ℓ s, val_startVertex ℓ s]
    exact card_le_card fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact (h k).resolve_left hk.ne'

/-- A flow line is constant exactly when its two end vertices agree. -/
theorem startVertex_eq_endVertex_iff_forall_apply_eq (ℓ : SimplexFlowLine n) :
    ℓ.startVertex = ℓ.endVertex ↔ ∀ s, ℓ s = ℓ 0 := by
  constructor
  · intro h s
    obtain ⟨i, hi⟩ := (ℓ.startVertex_eq_endVertex_iff_exists_simplexVertex_eq 0).1 h
    rw [ℓ.apply_eq_simplexFlow, ← hi, simplexFlow_simplexVertex]
  · intro h
    have hc : ⇑ℓ = fun _ ↦ ℓ 0 := funext h
    have hbot := ℓ.tendsto_atBot
    have htop := ℓ.tendsto_atTop
    rw [hc] at hbot htop
    exact simplexVertex_injective n
      ((tendsto_nhds_unique tendsto_const_nhds hbot).symm.trans
        (tendsto_nhds_unique tendsto_const_nhds htop))

/-! #### The ratios of a flow line -/

section Ratio

open Real

/-- Along a flow line, `tan (π y / 2)` of each coordinate `y` is multiplied by `exp (-π² s)` in
time `s`. For a coordinate equal to `1` both sides are `0`, as `tan (π / 2) = 0` in Mathlib. -/
theorem tan_pi_mul_apply_div_two (ℓ : SimplexFlowLine n) (s : ℝ) (k : Fin n) :
    tan (π * ℓ s k / 2) = exp (-π ^ 2 * s) * tan (π * ℓ 0 k / 2) := by
  rcases eq_or_ne (ℓ 0 k) 1 with h | h
  · rw [(ℓ.apply_eq_one_iff s k).2 h, h, mul_one, tan_pi_div_two, mul_zero]
  rw [ℓ.apply_eq_simplexFlow s, simplexFlow_apply, tan_pi_mul_simplexFlowCoord_div_two s h]

/-- The **ratio** of a flow line `ℓ` at the place `j` between the coordinates `j` and `j + 1`:
`tan (π x_j / 2) / tan (π x_{j+1} / 2)` at the point `x = ℓ 0`, and at any other point of the line
(`ratio_eq`). Where `x_{j+1} = 1` it is `0`, since `tan (π / 2) = 0` in Mathlib.

It lies in `[0, 1]` (`ratio_nonneg`, `ratio_le_one`), and it is positive exactly at the places
strictly between two coordinates that move along the line (`ratio_pos_iff`); at the other places,
in particular where a coordinate stops moving, it is `0`. So for a broken flow line, the cube
coordinate of a place is read as the ratio there of the level whose moving coordinates include
both coordinates of the place, and as `0` at a place where one level ends and the next starts. -/
noncomputable def ratio (ℓ : SimplexFlowLine n) (j : Fin (n - 1)) : ℝ :=
  tan (π * ℓ 0 ⟨j, by omega⟩ / 2) / tan (π * ℓ 0 ⟨j + 1, by omega⟩ / 2)

theorem ratio_def (ℓ : SimplexFlowLine n) (j : Fin (n - 1)) :
    ℓ.ratio j = tan (π * ℓ 0 ⟨j, by omega⟩ / 2) / tan (π * ℓ 0 ⟨j + 1, by omega⟩ / 2) :=
  (rfl)

/-- The ratio of a flow line is the same at each point of the line. -/
theorem ratio_eq (ℓ : SimplexFlowLine n) (s : ℝ) (j : Fin (n - 1)) :
    ℓ.ratio j = tan (π * ℓ s ⟨j, by omega⟩ / 2) / tan (π * ℓ s ⟨j + 1, by omega⟩ / 2) := by
  rw [ℓ.tan_pi_mul_apply_div_two s, ℓ.tan_pi_mul_apply_div_two s,
    mul_div_mul_left _ _ (exp_pos _).ne', ratio_def]

@[simp]
theorem ratio_vadd (a : ℝ) (ℓ : SimplexFlowLine n) : (a +ᵥ ℓ).ratio = ℓ.ratio :=
  funext fun j ↦ by rw [ratio_def, vadd_apply_zero, ← ratio_eq]

/-- A coordinate of a flow line that is not `1` has `π y / 2` in the interval on which `tan` is
strictly increasing. -/
theorem pi_mul_apply_div_two_mem_Ioo (ℓ : SimplexFlowLine n) {s : ℝ} {k : Fin n}
    (h1 : ℓ s k ≠ 1) : π * ℓ s k / 2 ∈ Ioo (-(π / 2)) (π / 2) := by
  have hk := (mem_orderPolytope.1 (ℓ.apply_mem_orderPolytope s)).1 k
  have := lt_of_le_of_ne hk.2 h1
  have := pi_pos
  constructor <;> nlinarith [hk.1]

/-- The ratios of a flow line lie in `[0, 1]`. -/
theorem ratio_mem_Icc (ℓ : SimplexFlowLine n) (j : Fin (n - 1)) : ℓ.ratio j ∈ Icc (0 : ℝ) 1 := by
  have hx := mem_orderPolytope.1 (ℓ.apply_mem_orderPolytope 0)
  have hle : ℓ 0 ⟨j, by omega⟩ ≤ ℓ 0 ⟨j + 1, by omega⟩ :=
    hx.2 (Fin.mk_le_mk.2 (Nat.le_succ _))
  rw [ratio_def]
  rcases eq_or_ne (ℓ 0 ⟨j + 1, by omega⟩) 1 with h | h
  · rw [h, mul_one, tan_pi_div_two, div_zero]
    exact ⟨le_rfl, zero_le_one⟩
  have hA := ℓ.pi_mul_apply_div_two_mem_Ioo (hle.trans_lt (lt_of_le_of_ne (hx.1 _).2 h)).ne
  have hB := ℓ.pi_mul_apply_div_two_mem_Ioo h
  have := pi_pos
  have h0 : 0 ≤ tan (π * ℓ 0 ⟨j, by omega⟩ / 2) :=
    tan_nonneg_of_nonneg_of_le_pi_div_two (by nlinarith [(hx.1 ⟨j, by omega⟩).1]) hA.2.le
  have hAB := strictMonoOn_tan.monotoneOn hA hB (by nlinarith)
  exact ⟨div_nonneg h0 (h0.trans hAB), div_le_one_of_le₀ hAB (h0.trans hAB)⟩

theorem ratio_nonneg (ℓ : SimplexFlowLine n) (j : Fin (n - 1)) : 0 ≤ ℓ.ratio j :=
  (ℓ.ratio_mem_Icc j).1

theorem ratio_le_one (ℓ : SimplexFlowLine n) (j : Fin (n - 1)) : ℓ.ratio j ≤ 1 :=
  (ℓ.ratio_mem_Icc j).2

/-- A coordinate that moves along a flow line has a positive `tan (π y / 2)`. -/
theorem tan_pi_mul_apply_div_two_pos (ℓ : SimplexFlowLine n) {s : ℝ} {k : Fin n}
    (h0 : 0 < ℓ s k) (h1 : ℓ s k ≠ 1) : 0 < tan (π * ℓ s k / 2) := by
  have := pi_pos
  exact tan_pos_of_pos_of_lt_pi_div_two (by positivity) (ℓ.pi_mul_apply_div_two_mem_Ioo h1).2

/-- The ratio of a flow line at the place `j` is positive exactly when both coordinates `j` and
`j + 1` move along the line, that is, when `n - ℓ.startVertex ≤ j` and
`j + 1 < n - ℓ.endVertex`. -/
theorem ratio_pos_iff (ℓ : SimplexFlowLine n) (j : Fin (n - 1)) :
    0 < ℓ.ratio j ↔ n ≤ (ℓ.startVertex : ℕ) + j ∧ (j : ℕ) + 2 + ℓ.endVertex ≤ n := by
  have hj := ℓ.apply_pos_iff_le_startVertex_add 0 ⟨j, by omega⟩
  have hj' := ℓ.apply_eq_one_iff_le_endVertex_add 0 ⟨j + 1, by omega⟩
  have hx := mem_orderPolytope.1 (ℓ.apply_mem_orderPolytope 0)
  simp only at hj hj'
  have hiff : n ≤ (ℓ.startVertex : ℕ) + j ∧ (j : ℕ) + 2 + ℓ.endVertex ≤ n ↔
      0 < ℓ 0 ⟨j, by omega⟩ ∧ ℓ 0 ⟨j + 1, by omega⟩ ≠ 1 := by
    rw [hj, ne_eq, hj']
    omega
  rw [hiff]
  refine ⟨fun h ↦ ⟨?_, fun h1 ↦ ?_⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  · refine lt_of_le_of_ne (hx.1 _).1 fun h0 ↦ ?_
    rw [ratio_def, ← h0, mul_zero, zero_div, tan_zero, zero_div] at h
    exact h.false
  · rw [ratio_def, h1, mul_one, tan_pi_div_two, div_zero] at h
    exact h.false
  · have hle : ℓ 0 ⟨j, by omega⟩ ≤ ℓ 0 ⟨j + 1, by omega⟩ :=
      hx.2 (Fin.mk_le_mk.2 (Nat.le_succ _))
    rw [ratio_def]
    exact div_pos (ℓ.tan_pi_mul_apply_div_two_pos h0
      (lt_of_le_of_lt hle (lt_of_le_of_ne (hx.1 _).2 h1)).ne)
      (ℓ.tan_pi_mul_apply_div_two_pos (h0.trans_le hle) h1)

/-- Translation acts freely on the flow lines that are not constant. -/
theorem vadd_left_injective {ℓ : SimplexFlowLine n} (h : ℓ.startVertex ≠ ℓ.endVertex) :
    Function.Injective fun t : ℝ ↦ t +ᵥ ℓ := by
  intro t t' htt'
  -- some coordinate `k` moves, and `tan (π ℓ_k / 2)` is multiplied by `exp (-π² t)` in time `t`
  rw [Ne, ℓ.startVertex_eq_endVertex_iff_exists_simplexVertex_eq 0, exists_simplexVertex_eq_iff]
    at h
  push Not at h
  obtain ⟨k, hk0, hk1⟩ := h (ℓ.apply_mem_orderPolytope 0)
  have hpos := ℓ.tan_pi_mul_apply_div_two_pos
    (lt_of_le_of_ne ((mem_orderPolytope.1 (ℓ.apply_mem_orderPolytope 0)).1 k).1 (Ne.symm hk0))
    hk1
  have := congrArg (fun ℓ' : SimplexFlowLine n ↦ tan (π * ℓ' 0 k / 2)) htt'
  simp only [vadd_apply_zero] at this
  rw [ℓ.tan_pi_mul_apply_div_two t, ℓ.tan_pi_mul_apply_div_two t'] at this
  have hpi : π ^ 2 ≠ 0 := by positivity
  have := exp_injective (mul_right_cancel₀ hpos.ne' this)
  exact mul_left_cancel₀ (neg_ne_zero.2 hpi) this

/-- Two flow lines with the same end vertices, whose moving coordinates have their
`tan (π y / 2)` multiplied by `exp (-π² t)` from the first line to the second, differ by the
translation by `t`. -/
private theorem vadd_eq_of_tan_eq {ℓ₁ ℓ₂ : SimplexFlowLine n}
    (hs : ℓ₁.startVertex = ℓ₂.startVertex) (he : ℓ₁.endVertex = ℓ₂.endVertex) (t : ℝ)
    (h : ∀ k : Fin n, n ≤ ℓ₁.startVertex + k → ¬n ≤ ℓ₁.endVertex + k →
      exp (-π ^ 2 * t) * tan (π * ℓ₁ 0 k / 2) = tan (π * ℓ₂ 0 k / 2)) :
    t +ᵥ ℓ₁ = ℓ₂ := by
  refine ext_apply_zero (funext fun k ↦ ?_)
  rw [vadd_apply_zero]
  have hx₁ := ((mem_orderPolytope.1 (ℓ₁.apply_mem_orderPolytope t)).1 k)
  have hx₂ := ((mem_orderPolytope.1 (ℓ₂.apply_mem_orderPolytope 0)).1 k)
  by_cases h1 : n ≤ ℓ₁.endVertex + k
  · rw [(ℓ₁.apply_eq_one_iff_le_endVertex_add t k).2 h1,
      (ℓ₂.apply_eq_one_iff_le_endVertex_add 0 k).2 (he ▸ h1)]
  by_cases h0 : n ≤ ℓ₁.startVertex + k
  · have hn₁ := mt (ℓ₁.apply_eq_one_iff_le_endVertex_add t k).1 h1
    have hn₂ := mt (ℓ₂.apply_eq_one_iff_le_endVertex_add 0 k).1 (he ▸ h1)
    have := pi_pos
    have := injOn_tan (ℓ₁.pi_mul_apply_div_two_mem_Ioo hn₁) (ℓ₂.pi_mul_apply_div_two_mem_Ioo hn₂)
      (by rw [tan_pi_mul_apply_div_two, h k h0 h1])
    field_simp at this
    linarith
  · rw [le_antisymm (not_lt.1 (mt (ℓ₁.apply_pos_iff_le_startVertex_add t k).1 h0)) hx₁.1,
      le_antisymm (not_lt.1 (mt (ℓ₂.apply_pos_iff_le_startVertex_add 0 k).1 (hs ▸ h0))) hx₂.1]

/-- Two flow lines differ by a translation exactly when they have the same end vertices and the
same ratios. -/
theorem exists_vadd_eq_iff {ℓ₁ ℓ₂ : SimplexFlowLine n} :
    (∃ t : ℝ, t +ᵥ ℓ₁ = ℓ₂) ↔ ℓ₁.startVertex = ℓ₂.startVertex ∧
      ℓ₁.endVertex = ℓ₂.endVertex ∧ ℓ₁.ratio = ℓ₂.ratio := by
  refine ⟨fun ⟨t, h⟩ ↦ h ▸ by simp, fun ⟨hs, he, hr⟩ ↦ ?_⟩
  by_cases hc : ℓ₁.startVertex = ℓ₁.endVertex
  · -- a constant line has no moving coordinate
    exact ⟨0, vadd_eq_of_tan_eq hs he 0 fun k h0 h1 ↦ (h1 (hc ▸ h0)).elim⟩
  have hlt : (ℓ₁.endVertex : ℕ) < ℓ₁.startVertex :=
    lt_of_le_of_ne (Fin.le_iff_val_le_val.1 ℓ₁.endVertex_le_startVertex)
      (fun h ↦ hc (Fin.ext h.symm))
  have hn := ℓ₁.startVertex.isLt
  -- the first moving coordinate fixes the time `t`
  set a : ℕ := (ℓ₁.startVertex : ℕ)
  set b : ℕ := (ℓ₁.endVertex : ℕ)
  obtain ⟨T₁, hT₁def⟩ : ∃ T : Fin n → ℝ, ∀ k, T k = tan (π * ℓ₁ 0 k / 2) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨T₂, hT₂def⟩ : ∃ T : Fin n → ℝ, ∀ k, T k = tan (π * ℓ₂ 0 k / 2) := ⟨_, fun _ ↦ rfl⟩
  have hT₁ (k : Fin n) (h0 : n ≤ a + k) (h1 : ¬n ≤ b + k) : 0 < T₁ k :=
    hT₁def k ▸ ℓ₁.tan_pi_mul_apply_div_two_pos ((ℓ₁.apply_pos_iff_le_startVertex_add 0 k).2 h0)
      (mt (ℓ₁.apply_eq_one_iff_le_endVertex_add 0 k).1 h1)
  have hT₂ (k : Fin n) (h0 : n ≤ a + k) (h1 : ¬n ≤ b + k) : 0 < T₂ k :=
    hT₂def k ▸ ℓ₂.tan_pi_mul_apply_div_two_pos
      ((ℓ₂.apply_pos_iff_le_startVertex_add 0 k).2 (hs ▸ h0))
      (mt (ℓ₂.apply_eq_one_iff_le_endVertex_add 0 k).1 (he ▸ h1))
  have hk₀ : n - a < n := by omega
  set c := T₂ ⟨n - a, hk₀⟩ / T₁ ⟨n - a, hk₀⟩
  have hc : 0 < c := div_pos (hT₂ _ (by simp only; omega) (by simp only; omega))
    (hT₁ _ (by simp only; omega) (by simp only; omega))
  set t := -log c / π ^ 2
  have hexp : exp (-π ^ 2 * t) = c := by
    rw [show -π ^ 2 * t = log c by simp only [t]; field_simp, exp_log hc]
  refine ⟨t, vadd_eq_of_tan_eq hs he t fun k h0 h1 ↦ ?_⟩
  -- the ratios carry the equation from each moving coordinate to the next
  have key : ∀ m : ℕ, ∀ hm : n - a + m < n - b,
      exp (-π ^ 2 * t) * T₁ ⟨n - a + m, by omega⟩ = T₂ ⟨n - a + m, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [hexp]
      exact div_mul_cancel₀ _ (hT₁ _ (by simp only; omega) (by simp only; omega)).ne'
    | succ m ih =>
      intro hm
      have hr' := congrFun hr ⟨n - a + m, by omega⟩
      simp only [ratio_def, ← hT₁def, ← hT₂def] at hr'
      have h₁ := hT₁ ⟨n - a + m, by omega⟩ (by simp only; omega) (by simp only; omega)
      have h₁' := hT₁ ⟨n - a + m + 1, by omega⟩ (by simp only; omega) (by simp only; omega)
      have h₂' := hT₂ ⟨n - a + m + 1, by omega⟩ (by simp only; omega) (by simp only; omega)
      have ih' := ih (by omega)
      rw [div_eq_div_iff h₁'.ne' h₂'.ne', ← ih'] at hr'
      have : T₁ ⟨n - a + m, by omega⟩ * T₂ ⟨n - a + m + 1, by omega⟩ =
          T₁ ⟨n - a + m, by omega⟩ * (exp (-π ^ 2 * t) * T₁ ⟨n - a + m + 1, by omega⟩) := by
        linear_combination hr'
      exact (mul_left_cancel₀ h₁.ne' this).symm
  have hk : k = ⟨n - a + (k - (n - a)), by omega⟩ := Fin.ext (by simp only; omega)
  rw [hk, ← hT₁def, ← hT₂def]
  exact key _ (by omega)

/-- Two flow lines that are not constant, with the same end vertices and the same ratios, differ
by exactly one translation. -/
theorem existsUnique_vadd_eq {ℓ₁ ℓ₂ : SimplexFlowLine n} (h : ℓ₁.startVertex ≠ ℓ₁.endVertex)
    (hs : ℓ₁.startVertex = ℓ₂.startVertex) (he : ℓ₁.endVertex = ℓ₂.endVertex)
    (hr : ℓ₁.ratio = ℓ₂.ratio) : ∃! t : ℝ, t +ᵥ ℓ₁ = ℓ₂ := by
  obtain ⟨t, ht⟩ := exists_vadd_eq_iff.2 ⟨hs, he, hr⟩
  exact ⟨t, ht, fun t' ht' ↦ vadd_left_injective h (ht'.trans ht.symm)⟩

/-- For `b ≤ a`, given positive values `T k` at the coordinates `k` with `n - a ≤ k < n - b`,
increasing in `k`, some flow line runs from the vertex `a` to the vertex `b`, and its point `x` at
time `0` has `tan (π x_k / 2) = T k` at each of these coordinates. -/
theorem exists_startVertex_eq_endVertex_eq_tan_eq {a b : Fin (n + 1)} (hab : b ≤ a)
    (T : Fin n → ℝ) (hT : ∀ k : Fin n, n ≤ (a : ℕ) + k → ¬n ≤ (b : ℕ) + k → 0 < T k)
    (hmono : ∀ k k' : Fin n, k ≤ k' → n ≤ (a : ℕ) + k → ¬n ≤ (b : ℕ) + k' → T k ≤ T k') :
    ∃ ℓ : SimplexFlowLine n, ℓ.startVertex = a ∧ ℓ.endVertex = b ∧
      ∀ k : Fin n, n ≤ (a : ℕ) + k → ¬n ≤ (b : ℕ) + k → tan (π * ℓ 0 k / 2) = T k := by
  have := pi_pos
  have : (b : ℕ) ≤ a := Fin.le_iff_val_le_val.1 hab
  -- the point is `1` from `n - b` on, `(2 / π) arctan (T k)` from `n - a` to `n - b`, and `0`
  -- before `n - a`
  set x : Fin n → ℝ := fun k ↦
    if n ≤ b + k then 1 else if n ≤ a + k then 2 / π * arctan (T k) else 0
  have harc (k : Fin n) (h0 : n ≤ a + k) (h1 : ¬n ≤ b + k) :
      0 < 2 / π * arctan (T k) ∧ 2 / π * arctan (T k) < 1 :=
    ⟨mul_pos (by positivity) (arctan_pos.2 (hT k h0 h1)),
      (two_div_pi_mul_arctan_mem_Ico (hT k h0 h1).le).2⟩
  have hxmov (k : Fin n) (h1 : ¬n ≤ b + k) (h0 : n ≤ a + k) :
      x k = 2 / π * arctan (T k) := by
    simp only [x, h1, h0, ↓reduceIte]
  have hI (k : Fin n) : 0 ≤ x k ∧ x k ≤ 1 := by
    simp only [x]
    split_ifs with h1 h0
    · norm_num
    · exact ⟨(harc k h0 h1).1.le, (harc k h0 h1).2.le⟩
    · norm_num
  have hx : x ∈ orderPolytope (Fin n) := by
    refine mem_orderPolytope.2 ⟨hI, fun k k' hkk' ↦ ?_⟩
    have : (k : ℕ) ≤ k' := hkk'
    by_cases h1' : n ≤ b + k'
    · simp only [x, h1', ↓reduceIte]
      exact (hI k).2
    by_cases h0 : n ≤ a + k
    · rw [hxmov k (by omega) h0, hxmov k' h1' (by omega)]
      exact mul_le_mul_of_nonneg_left (arctan_le_arctan_iff.2 (hmono k k' hkk' h0 h1'))
        (by positivity)
    · simp only [x, show ¬n ≤ b + k by omega, h0, ↓reduceIte]
      exact (hI k').1
  have hpos (k : Fin n) : 0 < x k ↔ n ≤ a + k := by
    simp only [x]
    split_ifs with h1 h0
    · simp only [zero_lt_one, true_iff]
      omega
    · simp only [(harc k h0 h1).1, h0]
    · simp [h0]
  have hone (k : Fin n) : x k = 1 ↔ n ≤ b + k := by
    simp only [x]
    split_ifs with h1 h0
    · simp [h1]
    · simp only [(harc k h0 h1).2.ne, h1]
    · simp [h1]
  have hv {i j : Fin (n + 1)} (h : ∀ k : Fin n, n ≤ i + k ↔ n ≤ j + k) : i = j :=
    simplexVertex_injective n (funext fun k ↦ by simp only [simplexVertex_apply, h])
  refine ⟨through x hx, hv fun k ↦ ?_, hv fun k ↦ ?_, fun k h0 h1 ↦ ?_⟩
  · rw [← (through x hx).apply_pos_iff_le_startVertex_add 0 k, through_apply_zero, hpos]
  · rw [← (through x hx).apply_eq_one_iff_le_endVertex_add 0 k, through_apply_zero, hone]
  · rw [through_apply_zero, hxmov k h1 h0, tan_pi_mul_two_div_pi_mul_arctan_div_two]

/-- For `b < a`, any ratios in `(0, 1]` at the places strictly between the coordinates that move
on a line from the vertex `a` to the vertex `b`, that is, at the places `j` with
`n - a ≤ j` and `j + 1 < n - b`, are the ratios there of a flow line from `a` to `b`. -/
theorem exists_startVertex_eq_endVertex_eq_ratio_eq {a b : Fin (n + 1)} (hab : b < a)
    (r : Fin (n - 1) → ℝ)
    (hr : ∀ j : Fin (n - 1), n ≤ (a : ℕ) + j → (j : ℕ) + 2 + b ≤ n → r j ∈ Set.Ioc 0 1) :
    ∃ ℓ : SimplexFlowLine n, ℓ.startVertex = a ∧ ℓ.endVertex = b ∧
      ∀ j : Fin (n - 1), n ≤ (a : ℕ) + j → (j : ℕ) + 2 + b ≤ n → ℓ.ratio j = r j := by
  -- the line has `tan (π x_k / 2) = ∏_{k ≤ i < n - b - 1} r_i` at its moving coordinates `k`;
  -- these values are positive and, as the factors are at most `1`, increasing in `k`
  set f : ℕ → ℝ := fun i ↦ if h : i < n - 1 then r ⟨i, h⟩ else 1
  have hf (k i : ℕ) (h0 : n ≤ a + k) (hi : i ∈ Finset.Ico k (n - b - 1)) :
      f i ∈ Set.Ioc 0 1 := by
    rw [Finset.mem_Ico] at hi
    simp only [f, show i < n - 1 by omega, ↓reduceDIte]
    exact hr _ (by simp only; omega) (by simp only; omega)
  set T : ℕ → ℝ := fun k ↦ ∏ i ∈ Finset.Ico k (n - b - 1), f i
  have hT (k : ℕ) (h0 : n ≤ a + k) : 0 < T k := prod_pos fun i hi ↦ (hf k i h0 hi).1
  have hTsucc (k : ℕ) (hk : k + 2 + b ≤ n) : T k = f k * T (k + 1) :=
    prod_eq_prod_Ico_succ_bot (by omega) f
  obtain ⟨ℓ, hs, he, htan⟩ := exists_startVertex_eq_endVertex_eq_tan_eq hab.le (fun k ↦ T k)
    (fun k h0 _ ↦ hT k h0) fun k k' hkk' h0 _ ↦
      prod_le_prod_of_subset_of_le_one₀ (Finset.Ico_subset_Ico_left hkk')
        (fun i hi ↦ (hf k i h0 hi).1.le) fun i hi _ ↦ (hf k i h0 hi).2
  -- the ratio at `j` is then the quotient of two consecutive products, that is `r j`
  refine ⟨ℓ, hs, he, fun j h0 h1 ↦ ?_⟩
  rw [ratio_def, htan _ (by simp only; omega) (by simp only; omega),
    htan _ (by simp only; omega) (by simp only; omega)]
  simp only
  rw [hTsucc j h1, mul_div_cancel_right₀ _ (hT (j + 1) (by omega)).ne']
  simp only [f, j.isLt, ↓reduceDIte]

end Ratio

end SimplexFlowLine

end FlowLine

end Floer

end SymplecticGeometry

end
