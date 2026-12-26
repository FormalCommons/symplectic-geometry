/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic
public import TauCeti.Geometry.Manifold.Instances.Sigma
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
import SymplecticGeometry.Topology.VectorBundle.Coordinates
import SymplecticGeometry.Topology.VectorBundle.Frame
import TauCeti.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.CoordChange
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Tangent
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.CoordChange
import SymplecticGeometry.Topology.FiberBundle.Basic
import TauCeti.Topology.VectorBundle.Coordinates
import TauCeti.Topology.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Hom
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Families of linear maps in tangent coordinates

This file reads families of continuous linear maps into the tangent spaces of a manifold `M`,
modelled on `E`, in the tangent coordinates of a chart.

On the overlap of the charts at `x` and `y`, the tangent coordinate changes from `x` to `y` and
from `y` to `x` are mutually inverse (`isInvertible_tangentCoordChange`,
`inverse_tangentCoordChange`), by Tau Ceti's `TauCeti.tangentCoordChange_mul_tangentCoordChange`.

A continuous linear endomorphism `J₀` of `E` gives the constant family `y ↦ J₀` of endomorphisms
of the tangent spaces `T_x M = E`. Read in the tangent coordinates of the chart at a point `x₀`,
this family is `J₀` at each point `x` of the chart's source at which `J₀` commutes with the
tangent coordinate change from the chart at `x` to the chart at `x₀`
(`inTangentCoordinates_const`). The proof writes the reading by Mathlib's
`inTangentCoordinates_eq` as a conjugate of `J₀` by tangent coordinate changes and cancels them.
It follows that of the private lemma `inTangentCoordinates_I_smul_id` of Tau Ceti's
`TauCeti/Geometry/Symplectic/Manifold/AlmostComplex/Basic.lean`, the case of multiplication by
`i` on a complex model space. In the other direction, the endomorphism of `T_x M` whose
reading in the trivialization at `x₀` of the bundle of endomorphisms of the tangent spaces is a
fixed `A` is `A` conjugated by the tangent coordinate changes between the charts at `x` and at
`x₀` (`symmL_hom_trivializationAt_tangentSpace_apply`), by Tau Ceti's
`Bundle.Trivialization.continuousLinearMap_symmL`.

For a family of maps from a model space into the tangent spaces, the coordinates on the source
play no role (`inTangentCoordinates_model_space_source`): in tangent coordinates the family is
its composite with the tangent coordinate changes of `M`
(`inTangentCoordinates_eq_tangentCoordChange_comp`). For the same reason, reading in tangent
coordinates commutes with composing on the right with linear maps between model spaces
(`inTangentCoordinates_clm_comp`) and with taking the coprod of two families
(`inTangentCoordinates_coprod`), at every point. Hence a family that is `Cⁿ` in tangent
coordinates stays so after composing on the right with a `Cⁿ` family of linear maps between model
spaces (`ContMDiffAt.inTangentCoordinates_clm_comp`, a smooth counterpart of Tau Ceti's
`ContinuousAt.inCoordinates_clm_comp`), and two such families give one on the product
(`ContMDiffAt.inTangentCoordinates_clm_coprod`). Near `x₀`, the composite of two
families of maps between tangent spaces is read as the composite of their readings
(`inTangentCoordinates_comp`, from Tau Ceti's `ContinuousLinearMap.inCoordinates_comp`), so it
is `Cⁿ` when both are (`ContMDiffAt.inTangentCoordinates_comp`, which also follows the steps of
Tau Ceti's `ContinuousAt.inCoordinates_clm_comp`). Such a family that is
continuous as a map `X × G → TM` is continuous in tangent coordinates
(`continuousAt_inTangentCoordinates_of_continuous`, from
`Bundle.Trivialization.continuousOn_continuousLinearMapAt_comp`). Conversely, a family that is
continuous in tangent coordinates is continuous as a map `X × G → TM`
(`continuous_of_continuousAt_inTangentCoordinates`, from Mathlib's
`ContinuousAt.clm_apply_of_inCoordinates`). In the same way, a family that is `Cⁿ` in tangent
coordinates along a `Cⁿ` map is `Cⁿ` as a map `X × G → TM`
(`contMDiff_of_contMDiffAt_inTangentCoordinates`, from Mathlib's
`ContMDiffAt.clm_apply_of_inCoordinates`). A fixed map read in one
chart and carried to the tangent spaces along a `Cⁿ` map by the tangent coordinate changes is
`Cⁿ` in tangent coordinates (`contMDiffAt_inTangentCoordinates_tangentCoordChange_comp`).

A family of maps `A x : G → T_(g x) M`, `Cᵐ` in tangent coordinates, composed with the
differential of a `Cⁿ` map `φ : M → V` with `m + 1 ≤ n`, is a `Cᵐ` family of linear maps `G → V`
(`contMDiffAt_mvfderiv_comp_of_inTangentCoordinates`), from Mathlib's `ContMDiffAt.mfderiv`.
In particular, for a chart `ψ` of the maximal atlas, the differential `mvfderiv` of `ψ.extend I`
read in the tangent coordinates of the chart at a point `x₀` is continuous on the overlap of the
two charts (`continuousOn_mvfderiv_extend_comp_tangentCoordChange`).

On a manifold modelled on `E` over a field `𝕜'`, also regarded as a manifold over a subfield
`𝕜`, the differential over `𝕜` can be read through the tangent coordinate changes over `𝕜'`,
which agree with those over `𝕜` by Tau Ceti's
`TauCeti.tangentCoordChange_modelWithCornersSelf_restrictScalars_apply`. So the differential of
a chart `ψ` read in this way is continuous on the overlap
(`continuousOn_mvfderiv_extend_comp_tangentCoordChange_restrictScalars`), and so is the image of
a continuous vector field under the differential of a `C¹` map `g : F → M`, read in the
coordinates of a chart (`continuousAt_tangentCoordChange_mfderiv_apply`), since the differential
of the chart at `z` is the tangent coordinate change to `z` (Mathlib's
`mfderiv_chartAt_eq_tangentCoordChange`).

The differential of a `Cⁿ` map `f` from an open subset of a normed space into `M`, read in any
trivialization `Φ₀` in the atlas of the tangent bundle rather than only in the one at a fixed
point, is `Cᵐ` for `m + 1 ≤ n` on the points that `f` sends to the base set of `Φ₀`
(`ContMDiffOn.contDiffOn_continuousLinearMapAt_comp_mfderiv`). Its proof adapts that of Tau
Ceti's `ContMDiffAt.mfderiv_inTangentCoordinates`, which it applies near each point `y₁`, and
then changes trivialization from the one at `f y₁` to `Φ₀`. For a map `f` from an open subset of
a product `G × E'`, the same holds for its differential along the second factor, the
differential of `y ↦ f (x, y)`
(`ContMDiffOn.contDiffAt_continuousLinearMapAt_comp_mfderiv_prodMk_right`), since that is the
differential of `f` composed with the inclusion of `E'`
(`MDifferentiableAt.mfderiv_comp_prodMk_right`).

The same holds for a section along a map out of a disjoint union, read along a map from a
finite-dimensional normed space. Let `s z : T_z D →L T_{u z} M` be a section along a map
`u : (Σ i, D i) → M` whose map of total spaces on each component `TD i → TM` is `Cᵐ`, and let
`f` be a `Cⁿ` map from an open subset of a finite-dimensional normed space into `Σ i, D i`. Then
`w ↦ Φ₀ (u (f w)) ∘ s (f w) ∘ df_w` is `Cᵐ` on the points that `u ∘ f` sends to the base set of
`Φ₀` (`ContMDiffOn.contDiffOn_continuousLinearMapAt_comp_section_comp_mfderiv`). Its proof
applies `TauCeti.contMDiffOn_comp_mfderiv_into_sigma`
(`SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma`) to `f`, restricts the resulting map of
total spaces to constant vector fields, reads it in `Φ₀`, and concludes by Mathlib's
`contDiffOn_clm_apply`.

For a tangent field along a map `f : S → M`, continuous at `x`, the coordinate reading
(`TauCeti.Manifold.sectionCoord`) in the charts at `x` and `f x` agrees near the chart image of
`x` with the reading in the charts at `b` and `f b`, carried across by the transition of the
source charts and the derivative of the transition of the target charts
(`ContinuousAt.sectionCoord_comp_extChartAt_symm_eventuallyEq_coordChange`). This is the analogue
for tangent fields of Tau Ceti's `ContinuousAt.writtenInExtChartAt_eventuallyEq_coordChange`, and
follows from Tau Ceti's `TauCeti.Manifold.sectionCoord_eventuallyEq_coordChange`. Its proof is a
step of that of Tau Ceti's
`TauCeti.normalizedCauchyRiemannLinearization_writtenInExtChartAt_eq_tangentCoordChange_comp`,
made a lemma of its own.

For fixed base points, reading maps between tangent spaces in the canonical trivializations is
the continuous linear map `ContinuousLinearMap.inCoordinatesL` of
`SymplecticGeometry.Topology.VectorBundle.Coordinates`. Its domain is typed by the tangent spaces,
which carry no norm, so it does not compose with families valued in the normed space
`E →L[𝕜] E'`. `inTangentCoordinatesL` is the same map typed on the model spaces
(`inTangentCoordinatesL_eq_inCoordinates`), with its value at each vector
(`inTangentCoordinatesL_apply`). Applied to the members of a family, it gives
Mathlib's `inTangentCoordinates` (`inTangentCoordinatesL_eq_inTangentCoordinates`).

Mathlib's `ContinuousLinearMap.inCoordinates` of a map from a tangent space to the fibre of any
vector bundle, read on the source at its own base point, is the map followed only by the
trivialization on the target (`ContinuousLinearMap.inCoordinates_tangentSpace_source_self`), by
Tau Ceti's `TauCeti.Manifold.symmL_trivializationAt_self`. Its case of a tangent bundle as target
gives the same for `inTangentCoordinatesL` (`inTangentCoordinatesL_self_apply`). Tau Ceti's
`TauCeti.Manifold.inCoordinates_tangentSpace_self` treats maps between tangent spaces read at
their own base points on both sides, where the map is unchanged.
-/

public section

namespace SymplecticGeometry

open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H M : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

/-- On the overlap of the charts at `x` and `y`, the tangent coordinate change from `x` to `y` is
invertible. -/
theorem isInvertible_tangentCoordChange {x y z : M} (hx : z ∈ (extChartAt I x).source)
    (hy : z ∈ (extChartAt I y).source) : (tangentCoordChange I x y z).IsInvertible := by
  refine .of_inverse (g := tangentCoordChange I y x z) ?_ ?_ <;>
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.one_def]
  exacts [TauCeti.tangentCoordChange_mul_tangentCoordChange hy hx,
    TauCeti.tangentCoordChange_mul_tangentCoordChange hx hy]

/-- On the overlap of the charts at `x` and `y`, the inverse of the tangent coordinate change from
`x` to `y` is the tangent coordinate change from `y` to `x`. -/
theorem inverse_tangentCoordChange {x y z : M} (hx : z ∈ (extChartAt I x).source)
    (hy : z ∈ (extChartAt I y).source) :
    (tangentCoordChange I x y z).inverse = tangentCoordChange I y x z := by
  refine ContinuousLinearMap.inverse_eq ?_ ?_ <;>
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.one_def]
  exacts [TauCeti.tangentCoordChange_mul_tangentCoordChange hy hx,
    TauCeti.tangentCoordChange_mul_tangentCoordChange hx hy]

/-- Let `x` be in the source of the chart at `x₀`. If a continuous linear endomorphism `J₀` of the
model space commutes with the tangent coordinate change at `x` from the chart at `x` to the chart
at `x₀`, then the constant family `y ↦ J₀` of endomorphisms of the tangent spaces, read in the
tangent coordinates of the chart at `x₀`, is `J₀` at `x`. -/
theorem inTangentCoordinates_const (J₀ : E →L[𝕜] E) {x₀ x : M} (hx : x ∈ (chartAt H x₀).source)
    (h : ∀ v : E, tangentCoordChange I x x₀ x (J₀ v) = J₀ (tangentCoordChange I x x₀ x v)) :
    inTangentCoordinates I I id id
        (fun x : M ↦ (J₀ : TangentSpace I x →L[𝕜] TangentSpace I x)) x₀ x = J₀ := by
  refine (inTangentCoordinates_eq (I := I) (I' := I) id id _ hx hx).trans
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply]
  exact (h _).trans
    (congrArg J₀ (TauCeti.tangentCoordChange_tangentCoordChange (by simp [hx]) (by simp) _))

/-- Let `x` be in the source of the chart at `x₀`. The endomorphism of `T_x M` whose reading in
the trivialization at `x₀` of the bundle of endomorphisms of the tangent spaces is `A` is `A`
conjugated by the tangent coordinate changes between the charts at `x` and at `x₀`. -/
theorem symmL_hom_trivializationAt_tangentSpace_apply (A : E →L[𝕜] E) {x₀ x : M}
    (hx : x ∈ (chartAt H x₀).source) (v : TangentSpace I x) :
    (trivializationAt (E →L[𝕜] E) (fun x ↦ TangentSpace I x →L[𝕜] TangentSpace I x) x₀).symmL 𝕜
        x A v = tangentCoordChange I x₀ x x (A (tangentCoordChange I x x₀ x v)) := by
  simp only [hom_trivializationAt]
  rw [Bundle.Trivialization.continuousLinearMap_symmL,
    TangentBundle.symmL_trivializationAt_eq_core hx,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx]
  -- `tangentCoordChange` is the coordinate change of `tangentBundleCore`, and `TangentSpace I x`
  -- is `E`, by definition; the composite is then applied to `v` by definition.
  rfl

/-- Read in the tangent coordinates at `x₀`, a family of maps `ϕ x` from a model space `G` into
the tangent spaces `T_(g x) M` is, at each `x` with `g x` in the source of the chart at `g x₀`,
the map `ϕ x` followed by the tangent coordinate change from the chart at `g x` to the chart at
`g x₀`. The coordinates on the model space `G` play no role. -/
theorem inTangentCoordinates_eq_tangentCoordChange_comp {G X : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {f : X → G} {g : X → M} (ϕ : ∀ x, G →L[𝕜] TangentSpace I (g x))
    {x₀ x : X} (hx : g x ∈ (chartAt H (g x₀)).source) :
    inTangentCoordinates 𝓘(𝕜, G) I f g ϕ x₀ x =
      tangentCoordChange I (g x) (g x₀) (g x) ∘L ϕ x := by
  rw [inTangentCoordinates_eq f g ϕ (by simp) hx, tangentBundleCore_coordChange_model_space]
  -- The identity on the right is that of `TangentSpace 𝓘(𝕜, G) (f x)`, which is `G` only up to
  -- unfolding, so `ContinuousLinearMap.comp_id` does not rewrite it.
  rfl

/-- Read in tangent coordinates, a family of maps `ϕ x` from a model space `G` into the tangent
spaces `T_(g x) M` does not depend on the map `f : X → G` along which the source is read: the
tangent bundle of a model space is trivialized by the identity. -/
theorem inTangentCoordinates_model_space_source {G X : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (f f' : X → G) (g : X → M) (ϕ : ∀ x, G →L[𝕜] TangentSpace I (g x))
    (x₀ : X) :
    inTangentCoordinates 𝓘(𝕜, G) I f g ϕ x₀ = inTangentCoordinates 𝓘(𝕜, G) I f' g ϕ x₀ := by
  ext1 x
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    TangentBundle.symmL_model_space]
  -- Both sides compose with the identity of `TangentSpace 𝓘(𝕜, G)` at `f x` and at `f' x`,
  -- which are both `G` only up to unfolding.
  rfl

/-- Read in tangent coordinates, the composite of a family of maps `A x` from a model space `G`
into the tangent spaces `T_(g x) M` with a family of linear maps `U x : G' → G` is the reading of
`A` composed with `U`. -/
theorem inTangentCoordinates_clm_comp {G G' X : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup G'] [NormedSpace 𝕜 G'] (f : X → G) (f' : X → G') (g : X → M)
    (A : ∀ x, G →L[𝕜] TangentSpace I (g x)) (U : X → G' →L[𝕜] G) (x₀ : X) :
    inTangentCoordinates 𝓘(𝕜, G') I f' g (fun x ↦ A x ∘L U x) x₀ =
      fun x ↦ inTangentCoordinates 𝓘(𝕜, G) I f g A x₀ x ∘L U x := by
  ext1 x
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    TangentBundle.symmL_model_space]
  -- The identities of `TangentSpace 𝓘(𝕜, G')` at `f' x` and of `TangentSpace 𝓘(𝕜, G)` at `f x`
  -- are those of `G'` and `G` only up to unfolding.
  rfl

/-- Read in tangent coordinates, the coprod of two families of maps `A x : G₁ → T_(g x) M` and
`B x : G₂ → T_(g x) M` from model spaces is the coprod of their readings. -/
theorem inTangentCoordinates_coprod {G₁ G₂ X : Type*} [NormedAddCommGroup G₁] [NormedSpace 𝕜 G₁]
    [NormedAddCommGroup G₂] [NormedSpace 𝕜 G₂] (f₁ : X → G₁) (f₂ : X → G₂) (f : X → G₁ × G₂)
    (g : X → M) (A : ∀ x, G₁ →L[𝕜] TangentSpace I (g x)) (B : ∀ x, G₂ →L[𝕜] TangentSpace I (g x))
    (x₀ : X) :
    inTangentCoordinates 𝓘(𝕜, G₁ × G₂) I f g (fun x ↦ (A x).coprod (B x)) x₀ =
      fun x ↦ (inTangentCoordinates 𝓘(𝕜, G₁) I f₁ g A x₀ x).coprod
        (inTangentCoordinates 𝓘(𝕜, G₂) I f₂ g B x₀ x) := by
  ext1 x
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    TangentBundle.symmL_model_space]
  exact ContinuousLinearMap.comp_coprod _ _ _

/-- Let `A x : G → T_(g x) M` be a family of maps along a map `g : X → M`, and `U x : G' → G` a
family of linear maps between model spaces. If `A` read in tangent coordinates and `U` are both
`Cⁿ` at `x₀`, then so is `x ↦ A x ∘ U x` read in tangent coordinates. This is a smooth
counterpart of Tau Ceti's `ContinuousAt.inCoordinates_clm_comp`. -/
theorem _root_.ContMDiffAt.inTangentCoordinates_clm_comp {n : WithTop ℕ∞}
    {G G' X EX HX : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup G']
    [NormedSpace 𝕜 G'] [NormedAddCommGroup EX] [NormedSpace 𝕜 EX] [TopologicalSpace HX]
    {IX : ModelWithCorners 𝕜 EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    {f : X → G} {f' : X → G'} {g : X → M} {A : ∀ x, G →L[𝕜] TangentSpace I (g x)}
    {U : X → G' →L[𝕜] G} {x₀ : X}
    (hA : ContMDiffAt IX 𝓘(𝕜, G →L[𝕜] E) n (inTangentCoordinates 𝓘(𝕜, G) I f g A x₀) x₀)
    (hU : ContMDiffAt IX 𝓘(𝕜, G' →L[𝕜] G) n U x₀) :
    ContMDiffAt IX 𝓘(𝕜, G' →L[𝕜] E) n
      (inTangentCoordinates 𝓘(𝕜, G') I f' g (fun x ↦ A x ∘L U x) x₀) x₀ := by
  rw [SymplecticGeometry.inTangentCoordinates_clm_comp I f f' g A U x₀]
  exact hA.clm_comp hU

/-- Let `A x : G₁ → T_(g x) M` and `B x : G₂ → T_(g x) M` be families of maps along a map
`g : X → M`. If both are `Cⁿ` at `x₀` when read in tangent coordinates, then so is the family
`x ↦ (A x).coprod (B x)` of maps `G₁ × G₂ → T_(g x) M`. -/
theorem _root_.ContMDiffAt.inTangentCoordinates_clm_coprod {n : WithTop ℕ∞}
    {G₁ G₂ X EX HX : Type*} [NormedAddCommGroup G₁] [NormedSpace 𝕜 G₁] [NormedAddCommGroup G₂]
    [NormedSpace 𝕜 G₂] [NormedAddCommGroup EX] [NormedSpace 𝕜 EX] [TopologicalSpace HX]
    {IX : ModelWithCorners 𝕜 EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    {f₁ : X → G₁} {f₂ : X → G₂} {f : X → G₁ × G₂} {g : X → M}
    {A : ∀ x, G₁ →L[𝕜] TangentSpace I (g x)} {B : ∀ x, G₂ →L[𝕜] TangentSpace I (g x)} {x₀ : X}
    (hA : ContMDiffAt IX 𝓘(𝕜, G₁ →L[𝕜] E) n (inTangentCoordinates 𝓘(𝕜, G₁) I f₁ g A x₀) x₀)
    (hB : ContMDiffAt IX 𝓘(𝕜, G₂ →L[𝕜] E) n (inTangentCoordinates 𝓘(𝕜, G₂) I f₂ g B x₀) x₀) :
    ContMDiffAt IX 𝓘(𝕜, G₁ × G₂ →L[𝕜] E) n
      (inTangentCoordinates 𝓘(𝕜, G₁ × G₂) I f g (fun x ↦ (A x).coprod (B x)) x₀) x₀ := by
  rw [inTangentCoordinates_coprod I f₁ f₂ f g A B x₀]
  exact hA.clm_coprod hB

/-- Read in tangent coordinates at `x₀`, the composite of families of maps
`A x : T_(f x) M → T_(g x) M'` and `Φ x : T_(g x) M' → T_(h x) M''` is, at each `x` with `g x`
in the source of the chart at `g x₀`, the reading of `Φ` composed with that of `A`. -/
theorem inTangentCoordinates_comp {E' H' M' E'' H'' M'' X : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H') [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 1 M'] [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    [TopologicalSpace H''] (I'' : ModelWithCorners 𝕜 E'' H'') [TopologicalSpace M'']
    [ChartedSpace H'' M''] [IsManifold I'' 1 M''] (f : X → M) (g : X → M') (h : X → M'')
    (Φ : ∀ x, TangentSpace I' (g x) →L[𝕜] TangentSpace I'' (h x))
    (A : ∀ x, TangentSpace I (f x) →L[𝕜] TangentSpace I' (g x)) {x₀ x : X}
    (hx : g x ∈ (chartAt H' (g x₀)).source) :
    inTangentCoordinates I I'' f h (fun x ↦ Φ x ∘L A x) x₀ x =
      inTangentCoordinates I' I'' g h Φ x₀ x ∘L inTangentCoordinates I I' f g A x₀ x := by
  simp only [inTangentCoordinates]
  exact ContinuousLinearMap.inCoordinates_comp (Φ x) (A x) (by simpa using hx)

/-- Let `A x : T_(f x) M → T_(g x) M'` and `Φ x : T_(g x) M' → T_(h x) M''` be families of maps,
along a map `g : X → M'` continuous at `x₀`. If `Φ` and `A` read in tangent coordinates are `Cⁿ`
at `x₀`, then so is `x ↦ Φ x ∘ A x` read in tangent coordinates. -/
theorem _root_.ContMDiffAt.inTangentCoordinates_comp {n : WithTop ℕ∞}
    {E' H' M' E'' H'' M'' X EX HX : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 1 M'] [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''} [TopologicalSpace M'']
    [ChartedSpace H'' M''] [IsManifold I'' 1 M''] [NormedAddCommGroup EX] [NormedSpace 𝕜 EX]
    [TopologicalSpace HX] {IX : ModelWithCorners 𝕜 EX HX} [TopologicalSpace X]
    [ChartedSpace HX X] {f : X → M} {g : X → M'} {h : X → M''}
    {Φ : ∀ x, TangentSpace I' (g x) →L[𝕜] TangentSpace I'' (h x)}
    {A : ∀ x, TangentSpace I (f x) →L[𝕜] TangentSpace I' (g x)} {x₀ : X}
    (hg : ContinuousAt g x₀)
    (hΦ : ContMDiffAt IX 𝓘(𝕜, E' →L[𝕜] E'') n (inTangentCoordinates I' I'' g h Φ x₀) x₀)
    (hA : ContMDiffAt IX 𝓘(𝕜, E →L[𝕜] E') n (inTangentCoordinates I I' f g A x₀) x₀) :
    ContMDiffAt IX 𝓘(𝕜, E →L[𝕜] E'') n
      (inTangentCoordinates I I'' f h (fun x ↦ Φ x ∘L A x) x₀) x₀ := by
  refine (hΦ.clm_comp hA).congr_of_eventuallyEq ?_
  filter_upwards [hg.preimage_mem_nhds
    ((chartAt H' (g x₀)).open_source.mem_nhds (mem_chart_source H' (g x₀)))] with x hx
  exact SymplecticGeometry.inTangentCoordinates_comp I I' I'' f g h Φ A hx

/-- A family of maps `ϕ x` from a finite-dimensional normed space `G` into the tangent spaces
`T_(g x) M`, continuous as a map `X × G → TM`, is continuous at `x₀` when read in the tangent
coordinates at `x₀`. -/
theorem continuousAt_inTangentCoordinates_of_continuous [CompleteSpace 𝕜] {G X : Type*}
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G] [TopologicalSpace X]
    {f : X → G} {g : X → M} {ϕ : ∀ x, G →L[𝕜] TangentSpace I (g x)}
    (hϕ : Continuous fun q : X × G ↦ (⟨g q.1, ϕ q.1 q.2⟩ : TangentBundle I M)) (x₀ : X) :
    ContinuousAt (inTangentCoordinates 𝓘(𝕜, G) I f g ϕ x₀) x₀ := by
  have hg : Continuous g :=
    (FiberBundle.continuous_proj E _).comp (hϕ.curry_left (y := 0))
  let e := trivializationAt E (TangentSpace I) (g x₀)
  have hΩ : g ⁻¹' e.baseSet ∈ 𝓝 x₀ :=
    hg.continuousAt.eventually_mem_baseSet_trivializationAt E (TangentSpace I)
  refine ((Bundle.Trivialization.continuousOn_continuousLinearMapAt_comp hϕ e).continuousAt
    hΩ).congr_of_eventuallyEq ?_
  filter_upwards [hΩ] with x hx
  have hx' : g x ∈ (chartAt H (g x₀)).source := by simpa [e] using hx
  rw [inTangentCoordinates_eq_tangentCoordChange_comp I ϕ hx',
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx']
  -- Mathlib's `tangentCoordChange` is an abbreviation for this coordinate change of
  -- `tangentBundleCore I M`, with no lemma that states it.
  rfl

/-- Conversely, a family of maps `ϕ x` from a normed space `G` into the tangent spaces
`T_(g x) M`, along a continuous map `g`, that is continuous at each `x₀` when read in the tangent
coordinates at `x₀`, is continuous as a map `X × G → TM`. By
`inTangentCoordinates_model_space_source`, the map `f` along which the source is read plays no
role. -/
theorem continuous_of_continuousAt_inTangentCoordinates {G X : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] [TopologicalSpace X] {f : X → G} {g : X → M}
    {ϕ : ∀ x, G →L[𝕜] TangentSpace I (g x)} (hg : Continuous g)
    (hϕ : ∀ x₀, ContinuousAt (inTangentCoordinates 𝓘(𝕜, G) I f g ϕ x₀) x₀) :
    Continuous fun q : X × G ↦ (⟨g q.1, ϕ q.1 q.2⟩ : TangentBundle I M) :=
  continuous_iff_continuousAt.2 fun q₀ ↦
    ContinuousAt.clm_apply_of_inCoordinates (F₁ := G) (F₂ := E) (E₁ := TangentSpace 𝓘(𝕜, G))
      (E₂ := TangentSpace I) (b₁ := fun _ : X × G ↦ (0 : G)) (b₂ := fun q : X × G ↦ g q.1)
      (v := fun q : X × G ↦ q.2)
      ((inTangentCoordinates_model_space_source I f 0 g ϕ q₀.1 ▸ hϕ q₀.1).comp continuousAt_fst)
      ((FiberBundle.continuousAt_totalSpace G _).2
        ⟨continuousAt_const, by simpa using continuousAt_snd⟩)
      (hg.comp continuous_fst).continuousAt

/-- The smooth analogue of `continuous_of_continuousAt_inTangentCoordinates`: a family of maps
`ϕ x` from a normed space `G` into the tangent spaces `T_(g x) M`, along a `Cⁿ` map `g`, that is
`Cⁿ` at each `x₀` when read in the tangent coordinates at `x₀`, is `Cⁿ` as a map `X × G → TM`. -/
theorem contMDiff_of_contMDiffAt_inTangentCoordinates {n : WithTop ℕ∞} [IsManifold I (n + 1) M]
    {G X EX HX : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup EX]
    [NormedSpace 𝕜 EX] [TopologicalSpace HX] {IX : ModelWithCorners 𝕜 EX HX}
    [TopologicalSpace X] [ChartedSpace HX X] {f : X → G} {g : X → M}
    {ϕ : ∀ x, G →L[𝕜] TangentSpace I (g x)} (hg : ContMDiff IX I n g)
    (hϕ : ∀ x₀, ContMDiffAt IX 𝓘(𝕜, G →L[𝕜] E) n
      (inTangentCoordinates 𝓘(𝕜, G) I f g ϕ x₀) x₀) :
    ContMDiff (IX.prod 𝓘(𝕜, G)) I.tangent n
      fun q : X × G ↦ (⟨g q.1, ϕ q.1 q.2⟩ : TangentBundle I M) := by
  intro q₀
  have hv : ContMDiffAt (IX.prod 𝓘(𝕜, G)) 𝓘(𝕜, G).tangent n
      (fun q : X × G ↦ (⟨(0 : G), q.2⟩ : TangentBundle 𝓘(𝕜, G) G)) q₀ :=
    Bundle.contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_const, by simpa using contMDiffAt_snd⟩
  exact ContMDiffAt.clm_apply_of_inCoordinates (F₁ := G) (F₂ := E)
    (E₁ := TangentSpace 𝓘(𝕜, G)) (E₂ := TangentSpace I) (b₁ := fun _ : X × G ↦ (0 : G))
    (b₂ := fun q : X × G ↦ g q.1) (v := fun q : X × G ↦ q.2)
    ((inTangentCoordinates_model_space_source I f 0 g ϕ q₀.1 ▸ hϕ q₀.1).comp q₀ contMDiffAt_fst)
    hv (hg.comp contMDiff_fst).contMDiffAt

/-- Carry a fixed map `C : G → E`, read in the chart at `ι x₀`, to the tangent spaces along `ι`:
`y ↦ tangentCoordChange I (ι x₀) (ι y) (ι y) ∘ C`. If `ι` is `Cⁿ` at `y₁` and `ι y₁` lies in the
source of the chart at `ι x₀`, this family is `Cⁿ` at `y₁` in tangent coordinates. -/
theorem contMDiffAt_inTangentCoordinates_tangentCoordChange_comp {n : WithTop ℕ∞}
    [IsManifold I (n + 1) M] {G X EX HX : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup EX] [NormedSpace 𝕜 EX] [TopologicalSpace HX]
    {IX : ModelWithCorners 𝕜 EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    {f : X → G} {ι : X → M} {x₀ y₁ : X} (hι : ContMDiffAt IX I n ι y₁)
    (hy₁ : ι y₁ ∈ (chartAt H (ι x₀)).source) (C : G →L[𝕜] E) :
    ContMDiffAt IX 𝓘(𝕜, G →L[𝕜] E) n (inTangentCoordinates 𝓘(𝕜, G) I f ι
      (fun y ↦ (tangentCoordChange I (ι x₀) (ι y) (ι y) ∘L C : G →L[𝕜] E)) y₁) y₁ := by
  have hO : (chartAt H (ι x₀)).source ∩ (chartAt H (ι y₁)).source ∈ 𝓝 (ι y₁) :=
    ((chartAt H (ι x₀)).open_source.inter (chartAt H (ι y₁)).open_source).mem_nhds
      ⟨hy₁, mem_chart_source H (ι y₁)⟩
  -- Near `y₁`, the family read at `y₁` is the coordinate change from `ι x₀` to `ι y₁`, after `C`.
  have : (tangentBundleCore I M).IsContMDiff I n := tangentBundleCore.isContMDiff
  have hcc := (((tangentBundleCore I M).contMDiffOn_coordChange I (achart H (ι x₀))
    (achart H (ι y₁))).contMDiffAt hO).comp y₁ hι
  refine (hcc.clm_comp (contMDiffAt_const (c := C))).congr_of_eventuallyEq ?_
  filter_upwards [hι.continuousAt.preimage_mem_nhds hO] with y hy
  refine (inTangentCoordinates_eq_tangentCoordChange_comp I (f := f)
    (fun y ↦ (tangentCoordChange I (ι x₀) (ι y) (ι y) ∘L C : G →L[𝕜] E)) hy.2).trans ?_
  ext v
  exact tangentCoordChange_comp (w := ι x₀) (x := ι y) (y := ι y₁)
    ⟨⟨by rw [extChartAt_source]; exact hy.1, mem_extChartAt_source (ι y)⟩,
      by rw [extChartAt_source]; exact hy.2⟩

/-- Let `A x : G → T_(g x) M` be a family of maps along a map `g : X → M`, `Cᵐ` at `x₀` when
read in tangent coordinates, and `φ : M → V` a map `Cⁿ` at `g x₀`, with `m + 1 ≤ n`. Then the
composition `x ↦ dφ (g x) ∘ A x`, a family of linear maps `G → V`, is `Cᵐ` at `x₀`. -/
theorem contMDiffAt_mvfderiv_comp_of_inTangentCoordinates {m n : WithTop ℕ∞}
    {G V X EX HX : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [NormedAddCommGroup EX] [NormedSpace 𝕜 EX] [TopologicalSpace HX]
    {IX : ModelWithCorners 𝕜 EX HX} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX 1 X]
    {φ : M → V} {g : X → M} {f : X → G} {A : ∀ x, G →L[𝕜] TangentSpace I (g x)} {x₀ : X}
    (hφ : ContMDiffAt I 𝓘(𝕜, V) n φ (g x₀)) (hg : ContMDiffAt IX I m g x₀)
    (hA : ContMDiffAt IX 𝓘(𝕜, G →L[𝕜] E) m (inTangentCoordinates 𝓘(𝕜, G) I f g A x₀) x₀)
    (hmn : m + 1 ≤ n) :
    ContMDiffAt IX 𝓘(𝕜, G →L[𝕜] V) m (fun x ↦ (mvfderiv I φ (g x)).comp (A x)) x₀ := by
  have hdφ := ContMDiffAt.mfderiv (I' := 𝓘(𝕜, V)) (fun _ ↦ φ) g
    (hφ.comp (x₀, g x₀) contMDiffAt_snd) hg hmn
  refine (hdφ.clm_comp hA).congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ x in 𝓝 x₀, g x ∈ (chartAt H (g x₀)).source :=
    hg.continuousAt.preimage_mem_nhds
      ((chartAt H (g x₀)).open_source.mem_nhds (mem_chart_source H (g x₀)))
  filter_upwards [hnear] with x hx
  have e1 := inTangentCoordinates_eq_tangentCoordChange_comp I (f := f) A hx
  have e2 := inTangentCoordinates_eq (I := I) (I' := 𝓘(𝕜, V)) g (fun x ↦ φ (g x))
    (fun x ↦ mfderiv I 𝓘(𝕜, V) φ (g x)) hx (by simp)
  ext v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e1, e2]
  simp only [ContinuousLinearMap.comp_apply, tangentBundleCore_coordChange_model_space]
  -- `d% φ` is `mfderiv φ` read in `V`, and the two coordinate changes cancel.
  exact (congrArg (fun w : E ↦ mfderiv I 𝓘(𝕜, V) φ (g x) w)
    (TauCeti.tangentCoordChange_tangentCoordChange (by simp) (by simpa using hx)
      (show E from A x v))).symm

/-- Let `ψ` be a chart of the maximal `C¹` atlas of `M` and `x₀` a point of `M`. On the overlap of
the source of `ψ` with that of the chart at `x₀`, the differential `mvfderiv I (ψ.extend I) p` of
the extended chart at `p`, read in the tangent coordinates of the chart at `x₀` (that is,
precomposed with the tangent coordinate change from the chart at `x₀` to the chart at `p`),
depends continuously on `p`. -/
theorem continuousOn_mvfderiv_extend_comp_tangentCoordChange
    {ψ : OpenPartialHomeomorph M H} (hψ : ψ ∈ IsManifold.maximalAtlas I 1 M) (x₀ : M) :
    ContinuousOn (fun p ↦ mvfderiv I (ψ.extend I) p ∘L tangentCoordChange I x₀ p p)
      (ψ.source ∩ (extChartAt I x₀).source) := by
  intro p hp
  have : IsManifold I (0 + 1) M := by rwa [zero_add]
  have hA := contMDiffAt_inTangentCoordinates_tangentCoordChange_comp (n := 0) I (G := E)
    (f := fun _ ↦ 0) (ι := id) (x₀ := x₀) contMDiffAt_id (by simpa using hp.2) (.id 𝕜 E)
  exact (contMDiffAt_mvfderiv_comp_of_inTangentCoordinates I (m := 0) (n := 1)
    (ψ.contMDiffAt_extend hψ hp.1) contMDiffAt_id hA (by simp)).continuousAt.continuousWithinAt

section TrivializationAtlas

open _root_.Bundle

variable {I} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {m n : WithTop ℕ∞}
  [IsManifold I (m + 1) M]

/-- Let `f` be a `Cⁿ` map from an open subset `s` of a normed space `E'` into a manifold `M`, and
`m + 1 ≤ n`. Read in a trivialization `Φ₀` in the atlas of the tangent bundle of `M`, the
differential of `f`, `y ↦ Φ₀ (f y) ∘ df_y : E' →L E`, is `C^m` on the points of `s` that `f`
sends to the base set of `Φ₀`. -/
theorem _root_.ContMDiffOn.contDiffOn_continuousLinearMapAt_comp_mfderiv {f : E' → M} {s : Set E'}
    (hf : ContMDiffOn 𝓘(𝕜, E') I n f s) (hmn : m + 1 ≤ n) (hs : IsOpen s)
    (Φ₀ : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas Φ₀] :
    ContDiffOn 𝕜 m (fun y ↦ (Φ₀.continuousLinearMapAt 𝕜 (f y) ∘L mfderiv 𝓘(𝕜, E') I f y :
        E' →L[𝕜] E)) (s ∩ f ⁻¹' Φ₀.baseSet) := by
  let := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := m)
  rintro y₁ ⟨hy₁s, hy₁⟩
  set Φ₁ := trivializationAt E (TangentSpace I) (f y₁)
  have hf₁ : ContMDiffAt 𝓘(𝕜, E') I n f y₁ := hf.contMDiffAt (hs.mem_nhds hy₁s)
  have he₁ : f y₁ ∈ Φ₁.baseSet := mem_baseSet_trivializationAt _ _ _
  -- The differential read in the trivialization at `f y₁`, and the change to the one at `x₀`.
  have hA := hf₁.mfderiv_inTangentCoordinates (x₀ := y₁) hmn (mem_chart_source _ _)
    (mem_chart_source _ _)
  have hC := (hf₁.of_le (le_self_add.trans hmn)).coordChangeL he₁ hy₁
  have heq : (fun y ↦ (Φ₀.continuousLinearMapAt 𝕜 (f y)
      ∘L mfderiv 𝓘(𝕜, E') I f y : E' →L[𝕜] E)) =ᶠ[nhds y₁]
      fun y ↦ (Φ₁.coordChangeL 𝕜 Φ₀ (f y) : E →L[𝕜] E) ∘L
        inTangentCoordinates 𝓘(𝕜, E') I id f (mfderiv 𝓘(𝕜, E') I f) y₁ y := by
    filter_upwards [hf₁.continuousAt.preimage_mem_nhds (Φ₁.open_baseSet.mem_nhds he₁),
      hf₁.continuousAt.preimage_mem_nhds (Φ₀.open_baseSet.mem_nhds hy₁)] with y hy₁' hy₀'
    ext v
    simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      TangentBundle.symmL_model_space, ContinuousLinearMap.comp_apply]
    -- The goal reads the fibres as `TangentSpace I (f y)`, so the two sides are matched with
    -- the lemmas' statements up to unfolding, by `Eq.trans` rather than by rewriting.
    exact ((Φ₀.continuousLinearMapAt_apply_of_mem 𝕜 hy₀' _).trans
      (Φ₁.coordChangeL_apply_snd 𝕜 Φ₀ (p := ⟨_, _⟩) hy₁' hy₀').symm).trans
      (congrArg _ (Φ₁.continuousLinearMapAt_apply_of_mem 𝕜 hy₁' _).symm)
  exact ((contMDiffAt_iff_contDiffAt.1 (hC.clm_comp hA)).congr_of_eventuallyEq
    heq).contDiffWithinAt

/-- Let `f` be a `Cⁿ` map from an open subset `s` of a product `G × E'` of normed spaces into a
manifold `M`, and `m + 1 ≤ n`. Read in a trivialization `Φ₀` in the atlas of the tangent bundle of
`M`, the differential of `f` along the second factor,
`p ↦ Φ₀ (f p) ∘ d (f (p.1, ·))_{p.2} : E' →L E`, is `C^m` at each point of `s` that `f` sends to
the base set of `Φ₀`. -/
theorem _root_.ContMDiffOn.contDiffAt_continuousLinearMapAt_comp_mfderiv_prodMk_right
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] {f : G × E' → M} {s : Set (G × E')}
    (hf : ContMDiffOn (𝓘(𝕜, G).prod 𝓘(𝕜, E')) I n f s) (hmn : m + 1 ≤ n) (hs : IsOpen s)
    (Φ₀ : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas Φ₀]
    {p₀ : G × E'} (hp₀ : p₀ ∈ s) (hb : f p₀ ∈ Φ₀.baseSet) :
    ContDiffAt 𝕜 m (fun p : G × E' ↦ (Φ₀.continuousLinearMapAt 𝕜 (f p) ∘L
      mfderiv 𝓘(𝕜, E') I (fun y ↦ f (p.1, y)) p.2 : E' →L[𝕜] E)) p₀ := by
  have hbase : ∀ᶠ p in 𝓝 p₀, f p ∈ Φ₀.baseSet :=
    (hf.contMDiffAt (hs.mem_nhds hp₀)).continuousAt.eventually (Φ₀.open_baseSet.mem_nhds hb)
  have h := (contMDiffOn_prod_modelWithCornersSelf_iff.1 hf
    ).contDiffOn_continuousLinearMapAt_comp_mfderiv hmn hs Φ₀
  refine ((h.contDiffAt (Filter.inter_mem (hs.mem_nhds hp₀) hbase)).clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inr 𝕜 G E'))).congr_of_eventuallyEq ?_
  filter_upwards [hs.mem_nhds hp₀] with ⟨x, y⟩ hp
  -- the differential of `f (x, ·)` is that of `f` along the second factor
  have hd : MDifferentiableAt (𝓘(𝕜, G).prod 𝓘(𝕜, E')) I f (x, y) :=
    (hf.contMDiffAt (hs.mem_nhds hp)).mdifferentiableAt
      (ne_of_gt (lt_of_lt_of_le (by simp) hmn))
  rw [hd.mfderiv_comp_prodMk_right, mfderiv_prod_modelWithCornersSelf_source]
  exact (ContinuousLinearMap.comp_assoc _ _ _).symm


/-- Let `D : κ → Type*` be a family of manifolds, `u : (Σ i, D i) → M` a map, and
`s z : T_z D →L[𝕜] T_{u z} M` a section along `u` whose map of total spaces on each component,
`v ↦ (u ⟨i, v.proj⟩, s ⟨i, v.proj⟩ v.snd)` from `TD i` to `TM`, is `C^m` (as in
`SymplecticGeometry.StableMap.IsRegularAt`). Let `f` be a map from a finite-dimensional normed
space `E'` to `Σ i, D i` that is `Cⁿ` on an open set `U`, with `m + 1 ≤ n`, and let `Φ₀` be a
trivialization in the atlas of the tangent bundle of `M`. Then
`w ↦ Φ₀ (u (f w)) ∘ s (f w) ∘ df_w : E' →L[𝕜] E` is `C^m` on the points of `U` that `u ∘ f`
sends to the base set of `Φ₀`. -/
theorem _root_.ContMDiffOn.contDiffOn_continuousLinearMapAt_comp_section_comp_mfderiv
    [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E'] {EC HC : Type*} [NormedAddCommGroup EC]
    [NormedSpace 𝕜 EC] [TopologicalSpace HC] {J : ModelWithCorners 𝕜 EC HC} {κ : Type*}
    {D : κ → Type*} [∀ i, TopologicalSpace (D i)] [∀ i, ChartedSpace HC (D i)]
    [∀ i, IsManifold J 1 (D i)] {f : E' → Σ i, D i} {U : Set E'}
    (hf : ContMDiffOn 𝓘(𝕜, E') J n f U) (hmn : m + 1 ≤ n) (hU : IsOpen U) {u : (Σ i, D i) → M}
    (s : ∀ z : Σ i, D i, TangentSpace J z →L[𝕜] TangentSpace I (u z))
    (hs : ∀ i, ContMDiff J.tangent I.tangent m fun p : TangentBundle J (D i) ↦
      (⟨u ⟨i, p.proj⟩, s ⟨i, p.proj⟩ p.snd⟩ : TangentBundle I M))
    (Φ₀ : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas Φ₀] :
    ContDiffOn 𝕜 m (fun w ↦ (Φ₀.continuousLinearMapAt 𝕜 (u (f w)) ∘L s (f w) ∘L
        mfderiv 𝓘(𝕜, E') J f w : E' →L[𝕜] E)) (U ∩ {w | u (f w) ∈ Φ₀.baseSet}) := by
  let := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := m)
  -- The map of total spaces `(w, ξ) ↦ (u (f w), s (f w) (df_w ξ))` is `C^m` over `U`.
  have hΘ := TauCeti.contMDiffOn_comp_mfderiv_into_sigma (I := 𝓘(𝕜, E')) hU hf
    (Φ := fun v : TangentBundle J (Σ i, D i) ↦ (⟨u v.proj, s v.proj v.snd⟩ : TangentBundle I M))
    hs hmn
  refine contDiffOn_clm_apply.2 fun ξ ↦ ?_
  rw [← contMDiffOn_iff_contDiffOn]
  -- Restrict it to the constant vector field `ξ`, and read it in `Φ₀`.
  have hξ : ContMDiff 𝓘(𝕜, E') 𝓘(𝕜, E').tangent m
      fun w ↦ (⟨w, ξ⟩ : TangentBundle 𝓘(𝕜, E') E') :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have h1 := hΘ.comp hξ.contMDiffOn
    (fun w hw ↦ hw.1 : Set.MapsTo _ (U ∩ {w | u (f w) ∈ Φ₀.baseSet}) _)
  have h2 := Φ₀.contMDiffOn.comp h1 fun w hw ↦ Φ₀.mem_source.2 hw.2
  refine (contMDiff_snd.comp_contMDiffOn h2).congr fun w hw ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  exact Φ₀.continuousLinearMapAt_apply_of_mem 𝕜 hw.2 _
end TrivializationAtlas

section RestrictScalars

variable (𝕜) {𝕜' : Type*} [NontriviallyNormedField 𝕜'] {E M : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜' E] [LinearMap.CompatibleSMul E E 𝕜 𝕜'] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(𝕜', E) 1 M] [IsManifold 𝓘(𝕜, E) 1 M]

/-- Let `ψ` be a chart of the maximal `C¹` atlas of `M` over `𝕜` and `x₀` a point of `M`. On the
overlap of the source of `ψ` with that of the chart at `x₀`, the differential over `𝕜` of
`ψ.extend` at `p`, precomposed with the tangent coordinate change over `𝕜'` from the chart at
`x₀` to the chart at `p`, depends continuously on `p`. -/
theorem continuousOn_mvfderiv_extend_comp_tangentCoordChange_restrictScalars
    {ψ : OpenPartialHomeomorph M E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M) (x₀ : M) :
    ContinuousOn (fun p ↦ mvfderiv 𝓘(𝕜, E) (ψ.extend 𝓘(𝕜, E)) p ∘L
      (tangentCoordChange 𝓘(𝕜', E) x₀ p p).restrictScalars 𝕜)
      (ψ.source ∩ (chartAt E x₀).source) := by
  refine ((continuousOn_mvfderiv_extend_comp_tangentCoordChange 𝓘(𝕜, E) hψ x₀).mono
    (by simp)).congr fun p hp ↦ ?_
  ext a
  -- `ContinuousLinearMap.comp_apply` does not fire, since the composites are typed through
  -- `TangentSpace 𝓘(𝕜, E) p`, so the goal is stated applied.
  change mvfderiv 𝓘(𝕜, E) (ψ.extend 𝓘(𝕜, E)) p
      ((tangentCoordChange 𝓘(𝕜', E) x₀ p p).restrictScalars 𝕜 a) =
    mvfderiv 𝓘(𝕜, E) (ψ.extend 𝓘(𝕜, E)) p (tangentCoordChange 𝓘(𝕜, E) x₀ p p a)
  rw [ContinuousLinearMap.coe_restrictScalars',
    TauCeti.tangentCoordChange_modelWithCornersSelf_restrictScalars_apply 𝕜 (𝕜' := 𝕜')
      ⟨hp.2, mem_chart_source E p⟩ a]

/-- Let `g : F → M` be `C¹` at `y₀`, `Y : F → F` continuous at `y₀`, and `z` a point of `M` whose
chart contains `g y₀`. Then the vector `dg_y (Y y)`, read in the chart at `z` through the tangent
coordinate change over `𝕜'`, depends continuously on `y` at `y₀`. -/
theorem continuousAt_tangentCoordChange_mfderiv_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {g : F → M} {y₀ : F} (hg : ContMDiffAt 𝓘(𝕜, F) 𝓘(𝕜, E) 1 g y₀)
    {Y : F → F} (hY : ContinuousAt Y y₀) {z : M} (hz : g y₀ ∈ (chartAt E z).source) :
    ContinuousAt (fun y ↦ tangentCoordChange 𝓘(𝕜', E) (g y) z (g y)
      (mfderiv 𝓘(𝕜, F) 𝓘(𝕜, E) g y (Y y))) y₀ := by
  have h1 := contMDiffAt_mvfderiv_comp_of_inTangentCoordinates 𝓘(𝕜, E) (m := 0) (n := 1)
    (φ := extChartAt 𝓘(𝕜, E) z) (contMDiffAt_extChartAt' hz) (hg.of_le (by simp))
    (hg.mfderiv_const (m := 0) (by simp)) (by norm_num)
  refine (h1.continuousAt.clm_apply hY).congr ?_
  filter_upwards [hg.continuousAt.preimage_mem_nhds
    ((chartAt E z).open_source.mem_nhds hz)] with y hy
  simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  exact (mvfderiv_eq_mfderiv_apply _ _ _).trans
    ((congrArg (· (mfderiv 𝓘(𝕜, F) 𝓘(𝕜, E) g y (Y y)))
      (mfderiv_chartAt_eq_tangentCoordChange hy)).trans
      (TauCeti.tangentCoordChange_modelWithCornersSelf_restrictScalars_apply 𝕜 (𝕜' := 𝕜')
        ⟨mem_chart_source E (g y), hy⟩ _))

end RestrictScalars

section InCoordinatesSelf

variable {B F' : Type*} [TopologicalSpace B] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {W : B → Type*} [∀ y, AddCommMonoid (W y)] [∀ y, Module 𝕜 (W y)]
  [TopologicalSpace (Bundle.TotalSpace F' W)] [∀ y, TopologicalSpace (W y)] [FiberBundle F' W]
  [VectorBundle 𝕜 F' W]

/-- A linear map from a tangent space `T_x M` to a fibre `W y` of a vector bundle, read on the
source in the canonical trivialization at `x` itself and on the target in the trivialization at
`y₀`, is the map followed by the trivialization at `y₀`: over its own base point, the inverse of
the canonical trivialization is the identity. -/
theorem _root_.ContinuousLinearMap.inCoordinates_tangentSpace_source_self (x : M) (y₀ y : B)
    (ϕ : TangentSpace I x →L[𝕜] W y) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) F' W x x y₀ y ϕ =
      (trivializationAt F' W y₀).continuousLinearMapAt 𝕜 y ∘L ϕ := by
  ext v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TauCeti.Manifold.symmL_trivializationAt_self]
  -- The right side has the tangent space at `x` as its middle space, so `simp` does not rewrite
  -- it with `comp_apply`.
  exact (ContinuousLinearMap.comp_apply ..).symm

end InCoordinatesSelf

section InCoordinatesL

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  (I' : ModelWithCorners 𝕜 E' H') [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- For fixed base points, reading continuous linear maps `T_x M →L[𝕜] T_y M'` in the canonical
trivializations of the tangent bundles at `x₀` and `y₀`, typed on the model spaces. It is
`ContinuousLinearMap.inCoordinatesL` for the two tangent bundles, with `T_x M` and `T_y M'` taken
as `E` and `E'`, so its domain is the normed space `E →L[𝕜] E'`. Applied to the members of a
family, it is Mathlib's `inTangentCoordinates` (`inTangentCoordinatesL_eq_inTangentCoordinates`). -/
noncomputable def inTangentCoordinatesL (x₀ x : M) (y₀ y : M') :
    (E →L[𝕜] E') →L[𝕜] E →L[𝕜] E' :=
  ContinuousLinearMap.inCoordinatesL E (TangentSpace I) E' (TangentSpace I') x₀ x y₀ y

/-- The reading of `ϕ` in the trivializations at `x₀` and `y₀` is
`ContinuousLinearMap.inCoordinates` for the two tangent bundles, applied to `ϕ` as a map
`T_x M →L[𝕜] T_y M'`. -/
theorem inTangentCoordinatesL_eq_inCoordinates (x₀ x : M) (y₀ y : M') (ϕ : E →L[𝕜] E') :
    inTangentCoordinatesL I I' x₀ x y₀ y ϕ =
      ContinuousLinearMap.inCoordinates E (TangentSpace I) E' (TangentSpace I') x₀ x y₀ y ϕ :=
  ContinuousLinearMap.inCoordinatesL_apply E (TangentSpace I) E' (TangentSpace I') x₀ x y₀ y ϕ

/-- The reading of `ϕ` in the trivializations at `x₀` and `y₀` sends `v` to the coordinate at `y₀`
of `ϕ` applied to the tangent vector at `x` whose coordinate at `x₀` is `v`. -/
@[simp]
theorem inTangentCoordinatesL_apply (x₀ x : M) (y₀ y : M') (ϕ : E →L[𝕜] E') (v : E) :
    inTangentCoordinatesL I I' x₀ x y₀ y ϕ v =
      (trivializationAt E' (TangentSpace I') y₀).continuousLinearMapAt 𝕜 y
        (ϕ ((trivializationAt E (TangentSpace I) x₀).symmL 𝕜 x v)) :=
  (DFunLike.congr_fun (inTangentCoordinatesL_eq_inCoordinates I I' x₀ x y₀ y ϕ) v).trans
    (ContinuousLinearMap.inCoordinates_apply (𝕜 := 𝕜) (E₁ := TangentSpace I)
      (E₂ := TangentSpace I') x₀ x y₀ y ϕ v)

/-- For a family `ϕ x : T_{f x} M →L[𝕜] T_{g x} M'`, Mathlib's `inTangentCoordinates` at `x₀`
and `x` is `inTangentCoordinatesL` at the base points `f x₀`, `f x`, `g x₀` and `g x`, applied to
`ϕ x`. -/
theorem inTangentCoordinatesL_eq_inTangentCoordinates {N : Type*} (f : N → M) (g : N → M')
    (ϕ : ∀ x, TangentSpace I (f x) →L[𝕜] TangentSpace I' (g x)) (x₀ x : N) :
    inTangentCoordinatesL I I' (f x₀) (f x) (g x₀) (g x) (ϕ x) =
      inTangentCoordinates I I' f g ϕ x₀ x := by
  ext v
  exact inTangentCoordinatesL_apply I I' _ _ _ _ (ϕ x) v

/-- Read on the source in the trivialization at `x` itself, a linear map is only followed by the
trivialization at `y₀` on the target. -/
theorem inTangentCoordinatesL_self_apply (x : M) (y₀ y : M') (ϕ : E →L[𝕜] E') (v : E) :
    inTangentCoordinatesL I I' x x y₀ y ϕ v =
      (trivializationAt E' (TangentSpace I') y₀).continuousLinearMapAt 𝕜 y (ϕ v) := by
  rw [inTangentCoordinatesL_eq_inCoordinates]
  -- The composite has the tangent space at `x` as its middle space, so `comp_apply` is given `ϕ`
  -- typed through it.
  exact (DFunLike.congr_fun (ContinuousLinearMap.inCoordinates_tangentSpace_source_self I
    (W := TangentSpace I') x y₀ y ϕ) v).trans
    (ContinuousLinearMap.comp_apply _ (ϕ : TangentSpace I x →L[𝕜] TangentSpace I' y) v)

end InCoordinatesL

section SectionCoord

variable {I} {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace S] [ChartedSpace H' S] [I.Boundaryless]

open TauCeti.Manifold in
/-- Let `ξ` be a tangent field along `f : S → M`, with `f` continuous at `x`, and let `x` and
`f x` lie in the sources of the extended charts at `b` and `f b`. Near the chart image of `x`, the
coordinate reading of `ξ` in the charts at `x` and `f x` is its reading in the charts at `b` and
`f b`, precomposed with the transition from the chart at `x` to the chart at `b` and followed by
the derivative of the transition from the chart at `f b` to the chart at `f x`, taken at the
coordinate expression of `f` in the charts at `b` and `f b`. -/
theorem _root_.ContinuousAt.sectionCoord_comp_extChartAt_symm_eventuallyEq_coordChange
    {f : S → M} (ξ : ∀ y, TangentSpace I (f y)) {x b : S} (hf : ContinuousAt f x)
    (hb : x ∈ (extChartAt I' b).source) (hfb : f x ∈ (extChartAt I (f b)).source) :
    sectionCoord 𝕜 (F := E) f ξ (f x) ∘ (extChartAt I' x).symm =ᶠ[𝓝 (extChartAt I' x x)]
      (fun z ↦ fderiv 𝕜 (extChartAt I (f x) ∘ (extChartAt I (f b)).symm)
          (writtenInExtChartAt I' I b f z)
          (sectionCoord 𝕜 (F := E) f ξ (f b) ((extChartAt I' b).symm z))) ∘
        (extChartAt I' b ∘ (extChartAt I' x).symm) := by
  have hfbB : f x ∈ (trivializationAt E (TangentSpace I) (f b)).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I] using hfb
  have hsec := sectionCoord_eventuallyEq_coordChange (𝕜 := 𝕜) (s := Set.univ) f ξ
    hf.continuousWithinAt hfbB (FiberBundle.mem_baseSet_trivializationAt' (f x))
  rw [nhdsWithin_univ] at hsec
  have hsym := (continuousAt_extChartAt_symm (I := I') x).tendsto
  rw [extChartAt_to_inv] at hsym
  filter_upwards [hsec.comp_tendsto hsym,
    extChartAt_preimage_mem_nhds (I := I') (extChartAt_source_mem_nhds' hb)] with z hz hzb
  simp only [Function.comp_apply, writtenInExtChartAt, (extChartAt I' b).left_inv hzb,
    TauCeti.fderiv_extChartAt_comp_extChartAt_symm (I := I)]
  exact hz

end SectionCoord

end SymplecticGeometry

end
