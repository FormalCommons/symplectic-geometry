/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Isothermal
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Descent
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Restriction
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pushforward
public import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.LocalPullback
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Restriction
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.TransAffine
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import TauCeti.Geometry.Manifold.VectorField.ModelChart
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Opens
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Geometry.Manifold.Complex.TangentCoordinates
import TauCeti.Geometry.Symplectic.AlmostComplex.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorField.Constant

/-!
# Integrable almost complex structures

A smooth almost complex structure `J` on a manifold `M` modelled on `E` is *integrable*
(`TauCeti.SmoothAlmostComplexStructure.IsIntegrable`) when `M` is covered by smooth charts
`ψ : M → E` in which `J` is constant: for each chart there is a linear complex structure `J₀` of
`E` with `dψ ∘ J = J₀ ∘ dψ` on the source of `ψ`, or equivalently with Tau Ceti's pushforward
`chartPushforward` of `J` along `ψ` equal to `J₀` on its target. The charts are Mathlib's
`PartialDiffeomorph`s onto open subsets of `E`, so on a manifold with boundary they only reach
interior points. Each chart has its own `J₀`. With a single `J₀` for all charts the empty manifold
modelled on a space of odd dimension would not be integrable, although its Nijenhuis tensor
vanishes.

Integrability is local: the restriction of `J` to an open set is integrable exactly when
the open set is covered by charts of `M` inside it in which `J` is constant, so integrability
on each of a family of open sets gives integrability on their union.

The structure of a complex manifold is integrable, through its holomorphic charts. Integrability
is preserved by pulling back along local diffeomorphisms, and it forces the Nijenhuis tensor to
vanish: the pullbacks along a chart of the constant vector fields of `E` span every tangent space,
`J` carries them to one another, and their Lie brackets vanish, as in Tau Ceti's
`SmoothAlmostComplexStructure.nijenhuis_const`, by Mathlib's `VectorField.mpullback_mlieBracket`.
On a surface modelled on `𝓘(ℝ, ℂ)`, isothermal charts of the smooth maximal atlas around every
point give integrability. Every smooth almost complex structure there has such charts, by Tau
Ceti's `SmoothAlmostComplexStructure.exists_isIsothermalChart` and
`IsIsothermalChart.mem_maximalAtlas_infty`, so both conditions hold for every structure.

A linear complex structure `J₀` of the model with which all tangent coordinate changes commute
defines a constant almost complex structure, `ofTangentCoordChange`; its construction follows Tau
Ceti's `SmoothAlmostComplexStructure.ofTangentCoordChangeISMul`, the case of multiplication by
`i`. Its smoothness is Tau Ceti's `TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const`: the
trivialization of the tangent bundle at a point has the chart's source as its base set, and there
the structure reads as `J₀` in tangent coordinates. On a manifold modelled on the vector space
itself it is integrable.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure.IsIntegrable`: integrability of a smooth almost complex
  structure; `isIntegrable_iff_mfderiv` states it through derivatives of charts,
  `isIntegrable_of_forall_exists_partialDiffeomorph` accepts, in place of a chart, any partial
  diffeomorphism into a normed space other than the model, and
  `isIntegrable_of_forall_exists_isLocalDiffeomorphAt` any map into such a space that is a local
  diffeomorphism at the point.
* `TauCeti.SmoothAlmostComplexStructure.IsIntegrable.exists_partialDiffeomorph_mfderiv_apply_eq`:
  an integrable structure has, at each point `x`, a chart sending `x` to `0` with derivative the
  identity at `x`, in which it is constant, equal to `J x`.
* `TauCeti.SmoothAlmostComplexStructure.isIntegrable_ofComplexManifold`: the almost complex
  structure of a complex manifold is integrable.
* `TauCeti.isPseudoholomorphicOn_ofComplexManifold_of_mem_maximalAtlas`: every chart of the
  maximal complex atlas of a complex manifold is pseudoholomorphic on its source, from the
  structure of the manifold to that of the model.
* `TauCeti.isPseudoholomorphic_const_smul`: an action on a complex manifold by holomorphic maps is
  an action by pseudoholomorphic maps; `TauCeti.isPseudoholomorphic_diffeomorphSmul` says the same
  of the diffeomorphisms `Diffeomorph.smul` of such an action when it is jointly smooth over `ℝ`.
* `TauCeti.SmoothAlmostComplexStructure.ofTangentCoordChange` and
  `TauCeti.SmoothAlmostComplexStructure.isIntegrable_ofTangentCoordChange`: the constant structure
  of a complex structure of the model that commutes with the changes of coordinates, and its
  integrability.
* `TauCeti.AlmostComplexStructure.isIntegrable_constSmooth`: on a normed space, the
  structure that is a fixed linear complex structure at every point (Tau Ceti's
  `AlmostComplexStructure.constSmooth`) is integrable.
* `TauCeti.SmoothAlmostComplexStructure.isIntegrable_restrictOpen_iff`: `J` is integrable on an
  open set `U` exactly when every point of `U` lies in the source of a chart of `M`, inside
  `U`, in which `J` is constant; `isIntegrable_restrictOpen_of_forall_exists_partialDiffeomorph`
  accepts partial diffeomorphisms into another normed space whose sources need not lie in `U`.
* `TauCeti.SmoothAlmostComplexStructure.IsIntegrable.restrictOpen`: integrability passes to
  every open set.
* `TauCeti.SmoothAlmostComplexStructure.IsIntegrable.restrictOpen_of_le`: integrability on an open
  set passes to every smaller open set; by
  `TauCeti.SmoothAlmostComplexStructure.IsIntegrable.restrictOpen_of_eqOn`, it depends only on
  the values of `J` on that set.
* `TauCeti.SmoothAlmostComplexStructure.isIntegrable_restrictOpen_iSup` and
  `isIntegrable_restrictOpen_sup`: integrability on each of a family of open sets, or on each
  of two, gives integrability on their union.
* `TauCeti.SmoothAlmostComplexStructure.isIntegrable_restrictOpen_source`: `J` is integrable on
  the source of a partial diffeomorphism onto an open subset of a normed space whose derivative
  carries `J` to a fixed linear complex structure;
  `isIntegrable_restrictOpen_of_eq_pushforwardEndomorphism_constSmooth`: `J` is integrable on an
  open set inside the target of a partial diffeomorphism from a finite-dimensional normed space
  on which it is the pushforward of a constant structure.
* `TauCeti.SmoothAlmostComplexStructure.IsIntegrable.localPullback` and
  `TauCeti.SmoothAlmostComplexStructure.IsIntegrable.pullback`: integrability is invariant under
  pullback along a local diffeomorphism (Tau Ceti's `localPullback`), so along a diffeomorphism,
  and so is its pushforward by a partial diffeomorphism, on the target
  (`PartialDiffeomorph.exists_isIntegrable_eq_pushforwardEndomorphism`);
  `IsIntegrable.pullback_restrictOpen_of_mapsTo` gives the same for integrability on an open set
  `O`: the pullback along a diffeomorphism `h` is integrable on every open set that `h` maps into
  `O`; and `IsIntegrable.localPullback_restrictOpen`: the pullback along a local diffeomorphism
  `q` is integrable on the preimage of `O`, and so the pullback to the source of a partial
  diffeomorphism `Ψ` is integrable on every open set that `Ψ` maps into `O`
  (`isIntegrable_restrictOpen_localPullback_toDiffeomorphSourceTarget`);
  `isIntegrable_restrictOpen_of_subset_image` gives the same for the pushforward by a partial
  diffeomorphism `G`: a structure on which the differential of `G` is complex linear from one
  integrable on `O` is integrable on every open set inside the image of `O`.
  Conversely, `IsIntegrable.of_localPullback_restrictOpen`: if the pullback along a local
  diffeomorphism `q` is integrable on the preimage of an open set `O` inside the range of `q`,
  then the structure is integrable on `O`.
* `TauCeti.SmoothAlmostComplexStructure.IsIntegrable.nijenhuis_eq_zero`: the Nijenhuis tensor of
  an integrable structure vanishes.
* `TauCeti.SmoothAlmostComplexStructure.isIntegrable_iff_forall_exists_isIsothermalChart`: on a
  surface modelled on `𝓘(ℝ, ℂ)`, integrability is equivalent to the existence of smooth
  isothermal charts around every point. Both hold for every structure; what the theorem adds is
  that such charts give integrability.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 4.2.
-/

public section

open Set Filter TopologicalSpace VectorField
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace SmoothAlmostComplexStructure

section Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J : SmoothAlmostComplexStructure I M)

/-- A smooth almost complex structure `J` on `M` is *integrable* when every point of `M` lies in
the source of a smooth chart `ψ : M → E`, a partial diffeomorphism onto an open subset of the
model vector space, in which `J` is constant: there is a linear complex structure `J₀` of `E`
such that the pushforward `dψ ∘ J ∘ dψ⁻¹` of `J` is `J₀` at every point of the target of
`ψ`. -/
def IsIntegrable : Prop :=
  ∀ x : M, ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (J₀ : AlmostComplexStructure E),
    x ∈ ψ.source ∧
      ∀ p ∈ ψ.target, ∀ w : E, J.chartPushforward ψ.toOpenPartialHomeomorph p w = J₀ w

/-- The defining property of an integrable almost complex structure. -/
theorem isIntegrable_def : J.IsIntegrable ↔
    ∀ x : M, ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (J₀ : AlmostComplexStructure E),
      x ∈ ψ.source ∧
        ∀ p ∈ ψ.target, ∀ w : E, J.chartPushforward ψ.toOpenPartialHomeomorph p w = J₀ w :=
  Iff.rfl

/-- `J` is integrable exactly when every point of `M` lies in the source of a smooth chart whose
derivative carries `J` to a fixed linear complex structure of `E` at every point of its
source. -/
theorem isIntegrable_iff_mfderiv : J.IsIntegrable ↔
    ∀ x : M, ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (J₀ : AlmostComplexStructure E),
      x ∈ ψ.source ∧ ∀ y ∈ ψ.source, ∀ v : TangentSpace I y,
        mfderiv I 𝓘(ℝ, E) ψ y (J y v) = J₀ (mfderiv I 𝓘(ℝ, E) ψ y v) := by
  simp only [isIntegrable_def, forall_chartPushforward_apply_eq_iff]

attribute [local instance] IsManifold.minSmoothness_of_isRCLikeNormedField in
/-- **The Nijenhuis tensor of an integrable structure vanishes.** -/
theorem IsIntegrable.nijenhuis_eq_zero [FiniteDimensional ℝ E]
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsIntegrable) : J.nijenhuis = 0 := by
  rw [isIntegrable_iff_mfderiv] at hJ
  funext x
  obtain ⟨ψ, J₀, hx, hψ⟩ := hJ x
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hψx : ContMDiffAt I 𝓘(ℝ, E) ∞ ψ x := ψ.contMDiffAt hx
  -- The pullbacks along `ψ` of the constant vector fields of `E`.
  let X : E → Π y : M, TangentSpace I y := fun u ↦
    VectorField.mpullback I 𝓘(ℝ, E) ψ (constVectorField u)
  have hconst (u : E) : MDiffAt (T% (constVectorField u)) (ψ x) :=
    mdifferentiable_constVectorField u (ψ x)
  have hX (u : E) : MDiffAt (T% (X u)) x :=
    (hconst u).mpullback_vectorField hψx (ψ.isInvertible_mfderiv hn hx) (by simp)
  -- Near `x`, `J` maps the pullback of `u` to the pullback of `J₀ u`.
  have hJX (u : E) : (fun y ↦ J y (X u y)) =ᶠ[𝓝 x] X (J₀ u) := by
    filter_upwards [ψ.open_source.mem_nhds hx] with y hy
    have hy' := ψ.isInvertible_mfderiv hn hy
    simp only [X, VectorField.mpullback_apply, constVectorField_apply,
      NormedSpace.fromTangentSpace_symm_apply]
    refine (hy'.inverse_apply_eq.2 ?_).symm
    exact ((hψ y hy _).trans (congrArg J₀ (hy'.self_apply_inverse u))).symm
  -- The Lie bracket of two such pullbacks vanishes at `x`.
  have hbr (u u' : E) : mlieBracket I (X u) (X u') x = 0 := by
    rw [← mpullback_mlieBracket (hconst u) (hconst u') hψx (by simp),
      mlieBracket_constVectorField, VectorField.mpullback_zero, Pi.zero_apply]
  have hN (u u' : E) : J.nijenhuis x (X u x) (X u' x) = 0 := by
    rw [nijenhuis_apply J (hX u) (hX u'), (hJX u).mlieBracket_vectorField_eq (hJX u'),
      (hJX u).mlieBracket_vectorField_eq (EventuallyEq.refl _ (X u')),
      (EventuallyEq.refl _ (X u)).mlieBracket_vectorField_eq (hJX u'), hbr, hbr, hbr, hbr]
    simp
  have hsurj (v : TangentSpace I x) : X (mfderiv I 𝓘(ℝ, E) ψ x v) x = v := by
    simp only [X, VectorField.mpullback_apply]
    exact (congrArg (mfderiv I 𝓘(ℝ, E) ψ x).inverse ((constVectorField_apply _ _).trans
      (NormedSpace.fromTangentSpace_symm_apply _ _))).trans
      ((ψ.isInvertible_mfderiv hn hx).inverse_apply_self v)
  ext v w
  have h := hN (mfderiv I 𝓘(ℝ, E) ψ x v) (mfderiv I 𝓘(ℝ, E) ψ x w)
  rw [hsurj, hsurj] at h
  simpa using h

/-- Following a smooth chart `ψ` into `G` whose derivative carries `J` to `J₀` by a partial
diffeomorphism `Θ` from `G` to `G'` whose derivative carries `J₀` to `J₁` at every point of its
source gives a chart whose derivative carries `J` to `J₁` at every point of its source. -/
theorem mfderiv_trans_apply_eq_of_fderiv_apply_eq {G G' : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {ψ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞} {J₀ : G → G}
    (hψ : ∀ y ∈ ψ.source, ∀ v : TangentSpace I y,
      mfderiv I 𝓘(ℝ, G) ψ y (J y v) = J₀ (mfderiv I 𝓘(ℝ, G) ψ y v))
    {Θ : PartialDiffeomorph 𝓘(ℝ, G) 𝓘(ℝ, G') G G' ∞} {J₁ : G' → G'}
    (hΘ : ∀ z ∈ Θ.source, ∀ w : G, fderiv ℝ Θ z (J₀ w) = J₁ (fderiv ℝ Θ z w)) :
    ∀ y ∈ (ψ.trans Θ).source, ∀ v : TangentSpace I y,
      mfderiv I 𝓘(ℝ, G') (ψ.trans Θ) y (J y v) =
        J₁ (mfderiv I 𝓘(ℝ, G') (ψ.trans Θ) y v) := by
  intro y hy v
  have hd (u : TangentSpace I y) : mfderiv I 𝓘(ℝ, G') (ψ.trans Θ) y u =
      fderiv ℝ Θ (ψ y) (mfderiv I 𝓘(ℝ, G) ψ y u) := by
    rw [ψ.mfderiv_trans Θ (by simp) hy]
    -- `exact`, not `rw`: the chain rule lands in the tangent space at `Θ (ψ y)`, the goal in the
    -- one at `(ψ.trans Θ) y`, the same type only up to unfolding.
    exact mfderiv_eq_fderiv_apply _ _ _
  rw [PartialDiffeomorph.trans_source] at hy
  rw [hd, hd, hψ y hy.1 v]
  exact hΘ _ hy.2 _

/-- Following a smooth chart `ψ` into `G` whose derivative carries `J` to `J₀` by a continuous
linear equivalence `L : G ≃L[ℝ] G'` gives a chart whose derivative carries `J` to the transport of
`J₀` along `L`, at every point of its source. -/
theorem mfderiv_trans_toDiffeomorph_apply_eq_transport {G G' : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {ψ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞} {J₀ : AlmostComplexStructure G}
    (hψ : ∀ y ∈ ψ.source, ∀ v : TangentSpace I y,
      mfderiv I 𝓘(ℝ, G) ψ y (J y v) = J₀ (mfderiv I 𝓘(ℝ, G) ψ y v)) (L : G ≃L[ℝ] G') :
    ∀ y ∈ (ψ.trans L.toDiffeomorph.toPartialDiffeomorph).source, ∀ v : TangentSpace I y,
      mfderiv I 𝓘(ℝ, G') (ψ.trans L.toDiffeomorph.toPartialDiffeomorph) y (J y v) =
        J₀.transport L.toLinearEquiv
          (mfderiv I 𝓘(ℝ, G') (ψ.trans L.toDiffeomorph.toPartialDiffeomorph) y v) :=
  J.mfderiv_trans_apply_eq_of_fderiv_apply_eq hψ fun _ _ w ↦ by
    simp [ContinuousLinearEquiv.fderiv]

/-- `J` is integrable when every point of `M` lies in the source of a partial diffeomorphism `φ`
from `M` onto an open subset of a normed space `G` whose derivative carries `J` to a fixed linear
complex structure of `G` at every point of its source. Here `G` need not be the model of `M`: the
derivative of `φ` at a point identifies it with `E`. -/
theorem isIntegrable_of_forall_exists_partialDiffeomorph {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G]
    (h : ∀ x : M, ∃ (φ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞) (J₀ : AlmostComplexStructure G),
      x ∈ φ.source ∧ ∀ y ∈ φ.source, ∀ v : TangentSpace I y,
        mfderiv I 𝓘(ℝ, G) φ y (J y v) = J₀ (mfderiv I 𝓘(ℝ, G) φ y v)) :
    J.IsIntegrable := by
  rw [isIntegrable_iff_mfderiv]
  intro x
  obtain ⟨φ, J₀, hx, hφ⟩ := h x
  -- A linear isomorphism `G ≃ E` brings `φ` to the model of `M`.
  obtain ⟨e, -⟩ := φ.isInvertible_mfderiv (by simp) hx
  let L : G ≃L[ℝ] E := e.symm
  exact ⟨φ.trans L.toDiffeomorph.toPartialDiffeomorph, J₀.transport L.toLinearEquiv,
    by simpa using hx, J.mfderiv_trans_toDiffeomorph_apply_eq_transport hφ L⟩

/-- `J` is integrable when around every point `x` there are a neighbourhood `s` of `x` and a map
`φ : M → G` into a normed space `G` that is a smooth local diffeomorphism at `x` and whose
derivative carries `J` to a fixed linear complex structure of `G` at every point of `s`. Here `G`
need not be the model of `M`. -/
theorem isIntegrable_of_forall_exists_isLocalDiffeomorphAt {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G]
    (h : ∀ x : M, ∃ (φ : M → G) (s : Set M) (J₀ : AlmostComplexStructure G),
      s ∈ nhds x ∧ IsLocalDiffeomorphAt I 𝓘(ℝ, G) ∞ φ x ∧
        ∀ y ∈ s, ∀ v : TangentSpace I y,
          mfderiv I 𝓘(ℝ, G) φ y (J y v) = J₀ (mfderiv I 𝓘(ℝ, G) φ y v)) :
    J.IsIntegrable := by
  refine J.isIntegrable_of_forall_exists_partialDiffeomorph (G := G) fun x ↦ ?_
  obtain ⟨φ, s, J₀, hs, hφ, hJ⟩ := h x
  -- A partial diffeomorphism that agrees with `φ` on its source, inside `s`, is the chart.
  obtain ⟨t, hts, ht, hxt⟩ := mem_nhds_iff.1 hs
  obtain ⟨Φ, hxΦ, hΦt, hφΦ⟩ := hφ.exists_partialDiffeomorph_eqOn (ht.mem_nhds hxt)
  refine ⟨Φ, J₀, hxΦ, fun y hy v ↦ ?_⟩
  have hd : mfderiv I 𝓘(ℝ, G) Φ y = mfderiv I 𝓘(ℝ, G) φ y :=
    Filter.EventuallyEq.mfderiv_eq <|
      Filter.eventually_of_mem (Φ.open_source.mem_nhds hy) fun z hz ↦ (hφΦ hz).symm
  rw [hd]
  exact hJ y (hts (hΦt hy)) v

/-- The restriction of `J` to an open set `U` is integrable when every point of `U` lies in the
source of a partial diffeomorphism `φ` from `M` onto an open subset of a normed space `G` whose
derivative carries `J` to a fixed linear complex structure of `G` at every point of its source.
Here `G` need not be the model of `M`, and the source of `φ` need not lie in `U`. -/
theorem isIntegrable_restrictOpen_of_forall_exists_partialDiffeomorph {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Opens M}
    (h : ∀ x ∈ U, ∃ (φ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞) (J₀ : AlmostComplexStructure G),
      x ∈ φ.source ∧ ∀ y ∈ φ.source, ∀ v : TangentSpace I y,
        mfderiv I 𝓘(ℝ, G) φ y (J y v) = J₀ (mfderiv I 𝓘(ℝ, G) φ y v)) :
    (J.restrictOpen U).IsIntegrable := by
  refine (J.restrictOpen U).isIntegrable_of_forall_exists_partialDiffeomorph (G := G) fun x ↦ ?_
  obtain ⟨φ, J₀, hx, hφ⟩ := h x x.property
  -- The restriction of `φ` to `U` is a chart of `U` into `G` in which `J` is `J₀`.
  let ψ := φ.subtypeRestr U ⟨x⟩
  have hψ : (ψ : U → G) = φ ∘ Subtype.val := funext (φ.subtypeRestr_apply U ⟨x⟩)
  have hd (y : U) (v : TangentSpace I y) : mfderiv I 𝓘(ℝ, G) ψ y v =
      mfderiv I 𝓘(ℝ, G) φ y (Manifold.tangentSpaceOpenEquiv (I := I) y v) := by
    rw [hψ, Manifold.tangentSpaceOpenEquiv_apply]
    exact Manifold.mfderiv_comp_subtype_val_apply (J := I) (I := 𝓘(ℝ, G)) (U := U)
      (f := (φ : M → G)) (x := y) v
  refine ⟨ψ, J₀, by simpa [ψ, PartialDiffeomorph.subtypeRestr_source] using hx,
    fun y hy v ↦ ?_⟩
  rw [PartialDiffeomorph.subtypeRestr_source] at hy
  rw [hd, hd, restrictOpen_apply, ContinuousLinearEquiv.apply_symm_apply, hφ y hy]

variable {J} in
/-- If the restriction of `J` to an open set `U` is integrable, then every point of `U` lies in
the source of a smooth chart `ψ : M → E` whose source lies in `U` and whose derivative carries
`J` to a fixed linear complex structure of `E` at every point of its source. -/
theorem IsIntegrable.exists_partialDiffeomorph_of_restrictOpen {U : Opens M}
    (hU : (J.restrictOpen U).IsIntegrable) {x : M} (hx : x ∈ U) :
    ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (J₀ : AlmostComplexStructure E),
      x ∈ ψ.source ∧ ψ.source ⊆ U ∧ ∀ y ∈ ψ.source, ∀ v : TangentSpace I y,
        mfderiv I 𝓘(ℝ, E) ψ y (J y v) = J₀ (mfderiv I 𝓘(ℝ, E) ψ y v) := by
  obtain ⟨Φ, J₀, hxΦ, hΦ⟩ := (J.restrictOpen U).isIntegrable_iff_mfderiv.1 hU ⟨x, hx⟩
  obtain ⟨ψ, hψsrc, -, hψΦ, -⟩ := Φ.exists_ambient_of_opens ⟨⟨x, hx⟩⟩
  have hψU : ψ.source ⊆ U := by
    rw [hψsrc]
    exact Subtype.coe_image_subset _ _
  refine ⟨ψ, J₀, hψsrc ▸ Set.mem_image_of_mem _ hxΦ, hψU, fun y hy v ↦ ?_⟩
  -- On the preimage of the source of `ψ` in `U`, `ψ` read on `U` is `Φ`.
  have hΦψ (z : U) (hz : (z : M) ∈ ψ.source) : z ∈ Φ.source ∧ Φ z = ψ z := by
    rw [hψsrc, Subtype.val_injective.mem_set_image] at hz
    exact ⟨hz, (hψΦ z).symm⟩
  set z : U := ⟨y, hψU hy⟩
  have hd (w : TangentSpace I y) : mfderiv I 𝓘(ℝ, E) ψ y w = mfderiv I 𝓘(ℝ, E) Φ z w := by
    have hev : mfderiv I 𝓘(ℝ, E) (Φ : U → E) z =
        mfderiv I 𝓘(ℝ, E) ((ψ : M → E) ∘ Subtype.val) z :=
      Filter.EventuallyEq.mfderiv_eq <| Filter.eventually_of_mem
        ((ψ.open_source.preimage continuous_subtypeVal).mem_nhds hy) fun z hz ↦ (hΦψ z hz).2
    rw [hev]
    exact (Manifold.mfderiv_comp_subtype_val_apply (J := I) (I := 𝓘(ℝ, E)) (U := U)
      (f := (ψ : M → E)) (x := z) w).symm
  have hJz : J.restrictOpen U z v = J y v := by
    refine (J.restrictOpen_apply U z v).trans ?_
    rw [Manifold.tangentSpaceOpenEquiv_symm_apply]
    exact congrArg (J y) (Manifold.tangentSpaceOpenEquiv_apply (I := I) z v)
  rw [hd, hd, ← hJz]
  exact hΦ z (hΦψ z hy).1 v

/-- **Integrability on an open set, through charts of `M`.** The restriction of `J` to an open
set `U` is integrable exactly when every point of `U` lies in the source of a smooth chart
`ψ : M → E`, with source inside `U`, whose derivative carries `J` to a fixed linear complex
structure of `E` at every point of its source. -/
theorem isIntegrable_restrictOpen_iff {U : Opens M} :
    (J.restrictOpen U).IsIntegrable ↔
      ∀ x ∈ U, ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (J₀ : AlmostComplexStructure E),
        x ∈ ψ.source ∧ ψ.source ⊆ U ∧ ∀ y ∈ ψ.source, ∀ v : TangentSpace I y,
          mfderiv I 𝓘(ℝ, E) ψ y (J y v) = J₀ (mfderiv I 𝓘(ℝ, E) ψ y v) :=
  ⟨fun hU _ hx ↦ hU.exists_partialDiffeomorph_of_restrictOpen hx, fun h ↦
    J.isIntegrable_restrictOpen_of_forall_exists_partialDiffeomorph (G := E) fun x hx ↦
      let ⟨ψ, J₀, hxψ, _, hψ⟩ := h x hx
      ⟨ψ, J₀, hxψ, hψ⟩⟩

variable {J} in
/-- **Integrability passes to smaller open sets.** If the restriction of `J` to an open set `V`
is integrable, then so is its restriction to every open set `U ≤ V`. -/
theorem IsIntegrable.restrictOpen_of_le {U V : Opens M} (hV : (J.restrictOpen V).IsIntegrable)
    (hUV : U ≤ V) : (J.restrictOpen U).IsIntegrable :=
  J.isIntegrable_restrictOpen_of_forall_exists_partialDiffeomorph (G := E) fun _ hx ↦
    let ⟨ψ, J₀, hxψ, _, hψ⟩ := hV.exists_partialDiffeomorph_of_restrictOpen (hUV hx)
    ⟨ψ, J₀, hxψ, hψ⟩

variable {J} in
/-- **Integrability on an open set depends only on the structure there.** If the restriction of
`J` to an open set `U` is integrable and `J'` agrees with `J` at every point of `U`, then the
restriction of `J'` to `U` is integrable. -/
theorem IsIntegrable.restrictOpen_of_eqOn {J' : SmoothAlmostComplexStructure I M} {U : Opens M}
    (hJ : (J.restrictOpen U).IsIntegrable) (h : ∀ y ∈ U, ∀ v : TangentSpace I y, J y v = J' y v) :
    (J'.restrictOpen U).IsIntegrable := by
  refine J'.isIntegrable_restrictOpen_of_forall_exists_partialDiffeomorph (G := E) fun x hx ↦ ?_
  obtain ⟨ψ, J₀, hxψ, hψU, hψ⟩ := hJ.exists_partialDiffeomorph_of_restrictOpen hx
  exact ⟨ψ, J₀, hxψ, fun y hy v ↦ by rw [← h y (hψU hy), hψ y hy]⟩

variable {J} in
/-- **Integrability passes to open sets.** If `J` is integrable, then so is its restriction to
every open set. -/
theorem IsIntegrable.restrictOpen (hJ : J.IsIntegrable) (U : Opens M) :
    (J.restrictOpen U).IsIntegrable :=
  J.isIntegrable_restrictOpen_of_forall_exists_partialDiffeomorph fun x _ ↦
    J.isIntegrable_iff_mfderiv.1 hJ x

/-- **Integrability on a union of open sets.** If the restriction of `J` to each of a family of
open sets is integrable, then so is its restriction to their union. -/
theorem isIntegrable_restrictOpen_iSup {ι : Sort*} {U : ι → Opens M}
    (hU : ∀ i, (J.restrictOpen (U i)).IsIntegrable) :
    (J.restrictOpen (⨆ i, U i)).IsIntegrable := by
  refine J.isIntegrable_restrictOpen_of_forall_exists_partialDiffeomorph (G := E) fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
  obtain ⟨ψ, J₀, hxψ, -, hψ⟩ := (hU i).exists_partialDiffeomorph_of_restrictOpen hi
  exact ⟨ψ, J₀, hxψ, hψ⟩

/-- **Integrability on a union of two open sets.** If the restrictions of `J` to two open sets
are integrable, then so is its restriction to their union. -/
theorem isIntegrable_restrictOpen_sup {U V : Opens M} (hU : (J.restrictOpen U).IsIntegrable)
    (hV : (J.restrictOpen V).IsIntegrable) : (J.restrictOpen (U ⊔ V)).IsIntegrable := by
  rw [sup_eq_iSup]
  exact J.isIntegrable_restrictOpen_iSup fun b ↦ by cases b <;> assumption

/-- **A chart in which `J` is constant makes `J` integrable on its source.** If the derivative
of a partial diffeomorphism `φ` from `M` onto an open subset of a normed space `G` carries `J` to a
fixed linear complex structure `J₀` of `G` at every point of its source, then the restriction of
`J` to the source of `φ` is integrable. -/
theorem isIntegrable_restrictOpen_source {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞} {J₀ : AlmostComplexStructure G}
    (hφ : ∀ y ∈ φ.source, ∀ v : TangentSpace I y,
      mfderiv I 𝓘(ℝ, G) φ y (J y v) = J₀ (mfderiv I 𝓘(ℝ, G) φ y v)) :
    (J.restrictOpen ⟨φ.source, φ.open_source⟩).IsIntegrable :=
  J.isIntegrable_restrictOpen_of_forall_exists_partialDiffeomorph fun _ hx ↦ ⟨φ, J₀, hx, hφ⟩

/-- **A constant structure pushed forward from a normed space is integrable.** Let `Φ` be a
partial diffeomorphism from a finite-dimensional normed space `G` into `M`, `J₀` a linear complex
structure of `G`, and `U` an open set of `M` inside the target of `Φ`. If, at every point of `U`,
`J` is the field that `Φ` pushes forward from the constant structure `J₀`, then the restriction
of `J` to `U` is integrable. -/
theorem isIntegrable_restrictOpen_of_eq_pushforwardEndomorphism_constSmooth {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (Φ : PartialDiffeomorph 𝓘(ℝ, G) I G M ∞) (J₀ : AlmostComplexStructure G) {U : Opens M}
    (hU : (U : Set M) ⊆ Φ.target)
    (h : ∀ z ∈ U, ∀ w, J z w = Φ.pushforwardEndomorphism J₀.constSmooth z w) :
    (J.restrictOpen U).IsIntegrable := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- The inverse of `Φ`, restricted to `U`, is a chart in which `J` is `J₀`.
  refine J.isIntegrable_restrictOpen_of_forall_exists_partialDiffeomorph (G := G)
    fun y hy ↦ ⟨Φ.symm.restrOpen _ U.isOpen, J₀,
      by rw [PartialDiffeomorph.restrOpen_source]; exact ⟨hU hy, hy⟩, fun z hz v ↦ ?_⟩
  rw [PartialDiffeomorph.restrOpen_source] at hz
  obtain ⟨hzΦ, hzU⟩ := hz
  rw [h z hzU]
  -- Write `z = Φ x` and `v = dΦ_x u`.
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Φ.source, Φ x = z :=
    ⟨Φ.symm z, Φ.map_target hzΦ, Φ.right_inv hzΦ⟩
  obtain ⟨u, rfl⟩ := (Φ.isInvertible_mfderiv hn hx).surjective v
  rw [Φ.pushforwardEndomorphism_mfderiv_apply _ hx, PartialDiffeomorph.coe_restrOpen,
    Φ.mfderiv_symm_apply_mfderiv_apply hn hx, Φ.mfderiv_symm_apply_mfderiv_apply hn hx]
  exact AlmostComplexStructure.constSmooth_apply _ x u

/-- **A normalized chart in which an integrable structure is constant.** If `J` is integrable,
then every point `x` of `M` lies in the source of a smooth chart `ψ : M → E` with `ψ x = 0`,
whose derivative at `x` is the identity of `E` (tangent spaces of `M` being copies of the model),
and whose derivative carries `J` to its value `J x` at `x`, at every point of its source. -/
theorem IsIntegrable.exists_partialDiffeomorph_mfderiv_apply_eq
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsIntegrable) (x : M) :
    ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞, x ∈ ψ.source ∧ ψ x = 0 ∧
      HasMFDerivAt I 𝓘(ℝ, E) ψ x (ContinuousLinearMap.id ℝ E) ∧
      ∀ y ∈ ψ.source, ∀ v : TangentSpace I y,
        mfderiv I 𝓘(ℝ, E) ψ y (J y v) = J x (mfderiv I 𝓘(ℝ, E) ψ y v) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨ψ₀, J₀, hx, hψ₀⟩ := J.isIntegrable_iff_mfderiv.1 hJ x
  -- The translation `z ↦ z - ψ₀ x` does not change the derivative, so `J₀` stays.
  have h₁ : ∀ y ∈ (ψ₀.transSubRight (ψ₀ x)).source, ∀ v : TangentSpace I y,
      mfderiv I 𝓘(ℝ, E) (ψ₀.transSubRight (ψ₀ x)) y (J y v) =
        J₀ (mfderiv I 𝓘(ℝ, E) (ψ₀.transSubRight (ψ₀ x)) y v) := by
    intro y hy v
    simp only [← mvfderiv_eq_mfderiv_apply, PartialDiffeomorph.mvfderiv_transSubRight]
    simp only [mvfderiv_eq_mfderiv_apply]
    exact hψ₀ y (by simpa using hy) v
  -- Then follow the inverse `L` of the derivative of `ψ₀` at `x`.
  obtain ⟨e, he⟩ := ψ₀.isInvertible_mfderiv hn hx
  let L : E ≃L[ℝ] E := e.symm
  set ψ := ψ₀.transAffine (ψ₀ x) L
  have hx' : x ∈ ψ.source := by simpa [ψ] using hx
  have hd : mfderiv I 𝓘(ℝ, E) ψ x = ContinuousLinearMap.id ℝ E := by
    ext v
    have h := congrArg (· v) (ψ₀.mvfderiv_transAffine (ψ₀ x) L x)
    simp only [mvfderiv_eq_mfderiv_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ← he] at h
    exact h.trans (e.symm_apply_apply v)
  -- `ψ` is `ψ₀.transSubRight (ψ₀ x)` followed by `L`, by definition of `transAffine`.
  have h₂ : ∀ y ∈ ψ.source, ∀ v : TangentSpace I y,
      mfderiv I 𝓘(ℝ, E) ψ y (J y v) = J₀.transport L.toLinearEquiv (mfderiv I 𝓘(ℝ, E) ψ y v) := by
    rw [show ψ = (ψ₀.transSubRight (ψ₀ x)).trans L.toDiffeomorph.toPartialDiffeomorph from
      ψ₀.transAffine_def (ψ₀ x) L]
    exact J.mfderiv_trans_toDiffeomorph_apply_eq_transport h₁ L
  have hJx (w : E) : J₀.transport L.toLinearEquiv w = J x w := by
    have h := h₂ x hx' w
    rw [hd] at h
    -- `h` applies `ContinuousLinearMap.id` to vectors of `T_x M`, a type synonym of `E` that
    -- `rw [ContinuousLinearMap.id_apply]` does not match, so `id` is reduced by `exact`.
    exact h.symm
  refine ⟨ψ, hx', by simp [ψ], hd ▸ (ψ.mdifferentiableAt hn hx').hasMFDerivAt,
    fun y hy v ↦ (h₂ y hy v).trans (hJx _)⟩

/-- **Integrability is invariant under pullback along local diffeomorphisms.** The pullback of an
integrable almost complex structure along a smooth local diffeomorphism is integrable. -/
theorem IsIntegrable.localPullback [FiniteDimensional ℝ E] {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold I' ∞ N] {q : M → N} (hq : IsLocalDiffeomorph I I' ∞ q)
    {K : SmoothAlmostComplexStructure I' N} (hK : K.IsIntegrable) :
    (localPullback hq K).IsIntegrable := by
  rw [isIntegrable_iff_mfderiv] at hK
  refine isIntegrable_of_forall_exists_isLocalDiffeomorphAt _ (G := E') fun x ↦ ?_
  obtain ⟨ψ, J₀, hx, hψ⟩ := hK (q x)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- The chart `ψ` of `N` at `q x`, read through `q`, carries the pullback to `J₀` near `x`.
  refine ⟨ψ ∘ q, q ⁻¹' ψ.source, J₀,
    hq.contMDiff.continuous.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hx),
    IsLocalDiffeomorphAt.comp (hf := hq x) (hg := ψ.isLocalDiffeomorphAt _ _ _ hx),
    fun y hy v ↦ ?_⟩
  have hqy : MDifferentiableAt I I' q y := (hq y).mdifferentiableAt hn
  rw [mfderiv_comp_apply y (ψ.mdifferentiableAt hn hy) hqy,
    mfderiv_comp_apply y (ψ.mdifferentiableAt hn hy) hqy, mfderiv_localPullback_apply, hψ _ hy]

/-- **Integrability is invariant under pullback.** The pullback of an integrable almost complex
structure along a diffeomorphism is integrable. -/
theorem IsIntegrable.pullback [FiniteDimensional ℝ E] {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold I' ∞ N] (h : M ≃ₘ⟮I, I'⟯ N) {J : SmoothAlmostComplexStructure I' N}
    (hJ : J.IsIntegrable) : (pullback h J).IsIntegrable := by
  rw [← localPullback_eq_pullback]
  exact hJ.localPullback h.isLocalDiffeomorph

/-- **The pushforward of an integrable structure is integrable.** Let `G` be a partial
diffeomorphism from a manifold `N` to a manifold `M` modelled on a finite-dimensional space, and
`K` an integrable smooth almost complex structure on `N`. On the target of `G`, the field that `G`
pushes forward from `K` is, read on the tangent spaces of the target, an integrable smooth almost
complex structure. -/
theorem _root_.PartialDiffeomorph.exists_isIntegrable_eq_pushforwardEndomorphism
    [FiniteDimensional ℝ E] {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] [IsManifold IN ∞ N] (G : PartialDiffeomorph IN I N M ∞)
    {K : SmoothAlmostComplexStructure IN N} (hK : K.IsIntegrable) :
    ∃ K' : SmoothAlmostComplexStructure I (Opens.mk G.target G.open_target),
      K'.IsIntegrable ∧ ∀ x v, K' x v = (Manifold.tangentSpaceOpenEquiv (I := I) x).symm
        (G.pushforwardEndomorphism K x (Manifold.tangentSpaceOpenEquiv (I := I) x v)) := by
  have hq : IsLocalDiffeomorph I IN ∞
      (fun y : Opens.mk G.target G.open_target ↦ G.toPartialEquiv.symm y) := by
    simpa using G.toDiffeomorphSourceTarget.symm.isLocalDiffeomorph_subtypeVal_comp
  exact ⟨_, hK.localPullback hq, localPullback_toDiffeomorphSourceTarget_symm_apply _ _ _⟩

/-- **Integrability on an open set is invariant under pullback along local diffeomorphisms.** If
the restriction of `K` to an open set `O` of `N` is integrable and `q : M → N` is a smooth local
diffeomorphism, then the restriction of the pullback `q^* K` to the preimage of `O` is
integrable. -/
theorem IsIntegrable.localPullback_restrictOpen [FiniteDimensional ℝ E] {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold I' ∞ N] {q : M → N} (hq : IsLocalDiffeomorph I I' ∞ q)
    {K : SmoothAlmostComplexStructure I' N} {O : Opens N} (hK : (K.restrictOpen O).IsIntegrable) :
    ((SmoothAlmostComplexStructure.localPullback hq K).restrictOpen
      (O.comap ⟨q, hq.contMDiff.continuous⟩)).IsIntegrable := by
  -- On the preimage `U` of `O`, the restriction of `q^* K` is the pullback of the restriction of
  -- `K` to `O` along the restriction `r : U → O` of `q`.
  set U := O.comap ⟨q, hq.contMDiff.continuous⟩
  set r : U → O := Set.MapsTo.restrict q U O fun _ hy ↦ hy
  have hr : IsLocalDiffeomorph I I' ∞ r := (hq.isLocalDiffeomorphOn _).mapsToRestrict _
  rw [(eq_localPullback_iff_isPseudoholomorphic hr (K.restrictOpen O)
    ((SmoothAlmostComplexStructure.localPullback hq K).restrictOpen U)).2 <|
    ((isPseudoholomorphic_localPullback hq K).isPseudoholomorphicOn U).mapsToRestrict _]
  exact hK.localPullback hr

variable {J} in
/-- **The pullback to the source of a partial diffeomorphism is integrable over the integrable
region.** Let `Ψ` be a partial diffeomorphism from `N` to `M`. If `J` is integrable on an open set
`U₀` of `M`, then the pullback of `J` to the source of `Ψ`, along the diffeomorphism from the
source onto the target followed by the inclusion of the target, is integrable on every open set
of the source that `Ψ` maps into `U₀`. -/
theorem isIntegrable_restrictOpen_localPullback_toDiffeomorphSourceTarget {EN HN N : Type*}
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
    (Ψ : PartialDiffeomorph IN I N M ∞) {U₀ : Opens M} (hJ : (J.restrictOpen U₀).IsIntegrable)
    {O : Opens (⟨Ψ.source, Ψ.open_source⟩ : Opens N)} (hO : ∀ z ∈ O, Ψ z ∈ U₀) :
    ((localPullback Ψ.toDiffeomorphSourceTarget.isLocalDiffeomorph_subtypeVal_comp J).restrictOpen
      O).IsIntegrable :=
  (hJ.localPullback_restrictOpen _).restrictOpen_of_le fun z hz ↦ by
    rw [Opens.mem_comap, ContinuousMap.coe_mk, Ψ.toDiffeomorphSourceTarget_apply_coe]
    exact hO z hz

variable {J} in
/-- **The pushforward of an integrable structure is integrable on the image of an open set.** Let
`G` be a partial diffeomorphism from `N` to `M`, `K` a structure on `N` whose restriction to an
open set `O₁` is integrable, and `J` a structure on `M` for which the differential of `G` is
complex linear from `K` at every point of `G.source ∩ O₁`. Then the restriction of `J` to every
open set of `M` inside `G '' (O₁ ∩ G.source)` is integrable. -/
theorem isIntegrable_restrictOpen_of_subset_image {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] [IsManifold IN ∞ N] (G : PartialDiffeomorph IN I N M ∞)
    {K : SmoothAlmostComplexStructure IN N} {O₁ : Opens N}
    (hJ : ∀ z ∈ G.source ∩ O₁, ∀ v : TangentSpace IN z,
      mfderiv IN I G z (K z v) = J (G z) (mfderiv IN I G z v))
    (hK : (K.restrictOpen O₁).IsIntegrable) {O : Opens M}
    (hO : (O : Set M) ⊆ G '' (O₁ ∩ G.source)) :
    (J.restrictOpen O).IsIntegrable := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine J.isIntegrable_restrictOpen_of_forall_exists_partialDiffeomorph (G := EN)
    fun y hy ↦ ?_
  obtain ⟨z, ⟨hzO, hzG⟩, rfl⟩ := hO hy
  obtain ⟨ψ, J₀, hzψ, hψO, hψ⟩ := hK.exists_partialDiffeomorph_of_restrictOpen hzO
  -- The chart `ψ ∘ G⁻¹`, in which `J` is `J₀`.
  refine ⟨G.symm.trans ψ, J₀, ?_, fun w hw u ↦ ?_⟩
  · rw [PartialDiffeomorph.trans_source]
    exact ⟨G.map_source hzG, by simpa [G.left_inv hzG] using hzψ⟩
  rw [PartialDiffeomorph.trans_source] at hw
  obtain ⟨hwG, hwψ⟩ := hw
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ G.source, G x = w := ⟨G.symm w, G.map_target hwG, G.right_inv hwG⟩
  have hxψ : x ∈ ψ.source := by simpa [G.left_inv hx] using hwψ
  obtain ⟨v, rfl⟩ := (G.isInvertible_mfderiv hn hx).surjective u
  rw [← hJ x ⟨hx, hψO hxψ⟩, G.mfderiv_symm_trans_apply_mfderiv_apply ψ hn hx hxψ,
    G.mfderiv_symm_trans_apply_mfderiv_apply ψ hn hx hxψ]
  exact hψ x hxψ v

/-- **Integrability on an open set descends along local diffeomorphisms.** Let `q : M → N` be a
smooth local diffeomorphism and `O` an open set of `N` inside the range of `q`. If the restriction
of the pullback `q^* K` to the preimage of `O` is integrable, then so is the restriction of `K` to
`O`. -/
theorem IsIntegrable.of_localPullback_restrictOpen [FiniteDimensional ℝ E] {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold I' ∞ N] {q : M → N} (hq : IsLocalDiffeomorph I I' ∞ q)
    {K : SmoothAlmostComplexStructure I' N} {O : Opens N}
    (hK : ((SmoothAlmostComplexStructure.localPullback hq K).restrictOpen
      (O.comap ⟨q, hq.contMDiff.continuous⟩)).IsIntegrable)
    (hO : (O : Set N) ⊆ Set.range q) : (K.restrictOpen O).IsIntegrable := by
  refine K.isIntegrable_restrictOpen_of_forall_exists_partialDiffeomorph (G := E') fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := hO hx
  -- Near `q y`, the inverse `G` of a local inverse of `q` is a partial diffeomorphism that agrees
  -- with `q` on its source, and `K` is integrable on the part of `O` in its target.
  set G := (hq y).localInverse.symm
  have hGq : Set.EqOn q G G.source := (hq y).eqOn_localInverse_symm
  have hJ : ∀ z ∈ G.source ∩ O.comap ⟨q, hq.contMDiff.continuous⟩, ∀ v : TangentSpace I z,
      mfderiv I I' G z (SmoothAlmostComplexStructure.localPullback hq K z v) =
        K (G z) (mfderiv I I' G z v) := by
    intro z hz v
    have hd : mfderiv I I' G z = mfderiv I I' q z :=
      Filter.EventuallyEq.mfderiv_eq <|
        Filter.eventually_of_mem (G.open_source.mem_nhds hz.1) fun w hw ↦ (hGq hw).symm
    rw [hd, ← hGq hz.1]
    exact mfderiv_localPullback_apply hq K z v
  have hsub : ((O ⊓ ⟨G.target, G.open_target⟩ : Opens N) : Set N) ⊆
      G '' (O.comap ⟨q, hq.contMDiff.continuous⟩ ∩ G.source) := by
    rintro z ⟨hzO, hzG⟩
    have hz : z ∈ (hq y).localInverse.source := hzG
    have hw : (hq y).localInverse z ∈ G.source := (hq y).localInverse.map_source hz
    have hqw : q ((hq y).localInverse z) = z := (hq y).localInverse_right_inv hz
    refine ⟨(hq y).localInverse z, ⟨?_, hw⟩, (hGq hw).symm.trans hqw⟩
    rw [SetLike.mem_coe, Opens.mem_comap, ContinuousMap.coe_mk, hqw]
    exact hzO
  obtain ⟨ψ, J₀, hxψ, -, hψ⟩ :=
    (isIntegrable_restrictOpen_of_subset_image (J := K) G hJ hK
      hsub).exists_partialDiffeomorph_of_restrictOpen (x := q y)
      ⟨hx, (hq y).localInverse_mem_source⟩
  exact ⟨ψ, J₀, hxψ, hψ⟩

/-- **Integrability on an open set is invariant under pullback.** If the restriction of `J` to an
open set `O` of `N` is integrable, and a diffeomorphism `h : M → N` maps an open set `U` of `M`
into `O`, then the restriction of the pullback `h^* J` to `U` is integrable. -/
theorem IsIntegrable.pullback_restrictOpen_of_mapsTo [FiniteDimensional ℝ E] {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold I' ∞ N] (h : M ≃ₘ⟮I, I'⟯ N) {J : SmoothAlmostComplexStructure I' N}
    {O : Opens N} (hJ : (J.restrictOpen O).IsIntegrable) {U : Opens M}
    (hU : Set.MapsTo h U O) :
    ((SmoothAlmostComplexStructure.pullback h J).restrictOpen U).IsIntegrable := by
  rw [← localPullback_eq_pullback]
  exact (hJ.localPullback_restrictOpen h.isLocalDiffeomorph).restrictOpen_of_le fun _ hx ↦ hU hx

end Chart

section ModelSpace

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- On a manifold modelled on a normed space `E` itself, `J` is integrable when every point lies
in the source of a chart of the smooth maximal atlas whose derivative carries `J` to a fixed
linear complex structure of `E` at every point of its source. -/
theorem isIntegrable_of_forall_mem_maximalAtlas {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    (h : ∀ x : M, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, x ∈ e.source ∧
      ∃ J₀ : AlmostComplexStructure E, ∀ y ∈ e.source, ∀ v : TangentSpace 𝓘(ℝ, E) y,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y (J y v) = J₀ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v)) :
    J.IsIntegrable :=
  isIntegrable_of_forall_exists_isLocalDiffeomorphAt J fun x ↦
    let ⟨e, he, hx, J₀, hJ⟩ := h x
    ⟨e, e.source, J₀, e.open_source.mem_nhds hx, e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hx,
      hJ⟩

end ModelSpace

section Constant

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J₀ : E →L[ℝ] E)

/-- The constant section `J₀` of the tangent bundle, for a linear complex structure `J₀` of the
model space with which all tangent coordinate changes commute, as a smooth almost complex
structure. -/
def ofTangentCoordChange (hJ₀ : ∀ v, J₀ (J₀ v) = -v)
    (h : ∀ {x y z : M}, z ∈ (chartAt H x).source ∩ (chartAt H y).source → ∀ v : E,
      tangentCoordChange I x y z (J₀ v) = J₀ (tangentCoordChange I x y z v)) :
    SmoothAlmostComplexStructure I M where
  toEndomorphism :=
    ⟨fun _ ↦ J₀, TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
      (V := TangentSpace I) (W := TangentSpace I) (c := fun _ ↦ J₀) fun _ _ hx _ ↦ by
        rw [TangentBundle.trivializationAt_baseSet] at hx
        simpa only [inTangentCoordinates, id_eq] using
          SymplecticGeometry.inTangentCoordinates_const I J₀ hx (h ⟨mem_chart_source H _, hx⟩)⟩
  square_neg _ := ContinuousLinearMap.ext hJ₀

variable {I J₀}

theorem ofTangentCoordChange_apply {hJ₀ : ∀ v, J₀ (J₀ v) = -v}
    {h : ∀ {x y z : M}, z ∈ (chartAt H x).source ∩ (chartAt H y).source → ∀ v : E,
      tangentCoordChange I x y z (J₀ v) = J₀ (tangentCoordChange I x y z v)} (x : M)
    (v : TangentSpace I x) :
    ofTangentCoordChange I J₀ hJ₀ h x v = J₀ v :=
  (rfl)

/-- The almost complex structure `ofTangentCoordChange` is `J₀` on every tangent space, as an
endomorphism. -/
theorem toEndomorphism_ofTangentCoordChange {hJ₀ : ∀ v, J₀ (J₀ v) = -v}
    {h : ∀ {x y z : M}, z ∈ (chartAt H x).source ∩ (chartAt H y).source → ∀ v : E,
      tangentCoordChange I x y z (J₀ v) = J₀ (tangentCoordChange I x y z v)} (x : M) :
    (ofTangentCoordChange I J₀ hJ₀ h).toEndomorphism x =
      (J₀ : TangentSpace I x →L[ℝ] TangentSpace I x) :=
  ContinuousLinearMap.ext fun v ↦ ofTangentCoordChange_apply x v

/-- In the tangent coordinates of the chart at any point `x₀`, the almost complex structure
`ofTangentCoordChange` is `J₀` on the whole chart domain. -/
theorem inTangentCoordinates_ofTangentCoordChange {hJ₀ : ∀ v, J₀ (J₀ v) = -v}
    {h : ∀ {x y z : M}, z ∈ (chartAt H x).source ∩ (chartAt H y).source → ∀ v : E,
      tangentCoordChange I x y z (J₀ v) = J₀ (tangentCoordChange I x y z v)} {x₀ x : M}
    (hx : x ∈ (chartAt H x₀).source) :
    inTangentCoordinates I I id id
        (fun x ↦ (ofTangentCoordChange I J₀ hJ₀ h).toEndomorphism x) x₀ x = J₀ :=
  SymplecticGeometry.inTangentCoordinates_const I J₀ hx (h ⟨mem_chart_source H _, hx⟩)

/-- On a manifold modelled on `E` itself, the constant structure `J₀` is integrable: in every
chart it is `J₀`. -/
theorem isIntegrable_ofTangentCoordChange [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (hJ₀ : ∀ v, J₀ (J₀ v) = -v)
    (h : ∀ {x y z : M}, z ∈ (chartAt E x).source ∩ (chartAt E y).source → ∀ v : E,
      tangentCoordChange 𝓘(ℝ, E) x y z (J₀ v) = J₀ (tangentCoordChange 𝓘(ℝ, E) x y z v)) :
    (ofTangentCoordChange 𝓘(ℝ, E) J₀ hJ₀ h).IsIntegrable :=
  isIntegrable_of_forall_mem_maximalAtlas fun x ↦
    ⟨chartAt E x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source E x,
      AlmostComplexStructure.ofContinuousLinearMap J₀ hJ₀, fun y hy v ↦ by
        rw [mfderiv_chartAt_eq_tangentCoordChange hy, ofTangentCoordChange_apply]
        exact (h ⟨mem_chart_source E y, hy⟩ v).trans
          (AlmostComplexStructure.ofContinuousLinearMap_apply J₀ hJ₀ _).symm⟩

end Constant

section ComplexManifold

open scoped TauCeti.ComplexManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- On every tangent space of a complex manifold, which is the model `E`, the almost complex
structure `ofComplexManifold E M` is that of `E` as a complex vector space. -/
theorem ofComplexManifold_apply_eq_ofComplexModule (x : M) (v : E) :
    ofComplexManifold E M x v = AlmostComplexStructure.ofComplexModule E v :=
  (ofComplexManifold_apply x v).trans (AlmostComplexStructure.ofComplexModule_apply v).symm

/-- **The almost complex structure of a complex manifold is integrable**: in every holomorphic
chart it is multiplication by `i`. -/
theorem isIntegrable_ofComplexManifold : (ofComplexManifold E M).IsIntegrable :=
  isIntegrable_of_forall_mem_maximalAtlas fun x ↦
    ⟨chartAt E x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source E x,
      AlmostComplexStructure.ofComplexModule E, fun y hy v ↦ by
        -- The chart is holomorphic, so its real derivative carries `J` to multiplication by `i`.
        rw [SymplecticGeometry.mfderiv_chart_toEndomorphism_ofComplexManifold
          (IsManifold.chart_mem_maximalAtlas x) hy v]
        -- `(i • id) w` is `i • w` in `E`; `smul_apply` does not rewrite it, since `w` is typed as a
        -- tangent vector, which is a vector of `E` only by definition.
        exact (AlmostComplexStructure.ofComplexModule_apply (V := E) _).symm⟩

end ComplexManifold

section Surface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) M}

/-- On a surface modelled on `𝓘(ℝ, ℂ)`, a smooth almost complex structure is integrable if and
only if every point lies in the source of an isothermal chart of the smooth maximal atlas.

Both sides hold for every such structure: the left-hand side by `isIntegrable_of_finrank_eq_two`
(in `Complex/Isothermal.lean`), the right-hand side by Tau Ceti's `exists_isIsothermalChart` and
`IsIsothermalChart.mem_maximalAtlas_infty`. What the theorem adds
is the backward direction: isothermal charts of the smooth maximal atlas around every point make
the structure integrable. -/
theorem isIntegrable_iff_forall_exists_isIsothermalChart :
    j.IsIntegrable ↔ ∀ x : M, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ M,
      IsIsothermalChart j e ∧ x ∈ e.source := by
  refine ⟨fun _ x ↦ ?_, fun h ↦ isIntegrable_of_forall_mem_maximalAtlas fun x ↦ ?_⟩
  · -- Every point lies in a smooth isothermal chart, integrable or not.
    obtain ⟨e, he, hx⟩ := j.exists_isIsothermalChart x
    exact ⟨e, he.mem_maximalAtlas_infty, he, hx⟩
  · obtain ⟨e, he, hj, hx⟩ := h x
    exact ⟨e, he, hx, AlmostComplexStructure.ofComplexModule ℂ, fun y hy v ↦
      (hj.mfderiv_apply_commute hy v).trans (ofComplexManifold_apply_eq_ofComplexModule _ _)⟩

end Surface

end SmoothAlmostComplexStructure

namespace AlmostComplexStructure

section ConstSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A constant structure on a normed space is integrable.** On a normed space `E`, the smooth
almost complex structure that is a fixed linear complex structure `J₀` of `E` at every point is
integrable: in the identity chart it is `J₀`. -/
theorem isIntegrable_constSmooth (J₀ : AlmostComplexStructure E) : J₀.constSmooth.IsIntegrable :=
  SmoothAlmostComplexStructure.isIntegrable_of_forall_mem_maximalAtlas fun x ↦
    ⟨chartAt E x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source E x, J₀, fun y _ v ↦ by
      rw [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, mfderiv_id,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
      -- `v` lies in the tangent space at `y`, which is `E` by definition.
      exact constSmooth_apply J₀ y v⟩

end ConstSmooth

end AlmostComplexStructure

section ComplexManifold

open scoped TauCeti.ComplexManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Every chart `e` of the maximal `Cⁿ` atlas of a complex manifold `M`, for `n ≠ 0`, is
pseudoholomorphic on its source, from the almost complex structure of `M` to that of the model
`E`. -/
theorem isPseudoholomorphicOn_ofComplexManifold_of_mem_maximalAtlas {n : WithTop ℕ∞}
    [IsManifold 𝓘(ℂ, E) n M] {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) n M) (hn : n ≠ 0) :
    IsPseudoholomorphicOn (SmoothAlmostComplexStructure.ofComplexManifold E M)
      (SmoothAlmostComplexStructure.ofComplexManifold E E) e e.source :=
  isPseudoholomorphicOn_ofComplexManifold_iff.2
    ((contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn hn)

/-- If `G` acts on a complex manifold `M` by holomorphic maps, every `g : G` acts by a
pseudoholomorphic map for the almost complex structure of `M`. -/
theorem isPseudoholomorphic_const_smul {G : Type*} [SMul G M]
    [ContMDiffConstSMul 𝓘(ℂ, E) 1 G M] (g : G) :
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold E M)
      (SmoothAlmostComplexStructure.ofComplexManifold E M) (g • ·) :=
  isPseudoholomorphic_ofComplexManifold_iff.2
    ((contMDiff_const_smul (I := 𝓘(ℂ, E)) (n := 1) g).mdifferentiable one_ne_zero)

/-- If a group `G` acts on a complex manifold `M` by holomorphic maps, and the action is jointly
`Cⁿ` over `ℝ`, then for each `g : G` the diffeomorphism `Diffeomorph.smul I 𝓘(ℝ, E) n g`,
`x ↦ g • x`, is pseudoholomorphic for the almost complex structure of `M`. -/
theorem isPseudoholomorphic_diffeomorphSmul {F H : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {G : Type*}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [MulAction G M] {n : WithTop ℕ∞}
    [ContMDiffSMul I 𝓘(ℝ, E) n G M] [ContMDiffConstSMul 𝓘(ℂ, E) 1 G M] (g : G) :
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold E M)
      (SmoothAlmostComplexStructure.ofComplexManifold E M) (Diffeomorph.smul I 𝓘(ℝ, E) n g) :=
  (funext (Diffeomorph.smul_apply (I := I) (I' := 𝓘(ℝ, E)) (n := n) (M := M) g)) ▸
    isPseudoholomorphic_const_smul g

end ComplexManifold

end TauCeti
