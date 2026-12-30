/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BoxTransition
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Reading
public import SymplecticGeometry.Analysis.Normed.Operator.LipschitzFamily
import SymplecticGeometry.Dynamics.Flow.Chart
import SymplecticGeometry.Analysis.Normed.Group.Prod
import SymplecticGeometry.LinearAlgebra.Projection

/-!
# One box followed by the transition to the next, for a family of entrance discs

Let `f` be a `C²` function on a compact boundaryless manifold with a Riemannian metric whose
negative gradient is Morse–Smale, `c` a critical point with a box chart `B`, and `c'` a critical
point with a box chart `B'`. Take an orbit of the negative gradient flow `φ` from a point `z` of
the unstable factor of `B` to a point `z'` of the stable factor of `B'`, in time `T`. This file
combines two earlier results:

* the exits of box `c` of a continuous family of entrance discs, `p ∈ Q`, form Lipschitz graphs
  `h p τ` over the unstable factor that tend to it as the gluing parameter `τ = e ^ (-t)` tends to
  `0`, uniformly in `p`, and are continuous in `(τ, p)`
  (`SymplecticGeometry.exists_homeomorph_closure_biUnion_boxGluingPairs_comp_negGradientFlow`,
  for `c` nondegenerate of index neither `0` nor the dimension);
* the transition `q' ∘ φ T ∘ q.symm` from box `c` to box `c'` carries a family of graphs tending
  to the unstable factor near `z` into entrance discs at `c'`, uniformly in the family
  (`exists_lipschitzOnWith_slice_image_graph_comp_negGradientFlow_comp_symm_uniform`).

The result, `SymplecticGeometry.exists_lipschitzOnWith_image_exits_comp_negGradientFlow`, takes
the exit graphs `h`, with the properties of them that the first result gives, as hypotheses, so
that the discs it gives are tied to the `h` the caller holds. It gives entrance discs at `c'`
indexed by the gluing parameter `τ ∈ [0, τ₀]`, the member `p ∈ Q` and a point `s` of a ball of
the slice space: one Lipschitz constant for all of them, which may be any constant above the
slope of the linear slices of the tangent image of the unstable factor, continuity in all the
variables, the disc of `s` being the part of the image of the exits that lies in the slice of
`s`, each point of a disc with `τ > 0` reached by `φ` from the entrance disc of `p` along an
orbit that stays in box `c`, and at `τ = 0` discs that do not depend on `p`, lie in the unstable
set of `c`, and meet the stable set of `c'` in points that a homeomorphism matches with the slice
ball. These are the entrance discs of the next box when one glues through several boxes.

These discs are maps `ker B'.P → range B'.P`, the coordinates in which the uniform box transition
works. The chains of `CornerModel/` and the gluing through one box take entrance discs as maps
`B'.unstable → B'.stable`, read on `M` by `B'.read`.
`SymplecticGeometry.exists_lipschitzOnWith_read_image_exits_comp_negGradientFlow` restates the
result for the discs carried to these factors by `B'.stableEquivRange` and `B'.unstableEquivKer`
(`SymplecticGeometry.NegGradientBoxChart.read_eq_symm_add`). It keeps the fact that the disc of
`s` lies in the slice of `s`, so that `s` is the projection of a disc point onto the slice space
along `C`: the parameter of a disc can be read off any of its points. It also gives the exit
coordinate at box `c` of each point of a disc, as a map `ν` that is continuous in all the
variables, also at `τ = 0`: the unstable coordinate, in `B`, of the point at time `-T` before the
disc point, which lies on the graph of `h p τ` by the first theorem. When one glues through
several boxes, this reads the exit of the earlier box off the entrance discs of the next one.
Conversely, `ν` takes every value near `z`, uniformly in `τ` and `p`, at slice and disc
coordinates as small as wanted: an exit near `z` is carried by the transition close to `z'`, and
the converse clause of the first theorem puts its image on the disc of its own slice coordinate.
The uniformity in `p` comes, as below, from that of the graphs `h p τ`.

Uniformity over `p` at `τ = 0` needs no finite cover of `Q`: the graphs `h p τ` tend to the
unstable factor uniformly in `p`, and the uniform box transition takes the whole family at once.
So no compactness of `Q` is needed. Compactness enters only for the size of the discs: over a
compact set `K ⊆ Q` of members, the discs near `τ = 0`, `s = 0` on a small ball stay in an open
set that contains the points `Γ' 0 p 0 0`, such as a ball around `0` whose radius is larger than
their norms (`SymplecticGeometry.exists_lipschitzOnWith_mapsTo_of_isCompact`), so they can serve
as the entrance discs of the next box in `CornerModel/ParamChains.lean`.

The step follows Tau Ceti's model of the gluing through two boxes,
`TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`
(`TauCeti.Analysis.Calculus.Morse.Gluing.Corner`), where the exits of the first box are carried
into the second by a transition map. There the transition is controlled through its strict
derivative, by `TauCeti.hasStrictFDerivAt_toLp_smul_smul`; here the Lipschitz control of the
uniform box transition takes its place.

## Main results

* `SymplecticGeometry.NegGradientBoxChart.ReadsInvariantSets`: the hypotheses on the box charts
  `B` and `B'`, that they read the unstable set of `c` and the stable set of `c'` on balls.
* `SymplecticGeometry.exists_lipschitzOnWith_image_exits_comp_negGradientFlow`: the entrance
  discs at `c'` obtained from the exits of box `c` of a family of entrance discs.
* `SymplecticGeometry.exists_lipschitzOnWith_read_image_exits_comp_negGradientFlow`: the same
  discs as maps `B'.unstable → B'.stable`, read on `M` by `B'.read`, with the continuous exit
  coordinate `ν` at box `c` of their points.
* `SymplecticGeometry.exists_lipschitzOnWith_mapsTo_of_isCompact`: over a compact set of
  members, jointly continuous discs whose points `Γ' 0 p 0 0` lie in an open set stay in it near
  `τ = 0`, `s = 0` on a small ball: the hypotheses on entrance discs in `CornerModel/`.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Filter Function Metric Set Topology TauCeti
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

namespace NegGradientBoxChart

variable {g} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c c' : M}

/-- **Box charts that read the invariant sets on balls.** For box charts `B` at `c` and `B'` at
`c'` and radii `ρ`, `ρ'`: the closed ball of radius `ρ` lies in the target of `B.q`, and a point
`w` of it is read from the unstable set of `c` exactly when `B.P w = 0`; the closed ball of
radius `ρ'` lies in the target of `B'.q`, and a point `w` of it is read from the stable set of
`c'` exactly when `w ∈ range B'.P`.

These are the hypotheses on the charts of the transition from box `c` to box `c'` in
`SymplecticGeometry.exists_lipschitzOnWith_image_exits_comp_negGradientFlow` and the theorems
built on it. -/
structure ReadsInvariantSets (B : NegGradientBoxChart g hf c) (B' : NegGradientBoxChart g hf c')
    (ρ ρ' : ℝ) : Prop where
  closedBall_ρ_subset : closedBall (0 : E) ρ ⊆ B.q.target
  mem_unstableSet_iff : ∀ w ∈ closedBall (0 : E) ρ,
    (B.q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c ↔ B.P w = 0)
  closedBall_ρ'_subset : closedBall (0 : E) ρ' ⊆ B'.q.target
  mem_stableSet_iff : ∀ w ∈ closedBall (0 : E) ρ',
    (B'.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c' ↔ w ∈ range B'.P)

namespace ReadsInvariantSets

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {B : NegGradientBoxChart g hf c}
  {B' : NegGradientBoxChart g hf c'} {ρ ρ' r : ℝ}

/-- If `B` reads the unstable set of `c` on the ball of radius `ρ`, and `B.addL` maps the box of
radius `r` into that ball, then `B` reads the unstable set of `c` on its unstable factor in that
box. -/
theorem unstableSetOnFactor (hB : B.ReadsInvariantSets B' ρ ρ')
    (hr : MapsTo B.addL (closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r)
      (closedBall (0 : E) ρ)) :
    B.UnstableSetOnFactor r :=
  B.unstableSetOnFactor_of_mapsTo hr fun w hw ↦ (hB.mem_unstableSet_iff w hw).1

/-- If `B'` reads the stable set of `c'` on the ball of radius `ρ'`, and `B'.addL` maps the box
of radius `r` into that ball, then `B'` reads the stable set of `c'` on its stable factor in that
box. -/
theorem stableSetOnFactor (hB : B.ReadsInvariantSets B' ρ ρ')
    (hr : MapsTo B'.addL (closedBall (0 : B'.stable) r ×ˢ closedBall (0 : B'.unstable) r)
      (closedBall (0 : E) ρ')) :
    B'.StableSetOnFactor r :=
  B'.stableSetOnFactor_of_mapsTo hr fun w hw ↦ (hB.mem_stableSet_iff w hw).1

/-- If `B` reads the unstable set of `c` on the ball of radius `ρ`, and `B.addL` maps the box of
radius `r` into that ball, then `B` reads the unstable factor of that box into the unstable set of
`c`. -/
theorem unstableFactorInUnstableSet (hB : B.ReadsInvariantSets B' ρ ρ')
    (hr : MapsTo B.addL (closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r)
      (closedBall (0 : E) ρ)) :
    B.UnstableFactorInUnstableSet r := (B.unstableFactorInUnstableSet_def r).2 fun y hy ↦ by
  rw [read_def]
  exact (hB.mem_unstableSet_iff _ (hr (Prod.zero_mk_mem_closedBall_prod_iff.2
    (mem_closedBall_zero_iff.1 hy)))).2 ((B.P_addL_eq_zero_iff _).2 rfl)

/-- If `B'` reads the stable set of `c'` on the ball of radius `ρ'`, and `B'.addL` maps the box
of radius `r` into that ball, then `B'` reads the stable factor of that box into the stable set
of `c'`. -/
theorem stableFactorInStableSet (hB : B.ReadsInvariantSets B' ρ ρ')
    (hr : MapsTo B'.addL (closedBall (0 : B'.stable) r ×ˢ closedBall (0 : B'.unstable) r)
      (closedBall (0 : E) ρ')) :
    B'.StableFactorInStableSet r := (B'.stableFactorInStableSet_def r).2 fun x hx ↦ by
  rw [read_def]
  exact (hB.mem_stableSet_iff _ (hr (Prod.mk_zero_mem_closedBall_prod_iff.2
    (mem_closedBall_zero_iff.1 hx)))).2 ((B'.addL_mem_range_iff _).2 rfl)

end ReadsInvariantSets

end NegGradientBoxChart

/-- **One box followed by the transition to the next, uniformly over a family of entrance
discs.** Let the negative gradient of `f` be Morse–Smale, `c` and `c'` critical points with box
charts `B` and `B'`, the factors of `B` normed by a Riemannian structure on `M`. Let `ρ`, `ρ'` be
radii such that the closed balls of these radii lie in the targets of `B.q` and `B'.q`, and, read
in these charts, the unstable set of `c` is `ker B.P` on the first ball and the stable set of `c'`
is `range B'.P` on the second (`NegGradientBoxChart.ReadsInvariantSets`).

Let `δ`, `ρ₀`, `T₀` be reals, `γ p`, `p ∈ Q`, a family of maps `B.unstable → B.stable` (the
entrance discs of box `c`), `Φ` a flow on `B.stable × B.unstable` and `h p τ` maps
`B.unstable → B.stable` with the following properties, which
`exists_homeomorph_closure_biUnion_boxGluingPairs_comp_negGradientFlow` gives for its `Φ` (the
negative gradient flow read in `B`) and its exit graphs `h`, for the Riemannian structure of `g`:
the maps `h p τ` are `δ'`-Lipschitz and bounded by `δ'` on the ball of radius `δ` for all `τ ≥ 0`
near `0`, uniformly in `p ∈ Q`, for every `δ' > 0`; `h` is continuous in `(τ, p, v)` on
`[0, e ^ (-T₀)] × Q × closedBall 0 δ`; and for `0 < τ ≤ e ^ (-T₀)` each point `(h p τ v, v)`,
`‖v‖ ≤ δ`, is the point at time `-log τ` of the orbit of a point `(γ p w₀, w₀)`, `‖w₀‖ ≤ ρ₀`, an
orbit that stays in the box `‖x.1‖, ‖x.2‖ ≤ δ` over `[0, -log τ]`, where `Φ` reads the flow.

Let `z ∈ B.unstable` with `‖z‖ < δ`, whose reading `z₁` in `E` has norm less than `ρ`, let
`z' ∈ range B'.P` with `‖z'‖ < ρ'`, and `T` with `φ T (B.q.symm z₁) = B'.q.symm z'`. Let `Ψ`, `V`
and `C` be the transition in the two products, the image of `ker B.P` under its derivative, and a
complement of the slice space `W = {x | (x, 0) ∈ V}`, as in
`exists_lipschitzOnWith_slice_image_graph_comp_negGradientFlow_comp_symm_uniform`, and write
`k τ p u = B.stableEquivRange (h p τ (B.unstableEquivKer.symm u))` for the exit graphs read in
`range B.P × ker B.P`. Then there is a linear map `σ : ker B'.P →L[ℝ] range B'.P`, with values
in `C` and graph `{(σ w, w)}` in `V`, such that for every `L > ‖σ‖` there are `τ₀ > 0`, radii
`ρ₁, δ₁ > 0` and maps `Γ τ p s : ker B'.P → range B'.P`, for `s ∈ W`, such that for
`τ ∈ [0, τ₀]`, `p ∈ Q` and `s`, `w` in the balls of radius `δ₁`:

* each `Γ τ p s` is `L`-Lipschitz on the ball of radius `δ₁`, and `Γ` is continuous in
  `(τ, p, s, w)`;
* `Γ τ p s w - z' - s ∈ C`: the disc of `s` lies in the slice of `s`;
* conversely, for `u` within `ρ₁` of `B.unstableEquivKer z`, if the image `Ψ (k τ p u, u)` of an
  exit lies in the slice of `s` and its second component `w'` has norm at most `δ₁`, then it is
  the point `(Γ τ p s w', w')` of the disc of `s`;
* for `τ > 0`, the point `B'.q.symm (Γ τ p s w + w)` is `φ T` of an exit
  `B.read (h p τ v, v)`, `‖v‖ ≤ δ`, of box `c` with `B.addL (h p τ v, v)` in the target of
  `B.q`, and that exit is the point at time
  `-log τ` of the orbit from a point `B.read (γ p w₀, w₀)`, `‖w₀‖ ≤ ρ₀`, of the
  entrance disc of `p`, an orbit that stays in the box `B.read y`,
  `‖y.1‖, ‖y.2‖ ≤ δ`, over `[0, -log τ]`;
* for every `τ ∈ [0, τ₀]`, `τ = 0` included, `Γ τ p s w + w` lies in the target of `B'.q`, and
  `B'.q.symm (Γ τ p s w + w)` is `φ T` of a point `B.read (h p τ v, v)`, `‖v‖ ≤ δ`, of the
  graph of `h p τ` with `B.addL (h p τ v, v)` in the target of `B.q`;
* at `τ = 0`, `Γ 0 p` does not depend on `p ∈ Q`, the points `B'.q.symm (Γ 0 p s w + w)` lie in
  the unstable set of `c`, and `B'.q.symm (Γ 0 p s 0)` lies in the stable set of `c'`; moreover
  `s ↦ Γ 0 p s 0` is a homeomorphism from the ball of radius `δ₁` of `W` onto the points `x` with
  `(x, 0)` in the image under `Ψ` of `{0} × closedBall (B.unstableEquivKer z) ρ₁` and with
  `C`-component of `x - z'` of norm at most `δ₁`. -/
theorem exists_lipschitzOnWith_image_exits_comp_negGradientFlow
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hMS : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c c' : M}
    (hc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f c = 0) (hc' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f c' = 0)
    (B : NegGradientBoxChart g hf c) (B' : NegGradientBoxChart g hf c') {ρ ρ' : ℝ}
    (hB : B.ReadsInvariantSets B' ρ ρ')
    {δ ρ₀ T₀ : ℝ} {X : Type*} [TopologicalSpace X] {Q : Set X} {γ : X → B.unstable → B.stable}
    {Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable} {h : X → ℝ → B.unstable → B.stable}
    (hsmall : EventuallyFlatOn (𝓝[≥] 0) Q (fun τ p ↦ h p τ) (closedBall 0 δ))
    (hjoint : ContinuousOn (fun x : (ℝ × X) × B.unstable ↦ h x.1.2 x.1.1 x.2)
      ((Icc 0 (Real.exp (-T₀)) ×ˢ Q) ×ˢ closedBall 0 δ))
    (hexit : ∀ p ∈ Q, ∀ τ ∈ Ioc 0 (Real.exp (-T₀)), ∀ v ∈ closedBall (0 : B.unstable) δ,
      ∃ w ∈ closedBall (0 : B.unstable) ρ₀,
        (∀ u ∈ Icc 0 (-Real.log τ),
          Φ u (γ p w, w) ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ ∧
          negGradientFlow g hf u (B.read (γ p w, w)) ∈ B.q.source ∧
          negGradientFlow g hf u (B.read (γ p w, w)) = B.read (Φ u (γ p w, w))) ∧
        negGradientFlow g hf (-Real.log τ) (B.read (γ p w, w)) = B.read (h p τ v, v))
    {z : B.unstable} (hzδ : ‖z‖ < δ) (hzρ : ‖(B.unstableEquivKer z : E)‖ < ρ)
    {z' : E} (hz' : ‖z'‖ < ρ') (hPz' : z' ∈ range B'.P) {T : ℝ}
    (hT : negGradientFlow g hf T (B.q.symm (B.unstableEquivKer z)) = B'.q.symm z')
    {Ψ : LinearMap.range (B.P : E →ₗ[ℝ] E) × LinearMap.ker (B.P : E →ₗ[ℝ] E) →
      LinearMap.range (B'.P : E →ₗ[ℝ] E) × LinearMap.ker (B'.P : E →ₗ[ℝ] E)}
    (hΨ : ∀ x, Ψ x = B'.rangeProdKerEquiv.symm
        ((B'.q ∘ negGradientFlow g hf T ∘ B.q.symm)
          (B.rangeProdKerEquiv x)))
    {V : Submodule ℝ (LinearMap.range (B'.P : E →ₗ[ℝ] E) × LinearMap.ker (B'.P : E →ₗ[ℝ] E))}
    (hV : V = B.transportedTangent B' T (B.unstableEquivKer z))
    {C : Submodule ℝ (LinearMap.range (B'.P : E →ₗ[ℝ] E))}
    (hC : IsCompl (V.comap (LinearMap.inl ℝ _ _)) C) :
    ∃ σ : LinearMap.ker (B'.P : E →ₗ[ℝ] E) →L[ℝ] LinearMap.range (B'.P : E →ₗ[ℝ] E),
    (∀ w, σ w ∈ C ∧ (σ w, w) ∈ V) ∧
    ∀ L > ‖σ‖₊, ∃ τ₀ > (0 : ℝ), ∃ ρ₁ > (0 : ℝ), ∃ δ₁ > (0 : ℝ),
      ∃ Γ : ℝ → X → V.comap (LinearMap.inl ℝ _ _) → LinearMap.ker (B'.P : E →ₗ[ℝ] E) →
        LinearMap.range (B'.P : E →ₗ[ℝ] E),
      (∀ τ ∈ Icc 0 τ₀, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
        LipschitzOnWith L (Γ τ p s) (closedBall 0 δ₁)) ∧
      ContinuousOn (fun x : (ℝ × X) × V.comap (LinearMap.inl ℝ _ _) ×
          LinearMap.ker (B'.P : E →ₗ[ℝ] E) ↦ Γ x.1.1 x.1.2 x.2.1 x.2.2)
        ((Icc 0 τ₀ ×ˢ Q) ×ˢ closedBall 0 δ₁ ×ˢ closedBall 0 δ₁) ∧
      (∀ τ ∈ Icc 0 τ₀, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
        ∀ w ∈ closedBall (0 : LinearMap.ker (B'.P : E →ₗ[ℝ] E)) δ₁,
        Γ τ p s w - ⟨z', hPz'⟩ - s ∈ C) ∧
      (∀ τ ∈ Icc 0 τ₀, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
        ∀ u ∈ closedBall (B.unstableEquivKer z) ρ₁,
        (Ψ (B.stableEquivRange (h p τ (B.unstableEquivKer.symm u)), u)).1 - ⟨z', hPz'⟩ - s ∈ C →
        (Ψ (B.stableEquivRange (h p τ (B.unstableEquivKer.symm u)), u)).2 ∈ closedBall 0 δ₁ →
        Γ τ p s (Ψ (B.stableEquivRange (h p τ (B.unstableEquivKer.symm u)), u)).2 =
          (Ψ (B.stableEquivRange (h p τ (B.unstableEquivKer.symm u)), u)).1) ∧
      (∀ τ ∈ Ioc 0 τ₀, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
        ∀ w ∈ closedBall (0 : LinearMap.ker (B'.P : E →ₗ[ℝ] E)) δ₁,
        ∃ v ∈ closedBall (0 : B.unstable) δ, B.addL (h p τ v, v) ∈ B.q.target ∧
          ∃ w₀ ∈ closedBall (0 : B.unstable) ρ₀,
          (∀ u ∈ Icc 0 (-Real.log τ),
            ∃ y ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
              negGradientFlow g hf u (B.read (γ p w₀, w₀)) = B.read y) ∧
          negGradientFlow g hf (-Real.log τ) (B.read (γ p w₀, w₀)) =
            B.read (h p τ v, v) ∧
          negGradientFlow g hf T (B.read (h p τ v, v)) =
            B'.q.symm ((Γ τ p s w : E) + w)) ∧
      (∀ p ∈ Q, ∀ p' ∈ Q, Γ 0 p = Γ 0 p') ∧
      (∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
        ∀ w ∈ closedBall (0 : LinearMap.ker (B'.P : E →ₗ[ℝ] E)) δ₁,
        B'.q.symm ((Γ 0 p s w : E) + w) ∈ Flow.unstableSet (negGradientFlow g hf) c ∧
          (w = 0 → B'.q.symm (Γ 0 p s w : E) ∈ Flow.stableSet (negGradientFlow g hf) c')) ∧
      (∀ p ∈ Q, ∃ G : closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁ ≃ₜ
          {x : LinearMap.range (B'.P : E →ₗ[ℝ] E) |
            (x, 0) ∈ Ψ '' ((fun u ↦ (0, u)) '' closedBall (B.unstableEquivKer z) ρ₁) ∧
              ‖Submodule.projectionOnto _ C hC (x - ⟨z', hPz'⟩)‖ ≤ δ₁},
        ∀ s, (G s : LinearMap.range (B'.P : E →ₗ[ℝ] E)) = Γ 0 p s 0) ∧
      (∀ τ ∈ Icc 0 τ₀, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
        ∀ w ∈ closedBall (0 : LinearMap.ker (B'.P : E →ₗ[ℝ] E)) δ₁,
        (Γ τ p s w : E) + w ∈ B'.q.target ∧ ∃ v ∈ closedBall (0 : B.unstable) δ,
          B.addL (h p τ v, v) ∈ B.q.target ∧
          negGradientFlow g hf T (B.read (h p τ v, v)) = B'.q.symm ((Γ τ p s w : E) + w)) := by
  set φ := negGradientFlow g hf
  set e := B.unstableEquivKer
  set z₁ : E := (e z : E)
  have hPz : B.P z₁ = 0 := LinearMap.mem_ker.1 (e z).property
  -- A ball around `z₁`, in the target of `B.q`, on which the time-`T` map lands in the source
  -- of `B'.q`.
  have hz₁t : z₁ ∈ B.q.target := hB.closedBall_ρ_subset (mem_closedBall_zero_iff.2 hzρ.le)
  obtain ⟨hTs, hFc, -, -⟩ := (negGradientFlow g hf).mem_source_and_continuousAt_comp_comp_symm hz₁t
    (hB.closedBall_ρ'_subset (mem_closedBall_zero_iff.2 hz'.le)) hT
  have hN : (φ T ∘ B.q.symm) ⁻¹' B'.q.source ∩ B.q.target ∈ 𝓝 z₁ :=
    inter_mem (hFc.preimage_mem_nhds (B'.q.open_source.mem_nhds hTs))
      (B.q.open_target.mem_nhds hz₁t)
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
  -- The radius `R` of the ball around `e z` in `ker B.P` on which the graphs are carried.
  set eL : LinearMap.ker (B.P : E →ₗ[ℝ] E) →L[ℝ] B.unstable := e.symm.toContinuousLinearMap
  set K : ℝ := ‖eL‖
  set R := min (r / 2) ((δ - ‖z‖) / (K + 1))
  have hK : 0 ≤ K := norm_nonneg eL
  have hR : 0 < R := lt_min (half_pos hr) (div_pos (sub_pos.2 hzδ) (by linarith))
  have hKR : K * R + dist z 0 ≤ δ := by
    have h1 : K * R ≤ K * ((δ - ‖z‖) / (K + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hK
    have h2 : K * ((δ - ‖z‖) / (K + 1)) ≤ (K + 1) * ((δ - ‖z‖) / (K + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (sub_pos.2 hzδ).le (by linarith))
    rw [mul_div_cancel₀ _ (by linarith)] at h2
    rw [dist_zero_right]
    linarith
  have hmaps : MapsTo e.symm (closedBall (e z) R) (closedBall 0 δ) := fun u hu ↦
    closedBall_subset_closedBall' hKR
      (by simpa [eL] using eL.lipschitzWith.mapsTo_closedBall (e z) R hu)
  -- The exit graphs read in `range B.P × ker B.P`.
  set k : ℝ → X → LinearMap.ker (B.P : E →ₗ[ℝ] E) → LinearMap.range (B.P : E →ₗ[ℝ] E) :=
    fun τ p u ↦ B.stableEquivRange (h p τ (e.symm u))
  have hkc : ∀ u ∈ closedBall (⟨z₁, hPz⟩ : LinearMap.ker (B.P : E →ₗ[ℝ] E)) R,
      ContinuousOn (fun x : ℝ × X ↦ k x.1 x.2 u) (Icc 0 (Real.exp (-T₀)) ×ˢ Q) := fun u hu ↦
    B.stableEquivRange.continuous.comp_continuousOn
      (hjoint.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hmaps hu⟩)
  have hk : EventuallyFlatOn (𝓝[≥] 0) Q k (closedBall ⟨z₁, hPz⟩ R) := by
    simpa only [ContinuousLinearEquiv.coe_coe, eL, k, comp_def] using
      hsmall.comp (B.stableEquivRange : B.stable →L[ℝ] LinearMap.range (B.P : E →ₗ[ℝ] E))
        eL.lipschitzWith.lipschitzOnWith hmaps
  obtain ⟨σ, hσ, H⟩ :=
    exists_lipschitzOnWith_slice_image_graph_comp_negGradientFlow_comp_symm_uniform g hMS hf
      hc hc' B.isIdempotentElem_P B'.isIdempotentElem_P B.mem_maximalAtlas_one
      B'.mem_maximalAtlas_one hB.closedBall_ρ_subset
      hB.mem_unstableSet_iff hB.closedBall_ρ'_subset hB.mem_stableSet_iff hzρ hPz hz' hPz' hT
      (Ψ := Ψ) (fun x ↦ by rw [hΨ, B'.rangeProdKerEquiv_def, B.rangeProdKerEquiv_def])
      (by rw [hV, B.transportedTangent_def, B'.rangeProdKerEquiv_def]) hC hR
      (Real.exp_pos (-T₀)) hkc hk
  refine ⟨σ, hσ, fun L hL ↦ ?_⟩
  obtain ⟨ρ₁, hρ₁, hρ₁R, δ₁, hδ₁, τ₀, hτ₀, Γ, hΓL, hΓ, hΓconv, hΓc, hΓ0, hΓu, hΓhomeo⟩ :=
    H L hL
  -- For small `τ` the graphs stay within `r / 4` of `ker B.P`.
  obtain ⟨ε, hε, hεk⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    (hk.eventually_norm_le (by linarith : (0 : ℝ) < r / 4))
  set τ₂ := min (min τ₀ (ε / 2)) (Real.exp (-T₀))
  have hτ₂ : 0 < τ₂ := lt_min (lt_min hτ₀ (half_pos hε)) (Real.exp_pos _)
  have hτ₂₀ : Icc 0 τ₂ ⊆ Icc 0 τ₀ :=
    Icc_subset_Icc_right ((min_le_left _ _).trans (min_le_left _ _))
  -- The exit over `e.symm u` is read in `E` as `k τ p u + u`.
  have haddk : ∀ τ p u, B.addL (h p τ (e.symm u), e.symm u) = (k τ p u : E) + u := fun τ p u ↦ by
    rw [NegGradientBoxChart.addL_apply_eq_add]
    simp [k, e]
  -- Each point of a disc is `φ T` of such an exit, which is read in `E` close to `z₁`.
  have hkey : ∀ τ ∈ Icc 0 τ₂, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
      ∀ w ∈ closedBall (0 : LinearMap.ker (B'.P : E →ₗ[ℝ] E)) δ₁,
      ∃ u ∈ closedBall (e z) R, (k τ p u : E) + u ∈ B.q.target ∧
        (Γ τ p s w : E) + w ∈ B'.q.target ∧
        φ T (B.q.symm ((k τ p u : E) + u)) = B'.q.symm ((Γ τ p s w : E) + w) := by
    intro τ hτ p hp s hs w hw
    obtain ⟨_, ⟨u, hu, rfl⟩, hΨu⟩ := (hΓ τ (hτ₂₀ hτ) p hp s hs w hw).1
    have huR : u ∈ closedBall (e z) R := closedBall_subset_closedBall hρ₁R hu
    -- `Ψ` sends the exit `k τ p u + u` to the disc point.
    have hFu : (B'.q ∘ φ T ∘ B.q.symm) ((k τ p u : E) + u) = (Γ τ p s w : E) + w := by
      rw [hΨ, ContinuousLinearEquiv.symm_apply_eq] at hΨu
      simpa using hΨu
    have hsmallk : ‖k τ p u‖ ≤ r / 4 := hεk ⟨hτ.1, hτ.2.trans_lt ((min_le_left _ _).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hε)))⟩ p hp u huR
    have hmem : (k τ p u : E) + u ∈ ball z₁ r := by
      rw [mem_ball_iff_norm]
      have hu' : ‖(u : E) - z₁‖ ≤ r / 2 := by
        have := (mem_closedBall_iff_norm.1 huR).trans (min_le_left _ _)
        simpa [z₁] using this
      calc ‖(k τ p u : E) + u - z₁‖ ≤ ‖(k τ p u : E)‖ + ‖(u : E) - z₁‖ := by
            rw [add_sub_assoc]; exact norm_add_le _ _
        _ ≤ r / 4 + r / 2 := add_le_add (by simpa using hsmallk) hu'
        _ < r := by linarith
    have hφ : φ T (B.q.symm ((k τ p u : E) + u)) = B'.q.symm ((Γ τ p s w : E) + w) := by
      rw [← hFu]
      exact (B'.q.left_inv (hrN hmem).1).symm
    exact ⟨u, huR, (hrN hmem).2, by rw [← hFu]; exact B'.q.map_source (hrN hmem).1, hφ⟩
  refine ⟨τ₂, hτ₂, ρ₁, hρ₁, δ₁, hδ₁, Γ, fun τ hτ ↦ hΓL τ (hτ₂₀ hτ),
    hΓc.mono (prod_mono (prod_mono hτ₂₀ subset_rfl) subset_rfl),
    fun τ hτ p hp s hs w hw ↦ (hΓ τ (hτ₂₀ hτ) p hp s hs w hw).2,
    fun τ hτ p hp s hs u hu ↦ hΓconv τ (hτ₂₀ hτ) p hp s hs u hu,
    fun τ hτ p hp s hs w hw ↦ ?_, hΓ0, hΓu, hΓhomeo,
    fun τ hτ p hp s hs w hw ↦ ?_⟩
  · obtain ⟨u, huR, hut, -, hφ⟩ := hkey τ (Ioc_subset_Icc_self hτ) p hp s hs w hw
    obtain ⟨w₀, hw₀, hseg, hend⟩ := hexit p hp τ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
      (e.symm u) (hmaps huR)
    exact ⟨e.symm u, hmaps huR, by rwa [haddk], w₀, hw₀,
      fun t ht ↦ ⟨_, (hseg t ht).1, (hseg t ht).2.2⟩, hend,
      by rw [NegGradientBoxChart.read_def, haddk, hφ]⟩
  · obtain ⟨u, huR, hut, hΓt, hφ⟩ := hkey τ hτ p hp s hs w hw
    exact ⟨hΓt, e.symm u, hmaps huR, by rwa [haddk],
      by rw [NegGradientBoxChart.read_def, haddk, hφ]⟩

/-- A step of the proof of `exists_lipschitzOnWith_read_image_exits_comp_negGradientFlow`: discs
`Γ` with the converse clause of `exists_lipschitzOnWith_image_exits_comp_negGradientFlow`, and a
map `ν` that reads off a disc point the exit that `φ T` carries to it, hit every exit near `z`,
uniformly in `τ` and `p`, with slice and disc coordinates as small as wanted. -/
private theorem exists_eq_of_mem_closedBall_exits
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c c' : M}
    (B : NegGradientBoxChart g hf c) (B' : NegGradientBoxChart g hf c') {ρ ρ' : ℝ}
    (hρq : closedBall (0 : E) ρ ⊆ B.q.target) (hρq' : closedBall (0 : E) ρ' ⊆ B'.q.target)
    {δ : ℝ} {X : Type*} [TopologicalSpace X] {Q : Set X} {h : X → ℝ → B.unstable → B.stable}
    (hsmall : EventuallyFlatOn (𝓝[≥] 0) Q (fun τ p ↦ h p τ) (closedBall 0 δ))
    {z : B.unstable} (hzδ : ‖z‖ < δ) (hzρ : ‖(B.unstableEquivKer z : E)‖ < ρ)
    {z' : E} (hz' : ‖z'‖ < ρ') (hPz' : z' ∈ range B'.P) {T : ℝ}
    (hT : negGradientFlow g hf T (B.q.symm (B.unstableEquivKer z)) = B'.q.symm z')
    {Ψ : LinearMap.range (B.P : E →ₗ[ℝ] E) × LinearMap.ker (B.P : E →ₗ[ℝ] E) →
      LinearMap.range (B'.P : E →ₗ[ℝ] E) × LinearMap.ker (B'.P : E →ₗ[ℝ] E)}
    (hΨ : ∀ x, Ψ x = B'.rangeProdKerEquiv.symm
        ((B'.q ∘ negGradientFlow g hf T ∘ B.q.symm)
          (B.rangeProdKerEquiv x)))
    {V : Submodule ℝ (LinearMap.range (B'.P : E →ₗ[ℝ] E) × LinearMap.ker (B'.P : E →ₗ[ℝ] E))}
    {C : Submodule ℝ (LinearMap.range (B'.P : E →ₗ[ℝ] E))}
    (hC : IsCompl (V.comap (LinearMap.inl ℝ _ _)) C) {τ₀ ρ₁ δ₁ δ₂ : ℝ} (hτ₀ : 0 < τ₀)
    (hρ₁ : 0 < ρ₁) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    {Γ : ℝ → X → V.comap (LinearMap.inl ℝ _ _) → LinearMap.ker (B'.P : E →ₗ[ℝ] E) →
      LinearMap.range (B'.P : E →ₗ[ℝ] E)}
    {ν : ℝ → X → V.comap (LinearMap.inl ℝ _ _) → B'.unstable → B.unstable}
    (hΓconv : ∀ τ ∈ Icc 0 τ₀, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
        ∀ u ∈ closedBall (B.unstableEquivKer z) ρ₁,
        (Ψ (B.stableEquivRange (h p τ (B.unstableEquivKer.symm u)), u)).1 - ⟨z', hPz'⟩ - s ∈ C →
        (Ψ (B.stableEquivRange (h p τ (B.unstableEquivKer.symm u)), u)).2 ∈ closedBall 0 δ₁ →
        Γ τ p s (Ψ (B.stableEquivRange (h p τ (B.unstableEquivKer.symm u)), u)).2 =
          (Ψ (B.stableEquivRange (h p τ (B.unstableEquivKer.symm u)), u)).1)
    (hνeq : ∀ τ p s v (v' : B.unstable), B.addL (h p τ v', v') ∈ B.q.target →
      negGradientFlow g hf T (B.read (h p τ v', v')) =
        B'.q.symm ((Γ τ p s (B'.unstableEquivKer v) : E) + B'.unstableEquivKer v) →
      ν τ p s v = v') :
    ∀ δ₁'' > (0 : ℝ), ∀ ρ'' > (0 : ℝ), ∃ τ₃ ∈ Ioc 0 τ₀, ∃ ε > (0 : ℝ),
      ∀ τ ∈ Icc 0 τ₃, ∀ p ∈ Q, ∀ v ∈ closedBall z ε,
      ∃ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) (min δ₁ δ₁''),
        ∃ u ∈ closedBall (0 : B'.unstable) (min δ₂ ρ''), ν τ p s u = v := by
  -- An exit `v` near `z`, read in `E` as `y = B.addL (h p τ v, v)` near `z₁`, goes under the
  -- transition to a point `x` near `(z', 0)`. Its `W`-component along `C` is `s` and its
  -- `ker B'.P`-component gives `u`; the converse clause puts `x` on the disc of `s`, and then
  -- `ν τ p s u = v`.
  set φ := negGradientFlow g hf
  intro δ₁'' hδ₁'' ρ'' hρ''
  set z₁ : E := (B.unstableEquivKer z : E)
  obtain ⟨G, hG_def⟩ : ∃ G : E → LinearMap.range (B'.P : E →ₗ[ℝ] E) ×
      LinearMap.ker (B'.P : E →ₗ[ℝ] E), G = fun y ↦ B'.rangeProdKerEquiv.symm
        (B'.q (φ T (B.q.symm y))) := ⟨_, rfl⟩
  have hz₁t : z₁ ∈ B.q.target := hρq (mem_closedBall_zero_iff.2 hzρ.le)
  obtain ⟨hTs, hFc, hF'c, hFz⟩ := (negGradientFlow g hf).mem_source_and_continuousAt_comp_comp_symm
    hz₁t (hρq' (mem_closedBall_zero_iff.2 hz'.le)) hT
  simp only [comp_apply] at hFz
  have hGc : ContinuousAt G z₁ := by
    rw [hG_def]
    exact B'.rangeProdKerEquiv.symm.continuous.continuousAt.comp
      (f := B'.q ∘ φ T ∘ B.q.symm) hF'c
  have hG0 : G z₁ = (⟨z', hPz'⟩, 0) := by
    rw [hG_def]
    dsimp only
    rw [hFz]
    exact B'.rangeProdKerEquiv_symm_apply_range ⟨z', hPz'⟩
  -- Near `z₁`, the transition is defined and its image is as close to `(z', 0)` as needed.
  have hP : Continuous (Submodule.projectionOnto _ C hC) :=
    LinearMap.continuous_of_finiteDimensional _
  have hG2 : ContinuousAt (fun y ↦ (G y).2) z₁ := continuous_snd.continuousAt.comp hGc
  have hG1 : ContinuousAt (fun y ↦ (G y).1 - ⟨z', hPz'⟩) z₁ :=
    (continuous_fst.continuousAt.comp hGc).sub
      (continuousAt_const (y := (⟨z', hPz'⟩ : LinearMap.range (B'.P : E →ₗ[ℝ] E))))
  have h1 : ∀ᶠ y in 𝓝 z₁, Submodule.projectionOnto _ C hC ((G y).1 - ⟨z', hPz'⟩) ∈
      closedBall 0 (min δ₁ δ₁'') :=
    (hP.continuousAt.comp hG1).eventually_mem
      (by simp only [comp_apply, hG0, sub_self, map_zero]
          exact closedBall_mem_nhds _ (lt_min hδ₁ hδ₁''))
  have h2 : ∀ᶠ y in 𝓝 z₁, (G y).2 ∈ closedBall 0 δ₁ :=
    hG2.eventually_mem (by simp only [hG0]; exact closedBall_mem_nhds _ hδ₁)
  have h3 : ∀ᶠ y in 𝓝 z₁, B'.unstableEquivKer.symm (G y).2 ∈ closedBall 0 (min δ₂ ρ'') :=
    (B'.unstableEquivKer.symm.continuous.continuousAt.comp hG2).eventually_mem
      (by simp only [comp_apply, hG0, map_zero]
          exact closedBall_mem_nhds _ (lt_min hδ₂ hρ''))
  have hev : ∀ᶠ y in 𝓝 z₁, (y ∈ B.q.target ∧ φ T (B.q.symm y) ∈ B'.q.source) ∧
      ‖Submodule.projectionOnto _ C hC ((G y).1 - ⟨z', hPz'⟩)‖ ≤ min δ₁ δ₁'' ∧
      ‖(G y).2‖ ≤ δ₁ ∧ ‖B'.unstableEquivKer.symm (G y).2‖ ≤ min δ₂ ρ'' := by
    filter_upwards [B.q.open_target.mem_nhds hz₁t,
      hFc.preimage_mem_nhds (B'.q.open_source.mem_nhds hTs), h1, h2, h3]
      with y hy1 hy2 hy3 hy4 hy5
    exact ⟨⟨hy1, hy2⟩, mem_closedBall_zero_iff.1 hy3, mem_closedBall_zero_iff.1 hy4,
      mem_closedBall_zero_iff.1 hy5⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  -- For small `τ` the graphs `h p τ` are small, uniformly in `p`, so `y` is within `r` of `z₁`
  -- once `v` is close to `z`.
  obtain ⟨K₁, hK₁, hK₁le⟩ : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ x, ‖B.addL x‖ ≤ K₁ * ‖x‖ :=
    ⟨_, B.addL.opNorm_nonneg, B.addL.le_opNorm⟩
  set η : ℝ := r / (2 * (K₁ + 1))
  have hη : 0 < η := div_pos hr (by positivity)
  have hKη : K₁ * η < r := by
    have : (K₁ + 1) * η = r / 2 := by
      simp only [η]
      field_simp
    nlinarith
  obtain ⟨ε₀, hε₀, hε₀h⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    (hsmall.eventually_norm_le hη)
  obtain ⟨ke, hke, hkele⟩ : ∃ ke : ℝ, 0 ≤ ke ∧
      ∀ x, ‖B.unstableEquivKer x‖ ≤ ke * ‖x‖ :=
    ⟨_, ContinuousLinearMap.opNorm_nonneg _,
      (B.unstableEquivKer : B.unstable →L[ℝ] LinearMap.ker (B.P : E →ₗ[ℝ] E)).le_opNorm⟩
  set ε : ℝ := min (min η (δ - ‖z‖)) (ρ₁ / (ke + 1))
  have hε : 0 < ε := lt_min (lt_min hη (sub_pos.2 hzδ)) (div_pos hρ₁ (by linarith))
  refine ⟨min τ₀ (ε₀ / 2), ⟨lt_min hτ₀ (half_pos hε₀), min_le_left _ _⟩, ε, hε,
    fun τ hτ p hp v hv ↦ ?_⟩
  have hvz : ‖v - z‖ ≤ ε := mem_closedBall_iff_norm.1 hv
  have hvδ : v ∈ closedBall (0 : B.unstable) δ := by
    rw [mem_closedBall_zero_iff]
    calc ‖v‖ = ‖(v - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖v - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ δ := by linarith [hvz.trans ((min_le_left _ _).trans (min_le_right _ _))]
  have hhη : ‖h p τ v‖ ≤ η :=
    hε₀h ⟨hτ.1, hτ.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε₀))⟩ p hp v hvδ
  have hz₁ : B.addL (0, z) = z₁ := by rw [NegGradientBoxChart.addL_zero_left]
  have hyz : dist (B.addL (h p τ v, v)) z₁ < r := by
    rw [dist_eq_norm, ← hz₁, ← map_sub, Prod.mk_sub_mk, sub_zero]
    calc ‖B.addL (h p τ v, v - z)‖ ≤ K₁ * ‖(h p τ v, v - z)‖ := hK₁le _
      _ ≤ K₁ * η := mul_le_mul_of_nonneg_left (norm_prod_le_iff.2
          ⟨hhη, hvz.trans ((min_le_left _ _).trans (min_le_left _ _))⟩) hK₁
      _ < r := hKη
  obtain ⟨⟨hyt, hys⟩, hsn, hx2, hun⟩ := hball hyz
  obtain ⟨x, hx⟩ : ∃ x, x = G (B.addL (h p τ v, v)) := ⟨_, rfl⟩
  rw [← hx] at hsn hx2 hun
  set s := Submodule.projectionOnto _ C hC (x.1 - ⟨z', hPz'⟩) with hs_def
  have hu : B.unstableEquivKer v ∈ closedBall (B.unstableEquivKer z) ρ₁ := by
    rw [mem_closedBall_iff_norm, ← map_sub]
    calc ‖B.unstableEquivKer (v - z)‖ ≤ ke * ‖v - z‖ := hkele _
      _ ≤ (ke + 1) * (ρ₁ / (ke + 1)) :=
          mul_le_mul (by linarith) (hvz.trans (min_le_right _ _)) (norm_nonneg _) (by linarith)
      _ = ρ₁ := mul_div_cancel₀ _ (by linarith)
  -- The transition sends the exit over `v` to `x`.
  have hΨx : Ψ (B.stableEquivRange (h p τ (B.unstableEquivKer.symm (B.unstableEquivKer v))),
      B.unstableEquivKer v) = x := by
    rw [hx, hG_def, hΨ]
    simp only [comp_apply, ContinuousLinearEquiv.symm_apply_apply,
      NegGradientBoxChart.rangeProdKerEquiv_apply, NegGradientBoxChart.addL_apply_eq_add]
  have hconv := hΓconv τ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩ p hp s
    (mem_closedBall_zero_iff.2 (hsn.trans (min_le_left _ _))) _ hu
    (by rw [hΨx]; exact (Submodule.projectionOnto_apply_eq_iff_sub_mem hC).1 hs_def.symm)
    (by rw [hΨx]; exact mem_closedBall_zero_iff.2 hx2)
  rw [hΨx] at hconv
  refine ⟨s, mem_closedBall_zero_iff.2 hsn, B'.unstableEquivKer.symm x.2,
    mem_closedBall_zero_iff.2 hun, hνeq τ p s _ v hyt ?_⟩
  -- `φ T` sends the exit over `v` to the point `x` of the disc of `s`, read on `M`.
  rw [ContinuousLinearEquiv.apply_symm_apply, hconv, NegGradientBoxChart.read_def,
    ← B'.rangeProdKerEquiv_apply x, hx, hG_def]
  dsimp only
  rw [ContinuousLinearEquiv.apply_symm_apply, B'.q.left_inv hys]

/-- **The entrance discs at the next box, read in its box coordinates.** This is
`exists_lipschitzOnWith_image_exits_comp_negGradientFlow`, under the same hypotheses, with the
discs `Γ τ p s : ker B'.P → range B'.P` that it gives turned into maps
`Γ' τ p s = B'.stableEquivRange.symm ∘ Γ τ p s ∘ B'.unstableEquivKer` from `B'.unstable` to
`B'.stable`, whose points are read on `M` by `B'.read`. With `σ` the linear map that theorem
gives, with values in `C` and graph in `V`, and `eS`, `eU` the maps `B'.stableEquivRange.symm` and
`B'.unstableEquivKer`, for every `L' > ‖eS‖ * ‖σ‖ * ‖eU‖` there are `τ₀ > 0`, radii
`ρ₁, δ₁, δ₂ > 0`, such maps `Γ' τ p s`, for `s` in the slice space `W` of that theorem, and maps
`ν τ p s : B'.unstable → B.unstable` such that for `τ ∈ [0, τ₀]`, `p ∈ Q`, `s` in the ball of
radius `δ₁` of `W` and `v` in the ball of radius `δ₂` of `B'.unstable`:

* each `Γ' τ p s` is `L'`-Lipschitz on the ball of radius `δ₂`, and `Γ'` is continuous in
  `(τ, p, s, v)`;
* `B'.stableEquivRange (Γ' τ p s v) - z' - s ∈ C`: the disc of `s` lies in the slice of `s`, so
  that `s` is the component in `W`, along `C`, of `B'.stableEquivRange (Γ' τ p s v) - z'`, and can
  be read off any point of the disc;
* `ν` is continuous in `(τ, p, s, v)`, with values in the ball of radius `δ`, and for every
  `τ ∈ [0, τ₀]`, `τ = 0` included, `B'.read (Γ' τ p s v, v)` is `φ T` of the point
  `B.read (h p τ (ν τ p s v), ν τ p s v)` of the graph of `h p τ`: `ν` reads off a point of a
  disc the unstable coordinate at box `c` of the point that `φ T` carries to it;
* `ν` hits every exit near `z`, uniformly in `τ` and `p`, with small coordinates: for every
  `δ₁'' > 0` and `ρ'' > 0` there are `τ₃ ∈ (0, τ₀]` and `ε > 0` such that for `τ ∈ [0, τ₃]`,
  `p ∈ Q` and `‖v - z‖ ≤ ε` there are `s` of norm at most `min δ₁ δ₁''` and `u` of norm at
  most `min δ₂ ρ''` with `ν τ p s u = v`;
* for `τ > 0`, that exit `B.read (h p τ (ν τ p s v), ν τ p s v)` of box `c` is the point at time
  `-log τ` of the orbit from a point `B.read (γ p w₀, w₀)`, `‖w₀‖ ≤ ρ₀`, of the entrance disc of
  `p`, an orbit that stays in the box `B.read y`, `‖y.1‖, ‖y.2‖ ≤ δ`, over `[0, -log τ]`;
* at `τ = 0`, `Γ' 0 p` does not depend on `p ∈ Q`, the points `B'.read (Γ' 0 p s v, v)` lie in
  the unstable set of `c`, and `B'.read (Γ' 0 p s 0, 0)` lies in the stable set of `c'`; moreover
  `s ↦ Γ' 0 p s 0` is a homeomorphism from the ball of radius `δ₁` of `W` onto the points `y` of
  `B'.stable` such that `x = B'.stableEquivRange y` has `(x, 0)` in the image under `Ψ` of
  `{0} × closedBall (B.unstableEquivKer z) ρ₁` and `C`-component of `x - z'` of norm at most
  `δ₁`, which takes `0` to `Γ' 0 p 0 0 = B'.stableEquivRange.symm z'`. -/
theorem exists_lipschitzOnWith_read_image_exits_comp_negGradientFlow
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hMS : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c c' : M}
    (hc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f c = 0) (hc' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f c' = 0)
    (B : NegGradientBoxChart g hf c) (B' : NegGradientBoxChart g hf c') {ρ ρ' : ℝ}
    (hB : B.ReadsInvariantSets B' ρ ρ')
    {δ ρ₀ T₀ : ℝ} {X : Type*} [TopologicalSpace X] {Q : Set X} {γ : X → B.unstable → B.stable}
    {Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable} {h : X → ℝ → B.unstable → B.stable}
    (hsmall : EventuallyFlatOn (𝓝[≥] 0) Q (fun τ p ↦ h p τ) (closedBall 0 δ))
    (hjoint : ContinuousOn (fun x : (ℝ × X) × B.unstable ↦ h x.1.2 x.1.1 x.2)
      ((Icc 0 (Real.exp (-T₀)) ×ˢ Q) ×ˢ closedBall 0 δ))
    (hexit : ∀ p ∈ Q, ∀ τ ∈ Ioc 0 (Real.exp (-T₀)), ∀ v ∈ closedBall (0 : B.unstable) δ,
      ∃ w ∈ closedBall (0 : B.unstable) ρ₀,
        (∀ u ∈ Icc 0 (-Real.log τ),
          Φ u (γ p w, w) ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ ∧
          negGradientFlow g hf u (B.read (γ p w, w)) ∈ B.q.source ∧
          negGradientFlow g hf u (B.read (γ p w, w)) = B.read (Φ u (γ p w, w))) ∧
        negGradientFlow g hf (-Real.log τ) (B.read (γ p w, w)) = B.read (h p τ v, v))
    {z : B.unstable} (hzδ : ‖z‖ < δ) (hzρ : ‖(B.unstableEquivKer z : E)‖ < ρ)
    {z' : E} (hz' : ‖z'‖ < ρ') (hPz' : z' ∈ range B'.P) {T : ℝ}
    (hT : negGradientFlow g hf T (B.q.symm (B.unstableEquivKer z)) = B'.q.symm z')
    {Ψ : LinearMap.range (B.P : E →ₗ[ℝ] E) × LinearMap.ker (B.P : E →ₗ[ℝ] E) →
      LinearMap.range (B'.P : E →ₗ[ℝ] E) × LinearMap.ker (B'.P : E →ₗ[ℝ] E)}
    (hΨ : ∀ x, Ψ x = B'.rangeProdKerEquiv.symm
        ((B'.q ∘ negGradientFlow g hf T ∘ B.q.symm)
          (B.rangeProdKerEquiv x)))
    {V : Submodule ℝ (LinearMap.range (B'.P : E →ₗ[ℝ] E) × LinearMap.ker (B'.P : E →ₗ[ℝ] E))}
    (hV : V = B.transportedTangent B' T (B.unstableEquivKer z))
    {C : Submodule ℝ (LinearMap.range (B'.P : E →ₗ[ℝ] E))}
    (hC : IsCompl (V.comap (LinearMap.inl ℝ _ _)) C) :
    ∃ σ : LinearMap.ker (B'.P : E →ₗ[ℝ] E) →L[ℝ] LinearMap.range (B'.P : E →ₗ[ℝ] E),
    (∀ w, σ w ∈ C ∧ (σ w, w) ∈ V) ∧
    ∀ L' > ‖(B'.stableEquivRange.symm : LinearMap.range (B'.P : E →ₗ[ℝ] E) →L[ℝ] B'.stable)‖₊ *
        ‖σ‖₊ * ‖(B'.unstableEquivKer : B'.unstable →L[ℝ] LinearMap.ker (B'.P : E →ₗ[ℝ] E))‖₊,
    ∃ τ₀ > (0 : ℝ), ∃ ρ₁ > (0 : ℝ), ∃ δ₁ > (0 : ℝ), ∃ δ₂ > (0 : ℝ),
      ∃ Γ' : ℝ → X → V.comap (LinearMap.inl ℝ _ _) → B'.unstable → B'.stable,
      ∃ ν : ℝ → X → V.comap (LinearMap.inl ℝ _ _) → B'.unstable → B.unstable,
      (∀ τ ∈ Icc 0 τ₀, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
        LipschitzOnWith L' (Γ' τ p s) (closedBall 0 δ₂)) ∧
      ContinuousOn (fun x : (ℝ × X) × V.comap (LinearMap.inl ℝ _ _) × B'.unstable ↦
          Γ' x.1.1 x.1.2 x.2.1 x.2.2)
        ((Icc 0 τ₀ ×ˢ Q) ×ˢ closedBall 0 δ₁ ×ˢ closedBall 0 δ₂) ∧
      (∀ τ ∈ Icc 0 τ₀, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
        ∀ v ∈ closedBall (0 : B'.unstable) δ₂,
        B'.stableEquivRange (Γ' τ p s v) - ⟨z', hPz'⟩ - s ∈ C ∧
          Submodule.projectionOnto _ C hC (B'.stableEquivRange (Γ' τ p s v) - ⟨z', hPz'⟩) = s) ∧
      (∀ τ ∈ Ioc 0 τ₀, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
        ∀ v ∈ closedBall (0 : B'.unstable) δ₂,
        ∃ w₀ ∈ closedBall (0 : B.unstable) ρ₀,
          (∀ u ∈ Icc 0 (-Real.log τ),
            ∃ y ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
              negGradientFlow g hf u (B.read (γ p w₀, w₀)) = B.read y) ∧
          negGradientFlow g hf (-Real.log τ) (B.read (γ p w₀, w₀)) =
            B.read (h p τ (ν τ p s v), ν τ p s v)) ∧
      (∀ p ∈ Q, ∀ p' ∈ Q, Γ' 0 p = Γ' 0 p') ∧
      (∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
        ∀ v ∈ closedBall (0 : B'.unstable) δ₂,
        B'.read (Γ' 0 p s v, v) ∈ Flow.unstableSet (negGradientFlow g hf) c ∧
          (v = 0 → B'.read (Γ' 0 p s v, v) ∈ Flow.stableSet (negGradientFlow g hf) c')) ∧
      (∀ p ∈ Q, ∃ G : closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁ ≃ₜ
          {y : B'.stable |
            (B'.stableEquivRange y, 0) ∈
                Ψ '' ((fun u ↦ (0, u)) '' closedBall (B.unstableEquivKer z) ρ₁) ∧
              ‖Submodule.projectionOnto _ C hC (B'.stableEquivRange y - ⟨z', hPz'⟩)‖ ≤ δ₁},
        ∀ s, (G s : B'.stable) = Γ' 0 p s 0) ∧
      (∀ p ∈ Q, Γ' 0 p 0 0 = B'.stableEquivRange.symm ⟨z', hPz'⟩) ∧
      ContinuousOn (fun x : (ℝ × X) × V.comap (LinearMap.inl ℝ _ _) × B'.unstable ↦
          ν x.1.1 x.1.2 x.2.1 x.2.2)
        ((Icc 0 τ₀ ×ˢ Q) ×ˢ closedBall 0 δ₁ ×ˢ closedBall 0 δ₂) ∧
      (∀ τ ∈ Icc 0 τ₀, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
        ∀ v ∈ closedBall (0 : B'.unstable) δ₂,
        ν τ p s v ∈ closedBall (0 : B.unstable) δ ∧
          negGradientFlow g hf T (B.read (h p τ (ν τ p s v), ν τ p s v)) =
            B'.read (Γ' τ p s v, v)) ∧
      (∀ δ₁'' > (0 : ℝ), ∀ ρ'' > (0 : ℝ), ∃ τ₃ ∈ Ioc 0 τ₀, ∃ ε > (0 : ℝ),
        ∀ τ ∈ Icc 0 τ₃, ∀ p ∈ Q, ∀ v ∈ closedBall z ε,
        ∃ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) (min δ₁ δ₁''),
          ∃ u ∈ closedBall (0 : B'.unstable) (min δ₂ ρ''), ν τ p s u = v) := by
  obtain ⟨σ, hσ, H⟩ :=
    exists_lipschitzOnWith_image_exits_comp_negGradientFlow g hMS hf hc hc' B B' hB hsmall hjoint
      hexit hzδ hzρ hz' hPz' hT hΨ hV hC
  -- The identifications of the factors of `B'` with `range B'.P` and `ker B'.P`, as maps.
  set eS := (B'.stableEquivRange.symm : LinearMap.range (B'.P : E →ₗ[ℝ] E) →L[ℝ] B'.stable)
  set eU := (B'.unstableEquivKer : B'.unstable →L[ℝ] LinearMap.ker (B'.P : E →ₗ[ℝ] E))
  refine ⟨σ, hσ, fun L' hL' ↦ ?_⟩
  -- A slope `L > ‖σ‖` for the discs in `ker B'.P → range B'.P` whose reading stays below `L'`.
  obtain ⟨L, hL, hLL'⟩ : ∃ L > ‖σ‖₊, ‖eS‖₊ * L * ‖eU‖₊ < L' :=
    ((((continuous_const.mul continuous_id).mul continuous_const).tendsto ‖σ‖₊).eventually
      (gt_mem_nhds hL')).exists_gt
  obtain ⟨τ₀, hτ₀, ρ₁, hρ₁, δ₁, hδ₁, Γ, hΓL, hΓc, hΓslice, hΓconv, hΓexit, hΓ0, hΓu, hΓhomeo,
    hΓback⟩ := H L hL
  set φ := negGradientFlow g hf
  have heS' : ∀ x, eS x = B'.stableEquivRange.symm x := congrFun (ContinuousLinearEquiv.coe_coe _)
  have heU' : ∀ v, eU v = B'.unstableEquivKer v := congrFun (ContinuousLinearEquiv.coe_coe _)
  -- A ball of `B'.unstable` that `eU` sends into the ball of radius `δ₁`.
  obtain ⟨δ₂, hδ₂, hmaps⟩ : ∃ δ₂ > 0, MapsTo eU (closedBall 0 δ₂) (closedBall 0 δ₁) := by
    obtain ⟨δ₂, hδ₂, h⟩ := (nhds_basis_closedBall.tendsto_iff nhds_basis_closedBall).1
      (eU.continuous.tendsto 0) δ₁ hδ₁
    exact ⟨δ₂, hδ₂, fun v hv ↦ by simpa using h v hv⟩
  have hΓc' : ContinuousOn (fun x : (ℝ × X) × V.comap (LinearMap.inl ℝ _ _) × B'.unstable ↦
      Γ x.1.1 x.1.2 x.2.1 (eU x.2.2))
      ((Icc 0 τ₀ ×ˢ Q) ×ˢ closedBall 0 δ₁ ×ˢ closedBall 0 δ₂) :=
    hΓc.comp (f := fun x : (ℝ × X) × V.comap (LinearMap.inl ℝ _ _) × B'.unstable ↦
      (x.1, x.2.1, eU x.2.2)) (by fun_prop) fun _ ⟨hx₁, hx₂, hx₃⟩ ↦ ⟨hx₁, hx₂, hmaps hx₃⟩
  -- The discs read in `B'.stable × B'.unstable`.
  have hread : ∀ τ p s v, B'.read (eS (Γ τ p s (eU v)), v) =
      B'.q.symm ((Γ τ p s (eU v) : E) + eU v) := fun τ p s v ↦ by
    rw [NegGradientBoxChart.read_eq_symm_add, heS', ContinuousLinearEquiv.apply_symm_apply, heU']
  -- The exit coordinate at box `c` of a disc point: the unstable coordinate in `B` of the point
  -- that the flow reaches at time `-T` before it.
  set ν : ℝ → X → V.comap (LinearMap.inl ℝ _ _) → B'.unstable → B.unstable := fun τ p s v ↦
    B.readUnstable (φ (-T) (B'.read (eS (Γ τ p s (eU v)), v)))
  -- Where `φ T` carries an exit `B.read (h p τ v', v')`, with `B.addL (h p τ v', v')` in the
  -- target of `B.q`, to a disc point, the flow goes back to that exit and `ν` is `v'` there.
  have hνeq : ∀ τ p s v (v' : B.unstable), B.addL (h p τ v', v') ∈ B.q.target →
      φ T (B.read (h p τ v', v')) = B'.q.symm ((Γ τ p s (eU v) : E) + eU v) →
      φ (-T) (B'.read (eS (Γ τ p s (eU v)), v)) = B.read (h p τ v', v') ∧ ν τ p s v = v' := by
    intro τ p s v v' hvt hφ
    have hback : φ (-T) (B'.read (eS (Γ τ p s (eU v)), v)) = B.read (h p τ v', v') := by
      rw [hread, ← hφ, Flow.map_neg_apply_map]
    refine ⟨hback, ?_⟩
    dsimp only [ν]
    rw [hback, B.readUnstable_read hvt]
  have hν : ∀ τ ∈ Icc 0 τ₀, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
      ∀ v ∈ closedBall (0 : B'.unstable) δ₂,
      (Γ τ p s (eU v) : E) + eU v ∈ B'.q.target ∧
        φ (-T) (B'.read (eS (Γ τ p s (eU v)), v)) ∈ B.q.source ∧
        ν τ p s v ∈ closedBall (0 : B.unstable) δ ∧
        φ T (B.read (h p τ (ν τ p s v), ν τ p s v)) = B'.read (eS (Γ τ p s (eU v)), v) := by
    intro τ hτ p hp s hs v hv
    obtain ⟨ht, v', hv', hvt, hφ⟩ := hΓback τ hτ p hp s hs (eU v) (hmaps hv)
    obtain ⟨hback, hνv⟩ := hνeq τ p s v v' hvt hφ
    rw [hνv]
    exact ⟨ht, hback ▸ B.read_mem_source hvt, hv',
      by rw [hφ, hread]⟩
  have hνc : ContinuousOn (fun x : (ℝ × X) × V.comap (LinearMap.inl ℝ _ _) × B'.unstable ↦
      ν x.1.1 x.1.2 x.2.1 x.2.2) ((Icc 0 τ₀ ×ˢ Q) ×ˢ closedBall 0 δ₁ ×ˢ closedBall 0 δ₂) := by
    have h1 : ContinuousOn (fun x : (ℝ × X) × V.comap (LinearMap.inl ℝ _ _) × B'.unstable ↦
        B'.read (eS (Γ x.1.1 x.1.2 x.2.1 (eU x.2.2)), x.2.2))
        ((Icc 0 τ₀ ×ˢ Q) ×ˢ closedBall 0 δ₁ ×ˢ closedBall 0 δ₂) := by
      simp only [hread]
      exact B'.q.continuousOn_symm.comp ((continuous_subtypeVal.comp_continuousOn hΓc').add
        (by fun_prop : Continuous fun x : (ℝ × X) × V.comap (LinearMap.inl ℝ _ _) ×
          B'.unstable ↦ (eU x.2.2 : E)).continuousOn)
        fun x hx ↦ (hν _ hx.1.1 _ hx.1.2 _ hx.2.1 _ hx.2.2).1
    have h2 := (φ.continuous_toFun (-T)).comp_continuousOn h1
    exact B.continuousOn_readUnstable.comp h2 fun x hx ↦
      (hν _ hx.1.1 _ hx.1.2 _ hx.2.1 _ hx.2.2).2.1
  refine ⟨τ₀, hτ₀, ρ₁, hρ₁, δ₁, hδ₁, δ₂, hδ₂,
    fun τ p s v ↦ eS (Γ τ p s (eU v)), ν,
    fun τ hτ p hp s hs ↦ (eS.lipschitzWith.comp_lipschitzOnWith
      ((hΓL τ hτ p hp s hs).comp eU.lipschitzWith.lipschitzOnWith hmaps)).weaken
        (by rw [← mul_assoc]; exact hLL'.le),
    eS.continuous.comp_continuousOn hΓc', fun τ hτ p hp s hs v hv ↦ ?_,
    fun τ hτ p hp s hs v hv ↦ ?_, fun p hp p' hp' ↦ by simp only [hΓ0 p hp p' hp'],
    fun p hp s hs v hv ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_,
    hνc, fun τ hτ p hp s hs v hv ↦ (hν τ hτ p hp s hs v hv).2.2, ?_⟩
  · -- The slice clause of the first theorem, and the projection onto the slice space along `C`,
    -- which it determines.
    have hmem := hΓslice τ hτ p hp s hs (eU v) (hmaps hv)
    rw [← ContinuousLinearEquiv.apply_symm_apply B'.stableEquivRange (Γ τ p s (eU v)),
      ← heS'] at hmem
    exact ⟨hmem, (Submodule.projectionOnto_apply_eq_iff_sub_mem hC).2 hmem⟩
  · obtain ⟨v', -, hvt, w₀, hw₀, hseg, hend, hT'⟩ := hΓexit τ hτ p hp s hs (eU v) (hmaps hv)
    rw [(hνeq τ p s v v' hvt hT').2]
    exact ⟨w₀, hw₀, hseg, hend⟩
  · obtain ⟨hu, hs'⟩ := hΓu p hp s hs (eU v) (hmaps hv)
    refine ⟨by rwa [hread], by rintro rfl; rw [hread]; simpa using hs' (map_zero _)⟩
  · obtain ⟨G, hG⟩ := hΓhomeo p hp
    refine ⟨G.trans (B'.stableEquivRange.toHomeomorph.symm.subtype fun x ↦ by simp),
      fun s ↦ ?_⟩
    rw [Homeomorph.trans_apply, Homeomorph.subtype_apply_coe, hG]
    beta_reduce
    rw [map_zero, heS', ContinuousLinearEquiv.coe_symm_toHomeomorph]
  · -- `Ψ (0, z) = (z', 0)`, so `z' = G s₀`, and `s₀ = 0` by the slice clause.
    obtain ⟨G, hG⟩ := hΓhomeo p hp
    obtain ⟨-, -, -, hFz⟩ := (negGradientFlow g hf).mem_source_and_continuousAt_comp_comp_symm
      (hB.closedBall_ρ_subset (mem_closedBall_zero_iff.2 hzρ.le))
      (hB.closedBall_ρ'_subset (mem_closedBall_zero_iff.2 hz'.le)) hT
    obtain ⟨s₀, hs₀⟩ := G.surjective ⟨⟨z', hPz'⟩, ⟨_, ⟨_, mem_closedBall_self hρ₁.le, rfl⟩, by
      rw [hΨ, NegGradientBoxChart.rangeProdKerEquiv_apply, Submodule.coe_zero, zero_add, hFz]
      exact B'.rangeProdKerEquiv_symm_apply_range ⟨z', hPz'⟩⟩, by simp [hδ₁.le]⟩
    have hs₀0 := (Submodule.projectionOnto_apply_eq_iff_sub_mem hC).2
      (hΓslice 0 (left_mem_Icc.2 hτ₀.le) p hp s₀ s₀.property 0 (mem_closedBall_self hδ₁.le))
    simp only [← hG, hs₀, sub_self, map_zero] at hs₀0
    simp only [map_zero, hs₀0, ← hG, hs₀, heS']
  · exact exists_eq_of_mem_closedBall_exits g hf B B' hB.closedBall_ρ_subset
      hB.closedBall_ρ'_subset hsmall hzδ hzρ hz' hPz' hT hΨ hC
      hτ₀ hρ₁ hδ₁ hδ₂ hΓconv fun τ p s v v' hvt hφ ↦
        (hνeq τ p s v v' hvt (by simpa only [heU'] using hφ)).2
/-- **The discs over a compact set of members stay in an open set near `τ = 0`.** Let
`Γ' τ p s` be maps `U → W`, for `τ ∈ [0, τ₀]`, `p ∈ Q` and `s` in the closed ball of radius
`δ₁`, all `L'`-Lipschitz on the closed ball of radius `δ₂`, and jointly continuous in
`(τ, p, s, v)` there, as `exists_lipschitzOnWith_read_image_exits_comp_negGradientFlow` gives
them. Let `K ⊆ Q` be compact, `O` an open set with `Γ' 0 p 0 0 ∈ O` for every `p ∈ K`, and `N` a
set of parameters `((τ, p), s, v)` that is, for every `p ∈ K`, a neighbourhood of `((0, p), 0, 0)`
within their domain. Then there are `τ₁ ∈ (0, τ₀]`, `δ₁' ∈ (0, δ₁]` and `δ₂' ∈ (0, δ₂]` such that
`N` contains every `((τ, p), s, v)` with `(τ, p, s) ∈ [0, τ₁] × K × closedBall 0 δ₁'` and
`‖v‖ ≤ δ₂'`, and, for every `ρ ≤ δ₂'`, the
family `(τ, p, s) ↦ Γ' τ p s` on `[0, τ₁] × K × closedBall 0 δ₁'` is `L'`-Lipschitz on the
closed ball of radius `ρ`, maps it into `O`, and is continuous in `(τ, p, s)` at each of its
points. When `O` is the open ball of radius `R`, these are the hypotheses on the entrance discs
of `BoxChainData.exists_continuousOn_mem_boxPieces_univ` (`CornerModel/BoxPieces.lean`), with
radius `R`; when `W` is a normed group and `0 ∉ O`, the discs also miss `0`.

The bound uses only the joint continuity, through Mathlib's
`IsCompact.eventually_forall_of_forall_eventually`. -/
theorem exists_lipschitzOnWith_mapsTo_of_isCompact {X V U W : Type*}
    [TopologicalSpace X] [SeminormedAddCommGroup V] [SeminormedAddCommGroup U]
    [PseudoEMetricSpace W] {Γ' : ℝ → X → V → U → W} {Q K : Set X} {O : Set W} {τ₀ δ₁ δ₂ : ℝ}
    {L' : ℝ≥0} (hτ₀ : 0 < τ₀) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hL : ∀ τ ∈ Icc 0 τ₀, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V) δ₁,
      LipschitzOnWith L' (Γ' τ p s) (closedBall 0 δ₂))
    (hc : ContinuousOn (fun x : (ℝ × X) × V × U ↦ Γ' x.1.1 x.1.2 x.2.1 x.2.2)
      ((Icc 0 τ₀ ×ˢ Q) ×ˢ closedBall 0 δ₁ ×ˢ closedBall 0 δ₂))
    (hK : IsCompact K) (hKQ : K ⊆ Q) (hO : IsOpen O) (hR : ∀ p ∈ K, Γ' 0 p 0 0 ∈ O)
    {N : Set ((ℝ × X) × V × U)}
    (hN : ∀ p ∈ K, N ∈ 𝓝[(Icc 0 τ₀ ×ˢ Q) ×ˢ closedBall 0 δ₁ ×ˢ closedBall 0 δ₂] ((0, p), 0, 0)) :
    ∃ τ₁ ∈ Ioc 0 τ₀, ∃ δ₁' ∈ Ioc 0 δ₁, ∃ δ₂' ∈ Ioc 0 δ₂,
      (∀ x ∈ Icc 0 τ₁ ×ˢ K ×ˢ closedBall (0 : V) δ₁', ∀ v ∈ closedBall (0 : U) δ₂',
        ((x.1, x.2.1), x.2.2, v) ∈ N) ∧ ∀ ρ ≤ δ₂',
      (∀ x ∈ Icc 0 τ₁ ×ˢ K ×ˢ closedBall (0 : V) δ₁',
        LipschitzOnWith L' (Γ' x.1 x.2.1 x.2.2) (closedBall 0 ρ)) ∧
      (∀ x ∈ Icc 0 τ₁ ×ˢ K ×ˢ closedBall (0 : V) δ₁',
        MapsTo (Γ' x.1 x.2.1 x.2.2) (closedBall 0 ρ) O) ∧
      ∀ w ∈ closedBall (0 : U) ρ, ContinuousOn (fun x : ℝ × X × V ↦ Γ' x.1 x.2.1 x.2.2 w)
        (Icc 0 τ₁ ×ˢ K ×ˢ closedBall (0 : V) δ₁') := by
  set D := (Icc 0 τ₀ ×ˢ Q) ×ˢ closedBall (0 : V) δ₁ ×ˢ closedBall (0 : U) δ₂
  have hev : ∀ᶠ y : ℝ × V × U in 𝓝 (0, 0, 0), ∀ p ∈ K,
      ((y.1, p), y.2.1, y.2.2) ∈ D → Γ' y.1 p y.2.1 y.2.2 ∈ O ∧ ((y.1, p), y.2.1, y.2.2) ∈ N :=
    hK.eventually_forall_of_forall_eventually fun p hp ↦ by
      have h := eventually_nhdsWithin_iff.1 (((hc ((0, p), 0, 0)
        ⟨⟨⟨le_rfl, hτ₀.le⟩, hKQ hp⟩, mem_closedBall_self hδ₁.le,
          mem_closedBall_self hδ₂.le⟩).eventually (hO.mem_nhds (hR p hp))).and (hN p hp))
      exact ((by fun_prop : Continuous fun z : (ℝ × V × U) × X ↦
        ((z.1.1, z.2), z.1.2.1, z.1.2.2)).tendsto ((0, 0, 0), p)).eventually h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hε2 : 0 < ε / 2 := half_pos hε
  have hA : ∀ x ∈ Icc 0 (min τ₀ (ε / 2)) ×ˢ K ×ˢ closedBall (0 : V) (min δ₁ (ε / 2)),
      x.1 ∈ Icc 0 τ₀ ∧ x.2.1 ∈ Q ∧ x.2.2 ∈ closedBall (0 : V) δ₁ :=
    fun x hx ↦ ⟨⟨hx.1.1, hx.1.2.trans (min_le_left _ _)⟩, hKQ hx.2.1,
      closedBall_subset_closedBall (min_le_left _ _) hx.2.2⟩
  -- Every point of the smaller domain is within `ε` of `(0, 0, 0)` in `(τ, s, v)`.
  have hmem : ∀ x ∈ Icc 0 (min τ₀ (ε / 2)) ×ˢ K ×ˢ closedBall (0 : V) (min δ₁ (ε / 2)),
      ∀ v ∈ closedBall (0 : U) (min δ₂ (ε / 2)),
      Γ' x.1 x.2.1 x.2.2 v ∈ O ∧ ((x.1, x.2.1), x.2.2, v) ∈ N := fun x hx v hv ↦ by
    have hlt : ∀ a b : ℝ, a ≤ min b (ε / 2) → a < ε := fun a _ ha ↦
      (ha.trans (min_le_right _ _)).trans_lt (half_lt_self hε)
    refine hball (y := (x.1, x.2.2, v)) ?_ x.2.1 hx.2.1
      ⟨⟨(hA x hx).1, (hA x hx).2.1⟩, (hA x hx).2.2,
        closedBall_subset_closedBall (min_le_left _ _) hv⟩
    simp only [Prod.dist_eq, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx.1.1]
    exact max_lt (hlt _ _ hx.1.2) (max_lt (hlt _ _ (mem_closedBall_zero_iff.1 hx.2.2))
      (hlt _ _ (mem_closedBall_zero_iff.1 hv)))
  refine ⟨min τ₀ (ε / 2), ⟨lt_min hτ₀ hε2, min_le_left _ _⟩, min δ₁ (ε / 2),
    ⟨lt_min hδ₁ hε2, min_le_left _ _⟩, min δ₂ (ε / 2), ⟨lt_min hδ₂ hε2, min_le_left _ _⟩,
    fun x hx v hv ↦ (hmem x hx v hv).2, fun ρ hρ ↦ ?_⟩
  have hρδ : closedBall (0 : U) ρ ⊆ closedBall 0 (min δ₂ (ε / 2)) :=
    closedBall_subset_closedBall hρ
  refine ⟨fun x hx ↦ (hL _ (hA x hx).1 _ (hA x hx).2.1 _ (hA x hx).2.2).mono
      (hρδ.trans (closedBall_subset_closedBall (min_le_left _ _))),
    fun x hx v hv ↦ (hmem x hx v (hρδ hv)).1, fun w hw ↦ ?_⟩
  exact hc.comp (f := fun x : ℝ × X × V ↦ ((x.1, x.2.1), x.2.2, w)) (by fun_prop)
    fun x hx ↦ ⟨⟨(hA x hx).1, (hA x hx).2.1⟩, (hA x hx).2.2,
      closedBall_subset_closedBall (min_le_left _ _) (hρδ hw)⟩

end SymplecticGeometry

end
