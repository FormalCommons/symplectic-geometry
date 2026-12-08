/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Model
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.ModelLevel
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Symplectic.WittExtension
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.CriticalPoint
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Linearization
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.LocalPullback
import TauCeti.Geometry.Manifold.Metrizable
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Flow
public import TauCeti.LinearAlgebra.TotallyReal.Basic
public import TauCeti.Geometry.Manifold.Morse.Hessian
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.StableDisc
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.StableDisc
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.LevelDisc
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.CriticalHessian
public import SymplecticGeometry.LinearAlgebra.BilinearForm.DefiniteSplit
import SymplecticGeometry.Geometry.Symplectic.Liouville.VectorField
import SymplecticGeometry.LinearAlgebra.BilinearForm.Positive
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Symplectic.Manifold.Opens
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Extension
import SymplecticGeometry.Data.Set.Function
import SymplecticGeometry.Topology.Maps.Proper
import SymplecticGeometry.Topology.Order.Sublevel
import SymplecticGeometry.Topology.MetricSpace.Thickening
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.DiscGerm
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.DiscNeighborhood
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Radial
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Comp
import SymplecticGeometry.Analysis.Normed.Module.Ball.Shell
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Union
import SymplecticGeometry.Geometry.Manifold.Morse.Hessian
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph

/-!
# The point model of a handle, read through a chart and made Stein

Let `M` be a manifold modelled on a finite-dimensional complex space `E`, seen as a real space,
with a nondegenerate two-form `σ`, and let `L : E ≃L[ℂ] ℂᵏ × ℂᵐ` be a complex linear isomorphism.
For `0 < a < b` and a constant `c`, the function `φ = c + Q ∘ L` on `E`, with `Q` the model handle
function `b t - a s` of `ℂᵏ × ℂᵐ`, is strictly plurisubharmonic, so its form
`ω_φ = d(-dφ ∘ J)` is the symplectic form of the Stein structure of
`SymplecticGeometry.isSteinStructureOn_top`, and `0` is a nondegenerate critical point of `φ` of
Morse index `k`.

This file reads this point model near a point `p` of `M` through a map `q`, defined on an open
neighbourhood `W` of `p`, that sends `p` to `0` and pulls `ω_φ` back to a form that agrees with
`σ` at `p`. The two then have the same symplectic orientation at `p`, which is the hypothesis of
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhds_of_isManifoldNondegenerateCriticalPoint`,
so the pulled-back model is a structure to which that theorem can deform a Weinstein structure
near a nondegenerate critical point of index `k`.

The theorem also says how `q` reads in a chart, in the form that
`IsWeinsteinStructure.exists_isSmoothEmbedding_stableSet_inter_preimage_Ici_eq_image_closedBall`
takes as its hypotheses: `W` lies in the source of a chart `e` of `M`, and with the real linear
isomorphism `L' = L ∘ T`, the function `φ ∘ q` is `x ↦ c + Q (L' (e x - e p))` on `W`. For
`a = 1` and `b = 2`, a vector field on `M` that agrees near `p` with the pullback along `q` of
the Liouville field of `φ` reads in `e`, near `e p`, as `z ↦ L'⁻¹ (H (L' (z - e p)))`, with `H`
the handle field `SymplecticGeometry.modelHandleField`. Here the Liouville field of `φ` at `y` is
`L⁻¹ (H (L y))` (`SymplecticGeometry.dCLiouvilleField_const_add_modelHandle_comp`), since the
Liouville field of `Q` is `H` (`SymplecticGeometry.dCLiouvilleField_modelHandle_one_two`) and
the Liouville field is natural under the biholomorphism `L`
(`SymplecticGeometry.mfderiv_dCLiouvilleField_of_eq_comp`); the derivative of `q ∘ e⁻¹` is `T`.

The map `q` is the chart at `p`, centred at `p`, followed by a linear symplectomorphism `T` from
the form of `σ` at `p` to the form of `ω_φ` at `0`, which exists by Tau Ceti's linear Darboux
theorem `TauCeti.SymplecticForm.exists_isSymplectomorphism`. The derivative of `q` at `p` is `T`,
so the pullback of `ω_φ` along `q` agrees with `σ` at `p`, and in particular the two have the same
symplectic orientation there. In dimension zero this holds as well, with no separate argument.
The Morse data move along the local diffeomorphism `L ∘ q` by
`SymplecticGeometry.isManifoldNondegenerateCriticalPoint_comp_modelHandle_comp` and
`SymplecticGeometry.manifoldMorseIndex_comp_modelHandle_comp`, for `k₁ = (c + ·)`.

The second theorem uses this to make a Weinstein structure `(σ, X, f)` Stein near a
nondegenerate critical point `p` of `f`. Take `k` the Morse index of `f` at `p`, which is at most
the complex dimension of `E` (`IsWeinsteinStructure.manifoldMorseIndex_le_finrank_complex`),
`m` the rest of that dimension, `L` any complex linear isomorphism, `a = 1`, `b = 2` and
`c = f p`. The Stein structure of `isSteinStructureOn_top`, pulled back along `q`
(`IsSteinStructureOn.pullback`), is a Stein structure on all of `W`, so its form, field and
function have the data that the deformation theorem above asks of a local structure
(`IsSteinStructureOn.isSymplectic`, `IsSteinStructureOn.isLiouvilleVectorField`,
`IsSteinStructureOn.isGradientLikeAt`), and that theorem deforms `(σ, X, f)` to it near `p`.
The almost complex structure of the model, pulled back along `q`, extends to one on `M`
compatible with the end form
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible_restrictOpen_eq_localPullback`), and
the Stein structure on `W` descends to an open set of `M` around `p`
(`IsSteinStructureOn.of_restrictOpen`). Near `p` the end function is the
model `φ ∘ q`, so `p` is a nondegenerate critical point of it of Morse index `k`
(`TauCeti.isManifoldNondegenerateCriticalPoint_comp_subtypeVal_iff` and
`TauCeti.manifoldMorseIndex_comp_subtypeVal` for the inclusion of `W`). At `p` the extended
structure is the pullback of the complex structure of `E` along `q`, whose differential satisfies
`L' ∘ de_p = L ∘ dq_p` with `L` complex linear, so through `L' ∘ de_p` it is multiplication by `i`
(`TauCeti.SmoothAlmostComplexStructure.mfderiv_localPullback_apply`).

The third theorem gives the almost complex structure along the stable disc. If a Weinstein
structure is Stein for `J₀` on an open set `O`, and `J₁` is compatible with its form on all
of `M`, such as the structure of the second theorem, Tau Ceti's extension theorem
`TauCeti.SmoothTwoForm.Compatible.exists_compatible_eqOn`, with background `J₁`, extends `J₀`
from a closed subset `A` of `O` to a structure compatible with the form everywhere and equal
to `J₁` outside `O`. A compatible structure is tamed, and stable sets of nondegenerate
critical points are isotropic, so the tangent images of every disc in such a stable set are
totally real for it
(`IsWeinsteinStructure.isTotallyReal_range_mfderiv_of_image_subset_stableSet`). This is the
hypothesis on the disc of the integrability theorem
`TauCeti.SmoothAlmostComplexStructure.exists_isIntegrable_nhds_disc_of_tames`, for the discs of
`IsWeinsteinStructure.exists_isSmoothEmbedding_stableSet_inter_preimage_Ici_eq_image_closedBall`.

The fourth theorem applies the third to the end of a deformation such as that of the second
theorem. If the given structure `(σ, X, f)` is Stein for `J₀` on an open set around `{f ≤ 0}`,
and the end structure equals it off a closed set where `f > 0` and is Stein for `J₁` near a
point `p` with `f p > 0`, then properness of `f` gives levels `0 < c < c' < f p` with
`{f ≤ c}` inside the set where the end structure is still Stein for `J₀`; the third theorem,
for `A = {f ≤ c}` and the part of that set below `c'`, gives a structure for which the end
structure is Stein both on `{f < c}` and on the part of the neighbourhood of `p` above `c'`.

The fifth theorem builds, along a disc `ι` in the stable set of a nondegenerate critical point
`p`, an integrable structure and a function strictly plurisubharmonic for it, from a structure
`J` tamed by `ω` for which `(J, ω, X, f)` is Stein on an open set `O`. Let `L ⊆ O` be
compact, with `p ∈ L` and the unit sphere of the disc inside `interior L`, and `W` a compact
set between `L` and `O`. The integrability theorem
`TauCeti.SmoothAlmostComplexStructure.exists_isIntegrable_nhds_disc_of_tames` changes `J` off
`W` to a structure `J'` integrable on an open set `O'` around `W` and the unit disc. A thin
closed annulus of the disc outside the unit ball goes into `interior W`
(`Metric.exists_closedBall_diff_ball_subset_of_sphere_subset`), so for some `r₁ > 1` the disc of
radius `r₁` lies in `O'`, and `ω` tames `J'` near it. The map `κ = ι ∘ ρ`, with `ρ` an
embedding of the whole space onto a ball that is `x ↦ r₁ • x` on the closed unit ball
(`exists_isSmoothEmbedding_range_eq_ball_eqOn_smul`), is a smooth embedding with range in `O'`
and in the stable set. Along it `X` is the image of a field `Y` gradient-like for `f ∘ κ`
(`IsWeinsteinStructure.exists_contDiff_mfderiv_apply_eq_of_range_subset_stableSet`), and the
Stein germ along a disc,
`IsSmoothEmbedding.exists_isManifoldStrictlyPlurisubharmonicAt_compVal_dCLiouvilleField_eq`,
applies with `φ₀ = f` on `interior W`, where `J' = J`: there `(J', ω, X, f)` is still Stein,
and its data are read on the complex manifold of `J'` on `O'` by
`IsSteinStructureOn.isManifoldStrictlyPlurisubharmonicAt_compVal_and_of_le`; `df` vanishes on `J`
of the disc by
`IsWeinsteinStructure.mvfderiv_toEndomorphism_mfderiv_eq_zero_of_range_subset_stableSet`, and
the only zero of `Y` is the point over `p`.

The sixth theorem turns these data into a local structure on an open set `U` around the disc,
of the kind that the normal form near a stable disc,
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhdsSet_of_subset_stableSet`, deforms a
Weinstein structure to. Take an open `G ⊆ O` around `L` on which `J' = J` and `φ = f`, and
`U = V ∪ G`. Over `G` the function `φ` is strictly plurisubharmonic on the complex manifold of `J'`
on `O'`, since `(J', σ, X, φ)` is still Stein there, so
`SymplecticGeometry.exists_isSteinStructureOn_restrictOpen_of_le` gives the Stein structure of
`φ` on `U`, with its field read on that complex manifold, hence equal to `X` along the disc.
On `G` it agrees with `σ` and `X` (`IsSteinStructureOn.eq_of_eqOn`, after pulling
`(J', σ, X, φ)` back to `U`). When `f` has the level form `f p + (c - f p) ‖x‖²` on the disc,
the forward flow keeps its part of radius `r₁` (`IsWeinsteinStructure.flow_apply_mem_image_ball`),
so the pullbacks of both forms along it vanish
(`IsWeinsteinStructure.mpullback_eq_zero_of_isLiouvilleVectorField_of_image_subset_stableSet`).
Finally `σ` tames `J'` near the disc and the Stein form tames it everywhere on `U`, so every
convex combination of the two is positive on `(v, J' v)` for `v ≠ 0`, hence nondegenerate.

The seventh theorem chains the second, the fourth and the sixth for a Weinstein structure that
is Stein for `J₀` near `{f ≤ 0}`, at a nondegenerate critical point `p` with `f p > 0` and no
critical point of `f` in `f ⁻¹' [a₁, f p)`. Nondegenerate critical points are isolated
(`TauCeti.IsManifoldNondegenerateCriticalPoint.eventually_notMem_criticalPoints`), so the second
theorem applies on an open `U ∋ p` in `{f > 0}` where `p` is the only zero of `X`. Its end
function `f₁` agrees with `f` off the compact set `K ⊆ U`, and in `U` only `p` is a zero of the
end field, so `f₁` has no critical point that `f` does not have
(`IsGradientLike.criticalPoints_subset`), hence none in `f₁ ⁻¹' [a₁, f p)` either, and the level
parametrization of the stable disc,
`IsWeinsteinStructure.exists_isSmoothEmbedding_stableSet_inter_preimage_Ici_eq_image_closedBall`,
gives the disc `ι` for the level `0` and a disc for the level `a₂`. The second makes the part
`Δ⁻` of the stable set where `a₂ ≤ f₁ ≤ 0` compact. Since every function of the homotopy is above
`f p - ε > 0` on `K`, the sublevel sets `{f₁ ≤ 0}` and `{f ≤ 0}` miss `K`, so they are equal, and
compact as `f₁` is proper and bounded below. The fourth theorem then
gives a structure `J` for which the end structure is Stein on an open set `O₁` around `{f ≤ δ}`,
where `J = J₀`, and on an open `B₁ ∋ p`, hence on `O₁ ⊔ B₁` (`IsSteinStructureOn.sup`). The
sixth theorem, for a compact set between `{f₁ ≤ 0} ∪ {p}` and `O₁ ⊔ B₁`, gives the local
structure, whose `J'` is `J₀` on an open set around `{f ≤ 0}`. Near `p` the structure `J'` is
`J`, which is the structure of the second theorem on `B₁`, so at `p` it reads as multiplication
by `i` through the chart of the point model, and the critical Hessian of the point model along
its stable disc,
`IsWeinsteinStructure.hasDefiniteSplit_criticalHessian_of_mpullback_eventuallyEq`, splits the
Hessian of `f₁` at `p` along the tangent space of `ι` at `0` and its image by `J'`.

The eighth theorem finishes the construction. It applies the normal form near a stable disc,
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhdsSet_of_subset_stableSet`, to the end of
the point model and the local structure of the seventh theorem, with `N = G`, the compact set
`Δ⁻ ∪ {p}` and the same `ε`. Along the closed unit disc the end function of the point model is
`f p * (1 - ‖x‖ ^ 2)`, with values in `[0, f p]`, so the `ε`-thickening of these values lies in
`(-ε, f p + ε)`, as does the interval `(f p - ε, f p + ε)` of the point model; the two homotopies
are concatenated by `SymplecticGeometry.IsWeinsteinHomotopy.trans_of_isRegularValue_of_notMem`
with `S = (-ε, f p + ε)`. At the end the structure is the local one on the open set that the
normal form gives around the disc and on the open set `N' ⊆ G` that it leaves fixed, so the Stein
structure of the local structure descends to their union (`IsSteinStructureOn.of_restrictOpen`).
Neither homotopy creates a critical point: in `U` the only zero of the fields of the point model
is `p` (`IsGradientLike.criticalPoints_subset`), and the normal form keeps the critical points.

## Main results

* `SymplecticGeometry.exists_isLocalDiffeomorph_symplecticFormAt_eq_modelHandle`: the map `q`
  above, with the pulled-back form equal to that of `σ` at `p`, and the Morse data of `φ ∘ q`
  at `p`, together with the chart `e` and the isomorphism `L'` in which `φ ∘ q` and the
  pulled-back Liouville field of `φ` read as the model.
* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_nhds`:
  a Weinstein homotopy, fixed off a compact subset of a given neighbourhood of a nondegenerate
  critical point `p`, to a structure that is Stein near `p` for an almost complex structure
  compatible with its form, and that reads near `p`, in a chart, as the point model.
* `SymplecticGeometry.IsWeinsteinStructure.exists_compatible_eqOn_isTotallyReal`: a structure
  compatible with the form of a Weinstein structure, equal to a Stein structure on a closed
  subset of the set where that is Stein and to a given compatible structure off that set, for
  which the tangent images of the discs in the stable sets of nondegenerate critical points are
  totally real.
* `SymplecticGeometry.IsWeinsteinStructure.exists_compatible_isSteinStructureOn_sublevel_and_nhds`:
  for an end structure that equals a structure Stein near `{f ≤ 0}` off a closed set where
  `f > 0`, and that is Stein near a point `p` with `f p > 0`, a compatible structure for which it
  is Stein on an open set around `{f ≤ δ}`, `δ > 0`, and near `p`, and totally real along
  stable discs.
* `IsWeinsteinStructure.exists_isIntegrable_isManifoldStrictlyPlurisubharmonicAt_disc`:
  along a disc in the stable set of a nondegenerate critical point, an almost complex structure
  equal to a given Stein one near a compact set `L`, integrable on an open set around `L` and
  the disc, and a function equal to `f` near `L` and on the disc of a radius `r₁ > 1`,
  strictly plurisubharmonic near it, whose Liouville field is `X` there.
* `IsWeinsteinStructure.exists_isSteinStructureOn_restrictOpen_nhds_disc`: for a disc of the
  level form, a Stein structure on an open set around it and around `L`, equal to the given
  structure near `L` and to `X` and `f` on the disc, with vanishing pullbacks to the disc and a
  nondegenerate segment from `σ` to its form there.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_restrictOpen_nhds_disc`:
  the point model at `p`, the level disc of its end structure, and a Stein structure along that
  disc that equals the end structure near the compact part `Δ⁻` of the stable set between two
  levels below `p`, and near `p`.
* `SymplecticGeometry.SteinGerm`: the data and properties of the Stein germ along the stable disc
  that the next theorem gives, with the basic facts about the end of its homotopy:
  `SteinGerm.isWeinsteinStructure_one`, `SteinGerm.Xt_one_eventuallyEq`,
  `SteinGerm.ft_one_eventuallyEq`, `SteinGerm.ft_one_apply`,
  `SteinGerm.isManifoldNondegenerateCriticalPoint_ft_one` and
  `SteinGerm.mem_criticalPoints_ft_one`.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_nhds_stableDisc`: the point
  model followed by the normal form near the stable disc, a Weinstein homotopy fixed off a compact
  set where `f > -ε`, creating no critical point, whose end structure is Stein for some `J'` on
  an open set around the disc, `Δ⁻` and `p`, and equals the end of the point model near them;
  the end function of the point model is positive where it differs from `f`, and its Hessian at
  `p` splits along the disc and its image by `J'`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  proof of Proposition 12.12, Lemma 8.7, Proposition 12.14 and the proof of Theorem 13.6
-/

public section

open scoped Manifold ContDiff Topology

open Module TauCeti TauCeti.SmoothAlmostComplexStructure

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {k m : ℕ}

/-- **The point model of a handle, read through a chart with the orientation of `σ`.** Let `M`
be modelled on a finite-dimensional complex space `E`, with a fiberwise nondegenerate form `σ`,
`p ∈ U` with `U` open, `L : E ≃L[ℂ] ℂᵏ × ℂᵐ` a complex linear isomorphism, `0 < a < b`, and `φ`
a smooth function on `E` equal to `c + Q ∘ L`, with `Q` the model handle function `b t - a s`.
Write `ω_φ = d(-dφ ∘ J)` for the form of `φ`, the form of `isSteinStructureOn_top`. Then there
are an open `W` with `p ∈ W ≤ U` and a smooth local diffeomorphism `q : W → E` with `q p = 0`
such that

* the pullback of `ω_φ` along `q` is nondegenerate, and its symplectic form at `p` is that of
  `σ`;
* `p` is a nondegenerate critical point of `φ ∘ q`, of value `c` and of Morse index `k`;
* `W` lies in the source of a chart `e` of the maximal atlas of `M`, and for some real linear
  isomorphism `L' : E ≃L[ℝ] ℂᵏ × ℂᵐ` the function `φ ∘ q` equals `x ↦ c + Q (L' (e x - e p))`
  on `W`, and `L' ∘ de_p = L ∘ dq_p`;
* if `a = 1` and `b = 2`, every vector field `Y` on `M` that agrees near `p`, on `W`, with the
  pullback along `q` of the Liouville field of `φ` reads in `e`, near `e p`, as
  `z ↦ L'⁻¹ (H (L' (z - e p)))`, with `H` the handle field `modelHandleField`. -/
theorem exists_isLocalDiffeomorph_symplecticFormAt_eq_modelHandle
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsNondegenerate) {p : M} {U : TopologicalSpace.Opens M}
    (hp : p ∈ U) (L : E ≃L[ℂ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) {φ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯}
    (hφ : ∀ z, φ z = c + modelHandle k m a b (L z)) :
    ∃ (W : TopologicalSpace.Opens M) (hpW : p ∈ W), W ≤ U ∧
      ∃ (q : W → E) (hq : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q), q ⟨p, hpW⟩ = 0 ∧
      ∃ hnd : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback q hq.contMDiff
          (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E E).covectorComplexStructure
            (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))))),
        hnd.symplecticFormAt ⟨p, hpW⟩ = hσ.symplecticFormAt p ∧
        IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (φ ∘ q) ⟨p, hpW⟩ ∧
        (φ ∘ q) ⟨p, hpW⟩ = c ∧ manifoldMorseIndex 𝓘(ℝ, E) (φ ∘ q) ⟨p, hpW⟩ = k ∧
      ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) (⊤ : ℕ∞) M, p ∈ e.source ∧ (W : Set M) ⊆ e.source ∧
      ∃ L' : E ≃L[ℝ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
        (∀ x, (φ ∘ q) x = c + modelHandle k m a b (L' (e x - e p))) ∧
        (∀ v : TangentSpace 𝓘(ℝ, E) (⟨p, hpW⟩ : W),
          L' (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p v) = L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q ⟨p, hpW⟩ v)) ∧
        (a = 1 → b = 2 → ∀ Y : (x : M) → TangentSpace 𝓘(ℝ, E) x,
          (∀ᶠ x in nhds p, ∀ hx : x ∈ W,
            Y x = VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q (dCLiouvilleField φ) ⟨x, hx⟩) →
          VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm Y =ᶠ[nhds (e p)]
            fun z ↦ L'.symm (modelHandleField k m (L' (z - e p)))) := by
  have hb : 0 < b := ha.trans hab
  have hpsh (z : E) : IsManifoldStrictlyPlurisubharmonicAt E φ z := by
    rw [show ⇑φ = fun y ↦ c + modelHandle k m a b (L y) from funext hφ]
    exact isManifoldStrictlyPlurisubharmonicAt_const_add_modelHandle_comp _ L hb hab z
  have hnd₀ := (isKahler_mextDerivₗ_covectorComplexStructure hpsh).isNondegenerate
  -- The part `W` of `U` in the chart at `p`.
  set e := chartAt E p
  set W : TopologicalSpace.Opens M := U ⊓ ⟨e.source, e.open_source⟩
  have hpW : p ∈ W := ⟨hp, mem_chart_source E p⟩
  -- A linear symplectomorphism `T` from the form of `σ` at `p` to that of `ω_φ` at `0`.
  obtain ⟨T, hT⟩ := SymplecticForm.exists_isSymplectomorphism (hσ.symplecticFormAt p)
    (hnd₀.symplecticFormAt (0 : E)) rfl
  set T' : E ≃L[ℝ] E := T.toContinuousLinearEquiv
  set A : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
    (Diffeomorph.smulAdd ∞ (1 : ℝ) (-e p) one_ne_zero).trans T'.toDiffeomorph
  have hA : ⇑A = fun z ↦ T' (z - e p) := funext fun z ↦ by
    simp [A, sub_eq_add_neg]
  set q : W → E := fun x ↦ A (e x)
  have he : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : W ↦ e x) :=
    e.isLocalDiffeomorph_restrict_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)
      fun _ hx ↦ hx.2
  have hq : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q := fun x ↦
    (he x).comp (hg := A.isLocalDiffeomorph _)
  have hq0 : q ⟨p, hpW⟩ = 0 := by simp [q, hA]
  -- The differential of `A` is `T` everywhere.
  have hAd' (z : E) : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) A z (T' : E →L[ℝ] E) := by
    rw [hA]
    simpa [Function.comp_def] using
      (T'.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const (e p))).hasMFDerivAt
  -- The chain rule for `q = A ∘ e`: the differential of `q` at `x` is `T ∘ de_x`.
  have hdqx (x : W) (v : TangentSpace 𝓘(ℝ, E) x) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q x v =
        (T' : E →L[ℝ] E) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) := by
    rw [show q = A ∘ (fun x : W ↦ e x) from rfl,
      mfderiv_comp x (hAd' (e x)).mdifferentiableAt ((he _).mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, show (fun x : W ↦ e x) = e ∘ Subtype.val from rfl,
      TauCeti.Manifold.mfderiv_comp_subtype_val_apply, (hAd' (e x)).mfderiv]
    -- The equation lives in the tangent space at `(A ∘ fun x ↦ e x) x`, which is the point
    -- `q x` of the goal only once the composition is unfolded.
    rfl
  -- The differential of `q` at `p` is `T`.
  have hdq (v : TangentSpace 𝓘(ℝ, E) (⟨p, hpW⟩ : W)) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q ⟨p, hpW⟩ v = T v := by
    rw [hdqx, mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source E p)]
    exact congrArg T (tangentCoordChange_self (I := 𝓘(ℝ, E)) (x := p) (by simp))
  set ψ : W → EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) := fun x ↦ L (q x)
  have hφq : ⇑φ ∘ q = (c + ·) ∘ modelHandle k m a b ∘ ψ := funext fun x ↦ by simp [ψ, hφ]
  have hψp : ψ ⟨p, hpW⟩ = 0 := by simp [ψ, hq0]
  have hψ : IsLocalDiffeomorphAt 𝓘(ℝ, E)
      𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) ∞ ψ ⟨p, hpW⟩ :=
    (hq _).comp (hg := ContinuousLinearEquiv.coe_restrictScalars' ℝ L ▸
      (L.restrictScalars' ℝ).toDiffeomorph.isLocalDiffeomorph _)
  have hnd := hnd₀.isNondegenerate_mpullback_of_isLocalDiffeomorph hq
  -- The forms of `ω_φ` at `q p = 0` and at `0` agree, as functions on `E`.
  have key : ∀ y : E, y = 0 → ∀ u u' : E, SmoothBundleForm.eval₂ (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E E).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) y u u' =
      SmoothBundleForm.eval₂ (mextDerivₗ 𝓘(ℝ, E) 1
        ((ofComplexManifold E E).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) 0 u u' := by
    rintro _ rfl u u'
    rfl
  -- `φ ∘ q` and the Liouville field of `φ`, read in the chart `e` through `L' = L ∘ T`.
  set L' : E ≃L[ℝ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) :=
    T'.trans (L.restrictScalars' ℝ)
  have hL' (z : E) : L' z = L (T' z) := by simp [L']
  have hL'symm (w : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
      L'.symm w = T'.symm ((L.restrictScalars' ℝ).symm w) := by simp [L']
  have hf (x : W) : (φ ∘ q) x = c + modelHandle k m a b (L' (e x - e p)) := by
    simp [q, hA, hφ, hL']
  have hX (ha1 : a = 1) (hb2 : b = 2) (Y : (x : M) → TangentSpace 𝓘(ℝ, E) x)
      (hY : ∀ᶠ x in nhds p, ∀ hx : x ∈ W,
        Y x = VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q (dCLiouvilleField φ) ⟨x, hx⟩) :
      VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm Y =ᶠ[nhds (e p)]
        fun z ↦ L'.symm (modelHandleField k m (L' (z - e p))) := by
    subst ha1 hb2
    obtain ⟨t, htY, ht, hpt⟩ := eventually_nhds_iff.1 hY
    -- On `U' = W ∩ t`, the field `Y` is the pullback along `e` of the field `Z` below.
    set U' : TopologicalSpace.Opens M := W ⊓ ⟨t, ht⟩
    have hU' : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : U' ↦ e x) :=
      e.isLocalDiffeomorph_restrict_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)
        fun _ hx ↦ hx.1.2
    set Z : (z : E) → TangentSpace 𝓘(ℝ, E) z :=
      fun z ↦ L'.symm (modelHandleField k m (L' (z - e p)))
    refine VectorField.mpullback_symm_eventuallyEq_of_forall_eq_mpullback (U := U')
      (IsManifold.maximalAtlas_subset_of_le (m := 1) (n := ∞) (by simp)
        (IsManifold.chart_mem_maximalAtlas p)) (fun _ hx ↦ hx.1.2) Z (fun x hx ↦ ?_)
      (show p ∈ U' from ⟨hpW, hpt⟩)
    have hxW : x ∈ W := hx.1
    rw [htY x hx.2 hxW]
    refine (VectorField.mpullback_apply_eq_iff ((hq ⟨x, hxW⟩).isInvertible_mfderiv (by simp))
      _ _).2 ?_
    -- `de` sends the pullback of `Z` to `Z`.
    have h₁ := (hU' ⟨x, hx⟩).mfderiv_apply_mpullback (by simp) Z
    have h₂ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x
        (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : U' ↦ e y) Z ⟨x, hx⟩) = Z (e x) :=
      (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := U') (f := e) _).symm.trans h₁
    refine (hdqx ⟨x, hxW⟩ _).trans ?_
    rw [h₂, dCLiouvilleField_const_add_modelHandle_comp L hφ]
    have hZ : (T' : E →L[ℝ] E) (Z (e x)) =
        (L.restrictScalars' ℝ).symm (modelHandleField k m (L (T' (e x - e p)))) := by
      simp only [Z, hL', hL'symm, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
    have hqx : q ⟨x, hxW⟩ = T' (e x - e p) := by simp [q, hA]
    exact hZ.trans (congrArg (fun y ↦ (L.restrictScalars' ℝ).symm (modelHandleField k m (L y)))
      hqx.symm)
  refine ⟨W, hpW, inf_le_left, q, hq, hq0, hnd, ?_, ?_, ?_, ?_, e,
    IsManifold.chart_mem_maximalAtlas p, mem_chart_source E p, fun _ hx ↦ hx.2, L', hf,
    fun v ↦ by rw [hdqx]; exact hL' _, hX⟩
  · refine SymplecticForm.toBilinForm_injective (LinearMap.ext₂ fun v w ↦ ?_)
    rw [SmoothTwoForm.IsNondegenerate.toBilinForm_symplecticFormAt, SmoothForm.bilinFormAt_apply,
      SmoothForm.eval₂_mpullback, hdq, hdq]
    exact (key _ hq0 _ _).trans ((hnd₀.symplecticFormAt_apply 0 _ _).symm.trans
      (SymplecticForm.isSymplectomorphism_iff.1 hT v w))
  · rw [hφq]
    exact isManifoldNondegenerateCriticalPoint_comp_modelHandle_comp hψ (by simp) hψp ha hb
      (contDiffAt_const.add contDiffAt_id) (by simp)
  · simp [hq0, hφ]
  · rw [hφq]
    exact manifoldMorseIndex_comp_modelHandle_comp hψ (by simp) hψp ha hb
      (contDiffAt_const.add contDiffAt_id) (by simp)

/-- **The point model made Stein near a nondegenerate critical point.** Let `(σ, X, f)` be a
Weinstein structure on a Hausdorff manifold `M` modelled on a finite-dimensional complex space
`E`, `p` a nondegenerate critical point of `f`, `U` an open neighbourhood of `p` in which `p` is
the only zero of `X`, and `ε > 0`. Then there are a compact `K ⊆ U` and a Weinstein homotopy
`(σt, Xt, ft)` that

* starts at `(σ, X, f)` and equals it at every time outside `K`;
* has `p` as the only zero of each `Xt t` in `U`;
* maps `K` into `(f p - ε, f p + ε)` by every `ft t`, and keeps as regular values of every `ft t`
  the regular values of `f` outside that interval;

and whose end `(σt 1, Xt 1, ft 1)` is, near `p`, the point model of index `k`, the Morse index of
`f` at `p`, with `k + m` the complex dimension of `E`. That is, there are

* a smooth almost complex structure `J` on `M` compatible with `σt 1` and an open `B` with
  `p ∈ B ≤ U` on which `(J, σt 1, Xt 1, ft 1)` is a Stein structure;
* a chart `e` of the maximal atlas of `M` at `p` and a real linear isomorphism
  `L' : E ≃L[ℝ] ℂᵏ × ℂᵐ` in which, near `p`, the field `Xt 1` reads as
  `z ↦ L'⁻¹ (H (L' (z - e p)))`, with `H` the handle field `modelHandleField`, and the function
  `ft 1` as `x ↦ ft 1 p + Q (L' (e x - e p))`, with `Q` the model handle function `2 t - s`;
  and `ft 1` takes the value `f p` at `p`, where it has a nondegenerate critical point of Morse
  index `k`;
* at `p`, `J` reads through `L' ∘ de_p` as multiplication by `i`:
  `L' (de_p (J p v)) = i • L' (de_p v)`.

The two readings in `e` are the hypotheses `hX` and `hf` of
`IsWeinsteinStructure.exists_isSmoothEmbedding_stableSet_inter_preimage_Ici_eq_image_closedBall`
for the end structure. -/
theorem IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_nhds [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
    (hW : IsWeinsteinStructure σ X f) {p : M}
    (hpf : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {U : TopologicalSpace.Opens M}
    (hp : p ∈ U) (h0 : ∀ x ∈ U, X x = 0 → x = p) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧
      ∃ (σt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
        (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
        IsWeinsteinHomotopy σt Xt ft ∧ σt 0 = σ ∧ Xt 0 = X ∧ ft 0 = f ∧
        (∀ t, ∀ x ∉ K, (σt t).val x = σ.val x ∧ Xt t x = X x ∧ ft t x = f x) ∧
        (∀ t, ∀ x ∈ U, Xt t x = 0 → x = p) ∧
        (∀ t, ft t '' K ⊆ Set.Ioo (f p - ε) (f p + ε)) ∧
        (∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Set.Ioo (f p - ε) (f p + ε) →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c) ∧
        ∃ J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M, (σt 1).Compatible J ∧
        ∃ B : TopologicalSpace.Opens M, p ∈ B ∧ B ≤ U ∧
          IsSteinStructureOn J (σt 1) (Xt 1) (ft 1) B ∧
        ∃ k m : ℕ, k + m = finrank ℂ E ∧ manifoldMorseIndex 𝓘(ℝ, E) f p = k ∧
        IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (ft 1) p ∧
        manifoldMorseIndex 𝓘(ℝ, E) (ft 1) p = k ∧
        ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) (⊤ : ℕ∞) M, p ∈ e.source ∧
        ∃ L' : E ≃L[ℝ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
          VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (Xt 1) =ᶠ[nhds (e p)]
            (fun z ↦ L'.symm (modelHandleField k m (L' (z - e p)))) ∧
          (∀ᶠ x in nhds p, ft 1 x = ft 1 p + modelHandle k m 1 2 (L' (e x - e p))) ∧
          ft 1 p = f p ∧
          ∀ v, L' (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p (J.toEndomorphism p v)) =
            Complex.I • L' (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p v) := by
  have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
  -- The model `φ = f p + Q ∘ L` on `E`, with `k` the Morse index of `f` at `p`.
  set k := manifoldMorseIndex 𝓘(ℝ, E) f p
  set m := finrank ℂ E - k
  have hkm : k + m = finrank ℂ E :=
    Nat.add_sub_cancel' (hW.manifoldMorseIndex_le_finrank_complex hpf)
  let L : E ≃L[ℂ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [hkm])
  let φ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ := ⟨fun z ↦ f p + modelHandle k m 1 2 (L z),
    contMDiff_iff_contDiff.2 (contDiff_const.add
      ((contDiff_modelHandle 1 2).comp
        (by exact (L.toContinuousLinearMap.restrictScalars ℝ).contDiff)))⟩
  have hφ (z : E) : φ z = f p + modelHandle k m 1 2 (L z) := rfl
  have hpsh (z : E) : IsManifoldStrictlyPlurisubharmonicAt E φ z := by
    rw [show ⇑φ = fun y ↦ f p + modelHandle k m 1 2 (L y) from funext hφ]
    exact isManifoldStrictlyPlurisubharmonicAt_const_add_modelHandle_comp _ L two_pos
      one_lt_two z
  have hk := (isKahler_mextDerivₗ_covectorComplexStructure hpsh).compatible
  set τ := mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E E).covectorComplexStructure
    (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))
  -- The model read through `q : W → E`, as a Stein structure on all of `W`.
  obtain ⟨W, hpW, hWU, q, hq, -, hnd, hsym, hcrit, hval, hidx, e, he, hpe, -, L', hf', hLq,
      hX'⟩ :=
    exists_isLocalDiffeomorph_symplecticFormAt_eq_modelHandle hW.isSymplectic.isNondegenerate hp
      L one_pos one_lt_two hφ
  have : SigmaCompactSpace W := TauCeti.Manifold.sigmaCompactSpace_opens 𝓘(ℝ, E) W
  have hS := (isSteinStructureOn_top hpsh).pullback hq
  rw [map_top] at hS
  -- The orientation of the form of `hnd` at `p`, which is that of `hS.isSymplectic`.
  have hor := congrArg (fun s ↦ s.orientation (k := finrank ℝ E) rfl) hsym
  -- Deform `(σ, X, f)` to the model near `p`.
  obtain ⟨K, hK, hKW, σt, Xt, ft, hH, hσ0, hX0, hf0, hfix, hzero, hend, him, hreg⟩ :=
    hW.exists_isWeinsteinHomotopy_eq_nhds_of_isManifoldNondegenerateCriticalPoint hpf hpW
      (fun x hx ↦ h0 x (hWU hx)) hS.isSymplectic hor hS.contMDiff_tangent
      hS.isLiouvilleVectorField hS.contMDiff hcrit hval hidx
      (hS.isGradientLikeAt (Set.mem_univ _)) hε
  have hzeroU (t : unitInterval) : ∀ x ∈ U, Xt t x = 0 → x = p :=
    Set.eq_of_apply_eq_zero_of_forall_notMem_eq (fun x hx ↦ (hfix t x (hx <| hKW ·)).2.1)
      (hzero t) h0
  -- An almost complex structure compatible with `σt 1`, equal near `p` to the model's.
  have hnd1 := (hH.isWeinsteinStructure 1).isSymplectic.isNondegenerate
  obtain ⟨J, hJ, B, hBo, hpB, hBW, hJB⟩ :=
    hnd1.exists_compatible_restrictOpen_eq_localPullback hpW hq (ofComplexManifold E E) τ
      (by
        filter_upwards [hend] with y hy v w
        rw [← SmoothForm.eval₂_mpullback q hq.contMDiff, Manifold.tangentSpaceOpenEquiv_apply,
          Manifold.tangentSpaceOpenEquiv_apply]
        rw [SmoothBundleForm.eval₂_apply]
        exact (congrArg (fun a ↦ a ![v, w]) hy.1.symm).trans
          (SmoothBundleForm.eval₂_apply (σt 1) (y : M) v w).symm)
      (Filter.Eventually.of_forall fun y ↦
        ⟨fun v w ↦ hk.invariant.apply (q y) v w, fun v hv ↦ SmoothTwoForm.tames_iff.1 hk.tames
          (q y) v hv⟩)
  -- An open set `V` of `W` around `p` on which the end structure is the model.
  obtain ⟨V, hVend, hVo, hpV⟩ := mem_nhds_iff.1 hend
  have hVo' : IsOpen (Subtype.val '' V : Set M) := W.isOpen.isOpenMap_subtypeVal V hVo
  set B' : TopologicalSpace.Opens M := ⟨B ∩ Subtype.val '' V, hBo.inter hVo'⟩
  have hpB' : p ∈ B' := ⟨hpB, ⟨p, hpW⟩, hpV, rfl⟩
  have hSB : IsSteinStructureOn J (σt 1) (Xt 1) (ft 1) B' :=
    hS.of_restrictOpen (fun x hx ↦ hBW hx.1) (fun x hx ↦ hJB x hx.1)
      (fun x hx ↦ (hVend (Subtype.val_injective.mem_set_image.1 hx.2)).1)
      (fun x hx ↦ (hVend (Subtype.val_injective.mem_set_image.1 hx.2)).2.1)
      fun x hx ↦ (hVend (Subtype.val_injective.mem_set_image.1 hx.2)).2.2
  have hnV : Subtype.val '' V ∈ nhds p := hVo'.mem_nhds ⟨⟨p, hpW⟩, hpV, rfl⟩
  have hf1 : ∀ᶠ x in nhds p, ft 1 x = f p + modelHandle k m 1 2 (L' (e x - e p)) := by
    filter_upwards [hnV] with x hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (hVend hy).2.2.trans (hf' y)
  have hp1 : ft 1 p = f p := by simpa using hf1.self_of_nhds
  -- Near `p`, read in `W`, the end function is the model `φ ∘ q`, so it has its Morse data.
  have hVf : (ft 1 ∘ Subtype.val : W → ℝ) =ᶠ[nhds ⟨p, hpW⟩] ⇑φ ∘ q :=
    Filter.mem_of_superset (hVo.mem_nhds hpV) fun y hy ↦ (hVend hy).2.2
  have hcrit1 : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (ft 1) p :=
    isManifoldNondegenerateCriticalPoint_comp_subtypeVal_iff.1
      (hcrit.congr_of_eventuallyEq hVf.symm)
  have hidx1 : manifoldMorseIndex 𝓘(ℝ, E) (ft 1) p = k := by
    rw [← manifoldMorseIndex_comp_subtypeVal (⟨p, hpW⟩ : W),
      manifoldMorseIndex_congr_of_eventuallyEq hVf, hidx]
  refine ⟨K, hK, hKW.trans hWU, σt, Xt, ft, hH, hσ0, hX0, hf0, hfix, hzeroU, him, hreg, J, hJ,
    B', hpB', fun x hx ↦ hWU (hBW hx.1), hSB, k, m, hkm, rfl, hcrit1, hidx1, e, he, hpe, L',
    hX' rfl rfl (Xt 1) ?_, by rwa [hp1], hp1, fun v ↦ ?_⟩
  · filter_upwards [hnV] with x hx hxW
    exact (hVend (show (⟨x, hxW⟩ : W) ∈ V from Subtype.val_injective.mem_set_image.1 hx)).2.1
  -- At `p`, `J` is the pullback of the structure of `E` along `q`, and `L' ∘ de_p = L ∘ dq_p`.
  have hJp : J.toEndomorphism p v =
      (SmoothAlmostComplexStructure.localPullback hq (ofComplexManifold E E)).toEndomorphism
        ⟨p, hpW⟩ v := by
    rw [← hJB ⟨p, hpW⟩ hpB]
    exact (((restrictOpen_apply J W ⟨p, hpW⟩ v).trans
      (Manifold.tangentSpaceOpenEquiv_symm_apply _ _)).trans
        (congrArg (J.toEndomorphism p) (Manifold.tangentSpaceOpenEquiv_apply _ v))).symm
  have hdq : L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q ⟨p, hpW⟩ (J.toEndomorphism p v)) =
      Complex.I • L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q ⟨p, hpW⟩ v) := by
    rw [hJp]
    exact (congrArg L ((mfderiv_localPullback_apply hq _ ⟨p, hpW⟩ v).trans
      (ofComplexManifold_apply (M := E) _ _))).trans (map_smul L _ _)
  exact (hLq _).trans (hdq.trans (congrArg (Complex.I • ·) (hLq v).symm))

/-- **A compatible structure that extends a Stein one from a closed set, totally real along
stable discs.** Let `(σ, X, f)` be a Weinstein structure on a Hausdorff manifold `M`,
Stein for `J₀` on an open set `O`, let `J₁` be a smooth almost complex structure compatible with
`σ` on all of `M`, and let `A ⊆ O` be closed. Then there is a smooth almost complex structure
`J` compatible with `σ` on all of `M` that equals `J₀` on `A` and `J₁` outside `O`. Moreover, for
every nondegenerate critical point `p` of `f` and every `ι : F → M` differentiable on an open set
`s` with `ι '' s` in the stable set of `p`, the images of the differentials of `ι` at the points
of `s` are totally real for `J`.

The structure is Tau Ceti's extension
`TauCeti.SmoothTwoForm.Compatible.exists_compatible_eqOn` of `J₀` from `A`, with background
`J₁`; `J₀` is compatible with `σ` on `O` by `IsSteinStructureOn.compatible`, and `M` is
σ-compact since `f` is proper. Total reality is
`IsWeinsteinStructure.isTotallyReal_range_mfderiv_of_image_subset_stableSet`. -/
theorem IsWeinsteinStructure.exists_compatible_eqOn_isTotallyReal [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
    (hW : IsWeinsteinStructure σ X f) {J₀ J₁ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    {O : TopologicalSpace.Opens M} (hS : IsSteinStructureOn J₀ σ X f O)
    (hJ₁ : σ.Compatible J₁) {A : Set M} (hA : IsClosed A) (hAO : A ⊆ O) :
    ∃ J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M, σ.Compatible J ∧
      (∀ x ∈ A, J.toEndomorphism x = J₀.toEndomorphism x) ∧
      (∀ x ∉ O, J.toEndomorphism x = J₁.toEndomorphism x) ∧
      ∀ {p : M}, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : F → M} {s : Set F},
        IsOpen s → MDifferentiableOn 𝓘(ℝ, F) 𝓘(ℝ, E) ι s → ι '' s ⊆ hW.flow.stableSet p →
        ∀ x ∈ s, IsTotallyReal (J.toEndomorphism (ι x)).toLinearMap
          (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap) := by
  have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
  have hσ := hW.isSymplectic.isNondegenerate
  have hs₀ : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
        x (LinearMap.toContinuousLinearMap (J₀.almostComplexStructureAt x).toLinearMap)) O := by
    simpa only [toContinuousLinearMap_almostComplexStructureAt] using
      J₀.toEndomorphism.contMDiff.contMDiffOn
  obtain ⟨J, hJ, hJA, hJO, -⟩ := hJ₁.exists_compatible_eqOn
    (fun x ↦ J₀.almostComplexStructureAt x) (fun x hx ↦ hS.compatible hσ hx) O.isOpen hA hAO hs₀
  have hend {K K' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {x : M}
      (h : K.almostComplexStructureAt x = K'.almostComplexStructureAt x) :
      K.toEndomorphism x = K'.toEndomorphism x := by
    rw [← toContinuousLinearMap_almostComplexStructureAt, h,
      toContinuousLinearMap_almostComplexStructureAt]
  exact ⟨J, hJ, fun x hx ↦ hend (hJA x hx), fun x hx ↦ hend (hJO x hx),
    fun hp _ _ _ _ _ hs hι hιs x hx ↦ hW.isTotallyReal_range_mfderiv_of_image_subset_stableSet hp
      ((hι x hx).mdifferentiableAt (hs.mem_nhds hx)) (hs.mem_nhds hx) hιs
      (SmoothTwoForm.tames_iff.1 hJ.tames _)⟩

/-- **A compatible structure that is Stein near a sublevel and near a point, totally real along
stable discs.** Let `(σ, X, f)` be a Weinstein structure on a Hausdorff manifold `M`, Stein for
`J₀` on an open set `O` that contains the sublevel `{f ≤ 0}`, and let `(σ', X', f')` be a
Weinstein structure that equals `(σ, X, f)` outside a closed set `K` on which `f > 0`. Let `J₁`
be a smooth almost complex structure compatible with `σ'` on all of `M` for which
`(σ', X', f')` is Stein on an open set `B`, and let `p ∈ B` with `f p > 0`. Then there are
`δ > 0`, a smooth almost complex structure `J` compatible with `σ'` on all of `M`, and open sets
`O₁` and `B₁` such that

* `{f ≤ δ} ⊆ O₁ ⊆ O`, `O₁` misses `K`, `J` equals `J₀` on `O₁`, and `(J, σ', X', f')` is a
  Stein structure on `O₁`;
* `p ∈ B₁ ⊆ B`, `J` equals `J₁` on `B₁`, and `(J, σ', X', f')` is a Stein structure on `B₁`;
* for every nondegenerate critical point `q` of `f'` and every `ι : F → M` differentiable on an
  open set `s` with `ι '' s` in the stable set of `q` for `X'`, the images of the differentials
  of `ι` at the points of `s` are totally real for `J`. -/
theorem IsWeinsteinStructure.exists_compatible_isSteinStructureOn_sublevel_and_nhds [T2Space M]
    {σ σ' : SmoothTwoForm 𝓘(ℝ, E) M} {X X' : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f f' : M → ℝ}
    (hW : IsWeinsteinStructure σ X f) (hW' : IsWeinsteinStructure σ' X' f')
    {J₀ J₁ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {O B : TopologicalSpace.Opens M}
    (hS : IsSteinStructureOn J₀ σ X f O) (hO : f ⁻¹' Set.Iic 0 ⊆ O) {K : Set M}
    (hK : IsClosed K) (hKf : ∀ x ∈ K, 0 < f x)
    (hfix : ∀ x ∉ K, σ'.val x = σ.val x ∧ X' x = X x ∧ f' x = f x)
    (hJ₁ : σ'.Compatible J₁) (hS₁ : IsSteinStructureOn J₁ σ' X' f' B) {p : M} (hpB : p ∈ B)
    (hp : 0 < f p) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M, σ'.Compatible J ∧
      (∃ O₁ : TopologicalSpace.Opens M, f ⁻¹' Set.Iic δ ⊆ O₁ ∧ O₁ ≤ O ∧ Disjoint (O₁ : Set M) K ∧
        (∀ x ∈ O₁, J.toEndomorphism x = J₀.toEndomorphism x) ∧
        IsSteinStructureOn J σ' X' f' O₁) ∧
      (∃ B₁ : TopologicalSpace.Opens M, p ∈ B₁ ∧ B₁ ≤ B ∧
        (∀ x ∈ B₁, J.toEndomorphism x = J₁.toEndomorphism x) ∧
        IsSteinStructureOn J σ' X' f' B₁) ∧
      ∀ {q : M}, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f' q →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : F → M} {s : Set F},
        IsOpen s → MDifferentiableOn 𝓘(ℝ, F) 𝓘(ℝ, E) ι s → ι '' s ⊆ hW'.flow.stableSet q →
        ∀ x ∈ s, IsTotallyReal (J.toEndomorphism (ι x)).toLinearMap
          (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap) := by
  have hf := hW.isProperMap.continuous
  -- A level `c ∈ (0, f p)` with `{f ≤ c}` inside `O \ K`, and a level `c'` between `c` and `f p`.
  have hD : IsOpen ((O : Set M) \ K) := O.isOpen.sdiff hK
  obtain ⟨c, ⟨hc0, hcp⟩, hcD, -⟩ := exists_mem_Ioo_preimage_Iic_subset hf hp
    (hW.isProperMap.isCompact_preimage_Iic hW.bddBelow _) hD
    fun x hx ↦ ⟨hO hx, fun hxK ↦ (hKf x hxK).not_ge hx⟩
  obtain ⟨c', hcc', hc'p⟩ := exists_between hcp
  -- The end structure is Stein for `J₀` on `(O \ K) ∩ {f < c'}`.
  let O' : TopologicalSpace.Opens M :=
    ⟨(O : Set M) \ K ∩ f ⁻¹' Set.Iio c', hD.inter (isOpen_Iio.preimage hf)⟩
  have hS' : IsSteinStructureOn J₀ σ' X' f' O' :=
    (hS.mono (O' := O') fun x hx ↦ hx.1.1).congr (fun _ _ ↦ rfl) (fun x hx ↦ (hfix x hx.1.2).1)
      (fun x hx ↦ (hfix x hx.1.2).2.1) fun x hx ↦ (hfix x hx.1.2).2.2
  have hcO' {x : M} (hx : f x ≤ c) : x ∈ O' :=
    ⟨hcD hx, hx.trans_lt hcc'⟩
  obtain ⟨J, hJ, hJA, hJO, htr⟩ :=
    hW'.exists_compatible_eqOn_isTotallyReal hS' hJ₁ (isClosed_Iic.preimage hf) fun _ ↦ hcO'
  have hJB {x : M} (hx : c' < f x) : J.toEndomorphism x = J₁.toEndomorphism x :=
    hJO x fun hx' ↦ (hx.trans hx'.2).false
  have hmem {x : M} (hx : x ∈ hf.sublevelOpens c) : f x ≤ c :=
    ((Continuous.mem_sublevelOpens _).1 hx).le
  refine ⟨c / 2, half_pos hc0, J, hJ, ⟨hf.sublevelOpens c,
    fun x (hx : f x ≤ c / 2) ↦ (Continuous.mem_sublevelOpens _).2 (by linarith),
    fun x hx ↦ (hcD (hmem hx)).1, Set.disjoint_left.2 fun x hx ↦ (hcD (hmem hx)).2,
    fun x hx ↦ hJA x (hmem hx), ?_⟩,
    ⟨B ⊓ ⟨f ⁻¹' Set.Ioi c', isOpen_Ioi.preimage hf⟩, ⟨hpB, hc'p⟩,
      inf_le_left, fun x hx ↦ hJB hx.2, ?_⟩, htr⟩
  · exact (hS'.mono fun x hx ↦ hcO' (hmem hx)).congr
      (fun x hx ↦ hJA x (hmem hx)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  · exact (hS₁.mono inf_le_left).congr (fun x hx ↦ hJB hx.2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      fun _ _ ↦ rfl

open Metric IntegrableModel in
/-- **An integrable structure and a Stein germ along a stable disc.** Let `(σ, X, f)` be a
Weinstein structure on a Hausdorff manifold `M`, `J` a smooth almost complex structure tamed by
`σ` such that `(J, σ, X, f)` is a Stein structure on an open set `O`, `p` a nondegenerate
critical point of `f`, and `ι : F → M` a smooth embedding, `finrank ℝ F` the Morse index of `f` at
`p`, with `ι '' ball 0 r` in the stable set of `p` for some `r > 1`. Let `L ⊆ O` be compact, with
`p ∈ L` and `ι '' sphere 0 1 ⊆ interior L`. Then there are a smooth almost complex structure `J'`,
an open set `O'` on which `J'` is integrable, with complex manifold `N` and map `e : N → M`, and a
radius `r₁ ∈ (1, r)` such that

* `J'` equals `J` on an open set `U` with `L ⊆ U ⊆ O'`;
* `σ` tames `J'` on an open set around `ι '' closedBall 0 r₁`;
* there are a function `φ` smooth on `O'` and an open set `V` with `ι '' closedBall 0 r₁ ⊆ V ⊆ O'`
  such that `φ ∘ e` is strictly plurisubharmonic at the points over `V`, `φ = f` near `L`, and at
  every point `ι x` with `‖x‖ ≤ r₁`, `φ (ι x) = f (ι x)` and `de` maps the Liouville field of
  `φ ∘ e` at each point over `ι x` to `X (ι x)`. -/
theorem IsWeinsteinStructure.exists_isIntegrable_isManifoldStrictlyPlurisubharmonicAt_disc
    [T2Space M] {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {f : M → ℝ} (hW : IsWeinsteinStructure σ X f) {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    (hJ : σ.Tames J) {O : TopologicalSpace.Opens M} (hS : IsSteinStructureOn J σ X f O)
    {p : M} (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (hk : finrank ℝ F = manifoldMorseIndex 𝓘(ℝ, E) f p) {ι : F → M}
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι) {r : ℝ} (hr : 1 < r)
    (hιs : ι '' ball 0 r ⊆ hW.flow.stableSet p) {L : Set M} (hL : IsCompact L)
    (hLO : L ⊆ O) (hpL : p ∈ L) (hιL : ι '' sphere 0 1 ⊆ interior L) :
    ∃ (J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (O' : TopologicalSpace.Opens M)
      (hJ' : (J'.restrictOpen O').IsIntegrable),
      (∃ U : Set M, IsOpen U ∧ L ⊆ U ∧ U ⊆ O' ∧
        ∀ x ∈ U, J'.toEndomorphism x = J.toEndomorphism x) ∧
      ∃ r₁, 1 < r₁ ∧ r₁ < r ∧
      (∃ T : Set M, IsOpen T ∧ ι '' closedBall 0 r₁ ⊆ T ∧
        ∀ y ∈ T, ∀ v : TangentSpace 𝓘(ℝ, E) y, v ≠ 0 → 0 < σ.eval₂ y v (J' y v)) ∧
      ∃ (φ : M → ℝ) (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ O') (V : Set M), IsOpen V ∧
        ι '' closedBall 0 r₁ ⊆ V ∧ V ⊆ O' ∧
        (∀ q, val hJ' q ∈ V → IsManifoldStrictlyPlurisubharmonicAt E (compVal hJ' hφ) q) ∧
        φ =ᶠ[𝓝ˢ L] f ∧
        ∀ x ∈ closedBall (0 : F) r₁, φ (ι x) = f (ι x) ∧ ∀ q, val hJ' q = ι x →
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hJ') q (dCLiouvilleField (compVal hJ' hφ) q) =
            X (ι x) := by
  have hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f := hW.isGeneralizedMorse.contMDiff
  have htame (x : M) (v : TangentSpace 𝓘(ℝ, E) x) (hv : v ≠ 0) : 0 < σ.eval₂ x v (J x v) :=
    SmoothTwoForm.tames_iff.1 hJ x v hv
  have hιd (x : F) : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) ι x :=
    hι.contMDiff.mdifferentiableAt (by simp)
  -- A compact `W` with `L ⊆ interior W` and `W ⊆ O`.
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
  have := ChartedSpace.secondCountable_of_sigmaCompact E M
  obtain ⟨W, hWc, hLW, hWO⟩ := exists_compact_between hL O.isOpen hLO
  -- Row 19f7: `J'`, integrable near `W ∪ ι '' closedBall 0 1`, equal to `J` on `W`.
  obtain ⟨J', Z, O', T, -, hZW, hJZ, hWO', hO', -, hDT, hT⟩ :=
    exists_isIntegrable_nhds_disc_of_tames J hS.isIntegrable hWc.isClosed hWO hr
      hι.contMDiff.contMDiffOn hι.isEmbedding.injective.injOn
      (fun x _ ↦ hι.isImmersion.mfderiv_injective (by simp) x)
      (fun x hx ↦ hW.isTotallyReal_range_mfderiv_of_image_subset_stableSet hp (hιd x)
        (isOpen_ball.mem_nhds hx) hιs (htame _))
      σ fun x _ ↦ htame _
  have hJW {x : M} (hx : x ∈ W) : J'.toEndomorphism x = J.toEndomorphism x :=
    hJZ x fun hxZ ↦ Set.disjoint_left.1 hZW hxZ hx
  have hT' : ∀ y ∈ (T : Set M) ∪ interior W, ∀ v : TangentSpace 𝓘(ℝ, E) y, v ≠ 0 →
      0 < σ.eval₂ y v (J' y v) := by
    rintro y (hy | hy) v hv
    · exact hT y hy v hv
    -- `J' y v` is notation for `J'.toEndomorphism y v`.
    · exact (congrArg (fun A ↦ 0 < σ.eval₂ y v (A v)) (hJW (interior_subset hy))).mpr
        (htame y v hv)
  -- A radius `R ∈ (1, r)` with `ι` sending the annulus `1 ≤ ‖x‖ ≤ R` into `interior W`.
  obtain ⟨R, hR1, hRr, hRW⟩ := exists_closedBall_diff_ball_subset_of_sphere_subset one_pos hr
    (isOpen_interior.preimage hι.contMDiff.continuous)
    (Set.image_subset_iff.1 (hιL.trans (interior_subset.trans hLW)))
  have hsplit {s : Set M} (h1 : ι '' closedBall 0 1 ⊆ s) (h2 : interior W ⊆ s) {y : F}
      (hy : ‖y‖ ≤ R) : ι y ∈ s := by
    rcases le_or_gt ‖y‖ 1 with hy1 | hy1
    · exact h1 ⟨y, mem_closedBall_zero_iff.2 hy1, rfl⟩
    · exact h2 (hRW ⟨mem_closedBall_zero_iff.2 hy, by simpa using hy1.le⟩)
  -- The radius `r₁ ∈ (1, R)`, and the embedding `κ = ι ∘ ρ` of `F` onto `ι '' ball 0 R`,
  -- with `ρ = (r₁ • ·)` on `closedBall 0 1`.
  set r₁ := (1 + R) / 2 with hr₁_def
  have hr₁ : 1 < r₁ := by linarith
  have hr₁R : r₁ < R := by linarith
  obtain ⟨ρ, hρ, hρR, hρ1⟩ :=
    exists_isSmoothEmbedding_range_eq_ball_eqOn_smul (E := F) (by linarith) hr₁R
  set κ : F → M := ι ∘ ρ
  have hκ : Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ κ := hι.comp_of_boundaryless hρ (by simp)
  have hκR (x : F) : ‖ρ x‖ < R := mem_ball_zero_iff.1 (hρR ▸ Set.mem_range_self x)
  have hκs : Set.range κ ⊆ hW.flow.stableSet p := by
    rintro _ ⟨x, rfl⟩
    exact hιs ⟨_, mem_ball_zero_iff.2 ((hκR x).trans hRr), rfl⟩
  have hκO' : Set.range κ ⊆ O' := by
    rintro _ ⟨x, rfl⟩
    exact hsplit (fun _ hy ↦ hWO' (Or.inr hy)) (fun _ hy ↦ hWO' (Or.inl (interior_subset hy)))
      (hκR x).le
  have hdisc' : κ '' closedBall 0 1 = ι '' closedBall 0 r₁ := by
    rw [Set.image_comp, hρ1.image_eq, Set.image_smul,
      smul_unitClosedBall_of_nonneg (by linarith)]
  have hdisc : ι '' closedBall 0 r₁ ⊆ (T : Set M) ∪ interior W := by
    rintro _ ⟨y, hy, rfl⟩
    exact hsplit (hDT.trans Set.subset_union_left) Set.subset_union_right
      ((mem_closedBall_zero_iff.1 hy).trans hr₁R.le)
  -- The field `Y` of `κ`, and the Stein structure of `J'` on `interior W`.
  obtain ⟨Y, hY, hYX, hYf⟩ :=
    hW.exists_contDiff_mfderiv_apply_eq_of_range_subset_stableSet hp hk hκ.isImmersion hκs
  set O₀ : TopologicalSpace.Opens M := ⟨interior W, isOpen_interior⟩
  have hS₀ : IsSteinStructureOn J' σ X f O₀ :=
    (hS.mono (O' := O₀) fun _ hx ↦ hWO (interior_subset hx)).congr
      (fun _ hx ↦ hJW (interior_subset hx)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  have hO₀O' : O₀ ≤ O' := fun _ hx ↦ hWO' (Or.inl (interior_subset hx))
  have hfO' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f O' := hfs.contMDiffOn
  -- Row 19g for `J'` on `O'`, with `φ₀ = f` on `interior W`.
  obtain ⟨φ, hφ, V, hV, hDV, hVO', hpsh, hφL, hφD⟩ :=
    hκ.exists_isManifoldStrictlyPlurisubharmonicAt_compVal_dCLiouvilleField_eq hO' hκO'
      (fun x hx ↦ hW.isTotallyReal_range_mfderiv_of_range_subset_stableSet hp
        (hκ.contMDiff.mdifferentiableAt (by simp)) hκs
        (hT' _ (hdisc (hdisc' ▸ Set.mem_image_of_mem κ hx))))
      hfO' hY (fun x _ ↦ hYf x) hfO' isOpen_interior hO₀O'
      (fun q hq ↦ (hS₀.isManifoldStrictlyPlurisubharmonicAt_compVal_and_of_le hO₀O' hO'
        hfO' hq).1)
      (fun x hx ↦ ⟨rfl, fun q hq ↦
        (hS₀.isManifoldStrictlyPlurisubharmonicAt_compVal_and_of_le hO₀O' hO' hfO'
          (q := q) (by rw [hq]; exact hx)).2.2.trans (by rw [hq, hYX])⟩)
      (fun x hx u ↦ by
        rw [hJW (interior_subset hx)]
        exact hW.mvfderiv_toEndomorphism_mfderiv_eq_zero_of_range_subset_stableSet hS hp
          (hκ.contMDiff.mdifferentiableAt (by simp)) hκs (hWO (interior_subset hx)) u)
      (fun x _ hY0 ↦ by
        have hX0 : X (κ x) = 0 := by rw [← hYX x, hY0]; exact ContinuousLinearMap.map_zero _
        have hcrit := hW.isGradientLike.eq_zero_iff.1 hX0
        by_cases hxp : κ x = p
        · exact hxp ▸ hLW hpL
        · exact absurd hcrit
            (hW.notMem_criticalPoints_of_mem_stableSet (hκs ⟨x, rfl⟩) hxp))
      hL hLW
  refine ⟨J', O', hO', ⟨interior W, isOpen_interior, hLW, hO₀O',
    fun _ hx ↦ hJW (interior_subset hx)⟩, r₁, hr₁, hr₁R.trans hRr,
    ⟨(T : Set M) ∪ interior W, T.isOpen.union isOpen_interior, hdisc, hT'⟩, φ, hφ, V, hV,
    hdisc' ▸ hDV, hVO', hpsh, hφL, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := hdisc' ▸ Set.mem_image_of_mem ι hy
  obtain ⟨hφf, hφX⟩ := hφD x hx
  refine ⟨hxy ▸ hφf, fun q hq ↦ (hφX q (hq.trans hxy.symm)).trans ((hYX _).trans ?_)⟩
  rw [hxy]

open Metric IntegrableModel in
/-- **A Stein structure along a stable disc, equal to the given one near a compact set.** Let
`(σ, X, f)` be a Weinstein structure on a Hausdorff manifold `M`, `J` a smooth almost complex
structure tamed by `σ` such that `(J, σ, X, f)` is a Stein structure on an open set `O`, `p` a
nondegenerate critical point of `f`, and `ι : F → M` a smooth embedding, `finrank ℝ F` the Morse
index of `f` at `p`, with `ι '' ball 0 r` in the stable set of `p` for some `r > 1` and
`f (ι x) = f p + (c - f p) * ‖x‖ ^ 2` on `ball 0 r` for some `c < f p`. Let `L ⊆ O` be compact,
with `p ∈ L` and `ι '' sphere 0 1 ⊆ interior L`. Then there are a smooth almost complex structure
`J'`, a function `φ` on `M`, an open set `U` and a Stein structure `(J'|U, ω', X', φ|U)` on all of
`U` such that

* `ω'` is closed, and `X'` is a smooth Liouville field of `ω'`, gradient-like for the smooth
  function `φ|U`;
* `X' = X` and `φ = f` at the points of `ι '' closedBall 0 1`;
* on an open set `G` with `L ⊆ G ⊆ U`, `J' = J` and `φ = f`, and `ω' = σ|U` and `X' = X` at the
  points of `U` over `G`;
* for some `r' > 1` with `ι '' ball 0 r' ⊆ U`, the pullbacks of `ω'` and of `σ|U` along `ι`,
  restricted to `ball 0 r'`, both vanish, and every form `σ|U + s • (ω' - σ|U)` with
  `s ∈ [0, 1]` is nondegenerate at the points of `ι '' closedBall 0 1`.

These are the hypotheses that
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhdsSet_of_subset_stableSet` asks of the
local structure `(ω', X', φ|U)`, with `N = G`. -/
theorem IsWeinsteinStructure.exists_isSteinStructureOn_restrictOpen_nhds_disc
    [T2Space M] {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {f : M → ℝ} (hW : IsWeinsteinStructure σ X f) {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    (hJ : σ.Tames J) {O : TopologicalSpace.Opens M} (hS : IsSteinStructureOn J σ X f O)
    {p : M} (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (hk : finrank ℝ F = manifoldMorseIndex 𝓘(ℝ, E) f p) {ι : F → M}
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι) {r : ℝ} (hr : 1 < r)
    (hιs : ι '' ball 0 r ⊆ hW.flow.stableSet p) {c : ℝ} (hcp : c < f p)
    (hιf : ∀ x ∈ ball (0 : F) r, f (ι x) = f p + (c - f p) * ‖x‖ ^ 2)
    {L : Set M} (hL : IsCompact L) (hLO : L ⊆ O) (hpL : p ∈ L)
    (hιL : ι '' sphere 0 1 ⊆ interior L) :
    ∃ (J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (φ : M → ℝ) (U : TopologicalSpace.Opens M)
      (ω' : SmoothTwoForm 𝓘(ℝ, E) U) (X' : (x : U) → TangentSpace 𝓘(ℝ, E) x),
      IsSteinStructureOn (J'.restrictOpen U) ω' X' (φ ∘ Subtype.val) ⊤ ∧
      ω'.IsClosed ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% X') ∧
      IsLiouvilleVectorField ω'.val X' ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (φ ∘ Subtype.val : U → ℝ) ∧
      IsGradientLike (φ ∘ Subtype.val : U → ℝ) X' ∧
      (∀ x : U, (x : M) ∈ ι '' closedBall 0 1 → X' x = X x ∧ φ x = f x) ∧
      (∃ G : Set M, IsOpen G ∧ L ⊆ G ∧ G ⊆ U ∧
        (∀ x ∈ G, J'.toEndomorphism x = J.toEndomorphism x ∧ φ x = f x) ∧
        ∀ x : U, (x : M) ∈ G →
          ω'.val x = (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ).val x ∧
          X' x = X x) ∧
      ∃ r', 1 < r' ∧ ∃ hιU : ι '' ball 0 r' ⊆ U,
        TauCeti.mpullback 𝓘(ℝ, F) 𝓘(ℝ, E)
            (fun z : (⟨ball (0 : F) r', isOpen_ball⟩ : TopologicalSpace.Opens F) ↦
              (⟨ι z, hιU (Set.mem_image_of_mem ι z.property)⟩ : U)) ω'.val = 0 ∧
        TauCeti.mpullback 𝓘(ℝ, F) 𝓘(ℝ, E)
            (fun z : (⟨ball (0 : F) r', isOpen_ball⟩ : TopologicalSpace.Opens F) ↦
              (⟨ι z, hιU (Set.mem_image_of_mem ι z.property)⟩ : U))
            (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ).val = 0 ∧
        ∀ x : U, (x : M) ∈ ι '' closedBall 0 1 → ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ((SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ +
            s • (ω' - SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ)
              ).bilinFormAt x).Nondegenerate := by
  have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
  -- `J'`, integrable on `O'`, and `φ`, strictly plurisubharmonic over `V`, from the theorem above.
  obtain ⟨J', O', hJ', ⟨G₀, hG₀, hLG₀, hG₀O', hJG₀⟩, r₁, hr₁, hr₁r, ⟨T, -, hDT, hTt⟩, φ, hφ,
      V, hV, hDV, hVO', hpsh, hφL, hφD⟩ :=
    hW.exists_isIntegrable_isManifoldStrictlyPlurisubharmonicAt_disc hJ hS hp hk hι hr hιs hL
      hLO hpL hιL
  obtain ⟨G₁, hG₁, hLG₁, hφG₁⟩ := mem_nhdsSet_iff_exists.1 hφL
  -- The open set `G ⊆ O` around `L` on which `J' = J` and `φ = f`.
  set G : TopologicalSpace.Opens M := ⟨G₀ ∩ G₁ ∩ O, (hG₀.inter hG₁).inter O.isOpen⟩
  have hLG : L ⊆ G := fun x hx ↦ ⟨⟨hLG₀ hx, hLG₁ hx⟩, hLO hx⟩
  have hGO' : G ≤ O' := fun x hx ↦ hG₀O' hx.1.1
  have hSG : IsSteinStructureOn J' σ X φ G :=
    (hS.mono (O' := G) fun x hx ↦ hx.2).congr (fun x hx ↦ hJG₀ x hx.1.1) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) fun x hx ↦ hφG₁ hx.1.2
  -- The Stein structure of `φ` on `U = V ∪ G`.
  set U : TopologicalSpace.Opens M := ⟨V ∪ G, hV.union G.isOpen⟩
  have hUO' : U ≤ O' := fun x hx ↦ hx.elim (fun h ↦ hVO' h) (fun h ↦ hGO' h)
  obtain ⟨-, ω', X', hSU, hX'e⟩ := exists_isSteinStructureOn_restrictOpen_of_le hJ' hφ hUO'
    fun q hq ↦ hq.elim (hpsh q) fun hqG ↦
      (hSG.isManifoldStrictlyPlurisubharmonicAt_compVal_and_of_le hGO' hJ' hφ hqG).1
  have : SigmaCompactSpace U := TauCeti.Manifold.sigmaCompactSpace_opens 𝓘(ℝ, E) U
  have hσU := hSU.isSymplectic
  -- Along the disc of radius `r₁`, the field `X'` is `X`.
  have hDU : ι '' closedBall 0 r₁ ⊆ U := fun x hx ↦ Or.inl (hDV hx)
  have hX'D (x : U) (hx : (x : M) ∈ ι '' closedBall 0 r₁) : X' x = X x := by
    obtain ⟨y, hy, hyx⟩ := hx
    have hq := val_ofModel hJ' ⟨x, hUO' x.property⟩
    rw [← hX'e x _ hq, (hφD y hy).2 _ (hq.trans hyx.symm), hyx]
  have hD1 : closedBall (0 : F) 1 ⊆ closedBall 0 r₁ := closedBall_subset_closedBall hr₁.le
  -- On `G`, the structure on `U` is that of `(J', σ, X, φ)`.
  have hSGU := hSG.pullback (TauCeti.isLocalDiffeomorph_subtype_val (U := U))
  rw [localPullback_subtype_val] at hSGU
  have hGU (x : U) (hx : (x : M) ∈ G) :=
    hSGU.eq_of_eqOn (hSU.mono le_top) (fun _ _ ↦ rfl) (x := x) hx
  -- The pullbacks along `ι` of both forms vanish on `ball 0 r₁`.
  have hιd : MDifferentiableOn 𝓘(ℝ, F) 𝓘(ℝ, E) ι (ball 0 r₁) :=
    (hι.contMDiff.mdifferentiable (by simp)).mdifferentiableOn
  have hιs₁ : ι '' ball 0 r₁ ⊆ hW.flow.stableSet p :=
    (Set.image_mono (ball_subset_ball hr₁r.le)).trans hιs
  have hιX := hW.flow_apply_mem_image_ball hp hk (hι.contMDiff.contMDiffOn.of_le (by simp))
    (fun x _ ↦ hι.isImmersion.mfderiv_injective (by simp) x) hιs hιf hcp hr₁r.le
  have hιU : ι '' ball 0 r₁ ⊆ U := (Set.image_mono ball_subset_closedBall).trans hDU
  have hpU : p ∈ U := Or.inr (hLG hpL)
  have hXU : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (T% (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → M) X)) :=
    VectorField.contMDiff_mpullback_subtypeVal hW.contMDiff_field.contMDiffOn
  have hXσU :=
    IsLiouvilleVectorField.mpullback_subtypeVal hW.contMDiff_field hW.isLiouvilleVectorField U
  refine ⟨J', φ, U, ω', X', hSU, hσU.isClosed, hSU.contMDiff_tangent,
    hSU.isLiouvilleVectorField, hSU.contMDiff, hSU.isGradientLike,
    fun x hx ↦ ⟨hX'D x (Set.image_mono hD1 hx), ?_⟩, ⟨G, G.isOpen, hLG, Set.subset_union_right,
      fun x hx ↦ ⟨hJG₀ x hx.1.1, hφG₁ hx.1.2⟩, fun x hx ↦ ⟨(hGU x hx).1, ?_⟩⟩, r₁, hr₁, hιU,
    hW.mpullback_eq_zero_of_isLiouvilleVectorField_of_image_subset_stableSet hp hιd hιs₁ hιX hιU
      hpU (hSU.contMDiff_tangent.of_le (by simp)) hSU.isLiouvilleVectorField
      fun x hx ↦ hX'D x (Set.image_mono ball_subset_closedBall hx),
    hW.mpullback_eq_zero_of_isLiouvilleVectorField_of_image_subset_stableSet hp hιd hιs₁ hιX hιU
      hpU (hXU.of_le (by simp)) hXσU fun x _ ↦ VectorField.mpullback_subtypeVal_apply X x, ?_⟩
  · obtain ⟨y, hy, hyx⟩ := hx
    exact hyx ▸ (hφD y (hD1 hy)).1
  · rw [(hGU x hx).2, VectorField.mpullback_subtypeVal_apply]
  · -- Both forms tame `J'` at the points of the disc, so every form of the segment between them
    -- does, and is nondegenerate.
    intro x hx s hs
    set σU := SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ
    set Jx := (J'.restrictOpen U).almostComplexStructureAt x
    have h₁ : ∀ v, v ≠ 0 → 0 < σU.bilinFormAt x v (Jx v) := fun v hv0 ↦ by
      have h := hTt x (hDT (Set.image_mono hD1 hx)) v hv0
      rw [almostComplexStructureAt_apply, SmoothForm.bilinFormAt_apply,
        SmoothTwoForm.eval₂_mpullback_subtype_val]
      simpa only [restrictOpen_apply, Manifold.tangentSpaceOpenEquiv_apply,
        Manifold.tangentSpaceOpenEquiv_symm_apply] using h
    have h₂ := (hSU.compatible hσU.isNondegenerate (Set.mem_univ x)).tames
    refine LinearMap.BilinForm.nondegenerate_of_apply_pos (J := Jx) fun v hv ↦ ?_
    convert LinearMap.BilinForm.sub_smul_add_smul_apply_pos (h₁ v hv) (h₂ v hv) hs using 1
    rw [SmoothTwoForm.IsNondegenerate.toBilinForm_symplecticFormAt]
    simp only [SmoothForm.bilinFormAt_add, SmoothForm.bilinFormAt_smul,
      SmoothForm.bilinFormAt_sub, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul]
    ring

open Metric in
/-- **The point model made Stein, with its stable disc and a Stein structure along the disc.** Let
`(σ, X, f)` be a Weinstein structure on a Hausdorff manifold `M` modelled on a finite-dimensional
complex space `E`, Stein for `J₀` on an open set `O ⊇ {f ≤ 0}`, and let `p` be a nondegenerate
critical point of `f` with `f p > 0`. Let `a₁ < a₂ < 0` be levels such that `f` has no critical
point in `f ⁻¹' [a₁, f p)`, and let `0 < ε < f p`. Then there are an open `U ∋ p` on which
`f > 0` and in which `p` is the only zero of `X`, a compact `K ⊆ U` and a Weinstein homotopy
`(σt, Xt, ft)` that starts at `(σ, X, f)`, equals it at every time outside `K`, has `p` as the
only zero of each `Xt t` in `U`, maps `K` into `(f p - ε, f p + ε)` by every `ft t`, and keeps
as regular values of every `ft t` the regular values of `f` outside that interval, as in
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_nhds`; and for its end
structure `(σ₁, X₁, f₁)`:

* `p` is a nondegenerate critical point of `f₁`, with `f₁ p = f p`, of Morse index `k`, the
  Morse index of `f` at `p`;
* there are a smooth embedding `ι : ℝᵏ → M` with `ι 0 = p` and `1 < r` such that `ι '' ball 0 r`
  lies in the stable set of `p` for `X₁`, `f₁ (ι x) = f p * (1 - ‖x‖ ^ 2)` on `ball 0 r`, and the
  part of that stable set where `f₁ ≥ 0` is `ι '' closedBall 0 1`;
* the part `Δ⁻` of that stable set where `a₂ ≤ f₁ ≤ 0` is compact, and contains `ι '' sphere 0 1`;
* there are a smooth almost complex structure `J'`, a function `φ`, an open `U'` and a Stein
  structure `(J'|U', ω', X', φ|U')` on all of `U'`, with the conclusions of
  `IsWeinsteinStructure.exists_isSteinStructureOn_restrictOpen_nhds_disc` for `(σ₁, X₁, f₁)`,
  except that the open set `G ⊆ U'` on which `φ = f₁`, `ω' = σ₁` and `X' = X₁` is said to
  contain `Δ⁻` and `p`, and that `J'` equals `J₀`, not the structure used inside the proof, on an
  open set `G' ⊆ G` around `Δ⁻` and `{f ≤ 0}`;
* for `T` the range of the derivative of `ι` at `0`, `j = J' p` and `H` the critical Hessian of
  `f₁` at `p`, `H` splits definitely along `T` and `j`
  (`LinearMap.BilinForm.HasDefiniteSplit` of `H.toBilinForm`): some
  `j`-invariant real subspace `C₁` is a complement of `T ⊔ j T`, `H` is negative definite on
  `T` and positive definite on `j T ⊔ C₁`, and `H v w = 0` for `v ∈ T` and `w ∈ j T ⊔ C₁`.

So `(ω', X', φ|U')`, with `N = G` and the compact `Δ⁻ ∪ {p}`, has every property that
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhdsSet_of_subset_stableSet` asks of a local
structure near `ι '' closedBall 0 1`, except the agreement of the two pullbacks along `ι`, which
holds as both vanish. -/
theorem IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_restrictOpen_nhds_disc
    [T2Space M] {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {f : M → ℝ} (hW : IsWeinsteinStructure σ X f) {J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    {O : TopologicalSpace.Opens M} (hS : IsSteinStructureOn J₀ σ X f O)
    (hO : f ⁻¹' Set.Iic 0 ⊆ O) {p : M} (hpf : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hp : 0 < f p) {a₁ a₂ : ℝ} (ha : a₁ < a₂) (ha₂ : a₂ < 0)
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Set.Ico a₁ (f p) = ∅) {ε : ℝ} (hε : 0 < ε)
    (hεp : ε < f p) :
    ∃ U : TopologicalSpace.Opens M, p ∈ U ∧ (∀ x ∈ U, 0 < f x) ∧ (∀ x ∈ U, X x = 0 → x = p) ∧
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧
    ∃ (σt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
      (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
      IsWeinsteinHomotopy σt Xt ft ∧ σt 0 = σ ∧ Xt 0 = X ∧ ft 0 = f ∧
      (∀ t, ∀ x ∉ K, (σt t).val x = σ.val x ∧ Xt t x = X x ∧ ft t x = f x) ∧
      (∀ t, ∀ x ∈ U, Xt t x = 0 → x = p) ∧
      (∀ t, ft t '' K ⊆ Set.Ioo (f p - ε) (f p + ε)) ∧
      (∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Set.Ioo (f p - ε) (f p + ε) →
        ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c) ∧
    ∃ hW₁ : IsWeinsteinStructure (σt 1) (Xt 1) (ft 1),
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (ft 1) p ∧ ft 1 p = f p ∧
    ∃ k : ℕ, manifoldMorseIndex 𝓘(ℝ, E) f p = k ∧ manifoldMorseIndex 𝓘(ℝ, E) (ft 1) p = k ∧
    ∃ (ι : EuclideanSpace ℝ (Fin k) → M) (r : ℝ),
      Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (⊤ : ℕ∞) ι ∧
      ι 0 = p ∧ 1 < r ∧ ι '' ball 0 r ⊆ hW₁.flow.stableSet p ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r, ft 1 (ι x) = f p * (1 - ‖x‖ ^ 2)) ∧
      hW₁.flow.stableSet p ∩ ft 1 ⁻¹' Set.Ici 0 = ι '' closedBall 0 1 ∧
      IsCompact (hW₁.flow.stableSet p ∩ ft 1 ⁻¹' Set.Icc a₂ 0) ∧
      ι '' sphere 0 1 ⊆ hW₁.flow.stableSet p ∩ ft 1 ⁻¹' Set.Icc a₂ 0 ∧
    ∃ (J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (φ : M → ℝ) (U' : TopologicalSpace.Opens M)
      (ω' : SmoothTwoForm 𝓘(ℝ, E) U') (X' : (x : U') → TangentSpace 𝓘(ℝ, E) x),
      LinearMap.BilinForm.HasDefiniteSplit
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι 0 :
          EuclideanSpace ℝ (Fin k) →L[ℝ] E).range
        (J'.toEndomorphism p : E →L[ℝ] E).toLinearMap
        (criticalHessian 𝓘(ℝ, E) (ft 1) p).toBilinForm ∧
      IsSteinStructureOn (J'.restrictOpen U') ω' X' (φ ∘ Subtype.val) ⊤ ∧
      ω'.IsClosed ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% X') ∧
      IsLiouvilleVectorField ω'.val X' ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (φ ∘ Subtype.val : U' → ℝ) ∧
      IsGradientLike (φ ∘ Subtype.val : U' → ℝ) X' ∧
      (∀ x : U', (x : M) ∈ ι '' closedBall 0 1 → X' x = Xt 1 x ∧ φ x = ft 1 x) ∧
      (∃ G : Set M, IsOpen G ∧ hW₁.flow.stableSet p ∩ ft 1 ⁻¹' Set.Icc a₂ 0 ⊆ G ∧ p ∈ G ∧
        G ⊆ U' ∧ (∀ x ∈ G, φ x = ft 1 x) ∧
        (∀ x : U', (x : M) ∈ G →
          ω'.val x =
            (SmoothForm.mpullback (Subtype.val : U' → M) contMDiff_subtypeVal (σt 1)).val x ∧
          X' x = Xt 1 x) ∧
        ∃ G' : Set M, IsOpen G' ∧ hW₁.flow.stableSet p ∩ ft 1 ⁻¹' Set.Icc a₂ 0 ⊆ G' ∧
          f ⁻¹' Set.Iic 0 ⊆ G' ∧ G' ⊆ G ∧
          ∀ x ∈ G', J'.toEndomorphism x = J₀.toEndomorphism x) ∧
      ∃ r', 1 < r' ∧ ∃ hιU : ι '' ball 0 r' ⊆ U',
        TauCeti.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
            (fun z : (⟨ball (0 : EuclideanSpace ℝ (Fin k)) r', isOpen_ball⟩ :
                TopologicalSpace.Opens (EuclideanSpace ℝ (Fin k))) ↦
              (⟨ι z, hιU (Set.mem_image_of_mem ι z.property)⟩ : U')) ω'.val = 0 ∧
        TauCeti.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
            (fun z : (⟨ball (0 : EuclideanSpace ℝ (Fin k)) r', isOpen_ball⟩ :
                TopologicalSpace.Opens (EuclideanSpace ℝ (Fin k))) ↦
              (⟨ι z, hιU (Set.mem_image_of_mem ι z.property)⟩ : U'))
            (SmoothForm.mpullback (Subtype.val : U' → M) contMDiff_subtypeVal (σt 1)).val = 0 ∧
        ∀ x : U', (x : M) ∈ ι '' closedBall 0 1 → ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ((SmoothForm.mpullback (Subtype.val : U' → M) contMDiff_subtypeVal (σt 1) +
            s • (ω' - SmoothForm.mpullback (Subtype.val : U' → M) contMDiff_subtypeVal (σt 1))
              ).bilinFormAt x).Nondegenerate := by
  have hfc := hW.isProperMap.continuous
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  -- An open `U ∋ p` in `{f > 0}` in which `p` is the only critical point of `f`.
  obtain ⟨t, ht, hto, hpt⟩ := eventually_nhds_iff.1
    ((eventually_nhdsWithin_iff.1 hpf.eventually_notMem_criticalPoints).and
      ((isOpen_Ioi.preimage hfc).mem_nhds hp))
  set U : TopologicalSpace.Opens M := ⟨t, hto⟩
  have h0 : ∀ x ∈ U, X x = 0 → x = p := fun x hx hX ↦
    by_contra fun hne ↦ (ht x hx).1 hne (hW.isGradientLike.eq_zero_iff.1 hX)
  -- Step 1: the point model (row 18d).
  obtain ⟨K, hK, hKU, σt, Xt, ft, hH, hσ0, hX0, hf0, hfix, hzero, him, hreg, J₁, hJ₁, B, hpB,
      -, hSB, k, m, -, hidx, hnd1, hidx1, e, he, hpe, L', hX1, hf1, hp1, hJ₁p⟩ :=
    hW.exists_isWeinsteinHomotopy_isSteinStructureOn_nhds hpf (U := U) hpt h0 hε
  have hW₁ := hH.isWeinsteinStructure 1
  have hf1c := hW₁.isProperMap.continuous
  have hKf (x : M) (hx : x ∈ K) : 0 < ft 1 x := by
    have := (him 1 ⟨x, hx, rfl⟩).1
    linarith
  have hp1' : 0 < ft 1 p := hp1 ▸ hp
  -- No critical point of `ft 1` in `ft 1 ⁻¹' [a₁, f p)`: off `K` it is `f`, and in `K ⊆ U` the
  -- only zero of `Xt 1` is `p`.
  have hcrit (t : unitInterval) : criticalPoints 𝓘(ℝ, E) (ft t) ⊆ criticalPoints 𝓘(ℝ, E) f :=
    (hH.isWeinsteinStructure t).isGradientLike.criticalPoints_subset hW.isGradientLike
      (fun x hx ↦ (hfix t x hx).2.1) fun x hx hX ↦ by
        obtain rfl := hzero t x (hKU hx) hX
        exact hpf.mem_criticalPoints
  have hc1 : criticalPoints 𝓘(ℝ, E) (ft 1) ∩ ft 1 ⁻¹' Set.Ico a₁ (ft 1 p) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun x ⟨hx, hx'⟩ ↦ ?_
    have hxf := hcrit 1 hx
    -- A critical point of `f` in `K ⊆ U` is `p`, where `ft 1` takes the value `ft 1 p`.
    have hxK : x ∉ K := fun hxK ↦ by
      obtain rfl := h0 x (hKU hxK) (hW.isGradientLike.eq_zero_iff.2 hxf)
      exact lt_irrefl _ hx'.2
    rw [Set.mem_preimage, (hfix 1 x hxK).2.2, hp1] at hx'
    exact Set.eq_empty_iff_forall_notMem.1 hc x ⟨hxf, hx'⟩
  -- Step 2: the discs of row 19h2, at the levels `0` and `a₂`.
  obtain ⟨ι, r, hι, hι0, hr, hιs, hιf, -, hιc⟩ :=
    hW₁.exists_isSmoothEmbedding_stableSet_inter_preimage_Ici_eq_image_closedBall he hpe L' hX1
      hf1 one_pos two_pos (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin k))) hc1
      (ha.trans ha₂) hp1'
  obtain ⟨ι₂, -, hι₂, -, -, -, -, -, hι₂c⟩ :=
    hW₁.exists_isSmoothEmbedding_stableSet_inter_preimage_Ici_eq_image_closedBall he hpe L' hX1
      hf1 one_pos two_pos (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin k))) hc1 ha
      (ha₂.trans hp1')
  set Δ := hW₁.flow.stableSet p ∩ ft 1 ⁻¹' Set.Icc a₂ 0
  have hΔc : IsCompact Δ := by
    have hΔ₂ : Δ = ι₂ '' closedBall 0 1 ∩ ft 1 ⁻¹' Set.Iic 0 := by
      rw [← hι₂c, Set.inter_assoc, ← Set.preimage_inter, Set.Ici_inter_Iic]
    rw [hΔ₂]
    exact ((isCompact_closedBall 0 1).image hι₂.contMDiff.continuous).inter_right
      (isClosed_Iic.preimage hf1c)
  have hSΔ : ι '' sphere 0 1 ⊆ Δ := by
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    have hxr : x ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r := mem_ball_zero_iff.2 (hx1 ▸ hr)
    refine ⟨hιs ⟨x, hxr, rfl⟩, ?_⟩
    rw [Set.mem_preimage, hιf x hxr, hx1, one_pow, mul_one]
    exact ⟨by linarith, by linarith⟩
  -- Step 3: an almost complex structure for which the end structure is Stein on `O₁ ⊔ B₁`.
  obtain ⟨δ, hδ, J, hJ, ⟨O₁, hO₁, -, -, hJO₁, hSO₁⟩, ⟨B₁, hpB₁, -, hJB₁, hSB₁⟩, -⟩ :=
    -- Its last conclusion, on stable discs, is not used; the universe of its discs is fixed to `0`.
    IsWeinsteinStructure.exists_compatible_isSteinStructureOn_sublevel_and_nhds.{_, _, 0} hW hW₁
      hS hO hK.isClosed (fun x hx ↦ (ht x (hKU hx)).2) (hfix 1) hJ₁ hSB hpB hp
  have hSOB : IsSteinStructureOn J (σt 1) (Xt 1) (ft 1) (O₁ ⊔ B₁) := hSO₁.sup hSB₁
  -- The sublevel set `{ft 1 ≤ 0}` misses `K`, where `ft 1 > 0`, so off `K` it is `{f ≤ 0}`, which
  -- lies in `O₁`; and `{f ≤ 0}` misses `K`, where `f > 0`.
  have hf1K {x : M} (hx : ft 1 x ≤ 0) : x ∈ O₁ := by
    have hfx := (hfix 1 x fun hxK ↦ (hKf x hxK).not_ge hx).2.2
    exact hO₁ (show f x ≤ δ by linarith)
  have hfK {x : M} (hx : f x ≤ 0) : ft 1 x ≤ 0 := by
    rwa [(hfix 1 x fun hxK ↦ (ht x (hKU hxK)).2.not_ge hx).2.2]
  have hΔO₁ : Δ ⊆ O₁ := fun x hx ↦ hf1K hx.2.2
  -- Step 4: a compact `L` between `{ft 1 ≤ 0} ∪ {p}` and `O₁ ⊔ B₁`, and the sixth theorem for it.
  obtain ⟨L, hL, hΔL, hLOB⟩ := exists_compact_between
    ((hW₁.isProperMap.isCompact_preimage_Iic hW₁.bddBelow 0).union isCompact_singleton)
    (O₁ ⊔ B₁).isOpen (Set.union_subset
      (fun x hx ↦ TopologicalSpace.Opens.mem_sup.2 (Or.inl (hf1K hx)))
      (Set.singleton_subset_iff.2 (TopologicalSpace.Opens.mem_sup.2 (Or.inr hpB₁))))
  have hfL {x : M} (hx : ft 1 x ≤ 0) : x ∈ L := interior_subset (hΔL (Or.inl hx))
  have hΔL' : Δ ⊆ L := fun x hx ↦ hfL hx.2.2
  have hpL : p ∈ L := interior_subset (hΔL (Or.inr rfl))
  have hk : finrank ℝ (EuclideanSpace ℝ (Fin k)) = manifoldMorseIndex 𝓘(ℝ, E) (ft 1) p := by
    rw [finrank_euclideanSpace_fin, hidx1]
  obtain ⟨J', φ, U', ω', X', hSU, hcl, hX'c, hX'l, hφc, hφg, hD,
      ⟨G, hG, hLG, hGU, hJG, hGω⟩, r', hr', hιU, h1, h2, h3⟩ :=
    hW₁.exists_isSteinStructureOn_restrictOpen_nhds_disc hJ.tames hSOB hnd1 hk hι hr hιs hp1'
      hιf hL hLOB hpL ((hSΔ.trans fun _ hx ↦ Or.inl hx.2.2).trans hΔL)
  -- Step 5: near `p`, `J'` is `J₁`, which reads as `i` through `L' ∘ de_p` (row 19k1 applies).
  have hJ'p (v : TangentSpace 𝓘(ℝ, E) p) :
      L' (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p (J'.toEndomorphism p v)) =
      Complex.I • L' (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p v) := by
    rw [(hJG p (hLG hpL)).1, hJB₁ p hpB₁]
    exact hJ₁p v
  have hHess := hW₁.hasDefiniteSplit_criticalHessian_of_mpullback_eventuallyEq he hpe L' hX1 hf1
    (j := (J'.toEndomorphism p : E →L[ℝ] E).toLinearMap) hJ'p finrank_euclideanSpace_fin
    (hι.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
    (hι.isImmersion.mfderiv_injective (by simp) 0) hι0
    (Filter.mem_of_superset (ball_mem_nhds 0 (zero_lt_one.trans hr)) fun x hx ↦ hιs ⟨x, hx, rfl⟩)
  refine ⟨U, hpt, fun x hx ↦ (ht x hx).2, h0, K, hK, hKU, σt, Xt, ft, hH, hσ0, hX0, hf0, hfix,
    hzero, him, hreg, hW₁, hnd1, hp1, k, hidx, hidx1, ι, r, hι, hι0, hr, hιs,
    fun x hx ↦ by rw [hιf x hx, hp1]; ring, hιc, hΔc, hSΔ, J', φ, U', ω', X', hHess, hSU, hcl,
    hX'c, hX'l, hφc, hφg, hD, ⟨G, hG, hΔL'.trans hLG, hLG hpL, hGU, fun x hx ↦ (hJG x hx).2, hGω,
      G ∩ O₁, hG.inter O₁.isOpen, fun x hx ↦ ⟨hLG (hΔL' hx), hΔO₁ hx⟩,
      fun x hx ↦ ⟨hLG (hfL (hfK hx)), hf1K (hfK hx)⟩, Set.inter_subset_left,
      fun x hx ↦ (hJG x hx.1).1.trans (hJO₁ x hx.2)⟩, r', hr', hιU, h1, h2, h3⟩

open Metric in
/-- **The Stein germ along the stable disc.** For a structure `(σ, X, f)` on `M`, an almost
complex structure `J₀`, a point `p` and levels `a₂` and `ε`, this bundles the data and properties
that `IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_nhds_stableDisc` gives:
* a Weinstein homotopy `(ωt, Xt, ft)` starting at `(σ, X, f)`, fixed off a compact set `C` on
  which `-ε < f`, whose functions have only critical points of `f`, map `C` into
  `(-ε, f p + ε)` and keep every regular value of `f` outside `(-ε, f p + ε)` regular;
* a Weinstein structure `(σ₁, X₁, f₁)`, equal to `(σ, X, f)` off a compact `K ⊆ C` on which
  `f > 0` and `f₁ > 0`, with `p` a nondegenerate critical point of `f₁` of the Morse index `k` of
  `f` at `p`, and `f₁ p = f p`;
* a smooth embedding `ι : ℝᵏ → M` with `ι 0 = p` and a radius `r > 1`, such that `ι '' ball 0 r`
  lies in the stable set `S₁` of `p` for `(σ₁, X₁, f₁)`, `f₁ (ι x) = f p * (1 - ‖x‖ ^ 2)` on that
  ball, `S₁ ∩ {f₁ ≥ 0} = ι '' closedBall 0 1`, and `Δ⁻ = S₁ ∩ f₁ ⁻¹' [a₂, 0]` is compact;
* an open set `N'` around `Δ⁻`, `p` and `ι '' sphere 0 1`, on which `(ωt 1, Xt 1, ft 1)` is
  `(σ₁, X₁, f₁)`;
* an almost complex structure `J'` such that the critical Hessian `H` of `f₁` at `p` splits
  definitely along the range `T` of the derivative of `ι` at `0` and `J' p`
  (`LinearMap.BilinForm.HasDefiniteSplit`: for some `J' p`-invariant complement `C₁` of
  `T ⊔ J' p T`, `H` is negative definite on `T`, positive definite on `J' p T ⊔ C₁`, and
  `H v w = 0` for `v ∈ T` and `w ∈ J' p T ⊔ C₁`), and an open set `U'` around
  `ι '' closedBall 0 1` and `N'` on which the end structure is Stein for `J'`, with field `X₁`
  and function `f₁` on `ι '' closedBall 0 1`; and an open set `G'` around `Δ⁻` and
  `{f ≤ 0}` on which `J' = J₀`. -/
@[ext]
structure SteinGerm [T2Space M] (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (f : M → ℝ) (J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M)
    (p : M) (a₂ ε : ℝ) where
  /-- The forms of the homotopy. -/
  ωt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M
  /-- The fields of the homotopy. -/
  Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x
  /-- The functions of the homotopy. -/
  ft : unitInterval → M → ℝ
  isWeinsteinHomotopy : IsWeinsteinHomotopy ωt Xt ft
  ωt_zero : ωt 0 = σ
  Xt_zero : Xt 0 = X
  ft_zero : ft 0 = f
  /-- The compact set off which the homotopy is fixed. -/
  C : Set M
  isCompact_C : IsCompact C
  neg_lt_of_mem_C (x : M) : x ∈ C → -ε < f x
  eq_of_notMem_C (t : unitInterval) (x : M) : x ∉ C →
    (ωt t).val x = σ.val x ∧ Xt t x = X x ∧ ft t x = f x
  criticalPoints_subset (t : unitInterval) :
    criticalPoints 𝓘(ℝ, E) (ft t) ⊆ criticalPoints 𝓘(ℝ, E) f
  image_C_subset (t : unitInterval) : ft t '' C ⊆ Set.Ioo (-ε) (f p + ε)
  isRegularValue (c : ℝ) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Set.Ioo (-ε) (f p + ε) →
    ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c
  /-- The form of the intermediate structure. -/
  σ₁ : SmoothTwoForm 𝓘(ℝ, E) M
  /-- The field of the intermediate structure. -/
  X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x
  /-- The function of the intermediate structure. -/
  f₁ : M → ℝ
  isWeinsteinStructure₁ : IsWeinsteinStructure σ₁ X₁ f₁
  /-- The compact set off which the intermediate structure is `(σ, X, f)`. -/
  K : Set M
  K_subset_C : K ⊆ C
  isCompact_K : IsCompact K
  pos_of_mem_K (x : M) : x ∈ K → 0 < f x
  pos₁_of_mem_K (x : M) : x ∈ K → 0 < f₁ x
  eq₁_of_notMem_K (x : M) : x ∉ K → σ₁.val x = σ.val x ∧ X₁ x = X x ∧ f₁ x = f x
  isManifoldNondegenerateCriticalPoint₁ : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f₁ p
  f₁_apply : f₁ p = f p
  /-- The Morse index of `f` at `p`. -/
  k : ℕ
  manifoldMorseIndex_eq : manifoldMorseIndex 𝓘(ℝ, E) f p = k
  manifoldMorseIndex₁_eq : manifoldMorseIndex 𝓘(ℝ, E) f₁ p = k
  /-- The disc in the stable set of `p`. -/
  ι : EuclideanSpace ℝ (Fin k) → M
  /-- The radius of the open ball that `ι` sends into the stable set of `p`. -/
  r : ℝ
  isSmoothEmbedding : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (⊤ : ℕ∞) ι
  ι_zero : ι 0 = p
  one_lt_r : 1 < r
  image_ball_subset : ι '' ball 0 r ⊆ isWeinsteinStructure₁.flow.stableSet p
  f₁_ι (x : EuclideanSpace ℝ (Fin k)) : x ∈ ball 0 r → f₁ (ι x) = f p * (1 - ‖x‖ ^ 2)
  stableSet_inter_Ici : isWeinsteinStructure₁.flow.stableSet p ∩ f₁ ⁻¹' Set.Ici 0 =
    ι '' closedBall 0 1
  isCompact_stableSet_inter_Icc :
    IsCompact (isWeinsteinStructure₁.flow.stableSet p ∩ f₁ ⁻¹' Set.Icc a₂ 0)
  /-- The open set on which the end of the homotopy is the intermediate structure. -/
  N' : Set M
  isOpen_N' : IsOpen N'
  stableSet_inter_Icc_subset_N' : isWeinsteinStructure₁.flow.stableSet p ∩ f₁ ⁻¹' Set.Icc a₂ 0 ⊆ N'
  mem_N' : p ∈ N'
  image_sphere_subset_N' : ι '' sphere 0 1 ⊆ N'
  eq₁_of_mem_N' (x : M) : x ∈ N' → (ωt 1).val x = σ₁.val x ∧ Xt 1 x = X₁ x ∧ ft 1 x = f₁ x
  /-- The almost complex structure for which the end of the homotopy is Stein. -/
  J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M
  /-- The open set on which the end of the homotopy is Stein for `J'`. -/
  U' : TopologicalSpace.Opens M
  hasDefiniteSplit : LinearMap.BilinForm.HasDefiniteSplit
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι 0 : EuclideanSpace ℝ (Fin k) →L[ℝ] E).range
    (J'.toEndomorphism p : E →L[ℝ] E).toLinearMap (criticalHessian 𝓘(ℝ, E) f₁ p).toBilinForm
  image_closedBall_subset_U' : ι '' closedBall 0 1 ⊆ U'
  N'_subset_U' : N' ⊆ U'
  isSteinStructureOn_U' : IsSteinStructureOn J' (ωt 1) (Xt 1) (ft 1) U'
  eq₁_of_mem_image_closedBall (x : M) : x ∈ ι '' closedBall 0 1 → Xt 1 x = X₁ x ∧ ft 1 x = f₁ x
  /-- The open set on which `J'` is `J₀`. -/
  G' : Set M
  isOpen_G' : IsOpen G'
  stableSet_inter_Icc_subset_G' : isWeinsteinStructure₁.flow.stableSet p ∩ f₁ ⁻¹' Set.Icc a₂ 0 ⊆ G'
  preimage_Iic_subset_G' : f ⁻¹' Set.Iic 0 ⊆ G'
  toEndomorphism_eq (x : M) : x ∈ G' → J'.toEndomorphism x = J₀.toEndomorphism x

namespace SteinGerm

variable [T2Space M] {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {f : M → ℝ} {J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {p : M} {a₂ ε : ℝ}
  (G : SteinGerm σ X f J₀ p a₂ ε)

/-- The end `(ωt 1, Xt 1, ft 1)` of the homotopy of a Stein germ is a Weinstein structure. -/
theorem isWeinsteinStructure_one : IsWeinsteinStructure (G.ωt 1) (G.Xt 1) (G.ft 1) :=
  G.isWeinsteinHomotopy.isWeinsteinStructure 1

/-- Near `p`, the end vector field of the homotopy of a Stein germ is the field `X₁`. -/
theorem Xt_one_eventuallyEq : G.Xt 1 =ᶠ[𝓝 p] G.X₁ :=
  Filter.eventually_of_mem (G.isOpen_N'.mem_nhds G.mem_N') fun x hx ↦ (G.eq₁_of_mem_N' x hx).2.1

/-- Near `p`, the end function of the homotopy of a Stein germ is the function `f₁`. -/
theorem ft_one_eventuallyEq : G.ft 1 =ᶠ[𝓝 p] G.f₁ :=
  Filter.eventually_of_mem (G.isOpen_N'.mem_nhds G.mem_N') fun x hx ↦ (G.eq₁_of_mem_N' x hx).2.2

/-- The end function of the homotopy of a Stein germ takes the value `f p` at `p`. -/
theorem ft_one_apply : G.ft 1 p = f p :=
  (G.eq₁_of_mem_N' p G.mem_N').2.2.trans G.f₁_apply

/-- The point `p` is a nondegenerate critical point of the end function of the homotopy of a
Stein germ. -/
theorem isManifoldNondegenerateCriticalPoint_ft_one :
    IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (G.ft 1) p :=
  G.isManifoldNondegenerateCriticalPoint₁.congr_of_eventuallyEq G.ft_one_eventuallyEq.symm

/-- The point `p` is a critical point of the end function of the homotopy of a Stein germ. -/
theorem mem_criticalPoints_ft_one : p ∈ criticalPoints 𝓘(ℝ, E) (G.ft 1) :=
  G.isManifoldNondegenerateCriticalPoint_ft_one.mem_criticalPoints

end SteinGerm

open Metric in
/-- **The Weinstein structure made Stein near the stable disc.** Let `(σ, X, f)` be a Weinstein
structure on a Hausdorff manifold `M` modelled on a finite-dimensional complex space `E`, Stein for
`J₀` on an open set `O ⊇ {f ≤ 0}`, and let `p` be a nondegenerate critical point of `f` with
`f p > 0`. Let `a₁ < a₂ < 0` be levels such that `f` has no critical point in `f ⁻¹' [a₁, f p)`,
and let `0 < ε < f p`. Then there is a `SteinGerm σ X f J₀ p a₂ ε`: a Weinstein homotopy starting
at `(σ, X, f)`, fixed off a compact set where `f > -ε` and creating no critical point, whose end
structure is Stein for some `J'` near the stable disc of `p` for the end `(σ₁, X₁, f₁)` of the
point model at `p`, near the part `Δ⁻` of that stable set where `a₂ ≤ f₁ ≤ 0`, and near `p`, with
`J' = J₀` near `Δ⁻` and `{f ≤ 0}`. -/
theorem IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_nhds_stableDisc
    [T2Space M] {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {f : M → ℝ} (hW : IsWeinsteinStructure σ X f) {J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    {O : TopologicalSpace.Opens M} (hS : IsSteinStructureOn J₀ σ X f O)
    (hO : f ⁻¹' Set.Iic 0 ⊆ O) {p : M} (hpf : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hp : 0 < f p) {a₁ a₂ : ℝ} (ha : a₁ < a₂) (ha₂ : a₂ < 0)
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Set.Ico a₁ (f p) = ∅) {ε : ℝ} (hε : 0 < ε)
    (hεp : ε < f p) :
    Nonempty (SteinGerm σ X f J₀ p a₂ ε) := by
  -- The point model, its level disc and the Stein structure along it (the theorem above).
  obtain ⟨U, -, hUf, -, K, hK, hKU, σt, Xt, ft, hH, hσ0, hX0, hf0, hfix, hzero, him, hreg, hW₁,
      hnd1, hp1, k, hidx, hidx1, ι, r, hι, hι0, hr, hιs, hιf, hιc, hΔc, hSΔ, J', φ, V, ω', X',
      hHess, hSV, hcl, hX'c, hX'l, hφc, hφg, hD,
      ⟨G, hG, hΔG, hpG, hGV, hφG, hGω, G', hG', hΔG', hfG', -, hJG'⟩, r', hr', hιV, h1, h2, h3⟩ :=
    hW.exists_isWeinsteinHomotopy_isSteinStructureOn_restrictOpen_nhds_disc hS hO hpf hp ha ha₂ hc
      hε hεp
  set Δ := hW₁.flow.stableSet p ∩ ft 1 ⁻¹' Set.Icc a₂ 0
  set S := Set.Ioo (-ε) (f p + ε)
  have hk : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = manifoldMorseIndex 𝓘(ℝ, E) (ft 1) p := by
    rw [finrank_euclideanSpace_fin, hidx1]
  -- Row 18f5 along the disc, for the compact `Δ ∪ {p}` and the same `ε`.
  obtain ⟨ωt', Xt', ft', hH', hω0', hX0', hf0', C, hC, -, N', hN', hLN', hSN', hpN', hN'G,
      hfix', U'', hU'', hDU'', hU''V, hend, -, hcrit', him', hreg'⟩ :=
    hW₁.exists_isWeinsteinHomotopy_eq_nhdsSet_of_subset_stableSet hnd1 hk hι hr hιs hcl hX'c hX'l
      hφc hφg (fun x hx ↦ (hD x hx).1) (fun x hx ↦ (hD x hx).2) hG hGV (hSΔ.trans hΔG) hpG
      (fun x hx ↦ (hGω x hx).1) (fun x hx ↦ (hGω x hx).2) (fun x hx ↦ hφG x hx) hr' hιV
      (h1.trans h2.symm) h3 (hΔc.union isCompact_singleton)
      (Set.union_subset hΔG (Set.singleton_subset_iff.2 hpG)) hε
  -- The values of `ft 1` on the disc lie in `[0, f p]`, so the thickening of 18f5 lies in `S`.
  have hthS : thickening ε (ft 1 '' (ι '' closedBall 0 1)) ⊆ S := by
    have h : ft 1 '' (ι '' closedBall 0 1) ⊆ Set.Icc 0 (f p) := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
      rw [hιf x (mem_ball_zero_iff.2 (hx1.trans_lt hr))]
      have h1' : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg x) hx1
      constructor <;> nlinarith [sq_nonneg ‖x‖]
    simpa [S, Real.thickening_Icc hp.le hε] using thickening_subset_of_subset ε h
  have hIS : Set.Ioo (f p - ε) (f p + ε) ⊆ S := Set.Ioo_subset_Ioo_left (by linarith)
  -- Concatenation of the point model with the homotopy of 18f5.
  obtain ⟨hHH, -, hfixH, himH, hregH⟩ := hH.trans_of_isRegularValue_of_notMem hH'
    hω0'.symm hX0'.symm hf0'.symm (S := S) bddAbove_Ioo
    (fun t x hx ↦ by rw [hσ0, hX0, hf0]; exact hfix t x hx)
    (fun t x hx ↦ by rw [hω0', hX0', hf0']; exact (hfix' t x (Or.inl hx)))
    (fun t ↦ (him t).trans hIS) (fun t ↦ (him' t).trans (hf0' ▸ hthS))
    (fun c hc hcS t ↦ hreg c (hf0 ▸ hc) (fun h ↦ hcS (hIS h)) t)
    (fun c hc hcS t ↦ hreg' c (hreg c (hf0 ▸ hc) (fun h ↦ hcS (hIS h)) 1)
      (fun h ↦ hcS (hthS h)) t)
  -- No critical point of the point model is new.
  have hcritK (s : unitInterval) : criticalPoints 𝓘(ℝ, E) (ft s) ⊆ criticalPoints 𝓘(ℝ, E) f :=
    (hH.isWeinsteinStructure s).isGradientLike.criticalPoints_subset hW.isGradientLike
      (fun x hx ↦ (hfix s x hx).2.1) fun x hx hX ↦ by
        obtain rfl := hzero s x (hKU hx) hX
        exact hpf.mem_criticalPoints
  have hcrit (t : unitInterval) : criticalPoints 𝓘(ℝ, E) (collaredConcat ft ft' t) ⊆
      criticalPoints 𝓘(ℝ, E) f :=
    collaredConcat_mem (s := {g | criticalPoints 𝓘(ℝ, E) g ⊆ criticalPoints 𝓘(ℝ, E) f}) hcritK
      (fun s ↦ (hcrit' s).subset.trans (hcritK 1)) t
  -- `f > -ε` on `K ∪ C`, as the concatenation at time `0` is `f`.
  have hCf (x : M) (hx : x ∈ K ∪ C) : -ε < f x := by
    have := himH 0 ⟨x, hx, rfl⟩
    rw [collaredConcat_zero, hf0] at this
    exact this.1
  -- On `U'' ∪ N'`, the end structure is the local Stein structure on `V`.
  have hNV : N' ⊆ V := hN'G.trans hGV
  set U' : TopologicalSpace.Opens M := ⟨U'' ∪ N', hU''.union hN'⟩
  have hend' (x : V) (hx : (x : M) ∈ U') :
      (ωt' 1).val x = ω'.val x ∧ Xt' 1 x = X' x ∧ ft' 1 x = φ x := by
    rcases hx with hx | hx
    · exact hend x hx
    · obtain ⟨hω, hX, hf⟩ := hfix' 1 x (Or.inr hx)
      obtain ⟨hω', hX'⟩ := hGω x (hN'G hx)
      rw [hω, hX, hf, hω', SmoothForm.coe_mpullback_subtype_val_apply, hX', hφG x (hN'G hx)]
      exact ⟨rfl, rfl, rfl⟩
  have hSU' : IsSteinStructureOn J' (ωt' 1) (Xt' 1) (ft' 1) U' :=
    hSV.of_restrictOpen (fun x hx ↦ hx.elim (fun h ↦ hU''V h) (fun h ↦ hNV h))
      (fun _ _ ↦ rfl) (fun x hx ↦ (hend' x hx).1) (fun x hx ↦ (hend' x hx).2.1)
      fun x hx ↦ (hend' x hx).2.2
  refine ⟨⟨collaredConcat σt ωt', collaredConcat Xt Xt', collaredConcat ft ft', hHH,
    by rw [collaredConcat_zero, hσ0], by rw [collaredConcat_zero, hX0],
    by rw [collaredConcat_zero, hf0], K ∪ C, hK.union hC, hCf, fun t x hx ↦ ?_, hcrit, himH,
    fun c hc hcS t ↦ hregH c (hf0 ▸ hc) hcS t, σt 1, Xt 1, ft 1, hW₁,
    K, Set.subset_union_left, hK, fun x hx ↦ hUf x (hKU hx),
    fun x hx ↦ by have := (him 1 ⟨x, hx, rfl⟩).1; linarith, hfix 1, hnd1, hp1, k, hidx, hidx1,
    ι, r, hι, hι0, hr, hιs, hιf, hιc, hΔc, N', hN', fun x hx ↦ hLN' (Or.inl hx),
    hLN' (Or.inr rfl), hSN', ?_, J', U', hHess, fun x hx ↦ Or.inl (hDU'' hx), fun x hx ↦ Or.inr hx,
    ?_,
    fun x hx ↦ ?_, G', hG', hΔG', hfG', hJG'⟩⟩
  · have := hfixH t x hx
    rwa [hσ0, hX0, hf0] at this
  · intro x hx
    simp only [collaredConcat_one]
    exact hfix' 1 x (Or.inr hx)
  · simp only [collaredConcat_one]
    exact hSU'
  · simp only [collaredConcat_one]
    have hxV : x ∈ V := hU''V (hDU'' hx)
    obtain ⟨-, hX, hf⟩ := hend ⟨x, hxV⟩ (hDU'' hx)
    obtain ⟨hX', hφ⟩ := hD ⟨x, hxV⟩ hx
    exact ⟨hX.trans hX', hf.trans hφ⟩

end SymplecticGeometry

end
