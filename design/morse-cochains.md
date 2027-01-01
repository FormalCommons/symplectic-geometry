# Morse cochains

This is the detailed design of part 76 of `DESIGN.md`, *Morse cochains*. For
a Morse function $f$ on a compact boundaryless manifold $M$ of dimension $n$
and a smooth Riemannian metric $g$ whose negative gradient is Morse–Smale,
it builds the integral Morse cochains on the orientation lines of the
critical points, the coboundary $\delta_{\rm M}$ that counts rigid
trajectories with Mescher's signs [Mescher2016, Appendix A.1], and the
unary operation $\mu^1$; it proves that both square to zero, compares
$\mu^1$ with Tau Ceti's integral cochain complex when $-\nabla f$ is an
adapted pseudo-gradient, and shows that every Morse function has a
Morse–Smale metric. Its milestones are:

| Item | Declaration | File |
|---|---|---|
| *The Morse–Smale condition for a gradient flow* (`GXJRG`, `39DVX@1`) | existing: `IsMorse 𝓘(ℝ, E) f ∧ IsMorseSmaleGradient g f`; the issue of `MorseSmaleMetric.lean` adds the milestone line to the docstring of `IsMorseSmaleGradient` | `Morse/Gradient/MorseSmale.lean` (part 75) |
| *Existence of a Morse–Smale metric for a fixed Morse function* (`VSEHZ`, `WRD00@1`) | `exists_isMorseSmaleGradient` | `Morse/MorseSmaleMetric.lean` |
| *The integral Morse differential squares to zero* (`0BGT2`, `DW9XC@3`) | `IsMorseSmaleGradient.morseCoboundaryAt_comp_morseCoboundaryAt`, `IsMorseSmaleGradient.morseUnaryAt_comp_morseUnaryAt`, `IsMorseSmaleGradient.morseCochainComplex`, `IsMorseSmaleGradient.morseUnaryCochainComplex` | `Gradient/Cochain/Square.lean` |
| *Comparing the Morse unary operation with Tau Ceti for adapted fields* (`CH30X`, `CH30X@3`) | `IsMorseSmaleGradient.adaptedCochainEquiv_morseUnaryAt`, `IsMorseSmaleGradient.adaptedCochainIso` | `Gradient/Cochain/Adapted.lean` |

All names are in the namespace `SymplecticGeometry` unless written with
another one. Library paths that begin with `Morse/` are relative to
`SymplecticGeometry/Geometry/Manifold/`, other library paths to
`SymplecticGeometry/Geometry/Manifold/Morse/`; Tau Ceti paths are relative
to `.lake/packages/TauCeti/TauCeti/`. The statements were checked against
Tau Ceti `ee9a02b7a01f`.

## Conventions

Throughout, `E` is a finite-dimensional real normed space, `M` a compact
Hausdorff manifold modelled on `E` (so without boundary), $n$ is
`finrank ℝ E`, `g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E))`
and `hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f`; the flow is
`negGradientFlow g hf`, and `ind p` is `manifoldMorseIndex 𝓘(ℝ, E) f p`.
Coefficients are in a ring `R`, as in Tau Ceti's `orientationLine`; the
milestones are the case `R = ℤ`.

- **Signs.** The coboundary sends the line of $q$ to the lines of the
  critical points $p$ with `ind p = ind q + 1`, counting the trajectories
  of $-\nabla f$ from $p$ to $q$, in Mescher's order (output first). The
  sign of a rigid trajectory is Mescher's (below, `mescherSign`). On
  cochains of degree $k$, $\mu^1=(-1)^{n+1+nk}\delta_{\rm M}$, the plan's
  normalization, which the plan itself compares with Mescher's
  Theorem 5.26; it needs no entry in `ERRATA.md`.
- **Grading.** The complexes are `CochainComplex (ModuleCat R) ℕ`, as
  Tau Ceti's `signedMorseCochainComplex` and `orientationLineComplex` are,
  so that `Adapted.lean` compares them degreewise. The cochains vanish
  above $n$, as the plan has it. A complex graded by ℤ, if a later part
  needs one, is Mathlib's extension along `ComplexShape.embeddingUpNat`;
  this part does not build it.
- **Orientation and connectedness of $M$.** The plan fixes an
  orientation of $M$ and assumes $M$ connected. Neither is a hypothesis
  here. Mescher orients the stable manifold of $q$ by asking that
  $T_qW^s(q)\oplus T_qW^u(q)$ carry the orientation of $T_qM$, and then
  orients the intersection by an exact sequence that also uses the
  orientation of $T_zM$. Reversing the orientation of $T_zM$ reverses that
  of $T_zW^s(q)$ as well, and the two changes cancel in the sign. So the
  library orients, at each point $z$, the quotient
  $T_zM/T_zW^s(q)$ by the orientation of $T_qW^u(q)$ (Weber's
  coorientation, [Weber2006, §3.4]), chooses any orientation of $T_zM$,
  orients $T_zW^s(q)$ from these two, and proves that the sign does not
  depend on the choice (`mescherSign_eq_of_orientation`). This is the only
  place where an orientation of the ambient space enters, and it enters
  pointwise. Connectedness is used nowhere. Both statements are thus more
  general than the plan's, and need no entry in `ERRATA.md`.

## What exists, and what the part adds

- **Tau Ceti, for adapted pseudo-gradients.** The integral Morse complex
  (`Geometry/Manifold/Morse/Boundary/`): the signs
  `TauCeti.IsAdaptedPseudoGradient.trajectorySign` (`Boundary/Sign.lean`),
  the boundary on orientation lines and its graded complex
  (`Boundary/OrientationLine/Basic.lean`, `Complex.lean`), the boundary
  squaring to zero
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundary_comp_signedMorseBoundary`,
  `Boundary/SignedDifferential.lean`) and its transpose
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplex`,
  `Boundary/SignedCochainComplex.lean`). All of these need Morse charts in
  which the field is linear (`TauCeti.MorseOrientation`): the unstable
  frames and stable normal coordinates of `Stable/Frame.lean` are read in
  them. The negative gradient of a general metric is linear in no Morse
  chart (`TauCeti.not_isAdaptedPseudoGradient_sq_real_neg_mgradient`), so
  none of them applies to it, and this part rebuilds the complex for
  `negGradientFlow`. It reuses what does not depend on linearity:
  `TauCeti.orientationLine` and its API (`LinearAlgebra/Orientation/Line.lean`),
  `TauCeti.MorseChart.unstableOrientationLine` and
  `TauCeti.MorseChart.negativeChange` (`Stable/ChartChange.lean`), the
  orientation linear algebra (`LinearAlgebra/Orientation/ShortExact.lean`,
  `Prod.lean`, `Transverse.lean`, `LinearMapSign.lean`, `Basis.lean`), and
  the oriented count of the ends of a compact space modelled on the half
  line (`TauCeti.IsOrientingCoordinates`,
  `TauCeti.ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico`,
  `Geometry/Manifold/Boundary/OrientingCoordinates.lean`).
- **The library, for any metric** (part 75's files under
  `Morse/Gradient/`). The flow
  `negGradientFlow` and `IsMorseSmaleGradient`; the stable and unstable
  manifolds as embedded submanifolds with the dimensions of their tangent
  spaces (`Gradient/StableManifold.lean`); the transverse intersections,
  their level slices and the index inequality
  (`Gradient/Transversality.lean`); the orbit spaces and level-slice
  diffeomorphisms (`Gradient/Trajectory.lean`); the spaces of broken
  trajectories, compact, with their concatenations and boundary
  (`Gradient/BrokenTrajectory/`). Still to come there, and used here:
  `Gradient/Orientation.lean` (#17663) and `Gradient/Corners.lean`
  (#18848).

## Decisions

1. **The orientation line of a critical point is that of the tangent
   space of its unstable manifold**, `orientationLine R ℝ (unstableTangent g hf p) (Fin (ind p))`,
   where `unstableTangent g hf p` is the span of the tangent cone of
   `(negGradientFlow g hf).unstableSet p` at `p`, the form in which
   `IsMorseSmaleGradient` and `Gradient/StableManifold.lean` give tangent
   spaces. This is the plan's line: the tangent space at $p$ of $W^u(p)$
   is the negative spectral space of the Hessian for $g$. Tau Ceti's
   chart lines `TauCeti.MorseChart.unstableOrientationLine` would also do
   for any metric, since Morse charts exist for every Morse function; but
   then the cochains would depend on a choice of chart at every critical
   point, every statement would carry the transports
   `TauCeti.orientationLineChartEquiv`, and the trajectory signs, which
   orient $T_zW^u(p)$ by moving an orientation of $T_pW^u(p)$ along
   $W^u(p)$, would first have to carry the chart's negative coordinates
   to $T_pW^u(p)$, which for a general metric is not the image of those
   coordinates. With the intrinsic line, the charts appear only in
   `Adapted.lean`, through one canonical isomorphism
   (`unstableOrientationLineChartEquiv`): the chart's space of negative
   coordinates and $T_pW^u(p)$ are both maximal subspaces on which the
   Hessian is negative definite, so the projection of the chart along its
   positive coordinates maps one isomorphically onto the other.
2. **Cochains follow Tau Ceti's chains on orientation lines.** All
   cochains are the families `(p : criticalPoints 𝓘(ℝ, E) f) → unstableOrientationLine g hf p R`,
   and those of degree $k$ the submodule of families supported on index
   $k$, as `TauCeti.orientationLineChainsAt` does for chains. Evaluation at
   chosen orientations identifies them with the free module on the
   critical points of index $k$ (as `TauCeti.MorseOrientation.orientationLineEquiv`
   does), and the pairing of a line with itself identifies them with their
   dual without any choice.
3. **Mescher's sign through Weber's.** `TrajectorySign.lean` defines
   Weber's sign and Mescher's sign at a point of a rigid trajectory, both
   from the orientations of `Gradient/Orientation.lean`, and proves
   $\epsilon_{\rm M}=(-1)^{k(n-k)}\epsilon_{\rm W}$, $k$ the index of the
   end. Tau Ceti's `trajectorySign` is not used for a general metric
   (Decision 1); `Adapted.lean` proves that for adapted fields it is
   $-\epsilon_{\rm W}$. The map of orientation lines is built as Tau
   Ceti's `TauCeti.IsAdaptedPseudoGradient.trajectoryLineMap` is, with the
   opposite direction $o_q\to o_p$ of a coboundary and Mescher's sign in
   place of a signed count: its value at an orientation of $T_pW^u(p)$ is
   the sign times the value at any orientation of $T_qW^u(q)$, which does
   not depend on the latter because both factors change sign with it.
4. **The ends through the corner charts, the signs through
   `Gradient/Orientation.lean`.** `DESIGN.md` replaces Weber's gluing
   [Weber2006, Theorem 3.9] by the corner charts of
   `Gradient/Corners.lean`. Those charts are topological, so they give
   only the shape of the compactified one-dimensional spaces: compact,
   modelled on $[0,\infty)$, with the once-broken trajectories as
   endpoints. The orientation of the interior and its direction at each
   end come from point 2 of #17663 (the trajectory orientations,
   compatible with breaking), which is the analogue of Weber's coherence
   theorem [Weber2006, Theorem 3.11]: near a broken pair $(u,v)$ the
   orientation points into the end exactly when
   $\epsilon_{\rm W}(u)\epsilon_{\rm W}(v)$ has a sign fixed by
   that point of #17663. Tau Ceti's oriented count then gives the
   cancellation of [Weber2006, Proposition 4.4 (ii)], as
   `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_isOrientingCoordinates_closure_morseTrajectoryPairs`
   and `ncard_sep_brokenTrajectorySign_eq_neg_one_eq_ncard_sep_brokenTrajectorySign_eq_one`
   do for adapted fields (`Boundary/SignedDifferential.lean`), which
   `Ends.lean` adapts and credits.
5. **The adapted comparison uses only adaptedness.** `CH30X@3` assumes
   that $-\nabla f$ is an adapted pseudo-gradient. `Adapted.lean` takes
   `hX : IsAdaptedPseudoGradient f (-mgradient 𝓘(ℝ, E) f)` (for the
   Riemannian bundle of `g`) and identifies the flows by
   `TauCeti.IsAdaptedPseudoGradient.flow_eq_negGradientFlow` and
   `TauCeti.IsAdaptedPseudoGradient.isMorseSmaleGradient_iff`, which take
   any such `hX` and assume no Euclidean Morse charts. The orientation
   data are a `TauCeti.MorseOrientation f (-mgradient 𝓘(ℝ, E) f)`, related to the
   orientations of `Gradient/Orientation.lean` by input (c) below. As
   #17663 stands, its point 3 makes that comparison only where `g` is
   Euclidean in a Morse chart at each critical point, which adaptedness
   does not give; #21460 proposes stating it for any adapted negative
   gradient.

## Files

- `Morse/MorseSmaleMetric.lean`: a Morse–Smale metric for a given Morse
  function.

Under `Gradient/`, next to part 75's files on the same flow:

- `Cochain/OrientationLine.lean`: the tangent space of the unstable
  manifold at a critical point, its orientation line, and the isomorphism
  with the line of a Morse chart.
- `Cochain/Basic.lean`: the cochains, by degree, with their evaluation
  and duality isomorphisms.
- `Cochain/TrajectorySign.lean`: Weber's and Mescher's signs, their
  relation, and the trajectory map of orientation lines.
- `Cochain/Coboundary.lean`: finiteness of the rigid trajectories, the
  coboundary $\delta_{\rm M}$ and the unary operation $\mu^1$.
- `Cochain/Ends.lean`: the ends of the one-dimensional trajectory spaces
  and the cancellation of Weber's signs.
- `Cochain/Square.lean`: $\delta_{\rm M}^2=0$, $(\mu^1)^2=0$ and the two
  cochain complexes.
- `Cochain/Adapted.lean`: the comparison with Tau Ceti for adapted
  fields.

## Definitions and their API

### `Morse/MorseSmaleMetric.lean`

- `exists_isMorseSmaleGradient (hf : IsMorse 𝓘(ℝ, E) f) : ∃ g, IsMorseSmaleGradient g f`,
  with `M` compact and Hausdorff. Route, as `DESIGN.md` gives it:
  `TauCeti.IsMorse.exists_isAdaptedPseudoGradient` gives `X₀`; the
  library's `TauCeti.IsAdaptedPseudoGradient.exists_isMorseSmale_eqOn`
  (`Morse/PseudoGradient/MorseSmale.lean`) gives a Morse–Smale `X` without
  changing `f`; `TauCeti.IsAdaptedPseudoGradient.exists_contMDiffRiemannianMetric_neg_mgradient_eq`
  gives `g` with $-\nabla_g f=X$. Rewrite the adaptedness of `X` along
  that equation to get `IsAdaptedPseudoGradient f (-mgradient 𝓘(ℝ, E) f)`,
  then `TauCeti.IsAdaptedPseudoGradient.isMorseSmaleGradient_iff`
  concludes. The plan's sources point to Tau Ceti's
  `exists_isMorseSmale_perturb`, which perturbs a potential on a vector
  space; the proof does not use it.
- The milestone line of `GXJRG` goes into the docstring of
  `IsMorseSmaleGradient`, in `Morse/Gradient/MorseSmale.lean`, read as
  `IsMorse 𝓘(ℝ, E) f ∧ IsMorseSmaleGradient g f`: `39DVX@1` asks for a
  Morse function, which `IsMorseSmaleGradient` does not include.

### `Cochain/OrientationLine.lean`

- `unstableTangent g hf p : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)`, the span
  of `mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) p`;
  `unstableTangent_def`; `finrank_unstableTangent` (equal to `ind p` at a
  nondegenerate critical point, from
  `finrank_span_mtangentConeAt_unstableSet_negGradientFlow`).
- `unstableOrientationLine g hf p R`, the abbreviation
  `orientationLine R ℝ (unstableTangent g hf p) (Fin (ind p))`. It takes
  its API from Tau Ceti: `TauCeti.mem_orientationLine_iff`,
  `TauCeti.orientationLine_ext`, `Orientation.orientationLineEquiv`.
- `unstableTangentChartEquiv g hf (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) (φ : MorseChart E f p) : unstableTangent g hf p ≃ₗ[ℝ] ({i // φ.weight i < 0} → ℝ)`:
  the derivative of the chart followed by the coordinates of negative
  weight (`φ.negativeCoord`). It is an isomorphism because the Hessian is
  negative definite on `unstableTangent g hf p` (the unstable space of the
  linearization, `Gradient/Box/Basic.lean`, `Gradient/Box/Tangent.lean` and
  `TauCeti.IsManifoldNondegenerateCriticalPoint.exists_projection_exponential_bounds_neg_mgradient`)
  and positive definite on the coordinates of positive weight.
  `unstableTangentChartEquiv_apply`.
- `unstableOrientationLineChartEquiv g hf hp φ R : unstableOrientationLine g hf p R ≃ₗ[R] φ.unstableOrientationLine R`,
  `LinearEquiv.orientationLineCongr` of the above, with
  `unstableOrientationLineChartEquiv_apply`, and
  `unstableOrientationLineChartEquiv_trans_negativeChange`: followed by
  the transport along `φ.negativeChange φ'` it is the isomorphism of
  `φ'`. The two linear maps differ, but they induce the same map on
  orientations, since the maximal negative definite subspaces form a
  connected family.

### `Cochain/Basic.lean`

- `morseCochains g hf R := (p : criticalPoints 𝓘(ℝ, E) f) → unstableOrientationLine g hf p R`.
- `morseCochainsAt g hf R k : Submodule R (morseCochains g hf R)`, the
  families vanishing off index `k`, with `mem_morseCochainsAt`, as
  `TauCeti.orientationLineChainsAt`.
- `morseCochainsAtEquiv R hm (o : ∀ p, Orientation ℝ (unstableTangent g hf p) (Fin (ind p))) k : morseCochainsAt g hf R k ≃ₗ[R] ({p : criticalPoints 𝓘(ℝ, E) f // ind p = k} →₀ R)`,
  evaluation at the chosen orientations, with `_apply`, `_symm_apply`,
  and the effect of reversing the orientations on a set (by
  `Finsupp.signReversal`, as `TauCeti.MorseOrientation.orientationLineEquiv_reverse`).
  It needs `IsMorse 𝓘(ℝ, E) f` for the finiteness of the critical points
  (`TauCeti.IsMorse.finite_criticalPoints_inter`).
- `morseCochainsAtDualEquiv R hm k : morseCochainsAt g hf R k ≃ₗ[R] Module.Dual R (morseCochainsAt g hf R k)`
  for commutative `R` and `hm : IsMorse 𝓘(ℝ, E) f`: the sum over the critical points of index `k` of
  the pairing $(a,b)\mapsto a(o)\,b(o)$ of a line with itself, which does
  not depend on the orientation $o$. `morseCochainsAtDualEquiv_apply` and
  the lemma that a chosen generator goes to its dual basis vector. This
  is the canonical identification of the cochains with the dual of the
  chains that the plan uses.
- `morseCochainsAt_eq_bot_of_finrank_lt`: no cochains above $n$.

### `Cochain/TrajectorySign.lean`

Inputs from `Gradient/Orientation.lean` (#17663). That file is not
designed in detail yet; this part needs from it, in whatever names it
chooses, and its issue fixes this list when it does:

- (a) for an orientation of `unstableTangent g hf p` and a point $z$ of
  $W^u(p)$, an orientation of the tangent space of $W^u(p)$ at $z$, which
  reverses with the given orientation, is the given one at $z=p$, and is
  carried to itself by the derivative of the flow (point 1 of #17663):
  `unstableSetOrientation`, with `unstableSetOrientation_neg`,
  `unstableSetOrientation_self` and
  `orientation_map_unstableSetTangentEquiv_unstableSetOrientation`, in
  `Gradient/Orientation/Unstable.lean`;
- (b) for an orientation of `unstableTangent g hf q` and a point $z$ of
  $W^s(q)$, an orientation of the quotient of `TangentSpace 𝓘(ℝ, E) z` by
  the tangent space of $W^s(q)$, with the same properties; this is the
  coorientation through which point 2 of #17663 orients the trajectory
  spaces: `stableCoorientation`, with `stableCoorientation_neg`,
  `stableCoorientation_self` and `stableCoorientation_negGradientFlow`, in
  `Gradient/Orientation/Stable.lean`;
- (c) for `hX : IsAdaptedPseudoGradient f (-mgradient 𝓘(ℝ, E) f)` and
  `𝔬 : TauCeti.MorseOrientation f (-mgradient 𝓘(ℝ, E) f)`: at a point of
  $W^u(p)$, the orientation of (a) for the orientation of
  `unstableTangent g hf p` that `unstableOrientationLineChartEquiv`
  matches with `𝔬.orientation p` is the image of `𝔬.orientation p` by
  `hX.unstableFrame` (`Stable/Frame.lean`), and at a point of $W^s(q)$ the
  orientation of (b) is the one that `hX.stableNormal` carries to
  `𝔬.orientation q`. This is point 3 of #17663 for any adapted negative
  gradient, not only for one whose metric is Euclidean in Morse charts;
  only `Adapted.lean` uses it.

If #17663 gives these in another form, this file adapts, and its issue
corrects the lines above. Then, for critical points `p`, `q`, orientations
`op`, `oq` and a point `z` of $W^u(p)\cap W^s(q)$ with `ind p = ind q + 1`:

- `weberSign g hf hp hq op oq hpq hz : ℤ`, for `hz : z ∈ W^u(p) ∩ W^s(q)`:
  the `Orientation.linearMapSign` of
  $v\mapsto(-df_z(v),[v])$ from $T_zW^u(p)$, oriented by (a), to
  $\mathbb R\times T_zM/T_zW^s(q)$, oriented by the standard orientation
  of $\mathbb R$ and (b) (`Orientation.prod`). Since $df_z(-\nabla f)<0$,
  the flow direction comes first: this is Weber's sign. `weberSign_def`,
  `weberSign_eq_one_or_eq_neg_one` (under `IsMorseSmaleGradient`, by
  `Gradient/Transversality.lean`), `weberSign_neg_left`,
  `weberSign_neg_right`, `weberSign_negGradientFlow` (constant along the
  trajectory).
- `mescherSign g hf hp hq op oq hpq hz : ℤ`: orient $T_zW^s(q)$ from (b) and an
  orientation of $T_zM$ by `Orientation.shortExactLeft`, then
  $T_zW^u(p)\cap T_zW^s(q)$ by `Orientation.shortExactLeft` on
  $0\to U\cap S\to U\times S\to T_zM\to0$, $v\mapsto(v,-v)$,
  $(a,b)\mapsto a+b$, with the product orientation of $U\times S$; the
  sign is $+1$ when $-\nabla f(z)$ is a positive basis of that line
  (`Orientation.linearMapSign` of $t\mapsto t(v,-v)$). The orientation of $T_zM$ is a fixed choice;
  `mescherSign_eq_of_orientation` shows that any other gives the same
  sign. `mescherSign_neg_left`, `mescherSign_neg_right`.
- `mescherSign_eq_neg_one_pow_mul_weberSign`:
  `mescherSign g hf hp hq op oq hpq hz = (-1) ^ (ind q * (n - ind q)) * weberSign g hf hp hq op oq hpq hz`.
  The proof moves the lifts of the normal space past the stable space:
  `Orientation.linearMapSign_toSpanSingleton_shortExactLeft_eq_neg_one_pow_mul`.
  Index zero needs care in comparing with Weber. [Weber2006,
  Proposition 3.10] chooses orientations of the unstable manifolds only
  at critical points of positive index, while here the line of a minimum
  is the orientation line of the zero space, which has two orientations,
  and nothing is chosen: every statement holds for both. Weber's count
  is the one for the positive orientation at each minimum. Reversing it
  at a minimum $q$ reverses `weberSign` and `mescherSign` together for
  every trajectory that ends at $q$, so the relation above, and the
  cancellation of `Ends.lean`, hold whichever orientation is taken.
- `trajectoryLineMap g hf p q z : unstableOrientationLine g hf q R →ₗ[R] unstableOrientationLine g hf p R`,
  with `trajectoryLineMap_apply`: for every `op` and `oq`, the image of
  `a` takes the value `mescherSign g hf hp hq op oq hpq hz • a oq` at `op`.
  `trajectoryLineMap_negGradientFlow`: it is constant along the
  trajectory.

### `Cochain/Coboundary.lean`

- `negGradientTrajectorySlice g hf p q : Set M`, the points of
  $W^u(p)\cap W^s(q)$ on the level $(f(p)+f(q))/2$, one on each
  trajectory (`existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet`).
  `IsMorseSmaleGradient.finite_negGradientTrajectorySlice` for
  `ind p = ind q + 1`: on a level that is not a critical value the slice
  is closed, by `isClosed_brokenTrajectoryRecords_negGradientFlow` and
  `brokenTrajectoryRecords_negGradientFlow_eq_trajectoryRecords`, and
  discrete, by `exists_isSliceChart_unstableSet_inter_stableSet_level`.
  `bijOn_negGradientFlow_levelCrossingTime_negGradientTrajectorySlice` and
  `finsum_mem_negGradientTrajectorySlice_eq_of_level`: any other level
  between $f(q)$ and $f(p)$ gives the same trajectories, through
  `Flow.bijOn_flow_levelCrossingTime`.
- `morseCoboundary g hf R : morseCochains g hf R →ₗ[R] morseCochains g hf R`,
  `(morseCoboundary c) p = ∑ q with ind q + 1 = ind p, ∑ᶠ z ∈ negGradientTrajectorySlice g hf p q, trajectoryLineMap g hf p q z (c q)`;
  `morseCoboundary_apply`, `morseCoboundary_mem_morseCochainsAt`.
- `morseCoboundaryAt g hf R k : morseCochainsAt g hf R k →ₗ[R] morseCochainsAt g hf R (k + 1)`
  and `coe_morseCoboundaryAt_apply`.
- `morseUnaryAt g hf R k := (-1) ^ (n + 1 + n * k) • morseCoboundaryAt g hf R k`,
  `morseUnaryAt_def`, `morseUnaryAt_eq_neg_morseCoboundaryAt` for even $n$.
- `morseCochainsAtEquiv_morseCoboundaryAt`: in chosen orientations, the
  `q`-to-`p` entry of the matrix of the coboundary is the sum of the
  Mescher signs of the rigid trajectories that join them.

### `Cochain/Ends.lean`

For `IsMorseSmaleGradient g f` and critical points with
`ind p = ind r + 2`:

- `IsMorseSmaleGradient.exists_isOrientingCoordinates_brokenTrajectorySpace`:
  the space of broken trajectories from `p` to `r` (`Flow.brokenTrajectorySpace`
  of `negGradientFlow`), with the charts of `Gradient/Corners.lean`, has
  orienting coordinates (`TauCeti.IsOrientingCoordinates`) that induce the
  orientation of point 2 of #17663 on the unbroken trajectories and have
  a local minimum at a broken pair $(u,v)$ when
  $\epsilon_{\rm W}(u)\epsilon_{\rm W}(v)$ is one sign and a local maximum
  when it is the other.
- `IsMorseSmaleGradient.sum_weberSign_mul_weberSign_eq_zero`: for
  orientations `op`, `or` and, for each `q` of index `ind r + 1`, any
  orientation `oq`, the sum over `q` and over the pairs of rigid
  trajectories $(u,v)$, with $u$ joining `p` to `q` and $v$ joining `q`
  to `r`, of
  `weberSign op oq u * weberSign oq or v` is zero. By
  `TauCeti.ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico`.

The module docstring credits Tau Ceti's
`IsMorseSmale.exists_isOrientingCoordinates_closure_morseTrajectoryPairs`
and `IsMorseSmale.ncard_sep_brokenTrajectorySign_eq_neg_one_eq_ncard_sep_brokenTrajectorySign_eq_one`,
whose steps it follows.

### `Cochain/Square.lean`

- `IsMorseSmaleGradient.sum_mescherSign_mul_mescherSign_eq_zero`: the same
  sum with Mescher's signs vanishes, since by
  `mescherSign_eq_neg_one_pow_mul_weberSign` every term changes by the
  same factor $(-1)^{(k+1)(n-k-1)+k(n-k)}$, $k=$ `ind r`.
- `IsMorseSmaleGradient.morseCoboundary_comp_morseCoboundary`:
  `morseCoboundary g hf R ∘ₗ morseCoboundary g hf R = 0`, and the graded
  `IsMorseSmaleGradient.morseCoboundaryAt_comp_morseCoboundaryAt`
  (milestone, the part $\delta_{\rm M}^2=0$).
- `IsMorseSmaleGradient.morseUnaryAt_comp_morseUnaryAt`: the signs of two
  consecutive degrees multiply to $(-1)^n$ (milestone, the part
  $(\mu^1)^2=0$).
- `IsMorseSmaleGradient.morseCochainComplex h hf R hm` and
  `IsMorseSmaleGradient.morseUnaryCochainComplex h hf R hm :
  CochainComplex (ModuleCat R) ℕ`, built with `CochainComplex.of`, with
  `_X` and `_d` lemmas (milestone, the last sentence of `DW9XC@3`).

### `Cochain/Adapted.lean`

Hypotheses: `hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f`, `hm : IsMorse 𝓘(ℝ, E) f`,
`hX : IsAdaptedPseudoGradient f (-mgradient 𝓘(ℝ, E) f)` for the
Riemannian bundle of `g`, `h : IsMorseSmaleGradient g f`, and
`𝔬 : TauCeti.MorseOrientation f (-mgradient 𝓘(ℝ, E) f)`; below, `hMS` is
the proof of `hX.IsMorseSmale` that the first lemma derives from `h`.

- `TauCeti.IsAdaptedPseudoGradient.isMorseSmaleGradient_iff`
  (`Morse/Gradient/MorseSmale.lean`, existing):
  `IsMorseSmaleGradient g f ↔ hX.IsMorseSmale`, for any `hX`.
- `TauCeti.IsAdaptedPseudoGradient.trajectorySign_eq_neg_weberSign`: Tau Ceti's
  `trajectorySign` of `𝔬` at a point of a rigid trajectory is
  `-weberSign` for the orientations that `unstableOrientationLineChartEquiv`
  matches with `𝔬.orientation`. The comparison map of `Boundary/Sign.lean`
  reads $df$ first, where `weberSign` reads $-df$; the frames and normal
  coordinates agree with (a) and (b) by (c).
- `adaptedCochainEquiv 𝔬 k : morseCochainsAt g hf R k ≃ₗ[R] (({x // ind x = k} →₀ ℤ) →ₗ[ℤ] R)`,
  whose target is `(hMS.signedMorseCochainComplex 𝔬 hm R).X k` by
  `signedMorseCochainComplex_X`,
  sending a cochain to the form whose value on a critical point `x` is
  the value of its `x`-component at the orientation matched with
  `𝔬.orientation x`; `_apply_single`, `_symm_apply`.
- `IsMorseSmaleGradient.adaptedCochainEquiv_morseUnaryAt`: on degree `k`,
  `adaptedCochainEquiv (k + 1) ∘ₗ morseUnaryAt k = (-1) ^ (n + k) • (δ_TC ∘ₗ adaptedCochainEquiv k)`,
  `δ_TC = LinearMap.lcomp R R (hX.signedMorseBoundaryAt 𝔬 hm ℤ k)`, the
  differential of `signedMorseCochainComplex` by
  `signedMorseCochainComplex_d` (milestone, its
  first part). The exponent is $(n+1+nk)+k(n-k)+1\equiv n+k$.
- `adaptedCochainSign n : ℕ → ℤˣ`, defined by recursion: its value at
  `0` is `1`, and its value at `k + 1` is `(-1) ^ (n + k)` times its value
  at `k`; and
  `IsMorseSmaleGradient.adaptedCochainIso 𝔬 : morseUnaryCochainComplex h hf R hm ≅ hMS.signedMorseCochainComplex 𝔬 hm R`,
  `adaptedCochainSign n k • adaptedCochainEquiv k` in degree `k`
  (milestone, its second part), with `_hom_f_apply` and `_inv_f_apply`.

## Main results and their sources

- `exists_isMorseSmaleGradient`: [Mescher2016], the remark after
  Definition 1.2, states more, that such metrics are generic; `ERRATA.md`
  records that the library proves existence only. [Weber2006],
  Theorem 3.3, approximates the gradient by a Morse–Smale gradient of
  another function and metric, so it does not keep `f`; it is not used.
- `morseCoboundaryAt_comp_morseCoboundaryAt`,
  `morseUnaryAt_comp_morseUnaryAt`: [Mescher2016], Appendix A.1, for the
  orientations and the count; [Weber2006], Theorems 3.8, 3.9 and 3.11 and
  Proposition 4.4, for compactness, the ends and their signs. The library
  replaces gluing by the corner charts (Decision 4), a different proof of
  the same statement.
- `adaptedCochainEquiv_morseUnaryAt`, `adaptedCochainIso`: no published
  source; the comparison is with Tau Ceti's complex.

## What it uses

- **Part 75, *Hamiltonian Floer cohomology*:** `Morse/Gradient/Basic.lean`,
  `Gradient/StableManifold.lean`, `Gradient/Transversality.lean`,
  `Gradient/Trajectory.lean`, `Gradient/Linearization.lean`,
  `Gradient/BrokenTrajectory/` (merged); `Gradient/Orientation.lean`
  (#17663), for `TrajectorySign.lean`, `Ends.lean` and `Adapted.lean`;
  `Gradient/Corners.lean` (#18848), for `Ends.lean`. The library's
  `Morse/PseudoGradient/MorseSmale.lean` (merged), for
  `MorseSmaleMetric.lean`.
- **Tau Ceti:** as listed in *What exists*; and
  `Geometry/Manifold/Morse/PseudoGradient/Existence.lean` and
  `PseudoGradient/Metric.lean` for `MorseSmaleMetric.lean`.
- **Mathlib:** `CochainComplex.of`, `ModuleCat`, `Module.Dual`,
  `Finsupp`, `finsum`.

## Building issues

Each is a few hundred lines; each is blocked by the issues it names.

1. **A Morse–Smale metric.** `Morse/MorseSmaleMetric.lean`, and the
   milestone line of `GXJRG`. No blockers.
2. **Orientation lines.** `Cochain/OrientationLine.lean`. No blockers.
3. **Cochains.** `Cochain/Basic.lean`. Blocked by 2.
4. **Trajectory signs.** `Cochain/TrajectorySign.lean`. Blocked by 2 and
   by #17663.
5. **The coboundary.** `Cochain/Coboundary.lean`. Blocked by 3 and 4.
6. **Ends.** `Cochain/Ends.lean`. Blocked by 4, by #17663 and by #18848.
7. **The square.** `Cochain/Square.lean`. Blocked by 5 and 6.
8. **The adapted comparison.** `Cochain/Adapted.lean`. Blocked by 7 and
   by #17663.

Issues 1 and 2 can start at once.

## References

* [S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures on
  Morse cochain complexes*, arXiv:1611.07916][Mescher2016], Definition 1.2,
  Theorem 5.26 and Appendix A.1.
* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math.
  24 (2006), 127–159, arXiv:math/0411465][Weber2006], §3 and
  Proposition 4.4.
