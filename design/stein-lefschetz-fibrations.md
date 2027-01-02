# Stein Lefschetz fibrations

The detailed design of part 79 of `DESIGN.md`, *Stein Lefschetz
fibrations*. It fixes the files of the part, their definitions with
their API, the Lean statements of its three milestones, what it takes
from Tau Ceti, Mathlib and the other parts, and the issues it splits
into, in an order in which they can be done.

The milestones are `X9JX3` *Stein Lefschetz fibration* (statement
`1VY5K@1`), `S5M6V` *Smoothing of a Stein Lefschetz fibration*
(`0QW8T@1`) and `B3DJ1` *Lefschetz fibrations on Stein domains*
(`WBZDY@1`). Their source is Giroux–Pardon [GirouxPardon2017],
Definitions 1.3 and 1.4, Theorems 1.5 and 1.6 and §5, read in the
authors' arXiv version (arXiv:1411.6176v3). The route to a Stein manifold
from a Stein function follows Hörmander's solution of the Levi problem
on manifolds [Hormander1990, §5.2], with the library's weighted $L^2$ theory in place of his.

Paths of Tau Ceti files are relative to `.lake/packages/TauCeti/TauCeti/`,
and every Tau Ceti name below was checked, when this was written, at the
version then pinned, `cfcbe3fbcc2f`. Paths of new files are under
`SymplecticGeometry/`. A new name without a namespace is in
`SymplecticGeometry`.

## Setting and conventions

- **Complex manifolds.** As in *Stein and Weinstein structures*
  (`design/stein-weinstein.md`, *Signs and setting*): `M` is a complex
  manifold in Tau Ceti's sense, `[NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]`, seen as a real manifold over `𝓘(ℝ, E)` where
  real functions are concerned, and Hausdorff where a statement needs it.
  Its complex dimension is `n = Module.finrank ℂ E`. It has no boundary:
  the plan's manifolds with boundary or corners are closed subsets of such
  an `M`, as part 77 represents them, and the plan's holomorphic and
  smooth functions on them are functions on `M` that are holomorphic, or
  smooth, on an open set containing them.
- **Holomorphic.** A function `π : M → ℂ` is holomorphic on an open `U`
  when `MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) π U`, as in Tau Ceti's
  `TauCeti.IsSteinManifold`. Its differential at `x` is the complex linear
  `mfderiv 𝓘(ℂ, E) 𝓘(ℂ) π x`, and `x` is a critical point when this is
  zero. For a holomorphic function this is the same as the real
  differential not being onto `ℂ`, the plan's notion; in dimension zero
  every point is critical.
- **Nondegenerate critical points.** The part defines no predicate of its
  own for a nondegenerate critical point of a holomorphic function. It
  says that `p` is one by Tau Ceti's
  `TauCeti.IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (fun x ↦ (π x).re) p`
  (`Geometry/Manifold/Morse/Basic.lean`), and that the critical points of
  `π` in a set `K` are nondegenerate by
  `TauCeti.IsMorseOn 𝓘(ℝ, E) (fun x ↦ (π x).re) K`. `MorseLemma.lean`
  shows that this is the nondegeneracy of the complex Hessian in a
  holomorphic chart, the plan's notion, and
  `MDifferentiableAt.mfderiv_re_eq_zero_iff`
  (`Geometry/Manifold/MFDeriv/RestrictScalars.lean`) that the critical
  points of `π` are those of its real part.
- **Plurisubharmonic functions.** Strict plurisubharmonicity is Tau
  Ceti's `IsManifoldStrictlyPlurisubharmonicAt E φ x`, and $\omega_\phi$,
  $\lambda_\phi$ are the expressions of `design/stein-weinstein.md`, with
  the plan's sign: $\omega_\phi(v,Jv)>0$. The paper's form
  $i\partial\bar\partial\phi$ is half of it; the plan records this, and no
  statement of the part depends on the factor.
- **The model.** The local model at a critical point is
  `LefschetzModel.quadric` of *Lefschetz pencils*
  (`Geometry/Symplectic/Lefschetz/Model.lean`), generalized from `Fin 2`
  to any finite index type by the first issue below, so that the case
  `n = 2` of the fibrations here and the pencils of part 66 use one
  definition.
- **Dimension zero.** For `n = 0` a Stein Lefschetz fibration is a finite
  set of points with distinct values in the open disc, each a critical
  point with the empty sum of squares as model; its regular fibres are
  empty. The statements below need no case distinction for it.

## What the part takes from *Stein domains*

`design/stein-domains.md` is not written yet. This design uses from part
77 only what its section in `DESIGN.md` promises, under the names below;
where `design/stein-domains.md` gives these another name or Lean form,
that design holds, and the issues below take its names.

- `Domain/Basic.lean`: the predicate that a closed set of `M` is a domain
  with corners, cut out near each frontier point by one or two smooth
  functions with independent differentials; here `IsDomainWithCorners`.
- `SteinDomain/Basic.lean`: the predicate that a compact set `D ⊆ M`,
  with a function `ψ : M → ℝ`, is a Stein domain; here
  `IsSteinDomain D ψ`. Also its theorem that a Stein domain is, after a
  change of the function near the boundary, the sublevel `{ψ ≤ 0}` of a
  Stein function on an open neighbourhood.
- `SteinDomain/Deformation.lean`: deformation equivalence of Stein
  domains, possibly in different complex manifolds, here
  `SteinDomainDeformationEquivalent`; that it is an equivalence relation;
  and its criterion for families of sublevels: a family of functions
  `F : ℝ → M → ℝ`, smooth in both variables, strictly plurisubharmonic in
  the second, whose sublevels `{F t ≤ 0}` for `t ∈ [0, 1]` form a compact
  subset of `[0, 1] × M` along whose boundary the derivative in `M` does
  not vanish, gives deformation equivalent Stein domains at `t = 0` and
  `t = 1`. Only `Smoothing.lean` and `Existence.lean` use this criterion.

## Decisions

1. **The fibration as a sublevel in an ambient manifold.** The plan's
   compact complex manifold with corners $V$ is a compact set `V ⊆ M`. The
   definition asks for an open `U ⊇ V` on which `π` is holomorphic and `φ`
   smooth and strictly plurisubharmonic, with
   `U ∩ {x | φ x ≤ 0 ∧ ‖π x‖ ≤ 1} = V`. The horizontal face is then
   `V ∩ φ⁻¹' {0}` and the vertical face `V ∩ π⁻¹' (sphere 0 1)`, as the
   plan has them, and the plan's conditions on the faces become conditions
   on the two functions. The faces and the corner structure are theorems,
   not data: `IsSteinLefschetzFibration.isDomainWithCorners` shows that
   `V` is a domain with corners in part 77's sense, whose frontier is the
   union of the two faces and whose corners are their intersection. This
   is the plan's object: a compact domain with corners on which the plan's
   $\pi$ and $\phi$ exist is such a sublevel in a small neighbourhood,
   since it is cut out locally by the two functions near each frontier
   point; the design does not state this converse, since no result uses
   it.
2. **Separate from part 66.** The definition is not
   `IsLefschetzFibration`, whose base is $\mathbb CP^1$, whose charts are
   $J$-holomorphic into $\mathbb C^2$ and which asks for a taming form. It
   shares only `LefschetzModel.quadric`.
3. **The model as a chart of the maximal atlas.** The coordinates at a
   critical point `p` are a chart `e` of
   `IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M` with `e p = 0`, followed by a
   complex linear equivalence `A : E ≃L[ℂ] (Fin n → ℂ)`, such that
   `π x = π p + LefschetzModel.quadric (A (e x))` on the source of `e`.
   The constructor `IsSteinLefschetzFibration.of_isMorseOn` replaces
   this field by nondegeneracy, through the holomorphic Morse lemma; that
   is the form in which `Existence.lean` checks it.
4. **Smoothing functions as a predicate on `ℝ → ℝ`.** The plan's
   functions $g\colon(-\infty,0)\to\mathbb R$ are functions `g : ℝ → ℝ`
   whose values at `x ≥ 0` do not matter: `IsSmoothingProfile g` asks for
   smoothness, `g' > 0` and `g'' > 0` on `Set.Iio 0`, and that `g` tends
   to `∞` at `0` from the left. The smoothing $\Phi_{\phi,g}$ is then a
   function on all of `M`, and the statements restrict it to
   `interior V`.
5. **The smoothing as a predicate, not a quotient.** The deformation
   class of the plan is expressed by `IsSteinLefschetzSmoothing V π D`: a
   Stein domain `D` in any complex manifold is deformation equivalent to
   one of the sublevels of part 2 of the proposition. Part 3 of the
   proposition makes this the class of any one of them
   (`IsSteinLefschetzFibration.isSteinLefschetzSmoothing_iff`). No type of
   deformation classes is introduced.
6. **Stein manifolds from Stein functions.** The plan's *Stein manifold*
   is a complex manifold with an exhausting strictly plurisubharmonic
   function, the library's `IsSteinFunction`. Tau Ceti's
   `TauCeti.IsSteinManifold` is defined by holomorphic convexity,
   separation and immersions; the approximation by Morse functions needs
   its global functions. `Stein/OfSteinFunction.lean` proves that a
   Stein function gives `TauCeti.IsSteinManifold`. Tau Ceti has the
   converse (`Stein/Exhaustion.lean`) but not this direction.
7. **Smooth weights only.** Hörmander's proof uses weights with
   logarithmic poles to prescribe jets at points. The library's $L^2$
   theorems (`Dbar/Existence.lean`) are for smooth weights. The design
   uses the smooth weights $\log(|z|^2+\delta^2)$ near the points, with
   estimates uniform in $\delta$, and lets $\delta\to0$ (issue 3).
8. **The quoted facts are proved.** The plan quotes, without proof, the
   approximation by holomorphic functions with nondegenerate critical
   points and distinct critical values, and the complex Morse lemma.
   `MorseApproximation.lean` and `MorseLemma.lean` prove them. The
   theorem on quantitative transversality is part 78's milestone.

## Files and declarations

### `Geometry/Symplectic/Lefschetz/Model.lean` (refactor, issue 1)

`LefschetzModel.quadric` and `LefschetzModel.quadricForm` become
functions on `ι → ℂ` for `[Fintype ι]`, with the same formulas
(`quadric z = ∑ i, z i ^ 2`, `quadricForm` the dot product). The lemmas
that hold for any `ι` are stated for any `ι`: the derivative, that the
derivative vanishes only at `0`, the nondegeneracy of the Hessian, the
normal form `exists_linearEquiv_quadric_comp` (from Mathlib's
`QuadraticForm.equivalent_weightedSumSquares_of_isAlgClosed`, now for any
finite dimension, with `Fin (Module.finrank ℂ V)` as index), and the
Morse index, which becomes `Fintype.card ι`. Lemmas that need `Fin 2`,
such as the reparametrization
`exists_openPartialHomeomorph_apply_add_quadric` and the surjectivity of
the real derivative away from `0` if its proof uses the two coordinates,
keep `ι = Fin 2` or are generalized where that costs nothing. Every use in
*Lefschetz pencils* is updated in the same pull request, with
`ι := Fin 2` where needed. Expected size: 150 lines changed.

### `Geometry/Manifold/Complex/MorseLemma.lean` (issue 2)

The holomorphic Morse lemma on a complex manifold.

- `TauCeti.isManifoldNondegenerateCriticalPoint_re_iff`: for `f` holomorphic
  near `p` with `mfderiv 𝓘(ℂ, E) 𝓘(ℂ) f p = 0`, the real part of `f` has a
  nondegenerate critical point at `p` iff the complex Hessian of
  `f ∘ (extChartAt 𝓘(ℂ, E) p).symm` at `extChartAt 𝓘(ℂ, E) p p` is
  injective as a map `E →L[ℂ] E →L[ℂ] ℂ`. The library's
  `ContDiffAt.isNondegenerateCriticalPoint_re_iff`, read in the preferred
  chart.
- `MDifferentiableAt.mfderiv_re_eq_zero_iff`, in
  `Geometry/Manifold/MFDeriv/RestrictScalars.lean`: the real part of a
  holomorphic `f` is critical at `x` iff `f` is (Cauchy–Riemann: the real
  derivative of `re ∘ f` is `re ∘ df`, which vanishes only with `df`).
- `exists_mem_maximalAtlas_eq_add_quadric`: **holomorphic Morse lemma.**
  If `f` is holomorphic on a neighbourhood of `p`, critical at `p`, and
  its real part has a nondegenerate critical point there, then for every
  neighbourhood `s` of `p` there are a chart
  `e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M` with `p ∈ e.source`,
  `e.source ⊆ s` and `e p = 0`, and `A : E ≃L[ℂ] (Fin n → ℂ)`, with
  `f x = f p + LefschetzModel.quadric (A (e x))` for `x ∈ e.source`.
  Route, as the review of #33647 asks: read `f` in the chart at `p`,
  translated to `0` and carried to `Fin n → ℂ` by a linear equivalence;
  Tau Ceti's `TauCeti.exists_bounded_analytic_taylor_matrix`
  (`Analysis/Complex/Taylor/AveragedHessian.lean`) writes it as
  `f p + ½ (B x).toBilin' x x` with `B` analytic, symmetric, and `B 0`
  the Hessian; Tau Ceti's `TauCeti.exists_bounded_analytic_quadratic_chart`
  (`Analysis/Complex/QuadraticChart.lean`), with `K = {B 0}`, gives an
  analytic `h` with `h 0 = 0`, derivative the identity at `0`, and
  `(B x).toBilin' x x = (B 0).toBilin' (h x) (h x)`; Tau Ceti's analytic
  inverse function theorem `AnalyticAt.exists_openPartialHomeomorph`
  makes `h` a biholomorphism near `0`; and Mathlib's
  `QuadraticForm.equivalent_weightedSumSquares_of_isAlgClosed`, through
  the generalized `LefschetzModel.exists_linearEquiv_quadric_comp`, turns
  `½ B 0` into the sum of squares. The composite chart lies in the
  maximal atlas because its transition maps are holomorphic
  (Mathlib's `IsManifold.mem_maximalAtlas_iff_contMDiffOn` and the holomorphy of
  analytic maps).
- `isManifoldNondegenerateCriticalPoint_re_of_eq_add_quadric`: the
  converse, from `LefschetzModel.manifoldMorseIndex_re_mul_quadric` and
  the library's
  `TauCeti.isManifoldNondegenerateCriticalPoint_modelWithCornersSelf_iff_of_mem_maximalAtlas`.

Expected size: 350 lines.

### `Geometry/Manifold/Complex/Dbar/` (extension, issue 3)

The $L^2$ existence theorem of `Dbar/Existence.lean` with an additional
weight. For the data of
`exists_hasWeakDbarOn_dbarRoughForm_lintegral_le` and a family of
smooth functions `ψ δ`, all supported in one compact subset of `Ω`,
whose Levi forms are bounded below by one constant `-B` on it, the
theorem with weight `t ρ + ψ δ` holds for `t` larger than a bound that
depends on `B` and not on `δ`, with constants independent of `δ`. The
proof is that of the existing theorem: the negative part of the Levi
form of `ψ δ` is absorbed by `t` times the positive lower bound of that
of `ρ` on the compact set, in the basic estimate
`exists_mul_lintegral_le_norm_adjoint_weakDbar_sq_add`. If the existing
statements make this a change of their hypotheses rather than a new
theorem, the issue is a refactor of those files and updates their uses.
Name: `exists_hasWeakDbarOn_dbarRoughForm_lintegral_le`, in
`Dbar/Existence.lean`, stated for one `ψ` smooth near `closure Ω` with
Levi form at least `-B` on `Ω`, under constants chosen before `B` and
`ψ`; its level theorem `exists_weakDbar_eq_dbarRoughForm_lintegral_le`
takes the added weight too, and the one caller of the theorem on `Ω`
uses `ψ = 0`.

### Approximation on sublevels (formerly issue 4)

The part has no file of its own for this: it takes the Runge
approximation on sublevels of a Stein function from part 78's
`Geometry/Manifold/Complex/RungeApproximation.lean`
(`design/holomorphic-transversality.md`), so that the library has one
copy of it.

- `IsSteinFunction.exists_mdifferentiableOn_norm_sub_lt_of_lt`: for
  `c < c₂`, `H` holomorphic on an open set `U` containing
  `{x | φ x ≤ c}` and `ε > 0`, some function holomorphic on
  `{x | φ x < c₂}` is within `ε` of `H` on `{x | φ x ≤ c}`;
- `IsSteinFunction.exists_mdifferentiable_norm_sub_lt`: for `H` holomorphic
  on an open set containing `{x | φ x ≤ c}` and `ε > 0`, some `f` with
  `MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) f` is within `ε` of `H` on
  `{x | φ x ≤ c}`.

These give closeness in value only. Closeness in the differential, read
in a chart, comes from Cauchy's estimate on a compact set,
`IsCompact.exists_norm_fderiv_comp_extChartAt_symm_le`
(`Geometry/Manifold/Complex/CauchyEstimate.lean`).

### `Geometry/Manifold/Complex/Stein/LocalJet.lean` (issue 5)

Holomorphic functions on a sublevel with prescribed behaviour at finitely
many points, by the weight of issue 3.

- `IsSteinFunction.exists_mdifferentiableOn_jet_near`: for a finite set
  `P ⊆ {φ < c}`, values and complex differentials prescribed at the points
  of `P`, and `ε > 0`, some `F` holomorphic on `{φ < c}` has value and
  differential within `ε` of the prescribed ones at each point of `P`
  (differentials measured in the preferred chart). Proof: `F₀` is the
  prescribed affine function in a chart near each point, cut off; the
  weight is `t ρ + ψ δ` with `ψ δ = (n + 1) ∑ₚ χₚ log (|zₚ|² + δ²)`;
  issue 3 gives solutions whose integrals against `(|zₚ|² + δ²)^{-(n+1)}`
  near `p` are bounded uniformly in `δ`, and a weak limit as `δ → 0`
  (Mathlib's weak compactness of bounded sets in a Hilbert space) gives a
  correction `u`, holomorphic near `p`, with
  `∫ |u|² |zₚ|^{-2(n+1)} < ∞` near `p`, so that `u` and `du` vanish at `p`.
  Then `F = F₀ - u` realizes the jets exactly; the statement keeps `ε`
  only if the issue finds the exact form harder to state.
- `IsSteinFunction.exists_mdifferentiableOn_norm_lt_of_lt`: for
  `c < φ x < c'`, some `F` holomorphic on `{φ < c'}` has `F x = 1` and
  `‖F‖ < 1` on `{φ ≤ c}`: the same construction with `F₀` a cut-off of
  `1` near `x` supported in `{φ > c + η}` and the weight of part 78's
  proof of `IsSteinFunction.exists_mdifferentiableOn_norm_sub_lt_of_lt`
  (`RungeApproximation.lean`) plus `ψ δ` at `x`.

Expected size: 400 lines; the issue may split it in two, one for each
item.

### `Geometry/Manifold/Complex/Stein/OfSteinFunction.lean` (issue 6)

- `IsSteinFunction.isSteinManifold`: on a Hausdorff complex manifold with
  a Stein function, `TauCeti.IsSteinManifold 𝓘(ℂ, E) M`. Holomorphic
  convexity: the hull of a compact `K ⊆ {φ ≤ c}` lies in `{φ ≤ c}`, which
  is compact, since for `φ x > c` the second item of `LocalJet.lean`, at
  levels `c < φ x < c'`, approximated on `{φ ≤ c''}` for some
  `φ x ≤ c'' < c'` by `IsSteinFunction.exists_mdifferentiable_norm_sub_lt`,
  gives a global function larger in norm at `x` than on `K`. Separation
  and injective differentials: the first item of `LocalJet.lean` on
  `{φ < c}` at `P = {x, y}`, resp. `P = {x}` with the differential of a
  chart, followed by `IsSteinFunction.exists_mdifferentiable_norm_sub_lt`
  on `{φ ≤ c''}` for some `c'' < c` with `P ⊆ {φ < c''}`; closeness in
  value and differential is enough, since the conditions are open. The
  global `f` is within `ε` of the local `F` on `{φ ≤ c''}`; at each
  `p ∈ P`, Cauchy's estimate
  `IsCompact.exists_norm_fderiv_comp_extChartAt_symm_le`, applied to
  `f - F` with `K = {p}` and `U = {φ < c''}`, bounds the difference of
  their differentials in the chart at `p` by `C * ε`, with `C` fixed
  before `ε`. This is the reviewed note of #33647: the file needs global
  holomorphic functions, and gets them from part 78's
  `RungeApproximation.lean`.
- `IsSteinFunction.isSteinManifold_setOf_lt`: the open sublevel
  `{φ < c}`, as an open submanifold, is Stein (the Stein function
  `-log (c - φ)` of the library's `isSteinFunction_neg_log_neg`), used for
  the corollary of `Existence.lean`.

The $L^2$ theory needs a Riemannian metric on `M`; the file takes the one
that `Dbar/` takes, and the design of issue 6 checks which one that is.
Expected size: 250 lines.

### `Geometry/Manifold/Complex/Stein/MorseApproximation.lean` (issue 7)

On a Stein manifold: `[TauCeti.IsSteinManifold 𝓘(ℂ, E) M]`, Hausdorff and
second countable.

- `exists_mdifferentiable_near_isMorseOn_injOn`: for a holomorphic
  `f : M → ℂ`, a finite family of charts `e k` of the maximal atlas with
  compact sets `C k ⊆ (e k).source`, and `ε > 0`, there is a holomorphic
  `g : M → ℂ` with, for every `k` and `x ∈ C k`, `‖g x - f x‖ < ε` and
  `‖fderiv ℂ (g ∘ (e k).symm) (e k x) - fderiv ℂ (f ∘ (e k).symm) (e k x)‖ < ε`
  (a basic neighbourhood of `f` in the compact-open `C¹` topology), such
  that `TauCeti.IsMorseOn 𝓘(ℝ, E) (fun x ↦ (g x).re) (⋃ k, C k)` and `g` is
  injective on its critical points in `⋃ k, C k`.
  Route:
  1. finitely many global functions `h i` whose differentials are
     jointly injective at each point of a compact neighbourhood of the
     union: Tau Ceti's
     `TauCeti.IsSteinManifold.exists_fin_mdifferentiable_injective_mfderiv`
     at each point, the openness of injectivity, and compactness;
  2. nondegeneracy piece by piece: on a compact piece where `n` of the
     `h i` form coordinates, the critical points of `g + ∑ aᵢ hᵢ` (sum
     over those `n`) are the points where the gradient of `g` in these
     coordinates is `-a`, nondegenerate when `-a` is a regular value of
     that gradient. Tau Ceti's Sard theorem in equal dimension,
     `Differentiable.addHaar_image_criticalPoints_eq_zero`
     (`Analysis/Calculus/Sard/EqualDimension.lean`), gives such `a`
     arbitrarily small. Nondegeneracy on a compact set is stable under
     `C²`-small holomorphic changes, which are controlled by `C⁰`-small
     ones on a larger compact set (Cauchy estimates), so each later
     piece is done by a change small enough to keep the earlier ones;
  3. distinct values: the critical points in the union are isolated,
     hence finitely many; Tau Ceti's
     `TauCeti.IsSteinManifold.exists_mdifferentiable_forall_mvfderiv_eq`
     (`Stein/Interpolation.lean`) gives `h` with distinct values and zero
     differential at them; for small `δ`, `g + δ h` has the same
     critical points near the union, all nondegenerate, with distinct
     values. This works on a compact neighbourhood of the union, so that
     no critical point enters from outside.

This is the fact that the plan quotes. Expected size: 450 lines; the
issue may split off step 3.

### `Geometry/Manifold/Complex/SteinLefschetz/Basic.lean` (issue 8)

- `IsSteinLefschetzFibration (V : Set M) (π : M → ℂ) (φ : M → ℝ) : Prop`,
  a structure with the fields
  - `isCompact : IsCompact V`;
  - `exists_isOpen`: some open `U ⊇ V` on which `π` is holomorphic, `φ`
    is smooth (`ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ U`) and strictly
    plurisubharmonic at each point, with
    `U ∩ {x | φ x ≤ 0 ∧ ‖π x‖ ≤ 1} = V`;
  - `mfderiv_ne_zero`: `mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ x ≠ 0` at each `x ∈ V`
    with `φ x = 0`;
  - `surjective_horizontal`: at each `x ∈ V` with `φ x = 0`, every
    `w : ℂ` is `mfderiv 𝓘(ℂ, E) 𝓘(ℂ) π x v` for some `v` with
    `mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ x v = 0` (the restriction of `π` to the
    horizontal face is a submersion);
  - `finite_criticalPoints`: the critical points of `π` in `V` are
    finitely many;
  - `criticalPoint_mem_interior`: at each of them `φ p < 0` and
    `‖π p‖ < 1`;
  - `injOn_criticalPoints`: `π` is injective on them;
  - `exists_chart`: at each of them, a chart as in Decision 3.

  Milestone: *Stein Lefschetz fibration* (`X9JX3`, `1VY5K@1`). The
  last sentence of the statement is `isSteinDomain_fibre` below.
- `horizontalFace V φ := V ∩ φ ⁻¹' {0}` and
  `verticalFace V π := V ∩ π ⁻¹' Metric.sphere 0 1`, with `_def` lemmas
  and `mem_horizontalFace_iff`, `mem_verticalFace_iff`.
- API: `IsSteinLefschetzFibration.isClosed`,
  `mapsTo_closedBall : MapsTo π V (closedBall 0 1)`, `nonpos : φ ≤ 0 on V`,
  `mem_interior_iff : x ∈ interior V ↔ x ∈ V ∧ φ x < 0 ∧ ‖π x‖ < 1`,
  `frontier_eq :
  frontier V = horizontalFace V φ ∪ verticalFace V π`,
  `isDomainWithCorners` (part 77), with corners
  `horizontalFace V φ ∩ verticalFace V π`;
  `finite_criticalValues`; `isMorseOn : TauCeti.IsMorseOn 𝓘(ℝ, E)
  (re ∘ π) V` from the chart and `MorseLemma.lean`; and the constructor
  `of_isMorseOn`, which asks for nondegeneracy of the critical points in
  place of `exists_chart` and of `finite_criticalPoints` (nondegenerate
  critical points are isolated, and `V` is compact).
- `IsSteinLefschetzFibration.lineMap`: for two functions `φ₀`, `φ₁` that
  make `π` a Stein Lefschetz fibration on `V`, so does
  `(1 - t) φ₀ + t φ₁` for `t ∈ [0, 1]` (both have outward derivative on
  the horizontal face). `Smoothing.lean` uses it for part 3.

Expected size: 400 lines.

### `Geometry/Manifold/Complex/SteinLefschetz/Basic.lean`: the fibres (issue 9)

Issue 9 adds this theorem to `Basic.lean`, after the definition.


- `IsSteinLefschetzFibration.isSteinDomain_fibre`: for `c` with
  `‖c‖ ≤ 1` that is not a critical value, let `U'` be the open set of
  points of the open set of `exists_isOpen` where `π` is not critical.
  The level `{x : M // x ∈ U' ∧ π x = c}` with Tau Ceti's charted space
  `TauCeti.regularLevelOnChartedSpace` and
  `TauCeti.isManifold_regularLevelOn`
  (`Geometry/Manifold/RegularValue/Level/Open.lean`), over
  `Fin (n - 1) → ℂ`, is a complex manifold, and the preimage of `V` in it
  is a Stein domain (part 77) for `φ ∘ Subtype.val`. Strict
  plurisubharmonicity restricts to a complex submanifold (the Levi form
  of the restriction is the restriction of the Levi form, from Tau Ceti's
  `manifoldLeviForm_comp_apply`, the inclusion being holomorphic); the
  boundary of the fibre is its intersection with the horizontal face,
  where `surjective_horizontal` makes `φ` regular on the level.

For `n = 0` the level is empty. Expected size: 300 lines.

### `Geometry/Manifold/Complex/SteinLefschetz/Smoothing.lean` (issues 10 and 11)

- `IsSmoothingProfile (g : ℝ → ℝ) : Prop`: a structure with
  `contDiffOn : ContDiffOn ℝ ∞ g (Set.Iio 0)`, `deriv_pos`,
  `iteratedDeriv_two_pos` on `Set.Iio 0`, and
  `tendsto : Tendsto g (𝓝[<] 0) atTop`. Example:
  `isSmoothingProfile_neg_inv : IsSmoothingProfile fun x ↦ -x⁻¹`, which
  `Existence.lean` uses. API: `IsSmoothingProfile.lineMap` (the convex
  combination of two), `tendsto_deriv` (the derivative is unbounded
  near `0`).
- `smoothingFunction π φ g : M → ℝ := fun x ↦ g (‖π x‖ ^ 2 - 1) + g (φ x)`,
  with `smoothingFunction_def`.
- Part 1, for `h : IsSteinLefschetzFibration V π φ` and
  `hg : IsSmoothingProfile g`:
  - `isManifoldStrictlyPlurisubharmonicAt_smoothingFunction` at every
    point of `interior V`, from the one-variable chain rule of Levi forms
    that `IsSteinFunction.comp` uses and the plurisubharmonicity of
    `‖π‖ ^ 2` for holomorphic `π` (Tau Ceti's `manifoldLeviForm_comp_apply`);
  - `isProperMap_smoothingFunction`:
    `IsProperMap ((interior V).restrict (smoothingFunction π φ g))`, and
    `bddBelow_smoothingFunction`;
  - `isCompact_criticalPoints_smoothingFunction`: its critical points in
    `interior V` form a compact set;
  - `exists_isCompact_criticalPoints_subset`: for two admissible pairs
    `(φ₀, g₀)` and `(φ₁, g₁)`, one compact subset of `interior V` holds
    the critical points of the smoothing functions of all the convex
    combinations; part 3 and `Existence.lean` use it.
- Part 2: `isSteinDomain_setOf_smoothingFunction_le`: for `c` larger
  than every critical value of the smoothing function on `interior V`,
  `{x ∈ interior V | smoothingFunction π φ g x ≤ c}` is a Stein domain
  (part 77) for `smoothingFunction π φ g - c`.
- `IsSteinLefschetzSmoothing V π D`, for a Stein domain `D` in any
  complex manifold: some `φ` with `IsSteinLefschetzFibration V π φ`, some
  `g` with `IsSmoothingProfile g`, and some `c` as in part 2 give a
  sublevel deformation equivalent to `D`.
- Part 3: `deformationEquivalent_setOf_smoothingFunction_le`: the
  sublevels of part 2 for any two admissible triples `(φ, g, c)` are
  deformation equivalent, by part 77's criterion for families of
  sublevels applied to the convex combinations, with the compact set of
  `exists_isCompact_criticalPoints_subset`; and
  `isSteinLefschetzSmoothing_iff`: for one admissible triple, `D` is a
  smoothing iff it is deformation equivalent to that sublevel.

  Milestone: *Smoothing of a Stein Lefschetz fibration* (`S5M6V`,
  `0QW8T@1`), on the docstrings of the three parts, each saying which
  part it states.

Issue 10 is parts 1 and 2; issue 11 is part 3 and the predicate.
Expected size: 700 lines in all.

### `Geometry/Manifold/Complex/SteinLefschetz/Existence.lean` (issues 12 and 13)

In this file `φ` is a Stein function on `M` (`IsSteinFunction E φ`), the
plan's $\bar V$, with `0` a regular value, and `V = {φ ≤ 0}`. The norm of
covectors is the one of the Kähler metric of $\phi$, and $\xi$ is the
field of complex tangencies of $\{\phi=0\}$, both as part 78 defines them
for its milestone; $\partial\phi$ is the complex covector
$\tfrac12(d\phi+i\lambda_\phi)$, which is Tau Ceti's Dolbeault `del` of
`φ` read as a complex function, as `design/stein-weinstein.md` relates
them (`dC_mapCoeff_ofReal`).

- `IsSteinFunction.exists_mdifferentiable_dlog_estimate` (part 1): some
  `C` and `k₀` have the property that each real `k ≥ k₀` admits a
  holomorphic `π : M → ℂ` with the two properties (at points of `V` with
  `1 ≤ ‖π x‖`, the norm of `dπ - k π ∂φ` is at most `C k ^ (1/2) ‖π x‖`;
  at points with `φ x = 0` and `‖π x‖ ≤ 1`, `dπ` does not vanish on
  $\xi$); and, for every compact `K ⊆ {φ < 0}`, some `k₁` has the
  property that each `k ≥ k₁` admits such a `π`, with the same `C`, also has
  `‖π‖ < 1` on `K`. Proof: $\pi=f/\eta$ for the function of part 78's
  milestone, with the estimate of $df-kf\,\partial\phi$ by Cauchy's
  estimate on balls of radius $k^{-1/2}$ around each point, after the
  holomorphic function $u_p$ whose real part is $\phi$ to second order
  at the centre. Tau Ceti's Cauchy estimates for several variables and
  the library's preferred charts give the balls uniformly on the compact
  `V`.
- `IsSteinFunction.exists_isSteinLefschetzFibration` (part 2): some
  holomorphic `π : M → ℂ` has
  `IsSteinLefschetzFibration ({φ ≤ 0} ∩ {‖π‖ ≤ 1}) π φ` and
  `IsSteinLefschetzSmoothing ({φ ≤ 0} ∩ {‖π‖ ≤ 1}) π {φ ≤ 0}`. Proof:
  part 1 with the three strict conditions of the plan's proof, which are
  open in the `C¹` topology on `V`;
  `MorseApproximation.lean` (with `IsSteinFunction.isSteinManifold`)
  makes the critical points nondegenerate with distinct values;
  `IsSteinLefschetzFibration.of_isMorseOn` concludes. The deformation
  is part 77's criterion applied to the family
  $F_s=s^5/(1-s^2|\pi|^2)-1/\phi$, $s\in[0,1]$, whose sublevel at
  `s = 1` is a sublevel of part 2 of the proposition for
  `g = fun x ↦ -x⁻¹`, and at `s = 0` a sublevel `{φ ≤ -1/c}` joined to
  `V` by the sublevels of `φ` between two regular levels.
- `IsSteinDomain.exists_isSteinLefschetzFibration` (corollary): for a
  Stein domain `D ⊆ M` (part 77), some `π` and `φ'` give a Stein
  Lefschetz fibration on `D ∩ {‖π‖ ≤ 1}` whose smoothing class contains
  `D`. Proof: part 77's sublevel form of `D`, the open sublevel as a Stein
  manifold (`IsSteinFunction.isSteinManifold_setOf_lt`), part 2 there, and
  the transport back along the inclusion of the open submanifold.

  Milestone: *Lefschetz fibrations on Stein domains* (`B3DJ1`,
  `WBZDY@1`), on the three theorems, each saying which part it states.

Issue 12 is part 1, issue 13 part 2 and the corollary. Expected size:
800 lines in all; issue 13 may split off the deformation.

## What the part uses

- **Tau Ceti:** `TauCeti.IsSteinManifold` and its `Stein/` files
  (`Basic.lean`, `Interpolation.lean`); `TauCeti.exists_bounded_analytic_quadratic_chart`,
  `TauCeti.exists_bounded_analytic_taylor_matrix`,
  `AnalyticAt.exists_openPartialHomeomorph`;
  `TauCeti.IsManifoldNondegenerateCriticalPoint`, `TauCeti.IsMorseOn`;
  `Differentiable.addHaar_image_criticalPoints_eq_zero`;
  `TendstoLocallyUniformlyOn.differentiableOn_of_locallyCompactSpace`;
  `TauCeti.regularLevelOnChartedSpace`, `TauCeti.isManifold_regularLevelOn`;
  the Levi forms of `Geometry/Manifold/Complex/LeviForm.lean`.
- **Mathlib:** `QuadraticForm.equivalent_weightedSumSquares_of_isAlgClosed`,
  `IsManifold.maximalAtlas`, weak compactness in Hilbert spaces.
- **The library:** `IsSteinFunction` and `isSteinFunction_neg_log_neg`
  (`Plurisubharmonic.lean`); `Dbar/Existence.lean` and
  `WeightedPointwise.lean`; `LefschetzModel.quadric` and
  `Analysis/Complex/HolomorphicQuadratic.lean`; part 77 as above; from part
  78, `RungeApproximation.lean` and `CauchyEstimate.lean` in issues 5
  and 6, and its milestone in issue 12.

## Issues, in order

Each line gives the issue, its files, and what blocks it besides the
issues of this list that it names.

1. Generalize `LefschetzModel.quadric` to `ι → ℂ` (refactor of
   `Lefschetz/Model.lean` and its uses).
2. `MorseLemma.lean`. After 1.
3. `Dbar/Existence.lean` (refactor).
4. None: the part takes the approximation from part 78 (see above).
5. `Stein/LocalJet.lean`. After 3, and part 78's Runge approximation.
6. `Stein/OfSteinFunction.lean`. After 5, and part 78's Runge
   approximation.
7. `Stein/MorseApproximation.lean`. After 2, whose `MorseLemma.lean`
   relates the critical points of a holomorphic function and of its real part.
8. `SteinLefschetz/Basic.lean`. After 2, and part 77's `Domain/Basic.lean`.
9. The fibres, in `SteinLefschetz/Basic.lean`. After 8, and part 77's
   `SteinDomain/Basic.lean`.
10. `SteinLefschetz/Smoothing.lean`, parts 1 and 2. After 8, and part
    77's `SteinDomain/Basic.lean`.
11. `SteinLefschetz/Smoothing.lean`, part 3 and the smoothing class. After
    10, and part 77's `SteinDomain/Deformation.lean`.
12. `SteinLefschetz/Existence.lean`, part 1. After part 78's milestone.
13. `SteinLefschetz/Existence.lean`, part 2 and the corollary. After 6, 7,
    11 and 12.

## Comparison with the sources

The three statements were compared with Giroux–Pardon, Definitions 1.3
and 1.4 and Theorems 1.5 and 1.6, in arXiv:1411.6176v3. The Lean
statements above are the plan's, up to the representation of Decision 1.
The plan's own notes record where it differs from the paper: the
condition $\phi\le0$, the description of the fibration by its faces, the
estimate of part 1 written for $d\pi$ rather than $d\log\pi$, the
condition on a compact set in the interior used for the critical points
of $\phi$, and the family $F_s$ that extends to $s=0$. No entry of
`ERRATA.md` is needed for them. The proof of the approximation by Morse
functions differs from the paper's indication, which uses Cartan's
theorems or an embedding in $\mathbb C^N$: it uses only the global
functions of `TauCeti.IsSteinManifold`, which is a proof chosen for Lean,
not a difference of statement.
