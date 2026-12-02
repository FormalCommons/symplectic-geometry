# Stein and Weinstein structures

The detailed design of part 65 of `DESIGN.md`, *Stein and Weinstein
structures*. It fixes the files of the part, its definitions and their
API, the Lean statements of its two milestones, what it takes from Tau
Ceti, Mathlib and the other parts, and the building issues in the order
they can be done.

The part proves two milestones of `atlas/constructing-symplectic-manifolds.md`
(§7.4): *Passage between Stein and Weinstein structures* and *Stein and
Weinstein complements of Donaldson hypersurfaces*. Its sources are
McDuff–Salamon [McDuffSalamon2017], Definitions 7.4.5, 7.4.7 and 7.4.8 and
Remarks 7.4.6 and 7.4.9 (pp. 332–334); Cieliebak–Eliashberg
[CieliebakEliashberg2012], for the definitions of gradient-like fields,
Weinstein structures and Weinstein homotopies, for the Weinstein manifold
of a Stein function and its completeness reparametrization (§11.5,
Definition 11.15 and Remark 11.16), and for the two directions of their
Theorem 1.1 (a) (Theorem 13.9 and the results it rests on); and
Giroux [Giroux2017], Theorems 1 and 2, Remark 3, Corollary 4 and Sections
A, B and C.

Paths of Tau Ceti files are relative to `.lake/packages/TauCeti/TauCeti/`,
and every Tau Ceti name below was checked at commit `0651fdb`, the version
that `lakefile.toml` pins now. Paths of new files are under
`SymplecticGeometry/`. A new name without a namespace is in
`SymplecticGeometry`.

## Signs and setting

The page's conventions (*Liouville, Weinstein and Stein* in `DESIGN.md`)
fit Tau Ceti's without a change of sign.

- **Liouville fields.** A Liouville field `X` of `ω` has
  $\mathcal L_X\omega=\omega$ (Tau Ceti's
  `TauCeti.IsLiouvilleVectorField ω.val X`), and its primitive is
  $\lambda=\iota_X\omega$ with $d\lambda=\omega$: this is Tau Ceti's
  primitive `RoughForm.interior X ω.val`, the `β` of
  `design/liouville-structures.md`. A Weinstein domain is built on a
  strong filling of the merged *Liouville structures*, whose primitives
  have the book's sign ($\beta=-\lambda_{\text{book}}$). Its field `Y`
  and form are the same in both conventions, and Weinstein structures and
  domains mention no primitive, so no conversion is needed.
- **Stein functions.** The part works on a complex manifold in Tau Ceti's
  sense: `[NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]`, seen
  as a real manifold over `𝓘(ℝ, E)`, as Tau Ceti's
  `Geometry/Manifold/Complex/DdbarForm/` does. Its complex structure is
  `TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M`, which acts
  as multiplication by `Complex.I` on each tangent space. For a smooth
  real function `f : SmoothForm 𝓘(ℝ, E) M ℝ 0` (Tau Ceti's
  `SmoothForm.ofFunction` makes one of a smooth map), the one-form
  $\lambda_f=-df\circ J$ is already Tau Ceti's
  `(ofComplexManifold E M).covectorComplexStructure (mextDerivₗ 𝓘(ℝ, E) 0 f)`
  (`SmoothAlmostComplexStructure.covectorComplexStructure`, evaluated by
  `covectorComplexStructure_apply_vec`), and $\omega_f$ is
  `mextDerivₗ 𝓘(ℝ, E) 1` of it. The part defines neither form. Below,
  $\lambda_f$ and $\omega_f$ stand for these two expressions. The
  library's `dC_mapCoeff_ofReal` identifies $\lambda_f$ with Tau Ceti's
  `dC` of `f` read as a complex function, and
  `del_delBar_mapCoeff_ofReal_ofComplexManifold` relates $\omega_f$ to
  $\partial\bar\partial f$ (both in
  `Geometry/Manifold/DifferentialForm/Dolbeault/Potential.lean`). With
  `ddbarForm_apply_eq_inv_two_smul_mextDerivₗ_dC_apply`, $\omega_f$ is
  twice Tau Ceti's `TauCeti.ddbarForm E f`. With these signs,
  $f=|z|^2$ on `ℂ` gives $\omega_f=4\,dx\wedge dy$, and
  $\omega_f(v,Jv)>0$ is strict plurisubharmonicity.
- **An integrable complex structure on an open set.** Giroux's complex
  structure lives on the complement of a hypersurface in a manifold that
  is not complex. The part states it as a complex manifold `N` in the
  sense above and a diffeomorphism of `N`, as a real manifold, onto the
  open submanifold. This is the same as an integrable structure in the
  sense of the library's `SmoothAlmostComplexStructure.IsIntegrable`
  (`Geometry/Manifold/Complex/Integrable.lean`), whose charts make the
  complement a complex manifold, but it lets every statement about
  plurisubharmonic functions use Tau Ceti's notions. No new
  plurisubharmonicity predicate for an almost complex structure on a real
  manifold is defined.
- **Dimension and degenerate cases.** A Weinstein structure needs a
  symplectic form, so an odd-dimensional model forces `M` to be empty, and
  every statement then holds trivially. In dimension zero, a proper
  function bounded below on a discrete space forces `M` finite, and every
  point is a nondegenerate critical point; the first milestone holds
  there with the zero field. Nothing in Giroux's theorem assumes the
  hypersurface `Z` nonempty.

## Decisions

`DESIGN.md` leaves these questions to this file.

- **Gradient-like fields.** The book's quantitative condition
  (Definition 7.4.5), which is also Cieliebak–Eliashberg's: `X`
  is gradient-like for `f` if, for some smooth Riemannian metric and some
  continuous positive function `δ`,
  $df(X)\ge\delta\,(|X|^2+|df|^2)$. Tau Ceti's
  `TauCeti.IsAdaptedPseudoGradient` is not used for it: it asks the field
  to be linear in a Morse chart at each critical point, which a Liouville
  field near a critical point is not, and it is written for decreasing
  functions. The metric is `g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
  (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)` (Mathlib), and $|df|^2$ is the
  square norm of Tau Ceti's `TauCeti.mgradient` for the
  `RiemannianBundle` instance that `g` gives, introduced by `letI` in the
  definition only.
- **Generalized Morse functions.** Critical points are nondegenerate (Tau
  Ceti's `TauCeti.IsManifoldNondegenerateCriticalPoint`) or of birth–death
  type: in some chart of the maximal atlas,
  $f=f(p)+z_1^3-\sum_{2\le i\le k+1}z_i^2+\sum_{i>k+1}z_i^2$. Neither
  library has the second kind. Weinstein *structures* only need it
  because Weinstein *homotopies* pass through it; the part defines it in
  Tau Ceti's style, with a chart structure `BirthDeathChart E f p` beside
  Tau Ceti's `TauCeti.MorseChart`.
- **Weinstein structures as a predicate on a triple.** As in
  Cieliebak–Eliashberg, a Weinstein structure is the triple
  $(\omega,X,f)$: `IsWeinsteinStructure ω X f`, with the primitive
  $\iota_X\omega$ derived. The field is data, not an existential as in
  Tau Ceti's `IsLiouvilleDomain`, since the homotopy and the gradient-like
  condition both mention it.
- **Stein structures.** On a complex manifold, a Stein structure is a
  function: `IsSteinFunction E φ`, smooth, proper, bounded below and
  strictly plurisubharmonic at every point (Tau Ceti's
  `TauCeti.IsManifoldStrictlyPlurisubharmonicAt`). It asks no Morse
  condition, as the page does not; where a Morse function is needed, Tau
  Ceti's `exists_isMorse_isProperMap_bddBelow_isManifoldStrictlyPlurisubharmonicAt`
  perturbs it. Tau Ceti's `TauCeti.IsSteinManifold`, defined by holomorphic
  convexity, is not related to it: no milestone needs that (Grauert's
  theorem would be a part of its own).
- **The converse up to homotopy.** A Weinstein homotopy on `M` is a family
  `t ↦ (ω t, X t, f t)` indexed by `t : unitInterval`, smooth in `(t, x)`
  on `unitInterval × M` in the sense of *Smooth families* (`DESIGN.md`,
  *Manifolds, families and signs*; the forms by `IsSmoothFamily`), each
  member a Weinstein structure, and with Cieliebak–Eliashberg's
  condition at infinity: smooth functions $c_1<c_2<\dots$ on `[0, 1]`, tending to infinity
  uniformly, with $c_k(t)$ a regular value of `f t` for all `k` and `t`.
  On a compact `M` it holds with the constants $c_k=B+k+1$, where $B$ is an
  upper bound of $f$ on `[0, 1] × M`, so that their levels are empty; the
  building issue proves this as a lemma.
- **Concatenation and the relation.** Two Weinstein homotopies whose end
  and start agree need not concatenate to one. A continuous path of
  regular values cannot cross the time at which a pair of critical points
  is born or dies at a value between the pair's values, so the barriers of
  the two halves can be forced into disjoint sets of regular values at the
  seam (#5352 gives a family on $\mathbb C^2$ with infinitely many births
  in the first half and deaths in the second). The predicate keeps its
  barriers as an existential, and the part adds `IsRegularBarrier E f c`,
  the conditions that the predicate asks of `c` for the family `f`, with
  `IsWeinsteinHomotopy.exists_isRegularBarrier`. `.trans` takes, besides
  the two homotopies and their agreement at the seam, barriers `c` of the
  first family and `c'` of the second with `c k 1 = c' k 0` for every `k`;
  after the reparametrization flat at the ends, the glued `c k` are
  smooth. Cieliebak–Eliashberg's step-by-step constructions meet in this
  way, at fixed regular levels. `AreWeinsteinHomotopic` means joined by
  one Weinstein homotopy, as in their Theorem 1.1 and the milestone; it is
  reflexive and symmetric, and the part does not claim that it is
  transitive. A proof that builds the homotopy of issue 21 in steps glues
  them by `.trans` with matching barriers.
- **The route to the converse.** Cieliebak–Eliashberg's proof, followed
  chapter by chapter, is the only proof known to this design. The part
  plans it as a sequence of supporting files (*Files*), each an issue or a
  few. The largest blocks (the $J$-convex surrounding of totally real
  discs, the normal forms of Weinstein homotopies, and Stein handle
  attachment) begin with an issue that extends this file by their lemma
  lists, since their split depends on the Lean form of the earlier blocks.
- **Giroux's theorem waits for part 64.** Its hypersurfaces are symplectic
  hyperplane sections, whose complements Giroux's Section A studies in
  general, and zero sets of the quasiholomorphic sections of his Section B,
  built with the peak sections, the transversality estimates and the line
  bundle of
  *Asymptotically holomorphic sections*. The statement of `Complement/Basic.lean`
  uses that part's notion of a degree-`k` hypersurface, whose name its
  design file (#3290) fixes. The issues of `Complement/` therefore come
  after that design file, and each begins by checking its statement
  against it.

## Files and declarations

| File | Contents | Issues |
|---|---|---|
| `Geometry/Manifold/Morse/GradientLike.lean` | gradient-like fields and their API | 1 |
| `Geometry/Manifold/Morse/BirthDeath/Basic.lean` | birth–death charts, generalized Morse functions | 2 |
| `Geometry/Manifold/DifferentialForm/Dolbeault/Potential.lean` (existing) | $\lambda_f$ and $\omega_f$ under composition, and $\omega_f$ as $2\,i\partial\bar\partial f$ | 3 |
| `Geometry/Manifold/Complex/Plurisubharmonic.lean` | Stein functions, positivity | 4 |
| `Geometry/Symplectic/Weinstein/Basic.lean` | Weinstein structures and domains | 5 |
| `Geometry/Symplectic/Weinstein/Completion.lean` | the completion of a Weinstein domain | 6 |
| `Geometry/Symplectic/Weinstein/Homotopy.lean` | Weinstein homotopies | 7 |
| `Geometry/Symplectic/Weinstein/Rescale.lean` | rescaling the Liouville form | 18a |
| `Geometry/Symplectic/Weinstein/OfStein.lean` | the Weinstein structure of a Stein function | 8, 9 |
| `Geometry/Symplectic/Weinstein/Stein.lean` | the converse and the first milestone | 21 |
| `Geometry/Manifold/Complex/JConvex/` | the $J$-convex toolkit of the converse | 10–14e |
| `Analysis/ODE/LyapunovPerron/ParameterDerivative.lean` | the bounded parameter derivative of local stable solutions | 15b |
| `Geometry/Symplectic/Weinstein/Handle/` | Weinstein cobordisms, handles and their homotopies | 15–18 |
| `Geometry/Symplectic/Weinstein/SteinHandle.lean` | Stein structures on elementary cobordisms | 19, 20 |
| `Geometry/Symplectic/Weinstein/Complement/` | Giroux's Sections A, B and C; second milestone | 22–29 |

### `Geometry/Manifold/Morse/GradientLike.lean`

In `SymplecticGeometry`, for a boundaryless `M` over `𝓘(ℝ, E)` with `E`
finite-dimensional:

- `IsGradientLike (f : M → ℝ) (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) : Prop`,
  the existence of a metric `g` and a continuous `δ > 0` with
  `δ x * (g.inner x (X x) (X x) + ‖mgradient f x‖ ^ 2) ≤ mvfderiv f x (X x)`
  for every `x` (the gradient and its norm for `g`).
- `IsGradientLike.mvfderiv_apply_pos` ($df(X)>0$ off the critical
  points), `IsGradientLike.eq_zero_iff` (the zeros of `X` are the critical
  points of `f`), `IsGradientLike.strictMono_comp` (`f` increases along an
  integral curve that meets no critical point), `IsGradientLike.smul`
  (by a continuous positive function `a`, with $\delta\min(a,a^{-1})$),
  `IsGradientLike.comp` (`h ∘ f` for `h` with `h' > 0`), and
  `isGradientLike_mgradient` (the gradient of `f` for any smooth metric,
  with `δ = 1 / 2`).
- `isGradientLike_of_forall_isGradientLikeAt`: the condition is local. If each
  point has a neighbourhood, a metric and a constant for which the
  inequality holds there, the metrics glue by a partition of unity: for a
  convex combination of metrics, $|X|^2$ is the combination, and $|df|^2$ is
  at most the combination, since inverting a positive definite form is
  convex. Near a point where $df(X)>0$ the inequality holds for any metric
  and a small constant, so only the critical points need an argument; this
  is how later files check the condition.

Expected size: 300 lines.

### `Geometry/Manifold/Morse/BirthDeath/Basic.lean`

In `SymplecticGeometry`, beside Tau Ceti's `Morse/Lemma.lean`:

- `BirthDeathChart E f p`: a chart of the smooth maximal atlas centred at
  `p`, coordinates `coord` and weights $w_i=\pm1$ as in `TauCeti.MorseChart`
  off one cubic coordinate $i_0$ of weight $0$, with `f` equal to
  $f(p)+\tfrac12\sum_{i\ne i_0}w_iz_i^2+z_{i_0}^3/3$ on its source (the
  cubic is Tau Ceti's `birthDeathPotential 0`), recorded as a
  `MorseBottChart` of the quadratic part; its `index` is the number of
  negative weights; `restr` and its lemmas, as for `MorseChart`.
- `IsGeneralizedMorse E (f : M → ℝ) : Prop`: smooth, and every critical
  point nondegenerate or the centre of a birth–death chart.
  `TauCeti.IsMorse.isGeneralizedMorse`,
  `IsGeneralizedMorse.isClosed_criticalPoints`
  and `IsGeneralizedMorse.isDiscrete_criticalPoints` (so the critical
  points of a proper one in a sublevel are finite), and
  `IsGeneralizedMorse.comp` (`h ∘ f`, `h' > 0`).
- An example: the cubic on `ℝ` is generalized Morse and not Morse.

Expected size: 350 lines.

### `Geometry/Manifold/DifferentialForm/Dolbeault/Potential.lean`

Issue 3 adds to the library's existing file, in `TauCeti`, since the
statements mention only Tau Ceti's notions; on a complex manifold as in
*Signs and setting*, with $\lambda_f$ and $\omega_f$ the expressions given
there. Sums and scalar multiples need nothing new (`map_add`,
`map_smul`). The new facts:

- the value of $\lambda_f$ on `v` at `x`, `-mfderiv f x (Complex.I • v)`
  for the function underlying `f`, from `covectorComplexStructure_apply_vec`
  and `toEndomorphism_ofComplexManifold`;
- $\lambda_g=h'(f)\,\lambda_f$ and
  $\omega_g=h'(f)\,\omega_f+h''(f)\,df\wedge\lambda_f$, for smooth
  `h : ℝ → ℝ` and a `0`-form `g` whose values are `h` of those of `f`;
- $\omega_f$ at `x`, as a form, equals `2 • ddbarForm E u x` for the
  function `u` underlying `f`, from `dC_mapCoeff_ofReal` and
  `ddbarForm_apply_eq_inv_two_smul_mextDerivₗ_dC_apply`.

Expected size: 300 lines.

### `Geometry/Manifold/Complex/Plurisubharmonic.lean`

In `SymplecticGeometry`, on a complex manifold as in *Signs and setting*,
with $\omega_\varphi$ for `SmoothForm.ofFunction` of a smooth `φ`.
Issue 4:

- `isManifoldStrictlyPlurisubharmonicAt_iff_forall_pos`: for `f`
  in `C^∞⟮𝓘(ℝ, E), M; ℝ⟯`, `IsManifoldStrictlyPlurisubharmonicAt E f x` holds iff
  $0<\omega_f(v,\,i v)$ at `x` for every `v ≠ 0`, from the identity of
  issue 3, `mk_ddbarForm_apply_eq_two_mul_manifoldLeviForm` and
  `isManifoldStrictlyPlurisubharmonicAt_iff`. This is the lemma that
  `DESIGN.md` asks for.
- `IsSteinFunction E φ` (a structure: `contMDiff`, `isProperMap`,
  `bddBelow`, `isStrictlyPlurisubharmonic`), with `IsSteinFunction.comp`
  (`h ∘ φ` for smooth `h` with `h' > 0` and `h'' ≥ 0`,
  from Tau Ceti's `IsManifoldStrictlyPlurisubharmonicAt.scalar_comp`),
  `IsSteinFunction.exists_isMorse` (Tau Ceti's perturbation), and the
  example `isSteinFunction_norm_sq` ($|z|^2$ on `E`).
- For a Stein function, $\omega_\varphi$ is a Kähler form for
  `ofComplexManifold E M`: `IsSteinFunction.isKahler` (Tau
  Ceti's `TauCeti.SmoothTwoForm.IsKahler`; closed, compatible by the
  positivity lemma and the $J$-invariance of `ddbarForm`, and
  `TauCeti.SmoothTwoForm.isKahler_ofComplexManifold_iff`). Hence
  `IsSteinFunction.isSymplectic`.

Expected size: 350 lines.

### `Geometry/Symplectic/Weinstein/Basic.lean`

Issue 5. For a boundaryless `M` over `𝓘(ℝ, E)`, `E` finite-dimensional:

```lean
structure IsWeinsteinStructure (ω : SmoothTwoForm 𝓘(ℝ, E) M)
    (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (f : M → ℝ) : Prop where
  isSymplectic : ω.IsSymplectic
  contMDiff_field : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% X)
  isLiouvilleVectorField : IsLiouvilleVectorField ω.val X
  isCompleteVectorField : IsCompleteVectorField X
  isProperMap : IsProperMap f
  bddBelow : BddBelow (range f)
  isGeneralizedMorse : IsGeneralizedMorse E f
  isGradientLike : IsGradientLike f X
```

with `IsWeinsteinStructure.mextDeriv_interior` ($d(\iota_X\omega)=\omega$,
from Tau Ceti's `isLiouvilleVectorField_iff_mextDeriv_interior_eq`),
`IsWeinsteinStructure.comp` (`h ∘ f`), `IsWeinsteinStructure.pullback`
(along a diffeomorphism), and the example of `ℂⁿ` with the radial field
and $|z|^2$, Liouville by `SymplecticForm.isLiouvilleVectorField_constSmooth`.

A Weinstein domain is a compact manifold with boundary over the
half-space, as a strong filling is in *Liouville structures*:
`IsWeinsteinDomain σ Y f c` asks `IsStrongFilling σ univ Y`, `f` smooth
with `f = c` on `∂W` and `f < c` on the interior,
`0 < mvfderiv f x (Y x)` for every `x ∈ ∂W`, and, on the interior
as a boundaryless manifold (Tau Ceti's charted interior `(𝓡∂ (n + 1)).interior W`,
with `ModelWithCorners.instChartedSpaceInterior`), `f` generalized Morse and `Y` gradient-like
for it. The boundary condition makes `∂W = f ⁻¹' {c}` a regular level: it
does not follow from the others, since `δ` may tend to zero at `∂W` (on
the closed unit disc with the radial field, `f = -(1 - r²)²` and `c = 0`
satisfy all the other conditions and have `df = 0` along the boundary).
It also gives the completion of issue 6 a gradient-like function across
the seam. `IsWeinsteinDomain.finite_criticalPoints` follows: the critical
points form a closed subset of the compact `W` that misses `∂W` and is
discrete.

Expected size: 450 lines.

### `Geometry/Symplectic/Weinstein/Completion.lean`

Issue 6. The completion of a Weinstein domain, built by
`IsStrongFilling.Completion`, carries a Weinstein structure: the form
`completionForm`, the field `completionField` (both from
`Liouville/Completion.lean`), and the function equal to `f` on `W` and to
$c+\varepsilon\,(e^{s}-1)$, smoothed along the collar, on the end
(Remark 7.4.6). `IsWeinsteinDomain.isWeinsteinStructure_completion`, with
completeness from `isCompleteVectorField_completionField`.

Expected size: 400 lines.

### `Geometry/Symplectic/Weinstein/Homotopy.lean`

Issue 7. `IsWeinsteinHomotopy ω X f` for families indexed by
`t : unitInterval` and smooth on `unitInterval × M`, as in *Decisions*;
`IsWeinsteinHomotopy.refl`, `.symm`,
`.trans` (for barriers that agree at the seam, as in *Decisions*, after a
reparametrization of time that is flat at the ends;
the proof may pass to the model over `ℝ`, which no statement uses),
`.pullback`, and `IsWeinsteinHomotopy.of_isCompact` (the condition at
infinity on a compact manifold). Also `IsRegularBarrier` with
`IsWeinsteinHomotopy.exists_isRegularBarrier`, and the relation
`AreWeinsteinHomotopic` between two Weinstein structures, joined by one
Weinstein homotopy, with `AreWeinsteinHomotopic.refl` and `.symm`; it is
not claimed to be an equivalence relation (*Decisions*).

Expected size: 450 lines.

### `Geometry/Symplectic/Weinstein/OfStein.lean`

Issue 8: the Weinstein structure of a Stein function.

- `dCLiouvilleField φ`, the vector field with
  $\iota_{X}\,\omega_\varphi=\lambda_\varphi$, defined by the inverse of the flat map of
  $\omega_\varphi$ where it is nondegenerate (Tau Ceti's
  `SmoothTwoForm.IsNondegenerate.interiorEquiv`), zero elsewhere; it is
  the gradient of `φ` for the Kähler metric $\omega_\varphi(\cdot,J\cdot)$,
  so `isGradientLike_dCLiouvilleField` with `δ = 1 / 2`, and
  `isLiouvilleVectorField_dCLiouvilleField`.
- `IsSteinFunction.exists_comp_isCompleteVectorField`
  (Cieliebak–Eliashberg, Remark 11.16): a smooth convex increasing `h` with
  `dCLiouvilleField (h ∘ φ)` complete. The field of `h ∘ φ` is computed from
  the composition formulas of issue 3, and `h = exp` works for every `φ`
  on a Hausdorff `M`. Tau Ceti's `isCompleteVectorField_rateDampedField`
  proves completeness of a field damped by a similar estimate; if the
  building issue follows its proof, it credits it.

Issue 9: the first half of the milestone.
`IsSteinFunction.exists_isWeinsteinStructure`: for a Stein function `φ`
there is a Stein function `ψ`, Morse and of the form `exp ∘ φ'` for a Morse
perturbation `φ'` of `φ`, with
`IsWeinsteinStructure` $(\omega_\psi,$ `dCLiouvilleField ψ`$,\psi)$; and
`IsSteinFunction.isWeinsteinStructure_comp` for `φ` already generalized
Morse, with `ψ = exp ∘ φ`, which also says that `ψ` is a Stein function.

Expected size: 400 lines for issue 8, 250 for issue 9.

### `Geometry/Symplectic/Weinstein/Stein.lean`

Issue 21: the second half and the milestone,
`IsWeinsteinStructure.exists_isSteinFunction_areWeinsteinHomotopic`:
for `M` over `EuclideanSpace ℝ (Fin (2 * n))`, second countable and
Hausdorff, and `IsWeinsteinStructure ω X f`, there are a complex manifold
`N` over `EuclideanSpace ℂ (Fin n)`, a diffeomorphism
`e : N ≃ₘ⟮𝓘(ℝ, _), 𝓘(ℝ, _)⟯ M` and a Stein function `ψ` on `N`,
generalized Morse and with `dCLiouvilleField ψ` complete, such that
`(ω, X, f)` is Weinstein homotopic to the pushforward along `e`
of $(\omega_\psi,$ `dCLiouvilleField ψ`$,\psi)$. The theorem
`exists_isWeinsteinStructure_of_isSteinFunction_and_areWeinsteinHomotopic`
is the conjunction of the two halves, in the
page's form. Docstring line: "Milestone: *Passage between Stein and
Weinstein structures*."

Expected size: 400 lines.

### `Geometry/Manifold/Complex/JConvex/`

The analytic results of Cieliebak–Eliashberg on $J$-convex functions
(their name for strictly plurisubharmonic ones) that the converse uses
and that neither library has. Each file is in
`SymplecticGeometry`, on a complex manifold as above.

- `Hypersurface.lean` (issue 10): $J$-convex hypersurfaces, as regular
  levels of strictly plurisubharmonic functions; the Levi form of a level
  and its independence of the defining function (Tau Ceti's
  `manifoldLeviForm` and `Pseudoconvex/` give the pointwise part); the
  contact structure of complex tangencies on a $J$-convex level, as a
  contact form $\lambda_\varphi$ restricted (Tau Ceti's `IsContactForm`).
- `Smoothing.lean` (issue 11): smoothing of the maximum of two strictly
  plurisubharmonic functions, and gluing by
  $\max$ near a hypersurface.
- `TotallyReal.lean` (issue 12): for a totally real submanifold (Tau
  Ceti's `IsTotallyRealEmbedding`, `TotallyReal/AdaptedChart/`), the
  squared distance for a suitable metric is strictly plurisubharmonic near
  it (Tau Ceti's `SquaredDistance.lean` has the complex-chart
  computation); isotropic submanifolds of a $J$-convex level, tangent to
  the complex tangencies, are totally real.
- `Interpolation.lean` (issue 14d17): two strictly
  plurisubharmonic functions with the same 1-jet along a compact part of
  a totally real submanifold are joined by one equal to the second near
  it and to the first farther away (Cieliebak–Eliashberg's Proposition
  3.26); designed with `Surround/` below.
- `Surround/` (issue 13 designs it, issues 14a–14e build it): the
  $J$-convex surrounding of a totally real disc attached to a $J$-convex
  level, below.

Expected size: 400 lines each for issues 10–12.

### `Geometry/Manifold/Complex/JConvex/Surround/`

Cieliebak–Eliashberg's $J$-convex surrounding: a domain
$W=\{\varphi\le0\}$ with $J$-convex boundary, together with a totally real
disc $\Delta$ attached to $\partial W$ along its boundary sphere, has
arbitrarily small neighbourhoods $\{\psi\le0\}$ with $J$-convex boundary,
where $\psi$ agrees with a convex reparametrization of $\varphi$ away from
$\Delta$ and has one new
critical point, of index $\dim\Delta$, on $\Delta$. It is what issue 19
needs to extend a Stein function across a handle. The work is more than one
file of 1000 lines, so it is a folder. Each file is in `SymplecticGeometry`,
on a complex manifold as in *Signs and setting*.

**The disc.** A disc is given by a map `ι : F → M` from a finite-dimensional
real inner product space, with $\Delta$ = `ι '' closedBall 0 1` and
$\partial\Delta$ = `ι '' sphere 0 1`. It is a smooth embedding
(`Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι`) whose tangent images are
totally real in Tau Ceti's weak sense,
`∀ x, IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ι x)).toLinearMap
(LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap)`, the form in
which `IsJConvexLevel.isTotallyReal_range_mfderiv` (issue 12) gives it.
`TauCeti.IsTotallyRealEmbedding` is not used here: it forces half the
dimension, and the cores of subcritical handles are smaller. Asking for an
embedding of all of `F` loses nothing, since an embedded closed disc
extends to a slightly larger open ball, which a radial diffeomorphism
fixing `closedBall 0 1` identifies with `F`. For `F = 0` the disc is a point
outside `W` and the sphere is empty; the statements below hold there too,
the new critical point being a minimum.

**$J$-orthogonal attachment.** `IsJOrthogonallyAttached E φ ι : Prop`, a
structure with the fields

- `pos : ∀ x, ‖x‖ < 1 → 0 < φ (ι x)` (the open disc lies outside `W`),
- `eq_zero : ∀ x, ‖x‖ = 1 → φ (ι x) = 0` (its boundary lies on `∂W`),
- `mvfderiv_mfderiv_self_neg : ∀ x, ‖x‖ = 1 →
  mvfderiv 𝓘(ℝ, E) φ (ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x x) < 0` (the disc
  meets `∂W` transversally, and continues into `W`),
- `mvfderiv_I_smul_mfderiv : ∀ x, ‖x‖ = 1 → ∀ v,
  mvfderiv 𝓘(ℝ, E) φ (ι x) (Complex.I • (show E from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x v)) = 0`
  ($J\,T_p\Delta\subseteq T_p\partial W$ along $\partial\Delta$).

The last field says that $\partial\Delta$ is tangent to the complex
tangencies of $\partial W$ and that the radial direction of $\Delta$ is sent
by $J$ into $T\partial W$. The fields agree with Cieliebak–Eliashberg's
attachment of a disc in §7.9, $J$-orthogonal in the sense of their
Definition 2.22; embedding and total reality are separate hypotheses.

**The statements.** With `φ` smooth, strictly plurisubharmonic at every
point of `{x | φ x ≤ 0}`, `0` a regular value of `φ`, `ι` a disc as above
with `IsJOrthogonallyAttached E φ ι`, `[T2Space M]`, and an open `U`
containing `ι '' closedBall 0 1`:

- `IsJOrthogonallyAttached.exists_surround`: there are a smooth
  `h : ℝ → ℝ` with `h 0 = 0`, `∀ y, 0 < deriv h y` and
  `∀ y, 0 ≤ iteratedDeriv 2 h y`, and a smooth `ψ : M → ℝ` with
  `ψ =ᶠ[𝓝 x] h ∘ φ` for every `x ∉ U`, `ψ` strictly plurisubharmonic at
  every point of `{x | ψ x ≤ 0}`, `0` a regular value of `ψ`, and
  `ι '' closedBall 0 1 ⊆ {x | ψ x < 0}`. So `{ψ ≤ 0}` agrees with `W`
  outside `U`, contains the disc in its interior, lies in `W ∪ U`, and
  has a $J$-convex boundary. Outside `U` the function is a convex
  reparametrization of `φ`, not `φ` itself: Cieliebak–Eliashberg's
  Theorem 8.5 asserts only $J$-convex levels for its function, and the
  junction below needs one reparametrization of everything; `h ∘ φ` is
  strictly plurisubharmonic wherever `φ` is, and `IsSteinFunction.comp`
  takes exactly these hypotheses on `h`, so issue 19 can use it. Neither
  `ψ ≤ h ∘ φ` nor `W ⊆ {ψ ≤ 0}` is asked; see *Comparison with `φ`*
  below.
- `IsJOrthogonallyAttached.exists_surround_critical`: moreover, every
  critical point `x ∈ U` of `ψ` with `ψ x ≤ 0` is `ι 0` or a critical point
  of `φ` near which `ψ = h ∘ φ`, for the `h` of the statement; `ι 0` is
  a nondegenerate critical point of `ψ`
  (`TauCeti.IsManifoldNondegenerateCriticalPoint`) with
  `manifoldMorseIndex 𝓘(ℝ, E) ψ (ι 0) = finrank ℝ F`; and `ψ ∘ ι` strictly
  decreases along each radius `t ↦ t • x`, `t ∈ [0, 1]`, `‖x‖ = 1`.

**The files and their declarations.**

- `JConvex/TotallyReal.lean` (existing; issue 14a):
  `Manifold.IsSmoothEmbedding.exists_contMDiff_isManifoldStrictlyPlurisubharmonicAt_of_isCompact`.
  For a `C^n` embedding, `2 ≤ n` (`n = ∞` for a smooth one), `ι : N → M`
  of a boundaryless manifold into a Hausdorff `M`, and a compact `K ⊆ N`
  at whose points the tangent images of `ι` are totally real in the weak
  sense, there are a `C^n` function `ρ : M → ℝ`, `ρ ≥ 0`, and an open `V ⊇ ι '' K` such
  that on `V` the function `ρ` vanishes exactly on `range ι` and is
  strictly plurisubharmonic, and its critical Hessian at `ι y`, `y ∈ K`, is
  positive off the tangent image of `ι` at `y`. It glues the squared
  normal coordinates of slice charts
  (`Manifold.IsSmoothEmbedding.exists_contMDiffOn_criticalHessian_pos`),
  finitely many of them, which compactness of `K` gives, by bump
  functions. The closed-range form,
  `Manifold.IsSmoothEmbedding.exists_contMDiff_isManifoldStrictlyPlurisubharmonicAt_of_isClosed_range`
  (`M` also σ-compact, `range ι` closed, all tangent images totally real
  in the weak sense), glues the same local functions by a partition of
  unity; `TauCeti.IsTotallyRealEmbedding.exists_contMDiff_isManifoldStrictlyPlurisubharmonicAt_of_isClosed_range`
  is its case of a totally real embedding.
- `Surround/Attached.lean` (issue 14b): `IsJOrthogonallyAttached` and its
  API: `IsJOrthogonallyAttached.image_closedBall_inter` (the disc meets
  `{φ ≤ 0}` exactly in its boundary sphere),
  `IsJOrthogonallyAttached.exists_lt_forall_neg` (some `r > 1` with
  `φ (ι x) < 0` for `1 < ‖x‖ < r`, by transversality and compactness of the
  sphere),
  `IsJOrthogonallyAttached.comp` (for `h ∘ φ` with `h 0 = 0` and `h' > 0`),
  `IsJOrthogonallyAttached.comp_linearIsometry` (for `ι ∘ e`, `e` a linear
  isometry).
- `Surround/Shape/Basic.lean`, `Surround/Shape/Handle.lean` and
  `Surround/Shape/ModelLevel.lean` (issue 14c): the model. On
  `V = EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)`, write
  `p = (x + i y, w)`, $s=|x|^2$ and $t=|y|^2+|w|^2$, and `ι₀` for the
  inclusion of `EuclideanSpace ℝ (Fin k)` as `y = 0`, `w = 0`. For `C²`
  functions of $(s,t)$: the Levi form at `p` in terms of the first and
  second partial derivatives and of `x`, `y`, `w`
  (`re_leviForm_comp_shape_apply_self`), and the sufficient criterion
  `isManifoldStrictlyPlurisubharmonicAt_shape` for
  $f(s)+g(t)$: with $u^-=\min(u,0)$,
  $f'+g'+2f''^-s+2g''^-t>0$, and $g'+2g''^-t>0$ when `m ≠ 0`. The model
  level $\varphi_0=1-s+2t$ and the model handle function $bt-as$,
  $0<a<b$: both strictly plurisubharmonic by the criterion,
  `IsJConvexLevel` for $\varphi_0$ at `0`, and the handle function with
  one critical point, at `0`, nondegenerate of index `k`. With
  `isJOrthogonallyAttached_model`, $(\varphi_0,\iota_0)$ satisfies
  every hypothesis of the statements above (`ι₀` is a linear embedding with
  totally real image), and is the test case of issue 14d. These are the
  first computations of Cieliebak–Eliashberg's chapter on shapes of
  $i$-convex hypersurfaces that the surrounding uses; the rest are below.
- **The $i$-convex model handle (issues 14d1–14d8).** These files carry
  out Cieliebak–Eliashberg's Chapter 4 on `V`, with $\mathbb C^n=V$,
  $n=k+m$. Their coordinates are $R=\sqrt s$, along the core, and
  $r=\sqrt t$, across it; their standard function $ar^2-R^2$ is
  `modelHandle k m 1 a`, and the model level of issue 14c is its case
  $a=2$ plus `1`. Their Chapter 4 treats a hypersurface whose trace on the
  quadrant of $(r,R)$ is a curve $R=\chi(r)$, the *shape*, and states
  everything in terms of the one-variable function $\chi$; the files do
  the same (below, `s p = (shape p).1` and `t p = (shape p).2`), so
  that most of the work is real analysis of one variable.
  Two choices differ from the book. (1) The book proves its criterion
  for $k=n$ first and passes to $k<n$ by a maximum over $U(n-k)$
  (Lemma 4.14 (a)); here `re_leviForm_comp_shape_apply_self` already
  covers `m ≠ 0`, and the extra directions only ask for $\chi'>0$, which
  (4.3) implies. (2) In the proof of Theorem 4.2 the book
  interpolates between $ar^2-R^2$ and $64r^2-R^2$ by Proposition 3.26.
  Both are functions $g(t)-s$, and `isStrictlyPlurisubharmonicAt_shape`
  shows $g(t)-s$ strictly plurisubharmonic as soon as
  $g'+2\min(g'',0)\,t>1$; for a concave $g$ this says that
  $\sqrt t\,(g'(t)-1)$ has positive derivative. A concave $g$ with
  slope 64 on $[0,t_0]$ and slope $a$ on $[\gamma^2,\infty)$ meets it
  once $63\sqrt{t_0}<(a-1)\gamma$ (and if $a\ge64$ a convex $g$ with
  $g'>1$ does), so this interpolation is separable and Proposition 3.26
  is not needed here.

  *Shapes.* For `χ : ℝ → ℝ` and `r : ℝ`, `IsConvexShapeAt χ r : Prop`
  is the structure with fields `pos : 0 < r`, `pos_value : 0 < χ r`
  and `levi : ∀ σ u : ℝ, σ ^ 2 + u ^ 2 = r ^ 2 →
  1 / χ r * (1 + deriv χ r ^ 2 * u ^ 2 / r ^ 2) < iteratedDeriv 2 χ r *
  σ ^ 2 / r ^ 2 + deriv χ r * u ^ 2 / r ^ 3 + deriv χ r ^ 3 / r` (the
  book's (4.4)). The book's (4.3) is the case `σ = 0` of (4.4), so it is
  not a field but the theorem
  `IsConvexShapeAt.one_div_lt_deriv_div : 1 / χ r < deriv χ r / r`; it gives
  `IsConvexShapeAt.deriv_pos : 0 < deriv χ r`. The defining function of the shape is
  `shapeGraph χ : ℝ × ℝ → ℝ`, `(s, t) ↦ χ (√t) - √s`, with
  `shapeGraph_def`.

- `Surround/ConvexShape/Basic.lean` (issues 14d1 and 14d2): $i$-convex shapes.
  - `IsConvexShapeAt.isLeviPosLevelAt` (14d1; the book's
    Proposition 4.8 (a), (b), Proposition 4.10 and Lemma 4.14 (a)): if
    `χ` is `C²` at `r` and `IsConvexShapeAt χ r`, then at every `p` with
    `shape p = (χ r ^ 2, r ^ 2)`, writing `F = shapeGraph χ ∘ shape`
    (which is `C²` near `p`, since `s, t > 0` there), `IsLeviPosLevelAt F p`:
    every `v ≠ 0` with
    `fderiv ℝ F p v = 0` and `fderiv ℝ F p (Complex.I • v) = 0` has
    `0 < (leviForm F p v v).re`. The proof evaluates
    `re_leviForm_comp_shape_apply_self` on the complex tangencies; in
    place of the book's splitting into $\Lambda^{\mathbb C}_\perp$ and
    $\Lambda^{\mathbb C}_{xy}$, a Cauchy–Schwarz bound for a combination
    of `σ` and `τ` (proportional on a complex tangency) bounds `|σ|²` by `|v|²`.
  - `isConvexShapeAt_of_iteratedDeriv_two_nonpos` (14d2; Corollary
    4.11 (a)): `0 < r`, `0 < χ r`, `iteratedDeriv 2 χ r ≤ 0` and
    `(1 + deriv χ r ^ 2) / χ r < iteratedDeriv 2 χ r + deriv χ r ^ 3 / r`
    give `IsConvexShapeAt χ r`.
  - `IsConvexShapeAt.add_const` (14d2; Lemma 4.13 (a)), for `0 ≤ c`, and
    `IsConvexShapeAt.rescale` (Lemma 4.13 (b)): for `0 < ℓ`,
    `IsConvexShapeAt (fun r ↦ ℓ * χ (r / ℓ)) (ℓ * r)`.
  - `exists_isConvexShapeAt_eq_max` (14d2; Lemma 4.13 (d); in
    `Surround/ConvexShape/SmoothedMax.lean`): let `χ₁`,
    `χ₂` be `C²` with `IsConvexShapeAt` at every point of a compact
    interval `Icc r₁ r₂`, and let `O` be a
    neighbourhood of `Icc r₁ r₂ ∩ {r | χ₁ r = χ₂ r}`. Then there is a `C²` (smooth if
    `χ₁`, `χ₂` are) `χ`, a convex shape at every point of `Icc r₁ r₂`,
    equal to `max (χ₁ r) (χ₂ r)` on `Icc r₁ r₂` off `O`, with
    `0 ≤ iteratedDeriv 2 χ r` wherever both `χᵢ` have it; no transversality
    of the crossings is needed. Condition (4.3) passes to
    `smoothedMax δ (χ₁ r) (χ₂ r)` (`Analysis/SpecialFunctions/SmoothedMax/Basic.lean`),
    whose value is at least each `χᵢ r` and whose slope is a convex
    combination of theirs; for (4.4) the book makes the second
    derivative large near each crossing by a quadratic bridge, and the
    smoothed maximum does the same if `smoothedAbs`'s second derivative
    is large wherever its first is away from `±1`; the building issue
    takes whichever of the two the library's `smoothedAbs` allows.

- `Surround/SpecialShape.lean` (issues 14d3 and 14d4): the shapes of
  §4.5, and Theorem 4.1 (i)–(iii).
  - `struweShape δ K c : ℝ → ℝ`, `r ↦ c + ∫ u in K * δ..r, 1 / √(log (u / δ))`,
    the solution of Struwe's equation $\chi''+\chi'^3/2r=0$ with
    $\chi'(\delta)=+\infty$ and $\chi(K\delta)=c$ (Remark 4.16), with
    `deriv_struweShape` ($1/\sqrt{\log(r/\delta)}$ for `δ < r`) and
    `iteratedDeriv_two_struweShape`. `isConvexShapeAt_struweShape`
    (14d3; Lemma 4.15): for `0 < d`, `0 < δ`, `exp (4 / d ^ 2) ≤ K` and
    `4 * K * δ ≤ (log K) ^ (-3 / 2 : ℝ)`, the shape with
    `c = 1 + d * K * δ` is convex at every `r ∈ Ioc δ (K * δ)`, has
    `deriv ≤ d` at `K * δ`, satisfies
    `1 + d * δ ≤ struweShape δ K c δ < 1 + d * K * δ`, and its derivative
    tends to `atTop` along `𝓝[>] δ`. The rescaled forms of the lemma
    follow by `IsConvexShapeAt.rescale`.
  - `isConvexShapeAt_sqrt` (14d3; Lemma 4.17 (a)): for `1 < a` and any
    `ℓ`, `r ↦ √(ℓ ^ 2 + a * r ^ 2)` is a convex shape at every
    `r > 0`; `isConvexShapeAt_quadratic` (Lemma 4.17 (b)): for `0 < ℓ`,
    `0 ≤ b`, `1 < c`, `r ↦ ℓ + b * r + c * r ^ 2 / (2 * ℓ)` at every
    `r > 0`; `isConvexShapeAt_linear` (Lemma 4.17 (e)): for `0 < ℓ`,
    `0 < d`, `r ↦ ℓ + d * r` at every `r ∈ Ioo 0 (ℓ * d ^ 3)`.
  - (14d4) The crossings of Lemma 4.18 (a)–(c), as statements about the
    real roots of the differences of these three functions;
    `exists_isConvexShapeAt_eq_linear_eq_sqrt` (Lemma 4.19): for
    `1 < a` and `0 < γ` there are `d ∈ Ioo 0 1`, `β ∈ Ioo 0 γ` and a
    smooth `ψ`, convex shape at every `r > 0`, with
    `ψ r = √(1 + a * r ^ 2)` for `γ ≤ r`, `ψ r = 1 + d * r` for
    `r ≤ β` and `r * deriv ψ r < ψ r` for `0 ≤ r`; Remark 4.20's admissible constants
    (`c = (1 + a) / 2`, `b = γ * (a - 1) / 16`), which §4.7 needs.
  - `exists_convexShape_surround` (14d4; Proposition 4.21, which is
    Theorem 4.1 (i)–(iii) in terms of the shape): for `1 < a` and
    `0 < γ` there are `δ ∈ Ioo 0 γ` and `χ : ℝ → ℝ`, smooth on
    `Ioi δ` and continuous on `Ici δ`, with `IsConvexShapeAt χ r` for
    all `r > δ`, `χ r = √(1 + a * r ^ 2)` for `γ ≤ r`,
    `Tendsto (deriv χ) (𝓝[>] δ) atTop` and `1 < χ δ < 1 + γ`. The
    hypersurface of Theorem 4.1 is
    $\Sigma=\{t=\delta^2,\ \sqrt s\le\chi(\delta)\}\cup\{t>\delta^2,\ \sqrt s=\chi(\sqrt t)\}$;
    theorems about this `χ` record (ii) and (iii) as
    `Σ ∩ {p | γ ^ 2 ≤ t p} = {p | a * t p - s p = -1} ∩ {p | γ ^ 2 ≤ t p}`
    and `Σ ∩ {p | s p ≤ 1} = {p | t p = δ ^ 2 ∧ s p ≤ 1}`, and (i) by
    `IsConvexShapeAt.isLeviPosLevelAt` on the curved part and
    `leviForm_shape_snd_apply` on the cylinder `t = δ ^ 2`. The book
    joins the two parts of $\Sigma$ at $r=\delta$, $R=\chi(\delta)>1$,
    where the Struwe curve meets the line $r=\delta$ with the same
    tangent; there $r-\delta$ grows like $(R-\chi(\delta))^2$ on one side
    and vanishes on the other, so $\Sigma$ is $C^{1,1}$ and not $C^2$ at
    that corner, although the book's Theorem 4.2 (iii) makes it a level of
    a function with nonzero gradient. Every leaf of the family of
    issue 14d5 has the same corner, at its own height `χ ℓ δ`, and
    contains the segment of the cylinder below it, so the leaves are not
    disjoint there and their level function is not defined on the
    cylinder. Issue 14d7 avoids both. Its final function is `-u` on the
    leaf `u` of `exists_shapeFoliation_cylinder` (item of
    `Surround/ModelHandle/Basic.lean`), a smooth family of leaves
    `r = ρ u R` over `R`, and `Σ'` is the leaf `1`, the level `-1` up to `t₁`.
    Followed outwards in `R`, `Σ'` is first the cylinder `t = δ' ^ 2`,
    `δ' = ρ 1 0 ≤ δ / 32`, on `{p | s p ≤ 1}` and a little beyond; then
    a convex bend of slope at most `7 / 4` over `R`, which stays below
    the radius `δ` until the height `ψ 1 (5 * δ / 4)`, above the
    corner height `χ 1 δ`; and from its crossing on, the leaf `ψ 1` as
    a curve over `R`. That leaf is the output at `u = 1` of the
    smoothing of the family of issue 14d5, whose rectangle contains
    `u = 1`. The smoothing keeps its input on a neighbourhood of the
    top edge `r = γ` of the rectangle, which is compact, so `ψ 1 = χ 1`
    on a strip `Icc (γ - κ) γ` with `κ > 0`, and above `γ`, where both
    are the standard leaf `√(64 * r ^ 2 + 1)`; below that strip it may
    differ from `χ 1`. So `Σ'` agrees with `Σ`, the hypersurface of
    `χ 1` at the same `δ`, on `{p | γ ^ 2 ≤ t p}` and a little below,
    and near the corner of `Σ` it passes inside it, at radius below
    `δ`. The statement of issue 14d7 exports only the agreement on
    `{p | γ ^ 2 ≤ t p}`. Relabelling the leaves cannot move the label
    `1` to another leaf: the label `u` of a leaf is fixed by its
    standard part, where the level of the leaves is `64 * t - s = -u`.
    Above a height `t₁ < γ ^ 2` the level `-1` of the final function is
    the graph `s = G t + 1`, the level `-1` of `G t - s`, to which the
    function hands over at `θ < t₁` (item `exists_modelHandle_exterior`);
    it is `Σ'` only for `a = 64`. Issue 14d7 records the
    corner of `Σ` in `ERRATA.md`, with this route, in the pull request
    for `exists_modelHandle_exterior` (issue #9005), the first statement
    of the library that meets it.

- `Surround/ShapeFamily.lean` (issue 14d5): the families of §4.6.
  `isConvexShapeAt_struweShape_two` (Lemma 4.23: for `0 < δ`, `4 ≤ d`,
  the solution on `Ioc δ (2 * δ)` with value `2 * d * δ` at `2 * δ`),
  `exists_convexShapeFamily_sqrt_sub` (the leaves with `ℓ ≤ 0`, below),
  `exists_isConvexShapeAt_struweSwitchLeaf` (the leaves
  `ℓ ∈ Icc 0 (7 * δ)`, below, in `Surround/CutoffLeaf.lean`),
  `exists_convexShapeFamily_sqrt` (Lemma 4.26: for `1 < a` and
  `0 < γ`, the leaves `ℓ ≥ 0` from the cone `√a * r` at `ℓ = 0`, linear,
  `ℓ + d * r`, for `r ≤ ℓ * β` and `√(ℓ ^ 2 + a * r ^ 2)` for
  `ℓ * γ ≤ r`), `exists_convexShapeFamily_struweShape` (the leaves
  `ℓ ≥ ℓ₁`, below), and, in `Surround/SurroundFamily.lean`,
  `exists_convexShapeFamily_surround`
  (Proposition 4.27): for `0 < γ`, every `N : ℝ` (the slope clause
  below) and all small enough `δ ∈ Ioo 0 γ`, a
  family `χ : ℝ → ℝ → ℝ`, `ℓ ∈ Icc (-8 * δ) 1`, continuous in
  `(ℓ, r)` and smooth in `r` on `Ioi δ` for each `ℓ`, with every
  `χ ℓ` continuous and strictly increasing on `Ici δ` and a convex shape
  at every `r > δ`,
  `χ (-8 * δ) r = √(64 * r ^ 2 - 64 * δ ^ 2)`, `χ ℓ r` equal to the
  standard `√(64 * r ^ 2 + ℓ * |ℓ|)` for `γ ≤ r`, and, for some
  `r₀ ∈ Ioo δ γ` with `3 * δ ≤ r₀`, for all `r ≥ r₀` when `ℓ` is near
  `-8 * δ` (as issue 14d7 needs; not for all `r > δ`, since for
  `-8 * δ < ℓ` the standard leaf has a finite slope at `δ`),
  for some `ℓ₃ ∈ Ioo (-8 * δ) 0` both
  `ContDiffOn ℝ ∞ (Function.uncurry χ) U` for some
  `U ∈ 𝓝ˢ (Icc (-8 * δ) ℓ₃ ×ˢ Ioi δ)` and
  `0 < deriv (fun ℓ' ↦ χ ℓ' r) ℓ` for `ℓ ∈ Icc (-8 * δ) ℓ₃` and
  `δ < r` (as issue 14d7 needs),
  `Tendsto (deriv (χ ℓ)) (𝓝[>] δ) atTop`, `χ ℓ ≤ χ 1` on `Ioi δ` and
  `1 < χ 1 δ < 1 + γ`. The book's family is piecewise smooth in `ℓ`,
  smooth in `(ℓ, r)` on each piece, so the statement asks for every
  `r`-derivative `iteratedDeriv k (χ ℓ) r`, `χ` included, to be jointly
  continuous on `Icc (-8 * δ) 1 ×ˢ Ioi δ` (issue 14d6 uses `k ≤ 2`), and
  for smoothness in `ℓ` only on the low leaves, as above.
  - The slope clause (for issue 14d7, whose curves `q u` leave the
    cylinders flat and can cross a leaf, and get `w` above it, only where
    that leaf is flat over `R`, its slope there being
    `1 / deriv (χ ℓ) r`). It has two parts, both uniform in `ℓ`:
    - near the cylinder, `1 / √(log (r / δ)) ≤ deriv (χ ℓ) r` for
      `ℓ ∈ Icc (-8 * δ) 1` and `r ∈ Ioc δ (3 * δ)`; this is the slope of
      every Struwe shape (`deriv_struweShape`), and it also makes the
      vertical tangent uniform in `ℓ`;
    - inside the existential on `r₀` above,
      `2 / 3 ≤ deriv (χ ℓ) r` for `δ < r` and every
      `ℓ ∈ Icc (-8 * δ) 1` with `χ ℓ δ ≤ N * (r₀ + δ)`: the leaves whose
      corner is below that height have slope at most `3 / 2` over `R` at
      every height. Issue 14d7 takes `N = 100`, for its leaves whose
      bend lies below about `6 * R_q`, with `R_q = 8 * (r₀ + 2 * δ)`.

    The second part asks for no bound on the leaves near `F` away from
    the cylinder, where nothing bounds their slope from below (the joins
    of `exists_isConvexShapeAt_eq_struweShape_eq_linear` and of Lemma 4.26
    give none, and the line `ℓ + d * r` has the small slope `d`). Instead
    the base point is taken high: `ℓ₀ ≥ N * (3 + L) * δ ≥ N * (r₀ + δ)`
    with `r₀ = (2 + L) * δ`, and every leaf `ℓ ≥ ℓ₀` has its corner
    above `ℓ₀` (below), so a leaf with `χ ℓ δ ≤ N * (r₀ + δ)` has
    `ℓ < ℓ₀`. The book has no such clause; it is a step of the
    construction of §4.6 (`CieliebakEliashberg2012`). The check, piece by
    piece, with `S = struweShape δ 4 0`, `P t = struweLineShape δ + t`,
    and `min_deriv_le_deriv_smoothedMax` for every smoothed maximum: its
    slope lies between those of its two arguments, whatever the width.
    - `sqrtSubLeaf` and `sqrtAddLeaf` (`ℓ ∈ Icc (-8 * δ) (15 * δ / 2)`):
      on `Ioc δ (2 * δ)` the slope is `8 * r / √(r ^ 2 - δ ^ 2)`, which
      is above `1 / √(log (r / δ))` by
      `deriv_struweShape_le_sqrt_two_mul_div`; on `Ici (2 * δ)` it is at
      least `7`, by the bounds of `eventually_isConvexShapeAt_sqrtAddLeaf`.
      Public bounds: `seven_le_deriv_cutoffLeaf` (for `IsCutoffScale L`,
      `0 < δ`, `b` and `c` as in `isConvexShapeAt_cutoffLeaf`, `δ < r`),
      beside `deriv_cutoffLeaf_le`, with the lower bound of the cutoff
      estimate next to `deriv_le_of_cutoff_bounds`;
      `seven_le_deriv_sqrtAddLeaf` and, in `Surround/ShapeFamily.lean`,
      `seven_le_deriv_sqrtSubLeaf`. Since `1 / √(log (r / δ)) < 7` for
      `r ≥ 2 * δ` (`log 2 > 1 / 49`), these leaves meet both parts.
    - `struweSwitchLeaf` (`ℓ ∈ Icc 0 (7 * δ)`): for `ℓ ≤ 6 * δ` it is
      `sqrtAddLeaf`. For `ℓ > 6 * δ` it is `sqrtAddLeaf` on
      `Ici (2 * δ)` (`struweSwitchLeaf_of_two_mul_le`), and on
      `Ioc δ (2 * δ)` a smoothed maximum of `A = sqrtAddLeaf L δ ℓ` and
      `T = struweShape δ 1 _`, whose slope is at least
      `min (deriv A r) (deriv T r) = deriv T r = 1 / √(log (r / δ))`,
      which is at least `1` there as `log 2 < 1`. So the width `g / 200`,
      which tends to `0` as `ℓ` tends to `6 * δ`, does not matter, nor do
      the corner data, which change at `ℓ = 6 * δ`. Public bounds, in
      `Surround/CutoffLeaf.lean`:
      `one_div_sqrt_log_le_deriv_struweSwitchLeaf` (on `Ioi δ`)
      and `one_le_deriv_struweSwitchLeaf` (on `Ioi δ`).
    - `struweLineShape`: its slope is `deriv S r` on `Ioo δ (7 * δ / 2)`
      (`deriv_struweLineShape_of_lt`), `2` on `Ici (9 * δ / 2)`, and
      between `deriv S r` and `2` in between; `deriv S r` is at least
      `1 / √(log (9 / 2)) ≥ 2 / 3` on `Ioc δ (9 * δ / 2)`, as
      `log (9 / 2) ≤ 9 / 4` (`Real.quadratic_le_exp_of_nonneg`). Public
      bound, in `Surround/BridgeLeaf/StruweLineShape.lean`:
      `two_div_three_le_deriv_struweLineShape` (on `Ioi δ`).
    - The first bridge stage, `ℓ ∈ Icc (7 * δ) (15 * δ / 2)`: a smoothed
      maximum of `sqrtAddLeaf L δ ℓ` and `P t`, so its slope is at least
      `min 7 (2 / 3)` on `Ioi δ`, and at least the slope of `P t`, which
      is `1 / √(log (r / δ))`, on `Ioc δ (3 * δ)`.
    - The second stage, `ℓ ∈ Icc (15 * δ / 2) ℓ₀`: with
      `t₁ = bridgeHeight L δ ℓ₀ ≥ 6 * ℓ₀ + 24 * δ`
      (`add_le_bridgeHeight`) and `P t₁ ≥ 2 * r - 8 * δ + t₁`, the
      standard leaf is within the width `η ≤ δ / 200` of `P t₁` or above
      it only where `8 * r + ℓ ≥ 2 * r + 6 * ℓ₀ + 15 * δ`, so where
      `r ≥ 5 * ℓ / 6`; there its slope `64 * r / √(64 * r ^ 2 + ℓ ^ 2)`
      is at least `7`. Elsewhere the leaf is `P t₁` near `r`
      (`bridgeLeaf_eq_right`). So the slope is at least `2 / 3` on
      `Ioi δ`, and on `Ioc δ (3 * δ)`, below `5 * ℓ / 6`, it is the slope
      of `P t₁`.
    - The last stage, `ℓ ∈ Icc ℓ₀ ℓ₁`, and `F`, `ℓ ∈ Icc ℓ₁ 1`: on
      `Ioo δ (7 * δ / 2)` each leaf is `S` plus a constant (for the last
      stage, `F ℓ` plus `smoothedMax η₁ 0 (t - c₀)`, by `struweShape_add`
      and `smoothedMax_add_add_right`, as in the proof of
      `isConvexShapeAt_bridgeLeaf_of_eq_struweShape`; for `F`, its clause
      on `Icc δ (9 * δ / 2)`), so its slope is `1 / √(log (r / δ))` there.
      Their corners are high: `χ ℓ δ ≥ F ℓ δ > ℓ`, the smoothed maximum
      being above its arguments; and the leaf `ℓ₀`, the last of the
      second stage, has
      `χ ℓ₀ δ ≥ S δ + t₁ ≥ 6 * ℓ₀ + 18 * δ` (`S δ ≥ -6 * δ`).
      So `ℓ₀ < χ ℓ δ` for every `ℓ ∈ Icc ℓ₀ 1`.

    Public bounds, in `Surround/BridgeLeaf/Family.lean`:
    `one_div_sqrt_log_le_deriv_bridgeFamily` (`ℓ ∈ Icc (7 * δ) ℓ₁`,
    `r ∈ Ioc δ (3 * δ)`), `two_div_three_le_deriv_bridgeFamily`
    (`ℓ ∈ Icc (7 * δ) ℓ₀`, `δ < r`) and `lt_bridgeFamily_self`
    (`ℓ₀ < bridgeFamily L δ ℓ₀ M F ℓ δ` for `ℓ ∈ Icc ℓ₀ ℓ₁`); in
    `Surround/SurroundFamily.lean`, the same three for `surroundFamily`,
    from which the clause follows. A form over `R` is left to issue
    14d7, which inverts the leaves anyway: these bounds are about
    `deriv (χ ℓ)`, which every piece above gives directly.
    Building issue, after the pieces are on main: these public bounds,
    the raised base point, and the clause in
    `exists_convexShapeFamily_surround` (about 300 lines).
  - `isConvexShapeAt_sqrt_sub` (in `Surround/SpecialShape.lean`, next to
    `isConvexShapeAt_sqrt`): for `1 < a`, `0 < r` and `c < a * r ^ 2`,
    `r ↦ √(a * r ^ 2 - c)` is a convex shape at `r`. With
    `χ ^ 2 = a * r ^ 2 - c` one has `χ' = a * r / χ` and
    `χ'' = -a * c / χ ^ 3`, so the first inequality of
    `isConvexShapeAt_iff` is `1 < a` and the second is
    `(a - 1) * c < (a ^ 3 - a) * r ^ 2`. Its case `c = -ℓ ^ 2` is
    `isConvexShapeAt_sqrt`; its case `a = 64`, `c = 64 * δ ^ 2` is the
    bottom leaf at every `r > δ`.
  - `exists_convexShapeFamily_sqrt_sub`, the leaves `ℓ ∈ Icc (-8 * δ) 0`
    of `exists_convexShapeFamily_surround`. The design does not follow the
    book's bending of linear shapes (Lemma 4.25) here: these leaves have
    an explicit formula. Statement: there is `K > 2` such that for every
    `δ > 0` there is `χ : ℝ → ℝ → ℝ` with
    - `ContDiffOn ℝ ∞ (Function.uncurry χ) U` for some
      `U ∈ 𝓝ˢ (Icc (-8 * δ) 0 ×ˢ Ioi δ)`;
    - `IsConvexShapeAt (χ ℓ) r` for `ℓ ∈ Icc (-8 * δ) 0` and `δ < r`;
    - `χ (-8 * δ) r = √(64 * r ^ 2 - 64 * δ ^ 2)` for every `r`;
    - `χ ℓ r = (ℓ + 8 * δ) / 64 + √(64 * r ^ 2 - 64 * δ ^ 2)` for
      `ℓ ∈ Icc (-8 * δ) 0` and `r ∈ Icc δ (2 * δ)`, and
      `Tendsto (deriv (χ ℓ)) (𝓝[>] δ) atTop`;
    - `χ ℓ r = √(64 * r ^ 2 + ℓ * |ℓ|)` for `ℓ ∈ Icc (-8 * δ) 0` and
      `K * δ ≤ r`;
    - `StrictMonoOn (fun ℓ ↦ χ ℓ r) (Icc (-8 * δ) 0)` for `δ < r`.

    Near the cylinder the leaves are the bottom leaf raised by
    `(ℓ + 8 * δ) / 64`, so their heights `χ ℓ δ` rise strictly from `0`,
    as issue 14d7 expects of the leaves of small height. The proof takes
    `h = TauCeti.linearCutoff (.id ℝ ℝ) (L * δ)⁻¹ (2 * δ)`, so
    `h r = Real.smoothTransition ((r - 2 * δ) / (L * δ))`, and
    `χ ℓ r = (ℓ + 8 * δ) / 64 * (1 - h r) +
    √(64 * (r ^ 2 - δ ^ 2) + (64 * δ ^ 2 - ℓ ^ 2) * h r)`, with `K = 2 + L`
    and `L ≥ 1` large. The radicand is positive on
    `Ioo (-16 * δ) (16 * δ) ×ˢ Ioi δ`, which serves as `U`. For
    `r < 2 * δ` the leaf is, near `r`, the bottom leaf plus a constant
    `≥ 0` (`isConvexShapeAt_sqrt_sub`, `IsConvexShapeAt.add_const`). For
    `2 * δ ≤ r` write `F` for the radicand and `A` for a bound of the
    first two derivatives of `smoothTransition` (continuous, and zero
    outside `Icc 0 1`); with `L ≥ 64 * A` what `h` adds is small:
    `F'' ≥ 127`, `128 * r ≤ F' ≤ 128 * r + δ` and
    `4 * √3 * r ≤ √F ≤ 8 * r`, so `χ' ≥ 8 - 1 / 512` and
    `χ'' ≥ -F' ^ 2 / (4 * √F ^ 3) - 1 / (100 * r) > -13 / r`, against
    `χ' ^ 3 / r > 500 / r` and `1 / χ < 1 / (6 * r)`. These bounds do
    not depend on `δ`, nor does `L`; alternatively, prove the case
    `δ = 1` and pass to `δ` by `IsConvexShapeAt.rescale`, the leaf `ℓ`
    for `δ` being `r ↦ δ * χ₁ (ℓ / δ) (r / δ)`. Monotonicity in `ℓ`: both
    terms are nondecreasing on `ℓ ≤ 0`, the first strictly where
    `h r < 1` and the second strictly where `0 < h r`.

    `exists_convexShapeFamily_surround` does not apply it but takes its
    leaves `sqrtSubLeaf L δ ℓ`, through the lemmas that prove it, for one
    `L` that also serves `exists_isConvexShapeAt_struweSwitchLeaf` below:
    the leaf `0` of both pieces must be `sqrtSubLeaf L δ 0` for the same
    `L`, which the `χ` of the statement does not say. With `K = 2 + L`,
    `δ < γ / K` and `r₀ = K * δ`, its part `ℓ ∈ Icc (-8 * δ) 0` gives the
    bottom leaf; the clause near `-8 * δ`, since every leaf with `ℓ ≤ 0`
    is standard on `Ici r₀` and `Icc (-8 * δ) 0 ∈ 𝓝[≥] (-8 * δ)`; the
    standard leaves for `γ ≤ r`; convexity and the vertical tangent;
    `χ ℓ` increasing in `r` (`strictMonoOn_Ici_of_isConvexShapeAt`, the
    formula giving continuity at `δ`); and the joint continuity of `χ`,
    `∂χ/∂r` and `∂²χ/∂r²` on `Icc (-8 * δ) 0 ×ˢ Ioi δ`, from the
    smoothness on `U` through Tau Ceti's
    `ContDiffAt.iteratedFDeriv_prod_right`
    (`Analysis/Calculus/IteratedFDeriv/Prod.lean`). Monotonicity in `ℓ`
    reduces `χ ℓ ≤ χ 1` to `χ 0 ≤ χ 1`. The leaves `ℓ ∈ Icc 0 1` start
    at this `χ 0`, which has height `δ / 8` at `δ` and is `8 * r` on
    `Ici r₀`: their family equals `χ 0` at `ℓ = 0`, so that the joint
    continuity holds on the union of the two closed pieces. The leaves
    `ℓ ∈ Icc 0 (7 * δ)` are `struweSwitchLeaf L δ ℓ` below, those in
    `Icc ℓ₁ 1` come from `exists_convexShapeFamily_struweShape` below,
    and those in `Icc (7 * δ) ℓ₁`, which join the leaf `7 * δ` to the
    leaf `ℓ₁`, are the bridge leaves below (`Surround/BridgeLeaf/`).
  - The leaves `ℓ ∈ Icc 0 (7 * δ)`, in `Surround/CutoffLeaf.lean`, which
    `Surround/ShapeFamily.lean` imports (they would take that file past
    the limit of 1500 lines). First the leaf `0` is raised near the
    cylinder while its far part becomes standard; from `ℓ = 6 * δ` on, a
    Struwe shape with value above the raised leaf at `δ` takes over near
    the cylinder, through a smoothed maximum whose width is proportional
    to the gap of the two values at `δ`.
    - `sqrtAddLeaf L δ ℓ r`, with the cutoff
      `h = TauCeti.linearCutoff (.id ℝ ℝ) (L * δ)⁻¹ (2 * δ)`, so
      `h r = Real.smoothTransition ((r - 2 * δ) / (L * δ))`, of
      `sqrtSubLeaf`: `(δ / 8 + ℓ) * (1 - h r) +
      √(64 * (r ^ 2 - δ ^ 2) + (64 * δ ^ 2 + ℓ ^ 2) * h r)`. API, as for
      `sqrtSubLeaf`: `sqrtAddLeaf_def`,
      `sqrtAddLeaf_eq_mul_sqrtAddLeaf_one`, `sqrtAddLeaf_of_le`
      (`√(64 * r ^ 2 - 64 * δ ^ 2) + (δ / 8 + ℓ)` for `r ≤ 2 * δ`, with
      `0 ≤ L`, `0 ≤ δ`), `sqrtAddLeaf_of_ge` (`√(64 * r ^ 2 + ℓ ^ 2)` for
      `(2 + L) * δ ≤ r`, with `0 < L`, `0 < δ`),
      `contDiffOn_uncurry_sqrtAddLeaf` (smooth on `univ ×ˢ Ioi δ` for
      `0 ≤ δ`, the radicand being at least `64 * (r ^ 2 - δ ^ 2)`),
      `tendsto_deriv_sqrtAddLeaf`, `strictMonoOn_sqrtAddLeaf` (in `ℓ` on
      `Ici 0` at each `r > δ`: the first term is strictly increasing
      where `h r < 1`, the second where `0 < h r`), and, in
      `Surround/ShapeFamily.lean`,
      `sqrtAddLeaf_zero : sqrtAddLeaf L δ 0 = sqrtSubLeaf L δ 0`.
      Both leaves are `cutoffLeaf L δ b c r =
      b * (1 - h r) + √(64 * (r ^ 2 - δ ^ 2) + c * h r)` (in
      `Surround/CutoffLeaf.lean`): `sqrtAddLeaf` with `b = δ / 8 + ℓ`,
      `c = 64 * δ ^ 2 + ℓ ^ 2`, and `sqrtSubLeaf` with
      `b = (ℓ + 8 * δ) / 64`, `c = 64 * δ ^ 2 - ℓ ^ 2`. Their rescaling,
      `_of_le`, `_of_ge`, `tendsto_deriv_`, convexity, smoothness in
      `(ℓ, r)` and strict monotonicity in `ℓ`, and the slope bound of
      `sqrtAddLeaf`, follow from those of `cutoffLeaf`.
    - `eventually_isConvexShapeAt_sqrtAddLeaf`: for all large enough `L`
      (`∀ᶠ L in atTop`), `δ > 0`, `ℓ ∈ Icc 0 (15 * δ / 2)` and `r > δ`,
      `IsConvexShapeAt (sqrtAddLeaf L δ ℓ) r` (the range above `7 * δ`
      serves the bridge leaves below). For `δ = 1` both
      families are `b * (1 - H) + S` with `S ^ 2 = 64 * r ^ 2 - 64 + c * H`:
      `b = (ℓ + 8) / 64 ≤ 1 / 8` and `c = 64 - ℓ ^ 2 ≤ 64` for
      `sqrtSubLeaf`, `b = 1 / 8 + ℓ ≤ 61 / 8` and `c = 64 + ℓ ^ 2 ≤ 121`
      here. So the private steps of `eventually_isConvexShapeAt_sqrtSubLeaf`
      move to `CutoffLeaf.lean` and become public, for both:
      `isConvexShapeAt_of_bounds`, as `isConvexShapeAt_of_cutoff_bounds`,
      with `0 ≤ b ≤ 8`, `0 ≤ c ≤ 128`, `|p| ≤ 1 / 1024` and
      `|r * q| ≤ 1 / 1024` in place of `1 / 8`, `64` and `1 / 64`;
      `abs_deriv_cutoff_le`, as `Real.smoothTransition.abs_deriv_sub_div_le`
      in `SmoothTransition/Deriv.lean`, for the cutoff
      `x ↦ smoothTransition ((x - a) / L)` with any real `a` and
      `A + |a| * B + M ≤ ε * L`, bounding both quantities by `ε` (here
      `a = 2`, `ε = 1 / 1024`); and the
      first two derivatives of
      `x ↦ b * (1 - H x) + √(64 * x ^ 2 - 64 + c * H x)`, `0 ≤ c`, in
      place of `deriv_sqrtSubLeaf_one` and
      `iteratedDeriv_two_sqrtSubLeaf_one`.
      `eventually_isConvexShapeAt_sqrtSubLeaf` holds for all large enough
      `L`. For `2 ≤ r` the bounds become `6 * r ≤ S ≤ 9 * r`,
      `|c * p| ≤ 1 / 8` and `|b * p| ≤ 1 / 128`, so the slope is still at
      least `7`, and the second derivative is at least
      `-(20 + 1 / 128) / r`, against `343 / r` and `1 / χ ≤ 1 / (6 * r)`.
      For `r < 2` the leaf is near `r` the shape of
      `isConvexShapeAt_sqrt_sub` plus `b ≥ 0`.
    - `struweSwitchLeaf L δ ℓ r`: with `A = sqrtAddLeaf L δ ℓ` and
      `T = struweShape δ 1 (2 * ℓ - 47 * δ / 8)` (Struwe's shape with
      that value at `δ`), it is `A r` if `ℓ ≤ 6 * δ`, and
      `smoothedMax ((ℓ - 6 * δ) / 200) (A r) (T r)` otherwise. The gap
      `T δ - A δ` is `g = ℓ - 6 * δ`, and the width is `g / 200`. A
      fixed width fails, since for small `g` the crossing of `A` and `T`
      lies near `δ`, where both slopes are unbounded. API:
      `struweSwitchLeaf_def`, `struweSwitchLeaf_of_le` (`= A` for
      `ℓ ≤ 6 * δ`) and `struweSwitchLeaf_eq_mul_struweSwitchLeaf_one`.
    - `exists_isConvexShapeAt_struweSwitchLeaf`: there is `L₀ ≥ 1` such
      that for `L ≥ L₀` and `δ > 0`, with `χ = struweSwitchLeaf L δ`:
      - `ContDiffAt ℝ ∞ (Function.uncurry χ) q` for
        `q ∈ Icc 0 (7 * δ) ×ˢ Ioi δ`;
      - `IsConvexShapeAt (χ ℓ) r` for `ℓ ∈ Icc 0 (7 * δ)` and `δ < r`;
      - `ContinuousOn (χ ℓ) (Ici δ)` and
        `Tendsto (deriv (χ ℓ)) (𝓝[>] δ) atTop` for `ℓ ∈ Icc 0 (7 * δ)`;
      - `χ 0 = sqrtAddLeaf L δ 0`, which is `sqrtSubLeaf L δ 0` by
        `sqrtAddLeaf_zero`;
      - `χ ℓ r = sqrtAddLeaf L δ ℓ r` for `ℓ ∈ Icc 0 (7 * δ)` and
        `2 * δ ≤ r`, so `χ ℓ r = √(64 * r ^ 2 + ℓ ^ 2)` for
        `(2 + L) * δ ≤ r`;
      - `StrictMonoOn (fun ℓ ↦ χ ℓ r) (Icc 0 (7 * δ))` for `δ < r`;
      - `χ (7 * δ) r = struweShape δ 1 (65 * δ / 8) r` for
        `r ∈ Ioc δ (257 * δ / 256)`.

      So `ℓₐ = 7 * δ`, and the leaf `ℓₐ` is, by definition,
      `smoothedMax (δ / 200) (sqrtAddLeaf L δ (7 * δ) r)
      (struweShape δ 1 (65 * δ / 8) r)`: Struwe's shape near the
      cylinder and `sqrtAddLeaf L δ (7 * δ)` from `2 * δ` on.

      Proof, for `δ = 1` (then `IsConvexShapeAt.rescale`), with
      `ℓ ∈ Icc 0 7`, `g = ℓ - 6` and `w = √(r ^ 2 - 1)`. Two bounds
      carry it. For `1 < r ≤ 2`, `A r = 1 / 8 + ℓ + 8 * w`, and
      `0 ≤ T r - T 1 ≤ √2 * w`, since `log u ≥ (u ^ 2 - 1) / (2 * u ^ 2)`
      bounds the integrand by `√2 * u / √(u ^ 2 - 1)`; so
      `-g + (8 - √2) * w ≤ A r - T r ≤ -g + 8 * w`. For `2 ≤ r`,
      `A r - T r ≥ 2`: `A r ≥ √(64 * r ^ 2 - 64) ≥ 8 * r - 3`,
      `T 2 ≤ T 1 + √6 ≤ 11`, and the slope of `T` is at most
      `1 / √(log 2) < 5 / 4` on `Ici 2`.
      - Convexity, for `ℓ > 6` (for `ℓ ≤ 6` it is
        `eventually_isConvexShapeAt_sqrtAddLeaf`), with `η = g / 200`. Where
        `A - T > η` the leaf is `A` near `r` (`smoothedMax_eq_left`);
        where `A - T < -η` it is `T` (`smoothedMax_eq_right`), and by the
        bounds this happens only in `Ioc 1 2`, where `T` is a convex
        shape by `isConvexShapeAt_struweShape_of_le_of_mem_Ioc` (with
        `K = 1`, `m = 6`, `R = 2`, as `T 1 = 2 * ℓ - 47 / 8 ≥ 6` and
        `log 2 < 1`). Where `|A r - T r| ≤ η`, again in `Ioc 1 2`, the
        upper bound gives `w ≥ 199 * g / 1600`, while
        `deriv A r = 8 * r / w ≤ 16 / w` and
        `deriv T r = 1 / √(log r) ≤ 2 * √2 / w`; so
        `η * (deriv A r + deriv T r) ≤ 152 / 199 < 2 * r`, and
        `isConvexShapeAt_smoothedMax` applies to `A` and `T`, which are
        `C²` at `r > 1`; it asks for `ContDiffAt ℝ 2` only at the point.
      - The far part: `A - T ≥ 2 > η` on `Ici 2`, so `χ ℓ = A` there.
      - The germ: for `ℓ = 7` and `r ≤ 257 / 256`, `w ≤ 1 / 11`, so
        `A r - T r ≤ -3 / 11 < -1 / 200` and `χ 7 r = T r`.
      - The vertical tangent: for `ℓ ≤ 6` that of `A`; for `ℓ > 6` the
        leaf is `T` on some `Ioo 1 (1 + ε)`, as `A - T` tends to `-g`
        at `1`, and `tendsto_deriv_struweShape`. Continuity on `Ici 1`:
        the formula of `A` and `continuousOn_struweShape`.
      - Smoothness: near `(ℓ, r)` with `ℓ < 6` the family is `A`
        (`contDiffOn_uncurry_sqrtAddLeaf`); for `ℓ > 6` it is
        `η * smoothedMax 1 (A r / η) (T r / η)`
        (`smoothedMax_eq_mul_smoothedMax_one`, `contDiff_smoothedMax`),
        and `T r = 2 * ℓ - 47 / 8 + struweShape 1 1 0 r`
        (`struweShape_def`) is smooth in `(ℓ, r)` on `univ ×ˢ Ioi 1`
        (`contDiffOn_struweShape`); near `(6, r)`, `A - T - (ℓ - 6) / 200`
        is continuous and, by the lower bounds, positive at `(6, r)`, so
        the family is `A` on both sides of `ℓ = 6`.
      - Monotonicity in `ℓ`: `A` (`strictMonoOn_sqrtAddLeaf`) and `T`
        are strictly increasing in `ℓ`. For `ℓ ≤ 6 < ℓ'` use
        `le_smoothedMax_left`. For `6 < ℓ < ℓ'` the width grows
        (`monotoneOn_smoothedMax_width`) and both arguments grow by at
        least some `m > 0`, so `smoothedMax_add_add_right` and
        `smoothedMax_le_smoothedMax` give a strict increase.

      Lemma 4.23 (`isConvexShapeAt_struweShape_two`) is not used here.
    - What this needs elsewhere: in
      `Analysis/SpecialFunctions/SmoothedMax/`,
      `smoothedAbs_eq_mul_smoothedAbs_one`
      (`smoothedAbs δ t = δ * smoothedAbs 1 (t / δ)` for `δ ≠ 0`: both
      sides have derivative `smoothedSign δ t`, as
      `smoothedSign δ s = smoothedSign 1 (s / δ)`, and agree at `δ`),
      `smoothedMax_eq_mul_smoothedMax_one`,
      `smoothedMax_add_add_right`
      (`smoothedMax δ (a + c) (b + c) = smoothedMax δ a b + c`),
      `monotoneOn_smoothedAbs_width`
      (`MonotoneOn (fun δ ↦ smoothedAbs δ t) (Ioi 0)`: by the rescaling,
      the derivative in `δ` is `f s - s * deriv f s` at `s = t / δ`, with
      `f = smoothedAbs 1`, which vanishes for `1 ≤ |s|` and decreases in
      `|s|` since `f` is convex) and `monotoneOn_smoothedMax_width`; in
      `Surround/SpecialShape.lean`, `struweShape_eq_mul_struweShape_one`
      (`struweShape δ K c = fun r ↦ δ * struweShape 1 K (c / δ) (r / δ)`
      for `δ ≠ 0`, by the substitution `u = δ * v`).

    `exists_convexShapeFamily_surround` takes these leaves as its part
    `ℓ ∈ Icc 0 (7 * δ)`, with one `L` for which
    `eventually_isConvexShapeAt_sqrtSubLeaf` holds and at least the `L₀` of
    `exists_isConvexShapeAt_struweSwitchLeaf`. They are standard from
    `r₀ = (2 + L) * δ` on, and they meet `sqrtSubLeaf L δ` at `ℓ = 0`,
    so the joint continuity of `χ`, `∂χ/∂r` and `∂²χ/∂r²` on
    `Icc (-8 * δ) (7 * δ) ×ˢ Ioi δ` follows from
    `ContDiffAt.continuousAt_iteratedDeriv_prod_right` on each of the
    two closed pieces.

    Building issues, in this order: (1) in `Surround/CutoffLeaf.lean`,
    the shared estimate, `sqrtAddLeaf` with its API and
    `eventually_isConvexShapeAt_sqrtAddLeaf`, with the proof of
    `eventually_isConvexShapeAt_sqrtSubLeaf` rewritten through the estimate
    (about 300 lines); (2) the rescalings and the monotonicity in the
    width above, in `SmoothedMax/` and `SpecialShape.lean` (about
    150 lines), independent of (1); (3) in `Surround/CutoffLeaf.lean`,
    `struweSwitchLeaf` and `exists_isConvexShapeAt_struweSwitchLeaf`
    (about 350 lines), after (1) and (2).
  - `exists_isConvexShapeAt_eq_struweShape_eq_linear` (in
    `Surround/SpecialShape.lean`, next to `exists_convexShape_surround`):
    a Struwe shape joined to the line of slope `d` where they cross, the
    step of `exists_convexShape_surround` that the leaves `ℓ ≥ ℓ₁` repeat.
    For `0 < d`, `0 < δ`, `exp (4 / d ^ 2) ≤ K`, `4 < K` and an `ℓ` with
    `2 * K * δ * √(log (2 * K)) ≤ ℓ`,
    `4 * K * δ * √(log (2 * K)) ^ 3 ≤ ℓ` and `2 * K * δ < ℓ * d ^ 3`,
    there is `G : ℝ → ℝ` with `ContDiffOn ℝ ∞ G (Ioi δ)`,
    `IsConvexShapeAt G r` for `r ∈ Ioc δ (2 * K * δ)`,
    `G r = struweShape δ K (ℓ + d * K * δ) r` for `r ≤ 3 * K * δ / 4`,
    and `G r = ℓ + d * r` for `3 * K * δ / 2 ≤ r`. Proof: with
    `S = struweShape δ K (ℓ + d * K * δ)`, `sub_le_struweShape` gives
    `ℓ + d * δ ≤ S δ`, so `S` is a convex shape on
    `Ioc δ (2 * K * δ)` by `isConvexShapeAt_struweShape_of_le_of_mem_Ioc`
    (with `m = ℓ`; the two bounds are the first two hypotheses on `ℓ`),
    and it crosses `ℓ + d * r` only at `K * δ` (`linear_lt_struweShape`,
    `struweShape_lt_linear`). The line is a convex shape on
    `Icc (K * δ / 2) (2 * K * δ)` by `isConvexShapeAt_linear` (the third
    hypothesis). Tau Ceti's
    `ContDiffOn.exists_contDiff_eventuallyEq_on_isCompact` gives a smooth
    function on `ℝ` that is `S` near `Icc (K * δ / 4) (2 * K * δ)`, which
    lies in `Ioi δ` since `4 < K`, and `exists_isConvexShapeAt_eqOn_Iic_Ici` on
    `Icc (K * δ / 2) (2 * K * δ)` with `u = 3 * K * δ / 4` and
    `v = 3 * K * δ / 2` joins the two; `G` is `S` left of `K * δ / 2`
    and that join from there on. So no version of the smoothed maximum
    for shapes that are `C²` only near `Icc r₁ r₂` is needed.
    `exists_convexShape_surround` is this lemma with `ℓ = 1`, followed by
    the shape `ψ` of Lemma 4.19 from `2 * K * δ` on (where `ψ` is still
    `1 + d * r` once `2 * K * δ < β`); its proof is rewritten through it.
  - `exists_convexShapeFamily_struweShape`, the leaves `ℓ ≥ ℓ₁` of
    `exists_convexShapeFamily_surround`: Struwe shapes near the cylinder
    on the members of the square-root family, the construction of
    `exists_convexShape_surround` made uniform in `ℓ`. It takes the
    family `φ` of `exists_convexShapeFamily_sqrt` as hypotheses, so that
    the leaves `ℓ ∈ Icc (7 * δ) ℓ₁` can use the same `φ`: let `0 < d`,
    `exp (4 / d ^ 2) ≤ K`, `4 < K`, `0 < β`, and `φ : ℝ → ℝ → ℝ` with
    `ContDiffAt ℝ ∞ (Function.uncurry φ) q` for
    `q ∈ Ici 0 ×ˢ Ioi 0`, `IsConvexShapeAt (φ ℓ) r` for `0 ≤ ℓ` and
    `0 < r`, `φ ℓ r < φ ℓ' r` for `0 ≤ ℓ < ℓ'` and `0 < r`, and
    `φ ℓ r = ℓ + d * r` for `0 < ℓ` and `r ≤ ℓ * β`, in the form of the
    clauses of `exists_convexShapeFamily_sqrt`. Then there is `C > 0`
    such that for all `δ > 0` and `ℓ₁` with `C * δ ≤ ℓ₁` there is
    `F : ℝ → ℝ → ℝ` with
    - `ContDiffAt ℝ ∞ (Function.uncurry F) q` for
      `q ∈ Ici ℓ₁ ×ˢ Ioi δ`;
    - `IsConvexShapeAt (F ℓ) r` for `ℓ₁ ≤ ℓ` and `δ < r`;
    - `StrictMonoOn (fun ℓ ↦ F ℓ r) (Ici ℓ₁)` for `δ < r`;
    - `F ℓ r = ℓ + struweShape δ K (d * K * δ) r` for every `ℓ` and
      `r ≤ 3 * K * δ / 4`, and `Tendsto (deriv (F ℓ)) (𝓝[>] δ) atTop`
      for every `ℓ`;
    - `F ℓ r = F ℓ₁ r + (ℓ - ℓ₁)` for every `ℓ` and `r < 2 * K * δ`;
    - `F ℓ r = φ ℓ r` for `ℓ₁ ≤ ℓ` and `3 * K * δ / 2 ≤ r`.

    So the leaf `ℓ₁` is `ℓ₁ + S₀` on `Icc δ (3 * K * δ / 4)`, with
    `S₀ = struweShape δ K (d * K * δ)`, the member `φ ℓ₁` from
    `3 * K * δ / 2` on, and the join of the previous lemma in between;
    every other leaf is it raised by `ℓ - ℓ₁` below `2 * K * δ`. Proof:
    take any `C` with `2 * K * √(log (2 * K)) ≤ C`,
    `4 * K * √(log (2 * K)) ^ 3 ≤ C`, `2 * K < C * d ^ 3` and
    `2 * K < C * β`, so that `C * δ ≤ ℓ₁` gives the hypotheses of the
    previous lemma for `ℓ₁` and `2 * K * δ < ℓ₁ * β`. With its `G` for
    `ℓ₁`, put `F ℓ r = G r + (ℓ - ℓ₁)` for `r < 2 * K * δ` and
    `F ℓ r = φ ℓ r` otherwise. Since
    `struweShape δ K (ℓ₁ + c) r = ℓ₁ + struweShape δ K c r`
    (`struweShape_def`), the formula near the cylinder holds, and the
    vertical tangent is `tendsto_deriv_struweShape`. For `ℓ'` near some
    `ℓ ≥ ℓ₁` and `r ∈ Ioo (3 * K * δ / 2) (ℓ' * β)` both pieces are
    `ℓ' + d * r`, so `F` is near each point the smooth `G r + (ℓ - ℓ₁)`
    or `φ`: this gives the smoothness, and with
    `IsConvexShapeAt.add_const` (for `ℓ - ℓ₁ ≥ 0`) and
    `IsConvexShapeAt.congr_of_eventuallyEq` the convexity. Monotonicity
    in `ℓ` holds piece by piece, as each piece is used for a fixed `r`.

    `exists_convexShapeFamily_surround` applies
    `exists_convexShapeFamily_sqrt` with `a = 64` and
    `γ' = min γ (1 / 16)` (a member standard for `ℓ * γ' ≤ r` is standard
    for `ℓ * γ ≤ r`), and this lemma with `K = exp (4 / d ^ 2)` (`4 < K`
    as `d < 1`) at the base point `ℓ₀ = C' * δ` in place of its `ℓ₁`,
    where `C' = max C (max 24 (3 * K / (2 * γ')))`, raised to at least
    `N * (3 + L)` for the slope clause above (every conclusion holds for
    each larger `C'`, as only lower bounds on it are used; so the lemma
    that gives `F`, `exists_convexShapeFamily_struweShape_sqrt`, states
    them for every `C'` above its constant), for `δ` with
    `2 * C' * δ ≤ 1`, `3 * K * δ / 2 ≤ γ` and the conditions of the other
    pieces. It fixes `ℓ₁ = 2 * ℓ₀ ∈ Icc (C * δ) 1`; the `F ℓ` with
    `ℓ ∈ Icc ℓ₀ ℓ₁` serve the last bridge leaves below. Its leaves
    `ℓ ∈ Icc ℓ₁ 1` are the `F ℓ`. They
    are standard for `γ ≤ r`, as `F ℓ = φ ℓ` there and `ℓ * γ' ≤ γ`; the
    joint continuity of `F`, `∂F/∂r` and `∂²F/∂r²` on
    `Icc ℓ₁ 1 ×ˢ Ioi δ` is `ContDiffAt.continuousAt_iteratedDeriv_prod_right`
    applied to the smoothness; `F ℓ` is continuous on `Ici δ` by the
    formula and `continuousOn_struweShape`, so increasing in `r` by
    `strictMonoOn_Ici_of_isConvexShapeAt`; `F ℓ ≤ F 1` is the
    monotonicity in `ℓ`; and the top leaf has height
    `F 1 δ = 1 + S₀ δ`, with `d * δ ≤ S₀ δ` (`sub_le_struweShape`) and
    `S₀ δ < S₀ (K * δ) = d * K * δ < γ` (`strictMonoOn_struweShape`), so
    `1 < F 1 δ < 1 + γ`.

    Building issues, in this order: (1) in `Surround/SpecialShape.lean`,
    `exists_isConvexShapeAt_eq_struweShape_eq_linear`, with the proof of
    `exists_convexShape_surround` rewritten through it (about 150
    lines); (2) in `Surround/ShapeFamily.lean`,
    `exists_convexShapeFamily_struweShape` (about 200 lines).

  - The bridge leaves `ℓ ∈ Icc (7 * δ) ℓ₁`, in `Surround/BridgeLeaf/`,
    which `Surround/ShapeFamily.lean` imports; it imports
    `Surround/CutoffLeaf.lean` and takes the family `F` of
    `exists_convexShapeFamily_struweShape` as hypotheses. A Struwe shape
    can only cross a slope-8 shape at radii below about `12 * δ` (at a
    crossing `r` its value is near `8 * r`, and
    `isConvexShapeAt_struweShape_of_lt` needs it above
    `2 * r * √(log (r / δ)) ^ 3`), while the cutoff region of
    `sqrtAddLeaf` reaches `(2 + L) * δ` and the slope `d` of the leaf
    `ℓ₁` is small. So the bridge raises one fixed shape `P`, Struwe's
    near the cylinder and the line of slope `2` from `9 * δ / 2` on,
    over the far parts: a line `c + 2 * r` meets a slope-8 shape near
    `r = c / 6`, and is a convex shape for `r < 8 * c`. Then the far
    part changes from `sqrtAddLeaf` to the standard leaf to `F ℓ` where
    `P` hides it, and `P` sinks below `F ℓ`.
    - `struweLineShape δ r`:
      `smoothedMax (δ / 4) (struweShape δ 4 0 r) (2 * r - 8 * δ)`, the
      Struwe shape and the line meeting at `4 * δ`. With
      `S = struweShape δ 4 0`: `S δ ∈ Icc (-√30 * δ) 0` (the bound
      `1 / √(log u) ≤ √2 * u / √(u ^ 2 - 1)` of the leaves
      `ℓ ∈ Icc 0 (7 * δ)`), `S - (2 * r - 8 * δ) ≥ δ / 4` on
      `Ioc δ (7 * δ / 2)` (it rises up to `exp (1 / 4) * δ`, then falls;
      `0.52 * δ` at `δ` and `0.55 * δ` at `7 * δ / 2`, by `S' ≤ 1 /
      √(log (7 / 2))` on `Icc (7 * δ / 2) (4 * δ)`), and
      `2 * r - 8 * δ - S ≥ δ / 4` on `Ici (9 * δ / 2)`. API:
      `struweLineShape_def`, `struweLineShape_eq_struweShape` (`= S r`
      on `Icc δ (7 * δ / 2)`), `struweLineShape_eq_linear`
      (`= 2 * r - 8 * δ` on `Ici (9 * δ / 2)`),
      `contDiffOn_struweLineShape` (`Ioi δ`),
      `struweShape_le_struweLineShape` and `struweLineShape_le`
      (`≤ max (S r) (2 * r - 8 * δ) + δ / 8`, `smoothedMax_le_max_add`),
      `deriv_struweLineShape_le` (`≤ 2` on `Ici (2 * δ)`,
      `deriv_smoothedMax_le_max`), and
      `isConvexShapeAt_struweLineShape_add`: for `δ < r` and `t` with
      `2 * r * √(log (r / δ)) ^ 3 + 2 * δ < struweLineShape δ r + t` and
      `r * √(log (r / δ)) + 2 * δ < struweLineShape δ r + t` when
      `r ≤ 9 * δ / 2`, and `r < 8 * (t - 8 * δ)` when
      `7 * δ / 2 ≤ r`, `r ↦ struweLineShape δ r + t` is a convex shape
      at `r` (`isConvexShapeAt_struweShape_of_lt`,
      `isConvexShapeAt_linear`, `isConvexShapeAt_smoothedMax` with
      `δ / 4 * (1 + 2) ≤ 2 * r`, applied to the two shapes, which are
      `C²` at `r`; on
      `Icc (7 * δ / 2) (9 * δ / 2)` the shape is within `9 * δ / 8` of
      each piece, as `|S r - (2 * r - 8 * δ)| ≤ δ` there). Write
      `P t r = struweLineShape δ r + t` and `t₀ = 65 * δ / 8 - S δ`, so
      that `P t₀ = struweShape δ 1 (65 * δ / 8)` on
      `Ioc δ (7 * δ / 2)`.
    - What this needs in `Surround/SpecialShape.lean`:
      `struweShape_add` (`struweShape δ K (a + c) r = a +
      struweShape δ K c r`, by `struweShape_def`) and
      `struweShape_eq_struweShape_apply_mul` (for `0 < δ`, `1 ≤ K`, `1 ≤ K'` and
      `δ ≤ r`, `struweShape δ K c r = struweShape δ K'
      (struweShape δ K c (K' * δ)) r`, by
      `intervalIntegral.integral_add_adjacent_intervals`): all Struwe
      shapes at `δ` differ by constants, so near the cylinder every leaf
      below is a Struwe shape plus a constant.
    - `isConvexShapeAt_bridgeLeaf_sqrtAddLeaf` (first stage,
      `ℓ ∈ Icc (7 * δ) (15 * δ / 2)`): for `L` with the hypotheses on `L`
      of `isConvexShapeAt_sqrtAddLeaf`, `δ > 0`, such
      `ℓ`, `t₀ ≤ t` and `δ < r`,
      `r ↦ smoothedMax (δ / 200) (sqrtAddLeaf L δ ℓ r) (P t r)` is a
      convex shape at `r`. With `A = sqrtAddLeaf L δ ℓ` and
      `w = √(r ^ 2 - δ ^ 2)`: `A ≥ 8 * w`, `A ≤ δ / 8 + ℓ + 8 * r + ℓ`,
      `A = δ / 8 + ℓ + 8 * w` on `Ioc δ (2 * δ)` and
      `deriv A ≤ 11` on `Ici (2 * δ)` (the bounds in the proof of
      `eventually_isConvexShapeAt_sqrtAddLeaf`, made public). Where
      `P t ≥ A - δ / 200`, the height conditions of
      `isConvexShapeAt_struweLineShape_add` hold (`A ≥ 7 * δ` on
      `Ioc δ (2 * δ)`, `8 * w - 2 * r * √(log (r / δ)) ^ 3 > 3 * δ` on
      `Icc (2 * δ) (9 * δ / 2)`, and `t - 8 * δ ≥ 8 * w - 2 * r - 2 * δ
      > r / 8` on `Ici (7 * δ / 2)`). Where `|A - P t| ≤ δ / 200` and
      `r ≤ 2 * δ`, `P t = struweShape δ 1 (65 * δ / 8) + (t - t₀)` and
      `A - struweShape δ 1 (65 * δ / 8) ≤ -δ / 2 + 8 * w`, so
      `w ≥ δ / 17` and, as for `struweSwitchLeaf`,
      `δ / 200 * (8 * r / w + 2 * √2 * δ / w) ≤ 2 * r`; for
      `2 * δ ≤ r` the slopes are at most `11` and `2`. Also
      `bridgeLeaf_sqrtAddLeaf_eqOn_struweSwitchLeaf`: at `ℓ = 7 * δ` and
      `t = t₀` the leaf is `struweSwitchLeaf L δ (7 * δ)` on `Ioi δ`
      (`P t₀` is its Struwe shape `T` on `Ioc δ (7 * δ / 2)`; beyond,
      `P t₀ ≤ max (T r) (2 * r + 6 * δ) + δ / 8`, and `T` and
      `2 * r + 6 * δ` are more than `δ / 200 + δ / 8` below `A`, as
      `A - T ≥ 2 * δ` there), and `bridgeLeaf_sqrtAddLeaf_eqOn_sqrt`: if
      `S δ + t ≥ 3 * ℓ + 8 * (3 + L) * δ` (and `0 < L`, `0 ≤ ℓ`), `A` may be
      replaced by `√(64 * r ^ 2 + ℓ ^ 2)` (`P t` is above both by more
      than `δ / 200` on `Ioc δ ((2 + L) * δ)`, and they agree beyond).
    - `isConvexShapeAt_bridgeLeaf_sqrt` (second stage): for `δ > 0`,
      `ℓ ≥ 0`, `η ∈ Ioc 0 (δ / 200)`, `t` with
      `3 * ℓ + 30 * δ ≤ S δ + t` and `δ < r`,
      `r ↦ smoothedMax η (√(64 * r ^ 2 + ℓ ^ 2)) (P t r)` is a convex
      shape at `r` (`isConvexShapeAt_sqrt_mul_sq_add`; where `P t` is used it is
      above `8 * r - δ`; the two meet only where
      `√(64 * r ^ 2 + ℓ ^ 2) ≥ 3 * ℓ + 29 * δ`, so at `r > 7 * δ / 2`,
      where the slopes are at most `8` and `2`).
    - `isConvexShapeAt_bridgeLeaf_of_eq_struweShape` (last stage), for a
      single leaf `G` (one `F ℓ`): let `0 < δ`, `24 * δ ≤ ℓ`, `8 ≤ M`,
      `c₀ : ℝ`, and `G : ℝ → ℝ` a convex shape at every `r > δ`, `C²` on
      `Ioi δ`, with `G r = c₀ + S r` on `Ioc δ (9 * δ / 2)`, `ℓ ≤ G r`
      for `δ < r`, `G r = √(64 * r ^ 2 + ℓ ^ 2)` for `ℓ / 4 ≤ r`, and
      `|deriv G r| ≤ M` on `Icc (3 * δ) (ℓ / 4)`. Then for
      `η ∈ Ioc 0 (6 * δ / (2 + M))`, any `t` and
      `δ < r`, `r ↦ smoothedMax η (G r) (P t r)` is a convex shape at
      `r`. On `Ioo δ (7 * δ / 2)` it is `G` plus the constant
      `smoothedMax η 0 (t - c₀)` (`struweShape_add`,
      `smoothedMax_add_add_right`, `IsConvexShapeAt.add_const`), so no
      bound on slopes near the cylinder is needed. On
      `Icc (7 * δ / 2) (9 * δ / 2)`, where `P t ≥ G - η` the height
      conditions hold as `ℓ ≥ 24 * δ`, and the slopes are at most `1`
      and `2`. Where the line part is used, `t - 8 * δ > r / 8`: below
      `ℓ / 4`, from `G ≥ ℓ`; above,
      from `(t - 8 * δ + δ + 2 * r) ^ 2 ≥ ℓ ^ 2 + 64 * r ^ 2`, which
      gives `r ≤ (t - 7 * δ) / 6`, while `r ≥ ℓ / 4 ≥ 6 * δ`. Where the
      two meet beyond `9 * δ / 2`, `η * (2 + M) ≤ 2 * r`. Also
      `bridgeLeaf_eq_of_le`: for `t ≤ 8 * δ` and `η ≤ 3 * δ` the leaf is `G`
      (`P t ≤ 2 * r + 8 * δ + δ / 8 ≤ G - η`, as `G ≥ ℓ ≥ 4 * r` below
      `ℓ / 4` and `G ≥ 8 * r` beyond), and `bridgeLeaf_sqrt_eq`: if
      `S δ + t ≥ 3 * ℓ + η`, the standard leaf may be replaced by `G`
      (`G` and the standard leaf are at most `√5 * ℓ` on `Ioc δ (ℓ / 4)`,
      being increasing, and agree beyond).

    `exists_convexShapeFamily_surround` takes, with `ℓ₀`, `ℓ₁ = 2 * ℓ₀`
    and the `F` from base point `ℓ₀` as fixed above, `τ =
    Real.smoothTransition`, `t₁ = 3 * ℓ₁ + 8 * (3 + L) * δ - S δ`,
    `M ≥ 8` a bound of `|∂F/∂r|` on `Icc ℓ₀ ℓ₁ ×ˢ Icc (3 * δ) (ℓ₁ / 4)`
    (continuity on a compact set) and
    `η₁ = min (δ / 200) (6 * δ / (2 + M))`, the bridge leaves
    - `smoothedMax (δ / 200) (sqrtAddLeaf L δ ℓ r) (P t r)` with
      `t = t₀ + (t₁ - t₀) * τ ((ℓ - 7 * δ) / (δ / 2))` for
      `ℓ ∈ Icc (7 * δ) (15 * δ / 2)`;
    - `smoothedMax η (√(64 * r ^ 2 + ℓ ^ 2)) (P t₁ r)` with
      `η = δ / 200 - (δ / 200 - η₁) * τ ((ℓ - 15 * δ / 2) /
      (ℓ₀ - 15 * δ / 2))` for `ℓ ∈ Icc (15 * δ / 2) ℓ₀`;
    - `smoothedMax η₁ (F ℓ r) (P t r)` with
      `t = t₁ - (t₁ - 8 * δ) * τ ((ℓ - ℓ₀) / ℓ₀)` for
      `ℓ ∈ Icc ℓ₀ ℓ₁`.

    Consecutive pieces agree at their common `ℓ` by the equalities
    above, the first one with `struweSwitchLeaf L δ (7 * δ)` and the
    last one with `F ℓ₁`. Each formula is smooth in `(ℓ, r)` near every
    point of its piece times `Ioi δ`
    (`smoothedMax_eq_mul_smoothedMax_one` for the varying width), so
    `ContDiffAt.continuousAt_iteratedDeriv_prod_right` on each closed
    piece gives the joint continuity of `χ`, `∂χ/∂r` and
    `∂²χ/∂r²` on `Icc (-8 * δ) 1 ×ˢ Ioi δ`. Near the cylinder each
    bridge leaf is a Struwe shape plus a constant (in the first two
    stages `P t` exceeds the other shape by at least `δ / 2` at `δ`; in
    the last one the leaf is `F ℓ` plus a constant there), which gives
    the vertical tangent (`tendsto_deriv_struweShape`) and the
    continuity on `Ici δ`.
    For `r ≥ (t₁ + 2 * δ) / 6`, `P t` is below the standard leaf by more
    than the width, and `sqrtAddLeaf` and `F ℓ` are standard from
    `max ((2 + L) * δ) (ℓ₁ * γ')` on, so the bridge leaves are standard
    for `γ ≤ r` once `δ` is small. Below that radius each is at most
    `2 * t₁ + 9 * ℓ₁` or equal to `F ℓ ≤ F 1`, and above it each is
    `F ℓ` or the standard leaf with `ℓ < 1`, which is below `F 1` (the
    standard leaf `1` from `γ'` on, and at least `1` before); so
    `χ ℓ ≤ χ 1` once `δ` is small.

    Building issues, in this order, after the leaves
    `ℓ ∈ Icc 0 (7 * δ)` and `exists_convexShapeFamily_struweShape`:
    (1) in `Surround/SpecialShape.lean`, `struweShape_add` and
    `struweShape_eq_struweShape_apply_mul`, and in `Surround/BridgeLeaf/StruweLineShape.lean`,
    `struweLineShape` with its API (about 250 lines); (2) the first two
    stages, with the public bounds on `sqrtAddLeaf` in
    `Surround/CutoffLeaf.lean` (about 300 lines); (3) the last stage
    (about 250 lines). The gluing is part of the issue of
    `exists_convexShapeFamily_surround`.

- `Surround/ShapeFoliation/` (issue 14d6): from families of shapes
  to functions.
  - `exists_shapeFoliation` (Proposition 3.25 within shapes, Corollary
    4.29). Write `Q = Icc ℓ₀ ℓ₁ ×ˢ Icc r₁ r₂` and `E` for the part of
    its boundary where the family is kept,
    `({ℓ₀, ℓ₁} ×ˢ Icc r₁ r₂) ∪ (Icc ℓ₀ ℓ₁ ×ˢ {r₂})`. Hypotheses:
    `0 < r₁`, `ℓ₀ < ℓ₁`, `r₁ < r₂`; `ContDiffAt ℝ 2 (χ ℓ) r` and
    `IsConvexShapeAt (χ ℓ) r` on `Q`; for `k ≤ 2` the map
    `fun x : ℝ × ℝ ↦ iteratedDeriv k (χ x.1) x.2` is continuous on `Q`
    (the value and the first two `r`-derivatives are jointly continuous);
    `χ ℓ r < χ ℓ₁ r` for `ℓ ∈ Ico ℓ₀ ℓ₁` and `r ∈ Icc r₁ r₂`; and some
    `U ∈ 𝓝ˢ E` on which `Function.uncurry χ` is smooth with
    `0 < deriv (fun ℓ' ↦ χ ℓ' r) ℓ`. Conclusion: a `ψ : ℝ → ℝ → ℝ`,
    `ContDiffOn ℝ ∞ (Function.uncurry ψ) Q`, with
    `IsConvexShapeAt (ψ ℓ) r` and `0 < deriv (fun ℓ' ↦ ψ ℓ' r) ℓ` on
    `Q`, and `Function.uncurry ψ =ᶠ[𝓝ˢ E] Function.uncurry χ`.
    "Increasing in `ℓ`" is always this strict sign of the
    `ℓ`-derivative, the hypothesis of `exists_contDiff_shapeLevel`, and
    `ℓ` is whatever parameter the caller uses (issue 14d7 takes
    `u = ℓ * |ℓ|`, see there). No lower bound `χ ℓ₀ ≤ χ ℓ` is needed,
    and the members in between need not be ordered; the strict upper
    bound is what lets the new family end on `χ ℓ₁` exactly. Without the
    joint continuity of the `r`-derivatives the statement is not proved
    this way: `χ ℓ r = f r + c * h ^ 2 * sin (r / h)`, `h = (ℓ - ℓ') ^ 2`,
    is jointly continuous with every member a smooth convex shape, but
    `∂²χ/∂r²` has no limit at `ℓ'`, so no margin of `isConvexShapeAt_iff`
    is uniform in `ℓ`.

    The proof is in five steps, each a building issue of 14d6.
    1. `exists_forall_isConvexShapeAt_of_abs_sub_lt`
       (`Surround/ConvexShape/Basic.lean`): for a compact `K ⊆ ℝ × ℝ` with
       `IsConvexShapeAt (χ ℓ) r` and the joint continuity above on `K`,
       there is `η > 0` such that every `φ : ℝ → ℝ` and `(ℓ, r) ∈ K`
       with `|iteratedDeriv k φ r -
       iteratedDeriv k (χ ℓ) r| < η` for `k ≤ 2` give
       `IsConvexShapeAt φ r`. The two strict inequalities of
       `isConvexShapeAt_iff`, and `0 < χ`, are an open condition on
       `(χ, χ', χ'', r)`, and the image of `K` is compact. Every later
       step only checks closeness to some member in this sense.
    2. `ContDiffOn.exists_contDiff_abs_iteratedDeriv_sub_lt`
       (`Analysis/Calculus/BumpFunction/SmoothApprox.lean`, a statement about
       real functions): a function `Cⁿ` on a neighbourhood of `Icc a b` is,
       for each `ε > 0`, within `ε` on `Icc a b` of a smooth `g` in its
       derivatives of order at most `n`, and `g` equals it near `Icc c b` if it
       is smooth on a neighbourhood of `Icc c b` (convolution with a
       `ContDiffBump`, glued by a cutoff). It turns finitely many members
       into smooth convex shapes `A i` (step 1).
    3. `exists_forall_isConvexShapeAt_smoothedMax`
       (`Surround/ConvexShape/SmoothedMax.lean`, through the public pointwise step
       `exists_pos_forall_isConvexShapeAt_smoothedMax`, whose `δ₀` depends
       only on a margin `a > 0` and bounds `G`, `Q`): for a compact `K`
       and families `M p`, `A p`, `p ∈ K`, of convex shapes that are `C²`
       at each point of `Icc r₁ r₂`, whose values and first two `r`-derivatives are
       continuous on `K ×ˢ Icc r₁ r₂`, some `δ₀ > 0` makes
       `fun r ↦ smoothedMax δ (M p r) (A p r)` a convex shape on
       `Icc r₁ r₂` for all `δ ∈ Ioc 0 δ₀` and `p ∈ K` at once:
       the margins and bounds in the proof of
       `exists_isConvexShapeAt_eq_max`, which is its case of one point, are
       uniform over the compact set. Step 4 takes `A p = A - p`,
       `p ∈ Icc 0 η'`.
    4. `exists_monotone_shapeChain` (`Surround/ShapeFoliation/Chain.lean`): a
       smooth family that is only weakly increasing. Take
       `ℓ₀ < a < b < ℓ₁` with `Icc ℓ₀ a ×ˢ Icc r₁ r₂` and
       `Icc b ℓ₁ ×ˢ Icc r₁ r₂` in `U`, points `a = t 0 < … < t N = b` of a
       small mesh `h`, `A 0 = χ a` near `Icc r₁ r₂`, `A i` smooth and close
       to `χ (t i)`
       (step 2), and `M 0 = A 0`,
       `M (i + 1) = smoothedMax δᵢ (M i) (A (i + 1))`. By uniform continuity
       `A (i + 1) - η' < M i - δᵢ` once `h` is small, so the path
       `σ ↦ smoothedMax δᵢ (M i) (A (i + 1) - (1 - σ) * η')`, run through a
       smooth step that is flat at both ends, goes from `M i` to
       `M (i + 1)`, is smooth in `(σ, r)`, weakly increasing in `σ`
       (`smoothedMax` is monotone in its second argument), and consists of
       convex shapes (step 3). The paths glue, being flat at the joints, to
       a smooth `C` on `Icc a b`, weakly increasing in `ℓ`, with `C a`
       equal to `χ a` near `Icc r₁ r₂`
       and `C b = M N ≤ max over Icc a b of χ ℓ + ∑ δᵢ + ε`. Near `r₂`,
       where `∂χ/∂ℓ ≥ m > 0` and `χ` is smooth, `M i = A i = χ (t i)` once
       `δᵢ < m * h / 2`, and `C ℓ` is within any given tolerance of `χ ℓ`
       in value and two `r`-derivatives once `h` is small, since there
       `∂χ/∂r` is Lipschitz in `ℓ` and the second derivative of
       `smoothedAbs δᵢ` is of order `1 / δᵢ`. The order of choice is
       tolerance and `ε`, `η'`, then `δᵢ = c * h` with `c` fixed, last `h`.
    5. `exists_shapeFoliation` itself (`Surround/ShapeFoliation/Smoothing.lean`):
       with `κ > 0` small and a smooth `θ`, nondecreasing, `0` near `ℓ₀`,
       constant near `ℓ₁` and with `θ' > 0` in between, the family is
       `χ (λ₀ ℓ) + κ * θ ℓ` near `ℓ₀` (`λ₀` a smooth reparametrization onto
       `Icc ℓ₀ a`, the identity near `ℓ₀` and flat at its other end),
       `C ℓ + κ * θ ℓ` in the middle, and
       `smoothedMax δ (M N + κ * θ ℓ) (χ (λ₁ ℓ))` near `ℓ₁` (`λ₁` onto
       `Icc b ℓ₁`, flat at its first end, the identity near `ℓ₁`). The
       shifts keep convex shapes by `IsConvexShapeAt.add_const`; the
       `ℓ`-derivative is positive because at each point `θ' > 0` or the
       reparametrization has positive slope, and the two partial
       derivatives of `smoothedMax` are nonnegative with sum `1`; the
       strict upper bound gives `χ ℓ > M N + κ * θ ℓ + δ` near `ℓ₁`, where
       the family is then `χ ℓ`. Last, near `r₂` the family is blended
       with `χ` by a cutoff `ρ ≥ 0` in `r`: both are increasing in `ℓ` there
       and close in value and first `r`-derivative (step 4), while their
       second `r`-derivatives are close only from below: near `ℓ₁` the term of
       `iteratedDeriv_two_smoothedMax` with `(smoothedAbs δ)''` is
       nonnegative and may be of order `1 / δ`. So the blend is increasing
       and, by the one-sided blend lemma
       `exists_forall_isConvexShapeAt_mul_add_one_sub_mul_of_sub_lt_iteratedDeriv_two`
       (`Surround/ConvexShape/Basic.lean`), a convex shape.
  - `exists_shapeFoliation_bounded_below` (`Surround/ShapeFoliation/Smoothing.lean`):
    `exists_shapeFoliation` with two more conclusions, which bound the
    output from below by the earlier members of the input, in value and
    in slope, up to a given `ε`. Issue 14d7 needs them because the leaves
    near the cylinder cross the output just above its lower edge, where
    `exists_shapeFoliation` says nothing of its slope. Statement:

    ```
    theorem exists_shapeFoliation_bounded_below {χ : ℝ → ℝ → ℝ} {ℓ₀ ℓ₁ r₁ r₂ ε : ℝ}
        {U : Set (ℝ × ℝ)} -- the hypotheses `hr₁`–`hmono` of `exists_shapeFoliation`
        (hε : 0 < ε) :
        ∃ ψ : ℝ → ℝ → ℝ, -- the four conclusions of `exists_shapeFoliation`, and
          (∀ ℓ ∈ Icc ℓ₀ ℓ₁, ∀ ℓ' ∈ Icc ℓ₀ (ℓ - ε), ∀ r ∈ Icc r₁ r₂, χ ℓ' r - ε ≤ ψ ℓ r) ∧
          (∀ ℓ ∈ Icc ℓ₀ ℓ₁, ∀ r ∈ Icc r₁ r₂, ∀ μ : ℝ,
            (∀ ℓ' ∈ Icc ℓ₀ (min ℓ₁ (ℓ + ε)), μ ≤ deriv (χ ℓ') r) → μ - ε ≤ deriv (ψ ℓ) r)
    ```

    The proof is that of `exists_shapeFoliation`, with the two bounds
    carried through the steps above, and `exists_shapeFoliation` becomes
    its corollary. A smoothed maximum lies above both arguments, and its
    slope is at least the smaller of theirs (`min_deriv_le_deriv_smoothedMax`).
    So in step 4 the chain `M i` and the paths from `M i` to `M (i + 1)`
    lie above every `A j` with `j ≤ i`, and have slope at least the least
    slope of the `A j` with `j ≤ i + 1`; the `A j` are within any
    given tolerance of `χ (t j)` in value and slope (step 2). In step 5
    the shift `κ * θ ℓ ≥ 0` changes no slope, the piece near `ℓ₀` is made
    of members `χ (λ₀ ℓ)`, the piece near `ℓ₁` is a smoothed maximum
    again, and the blend with `χ` near `r₂` changes the slope by at most
    `|ρ'| * τ`, which is small as `τ` is chosen after the cutoff `ρ`. Take
    the mesh `h`, `a - ℓ₀` and `ℓ₁ - b` at most `ε`: then the members
    used at `ℓ` all have labels in `Icc ℓ₀ (min ℓ₁ (ℓ + ε))`, and every
    `ℓ' ≤ ℓ - ε` is within `h` of a mesh point used at `ℓ`, so the bound
    in value follows from the uniform continuity of `χ` on `Q`. Building
    issue (14d6): this theorem, and `exists_shapeFoliation` from it
    (about 250 lines).
  - `exists_contDiff_shapeLevel` (`Surround/ShapeFoliation/Level.lean`,
    the function of a foliation): a family
    as above, on `Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂` and with `0 < ∂χ/∂ℓ`, defines,
    by the inverse function theorem for `(ℓ, r) ↦ (χ ℓ r ^ 2, r ^ 2)`
    (Mathlib's `ContDiffAt.to_localInverse`), an `H : ℝ × ℝ → ℝ`
    smooth at each point of the region it sweeps out, with `H (χ ℓ r ^ 2, r ^ 2) = -ℓ`,
    `∂H/∂t > 0` and `∂H/∂s < 0` there (the leaves rise with `ℓ`, so
    `H` falls as `s` grows and rises as `t` grows); `dH` is then a
    positive multiple of the differential of `shapeGraph (χ ℓ) ∘ shape`,
    and every level of `H ∘ shape` is $i$-convex by
    `IsConvexShapeAt.isLeviPosLevelAt` and
    `isManifoldLeviPosLevelAt_iff_of_mvfderiv_eq_smul`.
  - In `JConvex/Hypersurface.lean`:
    `exists_isManifoldStrictlyPlurisubharmonicAt_comp_of_isCompact`
    (the book's Lemma 2.7, on a compact set): let `f : M → ℝ` be `C²`
    at each point of a compact `K`, and the Levi form of `f` positive
    on the nonzero `v` with
    `df(v) = df(i v) = 0` at each `x ∈ K`. Then there is `C ≥ 0` such
    that `g ∘ f` is strictly plurisubharmonic at every point of `K`
    for each `g` that is `C²` at the points of `f '' K`, with
    `0 < deriv g` and
    `C * deriv g ≤ iteratedDeriv 2 g` on `f '' K`. This is a
    statement about $J$-convex levels and belongs with them.

- `Surround/ModelHandle/` (issue 14d7): Theorems 4.2 (i)–(iii),
  Corollary 4.3 and Corollary 4.4 for `J = i`, with `1 < a`,
  `γ ∈ Ioo 0 1` and `Ψst = modelHandle k m 1 a`.
  - `exists_shapeFoliation_cylinder` (the leaves near the cylinder; the
    book has no counterpart, see issue 14d4's paragraph on the corner).
    Write `u₀ = -64 * δ ^ 2` and `st u R = √(R ^ 2 - u) / 8`, the
    standard leaf `s = 64 * t + u` as a curve `r = st u R` over `R`. The
    leaves are labelled by `u = ℓ * |ℓ|`, the label of the standard leaf
    `√(64 * r ^ 2 + ℓ * |ℓ|)`, so that the level `-u` is `64 * t - s` on
    every standard leaf and below the bottom leaf; "decreasing in `u`" is
    always a strict sign of the `u`-derivative. Statement:

    ```
    theorem exists_shapeFoliation_cylinder {γ : ℝ} (hγ : 0 < γ) :
        ∀ᶠ δ in 𝓝[>] 0, ∃ u₂ > 1, u₂ < 1 + γ ∧ ∃ ε > 0, ∃ σ > 0,
          ∃ ρ T : ℝ → ℝ → ℝ,
          -- the leaves `r = ρ u R` over `R > 0`
          ContDiffOn ℝ ∞ (Function.uncurry ρ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi 0) ∧
          (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R →
            IsConvexShapeOverRAt (ρ u) R ∧ deriv (fun u' ↦ ρ u' R) u < 0 ∧
              0 ≤ deriv (ρ u) R) ∧
          -- near the axis, the same leaves as graphs `t = T u s`
          ContDiffOn ℝ ∞ (Function.uncurry T) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ioo (-σ) σ) ∧
          (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R → R ^ 2 < σ →
            ρ u R ^ 2 = T u (R ^ 2)) ∧
          (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ s ∈ Ico 0 σ, 0 < T u s ∧
            0 ≤ deriv (T u) s ∧
            deriv (T u) s + 2 * s * max (iteratedDeriv 2 (T u) s) 0 < 1 ∧
            deriv (fun u' ↦ T u' s) u < 0) ∧
          -- standard leaves near the bottom, and wherever `γ ≤ r` on the
          -- leaf or on the standard leaf of the same label
          (∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + ε), ∀ R, 0 ≤ R →
            ρ u R = √(R ^ 2 - u) / 8) ∧
          (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R →
            (γ ≤ ρ u R ∨ 64 * γ ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8) ∧
          -- the top leaves are cylinders on `s ≤ 1`; `Σ'` is the leaf `1`
          (∃ u₁ < 1, ∀ u ∈ Icc u₁ u₂, ∀ R ∈ Icc 0 1, ρ u R = ρ u 0) ∧
          ρ 1 0 < δ
    ```

    The leaf `u` is `{p | ρ u (√(s p)) = √(t p)}`, and `Σ'` is the leaf
    `1`. The `u₁` clause is what `exists_modelHandle_collar` needs, the
    leaves `u ∈ Ioc 1 u₂` the collar inside `Σ'`, and `δ' = ρ 1 0` is the
    radius of its cylinder. The clause on standard leaves makes the
    level of the leaves `64 * t - s` on `{p | γ ^ 2 ≤ t p}` (its first
    case), which is `Ψst` only for `a = 64`; there
    `exists_modelHandle_exterior` hands over to the interpolation
    `G t - s` towards `Ψst`. It also says that
    `Σ'` is the standard level `s = 64 * t + 1` there (its second case
    at `u = 1`, with `R ^ 2 = 64 * r ^ 2 + 1`); that is what `Σ'`
    shares with `Σ` by this statement, see issue 14d4's paragraph on
    the corner. With
    `u₂ < 1 + γ`, the second case also makes every leaf standard on
    `{p | (1 + γ) ^ 2 ≤ s p}` when the theorem is applied with `γ / 8`
    for `γ`. A standard leaf has the level `64 * t - s`, which is `Ψst`
    only for `a = 64`, so this alone does not give `Ψ = Ψst` there in
    `exists_modelSurround`; that item applies the collar with a smaller
    `γ_e` instead, so that neither `Ωext` nor `Ω` meets
    `{p | (1 + γ) ^ 2 ≤ s p ∧ t p < γ_e ^ 2}` (its *Route*, step 1).
    `0 ≤ ∂ρ/∂R` and `0 ≤ ∂T/∂s` give `∂H/∂s ≤ 0` in
    `exists_modelHandle_exterior`.

    The statement does not name the top leaf `χ 1` of issue 14d5: the
    clause on standard leaves says what its uses need of the leaf `1`
    without it, so `exists_modelHandle_exterior` takes `χ 1` from
    `exists_convexShapeFamily_surround` at the same `δ` (both statements
    hold for all small `δ`). The conjuncts stay unbundled, and
    `√(R ^ 2 - u) / 8` gets no definition: no statement outside this
    one uses them, and its proof may write the standard leaf with a
    `local notation`.

    *Where the family is made smooth.* Take `χ` from
    `exists_convexShapeFamily_surround` with `γ / 8` for `γ`, `χ₁ = χ 1`,
    its `r₀`, and write `χ̃ u = χ ℓ` for `u = ℓ * |ℓ|`; `ℓ ↦ ℓ * |ℓ|` is
    a homeomorphism, so the `r`-derivatives of `χ̃` are jointly continuous
    as those of `χ` are. Continue `χ̃` past `u = 1` by
    `χ₁ r + √(64 * r ^ 2 + u) - √(64 * r ^ 2 + 1)`, which is smooth in
    `(u, r)`, standard for `γ / 8 ≤ r`, a convex shape for `u` close to `1`
    by `exists_forall_isConvexShapeAt_of_abs_sub_lt`, and strictly above
    `χ₁`, hence above every earlier member, for `u > 1`. There is one
    smoothing, by `exists_shapeFoliation_bounded_below`, on
    `Icc u₃ u₄ ×ˢ Icc r_a γ`, where `r_a = 5 * δ / 4`, `u₀ < u₃ < 0` and
    `1 < u₄ < u₂`. Its output `ψ`, extended by `χ̃` outside the
    rectangle, is smooth in `(u, r)` on `Icc u₀ u₂ ×ˢ Ici r_a` with
    `∂ψ/∂u > 0`, standard for `γ ≤ r`. The kept part of the boundary is
    smooth because the leaves near `u₃` are the low leaves of issue 14d5,
    which are smooth near the cylinder (below), those near `u₄` are the
    continuation, and those near `r = γ` are standard. So the lower end
    of the rectangle is just above `δ`, not above `r₀`, and there is no
    smoothing over `R`: near the cylinder each leaf is a smoothed minimum
    of two families that are already smooth in `(u, R)` (below), which
    needs no gluing. One smoothing over `R` alone would not do: a
    rectangle in `R` tall enough to reach the corners of the top leaves,
    above `R = 1`, contains points of the low leaves with `γ ≤ r`, which
    would then no longer be standard. The only radii are `r_a` and `γ` here, `r₀` of issue
    14d5, and `R_q` below. The family starts at `u₀`;
    below the leaf `u₀`, `exists_modelHandle_exterior` uses `64 * t - s`,
    the level of the standard leaves `st u` for `u < u₀`, so nothing is
    asked of `χ` for `ℓ < -8 * δ` and no two-sided form of its clause at
    `-8 * δ` is needed.

    The clause this uses is one that `exists_convexShapeFamily_surround`
    states: for some `ℓ₃ ∈ Ioo (-8 * δ) 0`, `χ` is smooth in
    `(ℓ, r)` on a neighbourhood of `Icc (-8 * δ) ℓ₃ ×ˢ Ioi δ`, with
    `0 < ∂χ/∂ℓ` there. It holds for the leaves `sqrtSubLeaf L δ ℓ` that the
    family takes for `ℓ ≤ 0` (`exists_convexShapeFamily_sqrt_sub` has the
    smoothness, and `∂χ/∂ℓ > 0` follows from the formula for `ℓ < 0`), and
    `u₃` is taken below `-ℓ₃ ^ 2`. In `u = -ℓ ^ 2` the family is
    then smooth with `∂/∂u > 0` there, as `ℓ < 0`.

    Over `R`, write `ψ̂ u` (`leafOverR`, `CylinderLeaves/OverR.lean`) for
    the leaf `ψ u` as a curve over `R`, the inverse of `ψ u` on `r > r_a`
    (for `u ≤ u₃'`, on `r > δ`). It is smooth in `(u, R)` by
    `ContDiffAt.uncurry_to_local_left_inverse`
    (`Analysis/Calculus/InverseFunctionTheorem/Family.lean`), it is a convex shape over `R` by
    `isConvexShapeAt_iff_isConvexShapeOverRAt` below, and it has
    `∂ψ̂/∂u < 0` and `∂ψ̂/∂R > 0`, all at the heights of radii above the
    corner. `leafOverR` is an `invFunOn`, so below the height of the
    corner its value is arbitrary. The assembly therefore uses
    `max δ (ψ̂ u)`, which is at least `δ` at every height and is `ψ̂ u`
    at the heights of radii above the corner, where `ψ̂ u > δ`; in
    particular at every height past `R_a u`, where `ψ̂ u > r_a > δ`. Its
    values at the heights up to `R_a u` lie where
    `q u ≤ max δ (ψ̂ u) - w`, so they do not show in `ρ u`.

    *The leaves near the cylinder.* The leaf `u` is
    `ρ u = smoothedMin w (ρ̂ u) (q u)`, the smoothed minimum of
    `isConvexShapeOverRAt_smoothedMin` (`Surround/ConvexShape/SmoothedMax.lean`),
    for a small width `w > 0`, where
    `ρ̂ u = st u` for `u ≤ u₀ + η` and `ρ̂ u = max δ (ψ̂ u)` beyond, and
    `q u R = c u + Q u R`
    with `c` smooth, `c' < 0`, and `Q u = 0` on `Icc 0 (R_q u)`,
    `Q` smooth in `(u, R)` and nondecreasing in `R`, with `c' + ∂Q/∂u < 0`.
    What the construction must give:
    - where `|q u - ρ̂ u| < w`, both curves are convex shapes over `R`, so
      `isConvexShapeOverRAt_smoothedMin` applies, given its width
      hypotheses `w ≤ q u R`, `w ≤ ρ̂ u R` and
      `w * (|∂q/∂R| + |∂ρ̂/∂R|) ≤ 2 * R`; elsewhere `ρ u` is one of
      them;
    - for `u ≥ u₀ + η / 2`, `q u ≤ ρ̂ u - w` on `Icc 0 (R_q u)` (for
      smaller `u`, `q u` lies above `st u` or crosses it there), and on a
      neighbourhood of every height where `ρ̂ u` is not smooth in
      `(u, R)`: the corner of the leaf of issue 14d5, the radius `r_a` of
      `ψ u`, the corner of `max δ (ψ̂ u)` and the heights below it, and
      the switch from `st u` to `max δ (ψ̂ u)` at `u₀ + η`. So the leaf
      is `q u` there, and the cylinder `c u` on `Icc 0 (R_q u)`;
    - `q u ≥ ρ̂ u + w` from some `R` on, for good. Beyond that `ρ u = ψ̂ u`
      (the crossing is past `R_a u`, where `ρ̂ u = ψ̂ u`), standard for
      `γ ≤ r`, and `q u` need not be a convex shape there: a
      curve that comes back towards `ψ̂ u` after the crossing (a finding of
      the split of #9003) can be bent upwards once it is `w` above it;
    - `∂ρ/∂u < 0` and `∂ρ/∂R ≥ 0`, as the partial derivatives of the
      smoothed minimum are convex combinations of those of the two curves
      (`deriv_smoothedMax_weighted`), and `∂q/∂u = c' + ∂Q/∂u < 0`,
      `∂ψ̂/∂R > 0`, `(st u)' ≥ 0`, `∂Q/∂R ≥ 0`.

    *The leaves near `u₀`.* The clause on `r₀` of
    `exists_convexShapeFamily_surround` holds only for `ℓ` close to
    `-8 * δ`, say for `ℓ ∈ Icc (-8 * δ) ℓ₄` with `ℓ₄ ≤ ℓ₃`; take `u₃`
    below `-ℓ₄ ^ 2` too. `exists_shapeFoliation` keeps `χ̃` on a
    neighbourhood of the side `{u₃} ×ˢ Icc r_a γ` of its rectangle, so on
    `Icc u₃ u₃' ×ˢ Icc r_a γ` for some `u₃' ∈ Ioo u₃ (-ℓ₄ ^ 2)`, the kept
    strip at `u₃`. For `u ≤ u₃'` the leaf `ψ u` is then `χ̃ u` on all of
    `Ioi δ`, standard on `Ici r₀`, and `ψ̂ u` is the inverse of `χ̃ u` as
    for `u < u₃`, smooth in `(u, R)` above the corner by the clause on
    `ℓ₃`: the side `u = u₃` of the rectangle does not show. Let `η > 0`
    with `2 * η ≤ u₃ - u₀`. For `u ≤ u₀ + η` take
    `R_q u = R_q = 8 * (r₀ + 2 * δ)`, and `Q u = Q` with slope rising from
    `0` to `1 / 2` on `Icc R_q (3 * R_q)` with `Q'' ≤ 1 / (2 * R_q)`,
    `1 / 2` on `Icc (3 * R_q) (C_L + δ)`, rising to `M₀` on
    `Icc (C_L + δ) (C_L + 2 * δ)` and `M₀` beyond, with `C_L = 6 * R_q`
    and `M₀` as below; the leaves `u > u₀ + η` are in the next
    paragraph. As `χ̃ u` increases on `Ici δ`, its corner height `χ̃ u δ`
    is below `χ̃ u r₀ = √(64 * r₀ ^ 2 + u) < 8 * r₀ < R_q`: `R_q`
    lies above the corners of all these leaves. For these leaves this
    answers the question of the review of #8934 on the corner heights,
    with no new clause in issue 14d5; the paragraph after the leaves
    past `u₀ + η` answers it for every `u`. Beyond `R_q` both
    choices of `ρ̂ u` are `st u`, whose slope `R / (8 * √(R ^ 2 - u))` is
    below `1 / 8` as `u < 0`, so `q u - st u` increases on
    `Ici (3 * R_q)` with slope at least `3 / 8`. Take `w` at most half of
    `st u₃' 0`, and `w ≤ δ / 16`.
    - For `u ≤ u₀ + η / 3`, take `c u ≥ st u (3 * R_q) + w`. Then
      `q u ≥ st u + w` everywhere and `ρ u = st u` exactly, for `u < u₀`
      too: the leaves just above the bottom one are standard, with no
      crossing and no width tending to `0`.
    - For `u ∈ Icc (u₀ + η / 2) u₃'`, take `c u ≤ st u 0 - w` for
      `u ≤ u₀ + η`; then `c u < δ - w` beyond, as `c` decreases. On
      `Icc 0 R_q`, `st u ≥ st u 0` and `max δ (ψ̂ u)` is at
      least `δ ≥ st u 0`, so `q u ≤ ρ̂ u - w` there whichever `ρ̂ u` is, and
      the leaf is the cylinder `c u`. So the switch at `u₀ + η` does not
      show, and `ρ` is smooth in `(u, R)` across it.
    - The crossing ends early, for every `u ∈ Ioc (u₀ + η / 3) (u₀ + η)`: as
      `c u > 0` and `√(R ^ 2 - u) ≤ R + 8 * δ`, `q u - st u` is at least
      `-(3 * R_q + 8 * δ) / 8` at `3 * R_q`, so `q u ≥ st u + w` on
      `Ici R_e` with `R_e = 4 * R_q + 6 * δ`, and `ρ u = st u` there.
      Below `R_e`, `ρ u ≤ ρ̂ u ≤ st u R_e ≤ 4 * r₀ + 10 * δ`, as the smoothed
      minimum lies below both curves and `ρ̂ u` increases. This is below
      `γ` when `r₀ < γ / 8` and `δ < γ / 20`; so `χ` is taken from 14d5
      with `γ / 8` for `γ`, and the leaf `ρ u` is standard wherever
      `γ ≤ ρ u R`.
    - The criterion where `|q u - ρ̂ u| < w`, for every `u ≤ u₀ + η`: on
      `Icc 0 R_q` the curve `q u` is the cylinder `c u`. Beyond `R_q`,
      `ρ̂ u = st u` and `q u < st u + w ≤ R / 8 + 2 * δ`. On the bend this
      gives `q u < 3 * R_q / 8 + 2 * δ ≤ R_q / 2`, as `R_q ≥ 16 * δ`, so
      `1 / q - q' ^ 3 / R ≥ 2 / R_q - 1 / (8 * R_q) > Q''`, and
      `q' * q < R`, `Q'' < (1 + q' ^ 2) / q`. On the straight part
      `q'' = 0`, and `q < R / 8 + 2 * δ` gives `q' * q < R` and
      `q' ^ 3 / R < 1 / q` (`isConvexShapeOverRAt_iff`). The width
      hypotheses: where the curves are that close, both are at least `w`,
      as `ρ̂ u ≥ min δ (st u 0) ≥ 2 * w`. Beyond `R_q`,
      `|q'| + |(st u)'| ≤ 5 / 8` and `R ≥ R_q ≥ w`. On `Icc 0 R_q`,
      `q' = 0`, and the curves meet there only for `u < u₀ + η / 2`, where
      `ρ̂ u = st u` with `(st u)' ≤ R / (8 * √(-u))` and
      `√(-u) = 8 * st u 0 ≥ 16 * w`.
    *The leaves past `u₀ + η`.* There `c` keeps decreasing, with
    `0 < c ≤ δ / 32` on `Icc (u₀ + η) u₂`, and `q u` leaves the
    cylinder by a sharp bend placed just below the height
    `R_a u = ψ u r_a`, where `ψ̂ u` reaches the lower edge of the
    smoothing rectangle (`ψ u = χ̃ u` for `u ∉ Icc u₃ u₄`).
    `R_a` is smooth in `u`, as `ψ` is (the kept strips at `u₃` and `u₄`,
    the clause on `ℓ₃`, the continuation), and strictly increasing, as
    `∂ψ/∂u > 0`. Write `s₀ = 7 / 4` for the slope after the bend.
    - *The profiles.* `P` is smooth, `0` on `Iic 0`, with `P'` rising from
      `0` to `s₀` on `Icc 0 a` and equal to `s₀` beyond, where `a ≤ δ`,
      `3 * δ / 5 ≤ P a ≤ 7 * δ / 8` and `P'' ≤ 1 / (2 * (δ / 32 + P))`. It
      exists: with equality in the last bound, `P' ^ 2` is
      `log (1 + 32 * P / δ)`, which reaches `s₀ ^ 2 < 3.1` at
      `P < 7 * δ / 10`. Let `M₀ ≥ 2` bound the slope over `R` of every
      `ψ̂ u`, `u ∈ Icc u₀ u₂`, where `ψ̂ u ≥ 3 * δ`; it is finite, as
      `∂ψ/∂r` is positive (each `ψ u` is a convex shape) and continuous on
      the compact part of those radii, and the leaves are standard beyond
      `γ`. `S` is smooth, `0` on `Iic 0`, with `S'` rising from `0` to
      `M₀ - s₀` on `Icc 0 (δ / 5)` and equal to it beyond. With
      `R_T = 5 * R_q`, a width `w_R ≤ δ / 100` and
      `u₀ + η < u_V < u_T < u₃`, let `R₀` be smooth and nondecreasing,
      `R_q` on `Iic u_V` and `R_T` on `Ici u_T`, and
      `R_p u = smoothedMax w_R (R₀ u) (R_a u - a)`; on `Iic u_T` this is
      `R₀ u`, as there `R_a u < χ̃ u r₀ < 8 * r₀ < R_q ≤ R₀ u` (`ψ u = χ̃ u`
      below `u₃`, and `r_a < r₀`). Let
      `R_s u = smoothedMax w_R C_L (R_p u + a + 6 * δ / 5)` and
      `P_u R = P (R - R_p u) + S (R - R_s u)`. `R_p` and `R_s` are smooth
      and nondecreasing, so `∂P_u/∂u ≤ 0`.
    - *The curve `q`.* With `w_Q ≤ min (w / 1000) (δ / 1000)` and `V`
      smooth and nonincreasing, `2 * w_Q + δ / 160` on `Iic (u₀ + η)` and
      `0` on `Ici u_V`, with `|V'| ≤ -c' / 2` (so `c` drops by at least
      `δ / 80` on `Icc (u₀ + η) u_V`), put
      `q u R = c u + m (Q R + 2 * w_Q) (P_u R + V u + w_Q) - m (2 * w_Q) (V u + w_Q)`,
      where `m = smoothedMin w_Q`. Its `u`-derivative is at
      most `c' + |V'| < 0`, as the partial derivatives of `smoothedMax`
      are nonnegative with sum `1`, and its `R`-derivative is
      nonnegative. For `u ≤ u₀ + η`, `P_u R ≥ Q R - δ / 160`, as
      `Q ≤ a ^ 2 / (4 * R_q) ≤ δ / 160` on `Icc R_q (R_q + a)`, and beyond
      `P_u' ≥ Q'` (`S` reaches `M₀` before `C_L + δ`); so the second
      argument exceeds the first by `w_Q` and `q u = c u + Q`: the
      paragraph above holds as it is. On `Icc 0 (R_p u)`, `q u = c u`:
      both arguments are constant on `Icc 0 R_q`, and past `u_V` the
      second is `w_Q`, below the first by at least `w_Q`. So `Q u = 0`
      there, and `R_q u = R_p u` past `u₀ + η`. For `u ≥ u_V`,
      `q u = c u + m (Q + w_Q) P_u`, which is `c u + P_u` wherever
      `P_u ≤ Q`.
    - *Below the crossing.* On `Icc 0 (R_p u + a)`,
      `q u ≤ δ / 32 + 7 * δ / 8 + δ / 160 + 3 * w_Q / 2 < δ - w`, and
      `R_p u + a ≥ R_a u`. Every `ρ̂ u = max δ (ψ̂ u)` is at least `δ` at
      every height, whatever `ψ̂ u` is below the corner, and `ψ̂ u` is
      above `r_a = 5 * δ / 4` past `R_a u`, so `q u ≤ ρ̂ u - w` up to a
      little past `R_a u`: the corner, the heights below it, the radius
      `r_a` and the switch at `u₀ + η` do not show, and past `R_a u`,
      `ρ̂ u = ψ̂ u`. On the bend `q u = c u + P_u` for `u ≥ u_T`
      (`Q ≥ R_q` there), and `q ≤ δ`, `q' ≤ s₀`, `R ≥ R_q ≥ 40 * δ`
      give `q'' ≤ 1 / (2 * q) < 1 / q - q' ^ 3 / R` and `q' * q < R`.
    - *Two bounds on `ψ̂ u`.* For `u ≥ u₃` and `R ≥ R_a u`, `ψ u` increases
      in `u` and the leaf `u₃` is standard on `Ici r₀`, so
      `ψ̂ u R ≤ ψ̂ u₃ R ≤ R / 8 + r₀ + δ`; for `u < u₃` the leaf is
      `χ̃ u`, and the bound holds too. The smoothing is taken with
      `ε ≤ min (1 / 100) δ` and `u₄ - 1` small. Every member of its input
      has `1 / √(log 3) - 1 / 100 ≤ ∂χ̃/∂r` on `Ioc r_a (3 * δ)`, by the
      first part of the slope clause of issue 14d5 (the continuation
      `u ∈ Icc 1 u₄` loses at most `96 * δ * (u₄ - 1)` against `χ₁`).
      So the slope of `ψ̂ u` over `R` is at most `15 / 14` where
      `r_a ≤ ψ̂ u ≤ 3 * δ`, for every `u`. Take the slope clause with
      `N = 100`, and let `u_B` be the least `u ≥ u₃` with
      `χ̃ u r_a = N * (r₀ + δ)`; it exists and is below `1`, as
      `χ 1 r_a > χ 1 δ > 1 > N * (r₀ + δ)` for small `δ`. Every `u' ≤ u_B`
      has its corner below `N * (r₀ + δ)`, so `2 / 3 ≤ ∂χ̃/∂r` on `Ioi δ`,
      and for `u ≤ u_B - ε` the slope bound of
      `exists_shapeFoliation_bounded_below` makes the slope of `ψ̂ u` at
      most `1 / (2 / 3 - 1 / 50) < 1.55` from `R_a u` on. For
      `u > u_B - ε`, its value bound with `ℓ' = min u_B (u - ε)` gives
      `R_a u ≥ N * (r₀ + δ) - 2 * δ`, once `ε` is small for the continuity
      of `χ̃ · r_a` at `u_B`; for `u > u₄`, `R_a u > χ₁ r_a > 1`.
    - *The hand-over, `u ∈ Ioc (u₀ + η) u_T`.* There `u < u₃`, so beyond
      `R_q` the leaf `ρ̂ u` is `st u`, of slope below `1 / 8`, and
      `R_p u = R₀ u ≤ R_T`. `q u` is the smoothed minimum of `c u + Q`
      and `c u + P_u`, each shifted by a constant in `Icc 0 (δ / 100)`.
      Where one of them lies below `st u + 2 * w`, it is a convex shape:
      `c u + Q` by the paragraph above, and `c u + P_u` on its bend as
      above (the shift costs less than the margin `1 / (2 * q)`), and on
      its straight part as there
      `q < st u + 2 * w ≤ R / 8 + 2 * δ < R / s₀ ^ 3`. So
      `isConvexShapeOverRAt_smoothedMin` applies, with the width `w_Q`.
      From `C_L` on both are at least `st u + 2 * w` (for `c u + P_u`
      beyond `(s₀ * (R_T + a) + 3 * δ) / (s₀ - 1 / 8) ≤ C_L`), with gaps
      that grow, so `q u ≥ st u + w` there, and below `C_L`,
      `ρ u ≤ st u C_L ≤ C_L / 8 + δ`.
    - *The crossing, when `u ≥ u_T` and `R_a u - a ≤ R_T + w_R`.* Then
      `R_T ≤ R_p u ≤ R_T + 2 * w_R` and `R_a u < N * (r₀ + δ) - 2 * δ`,
      so `u ≤ u_B - ε` and the slope of `ψ̂ u` is below `1.55` from
      `R_a u` on. From `R_p u + a` on, `q' ≥ s₀`, so `q u - ψ̂ u`
      increases, and with the first bound `q u ≥ ψ̂ u + 2 * w` by
      `R_x = (s₀ * (R_p u + a) + r₀ + 2 * δ) / (s₀ - 1 / 8)`, which is at
      most `C_L`. Before `R_x`, `P_u ≤ Q`, as `Q R ≥ (R - 3 * R_q) / 2`,
      `P_u R ≤ s₀ * (R - R_p u)` and `R_p u ≥ R_T`. The criterion on the
      straight part (`q'' = 0`): `q < ψ̂ + w ≤ R / 8 + r₀ + 2 * δ` and
      `R ≥ R_T = 40 * (r₀ + 2 * δ)` give `q < R / s₀ ^ 3` and `q' * q < R`.
      As `R_s u ≥ C_L ≥ R_x`, `S` adds nothing before the crossing.
    - *The crossing, when `R_a u - a > R_T + w_R`.* Then `R_p u = R_a u - a`.
      At `R_a u`, `q u ≥ 3 * δ / 5` and `ψ̂ u = 5 * δ / 4`; while
      `ψ̂ u ≤ 3 * δ` the gap closes at rate at least `s₀ - 15 / 14`, so
      `q u ≥ ψ̂ u + 2 * w` by `R_a u + 23 * δ / 20`, and `ψ̂ u ≤ 3 * δ`
      until `R_a u + 49 * δ / 30`. Before that `q ≤ 3 * δ ≤ R / 14`,
      which gives the criterion as above, and `P_u ≤ Q`, as `Q ≥ R_q`
      there. `S` starts at `R_s u ≥ R_p u + a + 6 * δ / 5`, after the
      crossing.
    - *For good*, for `u ≥ u_T`. After the crossing,
      `q u ≥ c u + min (Q + w_Q) P_u - w_Q`, and `R ≥ R_T`. There
      `Q - ψ̂ u ≥ 3 * R / 8 - 3 * R_q / 2 - r₀ - δ ≥ 2 * w` by the first
      bound. While `q u = c u + P_u`, the gap to `ψ̂ u` keeps growing: for
      `u ≤ u_B - ε` as `P_u' ≥ s₀ > 1.55`; for `u > u_B - ε`,
      `R_p u ≥ N * (r₀ + δ) - 2 * δ - a > C_L + δ`, so
      `R_s u = R_p u + a + 6 * δ / 5` and `P_u' ≥ M₀` from
      `R_a u + 7 * δ / 5 + w_R`, before `ψ̂ u` reaches `3 * δ`, while
      `P_u' ≥ s₀ > 15 / 14` before. So `q u ≥ ψ̂ u + w` from the crossing
      on, and `ρ u = ψ̂ u` there.
    - *Width hypotheses.* Where `|q u - ψ̂ u| < w`, both are at least
      `δ - w ≥ w`, and `w * (|q'| + |ψ̂'|) ≤ w * (s₀ + 1.55) ≤ 2 * R`. For
      the smoothed minimum inside `q`, both arguments are at least `w_Q`,
      and their slopes are at most `s₀` where it is used.
    - *Standard where `γ ≤ ρ u R`.* `ρ u` differs from `ψ̂ u` only before
      the crossing, where `ρ u ≤ ρ̂ u`: below `3 * δ` in the second case,
      and below `C_L / 8 + r₀ + δ = 7 * r₀ + 13 * δ` in the first and in
      the hand-over, which is below `γ` as `r₀ < γ / 8` and
      `δ < γ / 104`. Beyond, `ρ u = ψ̂ u`, standard for `γ ≤ r`.

    No corner height needs a new clause of issue 14d5 (the question of the
    review of #8934): `q u ≤ ρ̂ u - w` up to `R_a u` whatever the corner
    is. `isConvexShapeAt_sqrtSubLeaf` and
    `Real.smoothTransition.eventually_abs_deriv_sub_div_le` replace no
    step here: the route uses only the slope clause near the cutoff
    leaves.

    *The top end and `Σ'`.* The leaves `u ∈ Icc u₄ u₂` are the
    continuation `χ̃ u`, outside the smoothing rectangle, and those near
    `u₄` are also those that the smoothing keeps. Take `u₂ - 1` small,
    as `u₄ - 1`: then the continuation is a convex shape there, its
    slope over `R` is at most `15 / 14` where `r_a ≤ ψ̂ u ≤ 3 * δ`, and
    `u₂ < 1 + γ`. For `u > u₄`, `R_a u = χ̃ u r_a > χ₁ r_a`, so these
    leaves are in the second crossing case with `u > u_B - ε`, and the
    bullets above apply to them as written.
    - *The height of the bend at the top.* For every leaf of issue 14d5,
      the first part of the slope clause and `log x < x - 1` give
      `∂χ/∂r ≥ √(δ / (r - δ))` on `Ioc δ r_a`, so
      `χ ℓ r_a > χ ℓ δ + δ`, the integral being `δ`; in particular
      `χ₁ r_a > χ₁ δ + δ > 1 + δ`. By the joint continuity of `χ̃` on
      `Icc u₀ 1 ×ˢ Ioi δ`, choose `u₁ ∈ Ioo u_B 1` and
      `u₁' ∈ Ioo u₃ u₁` with `χ̃ u r_a > χ₁ δ + δ` for `u ∈ Icc u₁' 1`,
      and take the `ε` of the smoothing after them, at most `u₁ - u₁'`
      and below `χ̃ u₁' r_a - χ₁ δ - δ`. The value bound of
      `exists_shapeFoliation_bounded_below` with `ℓ' = u₁'` then gives
      `R_a u > χ₁ δ + δ` for `u ∈ Icc u₁ u₄`, and the continuation gives
      it beyond `u₄`.
    - *The cylinders on `s ≤ 1`.* For `u ∈ Icc u₁ u₂`, `a ≤ δ` gives
      `R_q u = R_p u ≥ R_a u - a > 1`. On `Icc 0 (R_p u)`, `q u = c u`,
      and `q u ≤ ρ̂ u - w`, so `ρ u = c u` there: this is the `u₁`
      clause. The radius of `Σ'` is `δ' = ρ 1 0 = c 1`, in
      `Ioc 0 (δ / 32)`, so `ρ 1 0 < δ`; the leaves `u ∈ Icc u₁ u₂` are
      the cylinders of radii `c u`, between `c u₂` and `c u₁ > δ'`.
    - *`Σ'`.* The leaf `1` is the cylinder `c 1` up to `R_p 1`, then
      the bend `c 1 + P_1`, then `ψ̂ 1` from its crossing on. Up to
      `R_a 1 > χ₁ δ + δ` its radius is below `δ - w`, so it passes
      inside the corner of `Σ`. It agrees with `Σ` where `ψ 1 = χ₁`:
      on the strip `Icc (γ - κ) γ` that the smoothing keeps near its top
      edge, taking `γ - κ > 3 * δ` so that the crossing has ended, and
      from `γ` on. Below that strip the smoothing need not keep the
      leaf `1`. Moving the label `1` to another leaf is not possible:
      the standard part of a leaf fixes its label, as the level of the
      leaves is `64 * t - s` there.
    - *The clause on standard leaves.* Before its crossing every leaf
      has `ρ̂ u < γ` at the heights past `R_a u` (the bounds `3 * δ`,
      `C_L / 8 + r₀ + δ` and `st u R_e` above), and `ρ̂ u` reaches `γ` at
      `R = √(64 * γ ^ 2 + u)`, past `R_a u` as `r_a < γ`, since `ψ u` is
      standard from `γ` on. So for
      `64 * γ ^ 2 + u ≤ R ^ 2` the leaf is past its crossing, and
      `ρ u R = ψ̂ u R ≥ γ` is standard.

    This answers the notes of the reviews of #6682 and #5592: the leaf
    `1` is the smoothed leaf `ψ 1` beyond its crossing, and
    `exists_modelHandle_exterior` refers to the leaf `1` of this
    theorem; `Σ'` agrees with `Σ` on `{p | γ ^ 2 ≤ t p}` and on a strip
    below it, and the statement exports the first; the
    shape whose leaf `1` is joined is the family's `χ 1`, not that of
    `exists_convexShape_surround`; and the old construction by a box in
    `R` is gone, its question being answered by the clause on standard
    leaves and `u₂ < 1 + γ`.

    *Near the axis* (`s = R ^ 2 < σ` with `σ < R_q ^ 2`), with
    `F u s = √(s - u) / 8`, the leaves are
    `T u s = (smoothedMin w (F u s) (c u)) ^ 2` for `u ≤ u₀ + 9 * η / 8`
    and `c u ^ 2` beyond.
    The two agree for `s ≥ 0` and `u ∈ [u₀ + η / 2, u₀ + η]`, and for
    `-η / 8 ≤ s` and `u ∈ [u₀ + η, u₀ + 5 * η / 4]`, as `c u ≤ δ / 32` there,
    so with `σ ≤ η / 8` they agree near the switch; `T` is smooth on
    `ℝ × Ioo (-σ) σ`, as `s - u > 0` there up to `u₀ + 9 * η / 8` and
    `T` is the cylinder `c u ^ 2` past it, and is `(s - u) / 64` for
    `u ≤ u₀ + η / 3`. Write `m` for the smoothed minimum as a function of
    `s`. By `min_iteratedDeriv_two_le_iteratedDeriv_two_smoothedMax`
    (negated), `m'' ≤ max F'' 0 = 0`, and `m'` lies between `0` and
    `F' = 1 / (128 * F)`. So `T' = 2 * m * m' ≤ 1 / 64` and
    `2 * s * T'' ≤ 4 * s * m' ^ 2 ≤ s / (64 * (s - u)) ≤ 1 / 64`, and
    `T' + 2 * s * max T'' 0 < 1`, at `s = 0` too; `∂T/∂u < 0` and
    `T' ≥ 0` as above. For `u > u₀ + η` too, `q u` is the constant `c u`
    on `Icc 0 R_q ⊇ Icc 0 (√σ)`, so `T u = c u ^ 2` there.

    *Lemmas.*
    - `isConvexShapeOverRAt_sqrt_comp_sq` (`Surround/ConvexShape/Basic.lean`):
      for `T` `C²` at `s = R ^ 2` with `0 < R`, `0 < T s` and
      `deriv T s + 2 * s * max (iteratedDeriv 2 T s) 0 < 1`,
      `IsConvexShapeOverRAt (fun R ↦ √(T (R ^ 2))) R`. With
      `ρ ^ 2 = T (R ^ 2)` the three inequalities of
      `isConvexShapeOverRAt_iff` become `T' < 1`,
      `T * (1 - T' - 2 * s * T'') + s * T' ^ 2 * (1 - T') > 0` and
      `T * (1 - T' - 2 * s * T'') + 2 * s * T' ^ 2 > 0`. Standard leaves
      (`T = (s - u) / 64`), cylinders and lines `a + b * s` with
      `0 ≤ b < 1` are cases; it gives the criterion over `R` of the leaves
      near the axis.
    - `isConvexShapeAt_iff_isConvexShapeOverRAt` (same file): if `χ` is
      `C²` at `r` with `0 < deriv χ r`, and `ρ (χ x) = x` for `x` near
      `r`, then `IsConvexShapeAt χ r ↔ IsConvexShapeOverRAt ρ (χ r)`. With
      `ρ' = 1 / χ'` and `ρ'' = -χ'' / χ' ^ 3`, the two inequalities of
      `isConvexShapeAt_iff` become the first two of
      `isConvexShapeOverRAt_iff`, which imply the third.
    - `exists_contDiff_shapeLevel_overS` (`Surround/ShapeFoliation/Level.lean`),
      the level function of leaves `t = T u s`: for `T` smooth on
      `Ioo u₀ u₁ ×ˢ Ioo s₁ s₂` with `∂T/∂u < 0` there, a `φ` with
      `φ (s, T u s) = -u`, smooth at those points, with
      `∂φ/∂t = -1 / ∂T/∂u > 0` and `∂φ/∂s = ∂T/∂s / ∂T/∂u`, and, where
      moreover `0 < T u s` and `T' + 2 * s * max T'' 0 < 1`, with the Levi
      form of `φ ∘ shape` positive on the complex tangents of its level at
      each `p` with `shape p = (s, T u s)`. The map `(u, s) ↦ (s, T u s)`
      is a local diffeomorphism where `∂T/∂u ≠ 0`, also at `s = 0`, unlike
      `(u, R) ↦ (R ^ 2, ρ u R ^ 2)` of `exists_contDiff_shapeLevel_overR`;
      the Levi form comes from `isStrictlyPlurisubharmonicAt_shape`
      applied to `t - T u s` and
      `isLeviPosLevelAt_comp_shape_of_fderiv_eq_smul`. On `R > 0` the level
      is `exists_contDiff_shapeLevel_overR`, and the two agree where both
      apply, being `-u` on the same leaves.
  - `exists_modelHandle_exterior` (Theorem 4.2 (i)–(iii), with `Σ''` for
    `Σ`): there are `δ ∈ Ioo 0 γ` and a shape `χ` with
    `IsSurroundShape χ δ γ 64` (`Surround/SpecialShape.lean`; the
    properties that `exists_convexShape_surround` gives, but standard of
    slope `64`, that theorem's shape for `a = 64`), so that its `Σ` agrees
    with the leaf `1` on `{p | γ ^ 2 ≤ t p}`, a `δ' ∈ Ioo 0 δ` and the `Σ'` of
    issue 14d4's paragraph on the corner (the leaf `1` of
    `exists_shapeFoliation_cylinder`, `δ' = ρ 1 0`), a `δ₁ > δ'`, a
    height `t₁` with `δ₁ ^ 2 < t₁ < γ ^ 2` and a smooth `G : ℝ → ℝ`,
    `64 * t` on `Iic t₁` and `a * t` on `Ici (γ ^ 2)`, and the following.
    The hypersurface is
    `Σ'' = {p ∈ Σ' | t p ≤ t₁} ∪ {p | t₁ ≤ t p ∧ s p = G (t p) + 1}`:
    the leaf `1` up to the height `t₁`, then the graph of `G + 1`, which
    is the level `-1` of `Ψst` on `{p | γ ^ 2 ≤ t p}`. Its closed outside
    is
    `Ωext = {p | t p ≤ t₁ ∧ ρ 1 (√(s p)) ≤ √(t p)} ∪ {p | t₁ ≤ t p ∧ s p ≤ G (t p) + 1}`,
    and on `Ωext` there is a continuous
    `Ψ = H ∘ shape`, with `Ψ = Ψst` on `Ωext ∩ {p | γ ^ 2 ≤ t p}` and
    `Ψ p = -1 ↔ p ∈ Σ''` for `p ∈ Ωext`, smooth on `Ωext` with
    `∂H/∂t > 0` and
    `∂H/∂s ≤ 0`, such that `g ∘ Ψ` is strictly plurisubharmonic on
    `Ωext ∩ K` for each compact `K` and a `g` as in the lemma of
    `Hypersurface.lean`, and `Ψ` is a function of `t` alone on
    `Ωext ∩ {p | s p ≤ 1 ∧ t p ≤ δ₁ ^ 2}`. The hypersurface cannot be
    `Σ'` itself unless `a = 64`: `Σ'` is the standard level
    `s = 64 * t + 1` on `{p | γ ^ 2 ≤ t p}`, where `Ψst = -1` is
    `s = a * t + 1`. Below
    the leaf `χ (-8 * δ)`, which the family does not sweep, `Ψ` is
    `64 * t - s`, the value on the standard leaves
    `s = 64 * t + ℓ * |ℓ|` with `ℓ < -8 * δ` (whose foliation level is
    `√(64 * t - s)`), continued by the interpolation towards `Ψst`.
    The proof: the shapes of `exists_convexShapeFamily_surround` (with a
    smaller `γ'` for `γ`) continued by the levels of the separable
    interpolation above, which replaces Proposition 3.26,
    and `exists_shapeFoliation_cylinder` for Proposition 3.25, which
    smooths the family by `exists_shapeFoliation_bounded_below` (over
    `r`, in `u`);
    `Ψ` is `-u` on its leaf `u`, smooth by
    `exists_contDiff_shapeLevel_overR` on `R > 0` and by
    `exists_contDiff_shapeLevel_overS` near the axis, and `Σ'` is its
    leaf `1`, the smoothed leaf `ψ 1` beyond its crossing, not `χ 1`.
    With `G` the `g` of
    `eventually_exists_contDiff_isStrictlyPlurisubharmonicAt_sub_shape_fst`,
    `64 * t` up to `t₁ = t₀`, and a height `θ` with `γ' ^ 2 < θ < t₀`,
    `Ψ` is `glueShapeLevel H G _ θ ∘ shape`, whose clauses at each
    point are `contDiffAt_glueShapeLevel`: from `θ` on it is
    `G t - s`, and on `{p | θ ≤ t p ≤ t₁}` both pieces of `Σ''` are the
    standard level `s = 64 * t + 1`, as the leaf `1` is standard where
    `γ' ^ 2 ≤ t`.
    The `χ` of the statement is `χ 1` of
    `exists_convexShapeFamily_surround` at the same `δ`, and the leaf
    `1` agrees with its `Σ` on `{p | γ ^ 2 ≤ t p}`, where both are the
    standard level `s = 64 * t + 1`; `δ₁` is the radius `ρ u₁ 0 > δ'`
    of the leaf `u₁` of the `u₁` clause.
  - `exists_modelHandle_collar` (Corollary 4.3): for small `σ > 0`, the
    same on an open `Ω ⊇ Ωext` with values in `Ioi (-1 - σ)`, and a
    smooth increasing `f` with `f (Ψ p) = √(t p)` on
    `Ω ∩ {p | t p ≤ δ' ^ 2 ∧ s p ≤ 1}`. Near the cylinder the leaves
    are the cylinders `r = c ℓ`, so `Ψ` there is a function of `t`, and
    continuing that function inside gives `f`; elsewhere the family is
    continued past `ℓ = 1`.
  - `exists_modelSurround` (Corollary 4.4 for `t = 1`): for `1 < a` and
    `γ ∈ Ioo 0 1` there are `δ ∈ Ioo 0 γ`, a smooth `Ψ : V → ℝ` of the
    form `H ∘ shape` with `∂H/∂t > 0` and `∂H/∂s ≤ 0` where `t > 0`,
    and a smooth `g : ℝ → ℝ` with `0 < deriv g`,
    `0 ≤ iteratedDeriv 2 g`, such that `g ∘ Ψ` is strictly
    plurisubharmonic at every point of `V`, `Ψ = Ψst` on
    `{p | γ ^ 2 ≤ t p ∨ (1 + γ) ^ 2 ≤ s p}`, `Ψ = -1` on
    `{p | t p = δ ^ 2 ∧ s p ≤ 1}` and `Ψ < -1` on
    `{p | t p < δ ^ 2 ∧ s p ≤ 1}` (so the image of `closedBall 0 1`
    under `modelDisc k m` lies in `{Ψ < -1}`), `-1` is a regular value
    of `Ψ`, and near `{p | t p = 0}` the function `Ψ` is `e ∘ Ψst` for
    a smooth `e` with `0 < deriv e` everywhere (target equivalent, the
    book's (iii)); issue 14e needs the positive derivative for the
    nondegeneracy of `ι 0`. Its
    `δ` is the `ρ 1 0` of `exists_modelHandle_collar_level`, applied
    with a smaller `γ_e` (step 1 of the route), and its level `-1`
    is the `Σ''` of `exists_modelHandle_exterior`. The
    homotopy `Ψ_t` of the book's Corollary 4.4 is not stated: the
    statements of issues 14d and 14e need only its end, and the book's
    homotopy serves its Theorem 8.5, which the design does not state.
    This is the model that issue 14d implants: with `a = 2`,
    `1 + Ψ` agrees with `modelLevel k m` where `Ψ = Ψst`.

    *Route.* The surround is `Ψst` glued to the collar by a smoothed
    maximum (step 6); no leaves inside `Σ''` are built.
    1. *Where `Ψ = Ψst` comes from.* Apply
       `exists_modelHandle_collar_level` with some `γ_e ∈ Ioo 0 γ` in
       place of `γ`, and a `σ > 0`, such that
       `max 64 a * γ_e ^ 2 + σ < 2 * γ`; then
       `1 + max 64 a * γ_e ^ 2 + σ < (1 + γ) ^ 2`. On
       `{p | γ_e ^ 2 ≤ t p}`, which contains `{p | γ ^ 2 ≤ t p}`, the
       collar function is `Ψst` already. The inside of `Σ''` there is
       `{Ψst < -1}`, as `G t = a * t` from `γ_e ^ 2` on, so `Ψ = Ψst` on
       `{p | γ ^ 2 ≤ t p}` holds once the inside function is `Ψst`
       there. Below the height `γ_e ^ 2`, every point of `Ωext` has
       `s ≤ max 64 a * γ_e ^ 2 + 1`. Where `t ≤ t₁` it has
       `ρ 1 (√s) ≤ √t`: if `64 * γ' ^ 2 + 1 ≤ s`, the clause on standard
       leaves at `u = 1` turns this into `s ≤ 64 * t + 1`, and otherwise
       `s < 64 * γ' ^ 2 + 1 < 64 * t₁ + 1`. Where `t₁ ≤ t < γ_e ^ 2` it
       has `s ≤ G t + 1`, and `G t ≤ max 64 a * t` for `t ≥ 0`. The
       same argument, with the leaf `u₃ < 1 + σ` and the graph
       `s = G t + u₃` that bound the collar `Ω` in the proof of
       `exists_modelHandle_collar_level`, gives
       `s < max 64 a * γ_e ^ 2 + 1 + σ` on `Ω` below `γ_e ^ 2`. So
       neither `Ωext` nor `Ω` meets
       `{p | (1 + γ) ^ 2 ≤ s p ∧ t p < γ_e ^ 2}`: there `Ψ` is the inside
       function, which must be `Ψst`, so `e = id` on the values that
       `Ψst` takes there. `exists_modelHandle_collar_level` states the
       bound on `Ω`. The `G` that
       `eventually_exists_contDiff_eqOn_mul_Iic_eqOn_mul_Ici` builds is
       `t ↦ t * (b + (a - b) * ψ t)` with `0 ≤ ψ ≤ 1`, so it lies between
       `min a b * t` and `max a b * t` for `t ≥ 0`. That lemma and
       `exists_modelHandle_collar_level` state this bound (step 7).
    2. *One `g`.* `Ψst` is strictly plurisubharmonic at every point
       (`isStrictlyPlurisubharmonicAt_modelHandle`, as `1 < a`), so
       `g ∘ Ψst` is too for every `C²` function `g` with `0 < g'` and
       `0 ≤ g''`: by `re_manifoldLeviForm_scalar_comp_apply_self`, its
       Levi form is `g'` times that of `Ψst` plus `g''` times a square.
       By step 1, `Ψ ≠ Ψst` only on the bounded set
       `{p | t p < γ ^ 2 ∧ s p < (1 + γ) ^ 2}`, whose closure `K` is
       compact. If `Ψ` is smooth with `IsLeviPosLevelAt Ψ` at every
       point (which holds wherever `Ψ = Ψst` nearby), then
       `exists_isStrictlyPlurisubharmonicAt_comp_of_isCompact` on `K`
       gives a `C ≥ 0`, and `g x = exp ((C + 1) * x) / (C + 1)` serves:
       it is smooth on `ℝ`, with `deriv g x = exp ((C + 1) * x) > 0` and
       `iteratedDeriv 2 g = (C + 1) * deriv g`, at least `C * deriv g`
       and `0`. Off `K`, `Ψ = Ψst` on a neighbourhood of each point, so
       `g ∘ Ψ` is strictly plurisubharmonic there as well. So any such
       `Ψ` needs only `IsLeviPosLevelAt` at each point. The `Ψ` of
       step 6 comes with its `g` already, so it does not use this step.
    3. *A bound on the inside leaves (a necessary condition).* Take a
       level `c` with `-(1 + γ) ^ 2 < c < e 0`. By step 1 `e = id` on
       `Iic (-(1 + γ) ^ 2)`, so its leaf meets `{p | t p = 0}` where
       `s = -e⁻¹ c < (1 + γ) ^ 2`, and at the height `γ ^ 2` it lies on
       the line `s = a * t - c`: between the two its `s` grows by
       `e⁻¹ c - c`, which tends to `-e 0 > 1` as `c` tends to `e 0`.
       Write the leaf, where it is a graph, as `R = χ r` (`R = √s`,
       `r = √t`) with `IsConvexShapeAt χ` at each point. By
       `isConvexShapeAt_iff`, `0 < deriv χ` and
       `iteratedDeriv 2 χ > -deriv χ ^ 3 / r`, so `-1 / (2 * deriv χ ^ 2)`
       grows faster than `-log r`. Hence if the slope is at least `D` at
       `r₀` and at most `d` at `r₁ > r₀`, then
       `1 / d ^ 2 - 1 / D ^ 2 < 2 * log (r₁ / r₀)`. At `r = γ` the leaf is
       standard, of slope `a * γ / R ≤ a * γ`. A leaf with slope below
       `2 * a * γ` on all of `[0, γ]` moves `R` by less than
       `2 * a * γ ^ 2`, too little for the growth of `s` above once `γ`
       is small; so the leaves near the level `e 0` have a point of
       slope at least `2 * a * γ`, or a piece where `t` is constant, at a
       radius `r₀` with `log (γ / r₀) > 3 / (8 * a ^ 2 * γ ^ 2)`. The
       inside leaves thus run nearly along cylinders far below `γ` and
       turn up as slowly as Struwe's shapes, at the scale that the
       exterior already has (the `K ≥ exp (4 / d ^ 2)` of
       `isConvexShapeAt_struweShape`, and `δ' ≤ δ / 32`). This scale is
       the book's, so it does not by itself conflict with the margin of
       `exists_modelSurround_margin`.
    4. *(P1) is out of reach for `a < 64`.* The level `-1` of `Ψ`
       is the `Σ''` of `exists_modelHandle_exterior`. At the height
       `t₁` it contains the points with `s = G t₁ + 1 = 64 * t₁ + 1`,
       as `G = 64 * t` on `Iic t₁`. With the `γ_e` of step 1 these
       points lie in `H γ = {p | t p ≤ γ ^ 2 ∧ s p ≤ (1 + γ) ^ 2}`:
       `t₁ < γ_e ^ 2 < γ ^ 2` and
       `64 * t₁ + 1 < (1 + γ) ^ 2`. There `Ψst = (a - 64) * t₁ - 1`,
       which is below `-1 = Ψ` once `a < 64`. So no `Ψ` that extends
       the collar's satisfies `Ψ ≤ Ψst` on `H γ` for `a < 64`, and
       issue 14d takes `a = 2`. (P1) would need standard leaves of
       slope at most `a` in `exists_shapeFoliation_cylinder` and
       `exists_modelHandle_exterior`, in place of `64`; the route does
       not state it, and the *Decision* under issue 14d does not need
       it.
    5. *The clauses on the core.* They follow from two properties of
       the glued `Ψ = H ∘ shape`: `∂H/∂t > 0` where `t > 0`, which the
       statement asks anyway, and `Ψ < -1` at every point off `Ωext`.
       Take `δ = δ' = ρ 1 0`. By the `u₁` clause the leaf `1` is the
       cylinder `√t = δ'` over `s ≤ 1`, and `δ' ^ 2 < δ₁ ^ 2 < t₁`, so
       `{p | t p = δ' ^ 2 ∧ s p ≤ 1}` lies in `Σ''` and `Ψ = -1` there
       by the clause of `exists_modelHandle_exterior` on its level
       `-1`. For fixed `s`, `t ↦ H (s, t)` is continuous on `Ici 0` and
       strictly increasing, so `Ψ < -1` on
       `{p | t p < δ' ^ 2 ∧ s p ≤ 1}`; at the origin this gives
       `e 0 < -1`. The level `-1` of `Ψ` is `Σ''`, by the same clause
       and the second property. On `Σ''`, `t ≥ δ' ^ 2 > 0`: on the leaf
       `1`, `ρ 1` does not decrease in `R`, and on the graph part
       `t ≥ t₁`. So `fderiv_comp_shape_ne_zero` makes `-1` a regular
       value. What the glued function must give is then: smoothness
       and strict plurisubharmonicity after some `g`, the signs of
       `∂H/∂t` and `∂H/∂s`, values below `-1` off `Ωext`, the form
       `e ∘ Ψst` near `{p | t p = 0}`, and `Ψst` where step 1 says.
    6. *The glue.* Step 1 uses `exists_modelHandle_collar_level`, not
       `exists_modelHandle_collar`: the open set of the latter has the
       closed set `{s ≤ 1, t ≤ e}` taken out, and on the boundary
       `{t = e, s ≤ 1}` that this leaves, `Hc` (the collar's
       `H ∘ shape`) is `H (0, e)`, above `-u₃`. The open set
       `Ω = shape ⁻¹' Ω₀` of the former is bounded by the leaf `u₃` and
       the graph `s = G t + u₃`, where `H` is continuous with value
       `-u₃`. So it has these properties, which its statement exports
       with `Ω₀`: there is `u₃ ∈ (1, min u₂ (1 + σ))`, `u₂` being the
       top of the range of leaves, such that
       (a) on the quadrant `{0 ≤ s, 0 ≤ t}`, `H` is continuous at each
       point of the closure of `Ω₀` and equals `-u₃` on its frontier, so
       that for every `c > -u₃` the set `{p ∈ Ω | c ≤ Hc p}` is closed
       in `V`; (b) `ρ u₃ 0 ^ 2 < t` on `Ω`; (c) every `p` with
       `γ ^ 2 ≤ t p` and `s p < a * t p + u₃` lies in `Ω`. All three
       hold for the `Ω₀` of the proof (with `γ_e` for `γ`), the frontier
       consisting of the leaf `u₃` up to `t₀` and the graph from `θ` on.
       Write `μ = max 64 a * γ_e ^ 2 + 1 + σ`. By step 1, `s < μ`, so
       `-μ < Ψst`, on `Ω` below `γ_e ^ 2`, and `μ < (1 + γ) ^ 2`. Where
       `t ≤ γ_e ^ 2`, `Ψst ≤ a * γ_e ^ 2`.
       - Pick `c₀ ∈ (-u₃, -1)` and `η, ε > 0` with
         `c₀ + η < -1 - ε`, and the width `d > 0` of the smoothed
         maximum. The set `K = {p ∈ Ω | c₀ ≤ Hc p ∧ t p ≤ γ_e ^ 2}` is
         compact (closed by (a), bounded since `s < μ` on it), so
         `exists_isStrictlyPlurisubharmonicAt_comp_of_isCompact` gives
         `C` for `Hc` on `K`. Take `g₀ x = κ + λ * exp ((C + 1) * x)`,
         with `λ > 0` so large that
         `g₀ (-1 - ε) - g₀ (c₀ + η) ≥ a * γ_e ^ 2 + μ + 2 * d` and
         `g₀ (-1) - g₀ (-1 - ε) > d / 2` (both differences are `λ` times
         a positive number), and `κ` such that `g₀ (c₀ + η) = -μ - d`.
         Then `g₀ ∘ Hc` is strictly plurisubharmonic on `K`, and on
         `Ω ∩ {p | γ_e ^ 2 < t p}`, where `Hc = Ψst` nearby; so on all of
         `V' = {p ∈ Ω | c₀ < Hc p}`.
       - Glue `Ψst` on `V` and `g₀ ∘ Hc` on `V'` by
         `exists_isStrictlyPlurisubharmonicAt_glue` (the form on a complex
         normed space of `exists_isManifoldStrictlyPlurisubharmonicAt_glue`),
         with width `d`. Its condition holds at the frontier of `V'`:
         there `Hc = c₀` by (a), so nearby points of `V'` have
         `g₀ ∘ Hc ≤ -μ - d`, at most `Ψst - d`, by the bound on `Ψst`
         below `γ_e ^ 2` and as `Ψst = Hc > -μ` above. The result `F` is
         strictly plurisubharmonic on `V`, equal to `Ψst` off `V'` and to
         `smoothedMax d Ψst (g₀ ∘ Hc)` on `V'`. So `F = F̃ ∘ shape`,
         where `F̃ q` is `smoothedMax d (a * q.2 - q.1) (g₀ (H q))` for
         `q ∈ Ω₀` with `c₀ < H q` and `a * q.2 - q.1` otherwise. At the
         points of the quadrant `F̃` is smooth: inside `Ω₀` by the
         collar's clauses, and near the frontier of `{c₀ < H}` by (a),
         as `F̃ = a * q.2 - q.1` there.
       - On the real line, `h x = smoothedMax d x (g₀ x)` for `c₀ < x`
         and `h x = x` otherwise is smooth (`smoothedMax_eq_left` near
         `c₀`), with `h' > 0` (`hasDerivAt_smoothedMax_weighted`: its
         slope is a convex combination of `1` and `g₀'`) and `h'' ≥ 0`
         (`iteratedDeriv_two_smoothedMax_nonneg`), `h = id` on
         `Iic (c₀ + η)`, and `h = g₀` on `Ici (-1 - ε)`. Indeed
         `g₀ - id` is convex, at most `-d` at `c₀ + η` and at least
         `d` at `-1 - ε`, hence at least `d` beyond it. So `h` is a
         smooth increasing bijection of `ℝ`, with a smooth inverse. Let
         `Ψ = h⁻¹ ∘ F`, of the form `H ∘ shape` with `H = h⁻¹ ∘ F̃`,
         `e = h⁻¹` and `g = h`: then `g ∘ Ψ = F` is strictly
         plurisubharmonic, and `0 < deriv g`, `0 ≤ iteratedDeriv 2 g`,
         so step 2 is not needed for this `Ψ`.
       - Then `Ψ = Hc` where `Hc ≥ -1 - ε`, as both `F` and `h` give
         `g₀ ∘ Hc` there: below `γ_e ^ 2`,
         `Ψst ≤ a * γ_e ^ 2 ≤ g₀ (-1 - ε) - d`, and above it `Ψst = Hc`
         and `g₀ - id ≥ d` on `Ici (-1 - ε)`. So `Ψ = Hc` on `Ωext`,
         with all of the clauses of the collar. Where `t ≥ γ_e ^ 2`,
         `F = h ∘ Ψst`: off `Ω` there `Ψst ≤ -u₃ < c₀` by (c). So
         `Ψ = Ψst`. On `{p | (1 + γ) ^ 2 ≤ s p ∧ t p < γ_e ^ 2}`, which
         misses `Ω`, `F = Ψst < -1 - σ < c₀`, so `Ψ = Ψst`. Below the
         height `ρ u₃ 0 ^ 2`, `F = Ψst` by (b), so `Ψ = e ∘ Ψst`.
       - `∂H/∂t > 0` and `∂H/∂s ≤ 0`: the slope of the smoothed maximum
         is a convex combination of those of `Ψst` and `g₀ ∘ Hc`. `Ψ`
         is `< -1` off `Ωext`: off `V'` below `γ_e ^ 2`,
         `F = Ψst ≤ a * γ_e ^ 2 < g₀ (-1) = h (-1)`; on `V'` where
         `Hc < -1 - ε`, `F ≤ max Ψst (g₀ ∘ Hc) + d / 2 < g₀ (-1)` by
         `smoothedMax_le_max_add` and the second condition on `λ`;
         elsewhere `Ψ = Hc < -1` or `Ψ = Ψst < -1`. Step 5 then gives
         the clauses on the core.

       The leaves of `Ψ` of levels just below `e 0` leave the axis along
       lines `s = a * t + s₀` and then follow leaves of the collar, whose
       cylinder pieces are the pieces of constant `t` that step 3
       allows.
    7. *Building issues.* Two, in `Surround/ModelHandle/`.
       - The bounds that steps 1 and 6 use, added to existing
         statements: `G t` between `min a b * t` and `max a b * t` for
         `t ≥ 0` in `eventually_exists_contDiff_eqOn_mul_Iic_eqOn_mul_Ici`
         (`Basic.lean`) and in `exists_modelHandle_collar_level`
         (`Collar.lean`); and in the latter, the bound
         `s < max 64 a * γ ^ 2 + 1 + σ` on `Ω` below `γ ^ 2` and the
         properties (a)–(c) of `Ω`, with `u₃`, in step 6. It updates
         the uses of these statements.
       - `exists_modelSurround` (issue #9007), by steps 1, 5 and 6,
         blocked by the first.

- `Surround/ModelMargin.lean` (issue 14d8): the margin of §4.7 that the
  move onto a manifold (issue 14d15a) needs. With the normalized modulus
  of the book's (3.10), the statement is
  `exists_modelSurround_margin`: there are `c > 0`, `N : ℕ` and
  `γ₁ ∈ Ioc 0 1`, depending on `a`, `k`, `m` only, such that for every
  `γ ∈ Ioo 0 γ₁` the `Ψ` and `g` of `exists_modelSurround` can be chosen
  with `IsLeviPosLevelAt Ψ p` and
  `c * γ ^ N * max ‖fderiv ℝ (fderiv ℝ Ψ) p‖ ‖fderiv ℝ Ψ p‖ * ‖v‖ ^ 2 ≤
  (leviForm Ψ p v v).re` for all `p` with `t p ≤ γ ^ 2` and
  `s p ≤ (1 + γ) ^ 2`, and all `v` with `fderiv ℝ Ψ p v = 0` and
  `fderiv ℝ Ψ p (Complex.I • v) = 0`. This is a margin of `Ψ` on the
  complex tangencies of its levels, measured by the derivatives of `Ψ`
  itself; `g` does not enter it (*The route past the points of slope
  one (#12632)* below says why). Issue 14d20 calls this `N` `N₀`.
  Its steps are the quantitative
  versions of the above: Proposition 4.30 (the margin conditions
  (4.15)–(4.20) on a shape), Lemma 4.31 (Struwe's solutions),
  Lemma 4.32 (a), (b), (e) (the shapes `S`, `Q`, `L`), Propositions 4.33
  and 4.34, and the book's Proposition 3.38 in shape form (a defining
  function of a convex shape with a margin). The book reaches
  `‖J - i‖_{C²} ≤ c γ ^ 12` in (4.1), from a margin `c γ ^ 6` on each
  shape (proof of Proposition 4.33). The statement keeps `N`
  existential: issue 14d20 needs only some fixed power of `γ`, and it
  takes the order of the chart of issue 14d13 to be `N + 2` once `N` is
  known.

  *Why a fixed power of `γ`.* No property simpler than this margin serves
  issues 14d15a and 14d20; the one weakening allowed is that the margin
  need only hold for small `γ`, which the `γ₁` above records.
  - In 14d20 the chart `Φ` is chosen (its step 2) before `γ`, and must
    not depend on it: `Φ ∘ modelDisc k m = ι`, with differential along
    the core the complex-linear extension of `dι` on the first factor.
    A holomorphic change of `Φ` that keeps these can rescale the `w`
    directions (`(z, w) ↦ (z, λ • w)`) but not the imaginary directions
    of the first factor, which `ι` fixes to first order. So the tube
    `H γ` is not made thinner by a change of chart, and `Φ '' H γ ⊆ U`
    for a small `U` forces `γ` to be small.
  - With `Φ` fixed, the error of 14d14 on `H γ` is at most
    `C * γ ^ (N' - 1) * max ‖D²u p‖ ‖Du p‖ * ‖v‖ ^ 2`, where `N'` is the
    order of `Φ` and `C` depends on `Φ` only (the proof of
    `isManifoldStrictlyPlurisubharmonicAt_comp_modelChart_symm`). For
    each `γ` compactness gives some margin `m γ > 0` of `Ψ` on the
    tangencies in `H γ`, but the error lies below `m γ` for small `γ`
    only if `m γ` is at least `c * γ ^ N` with `N + 1 < N'`. A chart holomorphic to
    infinite order along the core does not help: the constant `C` of
    each order depends on the order, so no choice of `N'` absorbs a
    margin that decays faster than every power.
  - The margin need not hold for `γ` near `1`: 14d15a gives its
    conclusion only for `γ < γ₀`, and 14d20 takes `γ` below both `γ₀`
    and `γ₁`. Asking it on all of `Ioo 0 1` would make the building
    issue prove a bound on handles that no step uses.
  So the statement stays a margin `c * γ ^ N` relative to
  `max ‖D²u‖ ‖Du‖`, the quantity that the error of 14d14 is
  proportional to.

  *The reduction to bounds on `Ψ` and `g`.* On the routes of #12103,
  the proof of `exists_modelSurround_margin` produced `Ψ` and `g` and
  then read the margin off bounds on them, by the book's Proposition
  3.38 in the following form for a complex normed space `V`. *The route
  past the points of slope one (#12632)* no longer does so (see the end
  of this paragraph). The reduction goes in a new file
  `Analysis/Complex/LeviForm/ScalarComp.lean`, in the namespace
  `TauCeti` (the Levi form is Tau Ceti's), and is issue 14d8a. Let
  `Ψ : V → ℝ` be `C²` at `p`, `g : ℝ → ℝ` be `C²` at `Ψ p`, and write
  `g₁ = deriv g (Ψ p)`, `g₂ = iteratedDeriv 2 g (Ψ p)`,
  `Q v = fderiv ℝ Ψ p v ^ 2 + fderiv ℝ Ψ p (Complex.I • v) ^ 2`.
  - `TauCeti.re_leviForm_scalar_comp_apply_self`: the normed-space form
    of the manifold lemma of the same name in
    `Geometry/Manifold/Complex/LeviForm.lean`,
    `(leviForm (g ∘ Ψ) p v v).re = g₁ * (leviForm Ψ p v v).re + g₂ / 4 * Q v`.
    It follows from `re_leviForm_apply` and Tau Ceti's
    `fderiv_fderiv_scalar_comp_apply`, and gives the manifold lemma.
  - `TauCeti.mul_mul_norm_sq_le_re_leviForm_scalar_comp`: if
    `0 ≤ g₁`, `K * g₁ ≤ g₂` and
    `∀ v, μ * ‖v‖ ^ 2 ≤ (leviForm Ψ p v v).re + K / 4 * Q v`, then
    `g₁ * μ * ‖v‖ ^ 2 ≤ (leviForm (g ∘ Ψ) p v v).re` for all `v`. With
    `0 < μ` and `0 < g₁` this gives `IsStrictlyPlurisubharmonicAt` of
    `g ∘ Ψ` at `p`, through `isStrictlyPlurisubharmonicAt_iff`.
  - `TauCeti.div_mul_max_norm_le_re_leviForm_scalar_comp`: if moreover
    `0 ≤ μ` and `|g₂| ≤ K' * g₁`, then for all `v`,
    `μ / (‖fderiv ℝ (fderiv ℝ Ψ) p‖ + K' * ‖fderiv ℝ Ψ p‖ ^ 2 + ‖fderiv ℝ Ψ p‖) *
    max ‖fderiv ℝ (fderiv ℝ (g ∘ Ψ)) p‖ ‖fderiv ℝ (g ∘ Ψ) p‖ * ‖v‖ ^ 2 ≤
    (leviForm (g ∘ Ψ) p v v).re`. By `norm_fderiv_scalar_comp` and
    `norm_fderiv_fderiv_scalar_comp_le` (`Analysis/Calculus/FDeriv/Comp.lean`,
    for `𝕜 = ℝ`) the maximum is at most `g₁` times the denominator `B`,
    so the left side is at most `g₁ * μ * ‖v‖ ^ 2` when `B > 0`; when
    `B ≤ 0` the factor `μ / B` is at most `0`, and the right side is at
    least `0` by the previous lemma. No other hypothesis is needed:
    the constants may have any sign once these hold, and `V` may be `0`.

  Issue 14d8a is blocked by issue 13 only, and is about 150 lines. Then
  the rest of 14d8 needs, for each small `γ`, a `Ψ` and `g` as in
  `exists_modelSurround` with `μ`, `K` and `K'` as above at each point
  of `H γ`, and bounds on `‖DΨ‖` and `‖D²Ψ‖` there, all polynomial in
  `γ` (`μ` from below, the others from above); the design of that route
  is #12103. *The route past the points of slope one (#12632)* drops
  `g`, `K` and `K'` from 14d8: it needs only the margin `ε * Hₜ` on the
  tangencies and the bounds on `‖DΨ‖` and `‖D²Ψ‖`. 14d8a stays as it
  is.

  *The margin of a level function `H ∘ shape` (#12115).* Both routes
  of #12103 read the input of 14d8a off the leaves of `Ψ = H ∘ shape`,
  in two steps: a margin on the complex tangencies of the levels gives
  `μ` and `K` at `p` (the book's Proposition 3.38 in quantitative
  form), and the margin on the tangencies is read off the 2-jet of `H`
  at `q = shape p` (Proposition 4.30, the conditions (4.15)–(4.20), in
  the shape coordinates). Write `Hₛ`, `Hₜ`, `Hₛₛ`, `Hₛₜ`, `Hₜₜ` for the
  partial derivatives of `H` at `q`, as in
  `re_leviForm_comp_shape_apply_self`, `(s, t) = q`, and, where
  `Hₜ ≠ 0`, `c = -Hₛ / Hₜ` (the slope `dt/ds` of the leaf through `q`)
  and `κ = (Hₛₛ + 2 * c * Hₛₜ + c ^ 2 * Hₜₜ) / Hₜ` (minus its second
  derivative, see below).
  - *From the tangencies to all vectors.* In
    `Analysis/Complex/LeviForm/ComplexTangent.lean`, next to
    `IsLeviPosLevelAt`, for any complex normed space `V`, `f : V → ℝ`
    and `x`, with `ℓ = fderiv ℝ f x`, `D = ‖fderiv ℝ (fderiv ℝ f) x‖`
    and `Q v = ℓ v ^ 2 + ℓ (Complex.I • v) ^ 2`:
    `TauCeti.div_four_mul_norm_sq_le_re_leviForm_add_of_tangent`: if
    `ℓ ≠ 0`, `0 < m` and `m * ‖v‖ ^ 2 ≤ (leviForm f x v v).re` for
    every `v` with `ℓ v = 0` and `ℓ (Complex.I • v) = 0`, then for all
    `v`, `m / 4 * ‖v‖ ^ 2 ≤ (leviForm f x v v).re + K / 4 * Q v` with
    `K = 8 * (m + D + D ^ 2 / m) / ‖ℓ‖ ^ 2`. This is the hypothesis of
    `TauCeti.mul_mul_norm_sq_le_re_leviForm_scalar_comp` with
    `μ = m / 4`. No smoothness is needed, since the Levi form is that
    of `fderiv ℝ (fderiv ℝ f) x`. Proof: `λ = StrongDual.extendRCLike ℓ`
    is complex linear with `Q v = ‖λ v‖ ^ 2` and real part `ℓ`, so its
    norm is at least `‖ℓ‖`, and some `n` has `λ n = 1` and
    `‖n‖ ≤ 2 / ‖ℓ‖`. Then `v = (v - λ v • n) + λ v • n`, the first
    summand is a complex tangency, and the second has norm squared at
    most `4 * Q v / ‖ℓ‖ ^ 2`. The cross terms of the real part of the
    Levi form are at most `D / 2` times the product of the norms (as in
    `ContinuousLinearMap.abs_re_leviForm_toBilinForm_apply_self_le`),
    and `‖v‖ ^ 2 ≤ 2 ‖v_T‖ ^ 2 + 2 ‖v_N‖ ^ 2` and Young's inequality
    give the constant. It is a quantitative form of the step of
    `exists_isStrictlyPlurisubharmonicAt_comp_of_isCompact` that
    `eventually_forall_re_manifoldLeviForm_add_mul_pos` does by
    compactness of the unit sphere, and needs no finite dimension.
  - *Bounds on `DΨ` and `D²Ψ`.* In `Surround/Shape/Basic.lean`, for `H`
    differentiable (`C²` for the second) at `shape p`:
    `norm_fderiv_comp_shape_le`:
    `‖fderiv ℝ (H ∘ shape) p‖ ≤ 3 * (√s * |Hₛ| + √t * |Hₜ|)`;
    `two_mul_max_le_norm_fderiv_comp_shape`:
    `2 * max (√s * |Hₛ|) (√t * |Hₜ|) ≤ ‖fderiv ℝ (H ∘ shape) p‖`, by the
    vectors `(x, 0)` and `(i y, w)` of norm at most `√s` and `√t`, on
    which `ds` and `dt` are `(2 s, 0)` and `(0, 2 t)`;
    `norm_fderiv_fderiv_comp_shape_le`:
    `‖fderiv ℝ (fderiv ℝ (H ∘ shape)) p‖ ≤ 4 * (|Hₛ| + |Hₜ|) +
    8 * (s * |Hₛₛ| + 2 * √(s * t) * |Hₛₜ| + t * |Hₜₜ|)`. The constants
    are for the norm of the product `ℂᵏ × ℂᵐ`, the maximum of the two
    norms: `‖ds‖ ≤ 2 √s`, `‖dt‖ ≤ 2 √(2 t)`, `‖d²s‖ ≤ 2`,
    `‖d²t‖ ≤ 4`. With `fderiv_comp_shape_apply` they are the chain rule
    of order two for `H ∘ shape`.
  - *The predicate.* In a new file `Surround/ConvexShape/Margin.lean`
    (`ConvexShape/Basic.lean` is near the size limit), the structure
    `IsShapeLevelMarginAt (ε : ℝ) (H : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Prop`
    with fields `pos : 0 < Hₜ` and
    `levi : ∀ a b S : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ S → S ≤ q.1 * a →
    (q.2 + c ^ 2 * q.1) * S ≤ q.1 * q.2 * (a + b) →
    ε * (a + b) ≤ (1 - c) * a / 2 + b + κ * S`, with `Hₜ`, `c` and `κ`
    written out through `fderiv ℝ H q` and `fderiv ℝ (fderiv ℝ H) q`.
    It is the Levi form of `H ∘ shape` on a complex tangency, divided by
    `Hₜ`, as `re_leviForm_comp_shape_apply_self_of_fderiv_eq_zero`
    gives it with `a = ‖v.1‖ ^ 2`, `b = ‖v.2‖ ^ 2`, `S = ‖σ‖ ^ 2`, under
    the two Cauchy–Schwarz bounds of that lemma, at least `ε` times
    `a + b`. It is scale-free: it does not change under `H ↦ λ * H + c₀`
    for `λ > 0`, nor under the dilations `(s, t) ↦ (λ s, λ t)`, under
    which `c`, `κ * s` and `κ * t` are invariant. So a leaf near the
    axis at radius `r₀` has the same `ε` as its rescaling to radius
    `1`, which step 3 of the route of `exists_modelSurround` needs.
    Taking `a = 0` shows `ε ≤ 1`. Its API: `IsShapeLevelMarginAt.mono`
    (a smaller `ε`), `IsShapeLevelMarginAt.congr_of_eventuallyEq` (the
    2-jet only), and `isShapeLevelMarginAt_comp_iff`: for `g` `C²` at
    `H q` with `0 < deriv g (H q)`, `g ∘ H` has the same `c` and `κ`,
    since `g''` enters `κ * Hₜ` through `(Hₛ + c * Hₜ) ^ 2 = 0`; so the
    predicate is a property of the leaf through `q`, not of the
    parametrization of the levels.
  - *The margin of `H ∘ shape`.* In the same file.
    `IsShapeLevelMarginAt.mul_norm_sq_le_re_leviForm`: if `H` is `C²`
    at `shape p`, `0 ≤ ε` and `IsShapeLevelMarginAt ε H (shape p)`, then
    `ε * Hₜ * ‖v‖ ^ 2 ≤ (leviForm (H ∘ shape) p v v).re` for every
    complex tangency `v` of `H ∘ shape` at `p`, by
    `re_leviForm_comp_shape_apply_self_of_fderiv_eq_zero` and
    `‖v‖ ^ 2 ≤ ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2`. Then
    `IsShapeLevelMarginAt.div_four_mul_norm_sq_le_re_leviForm_add`: if
    moreover `0 < ε` and `0 < t`, then with `μ = ε * Hₜ / 4` and the
    `K` of the first lemma for `m = ε * Hₜ`, `0 < μ`, the hypothesis of
    14d8a holds at `p`,
    `K ≤ 2 * (ε + Λ + Λ ^ 2 / ε) / (t * Hₜ)` and
    `K ≤ 8 * (ε + Λ + Λ ^ 2 / ε) / (Hₜ * (√s * |c| + √t) ^ 2)`, where
    `Λ = 4 * (1 + |c|) + 8 * (s * |Hₛₛ| + 2 * √(s * t) * |Hₛₜ| +
    t * |Hₜₜ|) / Hₜ` bounds `‖D²Ψ‖ / Hₜ` by the previous bounds, and
    `‖DΨ‖ ≥ 2 √t Hₜ` and `‖DΨ‖ ^ 2 ≥ Hₜ ^ 2 * (√s * |c| + √t) ^ 2` (by
    `two_mul_max_le_norm_fderiv_comp_shape`) give the two bounds. The
    statement keeps `‖DΨ‖ ≤ 3 * Hₜ * (√s * |c| + √t)` and
    `‖D²Ψ‖ ≤ Λ * Hₜ` as conjuncts, so that 14d8a can be
    applied with them. `Λ` is dimensionless, as is `ε`. The ratio of
    the third lemma of 14d8a is then, for `g` with
    `K * g₁ ≤ g₂ = K' * g₁` at `Ψ p`, at least
    `(ε / 4) / (Λ + 9 * K' * Hₜ * (√s * |c| + √t) ^ 2 + 3 * (√s * |c| + √t))`.
    With `0 < g₁`, the second lemma of 14d8a gives
    `IsStrictlyPlurisubharmonicAt (g ∘ Ψ) p` (`0 < μ` holds wherever
    the predicate holds with `ε > 0`). The route of #12632 uses neither
    this nor `K`: 14d8 takes the margin on the tangencies of the first
    lemma, and `‖DΨ‖`, `‖D²Ψ‖` from the conjuncts (its item 2).
  - *The margin of the regular level of `H ∘ shape` (#13190; the book's
    Proposition 4.30).* The chart transfer
    `isManifoldLeviPosLevelAt_comp_modelChart_symm_of_isLeviPosLevelMarginAt`
    (`Surround/ChartLeviForm.lean`) takes `IsLeviPosLevelMarginAt`
    (`Analysis/Complex/LeviForm/ComplexTangent.lean`) as its hypothesis.
    Its bound `A` must dominate `‖Du p‖` and the second derivative of
    `u` on the kernel of `Du p`, but no other second derivative. For
    `u = H ∘ shape` with `Hₜ > 0`, `Du p = Hₜ * (dt - c * ds)`, so on
    that kernel `dt = c * ds`, and the chain rule of order two
    (`TauCeti.fderiv_fderiv_comp_apply` with `φ = shape`) gives, for
    `y`, `z` in it,
    `D²u p y z = Hₜ * (D²t y z - c * D²s y z) + Hₜ * κ * ds y * ds z`:
    the terms `Hₛₛ`, `Hₛₜ`, `Hₜₜ` enter only through `κ`, the
    curvature of the leaf, and the spacing of the levels does not enter
    at all. The identity uses nothing but `Hₜ ≠ 0`, so it holds at every
    `p`, also where `s = 0` (there `ds = 0`) or `t = 0` (there `dt = 0`
    and the kernel is that of `c * ds`, all of the space if `c = 0`).
    - *The second derivative along the level.* In
      `Surround/Shape/Basic.lean`, next to
      `re_leviForm_comp_shape_apply_self_of_fderiv_eq_zero`, with its
      hypotheses (`H` `C²` at `shape p`, `Hₜ ≠ 0`, `Hₛ + c * Hₜ = 0`)
      and `y`, `z` with `fderiv ℝ (H ∘ shape) p y = 0` and
      `fderiv ℝ (H ∘ shape) p z = 0`:
      `fderiv_fderiv_comp_shape_apply_of_fderiv_eq_zero`, the identity
      above with `Hₜ * κ` written as `Hₛₛ + 2 * c * Hₛₜ + c ^ 2 * Hₜₜ`
      and `ds`, `dt`, `D²s`, `D²t` the first and second derivatives of
      `fun q ↦ (shape q).1` and `fun q ↦ (shape q).2` at `p`; and
      `abs_fderiv_fderiv_comp_shape_apply_le_of_fderiv_eq_zero`,
      `|fderiv ℝ (fderiv ℝ (H ∘ shape)) p y z| ≤
      (4 * |Hₜ| + 2 * |Hₛ| + 4 * s * |Hₛₛ + 2 * c * Hₛₜ + c ^ 2 * Hₜₜ|) *
      ‖y‖ * ‖z‖`, from `‖D²t‖ ≤ 4`, `‖D²s‖ ≤ 2` and `‖ds‖ ≤ 2 * √s`,
      the norms that `norm_fderiv_fderiv_comp_shape_le` uses (one proof
      of each, shared by the two), and `|c| * |Hₜ| = |Hₛ|`.
    - *The margin.* In `Surround/ConvexShape/Margin.lean`, which then
      imports `ComplexTangent.lean`:
      `IsShapeLevelMarginAt.isLeviPosLevelMarginAt_comp_shape`. For
      `H` `C²` at `q = shape p`, `0 ≤ ε`,
      `IsShapeLevelMarginAt ε H q`, and `1 ≤ B` with `|c| ≤ B`,
      `q.1 * |κ| ≤ B`, `q.1 ≤ B ^ 2` and `q.2 ≤ B ^ 2` (`c` and `κ`
      written out through `fderiv ℝ H q` and `fderiv ℝ (fderiv ℝ H) q`,
      as in the predicate), it gives
      `IsLeviPosLevelMarginAt (ε / (10 * B ^ 2)) (H ∘ shape) p`.
      Proof: take `A = 10 * B ^ 2 * Hₜ`, positive by the field `pos`.
      By `norm_fderiv_comp_shape_le`,
      `‖Du p‖ ≤ 3 * Hₜ * (√s * |c| + √t) ≤ 6 * B ^ 2 * Hₜ`; by the
      previous lemma the second derivative on the kernel is at most
      `Hₜ * (4 + 2 * |c| + 4 * s * |κ|) ≤ 10 * B ^ 2 * Hₜ` times
      `‖y‖ * ‖z‖`; and
      `IsShapeLevelMarginAt.mul_norm_sq_le_re_leviForm` gives
      `ε / (10 * B ^ 2) * A * ‖v‖ ^ 2 = ε * Hₜ * ‖v‖ ^ 2 ≤
      (leviForm (H ∘ shape) p v v).re` on the complex tangencies. No
      lower bound on `s` or `t` is asked, for the reason above.
      The margin is polynomial in `1 / B`, so `ε ≥ c₁ * γ ^ N₁` and
      `B ≤ C₁ / γ ^ N₂` give a margin `c * γ ^ N₀` for the transfer.
      On the handle `{t ≤ γ ^ 2, s ≤ (1 + γ) ^ 2}` of the transfer,
      `B ≥ 2` already bounds `s` and `t`, so only the slope `|c|` and
      the curvature `s * |κ|` of the leaf need bounds. The curvature is
      taken as `s * |κ|`, which is scale-free like `c` (under the
      dilations of *The predicate*), so that a leaf near the axis at a
      small radius, where `κ` is of order `1 / s`, keeps a bounded `B`;
      a bound `|κ| ≤ B'` with `s ≤ B'` gives it with `B = B' ^ 2`.
    - *Why the predicate alone does not suffice.* `IsShapeLevelMarginAt`
      bounds `κ` from below only where the constraints on `S` allow
      `S > 0`, and never from above, while `A` must be at least
      `4 * s * κ * Hₜ`. For `H (s', t') = t' + κ * (s' - s) ^ 2 / 2`
      at `q = (s, t)` with `s > 0`, `Hₜ = 1`, `c = 0` and `κ ≥ 0`, the
      predicate holds with `ε = 1 / 2` for every `κ`. At
      `p = (x, w)` with `x` real, `‖x‖ ^ 2 = s`, the real vector
      `y = (x / ‖x‖, 0)` lies in the kernel of `Du p = dt`, and
      `D²u p y y = 4 * s * κ`, so `A ≥ 4 * s * κ`. If `k + m ≥ 3`, a
      complex tangency `v` with `σ = 0` (a real unit vector of the
      first factor orthogonal to `x`, or a vector of the second factor
      orthogonal to `w`) has `(leviForm u p v v).re` at most `1`, so the
      margin of the level is at most `1 / (4 * s * κ)`, which tends to
      `0` as `κ` grows. On a complex tangency with `σ ≠ 0` the term
      `κ * S` pays for this, but `A` is one number for all of them.
    - *The API of #13163 suffices.* What the route reads off
      `H ∘ shape` passes through the lemmas already built in
      `ComplexTangent.lean`. A reparametrization `h ∘ H`, with `h` `C²`
      at `H q` and `0 < deriv h (H q)`, is `h ∘ (H ∘ shape)`, and
      `IsLeviPosLevelMarginAt.comp` keeps `ε / (10 * B ^ 2)`; the
      same follows from `isShapeLevelMarginAt_comp_iff`, since `h ∘ H`
      has the same `c` and `κ`, so `B` is unchanged too. A positive
      factor `a`, `C²` at `p`, is applied to `H ∘ shape - H q`, which
      vanishes at `p`: `isLeviPosLevelMarginAt_sub_const_iff` and then
      `IsLeviPosLevelMarginAt.mul_of_eq_zero`, whose hypothesis
      `u p = 0` holds for that `u`. The transfer asks `ContDiff ℝ 2 u`
      on the whole model space, and `H` is `C²` only near the leaf;
      `IsLeviPosLevelMarginAt.congr_of_eventuallyEq` moves the margin
      to any global `C²` function that agrees with
      `a * (H ∘ shape - H q)` near `p`. Nothing more is needed for one
      level function of this form; a function that is not of this form
      near `p`, such as a rounded maximum where two pieces both count,
      is for the design of the function inside the bent hypersurface
      (#13192).
    - *The axis and the core.* The lemma needs no positivity of `s` or
      `t`, so it covers the points where they vanish; whether a given
      leaf has `IsShapeLevelMarginAt` there is a property of that leaf.
      Near the core, where the route uses the standard quadratic model,
      that function is strictly plurisubharmonic, and its margin comes
      from `IsLeviPosLevelAt.isLeviPosLevelMarginAt` (the margin
      against the full derivatives), not from this lemma.
    - *Building issue.* Both lemmas of *The second derivative along the
      level* and `IsShapeLevelMarginAt.isLeviPosLevelMarginAt_comp_shape`,
      about 150 lines, blocked by the second and third building issues
      of the list below (the bounds, and `IsShapeLevelMarginAt` with its
      API).
  - *How the density of the leaves follows their curvature.* `g` is a
    function of `Ψ`, so on a level `Ψ = c₁` one ratio `K'` must serve
    all points: `K'` at least the supremum of `K` on the level, which
    is at most that of `2 * (ε + Λ + Λ ^ 2 / ε) / (t * Hₜ)`, and that
    of `8 * (ε + Λ + Λ ^ 2 / ε) / (Hₜ * (√s * |c| + √t) ^ 2)`, the two
    bounds of
    `IsShapeLevelMarginAt.div_four_mul_norm_sq_le_re_leviForm_add`. In the
    ratio above `K'` meets `Hₜ * (√s * |c| + √t) ^ 2` at each point of
    the level. So for the route of #12103 it suffices, besides `ε` from
    below and `Λ` from above by powers of `γ`, that on each level the
    products `t * Hₜ` and `Hₜ * (√s * |c| + √t) ^ 2` vary by at most a
    power of `γ`; what it needs is said in *What the margin needs on
    these leaves (#12586)*. Under that sufficient condition, where the
    leaves pass at small `t`, as near the radius `r₀` of step 3, they
    are denser in proportion (`Hₜ` of order `1 / t`).
    Where `Ψ` itself is strictly plurisubharmonic with a margin, as
    `e ∘ Ψst` near the core, the tangency lemma is not used: there
    `K = 0` and `μ` comes from `isStrictlyPlurisubharmonicAt_shape`
    made quantitative, which the assembly (#12117) designs with the
    rest of the glue. This replaces no existing statement:
    `exists_contDiff_shapeLevel`, `_overR` and `_overS` stay as they
    are, and the quantitative leaves of #12116 give `H` with explicit
    derivatives to which these lemmas apply.
  - *The leaf forms.* In the same file. For a leaf through `q` written
    as `t = T s'` near `s = q.1`, with `T` `C²` at `s`, `T s = t` and
    `H (s', T s') = H q` near `s`, implicit differentiation gives
    `c = T' s` and `κ = -T'' s` (`IsShapeLevelMarginAt` then depends on
    `s`, `t`, `T' s` and `T'' s` only).
    `isShapeLevelMarginAt_iff_of_graph`: for such `T`, `H` `C²` at `q`
    with `0 < Hₜ`, and `0 < t`, `IsShapeLevelMarginAt ε H q` holds if
    and only if `ε ≤ 1`, `T' ≤ 1 - 2 * ε`,
    `2 * ε * (t + s * T' ^ 2) ≤ t * (1 - T' - 2 * s * T'') + s * T' ^ 2 * (1 - T')`
    and `2 * ε * (t + s * T' ^ 2) ≤ t * (1 - T' - 2 * s * T'') + 2 * s * T' ^ 2`
    (derivatives at `s`): the three inequalities of
    `isConvexShapeOverRAt_sqrt_comp_sq_iff` with a margin, the case
    `ε = 0` being theirs up to strictness. Proof: the condition is
    linear in `(a, b)` once `S` is at its largest, and the largest `S`
    switches between its two bounds at `b = s * T' ^ 2 * a / t`, so it
    is enough to check `b = 0`, that `b`, and `a = 0`. At `t = 0` the
    equivalence fails (with `T' = 0` the second bound is vacuous), so
    `0 < t` stays. `isShapeLevelMarginAt_of_graph`: the sufficient
    condition `ε ≤ 1` and `T' + 2 * s * max T'' 0 ≤ 1 - 2 * ε`, the
    margin form of `isConvexShapeOverRAt_sqrt_comp_sq`, from the bound
    `S ≤ s * a` alone, with no `0 < t`. Over `R`, a leaf `r = ρ R` has
    `T s = ρ (√s) ^ 2`, so `T' = ρ * ρ' / R` and
    `T'' = (ρ' ^ 2 + ρ * ρ'') / (2 * R ^ 2) - ρ * ρ' / (2 * R ^ 3)` at
    `R = √s`. Over `r`, a leaf `R = χ r` with `χ' r > 0` is
    `s = X t'` with `X t' = χ (√t') ^ 2`, so `T` is the local inverse
    of `X`, `T' = r / (χ * χ')` and `T'' = -X'' / X' ^ 3` with
    `X' = χ * χ' / r` and
    `X'' = (χ' ^ 2 + χ * χ'') / (2 * r ^ 2) - χ * χ' / (2 * r ^ 3)`,
    by `ContDiffAt.iteratedDeriv_two_to_local_left_inverse`.
    In particular `T' ≤ 1 - 2 * ε` is
    `χ' / r - 1 / χ ≥ 2 * ε * χ' / r`, the book's (4.3) with a margin
    relative to its larger term. The iff with these values substituted
    gets no statement of its own, over `R` or over `r`: it is a step of
    the proofs of `isShapeLevelMarginAt_shapeGraphOverR_iff` and
    `isShapeLevelMarginAt_shapeGraph_iff` below, which state the same
    condition multiplied out, so that each kind of leaf has one iff.
    Which of the three forms (over `s`, over `R`, over `r`) each leaf of
    the route uses is for #12116.
  - *Building issues*, in order, each blocked by the earlier ones it
    names; the reduction 14d8a (#12110) does not block them.
    - The tangency lemma
      `TauCeti.div_four_mul_norm_sq_le_re_leviForm_add_of_tangent`
      (`Analysis/Complex/LeviForm/ComplexTangent.lean`), about 120
      lines, blocked by nothing open.
    - The bounds `norm_fderiv_comp_shape_le`,
      `two_mul_max_le_norm_fderiv_comp_shape` and
      `norm_fderiv_fderiv_comp_shape_le` (`Surround/Shape/Basic.lean`),
      about 200 lines, blocked by nothing open.
    - `IsShapeLevelMarginAt` with its API,
      `IsShapeLevelMarginAt.mul_norm_sq_le_re_leviForm` and
      `IsShapeLevelMarginAt.div_four_mul_norm_sq_le_re_leviForm_add`
      (`Surround/ConvexShape/Margin.lean`), about 350 lines, blocked by
      the first two.
    - The leaf forms `isShapeLevelMarginAt_iff_of_graph` and
      `isShapeLevelMarginAt_of_graph` (same file), blocked by the
      third.
  - *The margin of Struwe's solutions (#12137; the book's Lemma 4.31,
    the quantitative form of Lemma 4.15).* The leaves of the families of
    14d5 are Struwe shapes near the radius `δ` (the leaves `ℓ ≥ C * δ`
    of `exists_convexShapeFamily_struweShape_sqrt`, and the Struwe
    pieces of the bridge and cutoff leaves), whichever way #12116
    settles the families, so the statement is about a single
    `struweShape δ K c` and does not mention the families.
    - *Over `r`, in terms of `χ`.* In `Surround/ConvexShape/Margin.lean`,
      next to the leaf forms: `isShapeLevelMarginAt_shapeGraph_iff`.
      For `χ` `C²` at `r`, `0 < r`, `0 < χ r` and `0 < deriv χ r`,
      writing `χ'`, `χ''` for the derivatives at `r`,
      `IsShapeLevelMarginAt ε (shapeGraph χ) (χ r ^ 2, r ^ 2)` holds if
      and only if
      `2 * ε * χ' / r ≤ χ' / r - 1 / χ r` and
      `2 * ε * (χ' ^ 3 + χ') / r ≤ χ'' + χ' ^ 3 / r - 1 / χ r`:
      the two inequalities of `isConvexShapeAt_iff` (the book's (4.3)
      and (4.4)) with margins relative to `χ' / r` and to
      `(χ' ^ 3 + χ') / r`. It is `isShapeLevelMarginAt_iff_of_graph`
      with `T' = r / (χ r * χ')` and the value of `T''` above: then
      `t + s * T' ^ 2 = r ^ 2 * (1 + 1 / χ' ^ 2)`, the first right side
      of the iff is `r ^ 3 / χ' ^ 3` times the right side of (4.4), the
      second is `r ^ 2 * (1 + 1 / χ' ^ 2 + r * χ'' / χ' ^ 3)`, which is
      larger (by `0 < χ r` and `0 < χ'`), so its inequality follows from
      the first, and `ε ≤ 1` follows from the margin of (4.3), which
      forces `ε < 1 / 2`. No sign of `ε` is needed. For the leaf
      `√(1 + a * r ^ 2)` of #12136 it gives the margin
      `(a - 1) / (2 * a)` of (4.3) at once.
    - *Struwe's shape, pointwise.* In a new file
      `Surround/StruweMargin.lean` (`SpecialShape.lean` has 1225 lines),
      importing `SpecialShape.lean` and `ConvexShape/Margin.lean`.
      `isShapeLevelMarginAt_struweShape_of_le`, the quantitative form of
      `isConvexShapeAt_struweShape_of_lt`: for `0 < δ`, `1 ≤ K`,
      `δ < r`, any `c`, `χ = struweShape δ K c` with `0 < χ r`, and
      `L = log (r / δ)`, if
      `r * √L ≤ (1 - 2 * ε) * χ r` and
      `2 * r * √L ^ 3 ≤ (1 - 4 * ε * (1 + L)) * χ r`, then
      `IsShapeLevelMarginAt ε (shapeGraph χ) (χ r ^ 2, r ^ 2)`. Proof:
      the previous lemma, with `χ' = 1 / √L` (`deriv_struweShape`) and
      `χ'' = -χ' ^ 3 / (2 * r)` (`iteratedDeriv_two_struweShape`), so
      that `1 / χ' ^ 2 = L`; the first condition is the margin of (4.3)
      divided by `χ' / r`, the second that of (4.4) multiplied by
      `r / χ' ^ 3`, as the Struwe equation turns the right side of (4.4)
      into `χ' ^ 3 / (2 * r) - 1 / χ r`. For `ε = 0` these are the
      hypotheses of `isConvexShapeAt_struweShape_of_lt`, not strict.
    - *Struwe's shape on an interval.*
      `isShapeLevelMarginAt_struweShape_of_le_of_mem_Ioc`, the
      quantitative form of `isConvexShapeAt_struweShape_of_le_of_mem_Ioc`
      and of the book's Lemma 4.31: for `0 < δ`, `1 ≤ K`, any `c`,
      `m ≤ struweShape δ K c δ`, `4 * R * √(log (R / δ)) ≤ 3 * m` and
      `4 * R * √(log (R / δ)) ^ 3 ≤ m`, every `r ∈ Ioc δ R` has
      `IsShapeLevelMarginAt (1 / (8 * (1 + log (R / δ))))
      (shapeGraph (struweShape δ K c)) (struweShape δ K c r ^ 2, r ^ 2)`.
      Proof: with `L = log (r / δ) ≤ log (R / δ)` and
      `ε = 1 / (8 * (1 + log (R / δ)))`, `4 * ε * (1 + L) ≤ 1 / 2` and
      `2 * ε ≤ 1 / 4`, and `m < struweShape δ K c r`
      (`strictMonoOn_struweShape`), so the pointwise lemma applies, as in
      the proof of the qualitative lemma. With `R = K * δ`,
      `ε = 1 / (8 * (1 + log K))`.
    - *No dependence on `δ`.* `ε` depends on `R / δ` only, and the
      hypotheses are homogeneous of degree one in `(δ, R, m)`. Under
      `struweShape_eq_mul_struweShape_one` they are those of `δ = 1`
      with `R / δ`, `m / δ` and `c / δ`, and the predicate is unchanged
      by that dilation, so the statement for `δ` is that for `δ = 1`.
      The proof needs no rescaling: the two conditions of the pointwise
      lemma are already dimensionless (`r / χ r` and `L`).
    - *How `K` and `d` are tied to `γ`.* On the route of
      `exists_modelSurround` the Struwe leaves near the cylinder are
      the leaves `ℓ ≥ C * δ` of `exists_convexShapeFamily_struweShape_sqrt`,
      which its statement gives as `c + struweShape δ 4 0`, that is
      `struweShape δ 4 c` (`struweShape_add`), on `Icc δ (9 * δ / 2)`,
      with `ℓ < F ℓ r` for `δ ≤ r`, so `m = ℓ ≥ C * δ`. Only the ratios
      `R / δ` and `m / δ` enter the interval lemma. With `R = 9 * δ / 2`
      it gives `ε = 1 / (8 * (1 + log (9 / 2)))` at every point of
      `Ioo δ (9 * δ / 2)` (where `F ℓ` agrees with the Struwe shape near
      the point), once `C` is at least the absolute constant
      `18 * √(log (9 / 2)) ^ 3`, which is below `34`; the statement
      holds for every `C` above its `C₀`, so the route takes
      `C ≥ max C₀ 34`. So on this range `ε` is an absolute constant:
      it depends neither on `γ` nor on `d` and `K`, and no bound
      relating them to `γ` is needed.

      The proof of that lemma builds these leaves with
      `K = exp (4 / d ^ 2)`, `d` the slope of the linear part of
      `exists_convexShapeFamily_sqrt`, as `struweShape δ K (ℓ + d * K * δ)`
      on all of `Icc δ (3 * K * δ / 4)`. If #12116 needs the margin on
      that whole piece, the interval lemma with `R = K * δ` gives
      `ε = 1 / (8 * (1 + 4 / d ^ 2)) = d ^ 2 / (8 * (d ^ 2 + 4))`, at
      least `d ^ 2 / 40` as `d < 1`, a power of `γ` only if `d` is at
      least a power of `γ`. The proof of
      `exists_isConvexShapeAt_eq_linear_eq_sqrt` (Lemma 4.19) takes `d`
      above Remark 4.20's `b = min γ ((a - 1) / (a + 1) ^ 2) * (a - 1) / 16`,
      but its statement, and that of `exists_convexShapeFamily_sqrt`,
      give only `d ∈ Ioo 0 1`, and
      `exists_convexShapeFamily_struweShape_sqrt` exports the piece only
      up to `9 * δ / 2`. The route of the families does not need either
      (*The leaves from the lines of slope `d` to the standard leaves
      (#12495)*): it builds its own Struwe piece and its own `L`, `Q`, `S`.
      `K` grows like `exp (c / γ ^ 2)` once `d` is of order `γ`, and the
      radius `δ` decays at that rate: this does not touch `ε`, nor the
      density condition, which is about relative speeds.
    - *The qualitative lemmas stay.* `isConvexShapeAt_struweShape`,
      `isConvexShapeAt_struweShape_of_lt` and
      `isConvexShapeAt_struweShape_of_le_of_mem_Ioc` keep their
      statements and proofs and are not made corollaries: their
      inequalities are strict, which the margin forms with `ε = 0` do
      not give, and their uses are on the qualitative route. The book's
      Lemma 4.31 under the hypotheses of Lemma 4.15 (`c = 1 + d * K * δ`,
      `m = 1 + d * δ`, `R = K * δ`) is an instance of the interval lemma
      that no step uses, so it gets no statement of its own.
    - *Building issues*, in order:
      - `isShapeLevelMarginAt_shapeGraph_iff`
        (`Surround/ConvexShape/Margin.lean`), blocked
        by the leaf forms (the fourth building issue of the previous
        list).
      - `isShapeLevelMarginAt_struweShape_of_le` and
        `isShapeLevelMarginAt_struweShape_of_le_of_mem_Ioc`
        (`Surround/StruweMargin.lean`), about 150 lines, blocked by the
        first.

  *The margins of the explicit leaves (#12136).* The leaves `S`, `Q`,
  `L` of the book's Lemma 4.32 (a), (b), (e), the quantitative forms of
  Lemma 4.17 (a), (b), (e), and the standard leaves and cylinders,
  have margins in the sense of `IsShapeLevelMarginAt` that depend on
  their slope parameters only, not on `ℓ` (the predicate is
  scale-free) and not on `γ`. They go in a new file
  `Surround/ConvexShape/SpecialMargin.lean`, which imports
  `ConvexShape/Margin.lean` and `SpecialShape.lean`.
  - *The cylinders and the standard leaves*, from the definition, since
    `H` is linear (`c` constant, `κ = 0`).
    `isShapeLevelMarginAt_snd`: `IsShapeLevelMarginAt (1 / 2) Prod.snd q`
    for every `q` (`c = 0`, so the condition is
    `ε * (a + b) ≤ a / 2 + b`).
    `isShapeLevelMarginAt_mul_snd_sub_fst`: for `0 < a` and every `q`,
    `IsShapeLevelMarginAt ((a - 1) / (2 * a)) (fun q ↦ a * q.2 - q.1) q`
    (`Hₜ = a`, `c = 1 / a`), so `63 / 128` for the level `64 * t - s`
    of `Ψst`. Through `isShapeLevelMarginAt_comp_iff` the same holds
    for `g` of these levels.
  - *Leaves over `r`.* The three leaves below are graphs `R = χ r` with
    `0 < χ r` and `0 < χ'`, so their margins come from
    `isShapeLevelMarginAt_shapeGraph_iff` (`ConvexShape/Margin.lean`),
    and this file states no iff of its own.
  - `isShapeLevelMarginAt_sqrt` (`S`): for `0 < a`, `0 < r` and any
    `ℓ`, `IsShapeLevelMarginAt ((a - 1) / (2 * a))
    (shapeGraph fun r ↦ √(ℓ ^ 2 + a * r ^ 2)) (ℓ ^ 2 + a * r ^ 2, r ^ 2)`.
    With `χ' = a * r / χ` and `χ'' = a * ℓ ^ 2 / χ ^ 3`
    (`Real.deriv_sqrt_mul_sq_add`, `Real.iteratedDeriv_two_sqrt_mul_sq_add`)
    both inequalities of that iff are equalities at this `ε`: the first reads
    `2 * ε * a ≤ a - 1` after multiplication by `χ`, the second
    `2 * ε * a * P ≤ (a - 1) * P` after multiplication by `χ ^ 3`, with
    `P = ℓ ^ 2 + a * (a + 1) * r ^ 2`. The margin is that of the
    standard leaf `s = a * t + ℓ ^ 2` through the same point, as it
    should be, since `S` is that leaf.
  - `isShapeLevelMarginAt_quadratic` (`Q`): for `0 < ℓ`, `0 ≤ b`,
    `0 < c`, `0 < r`, `ε ≤ (c - 1) / (2 * c)` and
    `2 * c * ε * b ≤ b ^ 3`, `IsShapeLevelMarginAt ε (shapeGraph χ)
    (χ r ^ 2, r ^ 2)` for `χ = fun r ↦ ℓ + b * r + c * r ^ 2 / (2 * ℓ)`.
    Here `χ' = b + c * r / ℓ`, `χ'' = c / ℓ`
    (`iteratedDeriv_two_quadratic`) and `ℓ ≤ χ r`, and the bound on `ε`
    gives `1 ≤ c * (1 - 2 * ε)`. The first inequality is
    `r ≤ (1 - 2 * ε) * χ' * χ r`, from `c * r ≤ χ' * χ r`. In the
    second, `2 * ε * χ' / r` splits into `2 * ε * c / ℓ`, which
    `c * (1 - 2 * ε) / ℓ - 1 / χ r ≥ 0` absorbs, and `2 * ε * b / r`,
    which `(1 - 2 * ε) * χ' ^ 3 / r ≥ b ^ 3 / (c * r)` absorbs. The
    second hypothesis is not an artefact: near `r = 0`, `Q` is close to
    the line of slope `b`, whose margin there is of order `b ^ 2`
    (below). For `0 < b` it holds with
    `ε = min (c - 1) (b ^ 2) / (2 * c)`; for `b = 0` with
    `ε = (c - 1) / (2 * c)`. With the constants of
    `quadratic_lt_sqrt_of_mul_sq_le`, `b = γ * (a - 1) / 16` and
    `c = (1 + a) / 2`, this is of order `γ ^ 2`.
  - `isShapeLevelMarginAt_linear` (`L`): for `0 < ℓ`, `0 < d`, `0 < r`
    and `r ≤ θ * ℓ * d ^ 3`,
    `IsShapeLevelMarginAt ((1 - θ) * d ^ 2 / (2 * (1 + d ^ 2)))
    (shapeGraph fun r ↦ ℓ + d * r) ((ℓ + d * r) ^ 2, r ^ 2)`; `θ`
    measures how far `r` lies inside `Ioo 0 (ℓ * d ^ 3)`, and
    `0 < θ` follows. With `χ' = d`, `χ'' = 0`
    (`iteratedDeriv_two_linear`) and this `ε`, the second inequality is
    `r ≤ θ * d ^ 3 * (ℓ + d * r)`, true since `r ≤ θ * ℓ * d ^ 3`; the
    first is `r ≤ (1 - 2 * ε) * d * (ℓ + d * r)` with
    `1 - 2 * ε = (1 + θ * d ^ 2) / (1 + d ^ 2)`, and from
    `d * ℓ ≥ r / (θ * d ^ 2)` its right side is at least
    `r * (1 + θ * d ^ 2) * (1 + θ * d ^ 4) / (θ * d ^ 2 * (1 + d ^ 2))`,
    which is at least `r`, the product expanding to
    `1 + θ * d ^ 2 + θ * d ^ 4 + θ ^ 2 * d ^ 6`.

  The qualitative lemmas `isConvexShapeAt_sqrt`,
  `isConvexShapeAt_quadratic` and `isConvexShapeAt_linear` stay as they
  are, and are not made corollaries: they take no smoothness hypothesis,
  which the leaf forms need, their proofs are a few lines of
  `isConvexShapeAt_iff`, and their uses are on the qualitative route.
  `IsShapeLevelMarginAt.isConvexShapeAt` (*The tools for families of
  leaves with margins*, below) gives `IsConvexShapeAt` from a positive
  margin, but not from the margin `0` of `S` at `a = 1`.
  *Building issues*, in order:
  - `isShapeLevelMarginAt_snd` and `isShapeLevelMarginAt_mul_snd_sub_fst`,
    about 80 lines, blocked by the building issue of
    `IsShapeLevelMarginAt` above.
  - `isShapeLevelMarginAt_sqrt`, `isShapeLevelMarginAt_quadratic` and
    `isShapeLevelMarginAt_linear`, blocked by the first and by the
    building issue of `isShapeLevelMarginAt_shapeGraph_iff` above.

  *The route of the families (#12157).* The leaves with margins above
  are put together into families in the label along route (b): new
  families, smooth in `(u, R)` (or `(ℓ, r)`) by their formulas, made of
  the explicit leaves of `SpecialShape.lean` and joined by smoothed
  maxima and minima of explicit width (the book's Propositions 4.33 and
  4.34, with the margin conditions of Proposition 4.30 in the form
  `IsShapeLevelMarginAt`). No step smooths a family in the label after
  the fact, and route (a), the quantitative form of the steps of 14d5,
  14d6 and `CylinderLeaves/`, is not taken. The quantitative join is
  #12158, the families #12159.
  - *The density condition in the label.* For the level function of
    `exists_contDiff_shapeLevel`, with `H (χ ℓ r ^ 2, r ^ 2) = -ℓ`,
    differentiating in `ℓ` and in `r` gives
    `t * Hₜ = r * χ' / (2 * ∂χ/∂ℓ)` at the point `(χ ℓ r ^ 2, r ^ 2)`;
    for leaves `r = ρ u R` over `R`, with `H (R ^ 2, ρ u R ^ 2) = -u`,
    it gives `t * Hₜ = -1 / (2 * ∂(log ρ)/∂u)`. On the standard leaves
    `ρ u R = √(R ^ 2 - u) / 8` this is `64 * r ^ 2`. So the density
    condition of #12115 says that along each leaf, where the tangency
    lemma is used, the relative speed `-∂(log ρ)/∂u` at which the label
    moves the leaf varies by at most a power of `γ`. A change of label
    `u ↦ φ u` multiplies that speed by one constant on each leaf, so it
    is a property of the family, not of its parametrization. The second
    product of the condition reduces to the first: `c` is the slope
    `dt/ds` of the leaf, so over `R`, with `s = R ^ 2` and
    `t = ρ ^ 2`, `√s * |c| + √t = r * (1 + |ρ'|)`, and over `r`, with
    `s = χ ^ 2` and `t = r ^ 2`, it is `r * (1 + 1 / χ')`. Hence
    `Hₜ * (√s * |c| + √t) ^ 2` is `t * Hₜ * (1 + |ρ'|) ^ 2`, or
    `t * Hₜ * (1 + 1 / χ') ^ 2`, and it varies by at most a power of
    `γ` along a level once `t * Hₜ` does and `|ρ'|`, or `1 / χ'`, is
    at most a power of `1 / γ` wherever the tangency lemma is used.
    That bound matters on the linear pieces of slope `d` and on the
    standard part near `t = γ ^ 2`.
  - *Why not route (a).* The families of 14d5 move their leaves by
    shifts near the cylinder: in the proof of
    `exists_convexShapeFamily_struweShape_sqrt` the leaf `ℓ ≥ C * δ` is
    `struweShape δ K (ℓ + d * K * δ)` near `δ`, so `∂χ/∂ℓ = 1` there,
    where `χ' = 1 / √(log (r / δ))`, while on its standard part
    `√(64 * r ^ 2 + ℓ ^ 2)`, `∂χ/∂ℓ = ℓ / χ`. The formula above gives
    `t * Hₜ = r / (2 * √(log (r / δ)))` on the Struwe piece and
    `32 * r ^ 2 / ℓ` on the standard part. For
    `ℓ ∈ Icc (C * δ) (2 * C * δ)`, standard from `r = ℓ / 4` on, the
    ratio of the values at `r = γ` and at `r = 2 * δ` is of order
    `γ ^ 2 / δ ^ 2`. The same holds for any turn at a radius `r₀` that the
    label moves by shifts (`∂χ/∂ℓ` of order one): there
    `t * Hₜ = r * χ' / (2 * ∂χ/∂ℓ)` is of order `r₀` where `χ'` is of
    order one, against at least `32 * γ ^ 2` on the standard part of the
    same leaf when `ℓ ≤ 1`. By step 3 of the route of `exists_modelSurround`, the leaves
    of any such `Ψ` turn at radii `r₀` with
    `log (γ / r₀) > 3 / (8 * a ^ 2 * γ ^ 2)`, and for small `γ` the ratio
    `γ ^ 2 / r₀` is larger than every power of `1 / γ`. A change of
    label does not change these ratios. Making the smoothing of
    `exists_shapeFoliation` quantitative would not help. It keeps
    these leaves, and it adds its own spread: the chain of step 4 is
    only weakly increasing, so the label derivative of its output is
    `κ * θ'` plus a nonnegative term of order one wherever
    `M i = A i`, with `κ` chosen after the mesh, the widths and the
    approximations, all by compactness. A quantitative form would redo
    `ShapeFoliation/Chain.lean` and `ShapeFoliation/Smoothing.lean`
    (about 2000 lines) and the files of `CylinderLeaves/` that feed
    them, and would still fail the density condition on these input
    families.
  - *What the new families do instead.* Near its turn, each leaf moves
    with the label at a relative speed within a power of `γ` of
    `1 / (128 * γ ^ 2)`, the speed on its standard part at `r = γ`.
    Shifts cannot do this near a cylinder of radius `r₀ ≪ γ`. Dilations
    do it near the cylinder: `(s, t) ↦ (λ * s, λ * t)` leaves
    `IsShapeLevelMarginAt` unchanged,
    `struweShape_eq_mul_struweShape_one` writes the Struwe shapes at
    every `δ` as dilations of those at `δ = 1`, and a cylinder
    `t = ρ ^ 2` moved by `ρ ↦ λ * ρ` has speed `-∂(log λ)/∂u` whatever
    its radius. So the turns of the leaves are labelled by their
    logarithmic radius, each leaf with its own `δ`, and a speed of
    order `1 / γ ^ 2` over a range of labels of length about one spreads
    the turns over radii from `γ` down to `exp (-c / γ ^ 2)`, as step 3
    asks. A dilation alone does not serve the whole leaf. For a leaf
    `r = ρ₀ R` with log-slope `e = R * ρ₀' / ρ₀`, dilating it by `λ u`
    gives the speed `-∂(log λ)/∂u * (1 - e)`. The cylinder has `e = 0`,
    the standard leaf `√(R ^ 2 - u) / 8` has `e = R ^ 2 / (R ^ 2 - u)`,
    above `1` for `0 < u`, so every leaf crosses `e = 1`, where its
    tangent passes through the origin, on its Struwe piece, near
    `r = δ` when the constant `c` of `struweShape δ K c` is about
    `7 * δ`. There a dilation does not move the leaf, and beyond that
    point it moves the leaf against the motion of its cylinder.
    So the turn family adds a second motion near that point: a shift
    on top of the dilation, a ratio `c / δ` that varies with the label,
    or a shape that varies with it. #12159 gives the statements and
    checks the condition on each piece, and checks at that point both
    the strict sign of the label derivative and the density condition,
    where `t * Hₜ` is unbounded if the speed vanishes.
  - *Size and reuse.* Route (a) works through about 17k lines
    (`ShapeFoliation/`, `CylinderLeaves/`, `BridgeLeaf/`,
    `CutoffLeaf.lean`, `ShapeFamily.lean`), and the strengthened
    families would still fail the density condition. Route (b) adds
    families, joins and their margins, on the order of the 400-line
    building issues of #12158 and #12159. Its leaves and its joins are
    those that the library has: what it adds that the library already
    has in another form is a smooth family of leaves near the cylinder,
    which `exists_shapeFoliation_cylinder` builds with shifted labels.
    The files, one by one:
    - *Reused as they are*: `SpecialShape.lean` (the shapes and their
      derivatives, such as `deriv_struweShape`,
      `iteratedDeriv_two_struweShape`,
      `struweShape_eq_mul_struweShape_one`); `ConvexShape/Basic.lean`
      and `ConvexShape/SmoothedMax.lean`; `ShapeFoliation/Level.lean`
      (`exists_contDiff_shapeLevel` turns the new families into `H`);
      and, where a family of #12159 takes one of their leaves or
      profiles, the definitions and pointwise lemmas of
      `ShapeFamily.lean`, `SurroundFamily.lean`, `BridgeLeaf/`,
      `CutoffLeaf.lean` and the one-variable profiles of
      `CylinderLeaves/Bend.lean` (`exists_bendProfile`, whose bound
      `P'' ≤ 1 / (2 * (δ / 32 + P))` is already explicit) and
      `CylinderLeaves/Profile.lean`.
    - *Strengthened*: none; the margins are new lemmas beside the
      qualitative ones, as the previous paragraphs decide for the leaves.
    - *Replaced*: none. `ShapeFoliation/Chain.lean`,
      `ShapeFoliation/Smoothing.lean`, `ShapeFoliation/Patch.lean`, the
      families of 14d5 and the remaining files of `CylinderLeaves/` stay
      the proof of `exists_modelSurround`, which 14d7 to 14e use, and
      this route does not use them. Proving `exists_modelSurround` from
      the new families and deleting them would be a refactor of
      its own, once `exists_modelSurround_margin` is on main; this design
      does not plan it.
  - *The corner.* As in issue 14d4's paragraph and `ERRATA.md`, no leaf
    contains a segment of the cylinder `r = δ` below a Struwe leaf, and
    the point `r = δ` of a Struwe leaf lies on no leaf. Near the axis
    the leaves are cylinders of radius below their own `δ`, levels of
    `Prod.snd` with margin `1 / 2` (`isShapeLevelMarginAt_snd`, and
    `isShapeLevelMarginAt_comp_iff` for their level function). They
    turn up by an explicit profile over `R`, and the over-`R` join of
    #12158 hands them over to the Struwe piece at radii above that
    `δ`. There `isShapeLevelMarginAt_struweShape_of_le_of_mem_Ioc`
    gives the Struwe piece its margin. The leaves are disjoint because
    the label derivative has one strict sign, which #12159 proves
    (above); distinct radii `δ` alone do not give it.
  - *Statements with quantitative content today*:
    `min_le_deriv_smoothedMax_div_sub_one_div` and
    `min_le_iteratedDeriv_two_smoothedMax_add_pow_three_div_sub_one_div`
    (a smoothed maximum keeps the smaller of the two quantities of
    (4.3) and of the case `σ = r` of (4.4), the latter under the
    explicit width condition `δ * (χ₁' + χ₂') ≤ 2 * r`), their over-`R`
    forms `min_le_one_div_smoothedMin_sub_deriv_div` and
    `min_le_one_div_smoothedMin_sub_deriv_pow_three_div_sub_iteratedDeriv_two`,
    `exists_pos_forall_isConvexShapeAt_smoothedMax` (a width that
    depends only on a margin and two bounds), `bridgeWidth` (an
    explicit width), the bounds `abs_leafContinuation_sub_le`,
    `abs_deriv_leafContinuation_sub_le` and
    `abs_iteratedDeriv_two_leafContinuation_sub_le`, and
    `exists_bendProfile`. Statements with only compactness:
    `exists_forall_isConvexShapeAt_of_abs_sub_lt`,
    `exists_forall_isConvexShapeAt_smoothedMax` and so
    `exists_isConvexShapeAt_eq_max`, `exists_monotone_shapeChain`,
    `exists_shapeFoliation` and `exists_shapeFoliation_bounded_below`,
    `exists_forall_isConvexShapeAt_leafContinuation`, the widths of
    `exists_cylinderLeafData`, the bound on `∂F/∂r` in the proof of
    `exists_convexShapeFamily_struweShape_sqrt`, and the `C` of
    `exists_isStrictlyPlurisubharmonicAt_comp_of_isCompact`, which the
    assembly (#12117) does not need: 14d8 has no `g`, and 14d20 takes
    its `h` by compactness (item 5 of *The route past the points of
    slope one (#12632)*).
  - *What #12158 and #12159 must give.* Constants that depend on `a`,
    `k`, `m` only, and bounds only for `γ ∈ Ioo 0 γ₁`. For each leaf
    in `H γ`, `IsShapeLevelMarginAt ε` with `ε ≥ c * γ ^ N` and the
    `Λ` of #12115 at most a power of `1 / γ`, wherever the tangency
    lemma is used. The density condition in the form above, and a bound
    on `|ρ'|` over `R`, or on `1 / χ'` over `r`, by a power of `1 / γ`
    wherever the tangency lemma is used, which gives the second product
    of the condition. Since one `g` serves a whole level, the second
    product must also be bounded at every point of the level in `H γ`,
    where the tangency lemma is used or not, by a power of `1 / γ`
    times its least value at the points where it is (item 1 of *What
    the margin needs on these leaves (#12586)*). For the
    assembly (#12117): a family smooth in `(u, R)` with label
    derivative of one strict sign, as `exists_contDiff_shapeLevel`
    asks, so that `Ψ` is smooth on all of `V`. A
    positive `ε` at every point where the tangency lemma is used, so
    that `IsLeviPosLevelAt Ψ` holds on `H γ` (item 2 of *The route past
    the points of slope one (#12632)*). And leaves that are the standard levels on
    `{p | γ ^ 2 ≤ t p ∨ (1 + γ) ^ 2 ≤ s p}`, as step 1 of the route of
    `exists_modelSurround` uses them.

  *The join of two leaves with margins (#12158).* The families of
  #12159 join their pieces by `smoothedMax` over `r` and by
  `smoothedMin` over `R`, as `exists_isConvexShapeAt_eq_max` and
  `exists_isConvexShapeOverRAt_eq_min` do, but with an explicit width
  `δ`. The join keeps the smaller of the two margins, whatever `δ` is,
  once `δ` meets the pointwise width conditions of
  `isConvexShapeAt_smoothedMax` and
  `min_le_one_div_smoothedMin_sub_deriv_pow_three_div_sub_iteratedDeriv_two`;
  over `R` the margin is also capped by the slopes. So the margin of a
  join costs nothing in `γ`, and only the width depends on the data of
  the leaves. The statements are pointwise and new; they sit in a new
  file `Surround/ConvexShape/JoinMargin.lean`, which imports
  `ConvexShape/SmoothedMax.lean` and `ConvexShape/Margin.lean`
  (`SmoothedMax.lean` has 960 lines).
  - *Over `r`.* `isShapeLevelMarginAt_shapeGraph_smoothedMax`: let
    `χ₁`, `χ₂` be `C²` at `r`, `0 < r`, `0 < δ`, `0 ≤ ε`, `0 < χᵢ r`
    and `0 < deriv χᵢ r` for `i = 1, 2`,
    `δ * (deriv χ₁ r + deriv χ₂ r) ≤ 2 * r`, and
    `IsShapeLevelMarginAt ε (shapeGraph χᵢ) (χᵢ r ^ 2, r ^ 2)`. Then,
    for `χ = fun r ↦ smoothedMax δ (χ₁ r) (χ₂ r)`,
    `IsShapeLevelMarginAt ε (shapeGraph χ) (χ r ^ 2, r ^ 2)`. Proof:
    by `isShapeLevelMarginAt_shapeGraph_iff` (`ConvexShape/Margin.lean`)
    on both sides; `0 < χ r` by `le_smoothedMax_left`,
    `0 < deriv χ r` by `min_deriv_le_deriv_smoothedMax`, and `χ` is `C²`
    by `ContDiffAt.smoothedMax`. Write `w = (1 + smoothedSign δ (χ₁ r -
    χ₂ r)) / 2`, `x`, `y` for the two slopes, so that
    `deriv χ r = w * x + (1 - w) * y` (`deriv_smoothedMax_weighted`).
    The first inequality of the iff, `(1 - 2 * ε) * χ' / r - 1 / χ ≥ 0`,
    is at least the combination with weights `w`, `1 - w` of those of
    `χ₁` and `χ₂`, since its slope term is linear and
    `1 / χ` is at most the combination of the `1 / χᵢ`
    (`one_div_smoothedMax_le`); no sign of `ε` is used. For the second,
    `χ'' + χ' ^ 3 / r - 1 / χ - 2 * ε * (χ' ^ 3 + χ') / r ≥ 0`,
    `le_iteratedDeriv_two_smoothedMax_add_pow_three_div_sub_one_div`
    bounds the first three terms below by the combination of those of
    the `χᵢ` plus a curvature term, which
    `one_sub_smoothedSign_sq_div_two_mul_le` makes nonnegative under the
    width condition, as in the proof of
    `min_le_iteratedDeriv_two_smoothedMax_add_pow_three_div_sub_one_div`;
    and, as `0 ≤ ε`, `(w * x + (1 - w) * y) ^ 3 ≤ w * x ^ 3 + (1 - w) * y ^ 3`
    for `x, y ≥ 0` (`convexOn_pow`) bounds the last term below by the
    combination of the `χᵢ`'s. The `min_le_*` lemmas themselves do not
    give the margin: they bound the minimum of one quantity, while the
    margin term `2 * ε * (χ' ^ 3 + χ') / r` is bounded by the maximum of
    the slopes, so combining them loses a factor of the ratio of the
    slopes; the proof stays with the common weight `w` instead.
  - `isShapeLevelMarginAt_shapeGraph_smoothedMax_of_imp`, the margin
    form of `isConvexShapeAt_smoothedMax_of_imp`: `χ₁`, `χ₂` `C²` at
    `r`, `0 < δ`, `0 ≤ ε`; the margin of `χ₁` at `(χ₁ r ^ 2, r ^ 2)`
    if `χ₂ r ≤ χ₁ r + δ`, that of `χ₂` if `χ₁ r ≤ χ₂ r + δ`, and, if
    `|χ₁ r - χ₂ r| ≤ δ`, `0 < r`, `0 < χᵢ r`, `0 < deriv χᵢ r` and the
    width condition above. Then the conclusion above. Where the two are
    more than `δ` apart, `χ` agrees with one of them near `r`
    (`smoothedMax_eventuallyEq_left_of_continuousAt`), so `shapeGraph χ`
    agrees with its `shapeGraph` near the point:
    `Filter.EventuallyEq.shapeGraph`, in the same file, says that
    `χ =ᶠ[𝓝 r] χ'` and `0 < r` give
    `shapeGraph χ =ᶠ[𝓝 (s, r ^ 2)] shapeGraph χ'` for every `s`, by the
    continuity of `√` at `r ^ 2`; then
    `IsShapeLevelMarginAt.congr_of_eventuallyEq`. Elsewhere it is the
    previous lemma.
  - *Over `R`, in the book's terms.* `isShapeLevelMarginAt_shapeGraphOverR_iff`,
    in `ConvexShape/Margin.lean` next to the leaf forms: for `ρ` `C²` at
    `R`, `0 < R` and `0 < ρ R`, with `ρ'`, `ρ''` the derivatives at `R`,
    `IsShapeLevelMarginAt ε (shapeGraphOverR ρ) (R ^ 2, ρ R ^ 2)` holds
    if and only if `ε ≤ 1`, `2 * ε / ρ R ≤ 1 / ρ R - ρ' / R`,
    `2 * ε * (1 + ρ' ^ 2) / ρ R ≤ 1 / ρ R - ρ' ^ 3 / R - ρ''` and
    `2 * ε * (1 + ρ' ^ 2) / ρ R ≤ (1 + ρ' ^ 2) / ρ R - ρ''`: the three
    inequalities of `isConvexShapeOverRAt_iff` with margins. It is
    `isShapeLevelMarginAt_iff_of_graph` multiplied out: with
    `s = R ^ 2`, `t = ρ ^ 2`, `T' = ρ * ρ' / R` and `T''` as there,
    `t + s * T' ^ 2 = ρ ^ 2 * (1 + ρ' ^ 2)`,
    `1 - T' - 2 * s * T'' = 1 - ρ' ^ 2 - ρ * ρ''`, so the two right
    sides of the iff are `ρ ^ 3` times those here, and `T' ≤ 1 - 2 * ε`
    is the first inequality times `ρ`. Unlike over `r`, `ε ≤ 1` does
    not follow from the others when `ρ' < 0`.
  - *Over `R`.* `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin`: let
    `ρ₁`, `ρ₂` be `C²` at `R`, `0 < R`, `0 < δ`, `δ ≤ ρᵢ R`, `0 ≤ ε`,
    `2 * ε * (1 + deriv ρᵢ R ^ 2) ≤ 1`,
    `δ * (|deriv ρ₁ R| + |deriv ρ₂ R|) ≤ 2 * R` and
    `IsShapeLevelMarginAt ε (shapeGraphOverR ρᵢ) (R ^ 2, ρᵢ R ^ 2)`.
    Then, for `ρ = fun R ↦ smoothedMin δ (ρ₁ R) (ρ₂ R)`,
    `IsShapeLevelMarginAt ε (shapeGraphOverR ρ) (R ^ 2, ρ R ^ 2)`.
    Proof: by the previous iff on both sides, `0 < ρ R` by
    `div_two_le_smoothedMin`, with the weights `w`, `1 - w` of
    `deriv_smoothedMin_weighted` and
    `iteratedDeriv_two_smoothedMin_weighted`. Here `1 / ρ` is at least
    each `1 / ρᵢ` (`one_div_le_one_div_smoothedMin_left` and `_right`),
    so every term in `1 / ρ` must have a nonnegative coefficient: in the
    first inequality `1 - 2 * ε`; in the second, written as
    `(1 - 2 * ε * (1 + ρ' ^ 2)) / ρ - ρ' ^ 3 / R - ρ''`, the numerator,
    which is at least the combination of those of the `ρᵢ` since
    `ρ' ^ 2 ≤ w * x ^ 2 + (1 - w) * y ^ 2`, and those are nonnegative by
    the slope hypothesis; in the third, written as
    `(1 - 2 * ε) * (1 + ρ' ^ 2) / ρ - ρ''`, the factor `1 - 2 * ε`, and
    the loss `w * (1 - w) * (x - y) ^ 2 / ρ` of the square is paid by the
    curvature, as in `le_one_add_sq_div_smoothedMin_sub_iteratedDeriv_two`.
    The cube is handled as in
    `le_one_div_smoothedMin_sub_deriv_pow_three_div_sub_iteratedDeriv_two`
    (`abs_mul_pow_three_add_mul_pow_three_sub_pow_three_le`), and the
    curvature pays for it under the width condition. The proofs adapt
    those of `min_le_one_div_smoothedMin_sub_deriv_div`,
    `min_le_one_div_smoothedMin_sub_deriv_pow_three_div_sub_iteratedDeriv_two`
    and `min_le_one_add_sq_div_smoothedMin_sub_iteratedDeriv_two`, which
    cannot be applied as they are, since there the term `1 / ρ` that
    the margin subtracts has the wrong sign. The slope hypothesis is not
    an artefact: where `ρ₁` and `ρ₂` agree near `R`, the join is that
    leaf moved down by `smoothedAbs δ 0 / 2`, which keeps `ρ'` and `ρ''`
    and raises `1 / ρ`; if `1 - 2 * ε * (1 + ρ' ^ 2) < 0`, this lowers
    the left side of the second inequality in the form above, so a leaf
    for which that inequality is an equality loses the margin `ε`.
  - `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin_of_imp`, the same
    with the hypotheses of each piece needed only where it is within `δ`
    of the other, as over `r`, and
    `Filter.EventuallyEq.shapeGraphOverR`: `ρ =ᶠ[𝓝 R] ρ'` and `0 < R`
    give `shapeGraphOverR ρ =ᶠ[𝓝 (R ^ 2, t)] shapeGraphOverR ρ'` for
    every `t`.
  - *The width, in place of compactness.* On `[r₁, r₂]` with `0 < r₁`,
    let both leaves have positive values and slopes and the margins
    `ε₁, ε₂ ≥ 0` there, let `O` contain their crossings in `[r₁, r₂]`,
    `β > 0` be at most `|χ₁ - χ₂|` on `[r₁, r₂] \ O`, and `G > 0` bound
    both slopes on `O`.
    Then every `δ` with `0 < δ < β` and `δ ≤ r₁ / G` works. The bound
    `δ < β` is strict: with `δ = β`, at a point of `[r₁, r₂] \ O` where
    `|χ₁ - χ₂| = β` the `_of_imp` lemma asks for the width condition,
    and `G` bounds no slope there; letting `G` bound both slopes on all
    of `[r₁, r₂]` would allow `δ = β` as well. The join equals
    `max (χ₁ r) (χ₂ r)` on `[r₁, r₂] \ O` (`smoothedMax_eq_max`), the
    width condition holds wherever `|χ₁ r - χ₂ r| ≤ δ`, so the `_of_imp`
    lemma gives the margin `min ε₁ ε₂` at every point of `[r₁, r₂]`
    (with `IsShapeLevelMarginAt.mono`), the join is as smooth as the
    pieces (`ContDiff.smoothedMax`), and convex where both are
    (`iteratedDeriv_two_smoothedMax_nonneg`). Over `R` the same holds on
    `[R₁, R₂]` with `0 < δ < β` and `δ ≤ min m (R₁ / G)`, `m` a lower bound of
    `ρ₁` and `ρ₂` and `G` of `|ρᵢ'|` there, and the margin
    `min (min ε₁ ε₂) (1 / (2 * (1 + G ^ 2)))`. So `δ` is at least a
    power of `γ` once `β`, `m`, `r₁` (or `R₁`) are and `G` is at most a
    power of `1 / γ`, and the margin is that of the leaves, capped over
    `R` by a power of `γ` under the same bound on `G`. This replaces
    `exists_forall_isConvexShapeAt_smoothedMax` and
    `exists_forall_isConvexShapeOverRAt_smoothedMin` on this route; no
    statement on an interval is added, since the pointwise `_of_imp`
    lemmas with this `δ` are all it would say.
  - *The join and the density condition.* The slope of the join is a
    combination of the slopes of the pieces, so `1 / χ'` of the join is
    at most the larger of the `1 / χᵢ'` (`min_deriv_le_deriv_smoothedMax`)
    and `|ρ'|` at most the larger `|ρᵢ'|` (`min_deriv_le_deriv_smoothedMin`,
    `deriv_smoothedMin_le_max`): the bound by a power of `1 / γ` that the
    second product needs passes to the join. For the first product,
    where a family of #12159 is the join of two families at each label,
    `hasFDerivAt_smoothedMax_weighted` gives both partial derivatives of
    the join, in the label and in `r`, with the same weight `w`. So over
    `r`, `t * Hₜ = r * χ' / (2 * ∂χ/∂ℓ)` at the join is the ratio of two
    combinations with the same weights, and lies between the values of
    the pieces when both `∂χᵢ/∂ℓ` are positive. Over `R` the relative
    speed `-∂ρ/∂u / ρ` of the join lies, when those of the pieces are
    nonnegative, between the smaller of them and four times the larger,
    where `|ρ₁ - ρ₂| ≤ δ ≤ ρᵢ`
    (there `ρ ≤ ρᵢ ≤ 4 * ρ`, by `min_sub_le_smoothedMin`), and the join
    is one piece elsewhere. A join therefore keeps the density condition
    of its pieces up to a factor `4`. Both are stated, for two
    functions of the label and the radius rather than for the families
    of #12159, in *The tools for families of leaves with margins*
    below.
  - *The second density product as a property of a leaf.* In
    `ConvexShape/Margin.lean`, next to `IsShapeLevelMarginAt`, for `H`
    differentiable at `q` with `0 < Hₜ` and `c = -Hₛ / Hₜ`:
    `sqrt_mul_abs_div_add_sqrt_eq_mul_one_add_one_div_deriv`: if the
    leaf of `H` through `q = (χ r ^ 2, r ^ 2)` is the graph of `χ`
    (`H (χ r' ^ 2, r' ^ 2) = H q` for `r'` near `r`), `χ`
    differentiable at `r`, `0 < r`, `0 < χ r` and `0 < deriv χ r`, then
    `√q.1 * |c| + √q.2 = r * (1 + 1 / deriv χ r)`; and
    `sqrt_mul_abs_div_add_sqrt_eq_mul_one_add_abs_deriv`: if the leaf
    through `q = (R ^ 2, ρ R ^ 2)` is the graph of `ρ` over `R`, `ρ`
    differentiable at `R`, `0 < R` and `0 < ρ R`, then
    `√q.1 * |c| + √q.2 = ρ R * (1 + |deriv ρ R|)`. Proof: differentiating
    the leaf at `r` (or `R`) gives `c = r / (χ * χ')`
    (or `c = ρ * ρ' / R`). Over `r` the hypothesis `0 < deriv χ r` is
    what `IsConvexShapeAt.deriv_pos` gives, from the `levi` field of
    `IsConvexShapeAt` (the book's (4.3)), and what
    `isShapeLevelMarginAt_shapeGraph_iff` assumes.
  - *The qualitative statements stay.* `exists_isConvexShapeAt_eq_max`
    and `exists_isConvexShapeOverRAt_eq_min` are not strengthened: they
    give strict `i`-convexity, which a margin `ε = 0` does not, they need
    no positive slopes or width bound, and their uses
    (`exists_isConvexShapeAt_eqOn_Iic_Ici` and the families of 14d5 and
    14d6) are on the qualitative route. The margin forms are new
    statements beside them, as for the leaves.
  - *Building issues*, in order; this follows Lemma 4.13 (d) of
    `CieliebakEliashberg2012` with margins, as its Propositions 4.33
    and 4.34 use the joins:
    - `isShapeLevelMarginAt_shapeGraphOverR_iff`,
      `sqrt_mul_abs_div_add_sqrt_eq_mul_one_add_one_div_deriv` and
      `sqrt_mul_abs_div_add_sqrt_eq_mul_one_add_abs_deriv`
      (`ConvexShape/Margin.lean`), about 150 lines, blocked by the
      building issue of the leaf forms above.
    - `Filter.EventuallyEq.shapeGraph`,
      `isShapeLevelMarginAt_shapeGraph_smoothedMax` and
      `isShapeLevelMarginAt_shapeGraph_smoothedMax_of_imp`
      (`ConvexShape/JoinMargin.lean`), about 200 lines, blocked by the
      building issue of `isShapeLevelMarginAt_shapeGraph_iff` above.
    - `Filter.EventuallyEq.shapeGraphOverR`,
      `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin` and
      `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin_of_imp` (same
      file), about 300 lines, blocked by the first two.

  *The tools for families of leaves with margins (#12344).* The
  families of #12345 and #12346 are built from the leaves with margins
  above, dilated, shifted and joined, and turned into level functions
  by the lemmas of `ShapeFoliation/Level.lean`. What they share is
  stated once here, before any family is chosen: the dilations, the
  passage from a margin to the hypotheses and to the level function of
  those lemmas, the speed of a dilated family, and the density of a
  join. All constants are explicit. The book (`CieliebakEliashberg2012`,
  §4.7) uses these facts inside the proofs of Propositions 4.33 and
  4.34 and states none of them; the margins are those of its
  Proposition 4.30, and the joins those of its Lemma 4.13 (d).
  - *Dilations.* In `ConvexShape/Margin.lean`, as API of the predicate:
    `isShapeLevelMarginAt_comp_const_smul_iff`: for `0 < λ`, any `H`
    and `q`, `IsShapeLevelMarginAt ε (fun q' ↦ H (λ • q')) q` holds if
    and only if `IsShapeLevelMarginAt ε H (λ • q)`. No smoothness is
    needed: `λ • ·` is a continuous linear equivalence, so the first
    and second derivatives of `H ∘ (λ • ·)` at `q` are those of `H` at
    `λ • q` composed with it (`ContinuousLinearEquiv.comp_right_fderiv`,
    then `ContinuousLinearEquiv.comp_fderiv` for the composition on the
    right in the space of linear maps). Then `Hₜ` is multiplied by `λ`,
    `c` is unchanged and `κ` is
    multiplied by `λ`; the constraints at `λ • q` are those at `q`
    after `S ↦ λ * S`, and `κ * S` is unchanged.
    In a new file `Surround/ConvexShape/MarginShape.lean`, which
    imports `ConvexShape/Margin.lean` (planned at about 950 lines),
    the two forms for leaves, the margin forms of
    `IsConvexShapeAt.rescale`:
    `IsShapeLevelMarginAt.shapeGraph_rescale`: for `0 < ℓ`, `χ` `C²` at
    `r`, `0 < r` and `0 < χ r`, the margin `ε` of `shapeGraph χ` at
    `(χ r ^ 2, r ^ 2)` gives the margin `ε` of
    `shapeGraph fun r' ↦ ℓ * χ (r' / ℓ)` at
    `((ℓ * χ r) ^ 2, (ℓ * r) ^ 2)`; and
    `IsShapeLevelMarginAt.shapeGraphOverR_rescale`: for `0 < ℓ`, `ρ`
    `C²` at `R`, `0 < R` and `0 < ρ R`, the same for
    `shapeGraphOverR ρ` at `(R ^ 2, ρ R ^ 2)` and
    `shapeGraphOverR fun R' ↦ ℓ * ρ (R' / ℓ)` at
    `((ℓ * R) ^ 2, (ℓ * ρ R) ^ 2)`. Proof: for `0 < ℓ`,
    `shapeGraph (fun r' ↦ ℓ * χ (r' / ℓ)) q' =
    ℓ * shapeGraph χ ((ℓ ^ 2)⁻¹ • q')` for every `q'`, since
    `√(x / ℓ ^ 2) = √x / ℓ` for all `x`; then the previous iff with
    `λ = (ℓ ^ 2)⁻¹`, and `isShapeLevelMarginAt_comp_iff` for
    `g = (ℓ * ·)`, which needs `shapeGraph χ` `C²` at the point
    (`contDiffAt_shapeGraph`). Over `R` the same with
    `shapeGraphOverR`. The Struwe shapes need no lemma of their own:
    `struweShape_eq_mul_struweShape_one` writes `struweShape δ K c` as
    the rescaling by `δ` of `struweShape 1 K (c / δ)`, so
    `shapeGraph_rescale` moves a margin at `r / δ` of the latter to a
    margin at `r` of the former.
  - *The margin of a level function.* `exists_contDiff_shapeLevel` and
    its variants produce a level function `φ` whose leaves are the
    given ones, while the margins above are those of `shapeGraph χ` or
    `shapeGraphOverR ρ`. The predicate depends on the leaf only, which
    `isShapeLevelMarginAt_iff_of_curve`, in `ConvexShape/Margin.lean`,
    states for every kind of leaf at once: let `γ : ℝ → ℝ × ℝ` be `C²`
    at `x` with `deriv γ x ≠ 0`, `q = γ x`, `H` and `H'` `C²` at `q`
    with `0 < Hₜ` and `0 < H'ₜ`, and `H ∘ γ` and `H' ∘ γ` constant near
    `x`. Then `IsShapeLevelMarginAt ε H q ↔ IsShapeLevelMarginAt ε H' q`
    for every `ε`. Proof: differentiating `H ∘ γ` once gives
    `Hₛ * γ₁' + Hₜ * γ₂' = 0`, so `γ₁' ≠ 0` (else `γ' = 0`) and
    `c = γ₂' / γ₁'`; differentiating twice (Tau Ceti's
    `TauCeti.fderiv_fderiv_comp_apply`), with `γ' = γ₁' • (1, c)`,
    gives `κ = (c * γ₁'' - γ₂'') / γ₁' ^ 2`. Both are the same for `H'`,
    and the predicate depends on `q`, the sign of `Hₜ`, `c` and `κ`
    only. The curves are `r' ↦ (χ r' ^ 2, r' ^ 2)` over `r`,
    `R' ↦ (R' ^ 2, ρ R' ^ 2)` over `R` and `s' ↦ (s', T s')` over `s`,
    each with nonzero derivative where `0 < r`, `0 < R`, or always.
    `isShapeLevelMarginAt_comp_iff` is the case `γ` a leaf of `H` and
    `H' = g ∘ H`, but stays as it is.
  - *The convexity input of the level lemmas.* The level lemmas ask for
    strict `IsConvexShapeAt` (over `r`) or `IsConvexShapeOverRAt` (over
    `R`) on every leaf, and the pieces of #12345 and #12346 carry
    `IsShapeLevelMarginAt`. Proving both for every piece would repeat
    each computation, so a positive margin gives the qualitative
    property, in `ConvexShape/MarginShape.lean`:
    `IsShapeLevelMarginAt.isConvexShapeAt`: for `χ` `C²` at `r`,
    `0 < r`, `0 < χ r` and `0 < ε`, the margin `ε` of `shapeGraph χ` at
    `(χ r ^ 2, r ^ 2)` gives `IsConvexShapeAt χ r`. Proof: the `pos`
    field is `0 < χ' / (2 * r)` (`fderiv_shapeGraph_apply`), so
    `0 < χ'`, and `isShapeLevelMarginAt_shapeGraph_iff` gives (4.3)
    and (4.4) with the positive margins `2 * ε * χ' / r` and
    `2 * ε * (χ' ^ 3 + χ') / r`, hence strictly (`isConvexShapeAt_iff`).
    `IsShapeLevelMarginAt.isConvexShapeOverRAt`: for `ρ` `C²` at `R`,
    `0 < R`, `0 < ρ R` and `0 < ε`, the margin `ε` of
    `shapeGraphOverR ρ` at `(R ^ 2, ρ R ^ 2)` gives
    `IsConvexShapeOverRAt ρ R`, by `isShapeLevelMarginAt_shapeGraphOverR_iff`,
    whose margins `2 * ε / ρ R` and `2 * ε * (1 + ρ' ^ 2) / ρ R` are
    positive, and `isConvexShapeOverRAt_iff`. `0 < ε` is needed: the
    leaf `S` with `a = 1` has the margin `0` and meets (4.3) with
    equality. Near the axis, where the leaves are graphs `t = T u s`,
    the pieces prove the hypothesis of `isShapeLevelMarginAt_of_graph`,
    `T' + 2 * s * max T'' 0 ≤ 1 - 2 * ε`, which with `0 < ε` is the
    strict condition of `exists_contDiff_shapeLevel_overS` and
    `exists_contDiff_shapeLevel_overR_overS`; no lemma is needed there.
    No qualitative Levi positivity is added beside
    `IsConvexShapeAt.isLeviPosLevelAt`: the level lemmas give
    `IsLeviPosShapeLevelAt` of `φ` themselves, and the assembly
    (#12117) reads `IsLeviPosLevelAt Ψ` off `IsShapeLevelMarginAt` with
    `ε > 0` (item 2 of *The route past the points of slope one
    (#12632)*), not off the convex shapes, so such a lemma would have
    no use.
  - *The variants of the level lemma.* Each family goes through the
    lemma of its kind of leaf, with the label `ℓ` of that lemma
    (`φ = -ℓ` on the leaf `ℓ`):
    - over `r`, leaves `R = χ ℓ r` (the joins of `smoothedMax` and the
      Struwe pieces): `exists_contDiff_shapeLevel`, with `uncurry χ`
      smooth on `Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂`, `IsConvexShapeAt (χ ℓ) r`
      from `IsShapeLevelMarginAt.isConvexShapeAt`, and
      `0 < ∂χ/∂ℓ`;
    - over `R`, leaves `r = ρ ℓ R` (the joins of `smoothedMin`, the
      standard leaves and the turn near the cylinder):
      `exists_contDiff_shapeLevel_overR`, with `IsConvexShapeOverRAt`
      from `IsShapeLevelMarginAt.isConvexShapeOverRAt` and
      `∂ρ/∂ℓ < 0`;
    - near the axis, cylinders below their own radius `δ` that turn up
      over `R` (#12345): `exists_contDiff_shapeLevel_overR_overS`, with
      the hypotheses of the previous item for `R > 0`, `0 ≤ ∂ρ/∂R`, and
      on `T` (`ρ ^ 2 = T u (R ^ 2)` for `R ^ 2 < σ`) `0 < T`,
      `0 ≤ T'`, `∂T/∂u < 0` and the strict condition above.
      `exists_contDiff_shapeLevel_overS` alone serves a piece that
      reaches the axis and is not a graph over `R` for `R > 0`, which
      no piece of this route is.
    In each case the margin of `φ` at a point of a leaf is that of the
    leaf's `shapeGraph`, `shapeGraphOverR` or `T`, by
    `isShapeLevelMarginAt_iff_of_curve`, as `φ` is smooth there with
    `0 < φₜ` and constant on the leaf. Two of these lemmas applied to
    one family on overlapping regions give functions that agree on the
    leaves they share, both being minus the label; gluing the regions
    is for the families and the assembly.
  - *The speed of a dilated family.* In a new file
    `Surround/ShapeFoliation/Density.lean`, importing Mathlib's
    calculus only. `hasDerivAt_mul_apply_div`: for `λ : ℝ → ℝ` with
    `HasDerivAt λ λ' u` and `λ u ≠ 0`, `P : ℝ → ℝ → ℝ` with `uncurry P`
    differentiable at `(u, x)`, `x = y / λ u`, the function
    `u' ↦ λ u' * P u' (y / λ u')` has at `u` the derivative
    `λ u * ∂P/∂u + λ' * (P u x - x * ∂P/∂x)`, the partial derivatives
    taken at `(u, x)`. Divided by its value `λ u * P u x ≠ 0`, the
    relative speed is
    `λ' / λ u * (1 - e) + (∂P/∂u) / P u x`, with `e = x * (∂P/∂x) / P u x`
    the log-slope of the undilated leaf at `x`, which is also that of
    the dilated leaf at `y`; this form is
    `deriv_mul_apply_div_div_eq`. The variable `y` is `R` for leaves
    `r = ρ u R` over `R` and `r` for leaves `R = χ ℓ r` over `r`, and
    `P` constant in the label is a dilation alone (the speed
    `λ' / λ * (1 - e)` of *What the new families do instead*), while
    `P` that moves is the second motion near `e = 1`. Then:
    - over `r`, `sq_mul_fderiv_apply_zero_one_eq`, in the same file:
      if `H (χ ℓ' r' ^ 2, r' ^ 2) = -ℓ'` for `(ℓ', r')` near `(ℓ, r)`,
      `H` is differentiable at `q = (χ ℓ r ^ 2, r ^ 2)` and `uncurry χ`
      at `(ℓ, r)`, then
      `r ^ 2 * fderiv ℝ H q (0, 1) = r * χ' / (2 * ∂χ/∂ℓ)`, by the
      chain rule in `ℓ` and in `r` (the first also forces
      `∂χ/∂ℓ ≠ 0`). So `t * φₜ = e / (2 * (∂χ/∂ℓ) / χ)`, the log-slope
      over twice the relative speed, for the `φ` of
      `exists_contDiff_shapeLevel`, which states only the sign of `φₜ`;
    - over `R`, `sq_mul_fderiv_apply_zero_one_eq_of_overR`, in the same
      file: if `H (R ^ 2, ρ u' R ^ 2) = -u'` for `u'` near `u`, `H` is
      differentiable at `q = (R ^ 2, ρ u R ^ 2)` and `u' ↦ ρ u' R` at
      `u`, then
      `ρ u R ^ 2 * fderiv ℝ H q (0, 1) = -ρ u R / (2 * ∂ρ/∂u)`, by
      the chain rule (which also forces `∂ρ/∂u ≠ 0`). This is the
      formula `t * Hₜ = -1 / (2 * ∂(log ρ)/∂u)` of *The density
      condition in the label*, for the `φ` of
      `exists_contDiff_shapeLevel_overR` and
      `exists_contDiff_shapeLevel_overR_overS`, which state only the
      sign of `φₜ`.
  - *The density of a join.* In the files of `smoothedMax` and
    `smoothedMin`, since they hold for any two functions:
    - over `r`, `fderiv_smoothedMax_apply_div_mem_uIcc`
      (`Analysis/SpecialFunctions/SmoothedMax/Basic.lean`): for a normed
      space `E`, `F₁`, `F₂ : E → ℝ` differentiable at `x`, `u v : E`
      and `0 < fderiv ℝ Fᵢ x u`, the ratio
      `fderiv ℝ F x v / fderiv ℝ F x u` for
      `F = fun y ↦ smoothedMax δ (F₁ y) (F₂ y)` lies in the `uIcc` of
      the ratios of `F₁` and `F₂`. By `hasFDerivAt_smoothedMax_weighted`
      both derivatives are combinations with the same weights `w`,
      `1 - w`, so the ratio is a weighted mediant. With `E = ℝ × ℝ`,
      `F = uncurry χ` at `(ℓ, r)`, `u = (1, 0)` and `v = (0, 1)`, the
      value `t * φₜ = r / 2 * (∂χ/∂r) / (∂χ/∂ℓ)` of the join lies
      between those of the pieces at the same `(ℓ, r)`, for any `δ`;
    - over `R`, in `Analysis/SpecialFunctions/SmoothedMax/SmoothedMin.lean`,
      for `f₁`, `f₂ : ℝ → ℝ` differentiable at `u`, `0 < δ`,
      `δ ≤ fᵢ u`, `deriv fᵢ u ≤ 0`, `vᵢ = -deriv fᵢ u / fᵢ u` and `v`
      the same for `f = fun u' ↦ smoothedMin δ (f₁ u') (f₂ u')`:
      `min_le_neg_deriv_smoothedMin_div`, `min v₁ v₂ ≤ v`, and
      `neg_deriv_smoothedMin_div_le_four_mul_max`,
      `v ≤ 4 * max v₁ v₂`. Proof: `deriv_smoothedMin_weighted` writes
      `v` as `(w * f₁ u * v₁ + (1 - w) * f₂ u * v₂) / f u`; `f u ≤ fᵢ u`
      (`smoothedMin_le_left`, `_right`) gives the lower bound. If
      `|f₁ u - f₂ u| < δ`, then `fᵢ u ≤ min + δ ≤ 2 * min` and
      `f u ≥ min - δ / 2 ≥ min / 2` (`min_sub_le_smoothedMin`), so
      `fᵢ u ≤ 4 * f u`; otherwise `w` is `0` or `1`
      (`smoothedSign_of_le`, `smoothedSign_of_le_neg`) and `f u` is the
      smaller value (`smoothedMin_eq_min`), so `v` is its `vᵢ`. Applied
      to `fᵢ = fun u' ↦ ρᵢ u' R`, `v` is the relative speed
      `-∂(log ρ)/∂u` of *The density condition in the label*.
    So a join keeps the density condition of its pieces: exactly over
    `r`, up to the factor `4` over `R`. The factor is what the bound
    `δ ≤ m` of *The width, in place of compactness* gives.
  - *Building issues*, in order, each blocked by the earlier ones it
    names:
    - `isShapeLevelMarginAt_comp_const_smul_iff` and
      `isShapeLevelMarginAt_iff_of_curve` (`ConvexShape/Margin.lean`),
      about 200 lines, blocked by the building issue of
      `IsShapeLevelMarginAt` above.
    - `IsShapeLevelMarginAt.shapeGraph_rescale`,
      `IsShapeLevelMarginAt.shapeGraphOverR_rescale`,
      `IsShapeLevelMarginAt.isConvexShapeAt` and
      `IsShapeLevelMarginAt.isConvexShapeOverRAt`
      (`ConvexShape/MarginShape.lean`), about 200 lines, blocked by the
      first, by the building issue of
      `isShapeLevelMarginAt_shapeGraph_iff` and by the first building
      issue of the join (`isShapeLevelMarginAt_shapeGraphOverR_iff`).
    - `hasDerivAt_mul_apply_div`, `deriv_mul_apply_div_div_eq`,
      `sq_mul_fderiv_apply_zero_one_eq` and
      `sq_mul_fderiv_apply_zero_one_eq_of_overR`
      (`ShapeFoliation/Density.lean`), about 150 lines, blocked by
      nothing open.
    - `fderiv_smoothedMax_apply_div_mem_uIcc`,
      `min_le_neg_deriv_smoothedMin_div` and
      `neg_deriv_smoothedMin_div_le_four_mul_max`
      (`SmoothedMax/Basic.lean`, `SmoothedMax/SmoothedMin.lean`), about
      150 lines, blocked by nothing open.

  *The Struwe stretch near the axis (#12411).* The part of each leaf of
  #12345 from its Struwe piece out to where the family of #12346 takes
  it over. Write `P c x = struweShape 1 1 c x`, the Struwe shape of width
  `1` with value `c` at `1`, so that `deriv (P c) x = 1 / √(log x)` for
  `1 < x` (`deriv_struweShape`), and
  `E c x = x * deriv (P c) x / P c x`, the log-slope over `r` of the leaf
  `R = P c x`; the log-slope `e` over `R` of *What the new families do
  instead* is `1 / E`, so `{e ≥ 1}` is `{E ≤ 1}`.
  - *The labelling by dilations.* Fix `α > 0`, the relative speed of the
    cylinders (#12345 takes it within a power of `γ` of
    `1 / (128 * γ ^ 2)`), a first label `u₀` and `c₀ ≥ 7`, and put
    `λ u = exp (-α * (u - u₀))` and `c̃ u = c₀ * exp (2 * α * γ ^ 2 * (u - u₀))`.
    The leaf `u` is `χ u = struweShape (λ u) 1 (λ u * c̃ u)`: its own `δ`
    is `λ u`, and its value at `δ` is `c̃ u * δ`, so `c̃ u = χ u δ / δ`. By
    `struweShape_eq_mul_struweShape_one`,
    `χ u r = λ u * P (c̃ u) (r / λ u)`: each leaf is the dilation by
    `λ u` of a leaf of width `1`, and the family is smooth in `(u, r)` on
    `{λ u < r}` by `contDiffOn_uncurry_struweShape` at `δ = 1`. Over a
    range of labels of length `Δ`, `λ` falls by the factor
    `exp (-α * Δ)`, while `c̃` grows by `exp (2 * α * γ ^ 2 * Δ)`, which
    is at most `exp (Δ / 64)` for the `α` above: the dilation spreads the
    turns, and the second factor stays bounded. A shape `struweShape δ K c`
    with another base point `K` is `struweShape δ 1 (χ δ)` on `Ici δ`,
    by `struweShape_eq_struweShape_apply_mul`, so `K = 1` loses nothing.
  - *The speed.* By `hasDerivAt_mul_apply_div`, with `P u x = P (c̃ u) x`,
    `∂P/∂u = c̃' u` (`struweShape_add`) and `∂P/∂x = deriv (P c) x`,
    the label derivative at `r = λ u * x` is
    `∂χ/∂u = λ u * D u x`, where
    `D u x = 2 * α * γ ^ 2 * c̃ u - α * (P c x - x * deriv (P c) x)`, at
    `c = c̃ u`: the first term is the second motion, a shift of `c / δ`,
    and the second the dilation, `λ' / λ * (1 - E)` times `P`. So the
    density quantity of *The density condition in the label* is
    `t * Hₜ = r * χ' / (2 * ∂χ/∂u) = x * deriv (P c) x / (2 * D u x)`,
    the dilation keeping the slope. The second motion uses no shape but
    `struweShape`: its parameters are a dilation and a shift, and every
    motion of a Struwe piece of fixed `K` is a combination of the two.
  - *The crossing point.* `x ↦ P c x - x * deriv (P c) x` is strictly
    increasing on `Ioi 1`, with derivative `1 / (2 * √(log x) ^ 3)`
    (`iteratedDeriv_two_struweShape`), tends to `-∞` at `1`, and is
    positive at `exp (4 / c ^ 2)`. So for `c ≥ 7` there is exactly one
    `x_e` with `E c x_e = 1`, and
    `x_e ∈ Ioo (exp (1 / (c + 1) ^ 2)) (exp (4 / c ^ 2))`. Proof: on
    `Icc 1 (exp (9 / c ^ 2))`, `c ≤ P c x ≤ c + 1`
    (`struweShape_sub_struweShape_one_mem_Icc`, as
    `√2 * √(x ^ 2 - 1) ≤ 1` there for `c ≥ 7`); at
    `x = exp (1 / (c + 1) ^ 2)`, `x * deriv (P c) x = x * (c + 1) > P c x`;
    at `x = exp (4 / c ^ 2)`, `x * deriv (P c) x = x * c / 2 < P c x`. In
    terms of the leaf: the tangent of `χ u` passes through the origin at
    `r = δ * x_e` with `log (r / δ)` between `δ ^ 2 / (χ δ + δ) ^ 2` and
    `4 * δ ^ 2 / χ δ ^ 2`, where `δ = λ u` and `χ = χ u`. For `c = 65 / 8`,
    the Struwe piece of `struweSwitchLeaf` at `ℓ = 7 * δ`, this is
    `log (r / δ) ∈ Ioo (64 / 5329) (256 / 4225)`.
  - *The second motion on all of `{E ≤ 1}`.* Let the stretch be the
    `x ∈ Ioc 1 (exp (9 / c ^ 2))` with
    `P c x - x * deriv (P c) x ≤ γ ^ 2 / 2 * P c x`, that is
    `E c x ≥ 1 - γ ^ 2 / 2`. The bound on `x` matters: as `x → ∞`,
    `1 - E c x` behaves like `1 / (2 * log x)`, so the inequality holds
    again far out, where `D` is negative. Put
    `g x = (1 - γ ^ 2 / 2) * P c x - x * deriv (P c) x`; with
    `s = √(log x)`, its derivative is
    `(1 - γ ^ 2 * s ^ 2) / (2 * s ^ 3)`, positive while `s < 1 / γ`,
    hence on all of `Ioc 1 (exp (9 / c ^ 2))`, where `s ≤ 3 / c < 1`.
    `g x_e = -γ ^ 2 / 2 * P c x_e < 0`, and `g` is positive at
    `exp (9 / c ^ 2)`, where `2 * x * deriv (P c) x ≤ P c x`. So the
    stretch is `Ioc 1 X`, with `X` the unique zero of `g` in
    `Ioo x_e (exp (9 / c ^ 2))`. On `Ioc 1 x_e` the dilation term
    of `D` is nonnegative, so `D ≥ 2 * α * γ ^ 2 * c`; on `Icc x_e X` it
    is at most `α * γ ^ 2 * (c + 1) / 2`, so
    `α * γ ^ 2 * c ≤ D ≤ 2 * α * γ ^ 2 * c`. The label derivative
    therefore has the strict sign `0 < ∂χ/∂u` on the whole stretch, as
    `exists_contDiff_shapeLevel` asks.
    - *Density.* With `γ ∈ Ioo 0 1`, on all of the stretch
      `1 / (8 * α) ≤ t * Hₜ ≤ 1 / (α * γ ^ 2)`. On `Ioc 1 x_e`:
      `c ≤ P ≤ x * P'` gives `D ≤ (1 + 2 * γ ^ 2) * α * x * P'`, hence
      the lower bound; and either `x * P' ≥ 2 * P`, so
      `D ≥ α * x * P' / 2` and `t * Hₜ ≤ 1 / α`, or
      `x * P' < 2 * P ≤ 4 * c`, and `D ≥ 2 * α * γ ^ 2 * c` gives the
      upper bound. On `Icc x_e X`: `x * P' ∈ Icc (c / 2) (c + 1)` and the
      bounds on `D`. The ratio of the two bounds is `8 / γ ^ 2`. For the
      second product, `1 / χ' = √(log x) ≤ 3 / c ≤ 1` on the stretch.
    - *Margin.* `isShapeLevelMarginAt_struweShape_of_le_of_mem_Ioc` with
      `δ = λ u`, `R = δ * exp (9 / c ^ 2)` and `m = c * δ` (its
      conditions read `12 * exp (9 / c ^ 2) ≤ 3 * c ^ 2` and
      `108 * exp (9 / c ^ 2) ≤ c ^ 4`, true for `c ≥ 7`) gives
      `IsShapeLevelMarginAt (1 / (8 * (1 + 9 / c ^ 2)))` at every point
      of the leaf over `Ioc δ R`, and that `ε` is at least `1 / 10`: an
      absolute constant, on the whole stretch and on the cylinder side of
      it.
    - *Why the stretch ends just past the crossing.* Wherever
      `1 - E c x = η > 0`, the sign needs
      `c̃' > α * (P - x * P') = α * η * P ≥ α * η * c̃`, so over a range of
      labels of length `Δ` the shift multiplies `c̃` by at least
      `exp (α * η * Δ)`. With `α` of order `1 / γ ^ 2` and `Δ` about one,
      `c̃` stays bounded only if `η` is at most of order `γ ^ 2`. A
      longer Struwe stretch would need `c / δ` exponentially large in
      `1 / γ ^ 2`, and the crossing and the slopes would move with
      it. So past `X` the motion of the leaf is that of #12346, not a
      shift of `c / δ`.
  - *The hand-over.* The radii `r = λ u * x` with `x ∈ Icc x_e X` form
    an interval of length at least
    `γ ^ 2 / (2 * c ^ 2)`, since the derivative of `P - x * P'` is at
    most `(c + 1) ^ 3 / 2` there and `(c + 1) ^ 3 ≤ 2 * c ^ 3`. There the
    stretch has, with `c = c̃ u`: the leaf
    `χ u = struweShape (λ u) 1 (λ u * c̃ u)`, of slope
    `χ' ∈ Icc (c / 3) (c + 1)` and log-slope
    `E ∈ Icc (1 - γ ^ 2 / 2) 1`; the label derivative
    `∂χ/∂u ∈ Icc (α * γ ^ 2 * c * λ u) (2 * α * γ ^ 2 * c * λ u)`; the
    relative speed `∂(log χ)/∂u ∈ Icc (α * γ ^ 2 / 2) (2 * α * γ ^ 2)`;
    `t * Hₜ ∈ Icc (1 / (8 * α * γ ^ 2)) (1 / (α * γ ^ 2))`; and the
    margin `1 / 10`. #12346 does not join there: it leaves the stretch
    over `R` at `x = exp (1 / 100) < x_e` (*The leaves past the Struwe
    stretch (#12494)*). On the
    cylinder side, #12412 joins over `R` at radii in `Ioo δ (δ * x_e)`,
    where `D ≥ 2 * α * γ ^ 2 * c`.
  - The book (`CieliebakEliashberg2012`, §4.7) uses Struwe's solutions
    of Lemma 4.31 with the margins of Proposition 4.30 and does not label
    them; the labelling, the second motion and their bounds are this
    design's.
  - *Building issues*, in order, in a new file
    `Surround/StruweStretch.lean`, importing `SpecialShape.lean` and,
    from the later issues on, `Surround/StruweMargin.lean` and
    `ShapeFoliation/Density.lean`:
    - `strictMonoOn_struweShape_one_sub_mul_deriv` (the monotonicity
      above, for every `c`), `struweShape_one_mem_Icc_of_le_exp`
      (`P c x ∈ Icc c (c + 1)` on `Icc 1 (exp (9 / c ^ 2))` for
      `7 ≤ c`), `two_mul_mul_deriv_struweShape_one_le` (at
      `exp (9 / c ^ 2)`) and `existsUnique_struweShape_one_eq_mul_deriv`
      (the crossing `x_e`, unique in `Ioi 1`, in
      `Ioo (exp (1 / (c + 1) ^ 2)) (exp (4 / c ^ 2))`),
      `strictMonoOn_one_sub_mul_struweShape_one_sub_mul_deriv` (`g`
      strictly increasing on `Ioc 1 (exp (9 / c ^ 2))` for
      `γ ∈ Ioo 0 1` and `7 ≤ c`) and
      `existsUnique_one_sub_mul_struweShape_one_eq_mul_deriv` (the end
      `X` of the stretch, the unique zero of `g` in
      `Ioc 1 (exp (9 / c ^ 2))`, in `Ioo x_e (exp (9 / c ^ 2))`), about
      300 lines, blocked by nothing open.
    - `isShapeLevelMarginAt_struweShape_of_le_exp`: for `0 < δ`,
      `7 * δ ≤ c` and `r ∈ Ioc δ (δ * exp (9 * δ ^ 2 / c ^ 2))`, the
      margin `1 / 10` of `shapeGraph (struweShape δ 1 c)` at
      `(struweShape δ 1 c r ^ 2, r ^ 2)`, about 80 lines, blocked by the
      first and by the building issue of
      `isShapeLevelMarginAt_struweShape_of_le_of_mem_Ioc`.
    - `hasDerivAt_struweShape_mul_label` (for `λ`, `c̃` with derivatives
      `λ'`, `c̃'` at `u` and `0 < λ u < r`, the derivative
      `λ u * (c̃' + λ' / λ u * (P - x * P'))` in `u` of
      `struweShape (λ u) 1 (λ u * c̃ u) r`, at `x = r / λ u`), and
      `pos_and_mem_Icc_struweShape_label_speed` (for `0 < α`,
      `γ ∈ Ioo 0 1`, `7 ≤ c` and `x ∈ Ioc 1 (exp (9 / c ^ 2))` with
      `P c x - x * deriv (P c) x ≤ γ ^ 2 / 2 * P c x`: `D` positive and
      between the bounds above, and
      `x * deriv (P c) x / (2 * D) ∈ Icc (1 / (8 * α)) (1 / (α * γ ^ 2))`,
      with the sharper bounds of the hand-over on `Icc x_e X`), about
      300 lines, blocked by the first and by the building issue of
      `hasDerivAt_mul_apply_div`.

  *The cylinders near the axis (#12412).* The part of each leaf of
  #12345 from the axis to the Struwe stretch of #12411: a cylinder below
  the leaf's own `δ = λ u`, a turn up over `R`, and the over-`R` join of
  #12158 to the Struwe piece just above `δ`. The labels `λ u`, `c̃ u` and
  `α` are those of #12411, with `c₀ = 7` and a range of labels on which
  `c̃ u ≤ 8`, that is `2 * α * γ ^ 2 * (u₂ - u₀) ≤ log (8 / 7)`; every
  constant below is absolute. The book (`CieliebakEliashberg2012`,
  §4.7) puts the cylinder `r = δ` and the Struwe solutions of Lemma 4.31
  together with a corner, under the margins of Proposition 4.30; the
  turn, its labelling and its bounds are this design's.
  - *One leaf of width one, moved by the label.* Write
    `y = R / λ u` and `v = y - c̃ u`. Since `struweShape 1 1 c = c +
    struweShape 1 1 0` (`struweShape_add`), the Struwe piece of the leaf
    `u` over `R` is `r = λ u * σ (v)` for `v > 0`, where
    `σ = struweOverR`, the inverse of `P 0 = struweShape 1 1 0` on
    `Ioi 1` (`Function.invFunOn` on `Ioi 1`, as in `leafOverR`). The
    whole leaf is
    `ρ u R = λ u * axisLeaf (R / λ u - c̃ u)`, with
    `axisLeaf v = smoothedMin w (σ̂ v) (Q v)`, `w = 1 / 2000`, the
    clamped curve `σ̂ v = σ v` for `0 < v` and `σ̂ v = 1` for `v ≤ 0`
    (the `max δ (leafOverR …)` of `assembledCylinderLeaf` at `δ = 1`, as
    `1 < σ v`), and the turn `Q` below. So the leaf of width one depends on
    `c̃ u` only through the shift `v`, and the label moves it by the
    dilation `λ u` and the shift `c̃ u`, the two motions of #12411. The
    lemmas of `leafOverR` are not used for `σ`: they ask for
    `IsConvexShapeAt` on all of `Ioi δ`, which `struweShape 1 1 0` does
    not have, as it vanishes at `1`. `σ` gets its own API instead, from
    `strictMonoOn_struweShape` and the local inverse as `leafOverR` uses
    it, with `ContDiffAt.deriv_to_local_left_inverse` and
    `ContDiffAt.iteratedDeriv_two_to_local_left_inverse`
    (`Analysis/Calculus/Deriv/Inverse.lean`): `σ` is smooth on `Ioi 0`
    with `1 < σ v`, `deriv σ v = √(log (σ v))` (`deriv_struweShape`) and
    `iteratedDeriv 2 σ v = 1 / (2 * σ v)` (`iteratedDeriv_two_struweShape`),
    and `2 * √(log x) ≤ P 0 x ≤ 2 * x * √(log x)` for `1 ≤ x`, by
    comparing derivatives, so `σ v ≤ exp (v ^ 2 / 4)`.
  - *The turn.* The profiles of `CylinderLeaves/` (`exists_bendProfile`
    of slope `7 / 4`, `exists_cylinderLeafProfile` of slope `1 / 2`)
    cannot serve here: the turn meets the Struwe piece at `y ≈ c̃ u ≥ 7`
    and `r ≈ λ u`, so a slope `ρ'` over `R` gives the log-slope
    `e = y * ρ' / ρ` of about `7 * ρ'`, and where `e > 1` the dilation
    moves the leaf against its cylinder (*What the new families do
    instead*). The turn is built from the same ramp,
    `Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le`, with a smaller
    slope: take `f₁` for `(a, b, s) = (-2 / 9, 0, 1 / 18)` and `f₂` for
    `(-1 / 100, 0, 1 / 18)`, and
    `Q v = 999 / 1000 + f₁ v - f₁ 0 - f₂ (v - 11 / 50)`. Then `Q` is
    smooth, `Q v = 999 / 1000 + v / 18` on `Icc 0 (21 / 100)`, `Q` is a
    constant `κ₀ ∈ Icc (999 / 1000 - 1 / 81) (999 / 1000)` on
    `Iic (-2 / 9)` and a constant in `Icc 1.0106 1.0113` on
    `Ici (11 / 50)`, `0 ≤ Q' ≤ 1 / 18`, `Q'' ≤ 1 / 2` everywhere, and
    `Q'' ≤ 0` on `Ici 0` (the slope of `f₁` is constant there, and that
    of `f₂` is monotone). So `Q ≤ 1 - 2 * w` on `Iic 0` and
    `Q ∈ Icc 0.986 1.012` everywhere.
  - *The corner.* On `Iic 0`, `σ̂ - Q ≥ 2 * w`, so `axisLeaf = Q` on a
    neighbourhood of `Iic 0` (`smoothedMin_eq_right`): the kink of `σ̂`
    at `v = 0` is never seen, and `axisLeaf` is smooth on all of `ℝ`
    (`ContDiff.smoothedMin` where `σ̂ = σ`). In terms of the leaf `u`:
    up to the height `R = λ u * c̃ u` of the corner of its Struwe piece,
    the leaf stays at `r ≤ (1 - 2 * w) * λ u`
    (`smoothedMin_le_right`), so it contains no segment of its own
    cylinder `r = δ` below its Struwe piece, and the corner point
    `(R, r) = (c̃ u * δ, δ)` of that piece is not on it. The point lies on
    another leaf, on that leaf's cylinder or turn, where it is smooth.
    The leaves are disjoint because `∂ρ/∂u < 0` everywhere (below), as
    *The corner* of the route says; their distinct `δ` do not give it.
  - *The hand-over to the Struwe piece.* At `v = 1 / 9`,
    `σ ≤ exp (1 / 324) < 1.0031` and `Q = 999 / 1000 + 1 / 162 > 1.0051`,
    so `Q - σ ≥ 4 * w`; `Q - σ` is strictly concave on `Ioi 0` (`σ`
    strictly convex, `Q'' ≤ 0`), so `Q - σ ≥ w` on an interval around
    `1 / 9`, and there `axisLeaf = σ`: the leaf is the dilated Struwe
    piece `struweShape (λ u) 1 (λ u * c̃ u)` of #12411, read over `R`, at
    radii `r = λ u * x` around `x = σ (1 / 9) ≤ 1.0031`. Wherever the join is not
    one piece, `|σ̂ - Q| ≤ w`, hence `0 < v` and
    `σ v ≤ Q v + w ≤ 1.0118`: the join happens at radii above `δ` and
    below `δ * exp (1 / 81)`, inside the interval `Ioo δ (δ * x_e)` that
    #12411 leaves to it, since `x_e > exp (1 / (c + 1) ^ 2)` and `c ≤ 8`.
    The rest of the leaf, from `v = 1 / 9` on, is the Struwe stretch of
    #12411 over `r`; the two descriptions agree on the overlap, and
    gluing them is for #12413.
  - *Margins.* Over `R`, by `isShapeLevelMarginAt_shapeGraphOverR_iff`
    in width one: `Q` has the margin `1 / 5` at every `y > 0` for
    `7 ≤ c`, as `Q * Q' / y ≤ 1 / 100`, `Q' ^ 3 / y ≤ 1 / 10 ^ 4` and
    `Q'' ≤ 1 / 2` leave `0.09` in the second and third inequalities (on
    `Iic (-2 / 9)` and `Ici (11 / 50)` it is a cylinder, margin `1 / 2`).
    `σ` shifted by `c` has the margin `1 / 10` wherever
    `σ v ≤ exp (9 / c ^ 2)`: this is
    `isShapeLevelMarginAt_struweShape_of_le_exp` of #12411, moved from
    `shapeGraph` to `shapeGraphOverR` by
    `isShapeLevelMarginAt_iff_of_curve`. The join then has the margin
    `1 / 10` at every point, by
    `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin_of_imp`: its
    hypotheses are needed only where `|σ̂ - Q| ≤ w`, where `σ ≤ 1.0118`,
    both slopes are at most `1 / 9`, so `2 * ε * (1 + ρᵢ' ^ 2) ≤ 1`,
    `w ≤ ρᵢ`, and the width condition `w * (1 / 9 + 1 / 18) ≤ 2 * y`
    holds. This is the width of *The width, in place of compactness*
    with `β = 2 * w` and `G = 1 / 9`. At `v = 0`, where `σ̂` is not
    `C²`, `axisLeaf = Q` near the point (`σ̂ - Q ≥ 2 * w` there and both
    are continuous), and `Filter.EventuallyEq.shapeGraphOverR` gives the
    margin of `Q`. By
    `IsShapeLevelMarginAt.shapeGraphOverR_rescale` with `ℓ = λ u`, every
    leaf `ρ u` has the margin `1 / 10` at every `R > 0`.
  - *The speed and the density condition.* By `hasDerivAt_mul_apply_div`
    with `P u y = axisLeaf (y - c̃ u)`, and `c̃' = 2 * α * γ ^ 2 * c̃`,
    `λ' = -α * λ`, the relative speed of the leaf at `R` is
    `-∂(log ρ)/∂u = α * (1 - (y - 2 * γ ^ 2 * c̃ u) * F' / F)`, with
    `F = axisLeaf` and `F'` at `v`. Here `F' ≥ 0`
    (`deriv_smoothedMin_nonneg`), so the speed is at most `α`, and equal
    to `α` on the cylinders. For the lower bound, `F' ≤ 0.108`
    everywhere: where `F` is one piece its slope is `Q' ≤ 1 / 18` or
    `√(log σ)` with `σ ≤ Q ≤ 1.0113`, and in between
    `deriv_smoothedMin_le_max` with `σ ≤ 1.0118`; `F ≥ 0.986` by
    `min_sub_le_smoothedMin`; and `F' ≠ 0` only for
    `v ∈ Ioo (-2 / 9) (11 / 50)`, so `y ≤ 8.22`. Hence
    `y * F' / F < 0.91` and `-∂(log ρ)/∂u ∈ Icc (α / 12) α`, with the
    strict sign `∂ρ/∂u < 0` at every point. By
    `sq_mul_fderiv_apply_zero_one_eq_of_overR`,
    `t * Hₜ ∈ Icc (1 / (2 * α)) (6 / α)` on the whole stretch, a ratio of
    `12` on each level, and `|ρ'| = F' ≤ 1 / 9`, so the second product
    `t * Hₜ * (1 + |ρ'|) ^ 2` varies by a factor at most `15`. The join
    lemmas `min_le_neg_deriv_smoothedMin_div` and
    `neg_deriv_smoothedMin_div_le_four_mul_max` apply at fixed `y` to the
    shift alone (width `w` is fixed in `c̃`), but not to the whole speed:
    the dilation term is `y` times the slope, and their factor `4` with
    `y` about `8` would lose the sign. So the bound above is computed
    directly from the slopes. The density condition of #12115 thus
    holds on this stretch with absolute constants, once `α` is within a
    power of `γ` of `1 / (128 * γ ^ 2)`.
  - *The level lemma near the axis.* `exists_contDiff_shapeLevel_overR_overS`
    needs leaves over all of `Ioi 0`. This item gives the clauses that
    `ρ`, and with it `axisFamily` on `v ≤ 1 / 8`, contributes to the one
    application of that lemma in *What #12346 takes*. `ρ` is defined
    over all of `Ioi 0` and has them: `uncurry ρ` is
    smooth on all of `ℝ × ℝ` (`axisLeaf` is smooth and `λ > 0`);
    `IsConvexShapeOverRAt (ρ u) R` from the margin `1 / 10` by
    `IsShapeLevelMarginAt.isConvexShapeOverRAt`; `∂ρ/∂u < 0` from the
    speed; `0 ≤ ∂ρ/∂R = F'`. Beyond `v = 11 / 50` the leaf of the chart
    is the cylinder `Q = const`, which is not the leaf of the family, so
    the lemma is not applied to this `ρ` itself: *The family near the
    axis (#12413)* replaces `axisLeaf` by the Struwe piece from
    `v = 1 / 8` on, and the lemma is applied once, to the whole family
    (*What #12346 takes*, there). Near the
    axis, for `R < λ u * (c̃ u - 2 / 9)` the leaf is the cylinder
    `r = κ₀ * λ u`. The application takes
    `σ₀ = (δ₀ * exp (-α * u₂) * (61 / 9)) ^ 2 = (λ u₂ * (61 / 9)) ^ 2`,
    at most `(λ u * (c̃ u - 2 / 9)) ^ 2` for every `u ≤ u₂`, since
    `61 / 9 ≤ c̃ - 2 / 9` on the labels of that family (`c̃ ∈ Icc 7 8`)
    and `λ` decreases in `u`. So
    `T u s = (κ₀ * λ u) ^ 2` for all `s`: `T` is smooth on
    `Icc u₀ u₂ ×ˢ Ioo (-σ₀) σ₀`, past the axis. Its four clauses are
    `pos_and_deriv_sq_of_deriv_neg` (`CylinderLeaves/NearAxis.lean`)
    for the radius `κ₀ * λ u`: `0 < T`, `0 ≤ T' = 0`,
    `∂T/∂u = -2 * α * (κ₀ * λ u) ^ 2 < 0`, and the strict condition
    `T' + 2 * s * max T'' 0 = 0 < 1`. With `ε = 1 / 2` this is
    `T' + 2 * s * max T'' 0 ≤ 1 - 2 * ε`, so
    `isShapeLevelMarginAt_of_graph` gives the margin `1 / 2` there, as
    `isShapeLevelMarginAt_snd` does for `Prod.snd`. The other lemmas of `NearAxis.lean`
    join a cylinder to the standard leaf `√(s - u) / 8`, which this
    stretch does not meet.
  - *The core region (#12117).* Near `{p | t p = 0}`, `Ψ` is `e ∘ Ψst`,
    strictly plurisubharmonic by itself, and there the tangency lemma
    is not used. Where the leaves of this family pass, `Ψ = H ∘ shape`
    with `H` their level function, so the region where `Ψ = e ∘ Ψst`
    meets them nowhere: it lies inside the innermost leaf `u₂`, the
    cylinder `r = κ₀ * λ u₂` over `R < λ u₂ * (c̃ u₂ - 2 / 9)`. The
    turn of each leaf `u ∈ Icc u₀ u₂` is the part `v ≥ -2 / 9` of that
    leaf, at `r ≥ κ₀ * λ u`, so it lies outside the core region. On the
    turns `H` is not a function of `Ψst` (on the cylinders it is
    `log t / (2 * α)` up to a constant, which does not depend on `s`),
    so `K > 0` there and the tangency lemma is used, at the turn radius
    `r₀ = λ u`. This is the case that *Why not route (a)* assumes, and
    the density condition above is proved for it.
  - *Building issues*, in order, in a new file
    `Surround/AxisStretch.lean`, importing `SpecialShape.lean`,
    `Analysis/Calculus/Deriv/Inverse.lean` and, from the later issues
    on, `ConvexShape/MarginShape.lean`, `ConvexShape/JoinMargin.lean`,
    `Surround/StruweStretch.lean` and `ShapeFoliation/Density.lean`:
    - `struweOverR` and its API: smooth on `Ioi 0`, `1 < struweOverR v`,
      `struweShape 1 1 0 (struweOverR v) = v`, the limit `1` at `0` from
      the right (so `σ̂` is continuous), its first and second
      derivatives, and the bounds
      `2 * √(log x) ≤ struweShape 1 1 0 x ≤ 2 * x * √(log x)` for
      `1 ≤ x` and `struweOverR v ≤ exp (v ^ 2 / 4)`, about 250 lines,
      blocked by nothing open.
    - `exists_axisTurnProfile` (the profile `Q` with the properties
      above) and its margin `1 / 5` over `R` for `7 ≤ c`, about 200
      lines, blocked by the building issue of
      `isShapeLevelMarginAt_shapeGraphOverR_iff`.
    - The margin `1 / 10` of `shapeGraphOverR fun y ↦ struweOverR (y - c)`
      at `((c + v) ^ 2, struweOverR v ^ 2)` for `7 ≤ c`, `0 < v` and
      `struweOverR v ≤ exp (9 / c ^ 2)`, about 100 lines, blocked by the
      first, by the second building issue of #12411
      (`isShapeLevelMarginAt_struweShape_of_le_exp`) and by the building
      issue of `isShapeLevelMarginAt_iff_of_curve`.
    - `axisLeaf`: its smoothness, its values (`Q` near `Iic 0`,
      `struweOverR` near `1 / 9`), the bounds on `F` and `F'` above, and
      the margin `1 / 10` at every `y > 0` for `c ∈ Icc 7 8`, about 350
      lines, blocked by the second, the third, and the building issue of
      `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin_of_imp`.
    - The family `ρ u R = λ u * axisLeaf (R / λ u - c̃ u)`: the relative
      speed in `Icc (α / 12) α`, `t * Hₜ` in
      `Icc (1 / (2 * α)) (6 / α)` and the margin of every leaf, about
      350 lines, blocked by the fourth and by the
      building issues of `hasDerivAt_mul_apply_div` and of
      `IsShapeLevelMarginAt.isConvexShapeOverRAt`.

  *The family near the axis (#12413).* The leaves of #12411 and #12412
  put together into one family, read over `R` on the whole of its
  range. With `u₀ = 0` (a shift of the labels changes no speed), a first
  radius `δ₀ > 0`, `λ u = δ₀ * exp (-α * u)`,
  `c̃ u = 7 * exp (2 * α * γ ^ 2 * u)` and labels in `Icc 0 u₂` with
  `2 * α * γ ^ 2 * u₂ ≤ log (8 / 7)`, so that `c̃ u ∈ Icc 7 8`. For the
  speed `α` of order `1 / (128 * γ ^ 2)` this allows `u₂` up to
  `64 * log (8 / 7)`, about `8.5`, a range of labels of length more than
  one, so one family serves near the axis; the chain of the whole
  range is *The region of the families, and a chain (#12566)*. The book
  (`CieliebakEliashberg2012`, §4.7) joins the cylinder and Struwe's
  solutions of Lemma 4.31 under the margins of Proposition 4.30, as in
  the proofs of its Propositions 4.33 and 4.34; the family, its labels
  and its bounds are this design's.
  - *One profile for the whole leaf.* `axisStruweLeaf v` is `axisLeaf v`
    for `v ≤ 1 / 8` and `struweOverR v` for `1 / 8 < v`. The two agree
    on `Icc (1 / 9) (3 / 20)`: at `v = 3 / 20`,
    `σ ≤ exp (9 / 1600) < 1.00565` and `Q = 999 / 1000 + 1 / 120 > 1.00733`,
    so `Q - σ ≥ 3 * w`, and with `Q - σ ≥ 4 * w` at `1 / 9` and its
    concavity on `Ioi 0`, `Q - σ ≥ w` on all of `Icc (1 / 9) (3 / 20)`,
    where `axisLeaf = σ` (#12412, *The hand-over to the Struwe piece*).
    So `axisStruweLeaf` is smooth on all of `ℝ`, and the two
    descriptions of #12411 and #12412 are one formula: no second join and
    no gluing of two level functions on the overlap `v < 1 / 9`.
  - *The end of each leaf.* `struweStretchEnd γ c` is the end `X` of the
    Struwe stretch of #12411, the unique zero of
    `(1 - γ ^ 2 / 2) * P c x - x * deriv (P c) x` in
    `Ioc 1 (exp (9 / c ^ 2))`, as a definition with its characterizing
    lemmas (the review of #12411 asks for a named point). The leaf `u` is
    `r = axisFamily δ₀ α γ u R` for `R ∈ Ico 0 (axisFamilyEnd δ₀ α γ u)`,
    with
    `axisFamily δ₀ α γ u R = λ u * axisStruweLeaf (R / λ u - c̃ u)` and
    `axisFamilyEnd δ₀ α γ u = λ u * struweShape 1 1 (c̃ u) (struweStretchEnd γ (c̃ u))`,
    the height `R` at which the leaf reaches `r = λ u * X`. For
    `R ≥ λ u * (c̃ u + 1 / 9)` the leaf is the Struwe piece
    `R = struweShape (λ u) 1 (λ u * c̃ u) r` of #12411 read over `R`, at
    `x = r / λ u ∈ Ioo 1 X`; `struweOverR` is smooth with positive slope
    on `Ioi 0`, so the over-`r` and over-`R` forms of the stretch are
    the same curve.
  - *The statement.* In a new file `Surround/AxisFamily.lean`, beside
    `exists_shapeFoliation_cylinder` and not a strengthening of it:

    ```
    theorem exists_axisFamily_margin :
        ∃ C > 0, ∀ ⦃δ₀ α γ u₂ : ℝ⦄, 0 < δ₀ → 0 < α → γ ∈ Ioc 0 (1 / 3) → 0 < u₂ →
          2 * α * γ ^ 2 * u₂ ≤ Real.log (8 / 7) →
          ContDiff ℝ ∞ (Function.uncurry (axisFamily δ₀ α γ)) ∧
          -- near the axis, every leaf is a cylinder
          (∀ u ∈ Icc 0 u₂, ∀ R ∈ Icc 0 (δ₀ * Real.exp (-α * u) * (61 / 9)),
            axisFamily δ₀ α γ u R = axisFamily δ₀ α γ u 0) ∧
          ∀ u ∈ Icc 0 u₂, ∀ R, 0 ≤ R → R < axisFamilyEnd δ₀ α γ u →
            let ρ := axisFamily δ₀ α γ
            -- the relative speed, of one strict sign
            -deriv (fun u' ↦ ρ u' R) u / ρ u R ∈ Icc (α * γ ^ 2 / 2) (2 * α) ∧
            -- the slope, and the slope `c = ρ * ρ' / R` of the level
            deriv (ρ u) R ∈ Icc 0 (3 / 7) ∧ ρ u R * deriv (ρ u) R ≤ R ∧
            -- the second derivatives, scale-free
            |deriv (fun u' ↦ deriv (fun u'' ↦ ρ u'' R) u') u| ≤ C * α ^ 2 * ρ u R ∧
            |deriv (fun u' ↦ deriv (ρ u') R) u| ≤ C * α ∧
            ρ u R * |iteratedDeriv 2 (ρ u) R| ≤ C ∧
            -- the margin
            (0 < R → IsShapeLevelMarginAt (1 / 10) (shapeGraphOverR (ρ u)) (R ^ 2, ρ u R ^ 2))
    ```

    Its constants are absolute: `C` is the one constant not written
    out, as it bounds `|axisStruweLeaf''|` on the compact
    `Icc (-2 / 9) (struweShape 1 1 0 (exp (9 / 49)))`, outside which the
    profile is constant or has `F'' = 1 / (2 * σ) ≤ 1 / 2`. The
    hypothesis `γ ≤ 1 / 3` (so `γ₁ ≤ 1 / 3`) puts `α / 12`, the lower
    speed of the turn, above `α * γ ^ 2 / 2`. The cylinder of every
    leaf reaches `R = λ u * 61 / 9`, as `61 / 9 ≤ c̃ u - 2 / 9`. The
    conjuncts stay unbundled, as in
    `exists_shapeFoliation_cylinder`.
  - *Where each clause comes from.* On `v ≤ 1 / 8` the leaf is the `ρ`
    of #12412, and its clauses are those of #12412's fifth building
    issue: the speed in `Icc (α / 12) α`, the slope `F' ≤ 0.109`, the
    margin `1 / 10`, and `ρ * ρ' / R = F * F' / y ≤ 1` since `F' ≠ 0`
    only at `y ≥ 7 - 2 / 9`. On the Struwe stretch, with `x = r / λ u`
    and `P = P (c̃ u)`, the relative speed of #12412's formula,
    `α * (1 - (y - 2 * γ ^ 2 * c̃ u) * F' / F)` with `F = σ v`,
    `F' / F = 1 / (x * deriv P x)` and `y = P x`, is `D / (x * deriv P x)`
    with the `D` of #12411. #12411's bounds give it in
    `Icc (α * γ ^ 2 / 2) ((1 + 2 * γ ^ 2) * α)`: on `Ioc 1 x_e`, either
    `x * P' ≥ 2 * P` and `D ≥ α * x * P' / 2`, or `x * P' < 4 * c` and
    `D ≥ 2 * α * γ ^ 2 * c`; on `Icc x_e X`, `D ≥ α * γ ^ 2 * c` and
    `x * P' ≤ c + 1`. The slope is `√(log x) ≤ 3 / c ≤ 3 / 7`, and
    `ρ * ρ' / R = x * √(log x) / P x < 1`. The margin is that of
    #12412's third building issue, as `X < exp (9 / c ^ 2)`. The second
    derivatives: with `a = -∂(log ρ)/∂u`,
    `∂²ρ/∂u² = ρ * (a ^ 2 + α ^ 2 * ((F' / F)' * (y - 2 * γ ^ 2 * c̃) ^ 2 +
    (F' / F) * (y - 4 * γ ^ 4 * c̃)))`,
    `∂²ρ/∂u∂R = α * F'' * (y - 2 * γ ^ 2 * c̃)` and
    `ρ * ∂²ρ/∂R² = F * F''`, all at `v`, with `y ≤ 10`, `F ≥ 0.98` and
    `a ≤ 2 * α`.
  - *The 2-jet of the level function.* In `ShapeFoliation/Density.lean`,
    beside `sq_mul_fderiv_apply_zero_one_eq_of_overR`, for `H` `C²` at
    `q = (R ^ 2, ρ u R ^ 2)` with `H (R' ^ 2, ρ u' R' ^ 2) = -u'` near
    `(u, R)`, `uncurry ρ` `C²` at `(u, R)`, `0 < R` and `0 < ρ u R`:
    `fderiv_fderiv_apply_eq_of_overR` writes the second derivatives of
    `H` at `q` through the 2-jet of `ρ`, from the second derivative of
    `H ∘ G = -fst` for `G (u, R) = (R ^ 2, ρ u R ^ 2)` (Tau Ceti's
    `TauCeti.fderiv_fderiv_comp_apply`). With `a = -ρ_u / ρ` and `Hₜ`
    the `fderiv ℝ H q (0, 1)`, solved in the basis `G_u`, `G_R`:
    `t * Hₜₜ / Hₜ = -(1 + ρ * ρ_uu / ρ_u ^ 2) / 2`,
    `√(s * t) * Hₛₜ / Hₜ = -ρ_R * (t * Hₜₜ / Hₜ) - ρ_R / 2 + ρ_uR / (2 * a)`
    and
    `s * Hₛₛ / Hₜ = -(2 * ρ_R * (√(s * t) * Hₛₜ / Hₜ) + ρ_R ^ 2 * (t * Hₜₜ / Hₜ) -
    ρ * ρ_R / (2 * R) + (ρ_R ^ 2 + ρ * ρ_RR) / 2)`. Then
    `add_mul_abs_fderiv_fderiv_le_of_overR`: if `1 ≤ B`, `1 ≤ G`,
    `0 < a`, `|ρ_R| ≤ G`, `|ρ * ρ_R| ≤ G ^ 2 * R`,
    `|ρ_uu| ≤ B * a ^ 2 * ρ`, `|ρ_uR| ≤ B * a` and `|ρ * ρ_RR| ≤ B`, then
    `s * |Hₛₛ| + 2 * √(s * t) * |Hₛₜ| + t * |Hₜₜ| ≤ 12 * G ^ 2 * B * Hₜ`
    (the three ratios are at most `B`, `2 * G * B` and `7 * G ^ 2 * B`),
    so `Λ ≤ 4 * (1 + G ^ 2) + 96 * G ^ 2 * B` with `|c| ≤ G ^ 2`. This
    family has `G = 1` and `Λ ≤ 8 + 96 * B`; a larger `G` serves the
    leaves that go on to the lines of slope `d` (*One family from the
    axis to the standard leaves (#12551)*). On the axis, `s = 0`, only the
    `(u, u)` identity is used, which holds at `R = 0`, and `c = 0` on
    the cylinder, so `Λ = 12` there.
  - *The density condition on the whole family.* For `H` with
    `H (R ^ 2, ρ u R ^ 2) = -u` on the family, by
    `sq_mul_fderiv_apply_zero_one_eq_of_overR`, `t * Hₜ = 1 / (2 * a)`.
    The cylinders and the turn give `t * Hₜ ∈ Icc (1 / (2 * α)) (6 / α)`,
    a ratio of `12`: this is the factor the over-`R` join costs, as
    #12412 bounds the speed of the join from the slopes, not by the
    factor `4` of `neg_deriv_smoothedMin_div_le_four_mul_max`. The
    Struwe stretch gives `Icc (1 / (4 * α)) (1 / (α * γ ^ 2))`. The
    hand-over between them costs nothing, as the profile is one
    function there. So on each level, as far as this family goes,
    `t * Hₜ ∈ Icc (1 / (4 * α)) (1 / (α * γ ^ 2))`, a ratio `4 / γ ^ 2`
    (`6 ≤ 1 / γ ^ 2` for `γ ≤ 1 / 3`). With `|ρ'| ≤ 3 / 7`, the second
    product `Hₜ * (√s * |c| + √t) ^ 2 = t * Hₜ * (1 + |ρ'|) ^ 2`
    (`sqrt_mul_abs_div_add_sqrt_eq_mul_one_add_abs_deriv`) lies in
    `Icc (1 / (4 * α)) (100 / (49 * α * γ ^ 2))`. The margin is `1 / 10`
    at every point with `R > 0`, and `1 / 2` on the axis
    (`isShapeLevelMarginAt_of_graph`, #12412). `Λ`: `a ≥ α * γ ^ 2 / 2`
    turns the bounds of the statement into those of
    `add_mul_abs_fderiv_fderiv_le_of_overR` with `B = 4 * C / γ ^ 4`
    (`C ≥ 1`) and `G = 1`, so `Λ ≤ 8 + 384 * C / γ ^ 4`, a power of `1 / γ` with an
    absolute constant. The margin and `t * Hₜ` depend on the leaf and on
    the family only (`isShapeLevelMarginAt_iff_of_curve`), so these hold
    for every level function of a family that contains this one.
  - *What #12346 takes.* #12346 continues each leaf `u ∈ Icc 0 u₂` from
    its Struwe stretch, by its join over `R` at `x = exp (1 / 100)`
    (*The leaves past the Struwe stretch (#12494)*, which reuses there
    the relative speed, `t * Hₜ` and the margin `1 / 10` of this
    family), up to the standard leaves. Its leaves are graphs over `R`
    with `0 ≤ ∂ρ/∂R`, so each continued leaf is again a graph
    `r = ρ u R` over all `R > 0`, equal to `axisFamily δ₀ α γ u R` for
    `R ≤ λ u * (c̃ u + struweShape 1 1 0 (exp (1 / 100)) - 1 / 60)`,
    below the join. It states for its part the clauses of
    `exists_axisFamily_margin`, with its own bounds. Then `exists_contDiff_shapeLevel_overR_overS`
    applies once to the whole family on `Icc 0 u₂ ×ˢ Ioi 0`, a product,
    with `T u s = axisFamily δ₀ α γ u 0 ^ 2` and
    `σ₀ = (δ₀ * exp (-α * u₂) * (61 / 9)) ^ 2`, whose clauses are those of
    #12412's *The level lemma near the axis*. So the assembly needs no
    local boxes and no gluing: the domain that the review of #12411
    found not to be a product is that of the stretch over `r`, which
    this design reads over `R`. The bounds of the previous item then
    hold for that level function at the points of this family.
  - *Building issues*, in order, after those of #12411 and #12412, in
    the new file `Surround/AxisFamily.lean`, importing
    `Surround/AxisStretch.lean`, `Surround/StruweStretch.lean` and
    `ShapeFoliation/Density.lean`:
    - `struweStretchEnd` and its characterizing lemmas: the zero of
      #12411's `g`, in `Ioo x_e (exp (9 / c ^ 2))`, and the stretch of
      #12411 as `Ioc 1 (struweStretchEnd γ c)`, about 100 lines,
      blocked by the first building issue of #12411.
    - `axisStruweLeaf`: `axisLeaf = struweOverR` on
      `Icc (1 / 9) (3 / 20)`, its smoothness on `ℝ`, its values, its
      slope in `Icc 0 (3 / 7)` up to `struweShape 1 1 0 (exp (9 / 49))`,
      the bound on its second derivative on the compact above, and its
      margin `1 / 10` at every `y > 0` with
      `v < struweShape 1 1 0 (struweStretchEnd γ c)` for `c ∈ Icc 7 8`,
      about 300 lines, blocked by the first and by the third and fourth
      building issues of #12412.
    - `axisFamily` and `axisFamilyEnd`: smoothness, the cylinders, the
      margin of each leaf (`IsShapeLevelMarginAt.shapeGraphOverR_rescale`),
      the slope bounds and the relative speed in
      `Icc (α * γ ^ 2 / 2) (2 * α)`, from the fifth building issue of
      #12412 on `v ≤ 1 / 8` and from the third of #12411 on the stretch,
      about 350 lines, blocked by the second and by those two.
    - `fderiv_fderiv_apply_eq_of_overR` and
      `add_mul_abs_fderiv_fderiv_le_of_overR`
      (`ShapeFoliation/Density.lean`), about 200 lines, blocked by the
      building issue of `sq_mul_fderiv_apply_zero_one_eq_of_overR`.
      #12346 and the assembly use them with the level function of the
      whole family.
    - The second derivatives of `axisFamily` and
      `exists_axisFamily_margin`, about 250 lines, blocked by the third.

  *The leaves past the Struwe stretch (#12494).* Each leaf
  `u ∈ Icc 0 u₂` of `exists_axisFamily_margin` is continued, over `R`,
  from a point of its Struwe piece with `E > 1` out to a line of slope
  close to `d`. Write `λ = λ u = δ₀ * exp (-α * u)`, `c = c̃ u`,
  `P₀ = struweShape 1 1 0`, `A = axisStruweLeaf`, `κ₀` the radius factor
  of the cylinders of #12412, `x₁ = exp (1 / 100)` and
  `q u = exp (-α * γ ^ 2 * u)`, so that `q u ∈ Icc (√(7 / 8)) 1` on the
  labels of #12413.
  - *Why the leaf climbs, and how it moves.* Two facts fix the shape.
    First, a line `ℓ + d * r` has a margin only for `r ≤ θ * ℓ * d ^ 3`
    (`isShapeLevelMarginAt_linear`), and a concave piece can bring the
    slope down from `+∞` to `d` no faster than Struwe's shape, over a
    factor `exp (1 / d ^ 2)` in `r`; so a leaf whose Struwe piece turns
    at height about `8 * λ` must first rise, nearly vertically, to a
    height of order `ℓ`, as the leaf of the book's Theorem 4.1 does
    along its cylinder. Second, by the formula of *The density
    condition in the label*, `t * Hₜ = 1 / (2 * h)` over `R`, where
    `h = -∂(log ρ)/∂u` is the speed at which the label moves the leaf
    horizontally, relative to its radius. A dilation `(r, R) ↦ λ • (r, R)`
    gives `h = α * (1 - e)`, which vanishes at `e = 1`, and a shift of
    `R` gives `h` of order `1 / r` on a line, so neither keeps `h`
    within a power of `γ` along a leaf that spans radii from `λ` to a
    power of `γ`. A horizontal affine motion does: past the join every
    leaf is `r = b u + q u * g R` for one profile `g` over `R`, with
    `b u + q u * κ₀ * δ = x₁ * λ u`, and then
    `h = α * (γ ^ 2 + (1 - γ ^ 2) * x₁ * λ / ρ)`, which lies in
    `Icc (α * γ ^ 2) α` wherever `ρ ≥ x₁ * λ`, whatever `g` is. The
    slow factor `q` is what keeps `h ≥ α * γ ^ 2` far out; it changes
    the slope of the line by at most the factor `√(8 / 7)`. The
    dilation by `λ` and the shift `c̃` of #12411 are used only up to
    the join, where `E > 1`, so the second motion past `x_e` is not
    needed.
  - *The pieces.* Let `0 < d ≤ 1 / 2`, `K = exp (4 / d ^ 2)`,
    `δ = x₁ * δ₀ / κ₀`, `0 < ℓ` with `82 * K * δ ≤ ℓ * d ^ 3`, and
    `H = struweShape δ K (ℓ + d * K * δ) δ`, the height at which the
    Struwe piece of the book's leaf through `ℓ` (Theorem 4.1, Lemma
    4.31) leaves its vertical tangent.
    1. The leaf of #12413 for `R ≤ λ * (c + P₀ x₁ - 1 / 60)`: there
       `x = r / λ` lies below `x₁ < exp (1 / 81) < x_e`, inside the
       stretch of #12411, so all its clauses hold.
    2. The join over `R` with the cylinder `r = x₁ * λ`,
       `smoothedMin (λ / 2000) (axisFamily δ₀ α γ u R) (x₁ * λ)`, for
       `R ≤ 9 * λ`. With `2 * √s ≤ P₀ (exp s) ≤ 2 * √s * exp s` (the
       bounds of `struweOverR`), `P₀ x₁ ∈ Icc (1 / 5) (51 / 250)`; on
       `v = R / λ - c` outside `Ioo (P₀ x₁ - 1 / 60) (P₀ x₁ + 1 / 60)`
       the two radii differ by more than `λ / 1000`, and inside it both
       slopes are at most `1 / 8` and `v < 2 / 9 < P₀ x_e`. So the
       width `λ / 2000` meets *The width, in place of compactness* over
       `R` (`m = λ`, `R₁ ≥ 7 * λ`, `G = 1 / 8`), the join is the leaf of
       #12413 below that interval and the cylinder above it.
    3. The profile `σ = bendLeaf δ ℓ d R`, a radius as a function of
       `R` alone: for
       `R ≤ H + δ` it is `δ * A ((R - H) / δ)`, that is the cylinder
       `r = κ₀ * δ` below `H - 2 * δ / 9`, the turn of #12412 and then
       `struweShape δ K (ℓ + d * K * δ)` read over `R`; for `R ≥ H` it is
       `smoothedMin (K * δ / 10) (δ * A ((R - H) / δ)) ((R - ℓ) / d)`,
       the Struwe piece joined to the line `ℓ + d * σ` read over `R`.
       The two formulas agree on `Ioo H (H + δ)`, where the line lies
       more than `K * δ / 10` to the right. They cross only at
       `σ = K * δ`: with `struweShape_one_one_zero_exp_le`,
       `P₀ K ≤ 3 * K * d / 4` for `d ≤ 1 / 2`, the Struwe piece minus the
       line is concave and at least `K * δ * d / 5` at both ends of
       `Icc δ (K * δ / 2)`, and the line minus the Struwe piece is at
       least `K * δ * d / 2` on `Ici (2 * K * δ)`, where the Struwe slope
       is at most `d / 2`; divided by the slopes, the radii differ by at
       least `K * δ / 5` at each height outside the crossing zone.
    4. The family past the join,
       `bendFamily δ₀ α γ ℓ d u R = x₁ * λ u + q u * (bendLeaf δ ℓ d R - x₁ * δ₀)`,
       for `R ≥ 9 * λ`. It is the cylinder `r = x₁ * λ` up to
       `H - 2 * δ / 9 > 9 * δ₀`, so it agrees with the join of 2 on
       `Ioo (λ * (c + P₀ x₁ + 1 / 60)) (9 * λ)`, and the leaf
       `axisBendFamily` is the join for `R < 9 * λ` and `bendFamily`
       beyond. Where `bendLeaf` is the line, the leaf is the line
       `R = ℓ u + d u * r` with `d u = d / q u ∈ Icc d (√(8 / 7) * d)` and
       `ℓ u = ℓ + d * x₁ * (δ₀ - λ u / q u) ∈ Icc ℓ (ℓ + d * x₁ * δ₀)`, at
       least on `r ∈ Icc (2 * K * δ) (ℓ * d ^ 3 / 3)`; the next item
       starts there.
    Every formula is smooth in `(u, R)` on `ℝ × Ioi 0`
    (`smoothedMin_def` and `smoothedMax_eq_mul_smoothedMax_one`, the
    smoothness of `A`), and the two descriptions of 2 and 4 are glued
    on an open overlap.
  - *The motion in the label.* On 1 the relative speed
    `-∂(log ρ)/∂u` is in `Icc (α * γ ^ 2 / 2) (2 * α)` (#12413), and on
    the cylinder of 2 it is `α`. The width of 2 moves with `λ`, so the
    lemmas on the speed of a join of fixed width do not apply; as in
    #12412, the speed is computed directly. The join is `λ * F` with
    `F = smoothedMin (1 / 2000) (A (R / λ - c)) x₁`, and by
    `hasDerivAt_smoothedMin_weighted` its relative speed is
    `α - w * (A / F) * (α - s)`, with `w ∈ Icc 0 1` the weight of the
    first argument and `s = D / (x * deriv P x)` the relative speed of
    the leaf of #12413. On the zone of the join `log x` lies in
    `Icc (1 / 125) (3 / 250)`, so `x * deriv P x ∈ Icc (46 / 5) (57 / 5)`,
    `P ≤ 8.22` and `s ∈ Icc (α / 12) α`, while `A / F ≤ 1.005`
    (`min_sub_le_smoothedMin`); so the speed of the join is in
    `Icc (α / 13) α`.
    On 4, `∂ρ/∂u = -α * x₁ * λ - α * γ ^ 2 * q * (bendLeaf δ ℓ d R - x₁ * δ₀)`
    needs no derivative of the profile, and gives the `h` above, with
    `ρ ≥ x₁ * λ` since `bendLeaf ≥ κ₀ * δ`. So `∂ρ/∂u < 0`, the sign
    that `exists_contDiff_shapeLevel_overR_overS` asks for, on every
    leaf and every `R > 0`, with the relative speed in
    `Icc (α * γ ^ 2 / 2) (2 * α)`. The book (`CieliebakEliashberg2012`,
    §4.7) does not label its leaves; this motion is the design's.
  - *Margins.* On 1 and 2 the margin is `1 / 10`: that of #12413 and
    that of the cylinder (`1 / 2`), joined by
    `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin_of_imp` with the
    width above. On `bendLeaf` it is `d ^ 2 / 50` at every `R > 0` with
    `bendLeaf δ ℓ d R ≤ ℓ * d ^ 3 / 2`: the turn for
    `R ≤ H + δ / 5` from the margin `1 / 10` of `A` at `c = 7`
    (#12413), rescaled by `δ` (`IsShapeLevelMarginAt.shapeGraphOverR_rescale`)
    and raised by `H - 7 * δ ≥ 0`; the Struwe piece from `σ ≥ δ * x`
    with `P₀ x = 1 / 6` on, by
    `isShapeLevelMarginAt_struweShape_of_le_of_mem_Ioc` with `m = ℓ`
    and `R = 2 * K * δ`, whose conditions are
    `8 * K * δ * √(log (2 * K)) ^ 3 ≤ ℓ` and weaker, true as
    `log (2 * K) ≤ 47 / (10 * d ^ 2)`, with
    `ε = 1 / (8 * (1 + log (2 * K))) ≥ d ^ 2 / 50`; the cylinder of the
    profile has the margin `1 / 2`; the line with
    `θ = 1 / 2`, `d ^ 2 / 8`; the join by the over-`R` width lemma with
    `G = 3 / d` and `m = K * δ / 2`, whose cap
    `1 / (2 * (1 + G ^ 2))` is at least `d ^ 2 / 20`. These over-`r`
    margins are read over `R` by `isShapeLevelMarginAt_iff_of_curve`.
    On 4 the margin is that of the profile at the same `R`, by
    `IsShapeLevelMarginAt.shapeGraphOverR_mul_sub`, since
    `x₁ * λ ≤ q * x₁ * δ₀`. Two lemmas of `ConvexShape/MarginShape.lean`
    carry this, both from `isShapeLevelMarginAt_shapeGraphOverR_iff`:
    - `IsShapeLevelMarginAt.shapeGraphOverR_mul_sub`: for `0 < q ≤ 1`,
      `0 ≤ b`, `ρ` `C²` at `R`, `0 < R`, `0 ≤ ρ'`, `0 < q * ρ R - b` and
      `2 * ε * (1 + ρ' ^ 2) ≤ 1`, the margin `ε` of `shapeGraphOverR ρ`
      at `(R ^ 2, ρ R ^ 2)` gives that of
      `shapeGraphOverR fun R' ↦ q * ρ R' - b` at
      `(R ^ 2, (q * ρ R - b) ^ 2)`. Proof: the new radius is at most
      `q * ρ R`, the new first and second derivatives are `q` times the
      old ones, and each inequality of the iff, divided by `q`, follows
      from the old one, as `1 / q ≥ q`.
    - `IsShapeLevelMarginAt.shapeGraphOverR_comp_sub`: for `0 ≤ H`,
      `0 < R - H`, `ρ` `C²` at `R - H` and `0 ≤ ρ'` there, the margin of
      `shapeGraphOverR ρ` at `((R - H) ^ 2, ρ (R - H) ^ 2)` gives that of
      `shapeGraphOverR fun R' ↦ ρ (R' - H)` at `(R ^ 2, ρ (R - H) ^ 2)`:
      `R` enters the iff only through `ρ' / R` and `ρ' ^ 3 / R`.
    So every leaf has the margin `min (1 / 10) (d ^ 2 / 50) = d ^ 2 / 50`
    at every `R > 0` up to the line, a power of `γ` once `d` is.
  - *The density condition.* By `sq_mul_fderiv_apply_zero_one_eq_of_overR`,
    `t * Hₜ = 1 / (2 * h)`. On 1 it lies in
    `Icc (1 / (4 * α)) (1 / (α * γ ^ 2))` (#12413), across the join of 2
    in `Icc (1 / (2 * α)) (13 / (2 * α))`, and on 4, through the
    turn, the Struwe piece, its join and the line alike, in
    `Icc (1 / (2 * α)) (1 / (2 * α * γ ^ 2))`. So along each leaf, up to
    the line, `t * Hₜ ∈ Icc (1 / (4 * α)) (1 / (α * γ ^ 2))` (as
    `13 / 2 ≤ 1 / γ ^ 2` for `γ ≤ 1 / 3`), within the factor `4 / γ ^ 2`
    of its value `1 / (α * γ ^ 2)` at the Struwe stretch. For the second
    product, `|ρ'| ≤ 3 / d` everywhere: at most `3 / 7` on 1, `1 / 8` on
    2, `q * √(log (2 * K)) ≤ 3 / d` on the Struwe piece, `q / d` on the line and between the two on their join
    (`min_deriv_le_deriv_smoothedMin`, `deriv_smoothedMin_le_max`).
  - *Constants and files.* All constants are explicit: `x₁`, the widths
    `λ / 2000` and `K * δ / 10`, the margins `1 / 10` and `d ^ 2 / 50`,
    the speeds and the slope bound `3 / d`. The hypotheses are those of
    #12413 (`γ ∈ Ioc 0 (1 / 3)`, `2 * α * γ ^ 2 * u₂ ≤ log (8 / 7)`) and
    `0 < d ≤ 1 / 2`, `82 * K * δ ≤ ℓ * d ^ 3`, which asks `δ₀` to be
    of order `ℓ * d ^ 3 * exp (-4 / d ^ 2)`, the decay that step 3 of
    the route of `exists_modelSurround` asks for once `d` is of order
    `γ`. The choice of `d` and `ℓ`, and so how these depend on `a`, is
    for the next item and for #12496. These families are new, beside
    `exists_convexShapeFamily_surround` and
    `exists_shapeFoliation_bounded_below`, and strengthen no statement.
  - *Building issues*, in order, after those of #12413:
    - `IsShapeLevelMarginAt.shapeGraphOverR_mul_sub` and
      `IsShapeLevelMarginAt.shapeGraphOverR_comp_sub`
      (`ConvexShape/MarginShape.lean`), about 120 lines, blocked by the
      building issues of `isShapeLevelMarginAt_shapeGraphOverR_iff` and
      of `IsShapeLevelMarginAt.shapeGraphOverR_rescale`.
    - In a new file `Surround/BendLeaf.lean`, importing
      `Surround/AxisFamily.lean`, `Surround/StruweMargin.lean`,
      `ConvexShape/SpecialMargin.lean`, `ConvexShape/JoinMargin.lean`
      and `ConvexShape/MarginShape.lean`:
      `struweShape_one_one_zero_exp_le` and the gaps between the Struwe
      piece and the line of 3 (over `r`, and their horizontal form),
      about 150 lines, blocked by nothing open.
    - `bendLeaf` and its API: `bendLeaf_def`, the values on
      `Iic (H + δ)` and on the line, smoothness, monotonicity,
      `κ₀ * δ ≤ bendLeaf δ ℓ d R`, the slope in `Icc 0 (3 / d)`, and the
      margin `d ^ 2 / 50`, about 350 lines, blocked by the first two,
      by the second building issue of #12413 (`axisStruweLeaf`), and by
      the building issues of
      `isShapeLevelMarginAt_struweShape_of_le_of_mem_Ioc`,
      `isShapeLevelMarginAt_linear`, `isShapeLevelMarginAt_iff_of_curve`
      and `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin_of_imp`.
    - `bendFamily`: smoothness, the relative speed and its bounds, the
      margin, the slope bound and the line `ℓ u + d u * r`, about 200
      lines, blocked by the first and the third. The definition and these
      lemmas are stated on all of `ℝ × Ioi 0`, not only for
      `R ≥ 9 * λ u`, with the cylinder `r = x₁ * λ u` for
      `R ≤ H - 2 * δ / 9`: the family `S` of *The ends of the chain, and
      the statement the families share (#12587)* reads it from the axis
      on.
    - `axisBendFamily`: the join of 2 with its width, the agreement with
      `axisFamily` below it and with `bendFamily` from `9 * λ` on,
      smoothness on `ℝ × Ioi 0`, the margin, the relative speed in
      `Icc (α * γ ^ 2 / 2) (2 * α)` and `t * Hₜ` as above, about 300
      lines, blocked by the fourth and by the third building issue of
      #12413 (`axisFamily`).

  *The leaves from the lines of slope `d` to the standard leaves
  (#12495).* Each leaf `u ∈ Icc 0 u₂` of `axisBendFamily` is continued,
  over `R`, from its line `R = ℓ u + d u * r` to the standard leaf
  `r = √(R ^ 2 - ℓ̂ u ^ 2) / 8`, through the leaves `L`, `Q` and `S` of
  the book's Lemma 4.19 with the constants of its Remark 4.20, in a
  profile of its own with explicit joins. Write `a = 64`,
  `b = 63 * γ / 16` and `c = 65 / 2` (the `b = γ * (a - 1) / 16` and
  `c = (1 + a) / 2` of `quadratic_lt_sqrt_of_mul_sq_le`),
  `D = b + 65 * b ^ 3 / 16`, `x = b ^ 3 / 4`, `η = D * b ^ 3 / 200`, and
  take the `d` of the previous item to be `D / 2`, so that
  `K = exp (16 / D ^ 2)`. With `q u` as there, the new label motion is
  `ℓ̂ u = ℓ * (1 - η * q u)`.
  - *Why a change of motion.* Past the line, `bendFamily` moves the leaf
    by an affine map `r ↦ q u * r + β u`, which keeps neither a standard
    leaf nor the label of one: the image of `√(R ^ 2 - ℓ ^ 2) / 8` has
    slope `q u / 8` at infinity. A standard leaf moves by the dilation
    `(r, R) ↦ ℓ̂ • (r, R)`, which on `√(R ^ 2 - 1) / 8` is the label
    change `ℓ̂ ↦ ℓ̂ ^ 2` of `64 * t - s`. So the line of the previous item
    is joined to a second line, `R = ℓ̂ u + D * r`, that the label moves
    by that dilation, and from there one fixed profile, dilated by `ℓ̂ u`,
    goes through `Q` to `S`. The relative speed of a dilated leaf is
    `(ℓ̂' / ℓ̂) * (e - 1)` (`hasDerivAt_mul_apply_div` with its `P`
    constant in the label), `e` the log-slope over `R`, and `e > 1` on the
    whole profile, so its sign is that of `ℓ̂' > 0`.
  - *The profile over `r`.* `lineSqrtLeaf γ : ℝ → ℝ`, with
    `L r = 1 + D * r`, `Q r = 1 + b * r + c * r ^ 2 / 2` and
    `S r = √(1 + a * r ^ 2)`, is `L` on `Iic (x / 2)`,
    `smoothedMax w₁ (L r) (Q r)` on `Icc (x / 4) (γ / 8)`,
    `smoothedMax w₂ (Q r) (S r)` on `Icc (γ / 16) γ` and `S` on
    `Ici (γ / 2)`, with `w₁ = c * x ^ 2 / 16` and `w₂ = γ * b / 64`. The
    descriptions agree on the overlaps, so the profile is smooth on `ℝ`.
    Here `L r - Q r = c * r * (x - r) / 2`: at least `3 * c * x ^ 2 / 32`
    on `Icc (x / 4) (x / 2)`, and `Q - L` at least `c * x ^ 2` on
    `Ici (2 * x)`. With `Q ^ 2 - S ^ 2 = r * f r`,
    `f r = 2 * b + (b ^ 2 + c - a) * r + b * c * r ^ 2 + c ^ 2 * r ^ 3 / 4`
    as in the proof of `exists_crossings_quadratic_sqrt`, and
    `Q + S ∈ Icc 2 3` for `r ≤ γ ≤ 1 / 100`: `f ≥ b` on
    `Icc (γ / 16) (γ / 8)`, since `(a - c) * γ / 8 = b`, and
    `f ≤ -3 * b / 2` on `Icc (γ / 2) γ`, the cubic terms being at most
    `r / 20` there. So `|Q - S| ≥ γ * b / 48` on `Icc (γ / 16) γ` outside
    `Ioo (γ / 8) (γ / 2)`, and `|L - Q| ≥ 3 * c * x ^ 2 / 32` on
    `Icc (x / 4) (4 * x)` outside `Ioo (x / 2) (2 * x)`. All slopes are at
    most `1` on these crossing zones, so *The width, in place of
    compactness* over `r` takes the widths `w₁ < 3 * c * x ^ 2 / 32`,
    `w₁ ≤ x / 4`, `w₂ < γ * b / 48` and `w₂ ≤ γ / 16`. The profile is
    convex (`iteratedDeriv_two_smoothedMax_nonneg`), so `D ≤ ψ' ≤ 8` for
    `ψ = lineSqrtLeaf γ`, and, as in the proof of
    `exists_isConvexShapeAt_eq_linear_eq_sqrt`, `ψ - r * ψ'` is antitone
    on `Ici 0`: it is `1` on `Icc 0 (x / 2)` and `1 / S r` on
    `Ici (γ / 2)`. So `e - 1 = (ψ - r * ψ') / (r * ψ')` is positive and
    antitone on `Ioi 0`, `1 / (D * r)` on `L` and `1 / (a * r ^ 2)` on
    `S`.
  - *Its margin.* `L` has `d ^ 2 * (1 - θ) / (2 * (1 + d ^ 2))` with
    `d = D`, `θ = 1 / 2` on `Ioc 0 (2 * x)`, as `2 * x ≤ D ^ 3 / 2`, so at
    least `b ^ 2 / 5` (`isShapeLevelMarginAt_linear`); `Q` has
    `min (c - 1) (b ^ 2) / (2 * c) = b ^ 2 / 65` at every `r > 0`
    (`isShapeLevelMarginAt_quadratic`, with `ℓ = 1`), the order `γ ^ 2` of
    *The margins of the explicit leaves (#12136)*; `S` has `63 / 128`
    (`isShapeLevelMarginAt_sqrt`). The `L` margin is needed only where
    `Q ≤ L + w₁`, that is on `r ≤ 2 * x`. By
    `isShapeLevelMarginAt_shapeGraph_smoothedMax_of_imp`, `ψ` has the
    margin `b ^ 2 / 65` at every `r > 0`.
  - *The profile over `R`.* `lineSqrtLeafOverR γ`, written `Θ`, is the
    inverse of `ψ`, a smooth increasing bijection of `ℝ` as `D ≤ ψ'`
    (`Function.invFun`, with `ContDiffAt.deriv_to_local_left_inverse` and
    `ContDiffAt.iteratedDeriv_two_to_local_left_inverse`, as for
    `struweOverR`): `Θ R = (R - 1) / D` for `R ≤ 1 + D * x / 2`,
    `Θ R = √(R ^ 2 - 1) / 8` for `R ≥ S (γ / 2)`,
    `Θ' = 1 / ψ' (Θ R) ∈ Icc (1 / 8) (1 / D)`, and its margin is that of
    `ψ` at `Θ R` (`isShapeLevelMarginAt_iff_of_curve`, on the curve
    `R' ↦ (R' ^ 2, Θ R' ^ 2)`).
  - *The family.* Let `γ ∈ Ioc 0 (1 / 100)`, the labels and `α` as in
    #12413, `0 < ℓ ≤ 1` and `1000 * K * δ ≤ η * ℓ`, `δ` as in the previous
    item; this gives its `82 * K * δ ≤ ℓ * d ^ 3`. Write
    `A u R = axisBendFamily δ₀ α γ ℓ d u R` and
    `B u R = ℓ̂ u * Θ (R / ℓ̂ u)`. Then `sqrtBendFamily δ₀ α γ ℓ u R` is
    `A u R` for `R ≤ ℓ + η * ℓ / 2`, `smoothedMin w₀ (A u R) (B u R)` on
    `Icc (ℓ + 3 * η * ℓ / 8) (ℓ + 3 * η * ℓ)`, `w₀ = η * ℓ / (10 * D)`,
    and `B u R` for `R ≥ ℓ + 2 * η * ℓ`. On that interval `A` is the line
    of the previous item and `B` is the line `R = ℓ̂ u + D * r`, since
    `B / ℓ̂ u ≤ b ^ 3 / 49 < x / 2` there. They cross at
    `R - ℓ ∈ Icc (3 * η * ℓ / 4) (4 * η * ℓ / 3)`: `ℓ u - ℓ̂ u` lies in
    `Icc (η * ℓ * √(7 / 8)) (101 * η * ℓ / 100)`, as
    `d * x₁ * δ₀ ≤ δ ≤ η * ℓ / 100`, and `D - d u ≥ 9 * D / 20`, as
    `d u ≤ √(8 / 7) * D / 2`. The horizontal distance of two lines is
    `(1 / d u - 1 / D) * |R - R_c|`, at least `η * ℓ / (5 * D)` outside
    `Ioo (ℓ + η * ℓ / 2) (ℓ + 2 * η * ℓ)`; both radii are at least
    `η * ℓ / (2 * D)` and both slopes at most `2 / D` on the interval. So
    the width `w₀` meets *The width, in place of compactness* over `R`
    (`m = η * ℓ / (2 * D)`, `G = 2 / D`), and the three descriptions agree
    on the overlaps: the family is smooth on `ℝ × Ioi 0`, as `A` is and as
    `ℓ̂ u ∈ Icc (99 * ℓ / 100) ℓ`. On the interval the line of `A` lies in
    `Icc (2 * K * δ) (ℓ * d ^ 3 / 3)`, where the previous item gives it.
    The family is `A` up to the line, so it is `axisFamily δ₀ α γ u R`
    below the join of the previous item, and `0 ≤ ∂ρ/∂R` everywhere.
  - *The standard leaves.* `B u R = √(R ^ 2 - ℓ̂ u ^ 2) / 8` for
    `R ≥ ℓ̂ u * S (γ / 2)`, that is wherever `r ≥ γ * ℓ̂ u / 2`. As
    `ℓ̂ u ≤ ℓ ≤ 1` and `S (γ / 2) ≤ 1 + 8 * γ ^ 2 < 1 + γ`, every point
    `(R ^ 2, ρ ^ 2)` of a leaf in `{p | γ ^ 2 ≤ t p ∨ (1 + γ) ^ 2 ≤ s p}`
    lies there (where the family is `A` or the join,
    `ρ ≤ 6 * η * ℓ / D < γ` and `R < 1 + γ`): the leaf `u` is the level
    `64 * t - s = -ℓ̂ u ^ 2` of `Ψst`, through the label change
    `u ↦ ℓ̂ u ^ 2`, which is smooth with derivative
    `2 * ℓ̂ u * ℓ̂' u > 0`.
  - *The motion in the label.* `∂ρ/∂u < 0` at every point: on `A` by the
    previous item, on `B` by `ℓ̂' = η * α * γ ^ 2 * ℓ * q u > 0` and
    `e > 1`, and on the join by `hasDerivAt_smoothedMin_weighted`, a
    combination of the two. On `A` the motion is that of the previous item
    and on the standard part that of the standard leaves, and
    `ℓ̂' / ℓ̂ u ∈ Icc (η * α * γ ^ 2 * 9 / 10) (η * α * γ ^ 2 * 101 / 100)`.
    The relative speed `h` is: on `A` near the join, in
    `Icc (α * γ ^ 2) (2 * α * γ ^ 2)`, as `x₁ * λ ≤ γ ^ 2 * ρ` there; on
    `B` across the interval of the join, `(ℓ̂' / ℓ̂) / (D * r / ℓ̂)` in
    `Icc (α * γ ^ 2 / 5) (α * γ ^ 2)`; on the join, between the smaller
    and four times the larger (`min_le_neg_deriv_smoothedMin_div`,
    `neg_deriv_smoothedMin_div_le_four_mul_max`, with `w₀ ≤ m`), so in
    `Icc (α * γ ^ 2 / 5) (8 * α * γ ^ 2)`; and on `B` beyond, decreasing
    along the leaf, with the value `(ℓ̂' / ℓ̂) * ℓ̂ u ^ 2 / (64 * r ^ 2)`
    on the standard part, at least `α * γ ^ 4 * ℓ ^ 2 / 70` at `r = γ`
    (`η ≥ 6 * γ ^ 4 / 5`).
  - *Margins.* Past the line the margin is `D ^ 2 / 200`: that of `A`
    (`d ^ 2 / 50`) and of `B` (`b ^ 2 / 65`, by
    `IsShapeLevelMarginAt.shapeGraphOverR_rescale`), joined by
    `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin_of_imp` with the cap
    `1 / (2 * (1 + G ^ 2)) ≥ D ^ 2 / 9`. With the previous item, every
    leaf has the margin `D ^ 2 / 200 ≥ γ ^ 2 / 13` at every `R > 0`, and
    `63 / 128` on the standard part, as the level `64 * t - s` has
    (`isShapeLevelMarginAt_mul_snd_sub_fst`).
  - *The density condition.* By
    `sq_mul_fderiv_apply_zero_one_eq_of_overR`, `t * Hₜ = 1 / (2 * h)`.
    Along each leaf from the axis up to `r = γ`,
    `h ∈ Icc (α * γ ^ 4 * ℓ ^ 2 / 70) (2 * α)`, with the speeds of the
    previous item, so
    `t * Hₜ ∈ Icc (1 / (4 * α)) (35 / (α * γ ^ 4 * ℓ ^ 2))`, a factor
    `140 / (γ ^ 4 * ℓ ^ 2)`, a power of `1 / γ` once #12496 bounds `ℓ`
    below. On the standard part `t * Hₜ = 32 * r ^ 2 / (ℓ̂ u * ℓ̂' u)`,
    the `64 * r ^ 2` of `Ψst` times the constant of the label change, at
    the value `1 / (2 * h)` above at `r = γ`. For the second product,
    `|ρ'| ≤ 2 / D` past the line, as `Θ' ≤ 1 / D` and `1 / d u ≤ 2 / D`
    (`deriv_smoothedMin_le_max`), so with the previous item
    `|ρ'| ≤ 6 / D ≤ 2 / γ` on each leaf, on the lines of slope `d` and on
    the standard part near `t = γ ^ 2` alike. The second derivatives are
    powers of `1 / γ` over `ℓ`: on `ψ`, `c`, `a` and the terms
    `(χ₁' - χ₂') ^ 2 / w` of the two joins
    (`abs_iteratedDeriv_two_smoothedMax_sub_le`), whose slopes differ by
    at most `3 * c * x / 2` and `32 * γ`; on `Θ`,
    `ψ'' / ψ' ^ 3 ≤ ψ'' / D ^ 3`; on the join of `A` and `B`, the term
    `(2 / D) ^ 2 / w₀`.
  - *Remark 4.20.* The route does not need the export of `b < d` from
    `exists_isConvexShapeAt_eq_linear_eq_sqrt` nor the Struwe piece on
    `Icc δ (3 * K * δ / 4)` from `exists_convexShapeFamily_sqrt`: it takes
    no leaf of those statements nor of 14d5. Its Struwe piece is that of
    `bendLeaf`, with its own `K = exp (4 / d ^ 2)` and margin, and its
    `L`, `Q`, `S` are those of `lineSqrtLeaf`, whose slope `D` exceeds
    Remark 4.20's `b` by `65 * b ^ 3 / 16`. So no statement is
    strengthened. The decay of `δ₀` like `exp (-16 / D ^ 2)` that
    `1000 * K * δ ≤ η * ℓ` asks for, with `16 / D ^ 2` close to
    `1 / γ ^ 2`, does not enter the density condition, which is about
    speeds relative to the radius; it enters the range of the labels of
    #12496.
  - *Constants and files.* All constants are explicit, in `γ` and `ℓ`:
    `D`, `η`, the widths `w₁`, `w₂`, `w₀`, the margin `γ ^ 2 / 13`, the
    speeds and the slope bound. The hypotheses are `γ ∈ Ioc 0 (1 / 100)`,
    those of #12413, `0 < ℓ ≤ 1` and `1000 * K * δ ≤ η * ℓ`, and the
    choice of `ℓ` is for #12496. The profile and its inverse go in a new
    file `Surround/LineSqrtLeaf.lean`, the family in a new file
    `Surround/SqrtBendFamily.lean`. The book (`CieliebakEliashberg2012`)
    gives the pieces in Lemmas 4.17 (a), (b), (e) and 4.19 and Remark
    4.20, and puts them together in Propositions 4.33 and 4.34; the
    explicit joins and the motion are the design's.
  - *Building issues*, in order, after those of #12494:
    - `lineSqrtLeaf` and its API (`Surround/LineSqrtLeaf.lean`, importing
      `SpecialShape.lean` and the files of `smoothedMax`):
      `lineSqrtLeaf_def`, the four descriptions and their agreement, the
      gaps above, smoothness, convexity, `D ≤ ψ' ≤ 8`, and `ψ - r * ψ'`
      antitone with its values, about 300 lines, blocked by nothing open.
    - The margin `b ^ 2 / 65` of `lineSqrtLeaf`, in the same file, about
      150 lines, blocked by the first and by the building issues of
      `isShapeLevelMarginAt_linear` and
      `isShapeLevelMarginAt_shapeGraph_smoothedMax_of_imp`.
    - `lineSqrtLeafOverR` and its API: smoothness, its values on the line
      and the standard part, its derivatives, `e - 1` and its bounds, and
      its margin, about 200 lines, blocked by the second and by the
      building issue of `isShapeLevelMarginAt_iff_of_curve`.
    - `sqrtJoinFamily` and `sqrtBendFamily` (`Surround/SqrtBendFamily.lean`), with the label
      `sqrtBendLabel α γ ℓ u`, the `ℓ̂ u` above with `η` written out in
      `γ` (`sqrtBendLabel_def`, its derivative, its values in
      `Icc (99 * ℓ / 100) ℓ`). `sqrtJoinFamily A α γ ℓ` is the formula
      above with any family `A` in place of `axisBendFamily`, and
      `sqrtBendFamily δ₀ α γ ℓ` is it at
      `A = axisBendFamily δ₀ α γ ℓ (D / 2)`; the lemmas are stated for
      `sqrtJoinFamily A` with `0 < ℓ ≤ 1 + γ / 2`, for every `A` smooth
      on `ℝ × Ioi 0` that is a line `R = ℓ' u + d' u * r` on the
      interval of the join (that of #12494), with `∂A/∂u < 0` asked only for the
      sign of `∂ρ/∂u`, so that
      `S` of *The ends of the chain, and the statement the families
      share (#12587)* takes them with `bendFamily`; `0 < α` is asked only
      for that sign too, as *The outer part of a moving line (#12886)*
      takes them at `α = 0`: the three descriptions and their agreement, the crossing and the gaps of the
      two lines, smoothness on `ℝ × Ioi 0`, the agreement with
      `A` and with the standard leaves, the sign of `∂ρ/∂u`,
      about 300 lines, blocked by the third and by the `axisBendFamily`
      building issue of #12494.
    - The margin, the relative speeds, `t * Hₜ`, the slope bound and the
      second derivatives of `sqrtBendFamily`, those on the join and on
      `B` stated for `sqrtJoinFamily A` as in the fourth, about 300
      lines, blocked by the fourth and by the building issues of
      `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin_of_imp`,
      `IsShapeLevelMarginAt.shapeGraphOverR_rescale`,
      `hasDerivAt_mul_apply_div` and
      `neg_deriv_smoothedMin_div_le_four_mul_max`.

  *One family from the axis to the standard leaves (#12551).* The leaves
  `u ∈ Icc 0 u₂` of `sqrtBendFamily`, which are those of `axisFamily`
  near the axis and of `axisBendFamily` up to the lines of slope `d`,
  stated as one family over `R` with explicit bounds, put through the
  level lemma once, with the density condition on each level. Write
  `ρ = sqrtBendFamily δ₀ α γ ℓ`, `λ u = δ₀ * exp (-α * u)`,
  `c̃ u = 7 * exp (2 * α * γ ^ 2 * u)` and `ℓ̂ = sqrtBendLabel α γ ℓ`
  (the previous item); `ρ` is written out in the Lean statements below.
  - *The hypotheses.* Those of the previous item, `γ ∈ Ioc 0 (1 / 100)`,
    `0 < δ₀`, `0 < α`, `0 < u₂`, `2 * α * γ ^ 2 * u₂ ≤ log (8 / 7)` and
    `ℓ ∈ Ioc 0 1`, with `1000 * K * δ ≤ η * ℓ` replaced by the explicit
    sufficient condition `δ₀ * exp (26 / (25 * γ ^ 2)) ≤ γ ^ 4 * ℓ / 1000`:
    `D ≥ 63 * γ / 16` gives `16 / D ^ 2 ≤ 26 / (25 * γ ^ 2)` and
    `η ≥ (63 * γ / 16) ^ 4 / 200 ≥ 6 * γ ^ 4 / 5`, and
    `κ₀ ≥ 999 / 1000 - 1 / 81` with `x₁ ≤ 102 / 100` (`x₁ = exp (1 / 100)`
    is above `101 / 100`) gives `δ ≤ 1.04 * δ₀`. So `γ₁ = 1 / 100` and no constant depends on `a`,
    `k` or `m`; `ℓ` stays a parameter, for #12552.
  - *The statement.* In a new file `Surround/SqrtBendMargin.lean`,
    beside `exists_shapeFoliation_cylinder`,
    `exists_convexShapeFamily_surround`,
    `exists_shapeFoliation_bounded_below` and `exists_axisFamily_margin`,
    and a strengthening of none of them:

    ```
    theorem exists_sqrtBendFamily_margin :
        ∃ C ≥ 1, ∀ ⦃δ₀ α γ ℓ u₂ : ℝ⦄, 0 < δ₀ → 0 < α →
          γ ∈ Ioc 0 (1 / 100) → 0 < u₂ → 2 * α * γ ^ 2 * u₂ ≤ Real.log (8 / 7) →
          ℓ ∈ Ioc 0 1 →
          δ₀ * Real.exp (26 / (25 * γ ^ 2)) ≤ γ ^ 4 * ℓ / 1000 →
          IsMarginLeafFamily (sqrtBendFamily δ₀ α γ ℓ) 0 u₂ γ (γ ^ 2 / 13)
              (α * γ ^ 4 * ℓ ^ 2 / 70) (2 * α) (2 / γ) (C / (γ ^ 8 * ℓ ^ 4)) ∧
          -- below the join of #12494, the family near the axis
          (∀ u ∈ Icc 0 u₂, ∀ R ∈ Icc 0 (δ₀ * Real.exp (-α * u) *
              (7 * Real.exp (2 * α * γ ^ 2 * u) + 1 / 6)),
            sqrtBendFamily δ₀ α γ ℓ u R = axisFamily δ₀ α γ u R) ∧
          -- far out, the standard leaves, with the label `ℓ̂ u ^ 2`
          ∀ u ∈ Icc 0 u₂, ∀ R, 0 ≤ R →
            (γ ≤ sqrtBendFamily δ₀ α γ ℓ u R ∨ 1 + γ ≤ R) →
            64 * sqrtBendFamily δ₀ α γ ℓ u R ^ 2 - R ^ 2 =
              -sqrtBendLabel α γ ℓ u ^ 2
    ```

    `IsMarginLeafFamily` (*The ends of the chain, and the statement the
    families share (#12587)*) bundles smoothness, positivity, the sign
    of the speed, `0 ≤ ρ'` and the margin `γ ^ 2 / 13` at every point,
    and, where `ρ ≤ γ`, the interval of the speed, the bounds `2 / γ` on
    `ρ'` and `4 / γ ^ 2 * R` on `ρ * ρ'`, and the second derivatives
    `|ρ_uu| ≤ B * h ^ 2 * ρ`, `|ρ_uR| ≤ B * h` and `ρ * |ρ''| ≤ B`,
    with `h` the speed at the point, at least
    `a₀ = α * γ ^ 4 * ℓ ^ 2 / 70`, and `B = C / (γ ^ 8 * ℓ ^ 4)`: the
    bounds `C' * α ^ 2 * ρ`, `C' * α / γ` and `C' / γ ^ 2` of the
    computation below give these for `C = 4900 * C'`, as `h ≥ a₀`.
    `C` is the one constant not written out: it is a universal multiple
    of the `C` of `exists_axisFamily_margin` and of the constant of
    `exists_forall_iteratedDeriv_two_smoothedAbs_le`, through which
    `abs_iteratedDeriv_two_smoothedMax_sub_le` bounds the second
    derivatives of the joins; the docstring says so, and `C ≥ 1` is
    what the level lemma asks for. The `deriv` in `u` at
    the ends of `Icc 0 u₂` is that of a smooth function, as the family's own
    API (the previous item and #12494) gives its smoothness on
    `ℝ × Ioi 0`; at `R = 0` it is that of `u ↦ axisFamily δ₀ α γ u 0`,
    by the agreement with `axisFamily`, smooth by the first conjunct of
    `exists_axisFamily_margin`.
  - *Where each clause comes from.* The agreement with `axisFamily`: the
    family is `axisBendFamily` up to `R = ℓ + η * ℓ / 2`, which is the
    join of #12494 below `λ u * (c̃ u + P₀ x₁ - 1 / 60)`, and
    `P₀ x₁ - 1 / 60 ≥ 1 / 5 - 1 / 60 > 1 / 6`; this range holds the
    cylinders, which reach `λ u * 61 / 9`. The standard leaves: the
    previous item, `B u R = √(R ^ 2 - ℓ̂ u ^ 2) / 8` wherever `r` is at
    least `γ * ℓ̂ u / 2`, and every point with `r ≥ γ` or `R ≥ 1 + γ` is
    such a point. Positivity: `r ≥ κ₀ * λ u` on `axisFamily`,
    `r ≥ x₁ * λ u` past it. The relative speed: `Icc (α * γ ^ 2 / 2) (2 * α)` on
    the family of #12413, `Icc (α / 13) α` across the join of #12494,
    `Icc (α * γ ^ 2) α` on `bendFamily`, and the speeds of the previous
    item past the line, the least of them `α * γ ^ 4 * ℓ ^ 2 / 70` at
    `r = γ`; past `r = γ` the speed tends to `0` along the standard
    leaf but keeps its sign, as `ℓ̂' > 0` and `e > 1`. The slope:
    `3 / 7`, `1 / 8`, `3 / d = 6 / D` and `2 / D`, all at most `2 / γ`
    as `D ≥ 3 * γ`. And `ρ * ρ' / R ≤ 1` up to the join of #12494
    (`exists_axisFamily_margin`, and `ρ' ≤ 1 / 8` at `R ≥ 7 * λ u`
    across it), while past it, wherever `ρ' ≠ 0`, `ρ / R` is at most
    `1 / d u ≤ 2 / D` on the bend and the lines, `1 / D` on `B` and
    `1 / 8` on the standard part; so `ρ * ρ' / R ≤ 4 / γ ^ 2`. The second derivatives:
    - on `axisFamily`, the bounds of `exists_axisFamily_margin`;
    - across the join of #12494, `λ * F (R / λ)` with `F` of fixed width
      `1 / 2000`, slopes at most `1 / 8` and `R / λ ≤ 9`, so all three
      are absolute multiples of `α ^ 2 * ρ`, `α` and `1`;
    - on `bendFamily`,
      `∂²ρ/∂u² = α ^ 2 * x₁ * λ + α ^ 2 * γ ^ 4 * q * (bendLeaf - x₁ * δ₀)`,
      at most `α ^ 2 * ρ`, and `∂²ρ/∂u∂R = -α * γ ^ 2 * q * bendLeaf'`,
      at most `3 * α * γ ^ 2 / d`; `ρ * ρ''` is absolute on the turn
      (of order `x₁ * λ / δ`), `1 / 2` on the Struwe piece, `0` on the
      line, and of order `(3 / d) ^ 2 * 10` across the join of width
      `K * δ / 10`, so a universal multiple of `1 / γ ^ 2`;
    - on `B = ℓ̂ * Θ (R / ℓ̂)`, `∂²ρ/∂u² = ℓ̂'' * (Θ - y * Θ') +
      (ℓ̂' ^ 2 / ℓ̂) * y ^ 2 * Θ''` with `y = R / ℓ̂ ≤ 2` and
      `ℓ̂' / ℓ̂ ≤ 2 * η * α * γ ^ 2`, and
      `∂²ρ/∂u∂R = -(ℓ̂' / ℓ̂) * y * Θ''`; `Θ'' = -ψ'' / ψ' ^ 3` with the
      terms `(χ₁' - χ₂') ^ 2 / w` of the joins of `lineSqrtLeaf`, so
      `Θ * |Θ''|` is a universal multiple of `1 / γ ^ 2`, and the factor
      `η ^ 2` absorbs the rest;
    - across the join of `A` and `B`, the extra terms are
      `(A_u - B_u) ^ 2 / w₀`, `(A_u - B_u) * (A_R - B_R) / w₀` and
      `(A_R - B_R) ^ 2 / w₀`, with `|A_u - B_u| ≤ 16 * α * γ ^ 2 * ρ`,
      `|A_R - B_R| ≤ 2 / D`, `ρ ≤ 6 * η * ℓ / D` and
      `w₀ = η * ℓ / (10 * D)`: at most universal multiples of
      `α ^ 2 * ρ`, `α` and `1 / D ^ 2`.
    The margin is `D ^ 2 / 200 ≥ γ ^ 2 / 13` of the previous item.
  - *The level function.* `exists_contDiff_shapeLevel_overR_overS`
    applies once, with `u₀ = 0`, the `u₂` above, `ρ` the family,
    `T u s = axisFamily δ₀ α γ u 0 ^ 2` and
    `σ = (δ₀ * exp (-α * u₂) * (61 / 9)) ^ 2`, as in *What #12346 takes*:
    - `hρ` is the first conjunct of the statement;
    - `hρc`: `IsShapeLevelMarginAt.isConvexShapeOverRAt` from the margin
      `γ ^ 2 / 13 > 0` and `0 < ρ u R`, `∂ρ/∂u < 0` from the sign of the
      speed, and `0 ≤ ρ'` from the slope;
    - `hT`: `T` does not depend on `s`, and `u ↦ axisFamily δ₀ α γ u 0`
      is smooth by the first conjunct of `exists_axisFamily_margin`, so
      `T` is smooth on `Icc 0 u₂ ×ˢ Ioo (-σ) σ`, past the axis;
    - `hρT`: for `0 ≤ R` with `R ^ 2 < σ`, `R < λ u₂ * 61 / 9 ≤ λ u * 61 / 9`,
      so `ρ u R = axisFamily δ₀ α γ u R` by the second conjunct, and
      that is `axisFamily δ₀ α γ u 0` by the cylinders of
      `exists_axisFamily_margin`;
    - `hTc`: `0 < T` by positivity at `R = 0` and the agreement there,
      `T' = 0`, `T' + 2 * s * max T'' 0 = 0 < 1`, and
      `∂T/∂u = 2 * ρ * ∂ρ/∂u < 0` at `R = 0` by the speed of
      `exists_axisFamily_margin`.
    The lemma gives `H` with `H (R ^ 2, ρ u R ^ 2) = -u` on all the
    leaves `u ∈ Icc 0 u₂`, but `H` smooth, with `0 < Hₜ`, `Hₛ ≤ 0` and
    `IsLeviPosShapeLevelAt`, only at the points of the leaves of
    `Ioo 0 u₂`; the two end leaves are not used. On the standard part
    `H` is `-u` where `64 * t - s = -ℓ̂ u ^ 2`, so
    `64 * t - s = -ℓ̂ (-H) ^ 2` there, and `u ↦ ℓ̂ u ^ 2` is smooth with
    derivative `2 * ℓ̂ u * ℓ̂' u > 0`: the assembly matches `H` to `Ψst`
    through that label change.
  - *The density condition on each level.* This family needs no
    statement of its own: `IsMarginLeafFamily.exists_shapeLevel` (*The
    ends of the chain, and the statement the families share (#12587)*),
    applied to the first conjunct with the `T` and `σ` above, gives the
    `H` of the level function, its margin `γ ^ 2 / 13` at every point
    of the leaves `u ∈ Ioo 0 u₂`, and, at those points with `ρ ≤ γ`:
    `ρ ^ 2 * Hₜ ∈ Icc (1 / (4 * α)) (35 / (α * γ ^ 4 * ℓ ^ 2))`, a ratio
    `140 / (γ ^ 4 * ℓ ^ 2)` between its ends; the second product
    `ρ ^ 2 * Hₜ * (1 + |ρ'|) ^ 2` in
    `Icc (1 / (4 * α)) (315 / (α * γ ^ 6 * ℓ ^ 2))`, as
    `(1 + 2 / γ) ^ 2 ≤ 9 / γ ^ 2`; and
    `R ^ 2 * |Hₛₛ| + 2 * R * ρ * |Hₛₜ| + ρ ^ 2 * |Hₜₜ| ≤
    48 * C / (γ ^ 10 * ℓ ^ 4) * Hₜ`, the `12 * G ^ 2 * B` of that lemma
    with `G = 2 / γ` and `B = C / (γ ^ 8 * ℓ ^ 4)`. That item proves it once
    for every family of the chain.
    So `Λ = 4 * (1 + |c|) + 8 * (…) / Hₜ ≤ 4 * (1 + 4 / γ ^ 2) +
    384 * C / (γ ^ 10 * ℓ ^ 4)`, a power of `1 / γ` over a power of `ℓ`
    with an absolute constant, and the margin is `γ ^ 2 / 13`. The
    clauses hold only up to `r = γ`, the part of the leaves in `H γ`,
    where the tangency lemma is used; past it the leaves are standard
    and the assembly uses `Ψst`. In the chain of *The region of the
    families, and a chain (#12566)* the families give the leaves only
    below the height `√t₁`, so there the clauses are used up to
    `r = √t₁`; above it the leaves are levels of `G t - s`, where
    `K = 0`.
  - *What the assembly takes from one family.* Smoothness in `(u, R)` on
    `Icc 0 u₂ ×ˢ Ioi 0` with `∂ρ/∂u < 0`, so that `H` is smooth, in
    particular `C²`, at the points of the leaves of `Ioo 0 u₂`; the
    margin `γ ^ 2 / 13 > 0` at every point of those leaves, from the
    axis on, with `γ ∈ Ioc 0 (1 / 100)` only, as the approving review
    of #12105 allows; the density condition above; and the core region
    as in *The core region (#12117)*: the region where `Ψ = e ∘ Ψst`
    lies inside the cylinder `r = κ₀ * λ u₂` of the innermost leaf,
    and every turn of a leaf `u` is at `r ≥ κ₀ * λ u ≥ κ₀ * λ u₂`, so
    no turn meets it; past the join of #12494 the leaves are at
    `r ≥ x₁ * λ u`, further out still. Which labels the assembly needs,
    and whether several such families are chained, is #12552.
  - *Sources.* The book (`CieliebakEliashberg2012`, §4.7) puts the
    leaves of Proposition 4.30, Lemma 4.31 and Lemma 4.32 together in
    the proofs of Propositions 4.33 and 4.34, with a margin of order
    `γ ^ 6` on each leaf; the single family, its labels, the explicit
    bounds and the density condition are this design's.
  - *Building issues*, in order, after those of #12495:
    - The second derivatives of `axisBendFamily`: across the join of
      #12494 and on `bendFamily` (the turn, the Struwe piece, the join
      of width `K * δ / 10` and the line), the three bounds above, in a
      new file `Surround/AxisBendDeriv.lean` importing the file of
      `axisBendFamily`, about 300 lines, blocked by the `axisBendFamily`
      building issue of #12494 and the fifth building issue of #12413.
    - `exists_sqrtBendFamily_margin` (`Surround/SqrtBendMargin.lean`,
      importing `Surround/SqrtBendFamily.lean`,
      `Surround/AxisBendDeriv.lean` and `Surround/MarginLeafFamily.lean`):
      the explicit hypotheses and what they give the previous items
      (with `x₁ ≤ 102 / 100`), the bounds of the joins put together into
      the fields of `IsMarginLeafFamily`, about 300 lines, blocked by the
      first, by the fifth building issue of #12495 and by the first
      building issue of *The ends of the chain, and the statement the
      families share (#12587)*. It covers the second derivatives on `B`
      past `y = R / ℓ̂ = 2`, where `B` is the standard leaf, explicitly,
      and takes `max C 1` where a bound gives a `C` below `1`.

  *The region of the families, and a chain (#12566).* Which leaves the
  families must give, between the core and the explicit levels, and why
  no single family of the kind of #12551 gives them. Leaves are labelled
  here as in `exists_shapeFoliation_cylinder`: the leaf of level `-u`
  has the standard part `s = 64 * t + u`, so the leaf `u'` of
  `sqrtBendFamily` gets the label `u = sqrtBendLabel α γ ℓ u' ^ 2`, the
  label change of #12551. A leaf is a graph over `s` (as `0 < Hₜ` and
  `Hₛ ≤ 0`), and where it is a graph `R = χ r` it is a convex shape, so
  the inequality of step 3 of the route of `exists_modelSurround` holds
  along it.
  - *The exits.* On `{p | t p = γ ^ 2}` the function is `Ψst`, so a leaf
    of level `-u` with `-1 < -u < 2 * γ ^ 2` leaves `H γ` through the
    top at `R_e = √(2 * γ ^ 2 + u)`, with slope `dR/dr = 2 * γ / R_e`
    there (`a = 2`). Going towards `s = 0` its `t` does not increase,
    and it cannot reach `t = 0` over `s ≤ 1`, where `Ψ < -1` below the
    cylinder; so it meets the axis at a radius `r₀ ∈ Ioo δ γ`. Step 3,
    with slope `+∞` at the axis and `2 * γ / R_e` at `r = γ`, gives
    `log (γ / r₀) > R_e ^ 2 / (8 * γ ^ 2)`. The exits of these leaves
    fill `Ioo 0 (√(1 + 2 * γ ^ 2))`, so their turns spread over
    log-radii from `log γ` down to below `log γ - 1 / (8 * γ ^ 2)`, and
    the leaves inside the level `-1` turn lower still. `sqrtBendFamily`
    meets this: its hypotheses give `log (γ / δ₀) ≥ 26 / (25 * γ ^ 2)`.
  - *The region.* The families give the leaves with labels
    `u ∈ Icc u_b u₃`. Here `u₃ ∈ Ioo 1 (1 + σ)` is the inner leaf of the
    glue of step 6 (its `Ω` lies between the leaf `u₃` and the graph
    `s = G t + u₃`), and `u_b = -64 * r_b ^ 2`, with `0 < r_b` and
    `r_b ^ 2 < t₁`, is the standard leaf through the axis point `r_b`.
    They fill the part of `H γ` between these two leaves, below the
    height `√t₁`. Left to the assembly (#12117) are: inside the leaf
    `u₃`, the glue of step 6, which makes `Ψ = e ∘ Ψst` there, so the
    core region of *The core region (#12117)* is the inside of the
    innermost leaf of the chain; outside the leaf `u_b`, the levels of
    `64 * t - s` below `t₁`, of `G t - s` between `t₁` and `γ_e ^ 2`
    and of `Ψst` above, explicit functions of `(s, t)` and not leaves
    of a family; and, over the whole range of labels, the hand-over by
    `G` from the standard parts `64 * t - s` to `Ψst` between the
    heights `√t₁` and `γ_e`. So the clauses that
    `exists_modelSurround_margin` keeps come from: the hand-over for
    `Ψ = Ψst` on `{p | γ ^ 2 ≤ t p ∨ (1 + γ) ^ 2 ≤ s p}`, the glue for
    `Ψ = e ∘ Ψst` near `{p | t p = 0}`, and the leaf `1` below for the
    clauses at the level `-1`.
  - *The leaf `1` and the inner edge.* `Ψ = -1` on
    `{p | t p = δ ^ 2 ∧ s p ≤ 1}`, so the leaf `1` is the cylinder
    `r = δ` over all of `Icc 0 1` and turns at `R ≥ 1`. No leaf of
    `sqrtBendFamily` is such a cylinder: each one has the turn of
    `axisFamily` at `R` about `λ u * c̃ u ≤ 8 * λ u`. But the formula of
    `bendFamily` does not need `axisFamily`: `bendLeaf δ ℓ d R = κ₀ * δ`
    for `R ≤ H - 2 * δ / 9`, so
    `x₁ * λ u + q u * (bendLeaf δ ℓ d R - x₁ * δ₀)` is the cylinder
    `r = x₁ * λ u` on that whole range, and
    `H = ℓ + d * K * δ - δ * struweShape 1 1 0 K ≥ ℓ + d * K * δ / 4`,
    by the bound `struweShape 1 1 0 K ≤ 3 * K * d / 4` of #12494. So the
    leaves of labels near `1`, from below `1` up to `u₃`, are one family
    `S` of the form of #12551 with `bendFamily`, read on all `R > 0`, in
    place of `axisBendFamily`: cylinders from the axis with their common
    turn at `H > ℓ`, and `ℓ` just above `1`, so that the label `1` lies
    inside the range of its labels. For `S` the hypothesis
    `ℓ ∈ Ioc 0 1` of #12551 becomes `ℓ ∈ Icc 1 (1 + γ / 2)`, and the two
    bounds that use `ℓ ≤ 1`, the region where the leaves are standard
    and `ρ ≤ 6 * η * ℓ / D < γ`, are redone, as *The range of `ℓ`* in
    the item of `S` below says. Its leaf `1` gives the
    clauses at `-1`: the cylinder, `Ψ < -1` below it by `0 < Hₜ`, and
    `-1` a regular value by `fderiv_comp_shape_ne_zero`, as in step 5.
    Its relative speed on the cylinders is `α`, and the level lemma
    near the axis is that of #12551 with `T u s = (x₁ * λ u) ^ 2`.
  - *The leaves near radius `γ`.* For a leaf with exit `R_e ≤ C * γ`,
    step 3 asks only `log (γ / r₀) > C ^ 2 / 8`, far less than the
    factor `K = exp (4 / d ^ 2)` that the Struwe piece of `bendLeaf`
    needs. These leaves are not bent by `bendLeaf`: they are cylinders
    joined to the standard leaf `√(R ^ 2 - u) / 8` directly, as the
    joins of `CylinderLeaves/NearAxis.lean` do, with an explicit width.
    The leaves through the axis points `r₀ ∈ Ico r_b γ` are not bent at
    all: they are the explicit levels of the previous point, and the
    last leaves of the chain, for `u` near `u_b`, are standard on the
    whole leaf, as the bottom leaves of `exists_shapeFoliation_cylinder`
    are.
  - *One family or a chain.* A chain. Widening one family does not give
    the region, whatever the intervals of `c̃` and `q`: past the join of
    #12494 its leaves are `b u + q u * g R` for one profile `g`, a
    vertical motion that keeps the turn of every leaf at the one `R = H`
    of `bendLeaf δ ℓ d`. So all its exits lie near `ℓ` and its standard
    labels `ℓ̂` in an interval of length below `η * ℓ / 15`, while the
    exits must fill `Ioo 0 (√(1 + 2 * γ ^ 2))`. Dilations move turns
    only along the rays `R = c̃ * r / κ₀` with `c̃ ≤ 8`, and a shift of
    `R` near a cylinder fails the density condition (*Why not route
    (a)*). The families therefore differ in kind across the range. `c̃`
    is needed only where a family uses the turn of `axisFamily`; `S`
    does not, and a part of the chain that does lets `c̃` grow along it,
    never back. The chain, in the order of the labels from the outside
    in:
    1. `N`, for `u ∈ Icc u_b u₂` with `u₂ < u_c` and
       `u_c ≤ (C * γ) ^ 2` for an absolute `C`: the cylinders joined
       to standard leaves of the previous point, from the leaves
       standard on the whole leaf to exits near `C * γ`. The join
       `N`–`M` (#12796) takes the labels between `u₂` and `u_c`.
    2. `M`, for `u ∈ Icc u_c u_m` with
       `u_m < sqrtBendLabel α γ ℓ 0 ^ 2`, so `u_m < 1` (*The labels
       across the join* in *The join `M`–`S` (#12797)*): the leaves whose
       turns move from `R` near `C * γ` out to `R` near `1`, which no
       family so far does.
    3. `S`, for `u ∈ Icc (sqrtBendLabel α γ ℓ w₁ ^ 2) u₃`: the family of
       the leaf `1` above, `bendSqrtFamily δ₀' α γ ℓ` from a parameter
       `w₁ > 0` on, read through `w ↦ sqrtBendLabel α γ ℓ w ^ 2`; the join
       `M`–`S` takes the labels `Icc u_m (sqrtBendLabel α γ ℓ w₁ ^ 2)`
       between them.
    And the joins `N`–`M` and `M`–`S`: on an overlap of labels both
    descriptions are one formula, or a family of leaves runs between
    the last leaf of one and the first of the next, smooth in `(u, R)`
    with `∂ρ/∂u < 0`.
  - *The density condition on `M`.* Write `h u R = -∂(log ρ)/∂u`, so
    that `t * Hₜ = 1 / (2 * h)` on the leaves over `R`, and let `Λ`
    bound the ratio of the values of `h` at two points of one leaf where
    the condition is used. At a fixed radius `r` the leaves cross at
    `X u` with `ρ u (X u) = r`, so `X' = h * r * χ'`, `χ' = dR/dr` their
    slope there. Take the leaves with exits in `Icc (3 / 5) 1`, whose
    labels lie in an interval of length below `2 / 3`. For
    `γ ≤ 1 / 10`, each is steep, `χ' < 1`, at every radius between
    `r* = γ * exp (-1 / (25 * γ ^ 2))` and `γ`: by step 3, `χ' ≥ 1` at
    `r` and `χ' = 2 * γ / R_e` at `γ` force
    `log (γ / r) > R_e ^ 2 / (8 * γ ^ 2) - 1 / 2`. So each moves by less
    than `γ` in `R` from `r*` to `γ`, and their crossings at `r*` are
    spread over at least `2 / 5 - 2 * γ`, while
    `∫ X' du ≤ r* * ∫ h du`. On the levels of `Ψst`, `h = 1 / (4 * r ^ 2)`
    in these labels. If the condition holds on these leaves from `r*` up
    to `r = γ`, as #12551 states its clauses, then `h ≤ Λ / (4 * γ ^ 2)`
    at the crossings, and `2 / 5 - 2 * γ ≤ Λ * r* / (6 * γ ^ 2)`, so
    `Λ ≥ γ * exp (1 / (25 * γ ^ 2))`, more than any power of `1 / γ` as
    `γ` tends to `0`. The same holds with the height at which the
    leaves become levels of an explicit function `F t - s` in place of
    `γ` (there `h = 1 / (2 * r ^ 2 * F' (r ^ 2))`), as long as they are
    steep below it. So no design of `M` meets the density condition of
    #12115 on the whole of these leaves. The next point settles whether
    the margin needs the condition there.
  - *What the margin needs on these leaves (#12586).* Labels are those
    of the exits, `R_e ^ 2 = 2 * γ ^ 2 + u` (`a = 2`), so that `Ψ = -u`
    on the leaf `u` and `Ψ = Ψst` near its exit. Write
    `P = Hₜ * (√s * |c| + √t) ^ 2`, the second product of #12115; over
    `R` it is `(1 + |ρ'|) ^ 2 / (2 * h)`. Take the dimension `m` of the
    `w` factor nonzero, or `2 ≤ k`, so that complex tangencies exist.
    1. *Only `P` is compared.* Where the tangency lemma is used, its
       `K` is `8 * (m₀ + D + D ^ 2 / m₀) / ‖DΨ‖ ^ 2` with `m₀ = ε * Hₜ`
       its margin on the tangencies, and
       `two_mul_max_le_norm_fderiv_comp_shape` gives
       `‖DΨ‖ ^ 2 ≥ Hₜ * P`, since `√s * |c| + √t` is at most twice the
       larger of its terms. So `K ≤ 8 * (ε + Λ + Λ ^ 2 / ε) / P`. The
       bound by `t * Hₜ` of
       `IsShapeLevelMarginAt.div_four_mul_norm_sq_le_re_leviForm_add`
       drops the term `√s * |Hₛ|` of `‖DΨ‖`, so that lemma also states
       this bound by `P`. With `‖DΨ‖ ^ 2 ≤ 9 * Hₜ * P`
       (`norm_fderiv_comp_shape_le`) and `K'` the largest `K` on the
       level, the ratio of the third lemma of 14d8a at a point `p` of
       the level is at least `(ε / 4) / (Λ + 72 * (ε + Λ + Λ ^ 2 / ε) *
       P p / P₀ + 3 * (√s * |c| + √t))`, with `P₀` the least `P` on the
       level at the points where the tangency lemma is used. The
       numerator `ε / 4` is for `μ = ε * Hₜ / 4`, the value of the
       tangency lemma. Where `Ψ` is strictly plurisubharmonic by itself,
       `μ = ε' * Hₜ` with the `ε'` of the criterion of the next point,
       and the numerator is `ε'`. Here `p`
       is any point of the level in `H γ`, also one where `Ψ` is
       strictly plurisubharmonic by itself and `K = 0`: `K'` enters
       through `K' * ‖DΨ‖ ^ 2` at every point, and one `g` serves the
       whole level. So the route needs `P` at every point of a level
       to be within a power of `1 / γ` of `P₀`. It never compares
       `t * Hₜ` itself, and the bound of the previous point, stated
       with `t * Hₜ`, is no obstruction. The comparison of `P` is not a
       loss of the route. At a complex tangency `v` at `p`, the Levi
       form of `g ∘ Ψ` is `g₁` times that of `Ψ`, while
       `‖D²(g ∘ Ψ) p‖ ≥ g₂ * ‖DΨ p‖ ^ 2 - g₁ * ‖D²Ψ p‖` and
       `‖DΨ p‖ ^ 2 ≥ Hₜ * P p`. So every `g` with `K * g₁ ≤ g₂` at the
       points of `P₀`, as the second lemma of 14d8a asks, is bound by
       the same comparison. When `k = 1` and `m = 0` there are no
       complex tangencies and the lower bound of item 4 is not
       available; the criterion of the next point holds there as it
       does in the other dimensions, and the route uses it in the same
       places, so this case needs nothing of its own.
    2. *Where the tangency lemma is used.* Above the height `√t₁` the
       leaves are levels of `G t - s`, and above `γ_e` levels of `Ψst`.
       There `Ψ` is strictly plurisubharmonic by itself
       (`isStrictlyPlurisubharmonicAt_shape`, made quantitative), and
       `K = 0`. `e ∘ Ψst` lies inside the leaf `u₃`, which these leaves
       do not reach. Below `√t₁` they are leaves of `M`, and the route
       reads their margin through
       `IsShapeLevelMarginAt.div_four_mul_norm_sq_le_re_leviForm_add`,
       with the tangency lemma. It does so at every point except those
       on a standard piece whose neighbouring leaves are standard too.
       At `r = γ`, for the `a = 2` of 14d20, `Ψ = 2 * t - s`, so `Hₜ = 2`, `c = 1 / 2` and
       `P = 2 * (R_e / 2 + γ) ^ 2 ≥ 9 / 50`.
    3. *`P` is small at the points of slope one.* Each leaf has
       `ρ' > 1` at every radius in `Icc r* γ` (the previous point), and
       `ρ' = 0` where it meets the axis. Take only the leaves of `M`
       among them: those of `S` have exits spread over less than
       `2 * γ`, so the exits of the leaves of `M` in `Icc (3 / 5) 1`
       spread over more than `2 / 5 - 2 * γ`, and their crossings at
       `r*` over at least `2 / 5 - 4 * γ`. Let `X u` be its `R` at
       `r = r*`, and `Y u` the largest value of `R - ρ u R` over
       `R ∈ Icc 0 (X u)`. The `R`-derivative of `R - ρ u R` is positive
       at `0` and negative at `X u`. So `Y u` is attained at interior
       points, where that derivative vanishes
       (`IsLocalMax.hasDerivAt_eq_zero`), that is `ρ' = 1`. These
       points have `r ≤ r*`, and they are not on a
       standard piece, where `ρ' = R / (64 * r)` is far above `1`. There
       `P = 2 / h`. As `Y` is a supremum, `Y u₂ - Y u₁` is at most
       `ρ u₁ R₂ - ρ u₂ R₂` for a maximizer `R₂` of `u₂`, so the upper
       derivative of `Y` in `u` is at most `h * r` at a maximizer,
       which is at most `2 * r* / P`; no general theorem on the
       derivative of a supremum is needed. As
       `X u - r* ≤ Y u ≤ X u`, the spread of `X` over these labels, of
       length below `2 / 3`, gives `P ≤ 7 * r*` at some point `Z` of
       slope one, for `γ ≤ 1 / 30` (which `γ₁ = 1 / 100` meets). `Z`
       has `r ≤ r*`, so it lies below `√t₁`, on a leaf of `M`, as long
       as `r* < √t₁`, which whoever fixes `t₁` keeps.
       On the level of that leaf, `P ≥ 9 / 50` at `r = γ` (item 2). The
       ratio is of order `exp (1 / (25 * γ ^ 2)) / γ`.
    4. *So the route fails there.* A vector of `w`, or of `y`, along
       which `s` and `t` have no first derivative, gives `D ≥ 2 * Hₜ`.
       With `m₀ + D ^ 2 / m₀ ≥ 2 * D` and `‖DΨ‖ ^ 2 ≤ 9 * Hₜ * P`, the
       tangency lemma's `K` at `Z` is at least `16 / (3 * P) ≥
       16 / (21 * r*)`. At the point `p` of the exit,
       `‖DΨ p‖ ^ 2 ≥ 2 * P p ≥ 9 / 25`, and the Levi form and second
       derivative of `Ψst` are bounded. So by item 1, the margin of
       `g ∘ Ψ` at `p` is at most an absolute constant times `r*`, for
       every `g` with `K * g₁ ≤ g₂` at `Z`. This holds whatever the
       design of `M`, as long as the tangency lemma is used at its
       points of slope one; and `r*` is smaller than every power of
       `γ`. So the density condition is not needed in the form of
       `t * Hₜ`, but the comparison of `P` that is needed fails between
       those points and `r = γ`. This is a gap of the route, not an
       error of the plan. At each single point, a margin of order
       `γ ^ N` only asks that the cross terms of the Levi form, between the
       complex tangencies and the normal, be at most `γ ^ (-N / 2)`
       times its part on the tangencies. Nothing above contradicts
       that, so `ERRATA.md` gets no entry. The change of route is the
       next point (#12592): a margin of `Ψ` by itself at the points of
       the leaves of `M` where `P` is far below its value at the exit.
    5. *The bound each family gives.* It replaces the interval of
       `t * Hₜ` that #12551 states up to `r = γ`. On each leaf: an
       interval of `P`, with ends within a power of `γ`, at the points
       where the tangency lemma is used; and over the rest of the leaf
       in `H γ`, an upper bound on `P` by a power of `1 / γ` times its
       lower end. An interval of `t * Hₜ` together with the bound
       `|ρ'| ≤ 2 / γ`, as #12551 gives, implies it. For `S` (labels in
       a short range, exits near `1`), item 3 gives nothing. Its exits
       spread over less than `2 * γ`, while `X u` is only known to lie
       within `γ` of `R_e`. For `N` (exits below `C * γ`), item 3 gives
       a ratio of order `γ / r` at its points of slope one. That is a
       power of `1 / γ` as long as its cylinders have radii at least a
       power of `γ`, which #12568 must keep when it fixes `r_b`. So the
       answer does not change what `N` and `S` must give: they keep the
       form of #12551. It changes `M`, whose exits spread over a range
       of length of order one.
  - *A margin of `Ψ` by itself where `P` is small (#12592).* The change
    of route of item 4 of the previous point: at the points of the
    leaves of `M` where `P` is far below its value at the exit, `Ψ`
    gets a margin of its own and the tangency lemma is not used, so
    those points put no bound on `K'`.
    1. *The criterion.* At `q = shape p` with `0 < s`, `0 < t` and
       `0 < Hₜ`, with `c` and `κ` as in #12115, write
       `ζ = c * √(s / t)`, `ξ₀ = s * κ`,
       `ξ₁ = √(s * t) * (Hₛₜ + c * Hₜₜ) / Hₜ`, `ξ₂ = t * Hₜₜ / Hₜ`; they
       do not change under the dilations `(s, t) ↦ (λ * s, λ * t)`. In a
       new file `Surround/Shape/LeviMargin.lean`, importing
       `Surround/Shape/Basic.lean`:
       `mul_norm_sq_le_re_leviForm_comp_shape`: let `H` be `C²` at
       `shape p`, with `0 < s`, `0 < t`, `0 < Hₜ`, `0 ≤ ε'`, and
       `e = min ((1 - c) / 2) 1 - ε'`. If `0 ≤ e`,
       `0 ≤ e * (1 + ζ ^ 2) + ξ₀`, `0 ≤ e + ξ₂` and
       `(ξ₁ + e * ζ) ^ 2 + e ^ 2 ≤ (e * (1 + ζ ^ 2) + ξ₀) * (e + ξ₂)`,
       then `ε' * Hₜ * ‖v‖ ^ 2 ≤ (leviForm (H ∘ shape) p v v).re` for
       every `v`. It reads all vectors, not only complex tangencies,
       and asks no separation `f s + g t`. Proof: in
       `re_leviForm_comp_shape_apply_self`, with `σ`, `τ` as there,
       put `β = τ - c * σ`, `σ̂ = σ / √s`, `β̂ = β / √t`. The terms of
       first order are at least `Hₜ * (e + ε') * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2)`,
       which is at least `Hₜ * (e + ε') * ‖v‖ ^ 2`, and the terms of second
       order are `Hₜ` times `ξ₀ * ‖σ̂‖ ^ 2 + 2 * ξ₁ * Re (σ̂ * conj β̂) +
       ξ₂ * ‖β̂‖ ^ 2`. With `θ = ⟪x, y⟫ / √(s * t) ∈ Icc (-1) 1`, `σ̂`
       is the inner product of `v` with the unit vector `(x, 0) / √s`,
       and `β̂ + (ζ + I * θ) * σ̂` (for one of the two signs of `θ`,
       fixed by the conventions of `τ`) is its inner product with a
       vector orthogonal to that one, of norm `√(1 - θ ^ 2)`. So
       Bessel's inequality gives
       `‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 ≥ ‖β̂ + (ζ + I * θ) * σ̂‖ ^ 2 + (1 - θ ^ 2) * ‖σ̂‖ ^ 2`.
       Its right side times `e`, added to the terms of second order
       divided by `Hₜ`, is the Hermitian form of the matrix with diagonal
       `e * (1 + ζ ^ 2) + ξ₀`, `e + ξ₂` and corner `ξ₁ + e * (ζ + I * θ)`,
       positive semidefinite by the hypotheses, as `θ ^ 2 ≤ 1`.
       `s * Hₛₛ / Hₜ = ξ₀ - 2 * ζ * ξ₁ + ζ ^ 2 * ξ₂`,
       `√(s * t) * Hₛₜ / Hₜ = ξ₁ - ζ * ξ₂` and `t * Hₜₜ / Hₜ = ξ₂`, so the
       `Λ` of #12115 is `4 * (1 + |c|) + 8 * (|ξ₀ - 2 * ζ * ξ₁ + ζ ^ 2 * ξ₂| +
       2 * |ξ₁ - ζ * ξ₂| + |ξ₂|)`. With `μ = ε' * Hₜ` and
       `K = 0`, the ratio of the third lemma of 14d8a at `p` is at least
       `ε' / (Λ + 9 * K' * P + 3 * (√s * |c| + √t))`, whatever `K'` the
       other points of the level ask of `g`.
    2. *Over `R`.* On a leaf `r = ρ R`, `ζ = ρ'`, `c = ρ * ρ' / R`,
       `ξ₀ = c / 2 - (ρ' ^ 2 + ρ * ρ'') / 2` (from `κ = -T''` of the
       leaf forms), `t * Hₜ = P / (1 + |ρ'|) ^ 2`,
       `ξ₂ = t * ∂(log Hₜ)/∂t` at fixed `s`, and
       `ξ₁ = (ρ / 2) * d(log Hₜ)/dR` along the leaf. So `ζ`, `c` and
       `ξ₀` depend on the leaf, `ξ₁` on how the spacing of the leaves
       changes along it, and `ξ₂` on how it changes across them. For
       `φ` with `0 < φ'`, `φ ∘ H` has the same `ζ`, `c`, `ξ₀`, `ξ₁`, and
       `ξ₂` grows by `(φ'' / φ') * t * Hₜ`. Where `P` is small this
       moves `ξ₂` by order one only if `φ'' / φ'` is of order
       `1 / P`, which is the large `g₂ / g₁` of item 4 again, since one
       reparametrization serves the whole level. So `ξ₂` has to come
       from the spacing of the leaves of `M` itself, not from `g`.
    3. *At a point of slope one*, `ζ = 1` and `ξ₀ = c / 2 - (1 + ρ * ρ'') / 2`,
       with `0 ≤ ρ''` at the points `Z` of item 3 of the previous point
       (maxima of `R - ρ u R`). If `ε' ≤ 1 / 40`, `0 ≤ c ≤ 1 / 20` and
       `ρ * ρ'' ≤ 1 / 2`, then `e ∈ Icc (9 / 20) (1 / 2)` and
       `e * 2 + ξ₀ ≥ 3 / 20`, so `ξ₂ ≥ 5 + 14 * ξ₁ ^ 2` meets the
       criterion. Some positive `ξ₂` is needed: the criterion asks
       `ξ₂ ≥ e * (ε' + ρ * ρ'' / 2) / (e * 2 + ξ₀)` at best (at
       `ξ₁ = -e`), positive once `0 < ε'`. In words: near its points
       of slope one, the gap in `t` between neighbouring leaves at
       fixed `s` must grow as `t` decreases. The standard levels have
       `ξ₂ = 0`, and a spacing with `Hₜ` proportional to `1 / t` has
       `ξ₂ = -1`. The condition `ρ * ρ'' ≤ 1 / 2` is a margin form of
       the convexity of the leaf at `Z`: by
       `isConvexShapeAt_of_iteratedDeriv_two_nonpos` over `r`
       (`χ' = 1`, `χ'' = -ρ''`) the leaf is a convex shape at `Z` as
       soon as `ρ * ρ'' < 1 - 2 * c`. So it strengthens, with room,
       what step 3 of the route of `exists_modelSurround` asks of the
       leaf at `Z`; and as the leaf turns from slope `0` on the axis
       to slope `1` at `R` of order `1`, the mean of `ρ * ρ''` over
       that stretch is of order `r*`.
    4. *Where it is used.* Let `P_e ≥ 9 / 50` be the value of `P` at
       the exit of a leaf of `M`, and `N₀` a fixed power. At the points
       of the leaf in `H γ` below `√t₁` with `P < γ ^ N₀ * P_e`, the
       route uses the criterion, with `ε' ≥ γ ^ N₁` and `ζ`, `|c|`,
       `|ξ₀|`, `|ξ₁|`, `|ξ₂|` at most a power of `1 / γ`; elsewhere, the
       tangency lemma as before. These points include every point `Z`
       of item 3 of the previous point, as `7 * r*` is below every
       power of `γ`. Then `K' ≤ 8 * (ε + Λ + Λ ^ 2 / ε) / (γ ^ N₀ * P_e)`,
       a power of `1 / γ`, at the points of the criterion
       `9 * K' * P ≤ 72 * (ε + Λ + Λ ^ 2 / ε)`, and at the other points
       the bound of item 5 of the previous point applies. So, for a
       family meeting item 7, the ratio of the third lemma of 14d8a
       would be a power of `γ` at every point of the level, and item 4
       of the previous point would no longer apply. *Whether `M` exists
       (#12624)* shows that no such family exists.
    5. *The turns.* At the axis `ζ = 0` and `P = t * Hₜ = 1 / (2 * h)`
       with `h = -d(log r₀)/du`, `r₀` the radius of the turn. Step 3
       asks `log (γ / r₀) > (2 * γ ^ 2 + u) / (8 * γ ^ 2)`, whose
       derivative in `u` is `1 / (8 * γ ^ 2)`; so if `M` spreads the
       log-radii of its turns at a rate between `1 / (8 * γ ^ 2)` and a
       fixed multiple of it, `P` at a turn is at least a constant times
       `γ ^ 2`, and the turns are not among the points of the
       criterion.
    6. *A constraint across the leaves.* On a segment `{s = s₀}` where
       `ξ₂ ≥ ν > 0` for `t ∈ Icc t' t₀`,
       `Hₜ ≤ Hₜ(t₀) * (t / t₀) ^ ν`, so the labels of the leaves
       crossing it span at most `t₀ * Hₜ(t₀) / (1 + ν)`, which is
       `P / (4 * (1 + ν))` if the top is a point `Z`, at most `2 * r*`.
       The leaves of larger label all cross `{s = s_Z}` below `Z` (each
       is a graph over `s` and exits further out), and their labels
       span a range of order one. So `ξ₂ ≥ ν` cannot hold on all of
       that segment below `Z`: lower down, each point has
       `P ≥ γ ^ N₀ * P_e`, or meets the criterion with `ξ₂ < ν`, even
       negative, which it allows only where `ξ₀`, `ζ` and `ξ₁` leave
       room (down to `ξ₂ = -e * ζ ^ 2 / (1 + ζ ^ 2)` when `ξ₀ = 0` and
       `ξ₁ = -e * ζ`). *Whether `M` exists (#12624)* shows that no
       design of `M` arranges this.
    7. *What the parts must give.* `N` and `S` (#12587) keep the form
       of #12551, as item 5 of the previous point says: their leaves
       need no criterion. `M` (#12588) gives, on each leaf, item 5 of
       the previous point at the points of the tangency lemma, and the
       criterion with the bounds of item 4 at the points with
       `P < γ ^ N₀ * P_e`, together with the spread of the turns of
       item 5; for its points of slope one, the sufficient form of item
       3 (`c ≤ 1 / 20`, `ρ * ρ'' ≤ 1 / 2`, `ξ₂ ≥ 5 + 14 * ξ₁ ^ 2`) is
       one way. Its joins with `N` and `S` should carry no points of
       the criterion, since neither end has any. *Whether `M` exists
       (#12624)* shows that no family of this kind exists. #12632 took
       another route, *The route past the points of slope one
       (#12632)*, under which `M` needs neither the criterion nor the
       interval of `P` (its item 7); this item stays only as a record.
    8. *Building issue: not needed.*
       `mul_norm_sq_le_re_leviForm_comp_shape`
       (`Surround/Shape/LeviMargin.lean`) is used by no step of the
       route of #12632 (its item 7), so it gets no building issue. The
       book's Proposition 4.30 reads the margin of a level off the 2-jet
       in the coordinates of the shape on its complex tangencies; this
       lemma would do the same on all vectors.
  - *What part 2 designs.* On the route of *The route past the points
    of slope one (#12632)*: the statements of `N`, `M` and `S` as
    `IsMarginLeafFamily`, each with its range of labels as above and
    its margin, slopes and second derivatives bounded by powers of `γ`;
    the joins `N`–`M` and `M`–`S`, with `∂ρ/∂u < 0` and the same kind
    of bounds; and how their level functions are glued (one application
    of `exists_contDiff_shapeLevel_overR_overS` per family, or one with
    a common `σ₀`). No family needs an interval of `P`, nor the
    criterion of #12592. `ℓ`, `δ₀`, `r_b`,
    `u_c`, `u_m` and `u₃` may stay parameters with explicit conditions;
    part 3 fixes them in terms of `γ`.
  - *Sources.* The book (`CieliebakEliashberg2012`, §4.7, Propositions
    4.33 and 4.34) builds the leaves of the model handle from the shapes
    of Proposition 4.30 and Lemmas 4.31 and 4.32, and Proposition 3.38
    passes from a margin on the complex tangencies of the levels to
    one of `g ∘ Ψ`. The labels, the region, the chain, the bound on
    `Λ`, the comparison of `P`, the envelope argument for the points
    of slope one and the criterion for `Ψ` by itself are this
    design's.

  *The ends of the chain, and the statement the families share
  (#12587).* One predicate for the clauses that every family of the
  chain gives, one level lemma that uses it, and the two ends `S` and
  `N` of the chain stated with it. Labels are those of each family;
  `S` reaches the standard labels through `u ↦ sqrtBendLabel α γ ℓ u ^ 2`,
  as `sqrtBendFamily` does, and `N` has them already. Neither statement
  involves the `a` of `exists_modelSurround_margin`: the standard part
  of every leaf below `√t₁` is a level of `64 * t - s`, and `a` enters
  only through the hand-over `G` of the assembly (#12568), so both are
  stated for every `a` at once.
  - *The predicate.* In a new file `Surround/MarginLeafFamily.lean`,
    importing `ShapeFoliation/Level.lean`, `ShapeFoliation/Density.lean`
    and `ConvexShape/Margin.lean`:

    ```
    /-- The leaves `r = ρ u R`, `u ∈ Icc u₁ u₂`, over `R ≥ 0`, with the margin `ε`,
    and, up to the radius `r₁`, relative speeds in `Icc a₀ a₁`, slopes at most `G`
    and second derivatives bounded by `B` in the scale of the speed at the point. -/
    structure IsMarginLeafFamily (ρ : ℝ → ℝ → ℝ) (u₁ u₂ r₁ ε a₀ a₁ G B : ℝ) : Prop where
      contDiffOn : ContDiffOn ℝ ∞ (Function.uncurry ρ) (Icc u₁ u₂ ×ˢ Ioi 0)
      pos : ∀ u ∈ Icc u₁ u₂, ∀ R, 0 ≤ R → 0 < ρ u R
      deriv_label_neg : ∀ u ∈ Icc u₁ u₂, ∀ R, 0 ≤ R → deriv (fun u' ↦ ρ u' R) u < 0
      deriv_nonneg : ∀ u ∈ Icc u₁ u₂, ∀ R, 0 ≤ R → 0 ≤ deriv (ρ u) R
      margin : ∀ u ∈ Icc u₁ u₂, ∀ R, 0 < R →
        IsShapeLevelMarginAt ε (shapeGraphOverR (ρ u)) (R ^ 2, ρ u R ^ 2)
      speed_mem : ∀ u ∈ Icc u₁ u₂, ∀ R, 0 ≤ R → ρ u R ≤ r₁ →
        -deriv (fun u' ↦ ρ u' R) u / ρ u R ∈ Icc a₀ a₁
      deriv_le : ∀ u ∈ Icc u₁ u₂, ∀ R, 0 ≤ R → ρ u R ≤ r₁ → deriv (ρ u) R ≤ G
      mul_deriv_le : ∀ u ∈ Icc u₁ u₂, ∀ R, 0 ≤ R → ρ u R ≤ r₁ →
        ρ u R * deriv (ρ u) R ≤ G ^ 2 * R
      abs_deriv_deriv_label_le : ∀ u ∈ Icc u₁ u₂, ∀ R, 0 ≤ R → ρ u R ≤ r₁ →
        |deriv (fun u' ↦ deriv (fun u'' ↦ ρ u'' R) u') u| ≤
          B * (-deriv (fun u' ↦ ρ u' R) u / ρ u R) ^ 2 * ρ u R
      abs_deriv_label_deriv_le : ∀ u ∈ Icc u₁ u₂, ∀ R, 0 ≤ R → ρ u R ≤ r₁ →
        |deriv (fun u' ↦ deriv (ρ u') R) u| ≤ B * (-deriv (fun u' ↦ ρ u' R) u / ρ u R)
      mul_abs_iteratedDeriv_two_le : ∀ u ∈ Icc u₁ u₂, ∀ R, 0 ≤ R → ρ u R ≤ r₁ →
        ρ u R * |iteratedDeriv 2 (ρ u) R| ≤ B
    ```

    The second derivatives are bounded in the form that
    `add_mul_abs_fderiv_fderiv_le_of_overR` takes, with its `a` the
    speed `h = -(∂ρ/∂u) / ρ` at `(u, R)` itself:
    `|∂²ρ/∂u²| ≤ B * h ^ 2 * ρ` and `|∂²ρ/∂u∂R| ≤ B * h`.
    - *Why the scale of the speed at the point.* With
      `∂ρ/∂u = -h * ρ`, `∂²ρ/∂u² = (h ^ 2 - ∂h/∂u) * ρ`. On a standard
      leaf `ρ = √(R ^ 2 - u) / 8`: `h = 1 / (128 * ρ ^ 2)`,
      `∂²ρ/∂u² = -h ^ 2 * ρ` and `∂²ρ/∂u∂R = h * ρ'`. So leaves that
      are standard, or have second derivatives of that order at their
      speed, meet the two bounds in `u` with `B` of order `max 1 G`,
      whatever the spread of their speeds. In the scale of the least
      speed `a₀` the same leaves need `B ≥ (h / a₀) ^ 2` wherever
      `∂h/∂u` does not cancel `h ^ 2`. By *The density condition on
      `M`*, the leaves of `M` with exits in `Icc (3 / 5) 1` reach, at
      the radius `r*`, speeds of at least a fixed multiple of
      `1 / r* = exp (1 / (25 * γ ^ 2)) / γ`, while near their exits, at
      `r = γ` on the levels of `Ψst`, their speed is `1 / (4 * γ ^ 2)`.
      So `a₀ ≤ 1 / (4 * γ ^ 2)`, and `B` in the scale of `a₀` would
      exceed a fixed multiple of `γ ^ 2 * exp (2 / (25 * γ ^ 2))`, more
      than every power of `1 / γ`, and item 3 of *The route past the
      points of slope one (#12632)* would fail for `M`. The level lemma
      uses the bound at each point with `a` the speed there, so the
      scale at the point loses nothing. And the new clauses follow
      from the old ones, as `h ≥ a₀` wherever they are asked: `N` and
      `S` below meet them with the constants they had.
    - *API.* `IsMarginLeafFamily.mono` shrinks `Icc u₁ u₂` and `r₁`,
      lowers `ε` and `a₀`, and raises `a₁`, `G` and `B`, with each new
      bound an explicit argument, so that a family restricted to part
      of its labels, as a join of the chain may be, keeps the
      predicate:

      ```
      theorem IsMarginLeafFamily.mono {ρ : ℝ → ℝ → ℝ} {u₁ u₂ r₁ ε a₀ a₁ G B : ℝ}
          (hF : IsMarginLeafFamily ρ u₁ u₂ r₁ ε a₀ a₁ G B)
          (u₁' u₂' r₁' ε' a₀' a₁' G' B' : ℝ)
          (hu₁ : u₁ ≤ u₁') (hu₂ : u₂' ≤ u₂) (hr₁ : r₁' ≤ r₁) (hε : ε' ≤ ε)
          (ha₀ : a₀' ≤ a₀) (ha₁ : a₁ ≤ a₁') (hG : G ≤ G') (hB : B ≤ B') :
          IsMarginLeafFamily ρ u₁' u₂' r₁' ε' a₀' a₁' G' B'
      ```

      Each bound that `B` enters is `B` times a factor that is
      nonnegative (`h > 0` by `pos` and `deriv_label_neg`), so no
      scaling of `a₀` and `B` remains, and `mono` asks neither `1 ≤ G`
      nor `1 ≤ B`; only the level lemma does, as `hG : 1 ≤ G` and
      `hB : 1 ≤ B`. The eight reals stay positional: each statement of
      a family names them once, and the conjuncts of the level lemma
      are written in them. The level lemma below completes the API.
      `r₁` is `γ` for the families of this item, the part of the leaves
      in `H γ`, and `√t₁` where the chain hands its leaves to `G`.
  - *The level lemma.* In the same file, the use of the predicate, which
    replaces `exists_sqrtBendFamily_shapeLevel`:

    ```
    theorem IsMarginLeafFamily.exists_shapeLevel {ρ T : ℝ → ℝ → ℝ}
        {u₁ u₂ r₁ ε a₀ a₁ G B σ : ℝ} (hF : IsMarginLeafFamily ρ u₁ u₂ r₁ ε a₀ a₁ G B)
        (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (ha₀ : 0 < a₀) (hG : 1 ≤ G) (hB : 1 ≤ B)
        (hσ : 0 < σ) (hT : ContDiffOn ℝ ∞ (Function.uncurry T) (Icc u₁ u₂ ×ˢ Ioo (-σ) σ))
        (hρT : ∀ u ∈ Icc u₁ u₂, ∀ R, 0 ≤ R → R ^ 2 < σ → ρ u R ^ 2 = T u (R ^ 2))
        (hTc : ∀ u ∈ Icc u₁ u₂, ∀ s ∈ Ico 0 σ, 0 < T u s ∧ 0 ≤ deriv (T u) s ∧
          deriv (T u) s + 2 * s * max (iteratedDeriv 2 (T u) s) 0 < 1 ∧
          deriv (fun u' ↦ T u' s) u < 0)
        (hT₀ : ∀ u ∈ Icc u₁ u₂, deriv (T u) 0 ≤ 1 - 2 * ε) :
        ∃ H : ℝ × ℝ → ℝ, (∀ u ∈ Icc u₁ u₂, ∀ R, 0 ≤ R → H (R ^ 2, ρ u R ^ 2) = -u) ∧
          ∀ u ∈ Ioo u₁ u₂, ∀ R, 0 ≤ R →
            ContDiffAt ℝ ∞ H q ∧ 0 < Hₜ ∧ Hₛ ≤ 0 ∧ IsLeviPosShapeLevelAt H q ∧
            IsShapeLevelMarginAt ε H q ∧
            (ρ u R ≤ r₁ →
              ρ u R ^ 2 * Hₜ ∈ Icc (1 / (2 * a₁)) (1 / (2 * a₀)) ∧
              ρ u R ^ 2 * Hₜ * (1 + |ρ'|) ^ 2 ∈
                Icc (1 / (2 * a₁)) ((1 + G) ^ 2 / (2 * a₀)) ∧
              R ^ 2 * |Hₛₛ| + 2 * R * ρ u R * |Hₛₜ| + ρ u R ^ 2 * |Hₜₜ| ≤
                12 * G ^ 2 * B * Hₜ)
    ```

    where, in Lean, `q = (R ^ 2, ρ u R ^ 2)`, `ρ' = deriv (ρ u) R`,
    `Hₜ = fderiv ℝ H q (0, 1)`, `Hₛ = fderiv ℝ H q (1, 0)` and
    `Hₛₛ`, `Hₛₜ`, `Hₜₜ` are `fderiv ℝ (fderiv ℝ H) q` on those vectors,
    all written out. Proof: `exists_contDiff_shapeLevel_overR_overS`
    with `u₀ = u₁`, whose `hρ` is `hF.contDiffOn`, whose `hρc` comes
    from `IsShapeLevelMarginAt.isConvexShapeOverRAt` (the margin, `ε > 0`,
    `0 < ρ`), `hF.deriv_label_neg` and `hF.deriv_nonneg`, and whose
    `hT`, `hρT` and `hTc` are those of the lemma (`hTc` keeps the
    sign of `∂T/∂u` at the ends of `Icc u₁ u₂`, which `hρT` alone does
    not give); then, at a point of a leaf
    `u ∈ Ioo u₁ u₂`, the steps that #12551 first wrote for
    `sqrtBendFamily`:
    - the margin: `isShapeLevelMarginAt_iff_of_curve` turns that of
      `shapeGraphOverR (ρ u)` at `R > 0` into that of `H`, and on the
      axis `isShapeLevelMarginAt_of_graph` gives `ε` from `T`, by
      `hT₀` and `ε ≤ 1`;
    - `t * Hₜ = 1 / (2 * h)` (`sq_mul_fderiv_apply_zero_one_eq_of_overR`,
      with `H (R ^ 2, ρ u' R ^ 2) = -u'` for `u'` near `u`), so
      `hF.speed_mem` gives the first interval;
    - `Hₜ * (√s * |c| + √t) ^ 2 = t * Hₜ * (1 + |ρ'|) ^ 2`
      (`sqrt_mul_abs_div_add_sqrt_eq_mul_one_add_abs_deriv`) and
      `0 ≤ ρ' ≤ G` give the second;
    - the second derivatives of `H`: `fderiv_fderiv_apply_eq_of_overR`
      and `add_mul_abs_fderiv_fderiv_le_of_overR`, with `a = h` the
      speed at `(u, R)`, positive by `hF.pos` and `hF.deriv_label_neg`,
      and the bounds of `hF` at that point; on the axis only the
      `(u, u)` identity is used, as in the item of #12413.
    The second interval is the second product `P` of *What the margin
    needs on these leaves (#12586)*, so the lemma gives the bound of its
    item 5 on every leaf at once: on the part of the leaf where
    `ρ ≤ r₁`, `P` lies in an interval whose ends have the ratio
    `(1 + G) ^ 2 * a₁ / a₀`, at the points of the tangency lemma and
    elsewhere alike. The interval of `t * Hₜ` is kept, and the bound in
    `P` is its corollary, as the approving review of #12591 asks.
  - *`S`, the family of the leaf `1`.* The join of #12495 put on
    `bendFamily` in place of `axisBendFamily`:
    `bendSqrtFamily δ₀ α γ ℓ = sqrtJoinFamily (bendFamily δ₀ α γ ℓ (D / 2)) α γ ℓ`,
    in `Surround/SqrtBendFamily.lean` with `bendSqrtFamily_def`, where
    `sqrtJoinFamily` is the formula of #12495 with the inner family as
    a parameter (its building issue) and `D` is written out in `γ`. Its
    leaves are cylinders `r = x₁ * λ u` from the axis up to
    `R = H - 2 * δ / 9 ≥ ℓ + d * K * δ / 4 - 2 * δ / 9 > ℓ`, then the
    turn and the Struwe piece of `bendLeaf`, the line, and the join of
    #12495 to the standard leaf of label `ℓ̂ u ^ 2`.
    - *The range of `ℓ`.* `ℓ ∈ Icc 1 (1 + γ / 2)`. Every bound of
      #12494 and #12495 that does not use `ℓ ≤ 1` holds as it is:
      `D ≥ 63 * γ / 16` does not involve `ℓ`, and
      `1000 * K * δ ≤ η * ℓ` follows from the hypothesis on `δ₀` as
      in #12551. The two that use it are redone. The leaves are
      standard on `{p | γ ^ 2 ≤ t p ∨ (1 + γ) ^ 2 ≤ s p}`: `B` is the
      standard leaf where `r ≥ γ * ℓ̂ u / 2`, and `γ * ℓ̂ u / 2 < γ`, while
      `ℓ̂ u * S (γ / 2) ≤ (1 + γ / 2) * (1 + 8 * γ ^ 2) < 1 + γ`, as
      `8 * γ + 4 * γ ^ 2 < 1 / 2`, and where the family is `A` or the
      join, `R ≤ ℓ * (1 + 3 * η) < 1 + γ`. And
      `ρ ≤ 6 * η * ℓ / D = 3 * b ^ 3 * ℓ / 100 < γ` there, as
      `η = D * b ^ 3 / 200`. For `ℓ` near `2` the first fails, which is
      why `ℓ` stays below `1 + γ / 2`.
    - *The statement.* In `Surround/SqrtBendMargin.lean`:

      ```
      theorem exists_bendSqrtFamily_margin :
          ∃ C ≥ 1, ∀ ⦃δ₀ α γ ℓ u₂ : ℝ⦄, 0 < δ₀ → 0 < α →
            γ ∈ Ioc 0 (1 / 100) → 0 < u₂ → 2 * α * γ ^ 2 * u₂ ≤ Real.log (8 / 7) →
            ℓ ∈ Icc 1 (1 + γ / 2) →
            δ₀ * Real.exp (26 / (25 * γ ^ 2)) ≤ γ ^ 4 * ℓ / 1000 →
            IsMarginLeafFamily (bendSqrtFamily δ₀ α γ ℓ) 0 u₂ γ (γ ^ 2 / 13)
                (α * γ ^ 4 * ℓ ^ 2 / 70) (2 * α) (2 / γ) (C / (γ ^ 8 * ℓ ^ 4)) ∧
            -- the cylinders, from the axis to the height `ℓ`
            (∀ u ∈ Icc 0 u₂, ∀ R ∈ Icc 0 ℓ,
              bendSqrtFamily δ₀ α γ ℓ u R = Real.exp (1 / 100) * (δ₀ * Real.exp (-α * u))) ∧
            -- far out, the standard leaves, with the label `ℓ̂ u ^ 2`
            ∀ u ∈ Icc 0 u₂, ∀ R, 0 ≤ R →
              (γ ≤ bendSqrtFamily δ₀ α γ ℓ u R ∨ 1 + γ ≤ R) →
              64 * bendSqrtFamily δ₀ α γ ℓ u R ^ 2 - R ^ 2 =
                -sqrtBendLabel α γ ℓ u ^ 2
      ```

      The constants are those of `exists_sqrtBendFamily_margin`, and
      the clauses come from the same places past the cylinder: the
      speed `α` on the cylinders (`∂ρ/∂u = -α * x₁ * λ u`), `Icc (α *
      γ ^ 2) α` on the rest of `bendFamily`, the speeds of #12495 past
      the line, the least `α * γ ^ 4 * ℓ ^ 2 / 70` at `r = γ` (it uses
      `ℓ̂ u ≥ 99 * ℓ / 100` only); slopes `0` on the cylinder, then
      `3 / d = 6 / D ≤ 2 / γ`; `ρ * ρ' = 0` on the cylinder and, past
      it, `R > ℓ ≥ 1` with `ρ ≤ γ` and `ρ' ≤ 2 / γ`; the second
      derivatives of `bendFamily` from the first building issue of
      #12551 and those of the join and of `B` from #12495, with
      `∂²ρ/∂u² = α ^ 2 * ρ` and the other two `0` on the cylinder; the
      margin `D ^ 2 / 200 ≥ γ ^ 2 / 13` of #12494 and #12495, and `1 / 2`
      on the cylinder. No clause uses `axisFamily`, and none uses the
      hypotheses of #12413 beyond `2 * α * γ ^ 2 * u₂ ≤ log (8 / 7)`,
      which bounds `q u`.
    - *The level function.* `IsMarginLeafFamily.exists_shapeLevel` with
      `u₁ = 0`, `T u s = (x₁ * λ u) ^ 2` and `σ = ℓ ^ 2`: `hT` as `T`
      is smooth and constant in `s`, `hρT` by the cylinders for
      `R < ℓ`, `hTc` and `hT₀` as `T' = 0`, `0 < T` and
      `∂T/∂u = -2 * α * T < 0`. It gives `ρ ^ 2 * Hₜ` in
      `Icc (1 / (4 * α)) (35 / (α * γ ^ 4 * ℓ ^ 2))` up to `r = γ`, as
      for `sqrtBendFamily`; on the cylinders exactly `1 / (2 * α)`.
    - *The leaf `1` and the clauses at the level `-1`.* `ℓ̂` is
      increasing, with values from `ℓ * (1 - η)` at `u = 0` to
      `ℓ * (1 - η * q u₂)`, so the standard labels of `S` fill an
      interval of length at most `2 * η * ℓ ^ 2 * (1 - q u₂)`, of order
      `γ ^ 4`. It contains `1` in its interior when
      `ℓ * (1 - η) < 1 < ℓ * (1 - η * q u₂)`, which forces
      `ℓ ∈ Ioo 1 (1 / (1 - η))`, inside `Icc 1 (1 + γ / 2)`; and it
      contains the `u₃` of step 6 when `u₃ < ℓ ^ 2 * (1 - η * q u₂) ^ 2`.
      Let `u*` be the label with `ℓ̂ u* = 1`. Its leaf is the cylinder
      `r = x₁ * λ u*` over `R ∈ Icc 0 ℓ ⊇ Icc 0 1` (second conjunct), so
      the `δ` of `exists_modelSurround_margin` is `x₁ * λ u*`, which
      fixes `δ₀` in terms of `δ`, `α` and `u*`: #12568 makes this
      choice. The clauses at `-1` then come from it as in step 5: the
      cylinder `{p | t p = δ ^ 2 ∧ s p ≤ 1}` on the level, `Ψ < -1`
      below it by `0 < Hₜ`, and
      `-1` a regular value by `fderiv_comp_shape_ne_zero`, as
      `u* ∈ Ioo 0 u₂`.
    - *What the chain takes from `S`.* Exits near `1`, spread over less
      than `2 * γ`, so no point of the criterion of *A margin of `Ψ` by
      itself where `P` is small (#12592)*: item 5 of *What the margin
      needs on these leaves (#12586)* holds through the level lemma,
      with the ratio `140 * (1 + 2 / γ) ^ 2 / (γ ^ 4 * ℓ ^ 2)` between
      the ends of the interval of `P`, a power of `1 / γ` as `ℓ ≥ 1`.
  - *`N`, the outer end.* The leaves through the axis points of radius
    from `r_b` down, whose standard leaves exit below `2 * γ`.
    - *Why not the joins of `CylinderLeaves/NearAxis.lean`.* The leaves
      of `exists_leavesNearAxis` are `smoothedMin w (√(R ^ 2 - u) / 8) (c u)`
      with `u ≤ 0`: standard near the axis and cut off by their cylinder
      further out, the shape of the bottom leaves of
      `exists_shapeFoliation_cylinder`. A leaf of `N` with `u > 0` has
      no point on the axis on its standard leaf, which starts at
      `R = √u`; it starts on its cylinder and ends on the standard leaf,
      so it is the larger of the two, not the smaller. Over `R` that
      corner, where `ρ''` is large and positive, is the side on which
      `isShapeLevelMarginAt_shapeGraphOverR_iff` bounds `ρ''` from
      above, so a `smoothedMax` of the two radii needs a width condition
      with the constant of `exists_forall_iteratedDeriv_two_smoothedAbs_le`,
      which is not explicit: the slope of the standard leaf there is at
      least `1 / 8`, so the width must be at least a fixed multiple of
      that constant times the radius, while it must stay below the
      radius. `N` is therefore not built from those joins nor from
      `pos_and_deriv_smoothedMin_sqrt_sub_div_eight_sq`, against the
      suggestion of the approving review of #12580, but over `s`, where
      the cylinder `t = c ^ 2` and the standard leaf `t = (s - u) / 64`
      are both lines and the ramp of
      `Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le` joins them with
      an explicit second derivative.
    - *The family.* Let `F y = y - TauCeti.concaveTruncation 0 1 y`, the
      ramp with `(a, b, s) = (0, 1, 1)`: smooth, `0` on `Iic 0`, `F'`
      monotone with values in `Icc 0 1`, `F' = 1` on `Ici 1`,
      `0 ≤ F'' ≤ 2`, and `F y = y - κ` on `Ici 1` with
      `κ = TauCeti.concaveTruncation 0 1 1 ∈ Icc 0 1`. For `0 < A`, in a
      new file `Surround/RampFamily.lean`:
      `rampLeafSq A u s = A - u / 128 + A * F ((s - p u) / (64 * A))` with
      `p u = 64 * A * (1 - κ) + u / 2`, and
      `rampFamily A u R = √(rampLeafSq A u (R ^ 2))`, with
      `rampLeafSq_def` and `rampFamily_def`. The leaf `u` is the
      cylinder `t = A - u / 128` for `s ≤ p u`, the ramp on
      `Icc (p u) (p u + 64 * A)`, and the standard leaf
      `t = (s - u) / 64` for `s ≥ p u + 64 * A`, exactly, with no
      relabelling. The width of the join is `64 * A` in `s`. Write
      `T = rampLeafSq A` and `ρ = rampFamily A`.
    - *The hypotheses.* `γ ∈ Ioc 0 (1 / 100)`, `0 < A`,
      `256 * A ≤ -u₁`, `-u₁ ≤ 16 * γ ^ 2`, `u₁ < u₂` and `u₂ ≤ 64 * A`.
      So `u₁ = -64 * r_b ^ 2` with `r_b ≤ γ / 2` and `A ≤ r_b ^ 2 / 4`,
      and `u₂ ≤ 64 * A ≤ 4 * γ ^ 2`; with `u_c ≤ 4 * γ ^ 2` (the join
      `N`–`M`, #12796) the `C` of #12566 is `2`: the standard leaves of `N`
      exit `H γ` at `R_e ≤ √(68) * γ` in the scale of `64 * t - s`.
    - *What the formula gives.* `T u s ≥ A - u / 128 ≥ A / 2 > 0`, and
      `T u s ≥ (s - u) / 64` for every `u`, as `F y ≥ y - κ`.
      `∂T/∂s = F' / 64 ∈ Icc 0 (1 / 64)` and
      `∂²T/∂s² = F'' / (4096 * A) ∈ Icc 0 (1 / (2048 * A))`, nonzero only
      for `s ≤ p u + 64 * A ≤ 160 * A`, so
      `∂T/∂s + 2 * s * max (∂²T/∂s²) 0 ≤ 1 / 64 + 5 / 32 < 1 / 3`. In
      the label, `∂T/∂u = -(1 + F') / 128 ∈ Icc (-1 / 64) (-1 / 128)`,
      `∂²T/∂u² = F'' / (16384 * A) ∈ Icc 0 (1 / (8192 * A))` and
      `|∂²T/∂u∂s| ≤ 1 / (4096 * A)`. The leaf `u` is standard on the
      whole leaf when `p u + 64 * A ≤ 0`, so for every `u ≤ -256 * A`,
      among them `u₁`; it is standard wherever `s ≥ 128 * A + u / 2`;
      and below that `t < 2 * A - u₁ / 128 ≤ γ ^ 2 / 4`. So every point
      of a leaf with `r ≥ γ / 2` or `R ^ 2 ≥ 160 * A` is on its standard
      leaf, which covers `{p | γ ^ 2 ≤ t p ∨ (1 + γ) ^ 2 ≤ s p}` as
      `160 * A ≤ 10 * γ ^ 2`.
    - *The statement.*

      ```
      theorem isMarginLeafFamily_rampFamily {A γ u₁ u₂ : ℝ} (hγ : γ ∈ Ioc 0 (1 / 100))
          (hA : 0 < A) (hu₁ : 256 * A ≤ -u₁) (hu₁γ : -u₁ ≤ 16 * γ ^ 2) (hu : u₁ < u₂)
          (hu₂ : u₂ ≤ 64 * A) :
          IsMarginLeafFamily (rampFamily A) u₁ u₂ γ (1 / 3) (1 / (256 * γ ^ 2))
            (1 / (64 * A)) 1 (64 * γ ^ 4 / A ^ 2)
      ```

      beside `rampFamily_eq_sqrt_of_le`: `128 * A + u / 2 ≤ R ^ 2` gives
      `rampFamily A u R = √(R ^ 2 - u) / 8`; `rampFamily_eq_of_le_div_two`:
      `R ^ 2 ≤ u / 2` gives `rampFamily A u R = √(A - u / 128)`; and
      `isShapeLevelMarginAt_rampLeafSq`, the margin `1 / 3` of the graph
      of `T u` at every `s ≥ 0`, the axis included, for every
      `u < 128 * A`.
    - *Where each clause comes from.* Smoothness: `T` is smooth on
      `ℝ × ℝ` and positive where `s ≥ 0`. The relative speed is
      `h = -∂T/∂u / (2 * T) ∈ Icc (1 / (256 * T)) (1 / (128 * T))`, so
      `0 < h`, `h ≥ 1 / (256 * γ ^ 2)` where `ρ ≤ γ`, and
      `h ≤ 1 / (64 * A)` as `T ≥ A / 2`: on every leaf
      `t * Hₜ = 1 / (2 * h) ∈ Icc (64 * t) (128 * t)`, that is
      `Hₜ ∈ Icc 64 128`. The slope `ρ' = R * T' / ρ ≥ 0`; it is at most
      `R / (64 * ρ)`, below `1 / 3` both on the ramp
      (`R ^ 2 ≤ 160 * A ≤ 320 * ρ ^ 2`) and on the standard part
      (`R ^ 2 = 64 * ρ ^ 2 + u ≤ 192 * ρ ^ 2`), so `G = 1`, and
      `ρ * ρ' = R * T' ≤ R / 64`. The second derivatives, from
      `ρ ^ 2 = T u (R ^ 2)`: `ρ * ρ'' = T' + 2 * s * T'' - ρ' ^ 2`, in
      `Icc (-1 / 9) (1 / 3)`;
      `ρ_uu = T_uu / (2 * ρ) - T_u ^ 2 / (4 * ρ ^ 3)`, at most
      `24 * γ ^ 4 / A ^ 2` times `a₀ ^ 2 * ρ` as `ρ ^ 2 ≥ A / 2`, so
      times `h ^ 2 * ρ` as `h ≥ a₀`; and
      `ρ_uR = R * T_us / ρ - T_u * ρ' / (2 * ρ ^ 2)`, at most `1 / (100 * A)`,
      which is at most `B * a₀ = γ ^ 2 / (4 * A ^ 2)` as `A ≤ γ ^ 2 / 16`,
      so at most `B * h`.
      The margin: `isShapeLevelMarginAt_iff_of_graph` with
      `T' ≤ 1 / 64` and `2 * s * T'' ≤ 5 / 32` gives `1 / 3`, as
      `2 / 3 * (t + s * T' ^ 2) ≤ t * (1 - T' - 2 * s * T'') + 2 * s * T' ^ 2`,
      and `isShapeLevelMarginAt_shapeGraphOverR_iff`, its form over
      `R`, moves it to `shapeGraphOverR (ρ u)`. The building issue may
      sharpen these absolute constants; their form, powers of `γ` over
      powers of `A`, is what the chain uses.
    - *The level function.* `IsMarginLeafFamily.exists_shapeLevel` with
      `T = rampLeafSq A` and `σ = A`: `hρT` holds by definition at every
      `R`, `hTc` and `hT₀` by the bounds above (`0 < T`, `0 ≤ T'`,
      `∂T/∂u ≤ -1 / 128`). The level function of
      `N` is then an explicit function with `Hₜ ∈ Icc 64 128`, equal to
      `64 * t - s` on the standard parts.
    - *What the chain takes from `N`.* Its slopes stay below `1 / 3`, so
      it has no point of slope one and none of the criterion of #12592.
      The ratio of the ends of the interval of `P` is
      `4 * (1 / (64 * A)) / (1 / (256 * γ ^ 2)) = 16 * γ ^ 2 / A`, and
      the second derivatives of `H` are at most
      `768 * γ ^ 4 / A ^ 2 * Hₜ`: powers of `1 / γ` once `A` is a power
      of `γ`, which is the condition of item 5 of #12586 on the radii
      of the cylinders (`r ≥ √(A / 2)`), for #12568 to keep when it
      fixes `r_b` and `A`. Its leaves are standard above
      `t = 2 * A - u₁ / 128`, which #12568 keeps below `t₁`. The join
      `N`–`M` (#12588) takes the leaves of `N` near `u₂`, cylinders of
      radius about `√(A / 2)` turned onto standard leaves of positive
      label, and the parameters `A`, `u₁`, `u₂` with the conditions
      above.
  - *Sources.* The book (`CieliebakEliashberg2012`, §4.7) builds the
    leaves of the model handle in the proofs of Propositions 4.33 and
    4.34 from the shapes of Proposition 4.30 and Lemmas 4.31 and 4.32;
    Proposition 4.30 gives the margin of a level from its shape, and
    Lemma 4.31 the Struwe piece of `bendLeaf` that `S` reuses. The
    predicate, the level lemma for every family, the family `S` of the
    leaf `1` with `ℓ` above `1`, and the ramp family `N` are this
    design's.
  - *Building issues*, in order, after those of #12551, each with its
    blockers:
    - `IsMarginLeafFamily`, `IsMarginLeafFamily.mono` and
      `IsMarginLeafFamily.exists_shapeLevel`
      (`Surround/MarginLeafFamily.lean`), about 300 lines, blocked by
      the fourth building issue of #12413
      (`fderiv_fderiv_apply_eq_of_overR`,
      `add_mul_abs_fderiv_fderiv_le_of_overR`) and by the building
      issues of `sq_mul_fderiv_apply_zero_one_eq_of_overR`,
      `sqrt_mul_abs_div_add_sqrt_eq_mul_one_add_abs_deriv`,
      `isShapeLevelMarginAt_iff_of_curve`,
      `isShapeLevelMarginAt_of_graph` and
      `IsShapeLevelMarginAt.isConvexShapeOverRAt`. It takes the place
      of the building issue of `exists_sqrtBendFamily_shapeLevel`, and
      the building issue of `exists_sqrtBendFamily_margin` (#12551) is
      blocked by it. It builds the predicate with the second
      derivatives in the scale of the speed at the point, as above, and
      the issues of `N` and `S` below prove them in that form.
    - `rampLeafSq`, `rampFamily`, their API and
      `isMarginLeafFamily_rampFamily` (`Surround/RampFamily.lean`,
      importing `Surround/MarginLeafFamily.lean` and the file of
      `Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le`), about 350
      lines, blocked by the first and by the building issues of
      `isShapeLevelMarginAt_iff_of_graph` and
      `isShapeLevelMarginAt_shapeGraphOverR_iff`.
    - `bendSqrtFamily` and `exists_bendSqrtFamily_margin`
      (`Surround/SqrtBendFamily.lean` and
      `Surround/SqrtBendMargin.lean`), the bounds of `S` with
      `ℓ ∈ Icc 1 (1 + γ / 2)` redone as above, about 250 lines, blocked
      by the first, by the building issue of
      `exists_sqrtBendFamily_margin` (#12551), whose bounds on the join
      and on `B` it reuses, and by the `bendFamily` building issue of
      #12494.

  *The profile that `M` dilates (#12719).* One explicit family of
  leaves `P v y`, over `y > 0`, whose dilations
  `M u R = √(λ u) * P (v u) (R / √(λ u))` are the leaves of `M`
  (#12672). Its turns leave their cylinders gradually: below the Struwe
  piece, `log P` is built from its `y`-derivative, which rises from `0`
  like the reciprocal of a linear function. So `∂²(log P)/∂y²` is
  bounded by an absolute constant where `y * ∂(log P)/∂y` is small, and
  by `(∂(log P)/∂y) ^ 2` elsewhere, up to a term of the label that
  is supported in `Icc (3 / 5) (7 / 10)`. The Struwe piece, the line,
  the join of #12495 and the standard leaf are one fixed leaf of
  `bendSqrtFamily`, taken over as they are.
  - *Why this shape.* For a family of dilations, the second
    `u`-derivative of `M` contains `y ^ 2 * ∂²P/∂y²` times
    `(λ' / (2 * λ)) ^ 2`, and the speed `h` of `M` is only of order
    `λ' / λ` where `y * ∂(log P)/∂y` is of order one. So
    `abs_deriv_deriv_label_le` with `B` a power of `1 / γ` asks for
    `|∂²(log P)/∂y²|` at most a power of `1 / γ` there. Where
    `y * ∂(log P)/∂y` is large it asks for
    `|P * ∂²P/∂y²| ≤ B' * (∂P/∂y) ^ 2`. Write `ω = ∂(log P)/∂y`. In terms
    of `g = 1 / ω` this is `|g'| ≤ B' - 1`. The lead-in takes `g' = -1`, so
    `B' = 2`. Every margin-respecting leaf satisfies the second
    condition from above once `∂P/∂y ≥ 1 / 3`, since then
    `P * ∂²P/∂y² ≤ 1 + (∂P/∂y) ^ 2` (the third inequality of
    `isShapeLevelMarginAt_shapeGraphOverR_iff`) is at
    most `10 * (∂P/∂y) ^ 2`; from below it is a bound on the concave
    parts, which (D3) below checks. So only the part of the turn below
    slope `1 / 3` has to be redesigned. On `bendLeaf` that part is the
    cylinder, the turn `Q` of #12412 and the start of the Struwe piece,
    all at the scale `δ` in `R`. Here it is replaced by the lead-in
    below, of length of order one in `y`. The lead-in meets the Struwe
    piece at its point of slope `1 / 3`.
  - *The data.* Fix `δ₀`, `α`, `γ`, `ℓ` meeting the hypotheses of
    `exists_bendSqrtFamily_margin`, and write `S y = bendSqrtFamily δ₀
    α γ ℓ 0 y`, its leaf of label `0`. With `λ 0 = δ₀` and `q 0 = 1`,
    `S` is `bendLeaf δ ℓ d` up to the join of #12495, with
    `δ = x₁ * δ₀ / κ₀`. Over `R ≥ 1 + γ`, and wherever `S ≥ γ`, `S` is
    the standard leaf `√(y ^ 2 - ℓ̂₀ ^ 2) / 8`, where
    `ℓ̂₀ = sqrtBendLabel α γ ℓ 0`. With `d = D / 2` and
    `K = exp (4 / d ^ 2)` as in #12494, let
    `y_x = struweShape δ K (ℓ + d * K * δ) (exp (1 / 9) * δ)`, the `R` at
    which the Struwe piece of `S` has radius `exp (1 / 9) * δ` and slope
    `√(log (exp (1 / 9))) = 1 / 3`, and `y_h = y_x - 4 * δ`. Let `F` be
    the ramp of the item of `N`,
    `F y = y - TauCeti.concaveTruncation 0 1 y`, with its
    properties as there: `F = 0` on `Iic 0`, `F' ∈ Icc 0 1` monotone,
    `F' = 1` on `Ici 1`, `0 ≤ F'' ≤ 2`, and `F y = y - κ` on `Ici 1`
    with `κ ∈ Icc 0 1`.
  - *The formula.* In a new file `Surround/GradualProfile.lean`,
    importing `Surround/SqrtBendFamily.lean` and the file of `F`:
    - `gradualLogSlope δ y_h y = F' (8 * y - 1) / (2 * δ + δ * F ((y_h - y) / δ))`,
      the log-slope `ω` of the lead-in. It is `0` for `y ≤ 1 / 8`. For
      `y ≥ 1 / 4` it is `1 / g` with
      `g = 2 * δ + δ * F ((y_h - y) / δ)`, so `|g'| ≤ 1`. That `g` is
      `y_h - y + (2 - κ) * δ` for `y ≤ y_h - δ`, and `2 * δ` for
      `y ≥ y_h`.
    - `gradualLead δ y_h y_x v y = exp (1 / 9) * δ *
      exp (-(∫ z in y..y_x, gradualLogSlope δ y_h z) - v * (1 - F' (10 * y - 6)))`,
      the lead-in. At `v = 0` it passes through `(y_x, exp (1 / 9) * δ)`,
      the point of slope `1 / 3` of the Struwe piece of `S`. The label
      `v` lowers it by the factor `exp (-v)` below `y = 3 / 5`. It
      leaves it unchanged from `y = 7 / 10` on.
    - `gradualProfile δ₀ α γ ℓ v y = smoothedMin (δ / 100) (gradualLead δ y_h y_x v y) (S y)`,
      with `δ`, `y_h` and `y_x` written out in `δ₀`, `γ`, `ℓ`, and
      `gradualProfile_def`. The parameter `v` ranges over `Icc 0 v₁`,
      for a bound `v₁ ≥ 0` with `v₁ * δ ≤ 1`, and #12672 takes
      `v₁ = log (u_m / u_c)`. The bound is needed: on
      `Icc (3 / 5) (7 / 10)` the label adds `10 * v * F'' (10 * y - 6)`
      to `∂(log L)/∂y`, and the factor `exp (-v * (1 - F'))` does not
      keep `v * F'' * exp (-v * (1 - F'))` bounded uniformly in `v` as
      `y → 7 / 10`; without it the slope of `L` there has no bound
      uniform in `v`.
    Each formula is smooth in `(v, y)` on `ℝ × Ioi 0`. `gradualLogSlope`
    is smooth on `ℝ`, as `g ≥ 2 * δ`. The integral is smooth in its
    lower end, `S` is smooth by `exists_bendSqrtFamily_margin`, and
    `smoothedMin` of positive width is smooth (`smoothedMin_def`).
  - *The pieces of each leaf*, with `P = gradualProfile δ₀ α γ ℓ v` and
    `L = gradualLead δ y_h y_x v`:
    1. The cylinder `P = L = exp (-v) * r₀` on `Icc 0 (1 / 8)`, with
       `r₀ = gradualLead δ y_h y_x 0 0`. Here `y_h ≥ 9 / 10`, as
       `y_x > ℓ ≥ 1`, and `y_h ≤ ℓ + γ / 2 ≤ 1 + γ`, as
       `y_x ≤ ℓ + 2 * d * K * δ`. Over `Icc (7 / 10) (y_h - δ)`, `ω`
       integrates to at least `log (1 / (15 * δ))`, and over
       `Icc y_h y_x` to `2`. So `L ≤ 15 * exp (-17 / 9) * δ ^ 2 ≤ 3 * δ ^ 2`
       on `Iic (7 / 10)`. In the same way,
       `r₀ ∈ Icc (δ ^ 2 / 6) (δ ^ 2)`.
       `S ≥ κ₀ * δ` everywhere, so `P = L` on `Iic (7 / 10)`
       (`smoothedMin_eventuallyEq_left_of_continuousAt`).
    2. The gradual lead-in on `Icc (1 / 8) (y_x - δ / 4)`, where
       `P = L`. On `Icc (1 / 8) (1 / 4)`, `|ω'| ≤ 50` by
       `0 ≤ F'' ≤ 2` and `g ≥ 2 / 5` (`y_h ≥ 9 / 10`). On
       `Icc (1 / 4) y_h`, `ω' = -g' / g ^ 2 ∈ Icc 0 (ω ^ 2)`, and
       `L ≤ L y_h = exp (-17 / 9) * δ`, so `ω * L` is at most
       `1 / 12`. This is the slope of `L` on `Icc (7 / 10) y_h`. On
       `Icc (1 / 4) (7 / 10)` the slope also carries the label term,
       and is `L * (ω + 10 * v * F'' (10 * y - 6)) ≤
       3 * δ ^ 2 * (5 + 20 * v) ≤ 1 / 12`, by `L ≤ 3 * δ ^ 2`, `ω ≤ 5`
       (`g ≥ y_h - 7 / 10 ≥ 1 / 5`), `F'' ≤ 2` and `v * δ ≤ 1`. On
       `Ici y_h`, `ω = 1 / (2 * δ)` and `ω' = 0`. With the label term,
       `∂(log L)/∂y = ω + 10 * v * F'' (10 * y - 6) ≥ ω` and
       `∂²(log L)/∂y² = ω' + 100 * v * F''' (10 * y - 6)`. `F'''` is
       bounded on `Icc 0 1` by compactness, by an absolute `C_F`, and
       vanishes off it.
    3. The crossing, on `Icc (y_x - δ / 4) (y_x + δ / 4)`. There
       `∂(log L)/∂y = 1 / (2 * δ)`. The log-slope of the Struwe piece is
       `√(log (r / δ)) / r ≤ 1 / (√2 * exp (1 / 2) * δ) < 1 / (2 * δ)` at
       every radius `r ≥ δ`. So `log L - log S` increases wherever `S` is
       on its Struwe piece, at a rate at least `1 / (15 * δ)`, and at
       least `1 / (10 * δ)` on this interval. It keeps increasing past
       the Struwe piece, where `S` grows more slowly. So the two radii
       differ by more than `δ / 100` outside this interval, with
       `L < S` before it and `L > S` after it. Before the Struwe piece
       proper, which starts at `R = H + δ / 8`, `L ≤ 6 * δ / 7 < κ₀ * δ`,
       as `y_x - H ≥ 2 * δ / 3`. Inside the interval,
       `L ∈ Icc (δ * exp (-1 / 72)) (4 * δ / 3)`, its slope is
       `L / (2 * δ) ≤ 2 / 3`, and the slope of `S` lies in
       `Icc (1 / 6) (1 / 2)`.
    4. `S` itself, from `y_x + δ / 4` on: the rest of the Struwe piece,
       the line, the join of #12495 and the standard leaf.
  - *The bounds on each leaf*, in the form that `IsMarginLeafFamily`
    takes them, on all `y > 0`, for every `v ∈ Icc 0 v₁`:
    - *Margin* `ε = γ ^ 2 / 13`. On 1, `1 / 2` (`ρ' = ρ'' = 0`). On 2,
      `1 / 30` by `isShapeLevelMarginAt_shapeGraphOverR_iff`, with
      `ρ' = ρ * ∂(log L)/∂y` and
      `ρ * ρ'' = ρ ^ 2 * (∂²(log L)/∂y² + (∂(log L)/∂y) ^ 2)`. In the
      exponential stretch `ρ * ρ'' = ρ' ^ 2` and `ρ' ≤ 2 / 3`, so the
      second inequality has room `1 - 2 * (2 / 3) ^ 2 - ρ * ρ' ^ 3 / R ≥
      (1 / 15) * (1 + (2 / 3) ^ 2)`, as `ρ * ρ' ^ 3 / R ≤ δ`. Before
      it, `ρ' ≤ 1 / 12` (with the label term on `Iic (7 / 10)`, by
      piece 2 above) and `ρ * ρ'' ≤ 2 * ρ' ^ 2`, except on
      `Iic (7 / 10)`. There `ρ ≤ 3 * δ ^ 2`, `∂(log L)/∂y ≤ 5 + 20 * v`
      and `|∂²(log L)/∂y²| ≤ 50 + 100 * C_F * v`, so
      `ρ * |ρ''| ≤ 9 * δ ^ 4 * ((5 + 20 * v) ^ 2 + 50 + 100 * C_F * v)`,
      which `v * δ ≤ 1` makes at most an absolute constant times
      `δ ^ 2`. On 3,
      `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin`, with width
      `δ / 100 ≤ min L S`, slopes at most `2 / 3`, and the margins
      `1 / 30` of `L` and `γ ^ 2 / 13` of `S`. On 4, `S`'s own.
    - *Slopes* `0 ≤ ∂P/∂y ≤ 2 / γ`: at most `2 / 3` on 1–3, with the
      label term on `Iic (7 / 10)` as in piece 2
      (`deriv_smoothedMin_weighted` on 3), and `S`'s bound on 4. And
      `P * ∂P/∂y ≤ (2 / γ) ^ 2 * y`, as `P * ∂P/∂y ≤ δ` on 1–3: on
      `Iic (7 / 10)` it is at most `9 * δ ^ 4 * (5 + 20 * v)`, which
      `v * δ ≤ 1` keeps below `δ`. There
      `y ≥ 1 / 8` wherever `∂P/∂y ≠ 0`, and `S`'s clause on 4.
    - *Second derivative* `P * |∂²P/∂y²| ≤ C / (γ ^ 8 * ℓ ^ 4)`, with
      the `C` of `exists_bendSqrtFamily_margin` enlarged by an absolute
      constant. On 2 it is at most `1 + C₂ * δ ^ 4 * (1 + v) ^ 2`, for
      an absolute `C₂`: `P * |∂²P/∂y²| = L ^ 2 * |p_yy + p_y ^ 2|`, and
      on `Iic (7 / 10)` both `p_y ^ 2`, with its part
      `(10 * v * F'') ^ 2`, and `p_yy`, with its part
      `100 * v * F'''`, are at most an absolute constant times
      `(1 + v) ^ 2`, while `L ^ 2 ≤ 9 * δ ^ 4`. As
      `δ ^ 4 * (1 + v) ^ 2 ≤ δ ^ 2 * (δ + 1) ^ 2` by `v * δ ≤ 1`, this
      is bounded by an absolute constant.
      On 3, `iteratedDeriv_two_smoothedMin_weighted` bounds `|ρ''|` by
      an absolute constant times `|L''| + |S''| + 100 * (L' - S') ^ 2 / δ`,
      with `ρ ≤ 4 * δ / 3`. On 4 it is `S`'s bound.
    - *Where the bounds are asked.* The predicate asks `ρ' ≤ G` and
      `ρ * ρ' ≤ G ^ 2 * R` only where `ρ ≤ r₁ = γ` (approving review of
      #12616). Under the dilation, `M ≤ γ` means `P ≤ γ / √λ`. Pieces 1–3
      lie below `4 * δ / 3`, so they are inside that range. On 4 the
      slope bound `2 / γ` holds on all of `S`, so nothing more is
      needed.
  - *The bounds for the dilation*, which #12672 needs on top of the
    predicate. Write `p = log P`, `p_y = ∂p/∂y`, `p_yy = ∂²p/∂y²`.
    - (D1) On 1 and 2: `0 ≤ p_y` and
      `|p_yy| ≤ p_y ^ 2 + 50 + 100 * C_F * v`, where the last term
      vanishes on `Iic (3 / 5)`. By (D2), `y * p_y ≤ 2` only for
      `y < 3 / 5`, and there `y ^ 2 * |p_yy| ≤ 4 + 50 * y ^ 2 ≤ 22`.
    - (D2) On 2 from `y = 3 / 5` on, and on 3 and 4 off the standard
      leaf: `y * p_y ≥ 7 / 5`. On 2, `g ≤ y_h - y + 2 * δ`, so
      `y * ω ≥ (3 / 5) / (y_h - 3 / 5 + 2 * δ) ≥ 7 / 5` for `y ≤ y_h - δ`,
      using `y_h ≤ 1 + γ`. Beyond that, `g ≤ 3 * δ`. On 3 and 4 off the
      standard leaf, `y ≥ 9 / 10`, `∂P/∂y ≥ 1 / 8` and `P < γ`, so
      `y * p_y ≥ 9 / (80 * γ)`.
    - (D3) On 3 and 4: `|P * ∂²P/∂y²| ≤ B₁ * (∂P/∂y) ^ 2`, with
      `B₁ = 64 * C / (γ ^ 8 * ℓ ^ 4)`, as `∂P/∂y ≥ 1 / 8` there. The
      rest of the Struwe piece has slope at least `1 / 3`, the line
      `1 / d`, and the standard leaf `R / (64 * ρ) ≥ 1 / 8`. On the join
      of #12495, `smoothedMin w₀ (A u R) (B u R)`, the slope lies between
      those of the line and of `B`, which is at least `1 / 8` as
      `ψ' ≤ 8` there, by `deriv_smoothedMin_weighted`; and on 3 it is at least `1 / 6`.
  - *The motion in `v`.* `P` depends on `v` only on `Ioo 0 (7 / 10)`,
    where `P = L`. So, with
    `h_P = -∂(log P)/∂v = 1 - F' (10 * y - 6) ∈ Icc 0 1`, which is `1`
    on `Iic (3 / 5)` and `0` on `Ici (7 / 10)`:
    - `∂P/∂v = -h_P * P`, `∂²P/∂v² = h_P ^ 2 * P`, that is
      `∂²(log P)/∂v² = 0`;
    - `∂²P/∂v∂y = (10 * F'' (10 * y - 6) - h_P * p_y) * P`. Here
      `∂²(log P)/∂v∂y = 10 * F'' (10 * y - 6) ∈ Icc 0 20` is supported in
      `Icc (3 / 5) (7 / 10)`, where `p_y ≥ 2` by (D2). So
      `|∂²(log P)/∂v∂y| ≤ 10 * p_y`.
    For `M` this gives, with `y = R / √λ` and `λ' / λ = v' = 1 / u` as
    below, the speed
    `h = -∂(log M)/∂u = (h_P + (y * p_y - 1) / 2) / u`. It satisfies
    `(h_P + y * p_y) / (7 * u) ≤ h ≤ (h_P + y * p_y) / u`. Where
    `y ≤ 3 / 5`, `h_P = 1`. Elsewhere off the standard leaf, (D2) gives
    `(y * p_y - 1) / 2 ≥ y * p_y / 7`. On the standard leaf `M` is the
    standard leaf of label `u`, of speed `1 / (2 * (R ^ 2 - u))`. So the
    two terms of `h` never cancel. #12672 bounds `∂²M/∂u²` and
    `∂²M/∂u∂R` from `∂_u = (1 / u) * ∂_τ` in `τ = log u`. There every
    term is a product of `h_P`, `y * p_y`, `y ^ 2 * p_yy`,
    `y * ∂²(log P)/∂v∂y` and `y * h_P'`. Then (D1)–(D3) and the bounds
    above give `|h ^ 2 - ∂h/∂u|` within a power of `1 / γ` of `h ^ 2`
    (approving review of #12698): `y * |h_P'| ≤ 14 ≤ 10 * y * p_y` on
    `Icc (3 / 5) (7 / 10)`, by `F'' ≤ 2` and (D2), and `h_P` is constant
    elsewhere.
  - *The parameters*, for #12672 and #12568. Labels `u ∈ Icc u_c u_m`
    with `0 < u_c < u_m ≤ ℓ̂₀ ^ 2` and `log (u_m / u_c) * δ ≤ 1`,
    `λ u = u / ℓ̂₀ ^ 2 ∈ Ioc 0 1` and
    `v u = log (u / u_c) ∈ Icc 0 (log (u_m / u_c))`. The standard part
    of `P` has the one label `ℓ̂₀ ^ 2` for every `v`, so `M u` is standard
    of label `λ u * ℓ̂₀ ^ 2 = u`. The relabelling `u ↦ ℓ̂ u ^ 2` of the
    approving review of #12530 is the identity here: `λ` is linear in
    `u` with positive derivative.
    - *Standard where the chain needs it.* As `λ ≤ 1`, `M u R ≥ γ`
      gives `P ≥ γ / √λ ≥ γ`, and `R ≥ 1 + γ` gives `y ≥ 1 + γ`. So each
      leaf of `M` is standard on
      `{p | γ ^ 2 ≤ t p ∨ (1 + γ) ^ 2 ≤ s p}` by the third conjunct of
      `exists_bendSqrtFamily_margin`.
    - *Step 3 of the route of `exists_modelSurround`.* The axis radius
      of `M u` is `√λ * exp (-v) * r₀ ≤ u_c * δ ^ 2 / (ℓ̂₀ * √u) ≤
      2 * δ ^ 2`. The hypothesis
      `δ₀ * exp (26 / (25 * γ ^ 2)) ≤ γ ^ 4 * ℓ / 1000` makes this less
      than `γ * exp (-(2 * γ ^ 2 + u) / (8 * γ ^ 2))` for every
      `u ≤ 2`, which covers the labels of `M` (`u_m ≤ ℓ̂₀ ^ 2 ≤ 2`).
    - *The ends.* At `u_c` the leaf of `M` has its cylinder at a radius
      in `Icc (√u_c * δ ^ 2 / 9) (2 * δ ^ 2)`, its turn at
      `R` near `√u_c * y_x / ℓ̂₀`, and standard label `u_c`. At `u_m` it has
      its cylinder below `2 * δ ^ 2 * u_c / √u_m` and standard label
      `u_m`. Its Struwe piece, line and join are those of the leaf `0`
      of `S`, dilated by `√(u_m) / ℓ̂₀`. Two things are left to the
      joins of #12588. The cylinders of `N` near `u₂` have radius about
      `√(A / 2)`, a power of `γ`, while those of `M` are below
      `2 * δ ^ 2`. So the join `N`–`M` has to lower the cylinders across
      that range. And a leaf of the `S` of the chain whose label is
      above `u_m` has to lie below the leaf `u_m` of `M`. Its cylinder
      `x₁ * δ₀' * exp (-α' * u)` must therefore lie below the cylinder
      of `M`, so the `S` of the chain takes a smaller `δ₀'` than the
      `δ₀` of `P`, with the join `M`–`S` between them. `u_c` is only
      asked to lie in `Ioo 0 u_m`, and `u_m ≤ ℓ̂₀ ^ 2`; the chain takes
      `u_m < ℓ̂₀ ^ 2`, as *The labels across the join* in the item of
      the join `M`–`S` says. #12568 fixes `u_c` in terms of `γ`.
  - *The statement.* In the same file, `exists_gradualProfile_bounds`:
    an absolute `C ≥ 1` such that, under the hypotheses of
    `exists_bendSqrtFamily_margin`, for every `v₁ ≥ 0` with
    `v₁ * δ ≤ 1`, every `v ∈ Icc 0 v₁` and every `y > 0`, the
    margin `γ ^ 2 / 13` of `shapeGraphOverR (gradualProfile δ₀ α γ ℓ v)`
    at `(y ^ 2, P ^ 2)`, the slope bounds, the bound on
    `P * |∂²P/∂y²|`, (D1)–(D3), the formulas of the motion in `v`, the
    cylinder `P = exp (-v) * r₀` on `Icc 0 (1 / 8)` with
    `r₀ ∈ Icc (δ ^ 2 / 6) (δ ^ 2)`, and `P = S` on
    `Ici (y_x + δ / 4)`, written out in Lean by its building issue in the
    form of `exists_bendSqrtFamily_margin`. #12672 states `M` with
    `IsMarginLeafFamily` from it; this item defines no predicate.
  - *Sources.* `CieliebakEliashberg2012`, §4.7: the Struwe piece of
    Lemma 4.31 and the margins of Proposition 4.30, in the leaves of
    Propositions 4.33 and 4.34. The gradual lead-in, its crossing with
    the Struwe piece and the dilation of one profile are this design's.
  - *Building issues*, in order, after those of #12587:
    - `gradualLogSlope`, `gradualLead`, `gradualProfile` with their
      `_def` lemmas, their smoothness and the pieces 1–3 (where
      `P = L`, where `P = S`, the values of `L`), about 300 lines,
      blocked by the `bendSqrtFamily` building issue of #12587.
    - `exists_gradualProfile_bounds`, about 400 lines, blocked by the
      first, by the building issues of
      `isShapeLevelMarginAt_shapeGraphOverR_iff` and
      `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin`, and by the
      building issue of `exists_bendSqrtFamily_margin`.

  *The family `M` of the chain (#12672).* The dilations of the profile
  of the previous item, one per label, with the dilation factor and the
  profile's label both fixed by `u`. Write `ℓ̂₀ = sqrtBendLabel α γ ℓ 0`,
  `P = gradualProfile δ₀ α γ ℓ`, `λ u = u / ℓ̂₀ ^ 2` and
  `v u = log (u / u_c)`, as in *The parameters* there.
  - *The family.* In a new file `Surround/GradualFamily.lean`, importing
    `Surround/GradualProfile.lean` and `Surround/MarginLeafFamily.lean`:
    `gradualFamily δ₀ α γ ℓ u_c u R =
    √(u / ℓ̂₀ ^ 2) * gradualProfile δ₀ α γ ℓ (Real.log (u / u_c)) (R / √(u / ℓ̂₀ ^ 2))`,
    with `ℓ̂₀` written out and `gradualFamily_def`. Write `M` for it and
    `y = R / √(λ u)`. Only the labels `u > 0` are used, where `λ` and
    `v` are smooth with `λ' / λ = v' = 1 / u`.
  - *The hypotheses.* Those of `exists_bendSqrtFamily_margin`, which
    `exists_gradualProfile_bounds` takes, but for `u₂`: the profile uses
    only the leaf `0` of `S`, so the proof applies it with
    `u₂ = log (8 / 7) / (2 * α * γ ^ 2)`. On the labels:
    `0 < u_c`, `u_c < u_m`, `u_m ≤ ℓ̂₀ ^ 2` and
    `2 * δ₀ * log (u_m / u_c) ≤ 1`. The last is stated once, in `δ₀`:
    `δ ≤ 1.04 * δ₀` (as in the item of #12551) turns it into the condition
    `v₁ * δ ≤ 1` of the profile with `v₁ = log (u_m / u_c)`, and every
    `v u` lies in `Icc 0 v₁`. So `λ u ∈ Ioc 0 1`, and
    `ℓ̂₀ ∈ Icc (99 / 100) (1 + γ / 2)` (`ℓ̂ u ∈ Icc (99 * ℓ / 100) ℓ`,
    as the item of `S` uses).
    - *The ends.* `N` ends at a label `u₂ < u_c`, and the join `N`–`M`
      (#12796) takes the labels between (*The labels of the chain* in its
      item); `u_c ≤ 4 * γ ^ 2` is a hypothesis of that join. Once
      `u_c` is a power of `γ`, `log (u_m / u_c)` is at most a fixed
      multiple of `log (1 / γ)`. With
      the `S` of the chain built from the same `α`, `γ` and `ℓ` (only
      its `δ₀` is smaller, as *The ends* of the previous item says), its
      least standard label is `ℓ̂₀ ^ 2`, as `sqrtBendLabel` does not
      involve `δ₀`. So `M` may be taken up to that label, and the chain
      takes `u_m` below it, with the join `M`–`S` on
      `Icc u_m (sqrtBendLabel α γ ℓ w₁ ^ 2)` (*The labels across the join* in the next
      item).
  - *The statement.* In the same file:

    ```
    theorem exists_gradualFamily_margin :
        ∃ C ≥ 1, ∀ ⦃δ₀ α γ ℓ u_c u_m : ℝ⦄, 0 < δ₀ → 0 < α →
          γ ∈ Ioc 0 (1 / 100) → ℓ ∈ Icc 1 (1 + γ / 2) →
          δ₀ * Real.exp (26 / (25 * γ ^ 2)) ≤ γ ^ 4 * ℓ / 1000 →
          0 < u_c → u_c < u_m → u_m ≤ sqrtBendLabel α γ ℓ 0 ^ 2 →
          2 * δ₀ * Real.log (u_m / u_c) ≤ 1 →
          IsMarginLeafFamily (gradualFamily δ₀ α γ ℓ u_c) u_c u_m γ (γ ^ 2 / 13)
              (1 / (128 * (u_m + γ ^ 2))) (C / (δ₀ ^ 2 * u_c)) (2 / γ)
              (C * (1 + Real.log (u_m / u_c)) / γ ^ 9) ∧
          -- the cylinders near the axis, and their radii
          (∀ u ∈ Icc u_c u_m, ∀ R ∈ Icc 0 (√u / 16),
            gradualFamily δ₀ α γ ℓ u_c u R = √(u_c / u) * gradualFamily δ₀ α γ ℓ u_c u_c 0) ∧
          gradualFamily δ₀ α γ ℓ u_c u_c 0 ∈ Icc (√u_c * δ₀ ^ 2 / 12) (2 * √u_c * δ₀ ^ 2) ∧
          -- far out, the standard leaves, with the label `u` itself
          ∀ u ∈ Icc u_c u_m, ∀ R, 0 ≤ R →
            (γ ≤ gradualFamily δ₀ α γ ℓ u_c u R ∨ 1 + γ ≤ R) →
            64 * gradualFamily δ₀ α γ ℓ u_c u R ^ 2 - R ^ 2 = -u
    ```

    No `a` enters, as for `N` and `S` (approving review of #12580):
    the standard parts are levels of `64 * t - s`. `r₁ = γ`, as in the
    item of #12587, so the statement covers every point of the leaves
    of `M` in `H γ`, those above `√t₁` included (approving review of
    #12591); above `√t₁` item 3 of *The route past the points of slope
    one (#12632)* could also use `Ψ` by itself, but needs nothing more.
    The relabelling of the approving review of #12530 is not needed:
    the standard label of `M u` is `u` (*The parameters* of the
    previous item). No clause uses `axisFamily` or
    `exists_axisFamily_margin` (approving review of #12616).
  - *Where each clause comes from.* Write `k = u * h`, with
    `h = -∂(log M)/∂u` the speed. By *The motion in `v`* of the previous
    item, `k = h_P + (y * p_y - 1) / 2`, with `h_P` and `p_y` taken at
    `(v u, y)`. Off the standard part of `P`, `k ≥ (h_P + y * p_y) / 7`
    and `h_P + y * p_y ≥ 1` (`h_P = 1` on `Iic (3 / 5)`, and (D2)), so
    `k ≥ 1 / 7`, and `y * p_y ≤ 7 * k`. On the standard part of `P`,
    `M u` is the standard leaf `√(R ^ 2 - u) / 8` (first point below),
    where the lower bound on `k` fails far out (approving review of
    #12740) and is not used: there `h = 1 / (128 * M ^ 2)`, which is at
    least `1 / (128 * γ ^ 2)` wherever `M ≤ γ`, the only points where
    the predicate asks for it.
    - *Smoothness and signs.* `λ` and `v` are smooth on `Ioi 0` and
      `P` on `ℝ × Ioi 0`, so `contDiffOn`; `0 < M` and
      `∂M/∂R = ∂P/∂y ≥ 0` from those of `P`; `∂M/∂u = -h * M < 0`, as
      `k > 0` off the standard part and `h > 0` on it.
    - *Margin* `γ ^ 2 / 13`: that of `P` at `y > 0`, moved to `M` by
      `IsShapeLevelMarginAt.shapeGraphOverR_rescale` with the factor
      `√(λ u)`; it needs `P` of class `C²` at `y`, which it is.
    - *Speeds*, where `M ≤ γ`. From below: `h ≥ 1 / (7 * u_m)` off the
      standard part, `h ≥ 1 / (128 * γ ^ 2)` on it, so
      `a₀ = 1 / (128 * (u_m + γ ^ 2))`. From above:
      `h ≤ (h_P + y * p_y) / u_c` off the standard part, where
      `y < 1 + γ` and `p_y` is at most `1 / (2 * δ) + 20 * v₁` on the
      lead-in (piece 2 of the profile) and `(2 / γ) / (κ₀ * δ)` from
      the crossing on (`S ≥ κ₀ * δ`), so `y * p_y` is at most a fixed
      multiple of `1 / (γ * δ)` by `v₁ * δ ≤ 1`; and on the standard
      part `h = 1 / (128 * M ^ 2)` with
      `M = √(λ u) * S ≥ √u_c * κ₀ * δ₀ / ℓ̂₀`. Both are at most
      `C / (δ₀ ^ 2 * u_c)`, as `δ₀ ^ 2 ≤ γ * δ`. The true order off the
      standard part is `1 / (δ * u_c)` (approving review of #12740); the cruder `a₁` is
      enough, as only `a₀` enters the interval of `t * Hₜ` that the
      chain keeps, and neither enters `Λ` (item 3 of #12632).
    - *Slopes.* `∂M/∂R = ∂P/∂y ≤ 2 / γ`, and
      `M * ∂M/∂R = √(λ u) * P * ∂P/∂y ≤ √(λ u) * (2 / γ) ^ 2 * y =
      (2 / γ) ^ 2 * R`: the slope clauses of the profile. They hold on
      the whole leaf, so the predicate's restriction to `ρ ≤ r₁` costs
      nothing here (approving review of #12616).
    - *`ρ * |ρ''|`.* `M * ∂²M/∂R² = P * ∂²P/∂y²`, at most
      `C / (γ ^ 8 * ℓ ^ 4) ≤ B` as `ℓ ≥ 1`. This clause has no speed in
      it; it is bounded through the profile, whose `ρ * |ρ''|` does not
      depend on `v` past `y = 7 / 10` and is bounded uniformly for
      `v ≤ v₁` before (approving review of #12698).
    - *The second derivatives in `u`*, off the standard part. With
      `∂_u = (1 / u) * ∂_τ` in `τ = log u`, at fixed `R`:
      `∂_τ v = 1`, `∂_τ y = -y / 2`, and
      `∂²M/∂u² = (k ^ 2 + k - ∂_τ k) * M / u ^ 2`. Here
      `∂_τ k = -(y / 2) * h_P' + (y * ∂²(log P)/∂v∂y -
      (y * p_y + y ^ 2 * p_yy) / 2) / 2`, as `∂h_P/∂v = 0`. Each term is
      at most a fixed multiple of `(B₁ + 1 + v₁) * k ^ 2`, with the `B₁`
      of (D3): `y * |h_P'| ≤ 10 * y * p_y` and
      `y * |∂²(log P)/∂v∂y| ≤ 10 * y * p_y` (the motion in `v`);
      `y ^ 2 * |p_yy|` is at most `22` where `y * p_y ≤ 2`, at most
      `(y * p_y) ^ 2 + y ^ 2 * (50 + 100 * C_F * v₁)` elsewhere on
      pieces 1 and 2 (D1), with `y ≤ 2` there, and at most
      `(B₁ + 1) * (y * p_y) ^ 2` on 3 and 4 (D3); and
      `1 ≤ 49 * k ^ 2`, `y * p_y ≤ 7 * k`. So
      `|∂²M/∂u²| ≤ B * h ^ 2 * M`. The factor `v₁` comes from the term
      `100 * v * F'''` of `p_yy` on `Icc (3 / 5) (7 / 10)`, where
      `y * p_y` stays of order one; it is the logarithm that
      `B = C * (1 + log (u_m / u_c)) / γ ^ 9` carries. For the mixed
      derivative, `∂²M/∂u∂R = -(∂_R h) * M - h * ∂M/∂R` with
      `M * ∂_R k = (P / y) * (y * h_P' + (y * p_y + y ^ 2 * p_yy) / 2)`,
      as `∂_R y = y / R`. The bracket is bounded as above by a multiple
      of `(B₁ + 1 + v₁) * k ^ 2`. It vanishes on `Iic (1 / 8)`, and for
      `y ≥ 1 / 8`, `(P / y) * k ≤ P / y + ∂P/∂y ≤ 8 * γ + 2 / γ`, as
      `k ≤ h_P + y * p_y` and `P < γ` off the standard part. So
      `|∂²M/∂u∂R| ≤ B * h`, with the `1 / γ` that `B` carries beyond
      `B₁`. This is the condition of the approving review of #12698:
      `|h ^ 2 - ∂h/∂u| = |k ^ 2 + k - ∂_τ k| / u ^ 2` lies within the
      factor `B` of `h ^ 2`.
    - *The second derivatives in `u`*, on the standard part. Where
      `P` is standard, `M` is the standard leaf of label `u` on an open
      set of `(u, R)`, as `P = S` past `y_x + δ / 4` for every `v` and
      `S` is standard on an open set of `y`. There
      `∂²M/∂u² = -h ^ 2 * M` and `∂²M/∂u∂R = h * ∂M/∂R`, so the bounds
      hold with `max 1 (2 / γ) ≤ B` (*Why the scale of the speed at the
      point*, item of #12587).
    - *The cylinders.* `P v y = exp (-v) * r₀` for `y ≤ 1 / 8`
      (piece 1 of the profile), and `R ≤ √u / 16` gives
      `y ≤ 1 / 8` as `ℓ̂₀ ≤ 2`. So `M u R = u_c * r₀ / (ℓ̂₀ * √u)`, and
      `M u_c 0 = √u_c * r₀ / ℓ̂₀`; `r₀ ∈ Icc (δ ^ 2 / 6) (δ ^ 2)`,
      `δ₀ ≤ δ ≤ 1.04 * δ₀` and `ℓ̂₀ ∈ Icc (99 / 100) 2` give the interval.
    - *The standard part.* `M u R ≥ γ` gives `P ≥ γ / √(λ u) ≥ γ`, and
      `R ≥ 1 + γ` gives `y ≥ 1 + γ`. Either way `y` lies past piece 3,
      which stays below `4 * δ / 3` and before `y = 1 + γ`, so `P = S`
      there, the standard leaf of label `ℓ̂₀ ^ 2`, by the third conjunct of
      `exists_bendSqrtFamily_margin`, and
      `64 * M ^ 2 - R ^ 2 = λ u * (64 * P ^ 2 - y ^ 2) = -λ u * ℓ̂₀ ^ 2 = -u`.
      This covers `{p | γ ^ 2 ≤ t p ∨ (1 + γ) ^ 2 ≤ s p}`, as the
      hand-over of #12566 needs.
    - *Near the axis* (step 3 of the route of `exists_modelSurround`).
      The axis radius `M u 0 ≤ 2 * √u_c * δ₀ ^ 2 ≤ 3 * δ₀ ^ 2` of the
      second and third conjuncts (`u_c < ℓ̂₀ ^ 2 ≤ 2`) lies below
      `γ * exp (-(2 * γ ^ 2 + u) / (8 * γ ^ 2))` for every `u ≤ 2`, by
      the hypothesis on `δ₀`, so the turns of
      `M` meet the inequality of step 3 that the chain asks of every
      leaf with exit `√(2 * γ ^ 2 + u)`. The building issue proves it
      with the exit `√(64 * γ ^ 2 + u)` of the standard part of `M u`
      at `t = γ ^ 2`, the scale in which the leaves of `M` are levels
      of `64 * t - s` and in which the item of `N` measures its exits.
      That exit is the larger, so its inequality gives the other. It
      asks `3 * δ₀ ^ 2 < γ * exp (-8 - u / (8 * γ ^ 2))` for `u ≤ 2`,
      which the hypothesis on `δ₀` gives, as
      `1 / 4 + 8 * γ ^ 2 < 52 / 25`.
  - *The level function* (#12673). One application of
    `IsMarginLeafFamily.exists_shapeLevel` to the first conjunct of
    `exists_gradualFamily_margin`, with `u₁ = u_c`, `u₂ = u_m`,
    `r₁ = γ` and the constants there. Write
    `r_c = gradualFamily δ₀ α γ ℓ u_c u_c 0`, the axis radius of the
    leaf `u_c`, positive by the third conjunct, and take
    `T u s = u_c * r_c ^ 2 / u` and `σ = u_c / 256`.
    - *`hT`*: `T` is smooth on `Ioi 0 ×ˢ univ`, which contains
      `Icc u_c u_m ×ˢ Ioo (-σ) σ` as `0 < u_c`.
    - *`hρT`*: for `u ∈ Icc u_c u_m` and `0 ≤ R` with `R ^ 2 < σ`,
      `R < √u_c / 16 ≤ √u / 16`, so the second conjunct gives
      `M u R = √(u_c / u) * r_c`, whose square is `T u (R ^ 2)`.
    - *`hTc`*: `0 < T u s` as `0 < r_c` and `0 < u`; `T u` is constant
      in `s`, so its first and second derivatives vanish and the third
      condition reads `0 < 1`; and
      `∂T/∂u = -u_c * r_c ^ 2 / u ^ 2 < 0`.
    - *`hT₀`*: `0 ≤ 1 - 2 * γ ^ 2 / 13`.
    - *The other hypotheses*: `0 < γ ^ 2 / 13 ≤ 1 / 2`, `0 < a₀`,
      `1 ≤ 2 / γ` as `γ ≤ 1 / 100`, and `1 ≤ B` as `1 ≤ C`,
      `0 < log (u_m / u_c)` and `γ ≤ 1`.

    It gives `H : ℝ × ℝ → ℝ` with `H (R ^ 2, M u R ^ 2) = -u` for every
    `u ∈ Icc u_c u_m` and `R ≥ 0`, and, at the point `q` of a leaf
    `u ∈ Ioo u_c u_m` over `R ≥ 0`: `H` smooth at `q`, `0 < Hₜ`,
    `Hₛ ≤ 0`, `IsLeviPosShapeLevelAt H q` and the margin
    `ε = γ ^ 2 / 13`; and, where `M u R ≤ γ`,
    `t * Hₜ ∈ Icc (δ₀ ^ 2 * u_c / (2 * C)) (64 * (u_m + γ ^ 2))` and
    `R ^ 2 * |Hₛₛ| + 2 * R * M u R * |Hₛₜ| + M u R ^ 2 * |Hₜₜ| ≤
    48 * C * (1 + log (u_m / u_c)) / γ ^ 11 * Hₜ`. The interval of
    the second product `P` that the lemma also gives is not used
    (item 7 of *The route past the points of slope one (#12632)*), nor
    is the criterion of #12592: item 2 of that route reads the margin
    on the complex tangencies at `p` alone, and item 3 bounds `Λ` by
    the last bound, as the next point says. Two values of `H` are
    explicit. On the cylinders, where `s < u_c / 256` and
    `t ∈ Icc (u_c * r_c ^ 2 / u_m) r_c ^ 2`,
    `H (s, t) = -u_c * r_c ^ 2 / t`, so `t * Hₜ = u` there, the label;
    this is what the join `N`–`M` (#12588) meets near the axis. At the
    points of the standard parts (fourth conjunct), `H = 64 * t - s`,
    as for `N`. One application serves the whole family, so the level
    function needs no building issue of its own: the building issue of
    `exists_modelSurround_margin` (14d8) applies the lemma once, to the
    family glued from the whole chain (*One level function for the whole
    chain (#13182)*).
  - *What the chain takes from `M`*, for item 2 of *The route past the
    points of slope one (#12632)*. On every leaf of `M`, up to
    `r = γ`: `c = ρ * ρ' / R ≤ G ^ 2 = 4 / γ ^ 2`, and by item 3 there
    `Λ ≤ 4 * (1 + G ^ 2) + 96 * G ^ 2 * B`, at most a fixed multiple of
    `(1 + log (u_m / u_c)) / γ ^ 11`. So the margin
    `ε / max Λ (6 * |c| + 3)` on the complex tangencies of the levels
    is at least `γ ^ 13 / (C' * (1 + log (u_m / u_c)))` for an absolute
    `C'`, at every point of `M` in `H γ`, the points of slope one
    included. With `u_c` a power of `γ` (*The ends* above),
    `1 + log (u_m / u_c) ≤ C'' / γ`, and the margin is a power of `γ`.
  - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33 and
    4.34: the leaves of the model handle, whose margins Proposition 4.30
    reads off their shapes. The dilation of one profile, the choice of
    its label as `log (u / u_c)` and the bounds in the scale of the
    speed at the point are this design's.
  - *Building issues* (#12673), in order, after those of the profile,
    each with its blockers; each repeats the credit of *Sources* above.
    - *The second derivatives of a dilated family*, beside
      `hasDerivAt_mul_apply_div` in `Surround/ShapeFoliation/Density.lean`,
      about 200 lines, blocked by the building issue of that lemma. For
      `f u = μ u * P u (y / μ u)`, `x = y / μ u`, `μ` of class `C²` at
      `u` with `μ u ≠ 0` and `uncurry P` of class `C²` at `(u, x)`:
      `iteratedDeriv_two_mul_apply_div`,
      `f'' = μ * P_uu + 2 * μ' * P_u - 2 * x * μ' * P_ux +
      μ'' * (P - x * P_x) + μ' ^ 2 / μ * x ^ 2 * P_xx`; and
      `hasDerivAt_deriv_mul_apply_div`, the `y`-derivative of the
      `u`-derivative, `P_ux - μ' / μ * x * P_xx`, the partial
      derivatives taken at `(u, x)`. Nothing in them is particular to
      `M`: the dilations of `axisFamily` and of the join of #12495 can
      use them too (note of the approving review of #12768). `M` takes
      them with `μ u = √(u / ℓ̂₀ ^ 2)` and the label `v u = log (u / u_c)`
      composed into `P`.
    - `gradualFamily`, `gradualFamily_def`, and the parts of
      `exists_gradualFamily_margin` that need no derivative in `u`:
      smoothness on `Ioi 0 ×ˢ univ`, `0 < M`, `0 ≤ ∂M/∂R`, the
      cylinders and their radii (second and third conjuncts, and
      `gradualFamily_self_zero`, the axis radius
      `gradualFamily δ₀ α γ ℓ u_c u_c 0 = √u_c * r₀ / ℓ̂₀` with
      `r₀ = gradualLead δ y_h y_x 0 0`, which the join `N`–`M` of #12588
      also reads), the
      standard leaves (fourth conjunct), and the inequality of step 3
      in the scale of *Near the axis* above (`Surround/GradualFamily.lean`),
      about 300 lines, blocked by the building issue of
      `exists_gradualProfile_bounds`. If the join of #12495 does not
      use `α` at the label `0` either, so that the profile does not
      depend on it, this issue drops `α` from `gradualFamily` or fixes
      it inside the definition (note of the approving review of #12768),
      and updates the design where it names the argument.
    - The clauses of `IsMarginLeafFamily` and
      `exists_gradualFamily_margin` (same file), by *Where each clause
      comes from* above, about 400 lines, blocked by the first two, by
      the building issue of `IsMarginLeafFamily` (#12587) and by that of
      `IsShapeLevelMarginAt.shapeGraphOverR_rescale`. Two points from
      the approving review of #12768 go into it. The upper bound on the
      speed from the crossing on uses `P ≥ min L S - δ / 100` (the
      width of `smoothedMin`), still of order `δ`, and not `S ≥ κ₀ * δ`
      alone. The second derivatives on the standard part are taken on
      an open set of `(u, R)`, the interior of the part where `P = S`
      and `S` is standard, and the boundary of that set is covered by
      (D2) and (D3), which hold on all of piece 4. If it runs past 400
      lines, its second derivatives in `u` become an issue of their own
      before it.

  *The upper stretch of the profile of the join `N`–`M` (#12800).* The
  leaves `Q θ = rampFamily (θ + 1 / 128) 1`, `θ ≥ θ₁`, over `y ≥ 0`,
  with `θ₁ = θ_f = 4 * γ_e ^ 2` the parameter where the lower stretch
  (#12801) takes over: the height of the end leaf `g_f` of #12975, with
  `γ_e` the end slope of the sub-item of #12910 (*Fixing `θ₁`* in the
  item of the lower stretch). Write `a = θ + 1 / 128`,
  `T = rampLeafSq a 1`, so `Q θ y = √(T (y ^ 2))`,
  and `F`, `κ` as in the item of `N`; `x = (s - p) / (64 * a)` with
  `p = 64 * a * (1 - κ) + 1 / 2`, and `k = 1 - κ`.
  - *Why these leaves.* For `0 < u`,
    `rampLeafSq (u * a) u (u * s) = u * rampLeafSq a 1 s`, as both
    sides have the same `x`. So `√u * Q θ (R / √u) = rampFamily (u * a) u R`:
    the leaf `u` of `N` dilated by `1 / √u` is `Q θ` with
    `θ = A / u - 1 / 128`, which `u ≤ 64 * A` puts in `Ici (1 / 128)`.
    The dilations of these leaves are therefore ramp leaves whose
    height moves with the label, `J u = rampFamily (A u) u` with
    `A u = u * (θ u + 1 / 128)`, and those of `N` are the case of a
    constant `A u = A`. At the top end the join meets `N` exactly, and
    smoothly past its end, by taking `A u = A` near `u₂`; no overlap of
    labels is needed there.
  - *The shape of the leaf `θ`*, which the lower stretch meets near
    `θ₁`: the cylinder `Q = √θ` for `y ^ 2 ≤ p`; the ramp, of width
    `64 * a` in `s`, on `Icc p (p + 64 * a)`, where `t` rises from `θ`
    to `θ + a * k`; the standard leaf `Q = √(y ^ 2 - 1) / 8` of label
    `1` for `y ^ 2 ≥ p + 64 * a`. Here `1 / 2 ≤ p` and
    `p + 64 * a ≤ 128 * θ + 3 / 2`, so for `θ ≤ 1 / 128` the whole turn
    lies in `Icc (1 / 2) (5 / 2)` in `s`, at a distance of order one
    from the axis, and only its height `θ` moves with `θ`.
  - *The bounds on each leaf*, for every `θ > 0`, with absolute
    constants. They are cases of bounds on `rampLeafSq A u` for every
    `0 < A` and `u < 128 * A` (`Q θ` is `A = a`, `u = 1`), which `J`
    also takes. There `T ≥ A - u / 128 > 0`, `T' = F' / 64`, and
    `T'' = F'' / (4096 * A)` is nonzero only for
    `s < 64 * A * (2 - κ) + u / 2 < 192 * A`, so `2 * s * T'' ≤ 3 / 16`.
    - *Margin* `1 / 3`, at every `s ≥ 0`, the axis included: the
      argument of the item of `N` with `T' ≤ 1 / 64` and
      `2 * s * T'' ≤ 3 / 16`, as `1 - 1 / 64 - 3 / 16 ≥ 2 / 3`. This is
      `isShapeLevelMarginAt_rampLeafSq` of the item of `N`, stated
      there for `u < 128 * A`; no second copy is proved for `Q`.
    - *Slopes* `0 ≤ ρ' ≤ 1 / 2`, so `G = 1`. With `ρ' = R * T' / ρ`,
      `ρ' ^ 2 = s * F' ^ 2 / (4096 * T)`. The ramp `F` has
      `F' ^ 2 ≤ 4 * F`, as `F'` is `2`-Lipschitz and vanishes at `0`.
      So `T ≥ A * F' ^ 2 / 4`, and on the ramp
      `ρ' ^ 2 ≤ s / (1024 * A) ≤ 1 / 8 + u / (2048 * A) < 3 / 16`. On
      the standard part `F' = 1`, `s - u = 64 * T ≥ 16 * A`, and
      `ρ' ^ 2 = (1 + u / (s - u)) / 64 < 9 / 64`. And
      `ρ * ρ' = R * T' ≤ R / 64 ≤ G ^ 2 * R`. The cruder bound from
      `ρ ^ 2 ≥ θ` alone, of order `1 / √θ`, is not needed: the slopes
      do not grow as `θ` falls.
    - *Second derivative* `ρ * |ρ''| ≤ 13 / 64`, from
      `ρ * ρ'' = T' + 2 * s * T'' - ρ' ^ 2` with `0 ≤ T'`, `0 ≤ T''`.
    - *What depends on `θ₁`.* Only `Q θ ≥ √θ ≥ √θ₁`, so
      `J u ≥ √(u * θ₁)`, which enters the upper bound on the speed of `J`.
      That upper bound, and with it the ratio of the ends of the interval
      of `t * Hₜ` (item 5 of *What the margin needs on these leaves
      (#12586)*), is a power of `1 / γ` once `θ₁` and the labels are
      powers of `γ`; margin, `G` and `B` do not involve `θ₁`. With
      `θ₁ = 4 * γ_e ^ 2` and `γ ≤ γ_e / 2` (*The data* of #12910),
      `Q θ ≥ 2 * γ_e ≥ 4 * γ` and `θ₁ ≥ 16 * γ ^ 2`, so the speed of
      `J` is at most `(1 / 64 + |A'|) / (32 * u * γ ^ 2)`: a power of
      `1 / γ` once `u` and `A'` are. The conditions on `γ_e`
      (`γ_e ≤ 1 / 200`, `88 * γ_e ^ 3 ≤ 15 * μ`, `γ ≤ γ_e / 2`) do not
      involve `δ₀`, so neither does this bound.
  - *The motion in `θ`.* As `x = (s - 1 / 2) / (64 * a) - k`,
    `∂x/∂a = -(x + k) / a`, and the derivatives in the height are, for
    every `rampLeafSq A u` with `0 < A`:
    - `∂T/∂A = m x` with `m x = 1 + F x - F' x * (x + k)`. It is `1`
      on the cylinder and `0` on the standard part, and
      `m' x = -F'' x * (x + k) ≤ 0`, so `m x ∈ Icc 0 1`. As
      `m x = ∫ z in x..1, F'' z * (z + k)`, `m x = 0` exactly where
      `F' x = 1`: the leaf stops moving in `θ` exactly where its
      slope `T'` has reached the standard `1 / 64`.
    - `∂²T/∂A² = F'' x * (x + k) ^ 2 / A ∈ Icc 0 (8 / A)`,
      `∂²T/∂A∂s = -F'' x * (x + k) / (64 * A) ∈ Icc (-1 / (16 * A)) 0`
      and `∂²T/∂A∂u = F'' x * (x + k) / (128 * A) ∈ Icc 0 (1 / (32 * A))`,
      as `x + k ≤ 2` where `F'' ≠ 0`. With `∂T/∂u`, `∂²T/∂u²` and
      `∂²T/∂u∂s` as in the item of `N`, every second derivative of
      `rampLeafSq` in `(A, u, s)` is `F'' x` times a polynomial in `x`
      of bounded size, over `A`.
    For `Q`, `∂T/∂θ = m x`, `∂²T/∂θ² ≤ 8 / a ≤ 1024` and
    `|∂²T/∂θ∂s| ≤ 8`, and `∂Q/∂θ = m x / (2 * Q)`.
  - *What the dilation (#12796) can use where `m` vanishes.* At fixed
    `s = R ^ 2`, `∂(J ^ 2)/∂u = A' * m x - (1 + F' x) / 128` (the
    second term is the `∂T/∂u` of `N`). If `A' ≤ 0`, that is,
    `u * θ' ≤ -(θ + 1 / 128)`, then `c_J = -∂(J ^ 2)/∂u` lies in
    `Icc (1 / 128) (1 / 64 + |A'|)` on the whole leaf, the standard part
    included, whatever the zeros of `m`. So the speed is
    `h = c_J / (2 * J ^ 2) ≥ 1 / (256 * J ^ 2)`, as for `N`, and it is
    at most `(1 / 64 + |A'|) / (2 * u * θ₁)`. The second derivatives
    come out in the scale of the speed at the point: at fixed `s`,
    `|∂²(J ^ 2)/∂u²| ≤ |A''| + (8 * A' ^ 2 + |A'| / 16 + 1 / 8192) / A`
    and `|∂²(J ^ 2)/∂u∂s| ≤ (|A'| / 16 + 1 / 4096) / A`, while
    `1 ≤ 128 ^ 2 * c_J ^ 2`. With
    `∂²J/∂u² = ∂²(J ^ 2)/∂u² / (2 * J) - h ^ 2 * J`, this gives
    `|∂²J/∂u²| ≤ B * h ^ 2 * J` with `B` a fixed multiple of
    `(1 + A * |A''| + A' ^ 2 + |A'|) * (1 + J ^ 2 / A)`, and, as
    `∂²J/∂u∂R = -(∂_R c_J) / (2 * J) + h * ∂J/∂R`, `|∂²J/∂u∂R| ≤ B * h`
    with `B` also at least a fixed multiple of
    `(1 + |A'|) * (1 + R * J / A)`. Where `J ≤ γ` these are powers of
    `1 / γ` once `A u` and `u` are and `A'` and `A * A''` are bounded.
    #12796 chooses `A u`, nonincreasing from the `A` of `N` to
    `u * (θ₁ + 1 / 128)`.
  - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33 and
    4.34, the leaves of the model handle, with Proposition 4.30 for
    margins read off a shape. The ramp leaves with a moving height, and
    their bounds, are this design's.
  - *Building issues*, in order, after the `rampLeafSq` building issue
    of #12587, each with its blockers:
    - The dilation identities `rampLeafSq_mul_mul` and
      `rampFamily_mul_sqrt_mul` (for `0 < u`, the two formulas of *Why
      these leaves*), the smoothness of `rampLeafSq` in `(A, u, s)` on
      `Ioi 0 ×ˢ univ ×ˢ univ`, and the derivatives in the height of
      *The motion in `θ`* with their bounds and their values on the
      cylinder and the standard part (`Surround/RampFamily.lean`), about
      300 lines, blocked by the `rampLeafSq` building issue of #12587.
    - The bounds on each leaf for `u < 128 * A`: `T ≥ A - u / 128`
      and `T u s ≥ (s - u) / 64` (both for every `u`, from `0 ≤ F` and
      `F y ≥ y - κ`), `0 ≤ ρ' ≤ 1 / 2`, `ρ * ρ' ≤ R / 64` and
      `ρ * |ρ''| ≤ 13 / 64`, with `F' ^ 2 ≤ 4 * F` and `κ ≤ 3 / 4` for
      the ramp beside its other bounds (same
      file), about 250 lines, blocked by the `rampLeafSq` building issue
      of #12587, which proves `isShapeLevelMarginAt_rampLeafSq` for
      `u < 128 * A`.

  *The lower stretch of the profile of the join `N`–`M` (#12801).* The
  leaves of the profile `Q` between the leaf `u_c` of `M`, dilated by
  `1 / √u_c`, and the leaves `rampFamily (θ + 1 / 128) 1` of the upper
  stretch near `θ₁`. Its bottom (#12824) raises the cylinder of that
  leaf and leaves everything from just before its crossing on as it
  is; its upper part (#12825) starts from the top leaf of the bottom,
  flattens the Struwe piece and reaches `θ₁`.
  - *Fixing `θ₁`.* `θ₁ = θ_f = 4 * γ_e ^ 2`, the height of the end leaf
    `g_f = rampLeafSq (θ₁ + 1 / 128) 1` of #12975, reached at the
    parameter `τ_F` of the flattening family (#12992). On `Icc τ_H τ_B`,
    which has `τ_F` in its interior, `flatteningProfile_eq_rampFamily`
    makes the leaves `rampFamily (θ τ + 1 / 128) 1` exactly, with `θ`
    increasing through `θ τ_F = θ₁`; so near `τ_F` the lower stretch
    is made of the leaves of the upper stretch, read for every `θ > 0`
    as they are defined, on an open interval of parameters around `θ₁`,
    and no cut of `g_f` is used. There `∂θ/∂τ = ε * (θ + 1 / 128)`, so with
    `u = u_c * exp (-ε * τ)` the height `A u = u * (θ u + 1 / 128)` of
    the dilations is constant, and `A' = 0` meets the condition `A' ≤ 0`
    of *What the dilation (#12796) can use where `m` vanishes* of the
    upper stretch; the label of `θ₁` is `u_c * exp (-ε * τ_F)`. The
    bounds, the speed and the step 3 check near `θ₁` are those of #12992
    on `Icc τ_H τ_B`, and *What depends on `θ₁`* of the upper stretch
    holds as checked there. The choice adds no leaf, lemma or file, so
    it has no building issues.
  - *The bottom (#12824).* Write `P v = gradualProfile δ₀ α γ ℓ v`,
    `ℓ̂₀ = sqrtBendLabel α γ ℓ 0`, and `δ`, `y_h`, `y_x`, `g`, `ω`,
    `L`, `S`, `h_P`, `r₀`, `F`, `κ` and `C_F` as in the item of the profile
    (#12719). The leaves are written in the variable `y` of `P`; the
    profile of the join takes them as `Q τ y = G τ (ℓ̂₀ * y) / ℓ̂₀`, as
    the leaf `u_c` of `M` dilated by `1 / √u_c` is `P 0 (ℓ̂₀ * y) / ℓ̂₀`.
    The rescaling by the fixed `ℓ̂₀ ∈ Icc (99 / 100) (1 + γ / 2)` keeps
    the margin (`IsShapeLevelMarginAt.shapeGraphOverR_rescale`) and
    changes the bounds below by absolute factors.
    - *Why this shape.* A dilated leaf that does not move has speed
      `(y * p_y - 1) / (2 * u)`, so the bottom has to move wherever
      `y * p_y` is near `1` or below, and relatively there, as `M`
      does. Two simpler candidates fail. A cut by a cylinder,
      `c * exp (F (log (P 0 / c) + κ))`, turns from slope `0` to the
      slope of the lead-in over an interval of `y` on which
      `∂(log P)/∂y` may be of order `1 / δ`, so `∂²(log Q)/∂y²` is of
      order `δ ^ (-2)` where `y * ∂(log Q)/∂y` is small, and the
      second derivatives of the join leave every power of `1 / γ`
      times the square of its speed. The label `v < 0` of `P` alone
      raises the cylinder only by a factor of about `exp (1 / 10)` before the
      leaf stops increasing on `Icc (3 / 5) (7 / 10)` (the item of
      #12719). The gradual lead-in itself shows what is possible.
      Where `y * ω` is large the dilation asks `|g'| ≤ B'` for
      `g = 1 / ω`, with `B'` a power of `1 / γ`, and a leaf that meets
      the lead-in at `y` near `y_h` with `|g'| ≤ B'` to the left of it
      rises there by about `(1 / B') * log (1 / δ)` in `log`. So
      the bottom lets the slope of `g` grow from `1` to a label `β`,
      left of a point a little before `y_h`, and leaves `g` as it is
      to the right of that point.
    - *The data.* A parameter `β₁ ≥ 2` with
      `2 * β₁ + 1 ≤ log (1 / δ₀)` and `2 * 10 ^ 4 * β₁ ^ 3 * δ₀ ≤ 1`;
      the hypothesis on `δ₀` of `exists_bendSqrtFamily_margin` lets
      every `β₁ ≤ 1 / (2 * γ ^ 2)` meet both. Write `ξ₀ = √(2 * β₁)`,
      `Λ = log (1 / δ)` and `ε = 1 / (100 * β₁)`. Then `Λ ≥ 2 * β₁`,
      and `(ξ₀ + 2) * δ ≤ 1 / 100`.
    - *The formula.* In a new file `Surround/RaisedProfile.lean`,
      importing `Surround/GradualProfile.lean`:
      - `raisedLogSlope δ y_h ξ₀ β y = F' (8 * y - 1) / g_β y` with
        `g_β y = 2 * δ + δ * F ((y_h - y) / δ) + (β - 1) * δ * F ((y_h - y) / δ - ξ₀)`.
        At `β = 1` it is `gradualLogSlope δ y_h`. Write `ω_β` for it and
        `ξ = (y_h - y) / δ`; `g_β = δ * (2 + Φ_β ξ)` with
        `Φ_β ξ = F ξ + (β - 1) * F (ξ - ξ₀)`, so `g_β` has slope
        `-Φ_β' ξ ∈ Icc (-β) 0` and equals `g` on `Ici (y_h - ξ₀ * δ)`.
      - `raisedLead δ y_h y_x ξ₀ β v y = exp (1 / 9) * δ *
        exp (-(∫ z in y..y_x, ω_β z) - v * (1 - F' (10 * y - 6)))`,
        equal to `gradualLead δ y_h y_x v` at `β = 1`. Write `L_{β,v}`.
      - The schedules `β τ = Λ / (Λ - F τ)` and `v τ = -ε * (τ - F τ)`,
        smooth where `F τ < Λ`: `β = 1` and `v = -ε * τ` on `Iic 0`,
        `v = -ε * κ` on `Ici 1`, `β' = F' τ * β ^ 2 / Λ ≥ 0` and
        `-v' = ε * (1 - F' τ) ∈ Icc 0 ε`. The parameter `τ` ranges up
        to `τ₂ = κ + Λ * (1 - 1 / (2 * β₁))`, where `β = 2 * β₁`.
      - `raisedProfile δ₀ α γ ℓ β₁ τ y =
        smoothedMin (δ / 100) (L_{β τ, v τ} y) (S y)`, with
        `S y = bendSqrtFamily δ₀ α γ ℓ 0 y` and every schedule written
        out, and `raisedProfile_def`. Write `G τ`. At `β = 1` it is
        `gradualProfile δ₀ α γ ℓ (v τ)` by `gradualProfile_def`.
      It is smooth in `(τ, y)` on `Iio (κ + Λ) ×ˢ Ioi 0`, for the reasons
      that make `gradualProfile` smooth, `g_β ≥ 2 * δ` being smooth in
      `(β, y)`. The cylinder `t = θ` of `Q τ`, with
      `√θ = G τ 0 / ℓ̂₀`, is a smooth function of `τ` with positive
      derivative (*The motion in `τ`* below), so the item uses `τ` as
      the parameter, and #12796 may compose with its inverse.
    - *The bottom end.* For `τ ≤ 0`, `β τ = 1`, so
      `G τ = P (-ε * τ)`, a leaf of the profile of `M`; for
      `τ ∈ Icc (-v₁ / ε) 0`, with `v₁ = log (u_m / u_c)`, it is
      covered by `exists_gradualProfile_bounds`. The dilation
      `√u * Q τ (R / √u)` is `gradualFamily δ₀ α γ ℓ u_c u R` exactly
      when `τ = log (u_c / u) / ε` (*The parameters* of the item of
      #12719: both are `√(u / ℓ̂₀ ^ 2) * P (log (u / u_c)) (R / √(u / ℓ̂₀ ^ 2))`).
      So #12796 can take `τ u = log (u_c / u) / ε` on labels around
      `u_c`: the join and `M` are then one formula on an interval of
      labels past `u_c` on the side of `M`, which are interior labels
      of `M`, and the join's own labels run past `u_c` too. This meets
      both points of the reviews: regularity from
      `IsMarginLeafFamily.exists_shapeLevel` at interior labels only
      (approving review of #12802), and `t * Hₜ = u` only on
      `Ioo u_c u_m` (approving review of #12779). The axis value is
      `G 0 0 = r₀`, which `gradualFamily_self_zero` reads.
    - *The pieces of each leaf*, for `τ ∈ Icc 0 τ₂`, so
      `β ∈ Icc 1 (2 * β₁)` and `v ∈ Icc (-ε) 0`:
      1. The cylinder `G τ = L_{β,v}` on `Icc 0 (1 / 8)`, of radius
         `r τ = exp (1 / 9) * δ * exp (-(∫ z in 0..y_x, ω_β z) - v)`.
      2. The raised lead-in on `Icc (1 / 8) (y_h - ξ₀ * δ)`, where
         `G τ = L_{β,v}` and the leaf moves.
      3. From `y_h - ξ₀ * δ` on, `G τ = P 0`: `L_{β,v}` there does not
         depend on `β` (`Φ_β = F` for `ξ ≤ ξ₀`) nor on `v`
         (`y ≥ 7 / 10`), and `P 0 = L_{1,0}` up to `y_x - δ / 4`.
         So the end of the lead-in, the crossing, the Struwe piece,
         the line, the join of #12495 and the standard leaf are those
         of `P 0`, with their bounds from the item of #12719.
      `G τ = L_{β,v}` on `Iic (y_x - δ / 4)`: `L_{β,v}` increases in `y`,
      so on `Iic y_h` it is at most `exp ε * exp (-17 / 9) * δ < 6 * δ / 7`,
      more than `δ / 100` below `κ₀ * δ ≤ S`, and from `y_h` on it is
      `L`, so piece 3 of the item of #12719 applies as it is.
    - *The cylinder radii.* `r` increases, `r 0 = r₀`, and
      `r τ ≤ exp ε * exp (-17 / 9) * δ ≤ δ / 6`. Below, for
      `β ≥ 1`: on `Icc (y_h - (ξ₀ + 1) * δ) y_h`,
      `∫ ω_β ≤ ∫ ξ in 0..ξ₀ + 1, 1 / (2 + F ξ) ≤ 1 / 2 + log (1 + ξ₀ / 2)`;
      on `Icc (1 / 4) (y_h - (ξ₀ + 1) * δ)`, `g_β ≥ β * d + δ` with
      `d = y_h - y - (ξ₀ + 1) * δ`, so `∫ ω_β ≤ (1 / β) * log ((1 + β) / δ)`;
      on `Icc (1 / 8) (1 / 4)`, `g_β ≥ 13 / 20` gives `1 / 5`; and
      over `Icc y_h y_x`, `2`. As `(1 + β) ^ (1 / β) ≤ 2` and
      `v ≤ 0`, `r τ ≥ δ ^ (1 + 1 / β τ) / (28 * (1 + √β₁))`.
    - *The top leaf*, from which #12825 starts: `G τ₁` with
      `τ₁ = κ + Λ * (1 - 1 / β₁)`, where `β = β₁` and `v = -ε * κ`.
      Its cylinder radius lies in
      `Icc (δ ^ (1 + 1 / β₁) / (28 * (1 + √β₁))) (δ / 6)`, and from
      `y_h - ξ₀ * δ` on it is `P 0`. The family runs on to `τ₂ > τ₁`
      with the same bounds, so #12825 has an interval of parameters
      past the top leaf on both sides to overlap with. With
      `β₁ = 1 / (2 * γ ^ 2)` and `δ₀` the largest value the
      hypothesis allows, the top cylinder is a power of `γ` times `δ`.
    - *The bounds on each leaf*, for `τ ∈ Icc 0 τ₂`, at every `y > 0`.
      Write `q = log (G τ)`, `q_y`, `q_yy` for its `y`-derivatives.
      - *Slopes.* On 1 and 2, `L_{β,v} / g_β` increases on
        `Icc (1 / 4) y_h`, as `d/dy (log (L / g_β)) = (1 - g_β') / g_β > 0`,
        so `∂G/∂y ≤ L (y_h) / (2 * δ) ≤ 1 / 12`; the label term
        `10 * v * F'' (10 * y - 6)` is `≤ 0` and at most `ω_β / 5` in size, as
        `ω_β ≥ 1 / (43 * β₁ / 50)` on `Icc (3 / 5) (7 / 10)`
        (`g_β ≤ β * (y_h - y) + 2 * δ`), so `q_y ∈ Icc (4 * ω_β / 5) ω_β`.
        On 3, those of `P 0`. So `0 ≤ ∂G/∂y ≤ 2 / γ`, and
        `G * ∂G/∂y ≤ δ ≤ (2 / γ) ^ 2 * y` where `∂G/∂y ≠ 0` on 1 and 2.
      - *Margin* `γ ^ 2 / 13`. On 1, `1 / 2`. On 2, `1 / 30` by
        `isShapeLevelMarginAt_shapeGraphOverR_iff`, with
        `ρ' ≤ 1 / 12`, `ρ * ρ' ^ 3 / R ≤ δ` and `|ρ * ρ''|` at most
        `1 / 32` plus an absolute constant times `δ ^ 2 * (1 + C_F)`.
        For `y ≥ 1 / 4`, without the label term,
        `ρ * ρ'' = (L / g_β) ^ 2 * (1 + Φ_β' ξ) ≤ 1 / 144 + (L / δ) ^ 2 * Φ_β' ξ / (2 + Φ_β ξ) ^ 2 ≤ 1 / 32`,
        as `Φ_β' ≤ (2 + Φ_β) ^ 2`: for `ξ < ξ₀`, `Φ_β' ≤ 1`, and for
        `ξ ≥ ξ₀`, `Φ_β' ≤ β ≤ ξ₀ ^ 2` while `Φ_β ≥ ξ₀ - κ`. The label
        term lowers `q_y` and adds `100 * v * F'''` to `q_yy`, which
        `L ≤ δ / 6` turns into at most `δ ^ 2 * C_F / β₁`. On
        `Icc (1 / 8) (1 / 4)`, `|ω_β'| ≤ 30` and `ω_β ≤ 2` give
        `ρ * ρ'' ≤ 34 * L ^ 2 ≤ δ ^ 2`. On 3, those of `P 0`.
      - *Second derivative* `G * |∂²G/∂y²| ≤ C / (γ ^ 8 * ℓ ^ 4)`, with
        the `C` of `exists_gradualProfile_bounds`: at most `1 / 32` on
        2 off the strip, an absolute constant on the strip and on 1,
        and that of `P 0` on 3.
      - *For the dilation*, in the form of (D1)–(D3) of #12719. (R1)
        `0 ≤ q_y`, and `|q_yy| ≤ 4 * β₁ * q_y ^ 2 + 30 + C_F / β₁`, the last
        two terms only on `Iic (7 / 10)`: on `Icc (1 / 4) y_h`,
        `ω_β' = Φ_β' ξ / g_β ^ 2 ∈ Icc 0 (2 * β₁ * ω_β ^ 2)`, and on
        `Icc (1 / 8) (1 / 4)`, `|ω_β'| ≤ 30` (`g_β ≥ 13 / 20`,
        `Φ_β' / g_β ^ 2 ≤ 3`). (R2) On 2, `y * q_y ≤ 2` only where
        `y ≤ y_h - 1 / (13 * β)`, as `y * q_y ≤ 2` gives
        `g_β ≥ y / 3` there. (R3) `|G * ∂²G/∂y²| ≤ (1 + 2 * β₁) * (∂G/∂y) ^ 2`
        on `Icc (1 / 4) y_h` off the strip, and (D3) of #12719 on 3.
    - *The motion in `τ`.* Write
      `m_β y = ∂(log L_{β,v} y)/∂β = ∫ z in y..y_x, F' (8 * z - 1) * δ * F ((y_h - z) / δ - ξ₀) / g_β z ^ 2`.
      Then `∂(log G)/∂τ = β' * m_β + ε * (1 - F' τ) * h_P` on 1 and 2,
      and `0` on 3. With `δ * F (ξ - ξ₀) ≤ g_β / β`:
      - `m_β ≥ 0`, it vanishes on `Ici (y_h - ξ₀ * δ)`, and
        `∂m_β/∂β ∈ Icc (-(2 / β) * m_β) 0`. From above
        `m_β ≤ (1 / β) * ∫ ω_β ≤ 7 / (10 * β) + log ((1 + β) / δ) / β ^ 2`,
        so `β ^ 2 * m_β / Λ ≤ 3`. From below, on
        `Iic (y_h - 1 / (13 * β))`, the part of the integral where
        `y_h - z ∈ Icc (2 * (ξ₀ + 1) * δ) (1 / (13 * β))`, where the
        integrand is at least `1 / (8 * β ^ 2 * (y_h - z))`, gives
        `m_β ≥ Λ / (16 * β ^ 2)`, by `2 * 10 ^ 4 * β₁ ^ 3 * δ₀ ≤ 1`.
        So `β' * m_β ∈ Icc (F' τ / 16) (3 * F' τ)` there.
      - *The speed in `τ`.* `∂(log G)/∂τ ∈ Icc 0 4` everywhere, and at
        each `(τ, y)` either `∂(log G)/∂τ ≥ 1 / (100 * β₁)` or
        `y * q_y ≥ 6 / 5`. On `Iic (3 / 5)`, `h_P = 1` and the sum is at
        least `min (1 / 16) ε`. On `Icc (3 / 5) (y_h - 1 / (13 * β))`, if
        `F' τ ≥ 1 / 10` it is at least `1 / 160`; otherwise `τ < 1`,
        `F τ ≤ τ * F' τ < 1 / 10` (`F` convex), `β ≤ 26 / 25` as
        `Λ ≥ 4`, and
        `y * q_y ≥ 3 / (5 * (26 / 25 * 41 / 100 + 2 * δ)) - 14 * ε ≥ 6 / 5`,
        as `y_h - y ≤ 41 / 100` and the label term is at most `20 * ε`.
        Elsewhere on 2, `y * q_y > 2` by (R2); on 3, `y * q_y ≥ 7 / 5` by
        (D2) of #12719.
      - *Second derivatives.* `|∂²(log G)/∂τ²| ≤ 19`, from
        `β'' = F'' * β ^ 2 / Λ + 2 * F' ^ 2 * β ^ 3 / Λ ^ 2`,
        `β ≤ Λ` and the bounds on `m_β` and `∂m_β/∂β`; and
        `|∂²(log G)/∂τ∂y| ≤ 2 * q_y`, from
        `|∂ω_β/∂β| ≤ ω_β / β`, `β ≤ Λ`, `q_y ≥ 4 * ω_β / 5` and
        `ε * |h_P'| ≤ 20 * ε ≤ q_y / 4` on the strip. On 3 both vanish.
      - *What #12796 can use.* With `τ u = log (u_c / u) / ε` on all of
        the bottom, the labels `u ∈ Icc (u_c * exp (-ε * τ₂)) u_c`, and
        `ε * τ₂ ≤ (κ + Λ) / (100 * β₁)` is bounded once `β₁` is of the
        order of `Λ`; otherwise #12796 may let `τ` run faster away from
        `u_c`, where `F' τ = 1`. The speed of `J u R = √u * Q (τ u) (R / √u)` is
        `k / u` with
        `k = (y * q_y - 1) / 2 + (1 / ε) * ∂(log G)/∂τ`, at least `1 / 2`
        where `y * q_y ≤ 6 / 5` and at least `y * q_y / 12` elsewhere, and
        at most `y * q_y / 2 + 400 * β₁`. The second derivatives in `u`
        are products of `y * q_y`, `y ^ 2 * q_yy`, `(1 / ε) * y * ∂²(log G)/∂τ∂y`
        and `(1 / ε) ^ 2 * ∂²(log G)/∂τ²`, which (R1), (R3) and the
        bounds above put within a power of `β₁` of `k ^ 2`, in the
        way of *Where each clause comes from* in the item of `M`.
    - *Step 3 of the route of `exists_modelSurround`.* The axis radius
      of the dilated leaf is `√u * r τ / ℓ̂₀ ≤ δ₀ / 3` for `u ≤ 2`,
      and `δ₀ < γ * exp (-8 - u / (8 * γ ^ 2))` for `u ≤ 2` by the
      hypothesis on `δ₀`, so the argument of *Near the axis* in the
      item of `M` applies with `δ₀ / 3` in place of `3 * δ₀ ^ 2`.
    - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33 and
      4.34, with Lemma 4.31 for the Struwe piece and Proposition 4.30
      for margins read off a shape. The raised lead-in and its
      schedules are this design's.
    - *Building issues*, in order, after those of the profile (#12719):
      - `raisedLogSlope`, `raisedLead`, `raisedProfile` with their
        `_def` lemmas, the schedules, smoothness, the values at
        `β = 1` and for `τ ≤ 0` (`G τ = P (-ε * τ)`), the pieces 1–3
        and the cylinder radii (`Surround/RaisedProfile.lean`), about
        300 lines, blocked by the first building issue of the profile.
      - The bounds on each leaf: slopes, margin, second derivative and
        (R1)–(R3), as `exists_raisedProfile_bounds` in the form of
        `exists_gradualProfile_bounds`, under the hypotheses of the
        latter and those on `β₁` of *The data* (same file), about 400
        lines, blocked by the first, by the building issue of
        `exists_gradualProfile_bounds` and by those of
        `isShapeLevelMarginAt_shapeGraphOverR_iff` and
        `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin`.
      - The motion in `τ`, as `exists_raisedProfile_motion`: the bounds
        on `m_β`, the speed in `τ` and its alternative with
        `y * q_y ≥ 6 / 5`, and the second derivatives (same file), about
        300 lines, blocked by the first two. This item defines no
        predicate; #12796 states the join with `IsMarginLeafFamily`
        from these two statements.

  - *The outer part of a moving line (#12886).* One explicit family of
    profiles over `y > 0`, for the leaves of #12887 from their line on:
    the line `y = ℓ' + d' * r`, joined as in #12495 to a second line
    `y = 1 + 2 * d' * r` and on through `lineSqrtLeaf` to the standard
    leaf `√(y ^ 2 - 1) / 8` of label `1`, in the variable `y` of
    `Q τ y = G τ (ℓ̂₀ * y) / ℓ̂₀` of the bottom.
    - *Why this shape.* The join of #12495 needs the slope `D` of the
      second line to exceed that of the first by a fixed factor, and the
      margin `b ^ 2 / 65` of `Q` in `lineSqrtLeaf γ` is of the order of
      the square of its slope at the start. With `D` fixed at the scale
      of `γ`, a line of slope `d' > D` would need a join that is concave
      over `r`, to which the margin lemmas for smoothed maxima over `r`
      do not apply. So the slope parameter of
      `lineSqrtLeaf` moves with `d'`: for `γ' ∈ Ioc 0 (1 / 100)` write
      `b' = 63 * γ' / 16`, `D' = b' + 65 * b' ^ 3 / 16`,
      `η' = D' * b' ^ 3 / 200` and `ℓ₁ = 1 / (1 - η')`, the `b`, `D`, `η`
      of #12495 at `γ'`, and take `d' = D' / 2`. Then every join of the
      profile is convex, as in #12495, and every margin is of the order
      `γ' ^ 2`. As `D' / b' ∈ Icc 1 (1 + 1 / 150)`, `d'` is a polynomial
      in `γ'` with `dd'/dγ' ∈ Icc (63 / 32) (21 / 10)`, so the family is
      stated in `γ'`, and #12887 may compose with the inverse, as the
      bottom does with `τ`. The slope runs from `d' = D / 2` at `γ' = γ`
      to `d₁ = D(1 / 100) / 2 ∈ Icc (1 / 51) (1 / 50)`, an absolute
      constant.
    - *The formula.* In a new file `Surround/LineSqrtJoin.lean`,
      importing `Surround/SqrtBendFamily.lean`:
      `lineSqrtJoin γ' ℓ' y = sqrtJoinFamily (fun ℓ'' R ↦ (R - ℓ'') / d') 0 γ' ℓ₁ ℓ' y`,
      with `d'` and `ℓ₁` written out in `γ'`, and `lineSqrtJoin_def`. The
      label of the inner family is the height of its line. At `α = 0`,
      `q = 1` and `sqrtBendLabel 0 γ' ℓ₁ ℓ' = ℓ₁ * (1 - η') = 1`, so the
      outer part is `Θ_{γ'} = lineSqrtLeafOverR γ'` itself: the family is
      the line for `y ≤ ℓ₁ * (1 + η' / 2)`,
      `smoothedMin w₀ ((y - ℓ') / d') (Θ_{γ'} y)` with
      `w₀ = η' * ℓ₁ / (10 * D')` on
      `Icc (ℓ₁ * (1 + 3 * η' / 8)) (ℓ₁ * (1 + 3 * η'))`, and `Θ_{γ'} y`
      from `ℓ₁ * (1 + 2 * η')` on, which is `√(y ^ 2 - 1) / 8` for
      `y ≥ √(1 + 16 * γ' ^ 2)`. The lemmas of the `sqrtJoinFamily`
      building issue of #12495 apply, with `γ'` for `γ` and `ℓ₁` for `ℓ`
      (`ℓ₁ ≤ 1 + γ' / 2`), as the inner family is a line `R = ℓ'' + d' * r`
      for every `ℓ''`: they ask `0 < α` only for the sign of `∂ρ/∂u`,
      which this item does not use, and the margins of the fifth on the
      join and on `B` do not involve `α`. This is the form that the
      approving review of #12823 asks for.
    - *The ranges.* `γ' ∈ Ioc 0 (1 / 100)` and
      `ℓ' ∈ Icc (ℓ₁ * (1 - η' / 20)) (ℓ₁ * (1 + η' / 100))`. Then
      `ℓ' - 1 ∈ Icc (19 * η' * ℓ₁ / 20) (101 * η' * ℓ₁ / 100)`, inside the
      range `Icc (η' * ℓ₁ * √(7 / 8)) (101 * η' * ℓ₁ / 100)` of
      `ℓ u - ℓ̂ u` in #12495, and `d' = D' / 2`, so the crossing, the
      gaps and the width `w₀` of #12495 hold as they are: the two lines
      cross at `y = 2 * ℓ' - 1`, with `y - ℓ₁` in
      `Icc (9 * η' * ℓ₁ / 10) (51 * η' * ℓ₁ / 50)`. The profile is the line
      on `Ioc ℓ' (ℓ' + d' ^ 4 / 30)`, that is for radii `r ≤ d' ^ 3 / 30`,
      as `ℓ₁ * (1 + η' / 2) - ℓ' ≥ 49 * η' * ℓ₁ / 100` and
      `b' ^ 3 ≥ 7 * d' ^ 3`; there `isShapeLevelMarginAt_linear` with
      `θ = 1 / 30` and `ℓ' ≥ 1` gives the margin `2 * d' ^ 2 / 5`, so
      #12887 joins its Struwe piece to the line at a radius at most
      `d' ^ 3 / 30`. Up to the end of the join the radius of the line is
      at most `ℓ' * d' ^ 3 / 4`, where the margin is `d' ^ 2 / 3`.
    - *Smoothness.* `lineSqrtJoin` is smooth in `(γ', ℓ', y)` on the open
      set where `γ' ∈ Ioo 0 (1 / 100)`, `ℓ'` lies in the interior of its
      range and `y > 0`. Each of the three descriptions holds on a set
      open in `(γ', ℓ', y)`, as the ends of their intervals are continuous
      in `γ'`. The line is smooth. `lineSqrtLeaf γ r` is smooth in
      `(γ, r)` on `Ioo 0 (1 / 100) ×ˢ univ`, for the same reason, with the
      widths `w₁`, `w₂` smooth and positive in `γ`
      (`smoothedMax_eq_mul_smoothedMax_one`). So
      `lineSqrtLeafOverR γ R` is smooth in `(γ, R)` by
      `ContDiffAt.uncurry_to_local_left_inverse`, as `ψ' ≥ D > 0` and
      `ψ` is injective, and its partial derivative in `γ` is
      `-∂ψ/∂γ / ψ'` at `Θ R` (`ContDiffAt.deriv_left_to_local_left_inverse`).
      The width `w₀ = ℓ₁ * b' ^ 3 / 2000` is smooth and positive.
    - *The bottom end.* At `γ' = γ` and `ℓ' = ℓ / ℓ̂₀ = 1 / (1 - η)`, the
      point `ℓ₁` of the range, an interior point,
      `lineSqrtJoin γ (ℓ / ℓ̂₀) y = bendSqrtFamily δ₀ α γ ℓ 0 (ℓ̂₀ * y) / ℓ̂₀`
      for every `y ≥ (ℓ + 3 * d * K * δ) / ℓ̂₀`, with `d = D / 2`, `K` and
      `δ` of #12494. There the leaf `0` of `bendSqrtFamily` is
      `sqrtJoinFamily` of the line `R = ℓ + d * σ` of `bendLeaf δ ℓ d`
      (`σ ≥ 2 * K * δ`, and `q 0 = 1`), and the three descriptions agree
      after the rescaling by `1 / ℓ̂₀`: the interval of the join, its
      width and `ℓ̂₀ * Θ (R / ℓ̂₀)` are homogeneous in `ℓ`
      (`smoothedMax_eq_mul_smoothedMax_one`), and `ℓ / ℓ̂₀ = ℓ₁`. As
      `y_x + δ / 4 ≤ ℓ + 3 * d * K * δ`, this is the part of `P 0` from its line on,
      and so that of the top leaf of the bottom. It holds at that one
      point of the parameters only: any other `(γ', ℓ')` moves the line.
      So #12887 keeps `(γ', ℓ')` at `(γ, ℓ / ℓ̂₀)` on an interval of
      parameters around `τ₁` and starts to move them past it; its leaves
      then agree with the bottom there from `y_h - ξ₀ * δ` on. If
      `γ = 1 / 100` the slope cannot grow, so #12887 asks `γ < 1 / 100`,
      as the chain does for `γ` small.
    - *The bounds on each leaf*, for `γ'` and `ℓ'` in their ranges, at
      every `y > ℓ'`, where `ρ = lineSqrtJoin γ' ℓ' y > 0`. `C` is an
      absolute constant, the same in each bound. Each bound is a power of
      `γ'`, and so of `γ` once #12887 keeps `γ' ≥ γ`; none involves `δ₀`.
      - *Margin* `γ' ^ 2 / 13`, as in #12495: `2 * d' ^ 2 / 5` on the
        line, `d' ^ 2 / 3` up to the end of the join, `b' ^ 2 / 65` on
        `Θ_{γ'}`, the cap `D' ^ 2 / 9`, and `D' ^ 2 / 200 ≥ γ' ^ 2 / 13`.
        `63 / 128` on the standard part.
      - *Slopes.* `1 / 8 ≤ ∂ρ/∂y ≤ 2 / D' ≤ 1 / γ'`: `1 / d'` on the line,
        `Θ' ∈ Icc (1 / 8) (1 / D')`, and on the join a weighted average
        of the two (`deriv_smoothedMin_weighted`). And
        `ρ * ∂ρ/∂y ≤ y / γ' ^ 2`: on the line `(y - ℓ') / d' ^ 2`, and
        `Θ ≤ (y - 1) / D'`, as `ψ ≥ 1 + D' * r` (`ψ` convex, the line
        near `0`), with `ρ ≤ min` on the join. So `G = 1 / γ'`.
      - *Second derivative* `ρ * |∂²ρ/∂y²| ≤ C / γ' ^ 2`: `0` on the line;
        on `Θ_{γ'}` below the standard part `Θ ≤ γ' / 2` and
        `|Θ''| = ψ'' / ψ' ^ 3 ≤ C / D' ^ 3`, `ψ''` being bounded by an
        absolute constant (`c`, `a` and the terms `(χ₁' - χ₂') ^ 2 / w`
        of #12495); on the standard part
        `ρ * ρ'' = 1 / 64 - ρ' ^ 2`; on the join the term
        `(2 / D') ^ 2 / w₀` times `ρ ≤ 6 * η' * ℓ₁ / D'`
        (`abs_iteratedDeriv_two_smoothedMax_sub_le`). As `∂ρ/∂y ≥ 1 / 8`,
        also `ρ * |∂²ρ/∂y²| ≤ (64 * C / γ' ^ 2) * (∂ρ/∂y) ^ 2`, the form of
        (D3) of #12719, on the whole profile.
      - *Log-slope.* Where `ρ ≤ γ'`, so on all of the profile off the
        standard part, `y * ∂(log ρ)/∂y ≥ 1 / (8 * γ') ≥ 12`, from
        `y > ℓ' ≥ 1` and `∂ρ/∂y ≥ 1 / 8`. On the standard part it is
        `y ^ 2 / (y ^ 2 - 1) > 1`.
    - *The motion in the parameters.* Both parameters move the leaf
      inwards, so the two terms of the speed of #12887 never cancel when
      it lets `ℓ'` and `γ'` both grow.
      - *In `ℓ'`.* Only the line depends on `ℓ'`. So `∂ρ/∂ℓ'` is `-W / d'`,
        `W ∈ Icc 0 1` the weight of the line in
        `hasDerivAt_smoothedMin_weighted`, and
        `0 ≤ -∂ρ/∂ℓ' ≤ ∂ρ/∂y`, with equality on the line and `0` from
        `ℓ₁ * (1 + 2 * η')` on, as `∂ρ/∂y = W / d' + (1 - W) * Θ'`.
        The second derivatives `∂²ρ/∂ℓ'²` and `∂²ρ/∂ℓ'∂y` vanish off the
        interval of the join, and there `ρ * |∂²ρ/∂ℓ'²|` and
        `ρ * |∂²ρ/∂ℓ'∂y|` are at most `C / γ' ^ 2`, by the bound `C / w₀`
        on the second derivatives of the smoothed minimum and
        `ρ ≤ 60 * w₀` on the join.
      - *In `γ'`.* `0 ≤ -∂ρ/∂γ' ≤ C * ρ / γ'`, and `∂ρ/∂γ' = 0` on the
        standard part. On the line `∂ρ/∂γ' = -ρ * D'_γ' / D'`, with
        `D'_γ' / D' ≤ 51 / (50 * γ')`. On `Θ_{γ'}`,
        `∂Θ/∂γ' = -∂ψ/∂γ / ψ'`, with `0 ≤ ∂ψ/∂γ ≤ C * r`: `D'_γ' * r` on
        `L`, `(63 / 16) * r` on `Q`, `0` on `S`, and on the joins the
        weighted average of these plus the derivative in the width, which
        is nonnegative (`monotoneOn_smoothedMax_width`) and at most a
        constant times the `γ`-derivative of the width, which is positive
        and at most `2 * r` on the join it serves. On the join of the line and
        `Θ_{γ'}`, both arguments decrease in `γ'`, the width `w₀` grows,
        and the smoothed minimum decreases in its width, with
        `w₀ ≤ ρ`.
      - *Second derivatives.* `|∂²ρ/∂γ'²| ≤ C * ρ / γ' ^ 3`,
        `|∂²ρ/∂γ'∂y| ≤ C * (∂ρ/∂y) / γ' ^ 3` and
        `|∂²ρ/∂ℓ'∂γ'| ≤ C * (∂ρ/∂y) / γ' ^ 2`. On `Θ_{γ'}` these come from
        `Θ_γγ = -(ψ_γγ + 2 * ψ_γr * Θ_γ + ψ_rr * Θ_γ ^ 2) / ψ_r` and the
        derivative in `R` of `-ψ_γ / ψ_r`, with `|ψ_γγ| ≤ C * r / γ' ^ 2`
        and `|ψ_γr| ≤ C`; on the line from `D'` alone; on the joins from
        the bound `C / w` on the second derivatives of the smoothed
        minimum in its width and arguments, the first derivatives above
        and `ρ ≤ 60 * w₀`. These are the quantities, relative to the
        radius and to `∂ρ/∂y`, from which #12887 reads the speed of its
        family and its second derivatives (approving review of #12698).
    - *Sources.* `CieliebakEliashberg2012`, §4.7, Lemma 4.19 and Remark
      4.20 for the pieces from a line to the standard leaf, Propositions
      4.33 and 4.34, and Proposition 4.30 for margins read off a shape.
      The moving slope parameter and the bounds in it are this design's.
    - *Building issues*, in order, after those of #12495, each with its
      blockers:
      - The bound `C / w` on the second derivatives of the smoothed
        maximum and of the smoothed minimum in the width and the two
        arguments, stated once for `smoothedAbs` through
        `smoothedAbs_eq_mul_smoothedAbs_one` and
        `exists_forall_iteratedDeriv_two_smoothedAbs_le` and derived for
        the two from it, generally enough for the join `M`–`S` to use it
        too, beside the lemmas of the smoothed minimum in its width (the
        first building issue of the join `M`–`S`) in
        `Analysis/SpecialFunctions/SmoothedMax/`, about 100 lines,
        blocked by that issue.
      - `lineSqrtLeaf` in its slope parameter: smoothness of
        `lineSqrtLeaf` and `lineSqrtLeafOverR` in `(γ, r)` and `(γ, R)`
        on `Ioo 0 (1 / 100)`, `0 ≤ ∂ψ/∂γ ≤ C * r`, `|ψ_γγ| ≤ C * r / γ ^ 2`,
        `|ψ_γr| ≤ C`, and the bounds they give on the derivatives of `Θ`
        in `γ` (`Surround/LineSqrtLeaf.lean`), about 300 lines, blocked by
        the first, by the first building issue of the join `M`–`S` (the
        derivative of the smoothed maximum in its width) and by the third
        building issue of #12495 (`lineSqrtLeafOverR`).
      - `lineSqrtJoin` and `lineSqrtJoin_def`, its three descriptions, the
        line on `Ioc ℓ' (ℓ' + d' ^ 4 / 30)` with its margin, the standard
        part, smoothness in `(γ', ℓ', y)`, and the bottom end
        (`Surround/LineSqrtJoin.lean`), about 300 lines, blocked by the
        second, by the `sqrtJoinFamily` building issue of #12495 and by
        the `bendSqrtFamily` building issue of #12587.
      - The bounds on each leaf (margin, slopes, second derivative,
        log-slope) as `exists_lineSqrtJoin_bounds`, and the motion in
        `(ℓ', γ')` with its signs and second derivatives as
        `exists_lineSqrtJoin_motion` (same file), about 400 lines,
        blocked by the first three and by the margin building issue of
        `sqrtBendFamily` (the fifth of #12495). If it runs past 400 lines
        the motion goes to an issue of its own after it. This item defines
        no predicate; #12887 states its family with `IsMarginLeafFamily`
        from these.

  - *The Struwe piece of moving scale and slope (#12909).* One explicit
    family of profiles over `y > 0`, in the variable `y` of
    `Q τ y = G τ (ℓ̂₀ * y) / ℓ̂₀`, with three parameters: the scale `δ'`
    of a Struwe piece, the slope parameter `γ'` of #12886, with `d'`,
    `D'`, `η'`, `ℓ₁` as there and `K' = exp (4 / d' ^ 2)`, and the height
    `ℓ'` of the line. Each profile is the Struwe piece of `bendLeaf`, at
    the scale `δ'` and slope `d'`, up to the line `y = ℓ' + d' * r`, and
    `lineSqrtJoin γ' ℓ'` from the line on. Write `I = struweShape 1 1 0`,
    so `I x = ∫ u in 1..x, 1 / √(log u)`.
    - *Why this shape.* `bendLeaf δ ℓ d` already joins a Struwe piece of
      scale `δ` to the line `R = ℓ + d * σ`, with margin `d ^ 2 / 50`,
      under `82 * K * δ ≤ ℓ * d ^ 3`, and is the line from the radius
      `2 * K * δ` on. Under that hypothesis `2 * K' * δ' ≤ d' ^ 3 / 40`,
      so it is the line before the radius `d' ^ 3 / 30` up to which
      `lineSqrtJoin` is the line (#12886), and the two can be glued on
      their common line with nothing new to check there. The Struwe
      piece moves by translation in `ℓ'` and by dilation about `(ℓ', 0)`
      in `δ'` (`bendLeaf` is homogeneous), and in `γ'` only through `K'`
      and `d'`, so every derivative in the parameters is explicit on it.
      The turn of `bendLeaf` below slope `1 / 3` is not used: part 2
      (#12910) puts its raised lead-in there, as #12719 does.
    - *The formula.* In a new file `Surround/StruweLineJoin.lean`,
      importing `Surround/BendLeaf.lean` and `Surround/LineSqrtJoin.lean`:
      `struweLineJoin δ' γ' ℓ' y = bendLeaf δ' ℓ' d' y + (lineSqrtJoin γ' ℓ' y - (y - ℓ') / d')`,
      with `d'` and `K'` written out in `γ'`, and `struweLineJoin_def`.
      As `lineSqrtJoin γ' ℓ'` is the line on `Iic (ℓ₁ * (1 + η' / 2))`
      and `bendLeaf δ' ℓ' d'` is the line on `Ici (ℓ' + 2 * d' * K' * δ')`,
      the profile is `bendLeaf δ' ℓ' d'` on the first set and
      `lineSqrtJoin γ' ℓ'` on the second; they overlap, as
      `2 * d' * K' * δ' ≤ d' ^ 4 / 40 < 49 * η' * ℓ₁ / 100`.
    - *The ranges.* `γ' ∈ Ioc 0 (1 / 100)` and `ℓ'` in the range of
      #12886, so `ℓ' ≥ 1`; `0 < δ'` and `82 * K' * δ' ≤ ℓ' * d' ^ 3`, the
      hypothesis of `bendLeaf` with `d' ≤ d₁ ≤ 1 / 50 < 1 / 2`. No lower
      bound on `δ'` is needed. Its upper end grows with `γ'`, as `K'`
      falls. At the top, `γ' = 1 / 100`, `d₁ ∈ Icc (1 / 51) (1 / 50)` and
      `K' = exp (4 / d₁ ^ 2) ∈ Icc (exp (10 ^ 4)) (exp 10404)`: this
      `K'` is enough, as it is the `K` that `bendLeaf` asks at the slope
      `d₁ ≤ 1 / 2`, so its margin and its join, and the gluing above, hold
      under the hypothesis on `δ'`, and it is an absolute constant. It leaves `δ'` up to
      `ℓ' * d₁ ^ 3 / (82 * K')`, between
      `exp (-10404) / (82 * 51 ^ 3)` and `exp (-10 ^ 4) / (82 * 50 ^ 3)`:
      tiny, but absolute, so independent of `δ₀`. The Struwe piece then
      lies within `2 * d₁ * K' * δ' ≤ d₁ ^ 4 / 40` of the line in `y`,
      and its radii up to the join within `Icc δ' (2 * K' * δ')`.
    - *The Struwe piece and the point of slope `1 / 3`.* Write
      `Ψ γ' = d' * K' - I K'` (`struweLineOffset`), so that the `H` of
      `bendLeaf` is `ℓ' + δ' * Ψ γ'`. On the
      radii `Icc (exp (1 / 9) * δ' - δ' / 12) (K' * δ' / 2)` the profile
      is the inverse of
      `Y r = ℓ' + δ' * (Ψ γ' + I (r / δ'))`, the Struwe piece, with
      `∂ρ/∂y = √(log (ρ / δ'))` and `ρ * ∂²ρ/∂y² = 1 / 2`. Its point of
      slope `1 / 3` is at the radius `exp (1 / 9) * δ'` and
      `y_x δ' γ' ℓ' = ℓ' + δ' * (Ψ γ' + I (exp (1 / 9)))`, with
      `I (exp (1 / 9)) = ∫ t in 0..1 / 9, exp t / √t ∈ Icc (2 / 3) (3 / 4)`.
      So `∂y_x/∂ℓ' = 1`, `∂y_x/∂δ' = Ψ γ' + I (exp (1 / 9))`,
      `∂y_x/∂γ' = δ' * Ψ'`, `∂²y_x/∂ℓ'∂· = 0`, `∂²y_x/∂δ'² = 0`,
      `∂²y_x/∂δ'∂γ' = Ψ'` and `∂²y_x/∂γ'² = δ' * Ψ''`, with, from
      `√(log K') = 2 / d'` and `dK'/dd' = -8 * K' / d' ^ 3`,
      `Ψ' = (dd'/dγ') * K' * (1 - 4 / d' ^ 2) < 0` and
      `Ψ'' = (d²d'/dγ'²) * K' * (1 - 4 / d' ^ 2) + 32 * (dd'/dγ') ^ 2 * K' / d' ^ 5`.
      Bounds: `d' * K' / 4 ≤ Ψ ≤ d' * (K' + 1) / 2`, the upper one as
      `1 / √(log u) ≥ d' / 2` on `Icc 1 K'`, the lower one by splitting
      `I K'` at `√K'` and applying `integral_one_div_sqrt_log_div_le` with
      the slope `√2 * d'` below it (`√K' = exp (4 / (√2 * d') ^ 2)`), which
      gives `I K' ≤ d' * K' / √2 + √2 * d' * √K'`;
      `|Ψ'| ≤ 9 * K' / d' ^ 2` and `|Ψ''| ≤ C * K' / d' ^ 5`. Under the
      hypothesis on `δ'`, `δ' * |Ψ'| ≤ ℓ' * d' / 9` and
      `δ' * |Ψ''| ≤ C * ℓ' / d' ^ 2`. At the bottom end below, `y_x` is
      the `y_x` of the item of #12719 divided by `ℓ̂₀`.
    - *Smoothness.* `struweLineJoin` is smooth in `(δ', γ', ℓ', y)` on the
      open set where `δ' > 0`, `γ' ∈ Ioo 0 (1 / 100)`, `ℓ'` lies in the
      interior of its range and `y > 0`: `lineSqrtJoin` is smooth there
      (#12886), and `bendLeaf δ ℓ d R` is smooth in `(δ, ℓ, d, R)` on
      `Ioi 0 × ℝ × Ioo 0 (1 / 2) × ℝ`, as `H` is linear in `δ` and `ℓ`
      and smooth in `K > 1` (`contDiffOn_struweShape`), `K` is smooth in
      `d > 0`, and the width `K * δ / 10` is smooth and positive.
    - *The bottom end.* At `(δ', γ', ℓ') = (δ / ℓ̂₀, γ, ℓ / ℓ̂₀)`, with `δ`
      of #12719 (in the variable `y` the scale `δ` becomes `δ / ℓ̂₀`),
      `struweLineJoin (δ / ℓ̂₀) γ (ℓ / ℓ̂₀) y = bendSqrtFamily δ₀ α γ ℓ 0 (ℓ̂₀ * y) / ℓ̂₀`
      for every `y > 0` (`struweLineJoin_eq_bendSqrtFamily`): `d' = D / 2 = d`
      and `K' = K` there; `bendLeaf (δ / ℓ̂₀) (ℓ / ℓ̂₀) d y = bendLeaf δ ℓ d (ℓ̂₀ * y) / ℓ̂₀`
      by homogeneity, and the leaf `0` is `bendLeaf δ ℓ d` up to the join
      of #12495; from the line on, the bottom end of #12886. The point is
      in the ranges, as `82 * K * δ ≤ ℓ * d ^ 3` divided by `ℓ̂₀` is the
      hypothesis on `δ'`. So on the crossing of #12719, from
      `(y_x - δ / 4) / ℓ̂₀` on, it is the `S` with which `P 0` takes its
      smoothed minimum, rescaled, and from `(y_x + δ / 4) / ℓ̂₀` on it is
      `P 0` rescaled, and so the top leaf of the bottom (#12824). Any
      other parameter moves the profile.
    - *The bounds on each leaf*, for the parameters in their ranges, at
      every `y ≥ y_s = y_x - δ' / 4`, with `C` an absolute constant; each
      is a power of `γ'` (and so of `γ` once part 2 keeps `γ' ≥ γ`) or an
      absolute constant, and none involves `δ₀`. At `y_s` the radius is
      at least `δ' * (exp (1 / 9) - 1 / 12) ≥ 1.03 * δ'`, as the slope is
      at most `1 / 3` on `Icc y_s y_x`, and `y_s > H + δ' / 8`, so `y_s`
      is on the Struwe piece, with slope at least `1 / 6`.
      - *Margin* `γ' ^ 2 / 13`: `d' ^ 2 / 50` of `bendLeaf` up to its line,
        which is at least `γ' ^ 2 / 13` as `d' ≥ 63 * γ' / 32`, and the
        margin of #12886 from the line on.
      - *Slopes.* `1 / 8 ≤ ∂ρ/∂y ≤ 2 / γ'`: on the Struwe piece
        `√(log (ρ / δ')) ∈ Icc (1 / 6) (3 / d')`, on its join with the line
        between that and `1 / d'` (`deriv_smoothedMin_weighted`), and
        `3 / d' ≤ 2 / γ'`; from the line on, those of #12886. And
        `ρ * ∂ρ/∂y ≤ (2 / γ') ^ 2 * y`: up to the line `ρ ≤ 2 * K' * δ'`,
        so `ρ * ∂ρ/∂y ≤ 6 * K' * δ' / d' ≤ d' ^ 2 ≤ y`; beyond, #12886.
        So `G = 2 / γ'`.
      - *Second derivative* `ρ * |∂²ρ/∂y²| ≤ C / γ' ^ 2`: `1 / 2` on the
        Struwe piece; on its join, where `ρ ∈ Icc (2 * K' * δ' / 5) (2 * K' * δ')`
        (`min_sub_le_smoothedMin`, `smoothedMin_le_min`) and the Struwe
        radius is at least `K' * δ' / 2`, the bound of
        `iteratedDeriv_two_smoothedMin_weighted` with the width
        `K' * δ' / 10` and slopes at most `3 / d'`, at most `C / d' ^ 2`;
        `0` on the line; #12886 beyond. As `∂ρ/∂y ≥ 1 / 8`, the (D3) form
        `|ρ * ∂²ρ/∂y²| ≤ (64 * C / γ' ^ 2) * (∂ρ/∂y) ^ 2` holds on the whole
        profile from `y_s` on.
      - *Log-slope* `y * ∂(log ρ)/∂y ≥ 12` off the standard part, from
        `y ≥ y_s > ℓ' ≥ 1`, `∂ρ/∂y ≥ 1 / 8` and `ρ ≤ γ'` (#12886 beyond the
        line); `> 1` on the standard part.
    - *The motion in the parameters.* On the Struwe piece a parameter `p`
      moves the profile as it moves `Y` at a fixed radius:
      `∂ρ/∂p = -(∂ρ/∂y) * ∂Y/∂p`. Up to the line, by translation and
      homogeneity of `bendLeaf`, `∂ρ/∂ℓ' = -∂ρ/∂y` and
      `δ' * ∂ρ/∂δ' = ρ - (y - ℓ') * ∂ρ/∂y`.
      - *In `ℓ'`.* `∂ρ/∂ℓ' = -∂ρ/∂y` up to the line, and #12886 beyond:
        `0 ≤ -∂ρ/∂ℓ' ≤ ∂ρ/∂y` everywhere, so
        `0 ≤ -∂(log ρ)/∂ℓ' ≤ y * ∂(log ρ)/∂y`.
      - *In `δ'`.* `∂Y/∂δ' = Ψ - φ (r / δ')` with
        `φ x = x / √(log x) - I x`, which decreases
        (`φ' x = -1 / (2 * log x ^ (3 / 2))`), is at most `6` from `y_s` on
        and at least `-I K'`; so `∂Y/∂δ' ∈ Icc (d' * K' / 5) (2 * d' * K')`
        and `-∂(log ρ)/∂δ' ∈ Icc (d' * K' / 5) (2 * d' * K')` times
        `∂(log ρ)/∂y` on the Struwe piece. On its join `∂ρ/∂δ' ≤ 0`: the
        Struwe argument decreases in `δ'`, the line does not move, and the
        width `K' * δ' / 10` grows, which lowers the smoothed minimum; in
        size `|∂ρ/∂δ'| ≤ 19 * K' * ∂ρ/∂y`, from the homogeneity formula.
        From the line on `∂ρ/∂δ' = 0`. So a larger `δ'` moves the Struwe
        piece inwards (the radius falls at a fixed `y`, and the piece shifts
        to larger `y`) and leaves the rest in place. Relative to the
        log-slope, `-δ' * ∂(log ρ)/∂δ' ≤ (d' ^ 4 / 40) * y * ∂(log ρ)/∂y`
        on the Struwe piece and `≤ (d' ^ 3 / 4) * y * ∂(log ρ)/∂y` on its
        join.
      - *In `γ'`.* On the Struwe piece `∂Y/∂γ' = δ' * Ψ' < 0`: a larger
        `γ'` lowers `K'` and moves the Struwe piece towards the line, so
        `0 < ∂(log ρ)/∂γ' ≤ (ℓ' * d' / 9) * ∂(log ρ)/∂y ≤ (d' / 9) * y * ∂(log ρ)/∂y`.
        On its join the line argument decreases, the Struwe argument
        increases and the width `K' * δ' / 10` falls. There `∂ρ/∂γ'`
        changes sign: it is positive near the Struwe end and negative near
        the line end, where the weight of the Struwe argument and the width
        term tend to `0` and `∂ρ/∂γ'` tends to the derivative of the line;
        on the whole join only `|∂ρ/∂γ'| ≤ C * ∂ρ/∂y` holds. From the line
        on, `∂ρ/∂γ' ≤ 0` (#12886).
        This is the one term of the opposite sign: the `ℓ'` and `δ'` terms
        lower `ρ` everywhere they act, the `γ'` term raises it on the
        Struwe piece, changes sign on its join and lowers it from the line
        on. On the
        Struwe piece the `γ'` term is at most `(ℓ' * d' / 9) * γ'_τ` times
        `∂ρ/∂y`, against `ℓ'_τ + (d' * K' / 5) * δ'_τ`, for speeds
        `γ'_τ`, `ℓ'_τ`, `δ'_τ` of a schedule. Along a schedule that keeps
        `K' * δ' / d' ^ 3` fixed both the `γ'` and the `δ'` terms are of
        the order `K' * δ' / d' ^ 2` times `γ'_τ`, so part 2 (#12910) asks
        for no sign there: it bounds each inward term by a small multiple
        of `y * ∂(log ρ)/∂y`, which the dilation outweighs.
      - *Second derivatives* on the Struwe piece, exactly, from
        `ρ = δ' * I⁻¹ ((y - ℓ') / δ' - Ψ γ')` and `ρ * ∂²ρ/∂y² = 1 / 2`:
        `ρ * ∂²ρ/∂ℓ'² = 1 / 2`, `ρ * ∂²ρ/∂ℓ'∂y = -1 / 2`,
        `δ' ^ 2 * ρ * ∂²ρ/∂δ'² = (y - ℓ') ^ 2 / 2`,
        `δ' * ρ * ∂²ρ/∂δ'∂y = -(y - ℓ') / 2`,
        `δ' * ρ * ∂²ρ/∂δ'∂ℓ' = (y - ℓ') / 2`,
        `ρ * ∂²ρ/∂γ'∂y = -δ' * Ψ' / 2`, `ρ * ∂²ρ/∂γ'∂ℓ' = δ' * Ψ' / 2`,
        `δ' * ρ * ∂²ρ/∂δ'∂γ' = δ' * Ψ' * ((y - ℓ') / 2 - ρ * ∂ρ/∂y)` and
        `ρ * ∂²ρ/∂γ'² = (δ' * Ψ') ^ 2 / 2 - δ' * Ψ'' * ρ * ∂ρ/∂y`, with
        `y - ℓ' ∈ Icc (d' * K' * δ' / 4) (2 * d' * K' * δ')` there and the
        bounds on `Ψ'`, `Ψ''` above. On the join, with the scales
        `σ_y = σ_ℓ' = σ_γ' = 1` and `σ_δ' = K'`,
        `ρ * |∂²ρ/∂p∂q| ≤ C * σ_p * σ_q / γ' ^ 2`, by the bound `C / w` on
        the second derivatives of the smoothed minimum in its width and
        arguments (#12886), the first derivatives above and
        `ρ ≤ 20 * w`. From the line on, those of #12886. These are the
        quantities, relative to the radius and to `∂ρ/∂y`, from which
        part 2 reads the speed of its family and its second derivatives
        (approving review of #12698).
    - *Sources.* `CieliebakEliashberg2012`, §4.7, Lemma 4.31 for the
      Struwe piece, Propositions 4.33 and 4.34, and Proposition 4.30 for
      margins read off a shape. The parameters and the bounds in them are
      this design's.
    - *Building issues*, in order, after those of #12494 and #12886, each
      with its blockers:
      - `bendLeaf` in its parameters (`Surround/BendLeaf.lean`): its
        translation in `ℓ` and homogeneity in `(δ, ℓ, R)`, smoothness in
        `(δ, ℓ, d, R)`, the line on `Ici (ℓ + 2 * d * K * δ)`, the Struwe
        piece as the inverse of `Y` with `ρ * ρ'' = 1 / 2`, and the bounds on
        `Ψ`, `Ψ'`, `Ψ''` and `φ`, about 300 lines, blocked by the `bendLeaf`
        building issue of #12494.
      - `struweLineJoin` and `struweLineJoin_def`, its two descriptions,
        `y_x` with its derivatives, smoothness and
        `struweLineJoin_eq_bendSqrtFamily` (`Surround/StruweLineJoin.lean`),
        about 300 lines, blocked by the first and by the `lineSqrtJoin`
        building issue of #12886.
      - The bounds on each leaf as `exists_struweLineJoin_bounds` (same
        file), about 300 lines, blocked by the second and by the bounds
        building issue of #12886.
      - The motion in `(δ', γ', ℓ')`, its signs and second derivatives,
        as `exists_struweLineJoin_motion` (same file), about 400 lines,
        blocked by the third, by the `C / w` building issue of #12886 and
        by its motion in `(ℓ', γ')`. This item defines no predicate;
        part 2 states its family with `IsMarginLeafFamily` from these.

  - *The growth of the Struwe piece (#12910).* One explicit family of
    leaves `G τ Y` over `Y > 0`, in the variable of `P` as in the bottom
    (`Q τ y = G τ (ℓ̂₀ * y) / ℓ̂₀`), for `τ` from just below the top leaf
    `τ₁` of the bottom to just past an end leaf `τ_e`. Each leaf is the
    raised lead-in of the bottom at a moving scale, crossing at its
    point of slope `1 / 3` the profile `struweLineJoin δ' γ' ℓ'` of
    #12909, rescaled by `ℓ̂₀`. Write `Λ = log (1 / δ)`, `ε`, `ξ₀`, `κ`,
    `F`, `L_{β,v}` and `S` as in the bottom, `d'`, `K'`, `ℓ₁`, `η'` in
    `γ'` as in #12886, `Ψ` and `y_x δ' γ' ℓ'` as in #12909, and
    `C_m ≥ 1` for the larger of the constants `C` of
    `exists_lineSqrtJoin_motion` and `exists_struweLineJoin_motion`.
    - *Why this shape.* The lead-in of the bottom is a function of its
      scale `δ`, of its two points `y_h` and `y_x` and of `ξ₀`, `β` and
      `v`, and `raisedLead` takes all of them as arguments. Its crossing
      with the Struwe piece (piece 3 of the item of #12719) uses only
      that the other profile is, near `y_x`, a Struwe piece of the same
      scale with its point of slope `1 / 3` at `y_x`, of log-slope
      below `1 / (2 * δ)` beyond it, and at least `κ₀` times the scale
      everywhere. `struweLineJoin` is all of this at every parameter
      (`κ₀ * δ ≤ bendLeaf δ ℓ d R`, its join with the line and the line
      have log-slope at most `8 / (d' * K' * δ')`, and
      `lineSqrtJoin` lies above `d' ^ 3 / 30`, with slope at most
      `1 / γ'`, where it differs from its line). So the lead-in at the scale `δ̂ = ℓ̂₀ * δ'` with `ŷ_x = ℓ̂₀ * y_x δ' γ' ℓ'`
      and `ŷ_h = ŷ_x - 4 * δ̂` meets the rescaled Struwe piece as at the
      bottom, and the turn below slope `1 / 3` stays the gradual one of
      the bottom at every `τ`. The bound `82 * K' * δ' ≤ ℓ' * d' ^ 3`
      holds `δ'` below `exp (-4 / d' ^ 2)`, so `δ'` first grows at the
      slope `d = D / 2` of the bottom up to half its bound, and then grows
      with `γ'` along that half of the bound.
    - *The data.* Take `β₁ = 1 / (5 * γ ^ 2)` for the bottom, which
      meets its two conditions on `δ₀` (*The data* of the bottom asks
      `β₁ ≤ 1 / (2 * γ ^ 2)`), so `ε = γ ^ 2 / 20`. As `δ ≤ 1.04 * δ₀`,
      the hypothesis on `δ₀` gives `Λ ≥ 26 / (25 * γ ^ 2) + 20 ≥ 4 * β₁`.
      Two more parameters: a rate `μ ∈ Ioc 0 (1 / (36 * (C_m + 1)))`
      and the end slope `γ_e` with `γ_e ≤ 1 / 200` and
      `88 * γ_e ^ 3 ≤ 15 * μ`; and the bottom's `γ` is asked
      `γ ≤ γ_e / 2`. Write `γ_s = d ^ 3 / 16`,
      `δ'_B γ' = ℓ₁ * d' ^ 3 / (164 * K')` (half the bound of #12909 at
      `ℓ' = ℓ₁`), `a₀ = log (ℓ̂₀ * δ'_B γ / δ)` and
      `p_A = γ_s * (a₀ + κ)`. The hypothesis on `δ₀` gives
      `K * δ ≤ 1.04 * γ ^ 4 * ℓ / 1000` and `d ≥ 63 * γ / 32`, so
      `a₀ ≥ log (43 / γ) ≥ 9`.
    - *The schedules*, in a new file `Surround/GrowthProfile.lean`,
      importing `Surround/RaisedProfile.lean` and
      `Surround/StruweLineJoin.lean`, each with its `_def` lemma:
      - the progress `p τ = ε * μ * F (τ - τ₁ - 1 / 4)`;
      - the slope `γ' p = γ + γ_s * F ((p - p_A) / γ_s + 2)` and the
        deficit `a p = F ((p_A - p) / γ_s)`, so that `a 0 = a₀`, `a` falls
        to `0` at `p_A`, and `γ'` leaves `γ` at `p_A - 2 * γ_s` and runs
        with slope `1` in `p` from `p_A - γ_s` on: at each `p` one of the
        two moves at its full rate;
      - the scale `δ' = δ'_B (γ' p) * exp (-a p)` and the height
        `ℓ' = ℓ₁ (γ' p)`, the centre of the range of #12886, so that
        `82 * K' * δ' ≤ ℓ' * d' ^ 3 / 2` throughout. Write
        `Λ' = log (1 / δ')`;
      - the label `v τ = -ε * (τ - F τ)` of the bottom, `-ε * κ` for
        `τ ≥ 1`;
      - `β τ = smoothedMin 1 (Λ / (Λ - F τ + F (τ - τ₁ - 5 / 4))) (Λ' / 2)`
        and `ξ₀ τ = √(2 * smoothedMin 1 β₁ (Λ' / 2))`. The first argument
        of `β` is the bottom's `β` up to `τ₁ + 5 / 4` and stops at
        `β_s = Λ / (Λ / β₁ - κ - 5 / 4) ≤ 1.77 * β₁` from `τ₁ + 9 / 4`
        on. The second caps `β` and `ξ₀ ^ 2` by multiples of `Λ'` once the
        scale has grown, so that the end leaf does not depend on `δ₀`.
      `p` vanishes on `Iic (τ₁ + 1 / 4)`, so `δ' = δ / ℓ̂₀`, `γ' = γ` and
      `ℓ' = ℓ / ℓ̂₀` there; and on `Iio (τ₁ + 1 / 4)`, where
      `Λ' / 2 ≥ 0.52 / γ ^ 2 - 1` exceeds both `β₁` and the first
      argument of `β` by more than `1`, `β` and `ξ₀` are those of the
      bottom (`smoothedMin_eq_left`). Every schedule is smooth in `τ`.
      Along the family `Λ' ≥ 4 / d' ^ 2`, `β ∈ Icc 1 (ξ₀ ^ 2)`,
      `2 * β ≤ Λ'`, `ξ₀ ≤ √Λ'`, so `(ξ₀ + 2) * δ̂ ≤ 1 / 100`, and
      `ŷ_h ∈ Icc (49 / 50) (101 / 100)`, as `ℓ̂₀ ∈ Icc (99 / 100) (1 + γ / 2)`
      and `ŷ_x - ℓ̂₀ * ℓ' ≤ ℓ' * d' ^ 4 / 80`.
    - *The formula.* `growthProfile δ₀ α γ ℓ μ γ_e τ Y =
      smoothedMin (δ̂ / 100) (raisedLead δ̂ ŷ_h ŷ_x ξ₀ β v Y) (ℓ̂₀ * struweLineJoin δ' γ' ℓ' (Y / ℓ̂₀))`,
      with every schedule written out, and `growthProfile_def`. It is
      smooth in `(τ, Y)` on `Ioo (τ₁ - 1 / 2) τ_f ×ˢ Ioi 0`, with `τ_f`
      the parameter where `γ' = 4 * γ_e / 3`: `raisedLead` is smooth in
      all its arguments where `δ > 0` and `β ≥ 1` (`g_β ≥ 2 * δ`), the
      schedules keep `struweLineJoin` in the open set of its smoothness,
      and the width `δ̂ / 100` is smooth and positive.
    - *The pieces of each leaf*, as in the bottom with `δ̂`, `ŷ_h`, `ŷ_x`
      for `δ`, `y_h`, `y_x`: the cylinder on `Icc 0 (1 / 8)`; the raised
      lead-in on `Icc (1 / 8) (ŷ_x - δ̂ / 4)`, where `G τ = L`; the
      crossing on `Icc (ŷ_x - δ̂ / 4) (ŷ_x + δ̂ / 4)`; and from
      `ŷ_x + δ̂ / 4` on, `ℓ̂₀ * struweLineJoin δ' γ' ℓ' (Y / ℓ̂₀)`: the
      rest of the Struwe piece, its join with the line, and
      `lineSqrtJoin γ' ℓ'`, from `y_s` of #12909 on in `Y / ℓ̂₀`. The
      cylinder radius lies in
      `Icc (δ̂ ^ (1 + 1 / β) / (28 * (1 + ξ₀ / √2))) (δ̂ / 6)`, by the
      argument of *The cylinder radii* of the bottom with `ξ₀` in
      place of `√(2 * β₁)`.
    - *The bottom end.* On `Ioo (τ₁ - 1 / 2) (τ₁ + 1 / 4)`,
      `growthProfile δ₀ α γ ℓ μ γ_e τ = raisedProfile δ₀ α γ ℓ β₁ τ`
      (`growthProfile_eq_raisedProfile`): the schedules are the bottom's
      there, `ℓ̂₀ * δ' = δ`, `ŷ_x = y_x` (the bottom end of #12909) and
      `ℓ̂₀ * struweLineJoin (δ / ℓ̂₀) γ (ℓ / ℓ̂₀) (Y / ℓ̂₀) = S Y`
      (`struweLineJoin_eq_bendSqrtFamily`). This interval lies inside
      `Icc 0 τ₂`, as `τ₂ - τ₁ = Λ / (2 * β₁) ≥ 2`. So #12796 takes
      `τ u = log (u_c / u) / ε` on the bottom and on this family alike,
      and the two are one formula on an open interval of labels around
      the label of `τ₁`; the bottom's family need not go past
      `τ₁ + 1 / 4`.
    - *The top end.* `τ_e = τ₁ + 1 / 4 + κ + p_e / (ε * μ)` with
      `p_e = γ_s * (a₀ + 2 * κ - 2) + γ_e - γ`, the parameter where
      `γ' = γ_e`; there `a = 0`, the first argument of `β` has stopped,
      and `Λ'_e / 2 + 1 ≤ β₁` (`Λ'_e ≤ 1.04 / γ_e ^ 2 ≤ 0.26 / γ ^ 2`),
      so the end leaf is, with `d_e = d' γ_e`, `K_e = exp (4 / d_e ^ 2)`,
      `ℓ_e = ℓ₁ γ_e`, `δ'_e = δ'_B γ_e`, `Λ'_e = log (1 / δ'_e)`,
      `δ̂_e = ℓ̂₀ * δ'_e` and `ŷ_{x,e} = ℓ̂₀ * y_x δ'_e γ_e ℓ_e`:
      `G τ_e Y = smoothedMin (δ̂_e / 100) (raisedLead δ̂_e (ŷ_{x,e} - 4 * δ̂_e) ŷ_{x,e} √Λ'_e (Λ'_e / 2) (-ε * κ) Y) (ℓ̂₀ * struweLineJoin δ'_e γ_e ℓ_e (Y / ℓ̂₀))`.
      Its Struwe piece has scale `δ'_e`, slope `d_e` and its line the
      height `ℓ_e` and slope `d_e`; all are functions of `γ_e` alone,
      and the cylinder radius lies in
      `Icc (δ̂_e / (28 * exp (201 / 100) * (1 + √(Λ'_e / 2)))) (δ̂_e / 6)`,
      as `δ̂_e ^ (2 / Λ'_e) ≥ exp (-201 / 100)`.
      At `γ_e = 1 / 200`, `d_e ∈ Icc (98 / 10 ^ 4) (99 / 10 ^ 4)` and
      `Λ'_e ∈ Icc 41169 41170`, and the cylinder radius is above
      `δ̂_e / 31000`. `K_e` is the `K` that `bendLeaf` asks at the slope
      `d_e`, and it enters the cylinder only through `δ'_e`: the
      cylinder comes from the lead-in, not from the turn of `bendLeaf`,
      so the large `K_e` is enough there (approving review of #12892). The only traces of `γ` and `ℓ` in it are the
      rescaling `ℓ̂₀` and the label `-ε * κ = -γ ^ 2 * κ / 20` below
      `Y = 7 / 10`. The family goes on with the same bounds on
      `Ioo τ_e τ_f`, where only `γ'` moves (with `δ'` and `ℓ'` along
      it), so #12883 can overlap with it there.
    - *The bounds on each leaf*, for `τ ∈ Ioo (τ₁ - 1 / 2) τ_f`, at every
      `Y > 0`, with `C` an absolute constant. Write `q = log (G τ)`.
      - *Margin* `γ ^ 2 / 13`: `1 / 2` and `1 / 30` on the cylinder and
        the lead-in, as in the bottom; the crossing by
        `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin` with slopes at
        most `2 / 3`; and from `ŷ_x + δ̂ / 4` on the margin `γ' ^ 2 / 13`
        of #12909, with `γ' ≥ γ`, through
        `IsShapeLevelMarginAt.shapeGraphOverR_rescale`.
      - *Slopes* `0 ≤ ∂G/∂Y ≤ 2 / γ` and `G * ∂G/∂Y ≤ (2 / γ) ^ 2 * Y`:
        those of the bottom up to the crossing, and `2 / γ'` with
        `ρ * ρ' ≤ (2 / γ') ^ 2 * y` of #12909 beyond.
      - *Second derivative* `G * |∂²G/∂Y²| ≤ C / γ ^ 2`: an absolute
        constant up to the crossing, as in the bottom, and `C / γ' ^ 2`
        of #12909 beyond.
      - *For the dilation*: (R1) and (R2) of the bottom on the lead-in,
        with `β ≤ ξ₀ ^ 2 ≤ 2 * β₁`; from the crossing on
        `Y * q_Y ≥ 12` off the standard part and
        `|G * ∂²G/∂Y²| ≤ (C / γ ^ 2) * (∂G/∂Y) ^ 2`, the (D3) form, from
        #12909 and the crossing.
    - *The motion in `τ`.* Write `λ = ∂(log δ')/∂p`. In phase A
      (`a` moving) `λ ≥ 16 / d ^ 3`; where `γ'` moves at rate `1`,
      `λ ≥ ∂(log δ'_B)/∂γ' = (8 / d' ^ 3 + 3 / d') * dd'/dγ' + ∂(log ℓ₁)/∂γ'`,
      which lies in `Icc (15 / d' ^ 3) (17 / d' ^ 3)`; so
      `λ ∈ Icc (15 / d' ^ 3) (34 / d' ^ 3)` for `p > 0`. The terms of
      `∂(log G)/∂τ`, for `τ ≥ τ₁ + 1 / 4`:
      - *The scale.* At fixed `ŷ_h`, for `Y ≤ ŷ_h`,
        `∂(log L)/∂(log δ̂) = 1 + F' (8 * Y - 1) * (ŷ_h - Y) / g_β Y + ∫ z in Y..ŷ_x, 8 * F'' (8 * z - 1) * (ŷ_h - z) / g_β z`,
        from `δ * ∂g_β/∂δ = g_β + (y_h - z) * ∂g_β/∂z` (`g_β / δ` is a
        function of `ξ` alone), integrated by parts; every term is
        `≥ 0`, and each of the last two is at most `1`, so it lies in
        `Icc 1 3`. On `Icc ŷ_h ŷ_x` it is
        `1 + (ŷ_h - Y) / (2 * δ̂) ∈ Icc (-1) 1`. The growing width
        `δ̂ / 100` of the crossing lowers `G` by at most an absolute
        multiple of `δ̂ / 100` times the rate of `log δ̂`.
      - *The translation.* The lead-in moves with `ŷ_h`:
        `∂(log L)/∂ŷ_h = -ω_β`, with `ω_β ≤ 5 * q_Y / 4`, on
        `Ici (1 / 4)`, and at most `2` in size on `Icc (1 / 8) (1 / 4)`. Here
        `∂ŷ_h/∂p = ℓ̂₀ * (∂ℓ₁/∂γ' * γ'_p + λ * δ' * (Ψ + I (exp (1 / 9)) - 4) + δ' * Ψ' * γ'_p)`,
        at most `d'` in size, by `δ' * Ψ ≤ ℓ' * d' ^ 4 / 160`,
        `δ' * |Ψ'| ≤ ℓ' * d' / 9` and `∂ℓ₁/∂γ' ≤ 5 * γ' ^ 3`.
      - *`β` and `ξ₀`.* Up to `τ₁ + 9 / 4` the bottom's
        `β' * m_β ≥ (1 - F' (τ - τ₁ - 5 / 4)) * Λ̂ / (16 * Λ)` on
        `Iic (ŷ_h - 1 / (13 * β))`, with `Λ̂ = log (1 / δ̂) ≥ Λ / 2` there
        (`p ≤ 2 * ε * μ`). Later `β` falls only through the cap, at
        `m_β ≤ 3 * Λ̂ / β ^ 2` (the bottom's bound with `Λ̂`), which costs
        at most `15 / Λ̂ ≤ 10 ^ (-3)` times the gain of the scale. A
        smaller `ξ₀` raises `g_β`, so the falling `ξ₀` raises `L`.
      - *The Struwe piece and the outer part.* Read from #12909 and
        #12886 term by term, with `y * q_y ≥ 12` there: the `δ'` term
        costs at most `(d' ^ 3 / 4) * λ * p_τ * y * q_y`, the `γ'` term at
        most `C_m * γ'_τ * y * q_y` on the join of the Struwe piece and
        `8 * C_m * γ'_τ * y * q_y` from the line on (where
        `y * q_y ≥ 1 / (8 * γ')`), and the `ℓ'` term at most
        `ℓ'_τ * y * q_y`. On the Struwe piece itself the `γ'` term has
        the sign that raises the radius. The standard part does not move.
      - *The sign of the motion.* The design does not ask for a sign
        where the leaf has a large log-slope. The note on this issue
        from the review of #12916 is right that `δ'` and `ℓ'` lower the
        radius at a fixed `y` on the Struwe piece, and that along a
        schedule that keeps `K' * δ' / d' ^ 3` fixed the `δ'` and `γ'`
        terms there are of one order. The family needs neither the sign
        nor the cancellation: every inward term above is at most
        `μ * (9 * C_m + 9) * ε ≤ ε / 4` times `y * q_y`, as `p_τ ≤ ε * μ`
        and `λ ≤ 34 / d' ^ 3`, and the dilation pays for it. The motion
        has a sign only where `y * q_y` is small: on `Iic ŷ_h` the scale
        raises the lead-in by at least the rate of `log δ̂`.
      - *The speed in `τ`.* For `k = (Y * q_Y - 1) / 2 + (1 / ε) * ∂(log G)/∂τ`,
        the speed of #12796 with `τ u = log (u_c / u) / ε`:
        `(1 / ε) * ∂(log G)/∂τ ≥ -Y * q_Y / 100` up to the crossing and
        `≥ -Y * q_Y / 4` beyond, and wherever `Y * q_Y ≤ 6 / 5` it is at
        least `1`. Below `τ₁ + 1 / 4` that is the bottom's alternative.
        From `τ₁ + 1 / 4` on, the gain of the scale is at least
        `μ * F' (τ - τ₁ - 1 / 4) * 15 / d' ^ 3 ≥ 4 * F' (τ - τ₁ - 1 / 4)`
        by `88 * γ_e ^ 3 ≤ 15 * μ`, which is `4` from `τ₁ + 5 / 4` on;
        before that `β` still moves at the bottom's rate, and its gain
        is at least `1 / (32 * ε) ≥ 3`, by `Λ̂ ≥ Λ / 2`. So `k ≥ 1 / 2` where `Y * q_Y ≤ 6 / 5`,
        `k ≥ Y * q_Y / 14` elsewhere up to the crossing,
        `k ≥ Y * q_Y / 5` beyond, `k = (Y * q_Y - 1) / 2` on the
        standard part, and `k ≤ 3 * Y * q_Y / 4 + C / γ ^ 3`.
      - *Second derivatives.* `(1 / ε) ^ 2 * ∂²(log G)/∂τ²` and
        `(1 / ε) * Y * ∂²(log G)/∂τ∂Y` are within `C / γ ^ 5` of `k ^ 2`
        and the bottom's powers of `β₁`. The largest terms are the turns
        of the ramps: `a_pp ≤ 2 / γ_s ^ 2`, `γ'_pp ≤ 2 / γ_s` and
        `p_ττ ≤ 2 * ε * μ`, against `k ≥ 7 * μ / d' ^ 3` where the scale
        moves at full rate; on the Struwe piece the formulas of #12909,
        in which `δ' * ∂/∂δ'` acts as `(y - ℓ') * ∂/∂y` with
        `y - ℓ' ≤ 2 * d' * K' * δ'`; from the line on, `C / γ' ^ 3`
        against `(y * q_y) ^ 2 ≥ 1 / (64 * γ' ^ 2)`.
      - *What #12796 can use.* The labels of the bottom and this family
        run from `u_c` down to `u_c * exp (-ε * τ_f)`, with
        `ε * τ_f ≤ (κ + Λ) * γ ^ 2 / 20 + (d ^ 3 * Λ / 16 + 2 * γ_e) / μ + 1`.
        Once #12568 takes `δ₀` the largest value the hypothesis allows,
        `Λ ≤ 2 / γ ^ 2`, and this is at most an absolute constant.
    - *Step 3 of the route of `exists_modelSurround`.* The labels of the
      join are at most `u_c ≤ 4 * γ ^ 2`, where the bound of that step
      is at least `γ * exp (-3 / 4)`, and the axis radius of a dilated
      leaf is at most `γ * δ̂ / 2`, far below it.
    - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33 and
      4.34, with Lemma 4.31 for the Struwe piece and Proposition 4.30
      for margins read off a shape. The schedules, the lead-in at a
      moving scale and the end leaf are this design's.
    - *Building issues*, in order, after those of the bottom, #12886
      and #12909, each with its blockers:
      - The lead-in at a general scale (`Surround/RaisedProfile.lean`):
        smoothness of `raisedLead` in all its arguments where `δ > 0`
        and `β ≥ 1`; its derivatives in `δ` at fixed `y_h`, in `y_h`, in
        `ξ₀` and in `β`, with the bounds of *The motion in `τ`* above; and
        its bounds on the cylinder, the lead-in and the crossing for
        arguments with `β ∈ Icc 1 (ξ₀ ^ 2)`, `2 * β ≤ log (1 / δ)`,
        `(ξ₀ + 2) * δ ≤ 1 / 100`, `y_h ∈ Icc (49 / 50) (101 / 100)` and
        `v ∈ Icc (-1 / 100) 0`, against any profile that is at least
        `κ₀ * δ` and a Struwe piece of scale `δ` near `y_x`; about 400
        lines, blocked by the first two building issues of the bottom.
      - The schedules of *The schedules* with their `_def` lemmas,
        smoothness, their values on `Iic (τ₁ + 1 / 4)` and at `τ_e`, the
        ranges and the bounds on `λ`, `∂ŷ_h/∂p` and the ramps
        (`Surround/GrowthProfile.lean`), about 300 lines, blocked by the
        `struweLineJoin` building issue of #12909.
      - `growthProfile` and `growthProfile_def`, smoothness, the pieces,
        the cylinder radii, `growthProfile_eq_raisedProfile` and the
        end leaf (same file), about 300 lines, blocked by the first two
        and by the first building issue of the bottom.
      - The bounds on each leaf as `exists_growthProfile_bounds` (same
        file), about 300 lines, blocked by the third, by the bounds
        building issue of the bottom and by that of #12909.
      - The motion in `τ`, the speed and its second derivatives as
        `exists_growthProfile_motion` (same file), about 400 lines,
        blocked by the fourth, by the motion building issue of the
        bottom and by those of #12886 and #12909. This item defines no
        predicate; #12796 states the join with `IsMarginLeafFamily`
        from these.

  - *The cut of a leaf by a cylinder over `s` (#12964).* One operation
    on leaves written over `s`, `t = g s`: replace the part of the leaf
    below the height `θ` by the cylinder `t = θ`, with a corner of width
    `W` in `t`. Write `F`, `κ` as in the item of `N`; the cut is
    `T s = θ + W * F x` with `x = (g s - θ) / W + κ`, a smoothed
    `max θ (g s)`. The ramp of `N` is one case of it: the cut of the
    standard line `(s - u) / 64` at height `A - u / 128` and width `A`
    is `rampLeafSq A u`. No leaf is cut: the lower stretch takes
    `θ₁ = θ_f` (*Fixing `θ₁`*), and the flattening family of #12992
    uses no cut. The bounds `T_θ ≥ θ` and `T_θ s ≥ (s - 1) / 64` that
    #12975 and #13010 use are bounds of `rampLeafSq` itself, in the
    bounds building issue of the upper stretch (#12800). So the
    operation gets no definition and no building issue; what stays is
    the reason below, which no lemma states.
    - *No cut over steep parts.* Where `g` has its margin only through
      the terms in `s * T' ^ 2` of `isShapeLevelMarginAt_iff_of_graph`,
      that is, where it is steep, the cut has no margin on its corner,
      for any `θ` and `W`. Write `ρ_g = √g` over `y`, with `s = y ^ 2`;
      by the chain rule `T_s = F' x * g_s` and
      `T_ss = F' x * g_ss + F'' x / W * g_s ^ 2`.
      At a point with `0 < s`, `0 < g s` and `F' x = 1 / 4` (every corner
      has one, as `F'` is continuous from `0` to `1`),
      `T_s + 2 * s * T_ss ≥ (g_s + 2 * s * g_ss) / 4` and
      `s * T_s ^ 2 / T ≤ s * g_s ^ 2 / (16 * g)`, so the last inequality
      of that iff, for any `ε ≥ 0`, forces
      `ρ_g * ρ_g'' + ρ_g' ^ 2 / 2 ≤ 4`. A part of `g` with `ρ_g'' ≥ 0`
      and `ρ_g' > 2 * √2`, such as a line of slope above `3`, therefore
      cannot be under the corner. The cause is the shape of the corner,
      not its width. This is why no leaf of #12910 is cut; it is a
      reason for that choice, and no lemma states it.
    - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33 and
      4.34, the leaves of the model handle, with Proposition 4.30 for
      margins read off a shape. The cut generalizes the ramp of `N` of
      the upper stretch (#12800), and is this design's.

  - *The end leaf of the flattening (#12975).* One leaf over `y > 0`,
    in the variable `y` of `Q τ y = G τ (ℓ̂₀ * y) / ℓ̂₀`, written over
    `s = y ^ 2` as `t = g_f s`, that the flattening family of #12976
    reaches from the leaves of #12910 and past which #12974 needs no
    further motion. Write `F`, `κ` as in the item of `N`, `γ_e`, `τ_e`,
    `τ_f` and `γ'` as in the sub-item of #12910, and
    `T_θ = rampLeafSq (θ + 1 / 128) 1`, so that
    `rampFamily (θ + 1 / 128) 1 y = √(T_θ (y ^ 2))` is the leaf `θ` of
    the upper stretch (#12800).
    - *The variable.* The bounds below are stated in `y`. Under
      `Q y = G (ℓ̂₀ * y) / ℓ̂₀` with `ℓ̂₀` fixed, `∂Q/∂y` at `y` is
      `∂G/∂Y` at `Y = ℓ̂₀ * y`, `Q * ∂²Q/∂y²` at `y` is `G * ∂²G/∂Y²`
      at `Y`, `Q * ∂Q/∂y ≤ G₀ ^ 2 * y` is `G * ∂G/∂Y ≤ G₀ ^ 2 * Y`, and
      the log-slope `λ y = y * ∂(log Q)/∂y` is `Y * q_Y` at `Y`, with
      `q = log (G τ)`. So the bounds of #12910, written in `Y`, and those
      of #12909 and #12886, written in the variable of `Q` from the
      crossing on, are used here as they stand, and `∂(log Q)/∂τ` at
      fixed `y` is `∂(log G)/∂τ` at fixed `Y`.
    - *The leaf.* `θ_f = 4 * γ_e ^ 2` and `g_f = T_{θ_f}`, that is,
      `g_f s = rampLeafSq (4 * γ_e ^ 2 + 1 / 128) 1 s`. As `γ_e ≤ 1 / 200`,
      `θ_f ≤ 10 ^ (-4) < 1 / 128`. The end leaf is a leaf of the upper
      stretch, so it needs no definition and no file of its own: a new
      name for it would only restate `rampLeafSq` at one height. Its
      pieces are those of *The shape of the leaf `θ`* of the upper
      stretch, by `rampFamily_eq_of_le_div_two` and
      `rampFamily_eq_sqrt_of_le`: with `a_f = θ_f + 1 / 128` and
      `p_f = 64 * a_f * (1 - κ) + 1 / 2`, the cylinder `t = θ_f` for
      `s ≤ p_f`, the ramp on `Icc p_f s₀` with `s₀ = p_f + 64 * a_f`,
      and the standard line `t = (s - 1) / 64` for `s ≥ s₀`. From
      `1 / 4 ≤ 1 - κ ≤ 1` and `1 / 128 < a_f ≤ 1 / 64`:
      `p_f ∈ Icc (5 / 8) (3 / 2)` and `s₀ ∈ Icc (9 / 8) (5 / 2)`.
    - *The sufficient form of the ramp leaves.* For every `T_θ` with
      `0 < θ ≤ 1 / 128`, `g_f` among them, at every `s ≥ 0`, not only on
      the ramp, `T_θ' + 2 * s * max T_θ'' 0 ≤ 13 / 64`, which is at most
      `1 - 2 * ε` for every `ε ≤ 3 / 8`. For `g_f`:
      `g_f' = F' / 64 ∈ Icc 0 (1 / 64)`, and
      `g_f'' = F'' / (4096 * a_f) ∈ Icc 0 (1 / (2048 * a_f))` is
      nonzero only for `s < s₀ ≤ 128 * a_f + 1 / 2 < 192 * a_f`, so
      `2 * s * max g_f'' 0 ≤ 3 / 16`; the same holds for every such
      `T_θ`, with the same constants. `g_f ≥ θ_f > 0`. Over `y`, with
      `φ = ρ ^ 2`, the left side is `max (φ'' / 2) (φ' / (2 * y))`.
    - *The bounds of a leaf*, for every `T_θ` with
      `θ ∈ Icc (γ_e ^ 2) (1 / 128)`, `g_f` among them, at every `y > 0`,
      in the form that `IsMarginLeafFamily` takes. Write `ρ = √(T_θ (y ^ 2))`.
      - *Margin* `1 / 3`, by `isShapeLevelMarginAt_rampLeafSq` (`u = 1`,
        `128 * a > 1`), the axis included.
      - *Slopes* `0 ≤ ρ' ≤ 1 / 2` and `ρ * ρ' ≤ y / 64`, so `G = 1`; and
        `ρ * |ρ''| ≤ 13 / 64`, so `B = 13 / 64`: *The bounds on each
        leaf* of the upper stretch, with nothing proved again.
      - *Log-slope.* `λ = s * T_θ' / T_θ`, as `2 * ρ * ρ' = 2 * y * T_θ'`.
        It is `0` on the cylinder; on the ramp it lies in
        `Icc 0 (5 / (128 * θ))`, as `T_θ ≥ θ`, `T_θ' ≤ 1 / 64` and
        `s ≤ 5 / 2`, so at most `5 / (128 * γ_e ^ 2)`; on the standard
        part it is `s / (s - 1) ∈ Ioc 1 9`, as there
        `s - 1 = 64 * T_θ ≥ 64 * a * (1 - κ) ≥ 1 / 8`. Each bound is
        absolute once `γ_e` is, and a power of `1 / γ`, as `γ ≤ γ_e / 2`;
        none depends on `δ₀`, `μ` or `ℓ`.
    - *The leaves of #12910 lie below.* For `τ ∈ Ioo τ_e τ_f`,
      `γ' ∈ Ioo γ_e (4 * γ_e / 3)`, and from the crossing on `Q τ` is
      `struweLineJoin δ' γ' ℓ'`, which is `√(y ^ 2 - 1) / 8` for
      `y ≥ y_* = √(1 + 16 * γ' ^ 2)` (*The formula* of #12886). As
      `0 ≤ ∂Q/∂y`, `Q τ y ≤ Q τ y_* = γ' / 2 < 2 * γ_e / 3` for
      `y ≤ y_*`. Every `T_θ` lies above both pieces: `T_θ ≥ θ` and
      `T_θ s ≥ (s - 1) / 64`, the bounds on each leaf of the upper
      stretch (#12800) with `A = θ + 1 / 128` and `u = 1`. So for
      `θ ≥ γ_e ^ 2`, with `D θ τ y = log (√(T_θ (y ^ 2)) / Q τ y)`:
      `D ≥ 0` everywhere, `D ≥ log (3 / 2)` for `y ≤ y_*`, and `D = 0`
      wherever both leaves are standard. A point of a leaf of #12910
      off its standard part with `λ ≤ 6 / 5` has `Y < ŷ_x + δ̂ / 4`, as
      `Y * q_Y ≥ 12` from the crossing on off the standard part, so
      `y < y_*`.
    - *Why part 2 can reach it.* In the terms of *The speed in `τ`* of
      #12910, with `τ u = log (u_c / u) / ε` and `ε = γ ^ 2 / 20` the
      label rate there, a family through the leaves of #12910 has speed
      `k = (λ - 1) / 2 + (1 / ε) * ∂(log Q)/∂τ` at each point. The end
      leaf asks for no inward motion anywhere: it lies above every leaf
      of #12910 on `Ioo τ_e τ_f`, and strictly above, by a factor
      `3 / 2` in radius, wherever such a leaf is not standard, in
      particular wherever `λ ≤ 6 / 5` off the standard part. So, as far as the speed goes, the
      log-linear motion `log Q_σ = log Q τ + χ σ * D θ_f τ` with `χ`
      rising from `0` to `1` has `∂(log Q_σ)/∂σ = χ' σ * D ≥ 0`
      everywhere and `≥ χ' σ * log (3 / 2)` at those points; with
      `χ' ≥ ε / log (3 / 2)` this gives `k ≥ 1 / 2` there, and
      `k ≥ (λ - 1) / 2 > 0` on the standard part, where `λ > 1`. The
      labels then run over a factor `3 / 2`, a fixed amount.
      This is a check of signs only: the log-linear motion does not
      keep a margin over the steep parts, and the margin of the leaves
      between is what #12976 designs. What the end leaf leaves to it is
      room: all the steep parts of the leaves of #12910 lie at radii
      below `2 * γ_e / 3`, under the cylinder `√θ_f = 2 * γ_e`, so
      #12976 may raise the leaf there and need not lower it anywhere; an
      inward term that its motion uses is then its own choice, and has
      to be a small multiple of `λ`, as in #12910.
    - *The hand-over.* A leaf that stops moving has speed
      `k = (λ - 1) / 2 < 0` on its cylinder, so #12976 cannot end on
      `g_f` at rest. It ends on the upper stretch instead: on an
      interval of parameters around the one where it reaches `g_f`, its
      leaves are `rampFamily (θ τ + 1 / 128) 1`, with `θ` running through
      `θ_f` inside `Icc (γ_e ^ 2) (1 / 128)`, where the bounds above
      hold. With `u = u_c * exp (-ε * τ)`, the condition `A' ≤ 0` of
      *What the dilation (#12796) can use where `m` vanishes* in the
      upper stretch, `u * θ' ≤ -(θ + 1 / 128)` in the label, reads
      `∂θ/∂τ ≥ ε * (θ + 1 / 128)`, and it gives the speed there,
      standard part included.
    - *What #12974 can use.* The leaf `g_f` is `rampLeafSq (θ_f + 1 / 128) 1`
      exactly, so it is not cut: the leaves of the upper stretch for `θ`
      near `θ_f` continue it, with margin `1 / 3`, `G = 1` and
      `B = 13 / 64`, and #12974 takes `θ₁ = θ_f` (*Fixing `θ₁`* in the
      lower stretch). *What depends on `θ₁`* then reads
      `Q ≥ √θ₁ = 2 * γ_e`.
    - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33 and
      4.34, with Proposition 4.30 for margins read off a shape. The
      choice of the end leaf and the comparison with the leaves of
      #12910 are this design's.
    - *Building issues*, in order, each with its blockers:
      - The sufficient form and the log-slope of the ramp leaves: for
        `θ ∈ Ioc 0 (1 / 128)`, at every `s ≥ 0`,
        `deriv T_θ s + 2 * s * max (deriv^[2] T_θ s) 0 ≤ 13 / 64`; the
        ranges of `p` and `s₀`; and the three bounds of the log-slope
        (`Surround/RampFamily.lean`),
        about 150 lines, blocked by the bounds building issue of the
        upper stretch (#12800).
      - The comparison of *The leaves of #12910 lie below*: for
        `τ ∈ Ioo τ_e τ_f`, `θ ≥ γ_e ^ 2` and `y > 0`,
        `Q τ y ≤ rampFamily (θ + 1 / 128) 1 y`, and
        `3 / 2 * Q τ y ≤ rampFamily (θ + 1 / 128) 1 y` for
        `y ≤ √(1 + 16 * γ' ^ 2)`, in a new file
        `Surround/RampAboveGrowth.lean` importing
        `Surround/GrowthProfile.lean` and `Surround/RampFamily.lean`,
        about 200 lines, blocked by the `growthProfile` and bounds
        building issues of #12910 (the pieces, the end leaf and
        `0 ≤ ∂G/∂Y`), by the `lineSqrtJoin` building issue of #12886
        and by the bounds building issue of the upper stretch (#12800).

  - *The slope raised to `1 / 2` at a growing scale (#13008).* The
    first stretch of the family of #12997, along the route of #13132
    (*The route: a long stretch at a growing scale*, in the sub-item of
    #13109 below): one explicit family of leaves `G τ Y` over `Y > 0`,
    in the variable of `P` as in the bottom
    (`Q τ y = G τ (ℓ̂₀ * y) / ℓ̂₀`). Up to a parameter `τ_g ∈ Ioo τ_e τ_f`
    it is the family of #12910. On a ramp `Icc τ_g τ_w` it stops `γ'` and
    starts a growth of the scale at the label rate `2`; from `τ_w` on it
    raises the square of the slope `d` of the line at a rate of at most
    `64 / 5` in labels, with the scale still growing and the height of
    the line held fixed, until `d = 1 / 2` at `τ_h`. The stretch is about
    `0.02` long in labels. Both parts of the leaf are designed here: the
    inner part (the cylinder, the raised lead-in, the crossing, the
    Struwe piece of `bendLeaf`, its join with the line) and the outer
    part (the line, continued past the radius `r_q / 2` by a convex
    quadratic piece, and joined by a smoothed minimum of radii to the
    fixed leaf `Θ_A`, which is the standard leaf from
    `√(1 + 16 * γ'_A ^ 2)` on). The earlier form of this item raised the
    slope at a fixed scale over a stretch of labels of order
    `γ_e ^ 2`, and left an outer part that continues its line by joins
    convex over `r` to #13109; *An obstruction* (#13109) below shows
    that no outer part of that form exists: the leaf of that form at
    `τ_h`, and any leaf with a line of slope `d ≥ 1 / 9` continued
    convexly, lies inside the leaf at `τ_g` by more than its label range
    allows. Write `F`, `κ`, `C_F` as in the item of the profile (#12719),
    and `Λ'`, `β`, `ξ₀`, `v`, `δ̂ = ℓ̂₀ * δ'`, `p`, `γ' p`, `a p`, `δ'_B`,
    `ℓ₁`, `d'`, `b'`, `D'`, `η'`, `μ`, `ε` and `γ_e` as in #12910 (with
    `d'`, `ℓ₁`, `b'`, `D'`, `η'` the functions of `γ'` of #12886, and
    `η' = D' * b' ^ 3 / 200`, so `η' ≤ 0.08 * d' ^ 4`). Write
    `I = struweShape 1 1 0`, `K d = exp (4 / d ^ 2)`, a function of the
    slope only, and, as the approving review of #12916 asks, the offset
    as a function of the slope, `Ψ d = d * K d - I (K d)`
    (`struweLineOffset`), so that the `Ψ γ'` of #12909 is `Ψ (d' γ')`.
    `Θ_{γ'} = lineSqrtLeafOverR γ'` and `w₀ γ' = η' * ℓ₁ / (10 * D')` are
    those of `lineSqrtJoin` (#12886), and `S y = √(y ^ 2 - 1) / 8`. The
    variable `λ` is `λ y = y * ∂(log Q)/∂y` of #12975, which is
    `Y * q_Y` at `Y = ℓ̂₀ * y` with `q = log (G τ)`; the bounds of #12909
    and #12494, stated in the variable of `Q`, are read in `Y` through
    the fixed rescaling `ℓ̂₀` (`IsShapeLevelMarginAt.shapeGraphOverR_rescale`).
    The names of the earlier form that had a second meaning nearby (its
    `γ_s`, `K` of `τ`, `G` for the slope bound, `s` for the ramp, `Φ`,
    `x₁`) are not used: the ramp is `ν`, the stopped direction `γ_⋆`,
    and the slope bound `B_A = 2 / γ'_A`.
    - *Why this shape.* `bendLeaf δ ℓ d` is designed for every
      `0 < d ≤ 1 / 2` under `82 * K d * δ ≤ ℓ * d ^ 3` (*The pieces* of
      #12494), and that hypothesis gets easier as `d` grows, since `K`
      falls and `d ^ 3` grows; it gets so much easier that the scale can
      grow at the same time. By the sharp bound of *The inward motion
      under `k ≥ 0`* below, a stretch of label length `υ` lets its leaves
      lie inside the leaf at `τ_g` by the dilation `exp (υ / 2)`, and a
      line of slope `d` needs a run of order `d ^ 2 / 64` to stay
      outside it (*The route*, below). So the slope rises slowly in
      labels, at a rate of `d ^ 2` that the comparison below allows. A
      slow slope no longer gives the cylinder its gain; the scale does
      instead, as in #12910: `γ'` cannot simply stop, since a leaf at
      rest has `k = (λ - 1) / 2 < 0` on its cylinder, so the stop of
      `γ'` and the start of the growth of the scale share one ramp, on
      which the two gains add up to at least `2`. The height of the line
      does not have to fall: no radius of the line has to move outward,
      as the comparison with the leaf at `τ_g` follows from `k ≥ 0`. The
      line keeps a margin only up to the radius `θ * ℓ * d ^ 3`
      (`isShapeLevelMarginAt_linear`), while it meets the standard leaf
      at a radius of order `d / 32`, larger than `ℓ * d ^ 3` for slopes
      up to about `0.18`; so past `r_q / 2` it is continued by a convex
      quadratic piece, with a margin of order `d ^ 2` at every radius,
      until the join with `Θ_A`.
    - *Where the join lies.* At the start `δ' = δ'_B γ'_A`, so
      `2 * K d₀ * δ' = ℓ₁ γ'_A * d₀ ^ 3 / 82`, and as long as the
      hypothesis of `bendLeaf` holds with the factor `1.999` (*The
      ranges*), the join of the Struwe piece with the line lies at radii
      at most `21 * K (d τ) * δ' / 10 ≤ ℓ_⋆ * d ^ 3 / 78`, below
      `r_q / 4 = ℓ_⋆ * d ^ 3 / 16`, where *The formula* switches to the
      quadratic piece, which is the line up to `r_q / 2`. So the two
      descriptions of `H` in *The formula* do not overlap: from the
      radius `2 * K d * δ'` to `r_q / 2`, `H` is the line. The leaf is
      `H` up to the split of *The formula*, at the radii
      `Icc (r_q / 16) (r_q / 8)` of the line, and `Θ_{γ_⋆}` may have
      weight only beyond it, on the line or on the quadratic piece.
    - *Where the start uses the line.* The leaves of #12910 use their
      line only up to a small radius: from the line on, the leaf at the
      progress `p` is `lineSqrtJoin γ' ℓ₁` (#12886), and as
      `Θ_{γ'} y ≤ (y - 1) / D'` and `d' = D' / 2`, its line has weight
      `0` beyond the radius `11 * η' * ℓ₁ / (10 * d') = 11 * ℓ₁ * b' ^ 3 / 1000`,
      at most `0.088 * ℓ₁ * d' ^ 3`, below `r_q / 2 = ℓ₁ * d' ^ 3 / 8`
      (proved once, from `smoothedMin_eq_right` with the bounds of
      `lineSqrtJoin`, in the sixth building issue below). Beyond `r_q / 2`
      the quadratic piece lies at least `w₀` outside `Θ_{γ'}`: at the
      height of the radius `r`, `ψ = lineSqrtLeaf γ'` exceeds
      `1 + D' * r`, and `1 + D' * (r - w₀)` exceeds the height of the
      quadratic piece, which is at most
      `ℓ₁ + d' * r + max 0 (r * (r - r_q) / ℓ₁) + w₁ / 2`, by at least
      `d' * r - 1.1 * η' * ℓ₁ - max 0 (r * (r - r_q) / ℓ₁) - w₁ / 2`, which
      is at least `0.029 * ℓ₁ * d' ^ 4` at `r = r_q / 2` and grows up to
      `r = ℓ₁ * d' / 2`; beyond `d' / 28` the comparison is with `S`, as
      in *Where it has weight* below. So on all of `Iic τ_w`, where the
      slope is `d' γ_⋆`, the quadratic piece has no weight, and the outer
      part is `lineSqrtJoin γ_⋆ ℓ_⋆` exactly (*The start*). No outward
      motion of the line is needed, so the drop of the height and the
      radius `r_g` of the earlier form go, with the notes of the
      approving review of #13098 on them.
    - *The constants.* `τ_e` and `τ_f` of #12910 become the definitions
      `growthEndParam` and `growthTopParam`, with `_def` lemmas, and
      `τ_g = τ_e + γ_e / (6 * ε * μ)`, the parameter where
      `γ' (p τ_g) = 7 * γ_e / 6`. Write `Λ'_g` and `β_g = Λ'_g / 2` for
      the values of `Λ'` and `β` at `τ_g` (on `Ici τ_e` the cap of #12910
      holds, `β = Λ' / 2` and `ξ₀ = √Λ'`). The ramp has the length
      `w = 1 / (260000 * β_g * ε)`, and `τ_w = τ_g + w`;
      `γ'_A = 7 * γ_e / 6 + ε * μ * κ * w ∈ Ioo (7 * γ_e / 6) (5 * γ_e / 4)`,
      as `ε * μ * κ * w ≤ μ / (260000 * β_g) ≤ γ_e ^ 2`
      (`β_g ≥ 1 / (3 * γ_e ^ 2)`, as `Λ'_g ≥ 4 / d' ^ 2`) and
      `γ_e ≤ 1 / 200`. Then `d₀ = d' γ'_A`, `ℓ₁A = ℓ₁ γ'_A`,
      `δ'_A = δ'_B γ'_A`, `Θ_A = Θ_{γ'_A}` and `w₀A = w₀ γ'_A`; and
      `d₀ ≤ 21 * γ'_A / 10 ≤ 21 / 1600 ≤ 1 / 50`, from
      `γ'_A < 5 * γ_e / 4 ≤ 1 / 160` and `dd'/dγ' ≤ 21 / 10`.
    - *The schedules*, in a new file `Surround/SlopeProfile/Basic.lean`,
      importing `Surround/GrowthProfile.lean`, `Surround/BendLeaf.lean`
      and `Surround/LineQuadLeaf.lean`, each a declaration with its
      `_def` lemma:
      - the ramp `ν τ = F ((τ - τ_g) / w)` (`slopeRamp`), which is `0` on
        `Iic τ_g` and `(τ - τ_g) / w - κ` on `Ici τ_w`;
      - the stopped progress `p_⋆ τ = p τ - ε * μ * w * ν τ`
        (`slopeStopProgress`), so that
        `∂p_⋆/∂τ = ε * μ * (1 - F' ((τ - τ_g) / w)) ∈ Icc 0 (ε * μ)`,
        `p_⋆ = p` on `Iic τ_g`, and `p_⋆` is constant on `Ici τ_w`, where
        `γ' (p_⋆ τ) = γ'_A`. Write `γ_⋆ τ = γ' (p_⋆ τ)` (`slopeStopDir`),
        `d_⋆ = d' γ_⋆` and the height `ℓ_⋆ = ℓ₁ γ_⋆`, which is `ℓ₁A` on
        `Ici τ_w`;
      - the scale
        `δ' τ = δ'_B γ_⋆ * exp (-a (p_⋆ τ) + 2 * ε * w * ν τ)`
        (`slopeScale`), that of #12910 at the progress `p_⋆` times the
        factor `exp (2 * ε * w * ν τ)`, which is `1` on `Iic τ_g` and
        `exp (2 * (υ τ - ε * w * κ))` on `Ici τ_w`, with
        `υ τ = ε * (τ - τ_g)` the label run from `τ_g`;
      - the slope `d τ = √(d_⋆ ^ 2 + (64 / 5) * ε * w * F ((τ - τ_w) / w))`
        (`slopeOfParam`), which is `d_⋆` on `Iic τ_w`, so
        `0 ≤ (1 / ε) * ∂(d ^ 2)/∂τ ≤ 64 / 5` on `Ici τ_w` and
        `d ^ 2 - d₀ ^ 2 ≤ 64 * υ' / 5` with `υ' = ε * (τ - τ_w)`;
      - the quadratic piece: `b τ = d - d ^ 3 / 4` and
        `r_q τ = ℓ_⋆ * d ^ 3 / 4`, so that `Q_d r = ℓ_⋆ + b * r + r ^ 2 / ℓ_⋆`
        is the `Q` of `isShapeLevelMarginAt_quadratic` with `c = 2`, and
        `L r - Q_d r = r * (r_q - r) / ℓ_⋆` for the line
        `L r = ℓ_⋆ + d * r`;
      - `ŷ_x τ = ℓ̂₀ * (ℓ_⋆ + δ' * (Ψ d + I (exp (1 / 9))))` (the `y_x` of
        #12909 at the slope `d`, from the function of `d` of the second
        building issue below), `ŷ_h = ŷ_x - 4 * δ̂`, and `β`, `ξ₀`, `v` of
        #12910 with `Λ' = log (1 / δ')`;
      - the end `τ_h` (`slopeHalfParam`), where `d τ_h = 1 / 2`:
        `τ_h = τ_w + w * κ + 5 * (1 / 4 - d₀ ^ 2) / (64 * ε)`, as
        `F x = x - κ` on `Ici 1`.
      Every schedule is smooth in `τ` (`d_⋆ > 0`, and `F` is smooth).
    - *The ranges*, for `τ ∈ Icc τ_g τ_h`. `d ∈ Icc d_⋆ (1 / 2)` and
      `γ_⋆ ∈ Icc (7 * γ_e / 6) γ'_A`. The run is
      `υ τ_h = 5 * (1 / 4 - d₀ ^ 2) / 64 + ε * w * (1 + κ) ≤ 5 / 256 + 2 * ε * w ≤ 0.0196`,
      using `κ ≤ 3 / 4` (from `F'' ≤ 2`), so the range of labels grows
      by at most `0.0196`. The scale is admissible with the factor `2`
      of #12910 kept up to `1.999`:
      `82 * K d * δ' ≤ ℓ_⋆ * d ^ 3 / 1.999`. On the ramp `d = d_⋆` and
      this is `exp (2 * ε * w * ν) ≤ 2 / 1.999`, as
      `ε * w ≤ 3 * γ_e ^ 2 / 260000`. On `Ici τ_w`,
      `K d / K d₀ = exp (-4 * (d ^ 2 - d₀ ^ 2) / (d ^ 2 * d₀ ^ 2))`, and
      `4 * (64 / 5) / (d ^ 2 * d₀ ^ 2) ≥ 2` for `d ≤ 1 / 2`, so the factor
      of the scale beyond `exp (2 * ε * w)` is outweighed by the fall of
      `K`; the factor `exp (2 * ε * w * (2 - κ)) ≤ exp (4 * ε * w)` that
      is left for small `(τ - τ_w) / w`, where `F ((τ - τ_w) / w)` is
      still small, is of order `γ_e ^ 2 / 10 ^ 5` and absorbed by `1.999`.
      The scale grows by at most `exp (2 * υ τ_h) ≤ 1.04`, and
      `β = Λ' / 2` falls by at most `υ τ_h ≤ 0.02`, a relative change of
      order `γ_e ^ 2`; `β ∈ Icc 1 (ξ₀ ^ 2)`, `2 * β ≤ Λ'`,
      `(ξ₀ + 2) * δ̂ ≤ 1 / 100` and `β ≤ β_g` hold as in #12910. As
      `δ' * Ψ d ≤ δ' * d * K d ≤ ℓ_⋆ * d ^ 4 / 82`,
      `ŷ_x - ℓ̂₀ * ℓ_⋆ ≤ ℓ̂₀ * ℓ_⋆ * d ^ 4 / 80`, and
      `ŷ_h ∈ Icc (49 / 50) (101 / 100)`. The margin chain for the bounds
      below: `d ≥ d_⋆ ≥ 63 * γ_⋆ / 32` and `γ_⋆ ≥ γ_e ≥ γ`.
    - *The formula*, in `Surround/SlopeProfile/Basic.lean`. The inner
      part is
      `H τ Y = smoothedMin (δ̂ / 100) (raisedLead δ̂ ŷ_h ŷ_x ξ₀ β v Y) (ℓ̂₀ * bendLeaf δ' ℓ_⋆ d (Y / ℓ̂₀))`
      on `Iic (ℓ̂₀ * (ℓ_⋆ + d * r_q / 2))`, and the line continued by the
      quadratic piece,
      `H τ Y = ℓ̂₀ * lineQuadLeafOverR ℓ_⋆ d 2 r_q (Y / ℓ̂₀)`, on
      `Ici (ℓ̂₀ * (ℓ_⋆ + d * r_q / 4))`; on the overlap both are the line
      `Y = ℓ̂₀ * (ℓ_⋆ + d * r)` (*Where the join lies*, and the lead-in has
      no weight there). The leaf `slopeProfile δ₀ α γ ℓ μ γ_e τ Y` is
      `H τ Y` on `Iic (ℓ̂₀ * ℓ_⋆ * (1 + d̄ ^ 4 / 32))`,
      `smoothedMin (ℓ̂₀ * w₀ γ_⋆) (H τ Y) (ℓ̂₀ * Θ_{γ_⋆} (Y / ℓ̂₀))` on
      `Icc (ℓ̂₀ * ℓ_⋆ * (1 + d̄ ^ 4 / 64)) (3 * ℓ̂₀)`, and
      `ℓ̂₀ * Θ_{γ_⋆} (Y / ℓ̂₀)` on `Ici (2 * ℓ̂₀)`, with
      `d̄ = min d (1 / 2)` (so `d̄ = d` on this stretch; the cap is for
      #13009), every schedule written out, and `slopeProfile_def`. The
      third description is needed: `Q_d` grows like `r ^ 2` and rises
      above `S` again near the radius `7`, so without it the leaf would
      leave the standard leaf at heights of order `50`. On
      `Icc 2 3`, in `y`, `Θ_{γ_⋆} y ≤ √(y ^ 2 - 1) / 8 ≤ 0.36`, while
      the radius of `H` exceeds `0.4`, since
      `lineQuadLeaf ≤ max L Q_d + w₁ / 2 < 2` at the radius `0.4` for
      every `d ≤ 31 / 20`; so there the smoothed minimum is `Θ_{γ_⋆}`
      (`smoothedMin_eq_right`), and the last two descriptions agree. The overlap of the first two is the line at the radii
      `Icc (r_q / 16) (r_q / 8)`, past the Struwe join and below
      `r_q / 4`, and there `Θ_{γ_⋆}` has no weight (*The split*), so the
      two descriptions agree. The smoothed minimum is not used below the
      split, since `Θ_{γ'} y = (y - 1) / D' ≤ 0` for `y ≤ 1`, so it would
      give radii `≤ 0` on the cylinder and the lead-in. Here
      `lineQuadLeaf ℓ d c x`, over `r`, in a new file
      `Surround/LineQuadLeaf.lean`, is the join of the line
      `L r = ℓ + d * r` with `Q r = ℓ + b * r + c * r ^ 2 / (2 * ℓ)`,
      `b = d - c * x / (2 * ℓ)`, which crosses `L` at `x`: it is `L` on
      `Iic (x / 2)` and `smoothedMax (c * x ^ 2 / (16 * ℓ)) (L r) (Q r)`
      on `Ici (x / 4)`, so it is `Q` on `Ici (2 * x)`, as
      `L - Q ≥ 3 * c * x ^ 2 / (32 * ℓ)` on `Icc (x / 4) (x / 2)` and
      `Q - L ≥ c * x ^ 2 / ℓ` on `Ici (2 * x)`. It is convex
      (`iteratedDeriv_two_smoothedMax_nonneg`) with slope at least
      `b > 0`, so its inverse `lineQuadLeafOverR ℓ d c x` over `y` is a
      smooth increasing bijection, smooth in `(ℓ, d, y)` as in the issue
      "`lineSqrtLeaf` in its slope parameter" of #12886. With `ℓ = 1`
      and the constants of `lineSqrtLeaf`, this is its join of `L` and
      `Q`; that building issue may use it if it is not built first. At
      `c = 2`, `x = r_q` the width is `w₁ = r_q ^ 2 / (8 * ℓ_⋆)`. The
      pieces of the inner part, with `ŷ_x`, `ŷ_h`, `δ̂` of this item,
      are those of #12910 up to the line: the cylinder on
      `Icc 0 (1 / 8)`, the raised lead-in up to `ŷ_x - δ̂ / 4`, the
      crossing on `Icc (ŷ_x - δ̂ / 4) (ŷ_x + δ̂ / 4)`, and then the Struwe
      piece, its join with the line of width `K d * δ' / 10`, and the
      line from the radius `2 * K d * δ'` on. The crossing is that of
      #12910, as `bendLeaf δ' ℓ_⋆ d` is at least `κ₀ * δ'`, a Struwe
      piece of scale `δ'` near `y_x` with its point of slope `1 / 3`
      there, and of log-slope at most `8 / (d * K d * δ') ≤ 1 / (2 * δ')`
      beyond it (`d * K d ≥ 16` for `d ≤ 1 / 2`). The formula is the same
      at every slope: for `d ≥ 0.42` the region where the join over `y`
      has weight lies inside `Icc (0.146 * r_q) (0.854 * r_q)`, where
      `L - Q_d ≥ w₁` and `lineQuadLeaf` is the line (*Where it has
      weight*), so near `d = 1 / 2` the leaf is the line joined to
      `Θ_A`, and #13009 may continue the formula or drop `Q_d` past `τ_h`
      with no change of the leaves.
    - *The split.* At the line radius `r ∈ Icc (r_q / 16) (r_q / 8)`,
      `r + w₀ ≤ Θ_{γ_⋆} (ℓ_⋆ + d * r)`, so `smoothedMin_eq_left` gives
      `H` there. With `ψ = lineSqrtLeaf γ_⋆`, `D = D' γ_⋆` and
      `s = r + w₀`, this is `ψ s ≤ ℓ_⋆ + d * r`, as `Θ_{γ_⋆}` is the
      inverse of the increasing `ψ`. Two upper bounds on `ψ` serve:
      `ψ s ≤ 1 + D * s + 65 * s ^ 2 / 4 + w₁ / 2` on `Icc 0 (γ_⋆ / 8)`
      (from `ψ ≤ max L Q + w₁ / 2` there, with the `L`, `Q` and `w₁` of
      `lineSqrtLeaf`), and `ψ s ≤ 1 + 16 * γ_⋆ * s + 32 * s ^ 2` for
      every `s ≥ 0` (the chord of the convex `ψ` on `Icc 0 (γ_⋆ / 2)`, as
      `ψ (γ_⋆ / 2) = √(1 + 16 * γ_⋆ ^ 2)`, and
      `√(1 + 64 * s ^ 2) ≤ 1 + 32 * s ^ 2` beyond). With
      `ℓ_⋆ - 1 = ℓ_⋆ * η' ≥ η' ≥ D ^ 4 / 205` and
      `D * w₀ = η' * ℓ_⋆ / 10`, write `d = t * D`; on the ramp
      `t = 1 / 2`, and from `τ_w` on `t` rises from `1 / 2`.
      - For `d < 32 * γ_⋆`, `s ≤ γ_⋆ / 8` and the first bound asks
        `(D - d) * r + D * w₀ + 65 * s ^ 2 / 4 + w₁ / 2 ≤ ℓ_⋆ - 1`. For
        `t ≤ 1` the first term is at most
        `(1 - t) * t ^ 3 * ℓ_⋆ * D ^ 4 / 32 ≤ 0.0033 * D ^ 4 ≤ 0.68 * η'`
        (largest at `t = 3 / 4`), the second at most `0.11 * η'`, and the
        others of order `D ^ 6`: so the slack is at least `0.2 * η'`.
        This is the case where the line crosses the linear part of
        `Θ_{γ_⋆}`, at `r = (ℓ_⋆ - 1) / (D - d)`, which stays above
        `r_q / 8 + w₀` (it is at least about `3.6` times the radius of
        the Struwe join, the least at `t = 3 / 4`). For `t ≥ 1` the first
        bound asks `65 * s ^ 2 / 4 + w₁ / 2 + d * w₀ ≤ (ℓ_⋆ - 1) + (d - D) * s`:
        `(d - D) * s` covers the quadratic term once `t ≥ 1.44` (as
        `D ≤ 1 / 25`), below that the quadratic term is at most
        `0.05 * η'`, and `d * w₀ ≤ 0.82 * η'` as `t ≤ 8.13`.
      - For `d ≥ 32 * γ_⋆`, the second bound asks
        `32 * s ^ 2 + d * w₀ ≤ (ℓ_⋆ - 1) + (d - 16 * γ_⋆) * s`, and
        `d - 16 * γ_⋆ ≥ d / 2`, `32 * s ≤ 0.2501 * d + 32 * w₀` (as
        `d ≤ 1 / 2`) and `w₀ ≤ 0.031 * γ_⋆ ^ 3 ≤ s / 10 ^ 4` give it.
      The same bounds at `t = 1 / 2` hold up to the radius
      `1.7 * η' / D`, past `3 * η' * ℓ_⋆ / (8 * d_⋆)`, where the join of
      `lineSqrtJoin γ_⋆ ℓ_⋆` begins.
    - *The start.* On `Iic τ_g`, `ν = 0`, so `p_⋆ = p`, `d = d' γ'`,
      `ℓ_⋆ = ℓ₁ γ'` and `δ'` is that of #12910; as
      `struweLineJoin δ' γ' ℓ'` is `bendLeaf δ' ℓ' d'` on
      `Iic (ℓ₁ * (1 + η' / 2))` and `lineSqrtJoin γ' ℓ'` on
      `Ici (ℓ' + 2 * d' * K' * δ')` (#12909), the quadratic piece has no weight
      (*Where the start uses the line*), the split lies where
      `lineSqrtJoin γ' ℓ₁` is its line (`d' ^ 4 / 32 ≤ η' / 2`), and
      `Θ_{γ'}` has no weight on that line from the split up to where its
      join begins (*The split*), and from the height `2` on
      `lineSqrtJoin γ' ℓ₁` is `Θ_{γ'}`, as is the leaf (*The formula*),
      `slopeProfile δ₀ α γ ℓ μ γ_e τ Y = growthProfile δ₀ α γ ℓ μ γ_e τ Y`
      for `τ ≤ τ_g` and every `Y > 0` (`slopeProfile_eq_growthProfile`).
      So on `Ioo τ_e τ_g` the family is that of #12910 exactly, the outer
      part included. On the ramp the outer part is
      `lineSqrtJoin γ_⋆ ℓ_⋆`, that of #12910 at the progress `p_⋆`.
    - *Smoothness.* `slopeProfile` is smooth in `(τ, Y)` on
      `Ioo (τ₁ - 1 / 2) τ_h ×ˢ Ioi 0`: `raisedLead` as in #12910,
      `bendLeaf δ ℓ d R` in `(δ, ℓ, d, R)` on
      `Ioi 0 × ℝ × Ioo 0 (1 / 2) × ℝ` (#12909), `lineQuadLeafOverR` in
      `(ℓ, d, y)`, `Θ_{γ'}` and `w₀` in `γ'` (#12886), the schedules
      above, the two descriptions of `H` agreeing on their overlap, and
      so the first two of the leaf (*The split*) and the last two
      (*The formula*), the split heights continuous in `τ`, and
      the widths `δ̂ / 100`, `K d * δ' / 10`, `w₁` and `ℓ̂₀ * w₀ γ_⋆` smooth
      and positive. At `τ_h` the pieces hold, as `bendLeaf` is designed
      at `d = 1 / 2`; smoothness across `d = 1 / 2` is that of #13009.
    - *The outer part*, from the radius `r_q / 4` on: `lineQuadLeaf` over
      `r`, then, from the split on, over `y` the smoothed minimum with
      `Θ_{γ_⋆}` of the fixed width `w₀ γ_⋆` (fixed from `τ_w` on). The
      join over `y` is stated
      with the general lemmas on `smoothedMin` (`smoothedMin_eq_right`,
      `deriv_smoothedMin_weighted`,
      `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin_of_imp`), not
      through `sqrtJoinFamily`, whose lemmas take the inner leaf to be a
      line on the join, while for `d < 0.42` the join can lie on `Q_d`.
      - *Where it has weight.* With `ℓ = ℓ_⋆ ≥ 1`,
        `Q_d ^ 2 - 1 - 64 * r ^ 2` is
        `ℓ ^ 2 - 1 + r * (2 * ℓ * b - (62 - b ^ 2 - 2 * b * r / ℓ - r ^ 2 / ℓ ^ 2) * r)`,
        at most `3 * η' + r * (2.0001 * d - 61.73 * r)` for `d ≤ 1 / 2`
        and `r ≤ 1 / 50`, so `Q_d < S ≤ Θ_{γ_⋆}` in height from
        `r = d / 30.8` on (`lineSqrtLeaf γ' ≥ S`, piece by piece by
        `max_le_smoothedMax`, with `L ≥ S` on `Iic (x / 2)` and `Q ≥ S`
        on `Icc (x / 4) (γ' / 8)` for the pieces of `lineSqrtLeaf`). The
        line meets `S` at the radius
        `r_x = (ℓ * d + √(ℓ ^ 2 * d ^ 2 + (64 - d ^ 2) * (ℓ ^ 2 - 1))) / (64 - d ^ 2)`,
        and as `ℓ ^ 2 - 1 ≤ 3 * η' ≤ 0.24 * d₀ ^ 4 ≤ 0.24 * d₀ ^ 2 * d ^ 2`,
        small against `d ^ 2`, `r_x ≤ 2.1 * d / (64 - d ^ 2) ≤ d / 29.4`;
        `L < S` from `r_x` on. With the widths, the join over `r` has
        weight only on radii up to `d / 28`, at heights up to `1.01`. As
        `r_q` grows like `d ^ 3` and `r_x` like `d`,
        `11 * r_x / 10 < 0.854 * r_q` once `d ^ 2 * (64 - d ^ 2) > 10.82`,
        so from `d = 0.42` on `Q_d` has no weight.
      - *Its margin.* `L` needs one only where `Q_d ≤ L + w₁`, so on
        `Ioc 0 (2 * r_q)`, where `isShapeLevelMarginAt_linear` with
        `θ = 1 / 2` gives `d ^ 2 / (4 * (1 + d ^ 2)) ≥ d ^ 2 / 5`. `Q_d`
        has `min 1 (b ^ 2) / 4 = b ^ 2 / 4 ≥ d ^ 2 / 5` at every `r > 0`
        (`isShapeLevelMarginAt_quadratic`), so `lineQuadLeaf` has
        `d ^ 2 / 5` (`isShapeLevelMarginAt_shapeGraph_smoothedMax_of_imp`).
        `Θ_{γ_⋆}` has `b' ^ 2 / 65` at `γ_⋆`, and the join over `y`
        keeps the smaller margin, capped by `1 / (2 * (1 + G₁ ^ 2))`,
        with `G₁ = 1.01 / d_⋆` the bound on the slopes over `y` there. As
        `d ≥ d_⋆ ≥ b' / 2`, the outer part has the margin
        `b' ^ 2 / 65 ≥ γ ^ 2 / 13` at every radius, that of
        `lineSqrtJoin γ_⋆ ℓ_⋆`.
    - *The lead-in in translation.* At fixed `δ̂`, `ξ₀`, `β`, `v`, move
      `ŷ_h` and `ŷ_x = ŷ_h + 4 * δ̂` together by `c`. Substituting
      `z ↦ z + c` in the integral of `raisedLead`,
      `∂(log L)/∂c = -ω_β Y - ∫ z in Y..ŷ_x, 8 * F'' (8 * z - 1) / g_β z`,
      as `g_β` depends on `ŷ_h - z` only. Both terms are `≤ 0` at every
      `Y`, so `L` rises when `ŷ_h` falls, on `Icc (1 / 8) (1 / 4)` too,
      where #12910 bounds only the size, which is at most `ω_β + 2`
      there.
    - *The speed.* For `k = (λ - 1) / 2 + (1 / ε) * ∂(log G)/∂τ`, as in
      #12910 and #12975, and `∂(log G)/∂τ` the sum of the terms of
      #12910 at the progress `p_⋆` (weighted by `1 - F' ((τ - τ_g) / w)`,
      as `∂p_⋆/∂τ` is), the added growth of the scale at the label rate
      `2 * F' ((τ - τ_g) / w)`, and the growth of `d ^ 2` at the label
      rate `(64 / 5) * F' ((τ - τ_w) / w)` at most:
      - *Where `λ ≤ 6 / 5`*, on the cylinder and the lead-in, in
        `Iic ŷ_h`: `∂(log L)/∂(log δ̂) ≥ 1` (*The scale* of #12910), so
        the stopped `γ'` and the scale give at least
        `4 * (1 - F') + 2 * F' ≥ 2`. Against it, the scale lifts `ŷ_h` at
        the rate `2 * ε * (ŷ_x - 4 * δ̂ - ℓ̂₀ * ℓ_⋆) ≤ ε * ℓ̂₀ * ℓ_⋆ * d ^ 4 / 40`,
        which costs at most `2` times that rate on `Icc (1 / 8) (1 / 4)`
        and `5 * λ / 4` times it beyond (*The translation* of #12910),
        under `0.01` and `0.01 * λ` for `d ≤ 1 / 2`; the slope lowers
        `ŷ_x` (`dΨ/dd < 0`), which raises the lead-in (*The lead-in in
        translation*). So `k ≥ (λ - 1) / 2 + 1.98 ≥ 1 / 2` there, and
        `k ≥ λ / 14` on the rest of the lead-in, as in #12910.
      - *The cost of the growing scale* past the lead-in, at the rate
        `2`: on the Struwe piece, at a fixed radius `r = x * δ'`, it
        raises the height by `δ' * (Ψ d + I x - x * I' x) ≤ δ' * d * K d`
        per unit of `log δ'` (the bracket falls in `x` and vanishes at
        `x = K d`), so it costs at most
        `2 * δ' * d * K d / y ≤ d ^ 4 / 82 ≤ 0.001` times `λ`; on the join
        of the Struwe piece with the line, besides the weighted mean of
        the two, the width `K d * δ' / 10` grows, which lowers the radius
        by at most half its growth, at most `1 / 4` against
        `λ ≥ 1 / d ^ 3 ≥ 8`, so at most `λ / 32`; on the crossing the
        width `δ̂ / 100` costs as in #12910; the line and `Θ_A` do not
        depend on `δ'`. On the ramp these are weighted by `F'` and the
        terms of #12910 by `1 - F'`, so the total inward term stays
        within the `λ / 4` of #12910, and `k ≥ λ / 5` from the crossing
        on, as there.
      - *The slope* from `τ_w` on: on the Struwe piece it moves the
        piece to smaller `y` (`∂Y/∂d = δ' * Ψ' d ≤ 0`, with
        `Ψ' = K * (1 - 4 / d ^ 2)`), outward; on its join, the line
        argument moves inward at the rate
        `(1 / ε) * ∂(log d)/∂τ ≤ 6.4 / d ^ 2`, against
        `λ ≥ 78 / d ^ 4` there, so at most `λ / 48`, and the width
        `K d * δ' / 10` falls with `d` (`dK/dd = -8 * K / d ^ 3`), which
        raises it (#12909).
      - *On the line and the outer part*, as in *The line and its speed*
        and *Its speed* of *The route*: on the line
        `k = (ℓ_⋆ / 2) / (d * r) - (1 / ε) * ∂(log d)/∂τ ≥ λ / 5`, with
        `λ ≥ 26.7 / d ^ 2 ≥ 11` where it has weight; on `Q_d`, `L` and
        their join over `r`, `k - λ / 5 = N / (ρ * χ')` with
        `N ≥ 0.069 - (1 / ε) * ∂w₁/∂τ`, where the width `w₁` moves with
        `τ` through `d`, the derivative in `τ` uses
        `contDiffAt_smoothedMax` with a varying width, and the
        derivative of `smoothedMax` in its width is at most `1 / 2`
        (`(f s - s * f' s) / 2 ≤ 1 / 2` for `f = smoothedAbs 1`, from
        `smoothedMax_eq_mul_smoothedMax_one`), so
        `(1 / ε) * ∂w₁/∂τ ≤ 0.3 * d ^ 4 ≤ 0.02`; across the join over
        `y`, of width fixed from `τ_w` on, `ρ * (k + 1 / 2)` is the
        weighted mean of the `ρᵢ * (kᵢ + 1 / 2)`
        (`deriv_smoothedMin_weighted`, in `y` and in `τ`) and `ρ ≤ ρᵢ`,
        so `k ≥ λ / 5` there too; `Θ_A` is at rest, with
        `k = (λ - 1) / 2 ≥ λ / 5` wherever `λ ≥ 5 / 3`, which holds on
        it up to `y = 1.5`, beyond which it is the standard part. On the
        ramp the outer part is that of #12910, with its bounds.
      From above, the new terms add at most `C * β_g * (1 + λ) / d_⋆ ^ 6`
      with `C` absolute, through `1 / (ε * w) = 260000 * β_g`: on the
      lead-in from the translation, on the Struwe piece and its join
      from `∂Y/∂d` and the widths, on the line from
      `(1 / ε) * ∂(log d)/∂τ ≤ 6.4 / d ^ 2`. As `d_⋆ ≥ d' γ_e` and
      `β_g ≤ 1 / γ_e ^ 2`, this is a power of `1 / γ_e`, an absolute
      constant once `γ_e` is, and so a power of `1 / γ`.
    - *Second derivatives.* The ramps add `ν'' = F'' / w ^ 2`, so
      `(1 / ε) ^ 2 * ∂²(log δ')/∂τ²` and `(1 / ε) ^ 2 * ∂²(d ^ 2)/∂τ²` are
      at most `26 / (ε * w) ≤ 7 * 10 ^ 6 * β_g` beyond the terms of
      #12910, and `(1 / ε) ^ 2 * ∂²p_⋆/∂τ² ≤ 2 * μ / (ε * w)`; in the
      slope, `Ψ'' d = 32 * K / d ^ 5`; on the Struwe piece the formulas of
      #12909 with `d` for `γ'` (`dd'/dγ' = 1`) give the derivatives in
      `d` relative to `ρ` and `∂ρ/∂y`; on `lineQuadLeaf` the terms
      `(χ₁' - χ₂') ^ 2 / w₁` (`abs_iteratedDeriv_two_smoothedMax_sub_le`),
      with slopes that differ by at most `4 * r_q / ℓ_⋆` on the join,
      at most `128 / ℓ_⋆`, and the derivatives of `b`, `r_q`, `w₁` in
      `d`, polynomial; on the join over `y`, `B_A ^ 2 / w₀A`. So
      `(1 / ε) ^ 2 * ∂²(log G)/∂τ²` and `(1 / ε) * Y * ∂²(log G)/∂τ∂Y`
      are within a power of `1 / γ_e` of `k ^ 2 + 1`, uniformly in `δ₀`.
    - *The margin* `γ ^ 2 / 13` on every leaf, at every `Y`, the axis
      included: `1 / 2` on the cylinder and `1 / 30` on the lead-in, as
      in #12910 (the ranges above are those of its lead-in); the
      crossing by `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin` with
      slopes at most `2 / 3`; from `ŷ_x + δ̂ / 4` to the split the margin
      `d ^ 2 / 50` of `bendLeaf` at every `R` with
      `bendLeaf δ' ℓ_⋆ d R ≤ ℓ_⋆ * d ^ 3 / 2` (*Margins* of #12494); and
      beyond the split the outer part as in *Its margin*, where `L` is
      also the line wherever `Θ_{γ_⋆}` has weight below `r_q / 2`.
      `d ^ 2 / 50 ≥ d₀ ^ 2 / 50 ≥ γ'_A ^ 2 / 13 ≥ γ ^ 2 / 13`
      on `Ici τ_w`, and with `γ_⋆` for `γ'_A` on the ramp. Of the shape
      alone: on the Struwe piece `ρ * ∂²ρ/∂y² = 1 / 2`, on its join at
      most `C / d ^ 2` (#12909), and the slopes over `y` lie in
      `Icc 0 (3 / d)` up to the line and in `Icc 0 (1.01 / d_⋆)` beyond,
      all at most `B_A`; so the slopes, second derivatives and log-slopes
      of *The bounds on each leaf* of #12910 hold with `d₀` for `d' γ'`:
      slopes at most `B_A`, `G * |∂²G/∂Y²| ≤ C / γ'_A ^ 2`, and
      `Y * q_Y ≥ 12` off the standard part from the crossing on.
    - *Outside the leaf at `τ_g`.* Every leaf `τ ∈ Icc τ_g τ_h` lies, at
      every `y`, outside the leaf `ρ_{τ_g}` at `τ_g` up to the dilation
      that its run `υ τ` allows: `ρ τ y ≥ exp (υ / 2) * ρ_{τ_g} (y * exp (-υ / 2))`.
      This is the sharp bound of *The inward motion under `k ≥ 0`*
      below, as `k ≥ 0` at every point of every leaf of the stretch (the
      speeds above: `k ≥ 1 / 2`, `λ / 14` or `λ / 5`, and
      `k = (λ - 1) / 2 > 0` on the standard part, where `λ > 1`). The
      direct check of *Outside the leaf at `τ_g`* in *The route* below
      confirms it on the line and the quadratic piece, comparing with
      the leaf at `τ_w` by the transitivity of the bound. Two points of
      it are sharpened here. That check compares `L` and `Q_d`
      separately with the dilated leaf, while near `r_q`
      `smoothedMax w₁ L Q_d` exceeds both by up to `w₁ / 2 ≤ ℓ_⋆ * d ^ 6 / 256`;
      the comparisons there hold with a slack of about `0.1 * d₀ ^ 4`
      in height, which covers this, and the bound from `k ≥ 0` gives the
      comparison anyway. Its first case, `Q_d ≤ 1 + 2 * d₀ * r` while
      `d ≤ 1.9 * d₀`, has a slack of only about `0.006 * d₀ ^ 4` at its
      minimum, so it uses `η' = D' * b' ^ 3 / 200 ≤ 0.08 * d₀ ^ 4` at
      `γ'_A` exactly, not a rounded bound. No Lean proof uses the
      comparison, so it has no building issue.
    - *What #13009 and the outer part can use.* At `τ_h`: the scale
      `δ' τ_h = δ'_A * exp (2 * (υ τ_h - ε * w * κ))`, the slope `1 / 2`,
      the height `ℓ₁A`, the ramp finished, the run `υ τ_h ≤ 0.0196`, and
      the leaf the inner part, then the line up to its join with `Θ_A`
      (`Q_d` has no weight from `d = 0.42` on). The rate of `d ^ 2` and
      of the scale go on unchanged past `τ_h` (*The route*: `d_A = 3 / 2`
      at a run of at most `0.176`). #13009 now continues these
      schedules (#13124), and #13010 hands over on them (#13125).
    - *The outer part of #13069 and #13110.* The outer part over this
      stretch is designed here (*The outer part*), so neither needs a
      sub-item of its own. #13069's goal (a sub-item for the outer part
      past `r_out`, a comparison with `T_{θ_A}`, and an outward motion
      of the outer part) no longer agrees with the design: the outer
      part is `lineQuadLeaf` joined to `Θ_{γ_⋆}`; the comparison with
      `T_{θ_A}` is asked by (G4) of #12998 of the family from `T_A`
      only, which the item of #13010 checks for the whole family `G σ`;
      and no outward
      motion is needed, only
      `k ≥ λ / 5`. #13110's goal (to schedule the profiles of #13109 from
      `lineSqrtJoin`) has nothing left: its schedules are those above,
      `γ_⋆` on the ramp, then `Θ_A` and `w₀A` fixed, with `d`, `r_q` and
      `w₁` moving. So #13070 no longer waits for #13069 (#13146).
    - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33 and
      4.34, with Lemma 4.31 for the Struwe piece, Lemma 4.19 and
      Remark 4.20 for the joins of a line to the standard leaf, and
      Proposition 4.30 for margins read off a shape. The stop of `γ'`,
      the schedules of the scale and of the slope, the quadratic piece,
      the translation of the lead-in and the comparison with the leaf
      at `τ_g` are this design's.
    - *Building issues*, in order, each with its blockers:
      - `growthEndParam` and `growthTopParam` with their `_def` lemmas,
        and the values `γ' = γ_e` and `γ' = 4 * γ_e / 3` there, with
        `β = Λ' / 2` and `ξ₀ = √Λ'` on `Ici τ_e`
        (`Surround/GrowthProfile.lean`), about 100 lines, blocked by the
        schedules building issue of #12910.
      - `bendLeaf` in its slope (`Surround/BendLeaf.lean`):
        `struweLineOffset` and `y_x` as functions of `d`, defined once
        here, with `Ψ' = K * (1 - 4 / d ^ 2)` and `Ψ'' = 32 * K / d ^ 5`,
        and their forms in `γ'` by the chain rule; `d * K d` and `K d`
        decreasing; the sign at a fixed `y` of `∂/∂d` of `bendLeaf δ ℓ d`
        on the Struwe piece and its join, and `∂r/∂d = -r / d` on the
        line; and the bound `δ' * (Ψ d + I x - x * I' x) ≤ δ' * d * K d`
        on the Struwe piece, about 250 lines, blocked by the first
        building issue of #12909.
      - The lead-in in translation: #12910's lemma on the derivative of
        `raisedLead` in `y_h` extended to `Icc (1 / 8) (1 / 4)`, with its
        sign at every `y` (`Surround/RaisedProfile.lean`), about 100
        lines, blocked by the first building issue of #12910.
      - `lineQuadLeaf` and `lineQuadLeafOverR` with their `_def` lemmas:
        the line on `Iic (x / 2)`, `Q` on `Ici (2 * x)`, convexity, the
        slope bounds, the margin `min ((1 - θ) * d ^ 2 / (2 * (1 + d ^ 2))) (min (c - 1) (b ^ 2) / (2 * c))`
        for `2 * x ≤ θ * ℓ * d ^ 3`, and smoothness of the inverse in
        `(ℓ, d, y)` (`Surround/LineQuadLeaf.lean`), about 300 lines,
        blocked by the building issue of `isShapeLevelMarginAt_quadratic`
        and `isShapeLevelMarginAt_linear` (*The margins of the explicit
        leaves (#12136)*) and by the first building issue of the join
        `M`–`S` (the smoothed maximum in its width).
      - The schedules of *The constants* and *The schedules*, with their
        `_def` lemmas, smoothness, their values on `Iic τ_g` and on
        `Ici τ_w`, the ranges with the admissibility of the scale, the
        numerical facts on `γ'_A`, `w`, `d₀ ≤ 1 / 50` and `τ_h` (with
        `κ ≤ 3 / 4`), the radius of the join, and the bound on `r_x`
        (`Surround/SlopeProfile/Basic.lean`), about 300 lines, blocked
        by the first and the second.
      - `slopeProfile` and `slopeProfile_def`, the two descriptions of
        `H` and of the leaf, with the two upper bounds on `lineSqrtLeaf`
        and the weight `0` of `Θ_{γ_⋆}` on the overlap (*The split*),
        smoothness, the pieces, the weight `0` of the line of
        `lineSqrtJoin γ' ℓ₁` beyond `11 * ℓ₁ * b' ^ 3 / 1000` (from
        `smoothedMin_eq_right`, proved once here) and of the quadratic
        piece on `Iic τ_w`, `slopeProfile_eq_growthProfile`, where the
        outer part has weight, `lineSqrtLeaf γ' ≥ S` with `L ≥ S` and
        `Q ≥ S` on their pieces (`Surround/LineSqrtLeaf.lean`), and the
        bounds on each leaf with the margin as
        `exists_slopeProfile_bounds` (same file), about 400 lines,
        blocked by the fourth and the fifth, by the `growthProfile` and
        bounds building issues of #12910, by the bounds building issue of
        #12909 and by the `lineSqrtJoin` building issues of #12886.
      - The motion, the speed on each piece and its second derivatives
        as `exists_slopeProfile_motion` (`Surround/SlopeProfile/Motion.lean`),
        about 400 lines, blocked by the second, third and sixth, by the
        motion building issue of #12910, by the motion building issue
        of `lineSqrtJoin` (#12886), and by the first building issue of
        the join `M`–`S`, which states the derivative of `smoothedMax`
        in its width with its bound `1 / 2`. This item defines no
        predicate; #12993 states the family with `IsMarginLeafFamily`
        from these.

  - *The slope carried from `1 / 2` to `d_A = 3 / 2` (#13009).* The
    second stretch of the family of #12997, along the route of #13132
    (*The route: a long stretch at a growing scale*, below): the family
    of #13008 continued past `τ_h`, with the same formula and the same
    schedules, until the slope of the line reaches `d_A = 3 / 2` at
    `τ_d`, and a little beyond, up to `τ_u`. The square of the slope
    keeps rising at the label rate `64 / 5`, the scale keeps growing at
    the label rate `2`, and the height of the line stays at `ℓ₁A`. Both
    parts of the leaf are designed here, as in #13008; the outer part is
    the line joined to the fixed `Θ_A`, since `Q_d` has no weight at
    these slopes. The stretch is about `0.16` long in labels. Write
    everything as in #13008, and in units of the
    scale, `Δ d x = d * (K d - x) - (I (K d) - I x)` for the height of
    the Struwe piece of `bendLeaf δ ℓ d` above its line at the radius
    `x * δ`, so that `Δ d (K d) = 0`, `Δ d 1 = Ψ d - d`, and, at the
    height where the Struwe piece has the radius `x * δ`, the line lies
    `Δ d x * δ / d` further out (its slope over `r` is `d`). Write
    `d̄ = min d (1 / 2)`.
    - *Why `d_A = 3 / 2`.* `bendLeaf` keeps its width `K * δ / 10`, so
      its join needs the horizontal gap outside the crossing zone to
      exceed `K * δ / 10`. The worst gap is at the bottom of the Struwe
      piece, `Δ d 1 / d`, and relative to `K d` it falls with `d`:
      about `0.48` at `d = 1 / 2`, `0.38` at `1`, `0.20` at `3 / 2`,
      `0.17` at `8 / 5` and `0.094` at `2` (computed numerically), so
      at `d = 2` the width no longer fits there. Besides, at `d = 2`
      the crossing with the lead-in of #12910 has hardly any room: the
      point of slope `1 / 3`, at `exp (1 / 9) * δ'`, is close to the
      start of the join at `K * δ' / 2`. At `d = 3 / 2` both hold with
      room, and `1 / d_A ^ 2 = 4 / 9`, so the constraint
      `1 / d_A ^ 2 ≤ 1 - 2 * ε_A` of #12999 holds for every
      `ε_A ∈ Ioc 0 (5 / 18)`. In particular `d_A ∈ Ioc 1 2`. The Struwe
      turn is not carried further, and nothing past `d_A` is asked of it.
    - *`bendLeaf` past `d = 1 / 2`.* For `d ∈ Ioo 0 (8 / 5)` and
      `82 * K * δ ≤ ℓ * d̄ ^ 3`, which for `d ≥ 1 / 2` reads
      `656 * K * δ ≤ ℓ` (the form of #12494 at `d = 1 / 2`), *The
      pieces* and *Margins* of #12494 hold with these changes:
      - *The gaps.* For `d ∈ Icc (1 / 2) (8 / 5)`,
        `Δ d x ≥ K * d / 8` on `Icc 1 (K / 2)`. As `Δ d` is concave on
        `Ioi 1` (`∂²Δ/∂x² = -1 / (2 * x * √(log x) ^ 3)`), the two ends
        suffice. At `K / 2`, `I K - I (K / 2) ≤ (K / 2) / √(4 / d ^ 2 - log 2)`
        gives `Δ d (K / 2) ≥ K * d * (1 / 2 - 1 / (2 * √(4 - d ^ 2 * log 2)))`,
        at least `K * d / 8` up to `d = 8 / 5`. At `1`: on
        `Icc (1 / 2) (9 / 10)` by the bound
        `I K ≤ d * K / √2 + √2 * d * √K` of #12909, which holds for every
        `d > 0`; on `Icc (9 / 10) (8 / 5)` by a subdivision in `d`: on
        a piece `[a, b]`, `Δ d 1 ≥ a * (K b - 1) - I (K a)`, as `K` and
        `I ∘ K` fall with `d`, and `I (K a) = ∫ s in 0..√(log (K a)), 2 * exp (s ^ 2)`
        is at most an upper sum of the increasing integrand. Pieces of
        length `1 / 80` with upper sums of `40` terms suffice (checked
        numerically, with a factor `1.05` to spare); the building issue
        may take any finer route. So the horizontal gap is at least
        `K * δ / 8` wherever the Struwe radius is at most `K * δ / 2`,
        and, as before, at least `K * δ / 2` wherever it is at least
        `2 * K * δ` (`1 / √(log x) ≤ d / 2` on `Ici K`).
      - *The crossing zone.* `Δ d` is at least its chord on
        `Icc (K / 2) K`, so the gap is at least `(K - x) * δ / 4` there,
        and at least `(x - K) * δ / 2` past `K`. So the Struwe piece and
        the line cross only at the radius `K * δ`, and they are within
        `K * δ / 10` of each other only where the Struwe radius lies in
        `Ioo (3 * K * δ / 5) (6 * K * δ / 5)`. On the zone where the
        Struwe radius lies in `Icc (K * δ / 2) (2 * K * δ)`, both slopes
        over `R` are at most `G = 3 / d` (`log 2 + 4 / d ^ 2 ≤ 9 / d ^ 2`
        for `d ^ 2 ≤ 5 / log 2`), and both radii are at least
        `m = K * δ / 2`, which is more than the width.
      - *The two descriptions agree.* On `Ioo H (H + δ)` the Struwe
        radius is at most `I⁻¹ 1 * δ < 2 * δ ≤ K * δ / 2`, so the line
        lies at least `K * δ / 8` further out, more than the width.
        This uses no bound on `ℓ`.
      - *The profile is the Struwe piece* on the radii
        `Icc (exp (1 / 9) * δ - δ / 12) (K * δ / 2)`, as in #12909, since
        `exp (1 / 9) < K / 2` and the gap there is at least `K * δ / 8`.
      - *Log-slope beyond the point of slope `1 / 3`*, for
        `d ∈ Icc (1 / 2) (31 / 20)`: at most `12 / (25 * δ) < 1 / (2 * δ)`.
        On the Struwe piece `√(log x) / x ≤ 1 / (√2 * exp (1 / 2))`;
        where the smoothed minimum differs from the minimum, the radius
        is at least `3 * K * δ / 5 - K * δ / 20 = 11 * K * δ / 20`
        (`min_sub_le_smoothedMin`) and the slope at most
        `√(log (6 / 5) + 4 / d ^ 2)`, whose ratio falls with `4 / d ^ 2`
        and is about `0.431 / δ` at `d = 3 / 2` and `0.468 / δ` at
        `d = 31 / 20` (it passes `1 / (2 * δ)` just before `d = 8 / 5`,
        so the stretch stops at `31 / 20`); on the line beyond, the
        radius is at least `K * δ` and the log-slope at most
        `1 / (d * K * δ)`. This replaces the bound `8 / (d * K * δ)` of
        #12910, which needs `d * K ≥ 16`, and is all the crossing with
        the lead-in uses of it.
      - *Margins.* The Struwe piece by
        `isShapeLevelMarginAt_struweShape_of_le_of_mem_Ioc` with
        `m = ℓ` and `R = 2 * K * δ`: for `d ≥ 1 / 2`,
        `log (2 * K) ≤ log 2 + 16 ≤ 16.7`, so its conditions follow from
        `656 * K * δ ≤ ℓ` (`8 * 16.7 ^ (3 / 2) ≤ 546`), with
        `ε ≥ 1 / (8 * 17.7) ≥ 1 / 150`; the line with `θ = 1 / 2`,
        `d ^ 2 / (4 * (1 + d ^ 2)) ≥ 1 / 20`; the join with `G = 3 / d`
        and `m = K * δ / 2`, whose cap `d ^ 2 / (2 * (d ^ 2 + 9))` is at
        least `1 / 74`; the turn and the cylinder as in #12494, as
        `H - 7 * δ ≥ 0`. So the margin `d̄ ^ 2 / 50` of #12494 holds at
        every `R > 0` with `bendLeaf δ ℓ d R ≤ ℓ * d ^ 3 / 2`, for every
        `d ∈ Ioo 0 (8 / 5)` (it is `1 / 200` for `d ≥ 1 / 2`, below
        each of these). The slope over `R` lies in `Icc 0 (3 / d)`, and
        on the join `ρ * |∂²ρ/∂y²| ≤ C / d̄ ^ 2`, as in #12909.
      - *Smoothness.* `bendLeaf δ ℓ d R` is smooth in `(δ, ℓ, d, R)` on
        `Ioi 0 × ℝ × Ioo 0 (8 / 5) × ℝ`, by the argument of #12909
        (`H` linear in `δ` and `ℓ`, smooth in `K > 1`, `K` smooth in
        `d > 0`, the width smooth and positive) and the agreement above.
        Nothing in the formula changes at `d = 1 / 2`, so this is the
        smoothness across `d = 1 / 2` that #13008 leaves here.
      - *In `d`.* `Ψ' = K * (1 - 4 / d ^ 2) ≤ 0` on `Ioc 0 2` and
        `Ψ'' = 32 * K / d ^ 5`, as in #13008; on `Icc (1 / 2) (31 / 20)`,
        `|Ψ'| ≤ 15 * K` and `Ψ'' ≤ 1024 * K`. `K d` falls for every
        `d > 0`, and `d * K d` on `Ioc 0 (2 * √2)`. The Struwe piece is
        still moved towards the line by `d`: `∂Y/∂d = δ * Ψ' ≤ 0`, up to
        `d = 2`, which is where the outward motion would stop by itself.
    - *The schedules continued.* Those of #13008 in
      `Surround/SlopeProfile/Basic.lean`, unchanged, on a longer
      interval. As `τ_h - τ_w ≥ 0.0195 / ε` is far beyond `w`,
      `F' = 1` and `F'' = 0` on `Ici τ_h`, so there `γ_⋆ = γ'_A`,
      `ℓ_⋆ = ℓ₁A`, `Θ_{γ_⋆} = Θ_A` and `w₀ γ_⋆ = w₀A` are fixed, and
      `d ^ 2 = d₀ ^ 2 + (64 / 5) * ε * (τ - τ_w - w * κ)` and
      `log δ' = log δ'_A + 2 * (υ τ - ε * w * κ)` are affine in `τ`.
      So `∂(d ^ 2)/∂υ = 64 / 5` and `∂(log δ')/∂υ = 2` exactly, and
      `log δ' - log (δ' τ_h) = 5 * (d ^ 2 - 1 / 4) / 32`. The slope
      reaches `3 / 2` at
      `τ_d = τ_w + w * κ + 5 * (9 / 4 - d₀ ^ 2) / (64 * ε)`
      (`slopeEndParam`, with its `_def` lemma), at the run
      `υ τ_d = 5 * (9 / 4 - d₀ ^ 2) / 64 + ε * w * (1 + κ) ≤ 45 / 256 + 2 * ε * w ≤ 0.176`,
      and `31 / 20` at
      `τ_u = τ_w + w * κ + 5 * ((31 / 20) ^ 2 - d₀ ^ 2) / (64 * ε)`
      (`slopeUpperParam`, with its `_def` lemma), at a run of at most
      `0.188`. From `τ_h` to `τ_d` the run is `5 / 32 ≈ 0.156`, as
      *The route* foresees. The stretch stops at `31 / 20`, not at
      `8 / 5`, as the review of #13032 asked: the log-slope bound of
      *`bendLeaf` past `d = 1 / 2`* holds only up to just before
      `8 / 5`, and every bound below is stated on `Icc τ_h τ_u`.
    - *The ranges*, for `τ ∈ Icc τ_h τ_u`. `d ∈ Icc (1 / 2) (31 / 20)`,
      the height of the line `ℓ₁A`, the run `υ ≤ 0.188`.
      - *The scale stays admissible.* The hypothesis
        `656 * K d * δ' ≤ ℓ₁A / 1.999` of `bendLeaf` past `d = 1 / 2`
        holds at `τ_h` by *The ranges* of #13008. Its log grows from
        there by `E (d ^ 2)`, with
        `E u = 4 / u - 16 + 5 * (u - 1 / 4) / 32`; `E (1 / 4) = 0` and
        `E' u = 5 / 32 - 4 / u ^ 2 < 0` for `u < 5`, so the fall of `K`
        outweighs the growth of the scale at every slope of the
        stretch, and the factor `1.999` stays. So the gain of the scale
        that the cylinder uses costs no room: at `d = 3 / 2`,
        `E ≤ -13.9`. Likewise `log (d * K d * δ')` falls in `d`
        (`d` times its derivative is `1 - 8 / d ^ 2 + 5 * d ^ 2 / 16 < 0`
        on the stretch), so `δ' * d * K d ≤ ℓ₁A / 2623`, its bound at
        `τ_h`, and the join of the Struwe piece with the line lies at
        radii at most `21 * K d * δ' / 10 ≤ ℓ₁A / (1248 * d)`.
      - The scale grows by at most `exp (2 * 0.188) ≤ 1.46` from `τ_g`,
        and `β = Λ' / 2` falls by at most `0.188`, a relative change of
        order `γ_e ^ 2`; `β ∈ Icc 1 (ξ₀ ^ 2)`, `2 * β ≤ Λ'`,
        `(ξ₀ + 2) * δ̂ ≤ 1 / 100` and `β ≤ β_g` hold as in #12910.
        `ŷ_x - ℓ̂₀ * ℓ₁A ≤ ℓ̂₀ * ℓ₁A / 2600`, below its bound at `τ_h`,
        so `ŷ_h ∈ Icc (49 / 50) (101 / 100)`.
      - *The line.* It meets `S` at the radius `r_x` of *Where it has
        weight* of #13008, and as `ℓ₁A ^ 2 - 1 ≤ 3 * η'` is tiny against
        `d ^ 2`, `r_x ≤ 2.0001 * d / (64 - d ^ 2) ≤ d / 30.7`. As `r_q`
        grows like `d ^ 3`,
        `11 * r_x / 10 ≤ 0.85 * r_q` (it asks `d ^ 2 * (64 - d ^ 2) ≥ 10.36`,
        about `15.9` at `d = 1 / 2`), and on `Icc (0.15 * r_q) (0.85 * r_q)`,
        `L - Q_d ≥ 0.1275 * r_q ^ 2 / ℓ₁A ≥ w₁`, so `lineQuadLeaf` is
        the line `L` on `Iic (0.85 * r_q)` (with `0.15` and `0.85`, as
        the review of #13144 noted that `0.146 * 0.854 < 1 / 8`).
    - *The formula.* `slopeProfile` of #13008 on
      `Ioo (τ₁ - 1 / 2) τ_u ×ˢ Ioi 0`, as *The formula* of #13008 states
      it for every `τ`: with the split heights capped at their values
      at `d = 1 / 2`, and the third description from the height
      `2 * ℓ̂₀` on. Its pieces on `Icc τ_h τ_u`, in the
      variable `y = Y / ℓ̂₀`: the cylinder, the raised lead-in up to
      `ŷ_x - δ̂ / 4`, the crossing on `Icc (ŷ_x - δ̂ / 4) (ŷ_x + δ̂ / 4)`,
      which is that of #12910 by the log-slope bound of *`bendLeaf`
      past `d = 1 / 2`* and `κ₀ * δ' ≤ bendLeaf`; then
      `bendLeaf δ' ℓ₁A d`: the Struwe piece on the radii of *`bendLeaf`
      past `d = 1 / 2`*, its join on the Struwe radii
      `Ioo (3 * K * δ' / 5) (6 * K * δ' / 5)`, and the line
      `y = ℓ₁A + d * r` from the radius `2 * K * δ'` on; the line joined
      over `y` to `Θ_A` by the smoothed minimum of width `w₀A`, which
      has weight only at the line radii `Icc (d / 100) (11 * r_x / 10)`
      (*The split past `τ_h`*), where `H` is the line `L`; and
      `Θ_A` beyond, the standard leaf from `√(1 + 16 * γ'_A ^ 2)` on.
      `Q_d` has no weight anywhere on the stretch.
    - *The split past `τ_h`.* With `d̄ = min d (1 / 2)`, the overlap of
      the first two descriptions of the leaf is the line at the radii
      `Icc (ℓ₁A * d̄ ^ 4 / (64 * d)) (ℓ₁A * d̄ ^ 4 / (32 * d))`, which for
      `d ≥ 1 / 2` is `Icc (ℓ₁A / (1024 * d)) (ℓ₁A / (512 * d))`. It lies
      past the Struwe join (`ℓ₁A / (1248 * d)`, *The ranges*) and below
      `r_q / 4 ≥ ℓ₁A / 128`, so `H` is the line there. Uncapped, the
      split heights would grow like `d ^ 4` and pass the radius `r_x`
      at about `d = 1`, as the review of #13144 found. `Θ_A` has no
      weight there, nor at any line radius `r ≤ d / 100`: with
      `s = r + w₀A`, the chord bound `ψ s ≤ 1 + 16 * γ'_A * s + 32 * s ^ 2`
      of *The split* of #13008 asks
      `(32 * s + 16 * γ'_A - d) * s + d * w₀A ≤ ℓ₁A - 1`, and
      `32 * s + 16 * γ'_A ≤ 0.32 * d + 0.1 + 10 ^ (-6) ≤ 0.6 * d` for
      `d ≥ 1 / 2`, while `d * w₀A ≤ 10 ^ (-8)` is far below
      `0.4 * d * s`; the overlap lies below `d / 100`, as
      `512 * d ^ 2 ≥ 100 * ℓ₁A`. This replaces the second case of *The split* of
      #13008, which assumes `d ≤ 1 / 2`. Beyond `11 * r_x / 10` the
      line lies more than `w₀A` outside `Θ_A`, as in #13008
      (`L < S ≤ Θ_A` from `r_x` on), so there the leaf is `Θ_A`.
      The split heights need only be continuous in `τ`: the two
      descriptions agree on the overlap, so the leaf is smooth wherever
      both are.
    - *The leaf at `d_A`*, at `τ_d`: the scale
      `δ' τ_d = δ'_A * exp (2 * (υ τ_d - ε * w * κ))`, the slope `3 / 2`,
      `K_A = exp (16 / 9)`, the height `ℓ₁A`, the point of slope `1 / 3`
      at `ŷ_x τ_d`, the Struwe piece with `∂ρ/∂y = √(log (ρ / δ'))`, at
      most `√(log (2 * K_A)) ≤ 1.58` up to the line and `4 / 3` where it
      meets it, the line of slope `2 / 3` over `y` from the radius
      `2 * K_A * δ'` on, its join with `Θ_A` near
      `r_x ≤ 3.0002 / 61.75 ≤ 0.049`, and `Θ_A` beyond. This is the
      leaf of *The end* of *The route*. The family goes on, smooth and
      with the same bounds, past `τ_d` up to `τ_u`, so #13010 may join
      on an open interval around `τ_d`.
    - *Smoothness.* `slopeProfile` is smooth in `(τ, Y)` on
      `Ioo (τ₁ - 1 / 2) τ_u ×ˢ Ioi 0`: as in #13008, with `bendLeaf`
      smooth for `d ∈ Ioo 0 (8 / 5)`, `d τ < 8 / 5` there, and the
      continuous split heights of *The split past `τ_h`*. Across `τ_h`
      only the value of `d` and the cap `d̄` change, and the leaf does
      not depend on the split heights.
    - *The speed*, `k = (λ - 1) / 2 + (1 / ε) * ∂(log G)/∂τ`, on
      `Icc τ_h τ_u`. The ramps are over, so `∂(log G)/∂τ` has two terms:
      the growth of the scale at the label rate `2` and that of `d ^ 2`
      at the label rate `64 / 5`, with `(1 / ε) * ∂(log d)/∂τ = 6.4 / d ^ 2 ≤ 25.6`.
      - *Where `λ ≤ 6 / 5`*, on the cylinder and the lead-in, in
        `Iic ŷ_h`: the scale gives at least `2`
        (`∂(log L)/∂(log δ̂) ≥ 1`, *The scale* of #12910). Against it,
        it lifts `ŷ_h` at the rate
        `2 * ε * (ŷ_x - 4 * δ̂ - ℓ̂₀ * ℓ₁A) ≤ ε * ℓ̂₀ * ℓ₁A / 1300`, which
        costs at most `0.0016` on `Icc (1 / 8) (1 / 4)` and
        `0.001 * λ` beyond (*The translation* of #12910); the slope
        lowers `ŷ_x` (`Ψ' ≤ 0` up to `d = 2`), which raises the lead-in
        (*The lead-in in translation* of #13008). So
        `k ≥ (λ - 1) / 2 + 1.99 ≥ 1 / 2` there, and `k ≥ λ / 14` on
        the rest of the lead-in, as in #12910. These are the terms that
        *The gain where `λ ≤ 6 / 5`* of *The route* leaves to this item.
      - *The Struwe piece*: the scale raises it by at most
        `2 * δ' * d * K d / y ≤ 0.001` times `λ`, and the slope moves
        it to smaller `y` (`∂Y/∂d = δ' * Ψ' d ≤ 0`), outward.
      - *Its join with the line*: there `ρ ≤ ℓ₁A / (1248 * d)` and the
        slope over `y` is at least `1 / d` (both slopes are), so
        `λ ≥ 1200`. The growing width `K d * δ' / 10` lowers the radius
        by at most `1 / 4` in `log ρ` per label, and the line argument
        moves inward at the rate `6.4 / d ^ 2 ≤ 25.6`, together at most
        `λ / 45`; the width falls with `d`, which raises it.
      - *The crossing*: the width `δ̂ / 100` costs as in #12910. So the
        inward terms stay within the `λ / 4` of #12910, and `k ≥ λ / 5`
        from the crossing to the line.
      - *The line*: `λ = y / (d * r)` and
        `k = (ℓ₁A / 2) / (d * r) - 6.4 / d ^ 2`. Wherever the leaf is the
        line, `d * r ≤ 11 * d * r_x / 10 ≤ d ^ 2 / 28` and
        `y ≤ 1.0001 + d ^ 2 / 28 ≤ 1.09`, so
        `k - λ / 5 ≥ (1 / 2 - 0.218) * 28 / d ^ 2 - 6.4 / d ^ 2 ≥ 1.4 / d ^ 2`.
      - *The join over `y` and `Θ_A`*: the width `w₀A` is fixed, so
        `ρ * (k + 1 / 2)` is the weighted mean of the
        `ρᵢ * (kᵢ + 1 / 2)` (`deriv_smoothedMin_weighted`, in `y` and in
        `τ`), with `ρ ≤ ρᵢ`, and `k ≥ λ / 5` there; `Θ_A` is at rest
        with `k = (λ - 1) / 2 ≥ λ / 5` wherever `λ ≥ 5 / 3`, so up to
        `y = 1.5`, and beyond it is the standard part, with `λ > 1`.
      From above, every term is at most an absolute constant times
      `1 + λ` beyond those of #12910 (`6.4 / d ^ 2 ≤ 25.6`, the rate `2`
      of the scale, `δ' * |Ψ'| / d ^ 3 ≤ 120 * K * δ'`), so a power of
      `1 / γ_e`, smaller than the bounds of #13008.
    - *Second derivatives.* On `Ici τ_h`, `(1 / ε) ^ 2 * ∂²(d ^ 2)/∂τ²`
      and `(1 / ε) ^ 2 * ∂²(log δ')/∂τ²` vanish, and
      `(1 / ε) ^ 2 * |∂²d/∂τ²| = (64 / 5) ^ 2 / (4 * d ^ 3) ≤ 328`; in
      `d` the formulas of #13008 with `Ψ'' ≤ 1024 * K`; `lineQuadLeaf`
      is the line wherever it has weight; on the join over `y`,
      `B_A ^ 2 / w₀A`. So `(1 / ε) ^ 2 * ∂²(log G)/∂τ²` and
      `(1 / ε) * Y * ∂²(log G)/∂τ∂Y` are within a power of `1 / γ_e` of
      `k ^ 2 + 1`, uniformly in `δ₀`.
    - *The margin* on every leaf of `Icc τ_h τ_u`, at every `Y`, the axis
      included: `1 / 2` on the cylinder, `1 / 30` on the lead-in, the
      crossing by `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin` with
      slopes at most `2 / 3`, from `ŷ_x + δ̂ / 4` to the split the margin
      `1 / 200` of *`bendLeaf` past `d = 1 / 2`* (the split radius
      `ℓ₁A / (512 * d)` is below `ℓ₁A * d ^ 3 / 2`), read in `Y` by
      `IsShapeLevelMarginAt.shapeGraphOverR_rescale`; the line, wherever
      the leaf is the line, by `isShapeLevelMarginAt_linear` with
      `θ = 1 / 2` (`d ^ 2 / 28 ≤ ℓ₁A * d ^ 4 / 2`), at least `1 / 20`;
      `Θ_A` with `b'_A ^ 2 / 65`; and the join over `y` with the smaller
      margin, capped as in *Its margin* of #13008. So every leaf of the
      stretch has the margin `γ ^ 2 / 13`, and `1 / 200` up to the
      split. The bounds on each leaf of #13008 hold with `3 / d ≤ 6`
      for the slopes: `B_A = 2 / γ'_A`, `ρ * |∂²ρ/∂y²| ≤ 4 * C` on the
      Struwe join, and `Y * q_Y ≥ 12` off the standard part from the
      crossing on.
    - *Outside the leaf at `τ_g`.* Every leaf `τ ∈ Icc τ_h τ_u` lies,
      at every `y`, outside the leaf `ρ_{τ_g}` at `τ_g` up to the
      dilation `exp (υ τ / 2)` that its run allows, as in #13008: by
      the sharp bound of *The inward motion under `k ≥ 0`*, as `k ≥ 0`
      at every point of every leaf from `τ_g` to `τ_u` (*The speed*
      above and that of #13008). The direct check of *Outside the leaf
      at `τ_g`* in *The route*, against the leaf `ρ_w` at `τ_w`, holds
      for the line at every slope of the stretch: with `υ' = ε * (τ - τ_w)`
      and `d ^ 2 - d₀ ^ 2 ≤ 64 * υ' / 5`, the line lies outside the
      dilated line of `ρ_w` for `r ≤ (d + d₀) / 25.6`, and beyond,
      `(ℓ₁A + d * r) ^ 2 - 1 - 64 * r ^ 2 ≤ 3 * η' + r * (2.0001 * d - 61.6 * r)`,
      which is at most `3 * η' - 0.4 * d * r < 0`, so the line lies
      outside `S`, and so outside the dilated `ρ_w`. The join over `y`
      can lie inside both its pieces by up to `w₀A / 2`, which the bound
      from `k ≥ 0` covers. So the leaf at `τ_d` lies outside the
      leaf at `τ_g` up to the dilation `exp (0.088)`; for `T_A`, see
      *Outside the leaf at `τ_g`* of #13010's item.
    - *What #13010 can use.* On `Icc τ_h τ_u` the leaf is the line at
      the line radii `Icc (2 * K * δ') (d / 100)`, with neither `Q_d`
      nor `Θ_A` of weight there. The leaf at `τ_d` is that of *The leaf
      at `d_A`*, with the run `υ τ_d ≤ 0.176` and the scale `δ' τ_d`.
      #13010 takes the minimum of these leaves with its turn at every
      radius, so it needs no join with an outer part of its own.
    - *What becomes of #13070.* The outer part over `Icc τ_h τ_u` is
      designed here, the line joined to `Θ_A`, so that part of #13070's
      goal needs no sub-item. What was left of it, the outer part over
      the hand-over of #13010 and that of `T_A`, the item of #13010
      gives: its leaves keep the outer part of this item, and the
      family `G σ` from `T_A` meets (G1)–(G4) of #12998 there. So #13070 has nothing left, and
      #13071 builds on the item of #13010.
    - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33 and
      4.34, with Lemma 4.31 for the Struwe piece, Lemma 4.19 and
      Remark 4.20 for the join of the line with the standard leaf, and
      Proposition 4.30 for margins read off a shape. The choice
      `d_A = 3 / 2`, the gaps of the Struwe turn past `d = 1 / 2`, the
      continuation of the schedules, the capped split and the
      comparison with the leaf at `τ_g` are this design's.
    - *Building issues*, in order, each with its blockers:
      - The gaps of the Struwe piece for `d ∈ Icc (1 / 2) (8 / 5)`:
        `Δ d 1 ≥ K * d / 8` and `Δ d (K / 2) ≥ K * d / 8`, the concavity
        of `Δ d`, the crossing zone and the log-slope bound
        `12 / (25 * δ)` on `Icc (1 / 2) (31 / 20)`
        (`Surround/BendLeaf.lean`, or its folder once it
        is split), about 300 lines, blocked by the building issue of
        #12494 for `struweShape_one_one_zero_exp_le` and the gaps, and by
        the first building issue of #12909 (the bounds on `Ψ`).
      - `bendLeaf` for `d ∈ Ioo 0 (8 / 5)` under
        `82 * K * δ ≤ ℓ * min d (1 / 2) ^ 3`: the two descriptions, the
        Struwe radii, the slope in `Icc 0 (3 / d)`, the margin
        `min d (1 / 2) ^ 2 / 50`, smoothness on
        `Ioi 0 × ℝ × Ioo 0 (8 / 5) × ℝ`, and the bounds in `d` above
        (same place), about 300 lines, blocked by the first, by the
        `bendLeaf` building issue of #12494 and by the second building
        issue of #13008. If the building issues of #12494 and
        #12909 are not yet built, they may state their lemmas with
        `min d (1 / 2)` at once and this issue shrinks to the new cases.
      - The schedules continued: `slopeEndParam` (`τ_d`) and
        `slopeUpperParam` (`τ_u`) with their `_def` lemmas, the affine
        forms of `d ^ 2` and `log δ'` on `Ici τ_h`, the values of `d`,
        `δ'` and `υ` at `τ_d` and `τ_u`, and the ranges on
        `Icc τ_h τ_u`: the admissibility of the scale (`E` decreasing),
        the fall of `d * K d * δ'`, the radius of the Struwe join, the
        bounds on `ŷ_x` and `ŷ_h`, the bound on `r_x` and
        `11 * r_x / 10 ≤ 0.85 * r_q` (`Surround/SlopeProfile/Basic.lean`),
        about 200 lines, blocked by the fifth building issue of #13008.
      - `slopeProfile` on `Ioo (τ₁ - 1 / 2) τ_u`: smoothness, the split
        past `τ_h` (the weight `0` of `Θ_A` at line radii up to `d / 100`
        for `d ≥ 1 / 2`), `lineQuadLeaf` the line on `Iic (0.85 * r_q)`,
        the pieces, and the bounds on each leaf with the margin, by
        extending `exists_slopeProfile_bounds` to `τ_u`
        (`Surround/SlopeProfile/Basic.lean`), about 300 lines, blocked
        by the second and third and by the sixth building issue of
        #13008.
      - The speed on each piece and its second derivatives on
        `Icc τ_h τ_u`, by extending `exists_slopeProfile_motion` to `τ_u`
        (`Surround/SlopeProfile/Motion.lean`), about 250 lines, blocked
        by the fourth and by the seventh building issue of #13008.
        This item defines no predicate; #12993 states the family with
        `IsMarginLeafFamily` from these.

  - *The hand-over at `d_A` to a turn in the sufficient form (#13010).*
    The third stretch of the inner part of the family of #12997, along
    the route of #13132 (*The route: a long stretch at a growing scale*,
    below): near the parameter `τ_d` of #13009, the Struwe piece and its
    join with the line are replaced by one turn `M` in the sufficient
    form, which slides in from smaller `y` and then stays fixed, while
    the family of #13009 goes on moving underneath. Near `τ_d` the slope
    of that family stops at `d_A = 3 / 2` and its lead-in stops at the
    height it has at `τ_d`, so that afterwards only the scale moves, and
    no part of a leaf moves inward where it has weight. The leaf at
    `τ_A`, a short run past `τ_d`, is `T_A`, the leaf that #12998
    starts from: in the sufficient form at every radius, the axis
    included, with the outer part of #13009 (the line joined to `Θ_A`)
    kept as it is. The family goes on past `τ_A` as the moving family
    `G σ` of #12998. Write everything as in #13008
    and #13009, in the variable `y` of `Q τ y = G τ (ℓ̂₀ * y) / ℓ̂₀`, and
    `O τ = Q τ` for the leaves of `slopeProfile`. At `τ_d` write
    `δ = δ' τ_d` for the scale grown along the route, `K = K_A = exp (16 / 9)`,
    `ℓ_A = ℓ₁A` for the height of the line, which the route holds fixed,
    and `y_A = y_x τ_d = ℓ_A + δ * (Ψ (3 / 2) + I (exp (1 / 9)))`
    for the point of slope `1 / 3`, and measure heights near the turn in
    units of the scale, `u = (y - ℓ_A) / δ`. Write `F`, `κ` as in the
    item of the profile (#12719): `0 ≤ F' ≤ 1`, `0 ≤ F'' ≤ 2`, `F' = 0`
    on `Iic 0`, `F y = y - κ` on `Ici 1`, and so
    `max (y - κ) 0 ≤ F y ≤ max y 0` and `κ ∈ Icc 0 (3 / 4)`.
    - *Why a new turn, and why this one.* Over `y`, with `φ = ρ ^ 2`, the
      sufficient form with the margin `ε` is `φ'' ≤ 2 * (1 - 2 * ε)` and
      `φ' ≤ 2 * (1 - 2 * ε) * y`. On the Struwe piece
      `φ'' / 2 = 1 / 2 + log (ρ / δ)`, up to `1 / 2 + log (2 * K)` on
      the join, so the leaf `O τ_d` is not in that form there; below the
      point of slope `1 / 3` it is (*The lower part of `O τ_d`* below),
      and so is the line, `φ'' / 2 = 1 / d_A ^ 2 = 4 / 9`. Three facts fix
      the shape of the replacement.
      - It must lie inside the Struwe piece of `O τ_d` and outside its
        line: the join used is a smoothed minimum
        `smoothedMin h M (O τ)`, which keeps a margin at every crossing
        (`isShapeLevelMarginAt_shapeGraphOverR_smoothedMin`)
        and moves outward when its arguments do; a smoothed maximum
        has no margin over steep parts (*No cut over steep parts* in
        the sub-item of #12964, which no lemma states, so its pointwise
        form, which the approving review of #12969 asks for, is not
        needed here). For the minimum to be `M` on the
        Struwe piece and `O τ_d` on the line, `M` lies below the first
        and crosses the second outward.
      - `M` cannot simply be the hyperbola `ρ ^ 2 = c + (y - y₀) ^ 2 / d_A ^ 2`
        that the split of #12999 suggested: its asymptote has the slope
        of the line, so once it lies inside the Struwe piece it stays
        inside the line, and the minimum never returns to the line. A
        larger constant curvature `k_M = 1 / 2 ∈ Ioo (4 / 9) 1` crosses
        the line outward, and is in the sufficient form with
        `ε_A = (1 - k_M) / 2 = 1 / 4`. Then `1 / d_A ^ 2 = 4 / 9 ≤ 1 - 2 * ε_A`,
        as #12999 asks, and `ε_A ∈ Ioc 0 (3 / 8)`, as #12998 asks.
      - The cylinder of `O τ_d` cannot be lifted to that of a turn of
        size `δ`: the family of #13009 moves it only with the scale and
        the translation of the lead-in, so in units of `δ` it stays
        where *The lower part of `O τ_d`* puts it. So `M` meets the lead-in of
        `O τ_d` on its exponential part, just below `y_A`, and the
        minimum keeps the cylinder and the lead-in of `O τ` below that.
    - *The turn*, in a new file `Surround/RampTurn.lean`, importing
      `Surround/RampFamily.lean` (for `F`) and `ConvexShape/Margin.lean`:
      for `c, k, w > 0` and `y₀ > 0`,
      `rampTurnSq c k w y₀ y = c ^ 2 + 2 * k * w ^ 2 * ∫ t in 0..(y - y₀) / w, F t`
      and `rampTurn c k w y₀ y = √(rampTurnSq c k w y₀ y)`, with `_def`
      lemmas. With `z = (y - y₀) / w` and `φ = rampTurnSq c k w y₀`:
      `φ = c ^ 2` on `Iic y₀`, `φ' = 2 * k * w * F z`, `φ'' = 2 * k * F' z`,
      so `0 ≤ φ'' ≤ 2 * k` and `0 ≤ φ' ≤ 2 * k * max (y - y₀) 0`; and
      `c ^ 2 + k * max (y - y₀ - κ * w) 0 ^ 2 ≤ φ y ≤ c ^ 2 + k * max (y - y₀) 0 ^ 2`,
      from the bounds on `F`. At every `s ≥ 0` the function
      `s ↦ φ (√s)` meets `T' + 2 * s * max T'' 0 ≤ k`, so for `k < 1`
      `isShapeLevelMarginAt_of_graph` gives the margin `(1 - k) / 2` at
      every point, the axis included. `rampTurn` is nondecreasing, and
      convex once `k * w ^ 2 ≤ c ^ 2` (`2 * φ * φ'' ≥ φ' ^ 2`: on
      `Icc y₀ (y₀ + w)` from `F ^ 2 ≤ F'`, past it from
      `2 * ∫ t in 0..z, F t ≥ F z ^ 2`); its slope is then at most
      `2 * √k`. It is smooth in `(c, k, w, y₀, y)` where `c, w > 0`.
    - *The constants*, in units of `δ`: `M = rampTurn (4 * δ / 5) (1 / 2) (δ / 10) (y_A - 17 * δ / 20)`,
      so the cylinder `4 * δ / 5` reaches up to `u₀ = u_A - 17 / 20` with
      `u_A = Ψ (3 / 2) + I (exp (1 / 9))`, and `k_M * w ^ 2 ≤ c ^ 2`. The
      width of the minimum is `h = δ / 100`. Numerically (`I` by its
      integral `∫ s in 0..√(log x), 2 * exp (s ^ 2)`): `K ≈ 5.917`,
      `I K ≈ 5.617`, `Ψ (3 / 2) ≈ 3.258`, `I (exp (1 / 9)) ≈ 0.692`, so
      `u_A ≈ 3.950` and `u₀ ≈ 3.100`; the Struwe radius `x * δ` sits at
      `u = Ψ (3 / 2) + I x`, which is about `6.96`, `9.74` and `12.91`
      for `x = 3 * K / 5`, `6 * K / 5` and `2 * K`.
    - *The lower part of `O τ_d`.* On `Icc (y_A - 4 * δ) (y_A - δ / 4)`
      the lead-in is `exp (1 / 9) * δ * exp (-(y_A - y) / (2 * δ))`
      (there `g_β = 2 * δ` and the label term is absent), so its
      `φ'' / 2 = 2 * ρ' ^ 2 = ρ ^ 2 / (2 * δ ^ 2)`, at most `0.39` while
      `ρ ≤ 7 * δ / 8`; it is convex and nondecreasing. Below
      `y_A - 4 * δ` it is at most `exp (-17 / 9) * δ < 0.152 * δ`, and
      on the cylinder and the raised lead-in `ρ' ≤ 1 / 12` and
      `|ρ * ρ''| ≤ 1 / 32` plus a multiple of `δ ^ 2` (the bounds of the
      bottom, #12824, which #12910 keeps up to the crossing), with
      `ρ * ρ' ≤ δ`; between `y_A - 4 * δ - ξ₀ * δ` and `y_A - 4 * δ`, where
      `g_β` has slope in `Icc (-1) 0`, `ρ * ρ'' ≤ 2 * ρ' ^ 2` with
      `ρ ≤ 0.152 * δ`; so every point of `O τ_d` of radius at most
      `7 * δ / 8` is in the sufficient form with `ε_A = 1 / 4`, with
      room.
    - *The comparisons at `τ_d`*, each with room above `h`:
      - (a) below the turn: `O τ_d ≤ M - h` on `Iic (y₀ + w)`, as there
        `O τ_d` is at most the lead-in at `u = 3.2`, below `0.769 * δ`,
        and `M ≥ 4 * δ / 5`;
      - (b) on the Struwe piece and the join: `M ≤ O τ_d - h` on the
        heights from `u₁ ≈ 3.36` (where `M` passes below the lead-in)
        to `u = 10`, from the upper
        bound on `rampTurnSq` and the lower bounds of `O τ_d`: the
        lead-in up to `u_A - 1 / 4`, `min` of the lead-in and the Struwe
        piece less `δ / 200` on the crossing, the Struwe radius up to
        `3 * K * δ / 5`, the minimum of the Struwe radius and the line
        less `K * δ / 20` on the join (`min_sub_le_smoothedMin`), and
        the line from `6 * K * δ / 5` on (checked on a grid of step
        `δ / 500`); the binding heights are near `u₁`, with room of
        only about `0.012 * δ` against `h = 0.01 * δ` (approving review
        of #13058), so the building issue checks (b) with the grid step
        well below that room;
      - (c) beyond: from `y_j = ℓ_A + 60 * δ` on, `M ≥ O τ_d + h + δ / 20`:
        there `O τ_d` is at most the line `(y - ℓ_A) / d_A`
        (`smoothedMin_le_min`, for its join with `Θ_A`), the lower bound on
        `rampTurnSq` gives `M ≥ 40.19 * δ` against `40 * δ` at `u = 60`,
        and past it the slope of `M`, at least `0.706`, exceeds `2 / 3`.
      Between (a) and (b), and between (b) and (c), both arguments of
      the minimum are nondecreasing and in the sufficient form with
      `ε_A`: the lead-in of radius below `0.87 * δ` and `M`; `M` and the
      line. These are comparisons of shapes in units of `δ`, so they
      hold with the grown scale `δ = δ' τ_d` as with any other.
    - *The schedules*, in a new file `Surround/HandoverProfile.lean`,
      importing `Surround/SlopeProfile/Basic.lean` and `Surround/RampTurn.lean`,
      each with its `_def` lemma, on the schedules of #13009 (the slope
      `d τ` with `d ^ 2` rising at the label rate `64 / 5`, the scale
      `δ' τ` growing at the label rate `2`, the height `ℓ_A` fixed):
      `handoverStartParam` (`τ_m`), where `d = 29 / 20`, that is
      `τ_m = τ_w + w * κ + 5 * ((29 / 20) ^ 2 - d₀ ^ 2) / (64 * ε)`, so
      `ε * (τ_d - τ_m) = 59 / 5120 ≥ 0.0115`; the stop of the slope,
      with `w_d = (τ_d - τ_m) / 4`, at `τ_c = τ_d - κ * w_d`
      (`handoverStopParam`), and the stopped label
      `σ_h τ = τ - w_d * F ((τ - τ_c) / w_d)` (`handoverStopLabel`), so
      that `∂σ_h/∂τ = 1 - F' ((τ - τ_c) / w_d) ∈ Icc 0 1`, `σ_h = τ` on
      `Iic τ_c`, `σ_h ≤ min τ τ_d`, and `σ_h = τ_d` from
      `τ_A = τ_c + w_d = τ_d + (1 - κ) * w_d` (`handoverLeafParam`) on,
      with `ε * (τ_A - τ_d) ≤ ε * w_d = 59 / 20480 ≤ 0.0029`;
      `handoverEndParam` (`τ_A⁺ = τ_A + 1 / (200 * ε)`); and the shift
      `a τ = a₀ * (1 - F' ((τ - τ_s) / w_a))` (`handoverShift`), with
      `a₀ = 20 * δ`, `τ_s = τ_m + (τ_d - τ_m) / 4` and
      `w_a = (τ_d - τ_m) / 2`. So `a = a₀` on `Iic τ_s`, `a = 0` from
      `τ_n = τ_s + w_a = τ_m + 3 * (τ_d - τ_m) / 4` on, `a` is
      nonincreasing, and `(1 / ε) * |∂a/∂τ| ≤ 2 * a₀ / (ε * w_a) ≤ 7100 * δ`.
      The stop begins after the turn is in place:
      `τ_c ≥ τ_d - 3 * w_d / 4 > τ_n`.
      The stopped slope `d (σ_h τ)` rises to `3 / 2`, reached at `τ_A`,
      with `(1 / ε) * ∂(d (σ_h τ) ^ 2)/∂τ ∈ Icc 0 (64 / 5)`.
      On `Icc τ_m τ_A⁺` the scale `δ' τ` lies in `Icc (0.977 * δ) (1.016 * δ)`,
      and on `Icc τ_m τ_d` the point of slope `1 / 3` moves to smaller `y`:
      `(1 / ε) * ∂y_x/∂τ = δ' * (2 * (Ψ d + I (exp (1 / 9))) + 32 * Ψ' d / (5 * d))`,
      with `Ψ' d = K d * (1 - 4 / d ^ 2)`, lies between `-19 * δ'` and
      `-6 * δ'` there (numerically, on a grid of `d` over
      `Icc (29 / 20) (31 / 20)`; about `-18.3 * δ'` and `-7.0 * δ'` at
      the ends), so `y_x τ ≥ y_A` on `Icc τ_m τ_d`. The lead-in of the
      hand-over sits at `y_h τ = y_x (σ_h τ)`, the point of slope `1 / 3`
      of #13009 at the stopped label: `y_h = y_x` on `Iic τ_c`, `y_h` is
      nonincreasing, `y_h ≥ y_A` on `Icc τ_m τ_A⁺`, and `y_h = y_A` from
      `τ_A` on.
    - *The formula.* The base leaf is that of #13009 with its slope and
      its lead-in stopped: `handoverBase δ₀ α γ ℓ μ γ_e τ Y` is the
      formula of `slopeProfile` with `d (σ_h τ)` in place of `d τ` and
      the lead-in at `ŷ_x = ℓ̂₀ * y_h τ` and `ŷ_h = ŷ_x - 4 * δ̂`, the
      scale `δ' τ` and every other schedule at `τ`, written out, with
      `handoverBase_def`. On `Iic τ_c` it is `slopeProfile`
      (`handoverBase_eq_slopeProfile`), as there `σ_h = τ`. Past `τ_c`
      its leaves have the pieces of the leaves of #13009 at the slope
      `d (σ_h τ) ∈ Icc (29 / 20) (3 / 2)` and the scale `δ' τ`, except
      that the point of slope `1 / 3` of the lead-in lies below that of
      the Struwe piece by
      `ℓ̂₀ * (δ' τ - δ' (σ_h τ)) * (Ψ (d (σ_h τ)) + I (exp (1 / 9)))`,
      at most `ℓ̂₀ * δ / 15`, as `ε * (τ - σ_h τ) ≤ 0.008`;
      that offset matters nowhere, as their crossing has no weight in
      the minimum below on `Icc τ_c τ_A⁺` (comparison (4)). Write `B τ`
      for the leaf of `handoverBase` in `y`; `B τ = O τ` on `Iic τ_c`. With
      `M_a = rampTurn (4 * δ / 5) (1 / 2) (δ / 10) (y_A - 17 * δ / 20 - a)`,
      the turn `M` translated by `a` to smaller `y`,
      `handoverProfile δ₀ α γ ℓ μ γ_e τ Y =
      smoothedMin (ℓ̂₀ * δ / 100) (ℓ̂₀ * M_{a τ} (Y / ℓ̂₀)) (handoverBase δ₀ α γ ℓ μ γ_e τ Y)`,
      with `M`, `a` and their constants written out, and
      `handoverProfile_def`, on `Ioo τ_m τ_A⁺ ×ˢ Ioi 0`; in `y` it is
      `smoothedMin h M_{a τ} (B τ)`, at every radius. As `rampTurn` is
      nondecreasing, `M_a ≥ M` for `a ≥ 0`, and `M_a = M` from `τ_n`
      on. No outer part is joined to it: beyond the turn the leaf is
      that of #13009, the line joined to `Θ_A` (below).
    - *Where it is the old family.* (1) On `Iic (y₀ + w) = Iic (y_A - 3 * δ / 4)`,
      `B τ ≤ M - h ≤ M_{a τ} - h` for every `τ ∈ Icc τ_m τ_A⁺`: there
      `B τ` is at most its lead-in
      `exp (1 / 9) * δ' * exp (-(y_h τ - y) / (2 * δ'))`, which, with
      the bounds of *The schedules*, is at most `0.785 * δ` at
      `y_A - 3 * δ / 4`, and the cylinder and the lower lead-in are
      below `0.16 * δ`; so the cylinder and the curvature ramp of
      `M_{a τ}`, which lie in `Iic (y₀ - a τ + w)`, never have weight.
      (2) For `τ ∈ Icc τ_m τ_s`, `M_{a₀} ≥ O τ + h` at every `y`: with
      `κ * w ≤ 0.075 * δ`, `M_{a₀} ≥ max (4 * δ / 5) (√(1 / 2) * (u + 16.8) * δ)`
      for `u ≥ -16.8`, while `O τ` is at most `0.16 * δ` on `Iic ℓ_A`,
      at most `1.2 * δ` up to `u = 3.3` (below the crossing at
      `ŷ_x - δ̂ / 4`), at most `2 * K (29 / 20) * δ' ≤ 13.5 * δ` until
      it is its line, and at most its line `u * δ / d` with
      `1 / d ≤ 20 / 29 < √(1 / 2)` beyond (`smoothedMin_le_min`, for the
      join of the line with `Θ_A` too): `M_{a₀}` is at least `11.8 * δ`
      from `u = 0` on, at least `14.2 * δ` from `u = 3.3` on, and lies
      more than `11.8 * δ` outside the line. So `handoverProfile = slopeProfile`
      at every radius on `Ioc τ_m τ_s`, an open interval of parameters,
      by `smoothedMin_eq_right`, and the family of #12997 is
      `slopeProfile` before it and `handoverProfile` after it. The
      line falls neither in height nor, at a fixed `y`, outward, so the
      turn is brought in by the translation `a` rather than by a fall
      of the line under a fixed `M`.
      (3) For `τ ∈ Icc τ_n τ_A⁺`, `M ≥ B τ + h` from `u = 100` on, as
      there `M - u * δ / d ≥ (0.707 - 0.673) * u * δ - 2.25 * δ`; and for
      `τ ∈ Icc τ_s τ_n`, `M_{a τ} ≥ M`, with `1 / d ≤ 0.684`, from
      `u = 100` on as well. So `M_{a τ}` has weight only at heights
      `u ≤ 100`, where the leaf has radius at most `70 * δ`.
      (4) For `τ ∈ Icc τ_c τ_A⁺`, (b) holds for `B τ`: `M ≤ B τ - h` at
      the heights from some `u₁ τ ≤ 3.46` to `u = 50`. Its leaves differ
      from `O τ_d` only by a scale `s * δ` with
      `s ∈ Icc (exp (-2 * 0.0022)) 1.016`, the lead-in at
      `y_h ≤ y_A + δ / 20`, the Struwe piece raised by at most `δ / 20` through the slope, and
      the line `u * δ / d` with `d ∈ Icc 1.49 (3 / 2)`; checked on a grid
      of step `δ / 500` with the lower bounds of (b), the room is at
      least `0.01 * δ` near `u₁ τ` and `0.039 * δ` from `u = 3.7` on,
      so the crossing of the lead-in with the Struwe piece (at
      `Icc (u_A - 1 / 4) (u_A + 1 / 4)` in units of the scale), the
      Struwe piece and its join with the line have no weight in
      `handoverProfile` there. Below `u₁ τ` the lead-in crosses `M` at
      a radius at most `0.85 * δ`.
    - *The leaf `T_A`*, at `τ_A`. There the slope is `3 / 2`, the
      lead-in sits at `y_A`, `a = 0`, and the scale is `s_d * δ` with
      `s_d = exp (2 * ε * (τ_A - τ_d)) ≤ 1.0058`. By (1), (4) and (c),
      which holds for `B τ_A` as its line is that of `O τ_d`, the leaf
      is the cylinder and lead-in of `B τ_A` up to the crossing with
      `M`, at a radius in `Icc (3 * δ / 4) (7 * δ / 8)`, then the turn `M`, with
      the cylinder `4 * δ / 5` and curvature `k_M = 1 / 2` from
      `y₀ = y_A - 17 * δ / 20`, and from `y_j = ℓ_A + 60 * δ` the leaf
      `B τ_A`, there that of #13009: the line of slope
      `1 / d_A = 2 / 3` over `y` at the height `ℓ_A`, joined over `y` to `Θ_A` by the smoothed
      minimum of width `w₀A` at the line radii
      `Icc (d_A / 100) (11 * r_x / 10)`, with `r_x ≤ 0.049`, and `Θ_A`
      beyond. This is the leaf of *The end* of *The route*. It is in the
      sufficient form with `k = 1 / 2`, that is `ε_A = 1 / 4`, at every
      point, over `y`:
      - the cylinder and lead-in by *The lower part of `O τ_d`*, which
        holds for `B τ_A` at the scale `s_d * δ` with the radius bound
        `7 * s_d * δ / 8`, the turn
        by *The turn*, the line with `ρ * ρ'' + ρ' ^ 2 = 4 / 9` and
        `ρ * ρ' = 4 * (y - ℓ_A) / 9 ≤ y / 2`;
      - `Θ_A` where it has weight: there the line radius is at least
        `d_A / 100 = 0.015`, so `y ≥ ℓ_A + 0.0225`, past
        `√(1 + 16 * γ'_A ^ 2)`, and `Θ_A` is the standard leaf, with
        `ρ * ρ' = y / 64`, `ρ'' < 0` and
        `ρ' ^ 2 = y ^ 2 / (64 * (y ^ 2 - 1)) ≤ 0.37`, as `y ≥ 1.022`.
        It fails `ρ' ^ 2 ≤ 1 / 2` below `y ≈ 1.016`, where it has no
        weight;
      - the two crossings over `y` (lead-in and `M`, `M` and the line)
        and the join of the line with `Θ_A`, by the following lemma,
        in `ConvexShape/Margin.lean`: let `ρ₁`, `ρ₂` be positive at
        `y > 0`, and let each `ρᵢ` that has weight at `y` (that is,
        unless the other is smaller by at least the width, as in
        `smoothedMin_eq_min`) be `C²` at `y`, nondecreasing there, and
        have `max (ρᵢ * ρᵢ'') 0 + ρᵢ' ^ 2 ≤ k` and `ρᵢ * ρᵢ' ≤ k * y`;
        then `smoothedMin h ρ₁ ρ₂` has the same two bounds at `y`. Its
        slope is the weighted mean of theirs (`deriv_smoothedMin_weighted`),
        and its second derivative at most the weighted mean
        (`iteratedDeriv_two_smoothedMin_weighted`); as
        `smoothedMin ≤ min` (`smoothedMin_le_min`) and the leaves are
        positive, `ρ * ρ''` is at most the weighted mean of
        `max (ρᵢ * ρᵢ'') 0`, and the square of a mean is at most the
        mean of the squares. No convexity is asked, which the standard
        leaf lacks. In the variable `s = y ^ 2` the two bounds read
        `T' + 2 * s * max T'' 0 ≤ k`, the hypothesis of
        `isShapeLevelMarginAt_of_graph` and the form of (G2) of #12998.
      So `T_A` meets (G2) of #12998 with `ε_A = 1 / 4 ∈ Ioc 0 (5 / 18)`
      at every `s ≥ 0`, the axis included, with `0 < T_A` and
      `0 ≤ ∂T_A/∂s`.
    - *(G3) and (G4) for `T_A`.* Beyond the line radius `11 * r_x / 10 ≤ 0.054`,
      that is from `y = ℓ_A + 0.081 ≤ 1.0811` on, the leaf is `Θ_A`, the
      standard leaf there, so `T_A s = (s - 1) / 64` for
      `s ≥ s_A = 6 / 5`: (G3). For (G4), take `θ_A = γ_e ^ 2`. The radius
      of `T_A` is at most `41 * δ` up to `y_j` (`M` there, from the
      upper bound on `rampTurnSq` at `u = 60`), and from `y_j` on at
      most `min` of the line and `Θ_A`, which is at most the standard
      leaf: the line `2 * (y - ℓ_A) / 3 ≤ 2 * (y - 1) / 3` lies inside
      `√(y ^ 2 - 1) / 8` for `y ≤ 1 + 9 / 128`, and beyond `Θ_A` is the
      standard leaf. So `T_A s ≤ max ((41 * δ) ^ 2) ((s - 1) / 64)`,
      while `T_{θ_A} ≥ θ_A` and `T_{θ_A} s ≥ (s - 1) / 64` (*The leaves
      of #12910 lie below* in the upper stretch); and `41 * δ ≤ γ_e`, as
      `δ ≤ 1.44 * δ'_A`, `δ'_A ≤ d₀ ^ 3 / 100` (`δ'_B` of #12909) and
      `d₀ ≤ 2.7 * γ_e`, so
      `T_A ≤ T_{θ_A}`. The same holds for every `θ_A ∈ Icc (γ_e ^ 2) (2 * γ_e ^ 2)`.
      As `T_θ` is nondecreasing in `θ` and `θ σ ≥ θ_A` (*The hypotheses
      on `G`* of #12998), a fixed `T_A` meets (G4) once
      `T_A ≤ T_{θ_A}`, as here; a moving `G σ` has to keep it.
    - *Outside the leaf at `τ_g`.* Every leaf of `Icc τ_m τ_A⁺`, `T_A`
      included, lies at every `y` outside the leaf at `τ_g` up to the
      dilation of its run, by the sharp bound of *The inward motion
      under `k ≥ 0`*: `k ≥ 0` at every point of every leaf from `τ_g`
      on (*The speed* below and those of #13008 and #13009). Where the
      leaf is the line of `B τ`, the line of #13009 at a slope at most
      `3 / 2`, the direct check of *Outside the leaf at `τ_g`* of
      #13009 confirms it, the line and its join with `Θ_A` included, so
      at every height from `y_j` on for `T_A`. So the leaf handed to
      #12998 is reachable, and *The inner part of #13010* in
      *An obstruction* (#13109) no longer applies: the run
      `υ τ_A ≤ 0.176 + 0.0029` is about the `0.176` of the route, not
      of order `γ_e ^ 2`, and the line is
      not cut at a radius inside the standard leaf.
    - *Smoothness.* `handoverProfile` is smooth in `(τ, Y)` on
      `Ioo τ_m τ_A⁺ ×ˢ Ioi 0`: `handoverBase` as `slopeProfile` is by
      #13009, with `σ_h` and `y_h` smooth in `τ` and
      `d (σ_h τ) ≤ 3 / 2 < 8 / 5`, `M_a` smooth in `(a, y)`
      (`rampTurn` in `y₀`), `a` smooth in `τ`, the width fixed and
      positive. With (2) the family of #12997 is
      smooth across `τ_m`.
    - *The speed*, `k = (λ - 1) / 2 + (1 / ε) * ∂(log G)/∂τ`. Before
      `τ_A` neither argument moves outward everywhere: the line of `B τ`
      moves to smaller radii at a fixed `y` while `d` grows
      (`∂r/∂d = -r / d`), and `M_{a τ}` moves to larger `y` as `a`
      falls. The speed is read off the arguments instead. Where the leaf
      is `B τ`: on `Iic τ_c` that of #13009. Past `τ_c` the terms of
      #13009 in `d` and in the height of the lead-in come weighted by
      `∂σ_h/∂τ ∈ Icc 0 1`, so the inward ones only shrink, and
      `k ≥ λ / 5` from the crossing on, `k = (λ - 1) / 2 ≥ λ / 5` on
      the line from `τ_A` on, where it is at rest with `λ ≥ 12`, and on
      `Θ_A` as in #13009. On the lead-in the scale moves it outward at
      its nonincreasing height `y_h`: on
      `Icc (y_h - 4 * δ') (y_h - δ' / 4)`, where it is
      `exp (1 / 9) * δ' * exp (-(y_h - y) / (2 * δ'))`,
      `(1 / ε) * ∂(log ρ)/∂τ ≥ 2 * (1 + (y_h - y) / (2 * δ')) ≥ 2`, and
      on `Iic ŷ_h` at least `2` as well, from
      `∂(log L)/∂(log δ̂) ≥ 1` (*The scale* of #12910) at a fixed
      `ŷ_h` and the fall of `ŷ_h = ŷ_x - 4 * δ̂`, a translation that
      raises it (*The lead-in in translation* of #13008); so
      `k ≥ λ / 2 + 3 / 2` on the lead-in. Were the lead-in kept at a
      fixed height `(y_x - ℓ_A) / δ'` in units of the scale, as in
      #13009, the scale alone would move its upper part inward: at a
      fixed slope `∂(log ρ)/∂(log δ') = 1 - u / 2` there, negative for
      `u > 2`, where it still has weight. So the lead-in stops with the
      slope.
      On `M_{a τ}`, where it has weight, its slope is at least that of
      `M` past `y₀ + w` (at least `k_M * w * (1 - κ) / M ≥ 1 / 5600`),
      its radius at most `70 * δ` and its height near `1`, so its
      log-slope `λ_M ≥ 1 / (10 ^ 6 * δ)`, and its motion is
      `(1 / ε) * ∂(log M_{a τ})/∂τ ≥ -(1 / ε) * |∂a/∂τ| * λ_M / y ≥ -7200 * δ * λ_M`,
      so `k_M ≥ λ_M / 5`; from `τ_n` on `M` is at rest and
      `k_M = (λ_M - 1) / 2 ≥ λ_M / 5`. By (1), `M_{a τ}` has no weight where it is
      still a cylinder or on its curvature ramp, so no point at rest has
      a small `λ`. Across the minimum, with its width fixed in `τ`,
      `ρ * (k + 1 / 2)` is the weighted mean of the
      `ρᵢ * (kᵢ + 1 / 2)` and `ρ * λ` that of the `ρᵢ * λᵢ`
      (`deriv_smoothedMin_weighted`, in `y` and in `τ`), with `ρ ≤ ρᵢ`;
      so `k ≥ λ / 14` wherever `M` has weight, from `k ≥ λ / 14` on the
      lead-in of #13009 and `k ≥ λ / 5` on the rest, and as `λ` is huge
      there, `k ≥ 1 / 2` too. From above, `∂(log G)/∂τ` is at most that
      of `B τ` times `B τ / G ≤ 2` plus `7200 * δ * λ_M`, so the bound
      of *The speed* of #13009 holds with a factor `2` and an added
      multiple of `λ`.
    - *Second derivatives.* Those of `B τ`: those of #13009, with, past
      `τ_c`, the terms of `σ_h`, where
      `(1 / ε) * |∂²σ_h/∂τ²| ≤ 2 / (ε * w_d) ≤ 700`; those of
      `M_{a τ}`, where
      `(1 / ε) ^ 2 * |∂²a/∂τ²| ≤ a₀ * C_F / (ε * w_a) ^ 2 ≤ 7 * 10 ^ 5 * C_F * δ`,
      with `C_F` the bound on `|F'''|`,
      and the derivatives of `rampTurn` in `y₀` are those in `y`; and
      the terms of the minimum: by `iteratedDeriv_two_smoothedMin_weighted`,
      at most `C / h` times the square of the difference of the
      derivatives in `τ` (or in `τ` and `Y`) of the two arguments; as
      the leaf has radius at most `70 * δ = 7000 * h` wherever both
      have weight, `(1 / ε) ^ 2 * ∂²(log G)/∂τ²` and
      `(1 / ε) * Y * ∂²(log G)/∂τ∂Y` stay within an absolute factor of
      those of #13009, so within a power of `1 / γ_e` of `k ^ 2 + 1`,
      uniformly in `δ₀`.
    - *The margin* on every leaf of `Ioo τ_m τ_A⁺`, at every `Y`, the
      axis included: that of #13009 where the leaf is `B τ` (`γ ^ 2 / 13`,
      and `1 / 200` up to the split; past `τ_c` only the pieces of
      #13009 below the crossing and from the line on have weight, by
      (4)), `1 / 4` where it is `M_{a τ}`, and
      at the crossings `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin_of_imp`
      with `ε = 1 / 200`: the width `h` is below both radii (`M ≥ 4 * δ / 5`),
      both slopes are at most `3 / d ≤ 2.1`, so `2 * ε * (1 + ρ' ^ 2) ≤ 1`,
      and `h * (|ρ₁'| + |ρ₂'|) ≤ 2 * y`. So every leaf has the margin
      `γ ^ 2 / 13`, and `T_A` the margin `1 / 4` of the sufficient form
      at every point. The bounds on each leaf of #13009 hold with
      `B_A = 2 / γ'_A`, as the slope of `M` is at most `√2`, and
      `ρ * |ρ''|` stays bounded by an absolute constant on `M`.
    - *The motion past `τ_A`.* On `Icc τ_A τ_A⁺` the slope is `3 / 2`,
      the lead-in sits at `y_A` and `a = 0`, so only the scale moves,
      by a factor at most `exp (1 / 100)`. `M`, the line, its join
      with `Θ_A` and `Θ_A` are at rest, and the cylinder and the
      lead-in move outward, `(1 / ε) * ∂(log ρ)/∂τ ≥ 2` (*The speed*).
      The crossing of the lead-in with the Struwe piece, the Struwe
      piece and its join with the line move inward with the scale (the
      cost of the growing scale in #13009), but by (4) they have no
      weight in `handoverProfile` there, and where `B τ` has weight it
      is its lead-in, below the crossing, or its line and `Θ_A`. The
      width `h` is fixed, so `∂G/∂τ` is the weighted mean of the
      `∂ρᵢ/∂τ` of the arguments that have weight
      (`deriv_smoothedMin_weighted` in `τ`), and `0 ≤ ∂G/∂τ` at every
      `Y` of every leaf of `Icc τ_A τ_A⁺`. Each of these leaves has the
      pieces of `T_A` at a scale in `Icc δ (1.016 * δ)`, with (1), (4)
      and (c), so it is in the sufficient form with `ε_A = 1 / 4` at
      every `s ≥ 0` and has the bounds of *(G3) and (G4) for `T_A`*,
      as `M` and `Θ_A` are fixed. So, with `σ = ε * (τ - τ_A)` as in
      *The label* of #12998, `G σ s` is the square of the radius of
      the leaf `τ_A + σ / ε` of `handoverProfile` at the height `√s`
      in `y`, extended to `s < 0` by its value at `0`, where each
      leaf is its cylinder. It has `G 0 = T_A` and meets (G1)–(G4) of
      #12998 on `Icc 0 σ₁` with `ε_A = 1 / 4`, `s_A = 6 / 5` and
      `θ_A = γ_e ^ 2`: (G1) on `Ioo (-1 / 1000) (σ₁ + 1 / 1000)`, as
      `σ₁ + 1 / 1000 ≤ 0.00475 < 1 / 200` (`γ_e ≤ 1 / 200`); (G2) by the
      above; (G3) as `Θ_A` is fixed; and (G4) as
      `G σ s ≤ max ((41 * δ) ^ 2) ((s - 1) / 64) ≤ T_{θ_A} s ≤ T_{θ σ} s`.
      Its speed is positive at every point,
      `2 * G * k = s * ∂G/∂s - G + ∂G/∂σ > 0`, with the bound part by
      part in *The speed near the start* of the item of #13071 below:
      `k ≥ 3 / 2` on the cylinder and the lead-in, `k ≥ λ / 5` from the
      crossing with `M` on, and `k = (λ - 1) / 2 > 0` on the standard
      part of `Θ_A`, where `λ > 1`.
    - *What #13000 and #12998 can use.* `T_A`, the leaf at `τ_A`, whole,
      and the moving family `G σ` from it of *The motion past `τ_A`*:
      the leaves of `handoverProfile` relabelled, as #12998 takes them,
      with (G1)–(G4) of #12998. Its outer part is that of #13009, the
      line joined to `Θ_A`; no join beyond a radius `r_c`, and no
      outer part of #13000, is needed. A leaf at rest has `k < 0`
      where `λ < 1` (*Why the start is a family, not one leaf* of
      #12998); here only `M`, the line and `Θ_A` are at rest past
      `τ_A`, and `λ > 1` wherever a part is at rest, while the
      cylinder and the lead-in move with the scale. The item of #13071
      below states `G` in the form of #12998, with the bounds that
      #12993 reads on its leaves and a lower bound on
      `s * G' - G + ∂G/∂σ`.
    - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33 and
      4.34, with Lemma 4.31 for the Struwe piece, Lemma 4.19 and
      Remark 4.20 for the join of the line with the standard leaf, and
      Proposition 4.30 for margins read off a shape. The turn of
      constant curvature, its translation, the hand-over under the
      moving family, the stop of the slope and of the lead-in, and the
      comparisons are this design's.
    - *Building issues*, in order, each with its blockers:
      - `rampTurnSq` and `rampTurn` with their `_def` lemmas, the values
        on `Iic y₀`, the two derivatives, the two-sided bounds, the
        slope bound, monotonicity and convexity for `k * w ^ 2 ≤ c ^ 2`,
        smoothness in `(c, k, w, y₀, y)`, the sufficient form
        `T' + 2 * s * max T'' 0 ≤ k` at every `s ≥ 0` and the margin
        `(1 - k) / 2` (`Surround/RampTurn.lean`), about 250 lines,
        blocked by the building issue of `rampLeafSq` (#12587, for `F`)
        and by that of `isShapeLevelMarginAt_of_graph`.
      - The sufficient form of a smoothed minimum of two positive,
        nondecreasing leaves over `y`, with the hypotheses only on the
        arguments that have weight and `max (ρᵢ * ρᵢ'') 0` in place of
        `ρᵢ * ρᵢ''` (`ConvexShape/Margin.lean`), about 100 lines,
        blocked by the building issue of `isShapeLevelMarginAt_of_graph`.
      - `handoverStartParam`, `handoverStopParam`, `handoverStopLabel`,
        `handoverLeafParam`, `handoverEndParam` and `handoverShift`
        with their `_def` lemmas, the bounds on the scale, on `y_x` and
        on `y_h` on `Icc τ_m τ_A⁺`, the bounds of *The lower part of `O τ_d`*,
        and the comparisons (a), (b), (c) and (1)–(4), with the
        numerical bounds on `I` and `Ψ'` that they use
        (`Surround/HandoverProfile.lean`), about 400 lines, blocked by
        the first and by the first three building issues of #13009.
      - `handoverBase` and `handoverBase_def`,
        `handoverBase_eq_slopeProfile`, `handoverProfile` and
        `handoverProfile_def`, smoothness, the
        agreement with `slopeProfile` on `Ioc τ_m τ_s`, the pieces of
        `T_A` and its sufficient form at every `s ≥ 0`, (G3) with
        `s_A = 6 / 5` and `T_A ≤ T_{θ_A}` for `θ_A ∈ Icc (γ_e ^ 2) (2 * γ_e ^ 2)`,
        the same for every leaf of `Icc τ_A τ_A⁺` with `0 ≤ ∂G/∂τ`
        there, the margin, the speed and its second derivatives, as
        `exists_handoverProfile_bounds` and
        `exists_handoverProfile_motion` (same file), about 400 lines,
        blocked by the second and third, by the fourth and fifth
        building issues of #13009 and by the bounds building issue of
        the upper stretch (#12800) (for `T_θ ≥ θ` and
        `T_θ s ≥ (s - 1) / 64`). This item defines no predicate;
        #12993 states the family with `IsMarginLeafFamily` from these.

  - *The family `G` from `T_A` (#13071).* The moving family that
    #12998 starts from, stated in the form its hypotheses (G1)–(G4)
    take. It is the family of *The motion past `τ_A`* in the item of
    #13010, read over `s = y ^ 2` and relabelled by `σ`; it adds no
    motion of its own. Write everything as in that item, with
    `σ = ε * (τ - τ_A)` as in *The label* of #12998 and `σ₁ = 150 * γ_e ^ 2`.
    - *The definition*, in a new file `Surround/HandoverFamily.lean`,
      importing `Surround/HandoverProfile.lean` and
      `Surround/RampFamily.lean`:
      `handoverFamilySq δ₀ α γ ℓ μ γ_e σ s =
      (handoverProfile δ₀ α γ ℓ μ γ_e (τ_A + σ / ε) (ℓ̂₀ * √(max s (1 / 256))) / ℓ̂₀) ^ 2`,
      with `τ_A = handoverLeafParam …` and `ε` the label rate written
      out, and `handoverFamilySq_def`. Write `G` for it. So `G σ s` is
      the square of the radius `Q τ y` of the leaf `τ = τ_A + σ / ε`
      at `y = √s` for `s ≥ 1 / 256`. For `0 < s < 1 / 64` the point
      `Y = ℓ̂₀ * √s` is below `1 / 8`, as `ℓ̂₀ < 1`, and there every
      leaf is its cylinder (*The pieces of each leaf* of
      #12910, kept by #13008, #13009 and, by (1), by
      `handoverProfile`), so `G σ s` is the square of the cylinder
      radius `r σ` for all `s < 1 / 64`, and the cut-off at
      `1 / 256` only extends the leaf to `s < 0` by its value on the
      axis (`handoverFamilySq_of_lt`). No `G` defined by a
      `max s 0` would do: `handoverProfile` is defined for `Y > 0`.
    - *The start.* `G 0` is the leaf at `τ_A` over `s`, so
      `G 0 = T_A` (`handoverFamilySq_zero`).
    - *Its relation to `handoverProfile`.* For every
      `σ ∈ Ioo (-1 / 1000) (σ₁ + 1 / 1000)`, the leaf `G σ` is the
      leaf `τ_A + σ / ε` of `handoverProfile`, the family of #12997
      itself, and not a new motion that starts at `T_A`. Those
      parameters lie in `Ioo τ_m τ_A⁺`, as
      `ε * (τ_A - τ_m) ≥ 0.0115` and
      `σ₁ + 1 / 1000 ≤ 0.00475 < 1 / 200`. For `σ ≤ σ₀` the family of
      #12998 is `G σ` (*The start* there), so the joined family runs
      on as `handoverProfile` up to `τ_A + σ₀ / ε`, and #12992 joins
      `rampBlend G a_A σ₀ σ₁` on there with
      `a_A = γ_e ^ 2 + 1 / 128`.
    - *(G1)–(G4)*, with `ε_A = 1 / 4`, `s_A = 6 / 5` and
      `θ_A = γ_e ^ 2`, `c = 1 / 1000`:
      - (G1) `G` is smooth on `Ioo (-c) (σ₁ + c) ×ˢ Ioi (-c)`. On
        `s > 1 / 256` it is `handoverProfile`, smooth on
        `Ioo τ_m τ_A⁺ ×ˢ Ioi 0` (*Smoothness* of #13010), composed
        with maps smooth there; on `s < 1 / 64` it is `r σ ^ 2`, and
        `r σ` is the radius at `s = 1 / 256`, smooth in `σ`. The two
        open sets cover the domain.
      - (G2) for `σ ∈ Icc 0 σ₁` and `s ≥ 0`, from *The motion past
        `τ_A`*: each such leaf has the pieces of `T_A` at a scale in
        `Icc δ (1.016 * δ)` and is in the sufficient form with `k = 1 / 2`
        at every point, so `∂G/∂s + 2 * s * max (∂²G/∂s²) 0 ≤ 1 / 2`;
        `0 < G` and `0 ≤ ∂G/∂s` as its pieces are positive and
        nondecreasing; and `0 ≤ ∂G/∂σ = (1 / ε) * ∂G/∂τ`, the weighted
        mean of the motions of the arguments with weight, each
        outward or at rest.
      - (G3) `G σ s = (s - 1) / 64` for `s ≥ 6 / 5`, as `Θ_A` is at
        rest and is the standard leaf there.
      - (G4) `G σ s ≤ max ((41 * δ) ^ 2) ((s - 1) / 64) ≤ T_{θ_A} s`,
        by the argument of *(G3) and (G4) for `T_A`*, which uses only
        `M`, the line and `Θ_A`, all at rest past `τ_A`
        (`smoothedMin_le_min`); then `T_{θ_A} s ≤ T_{θ σ} s` by
        `rampLeafSq_le_rampLeafSq` (the first building issue of
        #12998), as `θ σ ≥ θ_A` for `σ ≥ 0`. So the bound holds on all
        of `Icc 0 σ₁`, not only at `σ = 0`, though
        `T_{θ σ} = rampLeafSq (a_A * exp σ) 1` rises.
    - *The speed near the start*, read off *The speed* of #13010 at
      every leaf of `Icc 0 σ₁`, so on `Icc 0 σ₀` in particular. Write
      `k = (λ - 1) / 2 + ∂(log Q)/∂σ`, with `λ = s * ∂G/∂s / G`, so
      that `s * ∂G/∂s - G + ∂G/∂σ = 2 * G * k`. Part by part:
      - on the cylinder and the lead-in, below the crossing with `M`:
        the scale moves them outward with `∂(log Q)/∂σ ≥ 2`, so
        `k ≥ λ / 2 + 3 / 2 ≥ 3 / 2`, and `2 * G * k ≥ 3 * G`;
      - from that crossing to the standard part, the crossings, the
        line and its join with `Θ_A` included: every argument with
        weight has `k ≥ λ / 5` (`M` and the line at rest with
        `k = (λ - 1) / 2` and `λ ≥ 12`, the lead-in as above, `Θ_A`
        at rest where its `λ = s / (s - 1) ≥ 6` on the join). As
        `Q * (k + 1 / 2)` and `Q * λ` are weighted means of the same
        quantities of the arguments (`deriv_smoothedMin_weighted`),
        with `Q` below each argument, `k ≥ λ / 5` and `λ ≥ 6` hold for
        the leaf too, so `k ≥ 6 / 5` and `2 * G * k ≥ 12 * G / 5`;
      - on the standard part, `s ≥ 6 / 5`, the leaf is at rest with
        `G = (s - 1) / 64`, so `2 * G * k = s * ∂G/∂s - G = 1 / 64`, and
        `k = 1 / (2 * (s - 1)) > 0`, which tends to `0` far out.
      Together, at every `(σ, s)` with `σ ∈ Icc 0 σ₁` and `s ≥ 0`,
      `s * ∂G/∂s - G + ∂G/∂σ ≥ min (2 * G σ s) (1 / 64) > 0`
      (`handoverFamilySq_speed`), with the bounds on `k`, `3 / 2` and
      `6 / 5`, absolute off the standard part. In the blend of #12998
      this gives `2 * T * k ≥ min (2 * G) (1 / 128)` on `Icc 0 σ₀`,
      where `T = G`. No convexity argument for `λ > 1` (approving
      review of #12978) is needed here: where `G` is at rest off the
      line and `M`, it is the standard leaf, with `λ = s / (s - 1)`.
    - *For the bounds of #12993.* The leaves of `G` on `Icc 0 σ₁` are
      leaves of `handoverProfile`, so #12993 reads in `y` the bounds
      that the item of #13010 gives for them, with `∂/∂σ = (1 / ε) * ∂/∂τ`
      and `λ = s * ∂G/∂s / G = y * ∂(log Q)/∂y`:
      - slopes `0 ≤ ∂Q/∂y ≤ B_A = 2 / γ'_A` (`2 / 3` on the line, at
        most `√2` on `M`), and `Q * ∂Q/∂y ≤ y / 2` from the sufficient
        form;
      - `Q * |∂²Q/∂y²|` at most `C / γ'_A ^ 2` as for #13009, with an
        absolute constant on `M` and on its crossings, where `Q` is at
        most `70 * δ = 7000 * h`;
      - `λ ≥ 6` from the crossing with `M` to the standard part, and the
        speed above;
      - from above, `∂(log Q)/∂σ` is at most the bound of *The speed*
        of #13009 with the factor `2`, and no term in `λ_M`, as `a = 0`
        past `τ_n`; on `Icc τ_A τ_A⁺` only the scale moves, by a factor
        at most `exp (1 / 100)`;
      - the second derivatives of *Second derivatives* in the item of
        #13010, where past `τ_A` the terms of `σ_h` and of `a` vanish
        (`σ_h = τ_d`, `a = 0`): `∂²(log Q)/∂σ²` and
        `y * ∂²(log Q)/∂σ∂y` are within a power of `1 / γ_e` of
        `k ^ 2 + 1`, uniformly in `δ₀`.
      Each is a power of `1 / γ_e` once `γ'_A` is, uniformly in `δ₀`.
    - *The range of labels.* `G` uses the labels from `τ_A` to
      `τ_A + σ₁ / ε`, inside `Icc τ_A τ_A⁺`; `σ₁ = 150 * γ_e ^ 2` is an
      absolute constant once `γ_e` is, and lies inside the factor
      `exp (1 / 2)` that #12998 adds after `T_A`, so `G` adds nothing to
      `ε * τ_f` beyond that.
    - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33 and
      4.34, with Proposition 4.30 for margins read off a shape. The
      relabelling, the extension to `s < 0` and the speed bound are
      this design's.
    - *Building issues*, in order, each with its blockers:
      - `handoverFamilySq` and `handoverFamilySq_def`,
        `handoverFamilySq_of_lt`, `handoverFamilySq_zero`, (G1) on
        `Ioo (-1 / 1000) (σ₁ + 1 / 1000) ×ˢ Ioi (-1 / 1000)`, (G2)–(G4)
        with `ε_A = 1 / 4`, `s_A = 6 / 5` and `θ_A = γ_e ^ 2` on
        `Icc 0 σ₁`, and `handoverFamilySq_speed`
        (`Surround/HandoverFamily.lean`), about 250 lines, blocked by
        the fourth building issue of #13010 (`exists_handoverProfile_bounds`
        and `exists_handoverProfile_motion`) and by the first building
        issue of #12998 (`rampLeafSq_le_rampLeafSq`). This item defines
        no predicate; #12998 and #12992 take `G` with these lemmas.

  - *The flattening family onto the end leaf (#12992).* The family of
    #12976 as one function: the stretches of #13008 and #13009
    (`slopeProfile`), the hand-over of #13010 (`handoverProfile`) and the
    blend of #12998 on the moving family `G` of #13071, glued at two
    parameters, each inside an open interval where the two pieces on
    either side are equal. It adds no motion and no leaf of its own:
    every leaf is a leaf of one of those items. Write everything as in
    those items, in the variable `Y` of the bottom
    (`Q τ y = G τ (ℓ̂₀ * y) / ℓ̂₀`, `ℓ̂₀ = sqrtBendLabel α γ ℓ 0`), with
    `λ y = y * ∂(log Q)/∂y` as in #12975, `ε = γ ^ 2 / 20` the label rate
    of #12910, `τ_g`, `τ_m`, `τ_d`, `τ_A`, `τ_A⁺` as in #13008 and
    #13010, `τ_s = τ_m + (τ_d - τ_m) / 4` as in *The schedules* of
    #13010, `G = handoverFamilySq δ₀ α γ ℓ μ γ_e`,
    `a_A = γ_e ^ 2 + 1 / 128`, `σ₀ = 50 * γ_e ^ 2` and
    `σ₁ = 150 * γ_e ^ 2`.
    - *The parameters*, in a new file `Surround/FlatteningProfile.lean`,
      importing `Surround/HandoverFamily.lean` and
      `Surround/RampBlend.lean`, each with its `_def` lemma:
      `flatteningRampParam` (`τ_H = τ_A + σ₁ / ε`), from which the
      leaves are ramp leaves; `flatteningLeafParam`
      (`τ_F = τ_A + σ_f / ε`, with `σ_f = log ((4 * γ_e ^ 2 + 1 / 128) / a_A)`
      as in *The hand-over* of #12998), the leaf `g_f`; and
      `flatteningEndParam` (`τ_B = τ_A + 1 / (2 * ε)`), the last leaf.
      Along the blend the parameter of #12998 is `σ = ε * (τ - τ_A)`,
      so these are `σ = σ₁`, `σ_f` and `1 / 2`, and
      `τ_A < τ_H < τ_F < τ_B` by `σ_f ∈ Icc (250 * γ_e ^ 2) (384 * γ_e ^ 2)`
      and `384 * γ_e ^ 2 < 1 / 2`.
    - *The formula.* `flatteningProfile δ₀ α γ ℓ μ γ_e τ Y` is
      `slopeProfile δ₀ α γ ℓ μ γ_e τ Y` for `τ ≤ τ_s`,
      `handoverProfile δ₀ α γ ℓ μ γ_e τ Y` for `τ_s < τ ≤ τ_A`, and
      `ℓ̂₀ * √(rampBlend G a_A σ₀ σ₁ (ε * (τ - τ_A)) ((Y / ℓ̂₀) ^ 2))`
      for `τ_A < τ`, with `flatteningProfile_def`. It is used for
      `τ ∈ Ioc (τ₁ - 1 / 2) τ_B` and `Y > 0`.
    - *The first glue, at `τ_s`.* By (2) of *Where it is the old family*
      of #13010, `handoverProfile = slopeProfile` at every `Y` for
      `τ ∈ Ioc τ_m τ_s`. So on `Ioc τ_m τ_A` the family is
      `handoverProfile` (`flatteningProfile_eq_handoverProfile`), and on
      `Iic τ_s` it is `slopeProfile` (`flatteningProfile_eq_slopeProfile`).
    - *The second glue, at `τ_A`.* For `σ ≤ σ₀`, `rampBlend_of_le`
      gives `rampBlend G a_A σ₀ σ₁ σ = G σ`. For
      `σ ∈ Ioc (-1 / 1000) σ₀`, `G σ s` is the square of
      `handoverProfile (τ_A + σ / ε) (ℓ̂₀ * √s) / ℓ̂₀` for
      `s ≥ 1 / 256`, and for `s < 1 / 64` the square of the cylinder
      radius, which `handoverProfile` takes at every `Y < 1 / 8`
      (`handoverFamilySq_of_lt`; `ℓ̂₀ < 1`). With `s = (Y / ℓ̂₀) ^ 2`,
      the third formula is therefore `handoverProfile τ Y` at every
      `Y > 0` for `τ ∈ Ioo (τ_A - 1 / (1000 * ε)) (τ_A + σ₀ / ε]`, and
      `τ_A - 1 / (1000 * ε) > τ_m` as `ε * (τ_A - τ_m) ≥ 0.0115`. So
      `flatteningProfile_eq_handoverProfile` holds on all of
      `Ioc τ_m (τ_A + σ₀ / ε)`: this is the moving overlap of
      *Why the start is a family, not one leaf* of #12998, which the
      approving review of #13001 asks for in place of the single leaf
      `T_A`.
    - *The bottom end.* `slopeProfile_eq_growthProfile` and
      `τ_g < τ_m < τ_s` give
      `flatteningProfile δ₀ α γ ℓ μ γ_e τ Y = growthProfile δ₀ α γ ℓ μ γ_e τ Y`
      for `τ ≤ τ_g` and every `Y > 0` (`flatteningProfile_eq_growthProfile`):
      the family is that of #12910 exactly on `Ioc (τ₁ - 1 / 2) τ_g`,
      and so on `Ioo τ_e τ_g`, inside `Ioo τ_e τ_f`.
    - *The top end.* For `τ ∈ Icc τ_H τ_B`, `rampBlend_of_ge` and
      `√(rampLeafSq a 1 (y ^ 2)) = rampFamily a 1 y` give, with
      `θ τ = a_A * exp (ε * (τ - τ_A)) - 1 / 128`,
      `flatteningProfile δ₀ α γ ℓ μ γ_e τ (ℓ̂₀ * y) / ℓ̂₀ = rampFamily (θ τ + 1 / 128) 1 y`
      at every `y > 0` (`flatteningProfile_eq_rampFamily`). On that
      interval `θ` runs from `θ τ_H` to `θ τ_B` through
      `θ τ_F = θ_f = 4 * γ_e ^ 2`, with `τ_F` inside it, so the hand-over
      of #12975 happens on an open interval of parameters around the one
      of `g_f`. The schedule of `θ` is that of #12998 read in `τ`:
      `∂θ/∂τ = ε * (θ + 1 / 128)` at every `τ`, the condition of
      *The hand-over* of #12975 with equality, and
      `θ ∈ Icc (γ_e ^ 2) (1 / 192)` on `Icc τ_A τ_B`, inside
      `Icc (γ_e ^ 2) (1 / 128)` where the bounds of #12975 hold
      (approving review of #12978). The lower stretch takes `θ₁ = θ_f`,
      inside `Ioo (θ τ_H) (θ τ_B)`.
    - *Smoothness.* `flatteningProfile` is smooth in `(τ, Y)` on
      `Ioo (τ₁ - 1 / 2) (τ_B + 1) ×ˢ Ioi 0`. Near a point with
      `τ < τ_s` it is `slopeProfile`, smooth on
      `Ioo (τ₁ - 1 / 2) τ_u ×ˢ Ioi 0` (#13009); near a point with
      `τ ∈ Icc τ_s τ_A` it is `handoverProfile` on the open set
      `Ioo τ_m (τ_A + σ₀ / ε) ×ˢ Ioi 0`, by the two glues, and that is
      smooth on `Ioo τ_m τ_A⁺ ×ˢ Ioi 0` (#13010), as
      `σ₀ < 1 / 200`; near a point with `τ > τ_A` it is the third
      formula, which is smooth where `rampBlend` is (on
      `Ioi (-1 / 1000) ×ˢ Ioi (-1 / 1000)`, by (G1) of #13071 and
      *Smoothness* of #12998) and positive. Positivity: for
      `σ ∈ Ioc 0 σ₁`, `rampBlend ≥ min (G σ) T_θ > 0` by (G2), and for
      `σ > σ₁` it is `rampLeafSq (a_A * exp σ) 1 ≥ θ > 0`. Up to
      `τ_B + 1` the parameter `σ` is at most `1 / 2 + ε ≤ 0.51`, so
      `θ < 1 / 128` there still; `τ_B + 1` is only an open bound past
      the last leaf.
    - *The margin* `γ ^ 2 / 13` on every leaf of `Ioc (τ₁ - 1 / 2) τ_B`,
      at every `Y`, the axis included
      (`isShapeLevelMarginAt_flatteningProfile`), read off the item that
      owns the leaf: *The bounds on each leaf* of #12910 up to `τ_g`;
      *The margin* of #13008 on `Icc τ_g τ_h` and of #13009 on
      `Icc τ_h τ_s`; *The margin* of #13010 on `Ioc τ_s τ_A`; and on
      `Ioc τ_A τ_B` the margin `ε_A = 1 / 4` of
      `isShapeLevelMarginAt_rampBlend`, whose hypotheses (G1)–(G4) with
      `ε_A = 1 / 4` are those of #13071, moved from `s` to `y > 0` by
      `isShapeLevelMarginAt_shapeGraphOverR_iff` and to `Y` by
      `IsShapeLevelMarginAt.shapeGraphOverR_rescale`. As
      `γ ≤ γ'_A ≤ 1 / 160`, `γ ^ 2 / 13 ≤ 1 / 4`, so one margin
      serves the whole family, a power of `γ`, uniformly in `δ₀`. The
      steep parts of the leaves of #12910, on which a cylinder cut has
      no margin (*No cut over steep parts* in the sub-item of #12964),
      are never cut:
      #13008 and #13009 raise the slope of the line and grow the scale
      instead, and #13010 replaces the Struwe piece and its join by the
      turn `M` before the blend starts. So the family uses no
      cylinder cut, and a lemma for that obstruction, in pointwise form,
      and the chain-rule forms of the cut (approving review of #12969)
      are not needed here.
    - *The bounds on each leaf*, for every `τ ∈ Ioc (τ₁ - 1 / 2) τ_B`
      and every `y > 0`, in
      `Q τ y = flatteningProfile δ₀ α γ ℓ μ γ_e τ (ℓ̂₀ * y) / ℓ̂₀`,
      with `C₀ ≥ 1` the largest of the absolute constants of the
      second-derivative bounds `C / γ ^ 2`, `C / γ'_A ^ 2` and `4 * C` of
      #12910, #13008 and #13009, and of the absolute bounds of #13010
      (with that of `M` and its crossings):
      `0 ≤ ∂Q/∂y ≤ 2 / γ`, `Q * ∂Q/∂y ≤ (2 / γ) ^ 2 * y` and
      `Q * |∂²Q/∂y²| ≤ (C₀ + 10) / γ ^ 2`. So `G = 2 / γ` and
      `B = (C₀ + 10) / γ ^ 2` serve the whole family, and neither
      involves `δ₀`, `μ` or `ℓ`.
      - *Why this form.* The three bounds hold in `Y` exactly when they
        hold in `y`, as *The variable* of #12975 says, and for the
        same reason they are kept by every dilation
        `ρ_c R = c * ρ (R / c)`, `c > 0`: at `R`, `ρ_c'` is `ρ'` at
        `R / c`, `ρ_c * ρ_c'` is `c` times `ρ * ρ'` at `R / c`, so at
        most `c * G ^ 2 * (R / c) = G ^ 2 * R`, and `ρ_c * ρ_c''` is
        `ρ * ρ''` at `R / c`. So the dilation of #12993 takes them
        as they stand, and `IsMarginLeafFamily` asks them only where the
        radius is at most `r₁`, while they hold at every `y > 0`.
      - *The powers of `γ`.* `γ ≤ γ_e / 2` and
        `γ'_A > 7 * γ_e / 6` give `γ'_A > γ`, so
        `B_A = 2 / γ'_A < 2 / γ` and `C₀ / γ'_A ^ 2 ≤ C₀ / γ ^ 2`; the
        slopes `√2` of `M` and `1 / 2` of the ramp leaves are below
        `2 / γ`, as `γ ≤ 1 / 400`.
      - *Up to `τ_g`* (#12910, by `flatteningProfile_eq_growthProfile`):
        the three bounds are *The bounds on each leaf* of #12910 as
        they stand, with `C₀ / γ ^ 2`.
      - *On `Icc τ_g τ_s`* (#13008 and #13009, by
        `flatteningProfile_eq_slopeProfile`): those of #12910 with
        `B_A` for `2 / γ'`, so `0 ≤ ∂Q/∂y ≤ B_A`,
        `Q * ∂Q/∂y ≤ B_A ^ 2 * y` and `Q * |∂²Q/∂y²| ≤ C₀ / γ'_A ^ 2`
        (`4 * C ≤ C₀` on the Struwe join past `τ_h`).
      - *On `Ioc τ_s (τ_A + σ₀ / ε)`* (#13010, by
        `flatteningProfile_eq_handoverProfile`): where the leaf is
        `B τ`, those of #13009. On `M`, the slope is in `Icc 0 √2`, and
        the sufficient form `φ' ≤ 2 * (1 - 2 * ε) * y` of `φ = ρ ^ 2`
        gives `ρ * ρ' ≤ y`. At a crossing `ρ = smoothedMin h ρ₁ ρ₂`
        with nondecreasing arguments, `deriv_smoothedMin_nonneg` and
        `deriv_smoothedMin_le_max` give `0 ≤ ρ' ≤ max ρ₁' ρ₂'`, and
        `deriv_smoothedMin_weighted` with `ρ ≤ min ρ₁ ρ₂`
        (`smoothedMin_le_min`) gives
        `ρ * ρ' ≤ max (ρ₁ * ρ₁') (ρ₂ * ρ₂')`, as both slopes are
        nonnegative; this item does not state that bound, so it is
        derived here. The second derivative at a crossing is that of
        *For the bounds of #12993* of #13071, which holds from `τ_s` on
        and not only past `τ_A`: `iteratedDeriv_two_smoothedMin_weighted`
        bounds `ρ * |ρ''|` by `max (ρ₁ * |ρ₁''|) (ρ₂ * |ρ₂''|)` plus an
        absolute multiple of `ρ * (ρ₁' - ρ₂') ^ 2 / h`, and
        `ρ ≤ 7000 * h` with slopes at most `2.1` there.
      - *On `Ioc τ_A τ_H`, the blend.* Write `T = rampBlend G a_A σ₀ σ₁ σ`
        at `σ = ε * (τ - τ_A) ∈ Ioc 0 σ₁`, so that `Q τ y = √(T (y ^ 2))`
        with `T = (1 - χ) * G σ + χ * T_θ` for one `χ ∈ Icc 0 1` at each
        `σ`. For any `ρ = √(T (y ^ 2))` with `T > 0` and `C²`:
        `ρ * ρ' = y * T'` and `ρ' ^ 2 + ρ * ρ'' = T' + 2 * s * T''`
        at `s = y ^ 2`. Write `ρ_G` and `ρ_θ` for the leaves of `G σ`
        and `T_θ` over `y`. `ρ_G` is the leaf `τ` of `handoverProfile`
        for `s ≥ 1 / 256` and constant for `s < 1 / 64`, so it has the
        bounds of the previous case, which #13010 gives on all of
        `Ioo τ_m τ_A⁺`, with `∂G/∂s ≤ 1 / 2` by (G2), and
        `ρ_θ` has those of *The bounds of a leaf* of #12975, as
        `θ ∈ Icc (γ_e ^ 2) (1 / 192)`. Then:
        - `0 ≤ ρ'`, as `0 ≤ T'` by (G2) and `0 ≤ T_θ'`; and
          `ρ * ρ' = y * T' ≤ y / 2`, as `∂G/∂s ≤ 1 / 2` and
          `T_θ' ≤ 1 / 64`.
        - `ρ' ^ 2 = s * T' ^ 2 / T ≤ (1 - χ) * ρ_G' ^ 2 + χ * ρ_θ' ^ 2`,
          by the two-term case of `Finset.sq_sum_div_le_sum_sq_div`
          (`(a + b) ^ 2 / (c + d) ≤ a ^ 2 / c + b ^ 2 / d` for
          `c, d > 0`, and nothing to prove at `χ = 0` or `χ = 1`), so
          `ρ' ≤ max ρ_G' ρ_θ' ≤ B_A`: a blend is no
          steeper than its two leaves.
        - `ρ * |ρ''| ≤ T' + 2 * s * |T''| + ρ' ^ 2`, with
          `2 * s * |∂²G/∂s²| ≤ ρ_G * |ρ_G''| + ∂G/∂s + ρ_G' ^ 2` from the
          identity for `ρ_G`, and `2 * s * T_θ'' ≤ 3 / 16`. So
          `ρ * |ρ''| ≤ C₀ / γ'_A ^ 2 + 2 * B_A ^ 2 + 2 ≤ (C₀ + 10) / γ'_A ^ 2`.
      - *On `Icc τ_H τ_B`, the ramp leaves* (by
        `flatteningProfile_eq_rampFamily`): `Q τ = rampFamily (θ τ + 1 / 128) 1`
        with `θ τ ∈ Icc (γ_e ^ 2) (1 / 192)`, so *The bounds of a
        leaf* of #12975: `0 ≤ ∂Q/∂y ≤ 1 / 2`, `Q * ∂Q/∂y ≤ y / 64` and
        `Q * |∂²Q/∂y²| ≤ 13 / 64`. Their log-slope takes one bound in
        place of the three of the cylinder, the ramp and the standard
        part (approving review of #12978):
        `λ ≤ max 9 (5 / (128 * θ τ)) ≤ 5 / (128 * γ_e ^ 2) ≤ 5 / (512 * γ ^ 2)`,
        as `θ τ ≥ θ τ_H ≥ γ_e ^ 2` and `γ_e ≤ 1 / 200`; on the blend
        `λ ≤ max λ_G λ_θ`, as in *For the bounds of #12993* of #12998.
    - *The speed and the second derivatives in the parameter*, for every
      `τ ∈ Ioc (τ₁ - 1 / 2) τ_B` and `y > 0`, in
      `Q τ y = flatteningProfile δ₀ α γ ℓ μ γ_e τ (ℓ̂₀ * y) / ℓ̂₀`, with
      `λ = y * ∂(log Q)/∂y` and the speed
      `k = (λ - 1) / 2 + (1 / ε) * ∂(log Q)/∂τ` of #12910 and #12975.
      From `τ_A` on write `σ = ε * (τ - τ_A)` and `T σ s = Q τ (√s) ^ 2`,
      so that `(1 / ε) * ∂/∂τ = ∂/∂σ` and
      `2 * T * k = s * ∂T/∂s - T + ∂T/∂σ` (*The label* of #12998). The
      glues at `τ_s` and `τ_A` are equalities on open sets of
      parameters, and past `τ_A` the third formula is one function of
      `(σ, s)`, so every derivative below is that of the piece named.
      - *Up to `τ_A`*, read off *The speed in `τ`* and *Second
        derivatives* of #12910 (with the bottom's alternative below
        `τ₁ + 1 / 4`), *The speed* and *Second derivatives* of #13008 on
        `Icc τ_g τ_h`, of #13009 on `Icc τ_h τ_s` and of #13010 on
        `Ioc τ_s τ_A`: `k ≥ 1 / 2` where `λ ≤ 6 / 5`, `k ≥ λ / 14`
        elsewhere off the standard part (on the lead-in, and where `M`
        has weight), `k ≥ λ / 5` from the crossing to the standard part
        away from `M`, and `k = (λ - 1) / 2` on the standard part, which
        is at rest, with `λ = y ^ 2 / (y ^ 2 - 1) > 1`. So `k ≥ 3 / 35`
        off the standard part. Every inward term of `∂(log Q)/∂τ` is at
        most `λ / 4` times `ε` (*The sign of the motion* of #12910, kept
        by the later items). From above, `k` and the second derivatives
        `(1 / ε) ^ 2 * ∂²(log Q)/∂τ²` and `(1 / ε) * y * ∂²(log Q)/∂τ∂y`
        are as those items bound them: the second derivatives within a
        power of `1 / γ` of `k ^ 2 + 1`.
      - *On `Ioc τ_A (τ_A + σ₀ / ε)`*, where the leaf is `G σ`
        (`rampBlend_of_le`): `handoverFamilySq_speed`, that is
        `k ≥ 3 / 2` on the cylinder and the lead-in, `k ≥ 6 / 5` from
        the crossing with `M` to the standard part, and
        `k = 1 / (2 * (s - 1))` on the standard part `s ≥ 6 / 5`, at
        rest. No part moves inward: `0 ≤ ∂G/∂σ` by (G2). The bounds
        from above and on the second derivatives are those of (G5)
        below.
      - *(G5), the motion of `G` in the parameter.* With
        `ρ_G σ y = √(G σ (y ^ 2))` and `λ_G = y * ∂(log ρ_G)/∂y`: for
        `σ ∈ Icc 0 σ₁` and `y > 0`, `∂(log ρ_G)/∂σ ∈ Icc 0 6`,
        `|∂²(log ρ_G)/∂σ²| ≤ C_G` and
        `|y * ∂²(log ρ_G)/∂σ∂y| ≤ C_G * (1 + λ_G)`, with `C_G` a power of
        `1 / γ_e`, uniformly in `δ₀`. The bound *within a power of
        `1 / γ_e` of `k ^ 2 + 1`* of *For the bounds of #12993* of
        #13071 is not enough for the blend below: where `G` is steep
        (`λ_G` of order `1 / δ`, on the lead-in and on `M`) and carries
        only part of the weight, it would cost a factor of order
        `λ_G`, and `δ`, through the factor `exp (-4 / d₀ ^ 2)` of
        `δ'_B`, is below every power of `γ_e`. (G5) holds because past
        `τ_A` only the scale moves, at the fixed label rate `2`, with
        `a = 0` and `σ_h = τ_d` (*The motion past `τ_A`* of #13010): `M`,
        the line, its join with `Θ_A` and `Θ_A` are at rest, where all
        three quantities vanish; on the cylinder and the lead-in `ρ_G`
        depends on `σ` only through the scale, and
        `∂(log ρ_G)/∂σ = 2 * ∂(log ρ)/∂(log δ')`, which lies in
        `Icc 2 6` (*The scale* of #12910 below `ŷ_h`, and
        `2 * (1 + (y_h - y) / (2 * δ'))` with `y_h - y ≤ 4 * δ'` on the
        exponential part), with a second derivative in `log δ'`
        bounded in the same way and a mixed one at most a multiple of
        `λ_G` (on the exponential part `y * ∂/∂y` of
        `(y_h - y) / δ'` is `-2 * λ_G`); at the crossing of the lead-in
        with `M`, of width `h = δ / 100` fixed in `σ`,
        `iteratedDeriv_two_smoothedMin_weighted` adds at most
        `C * ρ / h` times the square of the difference of the
        `∂(log ρᵢ)/∂σ`, at most `36 * 7000 * C` as `ρ ≤ 7000 * h`
        there, and in the mixed derivative `C * y / h` times the
        difference of the slopes, at most a multiple of `λ_G` as
        `λ_M ≥ 1 / (10 ^ 6 * δ)` there.
      - *A lower bound on the leaves.* From `τ_e` on the radius of the
        axis only grows (`k ≥ 1 / 2` on the cylinder, where `λ = 0`, so
        `∂(log Q)/∂τ ≥ ε`), and every leaf is nondecreasing in `y`. So
        `Q τ y ≥ r_e` for `τ ≥ τ_e` and `y > 0`, with `r_e` the cylinder
        radius of the end leaf of #12910 in `y`, at least
        `δ'_e / (28 * exp (201 / 100) * (1 + √(Λ'_e / 2)))` by *The top
        end* of #12910. It is a function of `γ_e` alone, and
        `log (1 / r_e) ≤ 2 * Λ'_e ≤ 3 / γ_e ^ 2`. On the blend
        `T ≥ (1 - χ) * G + χ * G = G ≥ r_e ^ 2`, by (G4).
      - *On the blend, `Ioc (τ_A + σ₀ / ε) τ_H`.* Write
        `T = (1 - χ) * G + χ * T_θ` with `χ = χ σ`, `T_θ = T_{θ σ}` and
        `A = a_A * exp σ = θ + 1 / 128`, so that
        `∂T_θ/∂σ = A * m x` with `m x = ∂T_θ/∂A ∈ Icc 0 1`. By *The
        speed* of #12998, with `2 * G * k_G = s * ∂G/∂s - G + ∂G/∂σ`,
        `2 * T * k = (1 - χ) * 2 * G * k_G + χ * (1 + F' x) / 128 + χ' * (T_θ - G)`,
        three nonnegative terms. Only `s ≤ 5 / 2` needs a bound: for
        `s ≥ 5 / 2` both `G σ` and `T_θ` are the standard leaf, for
        every `σ` (*The standard part* of #12998), so `T` is at rest
        there with `k = 1 / (2 * (s - 1))`, `λ = s / (s - 1) > 1`, and
        every derivative in `σ` vanishes. For `s ≤ 5 / 2`,
        `G ≤ T_θ ≤ 3 / 128` (by (G4), and the pieces of `T_θ` with
        `s₀ ≤ 5 / 2`), so `handoverFamilySq_speed` gives
        `2 * G * k_G ≥ min (2 * G) (1 / 64) ≥ 2 * G / 3`, and
        `(1 + F' x) / 128 ≥ T_θ / 3`; hence `2 * T * k ≥ T / 3`, that is
        `k ≥ 1 / 6`, at every such point. The bound
        `min (s * G' - G + ∂G/∂σ) (1 / 128)` of #12998 alone gives no
        such bound where `G` is small against `T_θ`, so the
        combination is kept term by term. No part moves inward:
        `∂T/∂σ ≥ 0` (*The motion is outward* of #12998). From above,
        `k ≤ λ / 2 + ∂(log T)/∂σ / 2` with
        `λ ≤ (5 / 4) / r_e ^ 2` (`∂T/∂s ≤ 1 / 2`) and
        `∂T/∂σ ≤ 12 * G + χ' * T_θ + A`, so `k` is at most a fixed
        multiple of `1 / (γ_e ^ 2 * r_e ^ 2)`; this enters only the upper
        speed of #12993, not its second-derivative constant.
      - *Its second derivatives.* With `L = log Q = (log T) / 2`,
        `∂²L/∂σ² = ∂²T/∂σ² / (2 * T) - 2 * (∂L/∂σ) ^ 2` and
        `y * ∂²L/∂σ∂y = s * (∂²T/∂σ∂s / T - (∂T/∂σ) * (∂T/∂s) / T ^ 2)`,
        and
        `∂²T/∂σ² = (1 - χ) * ∂²G/∂σ² - 2 * χ' * ∂G/∂σ + 2 * χ' * A * m x + χ'' * (T_θ - G) + χ * (A * m x + A ^ 2 * ∂²T_θ/∂A²)`,
        `∂²T/∂σ∂s = (1 - χ) * ∂²G/∂σ∂s + χ' * (∂T_θ/∂s - ∂G/∂s) + χ * A * ∂²T_θ/∂A∂s`.
        Write `a = (1 - χ) * G / T ∈ Icc 0 1` and
        `X = (T_θ - G) / (2 * T) ≥ 0`. Then `k ≥ a * k_G`, `k ≥ χ' * X`,
        `λ ≥ a * λ_G`, `0 ≤ ∂L/∂σ ≤ k + 1 / 2` and `λ ≤ 2 * k + 1`, and
        term by term, for `s ≤ 5 / 2`:
        - the terms of `G`: `(1 - χ) * |∂²G/∂σ²| / T ≤ a * (2 * C_G + 4 * 36)`
          and `s * (1 - χ) * |∂²G/∂σ∂s| / T ≤ a * (C_G * (1 + λ_G) + 12 * λ_G)`,
          by (G5), at most a multiple of `C_G * (1 + λ)`;
        - the terms of `χ'`: if `G ≤ T_θ / 2`, then
          `T_θ - G ≥ T_θ / 2 ≥ γ_e ^ 2 / 2`, so
          `χ' / T ≤ 4 * χ' * X / γ_e ^ 2 ≤ 4 * k / γ_e ^ 2`, and
          `χ' * G / T ≤ 2 * χ' * X ≤ 2 * k`; otherwise
          `T ≥ T_θ / 2 ≥ γ_e ^ 2 / 2` and `χ' ≤ 1 / (50 * γ_e ^ 2)`.
          With `A ≤ 1 / 64`, `∂T_θ/∂s ≤ 1 / 64`, `∂G/∂s ≤ 1 / 2`,
          `s * ∂G/∂s ≤ 5 / 4` and `∂G/∂σ ≤ 12 * G`, each is at most a
          power of `1 / γ_e` times `k + 1`;
        - the terms of `T_θ`: `T ≥ χ * T_θ` and `T_θ ≥ θ ≥ γ_e ^ 2`,
          with `A ^ 2 * ∂²T_θ/∂A² ≤ 8 * A` and
          `|A * ∂²T_θ/∂A∂s| ≤ 1 / 16` (*The motion in `θ`* of the upper
          stretch), so at most a fixed multiple of `1 / γ_e ^ 2`;
        - the term of `χ''`, the only one that needs more than the
          size of `χ''`: `|χ''| * X`, with `X ≤ T_θ / (2 * G) ≤ Z`,
          `Z = 3 / (256 * r_e ^ 2)`, so `log Z ≤ 7 / γ_e ^ 2`. Here
          `χ = F' x'` with `x' = (σ - σ₀) / (σ₁ - σ₀)` and
          `F' = smoothTransition`, as `F y = y - concaveTruncation 0 1 y`,
          so `χ' = ψ' x' / w` and `χ'' = ψ'' x' / w ^ 2` with
          `ψ = smoothTransition` and `w = σ₁ - σ₀ = 100 * γ_e ^ 2`. The
          bound `|χ''| ≤ C_F / (10 ^ 4 * γ_e ^ 4)` alone would leave the
          factor `Z`, of order `exp (6 / γ_e ^ 2)`, uniform in `δ₀` but
          no power of `1 / γ_e`. The flatness of `ψ` at the ends of
          `Icc 0 1` gives instead, for an absolute `C_ψ`, every `x'` and
          `0 ≤ X ≤ Z` with `1 ≤ Z`:
          `|ψ'' x'| * X ≤ C_ψ * (1 + log Z) ^ 2 * (1 + (ψ' x' * X) ^ 2)`.
          Near `0`, `|ψ''| ≤ C * ψ' / x' ^ 2` and
          `|ψ''| ≤ C * exp (-1 / x') / x' ^ 4`: where
          `1 / x' ≤ 2 * log Z + C'` the first gives the factor
          `(1 + log Z) ^ 2` times `ψ' * X ≤ (1 + (ψ' * X) ^ 2) / 2`;
          below, `exp (-1 / (2 * x')) ≤ 1 / Z`, and the second gives
          `|ψ''| * Z ≤ C * sup (exp (-1 / (2 * x')) / x' ^ 4)`. Near `1`
          the same by `ψ (1 - x) = 1 - ψ x`, and in between `ψ'` is
          bounded below. So
          `|χ''| * X ≤ C_ψ * (1 + log Z) ^ 2 * (1 / w ^ 2 + k ^ 2)`, a
          power of `1 / γ_e` times `k ^ 2 + 1`;
        - and `2 * (∂L/∂σ) ^ 2` and `s * (∂T/∂σ) * (∂T/∂s) / T ^ 2 = 2 * λ * ∂L/∂σ`,
          at most `(2 * k + 1) ^ 2`.
        So `|∂²L/∂σ²|` and `|y * ∂²L/∂σ∂y|` are at most
        `C_E * (k ^ 2 + 1)`, with `C_E` a power of `1 / γ_e` (and of
        `C_G`), uniformly in `δ₀`; as `k ≥ 1 / 6` for `s ≤ 5 / 2`, this is
        at most `37 * C_E * k ^ 2`, and beyond both vanish.
      - *On `Icc τ_H τ_B`, the ramp leaves.* There `T = T_θ` with
        `θ τ = a_A * exp (ε * (τ - τ_A)) - 1 / 128`, so `A = θ + 1 / 128`
        has `∂A/∂σ = A`, the equality case of *The hand-over* of
        #12975, and in the dilated picture of the upper stretch `A' = 0`.
        The identity `s * ∂T/∂s - T + A * ∂T/∂A = (1 + F' x) / 128` (the
        first building issue of #12998) gives at every `s ≥ 0`
        `2 * T * k = (1 + F' x) / 128 ∈ Icc (1 / 128) (1 / 64)`: on the
        cylinder `s ≤ p`, where the leaf moves outward with
        `∂(log Q)/∂σ = A / (2 * θ)` and `λ = 0`; on the ramp `Icc p s₀`;
        and on the standard part, at rest, where `k = 1 / (2 * (s - 1))`.
        So `k ≥ 1 / (256 * T) ≥ 1 / 6` for `s ≤ 5 / 2`, and
        `k ≤ 1 / (128 * θ) ≤ 1 / (128 * γ_e ^ 2)` everywhere. The
        derivatives in `σ` vanish for `s ≥ 128 * A + 1 / 2`, an open
        condition, so for `s ≥ 5 / 2`; for `s ≤ 5 / 2`, with
        `∂T/∂σ = A * m x ≤ A ≤ 5 / 384`,
        `∂²T/∂σ² = A * m x + A ^ 2 * ∂²T/∂A² ∈ Icc 0 (9 * A)`,
        `∂²T/∂σ∂s ∈ Icc (-1 / 16) 0`, `∂T/∂s ≤ 1 / 64` and
        `1 / T ≤ 256 * k`:
        `|∂²L/∂σ²| ≤ 15 * k + 6 * k ^ 2 ≤ 96 * k ^ 2` and
        `|y * ∂²L/∂σ∂y| ≤ 40 * k + 34 * k ^ 2 ≤ 274 * k ^ 2`, absolute.
        These are the bounds of *What the dilation (#12796) can use
        where `m` vanishes* in the upper stretch with `A' = A'' = 0`,
        read in `σ` and `y`.
      - *Positivity on every range of `y`.* Together: at every point of
        every leaf of `Ioc (τ₁ - 1 / 2) τ_B`, either the leaf is the
        standard leaf at rest near it, with `k = (λ - 1) / 2 > 0`, or
        `k ≥ 3 / 35`. The range `y ∈ Ioo y_* √s₀` of the approving
        review of #12978, where a leaf of #12910 is standard and `g_f`
        is still on its ramp, does not arise here: this family never
        mixes a leaf of #12910 with a ramp leaf. The blend starts from
        the leaves `G σ` of `handoverProfile`, whose speed
        `handoverFamilySq_speed` holds at every `s`, and its ramp term
        brings `(1 + F' x) / 128 ≥ 1 / 128` at every `s` through the
        moving height, not through `λ`. Where `G σ` is standard and
        `T_θ` is on its ramp (`s ∈ Icc (6 / 5) s₀`),
        `2 * T * k ≥ (1 - χ) / 64 + χ / 128 ≥ 1 / 128`. So
        `λ_f = s * g_f' / g_f > 1` on the ramp of `g_f`, and the
        convexity of `s * T' - T` that would give it, are not needed.
      - *In the scale of the speed at the point.* Off the standard part
        `k ≥ 3 / 35`, so `k ^ 2 + 1 ≤ 138 * k ^ 2`, and each
        second-derivative bound above is a power of `1 / γ` times
        `k ^ 2`: the form of *The motion in `v`* in the item of #12719,
        with `|h ^ 2 - ∂h/∂u|` within a power of `1 / γ` of `h ^ 2`
        (approving review of #12698) once the dilation of #12993 makes
        `h = k / u`. On the standard part at rest the leaf is the
        standard leaf on an open set of parameters, and *Why the scale
        of the speed at the point* in the item of #12587 applies. Past
        `τ_A` the constants are powers of `1 / γ_e`, so of `1 / γ`, as
        `γ ≤ γ_e / 2`, uniformly in `δ₀`.
    - *The range of labels.* #12796 labels the leaf `τ` by
      `u = u_c * exp (-ε * τ)`, that is `τ u = log (u_c / u) / ε`, as on
      the bottom and on the family of #12910 (*The bottom end* of
      #12910). So the labels of this family are
      `Ico (u_c * exp (-ε * τ_B)) (u_c * exp (-ε * (τ₁ - 1 / 2)))`,
      inside `Ioc 0 u_c`, as `τ₁ = κ + Λ * (1 - 1 / β₁) ≥ 1 / 2`; with
      the bottom, the labels run from `u_c` down to
      `u_c * exp (-ε * τ_B)`.
      - *What this family adds to `ε * τ_f`.* By `flatteningEndParam`,
        `ε * (τ_B - τ_A) = 1 / 2`, and `ε * (τ_A - τ_g) = υ τ_A` is the
        run of #13008 at `τ_A`, at most `0.176 + 0.0029`. Past `τ_e`,
        `γ'` runs with slope `1` in the progress `p`, which grows at the
        rate `ε * μ`, so `ε * (τ_f - τ_g) = γ_e / (6 * μ)`. Hence
        `ε * τ_B = ε * τ_f - γ_e / (6 * μ) + υ τ_A + 1 / 2 < ε * τ_f + 0.68`:
        at most `0.179` for the stretches of #13008, #13009 and #13010
        (less the part `γ_e / (6 * μ)` of #12910 that they leave unused
        past `τ_g`), and `1 / 2`, the factor `exp (1 / 2)` of #12998,
        for the blend and the ramp leaves. The labels of `G` past
        `τ_A`, `σ ≤ σ₁ = 150 * γ_e ^ 2`, lie inside that factor
        (*The range of labels* of #13071).
      - *When it is an absolute constant.* With the bound on `ε * τ_f`
        of *What #12796 can use* of #12910,
        `ε * τ_B ≤ (κ + Λ) * γ ^ 2 / 20 + (d ^ 3 * Λ / 16 + 2 * γ_e) / μ + 1.68`.
        Once #12568 takes `Λ ≤ 2 / γ ^ 2`, the first term is at most
        `0.11`, and as `d = d' γ ≤ 21 * γ / 10` (`dd'/dγ' ≤ 21 / 10`
        and `d' 0 = 0`) and `γ ≤ γ_e / 2`,
        `d ^ 3 * Λ / 16 ≤ 1.16 * γ ≤ 0.58 * γ_e`. So
        `ε * τ_B ≤ 1.8 + 2.6 * γ_e / μ`, free of `δ₀`, `ℓ` and `γ` but
        not of `γ_e / μ`. That ratio is fixed only once
        `μ` and `γ_e` are: with `μ = 1 / (36 * (C_m + 1))` and any
        `γ_e ≤ 1 / 200` with `88 * γ_e ^ 3 ≤ 15 * μ` (the largest one,
        say), `ε * τ_B ≤ 1.8 + 0.47 * (C_m + 1)`, an absolute constant,
        as `C_m` is (approving review of #12940).
    - *Step 3 of the route of `exists_modelSurround`.* The dilation of
      #12796 takes the leaf `τ u` as `J u R = √u * Q (τ u) (R / √u)`.
      Every leaf is constant on `Ioo 0 (1 / 8)` in `Y`, so on
      `Ioo 0 (1 / (8 * ℓ̂₀))` in `y`: below `τ_A + σ₀ / ε` it is the
      cylinder of the leaf that owns it, past that both terms of the
      blend are constant for `s < 1 / 64` (`handoverFamilySq_of_lt`,
      and the ramp leaf is its cylinder `t = θ` for `s ≤ p`, `p ≥ 1 / 2`).
      Write `Q τ 0` for that value; the axis radius of `J u` is
      `r₀ u = √u * Q (τ u) 0`. The chain asks of a leaf with exit
      `√(2 * γ ^ 2 + u)` the inequality
      `r₀ u < γ * exp (-(2 * γ ^ 2 + u) / (8 * γ ^ 2))` (*The exits*
      in the item of #12566). The item of `M` proves it in the stronger
      form of the exit `√(64 * γ ^ 2 + u)` of the standard part at
      `t = γ ^ 2`, `r₀ u < γ * exp (-8 - u / (8 * γ ^ 2))`, which gives
      the first (*Near the axis* in the item of `M`). Here
      `0 < u ≤ u_c ≤ 4 * γ ^ 2` (*The ends* in the item of `M`), so the
      right sides are at least `γ * exp (-3 / 4)` and
      `γ * exp (-17 / 2)`.
      - *Up to `τ_A + σ₀ / ε`, in the form of `M`.* The leaves are those
        of #12910, #13008, #13009 and #13010 (`G σ` is the leaf
        `τ_A + σ / ε` of `handoverProfile`), whose cylinders lie at the
        scale: `Q τ 0 ≤ δ' τ / 6` up to `τ_m` (*The pieces of each
        leaf* of #12910, kept by #13008 and #13009), and
        `Q τ 0 ≤ 0.16 * δ` on `Icc τ_m τ_A⁺` by (1) of *Where it is the
        old family* of #13010, with `δ = δ' τ_d`. The scale only grows
        along the route and grows past `τ_d` by at most
        `1.0058 * exp (1 / 100)`, and `δ ≤ exp (0.36) * δ'_A` with
        `2 * K d₀ * δ'_A = ℓ₁A * d₀ ^ 3 / 82` and
        `K d₀ = exp (4 / d₀ ^ 2) ≥ exp (10 ^ 4)`. So
        `Q τ 0 ≤ exp (-10 ^ 4)` and
        `r₀ u ≤ 2 * γ * exp (-10 ^ 4) < γ * exp (-17 / 2)`: the form of
        `M`, and so the inequality of the chain.
      - *Past `τ_A + σ₀ / ε`, in the chain's form.* On the blend
        `T σ 0 = (1 - χ) * G σ 0 + χ * θ ≤ θ`, by (G4) and the cylinder
        `t = θ` of `T_θ`, and on `Icc τ_H τ_B` it is `θ`. As
        `θ ≤ 1 / 192` on `Icc τ_A τ_B`, `Q τ 0 ≤ 1 / √192 < 0.073` and
        `r₀ u ≤ 0.15 * γ < γ * exp (-3 / 4)`, at every label of the
        family and for every admissible `u_c`.
      - *Why not the form of `M` there.* On `Icc τ_H τ_B`,
        `Q τ 0 = √θ ≥ γ_e` and `u ≥ u_c * exp (-ε * τ_B)`, so for
        `u_c = 4 * γ ^ 2` the axis radius is at least
        `2 * γ * γ_e * exp (-ε * τ_B / 2)`, at least `γ * exp (-8)`, which
        bounds the right side of the form of `M` from above, as soon as
        `γ_e ≥ exp (ε * τ_B / 2 - 8) / 2`. The form of `M`
        would ask `u * θ < γ ^ 2 * exp (-16 - u / (4 * γ ^ 2))`, which
        `u_c ≤ 192 * exp (-17) * γ ^ 2` gives. The leaves of `N` are in
        the same case (their cylinders are at least
        `√(A / 2) ≥ √u / (8 * √2)`) and meet only the form of the
        chain, which is all that it asks, so #12796 need not shrink
        `u_c` for step 3.
    - *What #12993 reads.* The bounds in `y` are those of *The bounds
      on each leaf* above. The speed and the second derivatives in the
      parameter are those of *The speed and the second derivatives in
      the parameter* above: up to `τ_A + σ₀ / ε` those of the item that
      owns the leaf, as the glues are equalities of functions on open
      sets of parameters, and beyond those derived there from (G5), the
      speed of the blend term by term and the moving height of the ramp
      leaves, with `∂/∂τ = ε * ∂/∂σ`. The positive speed at the start
      of the blend, which its hypotheses do not give (approving review
      of #13001), is `handoverFamilySq_speed`. The range of labels is that of the
      stretches up to `τ_A` and the factor `exp (1 / 2)` of #12998
      from `τ_A` to `τ_B`, as *The range of labels* above gives it, and
      step 3 is *Step 3 of the route of `exists_modelSurround`* above.
    - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33 and
      4.34, with Lemma 4.31 for the Struwe piece and Proposition 4.30
      for margins read off a shape. The gluing, and the bounds on the
      motion past `τ_A`, are this design's.
    - *Building issues*, in order, each with its blockers:
      - `flatteningRampParam`, `flatteningLeafParam`,
        `flatteningEndParam`, `flatteningProfile` and their `_def`
        lemmas, the order `τ_A < τ_H < τ_F < τ_B`,
        `flatteningProfile_eq_slopeProfile`,
        `flatteningProfile_eq_handoverProfile` on
        `Ioc τ_m (τ_A + σ₀ / ε)`, `flatteningProfile_eq_growthProfile`,
        `flatteningProfile_eq_rampFamily` with the range and the
        derivative of `θ`, and the smoothness
        (`Surround/FlatteningProfile.lean`), about 250 lines, blocked by
        the building issue of #13071 (`handoverFamilySq`), by the second
        building issue of #12998 (`rampBlend`), by the fourth building
        issue of #13010 (the agreement of `handoverProfile` with
        `slopeProfile` and its smoothness), by the fourth building
        issue of #13009 (the smoothness of `slopeProfile`) and by the
        sixth of #13008 (`slopeProfile_eq_growthProfile`).
      - `isShapeLevelMarginAt_flatteningProfile` (same file), about
        100 lines, blocked by the first, by the third building issue of
        #12998 (`isShapeLevelMarginAt_rampBlend`), and by the
        building issues that give the margins of the stretches: the
        bounds building issue of #12910, the sixth of #13008, the fourth
        of #13009 and the fourth of #13010.
      - The two-leaf facts of *The bounds on each leaf*:
        `mul_deriv_smoothedMin_le_max`, for `0 < δ` and `f`, `g`
        differentiable at `x` with nonnegative derivatives there,
        `smoothedMin δ (f x) (g x)` times the derivative of
        `fun x ↦ smoothedMin δ (f x) (g x)` at `x` is at most
        `max (f x * deriv f x) (g x * deriv g x)`
        (`Analysis/SpecialFunctions/SmoothedMax/SmoothedMin.lean`); and,
        for `ρ y = √(T (y ^ 2))` with `T` positive and `C²` at `y ^ 2`,
        the identities `ρ * ρ' = y * T'` and
        `ρ' ^ 2 + ρ * ρ'' = T' + 2 * y ^ 2 * T''`, and for
        `T = (1 - c) * T₁ + c * T₂` with `c ∈ Icc 0 1` and `T₁`, `T₂`
        positive the bound `ρ' ^ 2 ≤ (1 - c) * ρ₁' ^ 2 + c * ρ₂' ^ 2`
        from `Finset.sq_sum_div_le_sum_sq_div` (next to
        `isConvexShapeOverRAt_sqrt_comp_sq_iff` in
        `ConvexShape/Basic.lean`, whose proof computes the same
        derivatives), about 150 lines, blocked by none.
      - The slopes, `ρ * ρ' ≤ (2 / γ'_A) ^ 2 * y` and an absolute
        multiple of `1 / γ'_A ^ 2` for `ρ * |ρ''|` on every leaf of
        `handoverProfile` on `Ioo τ_m τ_A⁺`, at every `y > 0`, `M` and
        its crossings included, as `exists_handoverProfile_slope_bounds`
        (`Surround/HandoverProfile.lean`), about 250 lines, blocked by
        the third, by the fourth building issue of #13010
        (`exists_handoverProfile_bounds`, the pieces of `T_A` and the
        bounds of `M`) and by the fourth of #13009
        (`exists_slopeProfile_bounds` up to `τ_u`).
      - `exists_flatteningProfile_bounds`: an absolute `C₀ ≥ 1` such
        that, under the hypotheses of the first, for every
        `τ ∈ Ioc (τ₁ - 1 / 2) τ_B` and `y > 0`, `Q τ` has
        `0 ≤ ∂Q/∂y ≤ 2 / γ`, `Q * ∂Q/∂y ≤ (2 / γ) ^ 2 * y` and
        `Q * |∂²Q/∂y²| ≤ (C₀ + 10) / γ ^ 2`, and, for `τ ∈ Icc τ_H τ_B`,
        `y * ∂(log Q)/∂y ≤ 5 / (128 * γ_e ^ 2)` (same file as the
        first), about 300 lines, blocked by the first, the third and
        the fourth, by the bounds building issue of #12910
        (`exists_growthProfile_bounds`), by the sixth of #13008 and the
        fourth of #13009 (`exists_slopeProfile_bounds`), by the building
        issue of #13071 (`handoverFamilySq`, (G2), and `G σ s` as the
        square of the rescaled leaf of `handoverProfile` for
        `s ≥ 1 / 256`, which the approving review of #13153 asks of it),
        and by the first building issue of #12975 (the bounds and the
        log-slope of the leaves `T_θ`).
      - The flatness bound of the smooth transition: an absolute `C_ψ`
        such that, for every `x` and `0 ≤ X ≤ Z` with `1 ≤ Z`,
        `|iteratedDeriv 2 smoothTransition x| * X ≤ C_ψ * (1 + log Z) ^ 2 * (1 + (deriv smoothTransition x * X) ^ 2)`,
        as `Real.smoothTransition.exists_abs_iteratedDeriv_two_mul_le`
        (`Analysis/SpecialFunctions/SmoothTransition/Deriv.lean`), from
        `|ψ''| ≤ C * ψ' / x ^ 2` and `|ψ''| ≤ C * exp (-1 / x) / x ^ 4`
        on `Ioc 0 (1 / 2)`, the symmetry `ψ (1 - x) = 1 - ψ x` and a
        positive lower bound of `ψ'` on `Icc (1 / 4) (3 / 4)`, about
        200 lines, blocked by none.
      - (G5) for `handoverFamilySq` on `Icc 0 σ₁`: `0 ≤ ∂(log ρ_G)/∂σ ≤ 6`,
        `|∂²(log ρ_G)/∂σ²| ≤ C_G` and
        `|y * ∂²(log ρ_G)/∂σ∂y| ≤ C_G * (1 + λ_G)` with `C_G` a power of
        `1 / γ_e` (`Surround/HandoverFamily.lean`), about 250 lines,
        blocked by the building issue of #13071 and by the fourth
        building issue of #13010, from whose pieces past `τ_A`
        (`exists_handoverProfile_motion`) it is read; that issue may
        state (G5) itself if it is not built yet.
      - The speed of the blend term by term: under (G1)–(G4), with
        `s * ∂G/∂s - G + ∂G/∂σ ≥ min (2 * G) (1 / 64)` on `Icc 0 σ₁`,
        for `σ ∈ Icc 0 (1 / 2)`: the formula of `2 * T * k` as the sum of
        its three nonnegative terms, `s * ∂T/∂s - T + ∂T/∂σ ≥ T / 3` and
        `T ≤ 3 / 128` for `s ∈ Icc 0 (5 / 2)`, and `T σ s = (s - 1) / 64`
        with `∂T/∂σ = 0` for `s ≥ 5 / 2` (`Surround/RampBlend.lean`),
        about 150 lines, blocked by the third building issue of #12998.
      - The second derivatives past `τ_A`: for `σ ∈ Icc 0 (1 / 2)` and
        `s ∈ Icc 0 (5 / 2)`, `|∂²L/∂σ²|` and `|y * ∂²L/∂σ∂y|` at most
        `C_E * (k ^ 2 + 1)` on the blend and `96 * k ^ 2`, `274 * k ^ 2` on
        the ramp leaves, with the lower bound `T ≥ r_e ^ 2`, in a new
        file `Surround/FlatteningMotion.lean` importing
        `Surround/FlatteningProfile.lean` and
        `Analysis/SpecialFunctions/SmoothTransition/Deriv.lean`, about
        350 lines, blocked by the first, by the sixth, seventh and
        eighth, by the building issue of the derivatives in the height
        of the upper stretch (#12800, for `∂²T_θ/∂A²` and `∂²T_θ/∂A∂s`)
        and by the `growthProfile` building issue of #12910 (the
        cylinder radius at `τ_e`).
      - `exists_flatteningProfile_motion`: under the hypotheses of the
        first, for every `τ ∈ Ioc (τ₁ - 1 / 2) τ_B` and `y > 0`, either
        `Q` is the standard leaf on a neighbourhood of `(τ, y)` or
        `k ≥ 3 / 35`, and the two second derivatives are at most a power
        of `1 / γ` times `k ^ 2 + 1` (same file as the ninth), about 300
        lines, blocked by the ninth, by the motion building issues of
        #12910 (`exists_growthProfile_motion`), of #13008 and #13009
        (`exists_slopeProfile_motion`) and of #13010
        (`exists_handoverProfile_motion`), and by the building issue of
        #13071 (`handoverFamilySq_speed`).
      - The range of labels: `1 / 2 ≤ τ₁`,
        `ε * (τ_B - τ_A) = 1 / 2`, `ε * (τ_f - τ_g) = γ_e / (6 * μ)`,
        and `ε * flatteningEndParam … < ε * growthTopParam … + 17 / 25`
        as `mul_flatteningEndParam_lt`
        (`Surround/FlatteningProfile.lean`), about 100 lines, blocked by
        the first, by the first and fifth building issues of #13008
        (`growthTopParam`, `τ_g` and the run `υ`), by the third of
        #13009 (`υ τ_d`) and by the third of #13010
        (`handoverLeafParam`, `ε * (τ_A - τ_d) ≤ 0.0029`).
      - Step 3: for `τ ∈ Ioc (τ₁ - 1 / 2) τ_B` and `Y ∈ Ioo 0 (1 / 8)`,
        `flatteningProfile δ₀ α γ ℓ μ γ_e τ Y ≤ ℓ̂₀ / √192`, and
        `≤ ℓ̂₀ * exp (-10 ^ 4)` for `τ ≤ τ_A + σ₀ / ε`, as
        `flatteningProfile_le_of_lt`; and, for `u ∈ Ioc 0 (4 * γ ^ 2)`,
        `√u * flatteningProfile δ₀ α γ ℓ μ γ_e τ Y / ℓ̂₀ < γ * exp (-(2 * γ ^ 2 + u) / (8 * γ ^ 2))`,
        with `γ * exp (-8 - u / (8 * γ ^ 2))` on the right for
        `τ ≤ τ_A + σ₀ / ε`, as `sqrt_mul_flatteningProfile_lt` (same
        file), about 150 lines, blocked by the first, by the bounds
        building issue of #12910 (the cylinder radius), by the fifth
        building issue of #13008 and the third of #13009 (the scale),
        by the third building issue of #13010 (the bounds on the scale
        and (1)), by the building issue of #13071
        (`handoverFamilySq_of_lt` and (G4)), by the second building
        issue of #12998 (`rampBlend`) and by the `rampLeafSq` building
        issue of #12587 (the cylinder of `T_θ`).
      This item defines no predicate; #12993 states the family with
      `IsMarginLeafFamily` from these and from `flatteningProfile`.
  - *The inward motion under `k ≥ 0`.* A bound on how far inward a
    family of leaves can move in a given range of labels, used by
    *An obstruction* (#13109) below and by the routes past it. It
    holds for any family of positive radius functions `ρ τ y` over
    `y > 0`, such as the joined family of #12997 in the variable `y`
    of `Q τ y = G τ (ℓ̂₀ * y) / ℓ̂₀`, where `ρ = Q` is the radius of the
    leaf `τ` at the height `y`. Write `λ = y * ∂(log ρ)/∂y` and
    `k = (λ - 1) / 2 + (1 / ε) * ∂(log ρ)/∂τ`, the speed of
    *The speed in `τ`* of #12910 and of *The speed* of #13008.
    - *The statement.* Let `ε > 0`, `τ₀ ≤ τ₁`, `Δ = τ₁ - τ₀` and
      `y₁ > 0`, and let the curve `c τ = y₁ * exp (ε * (τ - τ₁) / 2)`,
      for `τ ∈ Icc τ₀ τ₁`, stay in the domain of the family, with `ρ`
      positive and `C¹` near it. If `k ≥ 0` at every point
      `(τ, c τ)`, then
      `ρ τ₁ y₁ ≥ exp (ε * Δ / 2) * ρ τ₀ (y₁ * exp (-ε * Δ / 2))`,
      with equality exactly when `k = 0` at every point of the curve.
    - *The derivation.* As `c' τ = (ε / 2) * c τ`, the chain rule gives
      `d/dτ (log ρ τ (c τ)) = ∂(log ρ)/∂τ + (ε / 2) * λ`, and by the
      definition of `k` this is `ε * (k + 1 / 2)`. So
      `log ρ τ₁ y₁ - log ρ τ₀ (c τ₀) = ε * Δ / 2 + ε * ∫ k` over
      `Icc τ₀ τ₁`, with `c τ₁ = y₁` and
      `c τ₀ = y₁ * exp (-ε * Δ / 2)`. The integral is nonnegative, and
      zero exactly when the continuous `k` vanishes along the curve.
    - *What it does not use.* No bound of the inward terms of
      `∂(log ρ)/∂τ` by a multiple of `λ`, and nothing about the shape of
      the leaves. The term `-1 / 2` of `k` gives the factor
      `exp (ε * Δ / 2)`, and the coefficient `1 / 2` of `λ` in `k` the
      lowering of the height by only `exp (-ε * Δ / 2)`. Bounding
      `∂(log ρ)/∂τ ≥ -ε * λ` instead, and following
      `τ ↦ y₁ * exp (ε * (τ - τ₁))`, gives only the weaker
      `ρ τ₁ y₁ ≥ ρ τ₀ (y₁ * exp (-ε * Δ))`, which understates the label
      length that a leaf inside the earlier ones asks for, by about a
      factor `2` for `T_A` (*An obstruction*, below).
    - *Sources.* The bound is this design's. It serves the
      construction of `CieliebakEliashberg2012`, §4.7, around Lemma 4.19
      and Remark 4.20.
    - *Building issues.* None: the item defines nothing, and no Lean
      proof of the design uses the bound so far.

  - *An obstruction: the outer part of a line of slope up to `1 / 2`
    (#13109).* No
    family of the form that #13109 asks for exists: an outer part that
    continues the line `y = ℓ_s + d * r` of `slopeProfile` (#13008) by
    joins convex over `r` and reaches the standard leaf. The reason is
    that the stretch is short in labels. Starting from the leaves of
    #12910 at `τ_g`, its leaves cannot get far enough inside the
    standard leaf near `y = 1`. This holds for every choice of pieces,
    and already for the line that the earlier form of #13008 used up
    to `r_out`. Write everything as in that form of #13008 (its `x`,
    `Φ`, `θ_o`, `c_J`, `x₁`, `ℓ_s` and `r_out`, which #13133 replaced),
    in the variable `y` of
    `Q τ y = G τ (ℓ̂₀ * y) / ℓ̂₀`, `ρ τ y` for the radius of the leaf `τ`
    at the height `y`, and `ρ_{τ_g} = ρ τ_g` for the leaf at `τ_g`.
    - *How far a leaf can move inward.* The joined family of #12997
      has `k ≥ 0` (*The speed* of #13008 asks `k ≥ 1 / 2`, `λ / 14` or
      `λ / 5`), so *The inward motion under `k ≥ 0`* above gives, for
      `τ_g ≤ τ₀ ≤ τ₁`, `Δ = τ₁ - τ₀` and `y₁ > 0`,
      `ρ τ₁ y₁ ≥ exp (ε * Δ / 2) * ρ τ₀ (y₁ * exp (-ε * Δ / 2))`, and
      so, as `exp (ε * Δ / 2) ≥ 1`,
      `ρ τ₁ y₁ ≥ ρ τ₀ (y₁ * exp (-ε * Δ / 2))`. Each figure below uses
      this sharp form: those at `τ_h` and `τ_d` drop the factor, as the
      label ranges there are tiny, and *The label length for `T_A`*
      keeps it. On `Icc τ_g τ_h`,
      `ε * (τ_h - τ_g) ≤ 3 * θ_o / (520 * β_g)`
      (*The ranges* of #13008) and `β_g ≥ 1 / (3 * γ_e ^ 2)`, so
      `ε * (τ_h - τ_g) ≤ 4 * 10 ^ (-5) * γ_e ^ 2 ≤ 3 * 10 ^ (-9)` and
      `exp (-ε * (τ_h - τ_g) / 2) ≥ 1 - 10 ^ (-8)`. Up to a relative
      shift of the height that small, no leaf of the stretch lies inside
      `ρ_{τ_g}` anywhere.
    - *The leaf at `τ_g`.* From its line on, `ρ_{τ_g}` is
      `lineSqrtJoin γ'_g ℓ₁g` (#12886), with `γ'_g = 7 * γ_e / 6`, and
      `Θ = Θ_{γ'_g}`, `D'`, `w₀` and `w₂` taken at `γ'_g`. Here
      `γ_e ≤ 3 / 400`, since `4 * γ_e / 3 ≤ 1 / 100` (#12910), so
      `γ'_g ≤ 7 / 800`, `D' ≤ 7 / 200` and `w₂ ≤ 5 * 10 ^ (-6)`. Write
      `ψ` for `lineSqrtLeaf γ'_g`, and `ψ_Q` for its quadratic piece
      (`Q` in *The profile over `r`*). As
      `ψ ≤ max L (max ψ_Q S) + w₂` (the widths `w₁ ≤ w₂`),
      `ψ r ≤ 1 + D' * r + 32 * r ^ 2 + 5 * 10 ^ (-6)`. The
      radius of `ρ_{τ_g}` at `y` is at least
      `min ((y - ℓ₁g) / d_g) (Θ y) - w₀ / 2`
      (`min_sub_le_smoothedMin`), and `Θ y ≥ r` wherever
      `ψ r ≤ y`. So `ρ_{τ_g}` is at least `7.4 * 10 ^ (-4)` at every
      `y ≥ 1 + 5 * 10 ^ (-5)` and at least `8 * 10 ^ (-3) - w₀ / 2` at
      every `y ≥ 1 + 1 / 400`.
    - *The line that #13008 uses.* At `τ_h`, `d = 1 / 2`,
      `Φ (x_h) ≤ θ_o * x_h + 2 * c_J * x₁ ≤ 3.4 * 10 ^ (-5)` (with
      `d₀ ≤ 1 / 50`), so `ℓ_s ≥ 1 - 3.4 * 10 ^ (-5)` and
      `r_out = θ_o * ℓ_s / 8 ≤ 2.6 * 10 ^ (-4)`. The leaf of #13008 at
      `τ_h` is the line at the radius `r_out`, at the height
      `y* = ℓ_s + r_out / 2 ≥ 1 + 9 * 10 ^ (-5)`. By the sharp form with
      its factor dropped, and the leaf at `τ_g`,
      `ρ τ_h y* ≥ ρ_{τ_g} (y* * (1 - 10 ^ (-8))) ≥ 7.4 * 10 ^ (-4)`,
      about three times `r_out`. So the leaf at `τ_h` cannot be
      `slopeProfile` at that radius, whatever the outer part does. The
      line of slope `d` is consistent with `ρ_{τ_g}` only where its
      height is at most that of `ρ_{τ_g}`, so only where
      `r * (d - D') - 32 * r ^ 2 ≤ 1 - ℓ_s + 5 * 10 ^ (-6)`. At `τ_h`
      that is `r ≤ 8.5 * 10 ^ (-5)` (the root is about
      `8.44 * 10 ^ (-5)`), about a third of `r_out`.
      *Where the start uses the line* of #13008 checks the radii up to
      `r_g` only, and those lie below this bound.
    - *Any convex continuation.* Let the outer part leave the line at a
      radius `r₀` and be convex over `r` from there on, as joins in the
      manner of #12495 are (`iteratedDeriv_two_smoothedMax_nonneg`).
      Then its height is at least `ℓ_s + d * r` for every `r ≥ r₀`, so
      `ρ τ y ≤ (y - ℓ_s) / d`. At `τ_h` and `y = 1 + 3 / 1000` this is at
      most `6.1 * 10 ^ (-3)`. The sharp form, with its factor dropped,
      asks at least `8 * 10 ^ (-3) - w₀ / 2`, as
      `y * (1 - 10 ^ (-8)) ≥ 1 + 1 / 400`. So
      no outer part of that form exists at `τ_h`, whatever its pieces
      are. Nor at any `τ` with
      `(d - D') ^ 2 / 128 > 1 - ℓ_s + 5 * 10 ^ (-6)`: at
      `r = (d - D') / 64`, the line `ℓ_s + d * r` lies above the bound
      `1 + D' * r + 32 * r ^ 2 + 5 * 10 ^ (-6)` on the height of
      `ρ_{τ_g}`.
      As `1 - ℓ_s ≤ 3.4 * 10 ^ (-5)` and `D' ≤ 7 / 200`, this holds once
      `d ≥ 1 / 9`.
    - *The inner part of #13010.* The same argument gives a conflict
      inside parts that are already designed. At `τ_d` the leaf is the
      line of slope `3 / 2` over `r` up to `r_c = 3 * θ_o * ℓ_A`, at the
      height `y_c = ℓ_A + 3 * r_c / 2 ≥ 1.0064`, as
      `ℓ_A ≥ ℓ₁ γ'_A * (1 - 1 / 390)`. Here
      `ε * (τ_d - τ_g) ≤ 166 * θ_o / (520 * β_g) ≤ 2 * 10 ^ (-3) * γ_e ^ 2`
      (*The ranges* of #13009), at most `1.2 * 10 ^ (-7)`, so the sharp
      form, with its factor `exp (ε * (τ_d - τ_g) / 2) ≥ 1` dropped,
      bounds `r_c` below by the radius of `ρ_{τ_g}` at a height at
      least `y_c * (1 - 10 ^ (-7)) ≥ 1.00639`. There `ρ_{τ_g}` is the
      standard leaf, of radius at least
      `√(1.00639 ^ 2 - 1) / 8 ≥ 0.0141`, more than twice `r_c ≤ 0.0061`.
      So the leaf `T_A` of #13010 is not reachable from the leaves of
      #12910 under `k ≥ 0`, whatever the outer part does. This holds of
      the earlier form of #13010, on a stretch of order `γ_e ^ 2` in
      labels; the route below resolves it: the item of #13010 now hands
      over at `τ_A`, with the run `υ τ_A ≤ 0.176 + 0.0029`, keeps the line and its join with
      `Θ_A` at every radius, and its `T_A` lies outside the leaf at
      `τ_g` up to the dilation of its run (*Outside the leaf at `τ_g`*
      there).
    - *The label length for `T_A`.* How long in labels a stretch from
      `τ_g` to `T_A`, with `ℓ_A`, `r_c` and `y_c` as they are, must be for
      the sharp form to allow it. With `Δ = τ_d - τ_g` and
      `u = ε * Δ / 2`, it asks
      `r_c ≥ exp u * ρ_{τ_g} (y_c * exp (-u))`. Where `ρ_{τ_g}` is the
      standard leaf at the lowered height, the right side is
      `exp u * √(y_c ^ 2 * exp (-2 * u) - 1) / 8 = √(y_c ^ 2 - exp (ε * Δ)) / 8`,
      so the condition is `exp (ε * Δ) ≥ y_c ^ 2 - 64 * r_c ^ 2`. As
      `r_c = 3 * ℓ_A / 500` and `y_c = 1.009 * ℓ_A`, the right side is
      `(1.009 ^ 2 - 64 * 0.006 ^ 2) * ℓ_A ^ 2 ≥ 1.01577 * ℓ_A ^ 2`, and
      `ℓ_A ≥ 389 / 390` (as `ℓ₁ = 1 / (1 - η') ≥ 1`), so
      `ε * (τ_d - τ_g) ≥ log (1.01577 * (389 / 390) ^ 2) ≥ 0.0105`; for
      `ℓ_A` near `ℓ₁ γ'_A`, about `0.0157`. At that length the lowered
      height is about `1 + 32 * r_c ^ 2`, where the radius
      `r_c * exp (-u)` is at least `0.0059`, past `γ'_g / 2 ≤ 7 / 1600` from which
      `lineSqrtLeaf γ'_g` is `S`; the figure neglects, as the item above
      does at `y_c`, the smoothed minimum of that leaf with the line.
      The weaker form of *The inward motion under `k ≥ 0`* would ask
      only about half as much,
      `log (y_c ^ 2 / (1 + 64 * r_c ^ 2)) / 2`, about `0.0052`.
    - *What a change has to give.* There are two ways to reach a leaf
      that lies inside `ρ_{τ_g}` by a fixed factor. One makes the stretch long
      in labels, `ε * (τ_d - τ_g)` at least an absolute constant: at
      least about `0.0105` for `T_A` as it is (*The label length for
      `T_A`*, above), which the bound on the range of labels of #12997
      allows. Then the cylinder needs another source of
      gain than the fast rise of the slope. The other keeps every leaf
      outside `ρ_{τ_g}`: the height of the line falls by at least about
      `d ^ 2 / 128` as `d` grows, so that the line `ℓ_s + d * r` never
      rises above `S`. That is about `0.018` at `d_A = 3 / 2`, against
      the room of about `1 / 50` that `ŷ_h ≥ 49 / 50` leaves (#12910).
      It also needs an outer part that joins `S` without crossing it,
      for example through a ramp leaf `rampLeafSq (θ' + 1 / 128) 1`
      with `θ' ≤ γ_e ^ 2`, which lies below every `T_θ` of #12998, as
      `∂T/∂θ ≥ 0` (*The motion in `θ`* of the upper stretch). A third
      way, a concave bend over `r` of Struwe type right after the
      Struwe join, has margins
      (`isShapeLevelMarginAt_struweShape_of_le_of_mem_Ioc`, only planned
      so far; Lean has the convex-shape form
      `isConvexShapeAt_struweShape_of_le_of_mem_Ioc`).
      But its slope over `y` exceeds `1`, so it is not in the sufficient
      form that #12998 asks of `T_A`. *The route* below takes the
      first; #13133, #13124 and #13125 change #13008, #13009 and #13010
      along it. #13110 waits for it, as #13117 asked.
    - *The route: a long stretch at a growing scale (#13132).* The
      first way above, made explicit. The slope rises slowly in labels,
      the scale grows instead of the slope to give the cylinder its
      gain, the height of the line stays where it is, and the line,
      continued past the radius where it keeps a margin by a convex
      quadratic piece, is joined, as in #12910, to the fixed outer part
      `Θ_A = Θ_{γ'_A}`, which is the standard leaf from
      `√(1 + 16 * γ'_A ^ 2)` on. Write
      `υ τ = ε * (τ - τ_g)` for the label run from `τ_g`,
      `τ_w = τ_g + w` for the end of the ramp of #13008, and
      `ℓ₁A = ℓ₁ γ'_A`; `d₀`, `γ'_A`, `w` and `F` are as in #13008.
      - *The sharp bound read as a motion.* For
        `ρ̃ τ z = exp (-υ τ / 2) * ρ τ (z * exp (υ τ / 2))`, the chain
        rule gives `∂(log ρ̃)/∂τ = ε * k` at the point
        `(τ, z * exp (υ τ / 2))`. So `k ≥ 0` says exactly that the leaves
        dilated by their label run move outward, and the shift that
        *The inward motion under `k ≥ 0`* allows is that dilation. As
        `exp (υ / 2) * √((y * exp (-υ / 2)) ^ 2 - 1) / 8 = √(y ^ 2 - exp υ) / 8`,
        a run `υ` frees a band between the standard leaf and the
        standard leaf of height `exp (υ / 2)`, and the route spends it
        on the line. The route checks `k` on each piece; the
        comparison with the leaf at `τ_g` then follows from the bound,
        and is checked directly on the line below, where #13109 found
        the conflict. No Lean proof uses the bound, so the *Building
        issues* of *The inward motion under `k ≥ 0`* stay as they are.
      - *The schedules.* On `Icc τ_g τ_w` the ramp of #13008 stops
        `γ'` as there, but starts the growth of the scale in place of
        the slope: `log δ'` gains the rate `2 * ε * F' ((τ - τ_g) / w)`
        on top of that of #12910 at the progress `p_s`, so that
        `δ' = δ'_A * exp (2 * ε * w * F ((τ - τ_g) / w))` from `τ_w` on.
        From `τ_w` on, the slope is
        `d τ = √(d₀ ^ 2 + (64 / 5) * ε * w * F ((τ - τ_w) / w))`, so
        `∂(d ^ 2)/∂τ ≤ 64 * ε / 5` and `d ^ 2 - d₀ ^ 2 ≤ 64 * υ' / 5`
        with `υ' = ε * (τ - τ_w)`. The height of the line is held at
        `ℓ₁A`: the drop `Φ` of #13008 is not needed, since no radius of
        the line has to move outward. The slope reaches `1 / 2` at a run
        `υ_h ≤ 5 / 256 + 3 * ε * w ≤ 0.0196` and `d_A = 3 / 2` at
        `υ_d ≤ 45 / 256 + 3 * ε * w ≤ 0.176`.
      - *The label budget.* The run up to `T_A`,
        `υ τ_A ≤ 0.176 + 0.0029` (the stop of #13010 adds at most
        `0.0029` to `υ_d ≤ 0.176`), is an absolute constant, so
        the labels of the joined family still run over a range of the
        form of *What #12796 can use* of #12910, with `ε * τ_f` raised
        by at most `0.18`; #12998 adds its factor `exp (1 / 2)` after
        `T_A`. Against the need, `υ_d` is more than four times the run
        `d_A ^ 2 / (64 - d_A ^ 2) ≤ 0.0365` that the line of slope
        `3 / 2` asks below, and more than ten times the `0.0157` of
        *The label length for `T_A`*.
      - *The gain where `λ ≤ 6 / 5`.* There `k ≥ 1 / 2` asks
        `(1 / ε) * ∂(log G)/∂τ ≥ 1 - λ / 2`. The cylinder and the
        lead-in lie in `Iic ŷ_h`, where `∂(log L)/∂(log δ̂) ≥ 1`
        (*The scale* of #12910), so the scale gives at least `2` from
        `τ_w` on; on the ramp the stopped `γ'` gives
        `4 * (1 - F')` and the scale `2 * F'`, at least `2` together.
        Against it: the scale lifts `ŷ_h` at the rate
        `2 * ε * (ŷ_x - 4 * δ̂ - ℓ̂₀ * ℓ₁A) ≤ ε * ℓ̂₀ * ℓ₁A * d ^ 4 / 40`,
        which costs at most `2` times that rate on `Icc (1 / 8) (1 / 4)`
        and `5 * q_Y / 4` times it beyond (*The translation* of #12910),
        under `0.01` and `0.01 * λ` for `d ≤ 1 / 2`; the slope lowers
        `ŷ_x` (`dΨ/dd < 0`), which raises the lead-in. So
        `k ≥ (λ - 1) / 2 + 1.98 ≥ 1 / 2` where `λ ≤ 6 / 5`, at every
        slope; for `d ∈ Icc (1 / 2) (3 / 2)` the same terms are to be
        read off the pieces of #13009.
      - *The scale stays admissible.* `K` falls fast in `d`:
        `K d / K d₀ = exp (-4 * (d ^ 2 - d₀ ^ 2) / (d ^ 2 * d₀ ^ 2))`,
        and `51.2 / (d ^ 2 * d₀ ^ 2) ≥ 2` for `d ≤ 3 / 2`, so the factor
        `exp (2 * υ')` of the scale is outweighed at once, and
        `82 * K d * δ' ≤ ℓ₁A * d ^ 3 / 1.999` on all of `Icc τ_g τ_h`:
        the factor `2` that #13008 keeps for `bendLeaf` stays. The
        scale grows by at most `exp (0.36) ≤ 1.44` up to `τ_d`, and
        `β = Λ' / 2` falls by at most `0.18`, a relative change of
        order `γ_e ^ 2`.
      - *The line and its speed.* With `ℓ = ℓ₁A ≥ 1` the line
        `y = ℓ + d * r` meets the standard leaf at a radius
        `r_x ≤ 2.1 * d / (64 - d ^ 2) ≤ d / 29.4`, as
        `ℓ ^ 2 - 1 ≤ 3 * η' ≤ 3 * 10 ^ (-8)`, and it meets `Θ_A` at a
        radius at most `r_x`, as `lineSqrtLeaf γ'_A ≥ S`. As `d` grows,
        that crossing moves from the piece `L`, where #12886 joins, out
        through `Q` to the standard leaf. But the margin of
        `isShapeLevelMarginAt_linear` holds only for
        `r ≤ θ * ℓ * d ^ 3` with `θ < 1`, and where `r > d ^ 3 * (ℓ + d * r)`
        it is not even a convex shape, while `r_x` exceeds `ℓ * d ^ 3`
        as long as `d ^ 2 * (64 - d ^ 2) < 2`, for slopes up to about
        `0.18`. So past the radius `r_q / 2` of *The quadratic piece*
        below, the line is continued by a convex quadratic piece, and it has
        weight only up to the smaller of `2 * r_q` and `11 * r_x / 10`,
        with the width `w₀ γ'_A` of the join to `Θ_A` (*The outer part* of
        #13008). On the
        line `λ = y / (d * r)` and
        `k = (ℓ / 2) / (d * r) - (1 / ε) * ∂(log d)/∂τ`, with
        `(1 / ε) * ∂(log d)/∂τ ≤ 6.4 / d ^ 2`. As `d * r ≤ d ^ 2 / 26.7`
        and `y ≤ 1.09` where it has weight,
        `k - λ / 5 ≥ (ℓ / 2 - y / 5) * 26.7 / d ^ 2 - 6.4 / d ^ 2 ≥ 1.1 / d ^ 2`,
        so `k ≥ λ / 5`, with `λ ≥ 26.7 / d ^ 2 ≥ 11`. `Θ_A` is at rest
        with `k = (λ - 1) / 2 ≥ λ / 5` wherever `λ ≥ 5 / 3`, which holds
        on all of it up to `y = 1.5`, beyond which it is the standard
        part.
      - *The quadratic piece.* For `d ≤ 1 / 2` write
        `b = d - d ^ 3 / 4`, `r_q = ℓ * d ^ 3 / 4` and
        `Q_d r = ℓ + b * r + r ^ 2 / ℓ`, the `Q` of
        `isShapeLevelMarginAt_quadratic` with `c = 2`, so that
        `L - Q_d = r * (r_q - r) / ℓ` for the line `L = ℓ + d * r`. As in
        `lineSqrtLeaf`, the line is replaced from the radius `r_q / 2` on
        by `smoothedMax w₁ L Q_d` over `r`, with `w₁ = r_q ^ 2 / 8`: it is
        `L` on `Iic (r_q / 2)` and `Q_d` on `Ici (2 * r_q)`, as
        `L - Q_d ≥ 3 * r_q ^ 2 / (16 * ℓ)` on `Icc (r_q / 4) (r_q / 2)` and
        `Q_d - L ≥ 2 * r_q ^ 2 / ℓ` on `Ici (2 * r_q)`, and all slopes are at
        most `1` there. Its radius over `y` is joined to `Θ_A` by the
        smoothed minimum of `lineSqrtJoin`, of width `w₀` at `γ'_A`,
        fixed in `τ`. The join of the Struwe piece with the line lies
        at radii at most `21 * K * δ' / 10 ≤ ℓ * d ^ 3 / 78` (*Where the
        join lies* of #13008), below `r_q / 2`, and so does `r_out`: the
        inner part of #13008 is not changed.
        - *Its margin.* `L` needs one only where `Q_d ≤ L + w₁`, so on
          `Ioc 0 (2 * r_q)`, where `isShapeLevelMarginAt_linear` with
          `θ = 1 / 2` gives `d ^ 2 / (4 * (1 + d ^ 2)) ≥ d ^ 2 / 5`.
          `Q_d` has `min 1 (b ^ 2) / 4 = b ^ 2 / 4 ≥ d ^ 2 / 5` at every
          `r > 0` (`isShapeLevelMarginAt_quadratic`), so the join over
          `r` has `d ^ 2 / 5`
          (`isShapeLevelMarginAt_shapeGraph_smoothedMax_of_imp`). `Θ_A`
          has `b'_A ^ 2 / 65`, with `b'_A = 63 * γ'_A / 16`, and the join
          over `y` keeps the smaller margin, capped by
          `1 / (2 * (1 + G ^ 2))` with the slope bound `G ≤ 1.01 / d₀`
          over `y` (`isShapeLevelMarginAt_shapeGraphOverR_smoothedMin_of_imp`).
          As `d ≥ d₀ ≥ b'_A / 2`, the outer part has the margin
          `b'_A ^ 2 / 65 ≥ γ ^ 2 / 13` at every radius, that of
          `lineSqrtJoin γ'_A ℓ₁A` at `τ_w`.
        - *Where it has weight.* `Q_d ^ 2 - 1 - 64 * r ^ 2` is
          `ℓ ^ 2 - 1 + r * (2 * ℓ * b - (62 - b ^ 2 - 2 * b * r / ℓ - r ^ 2 / ℓ ^ 2) * r)`,
          at most `3 * η' + r * (2.0001 * d - 61.73 * r)` for `d ≤ 1 / 2`
          and `r ≤ 1 / 50`, so `Q_d < S ≤ Θ_A` from `r = d / 30.8` on,
          and `L < S` from `r_x` on. With the widths, the join over `r`
          has weight only on radii up to `d / 28`, at heights up to
          `1.01`. At `d = 1 / 2`, `L - Q_d ≥ 2.4 * 10 ^ (-4) ≥ w₁` on
          `Icc (r_q / 2) (11 * r_x / 10)`, and `r_q` grows like `d ^ 3`
          while `r_x` grows like `d`: from `d = 1 / 2` on `Q_d` has no
          weight, so #13009 and #13010 keep the line as it is.
        - *Its speed.* Over `r`, with `χ` the height of a piece and its
          derivatives at the radius `ρ`, the speed is
          `k - λ / 5 = N / (ρ * χ')`, where
          `N = 3 * y / 10 - ρ * χ' / 2 - (1 / ε) * ∂χ/∂τ`. On `Q_d`,
          `∂χ/∂τ = (∂b/∂τ) * r` with `0 ≤ ∂b/∂τ ≤ ∂d/∂τ`, and
          `y - ρ * χ' = ℓ - r ^ 2 / ℓ`, so for `r ≤ d / 28` and
          `y ≤ 1.01`, `N ≥ 0.4998 - 0.202 - 6.4 / 28 ≥ 0.069`, and the
          same holds on `L`. On the join over `r`, `χ'` and `∂χ/∂τ` are
          the weighted means of those of `L` and `Q_d`
          (`deriv_smoothedMax_weighted`) and `y ≥ χᵢ r`, so `N` is at
          least the weighted mean of the `Nᵢ`, less the term of the
          width `w₁`, which grows with `d`: at most
          `(1 / ε) * ∂w₁/∂τ ≤ 0.3 * d ^ 4 ≤ 0.02`, as the derivative of
          `smoothedMax` in its width is at most `1 / 2`. So `k ≥ λ / 5` on the
          join over `r` wherever it has weight. Across the join over `y`,
          with its width fixed in `τ`, `ρ * (k + 1 / 2)` is the weighted
          mean of `ρᵢ * (kᵢ + 1 / 2)` (`deriv_smoothedMin_weighted`, in
          `y` and in `τ`) and `ρ ≤ ρᵢ`, so `k ≥ λ / 5` holds there too.
      - *Outside the leaf at `τ_g`.* From `τ_g` to `τ_w` the leaves have
        `k ≥ 0` (#12910 and the ramp above), so by the sharp bound and
        its transitivity it is enough to compare with the leaf `ρ_w` at
        `τ_w`, the leaf of #12910 at `γ'_A` with the grown scale. Its
        radius is at most `min ((y - ℓ₁A) / d₀) (√(y ^ 2 - 1) / 8)`
        (`smoothedMin_le_min`, and `lineSqrtLeaf γ'_A ≥ S` piece by piece,
        by `max_le_smoothedMax`). With `u = υ' / 2`, the line of the
        leaf `τ` lies outside the dilated `ρ_w` at the radius `r` if
        `ℓ₁A + d * r ≤ exp u * ℓ₁A + d₀ * r` or
        `(ℓ₁A + d * r) ^ 2 ≤ exp υ' + 64 * r ^ 2`. The first holds for
        `r ≤ (d + d₀) / 25.6`, since `(d - d₀) * (d + d₀) ≤ 12.8 * υ'`.
        For larger `r` the second does, even with `υ' = 0`:
        `(ℓ₁A + d * r) ^ 2 - 1 - 64 * r ^ 2 ≤ 3 * η' + r * (2.0001 * d - 61.75 * r) ≤ 3 * η' - 0.016 * d ^ 2 < 0`.
        `Θ_A` lies above its line `1 + 2 * d₀ * r` (`D' = 2 * d₀` at
        `γ'_A`), so the radius of `ρ_w` is also at most
        `(y - 1) / (2 * d₀)`, and the dilation of that bound is the line
        `exp u + 2 * d₀ * r`, above `1 + 2 * d₀ * r`. The quadratic piece, on `Icc (r_q / 2) (d / 28)` where it
        has weight, lies below one of the three bounds. While
        `d ≤ 1.9 * d₀`, `Q_d ≤ 1 + 2 * d₀ * r`, as
        `r * (2 * d₀ - b - r / ℓ) ≥ η' * ℓ` there: the left side is
        concave in `r`, at `r = d / 28` it is far above
        `η' ≤ 0.08 * d₀ ^ 4`, and at `r = r_q / 2`, with `d = (1 + t) * d₀`,
        it is about `d₀ ^ 4 * (1 + t) ^ 3 * (1 - t) / 8`, at least
        `0.085 * d₀ ^ 4` for `t ≤ 0.9`. From `d = 1.9 * d₀` on,
        `Q_d ≤ exp u * ℓ₁A + d₀ * r`, as `(b - d₀) * r + r ^ 2 / ℓ` is
        at most `(d - d₀) * d / 28 + d ^ 2 / 784`, which is below
        `5 * (d ^ 2 - d₀ ^ 2) / 128 ≤ u` once `d - d₀ ≥ 0.47 * d`. For
        `r ≥ d / 28`, `Q_d ^ 2 ≤ 1 + 64 * r ^ 2`, by the bound of *Where
        it has weight*. This direct check confirms the speeds: by the
        sharp bound, `k ≥ 0` at every point already gives it.
        So at every `y` every leaf from `τ_g` on lies outside the leaf
        at `τ_g` up to the dilation of its run, `T_A` included.
        The argument needs the rate `∂(d ^ 2)/∂υ` below
        `64 * 61.75 / (128 * 2.0001) ≈ 15.4`; the rate `64 / 5` of the
        schedule leaves room for the speed above.
      - *The height.* The line does not fall, so the room that
        `ŷ_h ≥ 49 / 50` leaves (about `1 / 100` in `ℓ_s` in the worst
        case `ℓ̂₀ = 99 / 100`) is spent only on the terms of order `δ̂`
        and `d ^ 4` that #13008 already bounds. A fall of `d ^ 2 / 128`
        is not needed, and `d_A` stays `3 / 2`. If #13133 keeps the
        drop of #13008 at the rate `θ_o * ℓ * d ^ 3` in `d`, it costs at
        most `θ_o * d_A ^ 4 / 4 ≤ 0.0026`, stays below `d ^ 2 / 128`, so
        that the line still meets the standard leaf, and the comparison
        above holds for the lower line as it is.
      - *The outer part.* While `d < 1 / 2`, the join of the line with
        `Q_d` past the radius `r_q / 2`; then `Θ_A` itself, fixed,
        joined to it by a smoothed minimum of radii as in
        `lineSqrtJoin`. Every piece is convex over `r` and keeps a
        margin wherever it has weight (*The quadratic piece*). It does
        not cross the dilated leaf at `τ_g`, by the comparison above.
        *Any convex continuation* does not apply: it bounds a convex
        continuation by the line and compares it with the leaf at
        `τ_g` undilated, as the run of #13008 is tiny; here the run
        grows with `d ^ 2`, and the comparison above keeps the
        continuation through `Q_d` outside the dilated leaf at every
        run.
        No ramp leaf `rampLeafSq (θ' + 1 / 128) 1` and no concave bend
        is needed.
      - *The end.* At `τ_A`, a short run past `τ_d`, the leaf is the
        inner part of #13010 (the cylinder and lead-in of `O τ_d` at
        the grown scale, and the turn `M`), then from `y_j` the line of slope `2 / 3` over `y`
        at the height `ℓ₁A`, up to its join with the standard leaf
        near `r_x ≤ 0.051`, and the standard leaf beyond. It is in the
        sufficient form of `isShapeLevelMarginAt_of_graph` with
        `k = 1 / 2` (`ε_A = 1 / 4`): over `y`, the line has
        `ρ * ρ'' + ρ' ^ 2 = 4 / 9` and `ρ * ρ' ≤ 0.04 * y`, and the
        standard leaf `ρ' ^ 2 = y ^ 2 / (64 * (y ^ 2 - 1)) ≤ 1 / 2` for
        `y ≥ 1.016`, well below the crossing near `y = 1.07`, with
        `ρ'' < 0`. The bound for a smoothed minimum of the sufficient
        form item of #13010 holds with `max (ρᵢ * ρᵢ'') 0` in place of
        `ρᵢ * ρᵢ''`: `ρ * ρ'' ≤ ρ * Σ wᵢ * ρᵢ''` is at most the weighted
        mean of `max (ρᵢ * ρᵢ'') 0`, as `ρ ≤ ρᵢ`, so the standard leaf
        needs no convexity over `y`. So the leaf reaches the standard
        leaf itself, with margin, and the join of #13000 beyond `r_c`
        is not needed for `T_A`.
      - *What the route changes.* In #13008 (#13133): *Why this shape*
        (the scale grows and the slope rises slowly), *Where the join
        lies* and *Where the start uses the line* (the drop and the
        outward motion up to `r_g` go), *The constants*, *The
        schedules*, *The ranges* (`ε * (τ_h - τ_g) ≤ 0.0196`), *The
        formula* (the line continued by `Q_d` past `r_q / 2` and joined
        to `Θ_A`, in place of being used up to `r_out`), *The motion is
        outward* (replaced by *The line and its speed* and *The
        quadratic piece* above), *The speed* and *The margin* (the
        outer part as in *The quadratic piece*); the outer part of #13069 and
        #13110 becomes `Q_d` joined to `Θ_A`. #13133 carried this out;
        the item of #13008 now follows the route. In #13009 (#13124): the same
        schedule of `d ^ 2` and of the scale on the slopes from `1 / 2`
        to `3 / 2`, over a run of about `0.156`, with the gain where
        `λ ≤ 6 / 5` and the admissibility of the scale checked on its
        pieces; #13124 carried this out. In #13010 (#13125): `T_A` as in *The end* above, with
        the grown scale in the comparisons (1)–(3) and in the shift
        bound, and the line carried past `r_c`;
        #13125 carried this out, with the turn brought in by a
        translation in place of the fall of the line, which the route
        no longer has, and with the slope and the lead-in stopped near
        `τ_d`, so that `T_A` is reached at `τ_A`, a short run later,
        and the family goes on from it outward.
      - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33
        and 4.34, Lemma 4.19 and Remark 4.20. The schedules, the
        reading of the bound as a dilation and the comparisons are this
        design's.
      - *Building issues.* None: this sub-item defines nothing; #13133,
        #13124 and #13125 carried it into the items they rewrite.
    - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33 and
      4.34, with Lemma 4.19 and Remark 4.20 for the joins of a line to
      the standard leaf. The bound on the inward motion and the
      comparison with the leaf at `τ_g` are this design's.
    - *Building issues.* None: this item defines nothing.

  - *From a leaf in the sufficient form to the end leaf (#12998).* One
    explicit family of leaves over `s = y ^ 2`, `t = T σ s`, for
    `σ ∈ Icc 0 (1 / 2)`, from a leaf `T_A` in the sufficient form of
    `isShapeLevelMarginAt_of_graph` (the end of #12997) onto the leaves
    `T_θ = rampLeafSq (θ + 1 / 128) 1` of the upper stretch, through the
    end leaf `g_f = T_{θ_f}` of #12975. Write `F`, `κ`, `C_F` as in the
    item of the profile (#12719), `γ_e` as in the sub-item of #12910,
    `θ_f = 4 * γ_e ^ 2`, `m` as in *The motion in `θ`* of the upper
    stretch, and `σ₀ = 50 * γ_e ^ 2`, `σ₁ = 150 * γ_e ^ 2`.
    - *The label.* The parameter is `σ = ε * (τ - τ_A)`, with `ε` the
      label rate and `τ_A` the label of `T_A` in the joined family
      (#12992), so the label of the leaf `σ` is `u_A * exp (-σ)`. In
      these terms the speed of #12975, `k = (λ - 1) / 2 + (1 / ε) * ∂(log Q)/∂τ`,
      reads `2 * T * k = s * ∂T/∂s - T + ∂T/∂σ` at each `(σ, s)`, and
      the condition of *The hand-over* of #12975 reads
      `∂θ/∂σ ≥ θ + 1 / 128`. The range of labels is the factor
      `exp (1 / 2)`, an absolute constant.
    - *Why the start is a family, not one leaf.* A leaf at rest has
      `2 * T * k = s * T' - T`, negative wherever `λ = s * T' / T < 1`,
      at the axis in particular, as the hand-over of #12975 notes for
      `g_f`. So a joined family whose leaves equal `T_A` on an interval
      of labels has negative speed there, and so has every family that
      leaves `T_A` with zero velocity. The start therefore takes a
      moving family `G σ` with `G 0 = T_A` (the end of the motion of
      #12997, continued a little past `T_A`), and the leaves of this
      family are `G σ` exactly for `σ ≤ σ₀`: that interval is the
      overlap that #12992 joins on, and it moves. A fixed leaf is the
      case `G σ = T_A`, for which every statement below holds except
      the positivity of the speed near the start.
    - *The hypotheses on `G`*, with `ε_A ∈ Ioc 0 (3 / 8)`, `s_A`
      absolute and `θ_A ∈ Icc (γ_e ^ 2) (2 * γ_e ^ 2)`:
      - (G1) `G` is smooth in `(σ, s)` on `Ioo (-c) (σ₁ + c) ×ˢ Ioi (-c)`
        for some `c > 0`: an open set around `Icc 0 σ₁ ×ˢ Ici 0`, so
        that `deriv` and `iteratedDeriv 2` at `s = 0` are the
        two-sided ones that `isShapeLevelMarginAt_of_graph` reads;
      - (G2) for `σ ∈ Icc 0 σ₁` and `s ≥ 0`: `0 < G σ s`,
        `0 ≤ ∂G/∂s`, `0 ≤ ∂G/∂σ`, and
        `∂G/∂s + 2 * s * max (∂²G/∂s²) 0 ≤ 1 - 2 * ε_A`;
      - (G3) `G σ s = (s - 1) / 64` for `s ≥ s_A`;
      - (G4) `G σ s ≤ T_{θ σ} s` for `s ≥ 0`, with `θ σ` the schedule
        below. As `T_θ` is nondecreasing in `θ` and `θ σ ≥ θ_A`, a
        fixed `T_A` meets (G4) once `T_A ≤ T_{θ_A}`.
      The bound `θ_A ≤ 2 * γ_e ^ 2`, sharper than `θ_A ≤ θ_f`: the
      outward motion forces `T_{θ σ} ≥ G σ` where the weight below
      moves, so `θ ≥ θ_A` there, and with `θ_A = θ_f` no interval of
      exact ramp leaves would lie around the parameter where
      `θ = θ_f`. A factor `2` leaves a window of length of order
      `γ_e ^ 2` for the mixing.
    - *The schedules.* The height `θ σ = (θ_A + 1 / 128) * exp σ - 1 / 128`,
      so `∂θ/∂σ = θ + 1 / 128` exactly, at every `σ`; and the weight
      `χ σ = F' ((σ - σ₀) / (σ₁ - σ₀))`, smooth, nondecreasing, `0` on
      `Iic σ₀`, `1` on `Ici σ₁`, with `0 ≤ χ' ≤ 2 / (σ₁ - σ₀) = 1 / (50 * γ_e ^ 2)`
      and `|χ''| ≤ C_F / (10 ^ 4 * γ_e ^ 4)`. With
      `a_A = θ_A + 1 / 128`, `T_{θ σ} = rampLeafSq (a_A * exp σ) 1`.
    - *The formula*, in a new file `Surround/RampBlend.lean`, importing
      `Surround/RampFamily.lean` and `ConvexShape/Margin.lean`: for
      `G : ℝ → ℝ → ℝ` and reals `a`, `σ₀`, `σ₁`,
      `rampBlend G a σ₀ σ₁ σ s = (1 - χ σ) * G σ s + χ σ * rampLeafSq (a * exp σ) 1 s`
      with `χ σ = F' ((σ - σ₀) / (σ₁ - σ₀))`, and `rampBlend_def`.
      The family is `T = rampBlend G a_A σ₀ σ₁`. It is a combination
      linear in `t` with weights in `Icc 0 1`, at each `(σ, s)`.
    - *The start.* For `σ ≤ σ₀`, `T σ = G σ`, from `χ = 0`
      (`rampBlend_of_le`). In particular `T 0 = T_A`.
    - *The hand-over.* For `σ ≥ σ₁`, `T σ = T_{θ σ}`, so
      `√(T σ (y ^ 2)) = rampFamily (θ σ + 1 / 128) 1 y`
      (`rampBlend_of_ge`). On `Icc σ₁ (1 / 2)` the height `θ` runs
      from `θ σ₁` to `θ (1 / 2)`, and `θ_f` lies strictly between:
      `θ σ_f = θ_f` at `σ_f = log ((θ_f + 1 / 128) / a_A)`, and from
      `γ_e ^ 2 ≤ θ_A ≤ 2 * γ_e ^ 2` and `γ_e ≤ 1 / 200`,
      `σ_f ∈ Icc (250 * γ_e ^ 2) (384 * γ_e ^ 2)`, inside
      `Ioo σ₁ (1 / 2)`. On all of `Icc 0 (1 / 2)`,
      `θ ∈ Icc θ_A (1 / 192)`, as
      `a_A * exp (1 / 2) ≤ 1.66 / 128`; so `θ` stays in
      `Icc (γ_e ^ 2) (1 / 128)`, where the bounds of #12975 hold. As
      `∂θ/∂σ = θ + 1 / 128`, the condition of the hand-over holds with
      equality. In the dilated picture `A u = u * (θ + 1 / 128)` is then
      the constant `u_A * a_A`: the case `A' = 0` of *What the dilation
      (#12796) can use where `m` vanishes*.
    - *The standard part.* For `s ≥ max s_A (5 / 2)`,
      `T σ s = (s - 1) / 64`: (G3), and `rampFamily_eq_sqrt_of_le`
      for `T_θ`, whose hypothesis `s ≥ 128 * a + 1 / 2` holds for
      `s ≥ 5 / 2` as `a ≤ 1 / 64`. No lemma for the exact pieces of `T_θ`
      at `p` and `s₀` is needed (approving review of #12978).
    - *The motion is outward.* `T_θ` is nondecreasing in `θ`:
      `∂T_θ/∂θ = m x ∈ Icc 0 1` (*The motion in `θ`* of the upper
      stretch, #12800), as `A = θ + 1 / 128` moves at rate one. At each `(σ, s)` with `σ ∈ Icc 0 (1 / 2)`, `s ≥ 0`:
      `∂T/∂σ = (1 - χ) * ∂G/∂σ + χ' * (T_θ - G σ) + χ * (θ + 1 / 128) * m x`,
      each term nonnegative by (G2), `χ' ≥ 0` and (G4), and
      `0 ≤ m`; for `σ > σ₁` only the last is there. So `T σ s` is
      nondecreasing in `σ` at every `s`.
    - *The speed.* For `T_θ` with `a = θ + 1 / 128`, `a * (x + k) = s / 64 - 1 / 128`
      in the notation of the upper stretch, so
      `s * T_θ' - T_θ + a * m x = (1 + F' x) / 128 ∈ Icc (1 / 128) (1 / 64)`:
      the `c_J` of *What the dilation can use*. As `s * T' - T` is
      linear in `T`,
      `s * T' - T + ∂T/∂σ = (1 - χ) * (s * G' - G + ∂G/∂σ) + χ * (1 + F' x) / 128 + χ' * (T_θ - G)`,
      at least `min (s * G' - G + ∂G/∂σ) (1 / 128)`. So the speed is
      positive at every point where `G` moves with positive speed, and
      `2 * T * k ≥ 1 / 128` on the hand-over, standard part included.
      With `G` fixed it fails where `λ_A < 1` and `χ` is small, as
      above.
    - *Smoothness.* `rampBlend G a_A σ₀ σ₁` is smooth in `(σ, s)` on
      `Ioi (-c) ×ˢ Ioi (-c)`: on `Ioo (-c) (σ₁ + c)` by (G1), the
      smoothness of `F'` and that of `rampLeafSq` on
      `Ioi 0 ×ˢ univ ×ˢ univ` (#12800), as `a_A * exp σ > 0`; on
      `Ioi σ₁` it equals the ramp term, as `1 - χ = 0` there.
    - *The margin.* The left side of the sufficient condition,
      `L T s = T' + 2 * s * max T'' 0`, is convex in `T` at fixed
      `s ≥ 0`: `T'` is linear and `max · 0` is convex. So for
      `c ∈ Icc 0 1` and `C²` functions `T₁`, `T₂` at `s`,
      `L ((1 - c) * T₁ + c * T₂) s ≤ (1 - c) * L T₁ s + c * L T₂ s`.
      With `L G ≤ 1 - 2 * ε_A` (G2) and `L T_θ ≤ 13 / 64 ≤ 1 - 2 * (3 / 8)`
      (*The sufficient form of the ramp leaves* of #12975, for every
      `θ ∈ Ioc 0 (1 / 128)`), every leaf has `L (T σ) ≤ 1 - 2 * ε_A`, as
      `ε_A ≤ 3 / 8`, and
      `isShapeLevelMarginAt_of_graph` gives the margin `ε_A` at every
      `s ≥ 0`, the axis included, with no corner to control. Over `y`,
      `isShapeLevelMarginAt_shapeGraphOverR_iff` moves it to
      `shapeGraphOverR (fun y ↦ √(T σ (y ^ 2)))` at `y > 0`. Besides:
      `T σ ≥ min (G σ) T_θ > 0`, `0 ≤ ∂T/∂s`, and on the hand-over the
      margin is also `1 / 3`, by `isShapeLevelMarginAt_rampLeafSq`.
    - *For the bounds of #12993.* The log-slope of a combination with
      positive weights lies between those of the two leaves:
      `λ_T ≤ max λ_G λ_θ`, with `λ_θ ≤ max 9 (5 / (128 * θ_A))` from
      *The bounds of a leaf* of #12975, one bound for all three pieces
      (approving review of #12978), here at most `5 / (128 * γ_e ^ 2)`.
      The derivatives of the weight are `1 / (50 * γ_e ^ 2)` and
      `C_F / (10 ^ 4 * γ_e ^ 4)` at most; `θ`, `∂θ/∂σ` and
      `∂²θ/∂σ²` lie in `Icc 0 (1 / 64)`; the range of `σ` is `1 / 2`.
      So the bounds and speed of this family are powers of `1 / γ_e`
      times those of `G`, uniformly in `δ₀`.
    - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33 and
      4.34, with Proposition 4.30 for margins read off a shape. The
      blend, its schedules and the convexity argument are this design's.
    - *Building issues*, in order, each with its blockers:
      - The monotonicity of the ramp leaves in the height,
        `rampLeafSq_le_rampLeafSq` (`A ≤ A'` with `0 < A` gives
        `rampLeafSq A u s ≤ rampLeafSq A' u s`), and the identity
        `s * ∂T/∂s - T + A * ∂T/∂A = (1 + F' x) / 128` for
        `T = rampLeafSq A 1` (`Surround/RampFamily.lean`), about
        100 lines, blocked by the first building issue of the upper
        stretch (#12800).
      - `rampBlend` and `rampBlend_def`, `rampBlend_of_le`,
        `rampBlend_of_ge`, the standard part, `0 < T`, `0 ≤ ∂T/∂s`,
        the smoothness on `Ioi (-c) ×ˢ Ioi (-c)`, the formula for
        `∂T/∂σ` and the monotonicity in `σ` under (G1)–(G4), and the
        numerical facts of the schedule (`σ_f ∈ Ioo σ₁ (1 / 2)`,
        `θ ∈ Icc θ_A (1 / 128)` on `Icc 0 (1 / 2)`) in the new file
        `Surround/RampBlend.lean`, about 350 lines, blocked by the
        first and by the building issues of `rampLeafSq` (#12587) and
        of its smoothness (#12800).
      - The convexity of `L` at a point, the margin `ε_A` of every leaf
        at every `s ≥ 0` (`isShapeLevelMarginAt_rampBlend`), the
        speed bound `min (s * G' - G + ∂G/∂σ) (1 / 128)` and the
        log-slope bound (same file), about 250 lines, blocked by the
        second, by the building issue of `isShapeLevelMarginAt_of_graph`
        and by the first building issue of #12975.

  *The profile `Q` of the join `N`–`M` (#12795).* The two stretches
  above as one family over the parameter `τ` of the lower stretch, from
  the leaves of `M` past `u_c` to the ramp leaves of `N`. Write `ℓ̂₀`,
  `ε = γ ^ 2 / 20`, `τ₁`, `τ_A`, `τ_H`, `τ_B`, `a_A` and `σ₁` as in the
  item of the lower stretch, with `β₁ = 1 / (5 * γ ^ 2)` (*The data* of
  #12910), `v₁ = log (u_m / u_c)` as in the bottom, and
  `Q τ y = G τ (ℓ̂₀ * y) / ℓ̂₀`.
  - *The formula.* In a new file `Surround/GradualRampProfile.lean`,
    importing `Surround/FlatteningProfile.lean`:
    `gradualRampProfile δ₀ α γ ℓ μ γ_e τ Y` is
    `raisedProfile δ₀ α γ ℓ (1 / (5 * γ ^ 2)) τ Y` for `τ ≤ τ₁` and
    `flatteningProfile δ₀ α γ ℓ μ γ_e τ Y` for `τ₁ < τ`, with
    `gradualRampProfile_def`. It is used for `τ > -v₁ / ε` and `Y > 0`.
    It adds no leaf: every leaf is one of an item above, or, past
    `τ_B`, a ramp leaf of the upper stretch.
  - *The glue at `τ₁`.* `flatteningProfile_eq_growthProfile` holds for
    `τ ≤ τ_g`, and `τ_g > τ_e > τ₁ + 1 / 4`, while
    `growthProfile_eq_raisedProfile` holds on
    `Ioo (τ₁ - 1 / 2) (τ₁ + 1 / 4)`. So the two formulas agree at every
    `Y > 0` on that interval, which has `τ₁` inside it:
    `gradualRampProfile_eq_raisedProfile` on `Iio (τ₁ + 1 / 4)` and
    `gradualRampProfile_eq_flatteningProfile` on `Ioi (τ₁ - 1 / 2)`.
  - *The top end.* For every `τ ≥ τ_H`, not only up to `τ_B`, the
    third formula of `flatteningProfile` is the ramp leaf, by
    `rampBlend_of_ge` at `σ = ε * (τ - τ_A) ≥ σ₁`:
    `gradualRampProfile δ₀ α γ ℓ μ γ_e τ (ℓ̂₀ * y) / ℓ̂₀ = rampFamily (θ τ + 1 / 128) 1 y`
    at every `y > 0`, with `θ τ = a_A * exp (ε * (τ - τ_A)) - 1 / 128`
    (`gradualRampProfile_eq_rampFamily`). So the upper stretch
    `θ ≥ θ₁` is the part `τ ≥ τ_F` of this family, and `θ` grows
    without bound along it, with `∂θ/∂τ = ε * (θ + 1 / 128) > 0`. The
    leaf `u` of `N`, dilated by `1 / √u`, is the leaf of `θ = A / u - 1 / 128`
    (*Why these leaves* of the upper stretch). As `A / u ≥ 1 / 64` on
    `N` and `a_A * exp σ₁ < 1 / 64`, every leaf of `N` is a leaf of the
    profile, on an open range of `τ`, and no overlap of labels is
    needed at this end.
    - *The labels there.* With the label `u = u_c * exp (-ε * τ)` of the
      lower stretch (*The range of labels* of #12992) the height of the
      dilations, `A u = u * (θ u + 1 / 128)`, is the constant
      `A_J = u_c * a_A * exp (-ε * τ_A)` on all of `Ici τ_H`. So the
      dilation of the leaf `τ ≥ τ_H` is `rampFamily A_J u`, a leaf of
      `N` with `A = A_J`, and for `u ≤ 64 * A_J` (`θ ≥ 1 / 128`) it is
      under the hypotheses of the item of `N`. If #12796 keeps this label
      and takes the `A` of `N` to be `A_J`, the join and `N` are one
      formula on every label below `u_c * exp (-ε * τ_H)`, and its
      `u₂` may be any label in `Ioc 0 (64 * A_J)`. As `ε * τ_A` is at most
      the absolute bound on `ε * τ_B` of *What this family adds to
      `ε * τ_f`* of #12992, `A_J` is within absolute factors of
      `u_c * a_A`, and `a_A ∈ Icc (1 / 128) (1 / 100)`.
  - *The bottom end.* For `τ ≤ 0` the leaf is `P (-ε * τ)`, a leaf of
    the profile of `M` (*The bottom end* of the bottom), and on
    `Ioo (-v₁ / ε) 0` these are the leaves `u ∈ Ioo u_c u_m` of `M`,
    which are interior labels of `M`. So the profile meets `M` on an
    open range of `τ` too, and #12796 needs no overlap of labels at
    either end.
  - *Smoothness.* `gradualRampProfile` is smooth in `(τ, Y)` on
    `univ ×ˢ Ioi 0`. Near `τ < τ₁ + 1 / 4` it is `raisedProfile`, smooth
    on `Iio (κ + Λ) ×ˢ Ioi 0`, and `τ₁ + 1 / 4 < κ + Λ`. Near
    `τ ∈ Ioo (τ₁ - 1 / 2) (τ_B + 1)` it is `flatteningProfile`, smooth
    there (*Smoothness* of #12992). Near `τ > τ_H` it is
    `ℓ̂₀ * √(rampLeafSq (a_A * exp (ε * (τ - τ_A))) 1 ((Y / ℓ̂₀) ^ 2))`,
    smooth as `rampLeafSq` is smooth in `(A, u, s)` on
    `Ioi 0 ×ˢ univ ×ˢ univ` and is at least `θ τ > 0` there (the two
    building issues of the upper stretch). These three open sets cover `univ`.
  - *The bounds on each leaf*, for every `τ > -v₁ / ε` and `y > 0`:
    - *Margin* `γ ^ 2 / 13`: that of the profile of `M` for `τ ≤ 0`,
      of the bottom on `Icc 0 (τ₁ + 1 / 4)`, of
      `isShapeLevelMarginAt_flatteningProfile` on `Ioc (τ₁ - 1 / 2) τ_B`
      and `1 / 3` of `isShapeLevelMarginAt_rampLeafSq` past `τ_B`, as
      `γ ^ 2 / 13 ≤ 1 / 3`.
    - *Slopes* `0 ≤ ∂Q/∂y ≤ 2 / γ` and `Q * ∂Q/∂y ≤ (2 / γ) ^ 2 * y`:
      `G = 2 / γ` in each of those items, and past `τ_B` the bounds
      `ρ' ≤ 1 / 2` and `ρ * ρ' ≤ y / 64` of the upper stretch.
    - *Second derivative* `Q * |∂²Q/∂y²| ≤ B` with `B` the larger of the
      `C / (γ ^ 8 * ℓ ^ 4)` of `exists_gradualProfile_bounds` (the profile
      of `M` and the bottom) and the `(C₀ + 10) / γ ^ 2` of #12992; past
      `τ_B` it is at most `13 / 64`. So `B` is a power of `1 / γ` once
      `ℓ` is, and no bound involves `δ₀` or `μ`.
  - *The motion in `τ`.* Every glue is an equality of functions on an
    open set of parameters, so the speed and the second derivatives in
    `τ` at a leaf are those of the item that owns it: of the profile of
    `M` (*The motion in `v`*, with `v = -ε * τ`) for `τ ≤ 0`, of
    `exists_raisedProfile_motion` on `Icc 0 (τ₁ + 1 / 4)`, and of
    *The speed and the second derivatives in the parameter* of #12992
    on `Ioc (τ₁ - 1 / 2) τ_B`. Past `τ_B`, under the label
    `u = u_c * exp (-ε * τ)`, the dilations have the constant height
    `A_J`, so *What the dilation (#12796) can use where `m` vanishes*
    of the upper stretch applies with `A' = A'' = 0`:
    `c_J ∈ Icc (1 / 128) (1 / 64)` on the whole leaf, the speed is
    `h ≥ 1 / (256 * J ^ 2)`, at most `1 / (128 * u * θ₁)` as
    `θ > θ₁` there, and the second derivatives are in the scale of the
    speed at the point, with the `B` of that item at `A' = A'' = 0`,
    a power of `1 / γ` where `J ≤ γ` once `u_c` is.
  - *Step 3 of the route of `exists_modelSurround`.* Up to `τ_B` this
    is the check of the bottom and of #12992. Past `τ_B` the leaf is
    its cylinder `t = θ` for `s ≤ p`, so the axis radius of the dilation
    is `r₀ u = √(u * θ)`, and `u * θ = A_J - u / 128 < A_J`. With
    `u ≤ u_c ≤ 4 * γ ^ 2` and `a_A ≤ 1 / 100`, `r₀ u < γ / 5`, below
    `γ * exp (-3 / 4)`, which bounds the right side of the chain's
    inequality from below on these labels (*Step 3 of the route of
    `exists_modelSurround`* of #12992). The same holds for any other
    height `A u ≤ u_c / 100` that #12796 may choose.
  - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33 and
    4.34. The gluing is this design's.
  - *Building issues*, in order, each with its blockers:
    - `gradualRampProfile` and `gradualRampProfile_def`,
      `gradualRampProfile_eq_raisedProfile`,
      `gradualRampProfile_eq_flatteningProfile`,
      `gradualRampProfile_eq_rampFamily` and the smoothness on
      `univ ×ˢ Ioi 0` (`Surround/GradualRampProfile.lean`), about
      150 lines, blocked by the first building issue of the bottom
      (`raisedProfile`), by the building issue of #12910 that proves
      `growthProfile_eq_raisedProfile`, by the first building issue of
      #12992 (`flatteningProfile`, its glues and its smoothness), by
      the second building issue of #12998
      (`rampBlend_of_ge`) and by the two building issues of the upper
      stretch.
    - The bounds on each leaf for `τ > -v₁ / ε` (margin `γ ^ 2 / 13`,
      `G = 2 / γ` and `B`), and, past `τ_B`, the axis radius of the
      dilated leaf, taken on its cylinder `y ^ 2 ≤ 1 / 2`, where
      `Q τ y = √(θ τ)` by `rampFamily_eq_of_le_div_two`: for
      `u_c ∈ Ioc 0 (4 * γ ^ 2)`, `τ ≥ τ_B`, `y ∈ Ioc 0 (1 / √2)` and
      `u > 0` with `u * (θ τ + 1 / 128) ≤ u_c / 100`,
      `√u * gradualRampProfile δ₀ α γ ℓ μ γ_e τ (ℓ̂₀ * y) / ℓ̂₀ < γ / 5`,
      and, as its case, the same at the label
      `u = u_c * exp (-ε * τ)`, whose height `A_J` is at most
      `u_c / 100` (same file). The height bound is needed: with `u`
      free, `θ` grows without bound past `τ_B`. About
      200 lines, blocked by the first, by
      `exists_gradualProfile_bounds`, by `exists_raisedProfile_bounds`,
      by `isShapeLevelMarginAt_flatteningProfile` and
      `exists_flatteningProfile_bounds` (#12992), and by the
      `rampLeafSq` building issue of #12587. This item defines no
      predicate; #12796 states the join with `IsMarginLeafFamily` from
      these and from the motion of the items that own the leaves.

  *The join `N`–`M` (#12796).* The leaves of the chain between the
  leaves of `N` and those of `M`, as the dilations of the profile `Q`
  of the previous item, one per label, in the way `M` dilates its
  profile. Write `ε = γ ^ 2 / 20`, `ℓ̂₀`, `τ₁`, `τ_A`, `τ_H`, `τ_B`,
  `a_A`, `σ₁`, `θ τ` and `A_J = u_c * a_A * exp (-ε * τ_A)` as in that
  item, `G = gradualRampProfile δ₀ α γ ℓ μ γ_e`, `Q τ y = G τ (ℓ̂₀ * y) / ℓ̂₀`,
  and `τ u = log (u_c / u) / ε`.
  - *The family.* In a new file `Surround/GradualRampFamily/Basic.lean`,
    importing `Surround/GradualRampProfile.lean`,
    `Surround/GradualFamily.lean` and `Surround/RampFamily.lean`:
    `gradualRampFamily δ₀ α γ ℓ μ γ_e u_c u R =
    √u * gradualRampProfile δ₀ α γ ℓ μ γ_e (Real.log (u_c / u) / ε) (ℓ̂₀ * R / √u) / ℓ̂₀`,
    with `ε` and `ℓ̂₀` written out and `gradualRampFamily_def`. Write
    `J` for it, so `J u R = √u * Q (τ u) (R / √u)`. Only the labels
    `u ∈ Ioo 0 u_m` are used, where `τ u > -v₁ / ε`, `τ` is smooth and
    `τ' = -1 / (ε * u)`, so `∂τ/∂u < 0`: the label runs against the
    parameter of the profile, from the ramp leaves at small `u` to the
    leaves of `M` past `u_c`.
    - *Why this label.* It is the one that the previous item and the
      items it glues name. At `τ ≤ 0`, `J u = gradualFamily δ₀ α γ ℓ u_c u`
      (*The bottom end* of the bottom, #12824), so the join is `M` on
      `Ici u_c`. At `τ ≥ τ_H`, the height `u * (θ (τ u) + 1 / 128)` is the
      constant `A_J`, so `J u = rampFamily A_J u` on `Ioc 0 (u_c * exp (-ε * τ_H))`
      (*The labels there* of the previous item), the leaves of `N` with
      `A = A_J`. The join takes up that choice: the `A` of `N` is `A_J`.
      Then the dilation needs no moving height, and the condition
      `A' ≤ 0` of *What the dilation (#12796) can use where `m` vanishes*
      in the upper stretch holds with `A' = A'' = 0`, as the item of the
      lower stretch already notes near `θ₁`. A height that moves would
      need the run of `A u` that the note of the approving review of
      #13166 describes, and no item gives its motion; the constant
      height gives the same leaves on every label below
      `u_c * exp (-ε * τ_H)`.
    - *Smoothness.* `J` is smooth on `Ioi 0 ×ˢ Ioi 0`: `τ` and `√u`
      are smooth on `Ioi 0`, and `gradualRampProfile` on `univ ×ˢ Ioi 0`
      (*Smoothness* of the previous item). So it is smooth past both
      ends of the labels it is stated on, where it is `N` and `M`
      (approving review of #12616).
  - *The labels of the chain.* `deriv_label_neg` holds on the standard
    parts as well, and the leaf `u` of `N`, of the join and of `M` is
    the standard leaf `64 * t - s = -u` far out. So the chain has one
    leaf per label: where two of its families share a label, they share
    the leaf, as here. With `0 < u₀ < u₂ ≤ 64 * A_J` and
    `u_c < u_M < u_m`, the chain takes `N = rampFamily A_J` on
    `Icc u₁ u₂`, the join on `Icc u₀ u_M`, and `M` on `Icc u_c u_m`.
    The join and `N` are one formula on `Icc u₀ u₂`, as
    `64 * A_J < u_c * exp (-ε * τ_H)` (that is
    `64 * a_A * exp σ₁ < 1`, as `ε * (τ_H - τ_A) = σ₁` and
    `a_A * exp σ₁ < 1 / 64`), and the join and `M` on
    `Icc u_c u_M`. The labels that only the join has are those of
    `Ioo u₂ u_c`, so `u₂ < u_c` and `N` ends strictly below `u_c`.
    - *The parameters of `N`.* `A = A_J` meets the hypotheses of
      `isMarginLeafFamily_rampFamily` for some `u₁`: `a_A ≤ 1 / 100`
      and `u_c ≤ 4 * γ ^ 2` give `A_J ≤ γ ^ 2 / 25`, so
      `Icc (256 * A_J) (16 * γ ^ 2)` contains `-u₁` for some `u₁`.
    - *`u_c ≤ 4 * γ ^ 2`.* It no longer follows from `u_c ≤ 64 * A`, as
      `u_c` is not a label of `N`; it is a hypothesis of the join, the
      one that the step 3 checks of the bottom, of #12992 and of the
      previous item use.
  - *The statement.* In a new file `Surround/GradualRampFamily/Margin.lean`,
    importing `Surround/GradualRampFamily/Basic.lean`,
    `Surround/GradualRampFamily/Motion.lean` and
    `Surround/MarginLeafFamily.lean`:

    ```
    theorem exists_gradualRampFamily_margin :
        ∃ C ≥ 1, ∃ N₀ : ℕ, ∀ ⦃δ₀ α γ ℓ μ γ_e u_c u_m u₀ u_M : ℝ⦄,
          -- the hypotheses of the bounds of `gradualRampProfile` (#12795), written out
          ... →
          0 < u_c → u_c ≤ 4 * γ ^ 2 → u_c < u_M → u_M < u_m →
          u_m ≤ sqrtBendLabel α γ ℓ 0 ^ 2 → 2 * δ₀ * Real.log (u_m / u_c) ≤ 1 →
          0 < u₀ → u₀ < u_c * Real.exp (-ε * τ_H) →
          IsMarginLeafFamily (gradualRampFamily δ₀ α γ ℓ μ γ_e u_c) u₀ u_M γ
              (γ ^ 2 / 13) (1 / (256 * (u_m + γ ^ 2))) (C / (δ₀ ^ 2 * u₀)) (2 / γ)
              (C * (1 + Real.log (u_m / u_c)) * (1 + γ ^ 4 / A_J ^ 2) / γ ^ N₀) ∧
          -- the cylinders near the axis, and the inequality of step 3
          (∀ u ∈ Icc u₀ u_M, ∀ R ∈ Ico 0 (√u / 16),
            gradualRampFamily δ₀ α γ ℓ μ γ_e u_c u R =
              gradualRampFamily δ₀ α γ ℓ μ γ_e u_c u 0) ∧
          (∀ u ∈ Icc u₀ u_M, gradualRampFamily δ₀ α γ ℓ μ γ_e u_c u 0 <
            γ * Real.exp (-(2 * γ ^ 2 + u) / (8 * γ ^ 2))) ∧
          -- far out, the standard leaves, with the label `u` itself
          ∀ u ∈ Icc u₀ u_M, ∀ R, 0 ≤ R →
            (γ ≤ gradualRampFamily δ₀ α γ ℓ μ γ_e u_c u R ∨ 1 + γ ≤ R) →
            64 * gradualRampFamily δ₀ α γ ℓ μ γ_e u_c u R ^ 2 - R ^ 2 = -u
    ```

    with `ε`, `τ_H`, `A_J` written out. `C` and `N₀` are absolute; the
    building issue fixes `N₀` from the powers of the items that own the
    leaves. No `a` enters: the standard parts are levels of
    `64 * t - s`, as for `N` and `M`. `r₁ = γ`, so the statement covers
    every point of the join in `H γ`. The right side of step 3 is the
    chain's form (*Why not the form of `M` there* of #12992): past
    `τ_A + σ₀ / ε` the leaves, as those of `N`, do not meet the form of
    `M`. The two step 3 bounds of the profile are stated in two scales,
    `sqrt_mul_flatteningProfile_lt` in `Y` and the bound past `τ_B`
    in `y`; the join reads both at the same point, `Y = ℓ̂₀ * R / √u`
    and `y = R / √u`, so `Y = ℓ̂₀ * y` is the only bridge it needs
    (approving review of #13173).
  - *Where each clause comes from.* The parameter `τ u` lies in one of
    four ranges, on each of which `J` is the dilation of an item's
    formula on an open set of labels, so its derivatives in `u` are
    those of that item: `τ < 0` (`M`, through
    `gradualRampFamily_eq_gradualFamily`), `Ico 0 (τ₁ + 1 / 4)` (the
    bottom, through `gradualRampProfile_eq_raisedProfile`),
    `Ioc (τ₁ - 1 / 2) τ_B` (#12992, through
    `gradualRampProfile_eq_flatteningProfile`) and `Ioi τ_H` (`N`,
    through `gradualRampFamily_eq_rampFamily`).
    - *`contDiffOn`, `pos`, `deriv_nonneg`, the margin, the slopes and
      `ρ * |ρ''|`*: those of *The bounds on each leaf* of the previous
      item, moved to `J u` by `IsShapeLevelMarginAt.shapeGraphOverR_rescale`
      with the factor `√u / ℓ̂₀`; `0 ≤ ∂J/∂R ≤ 2 / γ` and
      `J * ∂J/∂R ≤ (2 / γ) ^ 2 * R` hold on the whole leaf, so the
      restriction to `ρ ≤ r₁` costs nothing (approving review of
      #12616), and `J * ∂²J/∂R² = Q * ∂²Q/∂y²` at `y = R / √u`.
    - *The speed* `h = -∂(log J)/∂u = k / u`. On `τ < 0` it is that of
      `M` (*Where each clause comes from* of `M`), on the labels
      `Ioc u_c u_M` of `exists_gradualFamily_margin` with `u_m`. On the
      bottom it is *What #12796 can use* of the bottom:
      `k = (y * q_y - 1) / 2 + (1 / ε) * ∂(log G)/∂τ ≥ 1 / 10`. On
      #12992 it is *What #12993 reads* there, with `∂/∂τ = ε * ∂/∂σ`:
      the leaf is the standard leaf at rest near the point, or
      `k ≥ 3 / 35`. On `Ioi τ_H` it is that of `rampFamily A_J`. So
      `h > 0` everywhere, which is `deriv_label_neg`. Where `J ≤ γ`:
      on the bottom and #12992, `h ≥ 3 / (35 * u_c) ≥ 3 / (140 * γ ^ 2)`
      off the standard parts and `h = 1 / (128 * J ^ 2) ≥ 1 / (128 * γ ^ 2)`
      on them; on `Ioi τ_H`, `h ≥ 1 / (256 * J ^ 2)`; and `M` gives
      `1 / (128 * (u_m + γ ^ 2))`. So `a₀ = 1 / (256 * (u_m + γ ^ 2))`. The upper bound `a₁` is the
      largest of the upper bounds of the four ranges, each of the form
      a power of `1 / γ` over `δ₀ ^ 2 * u` (on `Ioi τ_H`,
      `h ≤ 1 / (128 * u * θ (τ_H))` with `θ (τ_H) ≥ σ₁ / 128`, and
      `γ ≤ γ_e / 2`); if one of them is cruder, the building issue
      states `a₁` as that bound. As for `M`, only `a₀` enters the
      interval of `t * Hₜ` that the chain keeps.
    - *The second derivatives in `u`*, in the scale of the speed at the
      point. On `τ < 0` those of `M`, with its `B`. On the bottom and on
      #12992: the dilation lemmas of the first building issue of #12673
      (`iteratedDeriv_two_mul_apply_div`,
      `hasDerivAt_deriv_mul_apply_div`, stated for a general `μ`,
      approving review of #12779) with `μ u = √u / ℓ̂₀` and the
      parameter `τ u` composed into `G`, so that `∂/∂u = -(1 / (ε * u)) * ∂/∂τ`
      and `∂²J/∂u²` is `J / u ^ 2` times a polynomial in `k`,
      `y * q_y`, `y ^ 2 * q_yy`, `(1 / ε) * y * ∂²(log G)/∂τ∂y` and
      `(1 / ε) ^ 2 * ∂²(log G)/∂τ²`. *What #12796 can use* of the bottom
      and *In the scale of the speed at the point* of #12992 put each
      within a power of `1 / γ` of `k ^ 2`, as `1 / ε = 20 / γ ^ 2`,
      off the standard parts; on them the leaf is the standard leaf on
      an open set, and *Why the scale of the speed at the point* in the
      item of #12587 applies. On `Ioi τ_H`, the leaves of
      `rampFamily A_J` on positive labels, which no statement covers
      yet (approving review of #13173): the new
      `exists_isMarginLeafFamily_rampFamily_of_pos` below, by *What the
      dilation (#12796) can use where `m` vanishes* at `A' = A'' = 0`.
  - *`rampFamily` on positive labels.* In `Surround/RampFamily.lean`:

    ```
    theorem exists_isMarginLeafFamily_rampFamily_of_pos :
        ∃ C ≥ 1, ∀ ⦃A γ θ₀ u₁ u₂ : ℝ⦄, γ ∈ Ioc 0 (1 / 100) → 0 < θ₀ → 0 < u₁ →
          u₁ < u₂ → u₂ * (θ₀ + 1 / 128) ≤ A → A ≤ γ ^ 2 →
          IsMarginLeafFamily (rampFamily A) u₁ u₂ γ (1 / 3) (1 / (256 * γ ^ 2))
            (1 / (128 * u₁ * θ₀)) 1 (C * γ ^ 4 / A ^ 2)
    ```

    On the labels `u ∈ Icc u₁ u₂` the height `A / u - 1 / 128` of the
    dilated leaf is at least `θ₀`, so `u < 128 * A` and
    `T = rampLeafSq A u (R ^ 2) ≥ A - u / 128 ≥ u₁ * θ₀`. The margin
    `1 / 3` is `isShapeLevelMarginAt_rampLeafSq`, the slope bounds
    `ρ' ≤ 1 / 2` and `ρ * ρ' ≤ R / 64` and `ρ * |ρ''| ≤ 13 / 64` those
    of the second building issue of the upper stretch, and the speed
    `h = -∂T/∂u / (2 * T) ∈ Icc (1 / (256 * T)) (1 / (128 * T))` that of
    the item of `N`. The second derivatives: *What the dilation (#12796)
    can use where `m` vanishes* at `A' = A'' = 0` gives
    `|∂²ρ/∂u²| ≤ B * h ^ 2 * ρ` with `B` a fixed multiple of
    `1 + ρ ^ 2 / A` and `|∂²ρ/∂u∂R| ≤ B * h` with `B` a fixed multiple
    of `1 + R * ρ / A`; where `ρ ≤ γ`, `R ^ 2 ≤ 192 * γ ^ 2` (on the
    cylinder and the ramp `R ^ 2 ≤ 128 * A + u / 2 ≤ 192 * A`, on the
    standard part `R ^ 2 = 64 * ρ ^ 2 + u`), so both are at most a
    fixed multiple of `γ ^ 2 / A ≤ γ ^ 4 / A ^ 2`, as `A ≤ γ ^ 2`.
    The join applies it with `A = A_J`, `θ₀ = θ (τ_H)`, which is
    positive as `a_A ≥ 1 / 128` and `σ₁ > 0`, and
    `u₂ = u_c * exp (-ε * τ_H)`, where the height is `A_J` exactly.
  - *The level function at the ends* (approving review of #12779).
    `IsMarginLeafFamily.exists_shapeLevel` gives the smoothness of `H`,
    and the interval of `t * Hₜ`, only on the leaves of the open range
    of labels. The ends are covered by the overlaps of labels of *The
    labels of the chain*: the join is defined past `u_c`, up to `u_M`,
    and below `u₂`, down to `u₀`, and on the overlaps its leaves are
    those of `M` and of `N`.
    - *The application to the join.* `T u s = J u 0 ^ 2` and
      `σ = u₀ / 256`, as for the join `M`–`S`: for `R ^ 2 < σ`,
      `R < √u / 16` at every label, so `hρT` is the second conjunct;
      `T` is constant in `s`, so `hTc` reads `0 < T`, `0 < 1` and
      `∂T/∂u = 2 * J u 0 * ∂J/∂u (u, 0) < 0` (`pos`, `deriv_label_neg`),
      and `hT₀` reads `0 ≤ 1 - 2 * γ ^ 2 / 13`; `1 ≤ 2 / γ` and
      `1 ≤ B`. These are the checks, on the labels of the join, of the
      one application of *One level function for the whole chain
      (#13182)*, whose `H` has all the conclusions of the lemma on the
      leaves of `Ioo u₀ u_M`, which contain the labels `u₂` and `u_c`.
    - *The switches.* On the leaves of `Ioo u₀ u₂` the join is
      `rampFamily A_J`, the family of `N`, and on those of `Ioo u_c u_M`
      it is `gradualFamily δ₀ α γ ℓ u_c`, the family of `M` (*The labels
      of the chain*), as functions of `R`. So the glued family of *One
      level function for the whole chain (#13182)* passes from `N` to the
      join at its cut label `c₁ ∈ Ioo u₀ u₂`, and from the join to `M` at
      `c₂ ∈ Ioo u_c u_M`, by `IsMarginLeafFamily.piecewise`, and the one
      `H` of that item is smooth on the leaves of both overlaps. Since
      `c₂` lies inside `Ioo u_c u_m`, `t * Hₜ = u` on the cylinders of the
      leaf `c₂`, for `0 ≤ s < u_c / 256`, is what the item of `M` states
      there, and it holds for the one `H` by *What the items of the
      families say of their `H`* in that item. The points with `s < 0`
      near the axis need no agreement: the families are glued, not their
      level functions.
  - *What the chain takes from the join.*
    - *Item 5 of #12586.* Item 5 of *What the margin needs on these
      leaves (#12586)* holds for the join: where
      `J ≤ γ`, the second product `P = (1 + |∂J/∂R|) ^ 2 / (2 * h)` lies
      in the second interval of the level lemma, whose ends have the
      ratio `(1 + 2 / γ) ^ 2 * a₁ / a₀`: a corollary of the interval of
      `t * Hₜ` and `0 ≤ ∂J/∂R ≤ 2 / γ`. No step of the route of #12632
      uses it (its item 7). The join has no points of the criterion of
      *A margin of `Ψ` by itself where `P` is small (#12592)*, as
      neither `N` nor `M` has; the route reads the margin at each point
      alone.
    - *Items 2 and 3 of the route (#12632).* On every leaf up to
      `r = γ`: `c = ρ * ρ' / R ≤ G ^ 2 = 4 / γ ^ 2` and
      `Λ ≤ 4 * (1 + G ^ 2) + 96 * G ^ 2 * B`, so the margin on the
      complex tangencies of the levels is at least `γ ^ 4 / (C' * B)`
      for an absolute `C'`.
    - *When it is a power of `γ`.* `B` is a power of `1 / γ` once
      `1 + log (u_m / u_c)` and `γ ^ 2 / A_J` are. The first holds with
      `u_c` a power of `γ` (*The ends* in the item of `M`). For the
      second, `A_J ≥ u_c * exp (-ε * τ_B) / 128`, and `ε * τ_B` is an
      absolute constant once `μ` and `γ_e` are fixed absolute constants
      (*When it is an absolute constant* of #12992). These are choices
      of #12568, which also fixes `u₀`, `u₂` and `u_M`; `u₀` and `u_M`
      enter only `a₁`.
  - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33 and
    4.34: the leaves of the model handle, whose margins Proposition 4.30
    reads off their shapes. The dilation of the profile, its label, the
    constant height of its ramp leaves and the overlaps at its end
    leaves are this design's.
  - *Building issues*, in order, each with its blockers; each repeats
    the credit of *Sources* above.
    - `gradualRampFamily`, `gradualRampFamily_def`, its smoothness on
      `Ioi 0 ×ˢ Ioi 0`, `gradualRampFamily_eq_gradualFamily` on
      `Ici u_c`, `gradualRampFamily_eq_rampFamily` on
      `Ioc 0 (u_c * exp (-ε * τ_H))` with `A_J`, `64 * A_J < u_c * exp (-ε * τ_H)`,
      and the conjuncts of `exists_gradualRampFamily_margin` that need
      no derivative in `u`: `pos`, `deriv_nonneg`, the margin, the
      slopes, `ρ * |ρ''|`, the cylinders, step 3 and the standard leaves
      (`Surround/GradualRampFamily/Basic.lean`), about 300 lines,
      blocked by the two building issues of the previous item (#12795),
      by the second building issue of #12673 (`gradualFamily`, with
      `gradualFamily_self_zero`), by the first building issue of the
      upper stretch (#12800, `rampFamily_mul_sqrt_mul`), by the step 3
      building issue of #12992 (`sqrt_mul_flatteningProfile_lt`) and by
      the building issue of `IsShapeLevelMarginAt.shapeGraphOverR_rescale`.
    - `exists_isMarginLeafFamily_rampFamily_of_pos`
      (`Surround/RampFamily.lean`), about 250 lines, blocked by the two
      building issues of the upper stretch (#12800) and by the building
      issue of `IsMarginLeafFamily` (#12587).
    - The speed and the second derivatives in `u` of `J` on the bottom,
      `τ u ∈ Ico 0 (τ₁ + 1 / 4)`, from `exists_raisedProfile_motion`, in
      a new file `Surround/GradualRampFamily/Motion.lean`, about 300
      lines, blocked by the first, by the first building issue of
      #12673 (the second derivatives of a dilated family) and by the
      building issue of `exists_raisedProfile_motion` (#12824).
    - The same on `τ u ∈ Ioc (τ₁ - 1 / 2) τ_B`, from
      `exists_flatteningProfile_motion` (same file), about 300 lines,
      blocked by the third and by the building issue of
      `exists_flatteningProfile_motion` (#12992).
    - `exists_gradualRampFamily_margin`
      (`Surround/GradualRampFamily/Margin.lean`), by *Where each clause
      comes from* above, about 250 lines, blocked by the first four, by
      the third building issue of #12673 (`exists_gradualFamily_margin`)
      and by the building issue of `IsMarginLeafFamily` (#12587).

  *The join `M`–`S` (#12797).* The leaves of the chain between the
  leaf `u_m` of `M` and the first leaf of its `S`. Write
  `ℓ̂₀ = sqrtBendLabel α γ ℓ 0`, as in the item of `M`.
  - *The labels across the join.* The `S` of the chain is
    `bendSqrtFamily δ₀' α γ ℓ`, with the `α`, `γ` and `ℓ` of the profile
    and `0 < δ₀' < δ₀` (approving review of #12740). It meets the
    hypotheses of `exists_bendSqrtFamily_margin` as `δ₀` does, since
    the one besides `0 < δ₀` that involves it bounds it from above.
    The standard label of its leaf `w` is `sqrtBendLabel α γ ℓ w ^ 2`,
    which does not involve `δ₀'` and increases with `w` from `ℓ̂₀ ^ 2`
    at `w = 0`.
    - *The choice.* The chain uses `S` from a parameter `w₁ > 0` on,
      with `ℓ̂₁ = sqrtBendLabel α γ ℓ w₁ < 1`. The join has the labels
      `u ∈ Icc u_m (ℓ̂₁ ^ 2)`, and `S` the labels from `ℓ̂₁ ^ 2` to `u₃`.
      Starting at `w₁ > 0` is what lets the chain be smooth where the
      join meets `S`: on the labels from `ℓ̂₀ ^ 2` to `ℓ̂₁ ^ 2` the join
      passes from its dilation to the motion of `S` and ends on an
      interval of labels where it is `S` (*The leaves of the join*
      below). `S` has no leaves `w < 0` to overlap with instead, since
      `IsShapeLevelMarginAt.shapeGraphOverR_mul_sub` asks `q ≤ 1`. With
      `ℓ̂₁ < 1` the labels of `S` still contain `1` and `u₃`.
    - *How the labels meet.* Every leaf of the chain has one label, its
      standard label `u`: its standard part is the level `-u` of
      `64 * t - s`, as for `N` and `M`. For `M` and the join the label
      is the parameter of the family (for `M` by *The parameters* of
      the profile). For `S` the parameter is `w` and not the label: the
      leaf of label `u ∈ Icc (ℓ̂₁ ^ 2) u₃` of the chain is the leaf `w`
      of `S` with `sqrtBendLabel α γ ℓ w ^ 2 = u`, the label change of
      #12551. At its ends the join meets the leaf `u_m` of `M` and the
      leaf `w = w₁` of `S`.
    - *The bounds on `u_m`.* The chain takes `0 < u_c < u_m < ℓ̂₀ ^ 2`
      and `2 * δ₀ * log (u_m / u_c) ≤ 1`, its conditions on `u_m`,
      stated here once. The upper bound is strict:
      `deriv_label_neg` holds on the standard parts too, so no two
      leaves of the chain share a standard label, and the leaf `u_m` of
      `M`, with its gradual lead-in, is not the leaf `0` of `S`, with the
      turn of `bendLeaf` at the scale of `δ₀'`. It gives `u_m < 1`: the leaf `1` lies inside the
      standard labels of `S`, which by *The leaf `1` and the clauses at
      the level `-1`* in the item of `S` needs `ℓ * (1 - η) < 1` (and
      gives `ℓ ∈ Ioo 1 (1 / (1 - η))`), and `ℓ * (1 - η)` is the value
      `ℓ̂₀` of `ℓ̂` at `0`. So `u_m < ℓ̂₀ ^ 2 < 1`, and the step-3 points
      of the profile and of `M`, which ask `u ≤ 2`, cover the labels of
      `M`.
      `exists_gradualFamily_margin` keeps the weak hypothesis
      `u_m ≤ ℓ̂₀ ^ 2`: `M` and its bounds hold up to `ℓ̂₀ ^ 2`, as
      `λ ≤ 1`, and the chain applies it with `u_m < ℓ̂₀ ^ 2`.
  - *The leaves of the join (#12798).* Each leaf is the smoothed minimum
    of two leaves, dilated as the leaves of `M` are: the gradual lead-in
    of the profile, shifted to smaller `y`, and a leaf of the kind of `S`
    whose cylinder is lowered and whose turn and Struwe piece shrink from
    the scale of `δ₀` to that of `δ₀'`. On its last labels the dilation
    hands over to the motion of `S` itself, so that the join ends on an
    interval of labels where it is `S`. Write
    `ℓ̂₁ = sqrtBendLabel α γ ℓ w₁` (*The choice* above), `a = log (ℓ̂₁ / ℓ̂₀)`,
    `u_e = ℓ̂₀ ^ 2 * exp (-a * κ)`, `u_s = ℓ̂₀ ^ 2 * exp (a * (1 - κ))`,
    so that `u_e ≤ ℓ̂₀ ^ 2 < u_s < ℓ̂₁ ^ 2`, `Δ = u_e - u_m`,
    `t u = (u - u_m) / Δ` and `v u = log (u / u_c)` as for `M`; `δ`,
    `y_h`, `y_x`, `L = gradualLead δ y_h y_x` and the ramp `F` (with its
    constant `κ`) as in the item of the profile, all from `δ₀`; `x₁`,
    `κ₀` and `d = D / 2` as in #12494; `q w = exp (-α * γ ^ 2 * w)` as
    there; and `μ = log (δ₀ / δ₀')`.
    - *Why this shape.* Three facts fix it. First, the parts of the leaf
      `0` of `bendSqrtFamily δ₀` from its line on (the line
      `y = ℓ + d * σ`, the join of #12495 and `ℓ̂₀ * Θ (y / ℓ̂₀)`) do not
      involve `δ₀`, so that part is the same in `M`, in the join (the
      lowering fades out before the line, *The formula*) and in
      `S`, and only the dilation by `√(λ u)` moves it, which keeps its
      standard part a standard leaf of label `u`. Second, shrinking the
      scale `δ` of the Struwe piece moves it to smaller `R`, against the
      motion of the chain: with `R - ℓ = δ * G (σ / δ)` on it, where
      `G x = d * K + ∫ z in K..x, 1 / √(log z)`, one has
      `G x - x * G' x = d * K / 2 + ∫ z in K..x, 1 / (2 * log z ^ (3 / 2))`,
      at least `d * K / 2`, by parts and `√(log K) = 2 / d`. So the
      scale shrinks slowly against the dilation, which moves the steep
      parts to larger `R` at a speed of order one. Third, the lead-in
      has slope at most `2 / 3` only below the radius `4 * δ / 3`, so it
      may meet the other leaf only there. A leaf of `S` at the scale of
      `δ₀'` turns near `y = ℓ`, where the lead-in is far below it, so
      the lead-in is first shifted to the left of `ℓ`, while the other
      leaf still has the scale of `δ₀` and its cylinder is only lowered;
      the scale shrinks after that, when the lead-in lies above the
      other leaf on all of `Ici ℓ`.
    - *The schedules*, smooth in `u`. The dilation factor `λ u`, with
      `log λ = x - a * F (x / a + κ)` for `x = log (u / ℓ̂₀ ^ 2)`: it is
      `u / ℓ̂₀ ^ 2` on `Iic u_e`, as for `M`, and `1` on `Ici u_s`, and
      `d (log λ) / d (log u) = 1 - F' (x / a + κ) ∈ Icc 0 1`. The
      parameter of `S`, `ϖ u = ϖ₀ (u / λ u)`, where `ϖ₀` is the inverse
      of `w ↦ sqrtBendLabel α γ ℓ w ^ 2` on `Ioi (-u₂)`, where
      `sqrtBendLabel` is positive (`Function.invFunOn`, smooth by the
      library's `ContDiffAt.invFunOn_of_injOn` as the derivative is
      positive, with `ϖ'` from `HasDerivAt.of_local_left_inverse`;
      stated once, with its API, beside `sqrtBendLabel_def`):
      `u / λ u = ℓ̂₀ ^ 2 * exp (a * F (x / a + κ))`
      increases from `ℓ̂₀ ^ 2`, so `ϖ = 0` on `Iic u_e`, `ϖ' ≥ 0`, and
      `λ u * sqrtBendLabel α γ ℓ (ϖ u) ^ 2 = u` at every label. The
      other schedules are fixed by the labels
      `u₁ = u_m + 5 * Δ / 8`, `u₂ = u₁ + Δ₁` and
      `u₄ = u_m + 13 * Δ / 16`, with `u₄ + 3 * Δ / 16 = u_e`.
      1. The shift `s u = s₁ * F' ((u - u₁) / Δ₁)` with
         `s₁ = y_x - ℓ + 2 * δ * log (4 / γ)` and
         `Δ₁ = 250 * s₁ * u_m`. As `s' ≤ 2 * s₁ / Δ₁` and
         `u ≤ 81 * u_m / 80`, `u * s' ≤ 1 / 120`, as (E1) asks. It is over by
         `u_m + 3 * Δ / 4`: `s₁ ≤ 3 * d * K * δ` and `δ ≤ 1.04 * δ₀`
         give `Δ₁ ≤ 780 * d * K * δ₀ * u_m`, and the hypothesis
         `10 ^ 10 * ℓ ^ 2 * (1 + d) ^ 2 * K ^ 2 * δ₀ ≤ γ ^ (2 * N)` of
         *The hypotheses* gives `(1 + d) * K * δ₀ ≤ 10 ^ (-5) * γ ^ N`
         (as `ℓ ≥ 1` and `δ₀ ≤ 1`), so with `γ ^ N * u_m ≤ Δ`,
         `Δ₁ ≤ Δ / 100`. The label `u_t` of `t_c` is the least with
         `s u_t = s₀`. The shift acts on the upper part of the lead-in
         only: the lead-in of the join is `L (v u) (y + s u * χ y)` with
         `χ y = F' ((y - y_h + 2 * C_χ * s₁) / (C_χ * s₁))` and
         `C_χ = 4000 * ℓ`, so `χ = 1` on `Ici (y_h - C_χ * s₁)`, `χ = 0`
         on `Iic (y_h - 2 * C_χ * s₁)`, `0 ≤ s * χ' ≤ 2 / C_χ`, and
         `|s * χ''| ≤ C_F / (C_χ ^ 2 * s₁)` with `C_F` the bound on
         `|F'''|`. A rigid shift would not do: it is fast, with
         `u ^ 2 * |s''|` of order `1 / s₁`, and on the lower stretch of the
         lead-in, where `p_y` and `u * h_𝓛` are of order one, the term
         `L' * s''` of `∂²𝓛/∂u²` would ask the `B` of (E1) to be of order
         `1 / s₁`, which is not a power of `1 / γ`. Where `χ ≠ 0`,
         `g ≤ 2 * C_χ * s₁ + 2 * δ ≤ (2 * C_χ + 1) * s₁`, so `p_y ≥ 1 / g`
         is large enough (E1). As `y_h - 2 * C_χ * s₁ ≥ 17 / 20` and
         `y_h - C_χ * s₁ ≤ ℓ` (`y_h = y_x - 4 * δ` and `y_x - ℓ ≤ s₁`),
         `χ = 1` on `Ici ℓ` and `χ = 0` below `17 / 20`. During the
         shift the crossing falls by at most `280 * ℓ * s₁` from
         `y_h` (a `log u`-length of at most `253 * s₁` at a speed of at
         most `ℓ + 1 / 9`), so it lies where `χ = 1`. Wherever `χ = 1`
         the lead-in term is `L (v u) (y + s u)`, as the items below
         write it: on `Ici ℓ`, at every crossing up to `u₂`, and in
         *One crossing from `s₀` on*. From `u₂` on, `s = s₁` and the
         lead-in is the fixed `L (v u) (y + s₁ * χ y)`, whose log-slope
         is that of `L` at `y + s₁ * χ y` times `1 + s₁ * χ' ∈ Icc 1 (1 + 2 / C_χ)`;
         the crossing reads it at `X = Y + s₁ * χ Y` (in the law of
         *The lowering that places the crossing*, `S (Y) = x₁ * δ₀` once
         `Y < ℓ`, so the law does not change), and
         *The speeds at the crossing* and its bounds hold for it with
         `p_y` replaced by that log-slope.
      2. The crossing `X u = X_S (m (s u)) - η u` of
         *The lowering that places the crossing*, with `η u_t = 0` and
         `u * η' = (c₁ * F' ((u - u_t) / Δ₂) + (c₂ - c₁) * F' ((u - u₂) / Δ₃)) * (1 - F' ((u - u₄) / Δ₅))`,
         where `c₁ = ℓ`, `Δ₂ = δ * u_m / (100 * (c₁ + 1))`,
         `Δ₃ = Δ / 32` and `Δ₅ = u_m / (16 * c₂)`. So `η` vanishes up
         to `u_t` with all its derivatives and is nondecreasing; and as
         `u * s' ≤ 1 / 120`, `s` runs from `s₀` to `s₀ + δ / 200` over a
         `log u`-length of at least `δ / 3`, over which `η` grows by at
         least `ℓ * (δ / 3 - δ / 100) ≥ δ / 25`. The constant `c₂` is
         the one with `X u₄ = 1 / 8`. It exists and is unique: from
         `u₂` on, `m (s) = s₀ + δ / 100` is constant, so `X u₄` is
         `X_S (s₀ + δ / 100)` minus a quantity that is continuous and
         strictly increasing in `c₂` and unbounded; at `c₂ = c₁` the
         crossing falls by at most `2 * ℓ / 80` from about `ℓ`, as the
         labels up to `u₄` have a `log u`-length below `1 / 80`, so
         `X u₄ > 1 / 8`. From `X ≤ y_x + δ / 4 ≤ 1.01 * ℓ` at `u₂` and
         the `log u`-length of at least `Δ / (7 * u_m)` of
         `Icc (u₂ + Δ₃) u₄`, `c₂ ≤ 8 * ℓ * u_m / Δ ≤ 8 * ℓ / γ ^ N`;
         and `c₂ ≥ 39 * ℓ`, as `X` falls by at least `ℓ / 2` over a
         `log u`-length of at most `Δ / u_m ≤ 1 / 80`, at the speed
         `c ≤ c₂ + 7 * u * s'`. With
         *The speed to choose*, the speed `c = -u * X'` is at least
         `c₁ ≥ X / 2` on `Icc (u_t + Δ₂) u₄`, at least `1` there, as
         `c₁ = ℓ ≥ 1` and `X ≤ 1.01 * ℓ`, and at least `c₂` from
         `u₂ + Δ₃` to `u₄`. On the switch-off `Icc u₄ (u₄ + Δ₅)`,
         `X` falls by at most `c₂ * Δ₅ / u_m = 1 / 16`, so `η` stops
         before `X` reaches `1 / 16`.
      3. The lowering of the cylinder `φ` is given by the law of
         *The lowering that places the crossing* up to `u₄`, so `φ = 0`
         up to `u_t`, and by *The end of the lowering* from `u₄` on. It
         is not explicit in `u` alone before `u₄`, as it involves
         `L (v u) (X u)`, but it is smooth, as `X`, `v` and `L` are.
         From `u_e` on,
         `φ = μ - φ₂ + (1 / u_m) * ∫ z in u_e..u, (1 - F' (x z / a + κ))`
         with `φ₂ = (1 / u_m) * ∫ z in u_e..u_s, (1 - F' (x z / a + κ)) ≤ (u_s - u_e) / u_m`,
         so that `φ = μ` on `Ici u_s`.
         While the crossing is on the cylinder of `Σ` and `φ₃ = 0`,
         `S (Y) = x₁ * δ₀`, so `φ = log (x₁ * δ₀ / L (v u) (X u))` and
         `u * φ' = h_P + c * p_y ≥ 0`, at `(v u, X u)`.
      4. The shrinking of the scale `θ` starts once the shift is over
         and the crossing has reached the label `u₃`, the least with
         `y_h - X u₃ + (2 - κ) * δ = √(2 * c_g * δ)`, that is
         `g = √(2 * c_g * δ)` at the crossing, with `c_g` as in
         *The order the lowering asks of the other schedules*. Then
         `θ = 0` on `Iic u₃` and
         `u * θ' = (2 - G₆) * F' ((u - u₃) / Δ₇) * u * φ'` up to `u₄`,
         where `G₆ = F' ((u - u₆) / Δ₆)`, `u₆` is the least label with
         `X u₆ = 4 / 5`, `Δ₆ = u_m / (20 * c₂)` and
         `Δ₇ = u_m * √δ / (10 * c₂)`; from `u₄` on, `θ` is that of
         *The end of the lowering*. So, past the windows, `δ*` is
         proportional to `L (v u) (X u) ^ 2` down to `X = 4 / 5` and
         to `L (v u) (X u)` after, and `θ` is nondecreasing. The windows
         are short against the motion of the crossing: over `Δ₆`, `X`
         falls by at most `1 / 20`, so `θ` follows `φ` before `X`
         reaches `3 / 4`, where the lead-in is still hyperbolic and the
         label term, which enters below `7 / 10`, is absent; over `Δ₇`,
         `g` grows by at most `√δ / 9`.
         `u₂ < u₃`: up to `u₂` the crossing falls by at most
         `850 * ℓ * d * K * δ` from the exponential stretch (step 1 of
         *The order the lowering asks of the other schedules*), so
         there `g ≤ 3 * δ + 850 * ℓ * d * K * δ < √(c_g * δ)` by the
         hypothesis on `K ^ 2 * δ₀`. And `Y ≤ ℓ` from `u₃` on, as
         `X ≤ y_h + 2 * δ < y_x + 2 * δ * log (4 / γ) = ℓ + s₁`. The
         start `g = √(2 * c_g * δ)` lies in the range that the covering
         asks: the covering with `θ = 0` holds up to
         `g = √(8 * c_g * δ)`, and a start at a larger `L` would leave
         `ρ_* = δ* / (x₁ * λ_c)` too small near the axis. With
         `L * g = c_g * δ ^ 2` and `x₁ * λ_c = L` on the cylinder,
         `ρ_*` would be `2 / g` on the hyperbolic stretch if `θ`
         started at once; as `θ' ≤ 2 * φ'` and the window `Δ₇` moves
         `g` by at most `√δ / 9`, `ρ_* ∈ Icc (2 / g) (3 / g)` there,
         down to `u₆`. At `X = 4 / 5`,
         `g ∈ Icc (1 / 10) (1 / 5 + γ + 2 * δ)` by
         `y_h ∈ Icc (9 / 10) (1 + γ)`. Over the window `Δ₆`, `ρ_*`
         does not increase (`θ' ≥ φ'`) and keeps at least `2 / 3` of
         its value, as `φ` grows by `log` of the ratio of the values of
         `g`, which is at most `3 / 2`. So from `X = 3 / 4` on, `ρ_*`
         is a constant in about `Icc 5 30`, as `θ' = φ'` there.
         *The leaves move inwards* checks these values against the
         covering bounds.
      5. The width `w u = δ * exp (-φ u) / 100`. As
         `δ = x₁ * δ₀ / κ₀`, `w = x₁ * λ_c / (100 * κ₀)` at every label,
         a constant multiple of the cylinder level, and `w = δ / 100` up
         to `u_t`.
      `s`, `φ`, `θ` and `w` are constant for `u ≤ u₁` and on
      `Ici u_s`, where `φ = θ = μ`. Write `λ_c = δ₀ * exp (-φ)`, the cylinder level, and
      `δ₀* = δ₀ * exp (-θ)`, the scale, with `δ* = x₁ * δ₀* / κ₀`; so
      `φ - θ = log (κ₀ * ρ_*)`, which is `0` from `u_e` on and
      nonnegative where `ρ_* ≥ 1 / κ₀`.
    - *The formula.* In a new file `Surround/GradualJoin/Basic.lean`,
      importing `Surround/GradualFamily.lean`:
      `gradualJoinInner α γ ℓ λ_c δ₀* ϖ R = x₁ * (δ₀* - (δ₀* - λ_c) * χ_f ((R - H δ*) / δ*)) * exp (-α * ϖ) + q ϖ * (bendLeaf δ* ℓ d R - x₁ * δ₀*)`,
      the inner family, with `D` written out in `γ`,
      `H δ = ℓ + d * K * δ - δ * struweShape 1 1 0 K` the foot of the
      turn of `bendLeaf δ ℓ d`, and the fade
      `χ_f z = 1 - Real.smoothTransition ((z - z_f) / Z_f)`, with
      `z_f = 1 / 9 + 1 / 5` and an absolute constant `Z_f` fixed in
      *`Σ` on its own*; the leaf
      `Σ = sqrtJoinFamily (gradualJoinInner α γ ℓ λ_c δ₀*) α γ ℓ (ϖ u)`,
      the inner leaf joined to the line and the standard leaf as #12495 joins those of `S`; and
      `gradualJoinFamily δ₀ δ₀' α γ ℓ u_c u_m w₁ u R = √(λ u) * smoothedMin (w u) (L (v u) (y + s u * χ y)) (Σ y)`
      with `y = R / √(λ u)`, every schedule written out, and the `_def`
      lemmas. Write `J` for it. `gradualJoinInner α γ ℓ λ_c δ₀* ϖ` is
      `bendFamily δ₀* α γ ℓ d ϖ - x₁ * (δ₀* - λ_c) * exp (-α * ϖ) * χ_f ((R - H δ*) / δ*)`:
      up to `u_e`, where `ϖ = 0`, it is `bendLeaf δ* ℓ d - β * χ_f z`
      with `z = (R - H δ*) / δ*` and the depth
      `β = x₁ * (δ₀* - λ_c) ∈ Icc 0 (x₁ * δ₀*)`. So the cylinder, the
      turn and the Struwe piece up to `z_f` are lowered by the same
      `β`, the lowering fades out over `Icc z_f (z_f + Z_f)` on the
      Struwe piece, and beyond, the line included, the inner leaf is
      `bendLeaf δ* ℓ d`: its line `y = ℓ + d * σ` does not move with
      the lowering. From `u_e` on, `λ_c = δ₀*` and it
      is `bendFamily δ₀* α γ ℓ d`, so that
      `Σ = bendSqrtFamily δ₀* α γ ℓ (ϖ u)`. The fade is what keeps the
      second derivative in `u` of a fast lowering away from the far
      part of the Struwe piece ((E2) of *The bounds on the leaves of
      the join*). The formula is smooth in
      `(u, R)` on `Ioo 0 (ℓ ^ 2) ×ˢ Ioi 0`, which contains the labels of
      the join and those of `S` up to `1`:
      `bendLeaf δ ℓ d R` is smooth in `(δ, R)` on `Ioi 0 × ℝ`, as
      `H = ℓ + d * K * δ - δ * struweShape 1 1 0 K` is linear in `δ`,
      the turn is `δ * A ((R - H) / δ)` and its join to the line has the
      width `K * δ / 10`; and the schedules, `√λ` and `v` are smooth,
      `ϖ` because `u / λ u < ℓ ^ 2` there.
    - *The hypotheses*, besides those of `exists_gradualFamily_margin`
      and *The bounds on `u_m`* above: `2 * δ₀ * log (1 / u_c) ≤ 1`, so
      that the label `v` of the profile stays in its range up to the
      label `1`; `0 < w₁` and `ℓ̂₁ < 1`; `Δ ≤ u_m / 80`;
      `10 ^ 4 * K * δ₀ * (1 + μ) ≤ Δ`; `u_s - u_e ≤ u_m / 20`, so that
      `φ₂ ≤ 1 / 20`, which holds for `γ` small, as `ℓ̂₁ ^ 2 - u_e` is
      of order `γ ^ 4` and `u_m > u_c`, where #12568 takes `u_c` of
      order `γ ^ 2`; and
      `δ₀' ≤ u_c * δ₀ ^ 2 / 20`, which gives
      `μ - φ₂ ≥ φ_f + 1 / 50` (*The end of the lowering*) and
      `δ₀' < δ₀`; and `struweOverR (z_f + Z_f + 1) ^ 2 ≤ K`, so that the fade of
      *The formula* lies on the Struwe piece and keeps its margin
      (*`Σ` on its own*), which holds for `γ` small as
      `K = exp (16 / D ^ 2)`.
      The last is the bound of *The ends* of the profile, that the
      cylinders of `S` lie below those of the leaf `u_m` of `M`. `K` is
      the `exp (16 / D ^ 2)` of #12495; `K * δ₀` is below every power of
      `γ` as `γ` tends to `0`, by the hypothesis on `δ₀`, so the fourth
      bound leaves room.
      *The lowering that places the crossing* adds two, with a natural
      number `N`: `γ ^ N * u_m ≤ Δ`, so that the speed `c₂` with which
      the crossing runs down the lead-in after the shift, of order
      `u_m * ℓ / Δ`, is at most an absolute constant times
      `ℓ / γ ^ N`, and with it the ratio `r ≤ 1 + 112 * (c₂ + 1 / 60)`;
      and `10 ^ 10 * ℓ ^ 2 * (1 + d) ^ 2 * K ^ 2 * δ₀ ≤ γ ^ (2 * N)`. The
      second covers both uses of item *The order the lowering asks of
      the other schedules*: in its step 1, that the shift ends while
      the crossing is within `√δ` of the exponential stretch, needs
      `ℓ ^ 2 * d ^ 2 * K ^ 2 * δ` below about `10 ^ (-6)` (the
      crossing falls by at most `850 * ℓ * d * K * δ` while `u * η' ≤ ℓ`);
      in its step 2, the bound `u * θ' * K * δ* ≤ 1 / 110` at
      `g ≥ √(8 * c_g * δ)`, with `c ≤ c₂`, needs `c₂ ^ 2 * K ^ 2 * δ`
      below about `2 * 10 ^ (-5)`. The constant `10 ^ 10` leaves a
      factor of about `200` in `c / ℓ` and in `c₂ * γ ^ N / ℓ` for the
      schedules to use. As the design bounds `δ₀` only from above, the
      chain meets it by its choice of `δ₀`, once `N` is fixed.
    - *The end at `u_m`.* For `t ≤ 1 / 2` the schedules are `w = δ / 100`,
      `s = 0`, `φ = θ = 0`, `ϖ = 0` and `λ u = u / ℓ̂₀ ^ 2`, so
      `gradualJoinInner` is `bendLeaf δ ℓ d`,
      `Σ` is `bendSqrtFamily δ₀ α γ ℓ 0`, the smoothed minimum is
      `gradualProfile δ₀ α γ ℓ (v u)`, and `J u = gradualFamily δ₀ α γ ℓ u_c u`
      on `Iic (u_m + Δ / 2)`. The join and `M` are one formula on an
      overlap of labels around `u_m`, past the end leaf on both sides.
    - *The end at `ℓ̂₁ ^ 2`.* From `u₄ + Δ / 16` on, `L (v u) (y + s₁) > Σ y + w`
      for every `y ≥ 0` (below), so the smoothed minimum is `Σ`
      (`smoothedMin_eq_min`) and `J = √λ * Σ (R / √λ)`. On `Ici u_s`,
      `λ = 1`, `φ = θ = μ`, so `λ_c = δ₀* = δ₀'`, and `ϖ u = ϖ₀ u`, so
      `J u = bendSqrtFamily δ₀' α γ ℓ (ϖ₀ u)`: the join is `S` read
      through its labels on `Icc u_s 1`, an interval of labels around
      its end leaf, the leaf `w₁` of `S`, on both sides.
    - *The lead-in above `Σ` from `ℓ` on*, once `s = s₁`. For
      `y + s₁ ≥ y_h`, `L (v u) (y + s₁) = exp (1 / 9) * δ * exp ((y + s₁ - y_x) / (2 * δ))`,
      which is at least `(4 * δ / γ) * exp ((y - ℓ) / (2 * δ))` for
      `y ≥ ℓ`, so at least `4 * δ / γ + (2 / γ) * (y - ℓ)`. And
      `Σ y ≤ x₁ * λ_c + (2 / γ) * (y - ℓ)` there: `Σ` is the cylinder
      `x₁ * λ_c * exp (-α * ϖ)` up to `H - 2 * δ* / 9 > ℓ` and has slope
      at most `2 / γ`, as `S` has: the fade adds at most `1 / 100` to the
      slope, where that of `S` is at most `√(log σ_f)` (*`Σ` on its own*). So `L ≥ Σ + w` on `Ici ℓ`, whatever
      `λ_c`, `δ₀*` and `ϖ`. On `Icc 0 ℓ`, `Σ ≤ x₁ * λ_c`, and `L` is
      increasing, at least `L (v u) 0 = exp (-v u) * r₀ = (u_c / u) * r₀`;
      from `u₄ + Δ / 16` on, `φ - φ_f ≥ 1 / 50` (*The end of the
      lowering*), so `x₁ * λ_c ≤ exp (-1 / 50) * L (v u) 0`, and with
      `w = x₁ * λ_c / (100 * κ₀)` this exceeds `Σ + w` there too.
    - *One crossing from `s₀` on*, while `θ = 0` and `ϖ = 0`, that is
      up to `u₃` (*The schedules*, 4), for every `φ ≥ 0`. Write `z = (y - H) / δ`, so
      that `Σ y = x₁ * λ_c + δ * (A z - κ₀)` for `z ≤ 1`, and
      `σ₉ = struweOverR (1 / 9) ≤ exp (1 / 324)`. On `Iic (1 / 9)`,
      `0 ≤ A' ≤ 1 / 18`: `A = Q` near `Iic 0`, and on `Ioc 0 (1 / 9)`
      `A` is the `smoothedMin` of constant width of `σ` and `Q`, so
      `A'` is a weighted average of `Q' ≤ 1 / 18` and
      `σ' = √(log σ) ≤ √(log σ₉)`. On `Ici (1 / 9)`, `A = σ`, and
      `A' ≥ 1 / 19` by `1 / 9 = struweShape 1 1 0 σ₉ ≤ 2 * σ₉ * √(log σ₉)`.
      Let `s₀ = y_x - H - δ / 3 + 2 * δ * log σ₉`, the shift at which the
      exponential stretch of the lead-in meets `S` at `z = 1 / 9`:
      `L (v u) (H + δ / 9 + s₀) = δ * σ₉`. As
      `y_x = H + δ * struweShape 1 1 0 (exp (1 / 9)) ≥ H + 2 * δ / 3` and
      `H > ℓ`, `0 < s₀ < y_x - ℓ < s₁`. For `s ∈ Icc s₀ s₁`:
      1. On `Iic (H + δ / 9)`, `L (v u) (· + s) - Σ` is monotone. Below
         `H - 2 * δ / 9`, `Σ` is the cylinder and `L` is nondecreasing.
         On `Icc (H - 2 * δ / 9) (H + δ / 9)`, `y + s ≥ y_h`, so `L` has
         log-slope `1 / (2 * δ)` and is at least
         `δ * σ₉ * exp (-1 / 6) ≥ 4 * δ / 5`. So its slope is at least
         `2 / 5`, against `Σ' ≤ 1 / 18`.
      2. On `Ici (H + δ / 9)`, `L (v u) (· + s) ≥ S`, so
         `L (v u) (· + s) - Σ ≥ β * χ_f z ≥ 0`, which is `β` up to
         `z_f`. On the Struwe piece of `S`, where
         `y + s ≥ y_h`, at a point with `L = S = x * δ` the difference
         has slope `x / 2 - √(log x) > 0`, as `x ^ 2 / 4 > log x`; so
         `L ≥ S` passes from `H + δ / 9`, where it holds as `s ≥ s₀`,
         to the whole piece. Where `L ≥ S = x * δ` there, the slope of
         `L - S` is at least `x / 2 - √(log x) ≥ 1 / 9` (its least
         value on `Ici 1`, near `x = 1.53`), so `L - S ≥ δ / 45`
         from `z_f` on, more than `w ≤ δ / 100`. Beyond the piece,
         `L y ≥ S y + δ / 100` (piece 3
         of the profile) and `L (y + s) ≥ L y`.
      So `|L (v u) (· + s) - Σ| < w` holds on one interval at most,
      within `z ≤ z_f`, with `L - Σ` increasing across it, whatever
      the lowering: up to `z_f` the lowering subtracts the same `β`
      from `Σ` and cannot make two crossings out of one, and beyond
      `z_f` the fade only raises `Σ` back towards `S`, still more
      than `w` below `L`. The crossing lies on the turn or the
      cylinder of `Σ` once `β ≥ w`, and on the cylinder once
      `x₁ * λ_c + w ≤ 4 * δ / 5`. Before `s₀`, for `s ∈ Ico 0 s₀` and
      `β ≤ δ / 160`, the crossings lie at
      `z ≥ 1 / 9 - 3 * (β + w) / δ ≥ 1 / 17`: by 1 at the shift `s₀`,
      `S - L (v u) (· + s₀)` vanishes at `z = 1 / 9` and grows at a
      rate at least `1 / 3` to its left. There `A'` is at least
      `1 / 35`, a weighted average of `1 / 18` and
      `√(log σ) ≥ z / (2 * σ)`, so the dilation alone gives
      `u * h_𝓢 ≥ (y * Σ' - Σ) / (2 * Σ) ≥ 1 / (100 * δ)`, as
      `y ≥ ℓ ≥ 1` and `Σ ≤ 4 * δ / 3 + w`.
    - *The lowering that places the crossing.* This gives the
      lowering `φ` of *The schedules* up to `u₄`. While `θ = 0` and
      `ϖ = 0`, `Σ = S - β * χ_f z` with `S = bendLeaf δ ℓ d` and
      `β = x₁ * (δ₀ - λ_c)`, which is `S - β` up to `z_f`, where the
      crossing lies (*One crossing from `s₀` on*), so choosing the lowering is the same as
      choosing where the single crossing sits.
      - *The crossing of `S` with the shifted lead-in.* For
        `s ∈ Icc 0 (s₀ + δ / 100)`, `L (v u) (· + s)` and `S` cross once,
        at a point `Y_S s ≥ H - δ / 9`, with `L' > S'` there: for
        `s ≥ s₀` by *One crossing from `s₀` on* at `β = 0`, as
        `|Y_S'| ≤ 6 / 5` on the turn moves the crossing by at most
        `3 * δ / 250` past `z = 1 / 9`; for `s < s₀`,
        `L (v u) (· + s) ≤ L (v u) (· + s₀) < S` on `Iio (H + δ / 9)`
        by its step 1, and its step 2 holds as it stands on
        `Ici (H + δ / 9)`. The crossing lies on the exponential
        stretch, so `Y_S` does not depend on `v`: it is the inverse of
        `y ↦ y_x - y + 2 * δ * log (S y / (exp (1 / 9) * δ))`, which is
        decreasing on the turn and the Struwe piece, where
        `S' / S < 1 / (2 * δ)` (`A' ≤ 1 / 18` and `x ^ 2 / 4 > log x`),
        and smooth by `ContDiffAt.invFunOn_of_injOn`, as `ϖ₀` is, with
        `Y_S' = -L' / (L' - S')`. Write `X_S = Y_S + id`, the crossing
        read on the lead-in; `X_S' = -S' / (L' - S') ≤ 0`.
      - *The law.* With a smooth nondecreasing `m` equal to `id` on
        `Iic (s₀ + δ / 200)` and to `s₀ + δ / 100` on
        `Ici (s₀ + δ / 100)`, and an explicit `η ≥ 0` that vanishes up
        to `t_c` with all its derivatives, put
        `X u = X_S (m (s u)) - η u`, `Y u = X u - s u` and
        `x₁ * λ_c u = (x₁ * δ₀ - S (Y u) + L (v u) (X u)) * exp (-φ₃ u)`,
        with an explicit `φ₃ ≥ 0` that is `0` until `X ≤ 1 / 8`. So
        `φ = 0` up to `t_c`, which keeps *The end at `u_m`* and the
        crossings before `t_c` as they are. `β ≥ 0` needs
        `L (v u) (X) ≤ S (Y)`: it holds while `m (s) = s`, as `L - S`
        increases across the crossing; for `s` up to `s₀ + δ / 100` it
        needs `η ≥ X_S (m s) - X_S s`, at most `δ / 1200` (`|X_S'| ≤ 1 / 6`
        on the turn); and beyond, `L (v u) (X) ≤ κ₀ * δ ≤ S`, which
        holds once `η ≥ δ / 25`. While `φ₃ = 0`,
        `Σ (Y) = L (v u) (X)` as long as `θ = 0` or `Y ≤ ℓ` (there `S`
        and `Σ` are both cylinders, whatever `θ`), and `Y` is the only
        crossing, by *One crossing from `s₀` on* up to `s = s₁` and by
        *The lead-in above `Σ` from `ℓ` on* after. Where `X ≤ 1 / 8`,
        `L (v u) (X)` is the value `L (v u) 0` of the lead-in near the
        axis, and `φ₃` lowers the cylinder below it; once
        `(1 - exp (-φ₃)) * L (v u) 0 ≥ w`, `J = √λ * Σ` on `Icc 0 ℓ`.
      - *The speeds at the crossing.* Write `c = -u * X'`, the speed of
        the crossing along the lead-in, and take `p_y`, `h_P` and
        `L' = L * p_y` at `(v u, X)`, `Σ'` at `Y`, with `φ₃ = 0`.
        Differentiating `Σ (Y) = L (v u) (X)` in `u` gives
        `u * ∂(x₁ * λ_c)/∂u = -L * h_P - c * L' + Σ' * (c + u * s')`, and
        then, at `y = Y` and up to `u_e`, with the derivatives of
        *The leaves move inwards*,
        `u * h_𝓛 = h_P - 1 / 2 + (Y / 2 - u * s') * p_y` and
        `u * h_𝓢 = h_P - 1 / 2 + c * p_y - (c + u * s' - Y / 2) * Σ' / L`,
        so that
        `u * h_𝓢 - u * h_𝓛 = (c + u * s' - Y / 2) * (L' - Σ') / L`.
        The identity holds for any lowering, with `c` the speed of the
        crossing it produces. Before `t_c`, where `c` is small, it gives
        back the dilation term `Y * Σ' / (2 * L)` that carries `𝓢` there.
      - *Comparable speeds.* `0 ≤ (L' - Σ') / L ≤ p_y`, and
        `u * h_𝓛 ≥ (h_P + X * p_y) / 14` by (E1). So `c ≥ X / 2` gives
        `h_𝓛 ≤ h_𝓢 ≤ (1 + 14 * (c + u * s') / X) * h_𝓛`, that is
        `r ≤ 1 + 112 * (c + 1 / 60)` where `p_y ≠ 0`, as `X ≥ 1 / 8`
        there; where `p_y = 0` the crossing is on the cylinder, `Σ' = 0`
        and `r = 1`. And `h_𝓢 > 0`: `h_P - 1 / 2 ≥ -5 * X * p_y / 14`,
        as `k_M ≥ (h_P + X * p_y) / 7` and `h_P ≥ 0`; on the turn, where
        `L ≥ 4 * δ / 5` (step 1 of *One crossing from `s₀` on*) and so
        `Σ' / L ≤ 5 * p_y / 36`, this gives
        `u * h_𝓢 ≥ (31 * c / 36 - 5 * X / 14 - u * s' / 7) * p_y > 0` for
        `c ≥ X / 2`, as `X ≥ 1` there; on the cylinder
        `u * h_𝓢 = h_P - 1 / 2 + c * p_y`, positive for the same `c`, and
        `1 / 2` near the axis, where `h_P = 1`.
      - *The speed to choose.* `c = u * η' - u * s' * X_S' (m s) * m' s`,
        and the second term is at most `7 * u * s'`: `0 ≤ m' ≤ 1`, and
        on the Struwe piece `-X_S' = √(log x) / (x / 2 - √(log x))` at
        `S = x * δ`, which is at most `7`. With
        `u * η' = c₁ * F' ((u - u_t) / Δ₂)`, `u_t` the label of `t_c` and
        `c₁ ≥ ℓ` an absolute constant times a power of `1 / γ`, `c` is
        that too, and `c ≥ X / 2` once `F' = 1`. On the switch-on
        `Icc u_t (u_t + Δ₂)` with `Δ₂ = δ * u_m / (100 * (c₁ + 1))` the
        crossing moves by at most `δ / 50` along the lead-in, and so
        stays where the dilation carries `𝓢`, as before `t_c`. After
        it, `η ≥ δ / 25` by the time `s = s₀ + δ / 200`, as `u * s' ≤ 1 / 60`.
        To bring `X` from `y_x + δ / 4` to `1 / 8` before `t = 1`,
        the speed must rise after the shift to a `c₂` of order
        `u_m * ℓ / Δ`, so `r` is a power of `1 / γ` under the
        hypothesis `γ ^ N * u_m ≤ Δ` of *The hypotheses*. *The schedules*
        fix `c₁ = ℓ`, `c₂`, the shift and the start of `θ`;
        *The end of the lowering* fixes `φ₃` and the rest of `φ` and `θ`.
      - *The order the lowering asks of the other schedules.* Below
        `y_h - δ` the lead-in is hyperbolic: its log-slope is `1 / g`
        with `g = y_h - y + (2 - κ) * δ`, so `L * g = c_g * δ ^ 2` with
        `c_g = (3 - κ) * exp (-17 / 9 - I₁) ∈ Icc (1 / 6) (1 / 3)`, where
        `I₁ ∈ Icc (1 / 3) (1 / 2)` is the integral of `1 / g` over
        `Icc (y_h - δ) y_h`, and
        `L' = L ^ 2 / (c_g * δ ^ 2)`. With the crossing on the cylinder
        and `φ₃ = 0`, the lowering moves the cylinder in by
        `u * ∂(x₁ * λ_c)/∂u = -L * h_P - c * L'`, while the dilation moves
        the lower turn of `Σ`, below the radius
        `x₁ * λ_c + δ* * (exp (1 / 100) - κ₀)`, out by at most half that
        radius. As `h_P - 1 / 2 ≥ -5 * X * p_y / 14`, the lowering
        covers it where `(c - 5 * X / 14) * L' ≥ δ* / 80`. With `θ = 0`
        and `c - 5 * X / 14 ≥ X / 7`, on the hyperbolic stretch, where
        `X ≥ 7 / 10`, this holds while `L ^ 2 ≥ c_g * δ ^ 3 / 8`, that is
        while `g ≤ √(8 * c_g * δ)`, a distance of order `√δ` below the
        exponential stretch.
        So:
        1. The shift must end, and `Y ≤ ℓ` hold, before `g` reaches
           `√(8 * c_g * δ)` at `X`, so that `θ` may start (`Σ ≤ S` fails
           once `θ > 0`, and only *The lead-in above `Σ` from `ℓ` on*
           keeps the crossing single then). With `u * s' ≤ 1 / 60` the
           shift from `s₀` to `s₁` takes a `log u`-length of at least
           `60 * (s₁ - s₀)`, and on it `c ≥ X / 2 ≥ 1 / 3`, so `X` falls by at
           least `20 * (s₁ - s₀)`, of order `d * K * δ`. So the shift
           runs at a speed of the order of the largest, over labels of
           length `Δ₁ = 250 * s₁ * u_m` (which gives `u * s' ≤ 1 / 120`,
           and a fall of `X` of at most `850 * ℓ * d * K * δ`), with
           `c₁` an absolute constant times `ℓ`, and the join needs
           `ℓ ^ 2 * d ^ 2 * K ^ 2 * δ₀` below an absolute constant of
           order `10 ^ (-6)`, which the hypothesis on `K ^ 2 * δ₀` of
           *The hypotheses* gives.
        2. From there on `θ` keeps `δ* ≤ 80 * (c - 5 * X / 14) * L'`.
           Taking `δ*` proportional to `L ^ 2 / δ ^ 2`, its log-rate is
           `u * θ' = 2 * c * p_y ≤ 2 * c / g`, and the bound
           `u * θ' * K * δ* ≤ 1 / 110` of the shrinking holds, as
           `g ≥ √(8 * c_g * δ)` there, by the same hypothesis on
           `K ^ 2 * δ₀`, as `c ≤ c₂`. On the hyperbolic stretch
           `L ≥ 3 * c_g * δ ^ 2`, so `θ` stays below `φ`, as
           `δ* ≥ x₁ * λ_c / κ₀` asks. Below `3 / 5`, `h_P = 1`, and the
           lowering covers the push once `δ* ≤ 40 * x₁ * λ_c`, so there
           `θ` follows `φ` up to a constant. On `Icc (3 / 5) (7 / 10)`,
           where the label term enters `p_y`, `h_P = 1 - F' (10 * X - 6)`
           may fall to `0`, but `p_y ≥ ω = 1 / g ≥ 2 / 3`, as
           `g ≤ y_h - 3 / 5 + 2 * δ ≤ 3 / 2` there. So with `c ≥ 1` on
           that stretch, `h_P - 1 / 2 + c * p_y ≥ 1 / 6`, and the lowering
           moves the cylinder in at the log-rate
           `L * (h_P + c * p_y) ≥ L / 2 + L / 6`, against a push of at
           most `(L + δ* * (exp (1 / 100) - κ₀)) / 2 ≤ L / 2 + δ* / 84`,
           as `exp (1 / 100) - κ₀ ≤ 1 / 42`. It covers it once
           `δ* ≤ 14 * x₁ * λ_c`, which leaves room over
           `δ* ≥ x₁ * λ_c / κ₀`, so `θ` follows `φ` there too. For a
           larger `c` the same count covers it once
           `δ* ≤ 84 * (2 * c / 3 - 1 / 2) * x₁ * λ_c`. The
           schedules must keep `c ≥ 1` from `X = 7 / 10` down to
           `X = 3 / 5`; `c₂ ≥ 39 * ℓ` (*The schedules*, 2) allows it.
        3. After the shift, `c` may rise from `c₁` to the `c₂` of order
           `u_m * ℓ / Δ` that brings `X` to `1 / 8`; then the lowering
           ends as *The end of the lowering* below says.
      - *The end of the lowering.* Let `u₄` be the first label with
        `X ≤ 1 / 8`, and let `η` stop before `X` reaches `1 / 16`.
        For `X ≤ 1 / 8` the lead-in is its cylinder,
        `L (v u) (X) = exp (-v u) * r₀ = (u_c / u) * r₀`, and `Y < ℓ`, so
        `S (Y) = x₁ * δ₀` and the law reads
        `x₁ * λ_c = (u_c / u) * r₀ * exp (-φ₃)`, that is
        `φ = φ_f + φ₃` with `φ_f u = log (x₁ * δ₀ * u / (u_c * r₀))` and
        `u * φ_f' = 1`: explicit in `u`. As `δ = x₁ * δ₀ / κ₀`, the
        width is `w = x₁ * λ_c / (100 * κ₀)`, so the cylinder of `Σ`
        lies `w` below that of the lead-in as soon as
        `φ - φ_f ≥ log (1 + 1 / (100 * κ₀))`, which `1 / 50` exceeds.
        From then on `J = √λ * Σ` on `Icc 0 ℓ` (and beyond `ℓ` by
        *The lead-in above `Σ` from `ℓ` on*), and the lowering is
        free of the crossing. It has room: `r₀ ≥ δ ^ 2 / 6` and
        `δ₀' ≤ u_c * δ₀ ^ 2 / 20` give
        `μ - φ_f u ≥ log (20 * x₁ / (6 * κ₀ ^ 2 * u)) ≥ 6 / 5` for
        `u ≤ 1`, so `μ - φ₂ ≥ φ_f + 1 / 50` with room, as
        `φ₂ ≤ 1 / 20`. In three windows of length `Δ / 16`, which
        need `u₄ ≤ u_m + 13 * Δ / 16`:
        1. `φ₃ = F' ((u - u₄) * 16 / Δ) / 50`. Where the two are within
           `w`, the lead-in is at most `1.02` times its cylinder, so
           `y + s ≤ 3 / 5`, `h_P = 1` and `p_y ≤ 5` there; so
           `u * h_𝓛 = 1 / 2 + (y / 2 - u * s') * p_y ∈ Icc (1 / 2) 2`,
           and the cylinder of `Σ` has `u * h_𝓢 = 1 / 2 + u * φ₃'`, with
           `u * φ₃' ≤ 2 * 16 * u / (50 * Δ) ≤ 2 * u_m / (3 * Δ)`. So the
           ratio of the two speeds is at most
           `4 + 4 * u_m / (3 * Δ)`, a power of `1 / γ` by
           `γ ^ N * u_m ≤ Δ`.
        2. `φ = (1 - G₂) * (φ_f + 1 / 50) + G₂ * φ_T` with
           `G₂ = F' ((u - u₄) * 16 / Δ - 1)` and the target
           `φ_T u = μ - (1 / u_m) * ∫ z in u..u_s, (1 - F' (x z / a + κ))`,
           which is `μ - φ₂` at `u_e`, `μ` on `Ici u_s`, and has
           `u * φ_T' = u / u_m ≥ 1` on `Iic u_e`. The target must keep
           rising: a lowering that stops before `u_e`, while the dilation
           still runs, would move the cylinder of `Σ`, and so `J`,
           outwards. On `Icc (u₄ + Δ / 16) u_e`,
           `φ_T - φ_f - 1 / 50 ≥ 6 / 5 - 1 / 20 - Δ / u_m - 1 / 50 > 0`. So
           `φ` keeps `φ - φ_f ≥ 1 / 50`, `u * φ' ≥ 1` (both `φ_f` and
           `φ_T` have `u * φ' ≥ 1`, and `G₂' ≥ 0`), and
           `u * φ' ≤ 2 + 33 * μ * u_m / Δ`.
        3. `θ` catches up: `θ = φ - k * (1 - G₃)` from `u₄` on, with
           `k = φ u₄ - θ u₄ ∈ Icc 0 (log (40 * κ₀))` (step 2 above) and
           `G₃ = F' ((u - u₄) * 16 / Δ - 2)`. So `0 ≤ φ - θ ≤ k`, which
           keeps the covering `δ* ≤ 40 * x₁ * λ_c` near the axis, and
           `u * θ' ≤ 2 + 33 * μ * u_m / Δ + 33 * k * u_m / Δ`; as
           `K * δ* ≤ K * δ` and `10 ^ 4 * K * δ₀ * (1 + μ) ≤ Δ`, the
           shrinking bound `u * θ' * K * δ* ≤ 1 / 110` holds, as
           `μ ≥ 1`.
        From `u₄ + 3 * Δ / 16 = u_e` on, `φ = θ = φ_T`, which is
        `μ - φ₂` at `u_e`, and on `Icc u_e u_s` both grow by `φ₂` at
        the rate `(1 - F' (x / a + κ)) / u_m` of *The schedules*, which
        covers the dilation there; `φ - φ_f ≥ 6 / 5 - 1 / 20` keeps
        `J = √λ * Σ` up to the label `1`. The bound
        `u₄ = u_m + 13 * Δ / 16` of *The schedules* asks the crossing
        to run from about `ℓ` to `1 / 8` after the shift, which is over
        by `u_m + 5 * Δ / 8 + Δ / 100`: so `c₂ ≤ 8 * ℓ * u_m / Δ`
        (*The schedules*, 2), within the room of *The hypotheses*.
    - *The leaves move inwards.* `J = smoothedMin W 𝓛 𝓢` with
      `W = √λ * w`, `𝓛 = √λ * L (v u) (y + s * χ y)` and `𝓢 = √λ * Σ y`, by
      `smoothedMax_eq_mul_smoothedMax_one`. By
      `hasDerivAt_smoothedMin_weighted`, `∂J/∂u` is a weighted average
      of `∂𝓛/∂u` and `∂𝓢/∂u`, with the weight of each zero where it
      exceeds the other by `W`, plus `W'` times the derivative in the
      width, which lies in `Icc (-3 / 2) 0` and vanishes where the two
      differ by `W` or more (by `monotoneOn_smoothedMax_width`, and
      `smoothedMin_add_add_right` with the homogeneity in the width).
      So it is enough that `𝓛` and `𝓢` move inwards wherever they are
      within `W` of the minimum, and that the width term does not move
      `J` outwards where it is not zero.
      - `𝓛` moves inwards everywhere. With `y' = y + s * χ y` and `p_y`
        the log-slope of `L` at `y'`, `u * (-∂(log 𝓛)/∂u)` is
        `k_M - (s * χ / 2 + u * s' * χ - s * χ' * y / 2) * p_y` up to
        `u_e`, up to a term of order `s ^ 2 * χ'`, and `s * χ' ≥ 0` only
        helps; here
        `k_M = h_P + (y' * p_y - 1) / 2`
        is the `k` of *Where each clause comes from* in the item of `M`.
        There `k_M ≥ y' * p_y / 7`, and `p_y = 0` for `y' ≤ 1 / 8`. So
        `s / 2 + u * s' < 1 / 56` is enough, and it holds:
        `u * s' ≤ 1 / 120` (*The schedules*, 1) and
        `s ≤ s₁ ≤ 3 * d * K * δ`, as
        `y_x ≤ ℓ + 2 * d * K * δ`. Past `u_e`, where `J = √λ * Σ`, `𝓛`
        is not used.
      - `𝓢` moves inwards wherever it is within `W` of the minimum
        from `u₂` on, when the shift is over. Then the two leaves are
        within `W` of each other only on `Ico 0 ℓ`, where `Σ` is its
        cylinder (*The lead-in above `Σ` from `ℓ` on*), and the
        crossing is on the lead-in's lower stretch, with
        `x₁ * λ_c = L (v u) (X)` up to `u₄` and `c ≥ 1` (*The
        schedules*, 2 and 3). Write
        `ρ = Σ y`. Its `u`-derivative over `√λ` is the sum of the
        dilation `(λ' / λ) * (ρ - y * ρ') / 2`, with
        `λ' / λ = (1 - F' (x / a + κ)) / u`, the lowering
        `-x₁ * λ_c * exp (-α * ϖ) * φ'`, the shrinking, `-θ'` times the
        derivative of `ρ` in `θ` at fixed `λ_c` and `ϖ`, and the motion
        of `S`, `ϖ'` times the derivative of `ρ` in `ϖ`, which is
        negative (the sign of `∂ρ/∂u` of `sqrtJoinFamily`, as for `S`)
        and only helps. Up to `u_e`, `ϖ = 0` and `λ' / λ = 1 / u`; on
        `Icc u_e u_s` the dilation, `φ'` and `θ'` all carry the factor
        `1 - F' (x / a + κ)`, so the comparisons below hold there as up
        to `u_e`, and on `Ici u_s` `J` moves as `S` does. The dilation
        is positive only
        where `ρ' < ρ / y`, that is on the cylinder and on the turn
        below the radius `x₁ * λ_c + δ* * (exp (1 / 100) - κ₀)` (beyond,
        the Struwe slope `√(log (r / δ*))` exceeds `r / y`, as
        `y ≥ 9 / 10`). There the dilation moves `ρ` out by at most
        `(x₁ * λ_c + δ* / 42) / (2 * u)`, as `exp (1 / 100) - κ₀ ≤ 1 / 42`,
        and the lowering moves it in by `x₁ * λ_c * φ'`. With
        `ρ_* = δ* / (x₁ * λ_c)`, the sum is negative where
        `ρ_* < 84 * (u * φ' - 1 / 2)`, with a margin of
        `x₁ * λ_c * (u * φ' - 1 / 2 - ρ_* / 84) / u` for the shrinking.
        Up to `u₄`, `u * φ' = h_P + c * p_y`, and with the values of
        `ρ_*` of *The schedules*, 4, this holds on each stretch of the
        lead-in that the crossing passes:
        1. Before `u₃`, `θ = 0`, so `ρ_* = δ / L`, and
           `h_P - 1 / 2 + c * p_y ≥ (c - 5 * X / 14) * p_y ≥ X / (7 * g)`
           (`c ≥ X / 2`, `p_y ≥ 1 / g`). Where `g ≤ 3 * δ`,
           `L ≥ L (y_h - δ) ≥ δ / 18`, so `ρ_* ≤ 18` against at least
           `X / (21 * δ)`. On the hyperbolic stretch
           `ρ_* = g / (c_g * δ)`, so it holds while
           `g ^ 2 < 12 * c_g * δ * X`, and
           `g ≤ √(2 * c_g * δ) + √δ / 9 ≤ 1.7 * √(c_g * δ)` there.
        2. On the hyperbolic stretch from `u₃` on,
           `ρ_* ≤ 3 / g < 12 * X / g`, as `X ≥ 7 / 10`.
        3. On `Icc (3 / 5) (7 / 10)`, `ρ_* ≤ 30` and
           `h_P - 1 / 2 + c * p_y ≥ 2 * c / 3 - 1 / 2 ≥ 25`, as
           `p_y ≥ 2 / 3` and `c ≥ c₂ ≥ 39` (step 2 of *The order the
           lowering asks of the other schedules*).
        4. Below `3 / 5`, `h_P = 1` and `ρ_* ≤ 30 < 42`.
        From `u₄` on, `u * φ' ≥ 1` and `ρ_* ≤ 40` (*The end of the
        lowering*), so `ρ_* < 42` suffices. The shrinking moves `ρ`
        outwards by at most
        `δ* * θ' * ((z + G 1) * ρ' + 3 * K / 20)`, with
        `z = (y - H) / δ* ≤ 2 * d * K` before the line and
        `G 1 ≤ d * K`; the last term is that of the width `K * δ* / 10`
        of the join with the line, and is there only on that join, and
        the part `-δ* * θ' * (A - κ₀)` of the derivative lowers `ρ`.
        Where `ρ ≤ y * ρ' / 2` the dilation lowers `ρ` by at least
        `ρ' / (5 * u)`, and by at least `1 / (2 * u)` on the join with the
        line, where `ρ' ≥ 2`. Where `y * ρ' / 2 < ρ ≤ y * ρ'` the slope
        is a small multiple of `δ*`, so again `ρ - x₁ * λ_c` is at most
        a small multiple of `δ*`, and the margin of the lowering above
        covers the shrinking. Both need only
        `u * θ' * K * δ* ≤ 1 / 110`, and it holds. Up to `u₄`,
        `u * θ' ≤ 2 * (h_P + c * p_y)`, `c ≤ c₂ + 1 / 9`, and
        `δ* = ρ_* * L`. Before `u₃ + Δ₇`, `δ* ≤ δ` and `p_y ≤ 1 / g`
        with `g ≥ √(c_g * δ)` wherever `θ' ≠ 0`, which gives at most
        `5 * c₂ * K * √δ`. On the hyperbolic stretch after,
        `δ* ≤ 3 * c_g * δ ^ 2 / g ^ 2` and `g ≥ √(2 * c_g * δ)`, which
        gives at most `6 * c₂ * K * √δ`. Below `7 / 10`,
        `δ* ≤ 30 * L ≤ 90 * δ ^ 2` and
        `p_y ≤ 5 + 20 * v` with `v * δ ≤ 1` (the label term), which
        gives at most `4000 * c₂ * K * δ`. And `c₂ * K * √δ ≤ 10 ^ (-4)`
        by `c₂ ≤ 8 * ℓ / γ ^ N` and the hypothesis on `K ^ 2 * δ₀`. From
        `u₄` on it is step 3 of *The end of the lowering*. The factor
        `q ϖ ∈ Icc (√(7 / 8)) 1` of the inner family past `u_e` changes
        these constants by at most `√(8 / 7)`. Up to `u_e` the
        line is that of `bendLeaf δ* ℓ d`, past the fade, and does not
        depend on `δ*`, so only the dilation moves it; past `u_e` it
        moves as the line of `bendFamily δ₀*` does. On the fade the
        shrinking also moves `χ_f z`, as
        `z = (y - ℓ) / δ* - d * K + struweShape 1 1 0 K` grows with `θ`:
        this pushes `Σ` outwards by at most
        `β * |χ_f'| * θ' * (y - ℓ) / δ* ≤ θ' * (y - ℓ) / 100`
        (`β ≤ κ₀ * δ*` and `Z_f ≥ 100 * k₁`, *`Σ` on its own*), where
        `y - ℓ ≤ 2 * d * K * δ*`, so by the shrinking bound at most
        `d / (5500 * u)`, far less than the dilation's inward push
        there, where `Σ' ≥ S' ≥ 1 / 19`, `y ≥ ℓ` and `Σ ≤ 2 * σ_f * δ*`; the
        join of #12495 and the standard part move by the
        dilation and by the motion of `S` alone, inwards as `e > 1` there
        (the item of #12495).
      - Up to `u_t`, `𝓢` is not within `W` of the minimum where it
        might move outwards. There `φ = θ = 0`, so `Σ = S`,
        `w = δ / 100` and `s ∈ Ico 0 s₀`. The points where `𝓢` could
        move outwards are those where `ρ' < ρ / y`, on the cylinder and
        the lower turn, where `A' < 2 * δ`. By *One crossing from `s₀`
        on*, the two leaves are within `w` only at `z ≥ 1 / 17`, and
        `L (v u) (· + s) - S` increases across that interval; to its
        left `L` is the minimum by more than `w`, and to its right, and
        on it, `A' ≥ 1 / 35`, so the dilation alone moves `𝓢` inwards
        (*One crossing from `s₀` on*), and beyond the turn it does as
        for `S`.
      - On `Icc u_t u₂`, `θ = 0` and `Σ = S - β * χ_f z`, so
        `∂Σ/∂u = x₁ * λ_c' * χ_f z`, which is `x₁ * λ_c'` up to
        `z_f`, where the leaves can be within `W` (*One crossing from
        `s₀` on*); beyond, `Σ` is the minimum, `Σ' ≥ S'` as `χ_f' ≤ 0`, and `Σ ≤ S`,
        so the dilation moves `𝓢` in there at least as it moves `S`,
        by more than the step below asks on the turn, while the lowering,
        times `χ_f ≤ 1`, moves it in by at least `χ_f` times what it
        does up to `z_f`, or out by at most that. Up to `z_f`, by
        *The speeds at the crossing*
        `u * x₁ * λ_c' = -L * h_P - c * (L' - Σ' (Y)) + Σ' (Y) * u * s'`,
        with `L' ≥ Σ' (Y)` and `Σ' (Y) ≤ 1 / 16` near the turn (`A' ≤ 1 / 18`
        on `Iic (1 / 9)`, and the crossing lies at `z ≤ 1 / 9 + 3 / 250`).
        On the switch-on `Icc u_t (u_t + Δ₂)`, the crossing stays at
        `z ≥ 1 / 17` up to `O (w / δ)` (it moves by at most `δ / 50`),
        so the points within `W` of the minimum are those of the step
        above, where the dilation moves `ρ` in by at least
        `(9 / 350 - 2 * δ) / (2 * u)`, against at most
        `u * s' / (16 * u) ≤ 1 / (1024 * u)` from the lowering. After
        it, `c ≥ ℓ`. While the crossing is on the turn, `L ≥ 4 * δ / 5`
        and `L' ≥ 2 / 5` there (step 1 of *One crossing from `s₀` on*),
        so the lowering moves `Σ` in by at least
        `(ℓ / 3 - 1 / 1024) / u`, far more than the push of the
        dilation on the lower turn, at most `(x₁ * λ_c + δ / 42) / (2 * u)`.
        Once it is on the cylinder, `Σ' (Y) = 0` and the lowering moves
        `Σ` in by `(L * h_P + c * L') / u` with `L = x₁ * λ_c`: on the
        exponential stretch and on `Icc (y_h - δ) y_h`, `L ≥ δ / 18`
        and `L' ≥ L / (3 * δ)`, so this exceeds the push; on the
        hyperbolic stretch, which the crossing enters by at most
        `850 * ℓ * d * K * δ` before `u₂`, it is item 1 of the previous
        step.
      - The width term. Up to `u_t`, `w = δ / 100` and
        `W' = w * (√λ)' > 0`, which lowers `J`. From `u_t` on,
        `W = c_w * √λ * x₁ * λ_c` with the constant
        `c_w = 1 / (100 * κ₀) ≤ 1 / 98` (*The schedules*, 5).
        On `Icc u_t u₂`, `W' / W = 1 / (2 * u) - φ'`, so the width term
        moves `J` outwards by at most
        `3 * c_w * √λ * x₁ * λ_c * φ' / 2 ≤ 0.016 * √λ * (L * h_P + c * L') / u`.
        Both leaves move inwards faster than that wherever the weight is
        not zero: `𝓢` by the lowering less the push above, and `𝓛` by
        at least `√λ * (L * h_P + X * L') / (14 * u)` (`u * h_𝓛 ≥ (h_P + X * p_y) / 14`,
        up to `O (w / δ)` across the strip), as `c ≤ ℓ + 1 / 9 ≤ 4 * X`
        there. From `u₂` on, the two leaves are within `W` of each
        other only on the cylinder of `Σ` (*The lead-in above `Σ` from
        `ℓ` on*), where `𝓢 = √λ * x₁ * λ_c` and so `W = c_w * 𝓢`.
        There `J = Φ c_w 𝓛 𝓢` with
        `Φ c a b = smoothedMin (c * b) a b`. The smoothed minimum is
        jointly concave in its width and its two arguments, on positive
        widths (`smoothedAbs_eq_mul_smoothedAbs_one` makes
        `smoothedAbs` the perspective of the convex `smoothedAbs 1`,
        `convexOn_smoothedAbs`), so `Φ c` is concave and positively
        homogeneous, and `Φ c 0 b = 0` for `c ≤ 1` (`smoothedMin_eq_min`).
        So `Φ c` is nondecreasing in `a`, and `b * ∂Φ/∂b = Φ - a * ∂Φ/∂a ≥ 0`
        by concavity against the point `(0, b)`: `J` moves inwards
        wherever `𝓛` and `𝓢` both do, as `c_w` is constant.
      So `∂J/∂u < 0` at every `(u, R)` with `u ∈ Icc u_m 1`
      and `R ≥ 0`, the standard parts included, where `J` is the
      standard leaf of label `u`. In particular every leaf of the join,
      and every leaf of `S`, lies strictly below the leaf `u_m` of `M`
      at every `R ≥ 0`, not only on the cylinders.
    - *The pieces of each leaf*, over `y = R / √λ`, for #12799:
      1. The cylinder near the axis: for `y ≤ 1 / 8 - s₁`,
         `J = √λ * smoothedMin w (exp (-v) * r₀) (x₁ * λ_c * exp (-α * ϖ))`,
         constant in `R`, which is what the level lemma's `T` needs. It
         covers `R ≤ √u / 9`.
      2. The shifted lead-in, where `L (y + s * χ y) ≤ Σ y - w`: pieces 1
         and 2 of the profile at `y + s * χ y`. The margin of `L` there is
         read at `y` with the factor `(y + s) / y ≤ 1 + 9 * s₁` on the
         terms `ρ' / R` and `ρ * ρ' ^ 3 / R` of
         `isShapeLevelMarginAt_shapeGraphOverR_iff`, since
         `IsShapeLevelMarginAt.shapeGraphOverR_comp_sub` covers rigid
         shifts to larger `R` only. The factor `χ` multiplies the
         slope by `1 + s * χ' ≤ 1 + 2 / C_χ` and adds `s * χ'' * L'` to
         the second derivative; where `χ'' ≠ 0`, `g ≥ C_χ * s₁ / 2` at
         `y + s * χ y`, so `L ≤ 2 * δ ^ 2 / (3 * C_χ * s₁)` and
         `p_y ≤ 2 / (C_χ * s₁)`, and `ρ * |s * χ'' * L'| ≤ C_F / C_χ ^ 5`,
         as `s₁ ≥ δ`.
      3. The crossings, where `|L (y + s) - Σ y| < w`, all before
         `u₄ + Δ / 16`, after which `J = √λ * Σ` on `Icc 0 ℓ`
         (*The end of the lowering*). They lie in `Iic (y_x + δ / 4)`:
         up to `u₂`, where `θ = 0` and `Σ` is `S` lowered by `β ≥ 0`,
         as `L (y + s) ≥ L y ≥ S y + δ / 100 ≥ Σ y + w` beyond (piece 3
         of the profile); from `u₂` on, where `Σ ≤ S` fails once
         `θ > 0`, in `Ico 0 ℓ` by *The lead-in above `Σ` from `ℓ` on*,
         as `s = s₁` there. So the lead-in has radius at most
         `4 * δ / 3 + w` there, and `Σ` has slope at most `2 / γ`.
         Where the lead-in has radius at most `x₁ * δ₀ + δ / 30`, its
         slope `L' = L * p_y` is at most `(κ₀ + 1 / 30) / 2 ≤ 13 / 25`:
         on the exponential stretch `p_y = 1 / (2 * δ)`, below it
         `p_y = 1 / g ≤ 1 / (2 * δ)`, and on `Icc (3 / 5) (7 / 10)`
         `L ≤ 3 * δ ^ 2` and `p_y ≤ 5 + 20 * v` with `v * δ ≤ 1`.
         Elsewhere it is at most `7 / 10`, as in the profile.
         - Up to `u_t`, `w = δ / 100`, as in the profile, and both
           radii are at least `9 * δ / 10 ≥ 2 * w`: the crossings lie on
           piece 3 of the profile and, during the shift, at `z ≥ 1 / 17`
           on the turn and the Struwe piece of `Σ`, which is `S`
           (*One crossing from `s₀` on*). With slopes at most `7 / 10` and
           radius at most `4 * δ / 3 + w`, the term below times the
           radius is at most `70`.
         - On `Icc u_t u₂`, `w = x₁ * λ_c / (100 * κ₀)` and both radii
           are at least `x₁ * λ_c`, so at least `2 * w`. While the
           crossing is on the turn, `L ≥ 4 * δ / 5` there and the turn
           has radius at most `x₁ * λ_c + δ / 30` at `z ≤ 1 / 9 + 3 / 250`,
           so `x₁ * λ_c ≥ 3 * δ / 4`; the radius is then at most
           `x₁ * δ₀ + δ / 30` and `|L' - Σ'| ≤ 13 / 25`, and the term
           `(L' - Σ') ^ 2 / w` of `iteratedDeriv_two_smoothedMin_weighted`
           times the radius is at most
           `(13 / 25) ^ 2 * 100 * κ₀ * (1 + δ / (30 * x₁ * λ_c)) ≤ 30`.
         - From `u₂` on, the crossing is on the cylinder of `Σ`, at
           the radius `x₁ * λ_c ≤ x₁ * δ₀`, with `w = c_w * x₁ * λ_c`
           (*The schedules*, 5), so both radii are at least `2 * w`;
           there `Σ' = 0` and `|L'| ≤ 13 / 25`, so the same term times
           the radius is at most `(13 / 25) ^ 2 * (1 + c_w) / c_w ≤ 30`,
           whatever `λ_c`.
         So that term is at most `70` at every label, and at most `30`
         from `u_t` on.
         `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin`
         applies with `G = 2 / γ`.
      4. `Σ` itself, where `Σ y ≤ L (y + s) - w`: the cylinder
         `x₁ * λ_c * exp (-α * ϖ)` up to `H - 2 * δ* / 9`, the turn and
         the Struwe piece of `bendLeaf δ* ℓ d`, lowered by `β` up to
         `u_e` and moved as `bendFamily δ₀*` moves them past it, the
         line, the join of #12495 and the standard leaf
         `ℓ̂ (ϖ) * Θ (y / ℓ̂ (ϖ))`, on whose standard part `J` is the
         standard leaf of label `u`. This holds on `Ici (y_x + δ / 4)`
         for every `t`, on `Ici ℓ` from `u₂` on, and on all
         `y ≥ 0` from `u₄ + Δ / 16` on.
         Where `J ≥ γ` or `R ≥ 1 + γ`, `J` is on this piece and
         standard, as for `M`.
    - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33 and
      4.34: the leaves of the model handle, built from the shapes of
      Lemma 4.31 under the margins of Proposition 4.30. The join, its
      schedules and the argument for the motion are this design's.
  - *The bounds on the leaves of the join (#12799).* Write
    `j u y = smoothedMin (w u) (L (v u) (y + s u)) (Σ y)` with the `Σ`
    of the label `u`, so that `J u R = √(λ u) * j u (R / √(λ u))`, and
    `ρ = j u y`, `ρ'`, `ρ''` its derivatives in `y`, on the pieces 1–4
    above. The labels are `u ∈ Icc u_m (ℓ̂₁ ^ 2)`; past these ends `J`
    is `M` and `S` (*The end at `u_m`*, *The end at `ℓ̂₁ ^ 2`*), with
    their own bounds.
    - *The dilation.* As for `M`, the factor `√(λ u)` costs nothing: the
      margin of `J u` at `R > 0` is that of `j u` at `y`, by
      `IsShapeLevelMarginAt.shapeGraphOverR_rescale`; `∂J/∂R = ρ'`;
      `J * ∂J/∂R = √(λ u) * ρ * ρ'` with `R = √(λ u) * y`, so
      `ρ * ρ' ≤ G ^ 2 * y` gives the clause of `IsMarginLeafFamily`;
      and `J * ∂²J/∂R² = ρ * ρ''`. The bounds below are on `j u`, for
      every label, with absolute constants and the `C` of
      `exists_bendSqrtFamily_margin`, whatever the values of the
      schedules.
    - *`Σ` on its own.* From `u_e` on, `Σ` is
      `bendSqrtFamily δ₀* α γ ℓ (ϖ u)` (*The formula*). Here
      `δ₀* ∈ Icc δ₀' δ₀` meets the hypotheses of
      `exists_bendSqrtFamily_margin` as `δ₀` does, and
      `ϖ u ∈ Icc 0 w₁`, which the hypotheses put in its range `Icc 0 u₂`
      (`2 * α * γ ^ 2 * w₁ ≤ log (8 / 7)`, as the factor `q ϖ` above
      already asks), so `Σ` has the margin, slope and second-derivative
      clauses of that lemma. Before `u_e`, `ϖ = 0`, and at each label the inner
      leaf is `bendLeaf δ* ℓ d - b` with `b y = β * χ_f z`,
      `z = (y - H δ*) / δ*` and `β ∈ Icc 0 (κ₀ * δ*)`. Up to `z_f` and
      from `z_f + Z_f` on, `b` is the constant `β` or `0`: there the
      leaf has the derivatives of `bendLeaf δ* ℓ d`, its margin by
      `IsShapeLevelMarginAt.shapeGraphOverR_mul_sub` with `q = 1`, and
      `(ρ - b) * |ρ''| ≤ ρ * |ρ''|`; past the fade the line, the join of
      #12495 and the standard leaf are those of `bendLeaf δ* ℓ d` and
      keep the bounds of #12495. On the fade, write `k₁` and `k₂` for
      the suprema of `|deriv smoothTransition|` and
      `|iteratedDeriv 2 smoothTransition|` (finite, as
      `smoothTransition` is smooth and constant off `Icc 0 1`) and
      `σ_f = struweOverR (z_f + Z_f)`. There `bendLeaf δ* ℓ d` is its
      Struwe piece `δ* * σ` with `1 ≤ σ ≤ σ_f`, slope
      `√(log σ) ≤ G_f = √(log σ_f)`, and, by
      `isShapeLevelMarginAt_struweShape_of_le_of_mem_Ioc` with
      `2 * σ_f * δ*` in place of `2 * K * δ`, the margin
      `ε_f = 1 / (8 * (1 + log (2 * σ_f)))`; and
      `0 ≤ -b' ≤ κ₀ * k₁ / Z_f`, `|b''| ≤ κ₀ * k₂ / (Z_f ^ 2 * δ*)`.
      So the slope rises by at most `κ₀ * k₁ / Z_f` and
      `ρ * |ρ''|` by at most `κ₀ * k₂ * σ_f / Z_f ^ 2`, and the margin
      is at least `ε_f / 2` by a new lemma of
      `ConvexShape/MarginShape.lean`, next to
      `IsShapeLevelMarginAt.shapeGraphOverR_mul_sub` and from the same
      iff:
      - `IsShapeLevelMarginAt.shapeGraphOverR_sub`: for `ρ`, `b` `C²`
        at `R`, `0 < R`, `0 ≤ b R < ρ R`, `0 ≤ ρ' ≤ G`, `e = -b' ≥ 0`
        and `|b''|` at `R`, with `3 * (2 * G + 1) * e ≤ 1`,
        `9 * (G + 1) ^ 2 * e * ρ R ≤ 2 * ε * R`,
        `3 * |b''| * ρ R ≤ 2 * ε` and
        `2 * ε * (1 + (G + 1) ^ 2) ≤ 1`, the margin `2 * ε` of
        `shapeGraphOverR ρ` at `(R ^ 2, ρ R ^ 2)` gives the margin `ε`
        of `shapeGraphOverR (ρ - b)` at `(R ^ 2, (ρ R - b R) ^ 2)`.
        Proof: `1 / (ρ - b) ≥ 1 / ρ` and the coefficients of `1 / ρ`
        are nonnegative; the old inequalities with `2 * ε` leave
        `2 * ε / ρ` (times `1 + ρ' ^ 2` in the last two) to spare, and
        the first condition bounds the change of `2 * ε * ρ' ^ 2 / ρ` by
        a third of it, the second that of `ρ' / R` and `ρ' ^ 3 / R`, the
        third `b''`.

      `Z_f` is the absolute constant, at least `100 * (1 + k₁ + k₂)`,
      large enough that the conditions hold with `G = G_f`,
      `2 * ε = ε_f` and `e = κ₀ * k₁ / Z_f`: `σ_f` grows like
      `Z_f * √(log Z_f)` (`σ' = √(log σ)`) and `ε_f` decays like
      `1 / log Z_f`, so the first and third hold for `Z_f` large, the
      last for every `Z_f`, and the second as `R ≥ ℓ ≥ 1` and
      `ρ ≤ σ_f * δ* ≤ K * δ*`, below every absolute constant by the
      hypotheses. `ε_f / 2 ≥ d ^ 2 / 50` by `σ_f ^ 2 ≤ K` and
      `log K = 4 / d ^ 2 ≥ 7` (*The hypotheses*, as `σ_f ≥ 34` once
      `Z_f ≥ 400`), which give `8 * (1 + log (2 * σ_f)) ≤ 14 + 16 / d ^ 2`
      and `d ^ 2 ≤ 4 / 7`, so the leaf keeps the
      margin of `bendLeaf` everywhere. These uses at `ϖ = 0` with
      `q = 1` need statements of their own, for every scale
      `δ* ≤ x₁ * δ₀ / κ₀`, as the lemmas of `bendFamily` assume
      `γ > 0`.
    - *Margin* `ε = γ ^ 2 / 13`. On 1, `1 / 2`, as `ρ' = ρ'' = 0`. On 2,
      at least `1 / 40`: the `1 / 30` of piece 2 of the profile at
      `y + s`, read at `y` through `isShapeLevelMarginAt_shapeGraphOverR_iff`
      (*The pieces of each leaf*, 2), as `ρ' = 0` unless `y + s ≥ 1 / 8`,
      where `y ≥ 1 / 9` and `(y + s) / y ≤ 1 + 9 * s₁`. On 3,
      `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin` with `δ = w`
      and `ε = γ ^ 2 / 13`: `w` is at most half of both radii (piece 3);
      both slopes are at most `2 / γ`, so
      `2 * ε * (1 + ρᵢ' ^ 2) ≤ 2 * γ ^ 2 / 13 + 8 / 13 ≤ 1`; both slopes
      vanish for `y < 1 / 9`, and otherwise
      `w * (|L'| + |Σ'|) ≤ (δ / 100) * (1 + 2 / γ) ≤ 2 / 9 ≤ 2 * y`;
      the margins are the `1 / 40` of the lead-in and the `γ ^ 2 / 13`
      of `Σ`. On 4, that of `Σ`.
    - *Slopes* `0 ≤ ρ' ≤ 2 / γ` and `ρ * ρ' ≤ (2 / γ) ^ 2 * y`. On 1,
      `ρ' = 0`. On 2, those of piece 2 of the profile at `y + s`:
      `ρ' ≤ 2 / 3` with the label term on `Iic (7 / 10)`, `ρ * ρ' ≤ δ`,
      and `ρ' = 0` for `y < 1 / 9`, so `ρ * ρ' ≤ 9 * δ * y`. On 3,
      `ρ'` is a weighted average of `L'` and `Σ'`
      (`deriv_smoothedMin_weighted`), in `Icc 0 (2 / γ)`, and
      `ρ ≤ min (L (y + s)) (Σ y) ≤ 2 * δ` (`smoothedMin_le_min`), with
      `y ≥ 1 / 9` wherever `ρ' ≠ 0`. On 4, those of `Σ`, which hold on
      the whole leaf as for `S`: on the cylinder `ρ' = 0`, past it
      `y > ℓ ≥ 1`, and on the standard part `ρ' = y / (64 * ρ)`.
    - *Second derivative* `ρ * |ρ''| ≤ C / (γ ^ 8 * ℓ ^ 4)`, with `C`
      enlarged by an absolute constant. On 1, `0`. On 2, the absolute
      bound of piece 2 of the profile at `y + s`, as `v u ≤ log (1 / u_c)`
      and `2 * δ₀ * log (1 / u_c) ≤ 1` (*The hypotheses*). On 3,
      `iteratedDeriv_two_smoothedMin_weighted` gives
      `|ρ''| ≤ |L''| + |Σ''| + c_A * (L' - Σ') ^ 2 / w`, with `c_A` the
      constant of `exists_forall_iteratedDeriv_two_smoothedAbs_le`,
      which the bound "at most `70`" of piece 3 leaves out (only
      boundedness matters). As `ρ ≤ min (L (y + s)) (Σ y)`, the first two
      terms are bounded by the leaves' own `L * |L''|` and `Σ * |Σ''|`.
      For the third, `ρ * (L' - Σ') ^ 2 / w` is at most `70` at every
      label, and at most `30` from `u_t` on (piece 3).
      On 4, that of `Σ`.
    - *Where the bounds are asked.* `IsMarginLeafFamily` asks the slope
      and second-derivative clauses only where `J ≤ γ`, that is
      `ρ ≤ γ / √(λ u)`, with `λ u ≥ u_m / ℓ̂₀ ^ 2`. All four bounds above
      hold on the whole leaf, so this costs nothing.
    - *Standard where the chain needs it.* As `λ ≤ 1`, `J u R ≥ γ` gives
      `ρ ≥ γ`, and `R ≥ 1 + γ` gives `y ≥ 1 + γ`. Either way `y` lies
      past pieces 1–3, which stay below the radius `4 * δ / 3 + w` and
      before `y_x + δ / 4 < 1 + γ`, so `ρ = Σ y`, on the standard part of
      `Σ` by the third conjunct of `exists_bendSqrtFamily_margin` (or its
      counterpart at `ϖ = 0` before `u_e`). That part is the
      standard leaf of label `sqrtBendLabel α γ ℓ (ϖ u) ^ 2`, which the
      lowering, faded out before the line, does not change, so
      `64 * J ^ 2 - R ^ 2 = λ u * (64 * ρ ^ 2 - y ^ 2) = -u` by
      *The schedules*. This covers `{p | γ ^ 2 ≤ t p ∨ (1 + γ) ^ 2 ≤ s p}`,
      as the hand-over of #12566 needs.
    - *Near the axis* (step 3 of the route of `exists_modelSurround`).
      `J u 0 ≤ √(λ u) * L (v u) (s u) = √(λ u) * (u_c / u) * r₀ ≤ 2 * δ₀ ^ 2`
      by `smoothedMin_le_left`, as `s u ≤ s₁ < 1 / 8` and
      `r₀ ≤ δ ^ 2 ≤ (1.04 * δ₀) ^ 2`. That is the bound of *Near the axis*
      in the item of `M`, which the hypothesis on `δ₀` turns into the
      inequality of step 3 for every `u ≤ 2`, with the exit
      `√(64 * γ ^ 2 + u)` of the standard part of `J u` at `t = γ ^ 2`.
    - *What the bounds in the label need* (for #12794). With `𝓛`, `𝓢`
      and `W` as in *The leaves move inwards*, `h_𝓛 = -∂(log 𝓛)/∂u`,
      `h_𝓢 = -∂(log 𝓢)/∂u` and `h = -∂(log J)/∂u`, #12794 bounds
      `|∂²J/∂u²|` by `B * h ^ 2 * J` and `|∂²J/∂u∂R|` by `B * h`.
      Off the crossings, `J` is `𝓛` or `𝓢` on an open set of `(u, R)`
      (`smoothedMin_eq_min`), and the leaves give:
      - (E1) On 1 and 2, `u * h_𝓛 = k_M - (s / 2 + u * s') * p_y`, with
        `k_M` and `p_y` those of the item of `M` at `(v u, y + s)`. As
        `u * s' ≤ 1 / 120` and `s ≤ s₁` is far below `1 / 1000`,
        `s / 2 + u * s' ≤ 1 / 112`, and `p_y ≤ 8 * (y + s) * p_y` as
        `p_y = 0` before `1 / 8`; so
        `u * h_𝓛 ∈ Icc (k_M / 2) ((1 + 7 / C_χ) * k_M)`, with `y + s * χ y`
        for `y + s` and the term in `s * χ'` of *The leaves move
        inwards*. The statement gives (D1)–(D3) and the motion in `v` of
        the profile at `y + s * χ y`, which lose the factor
        `((y + s) / y) ^ 2 * (1 + 2 / C_χ) ^ 2` at `y`, and the bounds
        `u * s' ≤ 1 / 120` and
        `u ^ 2 * |s''| ≤ 2 * (81 / 80) ^ 2 * s₁ * u_m ^ 2 / Δ₁ ^ 2 ≤ 1 / (30000 * s₁)`
        (*The schedules*, 1). The last is not a power of `1 / γ`, but it
        enters `∂²𝓛/∂u²` only through `L' * s'' * χ`, and where `χ ≠ 0`,
        `p_y ≥ 1 / ((2 * C_χ + 1) * s₁)` and `y' ≥ 17 / 20`, so with
        `u * h_𝓛 ≥ y' * p_y / 14` it costs `B` at most
        `196 * u ^ 2 * |s''| / (y' ^ 2 * p_y) ≤ 80 * ℓ`. The terms in
        `s * χ''` and `s' * χ'` cost less, by `C_χ ≥ 1`. The second derivatives of the
        dilation are those of `iteratedDeriv_two_mul_apply_div` and
        `hasDerivAt_deriv_mul_apply_div` (first building issue of
        #12673), whose dilation factor is here `√(λ u)` (not the `μ` of
        this item), no longer `√u` up to a constant past `u_e`.
      - (E2) On 4, `h_𝓢` is the sum of the four motions of *The leaves
        move inwards*: the dilation `(λ' / λ) * (y * ρ' - ρ) / (2 * ρ)`,
        the lowering, the shrinking and the motion of `S`. The statement
        gives the schedules with their first two derivatives: those of
        the windows of *The schedules* carry the factors `u_m / Δᵢ` and
        `(u_m / Δᵢ) ^ 2` of their lengths `Δᵢ`,
        those of `F' (x / a + κ)` on `Icc u_e u_s` the factors
        `1 / (a * u)` and `1 / (a * u) ^ 2`, and `φ` and `θ` the factor
        `1 + μ`; and the derivatives of `ρ` in `λ_c`, `θ` and `ϖ`, with
        `|Σ * ∂²Σ/∂y²| ≤ B₁ * (∂Σ/∂y) ^ 2` past the turn, as (D3) of the
        profile. So `B` carries powers of `u_m / Δ`, `1 / a`, `1 + μ` and
        `1 / u_m` besides those of `1 / γ`, which #12794 bounds with
        explicit conditions. On `Icc u_e u_s` the lower bound on `h_𝓢`
        takes the bounds of the join of #12495 and of `S` together, as
        the dilation stops while `ϖ` starts. On the cylinder of `Σ`,
        `u * h_𝓢 = u * φ' - 1 / 2` up to `u_e`, the same at every `y`.
        Where that cylinder is the minimum, the crossing lies on it, so
        up to `u₄` this is `u * h_𝓢` at the crossing, at least
        `u * h_𝓛 ≥ (h_P + X * p_y) / 14 ≥ 1 / 35` (*Comparable speeds*;
        `h_P = 1` below `3 / 5` and `p_y ≥ 2 / 3` above); from `u₄` on,
        `u * φ' ≥ 1` (*The end of the lowering*), so it is at least
        `1 / 2`, and the motion of `S` only adds. Up to `u_t`, and while
        the crossing is on the turn, the cylinder of `Σ` lies left of
        the crossing, where `J` is `𝓛` (*The leaves move inwards*).
        Before `u₄`, `φ''` goes through
        `L (v u) (X u)` and `X_S`: it involves `∂²(log L)/∂u²` and the
        bounds (D1)–(D3) of the profile at `(v u, X u)`, `c'`, and
        `X_S''`, and, during the shift, `s''`, against an `h ^ 2` of
        order `1 / δ ^ 2` at the crossing there. Away from the crossing,
        `β''` enters `Σ` only through `β * χ_f z`, so only up to
        `z_f + Z_f`, where `Σ ≤ 2 * σ_f * δ*` (*The formula*); the line
        and all of `Σ` past the fade do not see it. While the crossing
        is on the lead-in's exponential stretch, `u ^ 2 * |β''|` is of
        order `c ^ 2 * L * p_y ^ 2 ≤ c ^ 2 / (3 * δ)` and `u * β'` of
        order `c * L * p_y`, with `L` at the crossing at least
        `δ / 18` (*The leaves move inwards*). Up to `z_f`, where the
        lowering is all of `β` and `Σ ≤ 2 * δ`, the lowering carries
        at least half of `u * h_𝓢 * Σ` (*The leaves move inwards*), so
        the clause asks `B` of order `4 * Σ / L ≤ 144`. On the fade, where
        `Σ` is the minimum (*One crossing from `s₀` on*),
        `Σ' ≥ S' ≥ 1 / 19` and `y ≥ ℓ`, so the dilation alone gives
        `u * h_𝓢 * Σ ≥ (y * Σ' - Σ) / 2 ≥ ℓ / 40`, and the clause asks
        `B` of order `σ_f * (c / ℓ) ^ 2`, at most an absolute constant
        times `1 / γ ^ (2 * N)` as `c ≤ c₂ + 1 / 9` and
        `c₂ ≤ 8 * ℓ / γ ^ N`. Once the crossing is on the hyperbolic
        stretch, `L * p_y ^ 2 = c_g * δ ^ 2 / g ^ 3` is small and the
        same bounds hold with room. Without the fade, a lowering of the
        whole inner leaf would ask `B` of order `x / log x` at the
        radius `x * δ*` far out on the Struwe piece, up to `K / log K`.
      - (E3) At the crossings, `iteratedDeriv_two_smoothedMin_weighted`
        in `u` adds `smoothedAbs'' * (∂𝓛/∂u - ∂𝓢/∂u) ^ 2 / 2` to the
        weighted average of the second derivatives of `𝓛` and `𝓢`.
        `smoothedAbs W` has curvature `ψ' / W` for a smooth step `ψ`
        that is the weight of one side, and `ψ' / ψ` is unbounded where
        `ψ` tends to `0`. So, with `r = max h_𝓛 h_𝓢 / min h_𝓛 h_𝓢` at
        the crossing and `ρ ≤ 101 * W`, the clause holds only with `B`
        at least of order `r * log r ^ 2`. Another smoothing of the
        minimum would not remove the factor `r`. Let `ψ` be the weight
        of the faster leaf as a function of `x = 𝓛 - 𝓢`, rising from
        `0` to `1` on `Icc (-W) W` (outside it the smoothed minimum is
        the minimum, which the ends and pieces 2 and 4 need). At fixed
        `R`, with the speeds of the same order across the crossing and
        `J ≥ W` (piece 3), the clause asks, up to terms of order
        `h ^ 2 * J` and in units of the slower speed,
        `|ψ'| * (r - 1) ^ 2 * J ≤ B * g ^ 2` with
        `g = 1 + (r - 1) * ψ`. That bounds the derivative of `1 / g` in
        `x` by `B / ((r - 1) * J)`, and `1 / g` falls from `1` to
        `1 / r` over a length `2 * W`, so `B ≥ (r - 1) ^ 2 / (2 * r)`.
        So the leaves must cross where their speeds are comparable, and
        with the schedules above they do: the clause holds at every
        crossing with `r` at most a constant times `ℓ / γ ^ N`.
        - Up to `u_t`, the label `t_c` of the least `s u = s₀`, the
          crossings are those of piece 3 of the profile, where both
          leaves have slopes in `Icc (1 / 6) (2 / 3)` and radii of order
          `δ`, and, during the shift, lie at `z ≥ 1 / 17` on the turn
          and the Struwe piece of `Σ`, where the dilation alone gives
          `u * h_𝓢 ≥ 1 / (100 * δ)` (*One crossing from `s₀` on*) while
          `u * h_𝓛` is at most of order `1 / δ`. So `r` is an absolute
          constant there. On the switch-on `Icc u_t (u_t + Δ₂)` the
          crossing moves by at most `δ / 50` and this still holds.
        - From `u_t + Δ₂` to `u₄`, `c ≥ X / 2` (*The schedules*, 2), so
          *Comparable speeds* gives `h_𝓛 ≤ h_𝓢` and
          `r ≤ 1 + 112 * (c + 1 / 60)` where `p_y ≠ 0`, and `r = 1` on
          the lead-in's cylinder. As `c ≤ c₂ + 1 / 9` and
          `c₂ ≤ 8 * ℓ / γ ^ N`, `r ≤ 1000 * ℓ / γ ^ N`.
        - From `u₄` on the crossing is on the lead-in's cylinder,
          `X ≤ 1 / 8`, and at most `Δ / 16` later it has left
          (*The end of the lowering*): while `φ₃ = 0` both speeds are
          `1 / (2 * u)`, and on the window of `φ₃`,
          `r ≤ 4 + 4 * u_m / (3 * Δ) ≤ 4 + 4 / (3 * γ ^ N)`.
        So (E3) holds with `B` of order `r` up to the logarithmic
        factor, a power of `1 / γ` times `ℓ` under the hypotheses of
        *The hypotheses*.
    - *The statement.* In a new file `Surround/GradualJoin/Bounds.lean`,
      importing `Surround/GradualJoin/Basic.lean`,
      `exists_gradualJoinFamily_bounds`: an absolute `C ≥ 1` such that,
      under the hypotheses of `exists_gradualFamily_margin`, of
      *The bounds on `u_m`* and of *The hypotheses* above, with
      `2 * α * γ ^ 2 * w₁ ≤ log (8 / 7)`, for every
      `u ∈ Icc u_m (sqrtBendLabel α γ ℓ w₁ ^ 2)`: the margin
      `γ ^ 2 / 13` of `shapeGraphOverR (J u)` at `(R ^ 2, J u R ^ 2)`
      for `R > 0`; `0 < J u R`, `0 ≤ ∂J/∂R ≤ 2 / γ`,
      `J * ∂J/∂R ≤ (2 / γ) ^ 2 * R` and
      `J * |∂²J/∂R²| ≤ C / (γ ^ 8 * ℓ ^ 4)` for `R ≥ 0`; the cylinder
      of piece 1 for `R ≤ √u / 9`; `J u 0 ≤ 2 * δ₀ ^ 2`; and
      `64 * J u R ^ 2 - R ^ 2 = -u` where `γ ≤ J u R` or `1 + γ ≤ R`;
      written out in Lean, with every schedule, by its building issue in
      the form of `exists_gradualFamily_margin`. The agreements with `M`
      and with `S` at the ends, and the joint smoothness, `ContDiffOn`
      on `Ioo 0 (ℓ ^ 2) ×ˢ Ioi 0`, are lemmas of
      `Surround/GradualJoin/Basic.lean`.
      (E1)–(E3) are not in it; #12794 states them. This item defines no predicate.
    - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33 and
      4.34, with the margins of Proposition 4.30. The bounds on the
      join, piece by piece, and (E1)–(E3) are this design's.
    - *Building issues*, in order, after those of #12587 (`bendSqrtFamily`
      and `exists_bendSqrtFamily_margin`), #12719
      (`exists_gradualProfile_bounds`) and #12673 (`gradualFamily`),
      each with its blockers; each repeats the credit of *Sources*
      above.
      - The smoothed minimum in its width: its derivative in the width,
        beside `monotoneOn_smoothedMax_width`, with its bound `1 / 2`
        (from `smoothedMax_eq_mul_smoothedMax_one`, used by #13008) and
        `contDiffAt_smoothedMax` for a varying width, stated for `smoothedMax` and carried to
        `smoothedMin` through `smoothedMin_def` (the `lineSqrtLeaf`
        issue of #12886 uses it for the smoothed maximum); the homogeneity
        `smoothedMin (c * δ) (c * a) (c * b) = c * smoothedMin δ a b` for
        `0 < c`; and its joint concavity in the width and both arguments
        on positive widths, from `smoothedAbs_eq_mul_smoothedAbs_one` and
        `convexOn_smoothedAbs` (the perspective of a convex function),
        beside them in `Analysis/SpecialFunctions/SmoothedMax/`, about
        200 lines, blocked by nothing open. A general lemma that the
        perspective of a convex function is jointly convex may go under
        `Analysis/Convex/`.
      - The inverse `ϖ₀` of `w ↦ sqrtBendLabel α γ ℓ w ^ 2`, with its
        smoothness and derivative, beside `sqrtBendLabel_def` in
        `Surround/SqrtBendFamily.lean`; and the schedules of the join,
        with their values, monotonicity and the bounds on their first two
        derivatives (`Surround/GradualJoin/Basic.lean`), about 350
        lines, blocked by the `sqrtJoinFamily` building issue of #12495
        and the `bendSqrtFamily` building issue of #12587. `log λ` is
        `TauCeti.concaveTruncation (-a * κ) (a * (1 - κ)) x`, with the
        API of that file; the other schedules use `Real.smoothTransition`.
        As `w₁` names a width in #12495, the Lean argument may take
        another name.
      - `gradualJoinInner`, written as the difference of `bendFamily`
        and `x₁ * (δ₀* - λ_c) * exp (-α * ϖ) * χ_f ((R - H δ*) / δ*)`, so
        that its smoothness, line, margin off the fade and sign come from
        `bendFamily`, with its own statements at
        `ϖ = 0`, `q = 1`; `gradualJoinFamily` and its `_def` lemmas; its
        smoothness on `Ioo 0 (ℓ ^ 2) ×ˢ Ioi 0`; and the ends, the agreement
        with `gradualFamily` on `Ioc 0 (u_m + Δ / 2)` and with
        `bendSqrtFamily δ₀'` read through `ϖ₀` on `Icc u_s 1` (same file),
        about 350 lines, blocked by the second, by the building issue of
        `gradualFamily` (#12673) and by the first building issue of
        #12551.
      - The pieces 1–4 of each leaf, *The lead-in above `Σ` from `ℓ` on*,
        where the crossings lie and their radii, and *`Σ` on its own*
        (`Surround/GradualJoin/Bounds.lean`), with
        `IsShapeLevelMarginAt.shapeGraphOverR_sub` for the fade
        (`ConvexShape/MarginShape.lean`), about 400 lines, blocked by
        the third, by the building issue of `exists_gradualProfile_bounds`
        and by the building issues of `exists_bendSqrtFamily_margin` and
        of `IsShapeLevelMarginAt.shapeGraphOverR_mul_sub`.
      - `exists_gradualJoinFamily_bounds` (same file), by the points
        above, about 350 lines, blocked by the fourth and by the building
        issues of `isShapeLevelMarginAt_shapeGraphOverR_iff`,
        `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin` and
        `IsShapeLevelMarginAt.shapeGraphOverR_rescale`.
      - `∂J/∂u < 0` by *The leaves move inwards*, for `u ∈ Icc u_m 1`
        and `R ≥ 0`, in a new file `Surround/GradualJoin/Motion.lean`,
        about 400 lines, blocked by the first, the third and the fourth.
        In the hand-over on `Icc u_e u_s`, the shrinking of `δ₀*` also
        moves the line offset `x₁ * δ₀* * (exp (-α * ϖ) - q ϖ)` and the
        join of #12495; these terms carry the factor `1 - F'` and have
        size of order `δ₀*`, and the issue states that bound. Its steps
        on each piece are stated with the margin they find, a lower
        bound on `-∂J/∂u`, and not only its sign, for the speeds of
        #12794.
  - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33 and
    4.34: the leaves of the model handle. The join `M`–`S`, its labels,
    leaves and bounds are this design's.

  *The join `M`–`S` as a family of the chain (#12794).* The leaves of
  *The join `M`–`S` (#12797)* stated with `IsMarginLeafFamily`, as
  `exists_gradualFamily_margin` states `M`, and their level function.
  Write `J = gradualJoinFamily δ₀ δ₀' α γ ℓ u_c u_m w₁`,
  `ℓ̂₀ = sqrtBendLabel α γ ℓ 0`, `ℓ̂₁ = sqrtBendLabel α γ ℓ w₁`, and `a`,
  `u_e`, `u_s`, `Δ = u_e - u_m`, `μ = log (δ₀ / δ₀')`, the schedules
  `λ`, `w`, `φ`, `ϖ`, the speeds `h_𝓛`, `h_𝓢`, `h = -∂(log J)/∂u` and
  (E1)–(E3) as in that item.
  - *The statement.* In a new file `Surround/GradualJoin/Margin.lean`,
    importing `Surround/GradualJoin/Bounds.lean`,
    `Surround/GradualJoin/Motion.lean` and `Surround/GradualJoin/Label.lean`:

    ```
    theorem exists_gradualJoinFamily_margin :
        ∃ C ≥ 1, ∀ ⦃N : ℕ⦄ ⦃δ₀ δ₀' α γ ℓ u_c u_m w₁ : ℝ⦄,
          -- the hypotheses of `exists_gradualJoinFamily_bounds`, written out
          ... →
          IsMarginLeafFamily (gradualJoinFamily δ₀ δ₀' α γ ℓ u_c u_m w₁) u_m
              (sqrtBendLabel α γ ℓ w₁ ^ 2) γ (γ ^ 2 / 13) (γ ^ 2 / C)
              (C * ℓ * (1 + μ) * Real.exp (α * w₁) / (γ ^ (N + 6) * δ₀' * u_m)) (2 / γ)
              (C * ℓ ^ 2 * (1 + μ) ^ 2 * (1 + Real.log (1 / u_c)) /
                (γ ^ (2 * N + 9) * a ^ 2 * Δ ^ 2)) ∧
          -- the cylinders near the axis, with their radius
          (∀ u ∈ Icc u_m (sqrtBendLabel α γ ℓ w₁ ^ 2), ∀ R ∈ Icc 0 (√u / 9),
            gradualJoinFamily δ₀ δ₀' α γ ℓ u_c u_m w₁ u R =
              √(λ u) * smoothedMin (w u) (u_c * r₀ / u)
                (x₁ * δ₀ * Real.exp (-φ u) * Real.exp (-α * ϖ u))) ∧
          (∀ u ∈ Icc u_m (sqrtBendLabel α γ ℓ w₁ ^ 2),
            gradualJoinFamily δ₀ δ₀' α γ ℓ u_c u_m w₁ u 0 ≤ 2 * δ₀ ^ 2) ∧
          -- far out, the standard leaves, with the label `u` itself
          ∀ u ∈ Icc u_m (sqrtBendLabel α γ ℓ w₁ ^ 2), ∀ R, 0 ≤ R →
            (γ ≤ gradualJoinFamily δ₀ δ₀' α γ ℓ u_c u_m w₁ u R ∨ 1 + γ ≤ R) →
            64 * gradualJoinFamily δ₀ δ₀' α γ ℓ u_c u_m w₁ u R ^ 2 - R ^ 2 = -u
    ```

    with `a`, `Δ`, `μ`, `r₀` and the schedules written out as in
    `gradualJoinFamily_def`; the last three conjuncts are those of
    `exists_gradualJoinFamily_bounds`, the cylinder there with its value.
    The `a` of `exists_modelSurround_margin` does not enter (the `a`
    here is `log (ℓ̂₁ / ℓ̂₀)`), and no clause uses `axisFamily`, as for
    `M`. `r₁ = γ`, so the statement covers every
    point of the join in `H γ`. The constants are bounded by powers of
    `γ` under conditions on the choices of the chain (*What the chain
    takes from the join* below).
  - *Where each clause comes from.*
    - `contDiffOn`: the smoothness of `gradualJoinFamily` on
      `Ioo 0 (ℓ ^ 2) ×ˢ Ioi 0` (`Surround/GradualJoin/Basic.lean`),
      which contains `Icc u_m (ℓ̂₁ ^ 2) ×ˢ Ioi 0` as `0 < u_m` and
      `ℓ̂₁ < 1 ≤ ℓ`. So the leaves are smooth past both end labels, and
      the derivatives in `u` at the ends are those of a smooth family
      (approving review of #12616). At `R = 0`: piece 1 of *The pieces
      of each leaf* holds at every label of the formula, past the ends
      too, so near each label `u ↦ J u 0` agrees with `u ↦ J u R` for
      a small `R > 0`, and is smooth.
    - `pos`, `deriv_nonneg`, `margin`, `deriv_le`, `mul_deriv_le` and
      `mul_abs_iteratedDeriv_two_le`: `exists_gradualJoinFamily_bounds`,
      with `C / (γ ^ 8 * ℓ ^ 4) ≤ B`. They hold on the whole leaf, so the
      restriction to `J ≤ γ` costs nothing (approving review of #12616).
    - `deriv_label_neg`: *The leaves move inwards*, for
      `u ∈ Icc u_m 1` and every `R ≥ 0`.
    - `speed_mem`, from below. Every margin that *The leaves move
      inwards* finds is a lower bound on `u * h`, and where `J ≤ γ` each
      is at least `γ ^ 2 / C`: on the lead-in `u * h_𝓛 ≥ k_M / 2 ≥ 1 / 14`
      (E1); on the cylinder of `Σ` at least `1 / 35` up to `u₄` and
      `1 / 2` after (E2); past the lower turn the dilation alone, up to
      `u_e`, gives an absolute constant, as `y * ρ' ≥ 2 * ρ` there; on
      the standard part `h = 1 / (128 * J ^ 2) ≥ 1 / (128 * γ ^ 2)`; and
      on `Icc u_e u_s` the factor `1 - F'` of the dilation, the lowering
      and the shrinking is made up by the motion of `S`, at least
      `F'` times `γ ^ 2 / (150 * η)` in `u * h`: the least speed
      `α * γ ^ 4 * ℓ ^ 2 / 70` of `S` in `w` at `J ≤ γ`, divided by
      `d (sqrtBendLabel α γ ℓ w ^ 2) / dw ≤ 2 * ℓ ^ 2 * η * α * γ ^ 2`
      and multiplied by `u / λ u ≥ ℓ̂₀ ^ 2`. At the crossings `h` is at
      least half the smaller of `h_𝓛` and `h_𝓢`: up to `u_t` the width
      term only lowers `J`; on `Icc u_t u₂` it takes at most `0.016` of
      the inward motion; from `u₂` on, `J = Φ c_w 𝓛 𝓢` with `Φ c_w`
      concave and positively homogeneous with nonnegative partial
      derivatives, so `-∂J/∂u ≥ min h_𝓛 h_𝓢 * J` by Euler's identity.
      As `u ≤ 1`, `h ≥ u * h ≥ γ ^ 2 / C`.
    - `speed_mem`, from above. Where `J ≤ γ`, `u * h` is at most a fixed
      multiple of: `(h_P + y * p_y) ≤ C / (γ * δ₀)` on the lead-in, as
      for `M`; `u * φ' = h_P + c * p_y ≤ 1 + 25 * (c₂ + 1) / δ` on the
      cylinder of `Σ` up to `u₄` (`p_y ≤ 5 + 20 * v` with `v * δ ≤ 1`
      below `7 / 10`, and `p_y ≤ 1 / (2 * δ)` above), with
      `c₂ ≤ 8 * ℓ / γ ^ N`, and `2 + 33 * μ * u_m / Δ` after; the
      dilation on the turn, the fade and the Struwe piece, at most
      `y * ρ' / ρ`, a fixed multiple of `exp (α * w₁) / (γ * δ₀')` as
      `ρ ≥ x₁ * λ_c * exp (-α * ϖ)`, `ϖ ≤ w₁` and `λ_c ≥ δ₀'`
      (`φ ≤ μ`), and the lowering there, at most `u * φ'`; the shrinking, by `u * θ' * K * δ* ≤ 1 / 110`; the
      motion of `S`, at most `1 / (η * γ ^ 2)` up to a constant, with
      `1 / η ≤ C / γ ^ 4` as `η = D * b ^ 3 / 200`; and
      `u / (128 * J ^ 2) ≤ C / (γ ^ 2 * u_m)` on the standard part, where
      `J ≥ √λ * γ * ℓ̂ / 2` and `λ ≥ u_m / ℓ̂₀ ^ 2`. The crossings add
      the width term, `|W' / W| * W`, with `W` at most `J` (piece 3).
      Dividing by `u ≥ u_m` gives `a₁`. Only `a₀` enters the interval of `t * Hₜ`
      that the chain keeps, and neither speed enters `Λ`, so the crude
      `a₁` is enough, as for `M`.
    - `abs_deriv_deriv_label_le` and `abs_deriv_label_deriv_le`: off the
      crossings, on the open sets where `J` is `𝓛` or `𝓢`
      (`smoothedMin_eq_min`), by (E1) and (E2); at the crossings by
      (E3), which adds the curvature of `smoothedAbs W` in `u`. Each
      factor of `B` comes from one source: `ℓ ^ 2`, `γ ^ (2 * N)` and
      `1 + log (1 / u_c)` from (E1) and (E3) (the `80 * ℓ` of the shift,
      `r * log r ^ 2 ≤ 4 * r ^ 2` with `r ≤ 1000 * ℓ / γ ^ N`, the fade
      of (E2) with `c ≤ c₂ + 1 / 9`, and the label `v` of the profile
      up to `log (1 / u_c)`), `γ ^ 9` from the bound of
      `M` that (E1) carries, `(1 + μ) ^ 2` from `φ` and `θ`, `a ^ 2`
      from `F' (x / a + κ)` on `Icc u_e u_s` against `h ≥ γ ^ 2 / C`,
      and `Δ ^ 2` from the windows of *The schedules*, whose lengths are
      at least `Δ / 32`, or `u_m / (20 * c₂)` (a factor of order
      `ℓ / γ ^ N`), or are matched by the speed at the crossing they
      move (`Δ₂`, `Δ₇`, whose factors `1 / δ` and `1 / √δ` meet an
      `h ^ 2` of the same order), together with the `1 / u_m` of
      `φ_T`, as `Δ ≤ u_m / 80`. Every factor is at least `1`, so
      their product bounds each contribution. Where `J` is standard, on the open set where
      `Σ` is standard and `J = √λ * Σ`, `J` is the standard leaf of
      label `u`, so `∂²J/∂u² = -h ^ 2 * J`, `∂²J/∂u∂R = h * ∂J/∂R`,
      and `max 1 (2 / γ) ≤ B` is enough (*Why the scale of the speed at
      the point*). Bounds of the kind of (D2) and (D3) do not hold far
      out on a standard leaf, so they are used only on the boundary of
      that set, where `Σ` leaves its join of #12495 (approving review
      of #12861). The window of the label `t_c` at which the shift
      reaches `s₀` is a hypothesis of the lemma of (E3), or an
      existential of the lemma of the schedules
      (`∃ u_t ∈ Icc (u_m + 5 * Δ / 8) (u_m + 3 * Δ / 4), s u_t = s₀`),
      not a fixed constant (approving review of #12861).
    - The cylinders, the axis radius and the standard leaves: the
      conjuncts of `exists_gradualJoinFamily_bounds`. They cover
      `{p | γ ^ 2 ≤ t p ∨ (1 + γ) ^ 2 ≤ s p}`, as the hand-over of
      #12566 needs, and `J u 0 ≤ 2 * δ₀ ^ 2` gives the inequality of
      step 3 of the route of `exists_modelSurround` for every `u ≤ 2`,
      as *Near the axis* in the item of `M` does.
  - *The level function.* One application of
    `IsMarginLeafFamily.exists_shapeLevel` to the first conjunct, with
    `u₁ = u_m`, `u₂ = ℓ̂₁ ^ 2`, `r₁ = γ` and the constants there. Take
    `T u s = J u 0 ^ 2`, constant in `s`, and `σ = u_m / 81`.
    - *`hρT`*: `R ^ 2 < σ` gives `R < √u_m / 9 ≤ √u / 9`, so the
      cylinder conjunct gives `J u R = J u 0`.
    - *`hT`*: on `Icc u_m (ℓ̂₁ ^ 2) ×ˢ Ioo (-σ) σ`, `T u s` equals
      `J u (√u_m / 10) ^ 2`, smooth there by `contDiffOn`
      (`ContDiffOn.congr`).
    - *`hTc`* and *`hT₀`*: `0 < T` by `pos`; the derivatives in `s`
      vanish, so the third condition reads `0 < 1` and `hT₀` reads
      `0 ≤ 1 - 2 * γ ^ 2 / 13`; and
      `∂T/∂u = 2 * J u 0 * ∂J/∂u (u, 0) < 0` by `deriv_label_neg`.
    - *The other hypotheses*: `0 < γ ^ 2 / 13 ≤ 1 / 2`, `0 < γ ^ 2 / C`,
      `1 ≤ 2 / γ`, and `1 ≤ B`, as `C ≥ 1`, `γ ≤ 1 / 100`, `a ≤ 1`,
      `Δ ≤ 1` and `u_c < 1`.

    It gives `H` with `H (R ^ 2, J u R ^ 2) = -u` on every leaf, and at
    the points of the leaves `u ∈ Ioo u_m (ℓ̂₁ ^ 2)`: smoothness,
    `0 < Hₜ`, `Hₛ ≤ 0`, `IsLeviPosShapeLevelAt`, the margin
    `γ ^ 2 / 13`, and where `J ≤ γ`,
    `t * Hₜ ∈ Icc (1 / (2 * a₁)) (C / (2 * γ ^ 2))` and the bound
    `48 * B / γ ^ 2 * Hₜ` on the second derivatives. On the cylinders,
    `H = -u` at `t = J u 0 ^ 2` for `s < u_m / 81`; on the standard
    parts, `H = 64 * t - s`. One application serves the join, so the
    level function has no building issue of its own: the building issue
    of `exists_modelSurround_margin` (14d8) applies the lemma once, to
    the family glued from the whole chain (*One level function for the
    whole chain (#13182)*).
    - *The end leaves.* The lemma gives smoothness of `H` only on the
      open range of labels of the family it is applied to, so the labels
      of the join alone cover neither the leaf `u_m` nor the leaf
      `ℓ̂₁ ^ 2`. Each lies in an overlap of labels with the neighbouring
      family, on which the two families are equal as functions of `R`.
      The glued family of *One level function for the whole chain
      (#13182)* is cut inside each of these overlaps, so the one `H` of
      that item is smooth on both leaves.
      - At `u_m`: `J u = gradualFamily δ₀ α γ ℓ u_c u` on
        `Ioc 0 (u_m + Δ / 2)` (*The end at `u_m`*), and
        `gradualFamily` does not involve `u_m`. So the chain applies
        `exists_gradualFamily_margin` with `u_m + Δ / 2` in place of
        `u_m`: `u_m + Δ / 2 < u_e ≤ ℓ̂₀ ^ 2`,
        and `2 * δ₀ * log ((u_m + Δ / 2) / u_c) ≤ 1` by the hypothesis
        `2 * δ₀ * log (1 / u_c) ≤ 1` of the join, as `u_m + Δ / 2 < 1`.
        The constants of `M` change only through `u_m`, by at most a
        factor `2` in `a₀` and `log (1 / u_c)` in `B`. `M` is then a
        family on `Icc u_c (u_m + Δ / 2)`, whose open range contains
        `u_m`, equal to the join on `Ioo u_m (u_m + Δ / 2)`, where the
        cut label `c₃` lies. This is the second argument that the
        approving review of #12779 asks for: `t * Hₜ = u` on the
        cylinders of the leaf `u_m` is what the item of `M` states on the
        larger range, and it holds for the one `H` (*What the items of
        the families say of their `H`* in #13182).
      - At `ℓ̂₁ ^ 2`: on `Icc u_s 1`, `J u` is the leaf `ϖ₀ u` of
        `bendSqrtFamily δ₀' α γ ℓ` (*The end at `ℓ̂₁ ^ 2`*), the `S` of
        the chain, which the glued family reads through `ϖ₀` by
        `IsMarginLeafFamily.comp`. `exists_bendSqrtFamily_margin` states
        `S` on `Icc 0 u₂` with `w₁ < u₂`, and `w₁ > 0` (*The choice*), so
        the open range of `S ∘ ϖ₀` contains `ℓ̂₁ ^ 2`. The join equals
        `S ∘ ϖ₀` on `Ioo u_s (ℓ̂₁ ^ 2)`, as `ϖ₀ u_s > 0`, and the cut
        label `c₄` lies there. No level function is relabelled.
      The points with `s < 0` near the axis of a cut leaf need no
      agreement, as the families are glued and not their level functions.
  - *What the chain takes from the join.*
    - *The second product.* The second interval of the level lemma is
      item 5 of *What the margin needs on these leaves (#12586)* for the
      join: where `J ≤ γ`, `P` lies in an interval whose ends have the
      ratio `(1 + 2 / γ) ^ 2 * a₁ / a₀`, a corollary of the interval of
      `t * Hₜ` and `0 ≤ ∂J/∂R ≤ 2 / γ`. No step of the route of #12632
      uses it (its item 7), and the join has no points of the criterion
      of *A margin of `Ψ` by itself where `P` is small (#12592)*, as
      neither `M` nor `S` has: the route reads the margin at each point
      alone.
    - *Items 2 and 3 of the route (#12632).* On every leaf of the join
      up to `r = γ`: `c = ρ * ρ' / R ≤ G ^ 2 = 4 / γ ^ 2`, and
      `Λ ≤ 4 * (1 + G ^ 2) + 96 * G ^ 2 * B`, at most a fixed multiple
      of `B / γ ^ 2`. So the margin `ε / max Λ (6 * |c| + 3)` on the
      complex tangencies of the levels is at least `γ ^ 4 / (C' * B)`
      for an absolute `C'`, at every point of the join in `H γ`.
    - *The conditions that make it a power of `γ`.* `B` is a power of
      `1 / γ` once each factor is: `1 + log (1 / u_c) ≤ C'' / γ` with
      `u_c` a power of `γ` (*The ends* in the item of `M`);
      `1 / Δ ≤ 1 / (γ ^ N * u_m) < 1 / (γ ^ N * u_c)`; `1 / a`, as
      `a ≥ (ℓ̂₁ - ℓ̂₀) / ℓ̂₁ ≥ η * (1 - exp (-α * γ ^ 2 * w₁)) / 2`, once
      `α * w₁` is bounded below by a power of `γ`; `1 + μ`, once
      `log (1 / δ₀)` is at most a power of `1 / γ`, with
      `δ₀' = u_c * δ₀ ^ 2 / 20`; and `ℓ ≤ 2`. These are conditions on
      the choices of `ℓ`, `δ₀`, `α` and `w₁` that #12568 makes; the
      hypothesis on `δ₀` asks only an upper bound, so it allows them.
  - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33 and
    4.34: the leaves of the model handle, whose margins Proposition 4.30
    reads off their shapes. The join's statement as a family of the
    chain, its bounds in the scale of the speed at the point and the
    overlaps at its end leaves are this design's.
  - *Building issues*, in order, after those of *The join `M`–`S`
    (#12797)*, each with its blockers; each repeats the credit of
    *Sources* above.
    - The speeds of the join where `J ≤ γ`: `u * h ≥ γ ^ 2 / C`, from
      the margins of *The leaves move inwards* on each piece, and the
      upper bound `a₁`, by *Where each clause comes from* above
      (`Surround/GradualJoin/Motion.lean`), about 300 lines, blocked by
      the building issue of `∂J/∂u < 0` of *The join `M`–`S` (#12797)*
      and by the building issue of `exists_bendSqrtFamily_margin`
      (#12587).
    - (E1) and (E2): the second derivatives of `J` in `u` and in `u`
      and `R` off the crossings, on the open sets where `J` is `𝓛` or
      `𝓢`, and on the standard part, in a new file
      `Surround/GradualJoin/Label.lean`, about 400 lines, blocked by the
      first, by the building issues of the schedules and of
      `gradualJoinFamily` of *The join `M`–`S` (#12797)*, by the first
      building issue of #12673 (the second derivatives of a dilated
      family) and by the building issue of `exists_gradualProfile_bounds`
      ((D1)–(D3) and the motion in `v`). If it runs past 400 lines, (E2)
      becomes an issue of its own after it.
    - (E3): the same bounds at the crossings, by
      `iteratedDeriv_two_smoothedMin_weighted` in `u` and the width term,
      with the ratio `r` of the speeds at each crossing and the window of
      `t_c` as a hypothesis or an existential (same file), about 350
      lines, blocked by the second, by the first building issue of the
      join `M`–`S` (the smoothed minimum in its width) and by the
      building issue of the bound `C / w` on the second derivatives of
      the smoothed minimum in the width and the two arguments (#12886).
    - `exists_gradualJoinFamily_margin`
      (`Surround/GradualJoin/Margin.lean`), by *Where each clause comes
      from* above, about 200 lines, blocked by the first three, by the
      building issue of `exists_gradualJoinFamily_bounds` and by the
      building issue of `IsMarginLeafFamily` (#12587).

  *One level function for the whole chain (#13182).* The chain makes one
  application of `IsMarginLeafFamily.exists_shapeLevel`, to a single family
  that is `N`, the join `N`–`M`, `M`, the join `M`–`S` and `S` in turn, cut
  at one label inside each overlap, with one `T` and the common
  `σ₀ = u₀ / 256`. The families are glued, not their level functions, so
  nothing has to agree off the leaves.
  - *Why this route.* The `H` of an application is `-u` on the leaf `u`,
    but at `s < 0` near the axis it is the level function over `s` on a
    strip that the proof of `exists_contDiff_shapeLevel_overR_overS`
    chooses (`ContDiffOn.exists_pos_forall_deriv_uncurry_neg`), and its
    statement says nothing there. Two other routes were weighed.
    - A cut-off between two level functions, `H₁ + χ (-H₁) * (H₂ - H₁)`
      with `χ` a step across the switch label. `H₂ - H₁` vanishes on
      `s ≥ 0` near a switch leaf, so its 2-jet vanishes there and the
      glued function has the 2-jet of `H₁` or `H₂` at every point of a
      leaf. This needs that jet argument, a cut-off at each of the four
      switches, an `H` known to be smooth on a neighbourhood of a whole
      band of leaves, and for `S` the label change
      `-(sqrtBendLabel α γ ℓ (-H_S)) ^ 2` of a level function, whose
      second derivatives gain a term `g'' * DH ⊗ DH` that the bound of
      the level lemma does not cover as stated.
    - A level lemma that also states `H (s, T u s) = -u` on a strip
      `s ∈ Ioo (-e) 0`. Two applications whose `T` agree on an overlap of
      labels would then agree on a neighbourhood of each of its leaves.
      This changes the statement of a lemma that is already proved, and
      still needs the four switches of `H`.
    One application needs neither: every clause of `IsMarginLeafFamily`
    and every hypothesis of the level lemma on `T` is local in the label,
    a statement about the family or `T` near one label, so it passes to a
    family glued along an open overlap where the two families are equal. Each
    family's item already proves these clauses and hypotheses on its
    own labels.
  - *How many applications.* One in all. The applications that the items
    of `N`, `M`, `S` and the two joins describe are not made; their checks
    of `hT`, `hρT`, `hTc` and `hT₀` are the checks of the one application
    on their labels. The join `M`–`S` needs no application of its own, and
    no family needs a level function of its own.
  - *The glued family.* With the cut labels
    `c₁ ∈ Ioo u₀ u₂`, `c₂ ∈ Ioo u_c u_M`, `c₃ ∈ Ioo u_m (u_m + Δ / 2)` and
    `c₄ ∈ Ioo u_s (ℓ̂₁ ^ 2)`, the switch labels of the items of the joins,
    `ρ_ch` is `rampFamily A_J` up to `c₁`, `gradualRampFamily … u_c` up to
    `c₂`, `gradualFamily δ₀ α γ ℓ u_c` up to `c₃`, `gradualJoinFamily …`
    up to `c₄`, and `bendSqrtFamily δ₀' α γ ℓ ∘ ϖ₀` past it, each step an
    `if u ≤ cᵢ then … else …`. The families it joins are those of their
    items: `N` on `Icc u₁ u₂`, the join `N`–`M` on `Icc u₀ u_M`, `M` on
    `Icc u_c (u_m + Δ / 2)` (`exists_gradualFamily_margin` at
    `u_m + Δ / 2`, *The end leaves* of the join `M`–`S`), the join `M`–`S`
    on `Icc u_m (ℓ̂₁ ^ 2)`, and `S` read through `ϖ₀` on the labels `u`
    with `ϖ₀ u ∈ Icc 0 u₂`, up to `u₃ = sqrtBendLabel α γ ℓ u₂ ^ 2`. On
    each overlap the two are equal as functions of `R`, which is how the
    items of the joins state their ends (`J u = rampFamily A_J u`,
    `J u = gradualFamily δ₀ α γ ℓ u_c u`,
    `J u = bendSqrtFamily δ₀' α γ ℓ (ϖ₀ u)`). After `IsMarginLeafFamily.mono`
    brings the five statements to common constants (`r₁ = γ`, the least
    `ε` and `a₀`, the largest `a₁`, `G` and `B`), four uses of
    `IsMarginLeafFamily.piecewise` give
    `IsMarginLeafFamily ρ_ch u₁ u₃ γ ε a₀ a₁ G B`. The values of these
    constants in powers of `γ` are those of the next item (#13183),
    `S ∘ ϖ₀` included.
  - *The one `T`.* `T u s = if u ≤ c₁ then rampLeafSq A_J u s else ρ_ch u 0 ^ 2`.
    - `hρT` with `σ₀ = u₀ / 256`: up to `c₁` it holds at every `R` by the
      definition of `rampFamily`; past `c₁` every leaf is a cylinder for
      `R ^ 2 < σ₀`, by the cylinder conjuncts of the join `N`–`M`
      (`u₀ / 256`), of `M` (`u_c / 256`), of the join `M`–`S`
      (`u_m / 81`) and of `S` (`R ≤ ℓ`, with `ℓ ≥ 1`), as `u₀ < u_c < u_m`.
    - `hT`: `contDiffOn_uncurry_ite_le_of_eqOn` with the overlap
      `Ioo u₀ u₂`. There `rampLeafSq A_J u s = A_J - u / 128`, which is
      `rampFamily A_J u 0 ^ 2`, for every `s ≤ p u`, and
      `p u ≥ u / 2 > σ₀`, so the two pieces agree on
      `Ioo u₀ u₂ ×ˢ Ioo (-σ₀) σ₀`. `rampLeafSq A_J` is smooth, and past
      `u₀` the second piece is `ρ_ch u R₀ ^ 2` for a fixed `R₀` with
      `0 < R₀ ^ 2 < σ₀`, smooth by the first clause of the glued family.
    - `hTc` and `hT₀` at a label up to `c₁` are those of the item of `N`
      (`σ₀ < A_J`, as `u₀ < u₂ ≤ 64 * A_J`); past `c₁`, `T u` is constant
      in `s`, so they read `0 < ρ_ch u 0`, `0 < 1`, `0 ≤ 1 - 2 * ε` and
      `∂T/∂u = 2 * ρ_ch u 0 * ∂ρ_ch/∂u (u, 0) < 0`, from `pos` and
      `deriv_label_neg` at `R = 0`. In both cases `∂T/∂u` is read on the
      piece that `T` equals near `u`, by `Set.EqOn.eventuallyEq_ite_le_left`
      and `Set.EqOn.eventuallyEq_ite_le_right`.
  - *What the one `H` gives.* `H (R ^ 2, ρ_ch u R ^ 2) = -u` for
    `u ∈ Icc u₁ u₃` and `R ≥ 0`, and at every point `q` of a leaf
    `u ∈ Ioo u₁ u₃`, `R ≥ 0`: `ContDiffAt ℝ ∞ H q`, `0 < Hₜ`, `Hₛ ≤ 0`,
    `IsLeviPosShapeLevelAt H q`, `IsShapeLevelMarginAt ε H q`, and where
    `ρ_ch u R ≤ γ` the bound `12 * G ^ 2 * B * Hₜ` on
    `R ^ 2 * |Hₛₛ| + 2 * R * ρ_ch u R * |Hₛₜ| + ρ_ch u R ^ 2 * |Hₜₜ|`,
    with the interval of `t * Hₜ`, which item 7 of *The route past the
    points of slope one (#12632)* keeps. These are the
    properties that items 2 and 3 of that route take for
    `exists_modelSurround_margin`. The region is the union of these
    leaves: it contains every leaf of the open range of each of the five
    families, and the leaves at the cut labels and at the ends of the
    overlaps as well, so it covers at least what five applications would.
    The leaf `1` is inside it (*The leaf `1` and the inner edge*). Far
    out `ρ_ch` is standard with its own label, so `H = 64 * t - s` on the
    standard parts and no label change of `H` is needed for `S`.
  - *What the items of the families say of their `H`.* The value of `H` at
    the points of the leaves is `-u`, and near a point of a leaf with
    `R > 0` the leaves of nearby labels fill a neighbourhood, so there `H`
    is the same function as the `H` of any one family whose open range
    holds the label. At `R = 0` its derivatives are the limits of those at
    `R > 0`, as `H` is smooth there. So what those items state of their
    `H` on their leaves, such as `t * Hₜ = u` on the cylinders of `M`,
    holds for this `H`.
  - *The general lemmas.* In `Surround/MarginLeafFamily.lean`, beside
    `IsMarginLeafFamily.exists_shapeLevel`:

    ```
    theorem IsMarginLeafFamily.piecewise {ρ₁ ρ₂ : ℝ → ℝ → ℝ}
        {u₁ u₂ u₃ u₄ c r₁ ε a₀ a₁ G B : ℝ}
        (h₁ : IsMarginLeafFamily ρ₁ u₁ u₃ r₁ ε a₀ a₁ G B)
        (h₂ : IsMarginLeafFamily ρ₂ u₂ u₄ r₁ ε a₀ a₁ G B)
        (heq : EqOn ρ₁ ρ₂ (Ioo u₂ u₃)) (hc : c ∈ Ioo u₂ u₃) :
        IsMarginLeafFamily (fun u ↦ if u ≤ c then ρ₁ u else ρ₂ u) u₁ u₄ r₁ ε a₀ a₁ G B

    theorem IsMarginLeafFamily.comp {ρ : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ}
        {u₁ u₂ v₁ v₂ r₁ ε a₀ a₁ G B b₀ b₁ κ : ℝ}
        (hF : IsMarginLeafFamily ρ u₁ u₂ r₁ ε a₀ a₁ G B) (ha₀ : 0 < a₀)
        (hψ : ∀ v ∈ Icc v₁ v₂, ContDiffAt ℝ ∞ ψ v) (hψm : MapsTo ψ (Icc v₁ v₂) (Icc u₁ u₂))
        (hb₀ : 0 < b₀) (hψ' : ∀ v ∈ Icc v₁ v₂, deriv ψ v ∈ Icc b₀ b₁)
        (hκ : 0 ≤ κ) (hψ'' : ∀ v ∈ Icc v₁ v₂, |iteratedDeriv 2 ψ v| ≤ κ) :
        IsMarginLeafFamily (ρ ∘ ψ) v₁ v₂ r₁ ε (b₀ * a₀) (b₁ * a₁) G
          (B + κ / (b₀ ^ 2 * a₀))
    ```

    - `piecewise`: at a label up to `c` the glued family is `ρ₁` near
      it, as `c < u₃`, and past `c` it is `ρ₂` near it, as `u₂ < c`
      (`Set.EqOn.eventuallyEq_ite_le_left`, `_right`); at one label it is
      `ρ₁ u` or `ρ₂ u` itself, so the clauses in `R` need nothing, and
      those with a derivative in the label pass by
      `Filter.EventuallyEq.deriv_eq`. The first clause is
      `contDiffOn_uncurry_ite_le_of_eqOn`. No order of `u₁ … u₄` is
      assumed.
    - `comp`, the relabelling of a family, used once, for `S` with
      `ψ = ϖ₀`. With `h` the speed of `ρ` at `(ψ v, R)`, the speed of
      `ρ ∘ ψ` is `ψ' * h`; `∂²(ρ ∘ ψ)/∂v² = ψ' ^ 2 * ρ_uu + ψ'' * ρ_u`,
      whose second term is at most `κ * h * ρ ≤ κ / (b₀ ^ 2 * a₀) * (ψ' * h) ^ 2 * ρ`
      where `h ≥ a₀`; `∂²(ρ ∘ ψ)/∂v∂R = ψ' * ρ_uR`; and the clauses in `R`
      alone are those of `ρ`. Near `v` the label derivative of the
      composite is `ψ'` times that of `ρ` at `ψ v`, also where `ρ` is
      not differentiable in the label, as `ψ` is a local diffeomorphism
      there and both sides are then `0`. For `ϖ₀`, the inverse of
      `φ w = sqrtBendLabel α γ ℓ w ^ 2`, `ϖ₀' = 1 / φ' (ϖ₀ u)` and
      `ϖ₀'' = -φ'' (ϖ₀ u) / φ' (ϖ₀ u) ^ 3`, from the API of `ϖ₀` (the
      first building issue of *The join `M`–`S` as a family of the chain
      (#12794)*), give `b₀`, `b₁` and `κ`, and the next item (#13183)
      bounds the rise of `B` by `κ / (b₀ ^ 2 * a₀)`.
    - In `Analysis/Calculus/ContDiff/Piecewise.lean`, beside
      `contDiffOn_ite_le_of_eqOn`, its form for a function of the label
      and a second variable, cut in the label, for `F` a normed space:

      ```
      theorem contDiffOn_uncurry_ite_le_of_eqOn {n : WithTop ℕ∞} {f g : ℝ → F → E}
          {a m b : ℝ} {s : Set (ℝ × F)}
          (hg : ContDiffOn ℝ n (Function.uncurry g) (s ∩ Iio b ×ˢ univ))
          (hf : ContDiffOn ℝ n (Function.uncurry f) (s ∩ Ioi a ×ˢ univ))
          (hfg : EqOn (Function.uncurry f) (Function.uncurry g) (s ∩ Ioo a b ×ˢ univ))
          (hm : m ∈ Ioo a b) :
          ContDiffOn ℝ n (Function.uncurry fun u ↦ if u ≤ m then g u else f u) s
      ```

    The two lemmas that the approving review of #12938 suggested, the
    agreement of two level functions on shared leaves and the label
    change of `H_S`, are not needed on this route: the families agree,
    and `S` is relabelled before the level lemma.
  - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33 and
    4.34: one foliation of the model handle by leaves with margins, and
    one function whose levels they are. Building them as one family glued
    from five, with one application of the level lemma, is this design's.

  *The bounds across the chain (#13183).* The lower bound on the margin
  `ε` and the upper bounds on `G` and `B` by powers of `γ` that item 3
  of *The route past the points of slope one (#12632)* asks of the
  five families of the chain, and the lower bound on the ratio
  `ε / max Λ (6 * |c| + 3)` of its item 2 that follows, at every point
  of every leaf of the chain in `H γ`. No new declaration: the building
  issue of `exists_modelSurround_margin` (14d8) reads the constants off
  the five statements below, brings them to common ones with
  `IsMarginLeafFamily.mono`, and takes `Λ` from the last conjunct of
  `IsMarginLeafFamily.exists_shapeLevel`.
  - *What each statement gives.* Labels are those of the chain, the leaf
    `u` being the level `64 * t - s = -u` far out; `C` stands for the
    absolute constant of each statement, and `ℓ̂₀`, `ℓ̂₁`, `A_J`, `Δ`
    are as in the items of the families.
    - `N = rampFamily A_J` on `Icc u_b u₂`, by
      `isMarginLeafFamily_rampFamily`: `ε = 1 / 3`, `G = 1`,
      `B = 64 * γ ^ 4 / A_J ^ 2`.
    - The join `N`–`M` on `Icc u₀ u_M`, by
      `exists_gradualRampFamily_margin`, whose `N₀` is written `N_J`
      here: `ε = γ ^ 2 / 13`, `G = 2 / γ`,
      `B = C * (1 + log (u_m / u_c)) * (1 + γ ^ 4 / A_J ^ 2) / γ ^ N_J`.
      Its labels with `τ u > τ_H` are leaves of `rampFamily A_J` on
      positive labels, whose bound `C * γ ^ 4 / A_J ^ 2` of
      `exists_isMarginLeafFamily_rampFamily_of_pos` this `B` contains.
    - `M` on `Icc u_c (u_m + Δ / 2)`, by `exists_gradualFamily_margin`
      with `u_m + Δ / 2` in place of `u_m`, as *The end leaves* of the
      item of #12794 applies it: `ε = γ ^ 2 / 13`, `G = 2 / γ`,
      `B = C * (1 + log ((u_m + Δ / 2) / u_c)) / γ ^ 9`.
    - The join `M`–`S` on `Icc u_m (ℓ̂₁ ^ 2)`, by
      `exists_gradualJoinFamily_margin`, whose `N` is written `N_Δ`
      here, the exponent of its hypothesis `γ ^ N_Δ * u_m ≤ Δ`:
      `ε = γ ^ 2 / 13`, `G = 2 / γ`,
      `B = C * ℓ ^ 2 * (1 + μ) ^ 2 * (1 + log (1 / u_c)) /
      (γ ^ (2 * N_Δ + 9) * a ^ 2 * Δ ^ 2)`, with `a = log (ℓ̂₁ / ℓ̂₀)` and
      `μ = log (δ₀ / δ₀')` as there.
    - `S = bendSqrtFamily δ₀' α γ ℓ` on `Icc 0 w₂` in its own label `w`,
      by `exists_bendSqrtFamily_margin`: `ε = γ ^ 2 / 13`, `G = 2 / γ`,
      `B = C / (γ ^ 8 * ℓ ^ 4)` and `a₀ = α * γ ^ 4 * ℓ ^ 2 / 70`. The
      chain takes it in its own labels, as `S ∘ ϖ₀` on the labels `u`
      with `ϖ₀ u ∈ Icc 0 w₂`, by `IsMarginLeafFamily.comp` with
      `ψ = ϖ₀` (*One level function for the whole chain (#13182)*),
      which keeps `ε` and `G` and gives `B + κ / (b₀ ^ 2 * a₀)`. With
      `φ w = sqrtBendLabel α γ ℓ w ^ 2`, `ℓ̂ = ℓ * (1 - η * q)` and
      `q w = exp (-α * γ ^ 2 * w)`:
      - `ℓ̂' = α * γ ^ 2 * ℓ * η * q` and `ℓ̂'' = -α * γ ^ 2 * ℓ̂'`, so
        `φ' = 2 * ℓ ^ 2 * η * α * γ ^ 2 * q * (1 - η * q)` and
        `φ'' = 2 * ℓ̂' * (ℓ̂' - α * γ ^ 2 * ℓ̂)`. As `η * q ≤ 1 / 100`
        (`ℓ̂ ≥ 99 * ℓ / 100`), `|ℓ̂' - α * γ ^ 2 * ℓ̂| ≤ α * γ ^ 2 * ℓ̂`,
        so `|φ''| ≤ α * γ ^ 2 * φ'`.
      - On `Icc 0 w₂`, `q ≥ exp (-α * γ ^ 2 * w₂) ≥ √(7 / 8)` by
        `2 * α * γ ^ 2 * w₂ ≤ log (8 / 7)`, so `φ'` lies in
        `Icc (7 / 4 * m) (2 * m)` with `m = ℓ ^ 2 * η * α * γ ^ 2 > 0`.
      - So `ϖ₀' = 1 / φ' (ϖ₀ u)` lies in `Icc b₀ b₁` with
        `b₀ = 1 / (2 * m)` and `b₁ = 4 / (7 * m)`, and
        `|ϖ₀''| = |φ'' (ϖ₀ u)| / φ' (ϖ₀ u) ^ 3 ≤ α * γ ^ 2 / φ' (ϖ₀ u) ^ 2`
        is at most `κ = α * γ ^ 2 * b₁ ^ 2`.
      - Then `κ / (b₀ ^ 2 * a₀) = 4480 / (49 * γ ^ 2 * ℓ ^ 2)`, at most
        `92 / γ ^ 2`, as `ℓ ≥ 1`: `α` and `η` cancel. So `S ∘ ϖ₀` has
        `ε = γ ^ 2 / 13`, `G = 2 / γ` and
        `B ≤ C / γ ^ 8 + 92 / γ ^ 2 ≤ (C + 92) / γ ^ 8`.

    Where two families share a label they share the leaf (*The labels
    of the chain* in the item of #12796, *The end leaves* in that of
    #12794), and either bound serves on it.
  - *Up to which height.* All five statements take `r₁ = γ`, so their
    clauses, and the conjuncts of the level lemma that ask `ρ ≤ r₁`,
    hold at every point of their leaves in `H γ`: they are the clauses
    of #12551, up to `r = γ`, for every family. The chain's levels are
    its leaves only below the height `√t₁` (*The region of the
    families, and a chain (#12566)*). Above it they are levels of
    `G t - s`, and above `γ_e` of `Ψst`, where `Ψ` is strictly
    plurisubharmonic by itself (item 2 of #12586) and its margin there
    restricts to the complex tangencies (item 3 of #12632); this item
    gives nothing there. So the building issue uses the bounds below
    only up to `√t₁`, and none of them involves `t₁`: wherever #12568
    puts it, they hold on the part of each leaf below it.
  - *The conditions.* Each `B` above is a power of `1 / γ` under the
    conditions that the items of #12796 (*When it is a power of `γ`*)
    and #12794 (*The conditions that make it a power of `γ`*) name,
    stated here with exponents. #12568 keeps them when it fixes `u_c`,
    `δ₀`, `α`, `w₁` and the `μ` and `γ_e` of `gradualRampProfile`.
    1. `γ ^ n_c ≤ u_c` for some `n_c : ℕ`. As `u_c ≤ 4 * γ ^ 2` and
       `γ ≤ 1 / 100`, `n_c ≥ 2`. Then `1 + log (1 / u_c) ≤ (1 + n_c) / γ`,
       by `log (1 / γ) ≤ 1 / γ`, and it bounds `1 + log (u / u_c)` for
       every `u ≤ 1`, among them `u_m` and `u_m + Δ / 2 < 1`.
    2. `u_c ≤ C_A * A_J` for an absolute `C_A`: the item of #12796 gives
       `A_J ≥ u_c * exp (-ε * τ_B) / 128`, with `ε * τ_B` absolute once
       `μ` and `γ_e` are. Then `γ ^ 4 / A_J ^ 2 ≤ C_A ^ 2 * γ ^ (4 - 2 * n_c)`,
       and `1 + γ ^ 4 / A_J ^ 2 ≤ (1 + C_A ^ 2) / γ ^ (2 * n_c - 4)`.
    3. `log (1 / δ₀) ≤ 1 / γ ^ n_δ` for some `n_δ`; the hypothesis on
       `δ₀` gives `log (1 / δ₀) ≥ 26 / (25 * γ ^ 2)`, so `n_δ ≥ 2`. With
       `δ₀' = u_c * δ₀ ^ 2 / 20`, `1 + μ = 1 + log (20 / (u_c * δ₀))`,
       at most `(5 + n_c) / γ ^ n_δ`.
    4. `γ ^ n_a ≤ a` for some `n_a`, which holds once `α * w₁` is bounded
       below by a power of `γ` (the item of #12794).

    With `ℓ ≤ 2` and `1 / Δ ≤ 1 / (γ ^ N_Δ * u_m) ≤ 1 / γ ^ (N_Δ + n_c)`,
    the bounds `B ≤ C' / γ ^ n` hold with `C'` depending on `n_c` and
    `C_A` only, and `n` equal to `2 * n_c - 4` on `N`,
    `N_J + 2 * n_c - 3` on `N`–`M`, `10` on `M`,
    `4 * N_Δ + 2 * n_δ + 2 * n_a + 2 * n_c + 10` on `M`–`S` and `8` on
    `S ∘ ϖ₀`, whose `C'` is `C + 92`.
  - *The worst exponents.* Let `N_B` be the largest of these five
    exponents and `C_B ≥ 1` the largest of the five `C'`, that of
    `S ∘ ϖ₀` among them: the one application of the level lemma takes
    the common `B`, so the rise of `B` on `S ∘ ϖ₀` reaches `Λ` on every
    family, not only on `S`. As
    `γ ^ 2 / 13 ≤ 1 / 3` and `1 ≤ 2 / γ`, `IsMarginLeafFamily.mono`
    gives, for each family on its labels in the chain (`S ∘ ϖ₀` for `S`)
    and with its own speeds,
    `IsMarginLeafFamily ρ u₁ u₂ γ (γ ^ 2 / 13) a₀ a₁ (2 / γ) (C_B / γ ^ N_B)`.
    So on every leaf of the chain: `ε ≥ γ ^ 2 / 13`, `G ≤ 2 / γ` and
    `B ≤ C_B / γ ^ N_B`.
  - *The ratio on every family*, whose level function is the one `H`
    of the level lemma applied to the glued family of *One level
    function for the whole chain (#13182)*, `S ∘ ϖ₀` in place of `S`.
    At `R > 0`,
    `0 ≤ c = ρ * ρ' / R ≤ G ^ 2 = 4 / γ ^ 2` (`hF.deriv_nonneg`,
    `hF.mul_deriv_le`), and at `R = 0` by continuity, as `H` is `C¹`
    and `0 < Hₜ` there. The last conjunct of the level lemma holds at
    every `R ≥ 0`, so
    `Λ ≤ 4 * (1 + 4 / γ ^ 2) + 384 * C_B / γ ^ (N_B + 2) ≤
    404 * C_B / γ ^ (N_B + 2)`, and `6 * |c| + 3 ≤ 27 / γ ^ 2` is below
    that. So `ε / max Λ (6 * |c| + 3) ≥ γ ^ (N_B + 4) / (5252 * C_B)`.
    `S` is treated as the others: no level function is relabelled, so
    `D²Ψ` gains no term in `DΨ ⊗ DΨ`, and the bound reads neither the
    interval of `t * Hₜ` nor that of `P`.
  - *What the margin gets from the leaves.* At every point of `H γ` on
    a leaf of the chain, below `√t₁`, the margin of item 1 of #12632
    holds with `c = 1 / (5252 * C_B)` and `N = N_B + 4`, both fixed
    by the exponents `N_J`, `N_Δ`, `n_c`, `n_δ`, `n_a` and the
    constants of the statements. `C` and `N` of
    `exists_modelSurround_margin` are then the worse of these and of
    the parts of `H γ` that are not leaves of the chain (inside the
    leaf `u₃`, outside the leaf `u_b`, above `√t₁`), which other
    items bound. Nothing else is needed:
    - not the interval of `P` (item 5 of #12586), which the level lemma
      states and the items of `S` (*What the chain takes from `S`*), of
      the join `N`–`M` (*Item 5 of #12586*) and of the join `M`–`S`
      (*The second product*) still offer: item 7 of #12632 drops it;
    - not the criterion of #12592, nor the density condition, `K` or
      `K'` (item 2 of #12632);
    - not the speeds `a₀`, `a₁`, except `a₀` of `S`, which enters the
      `B` of `S ∘ ϖ₀`;
    - not the interval of `t * Hₜ`, which the level lemma states and
      item 7 of #12632 keeps.
  - *The `a` of `exists_modelSurround_margin`.* None of the five
    statements and none of the conditions involves it, so these bounds
    hold for every `a` and the chain carries it, as the approving
    review of #12580 asks to settle: it enters only through the
    hand-over by `G` (#12587, #12568). The `a` of the join `M`–`S` is
    `log (ℓ̂₁ / ℓ̂₀)`, another number.
  - *Sources.* `CieliebakEliashberg2012`, §4.7, Propositions 4.33 and
    4.34: the leaves of the model handle, with a margin of order
    `γ ^ 6` on each. The exponents across the chain and the bound on
    `S ∘ ϖ₀` are this design's.

  *Whether `M` exists (#12624).* No. For `γ` small enough, given the
  powers involved, no family of leaves with the labels of the chain meets
  item 7 of *A margin of `Ψ` by itself where `P` is small (#12592)*: the
  bounds of its item 4 at every point with `P < γ ^ N₀ * P_e` cannot
  hold together. The failure sits on the segment from a point `Z` down
  to the bottom of `M` at fixed `s`. It uses nothing about the spacing
  of the leaves there, so no spacing meets item 6, and `M` has no leaves
  to give. Below, `j` is the power with `ζ ≤ γ⁻¹ ^ j` at the points of
  the criterion (item 4), and `Θ = t * Hₜ` at fixed `s`.
  - *Signs.* `c = -Hₛ / Hₜ ≥ 0`, as `Hₛ ≤ 0` and `0 < Hₜ`
    (`IsMarginLeafFamily.exists_shapeLevel`; over `R`, `c = ρ * ρ' / R`
    with `hF.deriv_nonneg`). With `0 ≤ ε'` this gives `e ≤ 1 / 2`, so the
    hypothesis `0 ≤ e + ξ₂` of `mul_norm_sq_le_re_leviForm_comp_shape`
    gives `1 + ξ₂ ≥ 1 / 2`. And `√s * c = √t * ζ`, so
    `P = Θ * (1 + ζ) ^ 2`.
  - *Growth in `t`.* `d (log Θ) / d (log t) = 1 + ξ₂` at fixed `s`.
    So on a segment `{s = s₀}`, `t ∈ Icc t' t₀`, all of whose points
    are points of the criterion, `Θ t ≤ Θ t₀ * (t / t₀) ^ (1 / 2)`, and
    the labels of the leaves crossing it span
    `∫ Hₜ dt = ∫ Θ d(log t) ≤ 2 * Θ t₀`. This is item 6 with
    `ν = -1 / 2`. Every point of the criterion, whatever its `ξ₂`, has
    `1 + ξ₂ ≥ 1 / 2`, so letting points with `ξ₂ < ν` alternate with
    the others gives nothing.
  - *Not only this criterion.* A margin `ε' * Hₜ * ‖v‖ ^ 2` of `Ψ` by
    itself, `0 < ε'`, forces a bound of the same kind. If `m ≠ 0`, take
    `p` with `p.1` real and `v = (0, p.2)`. On the line
    `λ ↦ (p.1, λ • p.2)`, `Ψ` is `H (s, ‖λ‖ ^ 2 * t)`, so
    `(leviForm Ψ p v v).re = Hₜ * (1 + ξ₂) * ‖v‖ ^ 2` and
    `1 + ξ₂ ≥ ε'`. If `2 ≤ k`, take `p.1 = x + I • y` with `x`, `y`
    real, nonzero and orthogonal, `p.2 = 0`, and `v = I • y`. Then
    `(leviForm Ψ p v v).re = Hₜ * (1 - c + 2 * ξ₂) * ‖v‖ ^ 2 / 2`, so
    `1 + ξ₂ ≥ 1 / 2`. In the first case the span bound becomes
    `Θ t₀ / ε'`, and the argument below still goes through when
    `ε' ≥ γ ^ N₁`, since `r*` is below every power of `γ`.
  - *The point `Z`.* Run item 3 of *What the margin needs on these
    leaves (#12586)* over the leaves of `M` with exits in
    `Icc (3 / 5) (4 / 5)` only. Their labels fill an interval of length
    `7 / 25`, and their crossings at `r*` spread over at least
    `1 / 5 - 2 * γ`. If `P > 4 * r*` at every maximizer, the upper
    derivative of `Y` is below `1 / 2`, and `Y` spreads over at most
    `7 / 50 < 1 / 5 - 2 * γ - r*`. So for `γ ≤ 1 / 100` there is a
    point `Z` of slope one with `P_Z ≤ 4 * r*`, on a leaf `u_Z` with
    exit at most `4 / 5`. The exits of `M` reach `1 - 2 * γ` (item 3).
    So the leaves of `M` with labels in `Ioc u_Z u_m` include those
    with exits in `Icc (4 / 5) (1 - 2 * γ)`, and
    `u_m - u_Z ≥ (1 - 2 * γ) ^ 2 - 16 / 25 ≥ 3 / 10`. Each of them
    crosses `{s = s_Z}` below `Z`, in `H γ` and below `√t₁`. Let `L_Z`
    be the segment of `{s = s_Z}` from the crossing of `u_m` up to
    `Z`. `H` runs from `-u_m` to `-u_Z` along it, so
    `∫_{L_Z} Hₜ dt = u_m - u_Z`.
  - *No way out of the criterion along `L_Z`.* Suppose a point of `L_Z`
    has `P ≥ γ ^ N₀ * P_e`, with `P_e ≥ 9 / 50` the value of `P` at the
    exit of its leaf. Let `t_w` be the largest `t` of such a point; it
    lies below `Z`, since `P_Z ≤ 4 * r* < γ ^ N₀ * 9 / 50`. Every point
    of `L_Z` above `t_w` is a point of the criterion. So `Θ` increases
    from `t_w` to `Z`, and `Θ t_w ≤ Θ t_Z = P_Z / 4 ≤ r*`. At `t_w`,
    `(1 + ζ) ^ 2 = P / Θ ≥ 9 * γ ^ N₀ / (50 * r*)`. But
    `ζ ≤ γ⁻¹ ^ j` above `t_w`, so also at `t_w`, since `ζ = c * √(s / t)`
    is continuous where `0 < t`. As `r* = γ * exp (-1 / (25 * γ ^ 2))`,
    the inequality
    `(1 + γ⁻¹ ^ j) ^ 2 ≥ 9 * γ ^ (N₀ - 1) * exp (1 / (25 * γ ^ 2)) / 50`
    fails for `γ` small, given `N₀` and `j`. For such `γ` every point
    of `L_Z` is a point of the criterion. The growth bound then gives
    `u_m - u_Z ≤ 2 * Θ t_Z ≤ P_Z / 2 ≤ 2 * r* < 3 / 10`, a
    contradiction.
  - *The threshold.* Where the line between the two lemmas is drawn
    does not matter. By item 1 of *What the margin needs on these
    leaves (#12586)*, every point of a level where the tangency lemma
    is used has `P` within a power of `γ` of `P_e`. So, whatever the
    split, the largest `t` of such a point on `L_Z` plays the role of
    `t_w` above, and gives the same contradiction; if `L_Z` has no such
    point, the growth bound applies to all of it. So no split of the
    points of `M` between the tangency lemma and a margin of `Ψ` by
    itself serves.
  - *What this uses.* The labels of the chain, the step 3 bound on the
    turns through item 3 of #12586, `c ≥ 0`, the hypothesis
    `0 ≤ e + ξ₂` of the criterion (or, as above, any margin of `Ψ` by
    itself when `m ≠ 0` or `2 ≤ k`), and the bound on `ζ` of item 4.
    Nothing about the leaves between `Z` and the axis, `ξ₀`, `ξ₁`, or
    the spread of the turns.
  - *The route.* So the route of item 7 of #12592 does not give
    `exists_modelSurround_margin`. That route uses one function
    `g ∘ Ψ` with `Ψ = H ∘ shape` whose levels are the leaves of the
    chain. At the points of `L_Z` near `Z`, neither the tangency lemma
    nor a margin of `Ψ` by itself is available. This is an obstruction
    to that route, not an error of the plan: it says nothing about
    functions that are not of the shape, or whose levels are not those
    of the chain. So `ERRATA.md` gets no entry. When `k = 1` and
    `m = 0` the levels have no nonzero complex tangencies at their
    regular points, so the claim that neither lemma is available is
    made for `m ≠ 0` or `2 ≤ k` only. #12632 chooses the way out, *The
    route past the points of slope one (#12632)* below, whose margin is
    empty at those points, so that case needs nothing of its own.
  - *Sources.* `CieliebakEliashberg2012`: Proposition 4.30 for the
    margin of a level read off its shape; Propositions 4.33 and 4.34
    for the leaves of the model handle, whose turns step 3 bounds; and
    Proposition 3.38 for the passage to `g ∘ Ψ`. The argument above is
    this design's.

  *The route past the points of slope one (#12632).* Neither of the two
  ways out of item 7 of #12592. The obstruction of *Whether `M` exists
  (#12624)* comes from asking a margin of one function `g ∘ Ψ` against
  its own derivatives: one `g` serves a whole level, so `g₂ / g₁` is set
  by the points of the level where `P` is smallest, and `g₂ * ‖DΨ‖ ^ 2`
  then swamps the Levi form where `P` is largest. Nothing downstream
  needs that margin. Issue 14d20 needs a convex `h` with `h ∘ f` strictly
  plurisubharmonic on `{f ≤ 0}`, and nothing is chosen after `h`. So the
  margin moves onto the complex tangencies of the levels of `Ψ`, where
  `g` does not enter, and `h` is chosen last, on `M`, by compactness. The
  book does the same: its Corollary 4.3 asserts `J`-convex levels, and
  Step 5 of its proof of Theorem 8.5 reparametrizes only after the
  pieces are joined.
  1. *The statement.* `exists_modelSurround_margin` as stated under
     `Surround/ModelMargin.lean` above: at every `p` of `H γ`,
     `IsLeviPosLevelAt Ψ p` and the margin `c * γ ^ N` against
     `max ‖D²Ψ p‖ ‖DΨ p‖` on the complex tangencies of `Ψ` at `p`. At a
     critical point of `Ψ` every `v` is a complex tangency, so there it
     is a margin of `Ψ` by itself; for `Ψ = e ∘ Ψst` near `0` it holds
     with an absolute constant. When `k = 1` and `m = 0`, the margin
     says nothing at the regular points.
  2. *Why the points `Z` are no obstruction.* At `p` with `q = shape p`
     and `IsShapeLevelMarginAt ε H q`,
     `IsShapeLevelMarginAt.mul_norm_sq_le_re_leviForm` gives
     `ε * Hₜ * ‖v‖ ^ 2` on the complex tangencies, and
     `norm_fderiv_comp_shape_le` and `norm_fderiv_fderiv_comp_shape_le`
     give `‖DΨ p‖ ≤ 3 * Hₜ * (√s * |c| + √t)` and `‖D²Ψ p‖ ≤ Λ * Hₜ`,
     with the `Λ` of #12115. `Hₜ` cancels: on `H γ`, where `√s ≤ 2` and
     `√t ≤ 1`, the ratio is at least `ε / max Λ (6 * |c| + 3)`, read at
     `p` alone. `P` does not appear, nor any other point of the level,
     so the comparison of item 1 of #12586 and the criterion of #12592
     are not needed, and neither are the density condition, `K` or `K'`.
     At a point `Z` of slope one the tangency margin of the leaf is
     there as at every other point. With `ε > 0` the same bound gives
     `IsLeviPosLevelAt Ψ p`.
  3. *What the families give.* On a family with
     `IsMarginLeafFamily ρ u₁ u₂ γ ε a₀ a₁ G B`, up to `r = γ`, which is
     all of `H γ`: `c = ρ * ρ' / R ≤ G ^ 2` (`hF.mul_deriv_le`), and the
     last conjunct of `IsMarginLeafFamily.exists_shapeLevel` gives
     `Λ ≤ 4 * (1 + G ^ 2) + 96 * G ^ 2 * B`. So `N`, `M`, `S` and the
     joins need only their margin `ε` from below and `G`, `B` from above
     by powers of `γ`; the speeds `a₀`, `a₁` do not enter `Λ`.
     `S` and `N` have this already. The second derivatives of
     `IsMarginLeafFamily` are bounded in the scale of the speed at the
     point, `|∂²ρ/∂u²| ≤ B * h ^ 2 * ρ` and `|∂²ρ/∂u∂R| ≤ B * h`, which
     `add_mul_abs_fderiv_fderiv_le_of_overR` takes with its `a` the
     speed there (*The ends of the chain, and the statement the
     families share (#12587)*). So the spread of the speeds of `M` at
     one radius, beyond every power of `γ` by *The density condition on
     `M`*, does not enter `B`: `M` keeps `B` a power of `1 / γ` if its
     second derivatives are within a power of `1 / γ` of those of a
     standard leaf of the same speed. Where `Ψ` is strictly
     plurisubharmonic by itself, as above `√t₁` (item 2 of #12586), its
     margin there restricts to the tangencies.
  4. *The move to `M` (14d15a).*
     `isManifoldLeviPosLevelAt_comp_modelChart_symm`, beside
     `isManifoldStrictlyPlurisubharmonicAt_comp_modelChart_symm` in
     `Surround/ChartLeviForm.lean`, as stated there: the error of the
     chart is first order in `∂̄e`, and it moves a complex tangency for
     `J` off one for `i` by at most `4 * K * ‖∂̄e p‖ * ‖v‖`. Both are
     at most a constant times `γ ^ (N₀ + 1)` times the maximum. The
     comparison never meets `g`, so the ratio of `P` across a level does
     not enter.
  5. *The reparametrization (14d20).* Step 8 of the choices of
     `exists_modelSurround_implant`: on the compact set of the points of
     `{f ≤ 0}` in `Φ '' H γ`, the levels of `f` are `J`-convex, and
     `exists_isManifoldStrictlyPlurisubharmonicAt_comp_of_isCompact`
     gives the `C` of a convex `h`. This is the qualitative step of the
     book's Proposition 3.38, done once on `M`; it asks no bound of `C`
     in `γ`, which is why the large `g₂ / g₁` of item 4 of #12586 is
     harmless here.
  6. *Why not (a) or (b).* (a) would keep the margin of one function
     against its own second derivative on all of `H γ`, which nothing
     needs. (b) asks for evidence that `exists_modelSurround_margin`
     fails as first stated; *Whether `M` exists (#12624)* only shows that
     the chain's levels do not give it. And the statement is this
     design's: `atlas/constructing-symplectic-manifolds.md` states no
     such margin. So changing it is a change of the design, and
     `ERRATA.md` gets no entry.
  7. *What becomes unused.* The interval of `P` (item 5 of #12586), the
     criterion of #12592 with its items 3–7, and
     `mul_norm_sq_le_re_leviForm_comp_shape` (its item 8): no step of
     this route uses them, and that lemma need not be built. 14d8a, the
     interval of `t * Hₜ` in `IsMarginLeafFamily.exists_shapeLevel` and
     `isManifoldStrictlyPlurisubharmonicAt_comp_modelChart_symm` stay
     (14d19 uses the last for `modelLevel k m`), though the bounds
     across the chain (#13183) no longer read the interval of `t * Hₜ`.
  8. *Building issues*, beside those of the chain:
     - `isManifoldLeviPosLevelAt_comp_modelChart_symm`
       (`Surround/ChartLeviForm.lean`, row 14d15a), about 250 lines,
       blocked by #12675, #12676 and #12677.
     - The building issue of `exists_modelSurround_margin` (14d8) proves
       the statement of item 1, by items 2 and 3, from the families of
       the chain, their joins and the gluing.
     - The building issue of `exists_modelSurround_implant` (14d20) is
       blocked also by the first, and takes `h` by item 5.
  - *Sources.* `CieliebakEliashberg2012`: Proposition 4.30 for the
    margin of a level read off its shape; Propositions 4.33 and 4.34
    for the leaves of the model handle; Corollary 4.3 and Step 5 of the
    proof of Theorem 8.5 for `J`-convex levels made strictly
    plurisubharmonic only after the pieces are joined; and Proposition
    3.38 for that last step. The choice of the margin on the tangencies,
    against the derivatives of `Ψ`, is this design's.

  *One bent hypersurface with a margin (#13191).* The route of #13164
  transports one hypersurface of the model handle through the chart of
  14d13, not a foliation. This item builds that hypersurface: one leaf
  `r = σ R` over `R`, from a cylinder around the core out to the level
  `64 * t - s = -1` of `Ψst`, with the margin `γ ^ 2 / 13` of
  `IsShapeLevelMarginAt` at every point and second derivatives within
  `C / γ ^ 2` of the scale of the leaf. Then the level function
  `t - σ (√s) ^ 2` gets `IsLeviPosLevelMarginAt (c * γ ^ 4)` at every
  point of the leaf in `H γ`. That is the hypothesis of
  `isManifoldLeviPosLevelAt_comp_modelChart_symm_of_isLeviPosLevelMarginAt`
  (`Surround/ChartLeviForm.lean`), with `N₀ = 4`. What #3538 builds
  inside the leaf, and what replaces `exists_modelSurround_margin`, is
  for #13192.
  - *The leaf is a profile of #12909 at one point of its parameters.*
    Every piece that the book's proof of Proposition 4.33 uses already
    has a margin in the scale-free sense of `IsShapeLevelMarginAt`, and
    every join already has a width that keeps it, in the items of
    #12136, #12137, #12158, #12412, #12494, #12495, #12886 and #12909.
    The profile `struweLineJoin δ' γ' ℓ'` of #12909 is already the whole
    leaf: the Struwe piece of `bendLeaf`, glued on its line to
    `lineSqrtJoin γ' ℓ'` of #12886, which joins that line to a second
    line and on through `lineSqrtLeafOverR` to the standard leaf. Those
    items move it in `(δ', γ', ℓ')` because the route of the foliation
    needed labels. One leaf needs no label, no speed and no density
    condition, so it takes that profile at one fixed point of its
    parameters and drops their motion. Write `b = 63 * γ / 16`,
    `D = b + 65 * b ^ 3 / 16`, `η = D * b ^ 3 / 200`, `d = D / 2` and
    `K = exp (16 / D ^ 2) = exp (4 / d ^ 2)`, the constants of #12886 at
    `γ' = γ`, and `ℓ₁ = 1 / (1 - η)`, for `γ ∈ Ioo 0 (1 / 100)`. Also
    write `δ = η * ℓ₁ / (1000 * K)`. The open range of `γ` is the one on
    which #12909 states smoothness. Then `ℓ₁` is an interior point of
    the range of `ℓ'` in #12886, and `82 * K * δ ≤ ℓ₁ * d ^ 3`, the
    hypothesis on `δ'` in #12909, holds as `b ≤ D`. The leaf is
    `struweLineJoin δ γ ℓ₁`. As `ℓ₁ * (1 - η) = 1`, its standard part is
    the level `-1`, the one of `64 * t - s`, as for the leaves of the
    chain. The passage to `a * t - s` stays with the collar of step 6 of
    the route of `exists_modelSurround`, and is for #13192. Over `R`, the
    pieces in order are:
    1. *The cylinder* `r = κ₀ * δ` for `R ≤ H - 2 * δ / 9`, with `κ₀` the
       radius factor of `exists_axisTurnProfile` (#12412) and `H` the
       height of #12494, where the Struwe piece leaves its vertical
       tangent. Its margin is `1 / 2` (`isShapeLevelMarginAt_snd`).
       `H > ℓ₁ > 1`, since `H = ℓ₁ + δ * Ψ γ` with `Ψ γ ≥ d * K / 4`
       (#12909). So the cylinder covers the core disc `R ≤ 1`.
    2. *The turn, the Struwe piece and its line*: `bendLeaf δ ℓ₁ d`
       (#12494), up to `R = ℓ₁ * (1 + η / 2)`. It is the turn of
       `exists_axisTurnProfile`, then `struweShape δ K (ℓ₁ + d * K * δ)`
       read over `R`, then the line `R = ℓ₁ + d * r`. Its margin
       `d ^ 2 / 50` at every `R > 0` with
       `bendLeaf δ ℓ₁ d R ≤ ℓ₁ * d ^ 3 / 2` is that of #12494, which
       covers the cylinder and the turn too. At `K * δ` the Struwe piece
       has the slope `1 / √(log K) = d / 2` (`deriv_struweShape`), the
       value of the book's Lemma 4.31. The gaps of #12494 use that slope,
       and the route never uses `φ' > d`, the bound that the book's proof
       of Proposition 4.33 quotes.
    3. *From the line on*, `lineSqrtJoin γ ℓ₁` (#12886): the line of 2
       joined to the line `R = 1 + D * r`, then `L`, `Q` and `S` of
       `lineSqrtLeafOverR γ` (#12495), the book's Lemma 4.32 (e), (b),
       (a). From `R = √(1 + 16 * γ ^ 2)` on, the profile is the standard
       leaf `√(R ^ 2 - 1) / 8`, the level `64 * t - s = -1`.
    On the whole leaf from `y_s` on, where `y_s` of #12909 lies on the
    Struwe piece, `exists_struweLineJoin_bounds` gives the margin
    `γ ^ 2 / 13`. Below `y_s` the leaf is `bendLeaf δ ℓ₁ d`, with the
    margin `d ^ 2 / 50`, which is at least `γ ^ 2 / 13` as
    `d ≥ 63 * γ / 32`. So the leaf has the margin `γ ^ 2 / 13` at every
    `R > 0`, `63 / 128` on the standard part and `1 / 2` on the
    cylinder. The cautions on #13164 count the exponents (`1`,
    `γ ^ 2`, `γ ^ 6`, `γ ^ 2`) in the book's measure of Proposition
    4.30. `IsShapeLevelMarginAt` is scale-free and relative to the
    slopes, so its exponents need not be those. Only some fixed power of
    `γ` is used downstream.
  - *The quadratic piece and the book's Lemma 4.32 (b).* The margin of
    `Q` comes from `isShapeLevelMarginAt_quadratic` (#12136). Its
    hypothesis `2 * c * ε * b ≤ b ^ 3` asks `ε` of order `b ^ 2`. Its
    proof is from `isShapeLevelMarginAt_shapeGraph_iff` and does not use
    the book's bound. The printed lower bound has a sign misprint
    (point 1 of the cautions on #13164): `b ^ 2 / (1 - b ^ 2)` should
    read `b ^ 2 / (1 + b ^ 2)`, as `r → 0` for small `b > 0` and
    `c > 1` shows. Both are of order `b ^ 2`, so the route is not
    affected. The building issue of the margin below records it in
    `ERRATA.md` with that counterexample, after checking it against
    the book. That issue is the one that does the quantitative
    Proposition 4.33 for this leaf.
  - *Why each join is smoothed with its own bound.* Every join above is
    a `smoothedMax` over `r` or a `smoothedMin` over `R` of explicit
    width. Each one keeps the smaller margin of its two sides, over `R`
    up to the cap `1 / (2 * (1 + G ^ 2))` from the slopes. This is by
    `isShapeLevelMarginAt_shapeGraph_smoothedMax_of_imp` and
    `isShapeLevelMarginAt_shapeGraphOverR_smoothedMin_of_imp` (#12158).
    So the leaf is `C^∞`, and one function carries its margin through
    the chart. The other way is to move each piece to `M` and take the
    maximum there, with a smoothing afterwards. The chart lemma does
    not apply to that maximum, since it asks for one `C²` function `u`.
    The smoothing on `M` would also need margin forms of the book's
    Propositions 3.38 and 3.41 for the structure pulled back by `Φ`.
    Those are not designed, and the book's form of them asks
    `‖J - i‖_{C²} ≤ c γ ^ 12`, which says nothing about the margin of
    the rounded hypersurface itself.
  - *The junction with the cylinder.* The leaf never meets the cylinder
    `r = δ` of the book's Theorem 4.2. As in the fix of *The corner of
    the hypersurface in Theorem 4.2* in `ERRATA.md`, it stays on a
    thinner cylinder `r = κ₀ * δ`, `κ₀ < 1`, and turns up over `R` along
    the profile of `exists_axisTurnProfile` (#12412). It reaches the
    Struwe piece above `δ`, so the corner
    point `(R, r) = (H, δ)` is not on it. The margin there is `1 / 10`
    at every point, with explicit constants, and needs no new lemma.

    The cautions on #13164 suggest another way (point 4). Write the leaf
    as `t = f R` with `f = σ ^ 2`, `f = δ ^ 2` on the cylinder and
    `f'' = 1 + 2 * σ' ^ 2` on the Struwe side (`σ * σ'' = 1 / 2`
    there). Then smooth `f` near `R = H`, keeping `f''` and `f' / R`
    below `3 / 2`. The leaf form `isShapeLevelMarginAt_of_graph` with
    `T s = f (√s)` gives `T' + 2 * s * max T'' 0 = max (f'' / 2) (f' / (2 * R))`.
    So that smoothing would have the margin `1 / 8`, which confirms the
    caution. But it needs a smoothing lemma of its own: a cutoff
    between `δ ^ 2` and the Struwe side meets the jump of `f''`. A
    corrected second derivative needs both of its moments to vanish,
    so that `f` comes back to the Struwe side. The turn of #12412 needs
    neither, and the axis family uses it too.
  - *Why not the hypersurface of `exists_modelHandle_exterior`.* Its
    `Σ''` is the leaf `1` of `exists_shapeFoliation_cylinder` up to
    `t₁`, then the graph of the interpolation `G` from `64 * t` to
    `a * t`. That leaf is the smoothed top leaf of the family of
    `exists_convexShapeFamily_surround`. It is smoothed in the label
    and made convex by compactness, so no statement bounds its 2-jet,
    and its margin is not quantified in `γ`. Proving one would mean
    route (a) of *The route of the families (#12157)*: quantitative
    forms of 14d5, 14d6 and `CylinderLeaves/`, which that item rejects.
    The leaf above is built from explicit formulas instead. Each formula
    has its derivatives in closed form, and its pieces are already
    designed. `exists_modelHandle_exterior` keeps its statement and its
    uses. Whether #3538 still needs it is for #13192.
  - *Compared with a robust foliation.* A robust version of the whole
    foliation needs Proposition 4.27 with margins on every leaf, and the
    level function of Proposition 3.25 with bounds. It also needs
    Proposition 3.41 on the foliation, and Proposition 4.34 for the
    families. Here that has been the chain `N`, `M`, `S` with its joins,
    its labels and the density condition. *Whether `M` exists (#12624)*
    shows that part of it fails as first planned, and the items from
    #12157 to #13183 rebuild it at a length of thousands of lines. One
    leaf uses only one profile of those items, `struweLineJoin`, at one
    point of its parameters. It drops every family,
    every speed, the density condition and the level lemma for a
    family. Its margin is pointwise, and the chart lemma is pointwise.
  - *What the leaf gives, and the statements.* In a new file
    `Surround/BentHandleLeaf.lean`, importing
    `Surround/StruweLineJoin.lean` and
    `Analysis/Complex/LeviForm/ComplexTangent.lean`:
    - `bentHandleLeaf γ = struweLineJoin δ γ ℓ₁`, with `δ` and `ℓ₁`
      written out in `γ`, and `bentHandleLeaf_def`. From `y_s` on, its
      descriptions, its smoothness and its bounds are those of #12909 and
      #12886 at this point of the parameters. What they do not cover is
      below `y_s`, where it is `bendLeaf δ ℓ₁ d` (#12494), and the
      points `R ≤ 0`, as #12909 states smoothness only for `y > 0`. Its
      API, for `γ ∈ Ioo 0 (1 / 100)`: `contDiff_bentHandleLeaf`
      (`ContDiff ℝ ∞` on `ℝ`, from #12909 for `R > 0` and from the
      cylinder for `R < 1`); the cylinder,
      `bentHandleLeaf γ R = κ₀ * δ` for `R ≤ 1`; the standard part,
      `bentHandleLeaf γ R = √(R ^ 2 - 1) / 8` for
      `R ≥ √(1 + 16 * γ ^ 2)`; `κ₀ * δ ≤ bentHandleLeaf γ R`;
      `0 ≤ deriv (bentHandleLeaf γ) R ≤ 2 / γ`; and an absolute `C₀`
      with `|σ R * iteratedDeriv 2 σ R| ≤ C₀ / γ ^ 2` for
      `σ = bentHandleLeaf γ`. The last is dimensionless, since
      `σ * σ''` does not change under dilations. From `y_s` on, the
      slope and this bound are those of `exists_struweLineJoin_bounds`.
      Below `y_s`, the slope is in `Icc 0 (3 / d)` by #12494, with
      `3 / d ≤ 2 / γ`, and `σ * σ''` is `0` on the cylinder, an absolute
      constant on the turn, and `1 / 2` on the Struwe piece.
    - `isShapeLevelMarginAt_bentHandleLeaf`: for `γ ∈ Ioo 0 (1 / 100)`
      and `0 < R`,
      `IsShapeLevelMarginAt (γ ^ 2 / 13) (shapeGraphOverR (bentHandleLeaf γ))
      (R ^ 2, bentHandleLeaf γ R ^ 2)`: the margin of
      `exists_struweLineJoin_bounds` from `y_s` on, and that of
      `bendLeaf` (#12494) below it.
    - `bentHandleLevel γ q = q.2 - bentHandleLeaf γ (√q.1) ^ 2`, with
      `bentHandleLevel_def`. It is smooth on `ℝ × ℝ`, as the leaf is
      constant for `R ≤ 1`. Its zero set in the quadrant is the leaf, and
      `∂/∂t = 1`. The function `shapeGraphOverR σ` is `√t - σ (√s)`, which
      is not smooth at `t = 0`; the chart lemma asks for
      `ContDiff ℝ 2 u`, so `bentHandleLevel` is the defining function
      that it gets. Its margin at the points of the leaf with `R > 0`
      comes from `isShapeLevelMarginAt_iff_of_graph`, applied to both
      functions with the same `T s = σ (√s) ^ 2`. At `R = 0` it is
      `isShapeLevelMarginAt_snd` through
      `isShapeLevelMarginAt_comp_iff`, as the function is `t` minus a
      constant near the point.
    - `exists_isLeviPosLevelMarginAt_bentHandleLevel`: there is `c > 0`
      such that for `γ ∈ Ioo 0 (1 / 100)` and every `p` with
      `bentHandleLevel γ (shape p) = 0`, `(shape p).2 ≤ γ ^ 2` and
      `(shape p).1 ≤ (1 + γ) ^ 2`,
      `IsLeviPosLevelMarginAt (c * γ ^ 4) (bentHandleLevel γ ∘ shape) p`.
      Also, for `q` in the quadrant with `γ ^ 2 ≤ q.2` or
      `(1 + γ) ^ 2 ≤ q.1`, `bentHandleLevel γ q = 0` holds if and only
      if `64 * q.2 - q.1 = -1`. Off the standard part the leaf lies in
      `r < γ` and `R < 1 + γ`, as `S` is standard from `r = γ / 2` on.
      Proof: by the margin of a regular level read off a shape level,
      as #13190 designs it. With `Hₜ = 1`, the ratio of item 2 of
      *The route past the points of slope one (#12632)* is
      `ε / max Λ (6 * |c| + 3)`. Here `ε = γ ^ 2 / 13`, `|c|` is at most
      `σ * σ' / R ≤ γ * (2 / γ) = 2` on `H γ` (`σ' ≠ 0` only for
      `R ≥ 1`), and
      `Λ = 4 * (1 + |c|) + 2 * |f'' - f' / R|` with `f = σ ^ 2`, at most
      `C / γ ^ 2` by the bounds on `σ'` and `σ * σ''`. So the margin is
      at least `γ ^ 4` times an absolute constant. With the chart of
      14d13 of order `N ≥ 6`, the chart lemma then makes the image of
      the leaf in `Φ '' H γ` `J`-convex for small `γ`.
  - *Building issues*, in order, after those of #12909 (its third,
    `exists_struweLineJoin_bounds`) and so of #12886, and after the
    building issue of `bendLeaf` and its margin (#12494). They need none
    of the motions in the parameters.
    - `bentHandleLeaf` and its API above (`Surround/BentHandleLeaf.lean`),
      about 150 lines.
    - `isShapeLevelMarginAt_bentHandleLeaf`, with the `ERRATA.md` entry
      on the book's Lemma 4.32 (b), about 100 lines. Blocked by the
      first.
    - `bentHandleLevel` and `exists_isLeviPosLevelMarginAt_bentHandleLevel`,
      about 200 lines. Blocked by the second and by the building issue
      of the statement that #13190 designs.
  - *Sources.* `CieliebakEliashberg2012`: Lemma 4.31 for the Struwe
    piece, Lemma 4.32 (a), (b), (e) for `S`, `Q` and `L`, Proposition
    4.33 for putting them together into the leaf of the handle, and
    Theorem 4.2 for the hypersurface and its cylinder. The turn off the
    cylinder, the widths of the joins and the bounds by powers of `γ`
    are this design's. Proposition 4.34 and the foliation are not used.

- **The model handle on the manifold (issues 14d9–14d15).** Issue 14d
  places the model of `Surround/ModelHandle/` along the disc through
  one map `Φ` from a neighbourhood of the core of `V` into `M`, and reads
  `h ∘ (1 + Ψ) ∘ Φ.symm` there. Here `V`, `s`, `t` and `modelDisc k m` are those of
  `Surround/Shape/Basic.lean`, `ι : EuclideanSpace ℝ (Fin k) → M` is a disc as
  above (issue 14d composes with a linear isometry onto `F`, which
  `IsJOrthogonallyAttached.comp_linearIsometry` allows), and
  `finrank ℂ E = k + m`. For `G : V → W` between complex normed spaces
  write `∂̄G x = (fderiv ℝ G x).comp (Complex.I • ContinuousLinearMap.id ℝ V)
  - Complex.I • fderiv ℝ G x`, the defect of complex linearity of its
  differential; the statements write this expression out and define no
  new operator. `F^* J - i` of the book and `∂̄` of `Φ` read in holomorphic
  charts of `M` control each other, with constants that depend on `dΦ` and
  `dΦ⁻¹`.

  *Route.* The book's Proposition 5.55 gives, for a totally real disc in
  an almost complex manifold, an extension `Φ` of a parametrization with
  `Φ^* J - i` vanishing to a prescribed order along the core, and the
  proof of its Theorem 8.5 combines it with the margin of §4.7 through
  the estimate (8.1) and the hypothesis (4.1) of Theorems 4.1 (iv) and
  4.2 (iv). Here `J` is integrable, and the design follows that
  proposition in this case, in two steps. (1) A first-order chart `Φ₀`
  with `Φ₀ ∘ modelDisc k m = ι` and complex-linear differential along the
  core, by Tau Ceti's extension with a prescribed differential. (2) The
  correction to order `N` by almost holomorphic Taylor extension:
  in the coordinates of `Φ₀` the core lies in the real points
  `Re V = {Im z = 0, Im w = 0}`, a real subspace of dimension
  `n = k + m`, totally real for `Φ₀^* J` near the core since
  `Φ₀^* J = i` along the core; in a holomorphic chart `κ` of `M` the map
  `h = κ ∘ Φ₀` restricted to `Re V` has the Taylor extension of order `N`,
  whose `∂̄` vanishes to order `N` along `Re V`; pulled back by `h`, these
  local extensions agree with each other to order `N + 1`, so a partition
  of unity glues them in `V` into one map `G` with `G = id` on `Re V`,
  and `Φ = Φ₀ ∘ G`. The disc is not moved: `Φ ∘ modelDisc k m = ι`
  exactly, so every field of `IsJOrthogonallyAttached` holds for the
  disc that the model is read along, and no approximation of `φ` or `ι`
  is needed. The route of the proof of Proposition 8.12 (real analytic
  approximation by Theorem 5.53 and complexification, Lemma 5.40) is not
  taken: it moves the disc, so the equalities `eq_zero` and
  `mvfderiv_I_smul_mfderiv` would have to be restored afterwards, and it
  needs approximation results that neither library has.

  *Comparison.* The Levi form of `u ∘ Φ⁻¹` is read in Tau Ceti's sense,
  in charts of `M`, so it is the Euclidean Levi form of `u ∘ e⁻¹` for
  `e = κ ∘ Φ`. With `ξ = de_p v`, `Re leviForm (u ∘ e⁻¹) (e p) ξ ξ` is
  `(D²u(v, v) + D²u(Jv, Jv)) / 4` plus `Du` applied to
  `(D²e⁻¹(ξ, ξ) + D²e⁻¹(iξ, iξ)) / 4`, where `J = de_p⁻¹ ∘ i ∘ de_p`.
  The first part differs from `Re leviForm u p v v` by at most a constant
  times `‖∂̄e p‖ ‖D²u p‖ ‖v‖²`; the vector in the second is
  `i (D ∂̄e⁻¹)(ξ) ξ + (D ∂̄e⁻¹)(iξ) ξ`, which vanishes for holomorphic `e`
  (Tau Ceti's `manifoldLeviForm_comp_apply`) and is bounded by
  `‖∂̄e p‖ + ‖D (∂̄e) p‖` in general. So the error is first order in `∂̄e`
  against `D²u` and `Du`; this is the role that the bound (4.1) on
  `J - i` plays in the book. If `∂̄e` vanishes to order `N` along
  `Re V`, the error is at most
  `C * √(t p) ^ (N - 1) * max ‖D²u p‖ ‖Du p‖ * ‖v‖ ^ 2` on the handle, and
  the margin `c * γ ^ N₀` of `exists_modelSurround_margin` absorbs it for
  small `γ` as soon as `N₀ + 2 ≤ N`. Issue 14d20 chooses `N = N₀ + 2` after
  issue 14d8 has fixed `N₀`.

- `Surround/ComplexFrame.lean` (issue 14d9): complex frames along a
  disc. `exists_complexFrame_mfderiv`: for `ι` a smooth embedding of
  `EuclideanSpace ℝ (Fin k)` whose tangent images are totally real in the
  weak sense, there is `A : ∀ x, V →L[ℝ] TangentSpace 𝓘(ℝ, E) (ι x)`,
  smooth in tangent coordinates (`inTangentCoordinates`, as Tau Ceti's
  `exists_partialDiffeomorph_mfderiv_eq` asks), with each `A x`
  invertible, complex linear (`A x (Complex.I • v) = ofComplexManifold E M (ι x) (A x v)`)
  and `(A x).comp (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, V)
  (modelDisc k m) x) = mfderiv _ _ ι x`. The theorem itself asks only
  that `ι` be a smooth immersion (`IsImmersion`), which a smooth embedding
  is. On the first factor `A x` is the
  complex-linear extension of `dι x`, injective since `dι x` is and its
  image is totally real;
  the second factor needs a frame of a complex complement, which exists
  because the base is contractible: Tau Ceti's
  `ContMDiffAlmostComplexStructure.exists_continuous_frame` and
  `exists_trivialization_baseSet_eq_univ_of_contractibleSpace` give it
  continuously, and Mathlib's smoothing with values in convex sets
  (`exists_contMDiffSection_forall_mem_convex_of_local`,
  `Geometry/Manifold/PartitionOfUnity.lean`) makes it smooth, since
  complex-linear maps with the prescribed restriction to the first
  factor and close to a given one form a convex set, and invertibility
  is open. The building issue checks this step first; if the complement
  as a vector bundle costs more than the row allows, the row splits.

- `Surround/AlmostHolomorphic.lean` (issues 14d11 and 14d12): almost
  holomorphic extension, in Euclidean spaces. For a finite type `ι'`,
  write `re z` and `im z` for the real and imaginary parts of
  `z : EuclideanSpace ℂ ι'`, as points of `EuclideanSpace ℝ ι'`, and call
  `z` real when `im z = 0`. Issue 14d13 applies these results to `V`
  through the continuous complex linear equivalence
  `EuclideanSpace.sumEquivProd.symm` of `V` with
  `EuclideanSpace ℂ (Fin k ⊕ Fin m)`, under which the real points are
  `{Im z = 0, Im w = 0}` and `‖im p‖ ≤ √(t p)`.
  - `taylorExtension N f z = ∑ j ∈ Finset.range (N + 1),
    (Complex.I ^ j / j.factorial) • iteratedFDeriv ℝ j f (re z) (fun _ ↦ im z)`
    for `f : EuclideanSpace ℝ ι' → W`, `W` a complex normed space
    (14d11), with `taylorExtension_def`, `taylorExtension_ofReal`
    (it restricts to `f` on real points), `contDiff_taylorExtension`
    (`C^r` for `f` of class `C^(r + N)`), and the formula of its defect:
    for real directions `u`,
    `conjWirtingerDeriv (taylorExtension N f) z u =
    ((2 : ℂ)⁻¹ * Complex.I ^ N / N.factorial) •
    iteratedFDeriv ℝ (N + 1) f (re z) (Fin.cons u (fun _ ↦ im z))`
    (`conjWirtingerDeriv_taylorExtension_apply_real`, for `f` of class
    `C^(N + 1)`),
    the terms of lower order cancelling in pairs, and it is
    conjugate linear. Hence `norm_conjWirtingerDeriv_taylorExtension_le`: on
    `{z | re z ∈ K}`, `K` compact, `‖∂̄ (taylorExtension N f) z‖ ≤
    C * ‖im z‖ ^ N`, and `norm_fderiv_complexAntilinearPartL_fderiv_taylorExtension_le`:
    for `f` of class `C^(N + 2)`, the same for the derivative of
    `z ↦ complexAntilinearPartL (fderiv ℝ (taylorExtension N f) z)` with
    `‖im z‖ ^ (N - 1)`, where also `‖im z‖ ≤ 1`. This is the almost analytic extension of a
    smooth function, truncated at order `N`.
  - (14d12) `exists_norm_iteratedFDeriv_le_of_norm_conjWirtingerDeriv_le`: if
    `D : EuclideanSpace ℂ ι' → W`
    is `C^(N + 1)` on a neighbourhood `U` of a compact set of real points,
    vanishes on the real points of `U`, and
    `‖∂̄ D z‖ ≤ C * ‖im z‖ ^ N` on `U`, then
    `iteratedFDeriv ℝ j D x = 0` for `j ≤ N` at those real points (the
    derivatives in the imaginary directions are those in the real ones
    turned by `i`, up to `∂̄ D`, so they vanish by induction on `j`), and
    so, by Taylor's formula,
    `‖iteratedFDeriv ℝ j D z‖ ≤ C' * ‖im z‖ ^ (N + 1 - j)` for
    `j ≤ N + 1` near them. Applied to a difference, it says that two
    maps with the same values on real points and `∂̄ = O(‖im z‖ ^ N)`
    agree to order `N + 1`; by the chain rule, composing such a map with
    a holomorphic one keeps `∂̄ = O(‖im z‖ ^ N)`.

- `Surround/Chart.lean` (issues 14d10 and 14d13): the chart along the
  disc.
  - `exists_partialDiffeomorph_modelDisc` (14d10): for `ι` smooth and
    inducing (as in 14d9)
    and an open `O ⊇ range ι`, there is
    `Φ₀ : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) V M ∞` with
    `range (modelDisc k m) ⊆ Φ₀.source`, `Φ₀.target ⊆ O`,
    `Φ₀ (modelDisc k m x) = ι x` and `mfderiv _ _ Φ₀ (modelDisc k m x) = A x`
    (so complex linear when `A` is) for all `x`. It is Tau Ceti's
    `SmoothEmbedding.exists_partialDiffeomorph_mfderiv_eq` with
    `i = modelDisc k m`, `g = ι` and a frame `A` with the properties
    that 14d9 gives (that of 14d9, or the adapted one of 14d18), applied on an
    open submanifold of `O` around `range ι` that is second countable
    (countably many chart domains, `range ι` being σ-compact), since that
    theorem asks for `SecondCountableTopology` and the statements above
    do not.
  - `exists_modelChart` (14d13; Proposition 5.55 for integrable `J`):
    for `ι`, `O`, `A` as above and `N : ℕ`, there is `Φ` as in 14d10 (source,
    target, `Φ ∘ modelDisc k m = ι`, `mfderiv _ _ Φ (modelDisc k m x) = A x`
    for all `x`), when `A x (Complex.I • v) = Complex.I • A x v` for all
    `x` and `v`, such that `IsHolomorphicToOrderAlongCore N Φ`, defined in
    `Surround/Chart.lean` as: every point `p₀` of
    `range (modelDisc k m)` has a neighbourhood `U ⊆ Φ.source` with
    `U ⊆ Φ ⁻¹' (chartAt E (Φ p₀)).source`
    and a constant `C` with, for `e = writtenInExtChartAt 𝓘(ℝ, V)
    𝓘(ℝ, E) p₀ Φ` (the chart of `M` at `Φ p₀`, holomorphic) and all
    `p ∈ U`, `‖∂̄e p‖ ≤ C * √(t p) ^ N` and
    `‖fderiv ℝ (fun q ↦ ∂̄e q) p‖ ≤ C * √(t p) ^ (N - 1)`. The bound is
    stated near each point of the core in one fixed chart because
    `chartAt` need not vary continuously. Proof as in *Route* above:
    the local maps `G = h⁻¹ ∘ taylorExtension N (h ∘ ofReal)`,
    `h = κ ∘ Φ₀`, agree pairwise to order `N + 1` by
    `iteratedFDeriv_eq_zero_of_norm_conjWirtingerDeriv_le` and
    `exists_norm_iteratedFDeriv_le_of_iteratedFDeriv_eq_zero`, a smooth partition of
    unity on `V` glues them to a `G` with `G = id` on real points and
    differential the identity on the core, Tau Ceti's
    `exists_partialDiffeomorph_near_section_of_isLocalDiffeomorphAt`
    (or the inverse function theorem with injectivity near a compact
    set) makes it a diffeomorphism near the core, and `Φ = Φ₀ ∘ G`.
    `√(t p)` bounds `‖im p‖`, the distance to the real points.

- `Surround/ChartLeviForm.lean` (issues 14d15, 14d15a) and
  `Analysis/Complex/LeviForm/CompSymm.lean` (issue 14d14): the
  comparison.
  - `TauCeti.le_re_leviForm_comp_symm` (14d14): for complex normed
    spaces `V`, `W` and every `K` there is `C` such that for
    every `e : OpenPartialHomeomorph V W`, `p ∈ e.source` with `e` `C²` at `p`
    and `e.symm` `C²` at `e p`, `‖fderiv ℝ e p‖ ≤ K`,
    `‖fderiv ℝ e.symm (e p)‖ ≤ K`, `‖fderiv ℝ (fderiv ℝ e) p‖ ≤ K`,
    every `u` `C²` at `p` and every `v`,
    `(leviForm u p v v).re - C * (‖conjWirtingerDeriv e p‖ * ‖fderiv ℝ (fderiv ℝ u) p‖ +
    (‖conjWirtingerDeriv e p‖ + ‖fderiv ℝ (conjWirtingerDeriv e) p‖) * ‖fderiv ℝ u p‖) * ‖v‖ ^ 2 ≤
    (leviForm (u ∘ e.symm) (e p) (fderiv ℝ e p v) (fderiv ℝ e p v)).re`,
    with Tau Ceti's `leviForm` (`Analysis/Complex/LeviForm/Basic.lean`).
    The proof is the computation of *Comparison*; it is the
    counterpart, for `e` not holomorphic, of Tau Ceti's
    `leviForm_comp_symm_apply_of_mem_maximalAtlas`.
  - `isManifoldStrictlyPlurisubharmonicAt_comp_modelChart_symm` (14d15;
    the book's (8.1) with Theorem 4.2 (iv)): let `Φ` satisfy
    `IsHolomorphicToOrderAlongCore N Φ` for some `N`, as `exists_modelChart`
    gives it, and `c > 0`, `N₀ : ℕ` with
    `N₀ + 2 ≤ N`. There is `γ₀ ∈ Ioc 0 1` such that for every
    `γ ∈ Ioo 0 γ₀` the handle `{p | t p ≤ γ ^ 2 ∧ s p ≤ (1 + γ) ^ 2}` lies in
    `Φ.source`, and for every `u : V → ℝ` that is `C²` and, at each
    point `p` of the handle, `IsStrictlyPlurisubharmonicAt u p` with
    `c * γ ^ N₀ * max ‖fderiv ℝ (fderiv ℝ u) p‖ ‖fderiv ℝ u p‖ * ‖v‖ ^ 2 ≤
    (leviForm u p v v).re` for all `v`, the function `u ∘ Φ.symm` is
    `IsManifoldStrictlyPlurisubharmonicAt E (u ∘ Φ.symm) (Φ p)` at each
    point `p` of the handle. Strict plurisubharmonicity of `u` makes
    `D²u p ≠ 0`, so the margin is positive. The handles shrink to the
    compact `modelDisc k m '' closedBall 0 1` as `γ → 0`, so for small
    `γ` finitely many of the neighbourhoods of `exists_modelChart` cover
    them, which gives one `C` and one `K`; the error of 14d14 is then
    at most `C * γ ^ (N - 1)` times the maximum, below the margin for
    small `γ`. Read in `M`'s charts with
    `isManifoldStrictlyPlurisubharmonicAt_iff_of_mem_maximalAtlas`.
    Issue 14d19 applies it to `modelLevel k m`. The statement takes the
    margin as a hypothesis, so it does not depend on issue 14d8.
  - `isManifoldLeviPosLevelAt_comp_modelChart_symm` (in the same file):
    the same with the margin on the complex tangencies only, the form
    that `exists_modelSurround_margin` gives. Same `Φ`, `c`, `N₀`,
    `N₀ + 2 ≤ N`, and conclusion on the handle; for `u` that is `C²`
    with, at each point `p` of the handle, `IsLeviPosLevelAt u p` and
    `c * γ ^ N₀ * max ‖fderiv ℝ (fderiv ℝ u) p‖ ‖fderiv ℝ u p‖ * ‖v‖ ^ 2 ≤
    (leviForm u p v v).re` for every `v` with `fderiv ℝ u p v = 0` and
    `fderiv ℝ u p (Complex.I • v) = 0`, the conclusion is
    `IsManifoldLeviPosLevelAt E (u ∘ Φ.symm) (Φ p)`. Proof: the
    covering and the constants of the previous lemma, then, at `Φ p`
    read through `e` = `Φ` followed by a chart of `M`, a nonzero complex
    tangency `ξ = De_p v` of `u ∘ e.symm`. With `ℓ = fderiv ℝ u p`, it
    has `ℓ v = 0` and `ℓ w = 0` for `w = De⁻¹ (Complex.I • De_p v)`, so
    `|ℓ (Complex.I • v)| ≤ ‖ℓ‖ * ‖w - Complex.I • v‖`, and that defect
    is at most `2 * K * ‖∂̄e p‖ * ‖v‖`, the bound that the proof of
    `le_re_leviForm_comp_symm` uses. If `ℓ ≠ 0`, the splitting of the
    tangency lemma (`λ = StrongDual.extendRCLike ℓ`, `λ n = 1`,
    `‖n‖ ≤ 2 / ‖ℓ‖`) gives the complex tangency `v₀ = v - λ v • n` of
    `u` with `‖v - v₀‖ ≤ 4 * K * ‖∂̄e p‖ * ‖v‖`; if `ℓ = 0`, `v₀ = v`.
    The real part of the Levi form moves by at most
    `‖D²u p‖ * (‖v₀‖ * ‖v - v₀‖ + ‖v - v₀‖ ^ 2 / 2)` from `v₀` to `v`,
    and 14d14 bounds the change of chart. Both losses are at most a
    constant times `γ ^ (N₀ + 1) * max ‖D²u p‖ ‖Du p‖ * ‖v‖ ^ 2`, below
    the margin on `v₀`, which is at least `c * γ ^ N₀ / 4` times that
    maximum and `‖v‖ ^ 2` once `‖v - v₀‖ ≤ ‖v‖ / 2`. The maximum is
    positive, since `IsLeviPosLevelAt u p` and the nonzero `v₀` make
    `D²u p ≠ 0`. About 250 lines, blocked by #12675, #12676 and
    #12677. Issue 14d20 applies it to `1 + Ψ`.

- **The margin of a regular level, and its transfer (issue 14d15b).**
  The margin of `isManifoldLeviPosLevelAt_comp_modelChart_symm` is
  measured against `max ‖D²u p‖ ‖Du p‖`, which sees how the levels of
  `u` are spaced: replacing `u` by `h ∘ u` with `h' > 0` changes it.
  The margin below sees only the level of `u` through `p`, and the same
  chart carries it to `M`.
  1. *The predicate* (`Analysis/Complex/LeviForm/ComplexTangent.lean`,
     next to `IsLeviPosLevelAt`, since it mentions only Mathlib and Tau
     Ceti types). For `V` a complex normed space, `ε : ℝ`, `u : V → ℝ`
     and `p : V`, with `ℓ = fderiv ℝ u p`:
     `IsLeviPosLevelMarginAt ε u p : Prop` says that there is `A > 0` with
     `‖ℓ‖ ≤ A`, `|fderiv ℝ (fderiv ℝ u) p x y| ≤ A * ‖x‖ * ‖y‖` for all
     `x`, `y` with `ℓ x = 0` and `ℓ y = 0`, and
     `ε * A * ‖v‖ ^ 2 ≤ (leviForm u p v v).re` for every `v` with
     `ℓ v = 0` and `ℓ (Complex.I • v) = 0`. It does not ask `ℓ ≠ 0`:
     where `ℓ = 0`, every vector is in the kernel, so `A ≥ ‖D²u p‖`, and
     for `0 < ε` the predicate amounts to `IsLeviPosLevelAt u p` with the
     margin `ε * max ‖D²u p‖ ‖Du p‖` of the present lemma, `ε` in place
     of `c * γ ^ N₀`. So one predicate covers
     the regular points and the critical point of the model, where the
     quadratic model of the present statement is kept as it is. For
     `V` trivial it holds with `A = 1`.
  2. *Its API*, in the same file, with `isLeviPosLevelMarginAt_iff`
     stating the body:
     - `IsLeviPosLevelMarginAt.isLeviPosLevelAt`: for `0 < ε`, it gives
       `IsLeviPosLevelAt u p`.
     - `IsLeviPosLevelMarginAt.mono`: `ε' ≤ ε` and
       `IsLeviPosLevelMarginAt ε u p` give `IsLeviPosLevelMarginAt ε' u p`
       (no sign condition, since `A * ‖v‖ ^ 2 ≥ 0`).
     - `IsLeviPosLevelMarginAt.congr_of_eventuallyEq`: it depends only
       on the germ of `u` at `p` (`Filter.EventuallyEq.fderiv` for the
       second derivative, `leviForm_congr_of_eventuallyEq` for the Levi
       form).
     - `isLeviPosLevelMarginAt_add_const_iff`, `@[simp]`, as for
       `IsLeviPosLevelAt`.
     - `IsLeviPosLevelAt.isLeviPosLevelMarginAt`: `IsLeviPosLevelAt u p`
       and `ε * max ‖D²u p‖ ‖Du p‖ * ‖v‖ ^ 2 ≤ (leviForm u p v v).re` on
       the complex tangencies give `IsLeviPosLevelMarginAt ε u p`: take
       `A` the maximum where it is positive; where it is zero, every `v`
       is a complex tangency with zero Levi form, so `V` is trivial and
       `A = 1` serves.
     - `IsLeviPosLevelMarginAt.comp`: for `u` `C²` at `p` and `h : ℝ → ℝ`
       `C²` at `u p` with `0 < deriv h (u p)`,
       `IsLeviPosLevelMarginAt ε (h ∘ u) p`, with `A` replaced by
       `deriv h (u p) * A`. On the kernel of `ℓ` the term of
       `iteratedDeriv 2 h` in Tau Ceti's `fderiv_fderiv_scalar_comp_apply`
       vanishes, and on the complex tangencies so does that in
       `re_leviForm_scalar_comp_apply_self`.
     - `IsLeviPosLevelMarginAt.mul_of_eq_zero`: for `u` and `a : V → ℝ` `C²` at `p`,
       `u p = 0` and `0 < a p`, `IsLeviPosLevelMarginAt ε (a * u) p`, with
       `A` replaced by `a p * A`, by Tau Ceti's `fderiv_fderiv_mul_apply`
       and the library's `leviForm_mul_apply_self_of_eq_zero` in the same way.
     The transfer uses the first, the fifth and the normalization of
     item 3; `comp` and `mul_of_eq_zero` are for the model side of #13161, which
     reads the margin of `H ∘ shape` and its reparametrizations.
  3. *The normalization* (same file).
     `IsLeviPosLevelMarginAt.exists_isLeviPosLevelAt_exp_mul_sub`: for `u`
     `C²` at `p`, `0 < ε` and `IsLeviPosLevelMarginAt ε u p`, there is
     `β : V →L[ℝ] ℝ` such that `q = fun x ↦ Real.exp (β (x - p)) *
     (u x - u p)` has `fderiv ℝ q p = fderiv ℝ u p`,
     `IsLeviPosLevelAt q p`, and
     `ε / 9 * max ‖fderiv ℝ (fderiv ℝ q) p‖ ‖fderiv ℝ q p‖ * ‖v‖ ^ 2 ≤
     (leviForm q p v v).re` for every `v` with `ℓ v = 0` and
     `ℓ (Complex.I • v) = 0`. That is the hypothesis of the present
     lemma for `q`, at `p` only, with `c / 9`. Proof: take `n` with
     `ℓ n = 1` and `‖n‖ ≤ 2 / ‖ℓ‖`
     (`ContinuousLinearMap.exists_apply_eq_one_norm_le`) if `ℓ ≠ 0`, and
     `n = 0` if `ℓ = 0`; so `‖ℓ‖ * ‖n‖ ≤ 2` in both cases, and
     `P v = v - ℓ v • n` lies in the kernel of `ℓ` with
     `‖P v‖ ≤ 3 * ‖v‖`. Put
     `β v = -D²u p n v + D²u p n n * ℓ v / 2`. Since `u p - u p = 0`
     and `exp 0 = 1`, the product rules give `Dq p = ℓ` and
     `D²q p v w = D²u p v w + β v * ℓ w + ℓ v * β w`, which is
     `D²u p (P v) (P w)` by the symmetry of `D²u p`
     (`ContDiffAt.isSymmSndFDerivAt`). So `‖D²q p‖ ≤ 9 * A`
     (`ContinuousLinearMap.opNorm_le_bound₂`) and `‖Dq p‖ ≤ A`. On a
     complex tangency the cross terms of `leviForm_mul_apply` vanish,
     so `leviForm q p v v = leviForm u p v v`, and the margin
     `ε * A * ‖v‖ ^ 2` of `u` is at least `ε / 9` times the maximum
     for `q`. `IsLeviPosLevelAt q p` follows in the same way from item 2.
     `q` is `C²` wherever `u` is. About 100 lines.
  4. *Two lemmas on `M`* (`JConvex/Hypersurface.lean`, beside
     `isManifoldLeviPosLevelAt_iff_of_mvfderiv_eq_smul`):
     - `isManifoldLeviPosLevelAt_mul_iff_of_eq_zero`: for `f`, `a : M → ℝ` `C²` at
       `x`, `f x = 0` and `0 < a x`,
       `IsManifoldLeviPosLevelAt E (a * f) x ↔ IsManifoldLeviPosLevelAt E f x`.
       Since `f x = 0`, the differential of `a * f` at `x` is `a x`
       times that of `f` (Mathlib's `mvfderiv_mul`), so the two
       have the same complex tangencies, and on them
       `manifoldLeviForm_apply_of_eventuallyEq_mul` gives `a x` times
       the Levi form of `f`.
     - `isManifoldLeviPosLevelAt_add_const_iff`, `@[simp]`: read in the
       chart at `x`, by `leviForm_add_const` and Tau Ceti's
       `mvfderiv_add_const`.
  5. *The transfer* (`Surround/ChartLeviForm.lean`).
     `isManifoldLeviPosLevelAt_comp_modelChart_symm_of_isLeviPosLevelMarginAt`:
     for `Φ` with `IsHolomorphicToOrderAlongCore N Φ`, `c > 0` and
     `N₀ + 2 ≤ N`, there is `γ₀ ∈ Ioc 0 1` such that for every
     `γ ∈ Ioo 0 γ₀` the handle `{p | t p ≤ γ ^ 2 ∧ s p ≤ (1 + γ) ^ 2}`
     lies in `Φ.source`, and for every `u : V → ℝ` that is `C²` and
     every point `p` of the handle,
     `IsLeviPosLevelMarginAt (c * γ ^ N₀) u p` gives
     `IsManifoldLeviPosLevelAt E (u ∘ Φ.symm) (Φ p)`. The hypothesis is
     asked at `p` alone, so `u` may be replaced by a function that
     depends on `p`. Proof, sharing the constants:
     - *The pointwise step.* The body of the present proof of
       `isManifoldLeviPosLevelAt_comp_modelChart_symm`, from
       `exists_bounds_modelChart_handle` to
       `isLeviPosLevelAt_comp_symm_of_le`, already works at one `p` and
       one `u`, and its `γ₀` depends only on `Φ`, `c` and `N₀`. It
       becomes a private lemma whose statement has the order
       `∀ γ, … ∀ p, (in the handle) → ∀ u, ContDiff ℝ 2 u →
       IsLeviPosLevelAt u p → (margin at p) → IsManifoldLeviPosLevelAt …`,
       so that nothing is copied. Its one use is the transfer.
     - *The transfer from the step.* Take `γ₀` of the step for `c / 9`.
       At `p`, item 3 gives `β` and `q`, and the step applied to `q`
       gives `IsManifoldLeviPosLevelAt E (q ∘ Φ.symm) (Φ p)`. As
       functions on `M`, `q ∘ Φ.symm` is
       `(fun y ↦ Real.exp (β (Φ.symm y - p))) * (u ∘ Φ.symm - u p)`,
       both factors `C²` at `Φ p`, the first equal to `1` there and the
       second `0` (`Φ.symm (Φ p) = p`). Item 4 then gives the conclusion
       for `u ∘ Φ.symm`.
     - *The present lemma* keeps its statement, and is proved from the
       transfer and `IsLeviPosLevelAt.isLeviPosLevelMarginAt`, so the
       step has one use.
     - *The `C³` hypothesis.* `isManifoldLeviPosLevelAt_iff_of_mvfderiv_eq_smul`
       asks for `C³`, to divide one defining function by another;
       `u` and `u ∘ Φ.symm` are only `C²`, so it does not apply. It is
       not needed: `q` is an explicit multiple of `u - u p`, and
       `manifoldLeviForm_apply_of_eventuallyEq_mul`, which item 4 uses,
       asks only `C²`. Nor is the zero set of `q` needed. And since the
       comparison is made on `M`, through the complex structure of `M`,
       the Levi forms of `q` and `u` need not be compared for the
       pulled-back structure.
     - The module docstring of `ChartLeviForm.lean` covers the
       transfer, and that of `ComplexTangent.lean` the predicate and its
       API.
  6. *Building issue* 14d15b (#13163): items 1 to 5, about 350 lines,
     blocked by nothing open. The rest of #13161 (rows 14d8 and 14d20)
     is designed after it is built.
  - *Sources.* `CieliebakEliashberg2012`: Theorem 4.2 (iv) and
    Corollary 4.3 for `J`-convex levels kept under a change of complex
    structure close to the standard one, and §4.7, where the margin is
    that of a hypersurface rather than of a function. The normalization
    of item 3 is this design's.

- **Interpolation and the normal form near the sphere (issues
  14d16–14d19).** Before the model of `Surround/ModelHandle/` is
  placed near the attaching sphere, `φ` is replaced there by the model
  level read through the chart `Φ` of 14d13. Cieliebak–Eliashberg do this
  in Steps 2–4 of their proof of Theorem 8.5: a parametrization of the
  disc (their Corollary 8.1), a comparison of 1-jets along the core, and
  their Proposition 3.26. Here the comparison holds on less than the
  core. Along the core, `modelLevel k m` has zero derivative in the
  directions `Complex.I • v` and `(0, w)` of `V`, while `φ ∘ Φ` has
  `dφ (J dι v)` and `dφ (A x (0, w))` there; `IsJOrthogonallyAttached`
  makes the first vanish on the sphere only, and nothing makes the second
  vanish. So the interpolation runs along the sphere `ι '' sphere 0 1`, a
  compact totally real submanifold of dimension `k - 1`, once the two
  1-jets agree on it: the radial derivative of `φ ∘ ι` is fixed by a
  radial reparametrization of the disc, and `dφ ∘ A x` on the second
  factor by the choice of the frame (14d18). Away from a neighbourhood of
  the sphere `θ` is `φ`, and issue 14d20 covers the rest of the disc by
  the model handle.

  *Route for Proposition 3.26.* For a cutoff `β` and `D = ψ - φ`, the
  Levi form of `θ = φ + β D` is `(1 - β) L φ + β L ψ` up to an error at
  most `|D| ‖D²β‖ + ‖Dβ‖ ‖DD‖` (times `‖v‖²`). If the 1-jets agree along
  the submanifold, then near it `|D| ≤ A ρ` and `‖DD‖ ≤ A √ρ`, with `ρ`
  the function of issue 14a, comparable to the squared distance. With
  `β = 1 - logCutoffProfile ε δ ∘ ρ` (Tau Ceti), whose first and second
  derivatives are bounded by a constant over `√ρ log (δ / ε)` and over
  `ρ log (δ / ε)` (using `‖Dρ‖ ≤ A √ρ`), both errors are bounded by a constant
  over `log (δ / ε)`, below the positivity of `L φ` and `L ψ` near the
  compact set once `ε` is small. Since `ρ` also vanishes on parts of
  `range ι` where the 1-jets differ, `β` is in fact this cutoff times a
  bump function equal to `1` near the compact set and supported where
  the 1-jets agree; the terms that its derivatives add are at most a
  constant times `δ` or `√δ` there, so `δ` is chosen small first. This
  logarithmic cutoff is the whole
  proof: it needs neither the book's Proposition 5.55 nor coordinates in
  which `J` is standard, and total reality enters only through `ρ`. The
  building issues look up the numbers of the book's lemmas in its proof
  and cite those whose steps they follow.

- `Geometry/Manifold/Riemannian/Surface/LogCutoff/SecondDeriv.lean` and
  `Analysis/Complex/LeviForm/Interpolation.lean` (issue 14d16):
  - `TauCeti.exists_abs_iteratedDeriv_two_logCutoffProfile_le` (the
    first file): there
    is an absolute constant `c₁` with
    `|iteratedDeriv 2 (logCutoffProfile ε δ) u| ≤ c₁ / (u ^ 2 * Real.log (δ / ε))`
    for `0 < 4 * ε ≤ δ` and every `u`, the second-order companion of Tau
    Ceti's `deriv_logCutoffProfile_le`; in the namespace `TauCeti`,
    since it concerns Tau Ceti's profile only.
  - `TauCeti.le_re_leviForm_add_mul_sub_apply_self` (the second file):
    on a complex normed space `V`,
    for `f g β : V → ℝ` that are `C²` at `p` and every `v`,
    `(1 - β p) * (leviForm f p v v).re + β p * (leviForm g p v v).re -
    (|g p - f p| * ‖fderiv ℝ (fderiv ℝ β) p‖ + ‖fderiv ℝ β p‖ * ‖fderiv ℝ (g - f) p‖) * ‖v‖ ^ 2 ≤
    (leviForm (f + β * (g - f)) p v v).re`, from Tau Ceti's
    `leviForm_add`, `leviForm_mul_apply` and
    `ContinuousLinearMap.abs_re_leviForm_toBilinForm_apply_self_le`.
- `JConvex/Interpolation.lean` (issue 14d17):
  - `Manifold.IsSmoothEmbedding.exists_abs_comp_symm_le` (14d17):
    the Taylor bounds, at one point `y` of a real manifold. Let `ι` be a
    `C^n` embedding, `n ≥ 2`, `ρ` be `C²` at `ι y`, nonnegative near
    `ι y`, zero on `ι` near `y`, with critical Hessian at `ι y` positive
    off the tangent image (as 14a gives it), and `D : M → ℝ` be `C²` near
    `ι y` with `D (ι y') = 0` and `mvfderiv 𝓘(ℝ, E) D (ι y') = 0` for `y'`
    near `y`. For a chart `e` at `ι y` of the `C²` maximal atlas (holomorphic
    charts are among them) there is `A` such that, for `z` near
    `e (ι y)` and `x = e.symm z`, `|D x| ≤ A * ρ x`,
    `‖fderiv ℝ (D ∘ e.symm) z‖ ≤ A * √(ρ x)`,
    `‖fderiv ℝ (ρ ∘ e.symm) z‖ ≤ A * √(ρ x)` and
    `‖fderiv ℝ (fderiv ℝ (ρ ∘ e.symm)) z‖ ≤ A`. The bound of the squared
    distance to `range ι` by `ρ` comes from the critical Hessian of `ρ`,
    positive off the tangent image at `ι y`; the bounds on `D` are
    Taylor's formula at the nearest point of the image in `e`, and the
    bound on `fderiv ℝ (ρ ∘ e.symm)` is Glaeser's inequality.
  - `Manifold.IsSmoothEmbedding.exists_isManifoldStrictlyPlurisubharmonicAt_interpolate`
    (14d17; Proposition 3.26): with `[T2Space M]`, `I'` boundaryless,
    `h : IsSmoothEmbedding I' 𝓘(ℝ, E) ∞ ι`, `K : Set N` compact with the
    tangent images of `ι` at its points totally real in the weak sense,
    an open `O ⊇ ι '' K`, `φ ψ : M → ℝ` smooth on `O`, strictly
    plurisubharmonic at the points of `ι '' K`, with `φ (ι y) = ψ (ι y)`
    and `mvfderiv 𝓘(ℝ, E) φ (ι y) = mvfderiv 𝓘(ℝ, E) ψ (ι y)` for all `y`
    in a neighbourhood of `K`, and an open `U ⊇ ι '' K`: there are open
    `V ⊆ W` with `ι '' K ⊆ V` and `W ⊆ U ∩ O`, and `θ : M → ℝ` smooth on
    `O`, with `θ = ψ` on `V`, `θ =ᶠ[𝓝 x] φ` for every `x ∉ W`, `θ`
    strictly plurisubharmonic at every point of `W`,
    `min (φ x) (ψ x) ≤ θ x ≤ max (φ x) (ψ x)` for all `x`, and no
    critical point of `θ` in `W` if `mvfderiv 𝓘(ℝ, E) φ x ≠ 0` at the
    points of `ι '' K`. The proof is *Route* above, with finitely many
    charts over `ι '' K` for uniform constants; the differential of `θ`
    differs from a convex combination of those of `φ` and `ψ` by
    `D • dβ`, which is small in the same way.

- `Surround/NormalForm.lean` (issues 14d18 and 14d19), with `V`,
  `modelDisc k m` and `finrank ℂ E = k + m` as for issues 14d9–14d15.
  - `IsJOrthogonallyAttached.exists_smul_self_diffeomorph_mvfderiv_comp_eq_neg_two`
    (14d18): for `φ`, `ι` smooth, `F` a finite-dimensional real inner
    product space and `h : IsJOrthogonallyAttached E φ ι`,
    there is a smooth `τ : F → ℝ`, positive, equal to `1` near `0` and
    on the sphere, such that `σ x = τ x • x` is a smooth diffeomorphism
    of `F` (`F ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F`) with `‖σ x‖ < 1 ↔ ‖x‖ < 1`, and
    `mvfderiv 𝓘(ℝ, E) φ (ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (ι ∘ σ) x x) = -2`
    for `‖x‖ = 1`. Then `ι ∘ σ` is again a smooth embedding with the same
    image of `closedBall 0 1`, its tangent images are those of `ι`, and
    `IsJOrthogonallyAttached E φ (ι ∘ σ)`. The radial derivative of `τ`
    on the sphere is fixed by `mvfderiv_mfderiv_self_neg`, and the
    building issue keeps `‖x‖ τ x` increasing along each ray.
  - `IsJOrthogonallyAttached.exists_complexFrame_mfderiv_ker` (14d18):
    for `ι : EuclideanSpace ℝ (Fin k) → M` as in 14d9, `φ` smooth and
    `IsJOrthogonallyAttached E φ ι`, there is a frame `A` with every
    property of `exists_complexFrame_mfderiv` and
    `mvfderiv 𝓘(ℝ, E) φ (ι x) (A x (0, w)) = 0` for `‖x‖ = 1` and all `w`.
    From the frame `A` of 14d9, put
    `A' x (z, w) = A x (z - χ x • ℓ x w, w)` with
    `ℓ x w = (λ x ((modelDisc k m x).1))⁻¹ * μ x w • (modelDisc k m x).1`,
    where `λ x` and `μ x` are the complex-linear extensions
    (`StrongDual.extendRCLike`) of `z ↦ dφ (A x (z, 0))` and
    `w ↦ dφ (A x (0, w))`, and `χ : ℝᵏ → ℝ` is smooth, equal to `1` on the
    sphere and to `0` near the points where `λ x ((modelDisc k m x).1)` has
    non-negative real part. On the sphere that
    number is `dφ (dι x x) - i dφ (J dι x x)`, negative and real by
    `mvfderiv_mfderiv_self_neg` and `mvfderiv_I_smul_mfderiv`. `A' x`
    agrees with `A x` on the first factor and is `A x` composed with a
    unipotent complex-linear map, so it stays complex linear and
    invertible.
  - `IsJOrthogonallyAttached.exists_normalForm` (14d19): let `φ` be
    smooth and strictly plurisubharmonic at every point of
    `{x | φ x ≤ 0}`, `ι` a disc as in 14d9 with
    `IsJOrthogonallyAttached E φ ι`, `[T2Space M]`, `O ⊇ range ι` and
    `U ⊇ ι '' sphere 0 1` open, and `2 ≤ N`. There are `σ` as in
    `exists_smul_self_diffeomorph_mvfderiv_comp_eq_neg_two`;
    `Φ` from `exists_modelChart` for `ι ∘ σ`,
    `O`, `N` and the frame of `exists_complexFrame_mfderiv_ker` for
    `ι ∘ σ`; open `V ⊆ W ⊆ U ∩ Φ.target` with `ι '' sphere 0 1 ⊆ V`; and a smooth
    `θ : M → ℝ` with `θ = modelLevel k m ∘ Φ.symm` on `V`,
    `θ =ᶠ[𝓝 x] φ` for every `x ∉ W`, `θ x` between `φ x` and
    `modelLevel k m (Φ.symm x)` on `W`, `θ` strictly plurisubharmonic at
    every point of `W ∪ {x | θ x ≤ 0}`, no critical point of `θ` in `W`,
    and `IsJOrthogonallyAttached E θ (ι ∘ σ)`. The proof:
    `modelLevel k m` is strictly plurisubharmonic with a margin of the
    form of 14d15 for `N₀ = 0` on a compact handle, so by 14d15 the
    function `modelLevel k m ∘ Φ.symm` is strictly plurisubharmonic on
    `Φ` of a handle, a neighbourhood of the sphere; so is `φ`, since the
    sphere lies in `{φ = 0}`. The 1-jets agree on the sphere: both
    values are `0` (`eq_zero`, `modelLevel_modelDisc`), and, as
    `dΦ = A x` along the core, on `A x (u, 0)` with `u` real both
    differentials are `-2 ⟪x, u⟫` (tangentially by `eq_zero`, radially by
    `σ`), on `A x (Complex.I • u, 0)` both vanish
    (`mvfderiv_I_smul_mfderiv`, `fderiv_modelLevel_apply`), and on
    `A x (0, w)` both vanish (the frame, `fderiv_modelLevel_apply`).
    `exists_isManifoldStrictlyPlurisubharmonicAt_interpolate` then
    applies to `ι ∘ σ ∘ (↑)` on `sphere (0 : EuclideanSpace ℝ (Fin k)) 1`
    with Mathlib's manifold structure, for `k = j + 1`
    (`contMDiff_coe_sphere`, `mfderiv_coe_sphere_injective`), with `K`
    the whole sphere; total reality passes to the smaller tangent
    images. For `k = 0` the sphere is empty and `θ = φ`. The attachment
    of `θ` holds because `θ ∘ ι ∘ σ` lies between two functions positive
    on the open ball, and `θ` is the model level near the sphere, where
    `isJOrthogonallyAttached_model` carries over through `Φ`.

  `θ` is not below `φ`: near the sphere the two differ at second order,
  with either sign; see *Comparison with `φ`* below.

- **The junction near the sphere (issue 14d20).** Near the sphere the
  model of 14d7 and the function `θ` of 14d19 do not fit as they stand:
  only `g ∘ Ψ` is strictly plurisubharmonic, and `θ` there is
  `modelLevel k m ∘ Φ.symm = (1 + Ψst) ∘ Φ.symm`. Let
  `G y = (g (y - 1) - g (-1)) / deriv g (-1)`, so that `G 0 = 0`,
  `deriv G 0 = 1` and `G ∘ (1 + Ψ)` is an affine image of `g ∘ Ψ`.
  Joining `G ∘ θ` to `θ` by a cutoff fails: the Levi-form
  error is of the order of the largest `G''`, where `θ < 0`. That `G''` is
  large: `g` comes from the lemma of `Hypersurface.lean`, with
  `C * deriv g ≤ iteratedDeriv 2 g` on the values of `Ψ` where `Ψ ≠ Ψst`.
  Near the sphere the values of `1 + Ψ` there fill `(-2 * γ - γ ^ 2, 0]`,
  and `C` grows as `γ` shrinks. So `g` can be neither independent of `γ` nor
  affine on those values. The smoothed maximum of issue 11 cannot choose
  between the two either, since `G ∘ θ ≥ θ`. And Cieliebak–Eliashberg's
  Corollary 4.3 asserts only $J$-convex levels, so `Ψ` itself is not
  plurisubharmonic there. The design follows Step 5 of the book's proof of
  Theorem 8.5 instead: the pieces are joined before any reparametrization.
  The joined function `f` is the level function `(1 + Ψ) ∘ Φ.symm` on the
  handle and `θ` farther out. Near the sphere the two agree where the
  handle ends, because `Ψ = Ψst` there. Away from the sphere both are
  positive where the handle ends, so a convex combination joins them
  without meeting `{f ≤ 0}`. A single convex `h` then makes `h ∘ f`
  strictly plurisubharmonic on `{f ≤ 0}`. On the handle the levels of
  `f` are `J`-convex by `isManifoldLeviPosLevelAt_comp_modelChart_symm`
  (14d15a), and `h` is chosen last, by compactness, as in *The route past
  the points of slope one (#12632)*; it is not the `G` above.
  Elsewhere it holds because `θ` is strictly plurisubharmonic and `h` is
  convex and increasing (Tau Ceti's
  `IsManifoldStrictlyPlurisubharmonicAt.scalar_comp`). Outside `U`,
  `h ∘ f` is `h ∘ φ`, which is why `exists_surround` is stated with an
  `h`. No neighbourhood depends on `h`.

- `Surround/Implant.lean` (issue 14d20), with `V`, `s`, `t`,
  `modelDisc k m` and `finrank ℂ E = k + m` as for issues 14d9–14d15, and
  `H γ = {p | t p ≤ γ ^ 2 ∧ s p ≤ (1 + γ) ^ 2}` the handle of 14d8 and 14d15.
  - `IsJOrthogonallyAttached.exists_modelSurround_implant`: let `φ` be
    smooth, strictly plurisubharmonic at every point of `{x | φ x ≤ 0}`,
    with `0` a regular value; let `ι` be a disc as in 14d9 with
    `IsJOrthogonallyAttached E φ ι`; let `[T2Space M]` hold; and let `U` be
    an open set containing `ι '' closedBall 0 1`. There are:
    - `σ`, `Φ`, `V₀ ⊆ W₀` and `θ` as `exists_normalForm` gives them for
      `O = univ`, for `U` and for some `N`;
    - `γ ∈ Ioo 0 1` and `γ' ∈ Ioo γ 1` with `H γ' ⊆ Φ.source` and
      `Φ '' H γ' ⊆ U`;
    - `Ψ` and `g` as `exists_modelSurround` gives them for `a = 2` and
      `γ`;
    - a smooth `f : M → ℝ` and an `h : ℝ → ℝ` with `ContDiff ℝ ∞ h`.
    They satisfy:
    - `f =ᶠ[𝓝 x] φ` for every `x ∉ W₀ ∪ Φ '' H γ'`;
    - `f = (1 + Ψ) ∘ Φ.symm` on `Φ '' H γ`;
    - every `x` with `f x ≤ 0` has `f =ᶠ[𝓝 x] θ`, or `x ∈ Φ '' H γ` and
      `f =ᶠ[𝓝 x] (1 + Ψ) ∘ Φ.symm`;
    - `h 0 = 0`, `∀ y, 0 < deriv h y`, `∀ y, 0 ≤ iteratedDeriv 2 h y`,
      and `h ∘ f` strictly plurisubharmonic at every point of
      `{x | f x ≤ 0}` (the proof takes the `h` of step 8 below);
    - `0` is a regular value of `f`;
    - `ι '' closedBall 0 1 ⊆ {x | f x < 0}`.
    `exists_surround` is then `ψ = h ∘ f`, and 14e reads `ψ` near `ι 0`
    through `Φ`, where `Ψ = e ∘ Ψst`.

    The choices are made in this order, each by the statement named:
    1. `c`, `N₀` and `γ₁` by `exists_modelSurround_margin` for `a = 2`.
       They depend on `k` and `m` only. Then `N = N₀ + 2`.
    2. `σ`, the frame, `Φ`, `V₀`, `W₀` and `θ` by `exists_normalForm`
       for `O = univ`, `U` and `N`. None of these depends on `γ`.
    3. `γ₀` by `isManifoldLeviPosLevelAt_comp_modelChart_symm`
       for `Φ`, `c` and `N₀`.
    4. `ε ∈ Ioo 0 (min γ₀ γ₁)` with
       `Φ '' {p | t p ≤ ε ^ 2 ∧ (1 - ε) ^ 2 ≤ s p ∧ s p ≤ (1 + ε) ^ 2} ⊆ V₀`.
       These compact sets lie in `Φ.source` and decrease, as `ε → 0`, to
       `modelDisc k m '' sphere 0 1`. Its image `ι '' sphere 0 1` lies in
       the open set `V₀`.
    5. `γ' ∈ Ioo 0 ε` with `Φ '' H γ' ⊆ U` and with `0 < φ (Φ p)` for
       `p ∈ H γ'` with `s p ≤ (1 - ε) ^ 2`. The first holds because the
       `H γ'` decrease to `modelDisc k m '' closedBall 0 1`. For the
       second, `φ ∘ ι ∘ σ` has a positive minimum on `closedBall 0 (1 - ε)`
       (`pos`), and each point of `H γ'` lies within `γ'` of a core point,
       so uniform continuity on a compact handle gives it. Then `γ ∈ Ioo 0 γ'`.
    6. `Ψ` and `g` by `exists_modelSurround_margin` for `γ`. `1 + Ψ` has
       the same derivatives as `Ψ`, so it has the margin `c * γ ^ N₀` on
       the complex tangencies of its levels. So by step 3, the levels of
       `(1 + Ψ) ∘ Φ.symm` are `J`-convex at the points of `Φ '' H γ`
       (`IsManifoldLeviPosLevelAt`).
    7. A smooth `β : V → ℝ` with values in `[0, 1]`, equal to `1` on `H γ`
       and with compact support inside `H γ'`: Mathlib's
       `exists_contDiff_support_eq_eq_one_iff` for the closed set `H γ`
       and the open set `{p | t p < γ'' ^ 2 ∧ s p < (1 + γ'') ^ 2}`,
       `γ < γ'' < γ'`,
       whose closure `H γ''` lies in `H γ'`. Then
       `f = θ + (β ∘ Φ.symm) * ((1 + Ψ) ∘ Φ.symm - θ)` on `Φ.target`, and
       `f = θ` elsewhere.
    8. `h` by compactness. `K = {x ∈ Φ '' H γ | f x ≤ 0}` is compact, as
       `H γ` is and `f` and `Φ` are continuous. At each of its points
       `f` agrees near `x` with `θ`, strictly plurisubharmonic there by
       14d19, so `IsManifoldLeviPosLevelAt` holds by
       `IsManifoldStrictlyPlurisubharmonicAt.isManifoldLeviPosLevelAt`,
       or with `(1 + Ψ) ∘ Φ.symm`, for which step 6 gives it
       (`IsManifoldLeviPosLevelAt.congr_of_eventuallyEq` in both cases).
       `exists_isManifoldStrictlyPlurisubharmonicAt_comp_of_isCompact`
       gives `C ≥ 0`; take `h y = (Real.exp (b * y) - 1) / b` with
       `b = C + 1`, so that `h 0 = 0`, `0 < deriv h`,
       `0 ≤ iteratedDeriv 2 h` and `C * deriv h ≤ iteratedDeriv 2 h`.
       Then `h ∘ f` is strictly plurisubharmonic on `K`, and at the
       other points of `{f ≤ 0}`, where `f` agrees with `θ`, by Tau
       Ceti's `IsManifoldStrictlyPlurisubharmonicAt.scalar_comp`. `h`
       depends on `γ` and on `Φ`, and nothing is chosen after it.

    The checks:
    - On `H γ' \ H γ` we have `Ψ = Ψst`.
    - Where moreover `(1 - ε) ^ 2 ≤ s`, the point lies in `V₀` by step 4,
      so `(1 + Ψ) ∘ Φ.symm = θ` there and `f = θ`.
    - Where `s ≤ (1 - ε) ^ 2`, `φ > 0` by step 5 and
      `modelLevel k m ≥ 1 - (1 - ε) ^ 2 > 0`. `θ` is `φ` or lies between
      the two, so `f` is a convex combination of positive numbers.
    - So `{f ≤ 0}` meets only the parts where `f` is `θ` or the level
      function of the model. Strict plurisubharmonicity of `h ∘ f` then follows from
      step 8, and the regular value from the regular value `-1`
      of `Ψ`, from 14d19 (no critical point in `W₀`) and from that of `φ`.
    - The disc lies in `Φ '' (modelDisc k m '' closedBall 0 1)`, where
      `Ψ < -1`.

  *Comparison with `φ`.* `f` is `φ` off `W₀ ∪ Φ '' H γ'`. Both sets lie in
  `U`, and `U` may be taken as small as wished. On the part of
  `Φ '' H γ'` where `s ≤ (1 - ε) ^ 2` we have `φ > 0`, so no point of
  `W = {φ ≤ 0}` is lost there. Near the sphere, `φ x ≤ 0 → f x ≤ 0` needs
  two facts that no statement gives:
  - (P1) `Ψ ≤ Ψst` on `H γ`. It holds on the cylinder `t = δ ^ 2`,
    `s ≤ 1`, where `Ψ = -1 < Ψst`, but 14d7's route makes it fail for
    `a < 64`, so for `a = 2` (its *Route*, step 4).
  - (P2) `modelLevel k m (Φ.symm x) ≤ 0` wherever `φ x ≤ 0` near the
    sphere.

  (P2) does not follow from the statements, and fails for some charts
  that they allow. Along the sphere the zero sets of `φ ∘ Φ` and of
  `modelLevel k m` are tangent. Over each point of the sphere both are
  graphs `s - 1 = q (y, w)`, up to third order, over the transverse
  directions `y` (along `Complex.I • u`, `u` tangent to the sphere) and
  `w`. For the model, `q = 2 * t`. (P2) asks that `q` for `φ ∘ Φ` be at
  least this. $J$-convexity of `∂W` bounds `q` below in the `y` directions,
  but not necessarily by the model's bound. In the `w` directions it
  gives only that `q w + q (Complex.I • w)` is positive. So `q` may be negative along some
  `w`, as it is near the origin for a boundary that is locally
  `Re z₁ = |z₂| ^ 2 + 2 * Re (z₂ ^ 2)` in `ℂ²`. A complex-linear frame
  cannot remove that term; a holomorphic change of the chart at second
  order along the core could. So
  `W ⊆ {ψ ≤ 0}` cannot be had from the statements above. What does hold
  is that `{ψ ≤ 0}` and `W` agree outside `W₀ ∪ Φ '' H γ'`, which lies in
  any given neighbourhood `U` of the disc.

  *Decision.* `exists_surround` asks neither `ψ ≤ φ`, nor `ψ ≤ h ∘ φ`,
  nor `W ⊆ {ψ ≤ 0}`. The construction gives neither of the first two: on the
  handle `ψ` is `h ∘ (1 + Ψ) ∘ Φ.symm`, and where `θ ≠ φ` near the sphere
  it differs from `h ∘ φ` at second order with either sign.
  Cieliebak–Eliashberg's Theorem 8.5 (a) does not give such a bound
  either: it fixes the function only near `∂₋W` and away from the disc.
  The third is the weaker form that the review of the design (#4863)
  suggested, and (P2) shows that the statements of 14d1–14d20 do not give
  it. Issue 19 uses `exists_surround` as stated: `{ψ ≤ 0}` agrees with `W`
  outside `U`, contains the disc in its interior, and, by issue 14e, has
  in `U ∩ {ψ ≤ 0}` no critical point other than `ι 0` and those of `φ`. If issue
  19 finds that it needs `W ⊆ {ψ ≤ 0}`, it proposes the change in an
  issue. There are two routes: state (P1) in 14d7, which needs standard
  leaves of slope at most `a` there (its *Route*, step 4), and correct
  `Φ` along the core at second order by a holomorphic map, so that (P2)
  holds.

- `Surround/Basic.lean` (issues 14d and 14e). Issue 14d proves
  `IsJOrthogonallyAttached.exists_surround`, Cieliebak–Eliashberg's
  Theorem 8.4 (§8.2) in the form of *The statements* above. The book
  deduces Theorem 8.4 from its Theorem 8.5 through Lemma 8.7 and
  Corollary 8.9. The design follows the proof of Theorem 8.5 instead,
  for one disc and the integrable `J` of this section, and states
  neither Theorem 8.5 nor its homotopies. Proposition 5.55 is issues
  14d9–14d13; Steps 2–4 of that proof (Corollary 8.1 and
  Proposition 3.26) are issues 14d16–14d19; and its Step 5, the model of
  Theorem 4.2 and Corollary 4.4 carried over by (8.1), is issues
  14d1–14d8, 14d14, 14d15, 14d15a and 14d20. What is left to 14d is a short
  assembly. Its hypotheses are those of *The statements*: `φ` smooth,
  `∀ x, φ x ≤ 0 → IsManifoldStrictlyPlurisubharmonicAt E φ x`,
  `IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) φ 0`, `[FiniteDimensional ℂ E]`, and `ι`,
  `IsJOrthogonallyAttached E φ ι`, `[T2Space M]` and `U` as there.
  1. Put `k = finrank ℝ F`. Then `k ≤ finrank ℂ E`, by Tau Ceti's
     `IsTotallyReal.two_mul_finrank_le` at `0`, with the injectivity of `J` and
     of the `mfderiv` of the embedding. Write
     `finrank ℂ E = k + m`, and let `L` be the linear isometry
     equivalence `(stdOrthonormalBasis ℝ F).repr.symm` from
     `EuclideanSpace ℝ (Fin k)` onto `F`. Then `ι ∘ L` is a disc as in
     14d9: a smooth embedding, as a composite with a diffeomorphism (as
     `ι ∘ σ` in 14d18), with the same tangent images as `ι`, attached
     by `IsJOrthogonallyAttached.comp_linearIsometry`, and with the same
     image of `closedBall 0 1`, since `L` maps that ball onto the ball.
  2. `exists_modelSurround_implant` (issue 14d20) for `φ`, `ι ∘ L` and
     `U` gives `f` and `h`. Put `ψ = h ∘ f`.
  3. The checks. `ψ` is smooth, and `h` has the properties that the
     statement asks. For `x ∉ U`, `x ∉ W₀ ∪ Φ '' H γ'`, since both sets
     lie in `U` (`W₀ ⊆ U ∩ Φ.target` by 14d19, `Φ '' H γ' ⊆ U` by
     14d20); so `f =ᶠ[𝓝 x] φ` and `ψ =ᶠ[𝓝 x] h ∘ φ`. As `h` is strictly
     increasing with `h 0 = 0`, `ψ x ≤ 0 ↔ f x ≤ 0` and
     `ψ x < 0 ↔ f x < 0`, which give strict plurisubharmonicity on
     `{ψ ≤ 0}` and the disc in `{ψ < 0}` from 14d20. `0 = h 0` is a
     regular value of `ψ` by `TauCeti.IsRegularValue.scalar_comp`
     (`RegularValue/CriticalSet.lean`).
  For `F = 0` the sphere is empty; 14d19 and 14d20 cover that case, so
  the assembly needs no separate argument. Issue 14e proves
  `IsJOrthogonallyAttached.exists_surround_critical`, making the
  restriction of `ψ` to the disc a function with one critical point, at
  its centre, which the model handle function of issue 14c describes
  there. It reads `ψ` near `ι 0` through `Φ`, where `Ψ` is a
  reparametrization of `Ψst` (`exists_modelSurround`), so it repeats
  steps 1–3 with the further data that 14d20 gives.

Expected sizes: 300 lines for each of issues 14a and 14b, 400 for 14c,
the sizes of the table below for the numbered parts of 14d,
150 for 14d and 400 for 14e.

### `Geometry/Symplectic/Weinstein/Handle/`

The symplectic side of the converse: Cieliebak–Eliashberg's Morse and
Weinstein theory before Theorem 13.9.

- `Cobordism.lean` (issue 15): Weinstein cobordisms between two regular
  levels; elementary cobordisms (critical points in one level).
- `Linearization.lean`, `StableDisc.lean` and `AttachingSphere.lean`
  (issues 15c–15e, after issue 15b in
  `Analysis/ODE/LyapunovPerron/ParameterDerivative.lean`): the stable disc
  of a nondegenerate critical point is isotropic and its boundary sphere is
  an isotropic sphere in the contact lower level (from Tau Ceti's
  `Contact/Isotropic.lean`); see *Stable discs* below.
- `Model.lean` (issue 16b) and `Attachment.lean` (issues 16c and 16d):
  the standard Weinstein handle of index `k` on `ℂᵏ × ℂᵐ`, and the
  attachment of handles, stated inside one manifold; see *Handles and
  attachment* below.
- `Homotopy/` (issues 17 and 18): normal forms of Weinstein
  homotopies near a critical point and near a stable disc, and the
  removal of birth–death points; with `Weinstein/Rescale.lean`, the
  rescaling of the Liouville form. Issue 17 is its design issue; see
  *Normal forms of homotopies* below.

Expected size: 450 lines for issue 15; issues 15b–15e, 16b–16d and
18a–18g are sized by the table.

#### Stable discs

Issue 15a, the design issue of the stable discs, fixed this subsection.
Throughout, `hW : IsWeinsteinStructure ω X f`, and `p` is a critical point
with `IsManifoldNondegenerateCriticalPoint` (Tau Ceti), of index
`k = manifoldMorseIndex f p`.

**Birth–death points are left out.** At such a point the zero of `X` is not
hyperbolic and its stable set is not a disc. Handles are attached only at
nondegenerate points (issues 16b, 19 and 20; the isotopy of 16d needs no
nondegeneracy), and Weinstein homotopies pass
through birth–death points only in issue 18, which treats them by their
normal form. So every statement below assumes `p` nondegenerate, and issue
15e assumes it of every critical point in the cobordism.

**Lean form.**

- The flow of `X` is Tau Ceti's `globalFlow X _ hW.isCompleteVectorField`
  (`Geometry/Manifold/IntegralCurve/GlobalFlow.lean`), named
  `IsWeinsteinStructure.flow hW : Flow ℝ M` with `flow_apply`, so that the
  smoothness argument is not repeated. Its conformal scaling,
  $\varphi_t^*(\iota_X\omega)=e^t\,\iota_X\omega$ and
  $\varphi_t^*\omega=e^t\omega$, is Tau Ceti's (`Liouville/Scaling.lean`),
  used as it is.
- The stable disc of `p` in the cobordism between `a` and `b` is
  `hW.flow.stableSet p ∩ f ⁻¹' Icc a b`, with Tau Ceti's `Flow.stableSet`
  (`Dynamics/Flow/Stable.lean`), and its boundary sphere is
  `hW.flow.stableSet p ∩ f ⁻¹' {a}`. Neither gets a definition. The stable
  set lies in `f ⁻¹' Iic (f p)`, since `f` increases along orbits.
- Isotropic means, pointwise: for a map `γ : N → M` from any manifold,
  differentiable at `y`, with `range γ ⊆ hW.flow.stableSet p`, the forms
  `ι_X ω` and `ω` vanish on the image of `mfderiv γ y`. No predicate for
  isotropic sets is added; this form covers every `C¹` parametrization and
  needs no manifold structure on the stable set.
- For the sphere, the lower level is the boundary of the Weinstein domain
  `{x | f x ≤ a}` of `IsWeinsteinStructure.isWeinsteinDomain_scalarRegularSublevel`,
  with its contact form `fillingContactForm`. Isotropic there means Tau
  Ceti's `IsHorizontalMap` for the kernel distribution of that form, which
  `SmoothForm.isHorizontalMap_kerDistribution_iff_mpullback_eq_zero` turns
  into the vanishing of a pullback of `ι_X ω`.

**The route.** Route (a): Tau Ceti already has the local stable manifold
theorem at a hyperbolic zero of a `C^n` field on a finite-dimensional
normed space, `ContinuousLinearMap.exists_localStableGraph_of_contDiffAt`
(`Analysis/ODE/LyapunovPerron/VectorField.lean`): the confined forward
solutions start on a `C^n` graph `z ↦ z + g z` over a ball in `range P`,
and tend to the zero. The dichotomy it needs comes from
`ContinuousLinearMap.exists_projection_exponential_bounds`
(`Analysis/ODE/ExponentialDichotomy/Hyperbolic.lean`), whose hypothesis
is hyperbolicity in real form: no `v, w`, not both zero, with
`A v = -θ • w` and `A w = θ • v`. Route (b) is not taken: it would carry a
homotopy through issues 16–21, and Tau Ceti's adapted pseudo-gradients
are set on compact manifolds. Three pieces are missing:

1. The bound in time. The isotropy argument writes
   $(\iota_X\omega)(d\iota\,v)=e^{-t}(\iota_X\omega)(d(\varphi_t\circ\iota)\,v)$,
   and the same with $\omega$, and lets `t → ∞`. It needs
   `d(φ_t ∘ ι)` bounded in `t`. Tau Ceti's theorem does not state this,
   but its proof builds the solutions as Lyapunov–Perron fixed points in
   bounded continuous curves, whose derivative in the parameter
   (`fderiv_lyapunovPerronSolution_apply`) is a bounded curve; issue 15b
   exposes it.
2. Hyperbolicity and the index (issue 15c). The gradient-like inequality,
   to second order at `p`, makes $v\mapsto H(v,Av)$ positive definite, for
   `A` the linearization of `X` and `H` the Hessian of `f` in a chart. A
   rotating pair `v, w` would give $H(v,Av)+H(w,Aw)=0$, so `A` is
   hyperbolic. Along $e^{tA}v$ the form $H$ increases strictly, so it is
   negative definite on `range P` and positive definite on `ker P`, and
   `finrank (range P) = k`. The Liouville condition at the zero gives
   $\omega_p(Au,v)+\omega_p(u,Av)=\omega_p(u,v)$, so
   $F(t)=\omega_p(e^{tA}u,e^{tA}v)$ solves $F'=F$; on `range P` it tends
   to `0`, so $\omega_p$ vanishes there and $2k\le\dim M$. This gives the
   index bound without the stable manifold.
3. Globalization (issue 15d). For `x` in the stable set, some `φ_T x` lies
   in the open part of the local disc. Inside the ball of confinement, a
   point of the stable set with `f` close to `f p` cannot leave the ball:
   crossing the annulus between half the radius and the radius takes `f`
   up by a fixed amount, as `df(X)` is bounded below there and `X` above,
   while `f` stays below `f p`. So `φ_T ∘ γ` maps the points near `y`
   (continuity at `y`) into the graph, and the chain rule on
   `z = P z + g (P z)` puts its derivative at `y` in the tangent space of
   the graph.

**Lemma list.**

- Issue 15b, `Analysis/ODE/LyapunovPerron/ParameterDerivative.lean`,
  namespace `ContinuousLinearMap`, under the hypotheses of
  `exists_localStableGraph_of_contDiffAt`:
  `exists_localStableGraph_of_contDiffAt_fderiv` gives that theorem's
  `r`, `ρ` and `g` with its conclusions, with `r` at most any given
  `r₀ > 0`, and moreover a family
  `y : E → ℝ → E` such that, for `z ∈ range P ∩ closedBall 0 ρ`,
  `y z` is a confined forward integral curve of `fun _ w ↦ V (x + w)` with
  `y z 0 = z + g z`, each `fun w ↦ y w t` (`t ≥ 0`) is differentiable at
  `z`, and `∃ C, ∀ t ≥ 0, ‖fderiv ℝ (fun w ↦ y w t) z‖ ≤ C`. The family is
  the Lyapunov–Perron solution of the cut-off remainder, and the bound is
  the norm of its derivative into bounded continuous curves; the module
  docstring credits Tau Ceti's proof of
  `exists_localStableGraph_of_contDiffAt`, which it follows.
- Issue 15c, `Weinstein/Handle/Linearization.lean`, with `A` the
  `sectionLinearization` of `X` at `p` (Tau Ceti,
  `VectorBundle/Section/Linearization.lean`) and `H` the bilinear form of
  the Hessian (`hessianQuadraticForm`, by `associated_hessianQuadraticForm`)
  of `f` read in `extChartAt 𝓘(ℝ, E) p`:
  `IsGradientLike.exists_pos_mul_norm_sq_le_hessian` (in `SymplecticGeometry`, a
  `c > 0` with $c\|v\|^2\le H(v,Av)$),
  `IsGradientLike.exists_projection_exponential_bounds` (the dichotomy) and
  `IsGradientLike.finrank_range_eq_manifoldMorseIndex` (for the projection
  of any such dichotomy), all three in `Morse/Linearization.lean`; and
  `IsWeinsteinStructure.two_mul_manifoldMorseIndex_le`
  (`2 * k ≤ finrank ℝ E`), with the dimension bound for isotropic
  subspaces of a nondegenerate form taken from Mathlib, Tau Ceti or the
  library. The identity for $\omega_p$ at a zero,
  `IsLiouvilleVectorField.apply_sectionLinearization_add`, and
  `IsLiouvilleVectorField.apply_eq_zero_of_mem_stableSubspace` ($\omega_p$
  vanishes on `A.stableSubspace`) are in
  `Geometry/Symplectic/Liouville/VectorField.lean`.
- Issue 15d, `Weinstein/Handle/StableDisc.lean`: `IsWeinsteinStructure.flow`
  and `flow_apply`; `IsWeinsteinStructure.apply_le_of_mem_stableSet`
  (`f ≤ f p` on the stable set); `IsWeinsteinStructure.exists_localStableDisc`
  (`Nonempty (hW.LocalStableDisc p A)`, for the structure
  `IsWeinsteinStructure.LocalStableDisc` whose fields are a map
  `ι : A.stableSubspace → M` with `ι 0 = p` and a radius `ρ > 0`, with `ι`
  smooth with injective `mfderiv` on `ball 0 ρ`, its image there in
  the stable set and containing the points of the stable set near `p` with
  `f` near `f p`, and with `φ_t (ι z)` in the source of `e` and
  `e ∘ φ_t ∘ ι` differentiable at `z`, with derivative bounded in `t ≥ 0`,
  `e` the extended chart at `p`; an idempotent `P` commuting with `A`,
  with range `A.stableSubspace` and kernel `A.unstableSubspace`, with
  `x ↦ P (e x - e p)` a left inverse of `ι` on `ball 0 ρ`; so its data
  are `ι`, `ρ` and `P`, and the corestriction `Q` of `P` to
  `A.stableSubspace` is defined from `P`); and the main results
  `IsWeinsteinStructure.interior_apply_mfderiv_eq_zero_of_range_subset_stableSet`
  and `IsWeinsteinStructure.apply_mfderiv_mfderiv_eq_zero_of_range_subset_stableSet`.
- Issue 15e, `Weinstein/Handle/AttachingSphere.lean`, for
  `IsElementaryWeinsteinCobordism ω X f a b` and `p` in the region:
  `IsWeinsteinCobordism.stableSet_inter_preimage_eq_empty` for
  `k = 0` (the stable set is `{p}`), and, for `k = m + 1`,
  `IsElementaryWeinsteinCobordism.exists_attachingSphere`, a smooth
  embedding of the unit sphere of `EuclideanSpace ℝ (Fin (m + 1))` into
  the boundary of `{x | f x ≤ a}` whose image in `M` is
  `hW.flow.stableSet p ∩ f ⁻¹' {a}`, horizontal for the contact form of
  that boundary. The sphere is first a small level of $-H$ in the local
  disc, which every orbit of the disc other than `p` crosses once and
  transversally. That disc must be smooth, as `exists_localStableDisc`
  gives it. The sphere is then carried back to the level `a`, which every
  backward orbit of the stable set reaches since the cobordism is
  elementary, at a time that Tau Ceti's `Flow.levelCrossingTime`
  (`Dynamics/Flow/LevelCrossing.lean`) gives as a continuous function and
  the implicit function theorem makes smooth. With
  `IsHorizontalMap.two_mul_finrank_add_one_le` it gives the index bound
  of issue 15c again, for `k ≥ 1`.

Sources: Cieliebak–Eliashberg [CieliebakEliashberg2012], Chapter 11, for
the stable discs and their isotropy; this design could not check the
numbers of their statements against the book, so each building issue
looks them up and cites them. The stable manifold theorem is the one that
Tau Ceti proves after Chicone and Coppel.

#### Handles and attachment

Issue 16a, the design issue of `Model.lean`, fixed this subsection. It
splits issue 16 (#3540) into 16b–16d.

**The model is not a Weinstein structure.** For `k ≥ 1` the standard
handle's function is unbounded below along its core, so it is neither
proper nor bounded below, and `IsWeinsteinStructure` fails for it. The
model is therefore stated field by field: a symplectic form, a smooth
complete Liouville field, and a Morse function for which the field is
gradient-like (`IsGradientLike`), with one critical point. No predicate
for such a "local Weinstein structure" is added. Every statement below
names the three objects, and only for `k = 0` is the model a Weinstein
structure.

**The model (issue 16b, `Handle/Model.lean`).** On
`V = EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)`, with the
coordinates `p = (x + i y, w)`, `s = |x|²` and `t = |y|² + |w|²` of issue
14c (`JConvex/Surround/Shape/Basic.lean`; the model handle function is in
`JConvex/Surround/Shape/ModelLevel.lean`):

- the form is the constant form of
  `(imInnerSymplecticForm _).prod (imInnerSymplecticForm _)` (Tau Ceti's
  `Geometry/Symplectic/Complex/ImInner/Basic.lean` and
  `SymplecticForm.prod`, `Geometry/Symplectic/Prod/Basic.lean`). It gets
  no definition of its own;
- the field is the linear map `modelHandleField k m : V →L[ℝ] V`,
  $(x+iy,w)\mapsto(-x+2iy,\ w/2)$, with `modelHandleField_apply`;
- the function is 14c's `modelHandle k m a b` $=bt-as$ with `0 < a` and
  `0 < b`. The Stein side and the Weinstein side thus share one function.
  Its Morse data are already proved there (`criticalPoints_modelHandle`,
  `isMorse_modelHandle`, `manifoldMorseIndex_modelHandle`, through Tau
  Ceti's `Morse/Examples/Saddle.lean`), and `Model.lean` imports them
  rather than proving them again.

With $A$ the field, $\omega(Au,v)+\omega(u,Av)=\omega(u,v)$ holds on
each complex line of the first factor ($A=\operatorname{diag}(-1,2)$,
trace `1`) and on the second ($A=\tfrac12$). This holds for either sign
of the area form, so the conventions of *Signs and setting* raise no
question here. Also $d(bt-as)(Ap)=2as+4b|y|^2+b|w|^2$, a positive
definite quadratic form in `p`, so the field is gradient-like with a
constant `δ`. The flow is
$(x+iy,w)\mapsto(e^{-t}x+ie^{2t}y,\ e^{t/2}w)$, and the stable set of `0`
is the core `range (modelDisc k m)` (14c's `modelDisc`), on which the form
vanishes.

Lemma list: `modelHandleField_apply`, `contMDiff_modelHandleField`,
`isLiouvilleVectorField_modelHandleField` (for the constant form above, by
the identity, as `isWeinsteinStructure_constSmooth_norm_sq` does for
the radial field), `modelHandleField_flow_apply` (the explicit value of
`(modelHandleField k m).flow t p`, for Tau Ceti's linear flow
`ContinuousLinearMap.flow` of `TauCeti/Analysis/ODE/Linear.lean`, from
its `flow_apply`), `isCompleteVectorField_modelHandleField` (the curves of
that flow are integral curves), `mvfderiv_modelHandle_modelHandleField` (the
formula above), `isGradientLike_modelHandle_modelHandleField`,
`stableSubspace_modelHandleField`
(`((modelHandleField k m).stableSubspace : Set V) = range (modelDisc k m)`,
by `stableSubspace_prodMap` in real coordinates), the
isotropy
of the core, `range (modelDisc k m) ∩ modelHandle k m a b ⁻¹' {-c} =
modelDisc k m '' sphere 0 √(c / a)` for `0 < c` (the attaching sphere of
the model), and, for `k = 0`, `isWeinsteinStructure_modelHandle_zero`. That
last lemma checks the conditions one by one: the results above,
`isMorse_modelHandle`, and `b ‖p‖²` being proper and bounded below. No flow is defined
here: Tau Ceti's `ContinuousLinearMap.flow` and `stableSubspace` give
the flow of any bounded linear field and the stable set of `0`, as 15c
already uses them. Searched: neither Tau Ceti nor the library has this
hyperbolic Liouville field. Tau Ceti's linear Liouville fields are the
radial one (`Liouville/Radial/`, `isCompleteVectorField_dilation`) and
`cotangentLiouvilleField` on the linear cotangent space
(`isLiouvilleVectorField_cotangentLiouvilleField`), which is not
hyperbolic.

**The Lean form of attachment: route (b).** The converse never builds a
new manifold. Cieliebak–Eliashberg's proof of Theorem 13.9 works inside
the given Weinstein manifold, one elementary cobordism after another, and
Giroux's Section C applies issue 21 to the complement, which is also
given. So the attachment is stated in the setting of `Cobordism.lean`, as
regions of one boundaryless `M`. Route (a), a gluing by `GluedAlong`, is
not taken. It would need a Weinstein structure carried across the glued
region, a contact neighbourhood theorem for isotropic spheres and a
framing, and no statement of issues 17–21 would use the glued manifold.
A gluing construction, if a later part needs one, gets a design issue of
its own.

The statement is that the upper sublevel of a Weinstein cobordism is the
lower domain with the stable sets of its critical points attached, in
the form of an isotopy along the flow. For
`hW : IsWeinsteinCobordism ω X f a b` (any number of critical levels;
elementary cobordisms are a case), put
`K = {x | f x ≤ a} ∪ ⋃ p ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc a b,
hW.isWeinsteinStructure.flow.stableSet p`.

```lean
theorem IsWeinsteinCobordism.exists_diffeomorph_image_sublevel_eq
    (hW : IsWeinsteinCobordism ω X f a b) {g : M → ℝ}
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g)
    (hgX : ∀ x, g x = 0 → 0 < mvfderiv 𝓘(ℝ, E) g x (X x))
    (hK : K ⊆ {x | g x < 0}) (hgb : ∀ x, g x ≤ 0 → f x < b) :
    ∃ τ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ τ ∧ (∀ x, 0 ≤ τ x) ∧
      (∀ x, f x ≤ a → τ x = 0) ∧
      (∀ x ∈ ⋃ p ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc a b,
        hW.isWeinsteinStructure.flow.stableSet p, τ x = 0) ∧ HasCompactSupport τ ∧
      ∃ Ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
        (∀ x, Ψ x = hW.isWeinsteinStructure.flow (τ x) x) ∧
        Ψ '' {x | g x ≤ 0} = {x | f x ≤ b}
```

So any sublevel `{g ≤ 0}` with `X` pointing out along its boundary, that
contains `K` in its interior and stays below `b`, is moved onto
`{f ≤ b}` along the orbits of `X`, without moving `{f ≤ a}` or the stable
sets in `K`. This is the
form in which issue 19 can say that the domain a surrounding produces is
the lower domain with the handles attached (the note of the review of
#6050). The proof uses `ω` only through the flow and the gradient-like
condition. Nondegeneracy of the critical points is not needed, so
birth–death points are allowed.

- **Issue 16c** (`Handle/Attachment.lean`): the orbit facts.
  (1) Under `hgX`, an orbit meets `g ⁻¹' {0}` at most once, going from
  `g < 0` to `g > 0`. This is a fact about any flow; its case `g = f`, at
  a regular level of `f`, gives `eq_levelCrossingTime_iff` (15e), and it
  comes from the library's `Geometry/Manifold/IntegralCurve/Monotone.lean`
  applied to the orbits, with no statement of its own in
  `Attachment.lean`, so that 15e does not import it.
  (2) The backward orbit of every point of `{f ≤ b}` enters `{g < 0}`:
  it reaches `{f ≤ a}`, or it stays in the compact region, where its
  limit set consists of critical points
  (`IsGradientLike.exists_flow_apply_le_or_mapClusterPt_atBot`),
  which lie in the open set `{g < 0}`.
  (3) The forward orbit of every point of `g ⁻¹' {0}` reaches
  `f ⁻¹' {b}`. Otherwise it would tend to a critical point `q`, of which
  there are finitely many in the region, and the point would lie in
  `K ⊆ {g < 0}`.
  (4) The crossing times of `g ⁻¹' {0}` and of `f ⁻¹' {b}`
  (`Flow.levelCrossingTime`) are smooth where the crossing exists,
  through the library's `contMDiffOn_flow_levelCrossingTime` as in 15e, and
  the crossing time of `f ⁻¹' {b}` from `g ⁻¹' {0}` is bounded, as
  `g ⁻¹' {0}` is compact.
- **Issue 16d** (`Handle/Attachment.lean`): the theorem. On the open set
  of points whose orbits cross `g ⁻¹' {0}`, write `x = φ_s y` with
  `y ∈ g ⁻¹' {0}`. Then put `Ψ (φ_s y) = φ_{s + T y · μ s} y`, where
  `T y` is the time from `y` to `f ⁻¹' {b}` and `μ` is a fixed smooth
  bump with these properties: it vanishes for `s ≤ -δ`, where `δ` is
  less than the time any orbit takes from `{f ≤ a}` to `g ⁻¹' {0}`; it
  increases to `1` at `0`; and it then decreases back to `0` slowly
  enough that `1 + T y · μ' s > 0`. Put `Ψ = id` elsewhere. Each orbit
  is then reparametrized by an increasing diffeomorphism, so `Ψ` is a
  bijection whose inverse is smooth by the inverse function theorem.

**The local normal form belongs to issue 17.** Cieliebak–Eliashberg also
make a Weinstein structure standard near a nondegenerate critical point
`p`: up to a Weinstein homotopy fixed away from `p`, it agrees near `p`,
through a chart `Φ` with `Φ 0 = p`, with the constant form above,
`modelHandleField k m` and `f p + modelHandle k m a b`. That is a statement
about homotopies, so issue 17 designs it with the rest of
`Handle/Homotopy/` (18d), and issue 16b gives it its target.

**The framing.** No statement of issue 16 takes a framing. Inside one
manifold the handle is already there, and its attaching sphere is the
one of 15e. A framing of the conformal symplectic normal bundle (Tau
Ceti's `Geometry/Contact/ConformalSymplecticNormal.lean`) is what tells
two attachments along the same isotropic sphere apart when the index is
below half the dimension. So it would enter only where two cobordisms
are compared, and issue 17 plans no such statement (*Normal forms of
homotopies*). In the model, at each
point of the attaching sphere the factor `ℂᵐ` lies in the contact
hyperplane, is `ω`-orthogonal to the sphere, and is symplectic. So it
represents the conformal symplectic normal space, of real rank `2m`, the
rank that `IsHorizontalMap.finrank_conformalSymplecticNormal_add`
gives ($2(k-1)+2m+1=2n-1$), and the model sphere comes with a constant
framing.

**Index zero.** The model for `k = 0` is a Weinstein structure
(`isWeinsteinStructure_modelHandle_zero`). The stable set of a minimum is the
point itself (`IsWeinsteinStructure.stableSet_eq_singleton_of_manifoldMorseIndex_eq_zero`,
15e), so in the attachment theorem `hK` asks only that the minimum lie
in `{g < 0}`, and a new component of the sublevel is a ball around it.
No separate statement is needed.

Sources: Cieliebak–Eliashberg [CieliebakEliashberg2012], Chapters 11 and
12, for the standard handle and for Weinstein cobordisms. As in *Stable
discs*, this design could not check the numbers of their statements
against the book, so each building issue looks them up and cites them,
and records in `ERRATA.md` any error it finds. The attachment theorem is
the Weinstein form of the handle-attachment theorem of Morse theory
(Milnor, *Morse Theory*, §3).

#### Normal forms of homotopies

Issue 17, the design issue of `Handle/Homotopy/`, fixed this subsection.
It splits issue 18 (#3542) into 18a–18g.

**What the converse needs.** The statements of Cieliebak–Eliashberg's
Chapter 12 that their proof of Theorem 13.9 uses are few. Theorem 13.9
follows from the cobordism version, Theorem 13.4, by induction over
sublevels, and Theorem 13.4 from Proposition 13.12. Its proof uses
Corollary 12.13 (from Proposition 12.12: near a critical point, a
Weinstein structure can be made equal to any local one with the same
critical value and index), Proposition 12.14 (the same near a stable
disc, for a local structure that agrees with the given one on the disc),
and Lemma 12.1 (i) with Corollary 12.3 (i) (rescaling the Liouville form
by a positive function, with fixed function). Their proofs rest on
Lemmas 12.8 and 12.9 and on Proposition 9.23 (a). The other statements
of the chapter serve their Chapter 14 on flexible structures, which no
milestone of this part needs, and are not planned:

- two structures with the same function and isotopic attaching spheres
  (Lemmas 12.18 and 12.23, through the holonomy of Lemmas 12.5–12.7): the
  proof of Proposition 13.12 never compares two cobordisms, so no
  statement takes a framing either;
- creation and cancellation of pairs of critical points
  (Propositions 12.21 and 12.22, through Lemma 12.10);
- a structure adjusted to a handle decomposition: the decomposition that
  Proposition 13.12 uses is a choice of regular levels with at most one
  critical value between neighbours. It needs no homotopy: regular values
  exist in every interval (`IsGeneralizedMorse.exists_isRegularValue_mem_Ioo`),
  and `IsWeinsteinCobordism.isElementary_iff` makes each piece
  elementary. Reordering critical values (Lemma 12.20) is not used.

One statement is added that the book does not need: the library's
Weinstein structures allow birth–death points, theirs do not
(Definition 11.10). So a structure is first made Morse by a homotopy
(issue 18g); issue 20 or 21 applies it before the induction.

**Barriers.** Every homotopy below either keeps the function fixed, or
changes it only on a compact set, with values within a given `ε > 0` of
the values of `f` at the critical point `p` it is about (in 18f, on
the disc; 18g glues such changes at infinitely many points and keeps a
given barrier instead). The conclusions say which, so that every
regular value of `f` farther than `ε` from those values stays a regular value of every
`f t`: a regular barrier of the constant family `fun _ ↦ f` that
keeps that distance is one of the homotopy, and steps glue by `.trans`
at those levels, as *Decisions* asks (the note of the review of #5426).
Each statement of 18c–18f and 18g2 that changes the function gives this
as a conclusion, near a point in the form
`∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo (f p - ε) (f p + ε) →
∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (g t) c` for the family `g`; with the
function fixed, it says `∀ t, g t = f`.

**Local structures.** As for the model of 16b, a structure near a point
is stated field by field, on an open set `U : Opens M` as a manifold: a
symplectic form on `U`, a smooth Liouville field of it, gradient-like for
a function on `U` (Tau Ceti's `IsLiouvilleVectorField` and the library's
`IsGradientLike` on the manifold `U`). It is not complete and its
function is not proper, so it is not an `IsWeinsteinStructure`; no
predicate is added. That the homotopy ends at a structure equal to the
local one near `p` means that their restrictions to some open `U' ∋ p`
agree (forms pulled back by `Subtype.val`).

**Lemma list.**

- **Issue 18a** (`Weinstein/Rescale.lean`; Lemma 12.1 (i), Remark 12.2 (a),
  Corollary 12.3 (i)). For `hW : IsWeinsteinStructure ω X f` and a smooth
  `h : M → ℝ` with `0 < h` and `0 ≤ dh(X)`:
  `rescaledForm ω X h` (in `Liouville/Rescale.lean`, for a smooth field and
  function, without `hW`), the form `mextDerivₗ 𝓘(ℝ, E) 1`
  of the smooth 1-form `h • ι_X ω`, with `rescaledForm_def`;
  `rescaledField X h` (also there), the field
  `x ↦ (h x / (h x + dh(X x))) • X x`, with
  `rescaledField_apply`; `IsWeinsteinStructure.rescale`
  (`IsWeinsteinStructure (rescaledForm ω X h) (rescaledField X h) f`; its
  primitive is `h • ι_X ω`: `interior_rescaledField_rescaledForm`, in
  `Liouville/Rescale.lean`); and
  `IsWeinsteinStructure.isWeinsteinHomotopy_rescale`, the family
  `t ↦` rescaling by `1 - t + t h`, a Weinstein homotopy from `(ω, X, f)`
  to the rescaled structure with function `f` at every time. The form is
  nondegenerate since its top power is `h ^ (n - 1) (h + dh(X))` times
  that of `ω`; pointwise, the building issue may argue on the kernel
  instead. The field is `X` times a function with values in `(0, 1]`, so
  it is complete; if neither library has that fact for a field multiplied
  by a bounded positive function, it is added with Tau Ceti's flows.
  Issue 19 uses 18a for `h = g' ∘ f` with `g'' ≥ 0`, the Liouville form of
  `W(J, g ∘ f)` near the boundary of the surrounding (Proposition 13.12,
  step 4), and again for the chain of homotopies that ends the proof of
  Theorem 13.4. Expected size: 350 lines.
- **Issue 18b** (`Handle/Homotopy/LiouvilleField.lean`; Lemma 12.9 for an
  isotropic submanifold that is a point, its steps 1 and 2). With `ω` and
  `f` fixed: if `X` and `X'` are Liouville fields of `ω` on `M` and on an
  open `U ∋ p`, both gradient-like for `f` near `p`, where `p` is a
  nondegenerate critical point of `f` or the centre of a birth–death
  chart, then there is a family `Y t` of Liouville fields of `ω`, each
  gradient-like for `f`, equal to `X` off a compact subset of `U` and at
  `t = 0`, and to `X'` near `p` at `t = 1`. So
  `IsWeinsteinHomotopy (fun _ ↦ ω) Y (fun _ ↦ f)` when `(ω, X, f)` is a
  Weinstein structure (completeness: the fields equal `X` off a compact
  set). The proof writes `X' - X` as the Hamiltonian field of a function
  `H` on a ball around `p` vanishing at `p` (by a Poincaré lemma on a
  ball; Mathlib, Tau Ceti and the library are searched for one first), and
  cuts `t H` off; the estimate $|H|\le\alpha\,r\,|df|$ holds in a Morse or
  birth–death chart, where $|df(sv)|\le|df(v)|$ for $0\le s\le1$; for
  `X'` far from `X` the book takes finitely many small steps.
  Name: `IsWeinsteinStructure.exists_isWeinsteinHomotopy_field_eq_nhds`.
  Expected size: 400 lines.
- **Issue 18c** (`Handle/Homotopy/Function.lean`; Proposition 9.23 (a), the
  Weinstein case). With `ω` and `X` fixed: if `X` is gradient-like for
  `f` and, on an open `U ∋ p`, for `f'` with `f' p = f p`, where `p` is a
  critical point of `f` and of `f'` as in 18b, then for every `ε > 0`
  there is a homotopy `f t` of functions for which `X` is gradient-like, equal to `f` off a
  compact subset of `U` and at `t = 0`, to `f'` near `p` at `t = 1`, with
  values in `Ioo (f p - ε) (f p + ε)` where it differs from `f`, and with
  no critical point there but `p`. Each `f t` is generalized Morse, so
  `(ω, X, f t)` is a Weinstein homotopy with the barriers of *Barriers*.
  Name: `IsWeinsteinStructure.exists_isWeinsteinHomotopy_function_eq_nhds`.
  Expected size: 350 lines.
- **Issue 18d** (`Handle/Homotopy/CriticalPoint.lean`; Proposition 12.12,
  hyperbolic case, and Corollary 12.13). The local normal form: for
  `hW : IsWeinsteinStructure ω X f`, `p` a nondegenerate critical point
  of `f` of index `k`, the only zero of `X` in an open `U ∋ p`, a local
  structure `(ω', X', f')` on `U` with `p` a nondegenerate critical point
  of `f'` of value `f p` and index `k`, the symplectic orientation of
  `ω'` at `p` being that of `ω` (`ERRATA.md`), and `ε > 0`, there is a
  Weinstein homotopy
  `(ω t, X t, f t)` starting at `(ω, X, f)`, equal to it off a compact
  subset of `U`, with `p` the only zero of `X t` in `U`,
  ending equal to `(ω', X', f')` near `p`, with the barriers of *Barriers*.
  If `ω' = ω` on `U`,
  `IsWeinsteinStructure.exists_isWeinsteinHomotopy_field_function_eq_nhds`
  gives one with `ω t = ω`, and with `f t = f` if also `f' = f` on
  `U`. The proof follows the book, with a linear step that 18b
  and 18c do not give. Darboux charts for `ω` and `ω'` at `p` (Tau Ceti's
  `IsSymplectic.exists_standardDarbouxChart`) let the local structure be
  pulled back so that `ω' = ω` is the constant form near `p` in one
  chart. There let `A` and `A'` be the linearizations of `X` and `X'` at
  `p`, and `Q` and `Q'` the Hessians of `f` and `f'`. Each of `A`, `A'`
  is a linear Liouville field of the constant form (`A - ½ I` lies in
  the symplectic Lie algebra), hyperbolic with a stable subspace of
  dimension `k` (`IsGradientLike.exists_projection_exponential_bounds`, in
  `Morse/Linearization.lean`, and the isotropy of `IsLiouvilleVectorField.apply_eq_zero_of_mem_stableSubspace`),
  and the Hessian is a Lyapunov form of it (`Morse/Linearization.lean`).
  Two such fields need not have a common Lyapunov form, and 18b keeps
  the function while 18c keeps the field, so neither applies to
  `(X, f)` and `(X', f')` at once. The steps:
  1. 18b replaces `X` near `p` by its linearization `A`, both being
     gradient-like for `f` near `p`; then 18c replaces `f` by `f p + Q`,
     for which `A` is gradient-like too. At the end the same two steps,
     in the other order, go from `(A', f p + Q')` to `(X', f')`.
  2. A path `A t` from `A` to `A'` of hyperbolic linear Liouville fields
     of the constant form, each with a stable subspace of dimension `k`.
     The form `ω` pairs generalized eigenvectors of eigenvalues `λ` and
     `μ` only if `λ + μ = 1`, so the sums of the generalized eigenspaces
     of real part below `0`, above `1`, and in `(0, 1)` are isotropic,
     isotropic and symplectic, the first two paired by `ω` and both
     `ω`-orthogonal to the third. A path in `Matrix.symplecticGroup`
     (Tau Ceti's `isPathConnected_symplecticGroup`) conjugates the field
     to a block form `C ⊕ (I - Cᵀ) ⊕ (½ I + B)`, with `C` of eigenvalues
     of negative real part and `B` in the symplectic Lie algebra, of
     eigenvalues of real part in `(-½, ½)`. The segments from `C` to `-I`
     and from `B` to `0` stay among such fields and end at
     `modelHandleField k m`, so `A` and `A'` are both joined to it.
  3. Each `A t` has a Lyapunov form (Tau Ceti's
     `hasLyapunovForm_iff_forall_eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul`),
     its negative index is `k`
     (`ContinuousLinearMap.sigNeg_toQuadraticMap_eq_finrank_stableSubspace`),
     and it serves all fields near `A t`
     (`HasLyapunovForm.exists_eventually_nhds`). By compactness there
     are times `0 = t₀ < … < t_N = 1` and forms `R_i` such that `R_i` is
     a Lyapunov form of `A t` for all `t` in `[t_i, t_{i+1}]`.
  4. 18c moves the function from `f p + Q` to `f p + R_0` with the field
     `A` fixed. Then for each `i`, 18b moves the field near `p` from
     `A t_i` to `A t_{i+1}` with the function `f p + R_i` fixed, and 18c
     moves the function from `f p + R_i` to `f p + R_{i+1}` with the field
     `A t_{i+1}` fixed; the last move goes to `f p + Q'`. The homotopies
     glue by `IsWeinsteinHomotopy.trans` at the barriers of *Barriers*.
  The spectral splitting of step 2 is proved for any finite-dimensional
  real symplectic vector space in
  `LinearAlgebra/Symplectic/LiouvilleSpectrum.lean`, and its block form
  (#9445) goes under `LinearAlgebra/Symplectic/` too; step 3 is stated
  for any finite-dimensional real normed space in
  `Analysis/ODE/LyapunovBilinForm.lean`. The target
  of 16b is the case `(ω', X', f')` = the constant form, `modelHandleField
  k m` and `f p + modelHandle k m a b` read through the chart: the
  corollary `IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_modelHandle_nhds`.
  Name of the theorem:
  `IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhds_of_isManifoldNondegenerateCriticalPoint`.
  Expected size: 600 lines.
- **Issue 18e** (`Handle/Homotopy/IsotropicLift.lean`; Lemma 12.8). In the
  model `ℂᵏ × ℂᵐ` with the constant form of 16b, a smooth field `Y` on
  `ℝᵏ` (the core `range (modelDisc k m)`) extends to the Liouville field
  $\hat Y(x+iy,w)=Y(x)+i\,(y-DY(x)^{T}y)+w/2$, tangent to the core and
  equal to `Y` there, so its zeros on the core are those of `Y`. Let `K`
  be a compact subset of `ℝᵏ` and `P` a positive definite symmetric form
  on `ℝᵏ` such that, at every zero $x_0$ of `Y` in `K`, the form
  $y\mapsto P(y,\,y-DY(x_0)^{T}y)$ is positive definite. Then, on a
  neighbourhood of `K` in the model, the zeros of $\hat Y$ are those of
  `Y` on the core; at each, the linearization of $\hat Y$ is block
  triangular with diagonal blocks $DY(x_0)$, $I-DY(x_0)^{T}$ and
  $\tfrac12 I$, and `P` is a Lyapunov form of the middle block, whose
  eigenvalues thus have positive real part. So the nullity and the
  dimension of the stable subspace are those of `Y` at $x_0$. If moreover
  `Y` is gradient-like for `ψ` near `K`, then $\hat Y$ is gradient-like
  for $\hat\psi=\psi(x)+P(y,y)+|w|^2$ near `K`. The hypothesis on `P` is
  needed. For `P` the standard form it says that the symmetric part of
  $DY(x_0)$ is below `I`; for `k = 2` the field `Y x = M x` with
  $M=\begin{pmatrix}1/2&3\\0&1/2\end{pmatrix}$ is gradient-like for a
  quadratic form `ψ`, yet $\psi+|y|^2+|w|^2$ decreases along $\hat Y$ at
  $y=\varepsilon(1,1)$. An eigenvalue `1` of $DY(x_0)$ gives zeros off the
  core, and an eigenvalue of real part above `1` a larger stable
  subspace. For one zero, a `P` exists exactly when the eigenvalues of
  $DY(x_0)$ have real part below `1`. For `Y = -x` and `P` the standard
  form, $\hat Y$ is `modelHandleField k m` on the first factor, which
  serves as a check. Names: `isotropicLiftField`,
  `isotropicLiftField_apply`, `isLiouvilleVectorField_isotropicLiftField`,
  `isotropicLiftField_apply_of_mem_range_modelDisc`,
  `exists_nhds_isGradientLike_isotropicLiftField`. 18f, as #9427 fixed it,
  does not use it, so no issue carries it to a manifold.
  Expected size: 400 lines.
- **Issue 18f** (`Handle/Homotopy/StableDisc.lean`; Proposition 12.14,
  with the disc forms of Lemma 12.9 and Proposition 9.23). The design
  issue #9427 fixed this entry and split it into 18f1–18f4 and the
  theorem. The folder `Homotopy/` keeps the file apart from 15d's
  `Handle/StableDisc.lean`. Throughout, `hW : IsWeinsteinStructure ω X f`
  on a Hausdorff, second countable `M`, `p` is a nondegenerate critical
  point of `f`, and `F` is a real inner product space with
  `finrank ℝ F = manifoldMorseIndex 𝓘(ℝ, E) f p`. For an open `U`,
  `ω|U`, `X|U` and `f|U` are the restrictions through `Subtype.val`, as
  in 18b.

  *The disc.* As in 14b, a smooth embedding `ι : F → M`
  (`IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι`) with `ι 0 = p` (unused by
  18f) and
  `Δ = ι '' closedBall 0 1`, together with some `1 < r` and
  `ι '' ball 0 r ⊆ hW.flow.stableSet p`. A closed disc in the stable
  set extends to a larger open one, since the stable set continues
  along backward orbits, and a radial diffeomorphism then makes its
  source `F`. Issue 19 takes `ι` from the stable disc of its elementary
  cobordism, and uses the same `ι` for 14b. For `k = 0`, `Δ = {p}`,
  the sphere is empty, and the statement holds with the constant
  homotopy.

  *The local structure and its agreement.* As in *Local structures*,
  `(ω', X', f')` on `U : Opens M` with `Δ ⊆ U`: `ω'` closed on `U` (18f
  asks no more),
  `X'` smooth and Liouville for `ω'`, `f'` smooth, and `X'`
  gradient-like for `f'` (`IsGradientLike` on the manifold `U`).
  Proposition 12.14 asks that the two structures coincide on `Δ` and
  near `∂Δ`. Here:
  - on an open `N ⊆ U` with `ι '' sphere 0 1 ⊆ N` and `p ∈ N`, the
    restrictions of `ω'`, `X'`, `f'` to `N` equal those of `ω`, `X`, `f`;
  - at every point `x` of `Δ`, `X' x = X x` and `f' x = f x`;
  - the forms: for some `1 < r'` with `ι '' ball 0 r' ⊆ U`, the
    pullbacks of `ω'` and `ω|U` along `ι` agree on `ball 0 r'`
    and every form `ω|U + s • (ω' - ω|U)`,
    `s ∈ Icc 0 1`, is nondegenerate at the points of `Δ`.
  The last item is what the relative Moser theorem needs (point 4 of
  #9427). It holds when the forms agree at the points of `Δ`, the
  literal reading of the book, and when both tame one almost complex
  structure there. Agreement near `p` is not in the book's statement:
  it lets the proof do without the lift of 18e and without the moves of
  18b and 18c at `p`, and the proof of Proposition 13.12 has it, since
  its step 1 makes the structure standard near `p` (Corollary 12.13,
  issue 18d) and its step 3 keeps it fixed there. So issue 19 applies
  18d before 18f, and 18f does not build on 18d (point 5). No
  hypothesis on `f'` at `p` is needed: near `p` it is `f`.

  *The statement.* With these hypotheses and `0 < ε`, the theorem
  `IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhdsSet_of_subset_stableSet`
  gives families `ωt`, `Xt`, `ft`, a compact `C ⊆ U` and opens `N'`,
  `U'` with `ι '' sphere 0 1 ⊆ N'`, `p ∈ N'`, `N' ⊆ N`, `Δ ⊆ U'` and
  `U' ⊆ U`, such that
  - `IsWeinsteinHomotopy ωt Xt ft`, with `ωt 0 = ω`, `Xt 0 = X`,
    `ft 0 = f`;
  - for every `t` and every `x ∈ Cᶜ ∪ N'`: `(ωt t).val x = ω.val x`,
    `Xt t x = X x` and `ft t x = f x` (fixed off `C`, near `∂Δ` and near
    `p`, as step 3 of Proposition 13.12 needs);
  - the restrictions of `ωt 1`, `Xt 1`, `ft 1` to `U'` equal those of
    `ω'`, `X'`, `f'` to `U'`;
  - if `ω' = ω|U`, then `ωt t = ω` for every `t`;
  - the barriers of *Barriers*, with the set `f '' Δ` in place of a
    value: `ft t '' C ⊆ thickening ε (f '' Δ)` for every `t`, and
    `∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ thickening ε (f '' Δ) →
    ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c`.

  *The proof.* Along `Δ` off `p`, `df ≠ 0`, and the gradient-like
  inequality is an open condition there; near `p` everything is fixed.
  So the field and the function can be moved along `Δ` in one cut-off
  step each, without the small steps of Lemma 12.9, step 2, or the lift
  of Lemma 12.8. Issue 18e (merged) is therefore not used by 18f.
  1. *The form* (point 4). The Moser diffeotopy of 18f2, on the
     manifold `U` with `K = Δ` and `O = N`, gives `χ`, fixing `Δ` and an
     open `N' ⊆ N` (around `ι '' sphere 0 1` and `p`) at all times,
     supported in a compact subset of `U` as close to `Δ` as needed,
     with `χ_1^* ω' = ω` near `Δ`. The local structure
     `χ_1^*(ω', X', f')` has form `ω` near `Δ` and still meets the
     hypotheses along `Δ` and on `N'`: `χ_1` fixes `Δ` pointwise, so its
     derivative is the identity on the tangent spaces of the disc, to
     which `X` is tangent (18f1). If `ω' = ω|U`, `χ` is the identity;
     this gives the clause `ωt t = ω`.
  2. *The field* (18f3), with `ω` and `f` fixed: from `X` to
     `χ_1^* X'` near `Δ`. That field is gradient-like for `f` near
     `Δ`: near `p` it is `X`, and at the other points of `Δ` it equals
     `X`, with `df (X x) > 0` (the library's
     `isGradientLikeAt_of_mvfderiv_apply_pos`).
  3. *The function* (18f4), with `ω` and the field of step 2 fixed:
     from `f` to `f' ∘ χ_1` near `Δ`.
  4. *Back along `χ`.* The pull-back of the structure of step 3 along
     the diffeotopy `t ↦ χ_t⁻¹`, by `IsWeinsteinHomotopy.pullback_diffeotopy`
     (#9461), is a Weinstein homotopy ending equal to `(ω', X', f')` near
     `Δ`. Its functions keep the regular values
     (`IsRegularBarrier.comp_diffeomorph`, #9461), and their values on
     `C` stay in the thickening once `χ` (chosen first) moves only the
     points of a neighbourhood of `Δ` on which `f` and `f'` take values
     in it.
  The steps glue by `IsWeinsteinHomotopy.trans` at the barriers of
  *Barriers*. Expected size: 300 lines.

  The parts, in this order:
  - **18f1** (`Handle/StableDisc.lean`): the field is tangent to a disc
    in the stable set.
    `IsWeinsteinStructure.mem_range_mfderiv_of_image_subset_stableSet`:
    for `γ : N → M` differentiable at `y` with injective `mfderiv`, `N`
    modelled on a space of dimension `k`, and `γ '' V ⊆
    hW.flow.stableSet p` for a neighbourhood `V` of `y`, the vector `X (γ y)` is in
    the range of `mfderiv γ y`. Otherwise `(t, w) ↦ φ_t (γ w)` is an
    immersion of dimension `k + 1` at `(0, y)` with values in the stable
    set; a flow time `T` carries the points near `γ y` into the image of
    the local stable disc of 15d
    (`LocalStableDisc.exists_stableSet_inter_subset_image_ball`), and its
    left inverse `LocalStableDisc.π` would then give an injective linear
    map from dimension `k + 1` to dimension `k`. Expected size: 200
    lines.
  - **18f2** (`Geometry/Symplectic/Moser/Isotopy.lean`, existing): the
    Moser diffeotopy along a compact set, fixed where the forms agree.
    Let `σ₀`, `σ₁` be closed two-forms on a boundaryless Hausdorff
    second countable manifold, `g : Q → M` a smooth embedding of a
    boundaryless manifold with equal pullbacks of `σ₀` and `σ₁`,
    `K ⊆ range g` compact, every `σ₀ + s • (σ₁ - σ₀)`, `s ∈ Icc 0 1`,
    nondegenerate at the points of `K`, `O` open with `σ₁ = σ₀` on `O`,
    `L ⊆ O` compact, and `V ⊇ K` open. Then there are a diffeotopy `χ`
    and an open `O' ⊇ L`, `O' ⊆ O`, such that `χ` fixes the points of
    `K` and of `O'` at all times, fixes the points outside a compact
    subset of `V`, and `χ_1^* σ₁ = σ₀` near `K`. Proof: the relative
    primitive
    `TauCeti.SmoothEmbedding.exists_smoothForm_relative_primitive_sub_eq_zero_of_eqOn`
    (`TubularNeighborhood/RelativePoincare.lean`), which vanishes near `L`;
    then
    `TauCeti.SmoothForm.exists_diffeotopy_fix_eventually_mpullback_eq_of_timeDeriv`
    (`Moser/Family.lean`) with that primitive constant in time, on its
    domain intersected with `V ∪ O'`; its Moser field vanishes where the
    primitive does. Name (the existing lemma, generalized):
    `TauCeti.SmoothEmbedding.exists_diffeotopy_fix_eventually_mpullback_eq`.
    In 18f, `g` is `ι` on `ball 0 r'`, `K = Δ` and `L` is a compact
    neighbourhood, inside `N`, of `ι '' sphere 0 1` and `p`. Expected
    size: 250 lines.
  - **18f3** (`Handle/Homotopy/LiouvilleField.lean`, existing; the disc
    form of Lemma 12.9, step 1): fields along a disc with `ω` and `f`
    fixed. For a smooth embedding `ι : F → M` with
    `Δ = ι '' closedBall 0 1 ⊆ U`, an open `O`, and a smooth Liouville
    field `X'` of `ω|U` with `X' = X` at the points of `Δ` and on `O`,
    gradient-like for `f` near each point of `Δ`, and `f` without
    critical points on `Δ \ O`: a Weinstein homotopy `(ω, Y t, f)` with
    `Y 0 = X`, `Y t = X` off a compact subset of `U` and on an open
    `O'` around any given compact subset of `O`, and `Y 1 = X'` near
    `Δ`. Proof: the closed one-form `ι_{X' - X} ω` vanishes at the points
    of `Δ`, so its pullback to `ball 0 r'` is `dh` with `h = 0` on
    `closedBall 0 1`; the library's
    `TauCeti.SmoothEmbedding.exists_mextDeriv_eq_and_mpullback_eq`
    (`RelativePoincare.lean`) gives `H` near `Δ` with `dH = ι_{X' - X} ω`
    and `H ∘ ι = h`, so `X' - X` is the Hamiltonian field of `H`, and
    `H` and `dH` vanish at the points of `Δ`; on `O`, `dH = 0`, so `H`
    vanishes near the points of `Δ ∩ O`. For a cut-off `β` equal to `1`
    near `Δ` and supported in its `δ`-neighbourhood,
    `X + X_{βH} = (1 - β) X + β X' + H X_β` with `H X_β = O(δ)`, and
    it equals `X` where `β = 0` or `H = 0`, which for small `δ` covers
    a neighbourhood of the given compact subset of `O`. A convex
    combination of gradient-like fields of `f` is gradient-like, and
    `|df|` is bounded below near `Δ \ O`, so for small `δ` the fields
    `X + t X_{βH}` are gradient-like for `f`, and
    `isWeinsteinHomotopy_add_smul_hamiltonianVectorField` concludes.
    Name: `IsWeinsteinStructure.exists_isWeinsteinHomotopy_field_eq_nhdsSet_image_closedBall`.
    Expected size: 300 lines.
  - **18f4** (`Handle/Homotopy/Function.lean`, existing; Proposition
    9.23 along a disc): functions along a disc with `ω` and `X` fixed.
    For a compact `K ⊆ U` in place of `Δ` (18f passes `Δ`), `O` as in
    18f3, `X` without zeros on `K \ O`, and `f'` smooth on `U`
    with `X` gradient-like for `f'` near each point of `K`, `f' = f` on
    `K` and on `U ∩ O`: for every `ε > 0` a Weinstein homotopy
    `(ω, X, G t)` with `G 0 = f`, `G t = f` off a compact `C ⊆ U` and on
    `O`, `G 1 = f'` near `K`,
    `G t '' C ⊆ thickening ε (f '' K)`, every critical point of `G t` in
    `C` a critical point of `f`, and every regular value of `f` outside
    the thickening a regular value of every `G t`. The family is
    `f + t β (f' - f)`. Near `K`, `X` is gradient-like for both `f` and
    `f'`, and in the derivative the term `t (f' - f) dβ` is small for
    the cut-off of `IsCompact.exists_cutoff_of_forall_eq_zero`, as
    `f' - f` vanishes on `K`. Name:
    `IsWeinsteinStructure.exists_isWeinsteinHomotopy_function_eq_nhdsSet`.
    Expected size: 300 lines.

  Issue 19 uses the theorem in step 3 of Proposition 13.12. There the
  local structure is that of the $J$-convex function of
  Cieliebak–Eliashberg's Lemma 8.7, which equals `f` on `Δ` and near
  `∂Δ` and `p`, and whose gradient field equals `X` along `Δ`. Issue
  19 checks the hypothesis on the forms; if it does not hold there, a
  design issue adds the isotropic neighbourhood step that the book
  takes instead, through `IsIsotropicMap.exists_symplectomorphism_opens`
  (`Neighborhood/Isotropic.lean`).
- **Issue 18g** (`Handle/Homotopy/BirthDeath.lean`): removing birth–death
  points. The design issue #10810 fixed this entry and split it into
  18g1–18g4 and the theorem. The library's Weinstein structures allow
  birth–death points and Cieliebak–Eliashberg's do not (Definition
  11.10), so issue 20 or 21 first makes the function Morse; issue 20
  (#3544) can then use the sublevel exhaustion of a Morse function
  directly (note of the review of #8716).

  *Why not the book's route.* The embryonic case of Proposition 12.12
  brings the structure near the point to a model, through the stable
  half-disc of Lemma 9.35. That half-disc is a centre-stable manifold of
  a degenerate zero, and neither library has centre manifolds (Tau Ceti's
  `Analysis/ODE/CenterEquation.lean` treats only the reduced scalar
  equation). Of the steps of 18b–18d, those of 18b and 18c take a
  birth–death chart, but every step of 18d after its change of chart
  needs a linearization with a positive Lyapunov form, which a
  birth–death zero does not have: its linearization has a kernel. Since
  18g only needs the point removed, it perturbs the given field and
  function directly near the point, with the form fixed. No normal form
  of the field is needed, and Lemma 9.35 and the embryonic case of
  Proposition 12.12 are not planned.

  *The local removal.* Let `φ` be a birth–death chart of `f` at `p`, with
  coordinates `z = (x, y)`, `x` the cubic coordinate, so that `f` reads
  `N z = f p + x³/3 + ½ Σ wᵢ yᵢ²` (`BirthDeathChart.normalForm`), and let
  `V` be the reading of `X`, so that
  `c (‖V z‖² + ‖DN z‖²) ≤ DN z (V z)` near `0`, as in 18b.
  1. *The linearization.* On `y = 0` the inequality gives
     `‖V (x, 0)‖ ≤ x² / c`, so `DV 0` vanishes on the `x` axis; on
     `x = 0` it gives `⟪y, W L y⟫ ≥ c' ‖y‖²`, some `c' > 0`, for the
     `y`-block `L` of `DV 0` and `W = diag wᵢ`, so `L` is injective. So
     the range of `DV 0` is a hyperplane that misses the `x` direction `v₀`: there is
     a covector `μ` with `μ ∘ DV 0 = 0` and `μ v₀ = 1`.
  2. *The family.* Let `Ỹ` be smooth with `Ỹ 0 = v₀`. For `λ > 0` put
     `V_s = V + s λ Ỹ` and `N_s = N + s μ`; along the cubic coordinate
     `N_s` is Tau Ceti's `birthDeathPotential (-s)`, so no new definition
     is needed (note of the review of #8716). Then `DN_s z v₀ = x² + s`,
     so `N_s` has no critical point for `s > 0`. In
     `DN_s (V_s) = DN (V) + s μ (V z) + s λ DN z (Ỹ z) + s² λ μ (Ỹ z)`,
     the first term is at least `c (‖V z‖² + x⁴ + ‖y‖²)`; the second is
     `O(‖z‖²)` since `μ ∘ DV 0 = 0`, and is absorbed by the third,
     `λ x² (1 + O(‖z‖)) + λ O(‖y‖ ‖z‖)`, for `λ` large, and by the first
     for `s` small; the last is about `s² λ`. So there are `λ`, `r`,
     `s₀ > 0` and `c' > 0` with
     `c' (‖V_s z‖² + ‖DN_s z‖²) ≤ DN_s z (V_s z)` for `‖z‖ < r` and
     `s ∈ [0, s₀]`.
  3. *On the manifold.* `Ỹ` is the reading of the Hamiltonian field of
     a function `H` linear in the chart, with `dH p` chosen by the
     nondegeneracy of `ω` at `p`. With cut-offs `β`, `β'` equal to `1`
     near `p` and supported in the chart ball, the family is
     `X + s λ X_{βH}` and `f + s β' (μ ∘ chart)`, for `s = s₀ t`. The
     fields stay Liouville (`X_{βH}` is Hamiltonian) and complete (equal
     to `X` off a compact set). Where `β` or `β'` is not `1`, `df` is
     bounded below, so for `s₀` small the fields stay gradient-like for
     the functions there (the open conditions of `Morse/GradientLike.lean`,
     such as `exists_isOpen_forall_isGradientLikeAt_of_norm_mvfderiv_sub_le`)
     and the functions have no critical points there; the values stay
     within `ε` of `f p`.

  The parts, in this order:
  - **18g1** (`Morse/BirthDeath/Removal.lean`, in
    `Geometry/Manifold/`): steps 1 and 2, on the model space `E`, for a
    `C²` map `V : E → E` with `V 0 = 0` and the inequality on a
    neighbourhood of `0`. Names:
    `BirthDeathChart.exists_comp_fderiv_eq_zero_and_apply_eq_one` (step
    1, with `v₀ = φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1)`),
    `BirthDeathChart.fderiv_normalForm_add_smul_apply_pos` (no critical
    point for `s > 0`), and
    `BirthDeathChart.exists_mul_le_fderiv_normalForm_add_smul_apply_add_smul`
    (step 2). Expected size: 300 lines.
  - **18g2** (`Handle/Homotopy/BirthDeath.lean`): step 3. For
    `hW : IsWeinsteinStructure ω X f` on a Hausdorff `M`, a birth–death
    chart `φ` of `f` at `p`, an open `U ∋ p` and `ε > 0`: a compact
    `K ⊆ U` with `p ∈ interior K` and families `Xt`, `Ft` with
    `IsWeinsteinHomotopy (fun _ ↦ ω) Xt Ft`, `Xt 0 = X`, `Ft 0 = f`,
    `Xt t x = X x` and `Ft t x = f x` for `x ∉ K`,
    `Ft t '' K ⊆ Ioo (f p - ε) (f p + ε)`, every critical point of `Ft t`
    in `K` equal to `p`, no critical point of `Ft 1` in `K`, and the
    barriers of *Barriers*. The Weinstein homotopy is assembled as in
    `isWeinsteinHomotopy_add_smul_hamiltonianVectorField` and
    `IsWeinsteinStructure.isWeinsteinHomotopy_of_eqOn_compl`, with the
    function changing too. Name:
    `IsWeinsteinStructure.exists_isWeinsteinHomotopy_notMem_criticalPoints_of_birthDeathChart`.
    Expected size: 400 lines.
  - **18g3** (`Geometry/Manifold/Flow/Complete.lean`, existing):
    completeness after changes near infinitely many points. Let `v` be a
    complete `C¹` field, under the hypotheses of
    `TauCeti.IsCompleteVectorField.of_eqOn_compl`, `U i` pairwise
    disjoint open sets and `K i ⊆ U i` compact sets such
    that every integral curve of `v` that starts in `K i` stays in `U i`
    for `t ∈ [0, 1]`. Then every `C¹` field `w` equal to `v` off `⋃ i, K i`
    is complete. Proof: a maximal integral curve of `w` defined on
    `[0, T)` passes from one `K i` to another only after following `v`
    out of `U i`, which takes time more than `1`; so it meets finitely
    many `K i`, and the argument of `of_eqOn_compl` applies to their
    union. A compactly supported change does not need the condition, but
    infinitely many do: on `ℝ`, a field equal to `1` off intervals
    whose complement has finite length, and large on them, is not
    complete.
    The companion lemma: near a zero `p` of `v`, every integral curve
    stays in a given neighbourhood of `p` for `t` in a given compact set, by continuity of
    the flow. Names:
    `TauCeti.IsCompleteVectorField.of_eqOn_compl_iUnion` and
    `TauCeti.eventually_forall_mem_of_eq_zero`.
    Expected size: 250 lines.
  - **18g4** (`Weinstein/Homotopy.lean`, existing): gluing local
    homotopies with disjoint supports. For `hW`, sets `U i`, `K i` as in
    18g3 for `X`, and for each `i` a Weinstein homotopy
    `(fun _ ↦ ω, Xi i, Fi i)` starting at `(X, f)`, equal to it off
    `K i`, with `|Fi i t x - f x| ≤ C`, and a strictly increasing `b`
    tending to infinity with each `b k` a regular value of every
    `Fi i t`: the family equal to `(Xi i t, Fi i t)` on `K i` and to
    `(X, f)` off `⋃ i, K i` is a Weinstein homotopy with form `ω`, and
    each `b k` is a regular value of each of its functions. Smoothness,
    the Liouville condition, `IsGeneralizedMorse` and the gradient-like
    condition (`isGradientLike_iff_forall_isGradientLikeAt`) are local;
    completeness is 18g3; properness follows from the bound by `C`; the
    barrier is `isRegularBarrier_const`. Name:
    `IsWeinsteinStructure.exists_isWeinsteinHomotopy_of_locallyFinite`.
    Expected size: 350 lines.

  *The theorem* (18g, #8723). With infinitely many birth–death points,
  windows of one width `ε` around their values may leave no regular value
  of `f` outside them, so the statement keeps a barrier that is given
  (note of the review of #8716) and takes the width per point. For
  `hW` on a Hausdorff `M`, a strictly increasing `b` tending to infinity
  with each `b k` a regular value of `f`, an open `U` containing every
  `p` with `Nonempty (BirthDeathChart E f p)`, and `ε > 0`,
  `IsWeinsteinStructure.exists_isWeinsteinHomotopy_isMorse` gives
  `Xt`, `Ft` with `IsWeinsteinHomotopy (fun _ ↦ ω) Xt Ft`, `Xt 0 = X`,
  `Ft 0 = f`, `(Xt t, Ft t)` equal to `(X, f)` off `U`,
  `|Ft t x - f x| < ε`, each `b k` a regular value of every `Ft t`,
  every critical point of `Ft t` one of `f`, and `IsMorse 𝓘(ℝ, E) (Ft 1)`.
  Proof: the birth–death points form a closed discrete set
  (`IsGeneralizedMorse.isDiscrete_criticalPoints`), finite in each
  sublevel (`IsGeneralizedMorse.finite_criticalPoints_inter_preimage_Iic`).
  Choose for each such `p` a width `ε p ≤ min (1 / 2) (ε / 2)` whose window
  misses every `b k` (`f p` is a critical value, so no `b k`, and
  finitely many `b k` lie near it), and
  open `U p ⊆ U` around `p`, inside the window's preimage and free of
  other critical points, pairwise disjoint and locally finite (finitely
  many of the points lie in each sublevel). Shrink
  them by the companion lemma of 18g3, apply 18g2 at each `p`, and glue
  by 18g4. At `t = 1` the critical points outside the `K p` are the
  nondegenerate ones of `f`, near which `Ft 1 = f`. Expected size: 200
  lines.

Sources: Cieliebak–Eliashberg [CieliebakEliashberg2012], Lemma 12.1 and
Remark 12.2, Corollary 12.3, Lemmas 12.8 and 12.9, Proposition 12.12 and
Corollary 12.13, Proposition 12.14, Proposition 9.23, Lemma 9.35,
Definition 11.10, Lemma 8.7, and the proof of Proposition 13.12, whose statement numbers this design checked against the
book. Each building issue cites them and records in `ERRATA.md` any error
it finds.

### `Geometry/Symplectic/Weinstein/SteinHandle.lean`

Issues 19 and 20: Cieliebak–Eliashberg's proof of Theorem 13.9. A
Stein function on the lower part extends across an elementary Weinstein
cobordism attached along isotropic spheres, made totally real by issue
12, by the surrounding of issues 13–14e and the smoothing of issue 11;
the Weinstein structure of the extension is homotopic to the given one by
issue 18. Issue 19 covers one critical level; issue 20 runs the induction
over an exhaustion by regular sublevels (Tau Ceti's
`IsMorse.exists_regular_sublevel_exhaustion`, adapted to generalized Morse
functions), with the condition at infinity of the homotopy.

Expected size: 500 lines each.

### `Geometry/Symplectic/Weinstein/Complement/`

Giroux's paper, for a closed integral symplectic manifold, in the
conventions of *Integral classes and line bundles* in `DESIGN.md`.

- `Liouville/` (issue 22, split into 22a–22h below): Section A, Lemma 7
  and Proposition 5. Lemma 7 changes the Liouville primitive of the
  complement of `Z` by an exact form so that, near `Z`, it is the model
  primitive of a disc bundle; Proposition 5 then makes the complement the
  interior of a Liouville domain `F` (`IsStrongFilling σ univ Y`), with a
  map `F → M` that sends `∂F` onto `Z` as the projection of the unit
  circle bundle of the normal bundle of `Z`. *Giroux's Section A* below
  gives the statements, the construction and the steps.
- `DiscBundle/` (issue 23, split into 23a–23e below): Corollary 8, from
  Proposition 5: a symplectic diffeomorphism of the disc bundle of area
  $1/k$ in the normal bundle of `Z`, with the form of the connection, onto
  the complement in `M` of the skeleton of the Liouville field of
  Proposition 5, extending the tube near `Z`. *Giroux's Corollary 8* below
  gives the statement and the steps.
- `Quasiholomorphic.lean` (issue 24): quasiholomorphic sections
  (Definition 11) and Lemma 12, on the sections and estimates of
  *Asymptotically holomorphic sections*.
- `Transversality/` (issue 25, split into 25h–25n below): the derivative
  transversality of Lemma 14 and the local estimates of Lemmas 15–16.
  *Giroux's Lemmas 14 and 15* below gives the statements and the steps;
  Lemma 16 is #10133.
- `Modification/` and `Weinstein.lean` (issue 26, split into 26a–26g
  below): Proposition 13, quasiholomorphic sections obtained by changing
  the section near the zeros of $\nabla's$, with $-\log|s_k|$ Morse on
  the complement; by Lemma 12, the Liouville field of its primitive
  $d^c$, for the connection, is gradient-like for it, and with the
  Liouville domain of Proposition 5 (issue 22) this gives the Weinstein
  domain `F`. *Giroux's Proposition 13* below gives the statements and
  the steps.
- `Stein.lean` (issue 27): Section C: Cieliebak–Eliashberg's theorem
  (issue 21), its version with the symplectic form fixed (Corollary 18,
  through Moser's argument and *Moser isotopy*), and the rescaling of
  Lemma 19, give the complex manifold `N`, the diffeomorphism onto the
  complement and the Stein function `φ`, with $\omega_\varphi$ the pullback
  of `ω` and no critical point near `Z`.
- `Basic.lean` (issue 28): the milestone,
  `exists_steinFunction_and_weinsteinDomain_compl`: for every large `k`,
  a degree-`k` hypersurface `Z` of part 64 with both conclusions: the
  Stein conclusion of `Stein.lean`, the Stein function with finitely many
  critical points; and a Weinstein domain `F` (`IsWeinsteinDomain`), a
  symplectomorphism of its interior onto the complement of `Z`, which
  extends continuously to `F` and maps `∂F` onto `Z` as the projection
  of the normal circle bundle (Tau Ceti's tubular neighbourhoods). Docstring
  line: "Milestone: *Stein and Weinstein complements of Donaldson
  hypersurfaces*."
- `Skeleton.lean` (issue 29): Remark 3 (Giroux's hypersurfaces are
  Hamiltonian isotopic to the zero sets of part 64, by *Hamiltonian
  flows*) and Corollary 4 (the skeleton of the Weinstein domain, the union
  of the stable manifolds of its critical points, is a finite union of
  isotropic submanifolds, and its complement is symplectomorphic to the
  disc bundle of area $1/k$ in the normal bundle of `Z`, with the form of
  the connection), which follows from the milestone and Corollary 8
  (issue 23). The page asks for both.

Expected sizes: 400 to 500 lines each.

#### Giroux's Section A

Issue 22, Lemma 7 and Proposition 5 [Giroux2017, Section A], split into
22a–22h. The statement follows the conventions of *Integral classes and
line bundles* in `DESIGN.md` and the hypersurfaces of issue 28.

**Setting.** `M` is a closed manifold over a model `I` of a space `E`
with `finrank ℝ E = n + 1`, with a symplectic form `σ`, a compatible
almost complex structure `J` (`σ.Compatible J`), a principal
`Circle`-bundle `P → M` with a connection form `α`
(`IsCircleConnectionForm α`) of curvature `-(2 * π) • σ`, which
`exists_prequantumLineBundle` provides for an integral lift of `[σ]`, and
an integer `k` with `0 < k`. The hypersurface is given by a section: a
smooth section `s : Π x, PowerBundle P k x` whose `(0, 1)`-part is
smaller than its `(1, 0)`-part at each zero, the hypothesis `hdom` of
`isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt`, for the
metric of `(σ, J)` and `D = powerConnection α k`. Then
`Z = s⁻¹' {0}` with `ι = SmoothEmbedding.ofTransverseSection …` is a
symplectic submanifold of codimension two dual to the Euler class of
`PowerBundle P k`, by that theorem and
`dualClass_zeroSet_eq_complexEulerClass_of_norm_dbar_lt`. This is the
form that issue 28 gets from part 64, by
`exists_symplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt` applied
to the `hsm` and `hdom` of `IsUniformlyTransverse.eventually_zeroSet`,
and the section is what
issue 26 needs for $-\log|s|^2$; an abstract codimension-two
submanifold dual to `k[σ]` would give neither. In dimension zero no such
`Z` has the model `E'` with `finrank ℝ E' + 2 = finrank ℝ E`, so the
statements hold vacuously. `k = 0` is excluded: the unit section then
gives `dβ = 0`, no primitive of `σ`, and `Z` may be empty.

**Normalisation.** Write `c = (2 * π * k)⁻¹`. On the complement, the unit
section `u = ‖s‖⁻¹ • s` (`contMDiff_inv_norm_smul_and_norm_eq_one`) has
`D_k u = (i β) • u` with `dβ = k F_α = -2πk σ`
(`exists_powerConnection_eq_smul_of_norm_eq_one`,
`mextDeriv_eq_smul_curvature_of_powerConnection_eq_smul`), so
$\lambda_s=-c\,\beta$ is a primitive of `σ` in the convention of *Signs
and setting* ($d\lambda=\omega$, $\lambda=\iota_X\omega$). Near `Z`, in
polar coordinates $(v,r)$ on the unit circle bundle `S` of the normal
bundle with its connection form `A` (period $2\pi$ on the fibres, and
$dA=-2\pi k\,\iota^*\sigma$ for the connection induced by `α`), the model
primitive is
$$\lambda_0=(r^2/2-c)\,A,\qquad d\lambda_0=r\,dr\wedge A+(1-\pi k r^2)\,\iota^*\sigma,$$
symplectic on the disc bundle of area $\pi r^2<1/k$. This is the area
$1/k$ of Corollary 8 (issue 23) and Corollary 4 (issue 29). In the area
coordinate $t=\pi r^2$ the form $d\lambda_0$ is the library's
`couplingForm A 0 _ (ι^* σ)` on `S × Icc 0 b`, for `b < 1/k`, which is
symplectic up to `t = 0` (`IsCouplingForm.isSymplectic`); this is the
collar of `∂F` that issue 23 glues to the disc bundle. The Liouville field
of $\lambda_0$ is $X_0=(t-1/k)\,\partial_t$, so its flow from the level
$t_0$ reaches `Z` after the time $T=-\log(1-k\,t_0)$, the same from every
point. That uniform time is what makes `F` a sublevel of a completion
below.

**Lemma 7, in Lean.** For a tube `Φ` of 22c and the forms of 22a–22d
(a sketch: the pull-backs are `SmoothForm.mpullback` along the smooth
maps of 22a and 22c, and the building issue fixes their arguments):

```lean
theorem exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive … :
    ∃ (h : M → ℝ) (r₁ : ℝ), 0 < r₁ ∧ tsupport h ⊆ Φ.target ∧ tsupport h ⊆ U ∧
      ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs) ∧
      {p | |p.2| < r₁} ⊆ polarQuotientOpens Φ hs h0 ∧
      (∀ p, 0 < p.2 → p.2 < r₁ →
        (zeroSetPrimitive … - dh) pulled back along
          tubePolarMap Φ hs h0 at p =
        spherePrimitive … at p) ∧
      ∀ x, s x ≠ 0 → ‖s x‖ * ‖mvfderiv I h x‖ ≤ ε
```

where `spherePrimitive` is $\lambda_0$ on `S × ℝ`. The proof: the
difference of the pull-backs of $\lambda_s$ and $\lambda_0$ to
`S × (-r₀, r₀)` is smooth across `r = 0` (22d), closed, and zero on the
slice `r = 0`, so Tau Ceti's relative Poincaré lemma
`TauCeti.SmoothEmbedding.exists_isSmoothForm_relative_primitive` for
the slice gives it a primitive near the slice, which descends to the
punctured tube through `sphereScale` and is cut off. This is Lemma 7 in
the case that Proposition 5 uses; issue 22e compares it with Giroux's
statement and records any difference in `ERRATA.md`.

**Proposition 5, in Lean.** A sketch in the same sense. In the setting
above, with `S` the circle bundle of 22a for `Q = ι *ᵖ P` (the
pull-back by `TauCeti.PrincipalBundle.pullback`), that is, the principal
`Circle`-bundle of unitary frames
`ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)`:

```lean
theorem exists_isStrongFilling_compl_zeroSet … :
    ∃ (h : M → ℝ) (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)),
      tsupport h ⊆ U ∧ (∀ x, s x ≠ 0 → ‖s x‖ * ‖mvfderiv I h x‖ ≤ ε) ∧
      HasCollapsingFilling n σ (nonzeroOpens hs) λ' (𝓘(ℝ, E').prod (𝓡 1))
        fun v ↦ ι (π v)
```

`HasCollapsingFilling n σ O η IS g` says: there are
`W : Type u` with `TopologicalSpace`, `ChartedSpace (EuclideanHalfSpace (n + 1))`,
`IsManifold (𝓡∂ (n + 1)) ∞` and `CompactSpace` instances, `σW`, `Y`, `q : C(W, M)`,
`e : (𝓡∂ (n + 1)).boundary W ≃ₘ⟮𝓡 n, IS⟯ S` and
`Ψ : (𝓡∂ (n + 1)).interior W ≃ₘ⟮𝓡 (n + 1), I⟯ O`, `T : ℝ` and `H : W → ℝ` with
`IsStrongFilling σW univ Y`, `q x = Ψ x` on the charted interior, `Ψ`
pulling the restriction of `σ` back to that of `σW` and `η` back to
`RoughForm.interior Y σW.val`, `q x = g (e x)` on the boundary, and
`0 < T`, `H` smooth, `H = T` on the boundary, `H < T` on the interior and
`mvfderiv (𝓡∂ (n + 1)) H x (Y x) = 1` wherever `0 ≤ H x`.
Here `O = nonzeroOpens hs` is `(range ι)ᶜ` and `λ'` is the corrected
primitive of Lemma 7. The bound on `h` is for the metric
`hc.riemannianBundle`.

The interior is Tau Ceti's charted interior, as in *Weinstein/Basic.lean*
above, and the complement is an open submanifold of `M`, so `Ψ` is a
symplectomorphism of boundaryless manifolds, as issue 28 states it. For
issue 26, 22h also proves that `Ψ` pulls the corrected primitive
$\lambda'$ of Lemma 7 back to Tau Ceti's primitive
`RoughForm.interior Y σW.val` on the interior, and 26b adds the
conditions of 26a on `h`, for a neighbourhood `U` of `Z` and an `ε > 0`
taken as hypotheses, and the height `H : W → ℝ` with its level `T`
inside `HasCollapsingFilling`. ∂F is
identified with the unit circle bundle of the normal bundle by `e`,
then `circleBundleDiffeomorph` onto the unit vectors, then the inverse of `normalSpaceEquivOfTransverseSection`, for the
fibre metric transported along it (22a).

**The construction of `F`.** No real blow-up is built. With $\lambda'$
from Lemma 7, its Liouville field $X'$ equals $X_0$ on the punctured tube
of radius `r₁`. Fix $0<\varepsilon<r_1$. The set $W_\varepsilon$ of
points of the complement outside the open tube of radius $\varepsilon$
is a regular sublevel of a function equal to $-r^2$ on the tube, with
$X'$ pointing out along its boundary; so `isStrongFilling_scalarRegularSublevel`,
on the open submanifold `(range ι)ᶜ`, makes it a strong filling, with
`U = univ`, and its boundary is `S` (radius $\varepsilon$). Its completion
`IsStrongFilling.Completion` (merged *Liouville structures*) is
boundaryless, and `F` is the part of it where the end coordinate is at
most $T=-\log(1-\pi k\varepsilon^2)$: a regular sublevel again, of a
function equal to the end coordinate `s` for `s ≥ 0` and constant deep
in $W_\varepsilon$, so a
strong filling with boundary `{T} × ∂W_ε ≅ S`. The map `q` is the
inclusion on $W_\varepsilon$, and on the end it sends `(s, v)` to
`Φ (sphereScale (v, ρ s))` with
$\pi k\,\rho(s)^2=1-(1-\pi k\varepsilon^2)e^s$, the radial integral curve
of $X_0$; the two agree on the overlap, since the collar flow of the
completion is the backward flow of $X'$ (`isMIntegralCurveOn_collarFlow`)
and the radial curves are integral curves of $X'$. At `s = T` the radius
is `0`, so `q` sends `(T, v)` to `ι (π v)`. On the end, `q` pulls `σ` back
to the completion form (`mpullback_completionEnd_completionForm`),
because $\lambda_0$ along the radial curves is $e^s$ times its value on
$\partial W_\varepsilon$, which is the boundary contact form up to the
sign of *Liouville structures*.

**Steps.**

- 22a, `Geometry/Symplectic/AsymptoticallyHolomorphic/Power/Sphere.lean`: for a principal
  `Circle`-bundle `Q → B` with connection form `α` and `k : ℤ`, the
  unit circle bundle `S` of `PowerBundle Q k`, which is the library's
  smooth principal `Circle`-bundle of unitary frames
  `ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)`
  (`instPrincipalBundleCircleFiber`, `contMDiffFiberBundle_circleFiber`,
  `Geometry/Manifold/VectorBundle/Hermitian/CircleBundle.lean`); no new
  circle bundle is defined, and the unit vectors are reached only through
  `circleBundleDiffeomorph`. On `S`: `Bundle.sphereScale`,
  `(φ, r) ↦ r • φ 1`, smooth on `S × ℝ`, a diffeomorphism of
  `S × Ioi 0` onto the complement of the zero section, stated for any
  smooth Hermitian line bundle in
  `Geometry/Manifold/VectorBundle/Hermitian/Polar.lean`; and
  `PowerBundle.sphereConnectionForm hα k` (`hα : IsCircleConnectionForm α`), the real
  one-form
  $A_\varphi(\xi)=\langle i\,\varphi(1), D_k\text{-vertical part of }\xi\rangle$,
  with `PowerBundle.isCircleConnectionForm_sphereConnectionForm`
  (`IsCircleConnectionForm`) and its curvature `k • F_α`, so that
  `IsCircleConnectionForm.mpullback_curvature` gives
  $dA=\pi^*(k F_\alpha)$; the curvature comes from
  `mextDeriv_phaseForm_powerConnection_apply` for the unit section `τ 1` of a
  smooth local section `τ` of `S`. Also the transport of the fibre metric
  of `ι *ᵖ PowerBundle P k` to the normal bundle of a transverse zero set
  along `normalSpaceEquivOfTransverseSection`, and the identification of
  `PowerBundle (ι *ᵖ P) k` with `ι *ᵖ PowerBundle P k` (Tau Ceti's
  `Topology/VectorBundle/Associated/Pullback.lean`). 350 lines.
- 22b, `Geometry/Symplectic/Fibration/DiscBundle/Basic.lean`: the model form on the total space of
  `PowerBundle Q k`: the pull-back of a closed form `τ` on `B` plus the
  descended Weinstein form `associatedForm` for the weight-`k` action on
  `PowerModel k`, with the area form of `ℂ` and its moment map
  (`weinsteinForm_apply`). Its pull-back to the zero section is `τ`, its
  normal form there is the area form, its pull-back along `sphereScale`
  is $\pi^*\tau+d(r^2/2\cdot A)$, and for $\tau=\iota^*\sigma$ with
  $kF_\alpha=-2\pi k\,\tau$ it is symplectic where $\pi k r^2<1$ and
  equals $d\lambda_0$ there. 400 lines.
- 22c, `Geometry/Symplectic/Weinstein/Complement/Liouville/Tube.lean`: the tube: a partial
  diffeomorphism `Φ` from the disc bundle of some radius `r₀` in
  `PowerBundle (ι *ᵖ P) k` onto a neighbourhood of `Z`, sending the zero
  section to `ι`, pulling `σ` back to the model form of 22b, and whose
  normal derivative is a positive multiple of the inverse of
  `normalSpaceEquivOfTransverseSection`. From
  `HasSymplecticTangentImages.exists_symplectomorphism_opens_of_finrank_eq_two`
  (`Neighborhood/CodimTwo.lean`), as `exists_symplectomorphism_blowupModel`
  (`Blowup/DivisorNeighborhood.lean`) does; the orientation hypothesis
  is the positivity of the normal form of `Z` on the pair
  `(L⁻¹ ℓ, L⁻¹ (i • ℓ))`, for `L` the isomorphism
  `normalSpaceEquivOfTransverseSection`, which `hdom` gives.
  400 lines.
- 22d, `Geometry/Symplectic/Weinstein/Complement/Liouville/Primitive.lean`: `zeroSetPrimitive`,
  the form $\lambda_s=-c\,\langle i u, D_k u\rangle$, smooth by `contMDiffAt_phaseForm_powerConnection`,
  on `Bundle.nonzeroOpens hs`, which is `(range ι)ᶜ`, with
  `mextDeriv_zeroSetPrimitive` ($d\lambda_s=\sigma$); and its pull-back
  along `Φ ∘ sphereScale`, which extends smoothly to `S × (-r₀, r₀)`
  (write $s\circ\Phi(r v)=r\,\hat s(v,r)$ by Hadamard's lemma, with
  $\hat s(v,0)$ the vector `φ 1`, for a frame `φ`, up to a positive factor by the normal
  derivative of 22c; the form does not change under `u ↦ -u`), and
  equals `-c • A` on the slice `r = 0`, since the pull-back of
  `powerConnection α k` to `Z` is the power connection of the pulled-back
  form. 450 lines.
- 22e, `Geometry/Symplectic/Weinstein/Complement/Liouville/Correction.lean`: Lemma 7
  (`exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive` above, now in
  `Complement/Liouville/SmallCorrection.lean` with the conditions of 26a), and the
  Liouville field `X'` of $\lambda'$ (Tau Ceti's
  `SmoothTwoForm.IsNondegenerate.interiorEquiv`), equal to $X_0$ on the
  punctured tube, with $dt(X')=t-1/k$ there. 400 lines.
- 22f, `Geometry/Symplectic/Weinstein/Complement/Liouville/Filling.lean`: the strong filling
  $W_\varepsilon$ and the diffeomorphism of its boundary with `S`.
  350 lines.
- 22g, `Geometry/Symplectic/Liouville/Truncation.lean`: for a strong filling with `U = univ`
  and `T ≥ 0`, the part of its completion where the end coordinate is at
  most `T` is a strong filling with `U = univ`
  (`isStrongFilling_scalarRegularSublevel` in the completion, with
  `isLiouvilleVectorField_completionField`), its boundary is
  diffeomorphic to `∂W` by `x ↦ completionEnd (T, x)`, and its interior
  is the union of the interior of `W` and the end below `T`. It is
  stated for every strong filling, with no reference to `Z`. 350 lines.
- 22h, `Geometry/Symplectic/Weinstein/Complement/Liouville/ZeroSet.lean`: the map `q` and
  Proposition 5, `exists_isStrongFilling_compl_zeroSet`. 450 lines.

22a, 22b and 22g build on merged files only (22a on those of part 64); 22c builds on 22a and 22b,
22d on 22c, 22e on 22d, 22f on 22e, and 22h on 22f and 22g.

#### Giroux's Corollary 8

Issue 23, Corollary 8 [Giroux2017, Section A], split into 23a–23e. The
setting is that of *Giroux's Section A* above, and the statement is the
one that Corollary 4 (issue 29) uses: away from the skeleton of the
corrected Liouville field, `M` is the whole disc bundle of area $1/k$.

**The reading.** The model form `modelForm k (ι^* σ) _` is symplectic on
all of `discBundleOpens (ι *ᵖ P) k`, the disc bundle of area $1/k$
(`isSymplectic_mpullback_subtypeVal_modelForm`), but no compact part of
`M ∖ Z` bounds it: in the area coordinate $t=\pi r^2$ the field
$X_0=(t-1/k)\,\partial_t$ of $\lambda_0$ takes the levels near $t=1/k$ to
the negative end of a symplectization, so the far side of the disc bundle
is reached from the tube only by the backward flow of $X'$, for all
negative times. The design therefore states Corollary 8 as a symplectic
diffeomorphism `Θ` of the whole disc bundle of area $1/k$ onto an open set
`V` of `M`, which extends the tube near the zero section and sends the zero
section to `ι`, and whose complement `M ∖ V` is the skeleton: the points
of `M ∖ Z` whose forward orbit under $X'$ exists for all positive times.
For every $0<\delta<1/k$ the decomposition into two pieces follows at once:
`M` is the union of `M ∖ Θ(D_δ)`, a compact subset of `M ∖ Z` that
contains the skeleton, and of `Θ` of the closed disc bundle of area
$\delta$, meeting along `Θ` of its circle bundle; the backward flow of
$X'$ carries the first piece into every neighbourhood of the skeleton.
This is reading (b) of #12635, proved through the truncated completion of
reading (c). Reading (a), with each `M ∖ Θ(D_δ)` a strong filling of its
own, is not stated: Proposition 5 already gives the Liouville domain, and
the building issues need only `Θ`.

The skeleton gets no definition, as the stable sets of issue 15 get none:
the statement writes the set with Mathlib's `IsMIntegralCurveOn`. On the
Weinstein domain of issue 26 it is the union of the stable sets of the
critical points, which issue 29 shows from the gradient-like property.

**Corollary 8, in Lean.** A sketch in the sense of *Proposition 5, in
Lean*; the hypotheses are those of `exists_isStrongFilling_compl_zeroSet`,
with `ι`, `S` and `π` as there:

```lean
theorem exists_discBundleOpens_diffeomorph_compl_zeroSet … :
    ∃ (h : M → ℝ) (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)),
      -- the filling conclusion of `exists_isStrongFilling_compl_zeroSet` for this `h`
      HasCollapsingFilling n σ (nonzeroOpens hs) λ' (𝓘(ℝ, E').prod (𝓡 1))
          (fun v ↦ ι (π v)) ∧
      HasDiscBundleEmbedding ι k σ hα (ι^* σ) (nonzeroOpens hs) λ'
          (correctedLiouvilleField k α hα hs hσ' hh) ι
```

`HasDiscBundleEmbedding f k σ hα τ O η X g` says: there are
`V : TopologicalSpace.Opens M` and
`Θ : discBundleOpens (f *ᵖ P) k ≃ₘ⟮IB.prod 𝓘(ℝ, PowerModel k), I⟯ V` with

```lean
        (∀ b, (Θ (discBundleZeroSection IB (f *ᵖ P) k b) : M) = g b) ∧
        SmoothTwoForm.IsSymplecticMap
          (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal (modelForm k τ _))
          (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ) Θ ∧
        (∀ φ r, 0 < r → π * k * r ^ 2 < 1 →
          η pulled back along Θ ∘ discBundlePolar (f *ᵖ P) k at (φ, r) =
            spherePrimitive k _ at (φ, r)) ∧
        ∀ x : O, (x : M) ∉ V ↔
          ∃ γ : ℝ → O, γ 0 = x ∧ IsMIntegralCurveOn γ X (Ici 0)
```

Here `λ' = zeroSetPrimitive α k hα hs - dh`, as in Proposition 5, and
`hσ'` is the nondegeneracy of `σ` on `nonzeroOpens hs`. The conclusion
repeats that of Proposition 5 for the same `h`, so that the Liouville
field of the filling and the field whose skeleton bounds `V` agree. Issue 26 takes its field from
Proposition 5 and not from this theorem; issue 29 reconciles the field
of Corollary 8 with that of issue 26, and if issue 26 changes the `h` of
Proposition 5, Corollary 8 may have to be stated for that `h` too.
`Θ` pulls `λ'` back to the model primitive on the punctured disc
bundle, so it carries $X_0$ to $X'$ there, and the range of `ι` lies in
`V`. In dimension zero the statement is vacuous, as Proposition 5
is; `k = 0` is excluded for the same reason.

**The construction of `Θ`.** As in the proof of
`exists_isStrongFilling_interior_diffeomorph_nonzeroOpens`, fix the
function `F` and the radius `ε` of `Filling.lean`, the strong filling
$W_\varepsilon$ outside the open tube of radius $\varepsilon$, and
`T = -log (1 - π k ε²)`. Its completion field is complete
(`isCompleteVectorField_completionField`), so its flow `φ_u` is defined
for all `u`. Write $u(r)=\log\bigl((1-\pi k r^2)/(1-\pi k\varepsilon^2)\bigr)$,
the inverse of `radialRadius k ε` on `(0, 1/√(πk))`, which takes
the values `(-∞, T)`. Then `Θ` is `Ψ` on the part `r < ε` of the disc
bundle, and sends `discBundlePolar (φ, r)` with `r > 0` to the image under
`truncationInteriorDiffeomorph` of `φ_{u(r)} (completionEnd (0, e₀ φ))`,
`e₀` being `tubeSliceDiffeomorph`. The two agree for `0 < r < ε` by
`completionMap_completionEnd`. `Θ` is injective because the map
`(u, x) ↦ φ_u (completionEnd (0, x))` is (23a), and its range is `M`
minus the image of the skeleton of the completion, which is the set of
the statement because `truncationInteriorDiffeomorph` carries the
completion field to $X'$ (it pulls both the form and the primitive back,
and both forms are nondegenerate). `Θ` is symplectic on `r < ε` by the
tube, and on `r > 0` because both sides pull back to the symplectization
form of the slice `r = ε`: on `M` by 23a and the pull-back of `λ'` to
the completion primitive, on the model by 23b. No new neighbourhood
theorem is needed: the tube of 22c, built on the symplectic neighbourhood
theorem and on the model form of 22b (Weinstein's `associatedForm`), is
the only local input, as the review of #3345 asks.

**Steps.**

- 23a, `Geometry/Symplectic/Liouville/Skeleton.lean`: for a strong
  filling `h` with `U = univ` and compact `W`, the flow-out of the
  boundary of the completion, read through Tau Ceti's API for
  `IsLiouvilleCompletion`, which `h.isLiouvilleCompletion_completion`
  provides, with `interior_completionField_completionForm` as `hZ` and
  `isCompleteVectorField_completionField` as `hc`. With
  `ι x = h.completionEnd (0, x)`, the map
  `fun p ↦ flowOf h.completionField p.1 (ι p.2)` is Tau Ceti's, which
  is injective (`IsLiouvilleDomain.injective_flowOf_comp`), a local
  diffeomorphism and an open embedding
  (`isLocalDiffeomorph_flowOf_comp`, `isOpenEmbedding_flowOf_comp`),
  a diffeomorphism of `Ioi 0 ×ˢ univ` onto the end
  (`IsLiouvilleCompletion.cylindricalEndPartialDiffeomorph`), and
  pulls the primitive `-h.completionPrimitive` back to `e^u` times its
  restriction to the boundary
  (`mpullback_globalFlow_comp_eq_symplectization`). 23a adds no map of
  its own, only that the range of the flow-out is the complement of the
  points whose forward orbit stays in `range h.toCompletion`. What it
  uses of `ι` is proved with the end: that `ι` is smooth, immersive and
  injective (`Liouville/Completion.lean`, for every slice
  `x ↦ h.completionEnd (T, x)`, `T > -h.collarWidth`), with range the
  frontier of `range h.toCompletion` (`Liouville/Truncation.lean`); and
  that `flowOf h.completionField t (h.completionEnd (s, x)) =
  h.completionEnd (s + t, x)` (`Liouville/Domain.lean`). It mentions no
  zero set. 200 lines.
- 23b, `Geometry/Symplectic/Weinstein/Complement/DiscBundle/Radial.lean`:
  the inverse `radialTime k ε` of `radialRadius k ε`, its smoothness and
  the two compositions, and the map `(φ, u) ↦ discBundlePolar (φ,
  radialRadius k ε u)`, a diffeomorphism of `S × Iio T` onto the
  punctured disc bundle of area $1/k$ (from
  `discBundlePolarPartialDiffeomorph`), along which `spherePrimitive`
  pulls back to `e^u` times its value on the slice `r = ε`, since
  $r^2/2-c=-c\,(1-\pi k\varepsilon^2)\,e^{u}$ at `r = radialRadius k ε u`.
  It builds on `Complement/Liouville/Basic.lean` and
  `Fibration/DiscBundle/`. 300 lines.
- 23c, `Geometry/Symplectic/Weinstein/Complement/DiscBundle/Embedding.lean`:
  in the abstract setting of `TruncatedCompletion.lean` (a tube `Ψ` over a
  compact `B`, and `h`, `r₁` as Lemma 7 gives them), the map `Θ` above,
  glued from its two descriptions; smooth, injective, a local
  diffeomorphism, and a diffeomorphism onto the open set `V` that is its
  range, which contains `Ψ` of the zero section. 450 lines.
- 23d, `Geometry/Symplectic/Weinstein/Complement/DiscBundle/Symplectic.lean`:
  `truncationInteriorDiffeomorph` carries the completion field to $X'$;
  `Θ` pulls `σ` back to the model form and `λ'` to `spherePrimitive` on
  the punctured part; the complement of `V` in `nonzeroOpens hs` is the
  set of points with a forward integral curve of $X'$ on `Ici 0`; and the
  abstract theorem that joins these to the conclusion of
  `exists_isStrongFilling_interior_diffeomorph_nonzeroOpens` for one and
  the same $W_\varepsilon$. 400 lines.
- 23e, `Geometry/Symplectic/Weinstein/Complement/DiscBundle/Basic.lean`:
  Corollary 8, `exists_discBundleOpens_diffeomorph_compl_zeroSet` above,
  from 23d with the data of Section A, as `ZeroSet.lean` derives
  Proposition 5 from `TruncatedCompletion.lean`. 250 lines.

23a and 23b build on merged files only; 23c builds on 23a and 23b, 23d on
23c, and 23e on 23d.

**Compared with Giroux's statement.** Corollary 8 cuts `M` into a
Liouville domain and a disc-bundle neighbourhood of `Z` that share their
boundary; here the Liouville domain is that of Proposition 5, whose
boundary `q` collapses onto `Z`, and the gluing is recorded by `Θ` and
the skeleton, the form that Corollary 4 uses. 23e checks the statement
against [Giroux2017, Section A, Corollary 8] and records any difference
in `ERRATA.md`.

#### The local step of Giroux's Lemma 14

Issue 25 needs, for Lemma 14 [Giroux2017, Section B], a local estimate
that makes the map representing $\nabla's$ in a rescaled chart
transverse to `0` in the real sense, with a constant of the form
$\delta/\log(1/\delta)^p$ that `exists_coloring_iteration_constants`
accepts. This subsection fixes that estimate and its proof; the
predicate on sections, Lemma 14 itself and its globalization stay with
*Giroux's Lemmas 14 and 15* below.

**The model map.** For `c : ℝ` and
`f : EuclideanSpace ℂ σ → ℂ`, `gaussianDel c f : EuclideanSpace ℂ σ →
EuclideanSpace ℂ σ` has components
$z\mapsto \partial_{z_i}f(z)-c\,\bar z_i\,f(z)$
(`wirtingerDeriv f z (EuclideanSpace.single i 1)`). If `g` is the
Gaussian of the frame, $\nabla'(fg)/g$ is this map up to a matrix close
to the identity near `0`; `c` is the constant of the library's
normalization (`peakFunction`, `modelConnection`), which issue 25 reads
off `connectionReading`, so the estimate is stated for every `c`.
Real transversality is `IsRealTransverseOn η u K`: for every `z ∈ K`
with `‖u z‖ ≤ η` and every `v`, `η * ‖v‖ ≤ ‖fderiv ℝ u z v‖`. The
condition is on the whole real derivative, as Lemmas 15–16 use it.

**Why the complex estimates do not apply.** The real derivative of
`gaussianDel c f` at `z` is, up to the size of `∂̄f`, the map
$v\mapsto Q v - c\,\bar z\,(\partial f\cdot v) - c f(z)\,\bar v$ with
`Q` the complex Hessian of `f`. Its antilinear part
$-c f(z)\bar v$ is not small where $\nabla's$ is small, so
`gaussianDel c f` is not approximately holomorphic. Writing $Q$ with
its Takagi values $\sigma_i$, the real singular values near $z=0$ are
$|\sigma_i - c|f(z)||$ and $\sigma_i + c|f(z)|$, so the degenerate
jets form a real hypersurface. Two consequences:

- Auroux's estimate (`exists_infDist_image_ge`) and the local estimates
  of part 64 and of `Lefschetz/Transversality/Pair/Local.lean` need a
  gap of one complex dimension. Here the parameters `w` with a
  degenerate zero form a set of real codimension one, which no
  approximately holomorphic function of `w` cuts out, since the zero
  set of a nonconstant one has real codimension two. Complexifying,
  with $\bar z$ replaced by an independent variable, removes the
  constraint that the bad set is on the real slice and makes it all of
  the parameter space. So the reduction that Giroux's remark suggests
  fails at this point, and the route below does not use it.
- A covering argument with `C²` bounds only, with no polynomial
  structure, gives an `η` that is a power of `δ`. The recursion of
  `exists_coloring_iteration_constants`, with `C * R ^ m` colours and
  `R` growing like $\sqrt{\log(1/\eta)}$, does not close with such an
  `η`.
- A proof of Proposition 13 without quantitative transversality of
  $\nabla's$ was not found: Lemma 15 needs that $\nabla's$ is small only
  in balls of a fixed `g_k`-radius around its zeros, and this is the
  content of Lemma 14.

So the library follows Giroux's route, the real quantitative Sard
theorem of Donaldson [Donaldson1996] in the real form of Mohsen
(arXiv:1307.0837, §6), but proves it as `Avoidance.lean` proves the
complex estimate: the bad parameters lie near the image of a rational
map from a space of one real dimension less, that image lies in the zero
set of a nonzero real polynomial of degree polylogarithmic in
$1/\delta$, and a ball does not fit in a thin tube around such a zero
set.

**The perturbations.** For `w : EuclideanSpace ℂ (σ ⊕ Sym2 σ)`, of real
dimension $n^2+3n$ with $n$ = `card σ`, `quadraticPerturbation w z` is
`∑ i, w (.inl i) * z i + ∑ e, w (.inr e) * Sym2.lift ⟨fun i j ↦ z i * z j, _⟩ e`:
the linear part `b` and a symmetric matrix `A` of the quadratic part.
On sections this is a combination
of the peak sections at the centre times polynomials of degree at most
two, with coefficients of norm at most `‖w‖`, as
`affinePeakSection` is for degree one; issue 25 adds the degree-two
terms.

**The estimate.** In `Analysis/Complex/GaussianDel/Transverse.lean`:

```lean
theorem exists_isRealTransverseOn_gaussianDel_sub (c : ℝ) :
    ∃ r₀ > 0, ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∀ f : EuclideanSpace ℂ σ → ℂ,
        (∀ z ∈ ball 0 1, ContDiffAt ℝ 3 f z ∧ jetNormAt ℝ 2 f z ≤ 1) →
        (∀ z ∈ ball 0 1, ∀ j,
          jetNormAt ℝ 2 (fun y ↦ conjWirtingerDeriv f y (EuclideanSpace.single j 1)) z ≤
            δ / Real.log (1 / δ) ^ p) →
        ∃ w : EuclideanSpace ℂ (σ ⊕ Sym2 σ), ‖w‖ ≤ δ ∧
          IsRealTransverseOn (δ / Real.log (1 / δ) ^ p)
          (gaussianDel c (fun y ↦ f y - quadraticPerturbation w y)) (closedBall 0 r₀)
```

`r₀` depends on `c` and `n` only; issue 25 covers the unit ball by balls
of radius `r₀` and colours their centres, with a net of `SeparatedNet.lean`
of smaller separation.
The hypotheses are those of `exists_local_correction` with one
derivative more, which peak sections and the sections of part 64 have.

**Steps.**

1. *Rational images lie on hypersurfaces.* For `N : ι → MvPolynomial σ K`
   and `q : MvPolynomial σ K` over any field, with
   `card ι = card σ + 1` and degrees at most `d`, there is a nonzero `Q`
   of degree at most `(card σ + 2)! * (d + 1) ^ (card σ + 1)` with
   `Q (N x / q x) = 0` wherever `q x ≠ 0`. Proof: apply
   `exists_mvPolynomial_ne_zero_aeval_eq_zero` to the `card ι + 1`
   polynomials `λ • N i`, `λ • q` in the variables `Option σ`, take a
   nonzero homogeneous component (`MvPolynomial.homogeneousComponent`),
   and set its last variable to `1`.
2. *Tubes around real algebraic hypersurfaces.* If the ball of radius
   `r > 0` about a point of `EuclideanSpace ℝ ι` lies in the
   `t`-thickening of the zero set of a nonzero real polynomial of total
   degree at most `D`, then `r ≤ 8 * D ^ 2 * t`. This is the real
   counterpart of
   `MvPolynomial.measureReal_ball_mul_le_of_ball_subset_thickening`, with
   `C = 8` and `a = 2` for every `ι`. It is much weaker than Wongkew's
   bound on the volume of the whole tube [Y. Wongkew, *Volumes of tubular
   neighbourhoods of real algebraic varieties*, Pacific J. Math. 159
   (1993); see also M. Lotz, *On the volume of tubular neighborhoods of
   real algebraic varieties*, Proc. Amer. Math. Soc. 143 (2015)], and
   step 3 needs no more. The complex proof, through the subharmonicity of
   $\log|P|$, does not carry over, and neither complex lines at real
   centres nor a Crofton count is needed: the route is Markov's
   inequality $|p'| \le 2n^2 \max_{[a,b]}|p| / (b-a)$ at the ends of an
   interval [P. Borwein, T. Erdélyi, *Polynomials and Polynomial
   Inequalities*, GTM 161, Springer, 1995, §5.1], applied along
   segments, with no measure. One building issue, 25c, in two files.

   In `Analysis/Polynomial/Markov.lean`, namespace `Polynomial`:

   ```lean
   theorem abs_eval_derivative_left_le_of_forall_mem_Icc {p : ℝ[X]} {n : ℕ}
       (hp : p.natDegree ≤ n) {a b M : ℝ} (hab : a < b)
       (hM : ∀ x ∈ Set.Icc a b, |p.eval x| ≤ M) :
       |p.derivative.eval a| ≤ 2 * n ^ 2 * M / (b - a)

   theorem abs_eval_derivative_le_of_forall_mem_Icc {p : ℝ[X]} {n : ℕ}
       (hp : p.natDegree ≤ n) {a b M : ℝ} (hab : a < b)
       (hM : ∀ x ∈ Set.Icc a b, |p.eval x| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc a b) :
       |p.derivative.eval x| ≤ 4 * n ^ 2 * M / (b - a)
   ```

   Mathlib has the first at the end `1` of `[-1, 1]`:
   `Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one`
   with `k = 1` bounds `p'(1)` by `T_n'(1)`, which is `n ^ 2` by
   `Polynomial.Chebyshev.derivative_T_eval_one`. The first lemma
   composes `p` with the affine map sending `1` to `a` and `[-1, 1]` onto
   `[a, b]`, and applies this to the result divided by `M` and to its
   negative (if `M = 0`, then `p = 0`). The second applies the first, or
   its mirror image under `x ↦ a + b - x`, on the longer of `[a, x]` and
   `[x, b]`.

   In `Analysis/InnerProductSpace/RealAlgebraicTube.lean`, namespace
   `MvPolynomial`, with `[Fintype ι]`:

   ```lean
   theorem le_eight_mul_sq_mul_of_ball_subset_thickening {P : MvPolynomial ι ℝ}
       (hP : P ≠ 0) {D : ℕ} (hPD : P.totalDegree ≤ D) {x : EuclideanSpace ℝ ι}
       {r t : ℝ} (hr : 0 < r)
       (h : ball x r ⊆ thickening t {y : EuclideanSpace ℝ ι | eval y.ofLp P = 0}) :
       r ≤ 8 * D ^ 2 * t
   ```

   `0 < r` is needed: for `t < 0` the thickening is empty, and `r = 0`
   would satisfy the inclusion. If `D = 0` or `ι` is empty, `P` is a
   nonzero constant and the inclusion fails. Proof: for `0 < s < r`, let
   `K = closedBall x s`. `|eval · P|` takes its maximum `M` on `K` at some
   `x₀` (`IsCompact.exists_isMaxOn`), and `M > 0` by Tau Ceti's
   `MvPolynomial.dense_setOf_eval_ne_zero`
   (`Topology/Algebra/MvPolynomial/Nonvanishing.lean`); `D ≥ 1` since `P`
   has a zero. For `y ∈ K`, `u ↦ eval (x₀ + u • (y - x₀)) P` is a
   polynomial of degree at most `D` (Tau Ceti's
   `MvPolynomial.natDegree_eval₂_C_add_C_mul_X_le`,
   `RingTheory/MvPolynomial/LineRestriction.lean`), bounded by `M` on
   `[0, 1]` since `K` is convex. With `λ = 1 / (8 * D ^ 2)`, the mean
   value inequality and the second lemma above give
   `M / 2 ≤ |eval (x₀ + λ • (y - x₀)) P|`. So `P` has no zero on
   `closedBall c (λ * s)`, the image of `K` under the homothety of centre
   `x₀` and ratio `λ`, where `c = x₀ + λ • (x - x₀) ∈ K`. As `c` lies in the
   thickening, some zero is at distance less than `t` from `c`, so
   `λ * s < t`, that is `s < 8 * D ^ 2 * t`; let `s` tend to `r`.
3. *Real avoidance for rational images.* From 1 and 2: there are `C` and
   `a` such that for every `δ > 0`, all `N`, `q` as in 1 over `ℝ` with
   degrees at most `d ≥ 1`, some `w` with `‖w‖ ≤ δ` has
   `δ / (C * d ^ a) ≤ dist w (N x / q x)` at every `x` with `q x ≠ 0`.
   The same holds for finitely many rational maps at once, with the
   product of their polynomials, as `exists_infDist_iUnion_image_ge` does.
4. *The jet and its polynomial model.* `gaussianDel c f` and its real
   derivative are written with the jet $(f,\partial_i f,\partial_i\partial_j f)$
   and $f$'s conjugate derivatives up to order two
   (`Analysis/Complex/Wirtinger/`). The jet is approximately
   holomorphic, with conjugate derivatives bounded by the second
   hypothesis, so `exists_mvPolynomial_norm_sub_eval_le`, applied to it
   on finitely many small polydiscs covering `closedBall 0 r₀` with
   `d = ⌈3 log (1 / δ)⌉₊`, gives holomorphic polynomials
   $q_0, q_i, q_{ij}$ within `ε` of it. Their real and imaginary parts
   are real polynomials of the same degree in the real coordinates.
   This gives polynomial maps `U` and `L` (no relation $L=DU$ is
   needed) with `‖gaussianDel c f z - U z‖` and
   `‖fderiv ℝ (gaussianDel c f) z - L z‖` at most `C * (ε + ε')` there,
   `ε'` the bound on the conjugate derivatives of the jet and `C`
   depending on `c`, `n` and `r₀`, since `L` drops the conjugate terms.
   `exists_finset_mvPolynomial_model_gaussianDel` fixes the cover
   (`exists_finset_polydisc_cover`) before `δ` and `f`, so that the
   number of models depends only on `c` and `n`, and then gives the
   models of `exists_mvPolynomial_model_gaussianDel` on each of its
   polydiscs.
5. *The bad parameters are near a rational image.* Call `w` bad at `z`
   for `(U, L)` if `U z = W_w z` and `(L z - DW_w z) v = 0` for a unit
   `v`, where `W_w = gaussianDel c (quadraticPerturbation w)`; both are
   ℂ-linear in `w`. In the chart where `v₁` is a coordinate of largest
   modulus, write `v = λ • u` with `u₁ = 1` and $\mu=\bar\lambda/\lambda$
   on the circle, with two rational charts for `μ`. The first equation
   gives `b` from `A` through
   $(I - c\,\bar z z^{T})^{-1}$, which is rational with denominator
   $1-c|z|^2$. The second is then ℂ-linear in `A` and, by Cramer's rule,
   gives the first column of `A` from its other entries, with the
   determinant of a matrix that is unipotent at `z = 0` as denominator;
   `r₀` is chosen so that this determinant is at least `1 / 2` on
   `closedBall 0 r₀`. The bad `w` are so the image of a rational map
   from the real variables `z`, `u₂, …, uₙ`, the circle chart and the
   entries $A_{ij}$, $2 \le i \le j$, which are $n^2+3n-1$ real variables,
   one fewer than `w` has. If `w` is only nearly bad,
   `‖U z - W_w z‖ ≤ K * η` and `‖(L z - DW_w z) v‖ ≤ K * η` with
   `K = K(c, n)`, the same right inverse moves it by at most `C * η` to a
   bad `w`.
6. *The estimate.* Step 3 for the finitely many rational maps of step 5,
   over the polydiscs and charts, gives `w` with `‖w‖ ≤ δ` at distance at
   least `δ / (C * d ^ a)` from all of them. With
   `η = δ / log (1 / δ) ^ p` for `p` large and `ε`, `ε'` small enough that
   the bound `C * (ε + ε')` of step 4 is at most `η`, a point `z` with
   `‖gaussianDel c (f - quadraticPerturbation w) z‖ ≤ η` and a unit `v`
   with `‖fderiv ℝ _ z v‖ < η` would make `w` nearly bad for `(U, L)`.
   The constants are compared with
   `Real.eventually_mul_pow_mul_add_div_two_pow_lt`.

Search at the pinned versions: Mathlib and Tau Ceti have Sard's theorem
in the qualitative form only and no volumes of tubes, quantitative
Sard theorems or elimination bounds for real polynomials; the library
has the complex versions used above. For real polynomials, the
library's `Analysis/Calculus/Lojasiewicz/Polynomial.lean` and
`Geometry/RealAlgebraic/Semialgebraic/` and the line restrictions of
`RingTheory/MvPolynomial/LineRestriction.lean` give no tube bound;
step 2 uses Mathlib's endpoint Markov inequality instead.

Building issues 25a–25g below. They give the local estimate that
*Giroux's Lemmas 14 and 15* below uses.

#### Giroux's Lemmas 14 and 15

Issue 25, split into 25h–25n: the predicate that $\nabla's$ is
transverse to zero in the real sense, Lemma 14 with its homotopy, and
Lemma 15 [Giroux2017, Section B], in the setting of part 64: `M` closed,
Hausdorff, preconnected and boundaryless, `hg : ∀ y v w, inner ℝ v w =
σ.eval₂ y v (J y w)`, `hJ : σ.Compatible J`, `hα : IsCircleConnectionForm
α` and rescaled unitary charts `D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀`
with `0 < ρ₀`. Lemma 16, the quantitative inverse function theorem, is
#10133; its first step (#10137) states it as
`exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_finrank_eq`, with
the zero within `2 δ⁻¹ ‖f a‖` of the centre and unique in the ball of
radius `ρ` when `c ρ < δ`, and Lemma 15 uses that form.

**The reading of $\nabla's$.** $\nabla's$ is a section of
$\mathrm{Hom}_{\mathbb C}(T^{1,0},L^k)$, a bundle of rank `n`, and its real
derivative needs a connection on that bundle or a trivialization. The
library reads it in the charts and frames of `D`, as it reads jets
(`jetNorm`), so that no new connection is defined. For `k`, a centre `x`
and a section `s`, `D.delReading k x s : StdSpace ι → EuclideanSpace ℂ ι`
sends `z` to the coefficients
`(ℓ_z (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)))_i`
of the `(1,0)`-part `ℓ_z` of `D.connectionReading k x s z` for the
pushed-forward structure `J.chartPushforward (D.chart k x) z`, the
operator of `oneZeroPart_powerConnection_chart_symm_apply`. So, for `k`
large and `‖z‖ ≤ 2`, where that structure is within `C k^(-1/2)` of `J₀`
(`norm_chartPushforward_sub_le`) and the vectors above form a complex
basis for it:

- `delReading_eq_zero_iff`: `D.delReading k x s z = 0` exactly when
  `J.oneZeroPart (powerConnection α k s y) = 0` at
  `y = (D.chart k x).symm z`; zeros in the chart are the zeros of
  $\nabla's$, with no error term;
- `norm_delReading_zero`: `‖D.delReading k x s 0‖ =
  (2π k)^(-1/2) * ‖J.oneZeroPart (powerConnection α k s x)‖`, from
  `rpow_mul_norm_oneZeroPart_powerConnection_eq`, since the structure is
  `J₀` at the centre and the vectors are orthonormal;
- `delReading_add`, `delReading_smul`, `delReading_sub` (from
  `connectionReading_add`), `contDiffAt_delReading` (one order less
  than the reading), and bounds on its `r`-jet at `z` by the
  `(r + 1)`-jet of the reading there.

**The quantity and the predicate.** As `pairTransversalityQuantity`
does for pairs, with `ContinuousLinearMap.rightInverseNorm`:

```lean
noncomputable def delTransversalityQuantity (k : ℕ) (s : Π y, PowerBundle P k y)
    (x : M) : ℝ :=
  ContinuousLinearMap.maxNormInvRightInverseNorm (D.delReading k x s 0)
    (fderiv ℝ (D.delReading k x s) 0)

def IsUniformlyTransverseDel (η : ℝ) (s : ∀ k : ℕ, Π y, PowerBundle P k y) :
    Prop :=
  ∀ᶠ k in Filter.atTop, ∀ x : M, η ≤ D.delTransversalityQuantity k (s k) x
```

The source and the target of `fderiv ℝ (D.delReading k x s) 0` both have
real dimension `2 * card ι`, so a right inverse of norm at most `η⁻¹` is
the same as the lower bound `η * ‖v‖ ≤ ‖fderiv ℝ _ 0 v‖` for all `v`
(Tau Ceti's `ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le`
and `ContinuousLinearMap.norm_inverse_apply_le_of_forall_norm_le`, as in
#10137). This lower bound on the whole real derivative is Giroux's
condition, and the form in which Lemma 15 and issue 26 use it. API:
`delTransversalityQuantity_def`, `_nonneg`,
`le_delTransversalityQuantity_iff` (`‖u 0‖ < η` implies the lower
bound), `IsUniformlyTransverseDel.mono`, `.congr`, and, for
`IsRealTransverseOn` of 25e on `{0}`,
`le_delTransversalityQuantity_of_isRealTransverseOn`.

In dimension zero (`IsEmpty ι`) the derivative is the zero map between
zero spaces, whose least right inverse norm is `0`, so the quantity is
`0` and no `η > 0` satisfies the predicate on a nonempty `M`, although
the lower bound holds trivially. So `le_delTransversalityQuantity_iff`,
25l, 25m and Lemma 14 take `[Nonempty ι]`; without it Lemma 14 is false
for a point. Lemma 15 needs no such hypothesis.

The quantity depends on the charts of `D`, as `jetNorm` does; at a zero
of $\nabla's$, `fderiv ℝ (D.delReading k x s) 0` is the intrinsic
derivative read in the chart, up to the isometries of the chart and the
frame at `x`. The predicate is open under perturbations small in `C²`:
`exists_abs_delTransversalityQuantity_add_sub_le_jetNorm` gives a `C` with
`|Q (s + t) x - Q s x| ≤ C * D.jetNorm k 2 t x` for `k` large, since the
`1`-jet at `0` of `D.delReading k x t` is at most a constant times the
`2`-jet of the reading of `t` there, and the inverse of the right
inverse norm moves by at most the norm of the change of the derivative.
With it, `exists_isUniformlyTransverseDel_add_of_jetNorm_le`, the counterpart
of `IsUniformlyTransverse.add_of_jetNorm_le`.

**Changes of chart.** The local estimate of 25g holds at the points `z`
of a ball of the chart at `x`, the predicate at the centres of the
charts at the points `y = (D.chart k x).symm z`. Near `0`, the reading
in the chart at `y` is `e • (ℓ ∘ τ) ∘L dτ`, for `ℓ` the reading in the
chart at `x`, `τ` the transition and `e` the change of frame
(`connectionReading_eq_frameChange_smul_comp`, `chartTransition`,
`frameChange`), up to the change of the pushed-forward structure. At
`0` the terms in `de` and in the second derivative of `τ` are bounded
by a constant times `‖ℓ (τ 0)‖`, so where it is small they do not spoil
the lower bound: `exists_le_delTransversalityQuantity_of_isRealTransverseOn`
gives `C ≥ 1` such that, for `k` large, `‖z‖ ≤ 1`, a reading that is
`C²` at `z` and any `η`, real transversality of
`D.delReading k x s` with constant `η` at `z` gives
`η / C ≤ D.delTransversalityQuantity k s y`. Its bounds are those that
`ChartChange.lean` uses (`exists_forall_jetNormAt_frameChange_le`,
`exists_forall_norm_iteratedFDeriv_chartTransition_le`,
`norm_fderiv_chartTransition_zero_le`). Also in 25k,
`delReading_mul_gaussian`: where the reading is `q * G` for the Gaussian
`G` of `modelDel_mul_gaussian`, `D.delReading k x s` is `G` times
`gaussianDel` of `q ∘ complexToRealEuclideanIsometry ι`, read through
that isometry, up to a map whose `1`-jet on the ball of radius `2` is
at most `C * k ^ (-1/2)` times the `2`-jet of `q` (the change of the
pushed-forward structure). Multiplying by `G`, which is at least
`exp (-1)` on that ball with bounded derivative, keeps real
transversality up to a constant.

**The perturbations.** `D.quadraticPeakSection k x w`, for
`w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)`, is
`∑ i, w (.inl i) • D.peakSection_mul k x i +
∑ e, w (.inr e) • D.peakSection_mul₂ k x e`, with `D.peakSection_mul₂ k x e`
the peak section whose reading is `z_i * z_j` times the cut-off
Gaussian for `e = s(i, j)` (coordinates through
`TauCeti.complexToRealEuclidean ι`, as `peakFunction_mul` takes them).
Its reading is `quadraticPerturbation w` of 25f times the cut-off
Gaussian (`reading_quadraticPeakSection`). The bounds that
`affinePeakSection` has carry over, through the sum bounds for any family
with Gaussian bounds at each centre in `CentreSum.lean`:
`jetNorm` and `dbarJetNorm` of a sum over a set of polynomial counting
with coefficients of norm at most `δ` are at most `C * δ` and
`C * δ * k ^ (-1/2)`, the tail over the far centres is
`C * δ * exp (-c * R ^ 2)` (the counterparts of
`exists_jetNorm_sum_affinePeakSection_le`,
`exists_jetNorm_sum_affinePeakSection_le_of_subset` and
`exists_jetNorm_sum_erase_affinePeakSection_le`), and the smoothness
lemmas of `eventually_contDiffAt_reading_and_dbarReading_sum_affinePeakSection`.
The degree-two terms are needed because the derivative of $\nabla's$
involves the second derivatives of `s`, which degree one cannot move.

**The local correction.** `exists_local_correction_del`, the counterpart
of `exists_local_correction`:

```lean
theorem exists_local_correction_del [Nonempty ι] (hα) (hJ) (hρ₀ : 0 < ρ₀) :
    ∃ r₁ > 0, ∀ B : ℝ, ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (s : Π y, PowerBundle P k y),
        (∀ z ∈ ball (0 : StdSpace ι) (11 / 10), ContDiffAt ℝ 3 (D.reading k x s) z ∧
          jetNormAt ℝ 3 (D.reading k x s) z ≤ B ∧
          jetNormAt ℝ 2 (D.dbarReading k x s) z ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ)) →
        ∃ w : EuclideanSpace ℂ (ι ⊕ Sym2 ι), ‖w‖ ≤ δ ∧
          ∀ z ∈ closedBall (0 : StdSpace ι) r₁,
            δ / Real.log (1 / δ) ^ p / 4 ≤
              D.delTransversalityQuantity k (s - D.quadraticPeakSection k x w)
                ((D.chart k x).symm z)
```

`r₁` depends on `n` only: it is `r₀` of 25g. Proof: divide the reading
by the cut-off Gaussian (`exists_forall_jetNormAt_reading_div_peakFunction_comp_le`)
and by `B`, so that the hypotheses of 25g hold for `k` large: the
conjugate Wirtinger derivatives of the quotient are `O(k^(-1/2))` in
`C²`, below `δ / log (1 / δ) ^ p` for `k` large
(`eventually_mul_rpow_neg_half_le_div_log_pow`). 25g gives `w`; scale it
back by `B`. `delReading_mul_gaussian` and
`exists_le_delTransversalityQuantity_of_isRealTransverseOn` turn real
transversality of `gaussianDel` into the lower bound on the quantity,
with a constant `C` and an error `O(k^(-1/2))`, absorbed for `k` large;
the constant is absorbed by taking `p + 1` for `p` and `δ₀` with
`log (1 / δ₀) ≥ 4 * C`, as `exists_pos_forall_mul_div_log_pow_le` does.

**The globalization.** `exists_coloring_iteration_constants` and
`exists_forall_le_sum_of_coloring` apply as they are: the second is
stated for any pointwise quantity `Q`, here
`Q v y = D.delTransversalityQuantity k v y`, the corrections
`-D.quadraticPeakSection k x w` and the regions
`(D.chart k x).symm '' closedBall 0 r₁`. What is specific to
`transversalityQuantity` is redone for `Q`:

- the net: `exists_separated_chart_cover_coloring` covers `M` by the
  images of the closed unit balls, and `r₁ < 1`. Since `gaussianDel` is
  not invariant under translations, the estimate is applied in the chart
  at each centre, so the net must cover by balls of radius `r₁`. 25h
  gives that lemma a cover radius `0 < r` as an argument, with the
  same proof (the separation becomes a multiple of `r`), and
  `exists_eventually_forall_le_of_coloring` takes the same cover radius;
- `exists_correction_del_of_separated`, the counterpart of
  `exists_correction_of_separated`: all centres of one colour at once,
  with `Q` at least `δ / log (1 / δ) ^ p / 4 - C₂ * δ * exp (-c₂ * R ^ 2)`
  near the centres and dropping by at most `C₁ * δ` everywhere, by
  `exists_abs_delTransversalityQuantity_add_sub_le_jetNorm` and the bounds of
  `quadraticPeakSection`. Its hypotheses are global bounds on the
  `3`-jet of `s` and the `2`-jet of `∂̄ s`, which every partial sum of
  the iteration keeps (the counterpart of
  `exists_jetNorm_sum_affinePeakSection_le_of_subset`).

**Lemma 14, in Lean.** In `Complement/Transversality/Global.lean`:

```lean
theorem IsUniformlyTransverse.exists_isUniformlyTransverseDel
    [CompactSpace M] [T2Space M] [I.Boundaryless] [PreconnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [DecidableEq ι] [Nonempty ι] (hg) (hJ) (hα) (hρ₀ : 0 < ρ₀) {η₀ : ℝ} (hη₀ : 0 < η₀)
    {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs₀ : D.IsAsymptoticallyHolomorphic s₀)
    (ht₀ : IsUniformlyTransverse J α η₀ s₀) :
    ∃ s₁ : ∀ k : ℕ, Π y, PowerBundle P k y, D.IsAsymptoticallyHolomorphic s₁ ∧
      (∃ η > 0, D.IsUniformlyTransverseDel η s₁) ∧
      ∀ᶠ k in Filter.atTop, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : M,
        η₀ / 2 ≤ transversalityQuantity J α k (s₀ k + (t : ℂ) • (s₁ k - s₀ k)) x
```

The last conjunct is the linear homotopy of Giroux's statement, with a
threshold in `k` uniform in `t`; each `s₀ + t • (s₁ - s₀)` is
asymptotically holomorphic by `IsAsymptoticallyHolomorphic.add` and
`.const_smul`. Proof: `s₁ k = s₀ k - ∑ x ∈ S, D.quadraticPeakSection k x
(w x)` over the net of 25h, by `exists_eventually_forall_le_of_coloring`
with cover radius `r₁` and `exists_forall_le_sum_of_coloring` with
`exists_correction_del_of_separated`, as `exists_isUniformlyTransverse`
is proved, but starting from `s₀` instead of `0`; the property of the
coefficients that the colouring step passes on is their norm bound
together with the bound on the `1`-jet of `s₁ - s₀`. The sizes `δ j` of
`exists_coloring_iteration_constants` satisfy
`∑ j, C₁ * δ j ≤ b 0 ≤ δ₀ / 2`, so the `1`-jet of `s₁ - s₀` is at most
`δ₀ / 2` everywhere when `C₁` is at least the constant of the sums of
peak sections; with `δ₀ ≤ η₀`,
`RescaledUnitaryCharts.abs_transversalityQuantity_add_sub_le_jetNorm`,
applied at each point and uniformly in `t` (with `jetNorm_smul` and
`|t| ≤ 1`), gives the last conjunct. The asymptotic holomorphy of `s₁` is that of the sums of peak
sections with coefficients of norm at most `1`, as in
`exists_isUniformlyTransverse`.

Issue 26 (#3550) takes `s₁`, its two constants and Lemma 15 for it.
Issue 29 (#3553) takes the homotopy: the zero sets of
`s₀ + t • (s₁ - s₀)` form a smooth family of symplectic submanifolds
(`exists_symplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt` applied
to the `hsm` and `hdom` of `IsUniformlyTransverse.eventually_zeroSet`
for each `t`, with the bound
uniform in `t`), so Remark 3 follows by *Hamiltonian flows*; that
isotopy is built there, not here.

**Lemma 15, in Lean.** In `Complement/Transversality/Zeros.lean`, for an
asymptotically holomorphic `s` with `D.IsUniformlyTransverseDel η s`,
`0 < η` and `0 < κ`:

```lean
theorem IsUniformlyTransverseDel.exists_rescaledDist_lt_of_le_norm_zeroOnePart
    [CompactSpace M] [T2Space M] [I.Boundaryless] [PreconnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg) (hJ) (hα) (hρ₀ : 0 < ρ₀) {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s)
    (ht : D.IsUniformlyTransverseDel η s) :
    ∃ ρ₁ > 0, ∀ ρ > 0, ∀ᶠ k in Filter.atTop,
      {a | J.oneZeroPart (powerConnection α k (s k) a) = 0}.Finite ∧
      ({a | J.oneZeroPart (powerConnection α k (s k) a) = 0}.Pairwise fun a b ↦
        2 * ρ₁ ≤ rescaledDist I k a b) ∧
      ∀ y, κ * ‖J.oneZeroPart (powerConnection α k (s k) y)‖ ≤
          ‖J.zeroOnePart (powerConnection α k (s k) y)‖ →
        ∃ a, J.oneZeroPart (powerConnection α k (s k) a) = 0 ∧
          rescaledDist I k a y < ρ
```

Here $\Delta_k$ is the set of the first conjunct and $\Gamma_k$ the set
of the hypothesis of the third; $B_k(a,\rho)$ is the ball of
`rescaledDist I k` about `a`, which for `ρ ≤ ρ₁` are disjoint by the
second conjunct. No new definition of $\Gamma_k$, $\Delta_k$ or the
balls is made; issue 26 states its modification near $\Delta_k$ with the
same sets. Steps:

1. At `y ∈ Γ_k`, `‖D.delReading k y (s k) 0‖ ≤ κ⁻¹ * C * k ^ (-1/2)` by
   `norm_delReading_zero` and the bound on `∂̄ s` of asymptotic
   holomorphy (`norm_zeroOnePart_powerConnection_apply`), so it is less
   than `η` for `k` large and `ht` gives the lower bound `η` on
   `fderiv ℝ (D.delReading k y (s k)) 0`.
2. On the ball of radius `1` of the chart at `y`, the derivative of
   `D.delReading k y (s k)` is Lipschitz with a constant `c` uniform in
   `k` and `y`, by the `3`-jet bound of asymptotic holomorphy carried
   over the ball (`IsAsymptoticallyHolomorphic.exists_forall_jetNormAt_le`)
   and the bounds on the pushed-forward structure.
3. Lemma 16 (#10133), in the form `exists_pos_forall_exists_mem_closedBall_eq_zero_of_finrank_eq`,
   with `δ = η`, a radius `0 < r ≤ 1` that depends only on `c` and `η`, and
   `finrank ℝ (StdSpace ι) = finrank ℝ (EuclideanSpace ℂ ι)`, gives a
   zero `z_a` with `‖z_a‖ ≤ 2 η⁻¹ κ⁻¹ C k ^ (-1/2)`; `a =
   (D.chart k y).symm z_a` is a zero of $\nabla's$ by
   `delReading_eq_zero_iff`, and `rescaledDist I k a y < ρ` for `k`
   large (`eventually_forall_rescaledDist_symm_le`).
4. Separation: at a zero `a`, the same lemma in the chart at `a` makes
   `0` the only zero in the ball of radius `r`; a zero
   `b` with `rescaledDist I k a b < 2 * ρ₁` lies in the image of that
   ball for `ρ₁` small, by the comparison of distances of
   `RescaledChart/Unitary.lean` and `RescaledChart/Distance.lean` (`IsComparisonRadius`,
   `exists_norm_lt_symm_eq_of_rescaledEDist_lt`), so `b = a`.
5. Finiteness: a set whose distinct points are at rescaled distance at
   least `2 * ρ₁` in a compact `M` is finite, by the counting of
   `SeparatedNet.lean` (`exists_forall_card_le_of_le_rescaledDist`).

Lemma 15 needs no homotopy and no correction, so it holds for every
asymptotically holomorphic `s` with the predicate, not only for the
`s₁` of Lemma 14.

**Files and steps.**

- 25h, `AsymptoticallyHolomorphic/SeparatedNet.lean`: the cover radius
  as an argument of `exists_separated_chart_cover_coloring`, and its use
  in `exists_isUniformlyTransverse` moved to radius `1`. 150 lines.
- 25i, `AsymptoticallyHolomorphic/QuadraticPeakSection.lean`:
  `peakFunction_mul₂`, `peakSection_mul₂`, `quadraticPeakSection`, its
  reading, and the bounds and smoothness above. 400 lines.
- 25j, `Weinstein/Complement/Transversality/Basic.lean`: `delReading`
  with its lemmas, `delTransversalityQuantity`,
  `IsUniformlyTransverseDel`, their API, and the stability under small
  `C²` perturbations. 450 lines.
- 25k, `Weinstein/Complement/Transversality/ChartChange.lean`:
  `exists_le_delTransversalityQuantity_of_isRealTransverseOn` and
  `delReading_mul_gaussian`. 400 lines.
- 25l, `Weinstein/Complement/Transversality/LocalCorrection.lean`:
  `exists_local_correction_del`. 350 lines.
- 25m, `Weinstein/Complement/Transversality/Global.lean`:
  `exists_correction_del_of_separated` and Lemma 14,
  `IsUniformlyTransverse.exists_isUniformlyTransverseDel`. 450 lines.
- 25n, `Weinstein/Complement/Transversality/Zeros.lean`: Lemma 15,
  `IsUniformlyTransverseDel.exists_rescaledDist_lt_of_le_norm_zeroOnePart`.
  350 lines.

25h builds on merged files only, 25i on 25f (for `quadraticPerturbation`),
25j on 25e (for `IsRealTransverseOn`), 25k on 25e and 25j, 25l on 25g,
25i and 25k, 25m on 25h and 25l, and 25n on 25j and #10133. Issue 25 is
the union of 25m and 25n.

No error against Giroux's paper was found in designing these steps.

#### Giroux's Proposition 13

Issue 26 (#3550), split into 26a–26g. In Giroux's paper [Giroux2017,
Section B], Proposition 13 is a statement about sections, not about
functions: from asymptotically holomorphic, uniformly transverse sections
it builds, for large `k`, `κ`-quasiholomorphic sections (Definition 11,
`IsQuasiholomorphic`) with transverse zeros whose function
$\varphi=-\log|s_k|$ is Morse on the complement. The section is changed
near the zeros of $\nabla's$, and the function is never changed there.
The Weinstein domain is then the consequence that Giroux draws from
Lemma 12 and Proposition 5. That passage is short in the paper and needs
two arguments that it does not give (*An error* below); 26a, 26b, 26c
and 26f supply them. No birth–death point occurs: every critical point is
nondegenerate, and `IsGeneralizedMorse` is reached through its first
alternative. The local changes of `Weinstein/Handle/Homotopy/` are not
used, since they change the function or the field near a critical point
of a given Weinstein structure, and here no Weinstein structure exists
before the section is changed.

**Setting.** That of *Giroux's Lemmas 14 and 15* for the construction
(`M` closed, Hausdorff, preconnected and boundaryless, `hg`, `hJ`, `hα`,
`D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀` with `0 < ρ₀`), and that of
`exists_isStrongFilling_compl_zeroSet` for the domain (`hn`, `σ`
symplectic, `hc : σ.Compatible J`, `hασ`, `[Nonempty M]`, the model `E'`
of the zero set). The predicate `IsQuasiholomorphic J α k κ s` compares
two operator norms for the same metric, so it does not change when the
metric is multiplied by a positive constant: it may be read for the
metric of `hc.riemannianBundle`, while Lemma 12
(`IsQuasiholomorphic.mul_le_mvfderiv_neg_log_norm_zeroSetLiouvilleField`)
is stated for the metric $g_k=2\pi k\,\sigma(\cdot,J\cdot)$. Giroux's
$\Gamma_k$ and $\Delta_k$ are the sets of Lemma 15 with the same `κ`, and
$B_k(a,\rho)$ the balls of `rescaledDist I k`; as there, no set or ball
gets a definition of its own. The zero set of $\nabla's$ appears in the
statements of Lemma 15 and of 26e only, and the predicate
`J.oneZeroPart (powerConnection α k (s k) a) = 0` is short, so the
library keeps it written out, and Lemma 15 keeps its name.

**The function and the field.** The function is
$\varphi=-\log\|s\|$ on `nonzeroOpens hs`, the function of Lemma 12, and
not its square: $-\log\|s\|^2=2\varphi$, which changes no condition below.
Its primitive is `zeroSetPrimitive α k hα hs`, which is
$\lambda_s=-(2\pi k)^{-1}\beta$ for the phase form $\beta$ of the unit
section $u=s/\|s\|$, and its Liouville field is `zeroSetLiouvilleField`.
The Liouville domain `W` of Proposition 5 has a different field: on the
interior, `Y` is the field of $\lambda'=\lambda_s-dh$, with the `h` of
Lemma 7 (the fourth conjunct of `exists_isStrongFilling_compl_zeroSet`).
The two are related by a change of phase. For $\theta=2\pi k\,h$ and
$s'=e^{i\theta}s$, which is smooth on the complement and has
$\|s'\|=\|s\|$, the unit section is $e^{i\theta}u$, whose phase form is
$\beta+d\theta$, so $\lambda_{s'}=\lambda_s-dh=\lambda'$. Hence `Y` is,
through `Ψ`, the field of Lemma 12 for $s'$, and Lemma 12 applies to `Y`
wherever $s'$ is quasiholomorphic. Since
$D s'=e^{i\theta}(Ds+i\,d\theta\otimes s)$, the two parts of $Ds'$ differ
from those of $Ds$ by at most $\|s\|\,\|d\theta\|$, so $s'$ is
$\kappa'$-quasiholomorphic, with $\kappa'=(\kappa+\varepsilon)/(1-\varepsilon)$,
at every point where $2\pi k\,\|s\|\,\|dh\|\le\varepsilon\|\partial s\|$.
On a neighbourhood `U` of `Z`, $\|\partial s\|$ is bounded below by
some $m>0$ (`hdom` at the zeros, continuity and compactness), so an `h`
with `tsupport h ⊆ U` and $\|s\|\,\|dh\|\le\varepsilon m/(2\pi k)$ on
the complement is enough. Lemma 7 gives `h` with neither property, and
26a adds both.

**Where the critical points are.** At a point where `s ≠ 0` and
$\|\bar\partial s\|\le\kappa\|\partial s\|$ with $\kappa<1$, the covectors
$a=d\rho+\rho\,\beta\circ J$ and $b=d\rho-\rho\,\beta\circ J$ of
`IsQuasiholomorphic.norm_mvfderiv_sub_le_mul_norm_mvfderiv_add` satisfy
$\|b\|\le\kappa\|a\|$, so $d\varphi=0$ forces $\beta=0$ and then $Ds=0$:
the critical points of $\varphi$ are the zeros of $\partial s$ (26c).
For the uniformly transverse $s_1$ of Lemma 14, a zero `a` of
$\nabla's_1$ has $\|s_1(a)\|\ge\eta_0$: where $\|s_1\|<\eta_0$, the
derivative of $s_1$ has norm at least $\eta_0$ and its $(0,1)$-part is
$O(k^{-1/2})$. So the balls about the points of $\Delta_k$ of a radius
fixed below stay away from `Z`, and the change of the section there
keeps `s = s₁` near `Z`. Lemma 15
(`IsUniformlyTransverseDel.exists_rescaledDist_lt_of_le_norm_zeroOnePart`)
gives that $\Delta_k$ is finite, its points pairwise at rescaled distance
at least $2\rho_1$, and $\Gamma_k$ inside the union of the balls
$B_k(a,\rho)$ for any `ρ > 0` and `k` large.

**The change near a point of $\Delta_k$.** Giroux's construction, in the
chart of `D` centred at `a`, written with the critical-point correction of
the Lefschetz part (`Lefschetz/Perturbation/`), which does the same change
for the pencil quotient of a pair. Let $C_0\ge1$ bound $\|s_1\|$ for `k`
large (the `0`-jet bound of `hs₁`) and $c_0=1/C_0$. At `a` take the pair
`t k a = fun y ↦ (D.peakSection k a y, c₀ • s₁ k y)`. Its pencil quotient
read at `a`, `q = D.quotientReading k a (t k a)`, is $c_0$ times the reading
of $s_1$ divided by the cut-off Gaussian on the chart ball
(`reading_peakSection`). The peak section has norm at most `1` and at
least $e^{-1/4}$ at `a` (`exists_le_norm_peakSection`), and
$\|c_0s_1\|\le1$, so for the norm of the product, the larger of the two,
the hypotheses `1 / 2 ≤ ‖t k a a‖ ≤ 2 * ‖(t k a a).1‖` of the Lefschetz
lemmas hold with `η = 1`. At a zero of $\nabla's_1$, `∂` of the pencil
quotient vanishes at `a`: the reading of `∂` of the peak section is `0`
at the centre, so `D.quotientDelReading k a (t k a) 0` is $c_0$ times
`D.delReading k a (s₁ k) 0`, and both readings are those of the
derivatives at `a` (`norm_quotientDelReading_zero`, `norm_delReading_zero`).
The quadratic model is `f₀ = D.quotientModel k a (t k a) 0`, with the
complex Hessian `quotientHessian`; it has no linear term. For a radius
$0<r\le1$ fixed below, the changed section near `a` is
$s=s_1-c_0^{-1}\,\texttt{D.criticalPointCorrection k a r 0 (t k a)}$,
with the cut-off `chartCutoff r`. Its pencil quotient is `f₀` on the
closed ball of radius $r/2$
(`quotientReading_sub_criticalPointCorrection_eqOn`), so its reading there
is $c_0^{-1}G f_0$, $G$ the Gaussian, and it is $s_1$ off the image of the
ball of radius `r` (`criticalPointCorrection_apply_eq_zero`). The
estimates, for `k` large, all constants uniform in `k` and `a`:

1. *Inner ball.* `∂̄` of `f₀` for the structure pushed forward by the
   chart is at most $Ck^{-1/2}\|z\|$
   (`IsAsymptoticallyHolomorphic.exists_norm_flatDbarWith_quotientModel_le`),
   and the Gaussian adds no `∂̄` for the flat model, so
   $\|\bar\partial s(z)\|\le Ck^{-1/2}\|z\|$. The lower bound on `∂s` is
   not that of the Lefschetz part
   (`IsUniformlyTransverseQuotientDel.eventually_mul_norm_le_norm_flatDelWith_quotientModel`):
   that bounds the complex Hessian `Q` below, while here the derivative of
   `∂s` at `a` is the real map $v\mapsto Qv-c\,f_0(0)\,\bar v$ read through
   `gaussianDel` (`delReading_mul_gaussian`), and only that map is bounded
   below. It is within $Ck^{-1/2}$ of the same map for $s_1$, since the
   second derivative of `q - f₀` at `0` is at most $Ck^{-1/2}$
   (`IsAsymptoticallyHolomorphic.exists_norm_quotientReading_sub_quotientModel_le`
   at `z = 0`), and for $s_1$ the map is bounded below by $\eta/2$ (`htd`
   at `a` and `exists_le_delTransversalityQuantity_of_isRealTransverseOn`). So
   $\|\partial s(z)\|\ge(\eta/4-Ck^{-1/2})\|z\|$ on the ball of radius
   $r/2$ for `r` small.
2. *Annulus.* For $r/2\le\|z\|<r$, compare $s$ with the change $s'$ of
   radius $2r$: step 1 holds for $s'$ on the ball of radius $r$, so
   $\|\bar\partial s'(z)\|\le Ck^{-1/2}\|z\|$ and
   $\|\partial s'(z)\|\ge(\eta/4-Ck^{-1/2})\|z\|$ there. On that ball the
   reading of $s-s'$ is $c_0^{-1}$ times the reading of the peak section
   times $q-f_0$, for $q$ the pencil quotient of the pair for $s$; the
   derivative of $q-f_0$ is at most $C(k^{-1/2}+r^2)$
   (`exists_norm_fderiv_quotientReading_sub_criticalPointCorrection_sub_quotientModel_le`
   with `c = 0`), and $q-f_0$ vanishes at `0`, so the `1`-jet of the
   reading of $s-s'$, and with it $\partial$ and $\bar\partial$ of
   $s-s'$, are $O(k^{-1/2}+r^2)$ on the annulus. For `r` small and then
   `k` large the ratio is at most `κ`, and $\partial s\ne0$ on the
   annulus.
3. *Nondegeneracy.* On the ball of radius $r/2$, $\varphi$ read in the
   chart is $-\log|f_0(z)|+\|z\|^2/4$ up to a constant, from the norm of
   the frame and the Gaussian $e^{-\|z\|^2/4}$ of `peakFunction`. Its
   Hessian at `0` is nondegenerate exactly when the map
   $v\mapsto Qv-c\,f_0(0)\,\bar v$ of step 1 is injective, since the
   Hessian pairs `v` with the real part of a complex-linear functional
   built from that map. This is a lemma of linear algebra on
   `EuclideanSpace ℂ ι`; step 1 gives the injectivity.

Outside the images of the balls of radius `r` nothing changes; with `ρ`
small for `r` (`exists_norm_lt_symm_eq_of_rescaledEDist_lt`) those images
contain the balls $B_k(a,\rho)$, so the points outside them lie outside
$\Gamma_k$ and the inequality holds strictly there. The images of the
closed balls of radius `r` about the points of $\Delta_k$ are pairwise
disjoint for `k` large once $5r/2<2\rho_1$
(`eventually_disjoint_image_chart_symm_closedBall`), and $\Delta_k$ is
finite (`finite_of_le_rescaledDist`, or Lemma 15). The corrections at its
points are summed: `DisjointBalls.lean` gives that near each ball the sum
is the one correction there (`eventually_add_sum_apply_eq_of_mem`),
away from all of them it is `0` (`eventually_add_sum_apply_eq_self`), and
that the jet bounds pass to the sum
(`jetNorm_sum_le_of_pairwiseDisjoint`). So `s` is `κ`-quasiholomorphic,
equals $s_1$ near `Z`, the zeros of $\partial s$ are exactly the points
of $\Delta_k$, and they are nondegenerate critical points of $\varphi$.

The Lefschetz lemmas above are stated for one sequence of pairs whose
components are asymptotically holomorphic, at every centre where `∂` of the
pencil quotient vanishes. Here the first component, the peak section at
`a`, changes with the centre, and their constants are only known to be
uniform for one sequence. Their statements stay as they are: step 26g
gives, for a pair `t k a` that depends on the centre and whose components
are asymptotically holomorphic along every sequence of centres, as the
last conjunct of `exists_peakSection_estimates` gives for peak sections,
the same bounds at the centre `a` with constants uniform in `a`. Each
bound only weakens as its radius shrinks and its constant grows, so an
argument by contradiction over sequences of centres, with Mathlib's
`Filter.extraction_forall_of_frequently`, derives it from the lemma for
the sequence `k ↦ t k (x k)` at the centre `x k`.

**Proposition 13, in Lean.** In `Complement/Modification/Basic.lean`, a
sketch (the building issue fixes the arguments of the smoothness proofs
and the namespaces):

```lean
theorem IsUniformlyTransverseDel.exists_isQuasiholomorphic
    [CompactSpace M] [T2Space M] [I.Boundaryless] [PreconnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg) (hJ) (hα) (hρ₀ : 0 < ρ₀) {η₀ η κ : ℝ} (hη₀ : 0 < η₀) (hη : 0 < η)
    (hκ : 0 < κ) (hκ₁ : κ < 1)
    {s₁ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs₁ : D.IsAsymptoticallyHolomorphic s₁)
    (ht₁ : IsUniformlyTransverse J α η₀ s₁) (htd : D.IsUniformlyTransverseDel η s₁) :
    ∃ s : ∀ k : ℕ, Π y, PowerBundle P k y, ∀ᶠ k in Filter.atTop,
      ∃ hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
          (fun y ↦ TotalSpace.mk' (PowerModel k) y (s k y)),
        IsQuasiholomorphic J α k κ (s k) ∧
        (∀ᶠ y in 𝓝ˢ {y | s₁ k y = 0}, s k y = s₁ k y) ∧
        {y | s k y = 0} = {y | s₁ k y = 0} ∧
        ∀ x ∈ criticalPoints I (fun y : nonzeroOpens hs ↦ -Real.log ‖s k y‖),
          IsManifoldNondegenerateCriticalPoint I
            (fun y : nonzeroOpens hs ↦ -Real.log ‖s k y‖) x
```

The zero set of `s k` is that of `s₁ k`, with the same derivative along
it, so the `hdom` of `IsUniformlyTransverse.eventually_zeroSet` for
`s₁` holds for `s k`, and Giroux's first conclusion (the zero set
Hamiltonian isotopic to that of $s_0$) is the homotopy of Lemma 14 for
$s_1$, which issue 29 turns into an isotopy; Proposition 13 adds nothing
to it. The critical points are finite by `IsWeinsteinDomain.finite_criticalPoints`
once the domain exists, and by Lemma 15 before. In dimension zero
(`IsEmpty ι`) no `η > 0` satisfies `IsUniformlyTransverseDel` on a
nonempty `M` (*Giroux's Lemmas 14 and 15*), so the statement holds
trivially; Lemma 14, which issue 28 uses first, takes `[Nonempty ι]`.

**The Weinstein domain, in Lean.** In `Complement/Weinstein.lean`, for one
`k`, in the setting and with the conclusions of
`exists_isStrongFilling_compl_zeroSet`:

```lean
theorem exists_isWeinsteinDomain_compl_zeroSet {n : ℕ} (hn : finrank ℝ E = n + 1)
    (hk : 0 < k) (hα) (hσ : σ.IsSymplectic) (hc : σ.Compatible J) (hασ) (D) (hs) (hdom)
    (hE) [Nonempty M] {κ : ℝ} (hκ₁ : κ < 1)
    (hq : letI := hc.riemannianBundle; IsQuasiholomorphic J α k κ s)
    (hmorse : ∀ x ∈ criticalPoints I (fun y : nonzeroOpens hs ↦ -Real.log ‖s y‖),
      IsManifoldNondegenerateCriticalPoint I (fun y : nonzeroOpens hs ↦ -Real.log ‖s y‖) x) :
    -- `ι` as in `exists_isStrongFilling_compl_zeroSet`
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W)
      (_ : IsManifold (𝓡∂ (n + 1)) ∞ W) (_ : CompactSpace W)
      (σW : SmoothTwoForm (𝓡∂ (n + 1)) W) (Y : Π x, TangentSpace (𝓡∂ (n + 1)) x)
      (f : W → ℝ) (c : ℝ) (q : C(W, M)) (e : …) (Ψ : …),
      IsWeinsteinDomain σW Y f c ∧
      (∀ x : (𝓡∂ (n + 1)).interior W, q x = Ψ x) ∧
      SmoothTwoForm.IsSymplecticMap … Ψ ∧
      ∀ x : (𝓡∂ (n + 1)).boundary W,
        q x = ι ((ManifoldTotalSpace.homeomorph _ _).symm (e x)).proj
```

`e` and `Ψ` have the types of `exists_isStrongFilling_compl_zeroSet`.
Issue 28 applies Lemma 14, then Proposition 13 with a fixed `κ`, say
`1 / 2`, and this theorem for each large `k`; issue 27 takes `W`, `σW`,
`Y`, `f` and `c` as the Weinstein domain of Section C. The pull-back of
the primitive is not a conclusion: neither issue uses it.

**The passage to the domain.** Take `W`, `Y`, `h` from 26b with the neighbourhood
`U` and the bound fixed by the remark on the phase above, for an
$\varepsilon$ with $\kappa'<1$, and the height
`H : W → ℝ` of 26b. On the interior, $\varphi\circ\Psi$ is smooth, its
critical points are nondegenerate (`hmorse`, carried by the
diffeomorphism `Ψ`), and `Y` is gradient-like for it: at each point the
inequality of Lemma 12 holds for $s'=e^{2\pi i k h}s$ with $\kappa'<1$
(26c), with one constant, so `isGradientLike_comp_of_mul_le` makes `Y`
gradient-like for the metric pulled back along `Ψ`. The function
$\varphi$ tends to infinity at `∂W`, so near the
boundary it is replaced by the height. The function $-\|s\circ q\|^2$,
which extends continuously by `0`, is not smooth on `W`: `q` is a
blow-down in the area coordinate, where the radius is a square root of
`T - H`. So, with $0<a<b<T$, a smooth nondecreasing $\chi$ that is `0` on
$(-\infty,a]$, positive on $(a,\infty)$ and `1` on $[b,\infty)$, and a
constant `A` at least the maximum of $\varphi\circ\Psi$ on the compact set
$\{H\le b\}$ of the interior,
$f=(1-\chi\circ H)\,\varphi\circ\Psi+(\chi\circ H)\,(A+H),\qquad c=A+T.$
Then `f = A + H` near `∂W`, so `f = c` there with `df(Y) > 0`; `f < c` on
the interior; and where $H>a$, which lies in the end where `Y` is the
completion field and `dH(Y) > 0`,
$df(Y)=(1-\chi)\,d\varphi(Y)+\chi\,dH(Y)+\chi'\,dH(Y)\,(A+H-\varphi)>0$,
since $d\varphi(Y)\ge0$, $\chi'\ge0$ and $A+H\ge\varphi\circ\Psi$ where
$\chi'\ne0$; so `isGradientLikeAt_of_mvfderiv_apply_pos` applies there.
Where $H<a$, `f` is $\varphi\circ\Psi$ near the point. The critical
points of $\varphi$ are finitely many (they are the zeros of $\partial s$,
which avoid `U`, and nondegenerate ones are isolated), so `a` can be
chosen with none on the level $\{H=a\}$; at the other points of that
level $d f(Y)=d\varphi(Y)>0$. So the critical points of `f` are those of
$\varphi\circ\Psi$, all nondegenerate, `f` is `IsGeneralizedMorse` by its
first alternative, and `Y` is gradient-like for it.

**Steps.**

- 26a, `Complement/Liouville/SmallCorrection.lean`: Lemma 7 with a small
  correction: in the setting of
  `exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive`, for a
  Riemannian metric on `M`, every neighbourhood `U` of the image of the
  zero section and every `ε > 0`, the function `h` can also be taken
  with `tsupport h ⊆ U` and `‖s x‖ * ‖dh_x‖ ≤ ε` at every point where
  `s x ≠ 0`.
  Proof: the primitive `g₀` of
  `exists_pos_mfderiv_eq_polarPrimitiveDifference`, which vanishes on the
  slice `r = 0` (the relative Poincaré lemma gives it so, since
  the pull-back to the slice vanishes), is $O(r)$, and so is its
  derivative along the circle of the frame, which is
  `polarPrimitiveDifference` on that vector and vanishes on the slice.
  In `M` the circle direction at radius `r` has length of order `r`, so
  `dh` is bounded on the tube for the cut-off $\chi(r/\delta)\,g_0$ with
  any $\delta$ below `r₁`, uniformly in $\delta$, while `‖s‖ ≤ C r`;
  so a small $\delta$ gives both conditions. The
  cut-off radius becomes an argument of the existing construction.
  400 lines.
- 26b, `Complement/Liouville/ZeroSet.lean` and
  `Complement/Liouville/TruncatedCompletion.lean`: Proposition 5 with two
  more conclusions: for every neighbourhood `U` of the zero set and every
  `ε > 0`, the two conditions of 26a on `h` (for the metric of
  `hc.riemannianBundle`); and a smooth `H : W → ℝ`, the
  restriction of `completionHeight`, equal to `T` on `∂W`, less than `T`
  on the interior, positive only on the end, with `dH(Y) > 0` wherever
  `H > 0` (`mvfderiv_completionHeight_completionEnd`). This changes the
  statement of `exists_isStrongFilling_compl_zeroSet`, which no other
  file uses yet. 300 lines.
- 26c, `Complement/Quasiholomorphic.lean`: the pointwise form of the
  estimates of Lemma 12, with the hypothesis
  `‖J.zeroOnePart (D s x)‖ ≤ κ * ‖J.oneZeroPart (D s x)‖` at the point
  instead of `IsQuasiholomorphic` (the global lemmas become corollaries,
  so no lemma is stated twice); the derivative of a change of phase,
  `powerConnection` of `fun y ↦ exp (θ y * I) • s y` at a point where `θ`
  is differentiable, and the resulting bound on the two parts; the
  estimate of Lemma 12 for the Liouville field of $\lambda_s-dh$ at a
  point where $2\pi k\|s\|\|dh\|\le\varepsilon\|\partial s\|$; and the
  critical points of $-\log\|s\|$ at points with $\kappa<1$ as the zeros
  of $\partial s$. 400 lines.
- 26g, `Lefschetz/Perturbation/CriticalPoint/Uniform.lean`: the
  statements used in 26d
  (`IsAsymptoticallyHolomorphic.exists_norm_quotientReading_sub_quotientModel_le`,
  `IsAsymptoticallyHolomorphic.exists_norm_flatDbarWith_quotientModel_le`,
  `exists_norm_fderiv_quotientReading_sub_criticalPointCorrection_sub_quotientModel_le`
  and `exists_jetNorm_criticalPointCorrection_le`) for a pair that depends
  on the centre, with bounds uniform in it, each as a corollary
  `…_uniform` of the lemma for one sequence, by the argument over
  sequences of centres above. No Lefschetz statement changes.
- 26d, `Complement/Modification/Local.lean`: the pair `t k a` with the
  vanishing of `∂` of its pencil quotient at a zero of $\nabla's_1$, the
  changed section at one point `a` from `criticalPointCorrection`, and
  steps 1–3 above, uniformly in `a` and for `k` large. 350 lines.
- 26e, `Complement/Modification/Basic.lean`: the sum of the changes over
  $\Delta_k$ by `DisjointBalls.lean` and Proposition 13,
  `IsUniformlyTransverseDel.exists_isQuasiholomorphic`. 300 lines.
- 26f, `Complement/Weinstein.lean`: the function `f` of the passage and
  `exists_isWeinsteinDomain_compl_zeroSet`. 400 lines.

26a, 26c and 26g build on merged files only; 26b builds on 26a, 26d on
26g, 26e on 26c and 26d, and 26f on 26b, 26c and 26e. Issue 26 is 26f.

**An error.** Giroux concludes from Lemma 12 that, for a transverse
quasiholomorphic section with Morse $\varphi$, the Liouville
compactification of Proposition 5 is a Weinstein domain. Two steps are
missing: the field of the compactification is that of $\lambda_s-dh$,
not of $\lambda_s$, on the support of `dh`, where Lemma 12 says nothing;
and $\varphi$ is infinite on the boundary, while its natural bounded
replacement $-\|s\|^2$ is not smooth on the compactification. The route
above closes both, through 26a, 26c and the function of 26f; `ERRATA.md`
records it.

## What the part uses

- *Liouville structures* (merged): `IsStrongFilling`, `fillingContactForm`,
  `IsStrongFilling.Completion` with `completionForm`, `completionField`,
  `isCompleteVectorField_completionField` and
  `isLiouvilleCompletion_completion`.
- *Asymptotically holomorphic sections*: the line bundle, the peak
  sections, the transversality estimates and the hypersurface theorem,
  only in `Complement/`.
- *Lefschetz pencils* (merged files only, for 26d and 26g):
  `criticalPointCorrection`, `quotientModel`, `quotientHessian`,
  `chartCutoff` and their bounds in `Lefschetz/Perturbation/CriticalPoint/`,
  and `Lefschetz/Perturbation/DisjointBalls.lean`.
- *Smooth families*: smooth families of forms, fields and functions, in
  `Homotopy.lean`; *Moser isotopy*, in `Complement/Stein.lean`;
  *Hamiltonian flows*, in `Complement/Skeleton.lean`.
- The library: `dC_mapCoeff_ofReal` and
  `del_delBar_mapCoeff_ofReal_ofComplexManifold`
  (`Geometry/Manifold/DifferentialForm/Dolbeault/Potential.lean`),
  `SmoothAlmostComplexStructure.IsIntegrable` and
  `isIntegrable_ofComplexManifold` (`Geometry/Manifold/Complex/Integrable.lean`).
- Tau Ceti, complex manifolds: `ofComplexManifold`,
  `toEndomorphism_ofComplexManifold`,
  `SmoothAlmostComplexStructure.covectorComplexStructure` with
  `covectorComplexStructure_apply_vec`, `SmoothForm.ofFunction`, `dC`,
  `ddbarForm`,
  `ddbarForm_apply_eq_inv_two_smul_mextDerivₗ_dC_apply`,
  `mk_ddbarForm_apply_eq_two_mul_manifoldLeviForm`, `manifoldLeviForm`,
  `IsManifoldStrictlyPlurisubharmonicAt` with `.scalar_comp`, `.add`,
  `isManifoldStrictlyPlurisubharmonicAt_iff`,
  `isOpen_setOf_forall_isManifoldStrictlyPlurisubharmonicAt`,
  `exists_isMorse_isProperMap_bddBelow_isManifoldStrictlyPlurisubharmonicAt`,
  `isManifoldStrictlyPlurisubharmonicAt_norm_sq_sub_comp_iff`,
  `IsTotallyRealEmbedding`, `SmoothTwoForm.IsKahler`.
- Tau Ceti, Morse theory: `IsMorse`, `IsManifoldNondegenerateCriticalPoint`,
  `MorseChart`, `criticalPoints`, `IsMorse.exists_regular_sublevel_exhaustion`,
  `mgradient`, `rateDampedField` and `isCompleteVectorField_rateDampedField`,
  `IsCompleteVectorField`.
- Tau Ceti, Liouville and contact: `IsLiouvilleVectorField`,
  `isLiouvilleVectorField_iff_mextDeriv_interior_eq`,
  `SmoothTwoForm.IsNondegenerate.interiorEquiv`, `Liouville/Radial/`,
  `SmoothForm.IsContactForm`, `Contact/Isotropic.lean`,
  `Contact/ConformalSymplecticNormal.lean`.
- Mathlib: `ContMDiffRiemannianMetric`, `RiemannianBundle`, smooth bump
  functions and partitions of unity.

Searched at the pinned versions, in Mathlib, Tau Ceti and this library:
gradient-like vector fields in the quantitative sense, birth–death
critical points and generalized Morse functions, Weinstein structures,
domains and homotopies, the Liouville field of a strictly
plurisubharmonic function, the completeness reparametrization, smoothing
of maxima of plurisubharmonic functions, $J$-convex surrounding, Stein
handles, Liouville structures on complements of hyperplane sections, their
standard disc-bundle neighbourhoods, and quasiholomorphic sections. None
exists. Tau Ceti has the
pointwise theory of plurisubharmonic functions, Morse perturbations of
them, Levi forms, totally real embeddings, pseudo-gradients adapted to
Morse functions and the completeness of damped ones, which the part uses.

## Building issues

In this order; each is blocked by the ones listed. All are parts of
#3293, *Build the part Stein and Weinstein structures*. "AHS" is part 64,
*Asymptotically holomorphic sections* (#3291), and its design file (#3290).

| # | Issue | Files | Blocked by | Size |
|---|---|---|---|---|
| 1 | Gradient-like vector fields | `Morse/GradientLike.lean` | — | 300 |
| 2 | Birth–death points and generalized Morse functions | `Morse/BirthDeath/Basic.lean` | — | 350 |
| 3 | The primitive $-df\circ J$ and the form $\omega_f$ | `Dolbeault/Potential.lean` | — | 300 |
| 4 | Stein functions, positivity and the Kähler form | `Complex/Plurisubharmonic.lean` | 3 | 350 |
| 5 | Weinstein structures and domains | `Weinstein/Basic.lean` | 1, 2 | 450 |
| 6 | The completion of a Weinstein domain | `Weinstein/Completion.lean` | 5 | 400 |
| 7 | Weinstein homotopies | `Weinstein/Homotopy.lean` | 5 | 450 |
| 8 | The Liouville field of a Stein function, made complete | `Weinstein/OfStein.lean` | 4, 5 | 400 |
| 9 | From Stein to Weinstein | `Weinstein/OfStein.lean` | 8 | 250 |
| 10 | $J$-convex hypersurfaces and their contact structure | `JConvex/Hypersurface.lean` | 4 | 400 |
| 11 | Smoothing maxima of plurisubharmonic functions | `JConvex/Smoothing.lean` | 4 | 400 |
| 12 | Plurisubharmonic squared distance to totally real submanifolds | `JConvex/TotallyReal.lean` | 10 | 400 |
| 13 | Design: $J$-convex surrounding | this file | 11, 12 | — |
| 14a | Squared distance near a compact part of a totally real embedding | `JConvex/TotallyReal.lean` | 13 | 300 |
| 14b | $J$-orthogonally attached discs | `JConvex/Surround/Attached.lean` | 13 | 300 |
| 14c | Shape functions and the model handle | `JConvex/Surround/Shape/Basic.lean`, `JConvex/Surround/Shape/Handle.lean`, `JConvex/Surround/Shape/ModelLevel.lean` | 13 | 400 |
| 14d1 | The Levi form of an $i$-convex shape | `JConvex/Surround/ConvexShape/Basic.lean` | 14c | 400 |
| 14d2 | Sufficient conditions, shifts, rescaling and smoothed maxima of shapes | `JConvex/Surround/ConvexShape/Basic.lean`, `JConvex/Surround/ConvexShape/SmoothedMax.lean` | 14d1 | 400 |
| 14d3 | Struwe’s solutions and the shapes $S$, $Q$, $L$ | `JConvex/Surround/SpecialShape.lean` | 14d2 | 400 |
| 14d4 | The surrounding shape: Theorem 4.1 (i)–(iii) | `JConvex/Surround/SpecialShape.lean` | 14d3 | 400 |
| 14d5 | Families of special shapes | `JConvex/Surround/ShapeFamily.lean` | 14d4 | 400 |
| 14d6 | Foliations by shapes and their level functions | `JConvex/Surround/ShapeFoliation/`, `JConvex/Hypersurface.lean` | 14d2 | 400 |
| 14d7 | The model handle: Theorem 4.2 (i)–(iii), Corollaries 4.3 and 4.4 | `JConvex/Surround/ModelHandle/` | 14d5, 14d6 | 400 |
| 14d8a | Margins of a composite `g ∘ Ψ` from bounds on `Ψ` and `g` | `Analysis/Complex/LeviForm/ScalarComp.lean` | 13 | 150 |
| 14d8 | The margin of the model handle (§4.7) | `JConvex/Surround/ModelMargin.lean` | 14d7 | 400 |
| 14d9 | Complex frames along a totally real disc | `JConvex/Surround/ComplexFrame.lean` | 14c | 300 |
| 14d10 | The first-order chart along a disc | `JConvex/Surround/Chart.lean` | 14d9 | 250 |
| 14d11 | Almost holomorphic Taylor extensions | `JConvex/Surround/AlmostHolomorphic.lean` | 13 | 350 |
| 14d12 | Maps with small $\bar\partial$ that vanish on the real points | `JConvex/Surround/AlmostHolomorphic.lean` | 14d11 | 350 |
| 14d13 | The chart of order $N$ along a disc (Proposition 5.55) | `JConvex/Surround/Chart.lean` | 14d10, 14d12 | 400 |
| 14d14 | The Levi form through a chart that is not holomorphic | `Analysis/Complex/LeviForm/CompSymm.lean` | 13 | 300 |
| 14d15 | Margins carried to the manifold by the chart | `JConvex/Surround/ChartLeviForm.lean` | 14d13, 14d14 | 300 |
| 14d15a | $J$-convex levels carried to the manifold by the chart | `JConvex/Surround/ChartLeviForm.lean` | 14d15 | 250 |
| 14d15b | The margin of a regular level, carried to the manifold by the chart | `Analysis/Complex/LeviForm/ComplexTangent.lean`, `JConvex/Hypersurface.lean`, `JConvex/Surround/ChartLeviForm.lean` | 14d15a | 350 |
| 14d16 | Logarithmic cutoffs and the Levi form of an interpolation | `Geometry/Manifold/Riemannian/Surface/LogCutoff/SecondDeriv.lean`, `Analysis/Complex/LeviForm/Interpolation.lean` | 13 | 250 |
| 14d17 | Interpolation along a totally real submanifold (Proposition 3.26) | `JConvex/Interpolation.lean` | 14a, 14d16 | 400 |
| 14d18 | Radial reparametrization and frames adapted to the attaching sphere | `JConvex/Surround/NormalForm.lean` | 14b, 14d9 | 300 |
| 14d19 | The normal form of $\varphi$ near the attaching sphere | `JConvex/Surround/NormalForm.lean` | 14d13, 14d15, 14d17, 14d18 | 300 |
| 14d20 | The model handle joined to the normal form near the attaching sphere | `JConvex/Surround/Implant.lean` | 14d8, 14d15a, 14d19 | 400 |
| 14d | The $J$-convex surrounding of an attached disc | `JConvex/Surround/Basic.lean` | 14d20 | 150 |
| 14e | The surrounding with one new critical point | `JConvex/Surround/Basic.lean` | 14d | 400 |
| 15 | Weinstein cobordisms and elementary cobordisms | `Handle/Cobordism.lean` | 7 | 450 |
| 15a | Design: stable discs | this file | 15 | — |
| 15b | The bounded parameter derivative of local stable solutions | `LyapunovPerron/ParameterDerivative.lean` | 15a | 250 |
| 15c | The linearization at a nondegenerate critical point; the index bound | `Handle/Linearization.lean`, `Morse/Linearization.lean` | 15a | 400 |
| 15d | Stable discs are isotropic | `Handle/StableDisc.lean` | 15b, 15c | 450 |
| 15e | The attaching sphere in the lower level | `Handle/AttachingSphere.lean` | 15d | 500 |
| 16a | Design: standard Weinstein handles and their attachment | this file | 15, 15e | — |
| 16b | The standard Weinstein handle | `Handle/Model.lean` | 16a | 400 |
| 16c | Orbits across a sublevel transverse to the Liouville field | `Handle/Attachment.lean` | 16a | 400 |
| 16d | The upper sublevel is the lower domain with handles attached | `Handle/Attachment.lean` | 16c | 400 |
| 16 | Standard Weinstein handles and their attachment | `Handle/Model.lean`, `Handle/Attachment.lean` | 16b, 16d | — |
| 17 | Design: normal forms of Weinstein homotopies | this file | 16 | — |
| 18a | Rescaling the Liouville form | `Weinstein/Rescale.lean` | 17 | 350 |
| 18b | Interpolating Liouville fields near a critical point | `Handle/Homotopy/LiouvilleField.lean` | 17 | 400 |
| 18c | Changing the function near a critical point | `Handle/Homotopy/Function.lean` | 17 | 350 |
| 18d | The normal form near a nondegenerate critical point | `Handle/Homotopy/CriticalPoint.lean` | 18b, 18c | 600 |
| 18e | Liouville fields extending a field on an isotropic disc | `Handle/Homotopy/IsotropicLift.lean` | 17 | 400 |
| 18f1 | The Liouville field is tangent to a disc in the stable set | `Handle/StableDisc.lean` | 15d | 200 |
| 18f2 | The Moser diffeotopy along a compact set, fixed where the forms agree | `Moser/Isotopy.lean` | 17 | 250 |
| 18f3 | Interpolating Liouville fields along a disc | `Handle/Homotopy/LiouvilleField.lean` | 18b | 300 |
| 18f4 | Changing the function along a disc | `Handle/Homotopy/Function.lean` | 18c | 300 |
| 18f | The normal form near a stable disc | `Handle/Homotopy/StableDisc.lean` | 18f1–18f4, #9461 | 300 |
| 18g1 | A birth–death zero of a gradient-like field and its removal, in a chart | `Morse/BirthDeath/Removal.lean` | 17 | 300 |
| 18g2 | Removing one birth–death point | `Handle/Homotopy/BirthDeath.lean` | 18g1 | 400 |
| 18g3 | Completeness after changes near infinitely many points | `Flow/Complete.lean` | 17 | 250 |
| 18g4 | Gluing local Weinstein homotopies with disjoint supports | `Weinstein/Homotopy.lean` | 18g3 | 350 |
| 18g | Removing birth–death points | `Handle/Homotopy/BirthDeath.lean` | 18g2, 18g4 | 200 |
| 18 | Normal forms of Weinstein homotopies | `Weinstein/Rescale.lean`, `Handle/Homotopy/` | 18a, 18d, 18f, 18g | — |
| 19 | A Stein structure across one critical level | `SteinHandle.lean` | 9, 14e, 18 | 500 |
| 20 | Stein structures on Weinstein manifolds | `SteinHandle.lean` | 19 | 500 |
| 21 | From Weinstein to Stein up to homotopy; first milestone | `Weinstein/Stein.lean` | 9, 20 | 400 |
| 22a | Unit circle bundles of powers and their connection form | `Hermitian/Polar.lean`, `AsymptoticallyHolomorphic/Power/Sphere.lean` | — | 350 |
| 22b | The model form on a disc bundle | `Fibration/DiscBundle/Basic.lean` | — | 400 |
| 22c | The symplectic tube around a zero set | `Complement/Liouville/Tube.lean` | 22a, 22b | 400 |
| 22d | The primitive of the complement and its polar pull-back | `Complement/Liouville/Primitive.lean` | 22c | 450 |
| 22e | Giroux's Lemma 7 | `Complement/Liouville/Correction.lean` | 22d | 400 |
| 22f | The filling outside a thin tube | `Complement/Liouville/Filling.lean` | 22e | 350 |
| 22g | Truncations of the completion of a strong filling | `Liouville/Truncation.lean` | — | 350 |
| 22h | Giroux's Proposition 5 | `Complement/Liouville/ZeroSet.lean` | 22f, 22g | 450 |
| 22 | Giroux's Lemma 7 and Proposition 5 | `Complement/Liouville/` | 22h | — |
| 23a | The symplectization of a completion and its skeleton | `Liouville/Skeleton.lean` | — | 200 |
| 23b | The radial time of the model disc bundle | `Complement/DiscBundle/Radial.lean` | — | 300 |
| 23c | The disc bundle of area $1/k$ in the complement of the skeleton | `Complement/DiscBundle/Embedding.lean` | 23a, 23b | 450 |
| 23d | The disc bundle embedding is symplectic | `Complement/DiscBundle/Symplectic.lean` | 23c | 400 |
| 23e | Giroux's Corollary 8 | `Complement/DiscBundle/Basic.lean` | 23d | 250 |
| 23 | Giroux's Corollary 8: the disc bundle decomposition | `Complement/DiscBundle/` | 23e | — |
| 24 | Quasiholomorphic sections | `Complement/Quasiholomorphic.lean` | AHS | 450 |
| 25a | Rational images lie on hypersurfaces | `RingTheory/MvPolynomial/ImageHypersurface.lean` | — | 200 |
| 25b | Design: tubes around real algebraic hypersurfaces | this file | — | — |
| 25c | Tubes around real algebraic hypersurfaces | `Analysis/Polynomial/Markov.lean`, `Analysis/InnerProductSpace/RealAlgebraicTube.lean` | 25b | 250 |
| 25d | Real avoidance for rational images | `Analysis/InnerProductSpace/Avoidance.lean` | 25a, 25c | 250 |
| 25e | The Gaussian $(1,0)$-derivative, real transversality and the polynomial model | `Analysis/Complex/GaussianDel/Basic.lean`, `Analysis/Calculus/FDeriv/RealTransverse.lean` | — | 450 |
| 25f | Nearly bad parameters lie near a rational image | `Analysis/Complex/GaussianDel/BadParameters.lean` | 25e | 450 |
| 25g | The local step of Giroux's Lemma 14 | `Analysis/Complex/GaussianDel/Transverse.lean` | 25d, 25f | 300 |
| 25h | Separated nets of chart balls of any radius | `AsymptoticallyHolomorphic/SeparatedNet.lean` | — | 150 |
| 25i | Quadratic peak sections | `AsymptoticallyHolomorphic/QuadraticPeakSection.lean` | 25f | 400 |
| 25j | The reading of $\nabla's$ and its transversality quantity | `Complement/Transversality/Basic.lean` | 25e | 450 |
| 25k | Changes of chart for the reading of $\nabla's$ | `Complement/Transversality/ChartChange.lean` | 25e, 25j | 400 |
| 25l | The local correction for $\nabla's$ | `Complement/Transversality/LocalCorrection.lean` | 25g, 25i, 25k | 350 |
| 25m | Giroux's Lemma 14 | `Complement/Transversality/Global.lean` | 25h, 25l | 450 |
| 25n | Giroux's Lemma 15 | `Complement/Transversality/Zeros.lean` | 25j, #10133 | 350 |
| 25 | Derivative transversality and local estimates | `Complement/Transversality/` | 25m, 25n | — |
| 26a | Lemma 7 with a small correction | `Complement/Liouville/SmallCorrection.lean` | 22 | 400 |
| 26b | Proposition 5 with the small correction and the height | `Complement/Liouville/ZeroSet.lean`, `Complement/Liouville/TruncatedCompletion.lean` | 26a | 300 |
| 26c | Pointwise Lemma 12, changes of phase and critical points | `Complement/Quasiholomorphic.lean` | 24 | 400 |
| 26g | The critical-point correction for a pair that depends on the centre | `Lefschetz/Perturbation/CriticalPoint/Uniform.lean` | — | 300 |
| 26d | The change of a section near a zero of $\nabla's$ | `Complement/Modification/Local.lean` | 25, 26g | 350 |
| 26e | Giroux's Proposition 13 | `Complement/Modification/Basic.lean` | 26c, 26d | 300 |
| 26f | The Weinstein domain of the complement | `Complement/Weinstein.lean` | 26b, 26c, 26e | 400 |
| 26 | The Weinstein domain of the complement | `Complement/Modification/`, `Complement/Weinstein.lean` | 26f | — |
| 27 | The Stein structure of the complement | `Complement/Stein.lean` | 21, 26 | 450 |
| 28 | Giroux's theorem; second milestone | `Complement/Basic.lean` | 27 | 300 |
| 29 | Giroux's Remark 3 and Corollary 4 | `Complement/Skeleton.lean` | 23, 28 | 500 |

Issues 1, 2 and 3 can start at once. The first milestone is proved in
issue 21 and the second in issue 28. Issues 13 and 17 are design issues:
their pull requests extend this file by the lemma lists of issues 14 and
18 and split them into issues of a few hundred lines; issue 13 has split
issue 14 (#3538) into 14a–14e. Issue 15a is a design issue too: it split
the stable discs of issue 15 into 15b–15e, and issue 16a splits issue 16
(#3540) into 16b–16d, which are its parts, and issue 17 splits issue 18
(#3542) into 18a–18g, which are its parts. Issues 22–29 wait
for the design file of *Asymptotically holomorphic sections*, which fixes
the hypersurfaces that issue 28 states its result for; issues 22 and 24
are written after it.

Credit: the statements follow Cieliebak–Eliashberg and Giroux; a building
issue that finds an error in them, or a hypothesis of dimension in
Theorem 13.9 that the page omits, records it in `ERRATA.md`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  Definitions 7.4.5, 7.4.7, 7.4.8 and Remarks 7.4.6, 7.4.9.
* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §11.5, Definition 11.15, Remark 11.16, Theorem 1.1 and Theorem 13.9, and
  their $J$-convex surrounding theorem with the shapes of $i$-convex
  hypersurfaces it uses.
* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017],
  Theorems 1 and 2, Remark 3, Corollary 4, Section A (Proposition 5, Lemma 7,
  Corollary 8), Sections B and C.
