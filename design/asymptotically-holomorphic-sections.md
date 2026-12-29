# Asymptotically holomorphic sections

This is the detailed design of part 64 of `DESIGN.md`, *Asymptotically
holomorphic sections*, for §7.4 of `atlas/constructing-symplectic-manifolds.md`
up to the hypersurface theorem. It settles what `DESIGN.md` leaves to this
file:

- how the estimates that depend on $k$ are written;
- how Auroux's avoidance estimate is split into issues;
- which prerequisite issues give a Hermitian line bundle $L$ with
  Chern–Weil class $a$ and a unitary connection of curvature $-2\pi i\omega$;
- which issue of *Poincaré duals of submanifolds* `ZeroSet.lean` waits for.

The part proves six milestones: *Symplectic zero set criterion for a line
bundle section*, *Asymptotically holomorphic peak sections*, *Local
quantitative transversality for approximately holomorphic functions*,
*Global uniform transversality of asymptotically holomorphic sections*,
*Lefschetz connectivity of asymptotically holomorphic hypersurfaces* and
*Donaldson's symplectic hypersurface theorem*.

Sources: McDuff–Salamon [McDuffSalamon2017], §7.4 (Theorem 7.4.1,
Lemma 7.4.2); Donaldson [Donaldson1996]; Auroux [Auroux2002] (the
local-to-global scheme, Lemmas 1–2, Propositions 2–3, Theorem 1), Auroux
[Auroux2000] (Propositions 2 and 3: the avoidance estimate and the
separated-cover estimate), Auroux [Auroux1997] (Proposition 2 and §5.1: the
connectivity). These have keys in the plan's `references.bib`. The
prerequisites also follow J. M. Lee, *Introduction to Smooth Manifolds*, 2nd
ed., Theorem 18.14 (the de Rham theorem by Mayer–Vietoris induction), and
A. Hatcher, *Algebraic Topology*, §4.2–4.3 (the Hopf fibration and maps into
$\mathbb CP^N$); module docstrings cite them in full.

All statements about Tau Ceti and Mathlib below were checked, when they
were written, against the versions then pinned: at first Tau Ceti
`0651fdbae946`. Tau
Ceti paths are relative to `.lake/packages/TauCeti/TauCeti/`.

## The decisions

### The folder

The part's files are in `Geometry/Symplectic/AsymptoticallyHolomorphic/`,
named after the mathematics rather than after Donaldson, as the approving
review of #3195 suggested. `DESIGN.md` is corrected to this folder.

### The setting

Throughout, `M` is a compact, connected, boundaryless smooth manifold
(the estimates up to global transversality drop connectedness, as
*Manifolds that are not connected* below says) modelled on
`EuclideanSpace ℝ (Fin (2 * n))`, with a symplectic form `ω : TauCeti.SmoothTwoForm I M` (`ω.IsSymplectic`) and an almost complex
structure `J : TauCeti.SmoothAlmostComplexStructure I M` with
`ω.Compatible J` (one exists by Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible`).
Its metric $g_J$, with $g_J(u,v)=\omega(u,Jv)$, is Tau Ceti's `TauCeti.SmoothTwoForm.Compatible.metric`.
An integral lift of $[\omega]$ is an element $a$ of $H^2(M;\mathbb Z)$, as the
conventions *Blowups, sums and Donaldson hypersurfaces* of `DESIGN.md` say:
its image in real singular cohomology is `TauCeti.deRhamHom` of $[\omega]$.
Integral classes are read with `ULift ℤ` values, as Tau Ceti's
`TauCeti.complexEulerClass` is, and moved to `ℤ` through the library's
`TopCat.uliftIntegralCohomologyIso` where a statement of *Poincaré duals of
submanifolds* needs it. The coefficient ring of the dual classes is the one
that `design/poincare-duals.md` (#3278) fixes. The statements here follow it.

A Hermitian line bundle is, as in the library's
`Geometry/Manifold/VectorBundle/Hermitian/`, a smooth complex vector bundle
`L` with model fibre `ℂ` and a smooth real bundle metric
`h : Bundle.ContMDiffRiemannianMetric` that multiplication by `Complex.I`
preserves. Its fibres are complex inner product spaces through Tau Ceti's
`h.complexInnerProductSpace hI`. Its unitary frames form the principal
`Circle`-bundle `P` of `Hermitian/CircleBundle.lean`.

### Connections, and the powers $L^{\otimes k}$

A unitary connection on $L$ is a connection form
`α : SmoothForm _ (ManifoldTotalSpace Circle P) ℝ 1` with
`SymplecticGeometry.IsCircleConnectionForm α`, as in the merged
`Principal/CircleConnection.lean`. In the library's normalization the form
takes the value `1` on the fundamental field of `circleGroupLieAlgebraGenerator`. So
McDuff–Salamon's curvature is $i\,F_\alpha$, and the curvature
$-2\pi i\omega$ of the page is `hα.curvature = -(2 * π) • ω`, a form on the
base. This agrees with `realFirstChernClass_def`: the real class is then
$[\omega]$.

The powers are not iterated tensor products. Neither library has a
connection on a tensor product bundle, and the model fibres of iterated
`TauCeti.ProjectiveTensor`s change type with $k$. Instead,
`L k` is Tau Ceti's associated bundle `TauCeti.AssociatedBundle Circle P ℂ`
for the action $g\cdot z=g^kz$, with the vector bundle structure of
`Topology/VectorBundle/Associated/Basic.lean` and the Hermitian metric of
`Topology/VectorBundle/Associated/Metric.lean`. Its sections are the
functions $u:P\to\mathbb C$ with $u(p\,g)=g^{-k}u(p)$, by Tau Ceti's
dictionary (`Geometry/Manifold/FiberBundle/Associated/Section.lean`). The
connection on `L k` is a Mathlib `CovariantDerivative` on the real bundle
underlying `L k`. In a local unitary frame $\sigma$ of $P$ it is
$d+ik\,\sigma^*\alpha$, and it is complex linear and metric
(`CovariantDerivative.IsMetricCompatible`). Two facts tie `L k` to $L$:
`L 1` is isomorphic to `L`, and `L k` is Tau Ceti's line of the character
$z\mapsto z^k$. With Tau Ceti's `characterFirstChernClass_zpow` this gives
$c_1(L^{\otimes k})=k\,c_1(L)$.

For a section $s$ of `L k` and a point $x$, $\partial s(x)$ and
$\bar\partial s(x)$ are Tau Ceti's `TauCeti.complexLinearPart` and
`TauCeti.complexAntilinearPart` of $Ds(x):T_xM\to L_x$ (from
`LinearAlgebra/Complex/LinearPart.lean`), for $J_x$ and multiplication by
`Complex.I`. Their norms are operator norms for $g_J$ and $h$. The rescaled
norms of the page, for $g_k=k\Omega(\cdot,J\cdot)$ with $\Omega=2\pi\omega$,
are $(2\pi k)^{-1/2}$ times these. They are written as such factors, and no
metric $g_k$ is introduced.

### How the $k$-dependent estimates are written

The estimates use explicit constants, with `∀ᶠ k in Filter.atTop` for "$k$
large". They do not use `Asymptotics.IsBigO`. The bounds must be uniform in
the centre $x$, the point $y$ and the order $r$ of derivatives at once, and
the iteration over colours chooses its constants in a fixed order ($R$ first,
then $k$). A statement $\exists C,\ \forall^\infty k,\ \forall x\,y,\ \dots\le
C\,k^{-1/2}$ says this directly. An `IsBigO` along `atTop` for functions of
$k$ alone would need a supremum over $x$ and $y$ before it could be stated.

Higher derivatives are measured in charts. When the part was designed,
neither library had connections on $L^{\otimes k}\otimes T^*M^{\otimes r}$;
Tau Ceti now has them (`CovariantDerivative.continuousMultilinearMap`,
`CovariantDerivative.iteratedCovariantDerivative`), and *Jets and iterated
covariant derivatives* below compares the two notions. The chart jets stay
the norms of the estimates: the peak sections, the local transversality
step and the colour iteration compute with flat derivatives of readings,
and the chart changes give the bounds on balls. The part builds a family of
**rescaled unitary charts**: for $k\ge k_0$ and every $x\in M$, a chart
$\psi_{k,x}$ from a ball of radius proportional to $\sqrt k$ in `StdSpace (Fin n)`
onto a neighbourhood of $x$, with $\psi_{k,x}(0)=x$ and
$\psi_{k,x}^*(k\Omega)=\omega_0$. Its differential at $0$ is complex linear
for $J_0$ and $J_x$. It comes with a unitary frame of `L k` over its image
whose connection form is exactly the model $A_0$ with curvature
$-i\omega_0$. Such a frame exists because the chart is exactly Darboux.
For any unitary frame $\sigma_0$ over the ball, the connection form in
$\sigma_0$ and $A_0$ have the same curvature. So they differ by a closed,
hence exact, one-form $d\theta$ (the Poincaré lemma), and the frame
$e^{i\theta}\sigma_0$ has connection form $A_0$. No parallel transport is
needed. In it the pulled-back structure $J_{k,x}$
satisfies $\|J_{k,x}-J_0\|\le Ck^{-1/2}|z|$, and each derivative of fixed
positive order is at most $C_rk^{-1/2}$, uniformly in $k$ and $x$. A section
$s$ of `L k` reads in this chart as a function $f_{k,x}:B\to\mathbb C$. Its
**$r$-jet norm at $x$**, `jetNorm k r s x`, is
$\sum_{j\le r}\|D^jf_{k,x}(0)\|$, Mathlib's `iteratedFDeriv` at the centre.
The same is done for $\bar\partial s$, read as the antilinear part of
$df_{k,x}+A_0f_{k,x}$ for $J_{k,x}$. A norm at $y$ always uses the chart
centred at $y$. The page's $C^r$ bounds on balls follow, since a point of a
chart ball is the centre of its own chart and the transition between the
charts at $x$ and $y$ has $C^r$ norms bounded by a polynomial in
$d_k(x,y)$. Here $d_k=\sqrt{2\pi k}\,d_{g_J}$, with $d_{g_J}$ Mathlib's
`Manifold.riemannianEDist` for the metric $g_J$.

With these, a sequence $(s_k)_{k}$ of sections of `L k` is **asymptotically
holomorphic** (`IsAsymptoticallyHolomorphic`) when, for large $k$ and every
$x$, the reading of $s_k$ and its $\bar\partial$ reading are smooth at the
centre of the chart at $x$, and for every $r$ there is a
$C$ with, for large $k$ and every $x$, `jetNorm k r (s k) x ≤ C` and
`dbarJetNorm k r (s k) x ≤ C * k ^ (-1/2 : ℝ)`. It is **uniformly
transverse** with constant $\eta>0$ (`IsUniformlyTransverse η`) when for
large $k$ and every $x$,
$\max(|s_k(x)|,(2\pi k)^{-1/2}\|\partial s_k(x)\|)\ge\eta$. These pointwise
quantities need no chart. The jet norms depend on the chart family, but
asymptotic holomorphy, for the metric $\sigma(\cdot,J\cdot)$, does not;
every statement takes the family as a
parameter, and the proofs use one family from `exists_rescaledUnitaryCharts`
throughout. The hypersurface theorem mentions no chart. The
right-inverse form of transversality on the page is not built, since no
milestone states it.

### Jets and iterated covariant derivatives

Auroux's Definition 1 [Auroux2002] bounds the covariant derivatives
$\nabla^js_k$ in the metric $g_k$. This section plans the theorems that
make the chart jets equivalent to those bounds, at every order, with
constants that depend neither on $k$ nor on the centre $x$. Before
`CovariantJet/`, the library compared them at orders $0$ and $1$ only (`jetNorm_zero`,
`dbarJetNorm_zero`, `rpow_mul_norm_oneZeroPart_powerConnection_eq`,
`rpow_mul_norm_zeroOnePart_powerConnection_eq`).

**What Tau Ceti has.** For connections `covT` on `TM` and `cov` on a real
bundle `V`, `CovariantDerivative.iteratedCovariantDerivative covT cov j σ`
(`Geometry/Manifold/VectorBundle/CovariantDerivative/IteratedCovariantDerivative.lean`)
is $\nabla^j\sigma$, a section of the bundle of continuous multilinear maps
$(T_xM)^j\to V_x$, defined by the recursion
$(\nabla^{j+1}\sigma)(u_0,u)=(\nabla_{u_0}\nabla^j\sigma)(u)$ with the
connection `covT.continuousMultilinearMap (Fin j) cov` on that bundle. Its
evaluation rule is `covariantDerivative_continuousMultilinearMap_apply`:
$(\nabla_uA)(V_1,\dots,V_j)=\nabla_u(A(V_1,\dots,V_j))-\sum_iA(\dots,\nabla_uV_i,\dots)$.
Tau Ceti proves smoothness, linearity, the order and the symbols of
$\nabla^j$, and nothing about it in a chart or a frame: the coordinate
files (`CovariantDerivative/Coordinate/`, `CovariantDerivative/LocalFrame.lean`)
read only first covariant derivatives, through `christoffelMap` and
`christoffelForm` in a trivialization. The connection on a bundle of
continuous linear maps is `CovariantDerivative.hom`
(`CovariantDerivative/Hom.lean`), with `hom_apply`.

**The connections.** `covT` is Mathlib's
`CovariantDerivative.leviCivitaConnection I M`, for the instance
`[RiemannianBundle (fun x : M ↦ TangentSpace I x)]` whose inner product is
$\sigma(\cdot,J\cdot)$. The statements take that instance with
`[IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]` and the
hypothesis `hg : ∀ y v w, inner ℝ v w = σ.eval₂ y v (J y w)` of
`rpow_mul_norm_oneZeroPart_powerConnection_eq`, so that the operator norms
are those of $g_J$, as in `transversalityQuantity`. Tau Ceti's
`instContMDiffCovariantDerivativeLeviCivitaConnection` makes `covT` smooth.
This covers `TauCeti.SmoothTwoForm.Compatible.metric`: for
`h : σ.Compatible J`, the instance is the library's `h.riemannianBundle`,
which is `⟨h.metric.toRiemannianMetric⟩`; Mathlib's
`Bundle.instIsContMDiffRiemannianBundle` makes it smooth, and `hg` follows
from `TauCeti.SmoothTwoForm.Compatible.metric_inner`. `Hypersurface.lean`
passes between `hg` and this instance with `h.eq_riemannianBundle`. `cov` is `powerConnection α k`
on `L k`. For $\bar\partial s$, the bundle is
`fun y ↦ TangentSpace I y →L[ℝ] PowerBundle P k y`, the section is
`fun y ↦ J.zeroOnePart (powerConnection α k s y)`, and the connection is
`covT.hom (powerConnection α k)`. The antilinear subbundle is not used:
$\bar\partial s$ is a section of the bundle of all real-linear maps, whose
norm is the one `rpow_mul_norm_zeroOnePart_powerConnection_eq` uses.

**The statements.** In `D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀`, on a
boundaryless `M`, with `hg`, `hα : IsCircleConnectionForm α` and
`0 < ρ₀`, and writing `∇ʲ` for
`iteratedCovariantDerivative (leviCivitaConnection I M) (powerConnection α k) j`
and `∇̄ʲ` for
`iteratedCovariantDerivative (leviCivitaConnection I M) ((leviCivitaConnection I M).hom (powerConnection α k)) j`,
for every `r : ℕ`:

- `exists_sum_rpow_mul_norm_iteratedCovariantDerivative_le_jetNorm`:
  `∃ C, ∀ᶠ k in atTop, ∀ x s, ContDiffAt ℝ r (D.reading k x s) 0 →
  ∑ j ∈ Finset.range (r + 1), (2 * π * k) ^ (-(j : ℝ) / 2) * ‖∇ʲ s x‖ ≤ C * D.jetNorm k r s x`;
- `exists_jetNorm_le_sum_rpow_mul_norm_iteratedCovariantDerivative`: the
  same hypotheses, and `D.jetNorm k r s x ≤ C * ∑ j ∈ Finset.range (r + 1),
  (2 * π * k) ^ (-(j : ℝ) / 2) * ‖∇ʲ s x‖`;
- `exists_sum_rpow_mul_norm_iteratedCovariantDerivative_zeroOnePart_le_dbarJetNorm`
  and `exists_dbarJetNorm_le_sum_rpow_mul_norm_iteratedCovariantDerivative_zeroOnePart`:
  the same with `ContDiffAt ℝ (r + 1) (D.reading k x s) 0`, `D.dbarJetNorm`,
  `∇̄ʲ` applied to `fun y ↦ J.zeroOnePart (powerConnection α k s y)`, and the
  weight `(2 * π * k) ^ (-((j : ℝ) + 1) / 2)`, since $\nabla^j\bar\partial s$
  has $j+1$ slots. Its norm is that of the map of $j+1$ vectors
  `ContinuousMultilinearMap.uncurryRight (Ei := fun _ : Fin (j + 1) ↦ TangentSpace I x)`
  of `∇̄ʲ (∂̄ s) x`, which has the same norm: Lean finds no norm on the
  space of `∇̄ʲ (∂̄ s) x` itself.

The weight is the factor by which the norm of a multilinear map in
$g_k=2\pi k\,g_J$ differs from its norm in $g_J$. The hypothesis
`ContDiffAt ℝ r` at the centre makes the section $C^r$ near $x$, which is
what the recursion needs; at order $r$ the jet norm sees nothing more. They
are in `RescaledUnitaryCharts`, in the files below. At $r=0$ they are
`jetNorm_zero` and `rpow_mul_norm_zeroOnePart_powerConnection_eq`. With
them, `IsAsymptoticallyHolomorphic` gives Auroux's bounds at the centre of
every chart, and the converse holds for sequences whose readings are
smooth at the centres; no definition changes.

**The route.** Fix $k\ge k_0$, $k\ne0$, $x$, and let $\psi$ be
`D.chart k x` and $e$ the frame `D.frame k x`.

1. *A connection on a trivial bundle over the model space.* For
   $\Gamma:E\to(E\to_LE\to_LE)$, $A:E\to(E\to_LF\to_LF)$ and $f:E\to F$,
   define $\hat\nabla^0f=f$ and
   $\hat\nabla^{j+1}f(z)(u_0,u)=D(\hat\nabla^jf)(z)(u_0)(u)+A(z)(u_0)(\hat\nabla^jf(z)(u))-\sum_i\hat\nabla^jf(z)(u_1,\dots,\Gamma(z)(u_0)(u_i),\dots,u_j)$.
   By induction, $\hat\nabla^jf(z)-D^jf(z)$ is a sum of terms bilinear in
   a derivative of order less than $j-i$ of $(\Gamma,A)$ and $D^if(z)$,
   $i<j$, each polynomial in the jets of $\Gamma$ and $A$. So if $f$ is
   $C^r$ at $z$ and the $(r-1)$-jets of $\Gamma$ and $A$ at $z$ are at most
   $B$, then $\|\hat\nabla^jf(z)-D^jf(z)\|\le C(r,B)\,$`jetNormAt ℝ (j - 1) f z`
   for $1\le j\le r$, and, the system being triangular with identity
   diagonal, the sum of the $\|\hat\nabla^jf(z)\|$ for $j\le r$ and
   `jetNormAt ℝ r f z` bound each other with constants depending on $r$
   and $B$ only. This is calculus on normed spaces and mentions no
   manifold.
2. *Reading $\nabla^j$ in a chart and a trivialization.* For a partial
   diffeomorphism $\psi$ onto an open subset of $E$ and continuous linear
   equivalences $\Phi_z:V_{\psi^{-1}z}\to F$ on its target, if `covT` and
   `cov` read on the target as $dw+\Gamma(\cdot)(\cdot)w$ and
   $df+A(\cdot)f$ (for vector fields and sections differentiable there,
   carried by $d\psi^{-1}$ and $\Phi$), then for $\sigma$ whose reading $f$
   is $C^j$ near $z$,
   $\Phi_z(\nabla^j\sigma(\psi^{-1}z)(d\psi^{-1}_zu_1,\dots,d\psi^{-1}_zu_j))=\hat\nabla^jf(z)(u)$.
   The induction tests the evaluation rule on the vector fields that are
   constant in the chart, whose covariant derivatives are the $\Gamma$
   terms. This statement is about Tau Ceti's notions alone.
3. *The Levi-Civita connection in the rescaled chart.* On the ball of
   radius `ρ₀ * √k`, $\psi^{-1}$ pulls $g_J$ back to $(2\pi k)^{-1}g_{k,x}$,
   where $g_{k,x}(z)(u,v)=\omega_0(u,J_{k,x}(z)v)$ is the library's
   `D.associatedBilinFormInChart k x` (`ChartTransition.lean`) and
   $J_{k,x}$ the pushed-forward structure, since $\psi$ pulls $\omega_0$
   back to $2\pi k\,\sigma$. The Koszul expression is natural under such
   maps (Tau Ceti's `TauCeti.Manifold.koszulBilinear_mpullback`,
   `LeviCivita/Basic.lean`, or, through a Riemannian structure on the
   ball, `TauCeti.IsLocalRiemannianIsometry.mfderiv_leviCivitaConnection_mpullback`),
   it does not change when the form is multiplied by a constant, and on an
   open subset of the model space it gives $dw+\Gamma_{k,x}(\cdot)w$ with
   $\Gamma_{k,x}$ Tau Ceti's `TauCeti.Manifold.christoffelSecondKind` of
   $g_{k,x}$ (`christoffelMap_opens_eq_christoffelSecondKind`,
   `LeviCivita/Opens.lean`;
   `leviCivitaConnection_model_space_eq_fderiv_add_christoffelSecondKind`,
   `LeviCivita/VectorSpace.lean`). The uniform bounds are already proved:
   `exists_norm_iteratedFDeriv_christoffelSecondKind_associatedBilinFormInChart_le`
   bounds every derivative of order at most $r$ of $\Gamma_{k,x}$ on the
   ball by $Ck^{-1/2}$, with $C$ independent of $k$ and $x$; only
   boundedness is needed here.
4. *The connection on `L k` in the frame.* `powerConnection_chart_symm_apply`
   already reads $D_k$ as $df+iA_0f$ (`connectionReading`), with $A_0$
   linear and independent of $k$ and $x$, and $\Phi_z$ is
   `D.fibreEquiv k x z`. For $\bar\partial s$, $\Phi_z$ sends
   $B:T_{\psi^{-1}z}M\to L_{\psi^{-1}z}$ to `D.fibreEquiv k x z` $\circ
   B\circ d\psi^{-1}_z$, `hom_apply` reads `covT.hom (powerConnection α k)`
   with $A(z)(u)(B)=iA_0(z)(u)\,B-B\circ\Gamma_{k,x}(z)(u)$, and
   `zeroOnePart_powerConnection_chart_symm_apply` says that the reading of
   $\bar\partial s$ is `D.dbarReading k x s`.
5. *The centre.* The derivative of $\psi$ at $x$ is $\sqrt{2\pi k}$ times
   a linear isometry from $g_J$ to the Euclidean norm (the fact behind
   `rpow_mul_norm_oneZeroPart_powerConnection_eq`), and $\Phi_0$ is an
   isometry. With Mathlib's
   `ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv`,
   step 2 at $z=0$ gives
   $(2\pi k)^{-j/2}\|\nabla^js(x)\|=\|\hat\nabla^jf(0)\|$, and the same with
   $(2\pi k)^{-(j+1)/2}$ for $\bar\partial s$. Step 1, with the bounds of
   steps 3 and 4, gives the four statements.

### Manifolds that are not connected

The hypersurface theorem and its connectivity conclusion need a connected
`M`: `Hypersurface.lean` keeps `[ConnectedSpace M]`, and the Lefschetz files keep
`[PreconnectedSpace M]`. Giroux's construction (rows 25h–26 and 28 of
`design/stein-weinstein.md`) uses the estimates of this part up to
`exists_isUniformlyTransverse` on every closed `M`, and those estimates
hold there. This section says how they are stated without connectedness.

**What fails.** Points of two components are at
`Manifold.riemannianEDist` `∞`, so `rescaledDist I k x y`, the `toReal`
of `rescaledEDist I k x y`, is `0` for them. A counting bound on
`{x ∈ S | rescaledDist I k x y ≤ ρ}` then counts every centre of the
other components, a separation `R ≤ rescaledDist I k x x'` fails for two
centres in different components, and `rescaledDist_triangle` is false.

**The route: the extended distance.** Counting, separation and nearness
are stated with `rescaledEDist`. Reducing the milestone of row 28 to the
components is not done: it would need disjoint unions of finite families
of manifolds (Mathlib has the binary `Sum` only), the restriction to a
component of `P`, `α`, `J`, the metric and the charts `D`, and the gluing
of Stein functions and Weinstein domains over the components, which
neither library has. The extended distance needs no new definition. Its
triangle inequality `rescaledEDist_triangle` holds on every manifold; the
counts of `SeparatedNet.lean` are already proved for it
(`exists_forall_card_le_of_le_rescaledEDist`,
`exists_forall_card_filter_rescaledEDist_le`,
`finite_of_le_rescaledEDist`); the maximal separated sets and greedy
colourings that the net uses (`Finset.exists_separated_forall_exists_lt`,
`Finset.exists_coloring_le_of_card_lt_le`) are stated for any linear
order, so for `ℝ≥0∞`; and Tau Ceti's
`TauCeti.Manifold.riemannianEDist_lt_top_of_isPreconnected` makes the
distance finite on a preconnected set, such as the image of a chart ball.

**The conventions.** In the extended forms below:

- a counting bound about `y` is
  `#{x ∈ S | rescaledEDist I k x y ≤ ENNReal.ofReal ρ} ≤ C₀ * (1 + ρ) ^ m`
  for every `ρ ≥ 0`;
- a separation is `ENNReal.ofReal R ≤ rescaledEDist I k x x'`, true for
  points of two components;
- a condition that `x` is near `y` is
  `rescaledEDist I k x y ≤ ENNReal.ofReal a`, or `<`;
- the Gaussian bound of a section at one centre keeps `rescaledDist`, as
  `exists_peakSection_estimates` has it: it holds on every manifold. A
  family summed over centres is also asked to vanish at infinite
  distance: its jet norms at `y` are `0` when
  `rescaledEDist I k x y = ∞`. For peak sections this holds because
  `D.sectionOfReading k x f` vanishes off the image of the chart ball at
  `x`, which is preconnected and contains `x`. Sums over `S` at `y` are
  then bounded by the sums of the Gaussian bounds over the centres at
  finite distance from `y`.

**Names, and the files that stay connected.** A lemma of this part whose
statement has a counting, separation or nearness condition, and that a
file which stays connected uses, gets its extended form as a new lemma
next to it. The new name puts `rescaledEDist` for `rescaledDist`, or, in
a name with no distance in it, ends in `_of_rescaledEDist`. The extended
form has no `[PreconnectedSpace M]` and keeps the old proof, in the new
conditions. The old lemma keeps its name, its other hypotheses and its
conclusion, and becomes a corollary. Where its only conditions are
counting bounds, tails `R ≤ rescaledDist` and separations
`R ≤ rescaledDist I k x x'`, it holds on any `M`, since each of them in
the real distance gives the extended one, the last two by
`ofReal_le_rescaledEDist_of_le`. The sums over `T.erase x`, with a nearness
condition, hold on any `M` too. Where it has another nearness condition, or a
conclusion in the real distance, it holds on a preconnected `M` (gaining
`[PreconnectedSpace M]` where it lacked it), through `rescaledEDist_le_ofReal_iff`,
`ofReal_le_rescaledEDist_iff` and `rescaledEDist_lt_ofReal_iff`. So the
Lefschetz files (`Lefschetz/Perturbation/`, `Lefschetz/Transversality/`)
change nothing. A lemma that no file which stays connected uses directly
changes in place.
`ZeroDistance.lean` does not change, since only Lefschetz files use its
lemmas.

The lemmas, by file:

- `RescaledDist.lean`. An extended counting bound passes to a subset by
  `Finset.card_le_card (Finset.filter_subset_filter _ hT)`, with no lemma
  of its own. The Gaussian sums for an extended
  counting bound, over the centres at finite distance from `y`:

  ```lean
  theorem exists_sum_one_add_rescaledDist_pow_mul_exp_le_of_rescaledEDist (C₀ : ℝ)
      (m N : ℕ) {c : ℝ} (hc : 0 < c) :
      ∃ K : ℝ, ∀ (k : ℕ) (y : M) (S : Finset M),
        (∀ ρ : ℝ, 0 ≤ ρ →
          (#{x ∈ S | rescaledEDist I k x y ≤ ENNReal.ofReal ρ} : ℝ) ≤ C₀ * (1 + ρ) ^ m) →
        ∑ x ∈ S with rescaledEDist I k x y ≠ ∞,
            (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2) ≤ K ∧
        ∀ R : ℝ, 0 ≤ R →
          ∑ x ∈ S with ENNReal.ofReal R ≤ rescaledEDist I k x y ∧ rescaledEDist I k x y ≠ ∞,
            (1 + rescaledDist I k x y) ^ N * Real.exp (-c * rescaledDist I k x y ^ 2) ≤
              K * Real.exp (-(c / 2) * R ^ 2)
  ```

  It is `exists_sum_one_add_rescaledDist_pow_mul_exp_le` for the set
  `{x ∈ S | rescaledEDist I k x y ≠ ∞}`, on which the two distances
  agree (`ofReal_rescaledDist_of_ne_top`), so that the extended count
  gives the real one. `rescaledDist_triangle`,
  `rescaledDist_sub_rescaledDist_le` and the iff lemmas keep
  `[PreconnectedSpace M]`: they are false without it, and no extended form
  uses them.
- `RescaledChart/Distance.lean`. `rescaledEDist_chart_symm_ne_top`: for
  `k₀ ≤ k` and `z ∈ ball 0 (ρ₀ * √k)`,
  `rescaledEDist I k x ((D.chart k x).symm z) ≠ ∞`, since the image of
  the ball is preconnected and contains `x` (`chart_symm_zero`).
  `eventually_disjoint_image_chart_symm_closedBall_of_rescaledEDist`, with
  the hypothesis `ENNReal.ofReal (5 / 2 * r) < rescaledEDist I k x y`, by
  `rescaledEDist_triangle` and
  `eventually_forall_rescaledEDist_symm_le_five_div_four_mul`.
  `eventually_exists_rescaledEDist_lt_of_exists_chart_symm_mem`, with the
  conclusion `rescaledEDist I k a y < ENNReal.ofReal ρ`; the real form
  follows from it on any manifold
  (`rescaledDist_lt_of_rescaledEDist_lt_ofReal`), and keeps its statement
  without `[PreconnectedSpace M]`. `eventually_half_le_rescaledDist_chart_symm`
  does not change: only `Lefschetz/Perturbation/BaseBallBoundary.lean` uses
  it. `eventually_exists_norm_le_symm_eq_of_rescaledEDist_lt` exists
  already.
- `ChartSection.lean`. `jetNorm_sectionOfReading_eq_zero_of_rescaledEDist_eq_top`
  and `dbarJetNorm_sectionOfReading_eq_zero_of_rescaledEDist_eq_top`: with
  the hypotheses of `jetNorm_sectionOfReading_eq_zero` but
  `rescaledEDist I k x y = ∞` in place of `hy`, the jet norms at `y`
  vanish, by `rescaledEDist_chart_symm_ne_top`.
- `SeparatedNet.lean`. `exists_eventually_le_rescaledEDist_of_chart_symm_mem`,
  with the conclusion `ENNReal.ofReal (2 * ρ₁) ≤ rescaledEDist I k a b`,
  by `eventually_exists_norm_le_symm_eq_of_rescaledEDist_lt`.
  `exists_separated_chart_cover_coloring_of_rescaledEDist`: the net of
  separated chart balls, with its separation, counting
  bound and colouring in the extended distance, the colouring by
  `Finset.exists_coloring_le_of_card_lt_le` and the count at radius `R`.
- `CentreSum.lean`. Only `PeakSection.lean` and
  `QuadraticPeakSection.lean` use its lemmas, so they change in place and
  keep their names: `exists_jetNorm_sum_le_and_sum_filter_le_of_forall_jetNorm_le`,
  `exists_jetNorm_sum_le_of_forall_jetNorm_le`,
  `exists_jetNorm_sum_le_of_subset_of_forall_jetNorm_le`,
  `isAsymptoticallyHolomorphic_sum_of_forall_jetNorm_le` and
  `exists_jetNorm_sum_erase_le_of_forall_jetNorm_le` take an extended
  counting bound (the last also an extended separation and nearness, and
  no `[PreconnectedSpace M]`), and, besides the Gaussian bounds `hF` and
  `hFd`, their vanishing at infinite distance:
  `∀ᶠ k in Filter.atTop, ∀ x y w, rescaledEDist I k x y = ∞ →
  D.jetNorm k r (F k x w) y = 0`, and the same for `D.dbarJetNorm` where
  `hFd` is a hypothesis. In the sum bounds the centres at infinite
  distance add nothing (`jetNorm_sum_le` and the vanishing), and the rest
  is bounded by `exists_sum_one_add_rescaledDist_pow_mul_exp_le_of_rescaledEDist`;
  the tail over the other centres of `T` uses `rescaledEDist_triangle` in
  place of `rescaledDist_sub_rescaledDist_le`.
- `PeakSection.lean` and `QuadraticPeakSection.lean`. The vanishing of the
  jet norms of `affinePeakSection` and `quadraticPeakSection`, and of
  their `∂̄`, at infinite distance for `k` large, from the lemmas of
  `ChartSection.lean` and the supports of the peak functions
  (`eventually_tsupport_peakFunction_subset_ball` and its counterparts).
  The extended forms of `exists_jetNorm_sum_affinePeakSection_le`,
  `exists_jetNorm_sum_affinePeakSection_le_of_subset`,
  `exists_jetNorm_sum_erase_affinePeakSection_le`,
  `isAsymptoticallyHolomorphic_sum_affinePeakSection`,
  `exists_jetNorm_sum_quadraticPeakSection_le`,
  `exists_jetNorm_sum_erase_quadraticPeakSection_le` and
  `isAsymptoticallyHolomorphic_sum_quadraticPeakSection`, each with the
  suffix `_of_rescaledEDist`; the real forms, which Lefschetz files use,
  become corollaries. `exists_jetNorm_sum_quadraticPeakSection_le_of_subset`,
  which only `Weinstein/Complement/Transversality/Global.lean` uses,
  changes in place.
- `GlobalTransversality.lean`. `exists_correction_of_separated` changes in
  place: its counting bound and separation become extended, and it drops
  `[PreconnectedSpace M]`. `exists_eventually_forall_le_of_coloring_of_rescaledEDist`
  is the extended form of `exists_eventually_forall_le_of_coloring`, which
  the Lefschetz files use: the same with the counting bounds and
  separations of its hypotheses and conclusion extended, from
  `exists_separated_chart_cover_coloring_of_rescaledEDist`.
  `exists_isUniformlyTransverse` drops `[PreconnectedSpace M]` in place,
  with the same proof through the extended forms, and so does its private
  colouring step `exists_forall_le_transversalityQuantity_of_coloring`,
  whose colouring becomes extended; the statement of the milestone names
  no distance.

The issues are 27–29 of *Issues* below. *Giroux's Lemmas 14 and 15* and
*Giroux's Proposition 13* in `design/stein-weinstein.md` say what changes
in the files of Giroux's chain.

### The class of the line bundle: the prerequisites

Three facts that neither Tau Ceti nor Mathlib had are prerequisites of the
part. Issues 1–4 below planned them, and all are merged:
the de Rham theorem (now Tau Ceti's `TauCeti.bijective_deRhamHom`),
`SymplecticGeometry.exists_hermitianLineBundle_complexEulerClass_eq` and
`SymplecticGeometry.Bundle.deRhamHom_realFirstChernClass_eq_neg`, in the files
listed under *Prerequisites*.

1. **The de Rham theorem in degree two.** `TauCeti.deRhamHom` is injective
   on a compact manifold. Without it, an integral lift of $[\omega]$ says
   nothing about de Rham classes, and the curvature of the connection cannot
   be corrected to $-2\pi\omega$. The route is Lee's Mayer–Vietoris
   induction: Tau Ceti's `TauCeti.mayerVietoris_induction`
   (`Topology/MayerVietoris.lean`), its Mayer–Vietoris sequences in de Rham
   (`Geometry/Manifold/DeRham/MayerVietoris.lean`) and smooth singular
   (`Geometry/Manifold/SmoothSingular/MayerVietoris.lean`) cohomology, the
   Poincaré lemma on convex sets (`Geometry/Manifold/DeRham/Euclidean.lean`)
   and `SmoothSingular/Contractible.lean`, with the five lemma at each step.
   It proves bijectivity in every degree, since the induction needs the
   neighbouring degrees.
2. **Integral classes of degree two are Euler classes.** For a compact
   manifold $M$ and $b\in H^2(M;\mathbb Z)$ there is a smooth Hermitian line
   bundle $L$ with `complexEulerClass L = b`. The merged route goes through
   classifying maps. $M$ is homotopy equivalent to a finite CW complex
   whose cells have dimension at most $\dim M$
   (`SymplecticGeometry.exists_finite_cwComplex_homotopyEquiv_of_isManifold`,
   from a Morse function). On such a complex with $2N\ge\dim M$, a map to
   `ℙ ℂ (Fin (N + 1) → ℂ)` pulling the hyperplane class $h$ back to a given
   class is built skeleton by skeleton
   (`Projectivization.exists_continuousMap_projectivization_pullback_eq`,
   in `ProjectiveSpaceClassifying.lean`): cell by cell on the 2-skeleton,
   then over the higher cells, whose attaching maps become null-homotopic
   by the low homotopy groups of $\mathbb CP^N$ that Tau Ceti computes from
   the Hopf fibration. Through the homotopy equivalence this gives a
   continuous $f:M\to\mathbb CP^N$ with $f^*h=b$
   (`Projectivization.exists_continuousMap_projectivization_pullback_eq_of_isManifold`).
   Tau Ceti's Whitney approximation `ContinuousMap.exists_contMDiff_homotopic`
   replaces $f$ by a homotopic smooth map, and $L$ is the pull-back of Tau
   Ceti's `twistCore 1`, whose Euler class is $h$ by the library's
   `Projectivization.complexEulerClass_twistCore_one`, with
   `TauCeti.complexEulerClass_pullback` and homotopy invariance.
3. **Chern–Weil in degree two.** For this $L$, with unitary frame bundle
   $P$, `deRhamHom (realFirstChernClass P)` is **minus** the real image of
   `complexEulerClass L`. Two merged theorems fix the sign. On a closed
   surface with orientation `o`, `chernNumber_eq_integral_curvature` makes
   the Chern number for `o.toHomologicalOrientation` equal to
   $-(2\pi)^{-1}\int_oF_\alpha$, and
   `integralTopForm_eq_closedFormHomologyPeriod` pairs $\int_o$ with the
   fundamental class of `(-o).toHomologicalOrientation` (the sign $s=-1$
   of `design/pseudoholomorphic-energy.md`). So, for one and the same
   homological orientation, `deRhamHom (realFirstChernClass P)` pairs with
   the fundamental class to minus the Chern number. Both sides are natural
   under the smooth map $f$: the Euler class by
   `TauCeti.complexEulerClass_pullback`, the real class by
   `realFirstChernClass_map` (below) and `TauCeti.deRhamHom_map`. So it
   suffices to prove it for `twistCore 1` on $\mathbb CP^N$. There
   restriction to a line $\mathbb CP^1$ is injective on $H^2(-;\mathbb R)$,
   and on $\mathbb CP^1$ the two theorems above give it.

   `realFirstChernClass_map`, with `IsCircleConnectionForm.mpullback` and
   `IsCircleConnectionForm.curvature_mpullback` that it rests on, is merged
   in `FiberBundle/Principal/RealChernClass.lean`, with the statements that
   `design/compatible-symplectic-forms.md` (part 49) gives them. Part 49
   uses them, and neither part waits for the other.

`LineBundle.lean` then builds the bundle and corrects the curvature. Take
$L$ from 2 with $b=-a$, and any connection form
(`SymplecticGeometry.exists_isCircleConnectionForm`). By 3 its real class
maps to the image of $a$, which is `deRhamHom` of $[\omega]$, so by 1 the
real class is $[\omega]$. So the
difference of the curvature from $-2\pi\omega$ is exact
(`isCircleConnectionCurvature_iff`). Adding the
pull-back of a primitive (`IsCircleConnectionForm.add_mpullback`,
`curvature_add_mpullback`) makes the curvature exactly $-2\pi\omega$.

So the bundle of the page, with curvature $-2\pi i\omega$ and real Chern
class $[\omega]$, has `complexEulerClass L = -a`: under the merged signs,
Tau Ceti's Euler class of a Hermitian line bundle is minus the image of its
Chern–Weil class. The curvature stays as on the page, since the peak
sections need $L$ positive for $J$, which is a condition on the curvature.
The sign is carried to the class of the zero sets in `ZeroSet.lean` and
`Hypersurface.lean` below.

Of *Minimal coupling* (#2265, closed) this part uses only the merged
`RealChernClass.lean`, `CircleConnection.lean` and `Connection/Circle.lean`.

### Auroux's avoidance estimate, split

The local transversality milestone follows Auroux's Proposition 3
[Auroux2002], from the avoidance estimate of Proposition 2 [Auroux2000]. For
a $C^1$ map $G:B^+\subset\mathbb C^n\to\mathbb C^{n+1}$ with $|G|\le1$ and
$|\bar\partial G|\le\epsilon$ on $B^+$ (sup norms only), it gives a $w$ with
$|w|\le\delta$ at distance at least $c\,\delta(\log(1/\delta))^{-p_0}$ from
$G(B)$. Sup norms are enough, since the proof compares $G(B)$ only with the
image of a polynomial map that is uniformly close to $G$. Each step below
takes what the one before gives. The proof has four independent steps and
one assembly, each an issue (issues 14–18), except the tube volumes, which
take issues 17a–17f and 17:

- **Holomorphic approximation.** On a closed polydisc of radius $\rho$, a
  $C^1$ function $f$ with $|\bar\partial f|\le\epsilon$ is within
  $C_n\rho\,\epsilon$ in sup norm, on the polydisc of radius $\rho/2$, of
  its polydisc Cauchy integral $h$, which is holomorphic (Tau Ceti's
  `Analysis/Complex/CauchyIntegralPolydisc.lean`). The route applies the
  one-variable Cauchy–Pompeiu formula one coordinate at a time. With $C_j$
  the boundary Cauchy integral in $z_j$ and $T_j$ the Cauchy transform in
  $z_j$ (`Analysis/Complex/Pompeiu/Basic.lean`), and since $C_i$ commutes
  with $\partial/\partial\bar z_j$ for $i\ne j$,
  $f=C_n\cdots C_1f+\sum_jT_j\,C_{j-1}\cdots C_1\,\partial f/\partial\bar z_j$.
  Only first derivatives of $f$ enter, $T_j$ is bounded by $2\rho$ times
  the sup norm, and $C_i$ by $2$ on the half-radius. This avoids the
  several-variable $\bar\partial$-equation.
- **Polynomial truncation.** A holomorphic function bounded by $M$ on a
  polydisc of radius $\rho$ differs on the polydisc of radius $\rho/2$ from
  its Taylor polynomial of degree less than $d$ by at most $(1+d)M2^{-d}$,
  in sup norm. This is Tau Ceti's
  `HasFPowerSeriesOnBall.norm_sub_partialSum_le` on the sup-norm ball of
  `Fin n → ℂ`; the issue adds the power series of $h$ on the polydisc, if
  neither library has it, and writes the partial sum as a polynomial map
  of degree less than $d$.
- **Algebraic dependence.** The image of a polynomial map
  $\mathbb C^n\to\mathbb C^{n+1}$ of degree at most $d$ lies in the zero set
  of a nonzero polynomial of degree at most $C_nd^{\,n}$. This is a
  dimension count. For $D$ of that size, the polynomials of degree $\le D$
  in $n+1$ variables outnumber those of degree $\le Dd$ in $n$ variables,
  so the linear map $Q\mapsto Q\circ P$ has a nonzero kernel. It uses Mathlib's
  `MvPolynomial.restrictTotalDegree` and Tau Ceti's `finrank_restrictTotalDegree`.
- **Tube volumes.** In the unit ball of $\mathbb C^{m}$, the
  $t$-neighbourhood of the zero set of a nonzero polynomial of degree at
  most $D$ has volume at most $C_mD^4t^2$ for every $t>0$. Any fixed
  exponents would do, since $D$ grows only as a power of
  $\log(1/\delta)$. The form that issue 17 states, $C_mD^{2m}t$ for
  $0<t\le1$, follows: the volume is also at most that of the ball, and
  $\min(A,Bx^2)\le\sqrt{AB}\,x$ for $x=D^2t$. The next section gives the
  route. The bound that uses only the Lipschitz constant of the map is too weak. It
  gives $\epsilon$ of order $\delta^{n+1}$, and the iteration over colours
  needs $\epsilon$ nearly linear in $\delta$.
- **Assembly.** These give the avoidance estimate. $B$ is covered by
  finitely many polydiscs of a radius depending on $n$ whose doubles lie
  in $B^+$. On each, $G$ is within $C(\epsilon+(1+d)2^{-d})$ of a
  polynomial map of degree less than $d$, and the product of the
  polynomials from the algebraic dependence step vanishes on all their
  images. For $d$ of order $\log(1/\delta)$ the error is below the
  distance sought. The volume of the $\delta$-ball of parameters exceeds
  the volume of the thin neighbourhood of the zero set, after rescaling by
  $\delta$.

### The tube-volume bound, by averages over complex lines

The routes through the area of the zero set need Hausdorff measure of
analytic sets and the monotonicity of Lelong numbers. The real route after
Wongkew needs a Milnor–Thom bound on the components of a real algebraic
set. Neither library has any of these. The route here uses only
polynomials in one complex variable on circles, Lebesgue measure and
Fubini's theorem. As in Crofton's formula it counts zeros on complex
lines. But it compares two centres through averages of $\log|P|$ over
balls, and never through the area of the zero set.

Throughout, $E$ is `EuclideanSpace ℂ (Fin m)` with `volume`, `P :
MvPolynomial (Fin m) ℂ` is nonzero with `P.totalDegree ≤ D`, and
$Z=\{z\mid$ `MvPolynomial.eval z.ofLp P = 0` $\}$. For $D=0$ the set $Z$ is
empty, so let $D\ge1$. Write $u=\log|P|$ (Mathlib's `Real.log`, which is
$0$ at $0$; $Z$ is null, so the averages below do not see this),
$V(c,r)$ for the average of $u$ over `Metric.ball c r`, and $S(c,r)$ for
the logarithm of the maximum of $|P|$ on `Metric.closedBall c r`. For
$c,v\in E$ let $p_{c,v}(s)=P(c+sv)$, a polynomial in one complex variable.
Its coefficient of degree `P.totalDegree` is $P_{\rm top}(v)$, where
$P_{\rm top}$ is `MvPolynomial.homogeneousComponent P.totalDegree P`, which
is nonzero. The zero set of $P_{\rm top}$ is null, by Tau Ceti's
`MvPolynomial.volume_setOfPred_eval_eq_zero` on `Fin m → ℂ`, carried to
$E$ by the linear equivalence `WithLp.ofLp`, under which the two Haar
measures agree up to a constant. Off it, $p_{c,v}$ is nonzero of degree at
most $D$ for every $c$. Let $h(c,\rho)$ be the proportion of the $v$ in
`Metric.ball 0 1` for which $p_{c,v}$ has a root of norm less than
$\rho$, that is, for which the line through $c$ in the direction $v$
meets $Z$ within $\rho\|v\|\le\rho$ of $c$.

1. **One variable.** For a nonzero $p\in\mathbb C[s]$ and $r>0$, the
   circle average of $\log|p|$ at radius $r$ is
   $\log|\mathrm{lc}(p)|+\sum_a\log\max(r,|a|)$, the sum over the roots
   with multiplicity. This is Mathlib's
   `Polynomial.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots`
   for $p(rs)$. For $r_1\le r_2$ a root $a$ adds to the difference of the
   averages at $r_2$ and $r_1$ a number between $0$ and
   $\log(r_2/r_1)$: $0$ if $|a|\ge r_2$, and $\log(r_2/r_1)$ if $a=0$. So
   the difference lies between $\mathrm{ord}_0(p)\log(r_2/r_1)$ and
   $\deg p\cdot\log(r_2/r_1)$, and is $0$ if no root has norm less than
   $r_2$. If $p(0)\ne0$, the average is at least $\log|p(0)|$. Since
   $|s-a|\le(\lambda+1)\max(r,|a|)$ for $|s|\le\lambda r$, and the maximum
   of $\log|p|$ on the circle of radius $r$ is at least the average, the
   maximum of $|p|$ on the disc of radius $\lambda r$ is at most
   $(\lambda+1)^{\deg p}$ times its maximum on the circle of radius $r$.
2. **Balls as families of circles.** For a measurable $g\ge0$ on $E$, the
   integral of $g$ over `ball c ρ` is $\rho^{2m}$ times the integral over
   $v\in$ `ball 0 1` of the circle average of $s\mapsto g(c+sv)$ at radius
   $\rho$. Multiplication by $e^{i\theta}$ is a linear isometry of $E$, so
   it preserves `volume` (`LinearIsometryEquiv.measurePreserving`) and
   `ball 0 1`. Average over $\theta$ and exchange the integrals by Tonelli.
   The statement is about lower Lebesgue integrals, so it needs no
   integrability.
3. **Averages of $\log|P|$.** Step 2 for $g=S-u$, with step 1 for each
   $p_{c,v}$, gives:
   - (a) if $P(c)\ne0$, then $V(c,r)\ge u(c)$ for every $r>0$;
   - (b) $S(y,R)-V(y,R)\le4^mD\log4$ for every $y$ and $R>0$. Let $|P|$
     reach its maximum on `closedBall y R` at $z_0$. The ball
     `ball z₀ (2 * R)` contains `ball y R` and lies in `ball y (3 * R)`,
     on which $u\le S(y,3R)$ almost everywhere. By (a) at $z_0$, the
     average of $S(y,3R)-u$ over `ball z₀ (2 * R)` is at most
     $S(y,3R)-S(y,R)$, which step 1 on the complex lines through $y$
     bounds by $D\log4$. Comparing the integrals of the nonnegative
     $S(y,3R)-u$ over `ball y R` and `ball z₀ (2 * R)` gives the bound.
     In particular $u$ is integrable on every ball;
   - (c) $0\le V(c,r_2)-V(c,r_1)\le D\log(r_2/r_1)\,h(c,r_2)$ for
     $0<r_1\le r_2$;
   - (d) if $P(y)=0$, then $V(y,r_2)-V(y,r_1)\ge\log(r_2/r_1)$ for
     $0<r_1\le r_2$, since every line through $y$ meets $Z$ at $y$.
4. **Change of centre.** There is a $K\ge2$, depending on $m$ only, such
   that for $\|c-y\|<a$ with $P(y)=0$, $\rho_1=KDa$ and $\rho_2=4\rho_1$:
   $V(c,\rho_2)-V(c,\rho_1)\ge\frac12\log4$, and so, by 3(c),
   $h(c,\rho_2)\ge1/(2D)$. Let $w=S(y,\rho_2+a)-u$, which is nonnegative
   almost everywhere on `ball y (ρ₂ + a)`, and let $W=S(y,\rho_2+a)-V$ be
   its averages. Since `ball y (ρ₁ - a)` lies in `ball c ρ₁` and
   `ball c ρ₂` in `ball y (ρ₂ + a)`,
   $W(c,\rho_1)\ge\alpha\,W(y,\rho_1-a)$ and
   $W(c,\rho_2)\le\beta\,W(y,\rho_2+a)$, with
   $\alpha=(1-1/(KD))^{2m}$ and $\beta=(1+1/(4KD))^{2m}$. By 3(d) and
   3(b),
   $V(c,\rho_2)-V(c,\rho_1)=W(c,\rho_1)-W(c,\rho_2)\ge\alpha\log4-(\beta-\alpha)\,4^mD\log4$.
   As $\beta-\alpha\le C_m/(KD)$, the factor $D$ cancels, and a large $K$
   gives $\frac12\log4$. Step 3(b), that the average of $\log|P|$ over a
   ball stays within $O(D)$ of its maximum, is what replaces the
   monotonicity of Lelong numbers here: it bounds what is lost when the
   centre moves from $y$ to $c$.
5. **Slices.** Let $v\ne0$, and let a closed $A\subseteq E$ meet each complex line
   $c+\mathbb Cv$ in at most $N$ points. Then the set of $c\in$ `ball 0 1`
   with $c+sv\in A$ for some $\|s\|<\rho$ has volume at most
   $C_mN\rho^2\|v\|^2$. Tonelli's theorem along $E=K^\perp\oplus K$, for
   the complex line $K=\mathbb Cv$, integrates over the lines, on
   each of which the set lies in $N$ discs of radius $\rho\|v\|$. For
   $A=Z$ and $P_{\rm top}(v)\ne0$, $N=D$.
6. **Assembly.** For $c$ in the $t$-thickening of $Z$, step 4 with $a=t$
   gives $h(c,4KDt)\ge1/(2D)$. Integrate over $c\in$ `ball 0 1` and
   exchange with the integral over $v$ (Tonelli; the set of pairs $(c,v)$
   is the projection of a $\sigma$-compact set, so it is measurable).
   Step 5 for almost every $v$ bounds the volume of the part of the
   thickening in `ball 0 1` by $2D\cdot C_mD(4KDt)^2=C_m'D^4t^2$.

So the exponents are $a=4$ and $b=2$, and issue 17 keeps the statement
of #3515. The steps are issues 17a–17f and 17 below. The design knows of
no published source that gives this proof as a whole. Step 1 is Jensen's
formula for polynomials, step 3(b) is a form of the Bernstein–Walsh
inequality, and the counting of zeros on lines through a point is the one
behind Lelong numbers and Crofton's formula.

### The zero set file waits for *Poincaré duals*

`ZeroSet.lean` is two issues. The first proves that the section is
transverse and that its zero set is a symplectic submanifold. It waits for
no other part. The second proves the class of the zero set, and with it the
milestone. It waits for the issue that `design/poincare-duals.md` assigns to
`Geometry/Manifold/VectorBundle/ZeroSet/DualClass.lean`, and for the one
it assigns to `Geometry/Manifold/Orientation/DualClass.lean`. These are
#3396, closed with the file merged, and #3391, still open; #3505 is blocked
by both.

### Connectivity by Tau Ceti's Morse–Bott theory

`Connectivity.lean` follows the page's Morse argument and does not go
through Giroux's Weinstein complement, as `DESIGN.md` says. Near $Z_k$,
$|s_k|^2$ is Morse–Bott with $Z_k$ a critical submanifold of index $0$. Away
from $Z_k$ the critical points have index at least $n$, after a small
perturbation that makes them nondegenerate. Tau Ceti has the tools for
both:

- the Morse–Bott normal form and the attachment across a critical level
  (`Geometry/Manifold/Morse/Bott/Tubular.lean`, `RelCWComplex.lean`, with
  `TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.exists_relCWComplex_sublevel_deformation`);
- the relative CW models of regular bands with one cell per critical point
  (`TauCeti.IsMorse.exists_relCWComplex_homotopyEquiv_sublevel`,
  `Geometry/Manifold/Morse/CWModel.lean`);
- generic Morse perturbations (`Geometry/Manifold/Morse/Generic/`);
- the connectivity of the inclusion of a relative CW complex without
  low cells (`TauCeti.isNConnected_inclusion_skeletonLT`,
  `AlgebraicTopology/Homotopy/Relative/Skeleton.lean`), stated with Tau
  Ceti's `ContinuousMap.IsNConnected`.

### Nonempty zero sets without cup products

The hypersurface theorem needs $Z_k\ne\emptyset$. The page argues through
the pairing of $a$ with $[\omega]^{n-1}$, which needs the compatibility of
`deRhamHom` with cup products. The library argues instead that a nowhere
zero section $s$ of `L k` gives the global unitary frame $s/|s|$ of `L k`.
In that frame $D_k$ is $d+i\beta$ for a real one-form $\beta$, and the
curvature of $D_k$ gives $d\beta=-2\pi k\,\omega$. So $\omega$ is exact, and
so is $\omega^n$.
Its integral over the closed manifold $M$ then vanishes (Tau Ceti's Stokes
theorem), against `TauCeti.SmoothTwoForm.IsSymplectic` and the positivity of
the Liouville volume.

## Files

New files of the part, in `Geometry/Symplectic/AsymptoticallyHolomorphic/`,
and the prerequisites, placed by topic.

### Prerequisites

- The de Rham theorem is Tau Ceti's `TauCeti.bijective_deRhamHom`
  (`Geometry/Manifold/SmoothSingular/DeRham/Equiv.lean`). Tau Ceti's
  `deRhamHom` already takes values in singular cohomology, through its
  smoothing isomorphism `TauCeti.smoothSingularCohomologyIso`
  (`SmoothSingular/Smoothing.lean`), so the file needs no comparison.
- `AlgebraicTopology/Cohomology/ProjectiveSpaceClassifying.lean`: for a
  finite CW complex $X$ of dimension at most $2N$, every class of
  $H^2(X;\mathbb Z)$ is $f^*h$ for some $f:X\to\mathbb CP^N$
  (`exists_continuousMap_projectivization_pullback_eq`), from Tau Ceti's
  homotopy groups of $\mathbb CP^N$.
- `Geometry/Manifold/VectorBundle/Hermitian/Realization.lean`: on a compact
  manifold every integral class of degree two is the Euler class of a smooth
  Hermitian line bundle pulled back from `twistCore 1` along a smooth map
  (`exists_hermitianLineBundle_complexEulerClass_eq`).
- `Geometry/Manifold/VectorBundle/Hermitian/ChernWeil.lean`: for line
  bundles pulled back from `twistCore 1` along smooth maps,
  `deRhamHom (realFirstChernClass IB P)` is minus the real image of the
  Euler class (`deRhamHom_realFirstChernClass_eq_neg`). The same issue added
  `IsCircleConnectionForm.mpullback`, `IsCircleConnectionForm.curvature_mpullback`
  and `realFirstChernClass_map` to `FiberBundle/Principal/RealChernClass.lean`,
  as `design/compatible-symplectic-forms.md` states them.
- `LinearAlgebra/Complex/DominantLinearPart/`: for a real-linear
  $F=A+B:V\to\mathbb C$ on a Hermitian space $(V,\omega,J)$, with $A$
  complex linear, $B$ antilinear and $\|B\|<\|A\|$, $F$ is surjective, its
  kernel is a symplectic subspace, and the orientation of the kernel that
  $F$ induces (as for transverse zero sets) agrees with the symplectic one.
  Main results:
  `surjective_of_norm_lt` (`AlmostComplex.lean`), `isSymplectic_ker_of_norm_lt`,
  `orientation_ker_eq_of_norm_lt` (`Symplectic.lean`).
- `Combinatorics/SimpleGraph/GreedyColoring.lean`: a locally finite graph
  of maximal degree at most $\Delta$ is $(\Delta+1)$-colourable
  (`SimpleGraph.colorable_of_forall_degree_le`), from Tau Ceti's
  `SimpleGraph.colorable_succ_of_forall_exists_card_le`.
- `Topology/MetricSpace/SeparatedSum.lean`: for a $1$-separated set $S$ in
  a space with the doubling bound $\#(S\cap B(y,r))\le C(1+r)^{2n}$, sums
  $\sum_{x\in S}P(d(x,y))e^{-c\,d(x,y)^2}$ are bounded uniformly in $y$,
  and by $C'e^{-c'R^2}$ over $d(x,y)\ge R$. The proof sums over distance
  shells and uses Tau Ceti's `one_add_pow_mul_exp_neg_mul_sq_le`.
- `Analysis/Complex/Polydisc/HolomorphicApproximation.lean`,
  `Analysis/Complex/Polydisc/TaylorTruncation.lean`,
  `RingTheory/MvPolynomial/ImageHypersurface.lean`,
  `MeasureTheory/Measure/AlgebraicTube.lean` and
  `Analysis/Complex/Avoidance.lean`: the five steps of the avoidance
  estimate above, with main results `exists_differentiableOn_dist_le`,
  `norm_sub_taylorPolynomial_le`, `exists_mvPolynomial_ne_zero_aeval_eq_zero`,
  `volume_thickening_zeroLocus_le` and `exists_infDist_image_ge`.
- The steps of the tube-volume bound, by topic:
  `Analysis/Polynomial/CircleAverageLog.lean` (step 1, in the namespace
  `Polynomial`: `circleAverage_log_norm_eval`, the formula;
  `circleAverage_log_norm_eval_sub_le` and
  `circleAverage_log_norm_eval_sub_eq_zero`, the bounds on the difference
  of two radii; `rootMultiplicity_mul_log_le_circleAverage_sub`; and
  `exists_norm_eval_le_add_one_pow_mul`, the growth from radius $r$ to
  $\lambda r$),
  `MeasureTheory/Integral/BallCircleAverage.lean` (step 2,
  `MeasureTheory.setLIntegral_ball_eq_mul_setLIntegral_setLAverage_circleMap`),
  `Analysis/Complex/MvPolynomial/LogAverage.lean` (step 3, in the namespace
  `MvPolynomial`: `ae_eval_ne_zero`,
  `log_norm_eval_le_setAverage_ball`,
  `log_sup_sub_setAverage_log_norm_eval_le`,
  `integrableOn_log_norm_eval_ball`,
  `setAverage_log_norm_eval_sub_le` and
  `log_div_le_setAverage_log_norm_eval_sub`),
  `MeasureTheory/Measure/Lebesgue/LineSlice.lean` (step 5,
  `volume_setOfPred_exists_add_smul_mem_le`), and in `AlgebraicTube.lean`, before
  `volume_thickening_zeroLocus_le`, step 4
  (`MvPolynomial.setAverage_log_norm_eval_sub_ge_of_dist_lt` and
  `MvPolynomial.volume_ball_le_mul_volume_setOfPred_exists_root`) and the bound
  `MvPolynomial.volume_thickening_zeroLocus_le_pow_four_mul_sq`
  ($C_mD^4t^2$), from which `volume_thickening_zeroLocus_le` follows.
- `Analysis/Calculus/IteratedFDeriv/Connection.lean`: step 1 of *Jets and
  iterated covariant derivatives*, in the namespace `SymplecticGeometry`:
  `iteratedConnectionFDeriv Γ A j f`, the iterated derivative of
  $f:E\to F$ for the Christoffel field $\Gamma$ on $E$ and the connection
  field $A$ on the trivial bundle $F$, with `iteratedConnectionFDeriv_zero`
  and `iteratedConnectionFDeriv_succ_apply`;
  `norm_iteratedConnectionFDeriv_sub_iteratedFDeriv_le`, the bound of the
  difference by lower jets; and the two-sided comparison with `jetNormAt`,
  `exists_sum_norm_iteratedConnectionFDeriv_le_jetNormAt` and
  `exists_jetNormAt_le_sum_norm_iteratedConnectionFDeriv`, with constants
  that depend only on the order and a bound for the jets of $\Gamma$ and $A$.
- `Geometry/Manifold/VectorBundle/CovariantDerivative/IteratedChart.lean`:
  step 2, `CovariantDerivative.iteratedCovariantDerivative_chart_symm_apply`:
  where `covT` and `cov` read as $dw+\Gamma w$ and $df+Af$ in a partial
  diffeomorphism and a trivialization, Tau Ceti's
  `iteratedCovariantDerivative` reads as `iteratedConnectionFDeriv Γ A`.

### Files of the part

- `LineBundle.lean`: `exists_prequantumLineBundle`: for compact $M$ and an
  integral lift $a$ of $[\omega]$, there is a Hermitian line bundle $L$ with
  `complexEulerClass L = -a` and a connection form $\alpha$ on its unitary
  frame bundle with `hα.curvature = -(2 * π) • ω`
  (`g.IsConnectionCurvature hI (-(2 * π) • ω)`, for any closed $\omega$);
  the sign of the Euler class is that of prerequisite 3.
- `Geometry/Manifold/VectorBundle/Associated/Circle/Power.lean`: the smooth
  structure of `L k`; `powerOneEquiv : L 1 ≃ L`;
  `complexEulerClass_power` (`k •` the class of `L`, so $-k\,a$ for the bundle of
  `LineBundle.lean`). `L k` itself, the associated bundle `PowerBundle P k` for $g\cdot z=g^kz$,
  with its Hermitian metric and its frames, is in
  `Topology/VectorBundle/Associated/Circle/Power.lean`, and its Euler class, as Tau Ceti's
  `characterFirstChernClass` of `z ↦ zᵏ`, is `k •` that of `L 1` over any base
  (`complexEulerClass_eq_zsmul`, in `Topology/VectorBundle/Associated/Circle/EulerClass.lean`).
- `Power/Connection.lean`: the connection $D_k$ on `L k` as a Mathlib
  `CovariantDerivative`. It is complex linear and metric, has the local
  formula $d+ik\,\sigma^*\alpha$ in a unitary frame
  (`powerConnection_apply_frame`) and curvature $ik\,F_\alpha$. For a section
  $s$, $\partial s(x)$ and $\bar\partial s(x)$ are `J.oneZeroPart (D s x)` and
  Tau Ceti's `J.zeroOnePart (D s x)`, with `oneZeroPart_add_zeroOnePart`;
  `oneZeroPart` and that lemma are in
  `Geometry/Manifold/VectorBundle/CauchyRiemann/OneZeroPart.lean`.
- `ZeroSet.lean`: for any covariant derivative $D$ on a bundle of normed
  complex lines: `isTransverse_of_norm_dbar_lt`, for any metric on
  $TM$ (surjective
  `TauCeti.sectionLinearization` at the zeros, so the zero set is a
  submanifold by Tau Ceti's `exists_isManifold_sectionZero_of_contMDiff`),
  and, over a manifold with compatible $J$,
  `isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt`; for any
  Hermitian line bundle with a complex-linear metric connection $D$ on a
  closed manifold with compatible $J$, the milestone `dualClass_zeroSet_eq_complexEulerClass_of_norm_dbar_lt`:
  with the symplectic orientations of $M$ and of the zero set $Z$, $Z$ has
  dual class `complexEulerClass L`, so that, for the fundamental classes of
  `toHomologicalOrientation` of these orientations, which *Poincaré duals
  of submanifolds* pairs with dual classes, $i_*[Z]$ is
  `complexEulerClass L` capped with $[M]$: this is $\mathrm{PD}(c_1(L))$ with
  $c_1$ read as Tau Ceti's Euler class. The milestone states this with the
  two results before it.
  At a zero, $Ds$ is the intrinsic linearization for every $D$, so the
  statement holds for every $D$.
- `RescaledChart/`: the rescaled unitary charts. `CenteredDarbouxCharts`
  (`RescaledChart/Basic.lean`) are charts centred at every point with
  derivative at the centre complex
  linear for $J$, with uniform $C^r$ bounds. They come from finitely many
  `IsSymplectic.exists_darbouxChart_source_subset_of_finrank_eq`
  charts, composed with translations and unitary symplectic linear maps,
  by compactness. `RescaledUnitaryCharts k₀ ρ₀` (`RescaledChart/Unitary.lean`)
  adds the rescaling and the
  frames in which the connection form is the model, with `jStruct_sub_le`, `iteratedFDeriv_jStruct_le` and
  `connectionForm_eq_model`. The existence theorem is
  `exists_rescaledUnitaryCharts`, and
  `rescaledEDist_symm_mem_Icc` (`RescaledChart/Distance.lean`) compares $d_k$ with
  chart distances.
- `Basic.lean`: `IsAsymptoticallyHolomorphic`,
  `IsUniformlyTransverse`, closure under sums and under products with
  sequences of bounded functions; `jetNorm` is in `Reading.lean`, and
  `jetNorm_le_of_chart_change` (a
  polynomial in $d_k(x,y)$ bounds the change between the charts at $x$ and
  $y$) is in `ChartChange.lean`.
- `PeakSection.lean`: `peakSection k x` and `peakSection_mul k x j`, the
  cut-off Gaussians $\chi(|z|/k^{1/6})e^{-|z|^2/4}$ and $z_j$ times them in
  the chart at $x$, extended by zero. The milestone
  `exists_peakSection_estimates` gives the lower bound near $x$, and the
  Gaussian bounds: `jetNorm` of the sections at $y$ is at most
  $P_r(d_k(x,y))e^{-c\,d_k(x,y)^2}$, and that of $\bar\partial$ of them at
  most $k^{-1/2}$ times it, uniformly in $k$, $x$ and $y$.
- `LocalTransversality.lean`: the milestone
  `exists_norm_le_max_ge_of_dbar_le`, with $B^+$ of radius $11/10$, $B$ the
  unit ball, $\epsilon=\delta(\log(1/\delta))^{-p}$ and
  $f_w=f-w_0-\sum_jw_jz_j$, as on the page. It is derived from
  `exists_norm_le_lt_infDist_image_of_norm_le` for the map
  $G=(f-\sum_jz_j\partial_jf,\partial_1f,\dots,\partial_nf)$. The $C^1$
  bound on $f$ bounds $|G|$ on $B^+$. Since $\bar\partial$ of
  $\partial_jf$ is $\partial_j$ of $\bar\partial f$ in these flat
  coordinates, $|\bar\partial G|$ is at most a constant times
  $\|\bar\partial f\|_{C^1}$, which the page's bound on
  $\|\bar\partial f\|_{C^2}$ controls. The avoidance step applies with a
  constant depending on $A$ and $n$.
- `GlobalTransversality.lean`: the local correction on one ball, by division
  by `peakSection` (`exists_local_correction`), and the iteration over
  colours (`exists_isUniformlyTransverse`, the milestone). The logarithms
  $u_j=\log(1/b_j)$ of the lower bounds obey a recurrence
  $u_j\le u_{j-1}+C_3+p\log(u_{j-1}+\log A)$. Such real sequences grow at
  most like $(j+1)\log(j+2)$ (`Real.le_mul_mul_log_of_le_add_log`, in the
  general file `Analysis/SpecialFunctions/Log/Recurrence.lean`).
- `Connectivity.lean`: `IsUniformlyTransverse.le_norm_of_mem_criticalPoints`
  (at critical points of $\log|s_k|^2$, $|s_k|\ge\eta$ for large $k$),
  `IsUniformlyTransverse.isComplexNegativeAt_log_norm_sq`,
  `IsUniformlyTransverse.finrank_div_two_le_manifoldMorseIndex`, and the milestone
  `IsUniformlyTransverse.exists_relCWComplex_homotopyEquiv_zeroSet`: for large
  $k$, $M$ has the homotopy type of a CW complex relative to $Z_k$ whose
  cells all have dimension $n$ or more. In the form of Tau Ceti's
  `IsMorse.exists_relCWComplex_homotopyEquiv_sublevel`, there are a
  Hausdorff space `X`, a closed embedding `j : C(Z_k, X)`, a
  `RelCWComplex (univ : Set X) (range j)` with no cell of dimension less
  than $n$, and `h : X ≃ₕ M` with `h (j z) = z`. It is assembled from the
  Morse–Bott attachment near $Z_k$ and the Morse CW models away from it.
  Its corollary `IsUniformlyTransverse.isNConnected_zeroSet_inclusion` (for
  nonempty $Z_k$, $Z_k\hookrightarrow M$ is
  $(n-1)$-connected) follows through `TauCeti.isNConnected_inclusion_skeletonLT`
  and the homotopy equivalence.
- `Hypersurface.lean`: the milestone `exists_symplecticHypersurface`: for
  closed connected $M$ of dimension $2n$ with $n\ge2$ and a fixed integral
  lift $a$, for large $k$ there are a closed connected manifold $Z$ and a
  symplectic embedding $i:Z\to M$ of codimension two
  (`ω.IsSymplecticSubmanifoldEmbedding i`) and an inclusion that is
  $(n-1)$-connected (`ContinuousMap.IsNConnected _ (n - 1)`), such that,
  with the symplectic orientations of $Z$ and $M$ and the fundamental
  classes of their `toHomologicalOrientation`, $i_*[Z]$ is
  $(-k\,a)\frown[M]$. This is the page's $[Z]=\mathrm{PD}(k\,a)$ under the
  library's signs: $Z$ is the zero set of a section of `L k`, whose Euler
  class is $-k\,a$ while its Chern–Weil class is $k[\omega]$ (prerequisite
  3). The lift is fixed before $k$, as the page's notes say. The file also
  has `zeroSet_nonempty` by the argument above.
- `CovariantJet/`: the comparison of *Jets and iterated covariant
  derivatives*. `CovariantJet/Christoffel.lean` (step 3):
  `RescaledUnitaryCharts.leviCivitaConnection_chart_symm_apply`, the
  Levi-Civita connection of $g_J$ read in `D.chart k x` as
  $dw+\Gamma_{k,x}(\cdot)w$, with $\Gamma_{k,x}$ the
  `christoffelSecondKind` of `D.associatedBilinFormInChart k x`.
  `CovariantJet/Basic.lean` (steps 4 and 5 for $s$):
  `rpow_mul_norm_iteratedCovariantDerivative_eq`, the rescaled norm of
  $\nabla^js(x)$ as the norm at $0$ of `iteratedConnectionFDeriv` of the
  reading, and the comparisons
  `exists_sum_rpow_mul_norm_iteratedCovariantDerivative_le_jetNorm` and
  `exists_jetNorm_le_sum_rpow_mul_norm_iteratedCovariantDerivative`.
  `CovariantJet/Dbar.lean` (the same for $\bar\partial s$): the reading of
  `(leviCivitaConnection I M).hom (powerConnection α k)`,
  `rpow_mul_norm_iteratedCovariantDerivative_zeroOnePart_eq`,
  `exists_sum_rpow_mul_norm_iteratedCovariantDerivative_zeroOnePart_le_dbarJetNorm`
  and `exists_dbarJetNorm_le_sum_rpow_mul_norm_iteratedCovariantDerivative_zeroOnePart`.
  All are in the namespace `SymplecticGeometry.RescaledUnitaryCharts`.

## Issues

Each issue is a few hundred lines, in an order where each comes after the
ones it waits for. Issues 1–9, 11, 12, 14–19, 17a–17f and 21 are done. An
issue that adds an existing name of Tau Ceti or Mathlib uses it instead;
each prerequisite issue first searches both for its statement.

1. **The de Rham theorem**
   (now Tau Ceti's `SmoothSingular/DeRham/Equiv.lean`). Waits for
   nothing. Its agent may split it in two: the Mayer–Vietoris square of
   `deRhamHom` with its connecting maps, then the induction.
2. **Classifying maps for $H^2$** (`ProjectiveSpaceClassifying.lean`).
   Waits for nothing.
3. **Hermitian line bundles with prescribed $c_1$** (`Realization.lean`).
   Waits for 2.
4. **Chern–Weil in degree two** (`Hermitian/ChernWeil.lean`, and the
   pull-back lemmas in `Principal/RealChernClass.lean`). Waits for 3.
5. **The prequantum line bundle** (`LineBundle.lean`). Waits for 1, 3 and 4.
6. **Powers of a Hermitian line bundle**
   (`Geometry/Manifold/VectorBundle/Associated/Circle/Power.lean`). Waits for nothing.
7. **The connection on the powers** (`Power/Connection.lean`). Waits for 6.
8. **Real-linear forms with dominant complex-linear part**
   (`DominantLinearPart/`). Waits for nothing.
9. **Transverse symplectic zero sets** (`ZeroSet.lean`, without the
   class). Waits for 8.
10. **The class of the zero set** (`ZeroSet.lean`, the milestone). Waits for
    9 and for the issues of *Poincaré duals of submanifolds* for
    `ZeroSet/DualClass.lean`, #3396 (done), and for
    `Orientation/DualClass.lean`, #3391.
11. **Centred Darboux charts with uniform bounds** (`RescaledChart/Basic.lean`).
    Waits for nothing.
12. **Rescaled unitary charts** (`RescaledChart/Unitary.lean` and
    `RescaledChart/Distance.lean`). Waits
    for 7 and 11.
13. **Jet norms and asymptotically holomorphic sequences**
    (`Basic.lean`). Waits for 12.
14. **Holomorphic approximation on polydiscs**
    (`HolomorphicApproximation.lean`). Waits for nothing.
15. **Taylor truncation on polydiscs** (`TaylorTruncation.lean`). Waits for
    nothing.
16. **Polynomial images lie on hypersurfaces** (`ImageHypersurface.lean`).
    Waits for nothing.
17. **Volumes of tubes around algebraic hypersurfaces**
    (`AlgebraicTube.lean`, step 6 of the tube-volume bound). It comes after
    six issues for steps 1–5, in this order:
    - 17a. **Circle averages of $\log|p|$** (`CircleAverageLog.lean`,
      step 1). Waits for nothing.
    - 17b. **Balls as families of circles** (`BallCircleAverage.lean`,
      step 2). Waits for nothing.
    - 17c. **Averages of $\log|P|$ near their maximum**
      (`LogAverage.lean`, first half: the null set of $P_{\rm top}$, step
      3(a), 3(b) and integrability). Waits for 17a and 17b.
    - 17d. **Growth of the averages of $\log|P|$** (`LogAverage.lean`,
      second half: steps 3(c) and 3(d)). Waits for 17c.
    - 17e. **Change of centre** (`AlgebraicTube.lean`, first half: step 4).
      Waits for 17d.
    - 17f. **Slices along a direction** (`LineSlice.lean`, step 5). Waits
      for nothing.

    Issue 17 itself proves `volume_thickening_zeroLocus_le_pow_four_mul_sq`
    and `volume_thickening_zeroLocus_le`. Waits for 17e and 17f.
18. **Auroux's avoidance estimate** (`Avoidance.lean`). Waits for 14–17.
19. **Local quantitative transversality** (`LocalTransversality.lean`).
    Waits for 18.
20. **Peak sections** (`PeakSection.lean`). Waits for 13.
21. **Greedy colourings and Gaussian sums over separated sets**
    (`GreedyColoring.lean`, `SeparatedSum.lean`). Waits for nothing.
22. **The local correction** (`GlobalTransversality.lean`, first half).
    Waits for 19 and 20.
23. **Global uniform transversality** (`GlobalTransversality.lean`, the
    milestone). Waits for 21 and 22.
24. **The index bound for $\log|s_k|^2$** (`Connectivity.lean`, first half).
    Waits for 13.
25. **Lefschetz connectivity** (`Connectivity.lean`, the milestone: the
    relative CW model and its corollary). Waits for 9 and 24.
26. **Donaldson's hypersurface theorem** (`Hypersurface.lean`). Waits for
    5, 10, 23 and 25.
27. **The extended distance: counts, nets and vanishing far away**
    (`RescaledDist.lean`, `RescaledChart/Distance.lean`,
    `ChartSection.lean`, `SeparatedNet.lean`), the lemmas of these files
    in *Manifolds that are not connected*, with the real forms of
    `SeparatedNet.lean` and `RescaledChart/Distance.lean` that the
    Lefschetz files use reproved from them. Waits for nothing but merged
    files. About 300 lines.
28. **Sums over centres in the extended distance** (`CentreSum.lean`,
    `PeakSection.lean`, `QuadraticPeakSection.lean`), the lemmas of these
    files in *Manifolds that are not connected*: those of `CentreSum.lean`
    in place, and the real forms of the peak-section sums reproved from
    their extended forms. Waits for 27. About 400 lines.
29. **Global uniform transversality without connectedness**
    (`GlobalTransversality.lean`): `exists_correction_of_separated` and
    `exists_isUniformlyTransverse` in place,
    `exists_eventually_forall_le_of_coloring_of_rescaledEDist`, and
    `exists_eventually_forall_le_of_coloring` reproved from it. Waits for
    28. About 250 lines.
30. **Iterated derivatives for a connection on the model space**
    (`IteratedFDeriv/Connection.lean`, step 1 of *Jets and iterated
    covariant derivatives*). Waits for nothing. About 300 lines.
31. **Iterated covariant derivatives in a chart and a trivialization**
    (`CovariantDerivative/IteratedChart.lean`, step 2). Waits for 30. About
    350 lines.
32. **The Levi-Civita connection in the rescaled charts**
    (`CovariantJet/Christoffel.lean`, step 3). Waits for nothing but merged
    files. About 250 lines.
33. **Jets and iterated covariant derivatives of sections**
    (`CovariantJet/Basic.lean`, steps 4 and 5 for $s$). Waits for 31 and 32.
    About 300 lines.
34. **Jets of $\bar\partial s$ and its iterated covariant derivatives**
    (`CovariantJet/Dbar.lean`, steps 4 and 5 for $\bar\partial s$). It also
    rewrites the `ERRATA.md` entry *Asymptotic holomorphy is measured by
    jets in rescaled charts*: the comparison with Auroux's covariant bounds
    at the centres of the charts then exists at every order, and the entry
    keeps what still differs, that the definition takes a family of charts
    as a parameter. Waits for 33. About 300 lines.

Every issue among 1–26 that waits for nothing is done. Of the others, issue 13 waits
only for issues that are done, and issue 10 waits only for #3391. Issues
30 and 32 wait for nothing.

## Uses

- *Poincaré duals of submanifolds*: `ZeroSet/DualClass.lean` and
  `Orientation/DualClass.lean`, only in issues 10 and 26.
- *Compatible symplectic forms* (part 49, not built):
  `IsCircleConnectionForm.mpullback`, `IsCircleConnectionForm.curvature_mpullback`
  and `realFirstChernClass_map`, with the statements its design gives them,
  merged in `FiberBundle/Principal/RealChernClass.lean`; no issue here waits
  for part 49.
- Merged files of *Principal connections*, *First Chern number* and
  *Minimal coupling*: `IsCircleConnectionForm`, `exists_isCircleConnectionForm`,
  `curvature_add_mpullback`, `realFirstChernClass`,
  `mk_sub_mk_eq_smul_realFirstChernClass_iff`,
  `chernNumber_eq_integral_curvature`,
  `integralTopForm_eq_closedFormHomologyPeriod`, the circle bundle of a
  Hermitian line bundle (`Hermitian/CircleBundle.lean`,
  `Hermitian/UnitFrame.lean`).
- Merged files of *Chern classes*:
  `Projectivization.complexEulerClass_twistCore_one`,
  `TopCat.uliftIntegralCohomologyIso`.
- Merged files of *Smooth families*: `hasFiniteGoodCover_of_compactSpace`.
- Tau Ceti: Darboux charts, compatible almost complex structures and their
  metrics, complex-linear and antilinear parts, covariant derivatives,
  their iterates, induced connections on Hom bundles, Levi-Civita
  connections and Christoffel symbols, and
  metric compatibility, associated bundles and their sections, section
  linearizations and zero sets, symplectic submanifold embeddings, Morse
  and Morse–Bott CW models, `IsNConnected`, the polydisc Cauchy integral and
  the Cauchy transform, Taylor remainders, Gaussian bounds, covering
  numbers, Stokes' theorem, de Rham and smooth singular Mayer–Vietoris
  sequences, the Hopf fibration, the homotopy groups of $\mathbb CP^N$ and
  the null zero sets of nonzero polynomials
  (`MvPolynomial.volume_setOfPred_eval_eq_zero`).
- Mathlib: `CovariantDerivative`, `iteratedFDeriv`, `Metric.IsSeparated`,
  `MvPolynomial.restrictTotalDegree`, Lebesgue measure on
  `EuclideanSpace`, `Manifold.riemannianEDist`,
  `Polynomial.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots`,
  `MvPolynomial.homogeneousComponent`, `LinearIsometryEquiv.measurePreserving`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  §7.4, Theorem 7.4.1 and Lemma 7.4.2.
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002].
* [D. Auroux, *Symplectic 4-manifolds as branched coverings of ℂℙ²*][Auroux2000],
  Propositions 2 and 3.
* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997],
  Proposition 2 and §5.1.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 18.14.
* A. Hatcher, *Algebraic Topology*, §§4.2–4.3.
