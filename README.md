# A Liouville lower bound for compact hyperbolic surfaces

[Main statements](STATEMENTS.md) · [Lean source](QUE.lean) · [Kernel replay](Replay.lean) · [Verification log](VERIFICATION.txt)

Let $M$ be a compact hyperbolic surface in the quotient model below. Take any sequence of normalized Laplace eigenfunctions on $M$ whose eigenvalues tend to infinity. If $\mu$ is a semiclassical limit of this sequence and $\mu_L$ is normalized Liouville measure, **`QUE.Main.half`** proves

$$
\mu(A) \geq \frac{1}{2}\mu_L(A)
\qquad\text{for every Borel set } A \text{ in phase space.}
$$

The inequality concerns **measures** and includes tests that depend on direction. The stronger formulation `QUE.Main.phase` identifies the singular part and gives an invariant probability $\sigma$ such that

$$
\mu=\tfrac12\mu_L+\tfrac12\sigma.
$$

The coefficient is a lower bound. The proof leaves open whether equality in the bound on the Liouville component can occur. Full quantum unique ergodicity (QUE) would require $\mu=\mu_L$ for every such limit.

On the surface itself, `QUE.Main.base` gives a bound for every nonnegative continuous function $a$, with $m$ denoting normalized area,

$$
\liminf_{n\to\infty}\int_M a\,|\psi_n|^2\,dm\ \geq\ \frac12\int_M a\,dm.
$$

This last statement requires no choice of a convergent subsequence or of a phase space measure. A version using only Mathlib objects in its hypotheses and conclusion appears in [the scalar statement](STATEMENTS.md#scalar-form-on-the-surface).

## Scope and conventions

* **Geometry.** The curvature is $-1$ and the dimension is two. Write $G=\mathrm{SL}_2(\mathbb R)$. The discrete subgroup $\Gamma$ contains $-I$ and $G/\Gamma$ is compact. For a smooth oriented surface, the effective group $\Gamma/\{\pm I\}$ acts freely on the upper half-plane. The formal inequality itself also allows stabilizers.
* **Phase space.** Inversion identifies the convention $G/\Gamma$ in the code with $\Gamma\backslash G$. The projection sends $g\Gamma$ to the class of $g^{-1}i$. The code constructs the unique $G$-invariant probability, called `liouville`, and defines `area` as its pushforward.
* **Eigenfunctions.** The functions are complex-valued, automorphic, $C^2$ and normalized in $L^2(m)$. They satisfy $-y^2(\partial_x^2+\partial_y^2)\psi_n=\lambda_n\psi_n$, with $\lambda_n>0$ and $\lambda_n\to\infty$. Real eigenfunctions are included. The theorem imposes no arithmetic, Hecke, basis or multiplicity condition.
* **Semiclassical limits.** The parameter is $h_n=\lambda_n^{-1/2}$. `LocalWeylLimit` uses the ordinary Weyl integral in real coordinates. Smooth, compactly supported extensions of the test must agree on $y^2\lVert\xi\rVert^2=1$ over the support of the corresponding spatial weight. The proof constructs admissible weights, establishes independence in the limit and proves subsequential existence for every input sequence.
* **Orientation.** `QUE.Main.reversing` covers the model obtained by quotienting an oriented double cover by a free orientation-reversing isometric involution. It tests the lifted functions on the cover.

The formalization starts with the specified geometric presentation and a sequence of eigenfunctions. The uniformization and classification of surfaces and the construction of the Laplace spectrum are outside its scope. The result here concerns exact eigenfunctions. The formalization was developed with AI assistance. This repository makes no claim of priority or of independent peer review. Review of the geometric interpretation and conventions is welcome.

### Local normalization

Write $dA=dx\,dy/y^2$ for hyperbolic area in a chart and $V$ for total area. If $\lVert u\rVert_{L^2(dA)}=1$, put $\psi=\sqrt V\,u$. For injective charts with real cutoffs $\sum_i\chi_i^2=1$ on the quotient, the lifted weights are $\rho_i=\chi_i/(\sqrt V\,y)$. Thus $\rho_i\psi=\chi_i u/y$ and the pushforwards of $\rho_i^2\,dx\,dy$ sum to $dA/V$. `BaseCharts` also permits weights whose translates overlap.

## How the factor one half arises

Two observations of the same eigenfunction are compared at a time separation of $\log(1/h_n)$. The main analytic step bounds their averaged correlation from above for centered tests. Combining this with an elementary Hilbert space inequality gives

$$
2\left(\int a\,d\mu\right)^2 \leq \int a^2\,d\mu
\qquad\text{when }\int a\,d\mu_L=0.
$$

Let $p$ be the mass of the part of $\mu$ singular with respect to $\mu_L$. Approximate the indicator of a Liouville-null set carrying this part by continuous tests and subtract their Liouville means. The inequality gives $2p^2\leq p$, hence $p\leq 1/2$. Invariance of the limit and ergodicity of Liouville measure identify the absolutely continuous part with $(1-p)\mu_L$.

## Reading the source

The standalone file has 81,806 lines. If the web viewer truncates it, open the [excerpts](STATEMENTS.md) or search a local copy for these declaration names.

| Question | Declaration in `QUE.lean` | Line |
|---|---|---:|
| What equation is imposed? | `laplace` and `Eigenform` | 25407 |
| How are phase space and area normalized? | `liouville` and `area` | 76998 |
| How are chart weights specified and constructed? | `BaseCharts` and `partition` | 51118, 80193 |
| Which tests are used? | `extension_exists`, `localIntegral` and `LocalWeylLimit` | 81518, 81586 |
| Where are the estimates for eigenfunctions proved? | `physical_estimates` and `quotient_no_peaks` | 79504, 62401 |
| How are they combined? | `Estimates.limits` and `PacketData.half_mass` | 66100, 28799 |
| Where is the singular mass bounded? | `singularMass_le_half` | 9634 |
| What are the main conclusions? | `QUE.Main.half`, `phase`, `exists_limit`, `base` and `reversing` | 81745–81785 |

## Reproduce the checks

Use Git and a Lean installation managed by elan. The [toolchain](lean-toolchain) specifies Lean 4.33.1. The [manifest](lake-manifest.json) pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474` and records the other dependencies. Initial setup requires network access for those dependencies and the Mathlib cache.

```sh
git clone https://github.com/rigelshysaj/que-liouville-lean.git
cd que-liouville-lean
lake exe cache get
lake env lean -j2 -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false -R . -o QUE.olean QUE.lean
lake env lean -j2 --run Replay.lean QUE.olean
```

Check that each command succeeds before continuing. Compilation can be silent for long stretches. The local run took about 57 minutes for the source and 11 minutes for the replay. The final line should read `Replay complete`.

The [log](VERIFICATION.txt) records the source hashes, toolchain, commands, diagnostics and results. The source compiled with zero errors and 143 warnings. The `#print axioms` commands and the dependency traversal for 15 targets reported only `propext`, `Classical.choice` and `Quot.sound`.

[Replay.lean](Replay.lean) checks the compiled module for unexpected imports, local axioms and proof placeholders. It loads the dependencies into a fresh environment, calls `Lean.Environment.replay` and checks the targets again. The standard replay skips three compiler-generated partial recursion helpers for `Polynomial.leading`, `Polynomial.lower` and `Polynomial.Chain`. The targets and their dependencies were checked in the reconstructed environment without these helpers. The replay uses the same Lean kernel and installed libraries as the build.

The checks apply to the precise statements and definitions in this repository. The [excerpts](STATEMENTS.md) give readers a way to inspect them directly.
