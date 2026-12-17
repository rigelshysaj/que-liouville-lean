# Selected Lean declarations

These are verbatim excerpts from the checked [QUE.lean](QUE.lean). Each block uses the surrounding declarations and open namespaces of the full file. Line numbers refer to this revision. See the [README](README.md) for the mathematical conventions and [the log](VERIFICATION.txt) for the kernel checks.

## Phase space and base measures

The five main declarations include the lower bound, the invariant decomposition, subsequential existence, the base inequality and the statement for an orientation-reversing quotient.

[Lines 81731–81786](QUE.lean#L81731-L81786)

```lean
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace QUE.Main
open Hyperbolic Surface Surface.Canonical

local instance : MeasurableSpace SL := borel SL
local instance : BorelSpace SL := ⟨rfl⟩
attribute [local instance] phase_borel base_borel Closed.compactBase

variable {Γ : Subgroup SL} [DiscreteTopology Γ] [CompactSpace (SL ⧸ Γ)]
  (hΓ : (-1 : SL) ∈ Γ)

include hΓ in
theorem half {I : Type*} [Fintype I] (P : BaseCharts I Γ (area Γ))
    (ψ : ℕ → Eigenform Γ (area Γ))
    (hhigh : Tendsto (fun n ↦ (ψ n).eigenvalue) atTop atTop)
    (μ : ProbabilityMeasure (SL ⧸ Γ)) (hμ : LocalWeylLimit P ψ id μ) :
    (1/2 : ℝ≥0∞) • liouville Γ ≤ (μ : Measure (SL ⧸ Γ)) :=
  local_weyl_lower_bound P ψ hΓ hhigh tendsto_id μ hμ

include hΓ in
theorem phase {I : Type*} [Fintype I] (P : BaseCharts I Γ (area Γ))
    (ψ : ℕ → Eigenform Γ (area Γ))
    (hhigh : Tendsto (fun n ↦ (ψ n).eigenvalue) atTop atTop)
    (μ : ProbabilityMeasure (SL ⧸ Γ)) (hμ : LocalWeylLimit P ψ id μ) :
    HalfLiouville Γ (μ : Measure (SL ⧸ Γ)) (liouville Γ) :=
  semiclassical_half hΓ ψ hhigh tendsto_id
    ((local_weyl_iff P ψ hΓ hhigh tendsto_id μ).mp hμ)

include hΓ in
theorem exists_limit {I : Type*} [Fintype I] (P : BaseCharts I Γ (area Γ))
    (ψ : ℕ → Eigenform Γ (area Γ))
    (hhigh : Tendsto (fun n ↦ (ψ n).eigenvalue) atTop atTop) :
    ∃ (μ : ProbabilityMeasure (SL ⧸ Γ)) (s : ℕ → ℕ),
      StrictMono s ∧ LocalWeylLimit P ψ s μ := by
  obtain ⟨μ,s,hs,hμ⟩ := semiclassical_exists hΓ ψ hhigh tendsto_id
  exact ⟨μ,s,hs,(local_weyl_iff P ψ hΓ hhigh hs.tendsto_atTop μ).mpr hμ⟩

include hΓ in
theorem base (ψ : ℕ → Eigenform Γ (area Γ))
    (hhigh : Tendsto (fun n ↦ (ψ n).eigenvalue) atTop atTop)
    (a : C(Base Γ,ℝ)) (ha : ∀ x, 0 ≤ a x) :
    (∫ x, a x ∂area Γ) / 2 ≤ Filter.liminf
      (fun n ↦ ∫ x, a x * ‖(ψ n).base x‖ ^ 2 ∂area Γ) atTop :=
  mass_liminf hΓ ψ hhigh a ha

include hΓ in
theorem reversing (D : Flip Γ) (ψ : ℕ → D.Eigen)
    (hhigh : Tendsto (fun n ↦ (ψ n).eigenvalue) atTop atTop)
    (μ : ProbabilityMeasure D.Bundle) (hμ : D.WeylLimit ψ id μ) :
    (1/2 : ℝ≥0∞) • D.frameMeasure ≤ (μ : Measure D.Bundle) :=
  D.weyl_limit_dominates hΓ ψ hhigh tendsto_id hμ

end QUE.Main
end
```

## The invariant decomposition

The singular measure in `exact_part` can have smaller mass than one half. The residual probability in `split` need not be singular.

[Lines 77429–77440](QUE.lean#L77429-L77440)

```lean
def FlowInvariant (Γ : Subgroup SL) [MeasurableSpace (SL ⧸ Γ)] (μ : Measure (SL ⧸ Γ)) : Prop :=
  ∀ t : ℝ, MeasurePreserving ((quotientAction Γ).flow t) μ μ

/-- Domination is asserted on phase space, including directional tests. -/
structure HalfLiouville (Γ : Subgroup SL) [MeasurableSpace (SL ⧸ Γ)]
    (μ M : Measure (SL ⧸ Γ)) : Prop where
  invariant : FlowInvariant Γ μ
  singular : singularMass μ M ≤ 1 / 2
  exact_part : μ = μ.singularPart M + ENNReal.ofReal (1 - singularMass μ M) • M
  dominates : (1/2 : ℝ≥0∞) • M ≤ μ
  split : ∃ σ : Measure (SL ⧸ Γ), IsProbabilityMeasure σ ∧ FlowInvariant Γ σ ∧
    μ = (1/2 : ℝ≥0∞) • M + (1/2 : ℝ≥0∞) • σ
```

## The input eigenfunctions

The Laplacian is positive and the measure `m` used in the main theorem is normalized area.

[Lines 25403–25421](QUE.lean#L25403-L25421)

```lean
def TwiceDifferentiable (u : C(UpperHalfPlane,ℂ)) : Prop :=
  ContDiffOn ℝ 2 (extendHalfPlane u) {z : ℂ | 0 < z.im}

/-- The sign convention is −y²(∂²x + ∂²y). -/
def laplace (u : C(UpperHalfPlane,ℂ)) (z : UpperHalfPlane) : ℂ :=
  -(z.im ^ 2) •
    (iteratedDeriv 2 (fun t : ℝ ↦ extendHalfPlane u ((z : ℂ) + (t : ℂ))) 0 +
     iteratedDeriv 2 (fun t : ℝ ↦ extendHalfPlane u ((z : ℂ) + (t : ℂ) * Complex.I)) 0)

variable (Γ : Subgroup SL) [MeasurableSpace (Base Γ)] (m : Measure (Base Γ))

structure Eigenform where
  u : C(UpperHalfPlane,ℂ)
  invariant : ∀ (γ : Γ) (z : UpperHalfPlane), u (γ • z) = u z
  smooth : TwiceDifferentiable u
  eigenvalue : ℝ
  positive : 0 < eigenvalue
  equation : ∀ z, laplace u z = eigenvalue • u z
  normalized : (∫ x, ‖descend Γ u invariant x‖ ^ 2 ∂m) = 1
```

## The local weights

The squared densities push forward to the prescribed measure.

[Lines 51118–51124](QUE.lean#L51118-L51124)

```lean
structure BaseCharts (I : Type*) (Γ : Subgroup SL) [MeasurableSpace (Base Γ)]
    (m : Measure (Base Γ)) where
  weight : I → Plane → ℝ
  compact : ∀ i, HasCompactSupport (weight i)
  smooth : ∀ i, ContDiff ℝ ∞ (weight i)
  upper : ∀ i, tsupport (weight i) ⊆ {x | 0 < x 1}
  volume : Measure.sum (fun i ↦ chartMeasure (foot Γ) (weight i)) = m
```

## Reference probability and area

Existence and uniqueness of the invariant probability have already been proved at this point in the file.

[Lines 76995–77012](QUE.lean#L76995-L77012)

```lean
variable (Γ : Subgroup SL) [DiscreteTopology Γ] [CompactSpace (SL ⧸ Γ)]
  [MeasurableSpace (SL ⧸ Γ)] [BorelSpace (SL ⧸ Γ)]

def liouville : Measure (SL ⧸ Γ) := Classical.choose (quotient_probability Γ)

instance liouville_probability : IsProbabilityMeasure (liouville Γ) :=
  (Classical.choose_spec (quotient_probability Γ)).1

instance liouville_invariant : SMulInvariantMeasure SL (SL ⧸ Γ) (liouville Γ) :=
  (Classical.choose_spec (quotient_probability Γ)).2

theorem liouville_eq (M : Measure (SL ⧸ Γ)) [IsProbabilityMeasure M]
    [SMulInvariantMeasure SL (SL ⧸ Γ) M] : liouville Γ = M :=
  quotient_unique Γ _ M

variable [MeasurableSpace (Base Γ)] [BorelSpace (Base Γ)]

def area : Measure (Base Γ) := (liouville Γ).map (baseProjection Γ)
```

## Weyl integral and convergence

Here `P` is the family of weights, `ψ` is the eigenfunction sequence and `s` indexes the subsequence. The main theorem uses `s = id`.

[Lines 81586–81603](QUE.lean#L81586-L81603)

```lean
def localIntegral (h : ℝ) (b : V → ℝ) (w : Plane → ℂ) : ℂ :=
  (2 * π * h : ℂ)⁻¹ ^ 2 *
    ∫ r : Plane × Plane × Plane,
      let x := r.1
      let y := r.2.1
      let ξ := r.2.2
      conj (w x) * (Complex.exp (↑(⟪x-y,ξ⟫ / h) * Complex.I) *
        (b (Canonical.join ((1/2 : ℝ) • (x+y)) ξ) : ℂ) * w y)

/-- Only compact smooth extensions in unscaled cotangent coordinates.
There is no choice of an auxiliary frequency window here. -/
def LocalWeylLimit (s : ℕ → ℕ) (μ : ProbabilityMeasure (SL ⧸ Γ)) : Prop :=
  ∀ (a : C(SL ⧸ Γ,ℝ)) (b : I → V → ℝ),
    (∀ i, ContDiff ℝ ∞ (b i)) → (∀ i, HasCompactSupport (b i)) →
    (∀ i (x ξ : Plane), x ∈ tsupport (P.weight i) → x 1 ^ 2 * ‖ξ‖^2 = 1 →
      b i (Canonical.join x ξ) = a (locate Γ (Canonical.join x ξ))) →
    Tendsto (fun n ↦ (∑ i, localIntegral (√((ψ (s n)).eigenvalue))⁻¹ (b i)
      (P.localWave (ψ (s n)) i)).re) atTop (𝓝 (∫ z, a z ∂(μ : Measure (SL ⧸ Γ))))
```

## Scalar form on the surface

The following version uses only Mathlib objects in the assumptions and conclusion. The hypothesis `he` is the coordinate equation.

[Lines 80301–80337](QUE.lean#L80301-L80337)

```lean
noncomputable section
open MeasureTheory Filter
namespace QUE.Verification

local notation "G" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "X" => MulAction.orbitRel.Quotient

theorem scalar_mass_lower_bound
    (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)] (hΓ : (-1 : G) ∈ Γ)
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    [MeasurableSpace (X Γ UpperHalfPlane)] [BorelSpace (X Γ UpperHalfPlane)]
    (M : Measure (G ⧸ Γ)) [IsProbabilityMeasure M] [SMulInvariantMeasure G (G ⧸ Γ) M]
    (π₀ : G ⧸ Γ → X Γ UpperHalfPlane)
    (hπ : ∀ g : G, π₀ (g : G ⧸ Γ) = Quotient.mk _ (g⁻¹ • UpperHalfPlane.I))
    (u : ℕ → C(X Γ UpperHalfPlane,ℂ)) (f : ℕ → ℂ → ℂ) (E : ℕ → ℝ)
    (hu : ∀ n, ∀ z : UpperHalfPlane, f n z = u n (Quotient.mk _ z))
    (hf : ∀ n, ContDiffOn ℝ 2 (f n) {z : ℂ | 0 < z.im})
    (he : ∀ n, ∀ z : ℂ, 0 < z.im →
      -(z.im ^ 2) • (iteratedDeriv 2 (fun t : ℝ ↦ f n (z + (t : ℂ))) 0 +
        iteratedDeriv 2 (fun t : ℝ ↦ f n (z + (t : ℂ) * Complex.I)) 0) = E n • f n z)
    (hE : ∀ n, 0 < E n) (hn : ∀ n, (∫ x, ‖u n x‖ ^ 2 ∂M.map π₀) = 1)
    (hh : Tendsto E atTop atTop) (a : C(X Γ UpperHalfPlane,ℝ)) (ha : ∀ x, 0 ≤ a x) :
    (∫ x, a x ∂M.map π₀) / 2 ≤ Filter.liminf
      (fun n ↦ ∫ x, a x * ‖u n x‖ ^ 2 ∂M.map π₀) atTop := by
  have heq : π₀ = Surface.baseProjection Γ := by
    ext z
    induction z using Quotient.inductionOn with
    | _ g => exact hπ g
  have harea : M.map π₀ = Surface.area Γ := by rw [heq, Surface.area_eq Γ M]
  rw [harea] at hn ⊢
  choose ψ hψ hEig using (fun n ↦ Surface.exists_eigenform (Γ := Γ) (u := u n)
    (hu n) (hf n) (he n) (hE n) (hn n))
  have ht : Tendsto (fun n ↦ (ψ n).eigenvalue) atTop atTop := by simpa only [hEig] using hh
  simpa only [hψ] using Surface.mass_liminf hΓ ψ ht a ha

end QUE.Verification
end
```

## Orientation-reversing quotient

These are the conditions on a lift of the involution to the upper half-plane.

[Lines 79834–79841](QUE.lean#L79834-L79841)

```lean
/-- A reversing lift normalizing the oriented lattice. Its square
acts trivially downstairs, and no point lies in its own translated
orbit. The last condition excludes boundary and mirror points. -/
structure Flip (Γ : Subgroup SL) where
  g : SL
  square : g * sigma g ∈ Γ
  normalizes : ∀ γ : Γ, g * sigma γ.val * g⁻¹ ∈ Γ
  free : ∀ (z : H) (γ : Γ), g • mirror z ≠ γ • z
```

## Tests on the orientation-reversing quotient

The tests are pulled back to the oriented cover.

[Lines 81194–81200](QUE.lean#L81194-L81200)

```lean
def expectation (ψ : ℕ → D.Eigen) (a : C(D.Bundle,ℝ)) : ℕ → ℝ :=
  (partition Γ).expectation (partition Γ).masks.fast (fun n ↦ (ψ n).upstairs)
    (a.comp D.projectFrame)

def WeylLimit (ψ : ℕ → D.Eigen) (s : ℕ → ℕ) (ν : ProbabilityMeasure D.Bundle) : Prop :=
  ∀ a : C(D.Bundle,ℝ), a.comp D.projectFrame ∈ quotient_observables Γ →
    Tendsto (D.expectation ψ a ∘ s) atTop (𝓝 (∫ y, a y ∂(ν : Measure D.Bundle)))
```
