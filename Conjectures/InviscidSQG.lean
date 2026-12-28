/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Finite-time breakdown for periodic inviscid SQG

Silvestre's Theorem 1.1 concerns the surface quasi-geostrophic equation on
$(\mathbb R/2\pi\mathbb Z)^2$. This file states the periodic finite-time nonexistence
and maximal-time gradient blow-up claims for review.

* [Silvestre, *Formation of singularities for the surface quasi-geostrophic equation*](
  https://hexagonmath.org/abs/2612.02082v1)
* [Companion Lean statements](
  https://github.com/luissilvestre/sqg-lean/blob/755e0e178984c1e3c1dbb6cde032683c4e329c8e/Sqg/MainTheorem.lean)
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace InviscidSQG

/-- A lift to the plane that is $2\pi$-periodic in each spatial coordinate. -/
def IsPeriodic {E : Type*} (f : ℝ × ℝ → E) : Prop :=
  ∀ x y : ℝ,
    f (x + 2 * Real.pi, y) = f (x, y) ∧ f (x, y + 2 * Real.pi) = f (x, y)

/-- The normalized Fourier coefficient on the square of side $2\pi$, computed
using the one-dimensional coefficients in each variable. -/
noncomputable def fourierCoeff (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) : ℂ :=
  let h : (0 : ℝ) < 2 * Real.pi := by positivity
  fourierCoeffOn h (fun x ↦ fourierCoeffOn h (fun y ↦ f (x, y)) k.2) k.1

/-- The velocity $u = \nabla^\perp(-\Delta)^{-1/2}\theta$. At a nonzero frequency $k$
the vector multiplier is $i(-k_2,k_1)/|k|$. The zero mode of the velocity vanishes. -/
def IsVelocity (θ : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ) : Prop :=
  Continuous u ∧ IsPeriodic u ∧
  fourierCoeff (fun x ↦ ((u x).1 : ℂ)) 0 = 0 ∧
  fourierCoeff (fun x ↦ ((u x).2 : ℂ)) 0 = 0 ∧
  ∀ k : ℤ × ℤ, k ≠ 0 →
    let radius : ℝ := Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)
    let θhat := fourierCoeff (fun x ↦ (θ x : ℂ)) k
    fourierCoeff (fun x ↦ ((u x).1 : ℂ)) k = Complex.I * (-(k.2 : ℂ)) / radius * θhat ∧
    fourierCoeff (fun x ↦ ((u x).2 : ℂ)) k = Complex.I * (k.1 : ℂ) / radius * θhat

/-- A smooth periodic scalar on $[0,T)$ with initial value $\theta_0$, satisfying
$\partial_t \theta + u \cdot \nabla\theta = 0$ on $(0,T)$ for its SQG velocity. -/
def IsSmoothSolution (θ₀ : ℝ × ℝ → ℝ) (T : ℝ) (θ : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ θ p.1 p.2) (Set.Ico 0 T ×ˢ Set.univ) ∧
  (∀ t ∈ Set.Ico 0 T, IsPeriodic (θ t)) ∧
  θ 0 = θ₀ ∧
  ∃ u : ℝ → ℝ × ℝ → ℝ × ℝ,
    (∀ t ∈ Set.Ico 0 T, IsVelocity (θ t) (u t)) ∧
    ∀ t ∈ Set.Ioo 0 T, ∀ x : ℝ × ℝ,
      deriv (fun s ↦ θ s x) t + fderiv ℝ (θ t) x (u t x) = 0

/-- Smooth, even, periodic, zero-mean data with a unique strict maximum on the
torus at the origin, where every derivative of positive order vanishes. -/
def IsFlatMaximumDatum (θ₀ : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ θ₀ ∧ IsPeriodic θ₀ ∧
  (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), θ₀ (x, y)) = 0 ∧
  (∀ x, θ₀ (-x) = θ₀ x) ∧
  (∀ x : ℝ × ℝ, (∀ m n : ℤ, x ≠ (2 * Real.pi * m, 2 * Real.pi * n)) → θ₀ x < θ₀ 0) ∧
  ∀ n : ℕ, 0 < n → iteratedFDeriv ℝ n θ₀ 0 = 0

/-- The companion statement `SQG.sqg_blowup`. Some smooth data admit no smooth
solution on $[0,T)$ for some finite $T>0$. -/
def FiniteTimeNonexistence : Prop :=
  ∃ θ₀, IsFlatMaximumDatum θ₀ ∧
    ∃ T : ℝ, 0 < T ∧ ¬ ∃ θ, IsSmoothSolution θ₀ T θ

/-- The companion statement `SQG.sqg_blowup_full`. The smooth solution has a finite
maximal lifespan, and the time integral of its spatial gradient supremum diverges. -/
def MaximalTimeGradientBlowup : Prop :=
  ∃ θ₀, IsFlatMaximumDatum θ₀ ∧
    ∃ (T : ℝ) (θ : ℝ → ℝ × ℝ → ℝ),
      0 < T ∧ IsSmoothSolution θ₀ T θ ∧
      (∀ T' > T, ¬ ∃ θ', IsSmoothSolution θ₀ T' θ') ∧
      (∫⁻ t in Set.Ico 0 T, ⨆ x : ℝ × ℝ, ENNReal.ofReal ‖fderiv ℝ (θ t) x‖) = ⊤

end InviscidSQG
