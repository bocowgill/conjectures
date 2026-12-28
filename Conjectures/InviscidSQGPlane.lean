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
# Finite-time breakdown for inviscid SQG on the plane

This file states the common smooth finite-time breakdown claim in the planar
preprints by Xu and Wang. The velocity is the principal-value convolution
corresponding to $u = \nabla^\perp(-\Delta)^{-1/2}\theta$ on $\mathbb R^2$.

* [Xu, Theorem 1](https://zenodo.org/records/25499189)
* [Wang, Theorem 1.1](https://zenodo.org/records/25514305)
-/

@[expose] public section

open Filter MeasureTheory
open scoped ContDiff Topology

namespace InviscidSQGPlane

/-- The spatial domain $\mathbb R^2$, with its Euclidean norm and Lebesgue measure. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The kernel $-Jz/(2\pi|z|^3)$ off the origin, where $J(x,y)=(-y,x)$. -/
noncomputable def velocityKernel (z : Plane) : Plane :=
  let rotated : Plane := WithLp.toLp 2 ![-z 1, z 0]
  (-(2 * Real.pi * ‖z‖ ^ 3)⁻¹) • rotated

/-- The planar velocity at $x$ is the principal-value convolution of the SQG kernel
with $\theta$. The integral is absolutely convergent for each positive cutoff. -/
def HasVelocityAt (θ : Plane → ℝ) (x u : Plane) : Prop :=
  (∀ ε : ℝ, 0 < ε → IntegrableOn (fun z ↦ θ (x - z) • velocityKernel z)
    {z | ε < ‖z‖}) ∧
  Tendsto (fun ε : ℝ ↦ ∫ z in {z | ε < ‖z‖}, θ (x - z) • velocityKernel z)
    (𝓝[Set.Ioi 0] 0) (𝓝 u)

/-- A path continuous in each integer-order $L^2$ Sobolev space. The $L^2$ class of
each spatial derivative is tied to the corresponding pointwise derivative. -/
def ContinuousSobolevOn (θ : ℝ → Plane → ℝ) (s : Set ℝ) : Prop :=
  ∀ m : ℕ,
    ∃ a : ℝ → Lp (Plane [×m]→L[ℝ] ℝ) 2 (volume : Measure Plane),
      ContinuousOn a s ∧ ∀ t ∈ s, ⇑(a t) =ᵐ[volume] iteratedFDeriv ℝ m (θ t)

/-- A smooth SQG solution on a time interval, with continuity in every
integer-order $L^2$ Sobolev space. The transport equation holds at interior times. -/
def IsSmoothSolutionOn (θ₀ : Plane → ℝ) (s : Set ℝ) (θ : ℝ → Plane → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × Plane ↦ θ p.1 p.2) (s ×ˢ Set.univ) ∧
  ContinuousSobolevOn θ s ∧ θ 0 = θ₀ ∧
  ∃ u : ℝ → Plane → Plane,
    (∀ t ∈ s, ∀ x, HasVelocityAt (θ t) x (u t x)) ∧
    ∀ t ∈ interior s, ∀ x,
      deriv (fun s ↦ θ s x) t + fderiv ℝ (θ t) x (u t x) = 0

/-- Nonnegative smooth compactly supported even data with a strict maximum at
the origin, where all derivatives of positive order vanish. -/
def IsFlatMaximumDatum (θ₀ : Plane → ℝ) : Prop :=
  ContDiff ℝ ∞ θ₀ ∧ HasCompactSupport θ₀ ∧
  (∀ x, 0 ≤ θ₀ x) ∧ (∀ x, θ₀ (-x) = θ₀ x) ∧
  (∀ x ≠ 0, θ₀ x < θ₀ 0) ∧
  ∀ m : ℕ, 0 < m → iteratedFDeriv ℝ m θ₀ 0 = 0

/-- The datum and solution satisfy the finite maximal lifespan and divergent
spatial gradient integral asserted by both planar preprints. -/
def HasMaximalTimeGradientBlowup (θ₀ : Plane → ℝ) (T : ℝ) (θ : ℝ → Plane → ℝ) : Prop :=
  IsFlatMaximumDatum θ₀ ∧ 0 < T ∧ IsSmoothSolutionOn θ₀ (Set.Ico 0 T) θ ∧
  (∀ T' > T, ¬ ∃ θ', IsSmoothSolutionOn θ₀ (Set.Ico 0 T') θ') ∧
  (∫⁻ t in Set.Ico 0 T, ⨆ x : Plane, ENNReal.ofReal ‖fderiv ℝ (θ t) x‖) = ⊤

/-- The common finite-time gradient blow-up claim, as stated in Wang's Theorem 1.1. -/
def MaximalTimeGradientBlowup : Prop :=
  ∃ θ₀ T θ, HasMaximalTimeGradientBlowup θ₀ T θ

/-- Xu's Theorem 1 also states uniqueness on each compact subinterval
$[0,b]$ of the smooth lifespan. -/
def XuBreakdown : Prop :=
  ∃ θ₀ T θ, HasMaximalTimeGradientBlowup θ₀ T θ ∧
    ∀ b ∈ Set.Ioo 0 T, ∀ θ', IsSmoothSolutionOn θ₀ (Set.Icc 0 b) θ' →
      Set.EqOn θ θ' (Set.Icc 0 b)

end InviscidSQGPlane
