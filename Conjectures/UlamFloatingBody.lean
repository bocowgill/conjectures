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
# Ulam's floating body question away from half density

Problem 19 in the Scottish Book asks whether a uniform solid that floats in equilibrium in every
orientation must be a ball. Ryabogin constructed convex counterexamples in three dimensions when
the relative density is $1/2$ and discusses the question at other densities in Section 1.

* [Ryabogin, *A negative answer to Ulam's Problem 19*](https://arxiv.org/abs/2010.09565)
-/

@[expose] public section

namespace UlamFloatingBody

open MeasureTheory
open scoped RealInnerProductSpace

local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- The part of the body lying on or below the water plane with unit normal `u` and height `t`. -/
def submergedPart (K : ConvexBody Space) (u : Space) (t : ℝ) : Set Space :=
  (K : Set Space) ∩ {x | ⟪u, x⟫ ≤ t}

/-- In every orientation, the submerged volume balances the weight, and its centroid lies on
the vertical line through the centroid of the body. The moment equation uses the submerged
volume identity to clear the centroid denominators. -/
def FloatsInEveryOrientation (K : ConvexBody Space) (ρ : ℝ) : Prop :=
  ∀ u : Space, ‖u‖ = 1 → ∃ t a : ℝ,
    volume (submergedPart K u t) = ENNReal.ofReal ρ * volume (K : Set Space) ∧
      (∫ x in submergedPart K u t, x) - ρ • (∫ x in (K : Set Space), x) = a • u

/-- At a relative density strictly between zero and one and different from one half, must
a three-dimensional convex body that floats in equilibrium in every orientation be a ball? -/
@[category research open, question, AMS 52 76]
theorem ball_of_floatsInEveryOrientation :
    ∀ (ρ : ℝ) (K : ConvexBody Space), 0 < ρ → ρ < 1 → ρ ≠ 1 / 2 →
      (interior (K : Set Space)).Nonempty → FloatsInEveryOrientation K ρ →
      ∃ (c : Space) (r : ℝ), 0 < r ∧ (K : Set Space) = Metric.closedBall c r := by
  sorry

end UlamFloatingBody
