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
# Global regularity for the inviscid Boussinesq system on the plane

The velocity $u$ and buoyancy $\theta$ on $\mathbb R^2$ obey
$\partial_t u + (u\cdot\nabla)u = -\nabla p + \theta e_2$,
$\partial_t\theta + (u\cdot\nabla)\theta = 0$, and $\nabla\cdot u=0$.
There is no viscosity, buoyancy diffusion, or external forcing.

The question concerns smooth initial data whose spatial derivatives of every
order belong to $L^2(\mathbb R^2)$. The order-zero condition gives finite kinetic
energy and square-integrable buoyancy. Nonzero periodic lifts have infinite
$L^2$ norm on the plane.

* [Chen–Hou–Xiang, smooth periodic blow-up preprint](https://hexagonmath.org/2611.00792v1)
* [Chen–Hou, smooth blow-up in the presence of a boundary](https://arxiv.org/abs/2305.05660)
* [Elgindi–Pasqualotto, whole-plane blow-up from lower-regularity data](
  https://arxiv.org/html/2310.19780v1#S1.Thmtheorem1)
* [Córdoba–Laín-Sanclemente–Martínez-Zoroa, whole-plane blow-up with forcing](
  https://arxiv.org/abs/2505.20988v3)
-/

@[expose] public section

namespace InviscidBoussinesq

open ContDiff MeasureTheory
open scoped NNReal

/-- The spatial domain $\mathbb R^2$. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The velocity has zero divergence, computed as the trace of its spatial derivative. -/
def DivergenceFree (u : Plane → Plane) : Prop :=
  ∀ x, (fderiv ℝ u x).trace ℝ Plane = 0

/-- Smooth data in every integer-order $L^2$ Sobolev space, including order zero. -/
def IsSmoothSobolev {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Plane → V) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ m : ℕ, MemLp (iteratedFDeriv ℝ m f) 2 volume

/-- On every compact time interval, each spatial derivative has bounded $L^2$ norm. -/
def LocallyBoundedSobolevNorms {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Plane → ℝ → V) : Prop :=
  ∀ (m : ℕ) (T : ℝ), 0 ≤ T → ∃ C : ℝ≥0, ∀ t ∈ Set.Icc 0 T,
    eLpNorm (iteratedFDeriv ℝ m (f · t)) 2 volume ≤ C

/-- A classical global solution in the smooth Sobolev class. The boundary time derivative
at zero is taken from the right. Only the pressure gradient enters the equations and
the Sobolev bounds, so the spatially constant part of the pressure is free. -/
structure IsGlobalSolution (u₀ : Plane → Plane) (θ₀ : Plane → ℝ)
    (u : Plane → ℝ → Plane) (θ p : Plane → ℝ → ℝ) : Prop where
  /-- The velocity is smooth in space and time. -/
  velocity_smooth : ContDiffOn ℝ ∞ (↿u) (Set.univ ×ˢ Set.Ici 0)
  /-- The buoyancy is smooth in space and time. -/
  buoyancy_smooth : ContDiffOn ℝ ∞ (↿θ) (Set.univ ×ˢ Set.Ici 0)
  /-- The pressure is smooth in space and time. -/
  pressure_smooth : ContDiffOn ℝ ∞ (↿p) (Set.univ ×ˢ Set.Ici 0)
  /-- The velocity satisfies the local-in-time Sobolev bounds. -/
  velocity_sobolev : LocallyBoundedSobolevNorms u
  /-- The buoyancy satisfies the local-in-time Sobolev bounds. -/
  buoyancy_sobolev : LocallyBoundedSobolevNorms θ
  /-- The pressure gradient satisfies the local-in-time Sobolev bounds. -/
  pressure_gradient_sobolev : LocallyBoundedSobolevNorms (fun x t ↦ gradient (p · t) x)
  /-- The momentum equation, with buoyancy in the second coordinate. -/
  momentum : ∀ x, ∀ t ≥ 0,
    derivWithin (u x ·) (Set.Ici 0) t + fderiv ℝ (u · t) x (u x t) =
      -gradient (p · t) x + θ x t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  /-- The buoyancy is transported by the velocity. -/
  transport : ∀ x, ∀ t ≥ 0,
    derivWithin (θ x ·) (Set.Ici 0) t + fderiv ℝ (θ · t) x (u x t) = 0
  /-- The velocity is incompressible at all times. -/
  div_free : ∀ t ≥ 0, DivergenceFree (u · t)
  /-- The velocity and buoyancy take the prescribed initial values. -/
  initial : ∀ x, u x 0 = u₀ x ∧ θ x 0 = θ₀ x

/-- Do all smooth Sobolev data with divergence-free velocity give global classical
solutions of the unforced inviscid Boussinesq system on the whole plane? -/
@[category research open, question, AMS 35 76]
theorem global_regularity (u₀ : Plane → Plane) (θ₀ : Plane → ℝ)
    (hdiv : DivergenceFree u₀) (hu₀ : IsSmoothSobolev u₀) (hθ₀ : IsSmoothSobolev θ₀) :
    ∃ (u : Plane → ℝ → Plane) (θ p : Plane → ℝ → ℝ), IsGlobalSolution u₀ θ₀ u θ p := by
  sorry

end InviscidBoussinesq
