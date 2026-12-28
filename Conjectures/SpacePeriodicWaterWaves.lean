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
public import TauCeti.Analysis.Sobolev.Circle.Basic

/-!
# Global existence for space-periodic gravity–capillary water waves

Berti asks whether the small-data solutions of the almost-global existence theorem can
be continued for all time. The fluid is two-dimensional, with one periodic horizontal
coordinate, positive gravity and surface tension, and constant vorticity.

* [Berti, *Long time dynamics of space periodic water waves*,
  Problem P₂,₁](https://arxiv.org/html/2512.22115#S2.I3.ix1)
* [The surface equations, equation (0.3)](https://arxiv.org/html/2512.22115#Sx1.E3)
* [Berti–Maspero–Murgante, *Hamiltonian Birkhoff normal form for gravity-capillary water
  waves with constant vorticity: almost global existence*](https://arxiv.org/abs/2212.12255)
-/

@[expose] public section

open MeasureTheory

namespace SpacePeriodicWaterWaves

/-- The horizontal period in Berti's equations. -/
noncomputable def spatialPeriod : ℝ := 2 * Real.pi

@[category API, AMS 26]
theorem spatialPeriod_pos : 0 < spatialPeriod := by
  unfold spatialPeriod
  positivity

/-- Real mean-zero elements of the Fourier Sobolev space on the spatial circle.
The zero mode fixes the representative of the potential trace modulo constants. -/
abbrev RealMeanZeroSobolev (s : ℝ) :=
  {a : TauCeti.CircleSobolev s ℂ //
    a.coeff 0 = 0 ∧ ∀ n, a.coeff (-n) = star (a.coeff n)}

/-- Berti's phase space $H_0^{s+1/4} \times \dot H^{s-1/4}$, with equivalent
Sobolev norms on the mean-zero representatives. -/
abbrev PhaseSpace (s : ℝ) :=
  RealMeanZeroSobolev (s + 1 / 4) × RealMeanZeroSobolev (s - 1 / 4)

/-- The sum of the surface elevation and potential-trace Sobolev norms. -/
noncomputable def phaseNorm {s : ℝ} (u : PhaseSpace s) : ℝ :=
  ‖u.1.val‖ + ‖u.2.val‖

/-- A real periodic lift has the Fourier coefficients of its Sobolev element. -/
def IsPhaseLift {s : ℝ} (a : RealMeanZeroSobolev s) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ Function.Periodic f spatialPeriod ∧
    ∀ n, fourierCoeffOn spatialPeriod_pos (fun x ↦ (f x : ℂ)) n = a.val.coeff n

/-- Distance from the undisturbed surface to the bottom, or infinite depth. -/
inductive Depth where
  | finite (h : ℝ) (positive : 0 < h)
  | infinite

/-- Whether a vertical coordinate lies strictly above the bottom. -/
def Depth.aboveBottom (depth : Depth) (y : ℝ) : Prop :=
  match depth with
  | .finite h _ => -h < y
  | .infinite => True

/-- The open fluid region under the graph of a surface elevation. -/
def fluidInterior (depth : Depth) (η : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | depth.aboveBottom p.2 ∧ p.2 < η p.1}

/-- The fluid region including the surface and, at finite depth, the bottom. -/
def closedFluidDomain (depth : Depth) (η : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | (match depth with
    | .finite h _ => -h ≤ p.2
    | .infinite => True) ∧ p.2 ≤ η p.1}

/-- The Laplacian in the two physical coordinates, evaluated in the fluid interior. -/
noncomputable def fluidLaplacian (Φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ deriv (fun u ↦ Φ (u, p.2)) x) p.1 +
    deriv (fun y ↦ deriv (fun v ↦ Φ (p.1, v)) y) p.2

/-- Impermeability at the flat bottom, or decay of the vertical potential velocity
uniformly over a horizontal period at infinite depth. In the flat tail of the deep
domain, this condition selects the decaying nonconstant harmonic Fourier modes
and permits a constant limit for the potential. -/
def HasBottomCondition (depth : Depth) (η : ℝ → ℝ) (Φ : ℝ × ℝ → ℝ) : Prop :=
  match depth with
  | .finite h _ =>
      ∀ x, fderivWithin ℝ Φ (closedFluidDomain depth η) (x, -h) (0, 1) = 0
  | .infinite =>
      ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ x y : ℝ, y < Y → y < η x →
        |deriv (fun v ↦ Φ (x, v)) y| < ε

/-- The graph of the Dirichlet–Neumann operator. The potential is harmonic inside
the fluid with trace `ψ` at the surface. The value `q` is the within-domain
gradient paired with the unnormalized outward normal $(-\eta_x,1)$, as in
equation (1.3) of Berti–Maspero–Murgante. The closed-domain regularity provides
the gradient trace and `UniqueDiffOn` makes it independent of extension across
the boundary. At finite depth the strict bottom inequality keeps the two
boundaries disjoint. -/
def HasDirichletNeumannValue (depth : Depth) (η ψ q : ℝ → ℝ) : Prop :=
  Function.Periodic η spatialPeriod ∧
  ContDiff ℝ 2 η ∧
  (∀ x, depth.aboveBottom (η x)) ∧
  ∃ Φ : ℝ × ℝ → ℝ,
    (∀ y, Function.Periodic (fun x ↦ Φ (x, y)) spatialPeriod) ∧
    UniqueDiffOn ℝ (closedFluidDomain depth η) ∧
    ContDiffOn ℝ 1 Φ (closedFluidDomain depth η) ∧
    ContDiffOn ℝ 2 Φ (fluidInterior depth η) ∧
    (∀ p ∈ fluidInterior depth η, fluidLaplacian Φ p = 0) ∧
    HasBottomCondition depth η Φ ∧
    ∀ x, Φ (x, η x) = ψ x ∧
      q x = fderivWithin ℝ Φ (closedFluidDomain depth η) (x, η x) (-deriv η x, 1)

/-- Adding a spatial constant to the potential trace preserves its
Dirichlet–Neumann value. -/
@[category API, AMS 35 76]
theorem HasDirichletNeumannValue.add_const {depth : Depth} {η ψ q : ℝ → ℝ}
    (h : HasDirichletNeumannValue depth η ψ q) (c : ℝ) :
    HasDirichletNeumannValue depth η (fun x ↦ ψ x + c) q := by
  obtain ⟨hperiod, hη, hdepth, Φ, hΦperiod, hdiff, hΦ₁, hΦ₂, hlap, hbottom, htrace⟩ := h
  refine ⟨hperiod, hη, hdepth, fun p ↦ Φ p + c, ?_, hdiff, hΦ₁.add contDiffOn_const,
    hΦ₂.add contDiffOn_const, ?_, ?_, ?_⟩
  · intro y x
    exact congrArg (· + c) (hΦperiod y x)
  · simpa only [fluidLaplacian, deriv_add_const'] using hlap
  · cases depth <;> simpa only [HasBottomCondition, fderivWithin_add_const, deriv_add_const]
      using hbottom
  · intro x
    exact ⟨congrArg (· + c) (htrace x).1, by simpa only [fderivWithin_add_const] using
      (htrace x).2⟩

/-- Vanishing spatial mean over one period. -/
def IsMeanZero (f : ℝ → ℝ) : Prop :=
  (∫ x in (0 : ℝ)..spatialPeriod, f x) = 0

/-- The periodic mean-zero primitive representing the inverse of the spatial
derivative in the constant-vorticity equation. -/
def IsMeanZeroPrimitive (q primitive : ℝ → ℝ) : Prop :=
  Function.Periodic primitive spatialPeriod ∧ IsMeanZero primitive ∧
  ∀ x, HasDerivAt primitive (q x) x

/-- The mean-zero normalization fixes the primitive uniquely. -/
@[category API, AMS 26]
theorem IsMeanZeroPrimitive.unique {q a b : ℝ → ℝ}
    (ha : IsMeanZeroPrimitive q a) (hb : IsMeanZeroPrimitive q b) : a = b := by
  have hderiv (x : ℝ) : HasDerivAt (a - b) 0 x := by
    simpa only [sub_self] using (ha.2.2 x).sub (hb.2.2 x)
  have hconst (x : ℝ) : a x - b x = a 0 - b 0 :=
    is_const_of_deriv_eq_zero (fun y ↦ (hderiv y).differentiableAt)
      (fun y ↦ (hderiv y).deriv) x 0
  have haCont : Continuous a := continuous_iff_continuousAt.mpr fun x ↦ (ha.2.2 x).continuousAt
  have hbCont : Continuous b := continuous_iff_continuousAt.mpr fun x ↦ (hb.2.2 x).continuousAt
  have hmean : spatialPeriod * (a 0 - b 0) = 0 := by
    calc
      spatialPeriod * (a 0 - b 0) = ∫ _ in (0 : ℝ)..spatialPeriod, a 0 - b 0 := by
        simp [intervalIntegral.integral_const, smul_eq_mul, mul_sub]
      _ = ∫ x in (0 : ℝ)..spatialPeriod, a x - b x :=
        intervalIntegral.integral_congr fun x _ ↦ (hconst x).symm
      _ = 0 := by
        rw [intervalIntegral.integral_sub (haCont.intervalIntegrable ..)
          (hbCont.intervalIntegrable ..), ha.2.1, hb.2.1, sub_self]
  have hzero : a 0 - b 0 = 0 := (mul_eq_zero.mp hmean).resolve_left spatialPeriod_pos.ne'
  exact funext fun x ↦ sub_eq_zero.mp ((hconst x).trans hzero)

/-- The dynamic right-hand side before choosing a spatially constant gauge.
The sign convention for vorticity is `vₓ - uᵧ = γ`. -/
noncomputable def dynamicRhs (g κ γ : ℝ) (η ψ q primitive : ℝ → ℝ) (x : ℝ) : ℝ :=
  let slope := deriv η x
  let potentialSlope := deriv ψ x
  let curvature := deriv (fun u ↦ deriv η u / Real.sqrt (1 + (deriv η u) ^ 2)) x
  (-g) * η x - potentialSlope ^ 2 / 2 +
    (slope * potentialSlope + q x) ^ 2 / (2 * (1 + slope ^ 2)) +
    κ * curvature + γ * η x * potentialSlope + γ * primitive x

/-- The dynamic right-hand side depends on the potential trace modulo constants. -/
@[category API, AMS 35 76]
theorem dynamicRhs_add_const (g κ γ c : ℝ) (η ψ q primitive : ℝ → ℝ) (x : ℝ) :
    dynamicRhs g κ γ η (fun y ↦ ψ y + c) q primitive x =
      dynamicRhs g κ γ η ψ q primitive x := by
  simp only [dynamicRhs, deriv_add_const]

/-- The surface equations at time `t`, in the gauge with mean-zero surface
potential. Equation (1.2) of Berti–Maspero–Murgante evolves the potential
in the quotient by spatial constants. The equation for its mean-zero
representative subtracts the spatial mean of the dynamic right-hand side,
using the projection of §2.1. The stated regularity makes the integrand
continuous on a period. -/
def SatisfiesSurfaceEquationsAt (depth : Depth) (g κ γ : ℝ)
    (η ψ : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  ContDiff ℝ 1 (ψ t) ∧ IsMeanZero (η t) ∧ IsMeanZero (ψ t) ∧
  ∃ q primitive : ℝ → ℝ,
    HasDirichletNeumannValue depth (η t) (ψ t) q ∧
    IsMeanZeroPrimitive q primitive ∧
    let rhs := dynamicRhs g κ γ (η t) (ψ t) q primitive
    let rhsMean := (∫ z in (0 : ℝ)..spatialPeriod, rhs z) / spatialPeriod
    ∀ x,
      HasDerivAt (fun τ ↦ η τ x) (q x + γ * η t x * deriv (η t) x) t ∧
      HasDerivAt (fun τ ↦ ψ τ x) (rhs x - rhsMean) t

/-- A global solution is continuous in the Sobolev phase space and satisfies the
surface equations pointwise on its real lifts at all times. -/
def IsGlobalSolution {s : ℝ} (depth : Depth) (g κ γ : ℝ)
    (initial : PhaseSpace s) (u : ℝ → PhaseSpace s) : Prop :=
  u 0 = initial ∧ Continuous u ∧
  ∃ η ψ : ℝ → ℝ → ℝ, ∀ t : ℝ,
    IsPhaseLift (u t).1 (η t) ∧ IsPhaseLift (u t).2 (ψ t) ∧
    SatisfiesSurfaceEquationsAt depth g κ γ η ψ t

/-- Berti's Problem P₂,₁. Fix positive gravity, a finite or infinite depth, and
any constant vorticity. Does almost every positive surface tension admit a global solution for every
sufficiently small initial datum of sufficiently high Sobolev regularity?
The local uniqueness in Theorem 2.1 identifies a global solution with the
almost-global solution on its interval of existence. -/
@[category research open, question, AMS 35 76]
theorem global_existence (depth : Depth) (g γ : ℝ) (hg : 0 < g) :
    ∀ᵐ κ : ℝ ∂(volume.restrict (Set.Ioi 0)),
      ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s ≥ s₀, ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ initial : PhaseSpace s, phaseNorm initial < ε₀ →
          ∃ u, IsGlobalSolution depth g κ γ initial u := by
  sorry

end SpacePeriodicWaterWaves
