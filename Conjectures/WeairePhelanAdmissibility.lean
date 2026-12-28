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

public import Conjectures.WeairePhelan
public import Conjectures.WeairePhelanCells
public import FormalConjecturesUtil

import TauCeti.Analysis.BoundedVariation.MinkowskiContent
import TauCeti.MeasureTheory.Covering.PackingNumber
import TauCeti.Topology.Frontier

/-!
# Admissibility of the lifted Weaire–Phelan chambers

Bounded Lipschitz parametrizations of the faces give zero frontier volume and finite
perimeter. The constructor uses these estimates to pass from the geometric partition by
closed chambers to the almost-everywhere formulation of the periodic comparison.

For the intended chambers, the face parametrizations, equal volumes, and geometric
partition are supplied by the analytic construction in Jeong's Goal A.

* [Jeong, *Existence and Quantitative Local Minimality of the Weaire–Phelan
  Foam on a Fixed Cubic Torus*, v2, §2](https://hexagonmath.org/2612.02396v2)
-/

@[expose] public section

namespace WeairePhelan

open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A bounded Lipschitz surface patch has tubular volume at most a constant times its radius. -/
@[category API, AMS 28 52]
private theorem volume_thickening_image_le_mul {s : Set Plane} (hs : Bornology.IsBounded s)
    {f : Plane → Space} {L : ℝ≥0} (hf : LipschitzOnWith L f s) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → volume (thickening ε (f '' s)) ≤ K * ENNReal.ofReal ε := by
  classical
  let M := volume (cthickening 1 s)
  have hM : M ≠ ∞ := hs.cthickening.measure_lt_top.ne
  let B : ℝ≥0∞ := ENNReal.ofReal ((16 / 3) * (1 + (L : ℝ)) ^ 3)
  refine ⟨M * B, ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top, ?_⟩
  intro ε hε hε₁
  let e : ℝ≥0 := ⟨ε, hε.le⟩
  let m : ℝ≥0∞ := ENNReal.ofReal (ε / 2) ^ 2 * ENNReal.ofReal Real.pi
  have hm : m ≠ 0 := by positivity
  have hthick : volume (cthickening (e / 2) s) ≤ M :=
    measure_mono (cthickening_mono (by change ε / 2 ≤ 1; linarith) s)
  obtain ⟨N, hNs, hcover, -, hNcard⟩ :=
    TauCeti.exists_finset_isCover_pairwiseDisjoint_closedBall
      (μ := volume) (A := s) (ε := e) (m := m)
      (fun x _ ↦ by rw [EuclideanSpace.volume_closedBall_fin_two]; rfl)
      hm ((hthick.trans_lt hM.lt_top).ne)
  let r := (1 + (L : ℝ)) * ε
  have hsub : thickening ε (f '' s) ⊆ ⋃ c ∈ N, ball (f c) r := by
    intro x hx
    obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := mem_thickening_iff.mp hx
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.mp (hcover.subset_iUnion_closedBall hy)
    refine mem_iUnion₂.mpr ⟨c, hc, mem_ball.mpr ?_⟩
    have hdist := hf.dist_le_mul y hy c (hNs hc)
    have hL : 0 ≤ (L : ℝ) := L.coe_nonneg
    have hyc' : dist y c ≤ ε := mem_closedBall.mp hyc
    calc
      dist x (f c) ≤ dist x (f y) + dist (f y) (f c) := dist_triangle ..
      _ < ε + (L : ℝ) * ε := add_lt_add_of_lt_of_le hxy
        (hdist.trans (mul_le_mul_of_nonneg_left hyc' hL))
      _ = r := by dsimp [r]; ring
  have hball (c : Plane) : volume (ball (f c) r) = m * (B * ENNReal.ofReal ε) := by
    rw [EuclideanSpace.volume_ball_fin_three]
    have hr : 0 ≤ r := by dsimp [r]; positivity
    dsimp [m, B]
    rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_pow (by positivity : 0 ≤ ε / 2)]
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [r]
    ring
  calc
    volume (thickening ε (f '' s)) ≤ volume (⋃ c ∈ N, ball (f c) r) := measure_mono hsub
    _ ≤ ∑ c ∈ N, volume (ball (f c) r) := measure_biUnion_finset_le N _
    _ = (N.card : ℝ≥0∞) * m * (B * ENNReal.ofReal ε) := by
      simp_rw [hball, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ M * B * ENNReal.ofReal ε := by
      rw [mul_assoc M]
      gcongr
      exact hNcard.trans hthick

/-- The open shell of a chamber lies in the same thickening of its frontier. -/
@[category API, AMS 52 54]
private theorem thickening_diff_subset_thickening_frontier {s : Set Space} (ε : ℝ) :
    thickening ε s \ s ⊆ thickening ε (frontier s) := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx.1
  have hxball : x ∈ ball x ε := mem_ball_self ((dist_nonneg : 0 ≤ dist x y).trans_lt hxy)
  have hyball : y ∈ ball x ε := mem_ball.mpr (dist_comm x y ▸ hxy)
  obtain ⟨z, hzb, hz⟩ := (convex_ball x ε).isPreconnected.inter_frontier_nonempty
    ⟨y, hyball, hy⟩ ⟨x, hxball, hx.2⟩
  exact mem_thickening_iff.mpr ⟨z, hz, dist_comm z x ▸ mem_ball.mp hzb⟩

/-- Finite bounded Lipschitz face charts give a null frontier and finite perimeter. -/
@[category API, AMS 28 49 52]
theorem null_frontier_and_perimeter_lt_top_of_face_charts {s : Set Space} (hs : IsClosed s)
    {ι : Type*} [Fintype ι] {D : ι → Set Plane} {f : ι → Plane → Space} {L : ι → ℝ≥0}
    (hD : ∀ i, Bornology.IsBounded (D i)) (hf : ∀ i, LipschitzOnWith (L i) (f i) (D i))
    (hfrontier : frontier s ⊆ ⋃ i, (f i) '' D i) :
    volume (frontier s) = 0 ∧ TauCeti.perimeter volume ⊤ s < ∞ := by
  choose K hK hbound using fun i ↦ volume_thickening_image_le_mul (hD i) (hf i)
  let A := ∑ i, K i
  have hA : A ≠ ∞ := ENNReal.sum_ne_top.mpr (fun i _ ↦ hK i)
  have hbound' (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
      volume (thickening ε (frontier s)) ≤ A * ENNReal.ofReal ε := by
    calc
      _ ≤ volume (thickening ε (⋃ i, f i '' D i)) :=
        measure_mono (thickening_subset_of_subset ε hfrontier)
      _ = volume (⋃ i, thickening ε (f i '' D i)) := by rw [thickening_iUnion]
      _ ≤ ∑ i, volume (thickening ε (f i '' D i)) := measure_iUnion_fintype_le volume _
      _ ≤ ∑ i, K i * ENNReal.ofReal ε := Finset.sum_le_sum (fun i _ ↦ hbound i ε hε hε₁)
      _ = A * ENNReal.ofReal ε := (Finset.sum_mul ..).symm
  have hεevent : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds zero_lt_one : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < 1).filter_mono nhdsWithin_le_nhds]
      with ε hε hε₁
    exact ⟨hε, hε₁.le⟩
  constructor
  · refine le_antisymm ?_ bot_le
    have hεlim : Tendsto (fun ε : ℝ ↦ A * ENNReal.ofReal ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hεzero : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id'.mpr nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_ofReal hεzero) (Or.inr hA)
    exact ge_of_tendsto hεlim (hεevent.mono fun ε ⟨hε, hε₁⟩ ↦
      (measure_mono (self_subset_thickening hε _)).trans (hbound' ε hε hε₁))
  · have hperim := TauCeti.perimeter_closure_le_liminf_measure_thickening_sdiff_div
      (μ := (volume : Measure Space)) ⊤ s
    simp only [hs.closure_eq, TopologicalSpace.Opens.coe_top, inter_univ] at hperim
    refine (hperim.trans (liminf_le_of_frequently_le' (hεevent.mono ?_).frequently)).trans_lt
      hA.lt_top
    intro ε hε
    exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hε.1).ne' ENNReal.ofReal_ne_top).2
      ((measure_mono (thickening_diff_subset_thickening_frontier ε)).trans (hbound' ε hε.1 hε.2))

/-- Twice the standard coordinate basis generates the cubic period lattice. -/
noncomputable def cubicPeriodBasis : Module.Basis (Fin 3) ℝ Space :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.unitsSMul fun _ ↦
    Units.mk0 2 (by norm_num)

/-- In the cubic period basis, translation coordinates are twice the integer coordinates. -/
@[category API, AMS 52]
theorem periodVector_cubicPeriodBasis (z : Fin 3 → ℤ) :
    periodVector cubicPeriodBasis z = WithLp.toLp 2 (fun j ↦ 2 * (z j : ℝ)) := by
  have hb (i : Fin 3) : cubicPeriodBasis i = (2 : ℝ) • EuclideanSpace.single i 1 := by
    rw [cubicPeriodBasis, Module.Basis.unitsSMul_apply]
    change (2 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ i = _
    rw [EuclideanSpace.basisFun_apply]
  ext j
  let proj : Space →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 3 ↦ ℝ) j
  change proj (∑ i, (z i : ℝ) • cubicPeriodBasis i) = 2 * (z j : ℝ)
  rw [map_sum]
  simp only [map_smul, hb, proj, PiLp.projₗ_apply, PiLp.single_apply, smul_eq_mul,
    mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [mul_comm]

/-- The coned chambers give an admissible eight-cell partition when the face images
are compact, the lifted chambers have unit volume and tile with disjoint interiors,
and their frontiers are covered by bounded Lipschitz face charts. -/
noncomputable def periodicPartitionOfLiftedChambers
    (baseFace : Fin 3 → Set Space) (hcompact : ∀ f, IsCompact (baseFace f))
    (hvolume : ∀ i, volume (liftedChamber baseFace i) = 1)
    (hcharts : ∀ i, ∃ (n : ℕ) (D : Fin n → Set Plane) (f : Fin n → Plane → Space)
      (L : Fin n → ℝ≥0), (∀ j, Bornology.IsBounded (D j)) ∧
        (∀ j, LipschitzOnWith (L j) (f j) (D j)) ∧
        frontier (liftedChamber baseFace i) ⊆ ⋃ j, f j '' D j)
    (hcover : ∀ x : Space, ∃ p : Fin 8 × (Fin 3 → ℤ),
      x - WithLp.toLp 2 (fun j ↦ 2 * (p.2 j : ℝ)) ∈ liftedChamber baseFace p.1)
    (hdisjoint : Pairwise (fun p q : Fin 8 × (Fin 3 → ℤ) ↦ Disjoint
      {x | x - WithLp.toLp 2 (fun j ↦ 2 * (p.2 j : ℝ)) ∈ interior (liftedChamber baseFace p.1)}
      {x | x - WithLp.toLp 2 (fun j ↦ 2 * (q.2 j : ℝ)) ∈ interior (liftedChamber baseFace q.1)})) :
    PeriodicPartition 8 := by
  have hboundary (i : Fin 8) :
      volume (frontier (liftedChamber baseFace i)) = 0 ∧
        TauCeti.perimeter volume ⊤ (liftedChamber baseFace i) < ∞ := by
    obtain ⟨n, D, f, L, hD, hf, hfrontier⟩ := hcharts i
    exact null_frontier_and_perimeter_lt_top_of_face_charts
      (isCompact_liftedChamber baseFace hcompact i).isClosed hD hf hfrontier
  refine {
    cellCount_pos := by decide
    basis := cubicPeriodBasis
    cell := liftedChamber baseFace
    measurable_cell := measurableSet_liftedChamber baseFace hcompact
    bounded_cell := isBounded_liftedChamber baseFace hcompact
    volume_cell := hvolume
    perimeter_cell_lt_top := fun i ↦ (hboundary i).2
    ae_unique_translate := ae_unique_translate_of_frontier_null cubicPeriodBasis
      (liftedChamber baseFace) ?_ ?_ (fun i ↦ (hboundary i).1)
  }
  · simpa only [periodVector_cubicPeriodBasis] using hcover
  · simpa only [periodVector_cubicPeriodBasis] using hdisjoint

end WeairePhelan
