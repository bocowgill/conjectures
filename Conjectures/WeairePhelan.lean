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
public import TauCeti.Analysis.BoundedVariation.Perimeter

/-!
# Periodic Weaire–Phelan optimality

In the periodic part of Kelvin's foam problem, the cells have unit volume and repeat under
translations by a full-rank lattice. If there are $k$ cells modulo translations, integrating
the partition identity over a fundamental domain gives lattice covolume $k$.
Half the sum of the $k$ cell perimeters counts each interface once. Dividing this by $k$
gives interface area per unit volume.

The open question asks whether the curved Weaire–Phelan foam attains the least density
over all such periodic partitions. The reference partition consists of the eight lifted
chambers with period lattice $2\mathbb{Z}^3$ in Jeong's paper. Jeong specifies the curved
interfaces by the unique zero of the material-gauge residual in the closed ball of radius
$10^{-7}$ about the paper's exact welded center. The comparison predicate below takes a
partition as input. Its intended application is to that exact reference partition, whose
construction in Lean is a separate part of the formalization.

* [Physics Commons PC-542, *Kelvin's equal-volume minimum-area foam
  problem*](https://openrsi.foundation/openrsi-physics/commons/p/PC-000542/)
* [Jeong, *Existence and Quantitative Local Minimality of the Weaire–Phelan Foam on a Fixed Cubic
  Torus*, v2](https://hexagonmath.org/2612.02396v2)
-/

@[expose] public section

namespace WeairePhelan

open MeasureTheory
open scoped ENNReal

/-- Three-dimensional Euclidean space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The period vector with integer coordinates `z` in the lattice basis `b`. -/
noncomputable def periodVector (b : Module.Basis (Fin 3) ℝ Space) (z : Fin 3 → ℤ) : Space :=
  ∑ i : Fin 3, (z i : ℝ) • b i

/-- If the closed cell lifts cover space, their interiors are pairwise disjoint,
and their frontiers have zero volume, the indexed translates partition space almost
everywhere. This permits the coning construction to use closed cells. -/
@[category API, AMS 28 49 52]
theorem ae_unique_translate_of_frontier_null {k : ℕ}
    (b : Module.Basis (Fin 3) ℝ Space) (cell : Fin k → Set Space)
    (cover : ∀ x : Space, ∃ p : Fin k × (Fin 3 → ℤ), x - periodVector b p.2 ∈ cell p.1)
    (disjointInteriors : Pairwise
      (fun p q : Fin k × (Fin 3 → ℤ) ↦ Disjoint
        {x | x - periodVector b p.2 ∈ interior (cell p.1)}
        {x | x - periodVector b q.2 ∈ interior (cell q.1)}))
    (nullFrontier : ∀ i, volume (frontier (cell i)) = 0) :
    ∀ᵐ x ∂(volume : Measure Space),
      ∃! p : Fin k × (Fin 3 → ℤ), x - periodVector b p.2 ∈ cell p.1 := by
  have avoid (p : Fin k × (Fin 3 → ℤ)) :
      ∀ᵐ x ∂(volume : Measure Space), x - periodVector b p.2 ∉ frontier (cell p.1) := by
    have h : ∀ᵐ x ∂(volume : Measure Space), x ∉ frontier (cell p.1) := by
      rw [ae_iff]
      simpa using nullFrontier p.1
    have preserve := measurePreserving_add_right (volume : Measure Space) (-periodVector b p.2)
    simpa only [sub_eq_add_neg] using preserve.quasiMeasurePreserving.ae h
  filter_upwards [ae_all_iff.2 avoid] with x hx
  obtain ⟨p, hp⟩ := cover x
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (disjointInteriors hne)
    ((mem_interior_iff_notMem_frontier hq).2 (hx q))
    ((mem_interior_iff_notMem_frontier hp).2 (hx p))

/-- A locally finite periodic partition, presented by a lattice basis and one bounded cell
from each of the `k` translation classes. The indexed translates partition space almost everywhere.
Keeping the translates distinct retains interfaces between copies of the same cell. -/
structure PeriodicPartition (k : ℕ) where
  /-- The number of cells per period is positive. -/
  cellCount_pos : 0 < k
  /-- A real basis whose integer span is the period lattice. -/
  basis : Module.Basis (Fin 3) ℝ Space
  /-- Representatives of the cells in Euclidean space. -/
  cell : Fin k → Set Space
  /-- The cell representatives are measurable. -/
  measurable_cell : ∀ i, MeasurableSet (cell i)
  /-- The cell representatives are bounded, giving a locally finite family of translates. -/
  bounded_cell : ∀ i, Bornology.IsBounded (cell i)
  /-- Each representative has unit volume. -/
  volume_cell : ∀ i, volume (cell i) = 1
  /-- Each representative has finite global De Giorgi perimeter. -/
  perimeter_cell_lt_top : ∀ i, TauCeti.perimeter volume ⊤ (cell i) < ⊤
  /-- Almost every point belongs to exactly one indexed translate. -/
  ae_unique_translate : ∀ᵐ x ∂(volume : Measure Space),
    ∃! p : Fin k × (Fin 3 → ℤ), x - periodVector basis p.2 ∈ cell p.1

/-- The interface area per unit volume, counting each shared interface once. -/
noncomputable def interfaceAreaDensity {k : ℕ} (P : PeriodicPartition k) : ℝ≥0∞ :=
  (∑ i : Fin k, TauCeti.perimeter volume ⊤ (P.cell i)) / (2 * (k : ℝ≥0∞))

/-- The comparison in periodic Weaire–Phelan optimality, applied to a reference partition.
Competitors may use any full-rank lattice and any number of cells per period. -/
def IsPeriodicPerimeterMinimizer {k : ℕ} (P : PeriodicPartition k) : Prop :=
  ∀ (m : ℕ) (Q : PeriodicPartition m), interfaceAreaDensity P ≤ interfaceAreaDensity Q

end WeairePhelan
