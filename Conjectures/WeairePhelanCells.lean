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
# Lifted Weaire–Phelan chambers from their three face representatives

The site data, signed-permutation action, and coning construction follow the
labelled complex and chamber realization in Jeong's Goal A. The three face
images are inputs to the construction.

* [Jeong, *Existence and Quantitative Local Minimality of the Weaire–Phelan
  Foam on a Fixed Cubic Torus*, v2](https://hexagonmath.org/2612.02396v2)
-/

@[expose] public section

namespace WeairePhelan

local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- A point whose coordinates are recorded in quarter units. -/
abbrev QuarterPoint := Fin 3 → ℤ

/-- The eight sites in the order of Jeong's labelled complex. -/
def chamberSite (i : Fin 8) : QuarterPoint :=
  ![![0, 0, 0], ![4, 4, 4], ![2, 0, 4], ![6, 0, 4],
    ![4, 2, 0], ![4, 6, 0], ![0, 4, 2], ![0, 4, 6]] i

/-- The two lifted sites of each representative face. Face 3 uses the lift of
site 3 with first coordinate `-1/2`. -/
def faceSideSite (f : Fin 3) (second : Bool) : QuarterPoint :=
  if second then ![chamberSite 2, chamberSite 6, chamberSite 2] f
  else ![chamberSite 0, chamberSite 2, ![-2, 0, 4]] f

/-- The 48 signed permutations, indexed by a coordinate permutation and a
three-bit reflection mask. -/
abbrev FaceSymmetry := Fin 6 × Fin 8

/-- The three even coordinate permutations, followed by the three transpositions. -/
def coordinatePermutation (p : Fin 6) (j : Fin 3) : Fin 3 :=
  (![![0, 1, 2], ![1, 2, 0], ![2, 0, 1], ![1, 0, 2], ![2, 1, 0], ![0, 2, 1]] p) j

/-- Apply the signed permutation and the parity-dependent shift to a coordinate. -/
def applyCoordinate {A : Type*} [Neg A] [Add A] [Zero A]
    (halfPeriod : A) (g : FaceSymmetry) (x : Fin 3 → A) (j : Fin 3) : A :=
  (if g.2.val.testBit j.val then -x (coordinatePermutation g.1 j)
    else x (coordinatePermutation g.1 j)) +
    if 3 ≤ g.1.val then halfPeriod else 0

/-- The affine action in quarter units. An odd coordinate permutation adds
one physical unit in each coordinate. -/
def actOnQuarterPoint (g : FaceSymmetry) (x : QuarterPoint) : QuarterPoint :=
  applyCoordinate 4 g x

/-- The residue of a quarter-unit point modulo the physical period two. -/
def periodResidue (q : QuarterPoint) : QuarterPoint :=
  fun j ↦ q j % 8

/-- The chosen chamber site is congruent to an incident site of the moved face
under the period lattice `2ℤ³`. -/
def IsIncident (i : Fin 8) (f : Fin 3) (g : FaceSymmetry) (second : Bool) : Prop :=
  periodResidue (actOnQuarterPoint g (faceSideSite f second)) = periodResidue (chamberSite i)

instance (i : Fin 8) (f : Fin 3) (g : FaceSymmetry) (second : Bool) :
    Decidable (IsIncident i f g second) := by
  unfold IsIncident
  infer_instance

/-- Convert quarter units to physical coordinates. -/
noncomputable def toPhysicalPoint (q : QuarterPoint) : Space :=
  WithLp.toLp 2 (fun j ↦ (q j : ℝ) / 4)

/-- The same affine action in physical coordinates. -/
noncomputable def actOnSpace (g : FaceSymmetry) (x : Space) : Space :=
  WithLp.toLp 2 (applyCoordinate 1 g (fun j ↦ x j))

private theorem continuous_actOnSpace (g : FaceSymmetry) : Continuous (actOnSpace g) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  have hj := PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) (coordinatePermutation g.1 j)
  have hshift : Continuous fun _ : Space ↦ (if 3 ≤ g.1.val then (1 : ℝ) else 0) :=
    continuous_const
  by_cases h : g.2.val.testBit j.val = true
  · simp only [applyCoordinate, ite_eq_left h]
    exact continuous_add.comp ((continuous_neg.comp hj).prodMk hshift)
  · simp only [applyCoordinate, ite_eq_right h]
    exact continuous_add.comp (hj.prodMk hshift)

/-- Move a face and translate it so its incident site agrees with the specified
chamber lift. When `IsIncident` holds, the translation is by a period vector. -/
noncomputable def liftFace (baseFace : Set Space) (i : Fin 8) (f : Fin 3)
    (g : FaceSymmetry) (second : Bool) : Set Space :=
  (fun x ↦ actOnSpace g x +
    toPhysicalPoint (chamberSite i - actOnQuarterPoint g (faceSideSite f second))) '' baseFace

/-- Each incident face is shifted by a vector in the lattice `2ℤ³`. -/
@[category API, AMS 52]
theorem liftFace_period_shift (baseFace : Set Space) (i : Fin 8) (f : Fin 3)
    (g : FaceSymmetry) (second : Bool) (h : IsIncident i f g second) :
    ∃ z : Fin 3 → ℤ,
      liftFace baseFace i f g second =
        (fun x ↦ actOnSpace g x + WithLp.toLp 2 (fun j ↦ 2 * (z j : ℝ))) '' baseFace := by
  have hdiv (j : Fin 3) : 8 ∣ chamberSite i j - actOnQuarterPoint g (faceSideSite f second) j :=
    Int.ModEq.dvd (congrFun h j)
  choose z hz using hdiv
  have hshift : toPhysicalPoint (chamberSite i - actOnQuarterPoint g (faceSideSite f second)) =
      WithLp.toLp 2 (fun j ↦ 2 * (z j : ℝ)) := by
    ext j
    change ((chamberSite i j - actOnQuarterPoint g (faceSideSite f second) j : ℤ) : ℝ) / 4 =
      2 * (z j : ℝ)
    rw [hz j]
    push_cast
    ring
  exact ⟨z, by simp [liftFace, hshift]⟩

/-- The union of the closed segments from a site to the points of a face. -/
noncomputable def coneFrom (site : Space) (face : Set Space) : Set Space :=
  (fun p : ℝ × Space ↦ site + p.1 • (p.2 - site)) '' (Set.Icc (0 : ℝ) 1 ×ˢ face)

/-- Reconstruct the chamber by coning its lifted incident faces from its site.
The union retains every image of the representative faces under the symmetry action. -/
noncomputable def liftedChamber (baseFace : Fin 3 → Set Space) (i : Fin 8) : Set Space :=
  ⋃ (f : Fin 3) (g : FaceSymmetry) (second : Bool),
    if IsIncident i f g second then
      coneFrom (toPhysicalPoint (chamberSite i)) (liftFace (baseFace f) i f g second)
    else ∅

/-- Compact representative faces give a compact lifted chamber. -/
@[category API, AMS 52]
theorem isCompact_liftedChamber (baseFace : Fin 3 → Set Space)
    (h : ∀ f, IsCompact (baseFace f)) (i : Fin 8) : IsCompact (liftedChamber baseFace i) := by
  have hunit : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hcone (z : Space) : Continuous (fun p : ℝ × Space ↦ z + p.1 • (p.2 - z)) :=
    continuous_const.add (continuous_fst.smul (continuous_snd.sub continuous_const))
  refine isCompact_iUnion fun f ↦ isCompact_iUnion fun g ↦ isCompact_iUnion fun second ↦ ?_
  split
  · exact (hunit.prod ((h f).image ((continuous_actOnSpace g).add continuous_const))).image (hcone _)
  · exact isCompact_empty

/-- A chamber reconstructed from compact faces is measurable. -/
@[category API, AMS 28 52]
theorem measurableSet_liftedChamber (baseFace : Fin 3 → Set Space)
    (h : ∀ f, IsCompact (baseFace f)) (i : Fin 8) : MeasurableSet (liftedChamber baseFace i) :=
  (isCompact_liftedChamber baseFace h i).isClosed.measurableSet

/-- A chamber reconstructed from compact faces is bounded. -/
@[category API, AMS 52]
theorem isBounded_liftedChamber (baseFace : Fin 3 → Set Space)
    (h : ∀ f, IsCompact (baseFace f)) (i : Fin 8) :
    Bornology.IsBounded (liftedChamber baseFace i) :=
  (isCompact_liftedChamber baseFace h i).isBounded

/-- The midpoint between the two lifted sites of a representative face. -/
def faceMidpoint (f : Fin 3) : QuarterPoint :=
  fun j ↦ (faceSideSite f false j + faceSideSite f true j) / 2

/-- Midpoint classes of the faces in one symmetry orbit. -/
def faceMidpointOrbit (f : Fin 3) : Finset QuarterPoint :=
  Finset.univ.image (fun g : FaceSymmetry ↦ periodResidue (actOnQuarterPoint g (faceMidpoint f)))

/-- Midpoint classes of all incident faces of the chosen chamber. -/
def chamberFaceMidpoints (i : Fin 8) : Finset QuarterPoint :=
  ((Finset.univ : Finset (Fin 3 × FaceSymmetry × Bool)).filter
    (fun p ↦ IsIncident i p.1 p.2.1 p.2.2)).image
    (fun p ↦ periodResidue (actOnQuarterPoint p.2.1 (faceMidpoint p.1)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The three face orbits have sizes 24, 24 and 6. -/
@[category API, AMS 52]
theorem card_faceMidpointOrbit : ∀ f : Fin 3, (faceMidpointOrbit f).card = ![24, 24, 6] f := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The first two chambers meet twelve faces each and the other six meet fourteen. -/
@[category API, AMS 52]
theorem card_chamberFaceMidpoints :
    ∀ i : Fin 8, (chamberFaceMidpoints i).card = if i.val < 2 then 12 else 14 := by
  decide +kernel

end WeairePhelan
