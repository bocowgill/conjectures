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

public import Conjectures.SixNoteHomometry

/-!
# The least order with a six-note homometric triple

Three six-note pitch-class sets are homometric when their cyclic interval counts agree.
Here the three sets must represent distinct classes under transposition and inversion.
The least positive tuning order admitting such a triple is $16$.

For the broader classification problem, see

* [Erickson and Jones, *Homometric subsets of $\mathbb{Z}_n$ with cardinality 5*,
  Problem 5.2](https://arxiv.org/html/2412.08997v4#S5.Thmthm2)
-/

@[expose] public section

namespace SixNoteHomometry

/-- Three six-note chords have identical cyclic interval counts and are pairwise distinct up to
transposition and inversion. -/
def HasHomometricTriple (n : ℕ) : Prop :=
  ∃ A B C : Finset (ZMod n), A.card = 6 ∧ B.card = 6 ∧ C.card = 6 ∧
    Homometric A B ∧ Homometric A C ∧
    ¬ DihedralEquivalent A B ∧ ¬ DihedralEquivalent A C ∧ ¬ DihedralEquivalent B C

/-- The three chords form a homometric triple in 16-tone equal temperament. To play them,
take C as pitch class 0 and use 16 equal steps per octave. -/
@[category test, AMS 5]
theorem homometric_triple_sixteen : HasHomometricTriple 16 := by
  refine ⟨{0, 1, 2, 4, 6, 9}, {0, 1, 2, 4, 9, 14}, {0, 1, 3, 5, 7, 8}, ?_⟩
  unfold Homometric DihedralEquivalent
  decide +kernel

private theorem dihedralEquivalent_symm {n : ℕ} {A B : Finset (ZMod n)}
    (h : DihedralEquivalent A B) : DihedralEquivalent B A := by
  rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact Or.inl ⟨-t, by rw [Finset.image_image]; simp⟩
  · exact Or.inr ⟨t, by rw [Finset.image_image]; simp⟩

private theorem dihedralEquivalent_trans {n : ℕ} {A B C : Finset (ZMod n)}
    (h : DihedralEquivalent A B) (h' : DihedralEquivalent B C) : DihedralEquivalent A C := by
  rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> rcases h' with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · refine Or.inl ⟨u + t, ?_⟩
    rw [Finset.image_image]
    congr 1
    ext x
    dsimp
    abel
  · refine Or.inr ⟨u - t, ?_⟩
    rw [Finset.image_image]
    congr 1
    ext x
    dsimp
    abel
  · refine Or.inr ⟨u + t, ?_⟩
    rw [Finset.image_image]
    congr 1
    ext x
    dsimp
    abel
  · refine Or.inl ⟨u - t, ?_⟩
    rw [Finset.image_image]
    congr 1
    ext x
    dsimp
    abel

private theorem card_eq_of_dihedralEquivalent {n : ℕ} {A B : Finset (ZMod n)}
    (h : DihedralEquivalent A B) : A.card = B.card := by
  rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact (Finset.card_image_of_injective _ (add_right_injective t)).symm
  · exact (Finset.card_image_of_injective _ (Equiv.subLeft t).injective).symm

private theorem homometric_of_dihedralEquivalent {n : ℕ} {A B : Finset (ZMod n)}
    (h : DihedralEquivalent A B) : Homometric A B := by
  intro d
  unfold intervalCount
  rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · apply Finset.card_equiv ((Equiv.addLeft t).prodCongr (Equiv.addLeft t))
    intro p
    simp [Equiv.prodCongr_apply, add_sub_add_left_eq_sub]
  · apply Finset.card_equiv
      ((Equiv.prodComm (ZMod n) (ZMod n)).trans
        ((Equiv.subLeft t).prodCongr (Equiv.subLeft t)))
    intro p
    simp [Equiv.prodCongr_apply, Equiv.subLeft_apply, Finset.mem_image, sub_sub_sub_cancel_left,
      and_comm]

-- Only images with a zero pitch need to be considered.
private def normalizedOrbit {n : ℕ} (A : Finset (ZMod n)) : Finset (Finset (ZMod n)) :=
  A.biUnion fun a ↦ {A.image (fun x ↦ x - a), A.image (fun x ↦ a - x)}

private theorem mem_normalizedOrbit {n : ℕ} {A B : Finset (ZMod n)} :
    B ∈ normalizedOrbit A ↔ 0 ∈ B ∧ DihedralEquivalent A B := by
  simp only [normalizedOrbit, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, rfl | rfl⟩
    · refine ⟨Finset.mem_image.mpr ⟨a, ha, sub_self _⟩, Or.inl ⟨-a, ?_⟩⟩
      simp [sub_eq_add_neg, add_comm]
    · exact ⟨Finset.mem_image.mpr ⟨a, ha, sub_self _⟩, Or.inr ⟨a, rfl⟩⟩
  · rintro ⟨h0, ⟨t, rfl⟩ | ⟨t, rfl⟩⟩
    · obtain ⟨a, ha, h⟩ := Finset.mem_image.mp h0
      refine ⟨a, ha, Or.inl ?_⟩
      rw [eq_neg_of_add_eq_zero_left h]
      simp [sub_eq_add_neg, add_comm]
    · obtain ⟨a, ha, h⟩ := Finset.mem_image.mp h0
      exact ⟨a, ha, Or.inr (by rw [sub_eq_zero.mp h])⟩

-- Use lists of natural residues for the finite computation.
private def chordOf (n : ℕ) (xs : List ℕ) : Finset (ZMod n) :=
  (xs.map (fun x : ℕ ↦ (x : ZMod n))).toFinset

private def anchored (n : ℕ) : List (List ℕ) :=
  ((List.range' 1 (n - 1)).sublistsLen 5).map (0 :: ·)

private def chordCode (xs : List ℕ) : ℕ :=
  (xs.map (fun x ↦ 2 ^ x)).sum

private def isRepresentative (n : ℕ) (xs : List ℕ) : Bool :=
  let code := chordCode xs
  xs.all fun a ↦
    decide (code ≤ chordCode (xs.map fun x ↦ (x + n - a) % n)) &&
    decide (code ≤ chordCode (xs.map fun x ↦ (a + n - x) % n))

private def representatives (n : ℕ) : List (List ℕ) :=
  (anchored n).filter (isRepresentative n)

-- Each base-64 digit records one directed difference count.
private def intervalCode (n : ℕ) (xs : List ℕ) : ℕ :=
  (xs.map fun x ↦ (xs.map fun y ↦ 64 ^ ((x + n - y) % n)).sum).sum

private def checkMultiplicity (n : ℕ) : Bool :=
  let codes := (representatives n).map (intervalCode n)
  codes.all fun code ↦ decide (codes.count code ≤ 2)

private def chordSetCode {n : ℕ} (A : Finset (ZMod n)) : ℕ :=
  ∑ x ∈ A, 2 ^ x.val

private theorem chordOf_eq_image (n : ℕ) (xs : List ℕ) :
    chordOf n xs = xs.toFinset.image (fun x : ℕ ↦ (x : ZMod n)) := by
  ext x
  simp only [chordOf, List.mem_toFinset, List.mem_map, Finset.mem_image]

private theorem exists_anchored {n : ℕ} [NeZero n] {A : Finset (ZMod n)}
    (hcard : A.card = 6) (hzero : 0 ∈ A) :
    ∃ xs ∈ anchored n, chordOf n xs = A ∧ xs.Nodup ∧ ∀ x ∈ xs, x < n := by
  have hpos : 0 < n := NeZero.pos n
  let S := (A.erase 0).image ZMod.val
  let raw := (List.range' 1 (n - 1)).filter (fun x ↦ decide (x ∈ S))
  have hsub : raw.Sublist (List.range' 1 (n - 1)) := List.filter_sublist
  have hnd : raw.Nodup := (List.nodup_range').sublist hsub
  have hS : ∀ x ∈ S, x ∈ List.range' 1 (n - 1) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have h0 : a.val ≠ 0 := (ZMod.val_ne_zero a).mpr (Finset.mem_erase.mp ha).1
    have hlt := a.val_lt
    apply List.mem_range'.mpr
    refine ⟨a.val - 1, by omega, by simp; omega⟩
  have hraw : raw.toFinset = S := by
    ext x
    simp only [raw, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hx ↦ ⟨hS x hx, hx⟩⟩
  have hlen : raw.length = 5 := by
    rw [← List.toFinset_card_of_nodup hnd, hraw,
      Finset.card_image_of_injective _ (ZMod.val_injective n), Finset.card_erase_of_mem hzero, hcard]
  have hSimage : S.image (fun x : ℕ ↦ (x : ZMod n)) = A.erase 0 := by
    simp only [S, Finset.image_image, Function.comp_def, ZMod.natCast_zmod_val, Finset.image_id']
  refine ⟨0 :: raw, List.mem_map.mpr ⟨raw, List.mem_sublistsLen.mpr ⟨hsub, hlen⟩, rfl⟩,
    ?_, List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
  · rw [chordOf_eq_image, List.toFinset_cons, Finset.image_insert, hraw, hSimage, Nat.cast_zero,
      Finset.insert_erase hzero]
  · intro hx
    exact absurd (List.left_le_of_mem_range' (hsub.subset hx)) (by decide : ¬ 1 ≤ 0)
  · intro x hx
    rcases List.mem_cons.mp hx with h | h
    · simpa [h]
    · obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp (hsub.subset h)
      simp
      omega

private theorem val_cast_sub_mod {n x y : ℕ} (hy : y < n) :
    ((x : ZMod n) - (y : ZMod n)).val = (x + n - y) % n := by
  have hcast : ((x + n - y : ℕ) : ZMod n) = (x : ZMod n) - (y : ZMod n) := by
    rw [Nat.cast_sub (by omega : y ≤ x + n), Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [← hcast, ZMod.val_natCast]

private theorem cast_injOn {n : ℕ} [NeZero n] {xs : List ℕ}
    (hlt : ∀ x ∈ xs, x < n) : Set.InjOn (fun x : ℕ ↦ (x : ZMod n)) (↑xs.toFinset) := by
  intro x hx y hy hxy
  have hxyVal := congrArg ZMod.val hxy
  simpa only [ZMod.val_natCast_of_lt (hlt x (List.mem_toFinset.mp hx)),
    ZMod.val_natCast_of_lt (hlt y (List.mem_toFinset.mp hy))] using hxyVal

private theorem chordCode_image {n : ℕ} [NeZero n] {xs : List ℕ}
    (hnd : xs.Nodup) {f : ℕ → ZMod n} (hf : Set.InjOn f (↑xs.toFinset)) :
    chordSetCode (xs.toFinset.image f) = chordCode (xs.map fun x ↦ (f x).val) := by
  rw [chordSetCode, Finset.sum_image (fun x hx y hy h ↦ hf hx hy h), List.sum_toFinset _ hnd]
  simp only [chordCode, List.map_map, Function.comp_def]

private theorem representative_of_minimizer {n : ℕ} [NeZero n] {xs : List ℕ}
    (hnd : xs.Nodup) (hlt : ∀ x ∈ xs, x < n)
    (hmin : ∀ C ∈ normalizedOrbit (chordOf n xs), chordSetCode (chordOf n xs) ≤ chordSetCode C) :
    isRepresentative n xs = true := by
  have hcast := cast_injOn (n := n) hlt
  have hCode : chordSetCode (chordOf n xs) = chordCode xs := by
    rw [chordOf_eq_image, chordCode_image hnd hcast]
    have hm : xs.map (fun x : ℕ ↦ ((x : ZMod n)).val) = xs.map id :=
      List.map_congr_left (fun x hx ↦ ZMod.val_natCast_of_lt (hlt x hx))
    simpa only [List.map_id] using congrArg chordCode hm
  apply List.all_eq_true.mpr
  intro a ha
  have ha' : (a : ZMod n) ∈ chordOf n xs := by
    rw [chordOf_eq_image]
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr ha)
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · let C := (chordOf n xs).image (fun x ↦ x - (a : ZMod n))
    have hC : C ∈ normalizedOrbit (chordOf n xs) :=
      Finset.mem_biUnion.mpr ⟨_, ha', Finset.mem_insert_self _ _⟩
    have hCode' : chordSetCode C = chordCode (xs.map fun x ↦ (x + n - a) % n) := by
      have hcast' : Set.InjOn (fun x : ℕ ↦ (x : ZMod n) - a) (↑xs.toFinset) :=
        (sub_left_injective.injOn).comp hcast (fun _ _ ↦ Set.mem_univ _)
      dsimp only [C]
      rw [chordOf_eq_image, Finset.image_image, Function.comp_def, chordCode_image hnd hcast']
      congr 1
      rw [List.map_congr_left]
      exact fun x _ ↦ val_cast_sub_mod (hlt a ha)
    simpa only [hCode, hCode'] using hmin C hC
  · let C := (chordOf n xs).image (fun x ↦ (a : ZMod n) - x)
    have hC : C ∈ normalizedOrbit (chordOf n xs) :=
      Finset.mem_biUnion.mpr ⟨_, ha', Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    have hCode' : chordSetCode C = chordCode (xs.map fun x ↦ (a + n - x) % n) := by
      have hcast' : Set.InjOn (fun x : ℕ ↦ (a : ZMod n) - x) (↑xs.toFinset) :=
        (sub_right_injective.injOn).comp hcast (fun _ _ ↦ Set.mem_univ _)
      dsimp only [C]
      rw [chordOf_eq_image, Finset.image_image, Function.comp_def, chordCode_image hnd hcast']
      congr 1
      rw [List.map_congr_left]
      exact fun x hx ↦ val_cast_sub_mod (hlt x hx)
    simpa only [hCode, hCode'] using hmin C hC

-- Every chord has a minimum-code image containing zero.
private theorem exists_representative {n : ℕ} [NeZero n] {A : Finset (ZMod n)}
    (hA : A.card = 6) :
    ∃ xs ∈ representatives n, DihedralEquivalent A (chordOf n xs) ∧
      xs.Nodup ∧ ∀ x ∈ xs, x < n := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hne : (normalizedOrbit A).Nonempty :=
    ⟨A.image (fun x ↦ x - a), Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_insert_self _ _⟩⟩
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image (normalizedOrbit A) chordSetCode hne
  obtain ⟨hzero, hEquiv⟩ := mem_normalizedOrbit.mp hB
  obtain ⟨xs, hxs, hOf, hnd, hlt⟩ :=
    exists_anchored ((card_eq_of_dihedralEquivalent hEquiv).symm.trans hA) hzero
  have hmin' : ∀ C ∈ normalizedOrbit (chordOf n xs), chordSetCode (chordOf n xs) ≤ chordSetCode C := by
    rw [hOf]
    intro C hC
    obtain ⟨hC0, hBC⟩ := mem_normalizedOrbit.mp hC
    exact hmin _ (mem_normalizedOrbit.mpr ⟨hC0, dihedralEquivalent_trans hEquiv hBC⟩)
  exact ⟨xs, List.mem_filter.mpr ⟨hxs, representative_of_minimizer hnd hlt hmin'⟩,
    by simpa only [hOf] using hEquiv, hnd, hlt⟩

private theorem intervalCode_eq {n : ℕ} [NeZero n] (xs : List ℕ) (hnodup : xs.Nodup)
    (hbound : ∀ x ∈ xs, x < n) :
    intervalCode n xs = ∑ d : ZMod n, intervalCount (chordOf n xs) d * 64 ^ d.val := by
  let ys := xs.map (fun x : ℕ ↦ (x : ZMod n))
  have hys : ys.Nodup := hnodup.map_on fun x hx y hy h ↦ by
    simpa only [ZMod.val_natCast_of_lt (hbound x hx), ZMod.val_natCast_of_lt (hbound y hy)] using
      congrArg ZMod.val h
  have hcode :
      intervalCode n xs = (ys.map fun x ↦ (ys.map fun y ↦ 64 ^ (x - y).val).sum).sum := by
    simp only [intervalCode, ys, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro x _
    congr 1
    apply List.map_congr_left
    intro y hy
    rw [val_cast_sub_mod (hbound y hy)]
  rw [hcode, ← List.sum_toFinset _ hys]
  calc
    (∑ x ∈ ys.toFinset, (ys.map fun y ↦ 64 ^ (x - y).val).sum) =
        ∑ p ∈ ys.toFinset ×ˢ ys.toFinset, 64 ^ (p.1 - p.2).val := by
      rw [Finset.sum_product]
      exact Finset.sum_congr rfl fun x _ ↦ (List.sum_toFinset _ hys).symm
    _ = ∑ d : ZMod n, ∑ p ∈ (ys.toFinset ×ˢ ys.toFinset).filter
        (fun p ↦ p.1 - p.2 = d), 64 ^ d.val := by
      exact (Finset.sum_fiberwise' _ (fun p : ZMod n × ZMod n ↦ p.1 - p.2)
        (fun d ↦ 64 ^ d.val)).symm
    _ = _ := by simp [intervalCount, chordOf, ys, Finset.sum_const]

private theorem intervalCode_eq_of_homometric {n : ℕ} [NeZero n]
    {xs ys : List ℕ} (hx : xs.Nodup) (hlx : ∀ x ∈ xs, x < n)
    (hy : ys.Nodup) (hly : ∀ y ∈ ys, y < n)
    (h : Homometric (chordOf n xs) (chordOf n ys)) :
    intervalCode n xs = intervalCode n ys := by
  rw [intervalCode_eq xs hx hlx, intervalCode_eq ys hy hly]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [h d]

private theorem no_triple_of_checkMultiplicity {n : ℕ} [NeZero n]
    (hBound : checkMultiplicity n = true) : ¬ HasHomometricTriple n := by
  rintro ⟨A, B, C, hA, hB, hC, hAB, hAC, dAB, dAC, dBC⟩
  obtain ⟨xs, hxs, eA, ndx, ltx⟩ := exists_representative hA
  obtain ⟨ys, hys, eB, ndy, lty⟩ := exists_representative hB
  obtain ⟨zs, hzs, eC, ndz, ltz⟩ := exists_representative hC
  have reflectDistinct {X Y : Finset (ZMod n)} {us vs : List ℕ}
      (eX : DihedralEquivalent X (chordOf n us))
      (eY : DihedralEquivalent Y (chordOf n vs))
      (dXY : ¬ DihedralEquivalent X Y) : us ≠ vs := by
    intro hXY
    subst vs
    exact dXY (dihedralEquivalent_trans eX (dihedralEquivalent_symm eY))
  have dxy := reflectDistinct eA eB dAB
  have dxz := reflectDistinct eA eC dAC
  have dyz := reflectDistinct eB eC dBC
  have homAB : Homometric (chordOf n ys) (chordOf n xs) := by
    intro d
    exact (homometric_of_dihedralEquivalent eB d).symm.trans
      ((hAB d).symm.trans (homometric_of_dihedralEquivalent eA d))
  have homAC : Homometric (chordOf n zs) (chordOf n xs) := by
    intro d
    exact (homometric_of_dihedralEquivalent eC d).symm.trans
      ((hAC d).symm.trans (homometric_of_dihedralEquivalent eA d))
  have keyAB := intervalCode_eq_of_homometric ndy lty ndx ltx homAB
  have keyAC := intervalCode_eq_of_homometric ndz ltz ndx ltx homAC
  let codes := (representatives n).map (intervalCode n)
  have hcount : codes.count (intervalCode n xs) ≤ 2 := by
    have hmem : intervalCode n xs ∈ codes := List.mem_map.mpr ⟨xs, hxs, rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp hBound _ hmem)
  let fiber := (representatives n).filter (fun ys ↦ intervalCode n ys == intervalCode n xs)
  have hfiber : fiber.length ≤ 2 := by
    simpa only [codes, List.count_eq_length_filter, List.filter_map, Function.comp_def,
      List.length_map, fiber] using hcount
  have hsubset : ({xs, ys, zs} : Finset (List ℕ)) ⊆ fiber.toFinset := by
    intro us hus
    simp only [Finset.mem_insert, Finset.mem_singleton] at hus
    rcases hus with rfl | rfl | rfl <;>
      simp [fiber, hxs, hys, hzs, keyAB, keyAC]
  have hthree : ({xs, ys, zs} : Finset (List ℕ)).card = 3 := by simp [dxy, dxz, dyz]
  have hle := (Finset.card_le_card hsubset).trans (List.toFinset_card_le (l := fiber))
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checkMultiplicity_below_sixteen (n : ℕ) (hn : n < 16) : checkMultiplicity n = true := by
  interval_cases n <;> decide +kernel

/-- Below the sixteen-note circle, each six-note interval profile has at most two
classes under transposition and inversion. -/
private theorem no_homometric_triple_below_sixteen {n : ℕ} [NeZero n] (hn : n < 16) :
    ¬ HasHomometricTriple n :=
  no_triple_of_checkMultiplicity (checkMultiplicity_below_sixteen n hn)

/-- The first positive tuning order with three dihedrally inequivalent homometric
six-note pitch-class sets is sixteen. -/
@[category research solved, AMS 5]
theorem sixteen_isLeast_homometric_triple :
    IsLeast {n : ℕ | 0 < n ∧ HasHomometricTriple n} 16 := by
  refine ⟨⟨by decide, homometric_triple_sixteen⟩, ?_⟩
  intro n hn
  let _ : NeZero n := ⟨Nat.ne_of_gt hn.1⟩
  exact Nat.le_of_not_gt fun hlt ↦ no_homometric_triple_below_sixteen hlt hn.2

end SixNoteHomometry
