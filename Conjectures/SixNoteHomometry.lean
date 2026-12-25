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
# Two six-note homometry constructions

A pitch-class set's interval profile counts its ordered pairs at each cyclic difference.
Homometric sets have equal profiles. The Bekir–Golomb family yields homometric reductions
whenever both sets retain six notes. Patterson's complementary hexachords give a second
construction in the 12-note circle. Positive dilation preserves homometry and dihedral
inequivalence in larger circles.

*References:*
* A. Bekir and S. W. Golomb, *There are no further counterexamples to S. Piccard's theorem*.
  The two families are displayed in
  [Ranieri et al., Theorem 1](https://arxiv.org/html/1308.3058#Thmtheorem1).
* Franck Jedrzejewski and Tom Johnson, *The Structure of Z-related Sets*,
  [§2](https://arxiv.org/html/1304.6608#S2).
-/

@[expose] public section

namespace SixNoteHomometry

/-- The number of ordered pairs $(x,y)$ in $A \times A$ with cyclic difference $x-y=d$. -/
def intervalCount {n : ℕ} (A : Finset (ZMod n)) (d : ZMod n) : ℕ :=
  ((A ×ˢ A).filter (fun p ↦ p.1 - p.2 = d)).card

/-- Two pitch-class sets are homometric if their directed interval counts agree. -/
def Homometric {n : ℕ} (A B : Finset (ZMod n)) : Prop :=
  ∀ d, intervalCount A d = intervalCount B d

/-- Two pitch-class sets are dihedrally equivalent if a transposition or inversion relates them. -/
def DihedralEquivalent {n : ℕ} (A B : Finset (ZMod n)) : Prop :=
  (∃ t, A.image (fun x ↦ t + x) = B) ∨ ∃ t, A.image (fun x ↦ t - x) = B

/-- Coefficient pairs of the first Bekir–Golomb family. -/
def bekirGolombCoeffsA : Finset (ℤ × ℤ) :=
  {(0, 0), (1, 0), (-2, 1), (-2, 2), (0, 2), (-1, 3)}

/-- Coefficient pairs of the second Bekir–Golomb family. -/
def bekirGolombCoeffsB : Finset (ℤ × ℤ) :=
  {(0, 0), (1, 0), (2, 1), (-1, 2), (1, 2), (-1, 3)}

/-- Evaluate a coefficient pair `(i, j)` as `i * a + j * b` modulo `n`. -/
def evaluateCoeffs (n : ℕ) (a b : ℤ) : ℤ × ℤ →+ ZMod n where
  toFun p := (p.1 : ZMod n) * (a : ZMod n) + (p.2 : ZMod n) * (b : ZMod n)
  map_zero' := by simp
  map_add' p q := by simp [add_mul, add_assoc, add_left_comm]

/-- The reductions modulo $n$ of $0, a, b-2a, 2b-2a, 2b, 3b-a$. -/
def bekirGolombA (n : ℕ) (a b : ℤ) : Finset (ZMod n) :=
  bekirGolombCoeffsA.image (evaluateCoeffs n a b)

/-- The reductions modulo $n$ of $0, a, b+2a, 2b-a, 2b+a, 3b-a$. -/
def bekirGolombB (n : ℕ) (a b : ℤ) : Finset (ZMod n) :=
  bekirGolombCoeffsB.image (evaluateCoeffs n a b)

private def signedDifferences (S : Finset (ℤ × ℤ)) : Multiset (ℤ × ℤ) :=
  (S ×ˢ S).val.map fun p ↦ p.1 - p.2

-- Compare the coefficient pairs of all 36 ordered differences before evaluation.
private theorem signedDifferences_bekirGolomb :
    signedDifferences bekirGolombCoeffsA = signedDifferences bekirGolombCoeffsB := by
  decide +kernel

private theorem intervalCount_image_eq_count (S : Finset (ℤ × ℤ)) {n : ℕ}
    (f : ℤ × ℤ →+ ZMod n) (hf : Set.InjOn f S) (d : ZMod n) :
    intervalCount (S.image f) d = ((signedDifferences S).map f).count d := by
  have hprod : Set.InjOn (Prod.map f f) (S ×ˢ S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) := by
    intro p hp q hq he
    have hp' := Finset.mem_product.mp hp
    have hq' := Finset.mem_product.mp hq
    exact Prod.ext (hf hp'.1 hq'.1 (congrArg Prod.fst he))
      (hf hp'.2 hq'.2 (congrArg Prod.snd he))
  rw [Multiset.count_eq_card_filter_eq]
  unfold intervalCount signedDifferences
  rw [← Finset.prodMap_image_product, Finset.card, Finset.filter_val,
    Finset.image_val_of_injOn hprod]
  simp only [Multiset.map_map, Multiset.filter_map, Multiset.card_map, Function.comp_apply,
    Prod.map_fst, Prod.map_snd, map_sub, eq_comm]

/-- The two Bekir–Golomb reductions have the same directed interval counts when each contains
six distinct residues. -/
@[category research solved, AMS 5]
theorem homometric_bekirGolomb (n : ℕ) [NeZero n] (a b : ℤ)
    (hA : (bekirGolombA n a b).card = 6) (hB : (bekirGolombB n a b).card = 6) :
    Homometric (bekirGolombA n a b) (bekirGolombB n a b) := by
  have hA' : Set.InjOn (evaluateCoeffs n a b) bekirGolombCoeffsA :=
    Finset.card_image_iff.mp (hA.trans (by decide +kernel))
  have hB' : Set.InjOn (evaluateCoeffs n a b) bekirGolombCoeffsB :=
    Finset.card_image_iff.mp (hB.trans (by decide +kernel))
  intro d
  unfold bekirGolombA bekirGolombB
  rw [intervalCount_image_eq_count _ _ hA', intervalCount_image_eq_count _ _ hB',
    signedDifferences_bekirGolomb]

private theorem intervalCount_eq_card_inter_map_add {n : ℕ}
    (A : Finset (ZMod n)) (d : ZMod n) :
    intervalCount A d = (A ∩ A.map (Equiv.addLeft d).toEmbedding).card := by
  unfold intervalCount
  refine Finset.card_nbij Prod.fst ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    exact Finset.mem_inter.mpr
      ⟨hp₁, Finset.mem_map.mpr ⟨p.2, hp₂, (sub_eq_iff_eq_add.mp hd).symm⟩⟩
  · intro p hp q hq hpq
    have hp' := sub_eq_iff_eq_add.mp (Finset.mem_filter.mp hp).2
    have hq' := sub_eq_iff_eq_add.mp (Finset.mem_filter.mp hq).2
    exact Prod.ext hpq (add_left_cancel (hp'.symm.trans (hpq.trans hq')))
  · intro x hx
    obtain ⟨hx, hx'⟩ := Finset.mem_inter.mp hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_map.mp hx'
    change d + y = x at hxy
    refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩, rfl⟩
    change x - y = d
    rw [← hxy, add_sub_cancel_right]

/-- A six-note subset of the 12-tone chromatic scale and its complement are homometric. -/
@[category research solved, AMS 5]
theorem homometric_compl_of_card_eq_six {A : Finset (ZMod 12)} (hA : A.card = 6) :
    Homometric A Aᶜ := by
  intro d
  rw [intervalCount_eq_card_inter_map_add, intervalCount_eq_card_inter_map_add]
  let e := Equiv.addLeft d
  change (A ∩ A.map e.toEmbedding).card = (Aᶜ ∩ Aᶜ.map e.toEmbedding).card
  have hcompl : (A ∪ A.map e.toEmbedding)ᶜ = Aᶜ ∩ Aᶜ.map e.toEmbedding := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_inter, Finset.mem_map_equiv, not_or]
  rw [← hcompl]
  have hUnion := Finset.card_union_add_card_inter A (A.map e.toEmbedding)
  rw [Finset.card_map, hA] at hUnion
  have hSum := Finset.card_add_card_compl (A ∪ A.map e.toEmbedding)
  rw [ZMod.card] at hSum
  omega

private theorem intervalCount_image_apply {n k : ℕ} (f : ZMod n →+ ZMod k)
    (hf : Function.Injective f) (A : Finset (ZMod n)) (d : ZMod n) :
    intervalCount (A.image f) (f d) = intervalCount A d := by
  let e : ZMod n ↪ ZMod k := ⟨f, hf⟩
  change intervalCount (A.image e) (f d) = intervalCount A d
  unfold intervalCount
  simp only [← Finset.map_eq_image e, ← Finset.prodMap_map_product,
    Finset.filter_map, Finset.card_map]
  congr 1
  ext p
  simp only [Finset.mem_filter, Function.comp_apply]
  change (p ∈ A ×ˢ A ∧ f p.1 - f p.2 = f d) ↔ _
  rw [← map_sub, hf.eq_iff]

private theorem intervalCount_image_eq_zero {n k : ℕ} (f : ZMod n →+ ZMod k)
    (A : Finset (ZMod n)) {d : ZMod k} (hd : d ∉ Set.range f) :
    intervalCount (A.image f) d = 0 := by
  rw [intervalCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨x, y⟩ hxy
  rcases Finset.mem_filter.mp hxy with ⟨hxy, hsub⟩
  rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
  rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
  exact hd ⟨a - b, (map_sub f a b).trans hsub⟩

/-- An injective additive map carries homometric sets to homometric sets. -/
@[category API, AMS 5]
theorem homometric_image {n k : ℕ} (f : ZMod n →+ ZMod k) (hf : Function.Injective f)
    {A B : Finset (ZMod n)} (h : Homometric A B) : Homometric (A.image f) (B.image f) := by
  intro d
  by_cases hd : d ∈ Set.range f
  · obtain ⟨e, rfl⟩ := hd
    simpa only [intervalCount_image_apply f hf] using h e
  · rw [intervalCount_image_eq_zero f A hd, intervalCount_image_eq_zero f B hd]

private theorem translate_of_image {n k : ℕ} (f : ZMod n →+ ZMod k) (hf : Function.Injective f)
    {A B : Finset (ZMod n)} (hA : A.Nonempty) {t : ZMod k}
    (h : (A.image f).image (fun x ↦ t + x) = B.image f) :
    ∃ s, A.image (fun x ↦ s + x) = B := by
  obtain ⟨a, ha⟩ := hA
  have hta : t + f a ∈ B.image f := by
    rw [← h]
    exact Finset.mem_image.mpr ⟨f a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, rfl⟩
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hta
  refine ⟨b - a, (Finset.image_injective hf) ?_⟩
  have hshift : f (b - a) = t := by rw [map_sub, hb, add_sub_cancel_right]
  simpa only [Finset.image_image, Function.comp_def, map_add, hshift] using h

/-- An injective additive map reflects dihedral equivalence. -/
@[category API, AMS 5]
theorem dihedralEquivalent_of_image {n k : ℕ} (f : ZMod n →+ ZMod k)
    (hf : Function.Injective f) {A B : Finset (ZMod n)}
    (h : DihedralEquivalent (A.image f) (B.image f)) : DihedralEquivalent A B := by
  by_cases hA : A.Nonempty
  · rcases h with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inl (translate_of_image f hf hA ht)
    · have ht' : ((A.image Neg.neg).image f).image (fun x ↦ t + x) = B.image f := by
        simpa only [Finset.image_image, Function.comp_def, map_neg, ← sub_eq_add_neg] using ht
      obtain ⟨s, hs⟩ := translate_of_image f hf (hA.image Neg.neg) ht'
      exact Or.inr ⟨s, by
        simpa only [Finset.image_image, Function.comp_def, ← sub_eq_add_neg] using hs⟩
  · have hA' : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    have hB : B = ∅ := (Finset.image_injective hf) (by
      rcases h with ⟨t, ht⟩ | ⟨t, ht⟩ <;>
        simpa only [hA', Finset.image_empty] using ht.symm)
    exact Or.inl ⟨0, by simp [hA', hB]⟩

/-- Scale the pitch classes of the 12-note circle by $m$ into the $12m$-note circle. -/
def dilate (m : ℕ) : ZMod 12 →+ ZMod (12 * m) :=
  ZMod.lift 12 ⟨(AddMonoidHom.mulRight (m : ZMod (12 * m))).comp
    (Int.castAddHom (ZMod (12 * m))), by
      change ((12 : ℤ) : ZMod (12 * m)) * (m : ZMod (12 * m)) = 0
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Int.cast_ofNat] using
        ZMod.natCast_self (12 * m)⟩

/-- Dilation sends the class of an integer $x$ to the class of its product with $m$. -/
@[category API, AMS 5]
theorem dilate_intCast (m : ℕ) (x : ℤ) :
    dilate m (x : ZMod 12) = (x : ZMod (12 * m)) * (m : ZMod (12 * m)) :=
  ZMod.lift_coe _ _ _

/-- The dilation uses the least nonnegative representative of each pitch class. -/
@[category API, AMS 5]
theorem dilate_apply (m : ℕ) (x : ZMod 12) :
    dilate m x = ((x.val * m : ℕ) : ZMod (12 * m)) := by
  have hx : ((x.val : ℤ) : ZMod 12) = x := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  calc
    dilate m x = dilate m ((x.val : ℤ) : ZMod 12) := congrArg (dilate m) hx.symm
    _ = ((x.val * m : ℕ) : ZMod (12 * m)) := by rw [dilate_intCast, Int.cast_natCast, Nat.cast_mul]

/-- Positive dilation multiplies the least nonnegative representative by $m$. -/
@[category API, AMS 5]
theorem val_dilate {m : ℕ} (hm : 0 < m) (x : ZMod 12) :
    (dilate m x).val = x.val * m := by
  rw [dilate_apply, ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right x.val_lt hm)]

/-- Positive dilation sends distinct pitch classes to distinct pitch classes. -/
@[category API, AMS 5]
theorem dilate_injective {m : ℕ} (hm : 0 < m) : Function.Injective (dilate m) := by
  intro x y h
  apply ZMod.val_injective 12
  exact Nat.eq_of_mul_eq_mul_right hm (by simpa only [val_dilate hm] using congrArg ZMod.val h)

/-- Dilation by a positive factor preserves homometry. -/
@[category API, AMS 5]
theorem homometric_dilate {m : ℕ} (hm : 0 < m) {A B : Finset (ZMod 12)}
    (h : Homometric A B) : Homometric (A.image (dilate m)) (B.image (dilate m)) :=
  homometric_image (dilate m) (dilate_injective hm) h

/-- Two dihedrally inequivalent pitch-class sets stay inequivalent under positive dilation. -/
@[category API, AMS 5]
theorem not_dihedralEquivalent_dilate {m : ℕ} (hm : 0 < m) {A B : Finset (ZMod 12)}
    (h : ¬ DihedralEquivalent A B) :
    ¬ DihedralEquivalent (A.image (dilate m)) (B.image (dilate m)) :=
  fun h' ↦ h (dihedralEquivalent_of_image (dilate m) (dilate_injective hm) h')

/-- The 13-EDO pair comes from Bekir–Golomb parameters $(2, 7)$ and a transposition of the
second set by $2$. The two sets are homometric and dihedrally inequivalent. -/
@[category test, AMS 5]
theorem bekir_golomb_pair_13 :
    let A : Finset (ZMod 13) := {0, 1, 2, 3, 6, 10}
    let B : Finset (ZMod 13) := {0, 1, 2, 4, 5, 8}
    bekirGolombA 13 2 7 = A ∧ (bekirGolombB 13 2 7).image (fun x ↦ 2 + x) = B ∧
      A.card = 6 ∧ B.card = 6 ∧ Homometric A B ∧ ¬ DihedralEquivalent A B := by
  dsimp only [Homometric, DihedralEquivalent]
  decide +kernel

/-- This complementary pair of 12-EDO hexachords is homometric and dihedrally inequivalent. -/
@[category test, AMS 5]
theorem patterson_pair_12 :
    let A : Finset (ZMod 12) := {0, 1, 2, 3, 5, 6}
    let B : Finset (ZMod 12) := {4, 7, 8, 9, 10, 11}
    A.card = 6 ∧ B.card = 6 ∧ B = Aᶜ ∧ Homometric A B ∧ ¬ DihedralEquivalent A B := by
  dsimp only [Homometric, DihedralEquivalent]
  decide +kernel

end SixNoteHomometry
