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
public import PaperLib.Analysis.Fourier.SpectralMeasure.TileSpectrum
import CMPort.CyclicT2Completion

/-!
# Cyclic Coven–Meyerowitz T2 and spectrality of cyclic tiles

For each positive period, the mask polynomial of a tile of the cyclic group satisfies
the Coven–Meyerowitz condition (T2). In particular, each tile admits a set of frequencies
whose characters form an orthogonal basis on the tile.

* Jitendra Prajapati, *Coven–Meyerowitz T2 necessity through coprime stripe collapse*.
  [Preprint](https://arxiv.org/abs/2609.22280).
* [Cyclic T2 proof](https://github.com/infinityscroll/coven-meyerowitz-lean/blob/52a5cfa7ddfc146afaa28d4f338d1acc2dc0d5f6/CMPort/CyclicT2Completion.lean).
-/

@[expose] public section

open scoped BigOperators CMMask

namespace CyclicCovenMeyerowitz

private theorem satisfiesT2_of_polynomialT2 {n : ℕ} [NeZero n] {A : Finset (ZMod n)}
    (h : T2Induction.PolynomialT2 (ZMod.setMaskPoly A)) : ZMod.SatisfiesT2 A := by
  classical
  intro S hS hcop hne
  have hmem (s : S) := ZMod.mem_primePowCyclotomicDivisors_iff.mp (hS s.property)
  choose p k hp hk hpow using fun s : S ↦ (isPrimePow_nat_iff s).mp (hmem s).2.1
  have hdvd (s : S) : p s ∣ (s : ℕ) := by
    rw [← hpow s]
    exact dvd_pow_self _ (hk s).ne'
  -- The base primes are distinct because the original powers are pairwise coprime.
  have hp_inj : Function.Injective p := by
    intro s t heq
    apply Subtype.ext
    by_contra hst
    have hgcd : Nat.gcd (s : ℕ) (t : ℕ) = 1 := hcop s.property t.property hst
    apply (hp s).not_dvd_one
    rw [← hgcd]
    exact Nat.dvd_gcd (hdvd s) (heq.symm ▸ hdvd t)
  obtain ⟨s, hs⟩ := hne
  let : Nonempty S := ⟨⟨s, hs⟩⟩
  let primes := S.attach.map ⟨p, hp_inj⟩
  let e (q : ℕ) := k (Function.invFun p q)
  have he (t : S) : e (p t) = k t := by
    change k (Function.invFun p (p t)) = k t
    rw [Function.leftInverse_invFun hp_inj t]
  have hpower (t : S) : p t ^ e (p t) = (t : ℕ) := by
    rw [he, hpow]
  have hprimes : primes.Nonempty :=
    ⟨p ⟨s, hs⟩, Finset.mem_map.mpr ⟨⟨s, hs⟩, Finset.mem_attach S _, rfl⟩⟩
  have hdata (q : ℕ) (hq : q ∈ primes) :
      q.Prime ∧ 0 < e q ∧ Polynomial.cyclotomic (q ^ e q) ℤ ∣ ZMod.setMaskPoly A := by
    obtain ⟨t, _, hq⟩ := Finset.mem_map.mp hq
    change p t = q at hq
    subst q
    exact ⟨hp t, by simpa only [he] using hk t, by simpa only [hpower] using (hmem t).2.2⟩
  have hprod : (∏ q ∈ primes, q ^ e q) = ∏ s ∈ S, s := by
    rw [Finset.prod_map]
    change (∏ t ∈ S.attach, p t ^ e (p t)) = _
    simp_rw [hpower]
    exact Finset.prod_attach S id
  simpa only [T2Induction.selectedOrder, hprod] using
    h primes e hprimes (fun q hq ↦ (hdata q hq).1)
      (fun q hq ↦ (hdata q hq).2.1) (fun q hq ↦ (hdata q hq).2.2)

/-- Every tile of a finite cyclic group satisfies the Coven–Meyerowitz condition (T2). -/
@[category API, AMS 5 11]
theorem cyclic_coven_meyerowitz_t2 : ZMod.CovenMeyerowitzConjecture := by
  intro n _ A B h
  let indicator (E : Finset (ZMod n)) : AddMonoidAlgebra ℤ (ZMod n) :=
    AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (ZMod.setWeight E))
  have indicator_apply (E : Finset (ZMod n)) (x : ZMod n) :
      indicator E x = ZMod.setWeight E x := by
    exact Finsupp.equivFunOnFinite_symm_apply_apply _ _
  have indicator_boolean (E : Finset (ZMod n)) (x : ZMod n) :
      indicator E x = 0 ∨ indicator E x = 1 := by
    by_cases hx : x ∈ E <;> simp [indicator_apply, hx]
  have hconv : indicator A * indicator B = StripeCollapse.constantMask 1 := by
    ext t
    rw [PeriodicDescent.mul_apply_fintype]
    change (∑ x : ZMod n, indicator A x * indicator B (-x + t)) = 1
    simp_rw [indicator_apply]
    have ht := congrFun (ZMod.isTiling_iff_weightConv_setWeight.mp h.symm) t
    rw [ZMod.weightConv_apply] at ht
    simpa only [sub_eq_add_neg, add_comm, mul_comm] using ht
  have hmask : CanonicalMaskPolynomial.maskPolynomial (indicator A) = ZMod.setMaskPoly A := by
    rw [CanonicalMaskPolynomial.maskPolynomial, ZMod.setMaskPoly_eq_maskPoly, ZMod.maskPoly_def]
    simp_rw [Polynomial.C_mul_X_pow_eq_monomial, indicator_apply]
  have hT2 :=
    (CyclicT2Completion.actual_cyclic_tiling_T2 (indicator A) (indicator B)
      (indicator_boolean A) (indicator_boolean B) hconv).1
  rw [hmask] at hT2
  exact satisfiesT2_of_polynomialT2 hT2

/-- Every tile in a finite cyclic group is spectral. The spectrum has the same cardinality
as the tile, and its restricted characters are pairwise orthogonal. -/
@[category API, AMS 5 20 43]
theorem isSpectral_of_tiles {n : ℕ} [NeZero n] (A B : Finset (ZMod n))
    (hTile : AddSubgroup.IsComplement (A : Set (ZMod n)) (B : Set (ZMod n))) :
    ∃ Λ : Finset (ZMod n), Λ.card = A.card ∧
      ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → ∑ x ∈ A, ZMod.stdAddChar ((a - b) * x) = 0 := by
  have h := (ZMod.isTiling_iff_isComplement A B).mpr hTile
  obtain ⟨Λ, hΛ⟩ := ZMod.isSpectral_iff.mp
    (h.isSpectral_of_satisfiesT2 (cyclic_coven_meyerowitz_t2 n A B h))
  refine ⟨Λ, hΛ.card_eq.symm, fun a ha b hb hne ↦ ?_⟩
  simpa only [mul_comm] using hΛ.sum_stdAddChar_sub_eq_zero ha hb hne

end CyclicCovenMeyerowitz
