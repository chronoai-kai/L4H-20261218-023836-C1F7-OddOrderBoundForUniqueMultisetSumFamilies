import Mathlib

namespace Genkin

def mersenne (n : ℕ) : ℕ := 2^n - 1

def binaryLabel (n : ℕ) (i : Fin n) : ZMod (mersenne n) :=
  (2 : ZMod (mersenne n)) ^ i.val

private theorem binary_sum (n : ℕ) : (∑ i : Fin n, (2 : ℕ) ^ i.val) = mersenne n := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℕ)^i)]
  simpa [mersenne] using Nat.geomSum_eq (m := 2) (by decide) n

private theorem cast_label (n : ℕ) (i : Fin n) :
    (((2 : ℕ)^i.val : ℕ) : ZMod (mersenne n)) = binaryLabel n i := by
  simp [binaryLabel]

private theorem label_successor {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∃ j : Fin n, j ≠ i ∧ binaryLabel n i + binaryLabel n i = binaryLabel n j := by
  by_cases hi : i.val + 1 < n
  · refine ⟨⟨i.val + 1, hi⟩, ?_, ?_⟩
    · intro eq
      have val := congrArg Fin.val eq
      change i.val + 1 = i.val at val
      omega
    · simp only [binaryLabel, pow_succ]; ring
  · let j : Fin n := ⟨0, by omega⟩
    refine ⟨j, ?_, ?_⟩
    · intro eq
      have val := congrArg Fin.val eq
      change 0 = i.val at val
      omega
    have last : i.val+1=n := by have := i.isLt; omega
    have cycle : (2 : ZMod (mersenne n)) ^ n = 1 := by
      have positive : 0 < (2:ℕ)^n := by positivity
      have formed : (mersenne n) + 1 = 2^n := by unfold mersenne; omega
      have a := congrArg (fun m : ℕ => (m : ZMod (mersenne n))) formed
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
        ZMod.natCast_self, zero_add] using a.symm
    calc
      binaryLabel n i + binaryLabel n i = (2 : ZMod (mersenne n))^(i.val+1) := by
        simp only [binaryLabel, pow_succ]; ring
      _ = binaryLabel n j := by simp [last, cycle, binaryLabel, j]

private theorem split_sum {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (f : α → M) {i j : α} (hji : j ≠ i) :
    (∑ t, f t) = f i + f j + ∑ t ∈ ((Finset.univ.erase i).erase j), f t := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) f
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩), add_assoc]

private theorem restrained {n : ℕ} (k : Fin n → ℕ)
    (pos : 0 < ∑ i, k i) (zero : (∑ i, k i • binaryLabel n i) = 0)
    (bounded : ∀ i, k i ≤ 1) : ∀ i, k i = 1 := by
  let weight := ∑ i : Fin n, k i * 2^i.val
  have positiveWeight : 0 < weight := by
    have point : ∃ i, 0 < k i := by
      by_contra! all
      simp [show k = 0 from funext fun i => by simpa using Nat.eq_zero_of_le_zero (all i)] at pos
    obtain ⟨i, hi⟩ := point
    exact Finset.sum_pos' (fun t _ => Nat.zero_le _) ⟨i, Finset.mem_univ i, by positivity⟩
  have div : mersenne n ∣ weight := by
    apply (ZMod.natCast_eq_zero_iff weight (mersenne n)).mp
    simpa only [weight, Nat.cast_sum, Nat.cast_mul, cast_label, nsmul_eq_mul] using zero
  have lower := Nat.le_of_dvd positiveWeight div
  intro i
  by_contra bad
  have at_i : k i = 0 := by have := bounded i; omega
  have lt : weight < mersenne n := by
    rw [← binary_sum n]
    apply Finset.sum_lt_sum
    · intro j _
      have hj := bounded j
      nlinarith [Nat.mul_le_mul_right (2^j.val) hj]
    · refine ⟨i, Finset.mem_univ i, ?_⟩
      rw [at_i, zero_mul]
      positivity
  omega

private theorem minimal_count {n : ℕ} (hn : 2 ≤ n) (total : ℕ) :
    ∀ k : Fin n → ℕ, (∑ i, k i) = total → 0 < total →
      (∑ i, k i • binaryLabel n i) = 0 → n ≤ total ∧ (total = n → ∀ i, k i = 1) := by
  induction total using Nat.strong_induction_on with
  | h total ih =>
    intro k count pos zero
    by_cases carry : ∃ i, 2 ≤ k i
    · obtain ⟨i, hi⟩ := carry
      obtain ⟨j, hji, hs⟩ := label_successor hn i
      let l := Function.update (Function.update k i (k i - 2)) j (k j + 1)
      have at_i : l i = k i - 2 := by simp [l, hji.symm]
      have at_j : l j = k j + 1 := by simp [l]
      have elsewhere : ∀ t ∈ (Finset.univ.erase i).erase j, l t = k t := by
        intro t ht
        have tj := Finset.ne_of_mem_erase ht
        have ti := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
        simp [l, Function.update_of_ne tj, Function.update_of_ne ti]
      let rest := ∑ t ∈ (Finset.univ.erase i).erase j, k t
      have restEq : (∑ t ∈ (Finset.univ.erase i).erase j, l t) = rest :=
        Finset.sum_congr rfl elsewhere
      have oldSplit : total = k i + k j + rest :=
        count.symm.trans (split_sum k hji)
      have newSplit : (∑ t, l t) = (k i - 2) + (k j + 1) + rest := by
        rw [split_sum l hji, at_i, at_j, restEq]
      have smaller : (∑ t, l t) < total := by omega
      have positive : 0 < (∑ t, l t) := by omega
      have equalWeighted :
          (∑ t, l t • binaryLabel n t) = ∑ t, k t • binaryLabel n t := by
        rw [split_sum (fun t => l t • binaryLabel n t) hji,
            split_sum (fun t => k t • binaryLabel n t) hji, at_i, at_j]
        have weightedRest : ∑ t ∈ (Finset.univ.erase i).erase j, l t • binaryLabel n t =
            ∑ t ∈ (Finset.univ.erase i).erase j, k t • binaryLabel n t := by
          apply Finset.sum_congr rfl
          intro t ht
          rw [elsewhere t ht]
        rw [weightedRest]
        have hi' : k i = k i - 2 + 2 := by omega
        conv_rhs => rw [hi']
        simp only [add_nsmul, one_nsmul, two_nsmul, hs]
        ac_rfl
      have h := (ih _ smaller l rfl positive (equalWeighted.trans zero)).1
      exact ⟨by omega, fun same => by omega⟩
    · push Not at carry
      have all := restrained k (count ▸ pos) zero (fun i => by have := carry i; omega)
      have eq : total = n := by
        rw [← count]
        simp [all]
      exact ⟨eq.ge, fun _ => all⟩

/-- Genkin's cyclic carry construction at every odd Mersenne order. -/
theorem cyclic_binary_has_unique_multiset_sums {n : ℕ} (hn : 0 < n)
    (k : Fin n → ℕ) (count : (∑ i, k i) = n)
    (total : (∑ i, k i • binaryLabel n i) = ∑ i, binaryLabel n i) :
    ∀ i, k i = 1 := by
  by_cases large : 2 ≤ n
  · have null : (∑ i, binaryLabel n i) = 0 := by
      have summed := congrArg (fun m : ℕ => (m : ZMod (mersenne n))) (binary_sum n)
      simpa only [Nat.cast_sum, cast_label, ZMod.natCast_self] using summed
    exact (minimal_count large n k count hn (total.trans null)).2 rfl
  · have one : n = 1 := by omega
    subst n
    intro i
    fin_cases i
    simpa using count

end Genkin

#print axioms Genkin.cyclic_binary_has_unique_multiset_sums
