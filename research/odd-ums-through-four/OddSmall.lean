import PairDifferences

namespace GenkinPairDifferences

variable {G : Type*} [AddCommGroup G] {n : ℕ}

private theorem no_involution_of_odd_card [Fintype G] (odd : Odd (Fintype.card G))
    (x : G) (two : x + x = 0) : x = 0 := by
  by_contra hx
  let y := Multiplicative.ofAdd x
  have power : y ^ 2 = 1 := by
    rw [pow_two]
    exact congrArg Multiplicative.ofAdd two
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have order : orderOf y = 2 := orderOf_eq_prime power hx
  have divisibility := orderOf_dvd_natCard y
  rw [order, Nat.card_eq_fintype_card, Fintype.card_multiplicative] at divisibility
  exact odd.not_two_dvd_nat divisibility

theorem odd_card_lower_bound_from_pairs [Fintype G] (odd : Odd (Fintype.card G))
    {g : Fin n → G} (unique : UniqueMultisetSums g) :
    n * (n - 1) + 1 ≤ Fintype.card G := by
  classical
  let pairs := (Finset.univ : Finset (Fin n)).offDiag
  let diff (p : Fin n × Fin n) := g p.1 - g p.2
  have inj : Set.InjOn diff pairs := by
    intro p hp q hq same
    have dP := (Finset.mem_offDiag.mp hp).2.2
    have dQ := (Finset.mem_offDiag.mp hq).2.2
    rcases equal_pair_differences unique dP dQ (show diff p = diff q from same) with
      equal | ⟨_, _, two⟩
    · exact Prod.ext equal.1 equal.2
    · exact (dP (labels_injective unique (sub_eq_zero.mp (no_involution_of_odd_card odd _ two)))).elim
  let differences := pairs.image diff
  have noZero : 0 ∉ differences := by
    intro zero
    obtain ⟨p, hp, eq⟩ := Finset.mem_image.mp zero
    exact (Finset.mem_offDiag.mp hp).2.2 (labels_injective unique (sub_eq_zero.mp eq))
  have count := Finset.card_le_univ (insert 0 differences)
  rw [Finset.card_insert_of_notMem noZero, Finset.card_image_of_injOn inj] at count
  simpa [pairs, Nat.mul_sub] using count

private def normalizedFamily (a b : ZMod 13) : Fin 4 → ZMod 13 :=
  ![0, 1, a, b]

private theorem order_thirteen_certificate :
    ∀ a b : ZMod 13, ∃ k : Fin 4 → Fin 5,
      (∑ i, (k i).val) = 4 ∧
      (∑ i, (k i).val • normalizedFamily a b i) = ∑ i, normalizedFamily a b i ∧
      ∃ i, (k i).val ≠ 1 := by
  decide +kernel

private theorem translate_unique {g : Fin n → G} (unique : UniqueMultisetSums g) (a : G) :
    UniqueMultisetSums (fun i => g i - a) := by
  intro k total weighted
  apply unique k total
  simp only [nsmul_sub, Finset.sum_sub_distrib] at weighted
  rw [← Finset.sum_smul, total, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at weighted
  exact sub_left_injective weighted

private theorem map_unique {H : Type*} [AddCommGroup H] {g : Fin n → G}
    (unique : UniqueMultisetSums g) (f : G →+ H) (injective : Function.Injective f) :
    UniqueMultisetSums (f ∘ g) := by
  intro k total weighted
  apply unique k total
  apply injective
  simpa [Function.comp_apply, map_sum, map_nsmul] using weighted

theorem no_four_labels_mod_thirteen (g : Fin 4 → ZMod 13) :
    ¬ UniqueMultisetSums g := by
  intro unique
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  let b := g 1 - g 0
  have nonzero : b ≠ 0 := by
    intro zero
    have same := labels_injective unique (sub_eq_zero.mp zero)
    exact (by decide : (1 : Fin 4) ≠ 0) same
  let normalized (i : Fin 4) := (g i - g 0) * b⁻¹
  let scale : ZMod 13 →+ ZMod 13 :=
    { toFun := fun x => x * b⁻¹
      map_zero' := zero_mul _
      map_add' := fun x y => add_mul x y _ }
  have hnormal : UniqueMultisetSums normalized :=
    map_unique (translate_unique unique (g 0)) scale
      (fun x y h => mul_right_cancel₀ (inv_ne_zero nonzero) h)
  have normal : normalized = normalizedFamily (normalized 2) (normalized 3) := by
    funext i
    fin_cases i
    · change (g 0 - g 0) * b⁻¹ = 0
      simp
    · change b * b⁻¹ = 1
      exact mul_inv_cancel₀ nonzero
    · rfl
    · rfl
  obtain ⟨k, total, weighted, i, bad⟩ := order_thirteen_certificate (normalized 2) (normalized 3)
  rw [normal] at hnormal
  exact bad (hnormal (fun j => (k j).val) total weighted i)

theorem odd_order_bound_through_four [Fintype G] (odd : Odd (Fintype.card G))
    {g : Fin n → G} (unique : UniqueMultisetSums g) (positive : 0 < n) (short : n ≤ 4) :
    2 ^ n - 1 ≤ Fintype.card G := by
  have bound := odd_card_lower_bound_from_pairs odd unique
  interval_cases n
  · exact bound
  · exact bound
  · exact bound
  · change 15 ≤ Fintype.card G
    by_contra! smaller
    have order : Fintype.card G = 13 := by
      change 13 ≤ Fintype.card G at bound
      obtain ⟨k, eq⟩ := odd
      omega
    have card : Nat.card G = 13 := Nat.card_eq_fintype_card.trans order
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    have cardMul : Nat.card (Multiplicative G) = 13 := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_multiplicative] using order
    have cyclic : IsCyclic (Multiplicative G) := isCyclic_of_prime_card cardMul
    let equiv : G ≃+ ZMod 13 :=
      (zmodAddCyclicAddEquiv (isCyclic_multiplicative_iff.mp cyclic)).symm.trans
        (ZMod.ringEquivCongr card).toAddEquiv
    exact no_four_labels_mod_thirteen _ (map_unique unique equiv.toAddMonoidHom equiv.injective)

end GenkinPairDifferences

#print axioms GenkinPairDifferences.odd_card_lower_bound_from_pairs
#print axioms GenkinPairDifferences.no_four_labels_mod_thirteen
#print axioms GenkinPairDifferences.odd_order_bound_through_four
