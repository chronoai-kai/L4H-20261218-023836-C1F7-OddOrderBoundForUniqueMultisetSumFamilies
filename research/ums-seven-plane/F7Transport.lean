import F7Normalized

namespace GenkinSeven

def Unique {n : ℕ} {G : Type*} [AddCommGroup G] (g : Fin n → G) : Prop :=
  ∀ k : Fin n → ℕ, (∑ i, k i) = n →
    (∑ i, k i • g i) = (∑ i, g i) → k = (fun _ => 1)

theorem unique_relabel {n : ℕ} {G : Type*} [AddCommGroup G] {g : Fin n → G}
    (unique : Unique g) (e : Equiv.Perm (Fin n)) : Unique (g ∘ e) := by
  intro k count relation
  let l : Fin n → ℕ := k ∘ e.symm
  have count' : (∑ i, l i) = n := by
    simpa only [l, Function.comp_apply] using ((Equiv.sum_comp e.symm k).trans count)
  have lhs : (∑ i, l i • g i) = ∑ i, k i • g (e i) := by
    simpa [l, Function.comp_def] using
      (Equiv.sum_comp e (fun i => l i • g i)).symm
  have rhs : (∑ i, g (e i)) = ∑ i, g i := Equiv.sum_comp e g
  have l_one := unique l count' (lhs.trans (relation.trans rhs))
  funext i
  simpa [l] using congrFun l_one (e i)

theorem unique_affine {n : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {g : Fin n → G} (unique : Unique g) (f : G ≃+ H) (a : H) :
    Unique (fun i => f (g i) + a) := by
  intro k count relation
  apply unique k count
  apply f.injective
  simp only [nsmul_add, Finset.sum_add_distrib, ← map_nsmul, ← map_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin] at relation
  have total : (∑ i, k i • a) = n • a := by rw [← Finset.sum_smul, count]
  rw [total] at relation
  exact add_right_cancel relation

theorem no_unique_normalized (p q r : Fin 49) (hp : allowed p.val = true)
    (hq : allowed q.val = true) (hr : allowed r.val = true)
    (hpq : p < q) (hqr : q < r) : ¬ Unique (normalized p q r) := by
  intro unique
  obtain ⟨k, count, nontrivial, eq⟩ := normalized_collision p q r hp hq hr hpq hqr
  exact nontrivial (unique k count eq)

theorem no_unique_line_six : ¬ Unique (fun i : Fin 6 => (i.val + 1 : ℕ) : Fin 6 → ZMod 7) := by
  intro unique
  let k : Fin 6 → ℕ := ![3, 0, 0, 0, 0, 3]
  have count : (∑ i, k i) = 6 := by decide +kernel
  have eq : (∑ i, k i • ((i.val + 1 : ℕ) : ZMod 7)) =
      ∑ i : Fin 6, ((i.val + 1 : ℕ) : ZMod 7) := by decide +kernel
  have r := congrFun (unique k count eq) 0
  norm_num [k] at r

#print axioms no_unique_normalized
#print axioms no_unique_line_six

end GenkinSeven
