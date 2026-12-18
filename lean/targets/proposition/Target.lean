import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (G : Type) [AddCommGroup G] [Fintype G],
      Odd (Fintype.card G) →
      ∀ (g : Fin n → G),
        (∀ (k : Fin n → ℕ),
          Finset.univ.sum k = n →
          Finset.univ.sum (fun i => k i • g i) = Finset.univ.sum g →
          k = (fun _ => 1)) →
        (2 : ℕ) ^ n - 1 ≤ Fintype.card G
