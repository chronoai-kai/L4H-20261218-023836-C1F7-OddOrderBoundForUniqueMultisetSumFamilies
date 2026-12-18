import F7Computation

namespace GenkinSeven

def decode (p : Fin 49) : ZMod 7 × ZMod 7 :=
  ((p.val / 7 : ℕ), (p.val % 7 : ℕ))

def normalized (p q r : Fin 49) : Fin 6 → ZMod 7 × ZMod 7 :=
  ![(0, 0), (1, 0), (0, 1), decode p, decode q, decode r]

def coefficients (k : Weights) : Fin 6 → ℕ :=
  let (u, v, w, a, b, c) := k
  ![u, v, w, a, b, c]

def valid (k : Weights) : Bool :=
  decide ((∑ i, coefficients k i) = 6 ∧ coefficients k ≠ fun _ => 1)

private theorem all_valid : patterns.all valid = true := by decide +kernel

theorem pattern_valid {k : Weights} (mem : k ∈ patterns) :
    (∑ i, coefficients k i) = 6 ∧ coefficients k ≠ fun _ => 1 := by
  exact of_decide_eq_true (List.all_eq_true.mp all_valid k mem)

theorem exists_collision (p q r : Fin 49) (hp : allowed p.val = true)
    (hq : allowed q.val = true) (hr : allowed r.val = true)
    (hpq : p < q) (hqr : q < r) :
    ∃ k ∈ patterns, collision p.val q.val r.val k = true := by
  have qRange : q.val ∈ List.range 49 := List.mem_range.mpr q.isLt
  have rRange : r.val ∈ List.range 49 := List.mem_range.mpr r.isLt
  have allQ := checked p
  simp only [checkFirst, hp, Bool.not_true, Bool.false_or] at allQ
  have allR := List.all_eq_true.mp allQ q.val qRange
  change p.val < q.val at hpq
  change q.val < r.val at hqr
  simp only [checkSecond, hq, hpq, decide_true, Bool.and_true, Bool.not_true,
    Bool.false_or] at allR
  have h := List.all_eq_true.mp allR r.val rRange
  simp only [hr, hqr, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at h
  exact List.any_eq_true.mp h

theorem normalized_collision (p q r : Fin 49) (hp : allowed p.val = true)
    (hq : allowed q.val = true) (hr : allowed r.val = true)
    (hpq : p < q) (hqr : q < r) :
    ∃ k : Fin 6 → ℕ, (∑ i, k i) = 6 ∧ k ≠ (fun _ => 1) ∧
      (∑ i, k i • normalized p q r i) = ∑ i, normalized p q r i := by
  obtain ⟨weight, mem, eq⟩ := exists_collision p q r hp hq hr hpq hqr
  obtain ⟨count, different⟩ := pattern_valid mem
  refine ⟨coefficients weight, count, different, ?_⟩
  rcases weight with ⟨u, v, w, a, b, c⟩
  simp only [collision, Bool.and_eq_true, beq_iff_eq] at eq
  obtain ⟨first, second⟩ := eq
  have x := (ZMod.natCast_eq_natCast_iff'
      (v + a * (p.val / 7) + b * (q.val / 7) + c * (r.val / 7))
      (1 + p.val / 7 + q.val / 7 + r.val / 7) 7).mpr first
  have y := (ZMod.natCast_eq_natCast_iff'
      (w + a * (p.val % 7) + b * (q.val % 7) + c * (r.val % 7))
      (1 + p.val % 7 + q.val % 7 + r.val % 7) 7).mpr second
  ext
  · simpa [coefficients, normalized, decode, Fin.sum_univ_succ, nsmul_eq_mul, add_assoc] using x
  · simpa [coefficients, normalized, decode, Fin.sum_univ_succ, nsmul_eq_mul, add_assoc] using y

#print axioms normalized_collision

end GenkinSeven
