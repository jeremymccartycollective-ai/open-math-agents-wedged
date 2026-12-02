import OMAReductions.R_oeis_a059958_R1

-- Step oeis-a059958.R1.H1: for 1 ≤ n ≤ 7, A059958(n) = A069354(n) - 1 (values 1, 2, 5, 14, 65, 209, 714).
-- Pure finite kernel computation: omega(k) for k ≤ 715 via a certified prime table, plus coprimality of m and m+1.

namespace MarcellusA059958

open OMA.S_oeis_a059958

/-- The primes below 716. -/
def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709]

def isPB (p : ℕ) : Bool := decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2) || p % d != 0)

theorem isPB_iff (p : ℕ) : isPB p = true ↔ p.Prime := by
  rw [Nat.prime_def_lt']
  simp only [isPB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hmp hd => ?_⟩
    rcases h m hmp with h' | h'
    · omega
    · exact h' (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d hd => ?_⟩
    by_cases h' : d < 2
    · exact Or.inl h'
    · right
      intro hmod
      exact h d (by omega) hd (Nat.dvd_of_mod_eq_zero hmod)

theorem PL_iff : ∀ p, p < 716 → (p ∈ PL ↔ isPB p = true) := by decide +kernel

theorem PL_lt : ∀ p ∈ PL, p < 716 := by decide +kernel

theorem PL_nodup : PL.Nodup := by decide +kernel

theorem mem_PL {p : ℕ} (h : p < 716) : p ∈ PL ↔ p.Prime := by
  rw [PL_iff p h, isPB_iff]

/-- omega of `k`, computed from the prime table. -/
def om (k : ℕ) : ℕ := (PL.filter (fun p => k % p == 0)).length

theorem card_pf {k : ℕ} (h0 : 1 ≤ k) (hk : k ≤ 715) : k.primeFactors.card = om k := by
  have hs : k.primeFactors = (PL.filter (fun p => k % p == 0)).toFinset := by
    ext p
    simp only [Nat.mem_primeFactors, List.mem_toFinset, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨hp, hd, -⟩
      have hle : p ≤ k := Nat.le_of_dvd (by omega) hd
      exact ⟨(mem_PL (by omega)).2 hp, Nat.mod_eq_zero_of_dvd hd⟩
    · rintro ⟨hm, hd⟩
      exact ⟨(mem_PL (PL_lt p hm)).1 hm, Nat.dvd_of_mod_eq_zero hd, by omega⟩
  rw [hs, List.toFinset_card_of_nodup (PL_nodup.filter _)]
  rfl

/-- omega(m(m+1)) as a sum. -/
def W (m : ℕ) : ℕ := om m + om (m + 1)

theorem card_mul {m : ℕ} (h0 : 1 ≤ m) (hm : m ≤ 714) : (m * (m + 1)).primeFactors.card = W m := by
  have hc : Nat.Coprime m (m + 1) := by simp
  rw [Nat.Coprime.primeFactors_mul hc, Finset.card_union_of_disjoint hc.disjoint_primeFactors,
    card_pf h0 (by omega), card_pf (by omega) (by omega)]
  rfl

theorem key (n A : ℕ) (hA : 1 ≤ A) (hA' : A ≤ 714) (h1 : ∀ m, m < A → 1 ≤ m → W m < n)
    (h2 : W A = n) : a n = A ∧ base n = A + 1 := by
  constructor
  · have hmem : A ∈ {m : ℕ | 1 ≤ m ∧ n ≤ (m * (m + 1)).primeFactors.card} :=
      ⟨hA, by rw [card_mul hA hA', h2]⟩
    unfold a
    apply le_antisymm (Nat.sInf_le hmem)
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨h1', h2'⟩ := Nat.sInf_mem (⟨A, hmem⟩ : Set.Nonempty {m : ℕ | 1 ≤ m ∧ n ≤ (m * (m + 1)).primeFactors.card})
    have := h1 _ hlt h1'
    rw [card_mul h1' (by omega)] at h2'
    omega
  · have hmem : A + 1 ∈ {b : ℕ | 2 ≤ b ∧ b.primeFactors.card + (b - 1).primeFactors.card = n} := by
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_cancel, card_pf (by omega) (by omega), card_pf (by omega) (by omega)]
      rw [← h2]; unfold W; omega
    unfold base
    apply le_antisymm (Nat.sInf_le hmem)
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨h1', h2'⟩ := Nat.sInf_mem (⟨A + 1, hmem⟩ : Set.Nonempty {b : ℕ | 2 ≤ b ∧ b.primeFactors.card + (b - 1).primeFactors.card = n})
    set b := sInf {b : ℕ | 2 ≤ b ∧ b.primeFactors.card + (b - 1).primeFactors.card = n} with hb
    have := h1 (b - 1) (by omega) (by omega)
    rw [card_pf (by omega) (by omega), card_pf (by omega) (by omega)] at h2'
    have e : b - 1 + 1 = b := by omega
    unfold W at this
    rw [e] at this
    omega

theorem c1 : (∀ m, m < 1 → 1 ≤ m → W m < 1) ∧ W 1 = 1 := by decide +kernel
theorem c2 : (∀ m, m < 2 → 1 ≤ m → W m < 2) ∧ W 2 = 2 := by decide +kernel
theorem c3 : (∀ m, m < 5 → 1 ≤ m → W m < 3) ∧ W 5 = 3 := by decide +kernel
theorem c4 : (∀ m, m < 14 → 1 ≤ m → W m < 4) ∧ W 14 = 4 := by decide +kernel
theorem c5 : (∀ m, m < 65 → 1 ≤ m → W m < 5) ∧ W 65 = 5 := by decide +kernel
theorem c6 : (∀ m, m < 209 → 1 ≤ m → W m < 6) ∧ W 209 = 6 := by decide +kernel
theorem c7 : (∀ m, m < 714 → 1 ≤ m → W m < 7) ∧ W 714 = 7 := by decide +kernel

end MarcellusA059958

open OMA.S_oeis_a059958 MarcellusA059958 in
theorem OMA.solution : OMA.R_oeis_a059958_R1.H1 := by
  intro n hn h7
  have fin : ∀ A, 1 ≤ A → A ≤ 714 → (∀ m, m < A → 1 ≤ m → W m < n) → W A = n →
      a n = base n - 1 := by
    intro A hA hA' h1 h2
    obtain ⟨e1, e2⟩ := key n A hA hA' h1 h2
    omega
  interval_cases n
  · exact fin 1 (by omega) (by omega) c1.1 c1.2
  · exact fin 2 (by omega) (by omega) c2.1 c2.2
  · exact fin 5 (by omega) (by omega) c3.1 c3.2
  · exact fin 14 (by omega) (by omega) c4.1 c4.2
  · exact fin 65 (by omega) (by omega) c5.1 c5.2
  · exact fin 209 (by omega) (by omega) c6.1 c6.2
  · exact fin 714 (by omega) (by omega) c7.1 c7.2
