import OMAReductions.R_oeis_a097587_R1

-- Step oeis-a097587.R1.H1: for 1 ≤ n ≤ 50 there is m with 1 < m < 8 p_n and p_n# + m prime.
-- Each witness prime p_n# + m is certified by a recursive Pocklington certificate checked by the kernel.

namespace MarcellusA097587

/-! ## Fast modular exponentiation (fuel-bounded, unconditionally correct) -/

def pm : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, b, e, m, acc => acc * b ^ e % m
  | f + 1, b, e, m, acc =>
    if e = 0 then acc % m
    else pm f (b * b % m) (e / 2) m (if e % 2 = 1 then acc * b % m else acc)

theorem pm_eq : ∀ f b e m acc, pm f b e m acc = acc * b ^ e % m := by
  intro f
  induction f with
  | zero => intro b e m acc; rfl
  | succ f ih =>
    intro b e m acc
    simp only [pm]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih]
      have he : e = 2 * (e / 2) + 1 := by omega
      have h3 : acc * b % m * (b * b % m) ^ (e / 2) ≡ acc * b * (b * b) ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
      have h4 : acc * b * (b * b) ^ (e / 2) = acc * b ^ e := by
        conv_rhs => rw [he, pow_succ, pow_mul]
        ring
      rw [h4] at h3
      exact h3
    · rw [ih]
      have he : e = 2 * (e / 2) := by omega
      have h3 : acc * (b * b % m) ^ (e / 2) ≡ acc * (b * b) ^ (e / 2) [MOD m] :=
        (Nat.ModEq.refl acc).mul ((Nat.mod_modEq _ _).pow _)
      have h4 : acc * (b * b) ^ (e / 2) = acc * b ^ e := by
        conv_rhs => rw [he, pow_mul]
        ring
      rw [h4] at h3
      exact h3

/-! ## Pocklington's criterion -/

def AllP : List ℕ → Prop
  | [] => True
  | q :: l => q.Prime ∧ AllP l

theorem AllP_mem : ∀ {L : List ℕ}, AllP L → ∀ q ∈ L, q.Prime
  | [], _, q, hq => by simp at hq
  | r :: l, h, q, hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact AllP_mem h.2 q hq

def pockCheck (N a : ℕ) (L : List ℕ) : Bool :=
  decide (2 ≤ N) && ((N - 1) % L.prod == 0) && decide (N < L.prod * L.prod) &&
  (pm 400 a (N - 1) N 1 == 1) &&
  L.all (fun q => Nat.gcd (pm 400 a ((N - 1) / q) N 1 + N - 1) N == 1)

theorem cast_mod_of_dvd {p N : ℕ} (h : p ∣ N) (y : ℕ) : ((y % N : ℕ) : ZMod p) = (y : ZMod p) := by
  conv_rhs => rw [← Nat.mod_add_div y N]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff N p).mpr h]
  ring

theorem pock (N a : ℕ) (L : List ℕ) (hL : AllP L) (hc : pockCheck N a L = true) : N.Prime := by
  simp only [pockCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, pm_eq,
    one_mul] at hc
  obtain ⟨⟨⟨⟨h2, hF⟩, hsq⟩, hpow⟩, hg⟩ := hc
  by_contra hN
  set p := N.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have := Fact.mk hp
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hpp : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hN
  set M := N - 1 with hM
  set F := L.prod with hFdef
  set x : ZMod p := (a : ZMod p)
  have hx1 : x ^ M = 1 := by
    have := cast_mod_of_dvd hpN (a ^ M)
    rw [hpow] at this
    simp only [x]; push_cast at this ⊢; exact this.symm
  have hM0 : 0 < M := by omega
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hx1; exact zero_ne_one hx1
  set d := orderOf x
  have hdM : d ∣ M := orderOf_dvd_of_pow_eq_one hx1
  obtain ⟨k, hk⟩ := hdM
  have hcop : Nat.Coprime F k := by
    apply Nat.coprime_of_dvd
    intro q hq hqF hqk
    have hqL : q ∈ L := by
      obtain ⟨r, hr, hqr⟩ := ((Nat.prime_iff.mp hq).dvd_prod_iff).mp hqF
      have hrp := AllP_mem hL r hr
      rwa [(Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr]
    have hgq := hg q hqL
    obtain ⟨j, hj⟩ := hqk
    have hMq : M / q = d * j := by
      rw [hk, hj, ← mul_assoc, mul_comm d q, mul_assoc, Nat.mul_div_cancel_left _ hq.pos]
    have hxq : x ^ (M / q) = 1 := by rw [hMq, pow_mul, pow_orderOf_eq_one, one_pow]
    have hdiv : p ∣ a ^ (M / q) % N + N - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      rw [Nat.cast_sub (by omega)]
      push_cast
      rw [cast_mod_of_dvd hpN, (ZMod.natCast_eq_zero_iff N p).mpr hpN]
      push_cast
      simp only [x] at hxq
      rw [hxq]; ring
    have := Nat.dvd_gcd hdiv hpN
    rw [hgq] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hFd : F ∣ d := hcop.dvd_of_dvd_mul_right (by rw [← hk]; exact Nat.dvd_of_mod_eq_zero hF)
  have hdp : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hx0
  have hFp : F ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hFd.trans hdp)
  have h5 : F * F < p * p := Nat.mul_self_lt_mul_self (Nat.lt_of_le_sub_one hp.pos hFp)
  have h6 : N < F * F := hsq
  rw [sq] at hpp
  exact absurd (h6.trans (h5.trans_le hpp)) (lt_irrefl N)

/-! ## Small primes by trial division (k < B^2) -/

def isPB (B k : ℕ) : Bool :=
  decide (2 ≤ k) && decide (k < B * B) && (List.range B).all
    (fun d => decide (d < 2) || decide (k < d * d) || (k % d != 0))

theorem isPB_prime {B k : ℕ} (h : isPB B k = true) : k.Prime := by
  simp only [isPB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, hk⟩, h⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hms hd => ?_⟩
  have hmm : m * m ≤ k := Nat.le_sqrt.mp hms
  have hmB : m < B := by nlinarith
  have hmod : k % m = 0 := Nat.mod_eq_zero_of_dvd hd
  rcases h m hmB with (h1 | h1) | h1
  · omega
  · omega
  · exact h1 hmod

theorem prime_isPB {B k : ℕ} (h : k.Prime) (hk : k < B * B) : isPB B k = true := by
  simp only [isPB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨h.two_le, hk⟩, fun d hd => ?_⟩
  by_cases h1 : d < 2
  · exact Or.inl (Or.inl h1)
  by_cases h2 : k < d * d
  · exact Or.inl (Or.inr h2)
  right
  intro hmod
  have hdvd : d ∣ k := Nat.dvd_of_mod_eq_zero hmod
  rcases (Nat.dvd_prime h).mp hdvd with h3 | h3
  · omega
  · subst h3
    have := h.two_le
    nlinarith

theorem sp {k : ℕ} (h : isPB 1000 k = true) : k.Prime := isPB_prime h

/-! ## The first 50 primes and `Nat.nth Nat.Prime` -/

def K : ℕ := 50

def Pl : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
  181, 191, 193, 197, 199, 211, 223, 227, 229]

theorem checkP : Pl.all (isPB 16) = true := by decide +kernel

theorem checkGap : (List.range (K - 1)).all (fun i =>
    decide (Pl.getD i 0 < Pl.getD (i + 1) 0) &&
    (List.range (Pl.getD (i + 1) 0 - Pl.getD i 0 - 1)).all
      (fun j => !isPB 16 (Pl.getD i 0 + 1 + j))) = true := by decide +kernel

theorem Pl_prime {i : ℕ} (hi : i < K) : (Pl.getD i 0).Prime := by
  have h := checkP
  rw [List.all_eq_true] at h
  have hlen : i < Pl.length := by
    have : Pl.length = K := by decide +kernel
    omega
  have hmem : Pl.getD i 0 ∈ Pl := by
    rw [List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem hlen
  exact isPB_prime (h _ hmem)

theorem Pl_lt {i : ℕ} (hi : i < K) : Pl.getD i 0 < 256 := by
  have hlen : i < Pl.length := by
    have : Pl.length = K := by decide +kernel
    omega
  have hmem : Pl.getD i 0 ∈ Pl := by
    rw [List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem hlen
  have : ∀ x ∈ Pl, x < 256 := by decide +kernel
  exact this _ hmem

theorem Pl_gap {i : ℕ} (hi : i + 1 < K) :
    Pl.getD i 0 < Pl.getD (i + 1) 0 ∧
    ∀ k, Pl.getD i 0 < k → k < Pl.getD (i + 1) 0 → ¬ k.Prime := by
  have h := checkGap
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_range.mpr (by unfold K at hi ⊢; omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at h1
  refine ⟨h1.1, fun k hk1 hk2 hk => ?_⟩
  have := h1.2 (k - Pl.getD i 0 - 1) (by omega)
  have e : Pl.getD i 0 + 1 + (k - Pl.getD i 0 - 1) = k := by omega
  rw [e] at this
  have hk256 : k < 16 * 16 := by have := Pl_lt hi; omega
  rw [prime_isPB hk hk256] at this
  exact absurd this (by simp)

theorem nth_eq : ∀ i, i < K → Nat.nth Nat.Prime i = Pl.getD i 0 := by
  intro i
  induction i with
  | zero => intro _; rw [Nat.nth_prime_zero_eq_two]; decide +kernel
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    obtain ⟨hlt, hgap⟩ := Pl_gap hi
    have hq := Pl_prime hi
    have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have hlow : Pl.getD (i + 1) 0 ≤ Nat.nth Nat.Prime (i + 1) := by
      by_contra hc
      rw [not_le] at hc
      have h1 : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) := hmono (Nat.lt_succ_self i)
      exact hgap _ (ih' ▸ h1) hc (Nat.prime_nth_prime _)
    have hup : Nat.nth Nat.Prime (i + 1) ≤ Pl.getD (i + 1) 0 := by
      have hj := Nat.nth_count (p := Nat.Prime) hq
      have hij : i < Nat.count Nat.Prime (Pl.getD (i + 1) 0) := by
        rw [← hmono.lt_iff_lt, hj, ih']; exact hlt
      calc Nat.nth Nat.Prime (i + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime (Pl.getD (i + 1) 0)) :=
            hmono.monotone hij
        _ = _ := hj
    omega

/-! ## Primorial, computably -/

def Pc : ℕ → ℕ
  | 0 => 1
  | n + 1 => Pc n * (if isPB 16 (n + 1) then n + 1 else 1)

theorem prim_succ (n : ℕ) : primorial (n + 1) = primorial n * (if (n + 1).Prime then n + 1 else 1) := by
  unfold primorial
  rw [Finset.range_add_one (n := n + 1), Finset.filter_insert]
  split_ifs with h
  · rw [Finset.prod_insert (by simp), mul_comm]
  · simp

theorem primorial_eq : ∀ n, n < 256 → primorial n = Pc n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [prim_succ, ih (by omega), Pc]
    congr 1
    by_cases hp : (n + 1).Prime
    · rw [if_pos hp, prime_isPB hp (by norm_num; omega)]; rfl
    · have : isPB 16 (n + 1) = false := by
        cases h : isPB 16 (n + 1)
        · rfl
        · exact absurd (isPB_prime h) hp
      rw [if_neg hp, this]; rfl

theorem case_lemma (i m N : ℕ) (hi : i < 50)
    (h : (decide (1 < m) && decide (m < 8 * Pl.getD i 0) && (Pc (Pl.getD i 0) + m == N)) = true)
    (hp : N.Prime) :
    ∃ m', 1 < m' ∧ m' < 8 * Nat.nth Nat.Prime i ∧ (primorial (Nat.nth Nat.Prime i) + m').Prime := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨m, h1, ?_, ?_⟩
  · rw [nth_eq i hi]; exact h2
  · rw [nth_eq i hi, primorial_eq _ (Pl_lt hi), h3]; exact hp

end MarcellusA097587

namespace MarcellusA097587

theorem c0 : Nat.Prime 9699713 :=
  pock 9699713 5 [2, 2, 2, 2, 2, 2, 2, 11, 83, 83] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c1 : Nat.Prime 223092907 :=
  pock 223092907 2 [2, 3, 37, 263, 3821] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c2 : Nat.Prime 6469693291 :=
  pock 6469693291 3 [2, 3, 3, 3, 5, 2677, 8951] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c3 : Nat.Prime 4885523 :=
  pock 4885523 2 [2, 23, 106207] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c4 : Nat.Prime 200560490197 :=
  pock 200560490197 2 [2, 2, 3, 11, 311, 4885523] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c3, trivial⟩ (by decide +kernel)

theorem c5 : Nat.Prime 319583899 :=
  pock 319583899 2 [2, 3, 3, 31, 463, 1237] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c6 : Nat.Prime 82452645943 :=
  pock 82452645943 3 [2, 3, 43, 319583899] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c5, trivial⟩ (by decide +kernel)

theorem c7 : Nat.Prime 7420738134871 :=
  pock 7420738134871 3 [2, 3, 3, 5, 82452645943] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c6, trivial⟩ (by decide +kernel)

theorem c8 : Nat.Prime 135826010503 :=
  pock 135826010503 5 [2, 3, 7, 7, 13, 727, 48883] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c9 : Nat.Prime 543304042013 :=
  pock 543304042013 2 [2, 2, 135826010503] ⟨sp (by decide +kernel), sp (by decide +kernel), c8, trivial⟩ (by decide +kernel)

theorem c10 : Nat.Prime 304250263527281 :=
  pock 304250263527281 6 [2, 2, 2, 2, 5, 7, 543304042013] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c9, trivial⟩ (by decide +kernel)

theorem c11 : Nat.Prime 13082761331670077 :=
  pock 13082761331670077 2 [2, 2, 23, 23, 2297, 34487, 78049] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c12 : Nat.Prime 28616051 :=
  pock 28616051 2 [2, 5, 5, 572321] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c13 : Nat.Prime 171696307 :=
  pock 171696307 2 [2, 3, 28616051] ⟨sp (by decide +kernel), sp (by decide +kernel), c12, trivial⟩ (by decide +kernel)

theorem c14 : Nat.Prime 1727218490417111 :=
  pock 1727218490417111 23 [2, 5, 997, 1009, 171696307] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c13, trivial⟩ (by decide +kernel)

theorem c15 : Nat.Prime 614889782588491517 :=
  pock 614889782588491517 2 [2, 2, 89, 1727218490417111] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c14, trivial⟩ (by decide +kernel)

theorem c16 : Nat.Prime 6371318651 :=
  pock 6371318651 2 [2, 5, 5, 17, 89, 84221] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c17 : Nat.Prime 32589158477190044789 :=
  pock 32589158477190044789 2 [2, 2, 29, 61, 67, 10789, 6371318651] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c16, trivial⟩ (by decide +kernel)

theorem c18 : Nat.Prime 1265200439 :=
  pock 1265200439 29 [2, 43, 43, 342131] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c19 : Nat.Prime 16885865063 :=
  pock 16885865063 5 [2, 11, 811, 946411] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c20 : Nat.Prime 1922760350154212639131 :=
  pock 1922760350154212639131 2 [2, 3, 3, 5, 1265200439, 16885865063] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c18, c19, trivial⟩ (by decide +kernel)

theorem c21 : Nat.Prime 33906754487 :=
  pock 33906754487 5 [2, 11, 59, 167, 156421] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c22 : Nat.Prime 2644726849987 :=
  pock 2644726849987 2 [2, 3, 13, 33906754487] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c21, trivial⟩ (by decide +kernel)

theorem c23 : Nat.Prime 101504616502501061 :=
  pock 101504616502501061 2 [2, 2, 5, 19, 101, 2644726849987] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c22, trivial⟩ (by decide +kernel)

theorem c24 : Nat.Prime 117288381359406970983379 :=
  pock 117288381359406970983379 2 [2, 3, 192583, 101504616502501061] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c23, trivial⟩ (by decide +kernel)

theorem c25 : Nat.Prime 339176441 :=
  pock 339176441 3 [2, 2, 2, 5, 47, 180413] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c26 : Nat.Prime 15424873 :=
  pock 15424873 10 [2, 2, 2, 3, 683, 941] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c27 : Nat.Prime 1635036539 :=
  pock 1635036539 2 [2, 53, 15424873] ⟨sp (by decide +kernel), sp (by decide +kernel), c26, trivial⟩ (by decide +kernel)

theorem c28 : Nat.Prime 7858321551080267055879179 :=
  pock 7858321551080267055879179 2 [2, 11, 644101, 339176441, 1635036539] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c25, c27, trivial⟩ (by decide +kernel)

theorem c29 : Nat.Prime 1160943613 :=
  pock 1160943613 2 [2, 2, 3, 3613, 26777] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c30 : Nat.Prime 1483488961 :=
  pock 1483488961 7 [2, 2, 2, 2, 2, 2, 3, 5, 23, 67187] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c31 : Nat.Prime 175051697399 :=
  pock 175051697399 13 [2, 59, 1483488961] ⟨sp (by decide +kernel), sp (by decide +kernel), c30, trivial⟩ (by decide +kernel)

theorem c32 : Nat.Prime 350103394799 :=
  pock 350103394799 7 [2, 175051697399] ⟨sp (by decide +kernel), c31, trivial⟩ (by decide +kernel)

theorem c33 : Nat.Prime 557940830126698960967415493 :=
  pock 557940830126698960967415493 2 [2, 2, 3, 3, 17, 2243, 1160943613, 350103394799] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c29, c32, trivial⟩ (by decide +kernel)

theorem c34 : Nat.Prime 2444111 :=
  pock 2444111 13 [2, 5, 244411] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c35 : Nat.Prime 4888223 :=
  pock 4888223 5 [2, 2444111] ⟨sp (by decide +kernel), c34, trivial⟩ (by decide +kernel)

theorem c36 : Nat.Prime 645245437 :=
  pock 645245437 2 [2, 2, 3, 11, 4888223] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c35, trivial⟩ (by decide +kernel)

theorem c37 : Nat.Prime 368119597 :=
  pock 368119597 2 [2, 2, 3, 13, 109, 21649] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c38 : Nat.Prime 13457716227127 :=
  pock 13457716227127 3 [2, 3, 3, 3, 677, 368119597] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c37, trivial⟩ (by decide +kernel)

theorem c39 : Nat.Prime 40729680599249024150621323549 :=
  pock 40729680599249024150621323549 6 [2, 2, 3, 13, 107, 281, 645245437, 13457716227127] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c36, c38, trivial⟩ (by decide +kernel)

theorem c40 : Nat.Prime 69553163 :=
  pock 69553163 2 [2, 7, 71, 167, 419] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c41 : Nat.Prime 139106327 :=
  pock 139106327 5 [2, 69553163] ⟨sp (by decide +kernel), c40, trivial⟩ (by decide +kernel)

theorem c42 : Nat.Prime 834637963 :=
  pock 834637963 2 [2, 3, 139106327] ⟨sp (by decide +kernel), sp (by decide +kernel), c41, trivial⟩ (by decide +kernel)

theorem c43 : Nat.Prime 40616821831433 :=
  pock 40616821831433 3 [2, 2, 2, 7, 11, 79, 834637963] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c42, trivial⟩ (by decide +kernel)

theorem c44 : Nat.Prime 261397030391404055173 :=
  pock 261397030391404055173 5 [2, 2, 3, 3, 53, 3373, 40616821831433] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c43, trivial⟩ (by decide +kernel)

theorem c45 : Nat.Prime 26813706394505607565825704619 :=
  pock 26813706394505607565825704619 2 [2, 3, 257, 66523, 261397030391404055173] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c44, trivial⟩ (by decide +kernel)

theorem c46 : Nat.Prime 3217644767340672907899084554281 :=
  pock 3217644767340672907899084554281 13 [2, 2, 2, 3, 5, 26813706394505607565825704619] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c45, trivial⟩ (by decide +kernel)

theorem c47 : Nat.Prime 1029473 :=
  pock 1029473 3 [2, 2, 2, 2, 2, 53, 607] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c48 : Nat.Prime 89823578197 :=
  pock 89823578197 2 [2, 2, 3, 11, 661, 1029473] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c47, trivial⟩ (by decide +kernel)

theorem c49 : Nat.Prime 21448615567823 :=
  pock 21448615567823 5 [2, 73, 83, 199, 607, 14653] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c50 : Nat.Prime 59755842971954879 :=
  pock 59755842971954879 7 [2, 7, 199, 21448615567823] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c49, trivial⟩ (by decide +kernel)

theorem c51 : Nat.Prime 212372265922327639967 :=
  pock 212372265922327639967 5 [2, 1777, 59755842971954879] ⟨sp (by decide +kernel), sp (by decide +kernel), c50, trivial⟩ (by decide +kernel)

theorem c52 : Nat.Prime 267064515689275851355624017992987 :=
  pock 267064515689275851355624017992987 2 [2, 7, 89823578197, 212372265922327639967] ⟨sp (by decide +kernel), sp (by decide +kernel), c48, c51, trivial⟩ (by decide +kernel)

theorem c53 : Nat.Prime 52408429 :=
  pock 52408429 2 [2, 2, 3, 37, 118037] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c54 : Nat.Prime 1623628723 :=
  pock 1623628723 2 [2, 3, 4507, 60041] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c55 : Nat.Prime 64510503454231 :=
  pock 64510503454231 7 [2, 3, 5, 23, 185813, 503159] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c56 : Nat.Prime 23768741896345550770650537601358411 :=
  pock 23768741896345550770650537601358411 2 [2, 5, 433, 52408429, 1623628723, 64510503454231] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c53, c54, c55, trivial⟩ (by decide +kernel)

theorem c57 : Nat.Prime 1858033 :=
  pock 1858033 20 [2, 2, 2, 2, 3, 3, 3, 11, 17, 23] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c58 : Nat.Prime 5310162397 :=
  pock 5310162397 5 [2, 2, 3, 3, 7, 11, 41, 46723] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c59 : Nat.Prime 455856201132863 :=
  pock 455856201132863 5 [2, 42923, 5310162397] ⟨sp (by decide +kernel), sp (by decide +kernel), c58, trivial⟩ (by decide +kernel)

theorem c60 : Nat.Prime 5731024160642353637 :=
  pock 5731024160642353637 2 [2, 2, 7, 449, 455856201132863] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c59, trivial⟩ (by decide +kernel)

theorem c61 : Nat.Prime 2416635343963025112235613 :=
  pock 2416635343963025112235613 2 [2, 2, 271, 389, 5731024160642353637] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c60, trivial⟩ (by decide +kernel)

theorem c62 : Nat.Prime 2305567963945518424753102147331756173 :=
  pock 2305567963945518424753102147331756173 2 [2, 2, 3, 3, 17, 839, 1858033, 2416635343963025112235613] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c57, c61, trivial⟩ (by decide +kernel)

theorem c63 : Nat.Prime 1317989 :=
  pock 1317989 3 [2, 2, 7, 103, 457] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c64 : Nat.Prime 4858081 :=
  pock 4858081 13 [2, 2, 2, 2, 2, 3, 5, 29, 349] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c65 : Nat.Prime 29148487 :=
  pock 29148487 5 [2, 3, 4858081] ⟨sp (by decide +kernel), sp (by decide +kernel), c64, trivial⟩ (by decide +kernel)

theorem c66 : Nat.Prime 1569352383091963 :=
  pock 1569352383091963 2 [2, 3, 3, 7, 7, 61043, 29148487] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c65, trivial⟩ (by decide +kernel)

theorem c67 : Nat.Prime 99682835956232008902942269 :=
  pock 99682835956232008902942269 2 [2, 2, 7, 7, 103, 1747, 1801, 1569352383091963] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c66, trivial⟩ (by decide +kernel)

theorem c68 : Nat.Prime 232862364358497360900063316880507363303 :=
  pock 232862364358497360900063316880507363303 5 [2, 29, 30559, 1317989, 99682835956232008902942269] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c63, c67, trivial⟩ (by decide +kernel)

theorem c69 : Nat.Prime 14657431 :=
  pock 14657431 3 [2, 3, 5, 311, 1571] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c70 : Nat.Prime 370274081 :=
  pock 370274081 6 [2, 2, 2, 2, 2, 5, 11, 101, 2083] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c71 : Nat.Prime 32433298565759529467 :=
  pock 32433298565759529467 5 [2, 7, 199, 1987, 15823, 370274081] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c70, trivial⟩ (by decide +kernel)

theorem c72 : Nat.Prime 3155631092239667886081817960727 :=
  pock 3155631092239667886081817960727 5 [2, 3319, 14657431, 32433298565759529467] ⟨sp (by decide +kernel), sp (by decide +kernel), c69, c71, trivial⟩ (by decide +kernel)

theorem c73 : Nat.Prime 23984823528925228172706521638692258396433 :=
  pock 23984823528925228172706521638692258396433 5 [2, 2, 2, 2, 3, 3, 37, 1039, 1373, 3155631092239667886081817960727] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c72, trivial⟩ (by decide +kernel)

theorem c74 : Nat.Prime 501225523 :=
  pock 501225523 2 [2, 3, 7, 23, 518867] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c75 : Nat.Prime 2004902093 :=
  pock 2004902093 2 [2, 2, 501225523] ⟨sp (by decide +kernel), sp (by decide +kernel), c74, trivial⟩ (by decide +kernel)

theorem c76 : Nat.Prime 163960837 :=
  pock 163960837 5 [2, 2, 3, 13, 23, 45697] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c77 : Nat.Prime 1718863 :=
  pock 1718863 3 [2, 3, 286477] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c78 : Nat.Prime 20069444389 :=
  pock 20069444389 2 [2, 2, 3, 7, 139, 1718863] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c77, trivial⟩ (by decide +kernel)

theorem c79 : Nat.Prime 382267147368358876866677063 :=
  pock 382267147368358876866677063 5 [2, 97, 281, 2131, 163960837, 20069444389] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c76, c78, trivial⟩ (by decide +kernel)

theorem c80 : Nat.Prime 15238697562692258267413214439433 :=
  pock 15238697562692258267413214439433 10 [2, 2, 2, 3, 11, 151, 382267147368358876866677063] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c79, trivial⟩ (by decide +kernel)

theorem c81 : Nat.Prime 2566376117594999414479597815340071648394597 :=
  pock 2566376117594999414479597815340071648394597 5 [2, 2, 3, 7, 2004902093, 15238697562692258267413214439433] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c75, c80, trivial⟩ (by decide +kernel)

theorem c82 : Nat.Prime 33576929 :=
  pock 33576929 15 [2, 2, 2, 2, 2, 7, 11, 13627] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c83 : Nat.Prime 113225098050191 :=
  pock 113225098050191 7 [2, 5, 7, 67, 719, 33576929] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c82, trivial⟩ (by decide +kernel)

theorem c84 : Nat.Prime 10416709020617573 :=
  pock 10416709020617573 2 [2, 2, 23, 113225098050191] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c83, trivial⟩ (by decide +kernel)

theorem c85 : Nat.Prime 50094744649 :=
  pock 50094744649 7 [2, 2, 2, 3, 13, 23, 307, 22739] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c86 : Nat.Prime 711388911358374445901 :=
  pock 711388911358374445901 3 [2, 2, 5, 5, 11, 191, 257, 263, 50094744649] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c85, trivial⟩ (by decide +kernel)

theorem c87 : Nat.Prime 279734996817854936178276161872067809674997453 :=
  pock 279734996817854936178276161872067809674997453 2 [2, 2, 3, 37, 85021, 10416709020617573, 711388911358374445901] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c84, c86, trivial⟩ (by decide +kernel)

theorem c88 : Nat.Prime 5206823 :=
  pock 5206823 5 [2, 31, 137, 613] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c89 : Nat.Prime 1218396583 :=
  pock 1218396583 3 [2, 3, 3, 13, 5206823] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c88, trivial⟩ (by decide +kernel)

theorem c90 : Nat.Prime 10997489 :=
  pock 10997489 3 [2, 2, 2, 2, 687343] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c91 : Nat.Prime 3893111107 :=
  pock 3893111107 3 [2, 3, 59, 10997489] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c90, trivial⟩ (by decide +kernel)

theorem c92 : Nat.Prime 37399471903 :=
  pock 37399471903 3 [2, 3, 3, 3, 13, 19, 97, 137, 211] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c93 : Nat.Prime 49139633 :=
  pock 49139633 3 [2, 2, 2, 2, 113, 27179] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c94 : Nat.Prime 56707136483 :=
  pock 56707136483 2 [2, 577, 49139633] ⟨sp (by decide +kernel), sp (by decide +kernel), c93, trivial⟩ (by decide +kernel)

theorem c95 : Nat.Prime 31610054640417607788145206291543662493274687181 :=
  pock 31610054640417607788145206291543662493274687181 10 [2, 2, 5, 19, 8269, 1218396583, 3893111107, 37399471903, 56707136483] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c89, c91, c92, c94, trivial⟩ (by decide +kernel)

theorem c96 : Nat.Prime 305040313 :=
  pock 305040313 5 [2, 2, 2, 3, 3, 131, 32341] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c97 : Nat.Prime 1928464858787 :=
  pock 1928464858787 2 [2, 29, 109, 305040313] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c96, trivial⟩ (by decide +kernel)

theorem c98 : Nat.Prime 4551121665511 :=
  pock 4551121665511 6 [2, 3, 5, 7, 7, 14479, 213827] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c99 : Nat.Prime 8620318765627 :=
  pock 8620318765627 2 [2, 3, 1123, 21323, 59999] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c100 : Nat.Prime 4014476939333036189094441199026045136645885247893 :=
  pock 4014476939333036189094441199026045136645885247893 2 [2, 2, 3, 4663, 948263, 1928464858787, 4551121665511, 8620318765627] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c97, c98, c99, trivial⟩ (by decide +kernel)

theorem c101 : Nat.Prime 56410933 :=
  pock 56410933 2 [2, 2, 3, 97, 48463] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c102 : Nat.Prime 1827803 :=
  pock 1827803 2 [2, 709, 1289] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c103 : Nat.Prime 91390151 :=
  pock 91390151 13 [2, 5, 5, 1827803] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c102, trivial⟩ (by decide +kernel)

theorem c104 : Nat.Prime 10187077681403664809 :=
  pock 10187077681403664809 3 [2, 2, 2, 13, 19, 56410933, 91390151] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c101, c103, trivial⟩ (by decide +kernel)

theorem c105 : Nat.Prime 7469699 :=
  pock 7469699 2 [2, 17, 19, 31, 373] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c106 : Nat.Prime 283848563 :=
  pock 283848563 2 [2, 19, 7469699] ⟨sp (by decide +kernel), sp (by decide +kernel), c105, trivial⟩ (by decide +kernel)

theorem c107 : Nat.Prime 342321366979 :=
  pock 342321366979 2 [2, 3, 3, 67, 283848563] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c106, trivial⟩ (by decide +kernel)

theorem c108 : Nat.Prime 11876983 :=
  pock 11876983 3 [2, 3, 13, 13, 13, 17, 53] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c109 : Nat.Prime 31677528930689 :=
  pock 31677528930689 3 [2, 2, 2, 2, 2, 2, 2, 67, 311, 11876983] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c108, trivial⟩ (by decide +kernel)

theorem c110 : Nat.Prime 44095120271519089 :=
  pock 44095120271519089 7 [2, 2, 2, 2, 3, 29, 31677528930689] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c109, trivial⟩ (by decide +kernel)

theorem c111 : Nat.Prime 150947018484498281873727621311 :=
  pock 150947018484498281873727621311 7 [2, 5, 342321366979, 44095120271519089] ⟨sp (by decide +kernel), sp (by decide +kernel), c107, c110, trivial⟩ (by decide +kernel)

theorem c112 : Nat.Prime 525896479052627740771371797072411912900610967452859 :=
  pock 525896479052627740771371797072411912900610967452859 2 [2, 3, 3, 19, 10187077681403664809, 150947018484498281873727621311] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c104, c111, trivial⟩ (by decide +kernel)

theorem c113 : Nat.Prime 225606187 :=
  pock 225606187 3 [2, 3, 3, 13, 173, 5573] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c114 : Nat.Prime 480084225160965599 :=
  pock 480084225160965599 11 [2, 97, 179, 233, 263, 225606187] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c113, trivial⟩ (by decide +kernel)

theorem c115 : Nat.Prime 960168450321931199 :=
  pock 960168450321931199 13 [2, 480084225160965599] ⟨sp (by decide +kernel), c114, trivial⟩ (by decide +kernel)

theorem c116 : Nat.Prime 1191373 :=
  pock 1191373 6 [2, 2, 3, 7, 13, 1091] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c117 : Nat.Prime 469400963 :=
  pock 469400963 2 [2, 197, 1191373] ⟨sp (by decide +kernel), sp (by decide +kernel), c116, trivial⟩ (by decide +kernel)

theorem c118 : Nat.Prime 227005964161 :=
  pock 227005964161 13 [2, 2, 2, 2, 2, 2, 2, 3, 5, 6547, 18059] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c119 : Nat.Prime 96114250001893032112787 :=
  pock 96114250001893032112787 2 [2, 11, 41, 469400963, 227005964161] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c117, c118, trivial⟩ (by decide +kernel)

theorem c120 : Nat.Prime 2536938579444956676920291313418358458672941371 :=
  pock 2536938579444956676920291313418358458672941371 2 [2, 5, 2749, 960168450321931199, 96114250001893032112787] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c115, c119, trivial⟩ (by decide +kernel)

theorem c121 : Nat.Prime 72047817630210000485677936198920432067383702541010953 :=
  pock 72047817630210000485677936198920432067383702541010953 5 [2, 2, 2, 3, 107, 11059, 2536938579444956676920291313418358458672941371] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c120, trivial⟩ (by decide +kernel)

theorem c122 : Nat.Prime 4092593 :=
  pock 4092593 3 [2, 2, 2, 2, 7, 36541] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c123 : Nat.Prime 16030717 :=
  pock 16030717 2 [2, 2, 3, 13, 102761] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c124 : Nat.Prime 96184303 :=
  pock 96184303 6 [2, 3, 16030717] ⟨sp (by decide +kernel), sp (by decide +kernel), c123, trivial⟩ (by decide +kernel)

theorem c125 : Nat.Prime 1154211637 :=
  pock 1154211637 6 [2, 2, 3, 96184303] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c124, trivial⟩ (by decide +kernel)

theorem c126 : Nat.Prime 2019870364751 :=
  pock 2019870364751 7 [2, 5, 5, 5, 7, 1154211637] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c125, trivial⟩ (by decide +kernel)

theorem c127 : Nat.Prime 67579933 :=
  pock 67579933 14 [2, 2, 3, 7, 804523] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c128 : Nat.Prime 675799331 :=
  pock 675799331 2 [2, 5, 67579933] ⟨sp (by decide +kernel), sp (by decide +kernel), c127, trivial⟩ (by decide +kernel)

theorem c129 : Nat.Prime 32003707274287421 :=
  pock 32003707274287421 2 [2, 2, 5, 7, 338263, 675799331] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c128, trivial⟩ (by decide +kernel)

theorem c130 : Nat.Prime 2220546437755582554122932639 :=
  pock 2220546437755582554122932639 3 [2, 3, 3, 59, 7901, 8269, 32003707274287421] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c129, trivial⟩ (by decide +kernel)

theorem c131 : Nat.Prime 10014646650599190067509233131649940057366334653200433329 :=
  pock 10014646650599190067509233131649940057366334653200433329 6 [2, 2, 2, 2, 7, 17, 286541, 4092593, 2019870364751, 2220546437755582554122932639] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c122, c126, c130, trivial⟩ (by decide +kernel)

theorem c132 : Nat.Prime 1813943 :=
  pock 1813943 5 [2, 13, 69767] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c133 : Nat.Prime 1462038059 :=
  pock 1462038059 2 [2, 13, 31, 1813943] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c132, trivial⟩ (by decide +kernel)

theorem c134 : Nat.Prime 1006751 :=
  pock 1006751 11 [2, 5, 5, 5, 4027] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c135 : Nat.Prime 1815491 :=
  pock 1815491 2 [2, 5, 181549] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c136 : Nat.Prime 27207847494824527 :=
  pock 27207847494824527 3 [2, 3, 3, 827, 1006751, 1815491] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c134, c135, trivial⟩ (by decide +kernel)

theorem c137 : Nat.Prime 14148080697308754041 :=
  pock 14148080697308754041 3 [2, 2, 2, 5, 13, 27207847494824527] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c136, trivial⟩ (by decide +kernel)

theorem c138 : Nat.Prime 4320317917 :=
  pock 4320317917 5 [2, 2, 3, 3, 17, 239, 29537] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c139 : Nat.Prime 2008697 :=
  pock 2008697 3 [2, 2, 2, 251087] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c140 : Nat.Prime 3543877 :=
  pock 3543877 11 [2, 2, 3, 3, 7, 7, 7, 7, 41] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c141 : Nat.Prime 14237150196539 :=
  pock 14237150196539 2 [2, 2008697, 3543877] ⟨sp (by decide +kernel), c139, c140, trivial⟩ (by decide +kernel)

theorem c142 : Nat.Prime 199320102751547 :=
  pock 199320102751547 5 [2, 7, 14237150196539] ⟨sp (by decide +kernel), sp (by decide +kernel), c141, trivial⟩ (by decide +kernel)

theorem c143 : Nat.Prime 1722252422271579007135199 :=
  pock 1722252422271579007135199 11 [2, 4320317917, 199320102751547] ⟨sp (by decide +kernel), c138, c142, trivial⟩ (by decide +kernel)

theorem c144 : Nat.Prime 1492182350939279320058875736615841068547583863326864530567 :=
  pock 1492182350939279320058875736615841068547583863326864530567 5 [2, 3, 3, 13, 179, 1462038059, 14148080697308754041, 1722252422271579007135199] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c133, c137, c143, trivial⟩ (by decide +kernel)

theorem c145 : Nat.Prime 150545964367 :=
  pock 150545964367 3 [2, 3, 3, 3, 7, 1531, 260137] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c146 : Nat.Prime 39278044287207769 :=
  pock 39278044287207769 11 [2, 2, 2, 3, 7, 1553, 150545964367] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c145, trivial⟩ (by decide +kernel)

theorem c147 : Nat.Prime 1480776456477178384550189 :=
  pock 1480776456477178384550189 3 [2, 2, 23, 409781, 39278044287207769] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c146, trivial⟩ (by decide +kernel)

theorem c148 : Nat.Prime 4744423 :=
  pock 4744423 3 [2, 3, 3, 229, 1151] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c149 : Nat.Prime 6289037 :=
  pock 6289037 2 [2, 2, 13, 120943] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c150 : Nat.Prime 59675703581303 :=
  pock 59675703581303 5 [2, 4744423, 6289037] ⟨sp (by decide +kernel), c148, c149, trivial⟩ (by decide +kernel)

theorem c151 : Nat.Prime 7882563686054313271 :=
  pock 7882563686054313271 3 [2, 3, 5, 7, 17, 37, 59675703581303] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c150, trivial⟩ (by decide +kernel)

theorem c152 : Nat.Prime 78825636860543132711 :=
  pock 78825636860543132711 7 [2, 5, 7882563686054313271] ⟨sp (by decide +kernel), sp (by decide +kernel), c151, trivial⟩ (by decide +kernel)

theorem c153 : Nat.Prime 1889608166820939977348093 :=
  pock 1889608166820939977348093 2 [2, 2, 13, 461, 78825636860543132711] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c152, trivial⟩ (by decide +kernel)

theorem c154 : Nat.Prime 225319534991831177328890236228992001350685163362356544092077 :=
  pock 225319534991831177328890236228992001350685163362356544092077 2 [2, 2, 83, 379, 683, 937, 1480776456477178384550189, 1889608166820939977348093] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c147, c153, trivial⟩ (by decide +kernel)

theorem c155 : Nat.Prime 7590031 :=
  pock 7590031 12 [2, 3, 5, 7, 47, 769] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c156 : Nat.Prime 82400675353 :=
  pock 82400675353 5 [2, 2, 2, 3, 8999, 381527] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c157 : Nat.Prime 19308977 :=
  pock 19308977 3 [2, 2, 2, 2, 439, 2749] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c158 : Nat.Prime 28310204190137 :=
  pock 28310204190137 5 [2, 2, 2, 11, 16661, 19308977] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c157, trivial⟩ (by decide +kernel)

theorem c159 : Nat.Prime 6454726555351237 :=
  pock 6454726555351237 2 [2, 2, 3, 19, 28310204190137] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c158, trivial⟩ (by decide +kernel)

theorem c160 : Nat.Prime 8961311 :=
  pock 8961311 7 [2, 5, 181, 4951] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c161 : Nat.Prime 17922623 :=
  pock 17922623 5 [2, 8961311] ⟨sp (by decide +kernel), c160, trivial⟩ (by decide +kernel)

theorem c162 : Nat.Prime 213117859 :=
  pock 213117859 3 [2, 3, 3, 3, 139, 28393] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c163 : Nat.Prime 10003275339293693665476313 :=
  pock 10003275339293693665476313 7 [2, 2, 2, 3, 11, 11, 101, 8929, 17922623, 213117859] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c161, c162, trivial⟩ (by decide +kernel)

theorem c164 : Nat.Prime 35375166993717494840635767087951744212057570647889977422430309 :=
  pock 35375166993717494840635767087951744212057570647889977422430309 2 [2, 2, 3, 73, 7590031, 82400675353, 6454726555351237, 10003275339293693665476313] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c155, c156, c159, c163, trivial⟩ (by decide +kernel)

theorem c165 : Nat.Prime 10860547 :=
  pock 10860547 2 [2, 3, 223, 8117] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c166 : Nat.Prime 3491971393 :=
  pock 3491971393 5 [2, 2, 2, 2, 2, 2, 3, 7, 13, 19, 67, 157] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c167 : Nat.Prime 1236157873123 :=
  pock 1236157873123 2 [2, 3, 59, 3491971393] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c166, trivial⟩ (by decide +kernel)

theorem c168 : Nat.Prime 3733254989 :=
  pock 3733254989 2 [2, 2, 257, 433, 8387] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c169 : Nat.Prime 33200404071935329 :=
  pock 33200404071935329 14 [2, 2, 2, 2, 2, 3, 3, 3, 3, 47, 73, 3733254989] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c168, trivial⟩ (by decide +kernel)

theorem c170 : Nat.Prime 17125021 :=
  pock 17125021 2 [2, 2, 3, 3, 3, 3, 5, 11, 31, 31] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c171 : Nat.Prime 2242384499783 :=
  pock 2242384499783 10 [2, 7, 47, 199, 17125021] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c170, trivial⟩ (by decide +kernel)

theorem c172 : Nat.Prime 13588769960395679052238201 :=
  pock 13588769960395679052238201 11 [2, 2, 2, 3, 5, 5, 7, 1493, 966409, 2242384499783] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c171, trivial⟩ (by decide +kernel)

theorem c173 : Nat.Prime 5766152219975951659023630035336134306565384015606066319856069049 :=
  pock 5766152219975951659023630035336134306565384015606066319856069049 3 [2, 2, 2, 7, 17, 10860547, 1236157873123, 33200404071935329, 13588769960395679052238201] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c165, c167, c169, c172, trivial⟩ (by decide +kernel)

theorem c174 : Nat.Prime 7258067 :=
  pock 7258067 2 [2, 41, 88513] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c175 : Nat.Prime 1495161803 :=
  pock 1495161803 2 [2, 103, 7258067] ⟨sp (by decide +kernel), sp (by decide +kernel), c174, trivial⟩ (by decide +kernel)

theorem c176 : Nat.Prime 3308077166596711 :=
  pock 3308077166596711 3 [2, 3, 5, 31, 97, 239, 271, 566179] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c177 : Nat.Prime 10372207 :=
  pock 10372207 3 [2, 3, 13, 13, 53, 193] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c178 : Nat.Prime 232584025649219 :=
  pock 232584025649219 2 [2, 443, 25309, 10372207] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c177, trivial⟩ (by decide +kernel)

theorem c179 : Nat.Prime 1481095075334226593 :=
  pock 1481095075334226593 3 [2, 2, 2, 2, 2, 199, 232584025649219] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c178, trivial⟩ (by decide +kernel)

theorem c180 : Nat.Prime 1148437 :=
  pock 1148437 2 [2, 2, 3, 3, 19, 23, 73] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c181 : Nat.Prime 1273204771 :=
  pock 1273204771 3 [2, 3, 5, 107, 396637] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c182 : Nat.Prime 4348569320621364899 :=
  pock 4348569320621364899 2 [2, 1487, 1148437, 1273204771] ⟨sp (by decide +kernel), sp (by decide +kernel), c180, c181, trivial⟩ (by decide +kernel)

theorem c183 : Nat.Prime 962947420735983927056946215901134429196419130606213075415963491469 :=
  pock 962947420735983927056946215901134429196419130606213075415963491469 7 [2, 2, 3, 11, 229, 1495161803, 3308077166596711, 1481095075334226593, 4348569320621364899] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c175, c176, c179, c182, trivial⟩ (by decide +kernel)

theorem c184 : Nat.Prime 3301999 :=
  pock 3301999 7 [2, 3, 7, 29, 2711] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c185 : Nat.Prime 7747013 :=
  pock 7747013 2 [2, 2, 7, 13, 21283] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c186 : Nat.Prime 15494027 :=
  pock 15494027 2 [2, 7747013] ⟨sp (by decide +kernel), c185, trivial⟩ (by decide +kernel)

theorem c187 : Nat.Prime 9612634319 :=
  pock 9612634319 7 [2, 7, 19, 31, 67, 127, 137] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c188 : Nat.Prime 76901074553 :=
  pock 76901074553 3 [2, 2, 2, 9612634319] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c187, trivial⟩ (by decide +kernel)

theorem c189 : Nat.Prime 1673489 :=
  pock 1673489 3 [2, 2, 2, 2, 104593] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c190 : Nat.Prime 203755023803 :=
  pock 203755023803 2 [2, 11, 19373, 478067] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c191 : Nat.Prime 4075100476061 :=
  pock 4075100476061 2 [2, 2, 5, 203755023803] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c190, trivial⟩ (by decide +kernel)

theorem c192 : Nat.Prime 19009673 :=
  pock 19009673 5 [2, 2, 2, 11, 17, 97, 131] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c193 : Nat.Prime 9914609011189 :=
  pock 9914609011189 6 [2, 2, 3, 7, 7, 887, 19009673] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c192, trivial⟩ (by decide +kernel)

theorem c194 : Nat.Prime 4462525502145346918453138055198947 :=
  pock 4462525502145346918453138055198947 2 [2, 3, 11, 1673489, 4075100476061, 9914609011189] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c189, c191, c193, trivial⟩ (by decide +kernel)

theorem c195 : Nat.Prime 175571639717518273447429174366901260736609305497121664763431 :=
  pock 175571639717518273447429174366901260736609305497121664763431 11 [2, 5, 3301999, 15494027, 76901074553, 4462525502145346918453138055198947] ⟨sp (by decide +kernel), sp (by decide +kernel), c184, c186, c188, c194, trivial⟩ (by decide +kernel)

theorem c196 : Nat.Prime 166589903787325219380851695350896256250980509594874862046961683989901 :=
  pock 166589903787325219380851695350896256250980509594874862046961683989901 10 [2, 2, 5, 5, 19, 499391, 175571639717518273447429174366901260736609305497121664763431] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c195, trivial⟩ (by decide +kernel)

theorem c197 : Nat.Prime 9336251 :=
  pock 9336251 7 [2, 5, 5, 5, 5, 7, 11, 97] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c198 : Nat.Prime 2763222312648292097 :=
  pock 2763222312648292097 3 [2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 419, 56311, 9336251] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c197, trivial⟩ (by decide +kernel)

theorem c199 : Nat.Prime 1757201 :=
  pock 1757201 6 [2, 2, 2, 2, 5, 5, 23, 191] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c200 : Nat.Prime 45687227 :=
  pock 45687227 2 [2, 13, 1757201] ⟨sp (by decide +kernel), sp (by decide +kernel), c199, trivial⟩ (by decide +kernel)

theorem c201 : Nat.Prime 23665983587 :=
  pock 23665983587 2 [2, 7, 37, 45687227] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c200, trivial⟩ (by decide +kernel)

theorem c202 : Nat.Prime 127521419 :=
  pock 127521419 2 [2, 1301, 49009] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c203 : Nat.Prime 6376070951 :=
  pock 6376070951 23 [2, 5, 5, 127521419] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c202, trivial⟩ (by decide +kernel)

theorem c204 : Nat.Prime 616859360225447 :=
  pock 616859360225447 5 [2, 13, 61, 61, 6376070951] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c203, trivial⟩ (by decide +kernel)

theorem c205 : Nat.Prime 617568363367 :=
  pock 617568363367 3 [2, 3, 43, 263, 509, 17881] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c206 : Nat.Prime 2470273453469 :=
  pock 2470273453469 2 [2, 2, 617568363367] ⟨sp (by decide +kernel), sp (by decide +kernel), c205, trivial⟩ (by decide +kernel)

theorem c207 : Nat.Prime 251967892253839 :=
  pock 251967892253839 6 [2, 3, 17, 2470273453469] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c206, trivial⟩ (by decide +kernel)

theorem c208 : Nat.Prime 1007871569015357 :=
  pock 1007871569015357 2 [2, 2, 251967892253839] ⟨sp (by decide +kernel), sp (by decide +kernel), c207, trivial⟩ (by decide +kernel)

theorem c209 : Nat.Prime 176561967025041708071525558523555329278477 :=
  pock 176561967025041708071525558523555329278477 2 [2, 2, 3, 23665983587, 616859360225447, 1007871569015357] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c201, c204, c208, trivial⟩ (by decide +kernel)

theorem c210 : Nat.Prime 29819592777931214269172453467810429868925511217482600306406141434158289 :=
  pock 29819592777931214269172453467810429868925511217482600306406141434158289 7 [2, 2, 2, 2, 3, 11, 389, 297581, 2763222312648292097, 176561967025041708071525558523555329278477] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c198, c209, trivial⟩ (by decide +kernel)

theorem c211 : Nat.Prime 2050579 :=
  pock 2050579 3 [2, 3, 3, 113921] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c212 : Nat.Prime 1215324858247 :=
  pock 1215324858247 3 [2, 3, 98779, 2050579] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c211, trivial⟩ (by decide +kernel)

theorem c213 : Nat.Prime 106991185981 :=
  pock 106991185981 6 [2, 2, 3, 5, 7, 31, 31, 265079] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c214 : Nat.Prime 27425050702509731 :=
  pock 27425050702509731 2 [2, 5, 25633, 106991185981] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c213, trivial⟩ (by decide +kernel)

theorem c215 : Nat.Prime 5355904189 :=
  pock 5355904189 2 [2, 2, 3, 53, 61, 138053] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c216 : Nat.Prime 13998077 :=
  pock 13998077 2 [2, 2, 23, 71, 2143] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c217 : Nat.Prime 1272863 :=
  pock 1272863 5 [2, 577, 1103] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c218 : Nat.Prime 6723262367 :=
  pock 6723262367 5 [2, 19, 139, 1272863] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c217, trivial⟩ (by decide +kernel)

theorem c219 : Nat.Prime 100913142982420526458823 :=
  pock 100913142982420526458823 5 [2, 11, 17, 47, 61, 13998077, 6723262367] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c216, c218, trivial⟩ (by decide +kernel)

theorem c220 : Nat.Prime 451842220687850914653050589269181293 :=
  pock 451842220687850914653050589269181293 2 [2, 2, 11, 19, 5355904189, 100913142982420526458823] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c215, c219, trivial⟩ (by decide +kernel)

theorem c221 : Nat.Prime 903684441375701829306101178538362587 :=
  pock 903684441375701829306101178538362587 2 [2, 451842220687850914653050589269181293] ⟨sp (by decide +kernel), c220, trivial⟩ (by decide +kernel)

theorem c222 : Nat.Prime 277567056257634613875706334172016107442880812949997567784111 :=
  pock 277567056257634613875706334172016107442880812949997567784111 3 [2, 3, 5, 13, 13, 47, 47, 27425050702509731, 903684441375701829306101178538362587] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c214, c221, trivial⟩ (by decide +kernel)

theorem c223 : Nat.Prime 5397346292805549782720214077673687806275517530364350655459511599582614673 :=
  pock 5397346292805549782720214077673687806275517530364350655459511599582614673 3 [2, 2, 2, 2, 1215324858247, 277567056257634613875706334172016107442880812949997567784111] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c212, c222, trivial⟩ (by decide +kernel)

theorem c224 : Nat.Prime 1694723 :=
  pock 1694723 2 [2, 847361] ⟨sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c225 : Nat.Prime 61010029 :=
  pock 61010029 2 [2, 2, 3, 3, 1694723] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c224, trivial⟩ (by decide +kernel)

theorem c226 : Nat.Prime 299250793 :=
  pock 299250793 5 [2, 2, 2, 3, 3, 23, 157, 1151] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c227 : Nat.Prime 63406455024013 :=
  pock 63406455024013 2 [2, 2, 3, 17657, 299250793] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c226, trivial⟩ (by decide +kernel)

theorem c228 : Nat.Prime 39438815024936087 :=
  pock 39438815024936087 5 [2, 311, 63406455024013] ⟨sp (by decide +kernel), sp (by decide +kernel), c227, trivial⟩ (by decide +kernel)

theorem c229 : Nat.Prime 2330021 :=
  pock 2330021 13 [2, 2, 5, 7, 11, 17, 89] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c230 : Nat.Prime 27560481657312133 :=
  pock 27560481657312133 5 [2, 2, 3, 3, 23, 67, 213217, 2330021] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c229, trivial⟩ (by decide +kernel)

theorem c231 : Nat.Prime 7587124995441457093571 :=
  pock 7587124995441457093571 2 [2, 5, 27529, 27560481657312133] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c230, trivial⟩ (by decide +kernel)

theorem c232 : Nat.Prime 122049815837419282165390090099 :=
  pock 122049815837419282165390090099 2 [2, 3, 3, 3, 3, 109, 911, 7587124995441457093571] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c231, trivial⟩ (by decide +kernel)

theorem c233 : Nat.Prime 7655034376952863891802215836327225585153509914521839 :=
  pock 7655034376952863891802215836327225585153509914521839 11 [2, 647, 1229, 39438815024936087, 122049815837419282165390090099] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c228, c232, trivial⟩ (by decide +kernel)

theorem c234 : Nat.Prime 38861888267273083229879302456994515264652230672912208870326372511 :=
  pock 38861888267273083229879302456994515264652230672912208870326372511 7 [2, 5, 53, 157, 61010029, 7655034376952863891802215836327225585153509914521839] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c225, c233, trivial⟩ (by decide +kernel)

theorem c235 : Nat.Prime 1030893141925860008499560888835674370998623848299590975192766715520279329623 :=
  pock 1030893141925860008499560888835674370998623848299590975192766715520279329623 5 [2, 29, 21187, 21587, 38861888267273083229879302456994515264652230672912208870326372511] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c234, trivial⟩ (by decide +kernel)

theorem c236 : Nat.Prime 201501683 :=
  pock 201501683 2 [2, 613, 164357] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c237 : Nat.Prime 390913265021 :=
  pock 390913265021 2 [2, 2, 5, 97, 201501683] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c236, trivial⟩ (by decide +kernel)

theorem c238 : Nat.Prime 3372221 :=
  pock 3372221 2 [2, 2, 5, 103, 1637] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c239 : Nat.Prime 27199637 :=
  pock 27199637 2 [2, 2, 1069, 6361] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c240 : Nat.Prime 10771056253 :=
  pock 10771056253 2 [2, 2, 3, 3, 11, 27199637] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c239, trivial⟩ (by decide +kernel)

theorem c241 : Nat.Prime 3995462029740270431 :=
  pock 3995462029740270431 11 [2, 5, 11, 3372221, 10771056253] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c238, c240, trivial⟩ (by decide +kernel)

theorem c242 : Nat.Prime 2157395587 :=
  pock 2157395587 3 [2, 3, 31, 2423, 4787] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c243 : Nat.Prime 549534880815181 :=
  pock 549534880815181 6 [2, 2, 3, 5, 13, 41, 73, 1721, 136777] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c244 : Nat.Prime 667525515075008512511 :=
  pock 667525515075008512511 19 [2, 5, 7, 7, 37, 67, 549534880815181] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c243, trivial⟩ (by decide +kernel)

theorem c245 : Nat.Prime 3235388996397767669930232395461819513 :=
  pock 3235388996397767669930232395461819513 5 [2, 2, 2, 3, 3, 3, 3, 3467, 2157395587, 667525515075008512511] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c242, c244, trivial⟩ (by decide +kernel)

theorem c246 : Nat.Prime 2750080646938102519440697536142546586051 :=
  pock 2750080646938102519440697536142546586051 2 [2, 5, 5, 17, 3235388996397767669930232395461819513] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c245, trivial⟩ (by decide +kernel)

theorem c247 : Nat.Prime 198962376391690981640415251545285153602734402721821058212203976095413910573021 :=
  pock 198962376391690981640415251545285153602734402721821058212203976095413910573021 2 [2, 2, 3, 3, 5, 257339, 390913265021, 3995462029740270431, 2750080646938102519440697536142546586051] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c237, c241, c246, trivial⟩ (by decide +kernel)

theorem c248 : Nat.Prime 186751297 :=
  pock 186751297 5 [2, 2, 2, 2, 2, 2, 3, 3, 349, 929] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c249 : Nat.Prime 252881798780671 :=
  pock 252881798780671 7 [2, 3, 5, 45137, 186751297] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c248, trivial⟩ (by decide +kernel)

theorem c250 : Nat.Prime 9008921 :=
  pock 9008921 3 [2, 2, 2, 5, 225223] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c251 : Nat.Prime 136389830910040889 :=
  pock 136389830910040889 3 [2, 2, 2, 21023, 90017, 9008921] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c250, trivial⟩ (by decide +kernel)

theorem c252 : Nat.Prime 139390407190061788559 :=
  pock 139390407190061788559 13 [2, 7, 73, 136389830910040889] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c251, trivial⟩ (by decide +kernel)

theorem c253 : Nat.Prime 1685323 :=
  pock 1685323 2 [2, 3, 3, 93629] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c254 : Nat.Prime 61115423 :=
  pock 61115423 5 [2, 3121, 9791] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c255 : Nat.Prime 1321924127 :=
  pock 1321924127 15 [2, 19, 23, 149, 10151] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c256 : Nat.Prime 5827519 :=
  pock 5827519 6 [2, 3, 3, 3, 311, 347] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c257 : Nat.Prime 5066922875159 :=
  pock 5066922875159 13 [2, 17, 107, 239, 5827519] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c256, trivial⟩ (by decide +kernel)

theorem c258 : Nat.Prime 6876901788225340618099912755158481941297 :=
  pock 6876901788225340618099912755158481941297 3 [2, 2, 2, 2, 7, 89, 1685323, 61115423, 1321924127, 5066922875159] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c253, c254, c255, c257, trivial⟩ (by decide +kernel)

theorem c259 : Nat.Prime 39195588149163123383161804554421175259738677336198748467804183290796540382737503 :=
  pock 39195588149163123383161804554421175259738677336198748467804183290796540382737503 3 [2, 3, 3, 13, 691, 252881798780671, 139390407190061788559, 6876901788225340618099912755158481941297] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c249, c252, c258, trivial⟩ (by decide +kernel)

theorem c260 : Nat.Prime 4813583 :=
  pock 4813583 5 [2, 191, 12601] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c261 : Nat.Prime 45251303 :=
  pock 45251303 5 [2, 113, 200227] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c262 : Nat.Prime 34059819347 :=
  pock 34059819347 2 [2, 7, 7, 37, 43, 218447] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c263 : Nat.Prime 96514351 :=
  pock 96514351 3 [2, 3, 5, 5, 643429] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c264 : Nat.Prime 253544513 :=
  pock 253544513 5 [2, 2, 2, 2, 2, 2, 13, 19, 43, 373] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c265 : Nat.Prime 24631051 :=
  pock 24631051 3 [2, 3, 5, 5, 31, 5297] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c266 : Nat.Prime 248128667 :=
  pock 248128667 2 [2, 83, 1033, 1447] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c267 : Nat.Prime 334255119830369 :=
  pock 334255119830369 3 [2, 2, 2, 2, 2, 11, 43, 89, 248128667] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c266, trivial⟩ (by decide +kernel)

theorem c268 : Nat.Prime 1399619333603998131929231 :=
  pock 1399619333603998131929231 7 [2, 5, 17, 24631051, 334255119830369] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c265, c267, trivial⟩ (by decide +kernel)

theorem c269 : Nat.Prime 3419829671559207678220579900127302187899 :=
  pock 3419829671559207678220579900127302187899 2 [2, 3, 3, 535387, 253544513, 1399619333603998131929231] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c264, c268, trivial⟩ (by decide +kernel)

theorem c270 : Nat.Prime 466708574771447243212674010920865982696976182508287 :=
  pock 466708574771447243212674010920865982696976182508287 7 [2, 7, 101, 96514351, 3419829671559207678220579900127302187899] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c263, c269, trivial⟩ (by decide +kernel)

theorem c271 : Nat.Prime 63584038977645339670259394851066401933826546477575826201714357 :=
  pock 63584038977645339670259394851066401933826546477575826201714357 2 [2, 2, 34059819347, 466708574771447243212674010920865982696976182508287] ⟨sp (by decide +kernel), sp (by decide +kernel), c262, c270, trivial⟩ (by decide +kernel)

theorem c272 : Nat.Prime 7799922041683461553249199106329813876687996789903550945093032474868511536164701583 :=
  pock 7799922041683461553249199106329813876687996789903550945093032474868511536164701583 5 [2, 193, 1459, 4813583, 45251303, 63584038977645339670259394851066401933826546477575826201714357] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c260, c261, c271, trivial⟩ (by decide +kernel)

theorem c273 : Nat.Prime 30526409 :=
  pock 30526409 3 [2, 2, 2, 11, 346891] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c274 : Nat.Prime 1128623 :=
  pock 1128623 5 [2, 11, 29, 29, 61] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c275 : Nat.Prime 12171070433 :=
  pock 12171070433 3 [2, 2, 2, 2, 2, 337, 1128623] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c274, trivial⟩ (by decide +kernel)

theorem c276 : Nat.Prime 973685634641 :=
  pock 973685634641 3 [2, 2, 2, 2, 5, 12171070433] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c275, trivial⟩ (by decide +kernel)

theorem c277 : Nat.Prime 5842113807847 :=
  pock 5842113807847 5 [2, 3, 973685634641] ⟨sp (by decide +kernel), sp (by decide +kernel), c276, trivial⟩ (by decide +kernel)

theorem c278 : Nat.Prime 940662112656676859 :=
  pock 940662112656676859 7 [2, 7, 7, 31, 53, 5842113807847] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c277, trivial⟩ (by decide +kernel)

theorem c279 : Nat.Prime 1881324225313353719 :=
  pock 1881324225313353719 13 [2, 940662112656676859] ⟨sp (by decide +kernel), c278, trivial⟩ (by decide +kernel)

theorem c280 : Nat.Prime 49390487 :=
  pock 49390487 5 [2, 37, 41, 73, 223] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c281 : Nat.Prime 14915506871 :=
  pock 14915506871 11 [2, 5, 11, 47, 241, 11971] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c282 : Nat.Prime 2618813 :=
  pock 2618813 2 [2, 2, 7, 93529] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c283 : Nat.Prime 7542181441 :=
  pock 7542181441 19 [2, 2, 2, 2, 2, 2, 3, 3, 5, 2618813] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c282, trivial⟩ (by decide +kernel)

theorem c284 : Nat.Prime 217576850209969 :=
  pock 217576850209969 7 [2, 2, 2, 2, 3, 601, 7542181441] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c283, trivial⟩ (by decide +kernel)

theorem c285 : Nat.Prime 2148368080831592732874413339 :=
  pock 2148368080831592732874413339 2 [2, 331, 14915506871, 217576850209969] ⟨sp (by decide +kernel), sp (by decide +kernel), c281, c284, trivial⟩ (by decide +kernel)

theorem c286 : Nat.Prime 7427626203726941104362972925675426511 :=
  pock 7427626203726941104362972925675426511 7 [2, 5, 7, 49390487, 2148368080831592732874413339] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c280, c285, trivial⟩ (by decide +kernel)

theorem c287 : Nat.Prime 169492779966913902214365421963845967751634171587 :=
  pock 169492779966913902214365421963845967751634171587 2 [2, 13, 37, 1693, 14011, 7427626203726941104362972925675426511] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c286, trivial⟩ (by decide +kernel)

theorem c288 : Nat.Prime 1645783550795210387735581011435590727981167322669649249414629852197255934130751871517 :=
  pock 1645783550795210387735581011435590727981167322669649249414629852197255934130751871517 2 [2, 2, 3, 101, 599, 232891, 30526409, 1881324225313353719, 169492779966913902214365421963845967751634171587] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c273, c279, c287, trivial⟩ (by decide +kernel)

theorem c289 : Nat.Prime 154107001 :=
  pock 154107001 7 [2, 2, 2, 3, 3, 5, 5, 5, 17123] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c290 : Nat.Prime 401538493 :=
  pock 401538493 5 [2, 2, 3, 3, 3, 719, 5171] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c291 : Nat.Prime 19888291 :=
  pock 19888291 10 [2, 3, 3, 5, 137, 1613] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c292 : Nat.Prime 57958195560649 :=
  pock 57958195560649 7 [2, 2, 2, 3, 257, 32429, 289759] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c293 : Nat.Prime 7020117007 :=
  pock 7020117007 6 [2, 3, 7, 7, 41, 59, 9871] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c294 : Nat.Prime 264022783 :=
  pock 264022783 3 [2, 3, 47, 257, 3643] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c295 : Nat.Prime 12734374870529046650977631 :=
  pock 12734374870529046650977631 11 [2, 5, 173, 6311, 9661, 457267, 264022783] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c294, trivial⟩ (by decide +kernel)

theorem c296 : Nat.Prime 13409520240317157522303669083950562551 :=
  pock 13409520240317157522303669083950562551 3 [2, 3, 5, 5, 7020117007, 12734374870529046650977631] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c293, c295, trivial⟩ (by decide +kernel)

theorem c297 : Nat.Prime 25346159839747946261454342212385265478420399668380803509630200472741 :=
  pock 25346159839747946261454342212385265478420399668380803509630200472741 17 [2, 2, 3, 5, 11, 13, 383, 499, 19888291, 57958195560649, 13409520240317157522303669083950562551] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c291, c292, c296, trivial⟩ (by decide +kernel)

theorem c298 : Nat.Prime 367009731827331916465034565550136732339800312955331782619462457039988073311157667213243 :=
  pock 367009731827331916465034565550136732339800312955331782619462457039988073311157667213243 2 [2, 3, 3, 13, 154107001, 401538493, 25346159839747946261454342212385265478420399668380803509630200472741] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c289, c290, c297, trivial⟩ (by decide +kernel)

theorem c299 : Nat.Prime 30029893 :=
  pock 30029893 2 [2, 2, 3, 197, 12703] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c300 : Nat.Prime 24144033973 :=
  pock 24144033973 5 [2, 2, 3, 67, 30029893] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c299, trivial⟩ (by decide +kernel)

theorem c301 : Nat.Prime 74619019 :=
  pock 74619019 2 [2, 3, 3, 17, 43, 53, 107] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c302 : Nat.Prime 492827779 :=
  pock 492827779 2 [2, 3, 3, 1973, 13877] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c303 : Nat.Prime 8870900023 :=
  pock 8870900023 3 [2, 3, 3, 492827779] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c302, trivial⟩ (by decide +kernel)

theorem c304 : Nat.Prime 2148650285001393320503 :=
  pock 2148650285001393320503 3 [2, 3, 541, 74619019, 8870900023] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c301, c303, trivial⟩ (by decide +kernel)

theorem c305 : Nat.Prime 1259873 :=
  pock 1259873 3 [2, 2, 2, 2, 2, 39371] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c306 : Nat.Prime 1012147 :=
  pock 1012147 11 [2, 3, 17, 9923] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c307 : Nat.Prime 2855497 :=
  pock 2855497 5 [2, 2, 2, 3, 7, 23, 739] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c308 : Nat.Prime 8305478288582200200237527 :=
  pock 8305478288582200200237527 5 [2, 71, 21031, 962257, 1012147, 2855497] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c306, c307, trivial⟩ (by decide +kernel)

theorem c309 : Nat.Prime 62783087087225533877243123124427 :=
  pock 62783087087225533877243123124427 2 [2, 3, 1259873, 8305478288582200200237527] ⟨sp (by decide +kernel), sp (by decide +kernel), c305, c308, trivial⟩ (by decide +kernel)

theorem c310 : Nat.Prime 464845976793817852827108083613257509 :=
  pock 464845976793817852827108083613257509 10 [2, 2, 3, 617, 62783087087225533877243123124427] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c309, trivial⟩ (by decide +kernel)

theorem c311 : Nat.Prime 287651934869698885001834225721433254537120611042853621223777 :=
  pock 287651934869698885001834225721433254537120611042853621223777 5 [2, 2, 2, 2, 2, 3, 3, 2148650285001393320503, 464845976793817852827108083613257509] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c304, c310, trivial⟩ (by decide +kernel)

theorem c312 : Nat.Prime 25895531997599264776981144614976556737196233450182305708502779975431241737121049973 :=
  pock 25895531997599264776981144614976556737196233450182305708502779975431241737121049973 6 [2, 2, 3, 3, 7, 7, 7, 643, 469613, 24144033973, 287651934869698885001834225721433254537120611042853621223777] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c300, c311, trivial⟩ (by decide +kernel)

theorem c313 : Nat.Prime 83311209124804345037562846379881038241134671040860314654617977748077292641632790457335493 :=
  pock 83311209124804345037562846379881038241134671040860314654617977748077292641632790457335493 2 [2, 2, 191, 4211, 25895531997599264776981144614976556737196233450182305708502779975431241737121049973] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c312, trivial⟩ (by decide +kernel)

theorem c314 : Nat.Prime 56349123143 :=
  pock 56349123143 5 [2, 13, 3671, 590377] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c315 : Nat.Prime 123639179 :=
  pock 123639179 2 [2, 13, 1231, 3863] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c316 : Nat.Prime 279642149495041 :=
  pock 279642149495041 13 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 19, 31, 123639179] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c315, trivial⟩ (by decide +kernel)

theorem c317 : Nat.Prime 6933781 :=
  pock 6933781 2 [2, 2, 3, 3, 5, 7, 5503] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c318 : Nat.Prime 7391410547 :=
  pock 7391410547 2 [2, 13, 41, 6933781] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c317, trivial⟩ (by decide +kernel)

theorem c319 : Nat.Prime 437575018914611 :=
  pock 437575018914611 2 [2, 5, 10067, 25411, 171053] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c320 : Nat.Prime 77623118637820325707253209 :=
  pock 77623118637820325707253209 13 [2, 2, 2, 3, 7391410547, 437575018914611] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c318, c319, trivial⟩ (by decide +kernel)

theorem c321 : Nat.Prime 263613756859 :=
  pock 263613756859 2 [2, 3, 463, 883, 107467] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c322 : Nat.Prime 967555446493 :=
  pock 967555446493 7 [2, 2, 3, 19, 26153, 162263] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c323 : Nat.Prime 3870221785973 :=
  pock 3870221785973 2 [2, 2, 967555446493] ⟨sp (by decide +kernel), sp (by decide +kernel), c322, trivial⟩ (by decide +kernel)

theorem c324 : Nat.Prime 23221330715839 :=
  pock 23221330715839 3 [2, 3, 3870221785973] ⟨sp (by decide +kernel), sp (by decide +kernel), c323, trivial⟩ (by decide +kernel)

theorem c325 : Nat.Prime 318316035921915749441864453 :=
  pock 318316035921915749441864453 2 [2, 2, 13, 263613756859, 23221330715839] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c321, c324, trivial⟩ (by decide +kernel)

theorem c326 : Nat.Prime 533707915842003601275841948805623323730050490719692453104758366924462616883 :=
  pock 533707915842003601275841948805623323730050490719692453104758366924462616883 2 [2, 7, 11, 83, 6043, 279642149495041, 77623118637820325707253209, 318316035921915749441864453] ⟨sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), sp (by decide +kernel), c316, c320, c325, trivial⟩ (by decide +kernel)

theorem c327 : Nat.Prime 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729741683 :=
  pock 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729741683 2 [2, 317189, 56349123143, 533707915842003601275841948805623323730050490719692453104758366924462616883] ⟨sp (by decide +kernel), sp (by decide +kernel), c314, c326, trivial⟩ (by decide +kernel)

end MarcellusA097587

open MarcellusA097587 in
theorem OMA.solution : OMA.R_oeis_a097587_R1.H1 := by
  intro n h1 h50
  interval_cases n
  · exact case_lemma 0 3 5 (by norm_num) (by decide +kernel) (sp (by decide +kernel))
  · exact case_lemma 1 5 11 (by norm_num) (by decide +kernel) (sp (by decide +kernel))
  · exact case_lemma 2 7 37 (by norm_num) (by decide +kernel) (sp (by decide +kernel))
  · exact case_lemma 3 13 223 (by norm_num) (by decide +kernel) (sp (by decide +kernel))
  · exact case_lemma 4 23 2333 (by norm_num) (by decide +kernel) (sp (by decide +kernel))
  · exact case_lemma 5 17 30047 (by norm_num) (by decide +kernel) (sp (by decide +kernel))
  · exact case_lemma 6 19 510529 (by norm_num) (by decide +kernel) (sp (by decide +kernel))
  · exact case_lemma 7 23 9699713 (by norm_num) (by decide +kernel) (c0)
  · exact case_lemma 8 37 223092907 (by norm_num) (by decide +kernel) (c1)
  · exact case_lemma 9 61 6469693291 (by norm_num) (by decide +kernel) (c2)
  · exact case_lemma 10 67 200560490197 (by norm_num) (by decide +kernel) (c4)
  · exact case_lemma 11 61 7420738134871 (by norm_num) (by decide +kernel) (c7)
  · exact case_lemma 12 71 304250263527281 (by norm_num) (by decide +kernel) (c10)
  · exact case_lemma 13 47 13082761331670077 (by norm_num) (by decide +kernel) (c11)
  · exact case_lemma 14 107 614889782588491517 (by norm_num) (by decide +kernel) (c15)
  · exact case_lemma 15 59 32589158477190044789 (by norm_num) (by decide +kernel) (c17)
  · exact case_lemma 16 61 1922760350154212639131 (by norm_num) (by decide +kernel) (c20)
  · exact case_lemma 17 109 117288381359406970983379 (by norm_num) (by decide +kernel) (c24)
  · exact case_lemma 18 89 7858321551080267055879179 (by norm_num) (by decide +kernel) (c28)
  · exact case_lemma 19 103 557940830126698960967415493 (by norm_num) (by decide +kernel) (c33)
  · exact case_lemma 20 79 40729680599249024150621323549 (by norm_num) (by decide +kernel) (c39)
  · exact case_lemma 21 151 3217644767340672907899084554281 (by norm_num) (by decide +kernel) (c46)
  · exact case_lemma 22 197 267064515689275851355624017992987 (by norm_num) (by decide +kernel) (c52)
  · exact case_lemma 23 101 23768741896345550770650537601358411 (by norm_num) (by decide +kernel) (c56)
  · exact case_lemma 24 103 2305567963945518424753102147331756173 (by norm_num) (by decide +kernel) (c62)
  · exact case_lemma 25 233 232862364358497360900063316880507363303 (by norm_num) (by decide +kernel) (c68)
  · exact case_lemma 26 223 23984823528925228172706521638692258396433 (by norm_num) (by decide +kernel) (c73)
  · exact case_lemma 27 127 2566376117594999414479597815340071648394597 (by norm_num) (by decide +kernel) (c81)
  · exact case_lemma 28 223 279734996817854936178276161872067809674997453 (by norm_num) (by decide +kernel) (c87)
  · exact case_lemma 29 191 31610054640417607788145206291543662493274687181 (by norm_num) (by decide +kernel) (c95)
  · exact case_lemma 30 163 4014476939333036189094441199026045136645885247893 (by norm_num) (by decide +kernel) (c100)
  · exact case_lemma 31 229 525896479052627740771371797072411912900610967452859 (by norm_num) (by decide +kernel) (c112)
  · exact case_lemma 32 643 72047817630210000485677936198920432067383702541010953 (by norm_num) (by decide +kernel) (c121)
  · exact case_lemma 33 239 10014646650599190067509233131649940057366334653200433329 (by norm_num) (by decide +kernel) (c131)
  · exact case_lemma 34 157 1492182350939279320058875736615841068547583863326864530567 (by norm_num) (by decide +kernel) (c144)
  · exact case_lemma 35 167 225319534991831177328890236228992001350685163362356544092077 (by norm_num) (by decide +kernel) (c154)
  · exact case_lemma 36 439 35375166993717494840635767087951744212057570647889977422430309 (by norm_num) (by decide +kernel) (c164)
  · exact case_lemma 37 239 5766152219975951659023630035336134306565384015606066319856069049 (by norm_num) (by decide +kernel) (c173)
  · exact case_lemma 38 199 962947420735983927056946215901134429196419130606213075415963491469 (by norm_num) (by decide +kernel) (c183)
  · exact case_lemma 39 191 166589903787325219380851695350896256250980509594874862046961683989901 (by norm_num) (by decide +kernel) (c196)
  · exact case_lemma 40 199 29819592777931214269172453467810429868925511217482600306406141434158289 (by norm_num) (by decide +kernel) (c210)
  · exact case_lemma 41 383 5397346292805549782720214077673687806275517530364350655459511599582614673 (by norm_num) (by decide +kernel) (c223)
  · exact case_lemma 42 233 1030893141925860008499560888835674370998623848299590975192766715520279329623 (by norm_num) (by decide +kernel) (c235)
  · exact case_lemma 43 751 198962376391690981640415251545285153602734402721821058212203976095413910573021 (by norm_num) (by decide +kernel) (c247)
  · exact case_lemma 44 313 39195588149163123383161804554421175259738677336198748467804183290796540382737503 (by norm_num) (by decide +kernel) (c259)
  · exact case_lemma 45 773 7799922041683461553249199106329813876687996789903550945093032474868511536164701583 (by norm_num) (by decide +kernel) (c272)
  · exact case_lemma 46 607 1645783550795210387735581011435590727981167322669649249414629852197255934130751871517 (by norm_num) (by decide +kernel) (c288)
  · exact case_lemma 47 313 367009731827331916465034565550136732339800312955331782619462457039988073311157667213243 (by norm_num) (by decide +kernel) (c298)
  · exact case_lemma 48 383 83311209124804345037562846379881038241134671040860314654617977748077292641632790457335493 (by norm_num) (by decide +kernel) (c313)
  · exact case_lemma 49 1493 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729741683 (by norm_num) (by decide +kernel) (c327)
