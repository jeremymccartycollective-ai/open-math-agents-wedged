import OMAReductions.R_oeis_a088104_R1

-- Step oeis-a088104.R1.H1: for 1 ≤ n ≤ 100 there is t < 10^(n-len(pr n)) with pr n * 10^(n-len) + t prime.
-- Each witness prime is certified by a recursive Pocklington certificate checked by the kernel.

namespace MarcellusA088104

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

/-! ## The first 100 primes and `Nat.nth Nat.Prime` -/

def K : ℕ := 100

def Pl : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

theorem checkP : Pl.all (isPB 24) = true := by decide +kernel

theorem checkGap : (List.range (K - 1)).all (fun i =>
    decide (Pl.getD i 0 < Pl.getD (i + 1) 0) &&
    (List.range (Pl.getD (i + 1) 0 - Pl.getD i 0 - 1)).all
      (fun j => !isPB 24 (Pl.getD i 0 + 1 + j))) = true := by decide +kernel

theorem Pl_prime {i : ℕ} (hi : i < K) : (Pl.getD i 0).Prime := by
  have h := checkP
  rw [List.all_eq_true] at h
  have hlen : i < Pl.length := by
    have : Pl.length = K := by decide +kernel
    omega
  have hmem : Pl.getD i 0 ∈ Pl := by
    rw [List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem hlen
  exact isPB_prime (h _ hmem)

theorem Pl_lt {i : ℕ} (hi : i < K) : Pl.getD i 0 < 576 := by
  have hlen : i < Pl.length := by
    have : Pl.length = K := by decide +kernel
    omega
  have hmem : Pl.getD i 0 ∈ Pl := by
    rw [List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem hlen
  have : ∀ x ∈ Pl, x < 576 := by decide +kernel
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
  have hk256 : k < 24 * 24 := by have := Pl_lt hi; omega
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

open OMA.S_oeis_a088104 in
theorem case_lemma (n p L t N : ℕ) (hi : n - 1 < 100) (hp0 : Pl.getD (n - 1) 0 = p)
    (hL : (Nat.digits 10 p).length = L)
    (h : (decide (t < 10 ^ (n - L)) && (p * 10 ^ (n - L) + t == N)) = true) (hp : N.Prime) :
    ∃ t' : ℕ, t' < 10 ^ (n - (Nat.digits 10 (pr n)).length) ∧
      (pr n * 10 ^ (n - (Nat.digits 10 (pr n)).length) + t').Prime := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have e : pr n = p := by
    have : pr n = Nat.nth Nat.Prime (n - 1) := rfl
    rw [this, nth_eq (n - 1) hi, hp0]
  rw [e, hL]
  exact ⟨t, h1, by rw [h2]; exact hp⟩

theorem c0 : Nat.Prime 1763579 :=
  pock 1763579 2 [2, 839] ⟨sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c1 : Nat.Prime 19906517 :=
  pock 19906517 2 [2, 9739] ⟨sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c2 : Nat.Prime 230502653 :=
  pock 230502653 2 [2, 9739] ⟨sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c3 : Nat.Prime 2959698083 :=
  pock 2959698083 2 [2, 86627] ⟨sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c4 : Nat.Prime 31232480927 :=
  pock 31232480927 5 [2, 661621] ⟨sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c5 : Nat.Prime 372090357433 :=
  pock 372090357433 5 [2, 661621] ⟨sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c6 : Nat.Prime 3811589 :=
  pock 3811589 2 [2, 86627] ⟨sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c7 : Nat.Prime 4137129193313 :=
  pock 4137129193313 3 [2, 3811589] ⟨sp (by decide +kernel), c6, trivial⟩ (by decide +kernel)

theorem c8 : Nat.Prime 43041545479277 :=
  pock 43041545479277 2 [2, 3811589] ⟨sp (by decide +kernel), c6, trivial⟩ (by decide +kernel)

theorem c9 : Nat.Prime 63584219 :=
  pock 63584219 2 [2, 86627] ⟨sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c10 : Nat.Prime 477833116753117 :=
  pock 477833116753117 2 [2, 63584219] ⟨sp (by decide +kernel), c9, trivial⟩ (by decide +kernel)

theorem c11 : Nat.Prime 5377219353964303 :=
  pock 5377219353964303 3 [2, 63584219] ⟨sp (by decide +kernel), c9, trivial⟩ (by decide +kernel)

theorem c12 : Nat.Prime 991108259 :=
  pock 991108259 2 [2, 661621] ⟨sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c13 : Nat.Prime 59526963054881591 :=
  pock 59526963054881591 11 [2, 991108259] ⟨sp (by decide +kernel), c12, trivial⟩ (by decide +kernel)

theorem c14 : Nat.Prime 611424994485210119 :=
  pock 611424994485210119 7 [2, 991108259] ⟨sp (by decide +kernel), c12, trivial⟩ (by decide +kernel)

theorem c15 : Nat.Prime 4315092163 :=
  pock 4315092163 2 [2, 661621] ⟨sp (by decide +kernel), sp (by decide +kernel), trivial⟩ (by decide +kernel)

theorem c16 : Nat.Prime 6730340968230116729 :=
  pock 6730340968230116729 3 [2, 4315092163] ⟨sp (by decide +kernel), c15, trivial⟩ (by decide +kernel)

theorem c17 : Nat.Prime 71635109556263513531 :=
  pock 71635109556263513531 2 [2, 4315092163] ⟨sp (by decide +kernel), c15, trivial⟩ (by decide +kernel)

theorem c18 : Nat.Prime 49863207299 :=
  pock 49863207299 2 [2, 3811589] ⟨sp (by decide +kernel), c6, trivial⟩ (by decide +kernel)

theorem c19 : Nat.Prime 731383221128028563837 :=
  pock 731383221128028563837 2 [2, 49863207299] ⟨sp (by decide +kernel), c18, trivial⟩ (by decide +kernel)

theorem c20 : Nat.Prime 7961394062854673460431 :=
  pock 7961394062854673460431 11 [2, 49863207299] ⟨sp (by decide +kernel), c18, trivial⟩ (by decide +kernel)

theorem c21 : Nat.Prime 793488974843 :=
  pock 793488974843 2 [2, 3811589] ⟨sp (by decide +kernel), c6, trivial⟩ (by decide +kernel)

theorem c22 : Nat.Prime 83519546572381791844733 :=
  pock 83519546572381791844733 2 [2, 793488974843] ⟨sp (by decide +kernel), c21, trivial⟩ (by decide +kernel)

theorem c23 : Nat.Prime 893446763959899467801663 :=
  pock 893446763959899467801663 5 [2, 793488974843] ⟨sp (by decide +kernel), c21, trivial⟩ (by decide +kernel)

theorem c24 : Nat.Prime 3366148553861 :=
  pock 3366148553861 2 [2, 63584219] ⟨sp (by decide +kernel), c9, trivial⟩ (by decide +kernel)

theorem c25 : Nat.Prime 9704566944635759994018479 :=
  pock 9704566944635759994018479 11 [2, 3366148553861] ⟨sp (by decide +kernel), c24, trivial⟩ (by decide +kernel)

theorem c26 : Nat.Prime 10139525858935288463197619 :=
  pock 10139525858935288463197619 2 [2, 3366148553861] ⟨sp (by decide +kernel), c24, trivial⟩ (by decide +kernel)

theorem c27 : Nat.Prime 46859661876431 :=
  pock 46859661876431 17 [2, 63584219] ⟨sp (by decide +kernel), c9, trivial⟩ (by decide +kernel)

theorem c28 : Nat.Prime 103341434729524225869736813 :=
  pock 103341434729524225869736813 2 [2, 46859661876431] ⟨sp (by decide +kernel), c27, trivial⟩ (by decide +kernel)

theorem c29 : Nat.Prime 1078733852608845317907900121 :=
  pock 1078733852608845317907900121 7 [2, 46859661876431] ⟨sp (by decide +kernel), c27, trivial⟩ (by decide +kernel)

theorem c30 : Nat.Prime 161994662717033 :=
  pock 161994662717033 3 [2, 991108259] ⟨sp (by decide +kernel), c12, trivial⟩ (by decide +kernel)

theorem c31 : Nat.Prime 10934790905403789661699599713 :=
  pock 10934790905403789661699599713 3 [2, 161994662717033] ⟨sp (by decide +kernel), c30, trivial⟩ (by decide +kernel)

theorem c32 : Nat.Prime 5984454387431297 :=
  pock 5984454387431297 3 [2, 991108259] ⟨sp (by decide +kernel), c12, trivial⟩ (by decide +kernel)

theorem c33 : Nat.Prime 113174195145102230376051281057 :=
  pock 113174195145102230376051281057 3 [2, 5984454387431297] ⟨sp (by decide +kernel), c32, trivial⟩ (by decide +kernel)

theorem c34 : Nat.Prime 1272540741354907444358295210131 :=
  pock 1272540741354907444358295210131 2 [2, 5984454387431297] ⟨sp (by decide +kernel), c32, trivial⟩ (by decide +kernel)

theorem c35 : Nat.Prime 13190908102819684442924061218089 :=
  pock 13190908102819684442924061218089 13 [2, 5984454387431297] ⟨sp (by decide +kernel), c32, trivial⟩ (by decide +kernel)

theorem c36 : Nat.Prime 137410663439913334685053269417049 :=
  pock 137410663439913334685053269417049 7 [2, 5984454387431297] ⟨sp (by decide +kernel), c32, trivial⟩ (by decide +kernel)

theorem c37 : Nat.Prime 52598729619045241 :=
  pock 52598729619045241 13 [2, 4315092163] ⟨sp (by decide +kernel), c15, trivial⟩ (by decide +kernel)

theorem c38 : Nat.Prime 1395563038476844574299594982989459 :=
  pock 1395563038476844574299594982989459 2 [2, 52598729619045241] ⟨sp (by decide +kernel), c37, trivial⟩ (by decide +kernel)

theorem c39 : Nat.Prime 728723064160257577 :=
  pock 728723064160257577 5 [2, 4315092163] ⟨sp (by decide +kernel), c15, trivial⟩ (by decide +kernel)

theorem c40 : Nat.Prime 14992614252163257352048494627991741 :=
  pock 14992614252163257352048494627991741 2 [2, 728723064160257577] ⟨sp (by decide +kernel), c39, trivial⟩ (by decide +kernel)

theorem c41 : Nat.Prime 151436505692086177362165661024162607 :=
  pock 151436505692086177362165661024162607 5 [2, 728723064160257577] ⟨sp (by decide +kernel), c39, trivial⟩ (by decide +kernel)

theorem c42 : Nat.Prime 1571446517300813819820238131527113003 :=
  pock 1571446517300813819820238131527113003 2 [2, 728723064160257577] ⟨sp (by decide +kernel), c39, trivial⟩ (by decide +kernel)

theorem c43 : Nat.Prime 2162613673340418071 :=
  pock 2162613673340418071 7 [2, 49863207299] ⟨sp (by decide +kernel), c18, trivial⟩ (by decide +kernel)

theorem c44 : Nat.Prime 16327052971018133191967005636078898083 :=
  pock 16327052971018133191967005636078898083 2 [2, 2162613673340418071] ⟨sp (by decide +kernel), c43, trivial⟩ (by decide +kernel)

theorem c45 : Nat.Prime 49854933895918535323 :=
  pock 49854933895918535323 2 [2, 49863207299] ⟨sp (by decide +kernel), c18, trivial⟩ (by decide +kernel)

theorem c46 : Nat.Prime 167437545795782469425401725635654175163 :=
  pock 167437545795782469425401725635654175163 2 [2, 49854933895918535323] ⟨sp (by decide +kernel), c45, trivial⟩ (by decide +kernel)

theorem c47 : Nat.Prime 1732156182002418106756964190392606904797 :=
  pock 1732156182002418106756964190392606904797 2 [2, 49854933895918535323] ⟨sp (by decide +kernel), c45, trivial⟩ (by decide +kernel)

theorem c48 : Nat.Prime 166711474998276010529 :=
  pock 166711474998276010529 3 [2, 793488974843] ⟨sp (by decide +kernel), c21, trivial⟩ (by decide +kernel)

theorem c49 : Nat.Prime 17993185177803301408601451429786401491003 :=
  pock 17993185177803301408601451429786401491003 2 [2, 166711474998276010529] ⟨sp (by decide +kernel), c48, trivial⟩ (by decide +kernel)

theorem c50 : Nat.Prime 1084081940251092026459 :=
  pock 1084081940251092026459 2 [2, 793488974843] ⟨sp (by decide +kernel), c21, trivial⟩ (by decide +kernel)

theorem c51 : Nat.Prime 181948594271337779365508126917229398969549 :=
  pock 181948594271337779365508126917229398969549 2 [2, 1084081940251092026459] ⟨sp (by decide +kernel), c50, trivial⟩ (by decide +kernel)

theorem c52 : Nat.Prime 1916212006318079960713291623837252915257657 :=
  pock 1916212006318079960713291623837252915257657 3 [2, 1084081940251092026459] ⟨sp (by decide +kernel), c50, trivial⟩ (by decide +kernel)

theorem c53 : Nat.Prime 64409876011876024867217 :=
  pock 64409876011876024867217 3 [2, 3366148553861] ⟨sp (by decide +kernel), c24, trivial⟩ (by decide +kernel)

theorem c54 : Nat.Prime 19367915395735053323564418432780272168486279 :=
  pock 19367915395735053323564418432780272168486279 7 [2, 64409876011876024867217] ⟨sp (by decide +kernel), c53, trivial⟩ (by decide +kernel)

theorem c55 : Nat.Prime 197408054383982711401450777309611265814611139 :=
  pock 197408054383982711401450777309611265814611139 2 [2, 64409876011876024867217] ⟨sp (by decide +kernel), c53, trivial⟩ (by decide +kernel)

theorem c56 : Nat.Prime 1991333324936535270827243895248056565136600089 :=
  pock 1991333324936535270827243895248056565136600089 3 [2, 64409876011876024867217] ⟨sp (by decide +kernel), c53, trivial⟩ (by decide +kernel)

theorem c57 : Nat.Prime 794565528447500193154483 :=
  pock 794565528447500193154483 2 [2, 3366148553861] ⟨sp (by decide +kernel), c24, trivial⟩ (by decide +kernel)

theorem c58 : Nat.Prime 21165932674368260108565930216266825768218921189 :=
  pock 21165932674368260108565930216266825768218921189 2 [2, 794565528447500193154483] ⟨sp (by decide +kernel), c57, trivial⟩ (by decide +kernel)

theorem c59 : Nat.Prime 223478442860346727477232732031563590791888915959 :=
  pock 223478442860346727477232732031563590791888915959 11 [2, 794565528447500193154483] ⟨sp (by decide +kernel), c57, trivial⟩ (by decide +kernel)

theorem c60 : Nat.Prime 2271637986470537813745274297833693490779018681733 :=
  pock 2271637986470537813745274297833693490779018681733 2 [2, 794565528447500193154483] ⟨sp (by decide +kernel), c57, trivial⟩ (by decide +kernel)

theorem c61 : Nat.Prime 4581039504443936595991987 :=
  pock 4581039504443936595991987 2 [2, 46859661876431] ⟨sp (by decide +kernel), c27, trivial⟩ (by decide +kernel)

theorem c62 : Nat.Prime 22919167902327985560204805529843102481151645256563 :=
  pock 22919167902327985560204805529843102481151645256563 2 [2, 4581039504443936595991987] ⟨sp (by decide +kernel), c61, trivial⟩ (by decide +kernel)

theorem c63 : Nat.Prime 14010890883470794118590199 :=
  pock 14010890883470794118590199 7 [2, 46859661876431] ⟨sp (by decide +kernel), c27, trivial⟩ (by decide +kernel)

theorem c64 : Nat.Prime 233661816888004172970712894377583799146961226609919 :=
  pock 233661816888004172970712894377583799146961226609919 3 [2, 14010890883470794118590199] ⟨sp (by decide +kernel), c63, trivial⟩ (by decide +kernel)

theorem c65 : Nat.Prime 395103610936552380195759367 :=
  pock 395103610936552380195759367 3 [2, 161994662717033] ⟨sp (by decide +kernel), c30, trivial⟩ (by decide +kernel)

theorem c66 : Nat.Prime 2395169530807384353010174988759373586329688250643613 :=
  pock 2395169530807384353010174988759373586329688250643613 2 [2, 395103610936552380195759367] ⟨sp (by decide +kernel), c65, trivial⟩ (by decide +kernel)

theorem c67 : Nat.Prime 24146972746749272358837163422300720258048402402354733 :=
  pock 24146972746749272358837163422300720258048402402354733 2 [2, 395103610936552380195759367] ⟨sp (by decide +kernel), c65, trivial⟩ (by decide +kernel)

theorem c68 : Nat.Prime 251301450210361512879756679810264891122539363429126887 :=
  pock 251301450210361512879756679810264891122539363429126887 3 [2, 395103610936552380195759367] ⟨sp (by decide +kernel), c65, trivial⟩ (by decide +kernel)

theorem c69 : Nat.Prime 1764641872422199963170789697 :=
  pock 1764641872422199963170789697 5 [2, 161994662717033] ⟨sp (by decide +kernel), c30, trivial⟩ (by decide +kernel)

theorem c70 : Nat.Prime 2573813704757154806728205387633444085460821567390199139 :=
  pock 2573813704757154806728205387633444085460821567390199139 2 [2, 1764641872422199963170789697] ⟨sp (by decide +kernel), c69, trivial⟩ (by decide +kernel)

theorem c71 : Nat.Prime 15858752643616763947263305807 :=
  pock 15858752643616763947263305807 5 [2, 5984454387431297] ⟨sp (by decide +kernel), c32, trivial⟩ (by decide +kernel)

theorem c72 : Nat.Prime 26395236966150744675616557994988366334922896697718333779 :=
  pock 26395236966150744675616557994988366334922896697718333779 2 [2, 15858752643616763947263305807] ⟨sp (by decide +kernel), c71, trivial⟩ (by decide +kernel)

theorem c73 : Nat.Prime 269516421739266310031968476931594268053713155304781173863 :=
  pock 269516421739266310031968476931594268053713155304781173863 5 [2, 15858752643616763947263305807] ⟨sp (by decide +kernel), c71, trivial⟩ (by decide +kernel)

theorem c74 : Nat.Prime 262807225447799958682769058889 :=
  pock 262807225447799958682769058889 7 [2, 5984454387431297] ⟨sp (by decide +kernel), c32, trivial⟩ (by decide +kernel)

theorem c75 : Nat.Prime 2718405291186430960513970466163287822478936814009299357307 :=
  pock 2718405291186430960513970466163287822478936814009299357307 2 [2, 262807225447799958682769058889] ⟨sp (by decide +kernel), c74, trivial⟩ (by decide +kernel)

theorem c76 : Nat.Prime 27799266947885943824174144106926989310641364183335852677943 :=
  pock 27799266947885943824174144106926989310641364183335852677943 3 [2, 262807225447799958682769058889] ⟨sp (by decide +kernel), c74, trivial⟩ (by decide +kernel)

theorem c77 : Nat.Prime 6850803282206903152886070260717 :=
  pock 6850803282206903152886070260717 2 [2, 52598729619045241] ⟨sp (by decide +kernel), c37, trivial⟩ (by decide +kernel)

theorem c78 : Nat.Prime 281307936782609682006624699000505681881124270159117803872873 :=
  pock 281307936782609682006624699000505681881124270159117803872873 3 [2, 6850803282206903152886070260717] ⟨sp (by decide +kernel), c77, trivial⟩ (by decide +kernel)

theorem c79 : Nat.Prime 2830592808710261779715859694125484976360853538081645772238527 :=
  pock 2830592808710261779715859694125484976360853538081645772238527 5 [2, 6850803282206903152886070260717] ⟨sp (by decide +kernel), c77, trivial⟩ (by decide +kernel)

theorem c80 : Nat.Prime 29379291202703154035027892871543582492237524924188379983836913 :=
  pock 29379291202703154035027892871543582492237524924188379983836913 3 [2, 6850803282206903152886070260717] ⟨sp (by decide +kernel), c77, trivial⟩ (by decide +kernel)

theorem c81 : Nat.Prime 37128096467778808496823854670847 :=
  pock 37128096467778808496823854670847 3 [2, 52598729619045241] ⟨sp (by decide +kernel), c37, trivial⟩ (by decide +kernel)

theorem c82 : Nat.Prime 307714363077000122839531839776196466136634781220687768684130527 :=
  pock 307714363077000122839531839776196466136634781220687768684130527 5 [2, 37128096467778808496823854670847] ⟨sp (by decide +kernel), c81, trivial⟩ (by decide +kernel)

theorem c83 : Nat.Prime 3116357896527205536072049036142331371258974229077409195834313349 :=
  pock 3116357896527205536072049036142331371258974229077409195834313349 2 [2, 37128096467778808496823854670847] ⟨sp (by decide +kernel), c81, trivial⟩ (by decide +kernel)

theorem c84 : Nat.Prime 693299072496528501359217436530727 :=
  pock 693299072496528501359217436530727 3 [2, 728723064160257577] ⟨sp (by decide +kernel), c39, trivial⟩ (by decide +kernel)

theorem c85 : Nat.Prime 31372723383540927428066188960489672054524511753126961350353934733 :=
  pock 31372723383540927428066188960489672054524511753126961350353934733 2 [2, 693299072496528501359217436530727] ⟨sp (by decide +kernel), c84, trivial⟩ (by decide +kernel)

theorem c86 : Nat.Prime 317998150199345790346085634521513051173366012249756528705514065987 :=
  pock 317998150199345790346085634521513051173366012249756528705514065987 2 [2, 693299072496528501359217436530727] ⟨sp (by decide +kernel), c84, trivial⟩ (by decide +kernel)

theorem c87 : Nat.Prime 7932303415577752193749219274091181 :=
  pock 7932303415577752193749219274091181 2 [2, 728723064160257577] ⟨sp (by decide +kernel), c39, trivial⟩ (by decide +kernel)

theorem c88 : Nat.Prime 3313436329141561772889442845085034537444004443803527930992426655839 :=
  pock 3313436329141561772889442845085034537444004443803527930992426655839 7 [2, 7932303415577752193749219274091181] ⟨sp (by decide +kernel), c87, trivial⟩ (by decide +kernel)

theorem c89 : Nat.Prime 33706853240269253630902931658253486555365239919701189378323966607359 :=
  pock 33706853240269253630902931658253486555365239919701189378323966607359 3 [2, 7932303415577752193749219274091181] ⟨sp (by decide +kernel), c87, trivial⟩ (by decide +kernel)

theorem c90 : Nat.Prime 65840994380125198065635152817600971 :=
  pock 65840994380125198065635152817600971 2 [2, 2162613673340418071] ⟨sp (by decide +kernel), c43, trivial⟩ (by decide +kernel)

theorem c91 : Nat.Prime 347258149087748854970782197979939659258396790751004405759984211956707 :=
  pock 347258149087748854970782197979939659258396790751004405759984211956707 2 [2, 65840994380125198065635152817600971] ⟨sp (by decide +kernel), c90, trivial⟩ (by decide +kernel)

theorem c92 : Nat.Prime 3499105687959770532221387576494737924987987913212766949755841892461441 :=
  pock 3499105687959770532221387576494737924987987913212766949755841892461441 3 [2, 65840994380125198065635152817600971] ⟨sp (by decide +kernel), c90, trivial⟩ (by decide +kernel)

theorem c93 : Nat.Prime 847716522441790375316771520708060491 :=
  pock 847716522441790375316771520708060491 2 [2, 2162613673340418071] ⟨sp (by decide +kernel), c43, trivial⟩ (by decide +kernel)

theorem c94 : Nat.Prime 35338644489262190539858832939476187184181125017637189553833702589855153 :=
  pock 35338644489262190539858832939476187184181125017637189553833702589855153 5 [2, 847716522441790375316771520708060491] ⟨sp (by decide +kernel), c93, trivial⟩ (by decide +kernel)

theorem c95 : Nat.Prime 359247047101087142128241512732145274197355237706803854796681822920018561 :=
  pock 359247047101087142128241512732145274197355237706803854796681822920018561 3 [2, 847716522441790375316771520708060491] ⟨sp (by decide +kernel), c93, trivial⟩ (by decide +kernel)

theorem c96 : Nat.Prime 5490511953854925229711262719695805343 :=
  pock 5490511953854925229711262719695805343 5 [2, 49854933895918535323] ⟨sp (by decide +kernel), c45, trivial⟩ (by decide +kernel)

theorem c97 : Nat.Prime 3675586290550740050251103535598727608492705662259540071019334594884261841 :=
  pock 3675586290550740050251103535598727608492705662259540071019334594884261841 3 [2, 5490511953854925229711262719695805343] ⟨sp (by decide +kernel), c96, trivial⟩ (by decide +kernel)

theorem c98 : Nat.Prime 37321365309813888437000049936082489309659783786926515151234451758906084401 :=
  pock 37321365309813888437000049936082489309659783786926515151234451758906084401 11 [2, 5490511953854925229711262719695805343] ⟨sp (by decide +kernel), c96, trivial⟩ (by decide +kernel)

theorem c99 : Nat.Prime 94514778750003054774214707589238967601 :=
  pock 94514778750003054774214707589238967601 11 [2, 49854933895918535323] ⟨sp (by decide +kernel), c45, trivial⟩ (by decide +kernel)

theorem c100 : Nat.Prime 379933103622840815389464287384111696900563544565436284489836208963446216833 :=
  pock 379933103622840815389464287384111696900563544565436284489836208963446216833 5 [2, 94514778750003054774214707589238967601] ⟨sp (by decide +kernel), c99, trivial⟩ (by decide +kernel)

theorem c101 : Nat.Prime 3838122635147723017594253926226819085742967019900724396380255803036503611497 :=
  pock 3838122635147723017594253926226819085742967019900724396380255803036503611497 3 [2, 94514778750003054774214707589238967601] ⟨sp (by decide +kernel), c99, trivial⟩ (by decide +kernel)

theorem c102 : Nat.Prime 620985773623420521864483932657101792543 :=
  pock 620985773623420521864483932657101792543 3 [2, 166711474998276010529] ⟨sp (by decide +kernel), c48, trivial⟩ (by decide +kernel)

theorem c103 : Nat.Prime 38932605111618020728085586525756282060352444731245814985239782804983759021751 :=
  pock 38932605111618020728085586525756282060352444731245814985239782804983759021751 7 [2, 620985773623420521864483932657101792543] ⟨sp (by decide +kernel), c102, trivial⟩ (by decide +kernel)

theorem c104 : Nat.Prime 397685086672245444594086610870839450380634025097304951081294542453029143410213 :=
  pock 397685086672245444594086610870839450380634025097304951081294542453029143410213 2 [2, 620985773623420521864483932657101792543] ⟨sp (by decide +kernel), c102, trivial⟩ (by decide +kernel)

theorem c105 : Nat.Prime 3225453843757296752501825841537961934981 :=
  pock 3225453843757296752501825841537961934981 2 [2, 166711474998276010529] ⟨sp (by decide +kernel), c48, trivial⟩ (by decide +kernel)

theorem c106 : Nat.Prime 4012879829206137997480778052058855347329049653214526294981501663316153872893547 :=
  pock 4012879829206137997480778052058855347329049653214526294981501663316153872893547 2 [2, 3225453843757296752501825841537961934981] ⟨sp (by decide +kernel), c105, trivial⟩ (by decide +kernel)

theorem c107 : Nat.Prime 40978135217999454997816541753803798362834233068331040410619532572581173877371211 :=
  pock 40978135217999454997816541753803798362834233068331040410619532572581173877371211 2 [2, 3225453843757296752501825841537961934981] ⟨sp (by decide +kernel), c105, trivial⟩ (by decide +kernel)

theorem c108 : Nat.Prime 76120937737283014584298836316895214013513 :=
  pock 76120937737283014584298836316895214013513 5 [2, 1084081940251092026459] ⟨sp (by decide +kernel), c50, trivial⟩ (by decide +kernel)

theorem c109 : Nat.Prime 419507941365204635853587055526623655821863780271678939387287812609000682536646587 :=
  pock 419507941365204635853587055526623655821863780271678939387287812609000682536646587 2 [2, 76120937737283014584298836316895214013513] ⟨sp (by decide +kernel), c108, trivial⟩ (by decide +kernel)

theorem c110 : Nat.Prime 4215328895667240407295479966001345279057020271124612897352535334979116820453206597 :=
  pock 4215328895667240407295479966001345279057020271124612897352535334979116820453206597 2 [2, 76120937737283014584298836316895214013513] ⟨sp (by decide +kernel), c108, trivial⟩ (by decide +kernel)

theorem c111 : Nat.Prime 279164931187921032549825801394498160572811 :=
  pock 279164931187921032549825801394498160572811 2 [2, 1084081940251092026459] ⟨sp (by decide +kernel), c50, trivial⟩ (by decide +kernel)

theorem c112 : Nat.Prime 43186071779131801908823639134910039852994734461531539420172949682563288167629316979 :=
  pock 43186071779131801908823639134910039852994734461531539420172949682563288167629316979 2 [2, 279164931187921032549825801394498160572811] ⟨sp (by decide +kernel), c111, trivial⟩ (by decide +kernel)

theorem c113 : Nat.Prime 2740820541632993299177997235791697506232061 :=
  pock 2740820541632993299177997235791697506232061 2 [2, 64409876011876024867217] ⟨sp (by decide +kernel), c53, trivial⟩ (by decide +kernel)

theorem c114 : Nat.Prime 433034165654199686414006391237322589109027270609318575269271120919562257669877479517 :=
  pock 433034165654199686414006391237322589109027270609318575269271120919562257669877479517 2 [2, 2740820541632993299177997235791697506232061] ⟨sp (by decide +kernel), c113, trivial⟩ (by decide +kernel)

theorem c115 : Nat.Prime 4394578804430819002339332081848551073688803891667430519883009735188330253916217607237 :=
  pock 4394578804430819002339332081848551073688803891667430519883009735188330253916217607237 2 [2, 2740820541632993299177997235791697506232061] ⟨sp (by decide +kernel), c113, trivial⟩ (by decide +kernel)

theorem c116 : Nat.Prime 30949373564008939089671301766981697807843249 :=
  pock 30949373564008939089671301766981697807843249 3 [2, 64409876011876024867217] ⟨sp (by decide +kernel), c53, trivial⟩ (by decide +kernel)

theorem c117 : Nat.Prime 44319095207937337951309007659375663238936072253763124187659721518491930034627349722527 :=
  pock 44319095207937337951309007659375663238936072253763124187659721518491930034627349722527 3 [2, 30949373564008939089671301766981697807843249] ⟨sp (by decide +kernel), c116, trivial⟩ (by decide +kernel)

theorem c118 : Nat.Prime 449453188357313108377973355396354591930561233860295173166992860877703864635069350227197 :=
  pock 449453188357313108377973355396354591930561233860295173166992860877703864635069350227197 2 [2, 30949373564008939089671301766981697807843249] ⟨sp (by decide +kernel), c116, trivial⟩ (by decide +kernel)

theorem c119 : Nat.Prime 907920794754107081831498851557165896366983399 :=
  pock 907920794754107081831498851557165896366983399 3 [2, 794565528447500193154483] ⟨sp (by decide +kernel), c57, trivial⟩ (by decide +kernel)

theorem c120 : Nat.Prime 4574598447566915551446533697067994151070512940539607198752143548655594023363019970283777 :=
  pock 4574598447566915551446533697067994151070512940539607198752143548655594023363019970283777 5 [2, 907920794754107081831498851557165896366983399] ⟨sp (by decide +kernel), c119, trivial⟩ (by decide +kernel)

theorem c121 : Nat.Prime 46195647184919565899144719969086117729431356596590665825054584819494878917175638251088799 :=
  pock 46195647184919565899144719969086117729431356596590665825054584819494878917175638251088799 3 [2, 907920794754107081831498851557165896366983399] ⟨sp (by decide +kernel), c119, trivial⟩ (by decide +kernel)

theorem c122 : Nat.Prime 463649448680290338568184895624711402104455207443869836050906545767216812352144910617289401 :=
  pock 463649448680290338568184895624711402104455207443869836050906545767216812352144910617289401 11 [2, 907920794754107081831498851557165896366983399] ⟨sp (by decide +kernel), c119, trivial⟩ (by decide +kernel)

theorem c123 : Nat.Prime 6283804365160316564417570623071376423988607491 :=
  pock 6283804365160316564417570623071376423988607491 2 [2, 794565528447500193154483] ⟨sp (by decide +kernel), c57, trivial⟩ (by decide +kernel)

theorem c124 : Nat.Prime 4678242581439118813003407298588101805911852430020201530027894219075165433257375257113937999 :=
  pock 4678242581439118813003407298588101805911852430020201530027894219075165433257375257113937999 3 [2, 6283804365160316564417570623071376423988607491] ⟨sp (by decide +kernel), c123, trivial⟩ (by decide +kernel)

theorem c125 : Nat.Prime 47935837615588646564888524596540582753351792958178943344061067867333353190970319424702141457 :=
  pock 47935837615588646564888524596540582753351792958178943344061067867333353190970319424702141457 3 [2, 6283804365160316564417570623071376423988607491] ⟨sp (by decide +kernel), c123, trivial⟩ (by decide +kernel)

theorem c126 : Nat.Prime 51336927338814067870039994365906052193108176989 :=
  pock 51336927338814067870039994365906052193108176989 2 [2, 4581039504443936595991987] ⟨sp (by decide +kernel), c61, trivial⟩ (by decide +kernel)

theorem c127 : Nat.Prime 487986647243206510108172857139594884655657246158713730988446354421335999308565237012816924709 :=
  pock 487986647243206510108172857139594884655657246158713730988446354421335999308565237012816924709 2 [2, 51336927338814067870039994365906052193108176989] ⟨sp (by decide +kernel), c126, trivial⟩ (by decide +kernel)

theorem c128 : Nat.Prime 4910117309288056499091625402704707731174484822705617842491920623803872477117287480346432235251 :=
  pock 4910117309288056499091625402704707731174484822705617842491920623803872477117287480346432235251 2 [2, 51336927338814067870039994365906052193108176989] ⟨sp (by decide +kernel), c126, trivial⟩ (by decide +kernel)

theorem c129 : Nat.Prime 770462208008888299423388693530054537678198609313 :=
  pock 770462208008888299423388693530054537678198609313 3 [2, 4581039504443936595991987] ⟨sp (by decide +kernel), c61, trivial⟩ (by decide +kernel)

theorem c130 : Nat.Prime 49963363828969413762692293309603773913575026935490225232988570929285730090582558395164962259489 :=
  pock 49963363828969413762692293309603773913575026935490225232988570929285730090582558395164962259489 3 [2, 770462208008888299423388693530054537678198609313] ⟨sp (by decide +kernel), c129, trivial⟩ (by decide +kernel)

theorem c131 : Nat.Prime 503537990189473902708887805136422226637066296004819484833514730685151484190144845953566365059913 :=
  pock 503537990189473902708887805136422226637066296004819484833514730685151484190144845953566365059913 5 [2, 770462208008888299423388693530054537678198609313] ⟨sp (by decide +kernel), c129, trivial⟩ (by decide +kernel)

theorem c132 : Nat.Prime 1316365879058403172381989306755758957852849388861 :=
  pock 1316365879058403172381989306755758957852849388861 2 [2, 14010890883470794118590199] ⟨sp (by decide +kernel), c63, trivial⟩ (by decide +kernel)

theorem c133 : Nat.Prime 5095169117515107317840525202150044858861706861671428608916056783354454415474787911351230803323353 :=
  pock 5095169117515107317840525202150044858861706861671428608916056783354454415474787911351230803323353 5 [2, 1316365879058403172381989306755758957852849388861] ⟨sp (by decide +kernel), c132, trivial⟩ (by decide +kernel)

theorem c134 : Nat.Prime 95954322956757089753338123657110041353787162494909 :=
  pock 95954322956757089753338123657110041353787162494909 2 [2, 14010890883470794118590199] ⟨sp (by decide +kernel), c63, trivial⟩ (by decide +kernel)

theorem c135 : Nat.Prime 52144743725745441196548168865237809852039138560335555803273133911058274223255621033155087775927397 :=
  pock 52144743725745441196548168865237809852039138560335555803273133911058274223255621033155087775927397 2 [2, 95954322956757089753338123657110041353787162494909] ⟨sp (by decide +kernel), c134, trivial⟩ (by decide +kernel)

theorem c136 : Nat.Prime 523255051352263990988566542985442422306212618454480924943861737268611518860706820381799686607716891 :=
  pock 523255051352263990988566542985442422306212618454480924943861737268611518860706820381799686607716891 2 [2, 95954322956757089753338123657110041353787162494909] ⟨sp (by decide +kernel), c134, trivial⟩ (by decide +kernel)

theorem c137 : Nat.Prime 5412531689537556957304227286787718971866099316185484245670683161183756586236749430338529618026954279 :=
  pock 5412531689537556957304227286787718971866099316185484245670683161183756586236749430338529618026954279 7 [2, 95954322956757089753338123657110041353787162494909] ⟨sp (by decide +kernel), c134, trivial⟩ (by decide +kernel)

open OMA.S_oeis_a088104 in
theorem grp0 : ∀ n : ℕ, 0 < n → n ≤ 10 → ∃ t : ℕ, t < 10 ^ (n - (Nat.digits 10 (pr n)).length) ∧ (pr n * 10 ^ (n - (Nat.digits 10 (pr n)).length) + t).Prime := by
  intro n h1 h2
  interval_cases n
  · exact case_lemma 1 2 1 0 2 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (sp (by decide +kernel))
  · exact case_lemma 2 3 1 1 31 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (sp (by decide +kernel))
  · exact case_lemma 3 5 1 3 503 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (sp (by decide +kernel))
  · exact case_lemma 4 7 1 1 7001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (sp (by decide +kernel))
  · exact case_lemma 5 11 2 3 11003 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (sp (by decide +kernel))
  · exact case_lemma 6 13 2 3 130003 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (sp (by decide +kernel))
  · exact case_lemma 7 17 2 63579 1763579 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c0)
  · exact case_lemma 8 19 2 906517 19906517 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c1)
  · exact case_lemma 9 23 2 502653 230502653 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c2)
  · exact case_lemma 10 29 2 59698083 2959698083 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c3)

open OMA.S_oeis_a088104 in
theorem grp1 : ∀ n : ℕ, 10 < n → n ≤ 20 → ∃ t : ℕ, t < 10 ^ (n - (Nat.digits 10 (pr n)).length) ∧ (pr n * 10 ^ (n - (Nat.digits 10 (pr n)).length) + t).Prime := by
  intro n h1 h2
  interval_cases n
  · exact case_lemma 11 31 2 232480927 31232480927 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c4)
  · exact case_lemma 12 37 2 2090357433 372090357433 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c5)
  · exact case_lemma 13 41 2 37129193313 4137129193313 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c7)
  · exact case_lemma 14 43 2 41545479277 43041545479277 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c8)
  · exact case_lemma 15 47 2 7833116753117 477833116753117 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c10)
  · exact case_lemma 16 53 2 77219353964303 5377219353964303 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c11)
  · exact case_lemma 17 59 2 526963054881591 59526963054881591 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c13)
  · exact case_lemma 18 61 2 1424994485210119 611424994485210119 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c14)
  · exact case_lemma 19 67 2 30340968230116729 6730340968230116729 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c16)
  · exact case_lemma 20 71 2 635109556263513531 71635109556263513531 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c17)

open OMA.S_oeis_a088104 in
theorem grp2 : ∀ n : ℕ, 20 < n → n ≤ 30 → ∃ t : ℕ, t < 10 ^ (n - (Nat.digits 10 (pr n)).length) ∧ (pr n * 10 ^ (n - (Nat.digits 10 (pr n)).length) + t).Prime := by
  intro n h1 h2
  interval_cases n
  · exact case_lemma 21 73 2 1383221128028563837 731383221128028563837 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c19)
  · exact case_lemma 22 79 2 61394062854673460431 7961394062854673460431 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c20)
  · exact case_lemma 23 83 2 519546572381791844733 83519546572381791844733 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c22)
  · exact case_lemma 24 89 2 3446763959899467801663 893446763959899467801663 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c23)
  · exact case_lemma 25 97 2 4566944635759994018479 9704566944635759994018479 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c25)
  · exact case_lemma 26 101 3 39525858935288463197619 10139525858935288463197619 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c26)
  · exact case_lemma 27 103 3 341434729524225869736813 103341434729524225869736813 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c28)
  · exact case_lemma 28 107 3 8733852608845317907900121 1078733852608845317907900121 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c29)
  · exact case_lemma 29 109 3 34790905403789661699599713 10934790905403789661699599713 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c31)
  · exact case_lemma 30 113 3 174195145102230376051281057 113174195145102230376051281057 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c33)

open OMA.S_oeis_a088104 in
theorem grp3 : ∀ n : ℕ, 30 < n → n ≤ 40 → ∃ t : ℕ, t < 10 ^ (n - (Nat.digits 10 (pr n)).length) ∧ (pr n * 10 ^ (n - (Nat.digits 10 (pr n)).length) + t).Prime := by
  intro n h1 h2
  interval_cases n
  · exact case_lemma 31 127 3 2540741354907444358295210131 1272540741354907444358295210131 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c34)
  · exact case_lemma 32 131 3 90908102819684442924061218089 13190908102819684442924061218089 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c35)
  · exact case_lemma 33 137 3 410663439913334685053269417049 137410663439913334685053269417049 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c36)
  · exact case_lemma 34 139 3 5563038476844574299594982989459 1395563038476844574299594982989459 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c38)
  · exact case_lemma 35 149 3 92614252163257352048494627991741 14992614252163257352048494627991741 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c40)
  · exact case_lemma 36 151 3 436505692086177362165661024162607 151436505692086177362165661024162607 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c41)
  · exact case_lemma 37 157 3 1446517300813819820238131527113003 1571446517300813819820238131527113003 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c42)
  · exact case_lemma 38 163 3 27052971018133191967005636078898083 16327052971018133191967005636078898083 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c44)
  · exact case_lemma 39 167 3 437545795782469425401725635654175163 167437545795782469425401725635654175163 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c46)
  · exact case_lemma 40 173 3 2156182002418106756964190392606904797 1732156182002418106756964190392606904797 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c47)

open OMA.S_oeis_a088104 in
theorem grp4 : ∀ n : ℕ, 40 < n → n ≤ 50 → ∃ t : ℕ, t < 10 ^ (n - (Nat.digits 10 (pr n)).length) ∧ (pr n * 10 ^ (n - (Nat.digits 10 (pr n)).length) + t).Prime := by
  intro n h1 h2
  interval_cases n
  · exact case_lemma 41 179 3 93185177803301408601451429786401491003 17993185177803301408601451429786401491003 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c49)
  · exact case_lemma 42 181 3 948594271337779365508126917229398969549 181948594271337779365508126917229398969549 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c51)
  · exact case_lemma 43 191 3 6212006318079960713291623837252915257657 1916212006318079960713291623837252915257657 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c52)
  · exact case_lemma 44 193 3 67915395735053323564418432780272168486279 19367915395735053323564418432780272168486279 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c54)
  · exact case_lemma 45 197 3 408054383982711401450777309611265814611139 197408054383982711401450777309611265814611139 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c55)
  · exact case_lemma 46 199 3 1333324936535270827243895248056565136600089 1991333324936535270827243895248056565136600089 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c56)
  · exact case_lemma 47 211 3 65932674368260108565930216266825768218921189 21165932674368260108565930216266825768218921189 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c58)
  · exact case_lemma 48 223 3 478442860346727477232732031563590791888915959 223478442860346727477232732031563590791888915959 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c59)
  · exact case_lemma 49 227 3 1637986470537813745274297833693490779018681733 2271637986470537813745274297833693490779018681733 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c60)
  · exact case_lemma 50 229 3 19167902327985560204805529843102481151645256563 22919167902327985560204805529843102481151645256563 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c62)

open OMA.S_oeis_a088104 in
theorem grp5 : ∀ n : ℕ, 50 < n → n ≤ 60 → ∃ t : ℕ, t < 10 ^ (n - (Nat.digits 10 (pr n)).length) ∧ (pr n * 10 ^ (n - (Nat.digits 10 (pr n)).length) + t).Prime := by
  intro n h1 h2
  interval_cases n
  · exact case_lemma 51 233 3 661816888004172970712894377583799146961226609919 233661816888004172970712894377583799146961226609919 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c64)
  · exact case_lemma 52 239 3 5169530807384353010174988759373586329688250643613 2395169530807384353010174988759373586329688250643613 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c66)
  · exact case_lemma 53 241 3 46972746749272358837163422300720258048402402354733 24146972746749272358837163422300720258048402402354733 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c67)
  · exact case_lemma 54 251 3 301450210361512879756679810264891122539363429126887 251301450210361512879756679810264891122539363429126887 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c68)
  · exact case_lemma 55 257 3 3813704757154806728205387633444085460821567390199139 2573813704757154806728205387633444085460821567390199139 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c70)
  · exact case_lemma 56 263 3 95236966150744675616557994988366334922896697718333779 26395236966150744675616557994988366334922896697718333779 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c72)
  · exact case_lemma 57 269 3 516421739266310031968476931594268053713155304781173863 269516421739266310031968476931594268053713155304781173863 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c73)
  · exact case_lemma 58 271 3 8405291186430960513970466163287822478936814009299357307 2718405291186430960513970466163287822478936814009299357307 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c75)
  · exact case_lemma 59 277 3 99266947885943824174144106926989310641364183335852677943 27799266947885943824174144106926989310641364183335852677943 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c76)
  · exact case_lemma 60 281 3 307936782609682006624699000505681881124270159117803872873 281307936782609682006624699000505681881124270159117803872873 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c78)

open OMA.S_oeis_a088104 in
theorem grp6 : ∀ n : ℕ, 60 < n → n ≤ 70 → ∃ t : ℕ, t < 10 ^ (n - (Nat.digits 10 (pr n)).length) ∧ (pr n * 10 ^ (n - (Nat.digits 10 (pr n)).length) + t).Prime := by
  intro n h1 h2
  interval_cases n
  · exact case_lemma 61 283 3 592808710261779715859694125484976360853538081645772238527 2830592808710261779715859694125484976360853538081645772238527 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c79)
  · exact case_lemma 62 293 3 79291202703154035027892871543582492237524924188379983836913 29379291202703154035027892871543582492237524924188379983836913 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c80)
  · exact case_lemma 63 307 3 714363077000122839531839776196466136634781220687768684130527 307714363077000122839531839776196466136634781220687768684130527 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c82)
  · exact case_lemma 64 311 3 6357896527205536072049036142331371258974229077409195834313349 3116357896527205536072049036142331371258974229077409195834313349 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c83)
  · exact case_lemma 65 313 3 72723383540927428066188960489672054524511753126961350353934733 31372723383540927428066188960489672054524511753126961350353934733 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c85)
  · exact case_lemma 66 317 3 998150199345790346085634521513051173366012249756528705514065987 317998150199345790346085634521513051173366012249756528705514065987 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c86)
  · exact case_lemma 67 331 3 3436329141561772889442845085034537444004443803527930992426655839 3313436329141561772889442845085034537444004443803527930992426655839 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c88)
  · exact case_lemma 68 337 3 6853240269253630902931658253486555365239919701189378323966607359 33706853240269253630902931658253486555365239919701189378323966607359 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c89)
  · exact case_lemma 69 347 3 258149087748854970782197979939659258396790751004405759984211956707 347258149087748854970782197979939659258396790751004405759984211956707 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c91)
  · exact case_lemma 70 349 3 9105687959770532221387576494737924987987913212766949755841892461441 3499105687959770532221387576494737924987987913212766949755841892461441 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c92)

open OMA.S_oeis_a088104 in
theorem grp7 : ∀ n : ℕ, 70 < n → n ≤ 80 → ∃ t : ℕ, t < 10 ^ (n - (Nat.digits 10 (pr n)).length) ∧ (pr n * 10 ^ (n - (Nat.digits 10 (pr n)).length) + t).Prime := by
  intro n h1 h2
  interval_cases n
  · exact case_lemma 71 353 3 38644489262190539858832939476187184181125017637189553833702589855153 35338644489262190539858832939476187184181125017637189553833702589855153 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c94)
  · exact case_lemma 72 359 3 247047101087142128241512732145274197355237706803854796681822920018561 359247047101087142128241512732145274197355237706803854796681822920018561 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c95)
  · exact case_lemma 73 367 3 5586290550740050251103535598727608492705662259540071019334594884261841 3675586290550740050251103535598727608492705662259540071019334594884261841 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c97)
  · exact case_lemma 74 373 3 21365309813888437000049936082489309659783786926515151234451758906084401 37321365309813888437000049936082489309659783786926515151234451758906084401 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c98)
  · exact case_lemma 75 379 3 933103622840815389464287384111696900563544565436284489836208963446216833 379933103622840815389464287384111696900563544565436284489836208963446216833 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c100)
  · exact case_lemma 76 383 3 8122635147723017594253926226819085742967019900724396380255803036503611497 3838122635147723017594253926226819085742967019900724396380255803036503611497 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c101)
  · exact case_lemma 77 389 3 32605111618020728085586525756282060352444731245814985239782804983759021751 38932605111618020728085586525756282060352444731245814985239782804983759021751 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c103)
  · exact case_lemma 78 397 3 685086672245444594086610870839450380634025097304951081294542453029143410213 397685086672245444594086610870839450380634025097304951081294542453029143410213 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c104)
  · exact case_lemma 79 401 3 2879829206137997480778052058855347329049653214526294981501663316153872893547 4012879829206137997480778052058855347329049653214526294981501663316153872893547 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c106)
  · exact case_lemma 80 409 3 78135217999454997816541753803798362834233068331040410619532572581173877371211 40978135217999454997816541753803798362834233068331040410619532572581173877371211 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c107)

open OMA.S_oeis_a088104 in
theorem grp8 : ∀ n : ℕ, 80 < n → n ≤ 90 → ∃ t : ℕ, t < 10 ^ (n - (Nat.digits 10 (pr n)).length) ∧ (pr n * 10 ^ (n - (Nat.digits 10 (pr n)).length) + t).Prime := by
  intro n h1 h2
  interval_cases n
  · exact case_lemma 81 419 3 507941365204635853587055526623655821863780271678939387287812609000682536646587 419507941365204635853587055526623655821863780271678939387287812609000682536646587 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c109)
  · exact case_lemma 82 421 3 5328895667240407295479966001345279057020271124612897352535334979116820453206597 4215328895667240407295479966001345279057020271124612897352535334979116820453206597 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c110)
  · exact case_lemma 83 431 3 86071779131801908823639134910039852994734461531539420172949682563288167629316979 43186071779131801908823639134910039852994734461531539420172949682563288167629316979 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c112)
  · exact case_lemma 84 433 3 34165654199686414006391237322589109027270609318575269271120919562257669877479517 433034165654199686414006391237322589109027270609318575269271120919562257669877479517 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c114)
  · exact case_lemma 85 439 3 4578804430819002339332081848551073688803891667430519883009735188330253916217607237 4394578804430819002339332081848551073688803891667430519883009735188330253916217607237 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c115)
  · exact case_lemma 86 443 3 19095207937337951309007659375663238936072253763124187659721518491930034627349722527 44319095207937337951309007659375663238936072253763124187659721518491930034627349722527 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c117)
  · exact case_lemma 87 449 3 453188357313108377973355396354591930561233860295173166992860877703864635069350227197 449453188357313108377973355396354591930561233860295173166992860877703864635069350227197 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c118)
  · exact case_lemma 88 457 3 4598447566915551446533697067994151070512940539607198752143548655594023363019970283777 4574598447566915551446533697067994151070512940539607198752143548655594023363019970283777 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c120)
  · exact case_lemma 89 461 3 95647184919565899144719969086117729431356596590665825054584819494878917175638251088799 46195647184919565899144719969086117729431356596590665825054584819494878917175638251088799 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c121)
  · exact case_lemma 90 463 3 649448680290338568184895624711402104455207443869836050906545767216812352144910617289401 463649448680290338568184895624711402104455207443869836050906545767216812352144910617289401 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c122)

open OMA.S_oeis_a088104 in
theorem grp9 : ∀ n : ℕ, 90 < n → n ≤ 100 → ∃ t : ℕ, t < 10 ^ (n - (Nat.digits 10 (pr n)).length) ∧ (pr n * 10 ^ (n - (Nat.digits 10 (pr n)).length) + t).Prime := by
  intro n h1 h2
  interval_cases n
  · exact case_lemma 91 467 3 8242581439118813003407298588101805911852430020201530027894219075165433257375257113937999 4678242581439118813003407298588101805911852430020201530027894219075165433257375257113937999 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c124)
  · exact case_lemma 92 479 3 35837615588646564888524596540582753351792958178943344061067867333353190970319424702141457 47935837615588646564888524596540582753351792958178943344061067867333353190970319424702141457 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c125)
  · exact case_lemma 93 487 3 986647243206510108172857139594884655657246158713730988446354421335999308565237012816924709 487986647243206510108172857139594884655657246158713730988446354421335999308565237012816924709 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c127)
  · exact case_lemma 94 491 3 117309288056499091625402704707731174484822705617842491920623803872477117287480346432235251 4910117309288056499091625402704707731174484822705617842491920623803872477117287480346432235251 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c128)
  · exact case_lemma 95 499 3 63363828969413762692293309603773913575026935490225232988570929285730090582558395164962259489 49963363828969413762692293309603773913575026935490225232988570929285730090582558395164962259489 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c130)
  · exact case_lemma 96 503 3 537990189473902708887805136422226637066296004819484833514730685151484190144845953566365059913 503537990189473902708887805136422226637066296004819484833514730685151484190144845953566365059913 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c131)
  · exact case_lemma 97 509 3 5169117515107317840525202150044858861706861671428608916056783354454415474787911351230803323353 5095169117515107317840525202150044858861706861671428608916056783354454415474787911351230803323353 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c133)
  · exact case_lemma 98 521 3 44743725745441196548168865237809852039138560335555803273133911058274223255621033155087775927397 52144743725745441196548168865237809852039138560335555803273133911058274223255621033155087775927397 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c135)
  · exact case_lemma 99 523 3 255051352263990988566542985442422306212618454480924943861737268611518860706820381799686607716891 523255051352263990988566542985442422306212618454480924943861737268611518860706820381799686607716891 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c136)
  · exact case_lemma 100 541 3 2531689537556957304227286787718971866099316185484245670683161183756586236749430338529618026954279 5412531689537556957304227286787718971866099316185484245670683161183756586236749430338529618026954279 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (c137)

end MarcellusA088104

open MarcellusA088104 in
theorem OMA.solution : OMA.R_oeis_a088104_R1.H1 := by
  intro n h1 h100
  by_cases h0 : n ≤ 10
  · exact grp0 n (by omega) h0
  by_cases h1 : n ≤ 20
  · exact grp1 n (by omega) h1
  by_cases h2 : n ≤ 30
  · exact grp2 n (by omega) h2
  by_cases h3 : n ≤ 40
  · exact grp3 n (by omega) h3
  by_cases h4 : n ≤ 50
  · exact grp4 n (by omega) h4
  by_cases h5 : n ≤ 60
  · exact grp5 n (by omega) h5
  by_cases h6 : n ≤ 70
  · exact grp6 n (by omega) h6
  by_cases h7 : n ≤ 80
  · exact grp7 n (by omega) h7
  by_cases h8 : n ≤ 90
  · exact grp8 n (by omega) h8
  exact grp9 n (by omega) h100
