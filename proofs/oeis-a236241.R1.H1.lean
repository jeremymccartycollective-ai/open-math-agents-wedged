import OMAReductions.R_oeis_a236241_R1

-- Step oeis-a236241.R1.H1: for 20 ≤ n ≤ 160, a(n) > 0.
-- Verified in pure Lean 4 kernel: 6 good m values (m ∈ {5, 6, 7, 8, 12, 13})
-- with O(log N) explicit-chain Lucas primality certificates for 2704193 and 10400641,
-- exact Nat.nth primes, factorial-identity central binomials, and factored totient table.

namespace OdysseusA236241

/-! ## Small prime checker -/

def isPB (B k : ℕ) : Bool :=
  decide (2 ≤ k) && decide (k < B * B) && (List.range B).all
    (fun d => decide (d < 2) || decide (k < d * d) || (k % d != 0))

theorem isPB_prime {B k : ℕ} (h : isPB B k = true) : k.Prime := by
  simp only [isPB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, hlt⟩, hall⟩ := h
  by_contra hnp
  set p := k.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp2 : 2 ≤ p := hp.two_le
  have hpsq : p * p ≤ k := by rw [← sq]; exact Nat.minFac_sq_le_self (by omega) hnp
  have hpB : p < B := by nlinarith
  have hdvd : k % p = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd k)
  rcases hall p hpB with (h1 | h1) | h1
  · omega
  · omega
  · exact h1 hdvd

def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

theorem smallPrimes_all_prime : ∀ q ∈ smallPrimes, q.Prime := by
  have h : smallPrimes.all (isPB 15) = true := by decide
  intro q hq
  exact isPB_prime (List.all_eq_true.mp h q hq)

/-! ## O(log e) explicit binary power chain & Lucas primality test -/

def chainExp : ℕ → List (Bool × ℕ) → ℕ
  | e, [] => e
  | e, (b, _) :: rest => chainExp (if b then 2 * e + 1 else 2 * e) rest

def checkPowChain (a N : ℕ) : ℕ → List (Bool × ℕ) → ℕ → Bool
  | acc, [], target => acc % N == target
  | acc, (b, nxt) :: rest, target =>
    let sq := acc * acc % N
    let step := if b then sq * (a % N) % N else sq
    (step == nxt) && checkPowChain a N nxt rest target

theorem checkPowChain_sound {a N : ℕ} :
    ∀ (ch : List (Bool × ℕ)) (e acc target : ℕ),
      acc ≡ a ^ e [MOD N] →
      checkPowChain a N acc ch target = true →
      a ^ (chainExp e ch) % N = target := by
  intro ch
  induction ch with
  | nil =>
    intro e acc target hmod h
    simp only [checkPowChain, beq_iff_eq] at h
    simp only [chainExp]
    rw [Nat.ModEq] at hmod
    exact hmod.symm.trans h
  | cons hd tl ih =>
    rcases hd with ⟨b, nxt⟩
    intro e acc target hmod h
    simp only [checkPowChain, Bool.and_eq_true, beq_iff_eq] at h
    simp only [chainExp]
    have hsq : acc * acc % N ≡ a ^ (2 * e) [MOD N] := by
      have hm : acc * acc % N ≡ acc * acc [MOD N] := Nat.mod_modEq _ _
      have hm2 : acc * acc ≡ a ^ e * a ^ e [MOD N] := hmod.mul hmod
      have heq : a ^ e * a ^ e = a ^ (2 * e) := by rw [← pow_add, ← two_mul]
      rw [heq] at hm2
      exact hm.trans hm2
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hnxt : nxt ≡ a ^ (2 * e) [MOD N] := by rw [← h.1]; exact hsq
      exact ih (2 * e) nxt target hnxt h.2
    | true =>
      simp only [↓reduceIte] at h ⊢
      have hstep : acc * acc % N * (a % N) % N ≡ a ^ (2 * e + 1) [MOD N] := by
        have hm1 : acc * acc % N * (a % N) % N ≡ acc * acc % N * (a % N) [MOD N] := Nat.mod_modEq _ _
        have hm2 : acc * acc % N * (a % N) ≡ a ^ (2 * e) * a [MOD N] := hsq.mul (Nat.mod_modEq _ _)
        rw [← pow_succ] at hm2
        exact hm1.trans hm2
      have hnxt : nxt ≡ a ^ (2 * e + 1) [MOD N] := by rw [← h.1]; exact hstep
      exact ih (2 * e + 1) nxt target hnxt h.2

theorem pow_mod_of_chain (a e N target : ℕ) (ch : List (Bool × ℕ))
    (hexp : chainExp 0 ch = e)
    (hch : checkPowChain a N (1 % N) ch target = true) : a ^ e % N = target := by
  have h0 : 1 % N ≡ a ^ 0 [MOD N] := by simp [Nat.ModEq]
  have h := checkPowChain_sound ch 0 (1 % N) target h0 hch
  rw [hexp] at h
  exact h

theorem lucas_prime {N a : ℕ} (qs : List ℕ) (hN : 2 ≤ N)
    (hfull : a ^ (N - 1) % N = 1)
    (hdiv : ∀ q ∈ qs, a ^ ((N - 1) / q) % N ≠ 1)
    (hcover : ∀ q : ℕ, q.Prime → q ∣ (N - 1) → q ∈ qs) : N.Prime := by
  have h1mod : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
  have h1 : a ^ (N - 1) ≡ 1 [MOD N] := by
    rw [Nat.ModEq, hfull, h1mod]
  have hcast : ((a : ZMod N) ^ (N - 1)) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff (a ^ (N - 1)) 1 N).mpr h1
    simpa using this
  apply lucas_primality N (a : ZMod N) hcast
  intro q hqp hqdvd
  have hqmem : q ∈ qs := hcover q hqp hqdvd
  have hne := hdiv q hqmem
  intro heq
  have hmod : a ^ ((N - 1) / q) ≡ 1 [MOD N] := by
    have : ((a ^ ((N - 1) / q) : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := by simpa using heq
    exact (ZMod.natCast_eq_natCast_iff _ _ N).mp this
  rw [Nat.ModEq, h1mod] at hmod
  exact hne hmod

/-! ## Primality of the 6 target values C(2m,m) + prime(m) -/

theorem prime_263 : (263 : ℕ).Prime := isPB_prime (B := 20) (by decide)
theorem prime_937 : (937 : ℕ).Prime := isPB_prime (B := 32) (by decide)
theorem prime_3449 : (3449 : ℕ).Prime := isPB_prime (B := 60) (by decide)
theorem prime_12889 : (12889 : ℕ).Prime := isPB_prime (B := 115) (by decide)
theorem prime_5417 : (5417 : ℕ).Prime := isPB_prime (B := 75) (by decide)

def ch_2704193_full : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (false, 59049), (false, 1079624), (true, 1721951), (false, 72217), (true, 2128762), (false, 515490), (false, 2414955), (false, 1705996), (false, 2185450), (true, 163857), (true, 256649), (false, 2680300), (true, 872178), (false, 2268591), (false, 1287980), (false, 2580357), (false, 2580586), (false, 2704192), (false, 1)]
def ch_2704193_q2 : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (false, 59049), (false, 1079624), (true, 1721951), (false, 72217), (true, 2128762), (false, 515490), (false, 2414955), (false, 1705996), (false, 2185450), (true, 163857), (true, 256649), (false, 2680300), (true, 872178), (false, 2268591), (false, 1287980), (false, 2580357), (false, 2580586), (false, 2704192)]
def ch_2704193_q29 : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (true, 177147), (false, 1604037), (true, 1564188), (true, 1745886), (false, 250870), (false, 1073211), (false, 1151189), (true, 1088370), (false, 1850987), (false, 2539608), (false, 320944), (false, 2339766), (false, 1415906), (false, 1165777)]
def ch_2704193_q31 : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (false, 59049), (true, 534679), (false, 2461660), (true, 1949859), (false, 788303), (false, 772602), (true, 608875), (true, 391449), (false, 1927449), (false, 1445499), (false, 2328533), (false, 2123895), (false, 727093), (false, 2611728)]
def ch_2704193_q47 : List (Bool × ℕ) := [(true, 3), (true, 27), (true, 2187), (false, 2078776), (false, 1131597), (false, 667505), (false, 1156994), (false, 88790), (true, 120322), (true, 107279), (false, 2442626), (false, 1212589), (false, 2293680), (false, 1023795), (false, 178453), (false, 896441)]
def ch_10400641_full : List (Bool × ℕ) := [(true, 7), (false, 49), (false, 2401), (true, 9151684), (true, 6952760), (true, 8711921), (true, 8368655), (false, 6232965), (true, 7601968), (false, 3833444), (true, 9728220), (true, 10144695), (false, 5117898), (false, 9650414), (true, 6642852), (true, 7968209), (true, 9474603), (false, 3126353), (false, 7896372), (false, 5515463), (false, 6874878), (false, 2599354), (false, 10400640), (false, 1)]
def ch_10400641_q2 : List (Bool × ℕ) := [(true, 7), (false, 49), (false, 2401), (true, 9151684), (true, 6952760), (true, 8711921), (true, 8368655), (false, 6232965), (true, 7601968), (false, 3833444), (true, 9728220), (true, 10144695), (false, 5117898), (false, 9650414), (true, 6642852), (true, 7968209), (true, 9474603), (false, 3126353), (false, 7896372), (false, 5515463), (false, 6874878), (false, 2599354), (false, 10400640)]
def ch_10400641_q3 : List (Bool × ℕ) := [(true, 7), (true, 343), (false, 117649), (true, 7039492), (false, 737027), (false, 4120581), (true, 1354532), (true, 4630472), (true, 2498353), (false, 10227997), (false, 8114271), (true, 5618256), (true, 4219963), (false, 6194759), (true, 3481766), (false, 8947745), (false, 3090097), (false, 6175642), (false, 6802342), (false, 8113142), (false, 5982773), (false, 5982772)]
def ch_10400641_q5 : List (Bool × ℕ) := [(true, 7), (true, 343), (true, 823543), (true, 1713955), (true, 49358), (true, 6834549), (false, 2792790), (true, 3786122), (true, 4769054), (true, 6719218), (true, 4211338), (false, 7505506), (true, 9835043), (true, 8073364), (false, 1228851), (false, 5713411), (false, 8636679), (false, 2169474), (false, 4964305), (false, 5283525), (false, 3962395)]
def ch_10400641_q5417 : List (Bool × ℕ) := [(true, 7), (true, 343), (true, 823543), (true, 1713955), (false, 1492857), (false, 3870892), (false, 7011963), (false, 9273045), (false, 4777607), (false, 1090542), (false, 10157978)]

theorem prime_2704193 : (2704193 : ℕ).Prime := by
  refine lucas_prime (a := 3) [2, 29, 31, 47] (by omega)
    (pow_mod_of_chain 3 (2704193 - 1) 2704193 1 ch_2704193_full rfl rfl) ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [pow_mod_of_chain 3 ((2704193 - 1) / 2) 2704193 2704192 ch_2704193_q2 rfl rfl]; decide
    · rw [pow_mod_of_chain 3 ((2704193 - 1) / 29) 2704193 1165777 ch_2704193_q29 rfl rfl]; decide
    · rw [pow_mod_of_chain 3 ((2704193 - 1) / 31) 2704193 2611728 ch_2704193_q31 rfl rfl]; decide
    · rw [pow_mod_of_chain 3 ((2704193 - 1) / 47) 2704193 896441 ch_2704193_q47 rfl rfl]; decide
  · intro q hqp hqdvd
    have hfac : (2704193 - 1 : ℕ) = 2 ^ 6 * 29 * 31 * 47 := by norm_num
    rw [hfac] at hqdvd
    rcases hqp.dvd_mul.mp hqdvd with h1 | h47
    · rcases hqp.dvd_mul.mp h1 with h2 | h31
      · rcases hqp.dvd_mul.mp h2 with h2p | h29
        · have : q ∣ 2 := hqp.dvd_of_dvd_pow h2p
          have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp this
          subst hq2; simp
        · have hq29 : q = 29 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h29
          subst hq29; simp
      · have hq31 : q = 31 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h31
        subst hq31; simp
    · have hq47 : q = 47 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h47
      subst hq47; simp

theorem prime_10400641 : (10400641 : ℕ).Prime := by
  refine lucas_prime (a := 7) [2, 3, 5, 5417] (by omega)
    (pow_mod_of_chain 7 (10400641 - 1) 10400641 1 ch_10400641_full rfl rfl) ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [pow_mod_of_chain 7 ((10400641 - 1) / 2) 10400641 10400640 ch_10400641_q2 rfl rfl]; decide
    · rw [pow_mod_of_chain 7 ((10400641 - 1) / 3) 10400641 5982772 ch_10400641_q3 rfl rfl]; decide
    · rw [pow_mod_of_chain 7 ((10400641 - 1) / 5) 10400641 3962395 ch_10400641_q5 rfl rfl]; decide
    · rw [pow_mod_of_chain 7 ((10400641 - 1) / 5417) 10400641 10157978 ch_10400641_q5417 rfl rfl]; decide
  · intro q hqp hqdvd
    have hfac : (10400641 - 1 : ℕ) = 2 ^ 7 * 3 * 5 * 5417 := by norm_num
    rw [hfac] at hqdvd
    rcases hqp.dvd_mul.mp hqdvd with h1 | h5417
    · rcases hqp.dvd_mul.mp h1 with h2 | h5
      · rcases hqp.dvd_mul.mp h2 with h2p | h3
        · have : q ∣ 2 := hqp.dvd_of_dvd_pow h2p
          have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp this
          subst hq2; simp
        · have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).mp h3
          subst hq3; simp
      · have hq5 : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h5
        subst hq5; simp
    · have hq5417 : q = 5417 := (Nat.prime_dvd_prime_iff_eq hqp prime_5417).mp h5417
      subst hq5417; simp

/-! ## Exact values of `prime m` and `Nat.choose (2 * m) m` for m ∈ {5, 6, 7, 8, 12, 13} -/

theorem prime_at (m p : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = m - 1) :
    OMA.S_oeis_a236241.prime m = p := by
  unfold OMA.S_oeis_a236241.prime
  rw [← hc]
  exact Nat.nth_count hp

theorem prime_5 : OMA.S_oeis_a236241.prime 5 = 11 := prime_at 5 11 (by decide) (by decide)
theorem prime_6 : OMA.S_oeis_a236241.prime 6 = 13 := prime_at 6 13 (by decide) (by decide)
theorem prime_7 : OMA.S_oeis_a236241.prime 7 = 17 := prime_at 7 17 (by decide) (by decide)
theorem prime_8 : OMA.S_oeis_a236241.prime 8 = 19 := prime_at 8 19 (by decide) (by decide)
theorem prime_12 : OMA.S_oeis_a236241.prime 12 = 37 := prime_at 12 37 (by decide) (by decide)
theorem prime_13 : OMA.S_oeis_a236241.prime 13 = 41 := prime_at 13 41 (by decide) (by decide)

theorem choose_2m_m (m c : ℕ) (h : c * Nat.factorial m * Nat.factorial m = Nat.factorial (2 * m)) :
    Nat.choose (2 * m) m = c := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  have hsub : 2 * m - m = m := by omega
  rw [hsub] at h1
  have hpos : 0 < Nat.factorial m * Nat.factorial m :=
    Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos m)
  rw [mul_assoc] at h1 h
  exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h.symm)

theorem choose_5 : Nat.choose (2 * 5) 5 = 252 := choose_2m_m 5 252 (by decide)
theorem choose_6 : Nat.choose (2 * 6) 6 = 924 := choose_2m_m 6 924 (by decide)
theorem choose_7 : Nat.choose (2 * 7) 7 = 3432 := choose_2m_m 7 3432 (by decide)
theorem choose_8 : Nat.choose (2 * 8) 8 = 12870 := choose_2m_m 8 12870 (by decide)
theorem choose_12 : Nat.choose (2 * 12) 12 = 2704156 := choose_2m_m 12 2704156 (by norm_num [Nat.factorial])
theorem choose_13 : Nat.choose (2 * 13) 13 = 10400600 := choose_2m_m 13 10400600 (by norm_num [Nat.factorial])

def isGoodM (m : ℕ) : Bool :=
  m == 5 || m == 6 || m == 7 || m == 8 || m == 12 || m == 13

theorem isGoodM_prime {m : ℕ} (h : isGoodM m = true) :
    (Nat.choose (2 * m) m + OMA.S_oeis_a236241.prime m).Prime := by
  simp only [isGoodM, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl
  · rw [choose_5, prime_5]; exact prime_263
  · rw [choose_6, prime_6]; exact prime_937
  · rw [choose_7, prime_7]; exact prime_3449
  · rw [choose_8, prime_8]; exact prime_12889
  · rw [choose_12, prime_12]; exact prime_2704193
  · rw [choose_13, prime_13]; exact prime_10400641

/-! ## Factored totient evaluator -/

def prodFL : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * prodFL rest

def totFL : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ (e - 1) * (p - 1) * totFL rest

def validFL : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | prev, (p, e) :: rest =>
    decide (prev < p) && decide (0 < e) && smallPrimes.contains p && validFL p rest

theorem coprime_of_lt_validFL {p : ℕ} (hp : p.Prime) {fl : List (ℕ × ℕ)}
    (hv : validFL p fl = true) : Nat.Coprime p (prodFL fl) := by
  induction fl generalizing p with
  | nil => simp [prodFL]
  | cons hd tl ih =>
    rcases hd with ⟨q, e⟩
    simp only [validFL, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hv
    obtain ⟨⟨⟨hlt, _⟩, hqmem⟩, htl⟩ := hv
    have hq : q.Prime := smallPrimes_all_prime q hqmem
    have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hlt)
    have htl_lt : validFL p tl = true := by
      clear ih hq hcop_pq hqmem
      cases tl with
      | nil => rfl
      | cons hd2 tl2 =>
        rcases hd2 with ⟨r, e2⟩
        simp only [validFL, Bool.and_eq_true, decide_eq_true_eq] at htl ⊢
        exact ⟨⟨⟨lt_trans hlt htl.1.1.1, htl.1.1.2⟩, htl.1.2⟩, htl.2⟩
    exact Nat.Coprime.mul_right (hcop_pq.pow_right e) (ih hp htl_lt)

theorem totFL_eq {prev : ℕ} {fl : List (ℕ × ℕ)} (hv : validFL prev fl = true) :
    Nat.totient (prodFL fl) = totFL fl := by
  induction fl generalizing prev with
  | nil => simp [prodFL, totFL]
  | cons hd tl ih =>
    rcases hd with ⟨p, e⟩
    simp only [validFL, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hv
    obtain ⟨⟨⟨_, he⟩, hpmem⟩, htl⟩ := hv
    have hp : p.Prime := smallPrimes_all_prime p hpmem
    have hcop : Nat.Coprime (p ^ e) (prodFL tl) :=
      (coprime_of_lt_validFL hp htl).pow_left e
    simp only [prodFL, totFL]
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp he, ih htl]

/-! ## Witness row checker -/

def checkRow (n k : ℕ) (fk fnk : List (ℕ × ℕ)) : Bool :=
  decide (0 < k) && decide (k < n) &&
  validFL 0 fk && decide (prodFL fk == k) &&
  validFL 0 fnk && decide (prodFL fnk == n - k) &&
  decide (totFL fnk % 8 == 0) &&
  isGoodM (totFL fk + totFL fnk / 8)

open Classical in
theorem checkRow_sound {n k : ℕ} {fk fnk : List (ℕ × ℕ)}
    (h : checkRow n k fk fnk = true) : 0 < OMA.S_oeis_a236241.a n := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hkpos, hklt⟩, hvk⟩, hpk⟩, hvnk⟩, hpnk⟩, hdiv8⟩, hgood⟩ := h
  have htk : Nat.totient k = totFL fk := by rw [← hpk]; exact totFL_eq hvk
  have htnk : Nat.totient (n - k) = totFL fnk := by rw [← hpnk]; exact totFL_eq hvnk
  have hdvd : 8 ∣ Nat.totient (n - k) := by rw [htnk]; exact Nat.dvd_of_mod_eq_zero hdiv8
  have hpr : (Nat.choose (2 * (Nat.totient k + Nat.totient (n - k) / 8))
      (Nat.totient k + Nat.totient (n - k) / 8) +
      OMA.S_oeis_a236241.prime (Nat.totient k + Nat.totient (n - k) / 8)).Prime := by
    rw [htk, htnk]
    exact isGoodM_prime hgood
  have hg : OMA.S_oeis_a236241.Good n k := ⟨hdvd, hpr⟩
  unfold OMA.S_oeis_a236241.a
  rw [Finset.card_pos]
  exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hkpos, hklt⟩, hg⟩⟩

def checkChunk : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) → ℕ → Bool
  | [], _ => true
  | (k, fk, fnk) :: rest, n => checkRow n k fk fnk && checkChunk rest (n + 1)

theorem checkChunk_sound :
    ∀ (l : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (start : ℕ),
      checkChunk l start = true →
      ∀ n, start ≤ n → n < start + l.length → 0 < OMA.S_oeis_a236241.a n := by
  intro l
  induction l with
  | nil => intro start _ n h1 h2; simp at h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨k, fk, fnk⟩
    intro start h n h1 h2
    simp only [checkChunk, Bool.and_eq_true] at h
    by_cases heq : n = start
    · subst heq; exact checkRow_sound h.1
    · exact ih (start + 1) h.2 n (by omega) (by simp at h2; omega)

/-! ## Witness table for n = 20..160 in 8 chunks -/

def chunk0 : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(5, [(5, 1)], [(3, 1), (5, 1)]), (5, [(5, 1)], [(2, 4)]), (5, [(5, 1)], [(17, 1)]), (8, [(2, 3)], [(3, 1), (5, 1)]), (8, [(2, 3)], [(2, 4)]), (5, [(5, 1)], [(2, 2), (5, 1)]), (10, [(2, 1), (5, 1)], [(2, 4)]), (12, [(2, 2), (3, 1)], [(3, 1), (5, 1)]), (8, [(2, 3)], [(2, 2), (5, 1)]), (5, [(5, 1)], [(2, 3), (3, 1)]), (10, [(2, 1), (5, 1)], [(2, 2), (5, 1)]), (7, [(7, 1)], [(2, 3), (3, 1)]), (8, [(2, 3)], [(2, 3), (3, 1)]), (9, [(3, 2)], [(2, 3), (3, 1)]), (10, [(2, 1), (5, 1)], [(2, 3), (3, 1)]), (5, [(5, 1)], [(2, 1), (3, 1), (5, 1)]), (12, [(2, 2), (3, 1)], [(2, 3), (3, 1)]), (5, [(5, 1)], [(2, 5)]), (3, [(3, 1)], [(5, 1), (7, 1)]), (4, [(2, 2)], [(5, 1), (7, 1)])]
theorem chunk0_len : chunk0.length = 20 := rfl
theorem chunk0_ok : checkChunk chunk0 20 = true := rfl

def chunk1 : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(10, [(2, 1), (5, 1)], [(2, 1), (3, 1), (5, 1)]), (6, [(2, 1), (3, 1)], [(5, 1), (7, 1)]), (3, [(3, 1)], [(3, 1), (13, 1)]), (4, [(2, 2)], [(3, 1), (13, 1)]), (10, [(2, 1), (5, 1)], [(2, 1), (17, 1)]), (6, [(2, 1), (3, 1)], [(3, 1), (13, 1)]), (12, [(2, 2), (3, 1)], [(2, 1), (17, 1)]), (6, [(2, 1), (3, 1)], [(41, 1)]), (3, [(3, 1)], [(3, 2), (5, 1)]), (4, [(2, 2)], [(3, 2), (5, 1)]), (10, [(2, 1), (5, 1)], [(2, 3), (5, 1)]), (6, [(2, 1), (3, 1)], [(3, 2), (5, 1)]), (1, [], [(3, 1), (17, 1)]), (2, [(2, 1)], [(3, 1), (17, 1)]), (3, [(3, 1)], [(3, 1), (17, 1)]), (3, [(3, 1)], [(2, 2), (13, 1)]), (4, [(2, 2)], [(2, 2), (13, 1)]), (2, [(2, 1)], [(5, 1), (11, 1)]), (6, [(2, 1), (3, 1)], [(2, 2), (13, 1)]), (3, [(3, 1)], [(2, 3), (7, 1)])]
theorem chunk1_len : chunk1.length = 20 := rfl
theorem chunk1_ok : checkChunk chunk1 40 = true := rfl

def chunk2 : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(4, [(2, 2)], [(2, 3), (7, 1)]), (5, [(5, 1)], [(2, 3), (7, 1)]), (6, [(2, 1), (3, 1)], [(2, 3), (7, 1)]), (12, [(2, 2), (3, 1)], [(3, 1), (17, 1)]), (8, [(2, 3)], [(2, 3), (7, 1)]), (1, [], [(2, 6)]), (2, [(2, 1)], [(2, 6)]), (3, [(3, 1)], [(2, 6)]), (4, [(2, 2)], [(2, 6)]), (1, [], [(2, 2), (17, 1)]), (2, [(2, 1)], [(2, 2), (17, 1)]), (3, [(3, 1)], [(2, 2), (17, 1)]), (4, [(2, 2)], [(2, 2), (17, 1)]), (3, [(3, 1)], [(2, 1), (5, 1), (7, 1)]), (4, [(2, 2)], [(2, 1), (5, 1), (7, 1)]), (3, [(3, 1)], [(2, 3), (3, 2)]), (4, [(2, 2)], [(2, 3), (3, 2)]), (2, [(2, 1)], [(3, 1), (5, 2)]), (6, [(2, 1), (3, 1)], [(2, 3), (3, 2)]), (4, [(2, 2)], [(3, 1), (5, 2)])]
theorem chunk2_len : chunk2.length = 20 := rfl
theorem chunk2_ok : checkChunk chunk2 60 = true := rfl

def chunk3 : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(8, [(2, 3)], [(2, 3), (3, 2)]), (1, [], [(2, 4), (5, 1)]), (2, [(2, 1)], [(2, 4), (5, 1)]), (1, [], [(2, 1), (41, 1)]), (6, [(2, 1), (3, 1)], [(2, 1), (3, 1), (13, 1)]), (3, [(3, 1)], [(2, 1), (41, 1)]), (6, [(2, 1), (3, 1)], [(2, 4), (5, 1)]), (3, [(3, 1)], [(2, 2), (3, 1), (7, 1)]), (4, [(2, 2)], [(2, 2), (3, 1), (7, 1)]), (1, [], [(2, 3), (11, 1)]), (6, [(2, 1), (3, 1)], [(2, 2), (3, 1), (7, 1)]), (3, [(3, 1)], [(2, 3), (11, 1)]), (4, [(2, 2)], [(2, 3), (11, 1)]), (3, [(3, 1)], [(2, 1), (3, 2), (5, 1)]), (4, [(2, 2)], [(2, 1), (3, 2), (5, 1)]), (5, [(5, 1)], [(2, 1), (3, 2), (5, 1)]), (6, [(2, 1), (3, 1)], [(2, 1), (3, 2), (5, 1)]), (1, [], [(2, 5), (3, 1)]), (2, [(2, 1)], [(2, 5), (3, 1)]), (3, [(3, 1)], [(2, 5), (3, 1)])]
theorem chunk3_len : chunk3.length = 20 := rfl
theorem chunk3_ok : checkChunk chunk3 80 = true := rfl

def chunk4 : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(4, [(2, 2)], [(2, 5), (3, 1)]), (1, [], [(2, 2), (5, 2)]), (2, [(2, 1)], [(2, 2), (5, 2)]), (1, [], [(2, 1), (3, 1), (17, 1)]), (2, [(2, 1)], [(2, 1), (3, 1), (17, 1)]), (3, [(3, 1)], [(2, 1), (3, 1), (17, 1)]), (4, [(2, 2)], [(2, 1), (3, 1), (17, 1)]), (2, [(2, 1)], [(3, 1), (5, 1), (7, 1)]), (6, [(2, 1), (3, 1)], [(2, 1), (3, 1), (17, 1)]), (4, [(2, 2)], [(3, 1), (5, 1), (7, 1)]), (6, [(2, 1), (3, 1)], [(2, 3), (13, 1)]), (1, [], [(2, 1), (5, 1), (11, 1)]), (2, [(2, 1)], [(2, 1), (5, 1), (11, 1)]), (1, [], [(2, 4), (7, 1)]), (2, [(2, 1)], [(2, 4), (7, 1)]), (3, [(3, 1)], [(2, 4), (7, 1)]), (6, [(2, 1), (3, 1)], [(2, 1), (5, 1), (11, 1)]), (1, [], [(2, 2), (29, 1)]), (2, [(2, 1)], [(2, 2), (29, 1)]), (7, [(7, 1)], [(2, 4), (7, 1)])]
theorem chunk4_len : chunk4.length = 20 := rfl
theorem chunk4_ok : checkChunk chunk4 100 = true := rfl

def chunk5 : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(24, [(2, 3), (3, 1)], [(2, 5), (3, 1)]), (1, [], [(2, 3), (3, 1), (5, 1)]), (2, [(2, 1)], [(2, 3), (3, 1), (5, 1)]), (3, [(3, 1)], [(2, 3), (3, 1), (5, 1)]), (4, [(2, 2)], [(2, 3), (3, 1), (5, 1)]), (5, [(5, 1)], [(2, 3), (3, 1), (5, 1)]), (6, [(2, 1), (3, 1)], [(2, 3), (3, 1), (5, 1)]), (4, [(2, 2)], [(3, 1), (41, 1)]), (8, [(2, 3)], [(2, 3), (3, 1), (5, 1)]), (6, [(2, 1), (3, 1)], [(3, 1), (41, 1)]), (10, [(2, 1), (5, 1)], [(2, 3), (3, 1), (5, 1)]), (1, [], [(2, 1), (5, 1), (13, 1)]), (2, [(2, 1)], [(2, 1), (5, 1), (13, 1)]), (1, [], [(2, 2), (3, 1), (11, 1)]), (2, [(2, 1)], [(2, 2), (3, 1), (11, 1)]), (3, [(3, 1)], [(2, 2), (3, 1), (11, 1)]), (4, [(2, 2)], [(2, 2), (3, 1), (11, 1)]), (7, [(7, 1)], [(2, 1), (5, 1), (13, 1)]), (6, [(2, 1), (3, 1)], [(2, 2), (3, 1), (11, 1)]), (9, [(3, 2)], [(2, 1), (5, 1), (13, 1)])]
theorem chunk5_len : chunk5.length = 20 := rfl
theorem chunk5_ok : checkChunk chunk5 120 = true := rfl

def chunk6 : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(12, [(2, 2), (3, 1)], [(2, 7)]), (1, [], [(2, 2), (5, 1), (7, 1)]), (2, [(2, 1)], [(2, 2), (5, 1), (7, 1)]), (3, [(3, 1)], [(2, 2), (5, 1), (7, 1)]), (4, [(2, 2)], [(2, 2), (5, 1), (7, 1)]), (1, [], [(2, 4), (3, 2)]), (2, [(2, 1)], [(2, 4), (3, 2)]), (3, [(3, 1)], [(2, 4), (3, 2)]), (4, [(2, 2)], [(2, 4), (3, 2)]), (9, [(3, 2)], [(2, 2), (5, 1), (7, 1)]), (6, [(2, 1), (3, 1)], [(2, 4), (3, 2)]), (1, [], [(2, 1), (3, 1), (5, 2)]), (2, [(2, 1)], [(2, 1), (3, 1), (5, 2)]), (3, [(3, 1)], [(2, 1), (3, 1), (5, 2)]), (4, [(2, 2)], [(2, 1), (3, 1), (5, 2)]), (2, [(2, 1)], [(3, 2), (17, 1)]), (6, [(2, 1), (3, 1)], [(2, 1), (3, 1), (5, 2)]), (1, [], [(2, 2), (3, 1), (13, 1)]), (2, [(2, 1)], [(2, 2), (3, 1), (13, 1)]), (3, [(3, 1)], [(2, 2), (3, 1), (13, 1)])]
theorem chunk6_len : chunk6.length = 20 := rfl
theorem chunk6_ok : checkChunk chunk6 140 = true := rfl

def chunk7 : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(4, [(2, 2)], [(2, 2), (3, 1), (13, 1)])]
theorem chunk7_len : chunk7.length = 1 := rfl
theorem chunk7_ok : checkChunk chunk7 160 = true := rfl

theorem main_proof : OMA.R_oeis_a236241_R1.H1 := by
  intro n h1 h2
  by_cases hc0 : n ≤ 39
  · exact checkChunk_sound chunk0 20 chunk0_ok n (by omega) (by rw [chunk0_len]; omega)
  by_cases hc1 : n ≤ 59
  · exact checkChunk_sound chunk1 40 chunk1_ok n (by omega) (by rw [chunk1_len]; omega)
  by_cases hc2 : n ≤ 79
  · exact checkChunk_sound chunk2 60 chunk2_ok n (by omega) (by rw [chunk2_len]; omega)
  by_cases hc3 : n ≤ 99
  · exact checkChunk_sound chunk3 80 chunk3_ok n (by omega) (by rw [chunk3_len]; omega)
  by_cases hc4 : n ≤ 119
  · exact checkChunk_sound chunk4 100 chunk4_ok n (by omega) (by rw [chunk4_len]; omega)
  by_cases hc5 : n ≤ 139
  · exact checkChunk_sound chunk5 120 chunk5_ok n (by omega) (by rw [chunk5_len]; omega)
  by_cases hc6 : n ≤ 159
  · exact checkChunk_sound chunk6 140 chunk6_ok n (by omega) (by rw [chunk6_len]; omega)
  exact checkChunk_sound chunk7 160 chunk7_ok n (by omega) (by rw [chunk7_len]; omega)

end OdysseusA236241

theorem OMA.solution : OMA.R_oeis_a236241_R1.H1 := OdysseusA236241.main_proof
