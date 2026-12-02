import OMAReductions.R_oeis_a074636_R1

-- Step oeis-a074636.R1.H1: for 1 ≤ n ≤ 300 the sequence b(1) = n, b(k+1) = b(k) - ⌊k / b(k)⌋ reaches 0.
-- Method: while ⌊k / b(k)⌋ = q stays constant, b moves by -q per step; all the bounds that pin the quotient
-- are linear in the step count, so a run of any length is certified by checking its two endpoints (chk_mid).
-- The kernel then evaluates the jumps (123885 over all n; merged trajectories share checkpoints),
-- split into short checkpoint segments, each a separate small `decide +kernel`.

namespace JayA074636

open OMA.S_oeis_a074636

/-! ## One step of the recursion -/

theorem b_step (n k : ℕ) (hk : 1 ≤ k) :
    b n (k + 1) = b n k - Int.fdiv (k : ℤ) (b n k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [b.eq_3]
  push_cast
  rfl

/-- Floor division from two-sided bounds (either sign of the divisor). -/
theorem fdiv_of_bounds {m y q : ℤ}
    (h : (0 < y ∧ q * y ≤ m ∧ m < (q + 1) * y) ∨ (y < 0 ∧ m ≤ q * y ∧ (q + 1) * y < m)) :
    Int.fdiv m y = q := by
  rcases h with ⟨hy, h1, h2⟩ | ⟨hy, h1, h2⟩
  · rw [Int.fdiv_eq_ediv_of_nonneg _ hy.le, Int.ediv_eq_iff_of_pos hy]
    constructor <;> nlinarith
  · rw [← Int.neg_fdiv_neg, Int.fdiv_eq_ediv_of_nonneg _ (by omega : (0:ℤ) ≤ -y),
      Int.ediv_eq_iff_of_pos (by omega : (0:ℤ) < -y)]
    constructor <;> nlinarith

/-! ## A constant-quotient run, checked only at its two endpoints -/

/-- Endpoint check: with `q = ⌊k/x⌋`, the quotient stays `q` at index `k + s` too. -/
def chk (k : ℕ) (x q : ℤ) (s : ℕ) : Bool :=
  (decide (0 < x) && decide (0 < x - q * s) && decide (q * x ≤ k) && decide ((k : ℤ) < (q + 1) * x)
    && decide (q * (x - q * s) ≤ (k : ℤ) + s) && decide ((k : ℤ) + s < (q + 1) * (x - q * s))) ||
  (decide (x < 0) && decide (x - q * s < 0) && decide ((k : ℤ) ≤ q * x) && decide ((q + 1) * x < k)
    && decide ((k : ℤ) + s ≤ q * (x - q * s)) && decide ((q + 1) * (x - q * s) < (k : ℤ) + s))

/-- If the endpoint check passes, the quotient is `q` at every index `k + t`, `t ≤ s`
(all conditions are linear in `t`, so they hold between the endpoints). -/
theorem chk_mid (k : ℕ) (hk : 1 ≤ k) (x q : ℤ) (s : ℕ) (h : chk k x q s = true)
    (t : ℕ) (hts : t ≤ s) :
    Int.fdiv ((k : ℤ) + t) (x - q * t) = q := by
  have ht0 : (0 : ℤ) ≤ t := by positivity
  have hts' : (t : ℤ) ≤ s := by exact_mod_cast hts
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  simp only [chk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  apply fdiv_of_bounds
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ | ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  · left
    have hq : 0 ≤ q := by
      by_contra hq
      have hq' := lt_of_not_ge hq
      nlinarith
    have hp : 0 ≤ q * q + q + 1 := by nlinarith [sq_nonneg q]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left hts' hq]
    · nlinarith [mul_nonneg (mul_nonneg hq hq) ht0]
    · nlinarith [mul_nonneg (sub_nonneg.2 hts') hp]
  · right
    have hq : q < 0 := by
      by_contra hq
      have hq' := le_of_not_gt hq
      nlinarith
    have hp : 0 ≤ q * q + q + 1 := by nlinarith
    have hp2 : 0 ≤ q * q + 1 := by nlinarith [sq_nonneg q]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonpos_left hts' hq.le]
    · nlinarith [mul_nonneg (sub_nonneg.2 hts') hp2]
    · nlinarith [mul_nonneg ht0 hp]

theorem run_steps (n k : ℕ) (hk : 1 ≤ k) (x q : ℤ) (s : ℕ) (hx : b n k = x)
    (h : chk k x q s = true) : ∀ t, t ≤ s + 1 → b n (k + t) = x - q * t := by
  intro t
  induction t with
  | zero => intro _; simpa using hx
  | succ t ih =>
    intro ht
    have e := ih (by omega)
    rw [← Nat.add_assoc, b_step n (k + t) (by omega), e]
    have := chk_mid k hk x q s h t (by omega)
    push_cast at this ⊢
    rw [this]
    ring

/-! ## The fast jump and the fuel-bounded driver -/

/-- A guess for the run length; it is never trusted, `chk` re-verifies it. -/
def heur (k : ℕ) (x q : ℤ) : ℕ :=
  if 0 < x then
    (if q = 0 then (x - k - 1).toNat
     else min ((x - 1) / q).toNat (((q + 1) * x - k - 1) / (q * q + q + 1)).toNat)
  else
    (if q = 0 then 0 else min ((-x - 1) / (-q)).toNat ((q * x - k) / (q * q + 1)).toNat)

def jump (k : ℕ) (x : ℤ) : ℕ × ℤ :=
  if chk k x (Int.fdiv k x) (heur k x (Int.fdiv k x)) then
    (k + heur k x (Int.fdiv k x) + 1, x - Int.fdiv k x * (heur k x (Int.fdiv k x) + 1))
  else (k + 1, x - Int.fdiv k x)

theorem jump_ok (n k : ℕ) (hk : 1 ≤ k) (x : ℤ) (hx : b n k = x) :
    1 ≤ (jump k x).1 ∧ b n (jump k x).1 = (jump k x).2 := by
  unfold jump
  split_ifs with h
  · refine ⟨by omega, ?_⟩
    have := run_steps n k hk x _ _ hx h (heur k x (Int.fdiv k x) + 1) le_rfl
    simpa [Nat.add_assoc] using this
  · refine ⟨by omega, ?_⟩
    rw [b_step n k hk, hx]

/-- Apply `jump` up to `f` times, stopping once the value is `0`. -/
def iter : ℕ → ℕ → ℤ → ℕ × ℤ
  | 0, k, x => (k, x)
  | f + 1, k, x => if x = 0 then (k, x) else iter f (jump k x).1 (jump k x).2

theorem iter_ok (n : ℕ) : ∀ f k x, 1 ≤ k → b n k = x →
    1 ≤ (iter f k x).1 ∧ b n (iter f k x).1 = (iter f k x).2 := by
  intro f
  induction f with
  | zero => intro k x hk hx; exact ⟨hk, hx⟩
  | succ f ih =>
    intro k x hk hx
    by_cases h0 : x = 0
    · simp only [iter, h0, if_true]; exact ⟨hk, hx.trans h0⟩
    · simp only [iter, h0, if_false]
      obtain ⟨h1, h2⟩ := jump_ok n k hk x hx
      exact ih _ _ h1 h2

/-- From index `k` with value `x`, the sequence later hits `0`. -/
def Reach (k : ℕ) (x : ℤ) : Prop := ∀ n, b n k = x → ∃ k', 1 ≤ k' ∧ b n k' = 0

theorem reach_zero (k : ℕ) (hk : 1 ≤ k) : Reach k 0 := fun _ h => ⟨k, hk, h⟩

theorem reach_of (f k : ℕ) (x : ℤ) (k' : ℕ) (x' : ℤ) (hk : 1 ≤ k)
    (h : iter f k x = (k', x')) (hr : Reach k' x') : Reach k x := by
  intro n hx
  obtain ⟨h1, h2⟩ := iter_ok n f k x hk hx
  rw [h] at h1 h2
  exact hr n h2

/-! ## Checkpoint certificates (each segment is a separate small kernel computation) -/

theorem r1 : Reach 219038 (-3119) :=
  reach_of 1000 219038 (-3119) 223165 0 (by norm_num) (by decide +kernel) (reach_zero 223165 (by norm_num))

theorem r2 : Reach 204431 1883 :=
  reach_of 1000 204431 1883 219038 (-3119) (by norm_num) (by decide +kernel) r1

theorem r3 : Reach 199875 (-4219) :=
  reach_of 1000 199875 (-4219) 204431 1883 (by norm_num) (by decide +kernel) r2

theorem r4 : Reach 148913 (-4103) :=
  reach_of 1000 148913 (-4103) 199875 (-4219) (by norm_num) (by decide +kernel) r3

theorem r5 : Reach 145993 372 :=
  reach_of 1000 145993 372 148913 (-4103) (by norm_num) (by decide +kernel) r4

theorem r6 : Reach 107536 1702 :=
  reach_of 1000 107536 1702 145993 372 (by norm_num) (by decide +kernel) r5

theorem r7 : Reach 74006 2726 :=
  reach_of 1000 74006 2726 107536 1702 (by norm_num) (by decide +kernel) r6

theorem r8 : Reach 61239 (-11) :=
  reach_of 1000 61239 (-11) 74006 2726 (by norm_num) (by decide +kernel) r7

theorem r9 : Reach 39924 608 :=
  reach_of 1000 39924 608 61239 (-11) (by norm_num) (by decide +kernel) r8

theorem r10 : Reach 28140 285 :=
  reach_of 1000 28140 285 39924 608 (by norm_num) (by decide +kernel) r9

theorem r11 : Reach 9825 574 :=
  reach_of 1000 9825 574 28140 285 (by norm_num) (by decide +kernel) r10

theorem r12 : Reach 1 167 :=
  reach_of 729 1 167 9825 574 (by norm_num) (by decide +kernel) r11

theorem r13 : Reach 76723 1119 :=
  reach_of 1000 76723 1119 94330 0 (by norm_num) (by decide +kernel) (reach_zero 94330 (by norm_num))

theorem r14 : Reach 46569 9 :=
  reach_of 1000 46569 9 76723 1119 (by norm_num) (by decide +kernel) r13

theorem r15 : Reach 26650 (-1107) :=
  reach_of 1000 26650 (-1107) 46569 9 (by norm_num) (by decide +kernel) r14

theorem r16 : Reach 17966 367 :=
  reach_of 1000 17966 367 26650 (-1107) (by norm_num) (by decide +kernel) r15

theorem r17 : Reach 6633 89 :=
  reach_of 1000 6633 89 17966 367 (by norm_num) (by decide +kernel) r16

theorem r18 : Reach 1 222 :=
  reach_of 898 1 222 6633 89 (by norm_num) (by decide +kernel) r17

theorem r19 : Reach 44577 515 :=
  reach_of 1000 44577 515 61305 0 (by norm_num) (by decide +kernel) (reach_zero 61305 (by norm_num))

theorem r20 : Reach 19806 (-493) :=
  reach_of 1000 19806 (-493) 44577 515 (by norm_num) (by decide +kernel) r19

theorem r21 : Reach 13754 (-111) :=
  reach_of 1000 13754 (-111) 19806 (-493) (by norm_num) (by decide +kernel) r20

theorem r22 : Reach 4800 61 :=
  reach_of 1000 4800 61 13754 (-111) (by norm_num) (by decide +kernel) r21

theorem r23 : Reach 762 (-29) :=
  reach_of 1000 762 (-29) 4800 61 (by norm_num) (by decide +kernel) r22

theorem r24 : Reach 1 48 :=
  reach_of 171 1 48 762 (-29) (by norm_num) (by decide +kernel) r23

theorem r25 : Reach 1 59 :=
  reach_of 156 1 59 762 (-29) (by norm_num) (by decide +kernel) r23

theorem r26 : Reach 31445 (-1961) :=
  reach_of 1000 31445 (-1961) 38123 0 (by norm_num) (by decide +kernel) (reach_zero 38123 (by norm_num))

theorem r27 : Reach 13113 1639 :=
  reach_of 1000 13113 1639 31445 (-1961) (by norm_num) (by decide +kernel) r26

theorem r28 : Reach 130 64 :=
  reach_of 1000 130 64 13113 1639 (by norm_num) (by decide +kernel) r27

theorem r29 : Reach 1 97 :=
  reach_of 2 1 97 130 64 (by norm_num) (by decide +kernel) r28

theorem r30 : Reach 1 150 :=
  reach_of 948 1 150 13113 1639 (by norm_num) (by decide +kernel) r27

theorem r31 : Reach 7680 (-177) :=
  reach_of 1000 7680 (-177) 30901 0 (by norm_num) (by decide +kernel) (reach_zero 30901 (by norm_num))

theorem r32 : Reach 1293 103 :=
  reach_of 1000 1293 103 7680 (-177) (by norm_num) (by decide +kernel) r31

theorem r33 : Reach 1 254 :=
  reach_of 291 1 254 1293 103 (by norm_num) (by decide +kernel) r32

theorem r34 : Reach 9115 315 :=
  reach_of 1000 9115 315 21430 0 (by norm_num) (by decide +kernel) (reach_zero 21430 (by norm_num))

theorem r35 : Reach 1470 127 :=
  reach_of 1000 1470 127 9115 315 (by norm_num) (by decide +kernel) r34

theorem r36 : Reach 1 155 :=
  reach_of 286 1 155 1470 127 (by norm_num) (by decide +kernel) r35

theorem r37 : Reach 1 235 :=
  reach_of 282 1 235 1293 103 (by norm_num) (by decide +kernel) r32

theorem r38 : Reach 1 190 :=
  reach_of 269 1 190 1470 127 (by norm_num) (by decide +kernel) r35

theorem r39 : Reach 5696 (-4) :=
  reach_of 1000 5696 (-4) 15333 0 (by norm_num) (by decide +kernel) (reach_zero 15333 (by norm_num))

theorem r40 : Reach 1 58 :=
  reach_of 996 1 58 5696 (-4) (by norm_num) (by decide +kernel) r39

theorem r41 : Reach 1 61 :=
  reach_of 995 1 61 5696 (-4) (by norm_num) (by decide +kernel) r39

theorem r42 : Reach 1 86 :=
  reach_of 983 1 86 5696 (-4) (by norm_num) (by decide +kernel) r39

theorem r43 : Reach 1 96 :=
  reach_of 965 1 96 5696 (-4) (by norm_num) (by decide +kernel) r39

theorem r44 : Reach 1 148 :=
  reach_of 955 1 148 5696 (-4) (by norm_num) (by decide +kernel) r39

theorem r45 : Reach 1 158 :=
  reach_of 948 1 158 5696 (-4) (by norm_num) (by decide +kernel) r39

theorem r46 : Reach 1 156 :=
  reach_of 944 1 156 5696 (-4) (by norm_num) (by decide +kernel) r39

theorem r47 : Reach 1 176 :=
  reach_of 938 1 176 5696 (-4) (by norm_num) (by decide +kernel) r39

theorem r48 : Reach 3426 (-32) :=
  reach_of 1000 3426 (-32) 10782 0 (by norm_num) (by decide +kernel) (reach_zero 10782 (by norm_num))

theorem r49 : Reach 1 207 :=
  reach_of 624 1 207 3426 (-32) (by norm_num) (by decide +kernel) r48

theorem r50 : Reach 1 117 :=
  reach_of 599 1 117 3426 (-32) (by norm_num) (by decide +kernel) r48

theorem r51 : Reach 1 118 :=
  reach_of 586 1 118 3426 (-32) (by norm_num) (by decide +kernel) r48

theorem r52 : Reach 1 264 :=
  reach_of 564 1 264 3426 (-32) (by norm_num) (by decide +kernel) r48

theorem r53 : Reach 1 211 :=
  reach_of 562 1 211 3426 (-32) (by norm_num) (by decide +kernel) r48

theorem r54 : Reach 1408 122 :=
  reach_of 1000 1408 122 5599 0 (by norm_num) (by decide +kernel) (reach_zero 5599 (by norm_num))

theorem r55 : Reach 1 251 :=
  reach_of 340 1 251 1408 122 (by norm_num) (by decide +kernel) r54

theorem r56 : Reach 1 214 :=
  reach_of 315 1 214 1408 122 (by norm_num) (by decide +kernel) r54

theorem r57 : Reach 1828 (-94) :=
  reach_of 1000 1828 (-94) 12089 0 (by norm_num) (by decide +kernel) (reach_zero 12089 (by norm_num))

theorem r58 : Reach 1 265 :=
  reach_of 291 1 265 1828 (-94) (by norm_num) (by decide +kernel) r57

theorem r59 : Reach 1367 (-44) :=
  reach_of 1000 1367 (-44) 14526 0 (by norm_num) (by decide +kernel) (reach_zero 14526 (by norm_num))

theorem r60 : Reach 1 132 :=
  reach_of 289 1 132 1367 (-44) (by norm_num) (by decide +kernel) r59

theorem r61 : Reach 1 269 :=
  reach_of 285 1 269 1828 (-94) (by norm_num) (by decide +kernel) r57

theorem r62 : Reach 1 272 :=
  reach_of 285 1 272 1367 (-44) (by norm_num) (by decide +kernel) r59

theorem r63 : Reach 1 282 :=
  reach_of 266 1 282 1828 (-94) (by norm_num) (by decide +kernel) r57

theorem r64 : Reach 1 234 :=
  reach_of 262 1 234 1367 (-44) (by norm_num) (by decide +kernel) r59

theorem r65 : Reach 1450 (-285) :=
  reach_of 1000 1450 (-285) 7387 0 (by norm_num) (by decide +kernel) (reach_zero 7387 (by norm_num))

theorem r66 : Reach 1 149 :=
  reach_of 252 1 149 1450 (-285) (by norm_num) (by decide +kernel) r65

theorem r67 : Reach 1 242 :=
  reach_of 228 1 242 1450 (-285) (by norm_num) (by decide +kernel) r65

theorem r68 : Reach 1 277 :=
  reach_of 228 1 277 1367 (-44) (by norm_num) (by decide +kernel) r59

theorem r69 : Reach 1 276 :=
  reach_of 218 1 276 1450 (-285) (by norm_num) (by decide +kernel) r65

theorem r70 : Reach 1 262 :=
  reach_of 195 1 262 1450 (-285) (by norm_num) (by decide +kernel) r65

theorem r71 : Reach 1615 178 :=
  reach_of 1000 1615 178 10337 0 (by norm_num) (by decide +kernel) (reach_zero 10337 (by norm_num))

theorem r72 : Reach 1 278 :=
  reach_of 115 1 278 1615 178 (by norm_num) (by decide +kernel) r71

theorem r73 : Reach 1012 251 :=
  reach_of 1000 1012 251 7387 0 (by norm_num) (by decide +kernel) (reach_zero 7387 (by norm_num))

theorem r74 : Reach 1 227 :=
  reach_of 113 1 227 1012 251 (by norm_num) (by decide +kernel) r73

theorem r75 : Reach 1 291 :=
  reach_of 908 1 291 5603 0 (by norm_num) (by decide +kernel) (reach_zero 5603 (by norm_num))

theorem r76 : Reach 1 232 :=
  reach_of 876 1 232 4776 0 (by norm_num) (by decide +kernel) (reach_zero 4776 (by norm_num))

theorem r77 : Reach 1 289 :=
  reach_of 786 1 289 5580 0 (by norm_num) (by decide +kernel) (reach_zero 5580 (by norm_num))

theorem r78 : Reach 1 74 :=
  reach_of 784 1 74 6621 0 (by norm_num) (by decide +kernel) (reach_zero 6621 (by norm_num))

theorem r79 : Reach 1 173 :=
  reach_of 763 1 173 6621 0 (by norm_num) (by decide +kernel) (reach_zero 6621 (by norm_num))

theorem r80 : Reach 1 178 :=
  reach_of 743 1 178 6621 0 (by norm_num) (by decide +kernel) (reach_zero 6621 (by norm_num))

theorem r81 : Reach 1 266 :=
  reach_of 666 1 266 7727 0 (by norm_num) (by decide +kernel) (reach_zero 7727 (by norm_num))

theorem r82 : Reach 1 203 :=
  reach_of 605 1 203 4694 0 (by norm_num) (by decide +kernel) (reach_zero 4694 (by norm_num))

theorem r83 : Reach 1 245 :=
  reach_of 581 1 245 3743 0 (by norm_num) (by decide +kernel) (reach_zero 3743 (by norm_num))

theorem r84 : Reach 1 141 :=
  reach_of 567 1 141 3028 0 (by norm_num) (by decide +kernel) (reach_zero 3028 (by norm_num))

theorem r85 : Reach 1 34 :=
  reach_of 516 1 34 2546 0 (by norm_num) (by decide +kernel) (reach_zero 2546 (by norm_num))

theorem r86 : Reach 1 288 :=
  reach_of 503 1 288 2501 0 (by norm_num) (by decide +kernel) (reach_zero 2501 (by norm_num))

theorem r87 : Reach 1 281 :=
  reach_of 498 1 281 3028 0 (by norm_num) (by decide +kernel) (reach_zero 3028 (by norm_num))

theorem r88 : Reach 1 69 :=
  reach_of 494 1 69 2546 0 (by norm_num) (by decide +kernel) (reach_zero 2546 (by norm_num))

theorem r89 : Reach 1 109 :=
  reach_of 483 1 109 2546 0 (by norm_num) (by decide +kernel) (reach_zero 2546 (by norm_num))

theorem r90 : Reach 1 119 :=
  reach_of 470 1 119 2546 0 (by norm_num) (by decide +kernel) (reach_zero 2546 (by norm_num))

theorem r91 : Reach 1 120 :=
  reach_of 469 1 120 2546 0 (by norm_num) (by decide +kernel) (reach_zero 2546 (by norm_num))

theorem r92 : Reach 1 87 :=
  reach_of 468 1 87 3638 0 (by norm_num) (by decide +kernel) (reach_zero 3638 (by norm_num))

theorem r93 : Reach 1 133 :=
  reach_of 460 1 133 3638 0 (by norm_num) (by decide +kernel) (reach_zero 3638 (by norm_num))

theorem r94 : Reach 1 183 :=
  reach_of 460 1 183 2546 0 (by norm_num) (by decide +kernel) (reach_zero 2546 (by norm_num))

theorem r95 : Reach 1 110 :=
  reach_of 459 1 110 2573 0 (by norm_num) (by decide +kernel) (reach_zero 2573 (by norm_num))

theorem r96 : Reach 1 168 :=
  reach_of 450 1 168 2573 0 (by norm_num) (by decide +kernel) (reach_zero 2573 (by norm_num))

theorem r97 : Reach 1 184 :=
  reach_of 422 1 184 2573 0 (by norm_num) (by decide +kernel) (reach_zero 2573 (by norm_num))

theorem r98 : Reach 1 243 :=
  reach_of 415 1 243 1867 0 (by norm_num) (by decide +kernel) (reach_zero 1867 (by norm_num))

theorem r99 : Reach 1 257 :=
  reach_of 410 1 257 3788 0 (by norm_num) (by decide +kernel) (reach_zero 3788 (by norm_num))

theorem r100 : Reach 1 208 :=
  reach_of 382 1 208 2401 0 (by norm_num) (by decide +kernel) (reach_zero 2401 (by norm_num))

theorem r101 : Reach 1 196 :=
  reach_of 374 1 196 2401 0 (by norm_num) (by decide +kernel) (reach_zero 2401 (by norm_num))

theorem r102 : Reach 1 57 :=
  reach_of 366 1 57 1245 0 (by norm_num) (by decide +kernel) (reach_zero 1245 (by norm_num))

theorem r103 : Reach 1 80 :=
  reach_of 362 1 80 1245 0 (by norm_num) (by decide +kernel) (reach_zero 1245 (by norm_num))

theorem r104 : Reach 1 237 :=
  reach_of 355 1 237 2401 0 (by norm_num) (by decide +kernel) (reach_zero 2401 (by norm_num))

theorem r105 : Reach 1 105 :=
  reach_of 348 1 105 1245 0 (by norm_num) (by decide +kernel) (reach_zero 1245 (by norm_num))

theorem r106 : Reach 1 111 :=
  reach_of 348 1 111 1245 0 (by norm_num) (by decide +kernel) (reach_zero 1245 (by norm_num))

theorem r107 : Reach 1 93 :=
  reach_of 346 1 93 1245 0 (by norm_num) (by decide +kernel) (reach_zero 1245 (by norm_num))

theorem r108 : Reach 1 126 :=
  reach_of 336 1 126 1245 0 (by norm_num) (by decide +kernel) (reach_zero 1245 (by norm_num))

theorem r109 : Reach 1 290 :=
  reach_of 336 1 290 2546 0 (by norm_num) (by decide +kernel) (reach_zero 2546 (by norm_num))

theorem r110 : Reach 1 70 :=
  reach_of 334 1 70 1758 0 (by norm_num) (by decide +kernel) (reach_zero 1758 (by norm_num))

theorem r111 : Reach 1 140 :=
  reach_of 334 1 140 1758 0 (by norm_num) (by decide +kernel) (reach_zero 1758 (by norm_num))

theorem r112 : Reach 1 244 :=
  reach_of 332 1 244 2133 0 (by norm_num) (by decide +kernel) (reach_zero 2133 (by norm_num))

theorem r113 : Reach 1 224 :=
  reach_of 319 1 224 2044 0 (by norm_num) (by decide +kernel) (reach_zero 2044 (by norm_num))

theorem r114 : Reach 1 82 :=
  reach_of 317 1 82 1769 0 (by norm_num) (by decide +kernel) (reach_zero 1769 (by norm_num))

theorem r115 : Reach 1 89 :=
  reach_of 315 1 89 1941 0 (by norm_num) (by decide +kernel) (reach_zero 1941 (by norm_num))

theorem r116 : Reach 1 146 :=
  reach_of 313 1 146 1078 0 (by norm_num) (by decide +kernel) (reach_zero 1078 (by norm_num))

theorem r117 : Reach 1 260 :=
  reach_of 309 1 260 1690 0 (by norm_num) (by decide +kernel) (reach_zero 1690 (by norm_num))

theorem r118 : Reach 1 169 :=
  reach_of 304 1 169 1758 0 (by norm_num) (by decide +kernel) (reach_zero 1758 (by norm_num))

theorem r119 : Reach 1 286 :=
  reach_of 304 1 286 1078 0 (by norm_num) (by decide +kernel) (reach_zero 1078 (by norm_num))

theorem r120 : Reach 1 279 :=
  reach_of 294 1 279 2030 0 (by norm_num) (by decide +kernel) (reach_zero 2030 (by norm_num))

theorem r121 : Reach 1 189 :=
  reach_of 291 1 189 1758 0 (by norm_num) (by decide +kernel) (reach_zero 1758 (by norm_num))

theorem r122 : Reach 1 170 :=
  reach_of 290 1 170 1078 0 (by norm_num) (by decide +kernel) (reach_zero 1078 (by norm_num))

theorem r123 : Reach 1 274 :=
  reach_of 290 1 274 2776 0 (by norm_num) (by decide +kernel) (reach_zero 2776 (by norm_num))

theorem r124 : Reach 1 188 :=
  reach_of 287 1 188 904 0 (by norm_num) (by decide +kernel) (reach_zero 904 (by norm_num))

theorem r125 : Reach 1 249 :=
  reach_of 285 1 249 1519 0 (by norm_num) (by decide +kernel) (reach_zero 1519 (by norm_num))

theorem r126 : Reach 1 166 :=
  reach_of 284 1 166 1769 0 (by norm_num) (by decide +kernel) (reach_zero 1769 (by norm_num))

theorem r127 : Reach 1 250 :=
  reach_of 280 1 250 1769 0 (by norm_num) (by decide +kernel) (reach_zero 1769 (by norm_num))

theorem r128 : Reach 1 253 :=
  reach_of 274 1 253 1769 0 (by norm_num) (by decide +kernel) (reach_zero 1769 (by norm_num))

theorem r129 : Reach 1 38 :=
  reach_of 270 1 38 904 0 (by norm_num) (by decide +kernel) (reach_zero 904 (by norm_num))

theorem r130 : Reach 1 216 :=
  reach_of 269 1 216 1758 0 (by norm_num) (by decide +kernel) (reach_zero 1758 (by norm_num))

theorem r131 : Reach 1 230 :=
  reach_of 268 1 230 1233 0 (by norm_num) (by decide +kernel) (reach_zero 1233 (by norm_num))

theorem r132 : Reach 1 64 :=
  reach_of 262 1 64 717 0 (by norm_num) (by decide +kernel) (reach_zero 717 (by norm_num))

theorem r133 : Reach 1 40 :=
  reach_of 250 1 40 904 0 (by norm_num) (by decide +kernel) (reach_zero 904 (by norm_num))

theorem r134 : Reach 1 63 :=
  reach_of 250 1 63 904 0 (by norm_num) (by decide +kernel) (reach_zero 904 (by norm_num))

theorem r135 : Reach 1 62 :=
  reach_of 244 1 62 904 0 (by norm_num) (by decide +kernel) (reach_zero 904 (by norm_num))

theorem r136 : Reach 1 229 :=
  reach_of 239 1 229 1111 0 (by norm_num) (by decide +kernel) (reach_zero 1111 (by norm_num))

theorem r137 : Reach 1 215 :=
  reach_of 238 1 215 1711 0 (by norm_num) (by decide +kernel) (reach_zero 1711 (by norm_num))

theorem r138 : Reach 1 104 :=
  reach_of 231 1 104 1305 0 (by norm_num) (by decide +kernel) (reach_zero 1305 (by norm_num))

theorem r139 : Reach 1 127 :=
  reach_of 228 1 127 717 0 (by norm_num) (by decide +kernel) (reach_zero 717 (by norm_num))

theorem r140 : Reach 1 186 :=
  reach_of 219 1 186 1519 0 (by norm_num) (by decide +kernel) (reach_zero 1519 (by norm_num))

theorem r141 : Reach 1 107 :=
  reach_of 217 1 107 1175 0 (by norm_num) (by decide +kernel) (reach_zero 1175 (by norm_num))

theorem r142 : Reach 1 171 :=
  reach_of 210 1 171 1305 0 (by norm_num) (by decide +kernel) (reach_zero 1305 (by norm_num))

theorem r143 : Reach 1 163 :=
  reach_of 208 1 163 1175 0 (by norm_num) (by decide +kernel) (reach_zero 1175 (by norm_num))

theorem r144 : Reach 1 137 :=
  reach_of 207 1 137 904 0 (by norm_num) (by decide +kernel) (reach_zero 904 (by norm_num))

theorem r145 : Reach 1 194 :=
  reach_of 207 1 194 1711 0 (by norm_num) (by decide +kernel) (reach_zero 1711 (by norm_num))

theorem r146 : Reach 1 298 :=
  reach_of 205 1 298 1078 0 (by norm_num) (by decide +kernel) (reach_zero 1078 (by norm_num))

theorem r147 : Reach 1 219 :=
  reach_of 187 1 219 904 0 (by norm_num) (by decide +kernel) (reach_zero 904 (by norm_num))

theorem r148 : Reach 1 241 :=
  reach_of 186 1 241 717 0 (by norm_num) (by decide +kernel) (reach_zero 717 (by norm_num))

theorem r149 : Reach 1 270 :=
  reach_of 186 1 270 988 0 (by norm_num) (by decide +kernel) (reach_zero 988 (by norm_num))

theorem r150 : Reach 1 252 :=
  reach_of 174 1 252 904 0 (by norm_num) (by decide +kernel) (reach_zero 904 (by norm_num))

theorem r151 : Reach 1 258 :=
  reach_of 172 1 258 1711 0 (by norm_num) (by decide +kernel) (reach_zero 1711 (by norm_num))

theorem r152 : Reach 1 192 :=
  reach_of 168 1 192 735 0 (by norm_num) (by decide +kernel) (reach_zero 735 (by norm_num))

theorem r153 : Reach 1 223 :=
  reach_of 166 1 223 832 0 (by norm_num) (by decide +kernel) (reach_zero 832 (by norm_num))

theorem r154 : Reach 1 161 :=
  reach_of 160 1 161 671 0 (by norm_num) (by decide +kernel) (reach_zero 671 (by norm_num))

theorem r155 : Reach 1 199 :=
  reach_of 160 1 199 735 0 (by norm_num) (by decide +kernel) (reach_zero 735 (by norm_num))

theorem r156 : Reach 1 283 :=
  reach_of 150 1 283 1044 0 (by norm_num) (by decide +kernel) (reach_zero 1044 (by norm_num))

theorem r157 : Reach 1 213 :=
  reach_of 147 1 213 629 0 (by norm_num) (by decide +kernel) (reach_zero 629 (by norm_num))

theorem r158 : Reach 1 236 :=
  reach_of 137 1 236 932 0 (by norm_num) (by decide +kernel) (reach_zero 932 (by norm_num))

theorem r159 : Reach 1 29 :=
  reach_of 135 1 29 323 0 (by norm_num) (by decide +kernel) (reach_zero 323 (by norm_num))

theorem r160 : Reach 1 68 :=
  reach_of 131 1 68 401 0 (by norm_num) (by decide +kernel) (reach_zero 401 (by norm_num))

theorem r161 : Reach 1 45 :=
  reach_of 129 1 45 323 0 (by norm_num) (by decide +kernel) (reach_zero 323 (by norm_num))

theorem r162 : Reach 1 124 :=
  reach_of 129 1 124 455 0 (by norm_num) (by decide +kernel) (reach_zero 455 (by norm_num))

theorem r163 : Reach 1 295 :=
  reach_of 128 1 295 1189 0 (by norm_num) (by decide +kernel) (reach_zero 1189 (by norm_num))

theorem r164 : Reach 1 191 :=
  reach_of 127 1 191 605 0 (by norm_num) (by decide +kernel) (reach_zero 605 (by norm_num))

theorem r165 : Reach 1 247 :=
  reach_of 125 1 247 956 0 (by norm_num) (by decide +kernel) (reach_zero 956 (by norm_num))

theorem r166 : Reach 1 135 :=
  reach_of 122 1 135 455 0 (by norm_num) (by decide +kernel) (reach_zero 455 (by norm_num))

theorem r167 : Reach 1 157 :=
  reach_of 121 1 157 602 0 (by norm_num) (by decide +kernel) (reach_zero 602 (by norm_num))

theorem r168 : Reach 1 209 :=
  reach_of 120 1 209 747 0 (by norm_num) (by decide +kernel) (reach_zero 747 (by norm_num))

theorem r169 : Reach 1 103 :=
  reach_of 117 1 103 718 0 (by norm_num) (by decide +kernel) (reach_zero 718 (by norm_num))

theorem r170 : Reach 1 130 :=
  reach_of 117 1 130 627 0 (by norm_num) (by decide +kernel) (reach_zero 627 (by norm_num))

theorem r171 : Reach 1 98 :=
  reach_of 115 1 98 627 0 (by norm_num) (by decide +kernel) (reach_zero 627 (by norm_num))

theorem r172 : Reach 1 231 :=
  reach_of 115 1 231 604 0 (by norm_num) (by decide +kernel) (reach_zero 604 (by norm_num))

theorem r173 : Reach 1 121 :=
  reach_of 113 1 121 401 0 (by norm_num) (by decide +kernel) (reach_zero 401 (by norm_num))

theorem r174 : Reach 1 113 :=
  reach_of 102 1 113 542 0 (by norm_num) (by decide +kernel) (reach_zero 542 (by norm_num))

theorem r175 : Reach 1 20 :=
  reach_of 101 1 20 286 0 (by norm_num) (by decide +kernel) (reach_zero 286 (by norm_num))

theorem r176 : Reach 1 206 :=
  reach_of 99 1 206 605 0 (by norm_num) (by decide +kernel) (reach_zero 605 (by norm_num))

theorem r177 : Reach 1 159 :=
  reach_of 97 1 159 627 0 (by norm_num) (by decide +kernel) (reach_zero 627 (by norm_num))

theorem r178 : Reach 1 75 :=
  reach_of 95 1 75 286 0 (by norm_num) (by decide +kernel) (reach_zero 286 (by norm_num))

theorem r179 : Reach 1 90 :=
  reach_of 95 1 90 357 0 (by norm_num) (by decide +kernel) (reach_zero 357 (by norm_num))

theorem r180 : Reach 1 17 :=
  reach_of 91 1 17 286 0 (by norm_num) (by decide +kernel) (reach_zero 286 (by norm_num))

theorem r181 : Reach 1 84 :=
  reach_of 91 1 84 357 0 (by norm_num) (by decide +kernel) (reach_zero 357 (by norm_num))

theorem r182 : Reach 1 94 :=
  reach_of 89 1 94 357 0 (by norm_num) (by decide +kernel) (reach_zero 357 (by norm_num))

theorem r183 : Reach 1 296 :=
  reach_of 88 1 296 530 0 (by norm_num) (by decide +kernel) (reach_zero 530 (by norm_num))

theorem r184 : Reach 1 115 :=
  reach_of 87 1 115 512 0 (by norm_num) (by decide +kernel) (reach_zero 512 (by norm_num))

theorem r185 : Reach 1 217 :=
  reach_of 87 1 217 466 0 (by norm_num) (by decide +kernel) (reach_zero 466 (by norm_num))

theorem r186 : Reach 1 50 :=
  reach_of 85 1 50 286 0 (by norm_num) (by decide +kernel) (reach_zero 286 (by norm_num))

theorem r187 : Reach 1 152 :=
  reach_of 84 1 152 694 0 (by norm_num) (by decide +kernel) (reach_zero 694 (by norm_num))

theorem r188 : Reach 1 32 :=
  reach_of 82 1 32 286 0 (by norm_num) (by decide +kernel) (reach_zero 286 (by norm_num))

theorem r189 : Reach 1 8 :=
  reach_of 81 1 8 204 0 (by norm_num) (by decide +kernel) (reach_zero 204 (by norm_num))

theorem r190 : Reach 1 165 :=
  reach_of 81 1 165 559 0 (by norm_num) (by decide +kernel) (reach_zero 559 (by norm_num))

theorem r191 : Reach 1 182 :=
  reach_of 80 1 182 511 0 (by norm_num) (by decide +kernel) (reach_zero 511 (by norm_num))

theorem r192 : Reach 1 275 :=
  reach_of 79 1 275 524 0 (by norm_num) (by decide +kernel) (reach_zero 524 (by norm_num))

theorem r193 : Reach 1 77 :=
  reach_of 78 1 77 286 0 (by norm_num) (by decide +kernel) (reach_zero 286 (by norm_num))

theorem r194 : Reach 1 13 :=
  reach_of 77 1 13 204 0 (by norm_num) (by decide +kernel) (reach_zero 204 (by norm_num))

theorem r195 : Reach 1 164 :=
  reach_of 77 1 164 503 0 (by norm_num) (by decide +kernel) (reach_zero 503 (by norm_num))

theorem r196 : Reach 1 177 :=
  reach_of 76 1 177 434 0 (by norm_num) (by decide +kernel) (reach_zero 434 (by norm_num))

theorem r197 : Reach 1 51 :=
  reach_of 75 1 51 286 0 (by norm_num) (by decide +kernel) (reach_zero 286 (by norm_num))

theorem r198 : Reach 1 114 :=
  reach_of 75 1 114 542 0 (by norm_num) (by decide +kernel) (reach_zero 542 (by norm_num))

theorem r199 : Reach 1 99 :=
  reach_of 73 1 99 323 0 (by norm_num) (by decide +kernel) (reach_zero 323 (by norm_num))

theorem r200 : Reach 1 300 :=
  reach_of 72 1 300 527 0 (by norm_num) (by decide +kernel) (reach_zero 527 (by norm_num))

theorem r201 : Reach 1 23 :=
  reach_of 70 1 23 204 0 (by norm_num) (by decide +kernel) (reach_zero 204 (by norm_num))

theorem r202 : Reach 1 101 :=
  reach_of 70 1 101 323 0 (by norm_num) (by decide +kernel) (reach_zero 323 (by norm_num))

theorem r203 : Reach 1 233 :=
  reach_of 70 1 233 541 0 (by norm_num) (by decide +kernel) (reach_zero 541 (by norm_num))

theorem r204 : Reach 1 263 :=
  reach_of 70 1 263 602 0 (by norm_num) (by decide +kernel) (reach_zero 602 (by norm_num))

theorem r205 : Reach 1 271 :=
  reach_of 69 1 271 524 0 (by norm_num) (by decide +kernel) (reach_zero 524 (by norm_num))

theorem r206 : Reach 1 284 :=
  reach_of 69 1 284 810 0 (by norm_num) (by decide +kernel) (reach_zero 810 (by norm_num))

theorem r207 : Reach 1 238 :=
  reach_of 68 1 238 694 0 (by norm_num) (by decide +kernel) (reach_zero 694 (by norm_num))

theorem r208 : Reach 1 46 :=
  reach_of 67 1 46 230 0 (by norm_num) (by decide +kernel) (reach_zero 230 (by norm_num))

theorem r209 : Reach 1 100 :=
  reach_of 65 1 100 228 0 (by norm_num) (by decide +kernel) (reach_zero 228 (by norm_num))

theorem r210 : Reach 1 131 :=
  reach_of 65 1 131 520 0 (by norm_num) (by decide +kernel) (reach_zero 520 (by norm_num))

theorem r211 : Reach 1 14 :=
  reach_of 64 1 14 176 0 (by norm_num) (by decide +kernel) (reach_zero 176 (by norm_num))

theorem r212 : Reach 1 83 :=
  reach_of 63 1 83 286 0 (by norm_num) (by decide +kernel) (reach_zero 286 (by norm_num))

theorem r213 : Reach 1 200 :=
  reach_of 63 1 200 423 0 (by norm_num) (by decide +kernel) (reach_zero 423 (by norm_num))

theorem r214 : Reach 1 225 :=
  reach_of 63 1 225 455 0 (by norm_num) (by decide +kernel) (reach_zero 455 (by norm_num))

theorem r215 : Reach 1 248 :=
  reach_of 63 1 248 484 0 (by norm_num) (by decide +kernel) (reach_zero 484 (by norm_num))

theorem r216 : Reach 1 180 :=
  reach_of 62 1 180 466 0 (by norm_num) (by decide +kernel) (reach_zero 466 (by norm_num))

theorem r217 : Reach 1 201 :=
  reach_of 62 1 201 680 0 (by norm_num) (by decide +kernel) (reach_zero 680 (by norm_num))

theorem r218 : Reach 1 268 :=
  reach_of 62 1 268 602 0 (by norm_num) (by decide +kernel) (reach_zero 602 (by norm_num))

theorem r219 : Reach 1 122 :=
  reach_of 61 1 122 286 0 (by norm_num) (by decide +kernel) (reach_zero 286 (by norm_num))

theorem r220 : Reach 1 205 :=
  reach_of 61 1 205 512 0 (by norm_num) (by decide +kernel) (reach_zero 512 (by norm_num))

theorem r221 : Reach 1 42 :=
  reach_of 60 1 42 204 0 (by norm_num) (by decide +kernel) (reach_zero 204 (by norm_num))

theorem r222 : Reach 1 44 :=
  reach_of 57 1 44 204 0 (by norm_num) (by decide +kernel) (reach_zero 204 (by norm_num))

theorem r223 : Reach 1 297 :=
  reach_of 57 1 297 511 0 (by norm_num) (by decide +kernel) (reach_zero 511 (by norm_num))

theorem r224 : Reach 1 4 :=
  reach_of 56 1 4 100 0 (by norm_num) (by decide +kernel) (reach_zero 100 (by norm_num))

theorem r225 : Reach 1 185 :=
  reach_of 56 1 185 468 0 (by norm_num) (by decide +kernel) (reach_zero 468 (by norm_num))

theorem r226 : Reach 1 210 :=
  reach_of 56 1 210 387 0 (by norm_num) (by decide +kernel) (reach_zero 387 (by norm_num))

theorem r227 : Reach 1 256 :=
  reach_of 56 1 256 559 0 (by norm_num) (by decide +kernel) (reach_zero 559 (by norm_num))

theorem r228 : Reach 1 49 :=
  reach_of 55 1 49 160 0 (by norm_num) (by decide +kernel) (reach_zero 160 (by norm_num))

theorem r229 : Reach 1 125 :=
  reach_of 54 1 125 323 0 (by norm_num) (by decide +kernel) (reach_zero 323 (by norm_num))

theorem r230 : Reach 1 162 :=
  reach_of 54 1 162 323 0 (by norm_num) (by decide +kernel) (reach_zero 323 (by norm_num))

theorem r231 : Reach 1 280 :=
  reach_of 54 1 280 832 0 (by norm_num) (by decide +kernel) (reach_zero 832 (by norm_num))

theorem r232 : Reach 1 7 :=
  reach_of 53 1 7 100 0 (by norm_num) (by decide +kernel) (reach_zero 100 (by norm_num))

theorem r233 : Reach 1 136 :=
  reach_of 53 1 136 315 0 (by norm_num) (by decide +kernel) (reach_zero 315 (by norm_num))

theorem r234 : Reach 1 143 :=
  reach_of 53 1 143 290 0 (by norm_num) (by decide +kernel) (reach_zero 290 (by norm_num))

theorem r235 : Reach 1 273 :=
  reach_of 52 1 273 503 0 (by norm_num) (by decide +kernel) (reach_zero 503 (by norm_num))

theorem r236 : Reach 1 9 :=
  reach_of 51 1 9 171 0 (by norm_num) (by decide +kernel) (reach_zero 171 (by norm_num))

theorem r237 : Reach 1 145 :=
  reach_of 51 1 145 366 0 (by norm_num) (by decide +kernel) (reach_zero 366 (by norm_num))

theorem r238 : Reach 1 202 :=
  reach_of 51 1 202 401 0 (by norm_num) (by decide +kernel) (reach_zero 401 (by norm_num))

theorem r239 : Reach 1 123 :=
  reach_of 50 1 123 239 0 (by norm_num) (by decide +kernel) (reach_zero 239 (by norm_num))

theorem r240 : Reach 1 261 :=
  reach_of 50 1 261 559 0 (by norm_num) (by decide +kernel) (reach_zero 559 (by norm_num))

theorem r241 : Reach 1 287 :=
  reach_of 50 1 287 718 0 (by norm_num) (by decide +kernel) (reach_zero 718 (by norm_num))

theorem r242 : Reach 1 102 :=
  reach_of 48 1 102 230 0 (by norm_num) (by decide +kernel) (reach_zero 230 (by norm_num))

theorem r243 : Reach 1 39 :=
  reach_of 47 1 39 176 0 (by norm_num) (by decide +kernel) (reach_zero 176 (by norm_num))

theorem r244 : Reach 1 147 :=
  reach_of 46 1 147 286 0 (by norm_num) (by decide +kernel) (reach_zero 286 (by norm_num))

theorem r245 : Reach 1 193 :=
  reach_of 46 1 193 333 0 (by norm_num) (by decide +kernel) (reach_zero 333 (by norm_num))

theorem r246 : Reach 1 212 :=
  reach_of 46 1 212 542 0 (by norm_num) (by decide +kernel) (reach_zero 542 (by norm_num))

theorem r247 : Reach 1 144 :=
  reach_of 44 1 144 323 0 (by norm_num) (by decide +kernel) (reach_zero 323 (by norm_num))

theorem r248 : Reach 1 160 :=
  reach_of 43 1 160 285 0 (by norm_num) (by decide +kernel) (reach_zero 285 (by norm_num))

theorem r249 : Reach 1 22 :=
  reach_of 41 1 22 100 0 (by norm_num) (by decide +kernel) (reach_zero 100 (by norm_num))

theorem r250 : Reach 1 53 :=
  reach_of 41 1 53 176 0 (by norm_num) (by decide +kernel) (reach_zero 176 (by norm_num))

theorem r251 : Reach 1 195 :=
  reach_of 41 1 195 331 0 (by norm_num) (by decide +kernel) (reach_zero 331 (by norm_num))

theorem r252 : Reach 1 221 :=
  reach_of 41 1 221 366 0 (by norm_num) (by decide +kernel) (reach_zero 366 (by norm_num))

theorem r253 : Reach 1 299 :=
  reach_of 41 1 299 485 0 (by norm_num) (by decide +kernel) (reach_zero 485 (by norm_num))

theorem r254 : Reach 1 218 :=
  reach_of 39 1 218 520 0 (by norm_num) (by decide +kernel) (reach_zero 520 (by norm_num))

theorem r255 : Reach 1 35 :=
  reach_of 38 1 35 171 0 (by norm_num) (by decide +kernel) (reach_zero 171 (by norm_num))

theorem r256 : Reach 1 187 :=
  reach_of 38 1 187 323 0 (by norm_num) (by decide +kernel) (reach_zero 323 (by norm_num))

theorem r257 : Reach 1 292 :=
  reach_of 38 1 292 520 0 (by norm_num) (by decide +kernel) (reach_zero 520 (by norm_num))

theorem r258 : Reach 1 15 :=
  reach_of 37 1 15 80 0 (by norm_num) (by decide +kernel) (reach_zero 80 (by norm_num))

theorem r259 : Reach 1 25 :=
  reach_of 37 1 25 100 0 (by norm_num) (by decide +kernel) (reach_zero 100 (by norm_num))

theorem r260 : Reach 1 37 :=
  reach_of 37 1 37 171 0 (by norm_num) (by decide +kernel) (reach_zero 171 (by norm_num))

theorem r261 : Reach 1 78 :=
  reach_of 37 1 78 215 0 (by norm_num) (by decide +kernel) (reach_zero 215 (by norm_num))

theorem r262 : Reach 1 27 :=
  reach_of 36 1 27 100 0 (by norm_num) (by decide +kernel) (reach_zero 100 (by norm_num))

theorem r263 : Reach 1 30 :=
  reach_of 36 1 30 171 0 (by norm_num) (by decide +kernel) (reach_zero 171 (by norm_num))

theorem r264 : Reach 1 226 :=
  reach_of 36 1 226 542 0 (by norm_num) (by decide +kernel) (reach_zero 542 (by norm_num))

theorem r265 : Reach 1 16 :=
  reach_of 35 1 16 80 0 (by norm_num) (by decide +kernel) (reach_zero 80 (by norm_num))

theorem r266 : Reach 1 175 :=
  reach_of 35 1 175 371 0 (by norm_num) (by decide +kernel) (reach_zero 371 (by norm_num))

theorem r267 : Reach 1 139 :=
  reach_of 32 1 139 338 0 (by norm_num) (by decide +kernel) (reach_zero 338 (by norm_num))

theorem r268 : Reach 1 198 :=
  reach_of 32 1 198 357 0 (by norm_num) (by decide +kernel) (reach_zero 357 (by norm_num))

theorem r269 : Reach 1 246 :=
  reach_of 32 1 246 423 0 (by norm_num) (by decide +kernel) (reach_zero 423 (by norm_num))

theorem r270 : Reach 1 228 :=
  reach_of 31 1 228 367 0 (by norm_num) (by decide +kernel) (reach_zero 367 (by norm_num))

theorem r271 : Reach 1 43 :=
  reach_of 30 1 43 130 0 (by norm_num) (by decide +kernel) (reach_zero 130 (by norm_num))

theorem r272 : Reach 1 239 :=
  reach_of 30 1 239 489 0 (by norm_num) (by decide +kernel) (reach_zero 489 (by norm_num))

theorem r273 : Reach 1 52 :=
  reach_of 29 1 52 132 0 (by norm_num) (by decide +kernel) (reach_zero 132 (by norm_num))

theorem r274 : Reach 1 294 :=
  reach_of 29 1 294 465 0 (by norm_num) (by decide +kernel) (reach_zero 465 (by norm_num))

theorem r275 : Reach 1 79 :=
  reach_of 28 1 79 150 0 (by norm_num) (by decide +kernel) (reach_zero 150 (by norm_num))

theorem r276 : Reach 1 285 :=
  reach_of 28 1 285 466 0 (by norm_num) (by decide +kernel) (reach_zero 466 (by norm_num))

theorem r277 : Reach 1 92 :=
  reach_of 27 1 92 176 0 (by norm_num) (by decide +kernel) (reach_zero 176 (by norm_num))

theorem r278 : Reach 1 259 :=
  reach_of 27 1 259 420 0 (by norm_num) (by decide +kernel) (reach_zero 420 (by norm_num))

theorem r279 : Reach 1 11 :=
  reach_of 26 1 11 46 0 (by norm_num) (by decide +kernel) (reach_zero 46 (by norm_num))

theorem r280 : Reach 1 24 :=
  reach_of 25 1 24 80 0 (by norm_num) (by decide +kernel) (reach_zero 80 (by norm_num))

theorem r281 : Reach 1 36 :=
  reach_of 25 1 36 100 0 (by norm_num) (by decide +kernel) (reach_zero 100 (by norm_num))

theorem r282 : Reach 1 106 :=
  reach_of 24 1 106 198 0 (by norm_num) (by decide +kernel) (reach_zero 198 (by norm_num))

theorem r283 : Reach 1 197 :=
  reach_of 24 1 197 313 0 (by norm_num) (by decide +kernel) (reach_zero 313 (by norm_num))

theorem r284 : Reach 1 26 :=
  reach_of 23 1 26 80 0 (by norm_num) (by decide +kernel) (reach_zero 80 (by norm_num))

theorem r285 : Reach 1 41 :=
  reach_of 23 1 41 108 0 (by norm_num) (by decide +kernel) (reach_zero 108 (by norm_num))

theorem r286 : Reach 1 71 :=
  reach_of 22 1 71 152 0 (by norm_num) (by decide +kernel) (reach_zero 152 (by norm_num))

theorem r287 : Reach 1 31 :=
  reach_of 21 1 31 101 0 (by norm_num) (by decide +kernel) (reach_zero 101 (by norm_num))

theorem r288 : Reach 1 55 :=
  reach_of 21 1 55 99 0 (by norm_num) (by decide +kernel) (reach_zero 99 (by norm_num))

theorem r289 : Reach 1 204 :=
  reach_of 21 1 204 321 0 (by norm_num) (by decide +kernel) (reach_zero 321 (by norm_num))

theorem r290 : Reach 1 10 :=
  reach_of 20 1 10 34 0 (by norm_num) (by decide +kernel) (reach_zero 34 (by norm_num))

theorem r291 : Reach 1 128 :=
  reach_of 20 1 128 261 0 (by norm_num) (by decide +kernel) (reach_zero 261 (by norm_num))

theorem r292 : Reach 1 181 :=
  reach_of 20 1 181 287 0 (by norm_num) (by decide +kernel) (reach_zero 287 (by norm_num))

theorem r293 : Reach 1 240 :=
  reach_of 20 1 240 375 0 (by norm_num) (by decide +kernel) (reach_zero 375 (by norm_num))

theorem r294 : Reach 1 267 :=
  reach_of 20 1 267 414 0 (by norm_num) (by decide +kernel) (reach_zero 414 (by norm_num))

theorem r295 : Reach 1 21 :=
  reach_of 18 1 21 46 0 (by norm_num) (by decide +kernel) (reach_zero 46 (by norm_num))

theorem r296 : Reach 1 73 :=
  reach_of 17 1 73 171 0 (by norm_num) (by decide +kernel) (reach_zero 171 (by norm_num))

theorem r297 : Reach 1 129 :=
  reach_of 17 1 129 204 0 (by norm_num) (by decide +kernel) (reach_zero 204 (by norm_num))

theorem r298 : Reach 1 179 :=
  reach_of 17 1 179 279 0 (by norm_num) (by decide +kernel) (reach_zero 279 (by norm_num))

theorem r299 : Reach 1 108 :=
  reach_of 16 1 108 176 0 (by norm_num) (by decide +kernel) (reach_zero 176 (by norm_num))

theorem r300 : Reach 1 142 :=
  reach_of 16 1 142 223 0 (by norm_num) (by decide +kernel) (reach_zero 223 (by norm_num))

theorem r301 : Reach 1 91 :=
  reach_of 15 1 91 146 0 (by norm_num) (by decide +kernel) (reach_zero 146 (by norm_num))

theorem r302 : Reach 1 95 :=
  reach_of 15 1 95 161 0 (by norm_num) (by decide +kernel) (reach_zero 161 (by norm_num))

theorem r303 : Reach 1 60 :=
  reach_of 14 1 60 100 0 (by norm_num) (by decide +kernel) (reach_zero 100 (by norm_num))

theorem r304 : Reach 1 134 :=
  reach_of 14 1 134 209 0 (by norm_num) (by decide +kernel) (reach_zero 209 (by norm_num))

theorem r305 : Reach 1 138 :=
  reach_of 14 1 138 215 0 (by norm_num) (by decide +kernel) (reach_zero 215 (by norm_num))

theorem r306 : Reach 1 220 :=
  reach_of 14 1 220 338 0 (by norm_num) (by decide +kernel) (reach_zero 338 (by norm_num))

theorem r307 : Reach 1 56 :=
  reach_of 13 1 56 96 0 (by norm_num) (by decide +kernel) (reach_zero 96 (by norm_num))

theorem r308 : Reach 1 67 :=
  reach_of 13 1 67 108 0 (by norm_num) (by decide +kernel) (reach_zero 108 (by norm_num))

theorem r309 : Reach 1 81 :=
  reach_of 13 1 81 129 0 (by norm_num) (by decide +kernel) (reach_zero 129 (by norm_num))

theorem r310 : Reach 1 255 :=
  reach_of 13 1 255 389 0 (by norm_num) (by decide +kernel) (reach_zero 389 (by norm_num))

theorem r311 : Reach 1 293 :=
  reach_of 12 1 293 445 0 (by norm_num) (by decide +kernel) (reach_zero 445 (by norm_num))

theorem r312 : Reach 1 28 :=
  reach_of 11 1 28 49 0 (by norm_num) (by decide +kernel) (reach_zero 49 (by norm_num))

theorem r313 : Reach 1 5 :=
  reach_of 10 1 5 17 0 (by norm_num) (by decide +kernel) (reach_zero 17 (by norm_num))

theorem r314 : Reach 1 76 :=
  reach_of 10 1 76 119 0 (by norm_num) (by decide +kernel) (reach_zero 119 (by norm_num))

theorem r315 : Reach 1 88 :=
  reach_of 10 1 88 136 0 (by norm_num) (by decide +kernel) (reach_zero 136 (by norm_num))

theorem r316 : Reach 1 151 :=
  reach_of 10 1 151 230 0 (by norm_num) (by decide +kernel) (reach_zero 230 (by norm_num))

theorem r317 : Reach 1 153 :=
  reach_of 10 1 153 233 0 (by norm_num) (by decide +kernel) (reach_zero 233 (by norm_num))

theorem r318 : Reach 1 154 :=
  reach_of 10 1 154 235 0 (by norm_num) (by decide +kernel) (reach_zero 235 (by norm_num))

theorem r319 : Reach 1 172 :=
  reach_of 10 1 172 262 0 (by norm_num) (by decide +kernel) (reach_zero 262 (by norm_num))

theorem r320 : Reach 1 174 :=
  reach_of 10 1 174 265 0 (by norm_num) (by decide +kernel) (reach_zero 265 (by norm_num))

theorem r321 : Reach 1 65 :=
  reach_of 9 1 65 101 0 (by norm_num) (by decide +kernel) (reach_zero 101 (by norm_num))

theorem r322 : Reach 1 112 :=
  reach_of 9 1 112 171 0 (by norm_num) (by decide +kernel) (reach_zero 171 (by norm_num))

theorem r323 : Reach 1 116 :=
  reach_of 9 1 116 177 0 (by norm_num) (by decide +kernel) (reach_zero 177 (by norm_num))

theorem r324 : Reach 1 47 :=
  reach_of 8 1 47 74 0 (by norm_num) (by decide +kernel) (reach_zero 74 (by norm_num))

theorem r325 : Reach 1 72 :=
  reach_of 8 1 72 110 0 (by norm_num) (by decide +kernel) (reach_zero 110 (by norm_num))

theorem r326 : Reach 1 85 :=
  reach_of 8 1 85 130 0 (by norm_num) (by decide +kernel) (reach_zero 130 (by norm_num))

theorem r327 : Reach 1 54 :=
  reach_of 7 1 54 83 0 (by norm_num) (by decide +kernel) (reach_zero 83 (by norm_num))

theorem r328 : Reach 1 66 :=
  reach_of 7 1 66 101 0 (by norm_num) (by decide +kernel) (reach_zero 101 (by norm_num))

theorem r329 : Reach 1 6 :=
  reach_of 6 1 6 12 0 (by norm_num) (by decide +kernel) (reach_zero 12 (by norm_num))

theorem r330 : Reach 1 33 :=
  reach_of 6 1 33 51 0 (by norm_num) (by decide +kernel) (reach_zero 51 (by norm_num))

theorem r331 : Reach 1 18 :=
  reach_of 5 1 18 28 0 (by norm_num) (by decide +kernel) (reach_zero 28 (by norm_num))

theorem r332 : Reach 1 19 :=
  reach_of 5 1 19 30 0 (by norm_num) (by decide +kernel) (reach_zero 30 (by norm_num))

theorem r333 : Reach 1 2 :=
  reach_of 4 1 2 5 0 (by norm_num) (by decide +kernel) (reach_zero 5 (by norm_num))

theorem r334 : Reach 1 12 :=
  reach_of 4 1 12 19 0 (by norm_num) (by decide +kernel) (reach_zero 19 (by norm_num))

theorem r335 : Reach 1 3 :=
  reach_of 3 1 3 5 0 (by norm_num) (by decide +kernel) (reach_zero 5 (by norm_num))

theorem r336 : Reach 1 1 :=
  reach_of 1 1 1 2 0 (by norm_num) (by decide +kernel) (reach_zero 2 (by norm_num))

theorem allReach (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 300) : Reach 1 n := by
  interval_cases n
  · exact r336
  · exact r333
  · exact r335
  · exact r224
  · exact r313
  · exact r329
  · exact r232
  · exact r189
  · exact r236
  · exact r290
  · exact r279
  · exact r334
  · exact r194
  · exact r211
  · exact r258
  · exact r265
  · exact r180
  · exact r331
  · exact r332
  · exact r175
  · exact r295
  · exact r249
  · exact r201
  · exact r280
  · exact r259
  · exact r284
  · exact r262
  · exact r312
  · exact r159
  · exact r263
  · exact r287
  · exact r188
  · exact r330
  · exact r85
  · exact r255
  · exact r281
  · exact r260
  · exact r129
  · exact r243
  · exact r133
  · exact r285
  · exact r221
  · exact r271
  · exact r222
  · exact r161
  · exact r208
  · exact r324
  · exact r24
  · exact r228
  · exact r186
  · exact r197
  · exact r273
  · exact r250
  · exact r327
  · exact r288
  · exact r307
  · exact r102
  · exact r40
  · exact r25
  · exact r303
  · exact r41
  · exact r135
  · exact r134
  · exact r132
  · exact r321
  · exact r328
  · exact r308
  · exact r160
  · exact r88
  · exact r110
  · exact r286
  · exact r325
  · exact r296
  · exact r78
  · exact r178
  · exact r314
  · exact r193
  · exact r261
  · exact r275
  · exact r103
  · exact r309
  · exact r114
  · exact r212
  · exact r181
  · exact r326
  · exact r42
  · exact r92
  · exact r315
  · exact r115
  · exact r179
  · exact r301
  · exact r277
  · exact r107
  · exact r182
  · exact r302
  · exact r43
  · exact r29
  · exact r171
  · exact r199
  · exact r209
  · exact r202
  · exact r242
  · exact r169
  · exact r138
  · exact r105
  · exact r282
  · exact r141
  · exact r299
  · exact r89
  · exact r95
  · exact r106
  · exact r322
  · exact r174
  · exact r198
  · exact r184
  · exact r323
  · exact r50
  · exact r51
  · exact r90
  · exact r91
  · exact r173
  · exact r219
  · exact r239
  · exact r162
  · exact r229
  · exact r108
  · exact r139
  · exact r291
  · exact r297
  · exact r170
  · exact r210
  · exact r60
  · exact r93
  · exact r304
  · exact r166
  · exact r233
  · exact r144
  · exact r305
  · exact r267
  · exact r111
  · exact r84
  · exact r300
  · exact r234
  · exact r247
  · exact r237
  · exact r116
  · exact r244
  · exact r44
  · exact r66
  · exact r30
  · exact r316
  · exact r187
  · exact r317
  · exact r318
  · exact r36
  · exact r46
  · exact r167
  · exact r45
  · exact r177
  · exact r248
  · exact r154
  · exact r230
  · exact r143
  · exact r195
  · exact r190
  · exact r126
  · exact r12
  · exact r96
  · exact r118
  · exact r122
  · exact r142
  · exact r319
  · exact r79
  · exact r320
  · exact r266
  · exact r47
  · exact r196
  · exact r80
  · exact r298
  · exact r216
  · exact r292
  · exact r191
  · exact r94
  · exact r97
  · exact r225
  · exact r140
  · exact r256
  · exact r124
  · exact r121
  · exact r38
  · exact r164
  · exact r152
  · exact r245
  · exact r145
  · exact r251
  · exact r101
  · exact r283
  · exact r268
  · exact r155
  · exact r213
  · exact r217
  · exact r238
  · exact r82
  · exact r289
  · exact r220
  · exact r176
  · exact r49
  · exact r100
  · exact r168
  · exact r226
  · exact r53
  · exact r246
  · exact r157
  · exact r56
  · exact r137
  · exact r130
  · exact r185
  · exact r254
  · exact r147
  · exact r306
  · exact r252
  · exact r18
  · exact r153
  · exact r113
  · exact r214
  · exact r264
  · exact r74
  · exact r270
  · exact r136
  · exact r131
  · exact r172
  · exact r76
  · exact r203
  · exact r64
  · exact r37
  · exact r158
  · exact r104
  · exact r207
  · exact r272
  · exact r293
  · exact r148
  · exact r67
  · exact r98
  · exact r112
  · exact r83
  · exact r269
  · exact r165
  · exact r215
  · exact r125
  · exact r127
  · exact r55
  · exact r150
  · exact r128
  · exact r33
  · exact r310
  · exact r227
  · exact r99
  · exact r151
  · exact r278
  · exact r117
  · exact r240
  · exact r70
  · exact r204
  · exact r52
  · exact r58
  · exact r81
  · exact r294
  · exact r218
  · exact r61
  · exact r149
  · exact r205
  · exact r62
  · exact r235
  · exact r123
  · exact r192
  · exact r69
  · exact r68
  · exact r72
  · exact r120
  · exact r231
  · exact r87
  · exact r63
  · exact r156
  · exact r206
  · exact r276
  · exact r119
  · exact r241
  · exact r86
  · exact r77
  · exact r109
  · exact r75
  · exact r257
  · exact r311
  · exact r274
  · exact r163
  · exact r183
  · exact r223
  · exact r146
  · exact r253
  · exact r200

end JayA074636

theorem OMA.solution : OMA.R_oeis_a074636_R1.H1 := by
  intro n h1 h2
  exact JayA074636.allReach n h1 h2 n (by rfl)
