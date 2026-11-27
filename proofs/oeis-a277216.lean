import OMAStatements.S_oeis_a277216

/-!
A fixed point is a product of nonzero decimal digits, so its only possible
prime factors are 2, 3, 5 and 7. The geometric sums for these prime powers
give 8 * σ(n) ≤ 35 * n. Removing the leading digit of σ(n) compares powers
of 10 and 9, bounding a fixed point by 9 ^ 15. A finite Boolean check covers
the remaining prime exponents. Its result is reduced by the Lean kernel.
-/

namespace DigitFixedPoints

def smoothValue (a b c d : ℕ) : ℕ :=
  2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d

def Smooth (n : ℕ) : Prop :=
  ∃ a b c d : ℕ, n = smoothValue a b c d

lemma smooth_mul {x y : ℕ} (hx : Smooth x) (hy : Smooth y) : Smooth (x * y) := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  obtain ⟨e, f, g, h, rfl⟩ := hy
  refine ⟨a + e, b + f, c + g, d + h, ?_⟩
  simp only [smoothValue, pow_add]
  ring

lemma smooth_digit {x : ℕ} (hp : 0 < x) (hx : x < 10) : Smooth x := by
  interval_cases x
  · exact ⟨0, 0, 0, 0, rfl⟩
  · exact ⟨1, 0, 0, 0, rfl⟩
  · exact ⟨0, 1, 0, 0, rfl⟩
  · exact ⟨2, 0, 0, 0, rfl⟩
  · exact ⟨0, 0, 1, 0, rfl⟩
  · exact ⟨1, 1, 0, 0, rfl⟩
  · exact ⟨0, 0, 0, 1, rfl⟩
  · exact ⟨3, 0, 0, 0, rfl⟩
  · exact ⟨0, 2, 0, 0, rfl⟩

lemma smooth_of_product (xs : List ℕ) (hd : ∀ x ∈ xs, x < 10)
    (hp : 0 < xs.prod) : Smooth xs.prod := by
  induction xs with
  | nil => exact ⟨0, 0, 0, 0, rfl⟩
  | cons x xs ih =>
    have hp' : 0 < x * xs.prod := by simpa using hp
    have hx := And.intro (Nat.pos_of_mul_pos_right hp') (Nat.pos_of_mul_pos_left hp')
    exact smooth_mul (smooth_digit hx.1 (hd x (by simp)))
      (ih (fun d h => hd d (by simp [h])) hx.2)

def primePowerSum (p e : ℕ) : ℕ :=
  (p ^ (e + 1) - 1) / (p - 1)

lemma sigma_prime_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ArithmeticFunction.sigma 1 (p ^ e) = primePowerSum p e := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  exact Nat.geomSum_eq hp.two_le (e + 1)

lemma sigma_smooth (a b c d : ℕ) :
    ArithmeticFunction.sigma 1 (smoothValue a b c d) =
      primePowerSum 2 a * primePowerSum 3 b * primePowerSum 5 c * primePowerSum 7 d := by
  have h23 : (2 ^ a).Coprime (3 ^ b) := (by decide : Nat.Coprime 2 3).pow a b
  have h5 : (2 ^ a * 3 ^ b).Coprime (5 ^ c) := Nat.coprime_mul_iff_left.mpr
    ⟨(by decide : Nat.Coprime 2 5).pow a c, (by decide : Nat.Coprime 3 5).pow b c⟩
  have h7 : (2 ^ a * 3 ^ b * 5 ^ c).Coprime (7 ^ d) := Nat.coprime_mul_iff_left.mpr
    ⟨Nat.coprime_mul_iff_left.mpr ⟨(by decide : Nat.Coprime 2 7).pow a d,
      (by decide : Nat.Coprime 3 7).pow b d⟩, (by decide : Nat.Coprime 5 7).pow c d⟩
  rw [smoothValue, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h7,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h5,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h23,
    sigma_prime_power (by decide : Nat.Prime 2), sigma_prime_power (by decide : Nat.Prime 3),
    sigma_prime_power (by decide : Nat.Prime 5), sigma_prime_power (by decide : Nat.Prime 7)]

lemma prime_power_sum_bound (p e : ℕ) :
    (p - 1) * primePowerSum p e ≤ p * p ^ e := by
  calc
    (p - 1) * primePowerSum p e ≤ p ^ (e + 1) - 1 := by
      simpa [primePowerSum, Nat.mul_comm] using Nat.div_mul_le_self (p ^ (e + 1) - 1) (p - 1)
    _ ≤ p * p ^ e := by rw [pow_succ']; omega

lemma sigma_bound {n : ℕ} (hs : Smooth n) : 8 * ArithmeticFunction.sigma 1 n ≤ 35 * n := by
  obtain ⟨a, b, c, d, rfl⟩ := hs
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (prime_power_sum_bound 2 a)
    (prime_power_sum_bound 3 b)) (prime_power_sum_bound 5 c)) (prime_power_sum_bound 7 d)
  norm_num only [Nat.reduceSub] at h
  rw [sigma_smooth, smoothValue]
  nlinarith only [h]

lemma ratio_gt (k : ℕ) (hk : 15 ≤ k) : 35 * 9 ^ k < 8 * 10 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    simp only [pow_succ]
    nlinarith only [ih, Nat.zero_le (10 ^ k)]

lemma fixed_bound {n s : ℕ} (hs : s ≠ 0) (hfix : (Nat.digits 10 s).prod = n)
    (hratio : 8 * s ≤ 35 * n) : n ≤ 9 ^ 15 := by
  let digits := Nat.digits 10 s
  have dne : digits ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hs
  let front := digits.dropLast
  let lead := digits.getLast dne
  have parts : front ++ [lead] = digits := List.dropLast_append_getLast dne
  have hlead : 0 < lead := Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hs)
  have upperDigit : ∀ x ∈ digits, x ≤ 9 := fun _ hx =>
    Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 10) hx)
  have h9 : lead ≤ 9 := upperDigit lead (by rw [← parts]; simp)
  have hprod : front.prod ≤ 9 ^ front.length := List.prod_le_pow_card front 9 fun x hx =>
    upperDigit x (by rw [← parts]; simp [hx])
  have hsmall : n ≤ 9 ^ front.length * lead := by
    change digits.prod = n at hfix
    rw [← parts, List.prod_append] at hfix
    simpa [← hfix] using Nat.mul_le_mul_right lead hprod
  have hlarge : 10 ^ front.length * lead ≤ s := by
    have h := Nat.ofDigits_digits 10 s
    change Nat.ofDigits 10 digits = s at h
    rw [← parts, Nat.ofDigits_append, Nat.ofDigits_singleton] at h
    omega
  have bounds : (8 * 10 ^ front.length) * lead ≤ (35 * 9 ^ front.length) * lead := calc
    _ = 8 * (10 ^ front.length * lead) := by ring
    _ ≤ 8 * s := Nat.mul_le_mul_left 8 hlarge
    _ ≤ 35 * n := hratio
    _ ≤ 35 * (9 ^ front.length * lead) := Nat.mul_le_mul_left 35 hsmall
    _ = _ := by ring
  have hlen : front.length ≤ 14 := by
    have h := Nat.le_of_mul_le_mul_right bounds hlead
    by_contra! ht
    exact (Nat.not_lt_of_ge h) (ratio_gt _ (by omega))
  exact hsmall.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 9) hlen) h9)

def digitProduct : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n =>
    if n = 0 then 1 else
      if n % 10 = 0 then 0 else n % 10 * digitProduct fuel (n / 10)

lemma digitProduct_eq (fuel s : ℕ) (hs : s < 10 ^ fuel) :
    digitProduct fuel s = (Nat.digits 10 s).prod := by
  induction fuel generalizing s with
  | zero =>
    have h : s = 0 := by simpa using hs
    simp [h, digitProduct]
  | succ fuel ih =>
    by_cases h0 : s = 0
    · simp [h0, digitProduct]
    have hq : s / 10 < 10 ^ fuel := (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
      (by simpa [pow_succ] using hs)
    rw [Nat.digits_eq_cons_digits_div (by decide) h0, List.prod_cons]
    by_cases hz : s % 10 = 0 <;> simp [digitProduct, h0, hz, ih _ hq]

def checkValue (n s : Nat) : Bool :=
  n > 9 ^ 15 || n == 1 || n == 210 || digitProduct 16 s != n

def powerTable (p count : Nat) : List (Nat × Nat) :=
  (List.range count).map fun e => (p ^ e, primePowerSum p e)

def checkRows (x : Nat × Nat) : Bool :=
  (powerTable 3 31).all fun y =>
    let value23 := x.1 * y.1
    let sigma23 := x.2 * y.2
    value23 > 9 ^ 15 || (powerTable 5 21).all fun z =>
      let value235 := value23 * z.1
      let sigma235 := sigma23 * z.2
      value235 > 9 ^ 15 || (powerTable 7 17).all fun w =>
        checkValue (value235 * w.1) (sigma235 * w.2)

def checkAll : Bool := (powerTable 2 48).all checkRows

lemma atTable {p count e : ℕ} {f : ℕ × ℕ → Bool}
    (h : (powerTable p count).all f = true) (he : e < count) :
    f (p ^ e, primePowerSum p e) = true :=
  List.all_eq_true.mp h _ (List.mem_map.mpr ⟨e, List.mem_range.mpr he, rfl⟩)

lemma checked_at {a b c d : ℕ} (ready : checkAll = true)
    (ha : a < 48) (hb : b < 31) (hc : c < 21) (hd : d < 17)
    (hle23 : 2 ^ a * 3 ^ b ≤ 9 ^ 15)
    (hle235 : 2 ^ a * 3 ^ b * 5 ^ c ≤ 9 ^ 15) :
    checkValue (smoothValue a b c d)
      (primePowerSum 2 a * primePowerSum 3 b * primePowerSum 5 c * primePowerSum 7 d) = true := by
  have ax : checkRows (2 ^ a, primePowerSum 2 a) = true := atTable ready ha
  unfold checkRows at ax
  have bx := atTable ax hb
  simp only [gt_iff_lt, decide_eq_false (not_lt_of_ge hle23), Bool.false_or] at bx
  have cx := atTable bx hc
  simp only [decide_eq_false (not_lt_of_ge hle235), Bool.false_or] at cx
  exact atTable cx hd

lemma exponent_lt {p e cap : ℕ} (hp : 0 < p) (hle : p ^ e ≤ 9 ^ 15)
    (hcap : 9 ^ 15 < p ^ cap) : e < cap := by
  by_contra! h
  exact (not_lt_of_ge hle) (hcap.trans_le (Nat.pow_le_pow_right hp h))

lemma classify (ready : checkAll = true) {n : ℕ} (hn : 0 < n)
    (hfix : (Nat.digits 10 (ArithmeticFunction.sigma 1 n)).prod = n) : n = 1 ∨ n = 210 := by
  have hsm : Smooth n := by
    have h := smooth_of_product (Nat.digits 10 (ArithmeticFunction.sigma 1 n))
      (fun _ hd => Nat.digits_lt_base (by decide) hd) (by rwa [hfix])
    rwa [hfix] at h
  have hr := sigma_bound hsm
  have hnle := fixed_bound (ArithmeticFunction.sigma_pos 1 n hn.ne').ne' hfix hr
  obtain ⟨a, b, c, d, rfl⟩ := hsm
  have h235 : 2 ^ a * 3 ^ b * 5 ^ c ≤ 9 ^ 15 :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < 7 ^ d)).trans hnle
  have h23 : 2 ^ a * 3 ^ b ≤ 9 ^ 15 :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < 5 ^ c)).trans h235
  have ha : a < 48 := exponent_lt (by decide : 0 < 2)
    ((Nat.le_mul_of_pos_right _ (by positivity : 0 < 3 ^ b)).trans h23) (by decide)
  have hb : b < 31 := exponent_lt (by decide : 0 < 3)
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ a)).trans h23) (by decide)
  have hc : c < 21 := exponent_lt (by decide : 0 < 5)
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ a * 3 ^ b)).trans h235) (by decide)
  have hd : d < 17 := exponent_lt (by decide : 0 < 7)
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ a * 3 ^ b * 5 ^ c)).trans hnle) (by decide)
  have hsmall : ArithmeticFunction.sigma 1 (smoothValue a b c d) < 10 ^ 16 := by
    have hn' : smoothValue a b c d ≤ 205891132094649 := hnle
    change ArithmeticFunction.sigma 1 (smoothValue a b c d) < 10000000000000000
    omega
  have hdp : digitProduct 16 (primePowerSum 2 a * primePowerSum 3 b *
      primePowerSum 5 c * primePowerSum 7 d) = smoothValue a b c d := by
    rw [← sigma_smooth a b c d, digitProduct_eq 16 _ hsmall]
    exact hfix
  have hv := checked_at ready ha hb hc hd h23 h235
  have hcut : ¬ 205891132094649 < smoothValue a b c d := not_lt_of_ge hnle
  simpa [checkValue, hcut, hdp] using hv

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma checked : checkAll = true := by decide +kernel

lemma fixed_points (ready : checkAll = true) (n : ℕ) (hn : 0 < n) :
    (Nat.digits 10 (ArithmeticFunction.sigma 1 n)).prod = n ↔ n = 1 ∨ n = 210 := by
  refine ⟨classify ready hn, ?_⟩
  rintro (rfl | rfl)
  · decide
  · decide +kernel

end DigitFixedPoints

theorem OMA.solution : type_of% @OMA.S_oeis_a277216.main := by
  exact DigitFixedPoints.fixed_points DigitFixedPoints.checked
