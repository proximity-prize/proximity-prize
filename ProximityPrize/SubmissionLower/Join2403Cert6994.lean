import ProximityPrize.SubmissionLower.CompactFinish

/-!
Kernel-verified 69.94 (`radius = 518/1643`, `A = 179,497`, `H = 34,221`) Window 1 (`1..2403`)
contact, Sylvester resultant, and primary-ticket certificates.

Provenance & Attributions (Apache-2.0 preserved):
- Adapts `Join2411Cert6993.lean` (`Det99`, `Bank99`, `Numbers99`, `Tax99`, `Checks99_0..5`)
  from `gunjoh001`'s Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49`
  (commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6) and director `Dir2411.lean`
  (Codex GPT-6.3) to `A = 179,497`, `H = 34,221`, `h ≤ 2403`, `M = 5160`, `B = (7003, 7025)`,
  `U = (10690, 15205)`, `fac = 3 * 2403 = 7209`, `g = 48428`, `5160 * 179497 = 926,204,520`,
  proving all 6 Sylvester resultant orders `K99 = [14279, 20302, 21033, 21398, 21607, 21765]`, all 6 `main99` acceptance and `Tax99`
  inequalities, and all 48 primary `Ticket99_2403` certificates (`1 ≤ b ≤ 6`).
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option linter.constructorNameAsVariable false

/-! ## Section 1: `Koala6994.Det99_2403` (All 6 Sylvester Resultant Orders at `h = 2403, A = 179,497`) -/

namespace Koala6994.Det99_2403
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue volumePrefix sum_trim determinant)

private theorem slopeValue_bound (c i : ℕ) :
    c ≤ 7209 * i + 48428 * slopeValue 7209 48428 c i := by
  unfold slopeValue
  omega

private theorem rowHeight_le (d1 d2 i j : ℕ) :
    slopeValue 7209 48428 (d1 + d2) (i + j) ≤
      slopeValue 7209 48428 d1 i + slopeValue 7209 48428 d2 j := by
  have hl := slopeValue_bound d1 i
  have hr := slopeValue_bound d2 j
  unfold slopeValue
  omega

private theorem slopeValue_zero_of_le {c k i : ℕ} (h0 : c ≤ 7209 * k) (hi : k ≤ i) :
    slopeValue 7209 48428 c i = 0 := by
  have hmul : 7209 * k ≤ 7209 * i := Nat.mul_le_mul_left 7209 hi
  unfold slopeValue
  omega

private def colHeight {m n : ℕ} (f g : ℕ → ℕ) (j : Fin (m + n)) : ℕ :=
  j.addCases (fun i : Fin m => f i.val) (fun i : Fin n => g i.val)

private theorem resultant_order_2403_gen {R : Type*} [CommRing R]
    {d1 d2 K kL kR : ℕ}
    (hkL : kL ≤ 10690) (hkR : kR ≤ 15205)
    (h0L : d1 ≤ 7209 * kL) (h0R : d2 ≤ 7209 * kR)
    (hsum : volumePrefix (slopeValue 7209 48428 d1) kL +
            volumePrefix (slopeValue 7209 48428 d2) kR + K ≤
            volumePrefix (slopeValue 7209 48428 (d1 + d2)) (kL + kR))
    (F G : Polynomial (Polynomial R))
    (hF : ∀ i l : ℕ, 7209 * i + 48428 * l < d1 → (F.coeff i).coeff l = 0)
    (hG : ∀ i l : ℕ, 7209 * i + 48428 * l < d2 → (G.coeff i).coeff l = 0) :
    (Polynomial.X : Polynomial R) ^ K ∣ Polynomial.resultant F G 10690 15205 := by
  let leftH := slopeValue 7209 48428 d1
  let rightH := slopeValue 7209 48428 d2
  let rowH := slopeValue 7209 48428 (d1 + d2)
  have hf : ∀ i, (Polynomial.X : Polynomial R) ^ (leftH i) ∣ F.coeff i := by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hF
    dsimp only [leftH] at hl
    unfold slopeValue at hl
    omega
  have hg : ∀ i, (Polynomial.X : Polynomial R) ^ (rightH i) ∣ G.coeff i := by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hG
    dsimp only [rightH] at hl
    unfold slopeValue at hl
    omega
  have hLsum : (∑ i : Fin 10690, leftH i.val) = volumePrefix leftH kL :=
    sum_trim leftH 10690 kL _ hkL (fun i hi => slopeValue_zero_of_le h0L hi) rfl
  have hRsum : (∑ i : Fin 15205, rightH i.val) = volumePrefix rightH kR :=
    sum_trim rightH 15205 kR _ hkR (fun i hi => slopeValue_zero_of_le h0R hi) rfl
  have hRowsum : (∑ i : Fin (10690 + 15205), rowH i.val) = volumePrefix rowH (kL + kR) :=
    sum_trim rowH (10690 + 15205) (kL + kR) _ (by omega)
      (fun i hi => slopeValue_zero_of_le (by omega) hi) rfl
  unfold Polynomial.resultant
  apply determinant _ (fun i => rowH i.val) (colHeight (m := 10690) (n := 15205) leftH rightH)
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, colHeight, Fin.addCases_left, Set.mem_Icc]
      split_ifs with h
      · have hr := rowHeight_le d1 d2 j.val (i.val - j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega] at hr
        exact (pow_dvd_pow _ (show rowH i.val - leftH j.val ≤ rightH (i.val - j.val) by dsimp only [rowH, leftH, rightH]; omega)).trans (hg _)
      · exact dvd_zero _
    | right j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, colHeight, Fin.addCases_right, Set.mem_Icc]
      split_ifs with h
      · have hr := rowHeight_le d1 d2 (i.val - j.val) j.val
        rw [Nat.sub_add_cancel h.1] at hr
        exact (pow_dvd_pow _ (show rowH i.val - rightH j.val ≤ leftH (i.val - j.val) by dsimp only [rowH, leftH, rightH]; omega)).trans (hf _)
      · exact dvd_zero _
  · rw [Fin.sum_univ_add, hRowsum]
    simp only [colHeight, Fin.addCases_left, Fin.addCases_right, hLsum, hRsum]
    exact hsum

theorem resultant_order_2403_0 {R : Type*} [CommRing R] (F G : Polynomial (Polynomial R))
    (hF : ∀ i l : ℕ, 7209 * i + 48428 * l < 3187141 → (F.coeff i).coeff l = 0)
    (hG : ∀ i l : ℕ, 7209 * i + 48428 * l < 1564226 → (G.coeff i).coeff l = 0) :
    (Polynomial.X : Polynomial R) ^ 14279 ∣ Polynomial.resultant F G 10690 15205 :=
  resultant_order_2403_gen (kL := 443) (kR := 217)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) F G hF hG

theorem resultant_order_2403_1 {R : Type*} [CommRing R] (F G : Polynomial (Polynomial R))
    (hF : ∀ i l : ℕ, 7209 * i + 48428 * l < 3187141 → (F.coeff i).coeff l = 0)
    (hG : ∀ i l : ℕ, 7209 * i + 48428 * l < 2224000 → (G.coeff i).coeff l = 0) :
    (Polynomial.X : Polynomial R) ^ 20302 ∣ Polynomial.resultant F G 10690 15205 :=
  resultant_order_2403_gen (kL := 443) (kR := 309)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) F G hF hG

theorem resultant_order_2403_2 {R : Type*} [CommRing R] (F G : Polynomial (Polynomial R))
    (hF : ∀ i l : ℕ, 7209 * i + 48428 * l < 3187141 → (F.coeff i).coeff l = 0)
    (hG : ∀ i l : ℕ, 7209 * i + 48428 * l < 2304070 → (G.coeff i).coeff l = 0) :
    (Polynomial.X : Polynomial R) ^ 21033 ∣ Polynomial.resultant F G 10690 15205 :=
  resultant_order_2403_gen (kL := 443) (kR := 320)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) F G hF hG

theorem resultant_order_2403_3 {R : Type*} [CommRing R] (F G : Polynomial (Polynomial R))
    (hF : ∀ i l : ℕ, 7209 * i + 48428 * l < 3187141 → (F.coeff i).coeff l = 0)
    (hG : ∀ i l : ℕ, 7209 * i + 48428 * l < 2344105 → (G.coeff i).coeff l = 0) :
    (Polynomial.X : Polynomial R) ^ 21398 ∣ Polynomial.resultant F G 10690 15205 :=
  resultant_order_2403_gen (kL := 443) (kR := 326)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) F G hF hG

theorem resultant_order_2403_4 {R : Type*} [CommRing R] (F G : Polynomial (Polynomial R))
    (hF : ∀ i l : ℕ, 7209 * i + 48428 * l < 3187141 → (F.coeff i).coeff l = 0)
    (hG : ∀ i l : ℕ, 7209 * i + 48428 * l < 2366954 → (G.coeff i).coeff l = 0) :
    (Polynomial.X : Polynomial R) ^ 21607 ∣ Polynomial.resultant F G 10690 15205 :=
  resultant_order_2403_gen (kL := 443) (kR := 329)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) F G hF hG

theorem resultant_order_2403_5 {R : Type*} [CommRing R] (F G : Polynomial (Polynomial R))
    (hF : ∀ i l : ℕ, 7209 * i + 48428 * l < 3187141 → (F.coeff i).coeff l = 0)
    (hG : ∀ i l : ℕ, 7209 * i + 48428 * l < 2384140 → (G.coeff i).coeff l = 0) :
    (Polynomial.X : Polynomial R) ^ 21765 ∣ Polynomial.resultant F G 10690 15205 :=
  resultant_order_2403_gen (kL := 443) (kR := 331)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) F G hF hG

#print axioms resultant_order_2403_0
#print axioms resultant_order_2403_5

end Koala6994.Det99_2403

/-! ## Section 2: `Koala6994.BankTaxChecks2403` (`Bank99` + `Tax99` + All 48 `Checks99` Tickets at `h = 2403`) -/

namespace Koala6994.BankTaxChecks2403
open scoped BigOperators

def K99 (i : ℕ) : ℕ :=
  if i = 1 then 20302 else if i = 2 then 21033 else if i = 3 then 21398
  else if i = 4 then 21607 else if i = 5 then 21765 else 14279

def largeMax99 (i : ℕ) : ℕ :=
  if i = 1 then 226019255 else if i = 2 then 237202360 else if i = 3 then 243343965
  else if i = 4 then 248255945 else if i = 5 then 258048765 else 181577865

def largeIdx99 (i : ℕ) : ℕ :=
  if i = 1 then 96565030 else if i = 2 then 98719920 else if i = 3 then 98657650
  else if i = 4 then 99725410 else if i = 5 then 100629610 else 59558500

def req99 (i : ℕ) : ℕ :=
  if i = 1 then 22663558963145832 else if i = 2 then 21348810439076000 else if i = 3 then 20691436177041088
  else if i = 4 then 20316246686651388 else if i = 5 then 20034061915006172 else 33497018024448752

def rhs99_2403 (i : ℕ) : ℕ :=
  if i = 1 then 2224000 else if i = 2 then 2304070 else if i = 3 then 2344105
  else if i = 4 then 2366954 else if i = 5 then 2384140 else 1564226

def cut99_2403 (i : ℕ) : ℕ := 926204520 - rhs99_2403 i

def fixedB99 (i : ℕ) : ℕ :=
  if i = 1 then 103 else if i = 2 then 110 else if i = 3 then 113
  else if i = 4 then 115 else if i = 5 then 117 else 70

def fixedJ99 (i : ℕ) : ℕ :=
  if i = 1 then 28 else if i = 2 then 29 else if i = 3 then 30
  else if i = 4 then 31 else if i = 5 then 31 else 19

def maxU99 : ℕ → ℕ → ℕ
  | 0, 1 => 13 | 0, 2 => 12 | 0, 3 => 10 | 0, 4 => 7 | 0, 5 => 5 | 0, 6 => 1
  | 1, 1 => 28 | 1, 2 => 27 | 1, 3 => 26 | 1, 4 => 25 | 1, 5 => 23 | 1, 6 => 22
  | 1, 7 => 20 | 1, 8 => 18 | 1, 9 => 15 | 1, 10 => 12 | 1, 11 => 9 | 1, 12 => 6
  | 1, 13 => 3
  | 2, 1 => 31 | 2, 2 => 30 | 2, 3 => 29 | 2, 4 => 28 | 2, 5 => 26 | 2, 6 => 25
  | 2, 7 => 23 | 2, 8 => 21 | 2, 9 => 19 | 2, 10 => 16 | 2, 11 => 14 | 2, 12 => 11
  | 2, 13 => 8 | 2, 14 => 5 | 2, 15 => 2
  | 3, 1 => 32 | 3, 2 => 31 | 3, 3 => 30 | 3, 4 => 29 | 3, 5 => 28 | 3, 6 => 26
  | 3, 7 => 25 | 3, 8 => 23 | 3, 9 => 21 | 3, 10 => 18 | 3, 11 => 16 | 3, 12 => 13
  | 3, 13 => 10 | 3, 14 => 7 | 3, 15 => 5 | 3, 16 => 2
  | 4, 1 => 33 | 4, 2 => 32 | 4, 3 => 31 | 4, 4 => 30 | 4, 5 => 29 | 4, 6 => 27
  | 4, 7 => 26 | 4, 8 => 24 | 4, 9 => 22 | 4, 10 => 19 | 4, 11 => 17 | 4, 12 => 14
  | 4, 13 => 11 | 4, 14 => 9 | 4, 15 => 6 | 4, 16 => 3 | 4, 17 => 1
  | 5, 1 => 34 | 5, 2 => 33 | 5, 3 => 32 | 5, 4 => 31 | 5, 5 => 29 | 5, 6 => 28
  | 5, 7 => 26 | 5, 8 => 25 | 5, 9 => 23 | 5, 10 => 20 | 5, 11 => 18 | 5, 12 => 15
  | 5, 13 => 12 | 5, 14 => 10 | 5, 15 => 7 | 5, 16 => 5 | 5, 17 => 2
  | _, _ => 0

def jointSlots99 (a d u : ℕ) : ℕ := (15206 - u) * (5876 - d) * (1151 - a) ^ 2
def mixedCost99 (b j u n : ℕ) : ℕ := jointSlots99 (n * j / 2) (min 4725 (n * b)) (n * u)

private def sumLoop (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => sumLoop f n (acc + f n)

private theorem sumLoop_eq (f : ℕ → ℕ) (n acc : ℕ) :
    sumLoop f n acc = acc + ∑ k ∈ Finset.range n, f k := by
  induction n generalizing acc with
  | zero => simp [sumLoop]
  | succ n ih =>
    rw [sumLoop, ih, Finset.sum_range_succ]
    omega

def fast99 (b j u : ℕ) : ℕ := sumLoop (fun k => mixedCost99 b j u (1 + k)) 1150 0

theorem fast99_eq_sum (b j u : ℕ) :
    fast99 b j u = ∑ k ∈ Finset.range 1150, mixedCost99 b j u (1 + k) := by
  unfold fast99
  rw [sumLoop_eq, Nat.zero_add]

abbrev Accepted2403 (cut charge : ℕ) : Prop :=
  920773774 ≤ cut ∧ cut ≤ 926204520 ∧
  7209 * charge + 1 + 262144 * (15206 * 11531166503735) + 2403 * 671441870872439466 ≤
    15206 * ((cut - 920773774 + 2300 * 2403) * 7784530676 + 11642468014500 +
      (131071 + 2403) * 23013316891150)

theorem firstLayer_arith_2403 (h : ℕ) (hh : h ≤ 2403) :
    1 + 262144 * (10691 * 11531056910289) + h * 482143328246236856 ≤
      10691 * ((5127167 + 2282 * h) * 7755385054 +
        11597782914150 + (131071 + h) * 22842392390931) := by
  omega

theorem main_accepted_2403 (i : Fin 6) : Accepted2403 (cut99_2403 i.val) (req99 i.val) := by
  fin_cases i <;> decide +kernel

theorem cut99_le_0 (i : Fin 6) : cut99_2403 i.val ≤ cut99_2403 0 := by
  fin_cases i <;> decide

theorem tax99_sizes_2403 (i : Fin 6) :
    48428 * (15206 * 23013316891150) < (7209 * req99 i.val + 1) * (fixedB99 i.val + 1) ∧
    48428 * (15206 * 6261952540300) < (7209 * req99 i.val + 1) * (fixedJ99 i.val + 1) := by
  fin_cases i <;> decide +kernel

theorem tax99_plain_2403 :
    7209 * (15206 * 23013316891150) < (7209 * req99 0 + 1) * 11 ∧
    7209 * (15206 * 6261952540300) < (7209 * req99 0 + 1) * 3 ∧
    7209 * 899919887223993740 < (7209 * req99 0 + 1) * 27 := by
  decide +kernel

theorem tax99_maxB_2403 (i : Fin 6) :
    7209 * (15206 * 23013316891150) < (7209 * req99 i.val + 1) * 18 ∧
    7209 * 899919887223993740 < (7209 * req99 i.val + 1) * 46 := by
  fin_cases i <;> decide +kernel

theorem stop99_2403_0 : ∀ b : Fin 17, fast99 b.val 2 (maxU99 0 (b.val + 1) + 1) ≤ req99 0 := by decide +kernel
theorem stop99_2403_1 : ∀ b : Fin 17, fast99 b.val 2 (maxU99 1 (b.val + 1) + 1) ≤ req99 1 := by decide +kernel
theorem stop99_2403_2 : ∀ b : Fin 17, fast99 b.val 2 (maxU99 2 (b.val + 1) + 1) ≤ req99 2 := by decide +kernel
theorem stop99_2403_3 : ∀ b : Fin 17, fast99 b.val 2 (maxU99 3 (b.val + 1) + 1) ≤ req99 3 := by decide +kernel
theorem stop99_2403_4 : ∀ b : Fin 17, fast99 b.val 2 (maxU99 4 (b.val + 1) + 1) ≤ req99 4 := by decide +kernel
theorem stop99_2403_5 : ∀ b : Fin 17, fast99 b.val 2 (maxU99 5 (b.val + 1) + 1) ≤ req99 5 := by decide +kernel

abbrev conditions99_2403 (a u i r n c t : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ 5 ∧ 0 < r ∧ K99 i ≤ r * n ∧
  181577865 + (7025 * u + a * 15205) * n ≤ largeMax99 i ∧
  59558500 + (2300 * u + 2 * 15205) * n ≤ largeIdx99 i ∧
  Accepted2403 t c ∧ t + 48428 * (r - 1) < 926204520 ∧
  fast99 (a - 1) 2 u ≤ c ∧
  fast99 (a - 1) 4 (u + 1) ≤ req99 i ∧
  fast99 (a - 1) 3 (u + 1 + (88 - fixedJ99 i) / 3) ≤ req99 i

def Ticket99_2403 (a u : ℕ) : Prop :=
  ∃ i r n c t, conditions99_2403 a u i r n c t ∧
    ∀ B : ℕ, 1 ≤ B → B ≤ 17 → fixedB99 i + 2 * (B - a) * (maxU99 i B - u) ≤ 342

private theorem ticket_of_check {a u i r n c t : ℕ}
    (hc : conditions99_2403 a u i r n c t)
    (hB : ∀ k : Fin 17, fixedB99 i + 2 * (k.val + 1 - a) * (maxU99 i (k.val + 1) - u) ≤ 342) :
    Ticket99_2403 a u := by
  refine ⟨i, r, n, c, t, hc, fun B h1 h17 => ?_⟩
  have hk := hB ⟨B - 1, by omega⟩
  dsimp only at hk
  rwa [show B - 1 + 1 = B by omega] at hk

private abbrev maxT (r : ℕ) : ℕ := 926204519 - 48428 * (r - 1)

-- All 48 primary tickets verified at h = 2403, A = 179,497, M = 5160, B = (7003, 7025)
theorem ticket_1_1 : Ticket99_2403 1 1 := ticket_of_check (i:=1) (r:=19) (n:=1069) (c:=44496646184237000) (t:=maxT 19) (by decide +kernel) (by decide +kernel)
theorem ticket_1_2 : Ticket99_2403 1 2 := ticket_of_check (i:=1) (r:=20) (n:=1016) (c:=43637233997606600) (t:=maxT 20) (by decide +kernel) (by decide +kernel)
theorem ticket_1_3 : Ticket99_2403 1 3 := ticket_of_check (i:=1) (r:=21) (n:=967) (c:=42777821810976200) (t:=maxT 21) (by decide +kernel) (by decide +kernel)
theorem ticket_1_4 : Ticket99_2403 1 4 := ticket_of_check (i:=1) (r:=22) (n:=923) (c:=41918409624345800) (t:=maxT 22) (by decide +kernel) (by decide +kernel)
theorem ticket_1_5 : Ticket99_2403 1 5 := ticket_of_check (i:=1) (r:=23) (n:=883) (c:=41058997437715400) (t:=maxT 23) (by decide +kernel) (by decide +kernel)
theorem ticket_1_6 : Ticket99_2403 1 6 := ticket_of_check (i:=2) (r:=24) (n:=877) (c:=40199585251085000) (t:=maxT 24) (by decide +kernel) (by decide +kernel)
theorem ticket_1_7 : Ticket99_2403 1 7 := ticket_of_check (i:=2) (r:=25) (n:=842) (c:=39340173064454600) (t:=maxT 25) (by decide +kernel) (by decide +kernel)
theorem ticket_1_8 : Ticket99_2403 1 8 := ticket_of_check (i:=2) (r:=27) (n:=779) (c:=38480760877824200) (t:=maxT 27) (by decide +kernel) (by decide +kernel)
theorem ticket_1_9 : Ticket99_2403 1 9 := ticket_of_check (i:=3) (r:=28) (n:=765) (c:=37621348691193800) (t:=maxT 28) (by decide +kernel) (by decide +kernel)
theorem ticket_1_10 : Ticket99_2403 1 10 := ticket_of_check (i:=4) (r:=29) (n:=746) (c:=36761936504563400) (t:=maxT 29) (by decide +kernel) (by decide +kernel)
theorem ticket_1_11 : Ticket99_2403 1 11 := ticket_of_check (i:=4) (r:=30) (n:=721) (c:=35902524317933000) (t:=maxT 30) (by decide +kernel) (by decide +kernel)
theorem ticket_1_12 : Ticket99_2403 1 12 := ticket_of_check (i:=5) (r:=31) (n:=703) (c:=35043112131302600) (t:=maxT 31) (by decide +kernel) (by decide +kernel)
theorem ticket_1_13 : Ticket99_2403 1 13 := ticket_of_check (i:=5) (r:=32) (n:=681) (c:=34183699944672200) (t:=maxT 32) (by decide +kernel) (by decide +kernel)
theorem ticket_2_1 : Ticket99_2403 2 1 := ticket_of_check (i:=1) (r:=22) (n:=923) (c:=42339983821998920) (t:=maxT 22) (by decide +kernel) (by decide +kernel)
theorem ticket_2_2 : Ticket99_2403 2 2 := ticket_of_check (i:=1) (r:=23) (n:=883) (c:=41547908883392840) (t:=maxT 23) (by decide +kernel) (by decide +kernel)
theorem ticket_2_3 : Ticket99_2403 2 3 := ticket_of_check (i:=2) (r:=24) (n:=877) (c:=40755833944786760) (t:=maxT 24) (by decide +kernel) (by decide +kernel)
theorem ticket_2_4 : Ticket99_2403 2 4 := ticket_of_check (i:=2) (r:=25) (n:=842) (c:=39963759006180680) (t:=maxT 25) (by decide +kernel) (by decide +kernel)
theorem ticket_2_5 : Ticket99_2403 2 5 := ticket_of_check (i:=2) (r:=26) (n:=809) (c:=39171684067574600) (t:=maxT 26) (by decide +kernel) (by decide +kernel)
theorem ticket_2_6 : Ticket99_2403 2 6 := ticket_of_check (i:=3) (r:=27) (n:=793) (c:=38379609128968520) (t:=maxT 27) (by decide +kernel) (by decide +kernel)
theorem ticket_2_7 : Ticket99_2403 2 7 := ticket_of_check (i:=3) (r:=28) (n:=765) (c:=37587534190362440) (t:=maxT 28) (by decide +kernel) (by decide +kernel)
theorem ticket_2_8 : Ticket99_2403 2 8 := ticket_of_check (i:=4) (r:=29) (n:=746) (c:=36795459251756360) (t:=maxT 29) (by decide +kernel) (by decide +kernel)
theorem ticket_2_9 : Ticket99_2403 2 9 := ticket_of_check (i:=5) (r:=30) (n:=726) (c:=36003384313150280) (t:=maxT 30) (by decide +kernel) (by decide +kernel)
theorem ticket_2_10 : Ticket99_2403 2 10 := ticket_of_check (i:=5) (r:=31) (n:=703) (c:=35211309374544200) (t:=maxT 31) (by decide +kernel) (by decide +kernel)
theorem ticket_2_11 : Ticket99_2403 2 11 := ticket_of_check (i:=5) (r:=32) (n:=681) (c:=34419234435938120) (t:=maxT 32) (by decide +kernel) (by decide +kernel)
theorem ticket_2_12 : Ticket99_2403 2 12 := ticket_of_check (i:=5) (r:=33) (n:=660) (c:=33627159497332040) (t:=maxT 33) (by decide +kernel) (by decide +kernel)
theorem ticket_3_1 : Ticket99_2403 3 1 := ticket_of_check (i:=2) (r:=24) (n:=877) (c:=40183321459760840) (t:=maxT 24) (by decide +kernel) (by decide +kernel)
theorem ticket_3_2 : Ticket99_2403 3 2 := ticket_of_check (i:=2) (r:=25) (n:=842) (c:=39458583769179080) (t:=maxT 25) (by decide +kernel) (by decide +kernel)
theorem ticket_3_3 : Ticket99_2403 3 3 := ticket_of_check (i:=2) (r:=26) (n:=809) (c:=38733846078597320) (t:=maxT 26) (by decide +kernel) (by decide +kernel)
theorem ticket_3_4 : Ticket99_2403 3 4 := ticket_of_check (i:=3) (r:=27) (n:=793) (c:=38009108388015560) (t:=maxT 27) (by decide +kernel) (by decide +kernel)
theorem ticket_3_5 : Ticket99_2403 3 5 := ticket_of_check (i:=3) (r:=28) (n:=765) (c:=37284370697433800) (t:=maxT 28) (by decide +kernel) (by decide +kernel)
theorem ticket_3_6 : Ticket99_2403 3 6 := ticket_of_check (i:=4) (r:=29) (n:=746) (c:=36559633006852040) (t:=maxT 29) (by decide +kernel) (by decide +kernel)
theorem ticket_3_7 : Ticket99_2403 3 7 := ticket_of_check (i:=5) (r:=30) (n:=726) (c:=35834895316270280) (t:=maxT 30) (by decide +kernel) (by decide +kernel)
theorem ticket_3_8 : Ticket99_2403 3 8 := ticket_of_check (i:=5) (r:=31) (n:=703) (c:=35110157625688520) (t:=maxT 31) (by decide +kernel) (by decide +kernel)
theorem ticket_3_9 : Ticket99_2403 3 9 := ticket_of_check (i:=5) (r:=32) (n:=681) (c:=34385419935106760) (t:=maxT 32) (by decide +kernel) (by decide +kernel)
theorem ticket_3_10 : Ticket99_2403 3 10 := ticket_of_check (i:=5) (r:=33) (n:=660) (c:=33660682244525000) (t:=maxT 33) (by decide +kernel) (by decide +kernel)
theorem ticket_4_1 : Ticket99_2403 4 1 := ticket_of_check (i:=3) (r:=27) (n:=793) (c:=38026659097522760) (t:=maxT 27) (by decide +kernel) (by decide +kernel)
theorem ticket_4_2 : Ticket99_2403 4 2 := ticket_of_check (i:=3) (r:=28) (n:=765) (c:=37369258654965320) (t:=maxT 28) (by decide +kernel) (by decide +kernel)
theorem ticket_4_3 : Ticket99_2403 4 3 := ticket_of_check (i:=4) (r:=29) (n:=746) (c:=36711858212407880) (t:=maxT 29) (by decide +kernel) (by decide +kernel)
theorem ticket_4_4 : Ticket99_2403 4 4 := ticket_of_check (i:=5) (r:=30) (n:=726) (c:=36054457769850440) (t:=maxT 30) (by decide +kernel) (by decide +kernel)
theorem ticket_4_5 : Ticket99_2403 4 5 := ticket_of_check (i:=5) (r:=30) (n:=726) (c:=35397057327293000) (t:=maxT 30) (by decide +kernel) (by decide +kernel)
theorem ticket_4_6 : Ticket99_2403 4 6 := ticket_of_check (i:=5) (r:=31) (n:=703) (c:=34739656884735560) (t:=maxT 31) (by decide +kernel) (by decide +kernel)
theorem ticket_4_7 : Ticket99_2403 4 7 := ticket_of_check (i:=5) (r:=32) (n:=681) (c:=34082256442178120) (t:=maxT 32) (by decide +kernel) (by decide +kernel)
theorem ticket_5_1 : Ticket99_2403 5 1 := ticket_of_check (i:=4) (r:=30) (n:=721) (c:=35869996735284680) (t:=maxT 30) (by decide +kernel) (by decide +kernel)
theorem ticket_5_2 : Ticket99_2403 5 2 := ticket_of_check (i:=5) (r:=31) (n:=703) (c:=35279933540751560) (t:=maxT 31) (by decide +kernel) (by decide +kernel)
theorem ticket_5_3 : Ticket99_2403 5 3 := ticket_of_check (i:=5) (r:=31) (n:=703) (c:=34689870346218440) (t:=maxT 31) (by decide +kernel) (by decide +kernel)
theorem ticket_5_4 : Ticket99_2403 5 4 := ticket_of_check (i:=5) (r:=32) (n:=681) (c:=34099807151685320) (t:=maxT 32) (by decide +kernel) (by decide +kernel)
theorem ticket_5_5 : Ticket99_2403 5 5 := ticket_of_check (i:=5) (r:=33) (n:=660) (c:=33509743957152200) (t:=maxT 33) (by decide +kernel) (by decide +kernel)
theorem ticket_6_1 : Ticket99_2403 6 1 := ticket_of_check (i:=5) (r:=33) (n:=660) (c:=33723972880364030) (t:=maxT 33) (by decide +kernel) (by decide +kernel)

theorem all_primary_tickets_2403 (b u : ℕ) (hb : 1 ≤ b) (hb6 : b ≤ 6)
    (hu : 1 ≤ u) (humax : u ≤ maxU99 0 b) : Ticket99_2403 b u := by
  interval_cases b
  · change u ≤ 13 at humax
    interval_cases u
    · exact ticket_1_1
    · exact ticket_1_2
    · exact ticket_1_3
    · exact ticket_1_4
    · exact ticket_1_5
    · exact ticket_1_6
    · exact ticket_1_7
    · exact ticket_1_8
    · exact ticket_1_9
    · exact ticket_1_10
    · exact ticket_1_11
    · exact ticket_1_12
    · exact ticket_1_13
  · change u ≤ 12 at humax
    interval_cases u
    · exact ticket_2_1
    · exact ticket_2_2
    · exact ticket_2_3
    · exact ticket_2_4
    · exact ticket_2_5
    · exact ticket_2_6
    · exact ticket_2_7
    · exact ticket_2_8
    · exact ticket_2_9
    · exact ticket_2_10
    · exact ticket_2_11
    · exact ticket_2_12
  · change u ≤ 10 at humax
    interval_cases u
    · exact ticket_3_1
    · exact ticket_3_2
    · exact ticket_3_3
    · exact ticket_3_4
    · exact ticket_3_5
    · exact ticket_3_6
    · exact ticket_3_7
    · exact ticket_3_8
    · exact ticket_3_9
    · exact ticket_3_10
  · change u ≤ 7 at humax
    interval_cases u
    · exact ticket_4_1
    · exact ticket_4_2
    · exact ticket_4_3
    · exact ticket_4_4
    · exact ticket_4_5
    · exact ticket_4_6
    · exact ticket_4_7
  · change u ≤ 5 at humax
    interval_cases u
    · exact ticket_5_1
    · exact ticket_5_2
    · exact ticket_5_3
    · exact ticket_5_4
    · exact ticket_5_5
  · change u ≤ 1 at humax
    have hu1 : u = 1 := by omega
    subst hu1; exact ticket_6_1

#print axioms main_accepted_2403
#print axioms tax99_sizes_2403
#print axioms all_primary_tickets_2403

end Koala6994.BankTaxChecks2403
