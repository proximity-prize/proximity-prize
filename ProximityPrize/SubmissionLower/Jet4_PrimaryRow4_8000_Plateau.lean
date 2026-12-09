import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_8000_Rank

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-!
# 2D Quartic `POS7 - NEG3` 4-Pivot Plateau Bound (`Jet4_PrimaryRow4_8000_Plateau`)

Proves the exact 4-pivot plateau rank bound for the `m_p = 8000` tapered `Row 4` bank
(`q ∈ [4667, 9200)`, `5,390,472` strips):
  `∑ i : BlockIndex8000, (if plateau8000 i then debit8000 i else 0) ≤ 19,379,655,517,049,412`
by:
1. Bounding `2 * plateau_rk ≤ ∑ z : Column, triangle8000 z ≤ ∑ POS(6-ray, OFF=30000) - ∑ NEG(2-ray {3,5}, OFF2=34533)`.
2. Collapsing all 7 `POS` interior regimes (`R1..R7`, `98.5%`) and all 3 `NEG` interior regimes (`N1..N3`, `99.5%`)
   in **2D** via pure-`Nat` cubic (`sumStride3`) × quartic (`sumStride4`) Newton forward differences!
-/

namespace Koala6978.Jet4.Row4Bank8000.Plateau

open Finset
open Low48PrimaryPivot (band_card fee2 cutFee twiceTri)
open PivotOpt8000 (Column Triple columnPoint pays charge)
open scoped BigOperators

private theorem nat_div_eq (a b : ℕ) : a.div b = a / b := rfl

/-! ## Part 3A: Charge-to-Triangle Bridge & 6-Ray `POS - NEG` Envelope -/

def triangle8000 (z : Column) : ℤ :=
  let p := columnPoint z
  if p.index ≤ 4667 then
    twiceTri (8000 + (p.index : ℤ) - (p.contact : ℤ) - 4667) -
      twiceTri (8000 + (p.index : ℤ) - (p.contact : ℤ) - 9200)
  else 0

def plateauRows8000 (z : Column) : Finset BlockIndex8000 :=
  univ.filter fun i => plateau8000 i ∧ pays (cap8000 i.1.val) i z

private theorem plateauRows8000_card_le (rows : Finset BlockIndex8000) (z : Column) :
    2 * ((rows.filter (fun i => plateau8000 i ∧ pays (cap8000 i.1.val) i z)).card : ℤ) ≤
      triangle8000 z := by
  let p := columnPoint z
  by_cases hp : p.index ≤ 4667
  · let T := ((Ico (0 : ℤ) (8000 + p.index)).product (Ico (4667 : ℤ) 9200)).filter
        fun x => (p.contact : ℤ) ≤ x.1 - x.2 ∧ x.1 - x.2 < 14000
    let encodeRow (i : BlockIndex8000) : ℤ × ℤ := (12666 - i.2.val, i.1.val)
    have ht : (rows.filter (fun i => plateau8000 i ∧ pays (cap8000 i.1.val) i z)).card ≤ T.card := by
      refine card_le_card_of_injOn encodeRow ?_ ?_
      · intro i hi
        have hi₂ := i.2.isLt
        have hm := (Finset.mem_filter.mp hi).2
        change (4667 ≤ i.1.val ∧ i.1.val < 9200) ∧
          p.index ≤ 4667 ∧ -((i.2.val : ℤ) - 4667) ≤ (p.index : ℤ) ∧
            p.contact < (8000 - (i.1.val : ℤ) - ((i.2.val : ℤ) - 4667)).toNat at hm
        obtain ⟨⟨hq0, hq1⟩, _, hl, hc⟩ := hm
        apply mem_filter.mpr
        refine ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨by dsimp [encodeRow]; omega, by dsimp [encodeRow]; omega⟩,
          mem_Ico.mpr ⟨by dsimp [encodeRow]; omega, by dsimp [encodeRow]; omega⟩⟩, ?_, ?_⟩
        · change (p.contact : ℤ) ≤ 12666 - (i.2.val : ℤ) - (i.1.val : ℤ); omega
        · change (12666 - (i.2.val : ℤ) - (i.1.val : ℤ)) < 14000; omega
      · intro i _ j _ hh
        have hi := congrArg Prod.snd hh
        have hj := congrArg Prod.fst hh
        change (i.1.val : ℤ) = j.1.val at hi
        change (12666 : ℤ) - (i.2.val : ℤ) = 12666 - (j.2.val : ℤ) at hj
        apply Prod.ext <;> apply Fin.ext <;> omega
    apply le_trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr ht) (by decide : (0 : ℤ) ≤ 2))
    apply le_of_eq
    have hcontact : p.contact ≤ 14000 := by
      rw [PivotOpt8000.contact_eq_gain]
      have hs := min_le_left (p.room + p.floorChoice)
        (min (p.b + p.c - p.floorChoice) (p.b + (1390 - p.f) - 2 * p.floorChoice))
      change p.gainAt p.floorChoice ≤ p.room + p.floorChoice at hs
      have hb : p.floorChoice ≤ p.room := by
        unfold Triple.floorChoice Triple.fourthCap; omega
      have hb' : p.floorChoice ≤ p.b / 3 := by
        unfold Triple.floorChoice Triple.fourthCap; omega
      unfold Triple.index Triple.room at *; omega
    have he : 2 * (T.card : ℤ) = fee2 0 (8000 + p.index) 4667 9200 p.contact 14000 :=
      band_card _ _ _ _ _ _ (by omega) (by decide) (by omega)
    rw [he]
    unfold fee2 cutFee triangle8000
    change (twiceTri _ - twiceTri _ - (twiceTri _ - twiceTri _)) -
      (twiceTri _ - twiceTri _ - (twiceTri _ - twiceTri _)) = _
    simp only [show (columnPoint z).index ≤ 4667 from hp, ite_true]
    have hz (n : ℤ) (hn : n ≤ 0) : twiceTri n = 0 := by simp [twiceTri, max_eq_left hn]
    rw [hz (0 - ↑p.contact - 4667) (by omega), hz (0 - ↑p.contact - 9200) (by omega),
      hz (8000 + ↑p.index - 14000 - 4667) (by omega),
      hz (0 - 14000 - 4667) (by decide),
      hz (8000 + ↑p.index - 14000 - 9200) (by omega),
      hz (0 - 14000 - 9200) (by decide)]
    simp [p]
  · have hz : (rows.filter (fun i => plateau8000 i ∧ pays (cap8000 i.1.val) i z)) = ∅ := by
      ext i; simp [pays, p, hp]
    simp [hz, triangle8000, p, hp]

theorem plateau_total8000 :
    2 * (↑(∑ i : BlockIndex8000, if plateau8000 i then debit8000 i else 0) : ℤ) ≤
      ∑ z : Column, triangle8000 z := by
  let f : BlockIndex8000 → Column → ℤ := fun i z =>
    if plateau8000 i ∧ pays (cap8000 i.1.val) i z then 1 else 0
  have hwrite (i : BlockIndex8000) :
      ((if plateau8000 i then debit8000 i else 0 : ℕ) : ℤ) = ∑ z, f i z := by
    by_cases hp : plateau8000 i
    · simp only [hp, ite_true, debit8000, Nat.cast_sum]
      refine sum_congr rfl fun z _ => ?_
      by_cases hq : pays (cap8000 i.1.val) i z <;> simp [f, charge, hp, hq]
    · simp [f, hp]
  push_cast only [Nat.cast_sum]
  simp_rw [hwrite]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun z _ => ?_
  have he : (∑ i : BlockIndex8000, f i z) = ((plateauRows8000 z).card : ℤ) :=
    (natCast_card_filter (fun i : BlockIndex8000 => plateau8000 i ∧ pays (cap8000 i.1.val) i z) univ).symm
  rw [he]
  exact plateauRows8000_card_le univ z

private theorem nat_from_lower {a b : ℕ} (h : ∀ n, n ≤ a ↔ n ≤ b) : a = b :=
  le_antisymm ((h a).mp le_rfl) ((h b).mpr le_rfl)

private theorem gain_closed8000 (w k p q : ℕ) :
    let u := min k (min ((p - w) / 2) ((q - w) / 3))
    min (w + u) (min (p - u) (q - 2 * u)) =
      min (w + k) (min p (min q (min ((w + p) / 2) ((2 * w + q) / 3)))) := by
  dsimp only
  apply nat_from_lower; intro n
  let u := min k (min ((p - w) / 2) ((q - w) / 3))
  change n ≤ min (w + u) (min (p - u) (q - 2 * u)) ↔ _
  simp only [le_min_iff]
  have hcup : u ≤ k := min_le_left _ _
  have hp0 : u ≤ (p - w) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hq0 : u ≤ (q - w) / 3 := le_trans (min_le_right _ _) (min_le_right _ _)
  by_cases hp : p < w
  · have hz : u = 0 := by omega
    rw [hz]; omega
  by_cases hq : q < w
  · have hz : u = 0 := by omega
    rw [hz]; omega
  constructor
  · rintro ⟨ha, hb, hc⟩; omega
  · rintro ⟨hk, hp', hq', hpq, hqq⟩
    have hcap : n - w ≤ u := le_min (by omega) (le_min (by omega) (by omega))
    omega

theorem contact_gain8000 (p : Triple) :
    p.contact = p.c + 2 * p.f + p.room +
      min (p.room + min (min (p.b / 3) p.room) (1390 - p.f))
        (min (p.b + p.c) (min (p.b + (1390 - p.f))
          (min ((p.room + (p.b + p.c)) / 2) ((2 * p.room + (p.b + (1390 - p.f))) / 3)))) := by
  rw [PivotOpt8000.contact_eq_gain]
  exact congrArg (fun z : ℕ => p.c + 2 * p.f + p.room + z)
    (gain_closed8000 p.room p.fourthCap (p.b + p.c) (p.b + (1390 - p.f)))

private theorem amin8000 (a b c : ℕ) : a + min b c = min (a + b) (a + c) := by omega
private theorem dmin8000 (a : ℤ) (b c : ℕ) : a - ((min b c : ℕ) : ℤ) = max (a - b) (a - c) := by omega

/-- Six-ray intercepts (shifted by `+30000` so every intercept is strictly positive in `ℕ`). -/
def b0F (r f c : ℕ) : ℕ :=
  let w := Nat.sub 4667 (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))
  let u := Nat.sub 1390 f
  let base := Nat.sub (Nat.add (Nat.add (Nat.add 33333 (Nat.mul 2 r)) c) f) w
  Nat.sub (Nat.sub base r) (kMinN c u)

def b1F (r f c : ℕ) : ℕ :=
  let w := Nat.sub 4667 (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))
  let base := Nat.sub (Nat.add (Nat.add (Nat.add 33333 (Nat.mul 2 r)) c) f) w
  Nat.sub base (Nat.div (Nat.add w c) 2)

def b2F (r f c : ℕ) : ℕ :=
  let w := Nat.sub 4667 (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))
  let u := Nat.sub 1390 f
  let base := Nat.sub (Nat.add (Nat.add (Nat.add 33333 (Nat.mul 2 r)) c) f) w
  Nat.sub base (Nat.div (Nat.sub (Nat.add (Nat.mul 2 w) u) r) 3)

def b3F (r f c : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add 23999 (Nat.mul 3 r)) (Nat.mul 5 c)) (Nat.mul 7 f)

def b4F (r f c : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add 22609 (Nat.mul 3 r)) (Nat.mul 5 c)) (Nat.mul 8 f)

def b5F (r f c : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add 19332 (Nat.mul 4 r)) (Nat.mul 7 c)) (Nat.mul 10 f)

def max6At (r f c x : ℕ) : ℤ :=
  max (max (max (max (max
    ((b0F r f c : ℤ) + 3 * x - 30000)
    ((b1F r f c : ℤ) + 6 * x - 30000))
    ((b2F r f c : ℤ) + 7 * x - 30000))
    ((b3F r f c : ℤ) + 8 * x - 30000))
    ((b4F r f c : ℤ) + 9 * x - 30000))
    ((b5F r f c : ℤ) + 12 * x - 30000)

theorem exact_argument8000 (c f r x : ℕ) (hr : r < 3) (hf : f ≤ 1390)
    (hi : 3 * x + r + 2 * c + 3 * f ≤ 4667) :
    let p : Triple := ⟨3 * x + r, c, f⟩
    8000 + (p.index : ℤ) - (p.contact : ℤ) - 4667 = max6At r f c x := by
  let p : Triple := ⟨3 * x + r, c, f⟩
  let a : ℤ := 3333 + (p.index : ℤ) - ((p.c + 2 * p.f + p.room : ℕ) : ℤ)
  let w : ℤ := 4667 - 2 * (c : ℤ) - 3 * (f : ℤ)
  let u : ℤ := 1390 - (f : ℤ)
  let z : ℤ := 3333 + 2 * (r : ℤ) + c + f - w
  let b := p.b
  let v := p.room
  let C := 1390 - f
  let pr := fun n : ℕ => a - (n : ℤ)
  let A := pr (v + b / 3)
  let B := pr (v + v)
  let D := pr (v + C)
  let E := pr (b + c)
  let F := pr (b + C)
  let G := pr ((v + (b + c)) / 2)
  let H := pr ((2 * v + (b + C)) / 3)
  change 8000 + (p.index : ℤ) - (p.contact : ℤ) - 4667 = _
  have form : 8000 + (p.index : ℤ) - (p.contact : ℤ) - 4667 =
      max (max (max (max (max (max E F) G) H) A) D) B := by
    rw [contact_gain8000]
    push_cast only [Nat.cast_add]
    have h (t : ℕ) : 8000 + (p.index : ℤ) -
        (((p.c : ℤ) + ((2 * p.f : ℕ) : ℤ)) + (p.room : ℤ) + (t : ℤ)) - 4667 = pr t := by
      dsimp [pr, a]; push_cast; ring
    rw [h]
    dsimp only [A, B, D, E, F, G, H, pr, b, v, C]
    simp only [amin8000, dmin8000]
    simp only [show p.c = c from rfl, show p.f = f from rfl]
    ac_rfl
  have hw_nn : 2 * c + 3 * f ≤ 4667 := by omega
  have hEF : max E F = (b0F r f c : ℤ) + 3 * (x : ℤ) - 30000 := by
    dsimp only [E, F, pr, a, b, v, C, p, b0F]
    rw [kMinN_eq]
    simp only [Triple.index, Triple.room, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
    omega
  have hG : G = (b1F r f c : ℤ) + 6 * (x : ℤ) - 30000 := by
    dsimp only [G, pr, a, b, v, p, b1F]
    simp only [Triple.index, Triple.room, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
    omega
  have hH : H = (b2F r f c : ℤ) + 7 * (x : ℤ) - 30000 := by
    dsimp only [H, pr, a, b, v, C, p, b2F]
    simp only [Triple.index, Triple.room, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
    omega
  have hA : A = (b3F r f c : ℤ) + 8 * (x : ℤ) - 30000 := by
    dsimp only [A, pr, a, b, v, p, b3F]
    simp only [Triple.index, Triple.room, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
    omega
  have hD : D = (b4F r f c : ℤ) + 9 * (x : ℤ) - 30000 := by
    dsimp only [D, pr, a, b, v, C, p, b4F]
    simp only [Triple.index, Triple.room, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
    omega
  have hB : B = (b5F r f c : ℤ) + 12 * (x : ℤ) - 30000 := by
    dsimp only [B, pr, a, v, p, b5F]
    simp only [Triple.index, Triple.room, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
    omega
  rw [form, hEF, hG, hH, hA, hD, hB]; rfl

theorem twiceTri_mono {a b : ℤ} (h : a ≤ b) : twiceTri a ≤ twiceTri b := by
  unfold twiceTri
  have h1 : max 0 a ≤ max 0 b := max_le_max_left 0 h
  have h2 : 0 ≤ max 0 a := le_max_left 0 a
  nlinarith

def kCeilN (a b d : ℕ) : ℕ :=
  cond (Nat.ble a b) 0 (Nat.div (Nat.add (Nat.sub a b) (Nat.sub d 1)) d)

theorem kCeilN_eq_zero {a b d : ℕ} (h : a ≤ b) : kCeilN a b d = 0 := by
  unfold kCeilN; rw [Nat.ble_eq_true_of_le h, Bool.cond_true]

theorem kCeilN_eq_div {a b d : ℕ} (hd : 0 < d) (h : b ≤ a) :
    kCeilN a b d = (a - b + (d - 1)) / d := by
  unfold kCeilN
  by_cases hab : a ≤ b
  · rw [Nat.ble_eq_true_of_le hab, Bool.cond_true]
    have heq : a - b = 0 := by omega
    rw [heq, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
  · have hb : Nat.ble a b = false := Bool.eq_false_iff.mpr fun e => hab (Nat.le_of_ble_eq_true e)
    rw [hb, Bool.cond_false]; rfl

theorem le_iff_kCeilN_le {a b d x : ℕ} (hd : 0 < d) :
    (a : ℤ) ≤ (b : ℤ) + (d : ℤ) * x ↔ kCeilN a b d ≤ x := by
  unfold kCeilN
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, Bool.cond_true]
    constructor <;> intro _ <;> nlinarith
  · have hb : Nat.ble a b = false := Bool.eq_false_iff.mpr fun e => h (Nat.le_of_ble_eq_true e)
    rw [hb, Bool.cond_false]
    change (a : ℤ) ≤ (b : ℤ) + (d : ℤ) * x ↔ (a - b + (d - 1)) / d ≤ x
    constructor
    · intro hx
      have h1 : a - b ≤ d * x := by
        have h1z : ((a - b : ℕ) : ℤ) ≤ ((d * x : ℕ) : ℤ) := by
          have hsub : ((a - b : ℕ) : ℤ) = (a : ℤ) - b := by omega
          push_cast; linarith
        exact_mod_cast h1z
      have h2 : a - b + (d - 1) < (x + 1) * d := by
        have hsub : d - 1 + 1 = d := by omega
        have hmul : (x + 1) * d = d * x + d := by ring
        omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd).mpr h2)
    · intro hx
      have h1 : (a - b + (d - 1)) / d * d ≤ x * d := Nat.mul_le_mul_right d hx
      have h2 := Nat.div_add_mod (a - b + (d - 1)) d
      have h3 := Nat.mod_lt (a - b + (d - 1)) hd
      have hsub : d - 1 + 1 = d := by omega
      have hcomm1 : d * ((a - b + (d - 1)) / d) = (a - b + (d - 1)) / d * d := Nat.mul_comm _ _
      have hcomm2 : x * d = d * x := Nat.mul_comm _ _
      have h4 : a - b ≤ d * x := by omega
      have h4z : ((a - b : ℕ) : ℤ) ≤ ((d * x : ℕ) : ℤ) := by exact_mod_cast h4
      have hsubz : ((a - b : ℕ) : ℤ) = (a : ℤ) - b := by omega
      push_cast at h4z; linarith

def poly6 (a d n : ℕ) : ℕ :=
  cond (Nat.beq n 0) 0 (
    let n1 := Nat.sub n 1
    let t1 := Nat.mul (Nat.mul 6 n) (Nat.mul a (Nat.add a 1))
    let t2 := Nat.mul (Nat.mul (Nat.mul 3 d) (Nat.add (Nat.mul 2 a) 1)) (Nat.mul n n1)
    let t3 := Nat.mul (Nat.mul d d) (Nat.mul (Nat.mul n n1) (Nat.sub (Nat.mul 2 n) 1))
    Nat.div (Nat.add (Nat.add t1 t2) t3) 6)

theorem six_mul_poly6 (a d n : ℕ) :
    6 * (poly6 a d n : ℤ) =
      6 * (n : ℤ) * a * (a + 1) + 3 * d * (2 * a + 1) * n * (n - 1) +
        d * d * n * (n - 1) * (2 * n - 1) := by
  unfold poly6
  induction n with
  | zero => simp
  | succ k ih =>
    have hne : Nat.beq (k + 1) 0 = false := rfl
    rw [hne, Bool.cond_false]
    -- Show numerator is divisible by 6
    have hdvd : 6 ∣ (6 * (k + 1) * (a * (a + 1)) +
        3 * d * (2 * a + 1) * ((k + 1) * k) +
        d * d * ((k + 1) * k * (2 * (k + 1) - 1))) := by
      have h2 : 2 ∣ (k + 1) * k := Nat.even_mul_pred_self (k + 1) |>.two_dvd
      have h6 : 6 ∣ (k + 1) * k * (2 * k + 1) := by
        clear ih hne h2
        induction k with
        | zero => simp
        | succ m ihm =>
          obtain ⟨t, ht⟩ := ihm
          refine ⟨t + (m + 1) * (m + 1), by linarith⟩
      obtain ⟨m2, hm2⟩ := h2
      obtain ⟨m6, hm6⟩ := h6
      refine ⟨(k + 1) * (a * (a + 1)) + d * (2 * a + 1) * m2 + d * d * m6, ?_⟩
      have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hsub]
      linear_combination (3 * d * (2 * a + 1)) * hm2 + (d * d) * hm6
    have hmul := Nat.mul_div_cancel' hdvd
    have hcast : ((Nat.div (Nat.add (Nat.add
        (Nat.mul (Nat.mul 6 (k + 1)) (Nat.mul a (Nat.add a 1)))
        (Nat.mul (Nat.mul (Nat.mul 3 d) (Nat.add (Nat.mul 2 a) 1)) (Nat.mul (k + 1) (Nat.sub (k + 1) 1))))
        (Nat.mul (Nat.mul d d) (Nat.mul (Nat.mul (k + 1) (Nat.sub (k + 1) 1)) (Nat.sub (Nat.mul 2 (k + 1)) 1)))) 6 : ℕ) : ℤ) * 6 =
      ((6 * (k + 1) * (a * (a + 1)) + 3 * d * (2 * a + 1) * ((k + 1) * k) +
        d * d * ((k + 1) * k * (2 * (k + 1) - 1)) : ℕ) : ℤ) := by
      exact_mod_cast (by rw [Nat.mul_comm]; exact hmul)
    have hsub2 : ((2 * (k + 1) - 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by omega
    dsimp only
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, Nat.add_sub_cancel] at hcast ⊢
    push_cast at hcast ⊢
    rw [hsub2] at hcast ⊢
    linarith

theorem poly6_eq (a d n : ℕ) :
    (poly6 a d n : ℤ) = ∑ x ∈ range n, twiceTri ((a : ℤ) + (d : ℤ) * x) := by
  have h6 : 6 * (∑ x ∈ range n, twiceTri ((a : ℤ) + (d : ℤ) * x)) = 6 * (poly6 a d n : ℤ) := by
    rw [six_mul_poly6]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, mul_add, ih]
      have hpos : (0 : ℤ) ≤ (a : ℤ) + (d : ℤ) * k := by positivity
      have htt : twiceTri ((a : ℤ) + (d : ℤ) * k) = ((a : ℤ) + d * k) * ((a : ℤ) + d * k + 1) := by
        unfold twiceTri; rw [max_eq_right hpos]
      rw [htt]; push_cast; ring
  omega

def clipN (off lo hi b d : ℕ) : ℕ :=
  let st := kMaxN lo (kCeilN off b d)
  cond (Nat.ble hi st) 0 (poly6 (Nat.sub (Nat.add b (Nat.mul d st)) off) d (Nat.sub hi st))

theorem clipN_eq (off lo hi b d : ℕ) (hd : 0 < d) :
    (clipN off lo hi b d : ℤ) = ∑ x ∈ Ico lo hi, twiceTri ((b : ℤ) + (d : ℤ) * x - off) := by
  unfold clipN
  dsimp only
  rw [kMaxN_eq]
  set st := max lo (kCeilN off b d)
  by_cases hle : hi ≤ st
  · rw [Nat.ble_eq_true_of_le hle, Bool.cond_true]
    symm
    apply sum_eq_zero; intro x hx
    have hxge : lo ≤ x := (mem_Ico.mp hx).1
    have hxlt : x < hi := (mem_Ico.mp hx).2
    have hlt : ¬ kCeilN off b d ≤ x := by
      rcases le_max_iff.mp hle with h | h <;> omega
    have hneg : (b : ℤ) + (d : ℤ) * x - off ≤ 0 := by
      have := (le_iff_kCeilN_le (a := off) (b := b) (d := d) (x := x) hd).not.mpr hlt
      omega
    unfold twiceTri; rw [max_eq_left hneg]; ring
  · have hb : Nat.ble hi st = false := Bool.eq_false_iff.mpr fun e => hle (Nat.le_of_ble_eq_true e)
    rw [hb, Bool.cond_false, poly6_eq]
    have hst_ge : lo ≤ st := le_max_left _ _
    have hst_le : st ≤ hi := by omega
    rw [← sum_Ico_consecutive (fun x => twiceTri ((b : ℤ) + (d : ℤ) * x - off)) hst_ge hst_le]
    have hzero : ∑ x ∈ Ico lo st, twiceTri ((b : ℤ) + (d : ℤ) * x - off) = 0 := by
      apply sum_eq_zero; intro x hx
      have hxlt : x < st := (mem_Ico.mp hx).2
      have hxge : lo ≤ x := (mem_Ico.mp hx).1
      have hlt : ¬ kCeilN off b d ≤ x := by omega
      have hneg : (b : ℤ) + (d : ℤ) * x - off ≤ 0 := by
        have := (le_iff_kCeilN_le (a := off) (b := b) (d := d) (x := x) hd).not.mpr hlt
        omega
      unfold twiceTri; rw [max_eq_left hneg]; ring
    rw [hzero, zero_add, sum_Ico_eq_sum_range]
    have hge_off : off ≤ b + d * st := by
      have h1 := (le_iff_kCeilN_le (a := off) (b := b) (d := d) (x := st) hd).mpr (le_max_right _ _)
      omega
    refine sum_congr rfl fun k _ => ?_
    congr 1
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
    rw [Nat.cast_sub hge_off]
    push_cast; ring

def evalPosGen (r f c : ℕ) : ℕ :=
  let c2f3 := Nat.add (Nat.mul 2 c) (Nat.mul 3 f)
  let n := Nat.div (Nat.sub (Nat.sub 4670 r) c2f3) 3
  cond (Nat.beq n 0) 0 (
    let b0 := b0F r f c
    let b1 := b1F r f c
    let b2 := b2F r f c
    let b3 := b3F r f c
    let b4 := b4F r f c
    let b5 := b5F r f c
    let hi0 := kMinN n (kMinN (kCeilN b0 b1 3) (kMinN (kCeilN b0 b2 4)
                 (kMinN (kCeilN b0 b3 5) (kMinN (kCeilN b0 b4 6) (kCeilN b0 b5 9)))))
    let a0 := clipN 30000 0 hi0 b0 3
    let hi1 := kMinN n (kMinN (kCeilN b1 b2 1) (kMinN (kCeilN b1 b3 2)
                 (kMinN (kCeilN b1 b4 3) (kCeilN b1 b5 6))))
    let a1 := cond (Nat.ble hi1 hi0) 0 (clipN 30000 hi0 hi1 b1 6)
    let lo2 := kMaxN hi0 hi1
    let hi2 := kMinN n (kMinN (kCeilN b2 b3 1) (kMinN (kCeilN b2 b4 2) (kCeilN b2 b5 5)))
    let a2 := cond (Nat.ble hi2 lo2) 0 (clipN 30000 lo2 hi2 b2 7)
    let lo3 := kMaxN lo2 hi2
    let hi3 := kMinN n (kMinN (kCeilN b3 b4 1) (kCeilN b3 b5 4))
    let a3 := cond (Nat.ble hi3 lo3) 0 (clipN 30000 lo3 hi3 b3 8)
    let lo4 := kMaxN lo3 hi3
    let hi4 := kMinN n (kCeilN b4 b5 3)
    let a4 := cond (Nat.ble hi4 lo4) 0 (clipN 30000 lo4 hi4 b4 9)
    let lo5 := kMaxN lo4 hi4
    let a5 := cond (Nat.ble n lo5) 0 (clipN 30000 lo5 n b5 12)
    Nat.add (Nat.add (Nat.add (Nat.add (Nat.add a0 a1) a2) a3) a4) a5)

def evalNegGen (r f c : ℕ) : ℕ :=
  let c2f3 := Nat.add (Nat.mul 2 c) (Nat.mul 3 f)
  let n := Nat.div (Nat.sub (Nat.sub 4670 r) c2f3) 3
  cond (Nat.beq n 0) 0 (
    let b3 := b3F r f c
    let b5 := b5F r f c
    let t35 := kMinN n (kCeilN b3 b5 4)
    Nat.add (clipN 34533 0 t35 b3 8) (clipN 34533 t35 n b5 12))

private theorem cond_ble_clipN (off lo hi b d : ℕ) (hd : 0 < d) :
    ((cond (Nat.ble hi lo) 0 (clipN off lo hi b d) : ℕ) : ℤ) =
      ∑ x ∈ Ico lo (max lo hi), twiceTri ((b : ℤ) + (d : ℤ) * x - off) := by
  by_cases h : hi ≤ lo
  · rw [Nat.ble_eq_true_of_le h, Bool.cond_true, max_eq_left h, Ico_self, sum_empty]; rfl
  · have hb : Nat.ble hi lo = false := Bool.eq_false_iff.mpr fun e => h (Nat.le_of_ble_eq_true e)
    rw [hb, Bool.cond_false, max_eq_right (by omega), clipN_eq off lo hi b d hd]

private theorem ray_ge_of_kCeilN_le {bi bj mi mj x : ℕ} (hm : mi < mj)
    (h : kCeilN bi bj (mj - mi) ≤ x) :
    (bi : ℤ) + (mi : ℤ) * x ≤ (bj : ℤ) + (mj : ℤ) * x := by
  have h1 := (le_iff_kCeilN_le (a := bi) (b := bj) (d := mj - mi) (x := x) (by omega)).mpr h
  have hsub : ((mj - mi : ℕ) : ℤ) = (mj : ℤ) - mi := by omega
  rw [hsub] at h1; linarith

private theorem ray_lt_of_lt_kCeilN {bi bj mi mj x : ℕ} (hm : mi < mj)
    (h : x < kCeilN bi bj (mj - mi)) :
    (bj : ℤ) + (mj : ℤ) * x ≤ (bi : ℤ) + (mi : ℤ) * x := by
  have h1 := (le_iff_kCeilN_le (a := bi) (b := bj) (d := mj - mi) (x := x) (by omega)).not.mpr (by omega)
  have hsub : ((mj - mi : ℕ) : ℤ) = (mj : ℤ) - mi := by omega
  rw [hsub] at h1; linarith

private theorem max6_eq_0 {a0 a1 a2 a3 a4 a5 : ℤ}
    (h1 : a1 ≤ a0) (h2 : a2 ≤ a0) (h3 : a3 ≤ a0) (h4 : a4 ≤ a0) (h5 : a5 ≤ a0) :
    max (max (max (max (max a0 a1) a2) a3) a4) a5 = a0 := by
  rw [max_eq_left h1, max_eq_left h2, max_eq_left h3, max_eq_left h4, max_eq_left h5]

private theorem max6_eq_1 {a0 a1 a2 a3 a4 a5 : ℤ}
    (h0 : a0 ≤ a1) (h2 : a2 ≤ a1) (h3 : a3 ≤ a1) (h4 : a4 ≤ a1) (h5 : a5 ≤ a1) :
    max (max (max (max (max a0 a1) a2) a3) a4) a5 = a1 := by
  rw [max_eq_right h0, max_eq_left h2, max_eq_left h3, max_eq_left h4, max_eq_left h5]

private theorem max6_eq_2 {a0 a1 a2 a3 a4 a5 : ℤ}
    (h0 : a0 ≤ a2) (h1 : a1 ≤ a2) (h3 : a3 ≤ a2) (h4 : a4 ≤ a2) (h5 : a5 ≤ a2) :
    max (max (max (max (max a0 a1) a2) a3) a4) a5 = a2 := by
  rw [max_eq_right (max_le h0 h1), max_eq_left h3, max_eq_left h4, max_eq_left h5]

private theorem max6_eq_3 {a0 a1 a2 a3 a4 a5 : ℤ}
    (h0 : a0 ≤ a3) (h1 : a1 ≤ a3) (h2 : a2 ≤ a3) (h4 : a4 ≤ a3) (h5 : a5 ≤ a3) :
    max (max (max (max (max a0 a1) a2) a3) a4) a5 = a3 := by
  rw [max_eq_right (max_le (max_le h0 h1) h2), max_eq_left h4, max_eq_left h5]

private theorem max6_eq_4 {a0 a1 a2 a3 a4 a5 : ℤ}
    (h0 : a0 ≤ a4) (h1 : a1 ≤ a4) (h2 : a2 ≤ a4) (h3 : a3 ≤ a4) (h5 : a5 ≤ a4) :
    max (max (max (max (max a0 a1) a2) a3) a4) a5 = a4 := by
  rw [max_eq_right (max_le (max_le (max_le h0 h1) h2) h3), max_eq_left h5]

private theorem max6_eq_5 {a0 a1 a2 a3 a4 a5 : ℤ}
    (h0 : a0 ≤ a5) (h1 : a1 ≤ a5) (h2 : a2 ≤ a5) (h3 : a3 ≤ a5) (h4 : a4 ≤ a5) :
    max (max (max (max (max a0 a1) a2) a3) a4) a5 = a5 := by
  rw [max_eq_right (max_le (max_le (max_le (max_le h0 h1) h2) h3) h4)]

theorem evalPosGen_eq (r f c : ℕ) :
    (evalPosGen r f c : ℤ) =
      ∑ x ∈ range ((4670 - r - (2 * c + 3 * f)) / 3), twiceTri (max6At r f c x) := by
  unfold evalPosGen
  dsimp only
  set n := Nat.div (Nat.sub (Nat.sub 4670 r) (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))) 3
  change ((cond (Nat.beq n 0) 0 _ : ℕ) : ℤ) = ∑ x ∈ range n, twiceTri (max6At r f c x)
  by_cases hn : n = 0
  · rw [hn]; simp
  · have hbn : Nat.beq n 0 = false := Bool.eq_false_iff.mpr fun e => hn (Nat.eq_of_beq_eq_true e)
    rw [hbn, Bool.cond_false]
    set b0 := b0F r f c; set b1 := b1F r f c; set b2 := b2F r f c
    set b3 := b3F r f c; set b4 := b4F r f c; set b5 := b5F r f c
    set hi0 := min n (min (kCeilN b0 b1 3) (min (kCeilN b0 b2 4)
                 (min (kCeilN b0 b3 5) (min (kCeilN b0 b4 6) (kCeilN b0 b5 9)))))
    set hi1 := min n (min (kCeilN b1 b2 1) (min (kCeilN b1 b3 2)
                 (min (kCeilN b1 b4 3) (kCeilN b1 b5 6))))
    set lo2 := max hi0 hi1
    set hi2 := min n (min (kCeilN b2 b3 1) (min (kCeilN b2 b4 2) (kCeilN b2 b5 5)))
    set lo3 := max lo2 hi2
    set hi3 := min n (min (kCeilN b3 b4 1) (kCeilN b3 b5 4))
    set lo4 := max lo3 hi3
    set hi4 := min n (kCeilN b4 b5 3)
    set lo5 := max lo4 hi4
    have h0n : hi0 ≤ n := min_le_left _ _
    have h1n : hi1 ≤ n := min_le_left _ _
    have h2n : hi2 ≤ n := min_le_left _ _
    have h3n : hi3 ≤ n := min_le_left _ _
    have h4n : hi4 ≤ n := min_le_left _ _
    have hlo2n : lo2 ≤ n := max_le h0n h1n
    have hlo3n : lo3 ≤ n := max_le hlo2n h2n
    have hlo4n : lo4 ≤ n := max_le hlo3n h3n
    have hlo5n : lo5 ≤ n := max_le hlo4n h4n
    have hord : 0 ≤ hi0 ∧ hi0 ≤ lo2 ∧ lo2 ≤ lo3 ∧ lo3 ≤ lo4 ∧ lo4 ≤ lo5 ∧ lo5 ≤ n :=
      ⟨Nat.zero_le _, le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _, hlo5n⟩
    simp only [kMinN_eq, kMaxN_eq, Nat.add_eq, Nat.cast_add]
    rw [clipN_eq 30000 0 hi0 b0 3 (by decide),
        cond_ble_clipN 30000 hi0 hi1 b1 6 (by decide),
        cond_ble_clipN 30000 lo2 hi2 b2 7 (by decide),
        cond_ble_clipN 30000 lo3 hi3 b3 8 (by decide),
        cond_ble_clipN 30000 lo4 hi4 b4 9 (by decide),
        cond_ble_clipN 30000 lo5 n b5 12 (by decide)]
    rw [max_eq_right hord.2.2.2.2.2]
    rw [range_eq_Ico,
        ← sum_Ico_consecutive (fun x => twiceTri (max6At r f c x)) (Nat.zero_le lo5) hord.2.2.2.2.2,
        ← sum_Ico_consecutive (fun x => twiceTri (max6At r f c x)) (Nat.zero_le lo4) hord.2.2.2.2.1,
        ← sum_Ico_consecutive (fun x => twiceTri (max6At r f c x)) (Nat.zero_le lo3) hord.2.2.2.1,
        ← sum_Ico_consecutive (fun x => twiceTri (max6At r f c x)) (Nat.zero_le lo2) hord.2.2.1,
        ← sum_Ico_consecutive (fun x => twiceTri (max6At r f c x)) hord.1 hord.2.1]
    -- On each Ico piece, the active ray dominates all 5 other rays (O(1) lattice lemmas, zero omega on max/min)!
    let L0 (x : ℕ) : ℤ := (b0 : ℤ) + 3 * x - 30000
    let L1 (x : ℕ) : ℤ := (b1 : ℤ) + 6 * x - 30000
    let L2 (x : ℕ) : ℤ := (b2 : ℤ) + 7 * x - 30000
    let L3 (x : ℕ) : ℤ := (b3 : ℤ) + 8 * x - 30000
    let L4 (x : ℕ) : ℤ := (b4 : ℤ) + 9 * x - 30000
    let L5 (x : ℕ) : ℤ := (b5 : ℤ) + 12 * x - 30000
    have hmax (x : ℕ) : max6At r f c x = max (max (max (max (max (L0 x) (L1 x)) (L2 x)) (L3 x)) (L4 x)) (L5 x) := rfl
    have hgt0 (x : ℕ) (hx : hi0 ≤ x) (hxn : x < n) :
        L0 x ≤ max (max (max (max (L1 x) (L2 x)) (L3 x)) (L4 x)) (L5 x) := by
      have h1 : min (kCeilN b0 b1 3) (min (kCeilN b0 b2 4)
          (min (kCeilN b0 b3 5) (min (kCeilN b0 b4 6) (kCeilN b0 b5 9)))) ≤ x :=
        (min_le_iff.mp hx).resolve_left (not_le_of_gt hxn)
      rcases min_le_iff.mp h1 with h | h1
      · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left
          (by have := ray_ge_of_kCeilN_le (mi := 3) (mj := 6) (by decide) h; push_cast at this; dsimp [L0, L1]; linarith))))
      rcases min_le_iff.mp h1 with h | h1
      · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_right
          (by have := ray_ge_of_kCeilN_le (mi := 3) (mj := 7) (by decide) h; push_cast at this; dsimp [L0, L2]; linarith))))
      rcases min_le_iff.mp h1 with h | h1
      · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_right
          (by have := ray_ge_of_kCeilN_le (mi := 3) (mj := 8) (by decide) h; push_cast at this; dsimp [L0, L3]; linarith)))
      rcases min_le_iff.mp h1 with h | h
      · exact le_max_of_le_left (le_max_of_le_right
          (by have := ray_ge_of_kCeilN_le (mi := 3) (mj := 9) (by decide) h; push_cast at this; dsimp [L0, L4]; linarith))
      · exact le_max_of_le_right
          (by have := ray_ge_of_kCeilN_le (mi := 3) (mj := 12) (by decide) h; push_cast at this; dsimp [L0, L5]; linarith)
    have hgt1 (x : ℕ) (hx : hi1 ≤ x) (hxn : x < n) :
        L1 x ≤ max (max (max (L2 x) (L3 x)) (L4 x)) (L5 x) := by
      have h1 : min (kCeilN b1 b2 1) (min (kCeilN b1 b3 2)
          (min (kCeilN b1 b4 3) (kCeilN b1 b5 6))) ≤ x :=
        (min_le_iff.mp hx).resolve_left (not_le_of_gt hxn)
      rcases min_le_iff.mp h1 with h | h1
      · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left
          (by have := ray_ge_of_kCeilN_le (mi := 6) (mj := 7) (by decide) h; push_cast at this; dsimp [L1, L2]; linarith)))
      rcases min_le_iff.mp h1 with h | h1
      · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_right
          (by have := ray_ge_of_kCeilN_le (mi := 6) (mj := 8) (by decide) h; push_cast at this; dsimp [L1, L3]; linarith)))
      rcases min_le_iff.mp h1 with h | h
      · exact le_max_of_le_left (le_max_of_le_right
          (by have := ray_ge_of_kCeilN_le (mi := 6) (mj := 9) (by decide) h; push_cast at this; dsimp [L1, L4]; linarith))
      · exact le_max_of_le_right
          (by have := ray_ge_of_kCeilN_le (mi := 6) (mj := 12) (by decide) h; push_cast at this; dsimp [L1, L5]; linarith)
    have hgt2 (x : ℕ) (hx : hi2 ≤ x) (hxn : x < n) :
        L2 x ≤ max (max (L3 x) (L4 x)) (L5 x) := by
      have h1 : min (kCeilN b2 b3 1) (min (kCeilN b2 b4 2) (kCeilN b2 b5 5)) ≤ x :=
        (min_le_iff.mp hx).resolve_left (not_le_of_gt hxn)
      rcases min_le_iff.mp h1 with h | h1
      · exact le_max_of_le_left (le_max_of_le_left
          (by have := ray_ge_of_kCeilN_le (mi := 7) (mj := 8) (by decide) h; push_cast at this; dsimp [L2, L3]; linarith))
      rcases min_le_iff.mp h1 with h | h
      · exact le_max_of_le_left (le_max_of_le_right
          (by have := ray_ge_of_kCeilN_le (mi := 7) (mj := 9) (by decide) h; push_cast at this; dsimp [L2, L4]; linarith))
      · exact le_max_of_le_right
          (by have := ray_ge_of_kCeilN_le (mi := 7) (mj := 12) (by decide) h; push_cast at this; dsimp [L2, L5]; linarith)
    have hgt3 (x : ℕ) (hx : hi3 ≤ x) (hxn : x < n) :
        L3 x ≤ max (L4 x) (L5 x) := by
      have h1 : min (kCeilN b3 b4 1) (kCeilN b3 b5 4) ≤ x :=
        (min_le_iff.mp hx).resolve_left (not_le_of_gt hxn)
      rcases min_le_iff.mp h1 with h | h
      · exact le_max_of_le_left
          (by have := ray_ge_of_kCeilN_le (mi := 8) (mj := 9) (by decide) h; push_cast at this; dsimp [L3, L4]; linarith)
      · exact le_max_of_le_right
          (by have := ray_ge_of_kCeilN_le (mi := 8) (mj := 12) (by decide) h; push_cast at this; dsimp [L3, L5]; linarith)
    have hgt4 (x : ℕ) (hx : hi4 ≤ x) (hxn : x < n) : L4 x ≤ L5 x := by
      have h : kCeilN b4 b5 3 ≤ x := (min_le_iff.mp hx).resolve_left (not_le_of_gt hxn)
      have := ray_ge_of_kCeilN_le (mi := 9) (mj := 12) (by decide) h; push_cast at this; dsimp [L4, L5]; linarith
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_) ?_
    · refine sum_congr rfl fun x hx => ?_
      have hlt : x < hi0 := (mem_Ico.mp hx).2
      have hlt_r := lt_of_lt_of_le hlt (min_le_right _ _)
      have h1 := ray_lt_of_lt_kCeilN (mi := 3) (mj := 6) (by decide) (lt_of_lt_of_le hlt_r (min_le_left _ _))
      have hlt_r := lt_of_lt_of_le hlt_r (min_le_right _ _)
      have h2 := ray_lt_of_lt_kCeilN (mi := 3) (mj := 7) (by decide) (lt_of_lt_of_le hlt_r (min_le_left _ _))
      have hlt_r := lt_of_lt_of_le hlt_r (min_le_right _ _)
      have h3 := ray_lt_of_lt_kCeilN (mi := 3) (mj := 8) (by decide) (lt_of_lt_of_le hlt_r (min_le_left _ _))
      have hlt_r := lt_of_lt_of_le hlt_r (min_le_right _ _)
      have h4 := ray_lt_of_lt_kCeilN (mi := 3) (mj := 9) (by decide) (lt_of_lt_of_le hlt_r (min_le_left _ _))
      have h5 := ray_lt_of_lt_kCeilN (mi := 3) (mj := 12) (by decide) (lt_of_lt_of_le hlt_r (min_le_right _ _))
      push_cast at h1 h2 h3 h4 h5
      rw [hmax]; congr 1
      exact (max6_eq_0 (by dsimp [L0, L1]; linarith) (by dsimp [L0, L2]; linarith)
        (by dsimp [L0, L3]; linarith) (by dsimp [L0, L4]; linarith) (by dsimp [L0, L5]; linarith)).symm
    · refine sum_congr rfl fun x hx => ?_
      have hx1 : hi0 ≤ x := (mem_Ico.mp hx).1
      have hx2 : x < lo2 := (mem_Ico.mp hx).2
      have hlt : x < hi1 := (lt_max_iff.mp hx2).resolve_left (not_lt_of_ge hx1)
      have hxn : x < n := lt_of_lt_of_le hx2 hlo2n
      have h0 := hgt0 x hx1 hxn
      have hlt_r := lt_of_lt_of_le hlt (min_le_right _ _)
      have h2 : L2 x ≤ L1 x := by have := ray_lt_of_lt_kCeilN (mi := 6) (mj := 7) (by decide) (lt_of_lt_of_le hlt_r (min_le_left _ _)); push_cast at this; dsimp [L1, L2]; linarith
      have hlt_r := lt_of_lt_of_le hlt_r (min_le_right _ _)
      have h3 : L3 x ≤ L1 x := by have := ray_lt_of_lt_kCeilN (mi := 6) (mj := 8) (by decide) (lt_of_lt_of_le hlt_r (min_le_left _ _)); push_cast at this; dsimp [L1, L3]; linarith
      have hlt_r := lt_of_lt_of_le hlt_r (min_le_right _ _)
      have h4 : L4 x ≤ L1 x := by have := ray_lt_of_lt_kCeilN (mi := 6) (mj := 9) (by decide) (lt_of_lt_of_le hlt_r (min_le_left _ _)); push_cast at this; dsimp [L1, L4]; linarith
      have h5 : L5 x ≤ L1 x := by have := ray_lt_of_lt_kCeilN (mi := 6) (mj := 12) (by decide) (lt_of_lt_of_le hlt_r (min_le_right _ _)); push_cast at this; dsimp [L1, L5]; linarith
      have h0' : L0 x ≤ L1 x := h0.trans (max_le (max_le (max_le (max_le le_rfl h2) h3) h4) h5)
      rw [hmax]; congr 1; exact (max6_eq_1 h0' h2 h3 h4 h5).symm
    · refine sum_congr rfl fun x hx => ?_
      have hx1 : lo2 ≤ x := (mem_Ico.mp hx).1
      have hx2 : x < lo3 := (mem_Ico.mp hx).2
      have hlt : x < hi2 := (lt_max_iff.mp hx2).resolve_left (not_lt_of_ge hx1)
      have hxn : x < n := lt_of_lt_of_le hx2 hlo3n
      have h0 := hgt0 x (le_trans (le_max_left _ _) hx1) hxn
      have h1 := hgt1 x (le_trans (le_max_right _ _) hx1) hxn
      have hlt_r := lt_of_lt_of_le hlt (min_le_right _ _)
      have h3 : L3 x ≤ L2 x := by have := ray_lt_of_lt_kCeilN (mi := 7) (mj := 8) (by decide) (lt_of_lt_of_le hlt_r (min_le_left _ _)); push_cast at this; dsimp [L2, L3]; linarith
      have hlt_r := lt_of_lt_of_le hlt_r (min_le_right _ _)
      have h4 : L4 x ≤ L2 x := by have := ray_lt_of_lt_kCeilN (mi := 7) (mj := 9) (by decide) (lt_of_lt_of_le hlt_r (min_le_left _ _)); push_cast at this; dsimp [L2, L4]; linarith
      have h5 : L5 x ≤ L2 x := by have := ray_lt_of_lt_kCeilN (mi := 7) (mj := 12) (by decide) (lt_of_lt_of_le hlt_r (min_le_right _ _)); push_cast at this; dsimp [L2, L5]; linarith
      have h1' : L1 x ≤ L2 x := h1.trans (max_le (max_le (max_le le_rfl h3) h4) h5)
      have h0' : L0 x ≤ L2 x := h0.trans (max_le (max_le (max_le (max_le h1' le_rfl) h3) h4) h5)
      rw [hmax]; congr 1; exact (max6_eq_2 h0' h1' h3 h4 h5).symm
    · refine sum_congr rfl fun x hx => ?_
      have hx1 : lo3 ≤ x := (mem_Ico.mp hx).1
      have hx2 : x < lo4 := (mem_Ico.mp hx).2
      have hlt : x < hi3 := (lt_max_iff.mp hx2).resolve_left (not_lt_of_ge hx1)
      have hxn : x < n := lt_of_lt_of_le hx2 hlo4n
      have hlo2x : lo2 ≤ x := le_trans (le_max_left _ _) hx1
      have h0 := hgt0 x (le_trans (le_max_left _ _) hlo2x) hxn
      have h1 := hgt1 x (le_trans (le_max_right _ _) hlo2x) hxn
      have h2 := hgt2 x (le_trans (le_max_right _ _) hx1) hxn
      have hlt_r := lt_of_lt_of_le hlt (min_le_right _ _)
      have h4 : L4 x ≤ L3 x := by have := ray_lt_of_lt_kCeilN (mi := 8) (mj := 9) (by decide) (lt_of_lt_of_le hlt_r (min_le_left _ _)); push_cast at this; dsimp [L3, L4]; linarith
      have h5 : L5 x ≤ L3 x := by have := ray_lt_of_lt_kCeilN (mi := 8) (mj := 12) (by decide) (lt_of_lt_of_le hlt_r (min_le_right _ _)); push_cast at this; dsimp [L3, L5]; linarith
      have h2' : L2 x ≤ L3 x := h2.trans (max_le (max_le le_rfl h4) h5)
      have h1' : L1 x ≤ L3 x := h1.trans (max_le (max_le (max_le h2' le_rfl) h4) h5)
      have h0' : L0 x ≤ L3 x := h0.trans (max_le (max_le (max_le (max_le h1' h2') le_rfl) h4) h5)
      rw [hmax]; congr 1; exact (max6_eq_3 h0' h1' h2' h4 h5).symm
    · refine sum_congr rfl fun x hx => ?_
      have hx1 : lo4 ≤ x := (mem_Ico.mp hx).1
      have hx2 : x < lo5 := (mem_Ico.mp hx).2
      have hlt : x < hi4 := (lt_max_iff.mp hx2).resolve_left (not_lt_of_ge hx1)
      have hxn : x < n := lt_of_lt_of_le hx2 hlo5n
      have hlo3x : lo3 ≤ x := le_trans (le_max_left _ _) hx1
      have hlo2x : lo2 ≤ x := le_trans (le_max_left _ _) hlo3x
      have h0 := hgt0 x (le_trans (le_max_left _ _) hlo2x) hxn
      have h1 := hgt1 x (le_trans (le_max_right _ _) hlo2x) hxn
      have h2 := hgt2 x (le_trans (le_max_right _ _) hlo3x) hxn
      have h3 := hgt3 x (le_trans (le_max_right _ _) hx1) hxn
      have h5 : L5 x ≤ L4 x := by have := ray_lt_of_lt_kCeilN (mi := 9) (mj := 12) (by decide) (lt_of_lt_of_le hlt (min_le_right _ _)); push_cast at this; dsimp [L4, L5]; linarith
      have h3' : L3 x ≤ L4 x := h3.trans (max_le le_rfl h5)
      have h2' : L2 x ≤ L4 x := h2.trans (max_le (max_le h3' le_rfl) h5)
      have h1' : L1 x ≤ L4 x := h1.trans (max_le (max_le (max_le h2' h3') le_rfl) h5)
      have h0' : L0 x ≤ L4 x := h0.trans (max_le (max_le (max_le (max_le h1' h2') h3') le_rfl) h5)
      rw [hmax]; congr 1; exact (max6_eq_4 h0' h1' h2' h3' h5).symm
    · refine sum_congr rfl fun x hx => ?_
      have hx1 : lo5 ≤ x := (mem_Ico.mp hx).1
      have hxn : x < n := (mem_Ico.mp hx).2
      have hlo4x : lo4 ≤ x := le_trans (le_max_left _ _) hx1
      have hlo3x : lo3 ≤ x := le_trans (le_max_left _ _) hlo4x
      have hlo2x : lo2 ≤ x := le_trans (le_max_left _ _) hlo3x
      have h0 := hgt0 x (le_trans (le_max_left _ _) hlo2x) hxn
      have h1 := hgt1 x (le_trans (le_max_right _ _) hlo2x) hxn
      have h2 := hgt2 x (le_trans (le_max_right _ _) hlo3x) hxn
      have h3 := hgt3 x (le_trans (le_max_right _ _) hlo4x) hxn
      have h4 := hgt4 x (le_trans (le_max_right _ _) hx1) hxn
      have h3' : L3 x ≤ L5 x := h3.trans (max_le h4 le_rfl)
      have h2' : L2 x ≤ L5 x := h2.trans (max_le (max_le h3' h4) le_rfl)
      have h1' : L1 x ≤ L5 x := h1.trans (max_le (max_le (max_le h2' h3') h4) le_rfl)
      have h0' : L0 x ≤ L5 x := h0.trans (max_le (max_le (max_le (max_le h1' h2') h3') h4) le_rfl)
      rw [hmax]; congr 1; exact (max6_eq_5 h0' h1' h2' h3' h4).symm

theorem evalNegGen_eq (r f c : ℕ) :
    (evalNegGen r f c : ℤ) =
      ∑ x ∈ range ((4670 - r - (2 * c + 3 * f)) / 3),
        twiceTri (max ((b3F r f c : ℤ) + 8 * x - 34533) ((b5F r f c : ℤ) + 12 * x - 34533)) := by
  unfold evalNegGen
  dsimp only
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
  set n := (4670 - r - (2 * c + 3 * f)) / 3
  change ((cond (Nat.beq n 0) 0 _ : ℕ) : ℤ) = ∑ x ∈ range n, _
  by_cases hn : n = 0
  · rw [hn]; simp
  · have hbn : Nat.beq n 0 = false := Bool.eq_false_iff.mpr fun e => hn (Nat.eq_of_beq_eq_true e)
    rw [hbn, Bool.cond_false]
    set t35 := min n (kCeilN (b3F r f c) (b5F r f c) 4)
    simp only [kMinN_eq, Nat.add_eq, Nat.cast_add]
    rw [clipN_eq 34533 0 t35 (b3F r f c) 8 (by decide),
        clipN_eq 34533 t35 n (b5F r f c) 12 (by decide)]
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le t35) (min_le_left _ _)]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr rfl fun x hx => ?_
      have hlt : x < kCeilN (b3F r f c) (b5F r f c) 4 :=
        lt_of_lt_of_le (mem_Ico.mp hx).2 (min_le_right _ _)
      have hle := ray_lt_of_lt_kCeilN (mi := 8) (mj := 12) (by decide) hlt
      push_cast at hle ⊢; congr 1; exact (max_eq_left (by linarith)).symm
    · refine sum_congr rfl fun x hx => ?_
      have hge : kCeilN (b3F r f c) (b5F r f c) 4 ≤ x :=
        (min_le_iff.mp (mem_Ico.mp hx).1).resolve_left (not_le_of_gt (mem_Ico.mp hx).2)
      have hle := ray_ge_of_kCeilN_le (mi := 8) (mj := 12) (by decide) hge
      push_cast at hle ⊢; congr 1; exact (max_eq_right (by linarith)).symm

private def splitIndex8000 : Fin 3 × Fin 1556 ≃ Fin 4668 where
  toFun q := ⟨3 * q.2.val + q.1.val, by have := q.1.isLt; have := q.2.isLt; omega⟩
  invFun b := ⟨⟨b.val % 3, by omega⟩, ⟨b.val / 3, by have := b.isLt; omega⟩⟩
  left_inv q := by
    obtain ⟨r, t⟩ := q
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> have := r.isLt <;> omega
  right_inv b := by apply Fin.ext; dsimp; omega

private theorem sum_fin_prefix_eq {M : ℕ} (f : Fin M → ℤ) (g : ℕ → ℤ) (n : ℕ) (hn : n ≤ M)
    (hmatch : ∀ x : Fin M, x.val < n → f x = g x.val)
    (hzero : ∀ x : Fin M, ¬ x.val < n → f x = 0) :
    (∑ x : Fin M, f x) = ∑ x ∈ range n, g x := by
  let g' (k : ℕ) : ℤ := if hk : k < M then f ⟨k, hk⟩ else 0
  have h1 : (∑ x : Fin M, f x) = ∑ k ∈ range M, g' k := by
    rw [← Fin.sum_univ_eq_sum_range g' M]
    exact sum_congr rfl fun x _ => by simp [g', x.isLt]
  rw [h1, range_eq_Ico, ← sum_Ico_consecutive g' (Nat.zero_le n) hn]
  have htail : ∑ k ∈ Ico n M, g' k = 0 :=
    sum_eq_zero fun k hk => by
      dsimp [g']; rw [dif_pos (mem_Ico.mp hk).2]
      exact hzero ⟨k, (mem_Ico.mp hk).2⟩ (not_lt.mpr (mem_Ico.mp hk).1)
  rw [htail, add_zero, ← range_eq_Ico]
  exact sum_congr rfl fun k hk => by
    have hklt : k < n := mem_range.mp hk
    have hkM : k < M := lt_of_lt_of_le hklt hn
    dsimp [g']; rw [dif_pos hkM]; exact hmatch ⟨k, hkM⟩ hklt

private theorem sum_fin3_triangle_le {F C B R M : ℕ}
    (e : Fin R × Fin M ≃ Fin B)
    (T : Fin F × Fin C × Fin B → ℤ)
    (U : ℕ → ℕ → ℕ → ℤ)
    (cLim : ℕ → ℕ)
    (hcLim : ∀ f < F, cLim f ≤ C)
    (hzero : ∀ (f : Fin F) (c : Fin C) (b : Fin B), ¬ c.val < cLim f.val → T (f, c, b) = 0)
    (hres : ∀ (f : Fin F) (c : Fin C) (r : Fin R),
      c.val < cLim f.val → (∑ x : Fin M, T (f, c, e (r, x))) ≤ U r.val f.val c.val) :
    (∑ z : Fin F × Fin C × Fin B, T z) ≤
      ∑ r ∈ range R, ∑ f ∈ range F, ∑ c ∈ range (cLim f), U r f c := by
  have hcol (f : Fin F) (c : Fin C) (hc : c.val < cLim f.val) :
      (∑ b : Fin B, T (f, c, b)) ≤ ∑ r ∈ range R, U r f.val c.val := by
    rw [← e.sum_comp (fun b => T (f, c, b)), Fintype.sum_prod_type]
    refine (sum_le_sum fun r _ => hres f c r hc).trans (le_of_eq ?_)
    exact Fin.sum_univ_eq_sum_range (fun r => U r f.val c.val) R
  have hrow (f : Fin F) :
      (∑ c : Fin C, ∑ b : Fin B, T (f, c, b)) ≤
        ∑ c ∈ range (cLim f.val), ∑ r ∈ range R, U r f.val c := by
    rw [sum_fin_prefix_eq (fun c : Fin C => ∑ b : Fin B, T (f, c, b))
      (fun c => if hc : c < C then ∑ b : Fin B, T (f, ⟨c, hc⟩, b) else 0)
      (cLim f.val) (hcLim f.val f.isLt)
      (fun c _ => by rw [dif_pos c.isLt])
      (fun c hc => sum_eq_zero fun b _ => hzero f c b hc)]
    refine sum_le_sum fun c hc => ?_
    have hclt : c < cLim f.val := mem_range.mp hc
    have hcC : c < C := lt_of_lt_of_le hclt (hcLim f.val f.isLt)
    rw [dif_pos hcC]
    exact hcol f ⟨c, hcC⟩ hclt
  calc (∑ z : Fin F × Fin C × Fin B, T z)
      = ∑ f : Fin F, ∑ c : Fin C, ∑ b : Fin B, T (f, c, b) := by
          rw [Fintype.sum_prod_type]; exact sum_congr rfl fun _ _ => Fintype.sum_prod_type _
    _ ≤ ∑ f : Fin F, ∑ c ∈ range (cLim f.val), ∑ r ∈ range R, U r f.val c :=
          sum_le_sum fun f _ => hrow f
    _ = ∑ f ∈ range F, ∑ r ∈ range R, ∑ c ∈ range (cLim f), U r f c := by
          rw [Fin.sum_univ_eq_sum_range (fun f => ∑ c ∈ range (cLim f), ∑ r ∈ range R, U r f c) F]
          exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ r ∈ range R, ∑ f ∈ range F, ∑ c ∈ range (cLim f), U r f c := sum_comm

theorem sum_triangle8000_le :
    (∑ z : Column, triangle8000 z) ≤
      (∑ r ∈ range 3, ∑ f ∈ range 1391, ∑ c ∈ range ((4669 - 3 * f) / 2), (evalPosGen r f c : ℤ)) -
      (∑ r ∈ range 3, ∑ f ∈ range 1391, ∑ c ∈ range ((4669 - 3 * f) / 2), (evalNegGen r f c : ℤ)) := by
  have hmain := sum_fin3_triangle_le (F := 1391) (C := 2334) (B := 4668) (R := 3) (M := 1556)
    splitIndex8000 triangle8000
    (fun r f c => (evalPosGen r f c : ℤ) - (evalNegGen r f c : ℤ))
    (fun f => (4669 - 3 * f) / 2)
    (fun f _ => by omega)
    (fun f c b hc => by
      have hhi : ¬ (columnPoint (f, c, b)).index ≤ 4667 := by
        change ¬ (b.val + 2 * c.val + 3 * f.val ≤ 4667); omega
      simp [triangle8000, hhi])
    (fun f c r _ => by
      let n := (4670 - r.val - (2 * c.val + 3 * f.val)) / 3
      have hn : n ≤ 1556 := by dsimp [n]; omega
      have hsp (x : ℕ) : x < n ↔ 3 * x + r.val + 2 * c.val + 3 * f.val ≤ 4667 := by
        dsimp [n]; have := r.isLt; omega
      let triAt (x : ℕ) : ℤ := if hx : x < 1556 then triangle8000 (f, c, splitIndex8000 (r, ⟨x, hx⟩)) else 0
      rw [sum_fin_prefix_eq (fun x : Fin 1556 => triangle8000 (f, c, splitIndex8000 (r, x))) triAt n hn
        (fun x _ => by simp [triAt, x.isLt])
        (fun x hge => by
          have hhi : ¬ (columnPoint (f, c, splitIndex8000 (r, x))).index ≤ 4667 := by
            change ¬ (3 * x.val + r.val + 2 * c.val + 3 * f.val ≤ 4667)
            rw [← hsp]; exact hge
          simp [triangle8000, hhi])]
      rw [evalPosGen_eq, evalNegGen_eq, ← sum_sub_distrib]
      refine sum_le_sum fun x hx => ?_
      have hxn : x < n := mem_range.mp hx
      have hx1556 : x < 1556 := lt_of_lt_of_le hxn hn
      dsimp [triAt]; rw [dif_pos hx1556]
      have hbd : 3 * x + r.val + 2 * c.val + 3 * f.val ≤ 4667 := (hsp x).mp hxn
      have harg := exact_argument8000 c.val f.val r.val x r.isLt (by have := f.isLt; omega) hbd
      dsimp only at harg
      unfold triangle8000
      have hidx : (columnPoint (f, c, splitIndex8000 (r, ⟨x, hx1556⟩))).index ≤ 4667 := hbd
      simp only [hidx, ite_true]
      have hshift : 8000 + ((columnPoint (f, c, splitIndex8000 (r, ⟨x, hx1556⟩))).index : ℤ) -
          ((columnPoint (f, c, splitIndex8000 (r, ⟨x, hx1556⟩))).contact : ℤ) - 9200 =
          max6At r.val f.val c.val x - 4533 := by
        have : (columnPoint (f, c, splitIndex8000 (r, ⟨x, hx1556⟩))) = ⟨3 * x + r.val, c.val, f.val⟩ := rfl
        rw [this]; linarith
      have hpos_eq : 8000 + ((columnPoint (f, c, splitIndex8000 (r, ⟨x, hx1556⟩))).index : ℤ) -
          ((columnPoint (f, c, splitIndex8000 (r, ⟨x, hx1556⟩))).contact : ℤ) - 4667 =
          max6At r.val f.val c.val x := by
        have : (columnPoint (f, c, splitIndex8000 (r, ⟨x, hx1556⟩))) = ⟨3 * x + r.val, c.val, f.val⟩ := rfl
        rw [this]; exact harg
      rw [hpos_eq, hshift]
      have hle : max ((b3F r.val f.val c.val : ℤ) + 8 * x - 34533) ((b5F r.val f.val c.val : ℤ) + 12 * x - 34533) ≤
          max6At r.val f.val c.val x - 4533 := by
        unfold max6At
        apply max_le
        · have : (b3F r.val f.val c.val : ℤ) + 8 * x - 30000 ≤
              max (max (max (max (max ((b0F r.val f.val c.val : ℤ) + 3 * x - 30000)
                ((b1F r.val f.val c.val : ℤ) + 6 * x - 30000))
                ((b2F r.val f.val c.val : ℤ) + 7 * x - 30000))
                ((b3F r.val f.val c.val : ℤ) + 8 * x - 30000))
                ((b4F r.val f.val c.val : ℤ) + 9 * x - 30000))
                ((b5F r.val f.val c.val : ℤ) + 12 * x - 30000) :=
            le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
          linarith
        · have : (b5F r.val f.val c.val : ℤ) + 12 * x - 30000 ≤
              max (max (max (max (max ((b0F r.val f.val c.val : ℤ) + 3 * x - 30000)
                ((b1F r.val f.val c.val : ℤ) + 6 * x - 30000))
                ((b2F r.val f.val c.val : ℤ) + 7 * x - 30000))
                ((b3F r.val f.val c.val : ℤ) + 8 * x - 30000))
                ((b4F r.val f.val c.val : ℤ) + 9 * x - 30000))
                ((b5F r.val f.val c.val : ℤ) + 12 * x - 30000) :=
            le_max_right _ _
          linarith
      have hmono := twiceTri_mono hle
      omega)
  refine hmain.trans (le_of_eq ?_)
  simp_rw [sum_sub_distrib]

/-! ## Part 3B: Pure-`Nat` 2D Quartic Collapse Engine (`sumStride3`, `sumStride4`, `trap`) -/

def cubicSumN (y0 y1 y2 y3 n : ℕ) : ℕ :=
  let p1 := Nat.mul n (Nat.sub n 1)
  let p2 := Nat.mul p1 (Nat.sub n 2)
  let p3 := Nat.mul p2 (Nat.sub n 3)
  let pos := Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 24 n) y0)
                                       (Nat.mul (Nat.mul 12 p1) y1))
                              (Nat.mul (Nat.mul 4 p2) (Nat.add y2 y0)))
                     (Nat.mul p3 (Nat.add y3 (Nat.mul 3 y1)))
  let neg := Nat.add (Nat.add (Nat.mul (Nat.mul 12 p1) y0)
                              (Nat.mul (Nat.mul 8 p2) y1))
                     (Nat.mul p3 (Nat.add (Nat.mul 3 y2) y0))
  Nat.div (Nat.sub pos neg) 24

def quarticSumN (y0 y1 y2 y3 y4 n : ℕ) : ℕ :=
  let p1 := Nat.mul n (Nat.sub n 1)
  let p2 := Nat.mul p1 (Nat.sub n 2)
  let p3 := Nat.mul p2 (Nat.sub n 3)
  let p4 := Nat.mul p3 (Nat.sub n 4)
  let pos := Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 120 n) y0)
                                                (Nat.mul (Nat.mul 60 p1) y1))
                                       (Nat.mul (Nat.mul 20 p2) (Nat.add y2 y0)))
                              (Nat.mul (Nat.mul 5 p3) (Nat.add y3 (Nat.mul 3 y1))))
                     (Nat.mul p4 (Nat.add (Nat.add y4 (Nat.mul 6 y2)) y0))
  let neg := Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 60 p1) y0)
                                       (Nat.mul (Nat.mul 40 p2) y1))
                              (Nat.mul (Nat.mul 5 p3) (Nat.add (Nat.mul 3 y2) y0)))
                     (Nat.mul p4 (Nat.mul 4 (Nat.add y3 y1)))
  Nat.div (Nat.sub pos neg) 120

def sumLin (f : ℕ → ℕ) (lo hi : ℕ) : ℕ :=
  let rec go (c rem acc : ℕ) : ℕ :=
    match rem with
    | 0 => acc
    | rem1 + 1 => go (Nat.add c 1) rem1 (Nat.add acc (f c))
  go lo (Nat.sub hi lo) 0

def sumStepSmall (f : ℕ → ℕ) (step : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | k1 + 1, c, a => sumStepSmall f step k1 (Nat.add c step) (Nat.add a (f c))

def sumStride3 (f : ℕ → ℕ) (step lo hi : ℕ) : ℕ :=
  cond (Nat.ble hi lo) 0 (
    let rec goRem (rem acc : ℕ) : ℕ :=
      match rem with
      | 0 => acc
      | rem1 + 1 =>
        let c0 := Nat.add lo rem1
        let term :=
          cond (Nat.ble hi c0) 0 (
            let cnt := Nat.div (Nat.add (Nat.sub hi c0) (Nat.sub step 1)) step
            cond (Nat.ble cnt 4)
              (sumStepSmall f step cnt c0 0)
              (cubicSumN (f c0) (f (Nat.add c0 step)) (f (Nat.add c0 (Nat.mul 2 step)))
                (f (Nat.add c0 (Nat.mul 3 step))) cnt))
        goRem rem1 (Nat.add acc term)
    goRem step 0)

def sumStride4 (f : ℕ → ℕ) (step lo hi : ℕ) : ℕ :=
  cond (Nat.ble hi lo) 0 (
    let rec goRem (rem acc : ℕ) : ℕ :=
      match rem with
      | 0 => acc
      | rem1 + 1 =>
        let f0 := Nat.add lo rem1
        let term :=
          cond (Nat.ble hi f0) 0 (
            let cnt := Nat.div (Nat.add (Nat.sub hi f0) (Nat.sub step 1)) step
            cond (Nat.ble cnt 5)
              (sumStepSmall f step cnt f0 0)
              (quarticSumN (f f0) (f (Nat.add f0 step)) (f (Nat.add f0 (Nat.mul 2 step)))
                (f (Nat.add f0 (Nat.mul 3 step))) (f (Nat.add f0 (Nat.mul 4 step))) cnt))
        goRem rem1 (Nat.add acc term)
    goRem step 0)

def trap (f0 f1 fstep cstep : ℕ) (loF hiF : ℕ → ℕ) (evalF : ℕ → ℕ → ℕ) : ℕ :=
  sumStride4 (fun f => sumStride3 (evalF f) cstep (loF f) (hiF f)) fstep f0 f1

def IsCubOn (n : ℕ) (F : ℕ → ℕ) : Prop :=
  ∃ c0 c1 c2 c3 : ℚ, ∀ k < n, (F k : ℚ) = c0 + c1 * k + c2 * k ^ 2 + c3 * k ^ 3

def IsQuarOn (n : ℕ) (F : ℕ → ℕ) : Prop :=
  ∃ c0 c1 c2 c3 c4 : ℚ, ∀ k < n, (F k : ℚ) = c0 + c1 * k + c2 * k ^ 2 + c3 * k ^ 3 + c4 * k ^ 4

def IsBiAffOn (nf : ℕ) (nc : ℕ → ℕ) (a : ℕ → ℕ → ℕ) : Prop :=
  ∃ c0 c1 c2 : ℚ, ∀ j < nf, ∀ k < nc j, (a j k : ℚ) = c0 + c1 * j + c2 * k

def IsBiCubOn (nf : ℕ) (nc : ℕ → ℕ) (g : ℕ → ℕ → ℕ) : Prop :=
  ∃ a00 a10 a01 a20 a11 a02 a30 a21 a12 a03 : ℚ,
    ∀ j < nf, ∀ k < nc j,
      (g j k : ℚ) = a00 + a10 * j + a01 * k + a20 * j ^ 2 + a11 * j * k + a02 * k ^ 2 +
        a30 * j ^ 3 + a21 * j ^ 2 * k + a12 * j * k ^ 2 + a03 * k ^ 3

private theorem faulhaber1 (N : ℕ) : (∑ k ∈ range N, (k : ℚ)) = (N : ℚ) * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem faulhaber2 (N : ℕ) :
    (∑ k ∈ range N, (k : ℚ) ^ 2) = (N : ℚ) * (N - 1) * (2 * N - 1) / 6 := by
  induction N with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem faulhaber3 (N : ℕ) :
    (∑ k ∈ range N, (k : ℚ) ^ 3) = ((N : ℚ) * (N - 1) / 2) ^ 2 := by
  induction N with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem faulhaber4 (N : ℕ) :
    (∑ k ∈ range N, (k : ℚ) ^ 4) =
      (N : ℚ) * (N - 1) * (2 * N - 1) * (3 * N ^ 2 - 3 * N - 1) / 30 := by
  induction N with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem nat_eq_of_rat_div {s pos neg d : ℕ} (hd : 0 < d)
    (h : (d : ℚ) * (s : ℚ) = (pos : ℚ) - (neg : ℚ)) : s = (pos - neg) / d := by
  have hz : (d : ℤ) * (s : ℤ) = (pos : ℤ) - (neg : ℤ) := by exact_mod_cast h
  have hle : neg ≤ pos := by nlinarith
  have hnat : d * s = pos - neg := by
    have hnat_z : ((d * s : ℕ) : ℤ) = ((pos - neg : ℕ) : ℤ) := by
      have : ((pos - neg : ℕ) : ℤ) = (pos : ℤ) - neg := by omega
      push_cast; linarith
    exact_mod_cast hnat_z
  rw [← hnat, Nat.mul_div_cancel_left _ hd]

theorem sum_range_eq_cubicSumN {n : ℕ} {F : ℕ → ℕ} (hn : 4 < n) (hF : IsCubOn n F) :
    ∑ k ∈ range n, F k = cubicSumN (F 0) (F 1) (F 2) (F 3) n := by
  obtain ⟨c0, c1, c2, c3, hc⟩ := hF
  have h0 := hc 0 (by omega); have h1 := hc 1 (by omega)
  have h2 := hc 2 (by omega); have h3 := hc 3 (by omega)
  have hsum : ((∑ k ∈ range n, F k : ℕ) : ℚ) =
      c0 * n + c1 * (n * (n - 1) / 2) + c2 * (n * (n - 1) * (2 * n - 1) / 6) +
        c3 * ((n * (n - 1) / 2) ^ 2) := by
    rw [Nat.cast_sum]
    have hcongr : ∑ k ∈ range n, (F k : ℚ) =
        ∑ k ∈ range n, (c0 + c1 * k + c2 * k ^ 2 + c3 * k ^ 3) :=
      sum_congr rfl fun k hk => hc k (mem_range.mp hk)
    rw [hcongr, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← mul_sum, ← mul_sum,
      faulhaber1, faulhaber2, faulhaber3]
    ring
  unfold cubicSumN
  apply nat_eq_of_rat_div (d := 24) (by decide)
  have hn1 : ((Nat.sub n 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by simp only [Nat.sub_eq]; rw [Nat.cast_sub (by omega)]; simp
  have hn2 : ((Nat.sub n 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by simp only [Nat.sub_eq]; rw [Nat.cast_sub (by omega)]; simp
  have hn3 : ((Nat.sub n 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by simp only [Nat.sub_eq]; rw [Nat.cast_sub (by omega)]; simp
  simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [hn1, hn2, hn3, hsum, h0, h1, h2, h3]
  norm_num; ring

theorem sum_range_eq_quarticSumN {n : ℕ} {F : ℕ → ℕ} (hn : 5 < n) (hF : IsQuarOn n F) :
    ∑ k ∈ range n, F k = quarticSumN (F 0) (F 1) (F 2) (F 3) (F 4) n := by
  obtain ⟨c0, c1, c2, c3, c4, hc⟩ := hF
  have h0 := hc 0 (by omega); have h1 := hc 1 (by omega)
  have h2 := hc 2 (by omega); have h3 := hc 3 (by omega); have h4 := hc 4 (by omega)
  have hsum : ((∑ k ∈ range n, F k : ℕ) : ℚ) =
      c0 * n + c1 * (n * (n - 1) / 2) + c2 * (n * (n - 1) * (2 * n - 1) / 6) +
        c3 * ((n * (n - 1) / 2) ^ 2) +
        c4 * (n * (n - 1) * (2 * n - 1) * (3 * n ^ 2 - 3 * n - 1) / 30) := by
    rw [Nat.cast_sum]
    have hcongr : ∑ k ∈ range n, (F k : ℚ) =
        ∑ k ∈ range n, (c0 + c1 * k + c2 * k ^ 2 + c3 * k ^ 3 + c4 * k ^ 4) :=
      sum_congr rfl fun k hk => hc k (mem_range.mp hk)
    rw [hcongr, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
      faulhaber1, faulhaber2, faulhaber3, faulhaber4]
    ring
  unfold quarticSumN
  apply nat_eq_of_rat_div (d := 120) (by decide)
  have hn1 : ((Nat.sub n 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by simp only [Nat.sub_eq]; rw [Nat.cast_sub (by omega)]; simp
  have hn2 : ((Nat.sub n 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by simp only [Nat.sub_eq]; rw [Nat.cast_sub (by omega)]; simp
  have hn3 : ((Nat.sub n 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by simp only [Nat.sub_eq]; rw [Nat.cast_sub (by omega)]; simp
  have hn4 : ((Nat.sub n 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by simp only [Nat.sub_eq]; rw [Nat.cast_sub (by omega)]; simp
  simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [hn1, hn2, hn3, hn4, hsum, h0, h1, h2, h3, h4]
  norm_num; ring

theorem poly6_isBiCubOn {nf : ℕ} {nc : ℕ → ℕ} {a n : ℕ → ℕ → ℕ} (d : ℕ)
    (ha : IsBiAffOn nf nc a) (hn : IsBiAffOn nf nc n) :
    IsBiCubOn nf nc (fun j k => poly6 (a j k) d (n j k)) := by
  obtain ⟨a0, a1, a2, hha⟩ := ha
  obtain ⟨n0, n1, n2, hhn⟩ := hn
  have hrat (j k : ℕ) : (poly6 (a j k) d (n j k) : ℚ) =
      (6 * (n j k : ℚ) * (a j k) * (a j k + 1) +
       3 * d * (2 * a j k + 1) * n j k * (n j k - 1) +
       d * d * n j k * (n j k - 1) * (2 * n j k - 1)) / 6 := by
    have h6 : (6 : ℚ) * (poly6 (a j k) d (n j k) : ℚ) =
        6 * (n j k : ℚ) * (a j k) * (a j k + 1) +
        3 * d * (2 * a j k + 1) * n j k * (n j k - 1) +
        d * d * n j k * (n j k - 1) * (2 * n j k - 1) := by
      exact_mod_cast six_mul_poly6 (a j k) d (n j k)
    linarith
  refine ⟨
    (6*n0*a0*(a0+1) + 3*d*(2*a0+1)*n0*(n0-1) + d*d*n0*(n0-1)*(2*n0-1))/6,
    (6*(n1*a0*(a0+1)+n0*a1*(2*a0+1)) + 3*d*(2*a1*n0*(n0-1)+(2*a0+1)*n1*(2*n0-1)) + d*d*n1*(6*n0^2-6*n0+1))/6,
    (6*(n2*a0*(a0+1)+n0*a2*(2*a0+1)) + 3*d*(2*a2*n0*(n0-1)+(2*a0+1)*n2*(2*n0-1)) + d*d*n2*(6*n0^2-6*n0+1))/6,
    (6*(n1*a1*(2*a0+1)+n0*a1^2) + 3*d*(2*a1*n1*(2*n0-1)+(2*a0+1)*n1^2) + d*d*3*n1^2*(2*n0-1))/6,
    (6*(n1*a2*(2*a0+1)+n2*a1*(2*a0+1)+2*n0*a1*a2) + 3*d*(2*a1*n2*(2*n0-1)+2*a2*n1*(2*n0-1)+2*(2*a0+1)*n1*n2) + d*d*6*n1*n2*(2*n0-1))/6,
    (6*(n2*a2*(2*a0+1)+n0*a2^2) + 3*d*(2*a2*n2*(2*n0-1)+(2*a0+1)*n2^2) + d*d*3*n2^2*(2*n0-1))/6,
    (6*n1*a1^2 + 6*d*a1*n1^2 + 2*d*d*n1^3)/6,
    (6*(2*n1*a1*a2+n2*a1^2) + 6*d*(2*a1*n1*n2+a2*n1^2) + 6*d*d*n1^2*n2)/6,
    (6*(2*n2*a1*a2+n1*a2^2) + 6*d*(2*a2*n1*n2+a1*n2^2) + 6*d*d*n1*n2^2)/6,
    (6*n2*a2^2 + 6*d*a2*n2^2 + 2*d*d*n2^3)/6, ?_⟩
  intro j hj k hk
  rw [hrat, hha j hj k hk, hhn j hj k hk]; ring

theorem biCubOn_add {nf : ℕ} {nc : ℕ → ℕ} {g1 g2 : ℕ → ℕ → ℕ}
    (h1 : IsBiCubOn nf nc g1) (h2 : IsBiCubOn nf nc g2) :
    IsBiCubOn nf nc (fun j k => Nat.add (g1 j k) (g2 j k)) := by
  obtain ⟨a00, a10, a01, a20, a11, a02, a30, a21, a12, a03, hg1⟩ := h1
  obtain ⟨b00, b10, b01, b20, b11, b02, b30, b21, b12, b03, hg2⟩ := h2
  refine ⟨a00+b00, a10+b10, a01+b01, a20+b20, a11+b11, a02+b02, a30+b30, a21+b21, a12+b12, a03+b03, ?_⟩
  intro j hj k hk
  simp only [Nat.add_eq, Nat.cast_add]
  rw [hg1 j hj k hk, hg2 j hj k hk]; ring

theorem biCubOn_to_cubOn {nf : ℕ} {nc : ℕ → ℕ} {g : ℕ → ℕ → ℕ}
    (hg : IsBiCubOn nf nc g) {j : ℕ} (hj : j < nf) :
    IsCubOn (nc j) (g j) := by
  obtain ⟨a00, a10, a01, a20, a11, a02, a30, a21, a12, a03, h⟩ := hg
  refine ⟨a00 + a10*j + a20*j^2 + a30*j^3, a01 + a11*j + a21*j^2, a02 + a12*j, a03, ?_⟩
  intro k hk; rw [h j hj k hk]; ring

theorem biCubOn_sum_isQuarOn {nf : ℕ} {nc : ℕ → ℕ} {g : ℕ → ℕ → ℕ}
    (hg : IsBiCubOn nf nc g) {u v : ℚ} (hnc : ∀ j < nf, (nc j : ℚ) = u + v * j) :
    IsQuarOn nf (fun j => ∑ k ∈ range (nc j), g j k) := by
  obtain ⟨a00, a10, a01, a20, a11, a02, a30, a21, a12, a03, h⟩ := hg
  have hexp (j : ℕ) (hj : j < nf) :
      ((∑ k ∈ range (nc j), g j k : ℕ) : ℚ) =
        (a00 + a10*j + a20*j^2 + a30*j^3) * (u + v*j) +
        (a01 + a11*j + a21*j^2) * ((u + v*j) * (u + v*j - 1) / 2) +
        (a02 + a12*j) * ((u + v*j) * (u + v*j - 1) * (2*(u + v*j) - 1) / 6) +
        a03 * (((u + v*j) * (u + v*j - 1) / 2) ^ 2) := by
    rw [Nat.cast_sum]
    have hc : ∑ k ∈ range (nc j), (g j k : ℚ) =
        ∑ k ∈ range (nc j), ((a00 + a10*j + a20*j^2 + a30*j^3) +
          (a01 + a11*j + a21*j^2) * k + (a02 + a12*j) * k^2 + a03 * k^3) :=
      sum_congr rfl fun k hk => by rw [h j hj k (mem_range.mp hk)]; ring
    rw [hc, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← mul_sum, ← mul_sum,
      faulhaber1, faulhaber2, faulhaber3, hnc j hj]
    ring
  refine ⟨
    a00*u + a01*u*(u-1)/2 + a02*u*(u-1)*(2*u-1)/6 + a03*(u*(u-1)/2)^2,
    a00*v + a10*u + a01*(v*(2*u-1))/2 + a11*u*(u-1)/2 +
      a02*(v*(6*u^2-6*u+1))/6 + a12*u*(u-1)*(2*u-1)/6 + a03*(u*(u-1)*v*(2*u-1))/2,
    a10*v + a20*u + a01*v^2/2 + a11*v*(2*u-1)/2 + a21*u*(u-1)/2 +
      a02*(v^2*(6*u-3))/6 + a12*(v*(6*u^2-6*u+1))/6 + a03*(v^2*(6*u^2-6*u+1))/4,
    a20*v + a30*u + a11*v^2/2 + a21*v*(2*u-1)/2 +
      a02*(2*v^3)/6 + a12*(v^2*(6*u-3))/6 + a03*(v^3*(2*u-1))/2,
    a30*v + a21*v^2/2 + a12*(2*v^3)/6 + a03*v^4/4, ?_⟩
  intro j hj; rw [hexp j hj]; ring

theorem quarOn_add {n : ℕ} {F1 F2 : ℕ → ℕ} (h1 : IsQuarOn n F1) (h2 : IsQuarOn n F2) :
    IsQuarOn n (fun j => F1 j + F2 j) := by
  obtain ⟨a0, a1, a2, a3, a4, ha⟩ := h1
  obtain ⟨b0, b1, b2, b3, b4, hb⟩ := h2
  refine ⟨a0+b0, a1+b1, a2+b2, a3+b3, a4+b4, ?_⟩
  intro j hj; rw [Nat.cast_add, ha j hj, hb j hj]; ring

theorem quarOn_zero (n : ℕ) : IsQuarOn n (fun _ => 0) :=
  ⟨0, 0, 0, 0, 0, fun _ _ => by simp⟩

private theorem sumLin_go_eq (f : ℕ → ℕ) (c rem acc : ℕ) :
    sumLin.go f c rem acc = acc + ∑ k ∈ range rem, f (c + k) := by
  induction rem generalizing c acc with
  | zero => simp [sumLin.go]
  | succ rem ih =>
    rw [sumLin.go, ih, sum_range_succ']
    simp only [Nat.add_eq, Nat.add_zero]
    have hcongr : ∑ k ∈ range rem, f (c + 1 + k) = ∑ k ∈ range rem, f (c + (k + 1)) :=
      sum_congr rfl fun k _ => by congr 1; omega
    rw [hcongr]; omega

theorem sumLin_eq (f : ℕ → ℕ) (lo hi : ℕ) :
    sumLin f lo hi = ∑ c ∈ Ico lo hi, f c := by
  unfold sumLin
  rw [sumLin_go_eq, zero_add, sum_Ico_eq_sum_range]
  rfl

private theorem sumStepSmall_eq (f : ℕ → ℕ) (step k c a : ℕ) :
    sumStepSmall f step k c a = a + ∑ j ∈ range k, f (c + j * step) := by
  induction k generalizing c a with
  | zero => simp [sumStepSmall]
  | succ k ih =>
    rw [sumStepSmall, ih, sum_range_succ']
    simp only [Nat.add_eq, Nat.zero_mul, Nat.add_zero]
    have hc : ∑ j ∈ range k, f (c + step + j * step) = ∑ j ∈ range k, f (c + (j + 1) * step) :=
      sum_congr rfl fun j _ => by congr 1; ring
    rw [hc]; omega

/-- Partition `Ico lo hi` into `step` arithmetic progressions `lo + rem + k * step`. -/
private theorem sum_Ico_stride_partition (f : ℕ → ℕ) (step lo hi : ℕ) (hs : 0 < step) :
    ∑ c ∈ Ico lo hi, f c =
      ∑ rem ∈ range step,
        if hi ≤ lo + rem then 0
        else ∑ k ∈ range ((hi - (lo + rem) + (step - 1)) / step), f (lo + rem + k * step) := by
  by_cases hle : hi ≤ lo
  · rw [Ico_eq_empty_of_le hle, sum_empty]; symm
    apply sum_eq_zero; intro rem _; rw [if_pos (by omega)]
  · let cnt (rem : ℕ) := if hi ≤ lo + rem then 0 else (hi - (lo + rem) + (step - 1)) / step
    have hrew : ∑ rem ∈ range step,
        (if hi ≤ lo + rem then 0
         else ∑ k ∈ range ((hi - (lo + rem) + (step - 1)) / step), f (lo + rem + k * step)) =
        ∑ p ∈ (range step).sigma (fun rem => range (cnt rem)), f (lo + p.1 + p.2 * step) := by
      rw [sum_sigma]
      refine sum_congr rfl fun rem _ => ?_
      dsimp [cnt]; split_ifs <;> simp
    rw [hrew]
    symm
    refine sum_nbij' (fun p => lo + p.1 + p.2 * step)
      (fun c => ⟨(c - lo) % step, (c - lo) / step⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨rem, k⟩ hp
      simp only [mem_sigma, mem_range] at hp
      obtain ⟨hrem, hk⟩ := hp
      dsimp [cnt] at hk
      by_cases hhi : hi ≤ lo + rem
      · rw [if_pos hhi] at hk; omega
      · rw [if_neg hhi] at hk
        have hlt : k * step < hi - (lo + rem) := by
          have h1 : k + 1 ≤ (hi - (lo + rem) + (step - 1)) / step := hk
          have h2 := Nat.mul_le_mul_right step h1
          have h3 := Nat.div_mul_le_self (hi - (lo + rem) + (step - 1)) step
          have hsub : step - 1 + 1 = step := by omega
          have hmul : (k + 1) * step = k * step + step := by ring
          omega
        dsimp only; exact mem_Ico.mpr ⟨by omega, by omega⟩
    · intro c hc
      obtain ⟨h1, h2⟩ := mem_Ico.mp hc
      simp only [mem_sigma, mem_range]
      refine ⟨Nat.mod_lt _ hs, ?_⟩
      dsimp [cnt]
      have hdm := Nat.div_add_mod (c - lo) step
      have hcomm : step * ((c - lo) / step) = (c - lo) / step * step := Nat.mul_comm _ _
      have hne : ¬ hi ≤ lo + (c - lo) % step := by omega
      rw [if_neg hne]
      have hsub : step - 1 + 1 = step := by omega
      have hmul : ((c - lo) / step + 1) * step = (c - lo) / step * step + step := by ring
      have hge : ((c - lo) / step + 1) * step ≤ hi - (lo + (c - lo) % step) + (step - 1) := by omega
      exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hs).mpr hge)
    · rintro ⟨rem, k⟩ hp
      simp only [mem_sigma, mem_range] at hp
      ext
      · dsimp; rw [show lo + rem + k * step - lo = rem + k * step by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.1]
      · dsimp; rw [show lo + rem + k * step - lo = rem + k * step by omega,
          Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hp.1, zero_add]
    · intro c hc
      have h1 := (mem_Ico.mp hc).1
      have hdm := Nat.div_add_mod (c - lo) step
      have hcomm : step * ((c - lo) / step) = (c - lo) / step * step := Nat.mul_comm _ _
      dsimp; omega
    · intro _ _; rfl

theorem sumStride3_eq (f : ℕ → ℕ) (step lo hi : ℕ) (hs : 0 < step)
    (hcub : ∀ rem < step, hi > lo + rem →
      IsCubOn ((hi - (lo + rem) + (step - 1)) / step) (fun k => f (lo + rem + k * step))) :
    sumStride3 f step lo hi = ∑ c ∈ Ico lo hi, f c := by
  unfold sumStride3
  by_cases hle : hi ≤ lo
  · rw [Nat.ble_eq_true_of_le hle, Bool.cond_true, Ico_eq_empty_of_le hle, sum_empty]
  · have hb : Nat.ble hi lo = false := Bool.eq_false_iff.mpr fun e => hle (Nat.le_of_ble_eq_true e)
    rw [hb, Bool.cond_false, sum_Ico_stride_partition f step lo hi hs]
    have hgo : ∀ m ≤ step, ∀ acc,
        sumStride3.goRem f step lo hi m acc = acc +
          ∑ rem ∈ range m,
            if hi ≤ lo + rem then 0
            else ∑ k ∈ range ((hi - (lo + rem) + (step - 1)) / step), f (lo + rem + k * step) := by
      intro m hm acc
      induction m generalizing acc with
      | zero => simp [sumStride3.goRem]
      | succ m ih =>
        rw [sumStride3.goRem, ih (by omega), sum_range_succ]
        dsimp only
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
        suffices hterm :
            (cond (Nat.ble hi (lo + m)) 0
              (cond (Nat.ble ((hi - (lo + m) + (step - 1)) / step) 4)
                (sumStepSmall f step ((hi - (lo + m) + (step - 1)) / step) (lo + m) 0)
                (cubicSumN (f (lo + m)) (f (lo + m + step)) (f (lo + m + 2 * step))
                  (f (lo + m + 3 * step)) ((hi - (lo + m) + (step - 1)) / step)))) =
            (if hi ≤ lo + m then 0
             else ∑ k ∈ range ((hi - (lo + m) + (step - 1)) / step), f (lo + m + k * step)) by
          rw [hterm]; omega
        by_cases hhi : hi ≤ lo + m
        · rw [Nat.ble_eq_true_of_le hhi, Bool.cond_true, if_pos hhi]
        · have hb2 : Nat.ble hi (lo + m) = false := Bool.eq_false_iff.mpr fun e => hhi (Nat.le_of_ble_eq_true e)
          rw [hb2, Bool.cond_false, if_neg hhi]
          set cnt := (hi - (lo + m) + (step - 1)) / step
          by_cases h4 : cnt ≤ 4
          · rw [Nat.ble_eq_true_of_le h4, Bool.cond_true, sumStepSmall_eq, zero_add]
          · have hb4 : Nat.ble cnt 4 = false := Bool.eq_false_iff.mpr fun e => h4 (Nat.le_of_ble_eq_true e)
            rw [hb4, Bool.cond_false]
            have hcubm := hcub m (by omega) (by omega)
            have heq := sum_range_eq_cubicSumN (n := cnt) (by omega) hcubm
            rw [heq]; congr 1 <;> congr 1 <;> ring
    rw [hgo step le_rfl 0, zero_add]

theorem sumStride4_eq (f : ℕ → ℕ) (step lo hi : ℕ) (hs : 0 < step)
    (hquar : ∀ rem < step, hi > lo + rem →
      IsQuarOn ((hi - (lo + rem) + (step - 1)) / step) (fun j => f (lo + rem + j * step))) :
    sumStride4 f step lo hi = ∑ c ∈ Ico lo hi, f c := by
  unfold sumStride4
  by_cases hle : hi ≤ lo
  · rw [Nat.ble_eq_true_of_le hle, Bool.cond_true, Ico_eq_empty_of_le hle, sum_empty]
  · have hb : Nat.ble hi lo = false := Bool.eq_false_iff.mpr fun e => hle (Nat.le_of_ble_eq_true e)
    rw [hb, Bool.cond_false, sum_Ico_stride_partition f step lo hi hs]
    have hgo : ∀ m ≤ step, ∀ acc,
        sumStride4.goRem f step lo hi m acc = acc +
          ∑ rem ∈ range m,
            if hi ≤ lo + rem then 0
            else ∑ k ∈ range ((hi - (lo + rem) + (step - 1)) / step), f (lo + rem + k * step) := by
      intro m hm acc
      induction m generalizing acc with
      | zero => simp [sumStride4.goRem]
      | succ m ih =>
        rw [sumStride4.goRem, ih (by omega), sum_range_succ]
        dsimp only
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
        suffices hterm :
            (cond (Nat.ble hi (lo + m)) 0
              (cond (Nat.ble ((hi - (lo + m) + (step - 1)) / step) 5)
                (sumStepSmall f step ((hi - (lo + m) + (step - 1)) / step) (lo + m) 0)
                (quarticSumN (f (lo + m)) (f (lo + m + step)) (f (lo + m + 2 * step))
                  (f (lo + m + 3 * step)) (f (lo + m + 4 * step)) ((hi - (lo + m) + (step - 1)) / step)))) =
            (if hi ≤ lo + m then 0
             else ∑ k ∈ range ((hi - (lo + m) + (step - 1)) / step), f (lo + m + k * step)) by
          rw [hterm]; omega
        by_cases hhi : hi ≤ lo + m
        · rw [Nat.ble_eq_true_of_le hhi, Bool.cond_true, if_pos hhi]
        · have hb2 : Nat.ble hi (lo + m) = false := Bool.eq_false_iff.mpr fun e => hhi (Nat.le_of_ble_eq_true e)
          rw [hb2, Bool.cond_false, if_neg hhi]
          set cnt := (hi - (lo + m) + (step - 1)) / step
          by_cases h5 : cnt ≤ 5
          · rw [Nat.ble_eq_true_of_le h5, Bool.cond_true, sumStepSmall_eq, zero_add]
          · have hb5 : Nat.ble cnt 5 = false := Bool.eq_false_iff.mpr fun e => h5 (Nat.le_of_ble_eq_true e)
            rw [hb5, Bool.cond_false]
            have hqm := hquar m (by omega) (by omega)
            have heq := sum_range_eq_quarticSumN (n := cnt) (by omega) hqm
            rw [heq]; congr 1 <;> congr 1 <;> ring
    rw [hgo step le_rfl 0, zero_add]

private theorem nc_formula (D remc cstep : ℕ) (hcs : 0 < cstep) (hrem : remc < cstep) :
    (if D ≤ remc then 0 else (D - remc + (cstep - 1)) / cstep) =
      (D + (cstep - 1 - remc)) / cstep := by
  by_cases h : D ≤ remc
  · rw [if_pos h]
    symm; exact Nat.div_eq_of_lt (by omega)
  · rw [if_neg h]; congr 1; omega

/-- Master 2D quartic trapezoid theorem with affine-shifted bounds `loF`, `hiF`.
    Handles triangles, trapezoids, and parallelograms uniformly without any boundary casework! -/
theorem trap_eq_lin (f0 f1 fstep cstep : ℕ) (hfs : 0 < fstep) (hcs : 0 < cstep)
    (loF hiF : ℕ → ℕ) (evalRef evalF : ℕ → ℕ → ℕ)
    (slo sdiff : ℤ)
    (hlo_le_hi : ∀ f, f0 ≤ f → f < f1 → loF f ≤ hiF f)
    (hstep_lo : ∀ f, f0 ≤ f → f + fstep < f1 → (loF (f + fstep) : ℤ) = (loF f : ℤ) + slo)
    (hstep_diff : ∀ f, f0 ≤ f → f + fstep < f1 →
      ((hiF (f + fstep) - loF (f + fstep) : ℕ) : ℤ) = ((hiF f - loF f : ℕ) : ℤ) + sdiff * cstep)
    (hmatch : ∀ f, f0 ≤ f → f < f1 → ∀ c, loF f ≤ c → c < hiF f → evalRef f c = evalF f c)
    (hbicub : ∀ remf < fstep, f0 + remf < f1 →
      let nf := (f1 - (f0 + remf) + (fstep - 1)) / fstep
      let fAt := fun j => f0 + remf + j * fstep
      ∀ remc < cstep,
        IsBiCubOn nf (fun j => (hiF (fAt j) - loF (fAt j) + (cstep - 1 - remc)) / cstep)
          (fun j k => evalF (fAt j) (loF (fAt j) + remc + k * cstep))) :
    trap f0 f1 fstep cstep loF hiF evalF =
      ∑ f ∈ Ico f0 f1, ∑ c ∈ Ico (loF f) (hiF f), evalRef f c := by
  unfold trap
  have hfj_lt (remf : ℕ) (hfl : f0 + remf < f1) (j : ℕ)
      (hj : j < (f1 - (f0 + remf) + (fstep - 1)) / fstep) : f0 + remf + j * fstep < f1 := by
    have h1 : (j + 1) * fstep ≤ (f1 - (f0 + remf) + (fstep - 1)) / fstep * fstep :=
      Nat.mul_le_mul_right fstep hj
    have h2 := Nat.div_mul_le_self (f1 - (f0 + remf) + (fstep - 1)) fstep
    have hsub : fstep - 1 + 1 = fstep := by omega
    have hmul : (j + 1) * fstep = j * fstep + fstep := by ring
    omega
  have hnc_eq (f remc : ℕ) (hrem : remc < cstep) (hlo : loF f ≤ hiF f) :
      (if hiF f ≤ loF f + remc then 0 else (hiF f - (loF f + remc) + (cstep - 1)) / cstep) =
        (hiF f - loF f + (cstep - 1 - remc)) / cstep := by
    have heq : (hiF f ≤ loF f + remc) ↔ (hiF f - loF f ≤ remc) := by omega
    by_cases h : hiF f ≤ loF f + remc
    · rw [if_pos h, ← nc_formula (hiF f - loF f) remc cstep hcs hrem, if_pos (heq.mp h)]
    · rw [if_neg h, ← nc_formula (hiF f - loF f) remc cstep hcs hrem, if_neg (fun h' => h (heq.mpr h'))]
      congr 1; omega
  have hinner (f : ℕ) (hf0 : f0 ≤ f) (hf1 : f < f1) :
      sumStride3 (evalF f) cstep (loF f) (hiF f) = ∑ c ∈ Ico (loF f) (hiF f), evalF f c := by
    apply sumStride3_eq (evalF f) cstep (loF f) (hiF f) hcs
    intro remc hremc hlt
    let remf := (f - f0) % fstep
    let j := (f - f0) / fstep
    have hremf : remf < fstep := Nat.mod_lt _ hfs
    have hfeq : f = f0 + remf + j * fstep := by
      have hdm := Nat.div_add_mod (f - f0) fstep
      have hcomm : fstep * ((f - f0) / fstep) = (f - f0) / fstep * fstep := Nat.mul_comm _ _
      dsimp [remf, j]; omega
    have hfl : f0 + remf < f1 := by omega
    have hjlt : j < (f1 - (f0 + remf) + (fstep - 1)) / fstep := by
      have hsub : fstep - 1 + 1 = fstep := by omega
      have hmul : (j + 1) * fstep = j * fstep + fstep := by ring
      have h1 : (j + 1) * fstep ≤ f1 - (f0 + remf) + (fstep - 1) := by omega
      exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hfs).mpr h1)
    have hbc := hbicub remf hremf hfl remc hremc
    have hcub := biCubOn_to_cubOn hbc hjlt
    have hlen : (hiF f - (loF f + remc) + (cstep - 1)) / cstep =
        (hiF (f0 + remf + j * fstep) - loF (f0 + remf + j * fstep) + (cstep - 1 - remc)) / cstep := by
      rw [← hfeq]; congr 1; omega
    rw [hlen]
    simpa only [← hfeq] using hcub
  rw [sumStride4_eq _ fstep f0 f1 hfs]
  · refine sum_congr rfl fun f hf => ?_
    obtain ⟨hf0, hf1⟩ := mem_Ico.mp hf
    rw [hinner f hf0 hf1]
    exact sum_congr rfl fun c hc => (hmatch f hf0 hf1 c (mem_Ico.mp hc).1 (mem_Ico.mp hc).2).symm
  · intro remf hremf hfl
    set nf := (f1 - (f0 + remf) + (fstep - 1)) / fstep
    set fAt := fun j => f0 + remf + j * fstep
    have hdiff_j (j : ℕ) (hj : j < nf) :
        ((hiF (fAt j) - loF (fAt j) : ℕ) : ℤ) = ((hiF (fAt 0) - loF (fAt 0) : ℕ) : ℤ) + sdiff * cstep * j := by
      induction j with
      | zero => simp [fAt]
      | succ j ih =>
        have hstep := hstep_diff (fAt j) (by dsimp [fAt]; omega) (by
          have := hfj_lt remf hfl (j + 1) hj; dsimp [fAt] at this ⊢; linarith)
        have hfeq : fAt j + fstep = fAt (j + 1) := by dsimp [fAt]; ring
        rw [hfeq] at hstep
        rw [hstep, ih (by omega)]; push_cast; ring
    have hnc_aff (remc : ℕ) (hremc : remc < cstep) :
        ∃ u v : ℚ, ∀ j < nf,
          (((hiF (fAt j) - loF (fAt j) + (cstep - 1 - remc)) / cstep : ℕ) : ℚ) = u + v * j := by
      refine ⟨(((hiF (fAt 0) - loF (fAt 0) + (cstep - 1 - remc)) / cstep : ℕ) : ℚ), (sdiff : ℚ), ?_⟩
      intro j hj
      have hd := hdiff_j j hj
      have hz : (((hiF (fAt j) - loF (fAt j) + (cstep - 1 - remc)) / cstep : ℕ) : ℤ) =
          (((hiF (fAt 0) - loF (fAt 0) + (cstep - 1 - remc)) / cstep : ℕ) : ℤ) + sdiff * j := by
        have h1 : ((hiF (fAt j) - loF (fAt j) + (cstep - 1 - remc) : ℕ) : ℤ) =
            ((hiF (fAt 0) - loF (fAt 0) + (cstep - 1 - remc) : ℕ) : ℤ) + (sdiff * j) * cstep := by
          push_cast; linarith
        have hdiv : ∀ (A B : ℕ) (s : ℤ), (A : ℤ) = (B : ℤ) + s * cstep →
            ((A / cstep : ℕ) : ℤ) = ((B / cstep : ℕ) : ℤ) + s := by
          intro A B s heq
          have hAz : (cstep : ℤ) * ((A / cstep : ℕ) : ℤ) + ((A % cstep : ℕ) : ℤ) = (A : ℤ) := by
            exact_mod_cast Nat.div_add_mod A cstep
          have hBz : (cstep : ℤ) * ((B / cstep : ℕ) : ℤ) + ((B % cstep : ℕ) : ℤ) = (B : ℤ) := by
            exact_mod_cast Nat.div_add_mod B cstep
          have hmAz : ((A % cstep : ℕ) : ℤ) < (cstep : ℤ) := by exact_mod_cast Nat.mod_lt A hcs
          have hmBz : ((B % cstep : ℕ) : ℤ) < (cstep : ℤ) := by exact_mod_cast Nat.mod_lt B hcs
          have hmul : (((A / cstep : ℕ) : ℤ) - ((B / cstep : ℕ) : ℤ) - s) * cstep =
              ((B % cstep : ℕ) : ℤ) - ((A % cstep : ℕ) : ℤ) := by nlinarith
          have hq0 : ((A / cstep : ℕ) : ℤ) - ((B / cstep : ℕ) : ℤ) - s = 0 := by nlinarith
          linarith
        exact hdiv _ _ (sdiff * j) h1
      have hq := congrArg (Int.cast : ℤ → ℚ) hz
      push_cast at hq; exact hq
    have hsum_eq (j : ℕ) (hj : j < nf) :
        sumStride3 (evalF (fAt j)) cstep (loF (fAt j)) (hiF (fAt j)) =
          ∑ remc ∈ range cstep,
            ∑ k ∈ range ((hiF (fAt j) - loF (fAt j) + (cstep - 1 - remc)) / cstep),
              evalF (fAt j) (loF (fAt j) + remc + k * cstep) := by
      have hfj := hfj_lt remf hfl j hj
      rw [hinner (fAt j) (by dsimp [fAt]; omega) hfj,
        sum_Ico_stride_partition (evalF (fAt j)) cstep (loF (fAt j)) (hiF (fAt j)) hcs]
      refine sum_congr rfl fun remc hremc => ?_
      have hlo := hlo_le_hi (fAt j) (by dsimp [fAt]; omega) hfj
      have hne := hnc_eq (fAt j) remc (mem_range.mp hremc) hlo
      by_cases hh : hiF (fAt j) ≤ loF (fAt j) + remc
      · rw [if_pos hh] at hne ⊢; rw [← hne]; simp
      · rw [if_neg hh] at hne ⊢; rw [hne]
    have hquar_sum : ∀ m ≤ cstep,
        IsQuarOn nf (fun j => ∑ remc ∈ range m,
          ∑ k ∈ range ((hiF (fAt j) - loF (fAt j) + (cstep - 1 - remc)) / cstep),
            evalF (fAt j) (loF (fAt j) + remc + k * cstep)) := by
      intro m hm
      induction m with
      | zero => simpa using quarOn_zero nf
      | succ m ih =>
        have hstep : (fun j => ∑ remc ∈ range (m + 1),
            ∑ k ∈ range ((hiF (fAt j) - loF (fAt j) + (cstep - 1 - remc)) / cstep),
              evalF (fAt j) (loF (fAt j) + remc + k * cstep)) =
          fun j => (∑ remc ∈ range m,
            ∑ k ∈ range ((hiF (fAt j) - loF (fAt j) + (cstep - 1 - remc)) / cstep),
              evalF (fAt j) (loF (fAt j) + remc + k * cstep)) +
            (∑ k ∈ range ((hiF (fAt j) - loF (fAt j) + (cstep - 1 - m)) / cstep),
              evalF (fAt j) (loF (fAt j) + m + k * cstep)) := by
          funext j; exact sum_range_succ _ m
        rw [hstep]
        obtain ⟨u, v, hnc⟩ := hnc_aff m (by omega)
        exact quarOn_add (ih (by omega)) (biCubOn_sum_isQuarOn (hbicub remf hremf hfl m (by omega)) hnc)
    obtain ⟨c0, c1, c2, c3, c4, hq⟩ := hquar_sum cstep le_rfl
    exact ⟨c0, c1, c2, c3, c4, fun j hj => by
      change (sumStride3 (evalF (fAt j)) cstep (loF (fAt j)) (hiF (fAt j)) : ℚ) = _
      rw [hsum_eq j hj]; exact hq j hj⟩

/-! ## Part 3C: `POS7` & `NEG3` 2D Regime Proofs & `decide +kernel` Plateau Bound -/

/-- Helper: prove `IsBiAffOn` directly from an integer affine formula `a j k = a0 + s1 * j + s2 * k`. -/
private theorem biAff_of_int {nf : ℕ} {nc : ℕ → ℕ} {a : ℕ → ℕ → ℕ} (a0 s1 s2 : ℤ)
    (h : ∀ j < nf, ∀ k < nc j, (a j k : ℤ) = a0 + s1 * j + s2 * k) :
    IsBiAffOn nf nc a :=
  ⟨(a0 : ℚ), (s1 : ℚ), (s2 : ℚ), fun j hj k hk => by exact_mod_cast h j hj k hk⟩

/-- Helper: affine `f` and `c` on a trapezoid `(f0, f1, fstep, cstep, loF, hiF)` with `loF (f+fstep) = loF f + slo`. -/
private theorem fc_affine {f0 f1 fstep cstep : ℕ} (hfs : 0 < fstep) (hcs : 0 < cstep)
    {loF hiF : ℕ → ℕ} {slo : ℤ}
    (hstep_lo : ∀ f, f0 ≤ f → f + fstep < f1 → (loF (f + fstep) : ℤ) = (loF f : ℤ) + slo)
    (remf : ℕ) (hfl : f0 + remf < f1) (remc : ℕ) (hremc : remc < cstep) :
    let nf := (f1 - (f0 + remf) + (fstep - 1)) / fstep
    let fAt := fun j => f0 + remf + j * fstep
    let nc := fun j => (hiF (fAt j) - loF (fAt j) + (cstep - 1 - remc)) / cstep
    ∀ j < nf, ∀ k < nc j,
      f0 ≤ fAt j ∧ fAt j < f1 ∧ loF (fAt j) ≤ loF (fAt j) + remc + k * cstep ∧
      loF (fAt j) + remc + k * cstep < hiF (fAt j) ∧
      (fAt j : ℤ) = ((f0 + remf : ℕ) : ℤ) + (fstep : ℤ) * j ∧
      ((loF (fAt j) + remc + k * cstep : ℕ) : ℤ) =
        ((loF (f0 + remf) + remc : ℕ) : ℤ) + slo * j + (cstep : ℤ) * k := by
  intro nf fAt nc j hj k hk
  have hfj : fAt j < f1 := by
    have h1 : (j + 1) * fstep ≤ nf * fstep := Nat.mul_le_mul_right fstep hj
    have h2 := Nat.div_mul_le_self (f1 - (f0 + remf) + (fstep - 1)) fstep
    have hsub : fstep - 1 + 1 = fstep := by omega
    have hmul : (j + 1) * fstep = j * fstep + fstep := by ring
    dsimp [fAt, nf] at *; omega
  have hlo_j : (loF (fAt j) : ℤ) = (loF (f0 + remf) : ℤ) + slo * j := by
    clear k hk
    induction j with
    | zero => simp [fAt]
    | succ j ih =>
      have hfj' : fAt j + fstep < f1 := by
        have : fAt j + fstep = fAt (j + 1) := by dsimp [fAt]; ring
        rw [this]; exact hfj
      have hst := hstep_lo (fAt j) (by dsimp [fAt]; omega) hfj'
      have heq : fAt j + fstep = fAt (j + 1) := by dsimp [fAt]; ring
      rw [heq] at hst
      have hlt_j : fAt j < f1 := by omega
      rw [hst, ih (by omega) hlt_j]; push_cast; ring
  have hc_lt : loF (fAt j) + remc + k * cstep < hiF (fAt j) := by
    have h1 : (k + 1) * cstep ≤ nc j * cstep := Nat.mul_le_mul_right cstep hk
    have h2 := Nat.div_mul_le_self (hiF (fAt j) - loF (fAt j) + (cstep - 1 - remc)) cstep
    have h3 : (k + 1) * cstep ≤ hiF (fAt j) - loF (fAt j) + (cstep - 1 - remc) := h1.trans h2
    have hmul : (k + 1) * cstep = k * cstep + cstep := by ring
    omega
  refine ⟨by dsimp [fAt]; omega, hfj, by omega, hc_lt, ?_, ?_⟩
  · dsimp [fAt]; push_cast; ring
  · push_cast; linarith

/-- Helper: integer division of an affine function with exact step divisibility. -/
private theorem div_affine_eq {A B d : ℕ} {s : ℤ} (hd : 0 < d)
    (heq : (A : ℤ) = (B : ℤ) + s * d) : ((A / d : ℕ) : ℤ) = ((B / d : ℕ) : ℤ) + s := by
  have hAz : (d : ℤ) * ((A / d : ℕ) : ℤ) + ((A % d : ℕ) : ℤ) = (A : ℤ) := by
    exact_mod_cast Nat.div_add_mod A d
  have hBz : (d : ℤ) * ((B / d : ℕ) : ℤ) + ((B % d : ℕ) : ℤ) = (B : ℤ) := by
    exact_mod_cast Nat.div_add_mod B d
  have hmAz : ((A % d : ℕ) : ℤ) < (d : ℤ) := by exact_mod_cast Nat.mod_lt A hd
  have hmBz : ((B % d : ℕ) : ℤ) < (d : ℤ) := by exact_mod_cast Nat.mod_lt B hd
  have hmul : (((A / d : ℕ) : ℤ) - ((B / d : ℕ) : ℤ) - s) * d =
      ((B % d : ℕ) : ℤ) - ((A % d : ℕ) : ℤ) := by nlinarith
  have hq0 : ((A / d : ℕ) : ℤ) - ((B / d : ℕ) : ℤ) - s = 0 := by nlinarith
  linarith

/-! ### `NEG3` Definitions, Exactness, & 2D Quartic Collapse -/

def evalN1 (r f c : ℕ) : ℕ :=
  let n := Nat.div (Nat.sub (Nat.sub 4670 r) (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))) 3
  let b5 := b5F r f c
  let st5 := kCeilN 34533 b5 12
  poly6 (Nat.sub (Nat.add b5 (Nat.mul 12 st5)) 34533) 12 (Nat.sub n st5)

def evalN2a (r f c : ℕ) : ℕ :=
  let b3 := b3F r f c
  let b5 := b5F r f c
  let st3 := kCeilN 34533 b3 8
  let s35 := kCeilN b3 b5 4
  poly6 (Nat.sub (Nat.add b3 (Nat.mul 8 st3)) 34533) 8 (Nat.sub s35 st3)

def evalN2b (r f c : ℕ) : ℕ :=
  let n := Nat.div (Nat.sub (Nat.sub 4670 r) (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))) 3
  let b3 := b3F r f c
  let b5 := b5F r f c
  let s35 := kCeilN b3 b5 4
  poly6 (Nat.sub (Nat.add b5 (Nat.mul 12 s35)) 34533) 12 (Nat.sub n s35)

def evalN3 (r f c : ℕ) : ℕ :=
  let n := Nat.div (Nat.sub (Nat.sub 4670 r) (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))) 3
  let b3 := b3F r f c
  let b5 := b5F r f c
  let s35 := kCeilN b3 b5 4
  Nat.add (poly6 (Nat.sub b3 34533) 8 s35) (poly6 (Nat.sub (Nat.add b5 (Nat.mul 12 s35)) 34533) 12 (Nat.sub n s35))

def cmaxF (f : ℕ) : ℕ := Nat.div (Nat.sub 4669 (Nat.mul 3 f)) 2
def cEndF (f : ℕ) : ℕ := Nat.sub (cmaxF f) 2
def cNo4F (f : ℕ) : ℕ := Nat.div (Nat.sub f 892) 2
def c4HiF (r f : ℕ) : ℕ := Nat.add (Nat.div (Nat.sub f (Nat.add r 896)) 2) 1
def cClipF (r f : ℕ) : ℕ := Nat.div (Nat.sub 1335 (Nat.add (Nat.mul 4 f) r)) 2
def cUn3F (r f : ℕ) : ℕ := Nat.div (Nat.sub 10538 (Nat.add (Nat.mul 7 f) (Nat.mul 3 r))) 5

private theorem evalNegGen_eq_N1 {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1390)
    (h1 : c + f + r ≤ 1196) (h2 : c < cEndF f) :
    evalNegGen r f c = evalN1 r f c := by
  unfold evalNegGen evalN1 cEndF cmaxF at *
  dsimp only at *
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq] at *
  set n := (4670 - r - (2 * c + 3 * f)) / 3
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hbn : Nat.beq n 0 = false := Bool.eq_false_iff.mpr fun e => by have := Nat.eq_of_beq_eq_true e; omega
  rw [hbn, Bool.cond_false, kMinN_eq]
  set b3 := b3F r f c; set b5 := b5F r f c
  have hb3 : b3 = 23999 + 3 * r + 5 * c + 7 * f := by dsimp only [b3]; unfold b3F; simp only [Nat.add_eq, Nat.mul_eq]
  have hb5 : b5 = 19332 + 4 * r + 7 * c + 10 * f := by dsimp only [b5]; unfold b5F; simp only [Nat.add_eq, Nat.mul_eq]
  have hs35 : kCeilN b3 b5 4 = (b3 - b5 + 3) / 4 := kCeilN_eq_div (by decide) (by omega)
  have hst3 : kCeilN 34533 b3 8 = (34533 - b3 + 7) / 8 := kCeilN_eq_div (by decide) (by omega)
  have hst5 : kCeilN 34533 b5 12 = (34533 - b5 + 11) / 12 := kCeilN_eq_div (by decide) (by omega)
  have ht35_le : kCeilN b3 b5 4 ≤ n := by dsimp [n]; omega
  rw [min_eq_right ht35_le]
  have hclip3_zero : clipN 34533 0 (kCeilN b3 b5 4) b3 8 = 0 := by
    unfold clipN; dsimp only; rw [kMaxN_eq, max_eq_right (Nat.zero_le _)]
    rw [Nat.ble_eq_true_of_le (by omega), Bool.cond_true]
  rw [hclip3_zero, Nat.zero_add]
  unfold clipN; dsimp only; rw [kMaxN_eq]
  have hmax5 : max (kCeilN b3 b5 4) (kCeilN 34533 b5 12) = kCeilN 34533 b5 12 := by omega
  rw [hmax5]
  have hlt : ¬ n ≤ kCeilN 34533 b5 12 := by dsimp [n]; omega
  have hble : Nat.ble n (kCeilN 34533 b5 12) = false :=
    Bool.eq_false_iff.mpr fun e => hlt (Nat.le_of_ble_eq_true e)
  rw [hble, Bool.cond_false]
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]

private theorem evalNegGen_eq_N2 {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1390)
    (h1 : 1202 ≤ c + f + r) (h2 : c < cUn3F r f) (h3 : c < cEndF f) :
    evalNegGen r f c = evalN2a r f c + evalN2b r f c := by
  unfold evalNegGen evalN2a evalN2b cUn3F cEndF cmaxF at *
  dsimp only at *
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq] at *
  set n := (4670 - r - (2 * c + 3 * f)) / 3
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hbn : Nat.beq n 0 = false := Bool.eq_false_iff.mpr fun e => by have := Nat.eq_of_beq_eq_true e; omega
  rw [hbn, Bool.cond_false, kMinN_eq]
  set b3 := b3F r f c; set b5 := b5F r f c
  have hb3 : b3 = 23999 + 3 * r + 5 * c + 7 * f := by dsimp only [b3]; unfold b3F; simp only [Nat.add_eq, Nat.mul_eq]
  have hb5 : b5 = 19332 + 4 * r + 7 * c + 10 * f := by dsimp only [b5]; unfold b5F; simp only [Nat.add_eq, Nat.mul_eq]
  have hs35 : kCeilN b3 b5 4 = (b3 - b5 + 3) / 4 := kCeilN_eq_div (by decide) (by omega)
  have hst3 : kCeilN 34533 b3 8 = (34533 - b3 + 7) / 8 := kCeilN_eq_div (by decide) (by omega)
  have hst5 : kCeilN 34533 b5 12 ≤ kCeilN b3 b5 4 := by
    by_cases h5 : 34533 ≤ b5
    · rw [kCeilN_eq_zero h5]; exact Nat.zero_le _
    · rw [kCeilN_eq_div (by decide) (by omega)]; omega
  have ht35_le : kCeilN b3 b5 4 ≤ n := by dsimp [n]; omega
  rw [min_eq_right ht35_le]
  congr 1
  · unfold clipN; dsimp only; rw [kMaxN_eq, max_eq_right (Nat.zero_le _)]
    by_cases hle : kCeilN b3 b5 4 ≤ kCeilN 34533 b3 8
    · have heq : kCeilN b3 b5 4 = kCeilN 34533 b3 8 := by omega
      rw [heq, Nat.ble_eq_true_of_le le_rfl, Bool.cond_true, Nat.sub_self]; rfl
    · rw [Bool.eq_false_iff.mpr (fun e => hle (Nat.le_of_ble_eq_true e)), Bool.cond_false]
      simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  · unfold clipN; dsimp only; rw [kMaxN_eq, max_eq_left hst5]
    by_cases hle : n ≤ kCeilN b3 b5 4
    · have heq : n = kCeilN b3 b5 4 := by omega
      rw [heq, Nat.ble_eq_true_of_le le_rfl, Bool.cond_true, Nat.sub_self]; rfl
    · rw [Bool.eq_false_iff.mpr (fun e => hle (Nat.le_of_ble_eq_true e)), Bool.cond_false]
      simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]

private theorem evalNegGen_eq_N3 {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1390)
    (h1 : cUn3F r f ≤ c) (h2 : c < cEndF f) :
    evalNegGen r f c = evalN3 r f c := by
  unfold evalNegGen evalN3 cUn3F cEndF cmaxF at *
  dsimp only at *
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq] at *
  set n := (4670 - r - (2 * c + 3 * f)) / 3
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hbn : Nat.beq n 0 = false := Bool.eq_false_iff.mpr fun e => by have := Nat.eq_of_beq_eq_true e; omega
  rw [hbn, Bool.cond_false, kMinN_eq]
  set b3 := b3F r f c; set b5 := b5F r f c
  have hb3 : b3 = 23999 + 3 * r + 5 * c + 7 * f := by dsimp only [b3]; unfold b3F; simp only [Nat.add_eq, Nat.mul_eq]
  have hb5 : b5 = 19332 + 4 * r + 7 * c + 10 * f := by dsimp only [b5]; unfold b5F; simp only [Nat.add_eq, Nat.mul_eq]
  have hs35 : kCeilN b3 b5 4 = (b3 - b5 + 3) / 4 := kCeilN_eq_div (by decide) (by omega)
  have hst3 : kCeilN 34533 b3 8 = 0 := kCeilN_eq_zero (by omega)
  have hst5 : kCeilN 34533 b5 12 ≤ kCeilN b3 b5 4 := by
    by_cases h5 : 34533 ≤ b5
    · rw [kCeilN_eq_zero h5]; exact Nat.zero_le _
    · rw [kCeilN_eq_div (by decide) (by omega)]; omega
  have ht35_le : kCeilN b3 b5 4 ≤ n := by dsimp [n]; omega
  rw [min_eq_right ht35_le]
  congr 1
  · unfold clipN; dsimp only; rw [kMaxN_eq, hst3, max_self]
    have hlt : ¬ kCeilN b3 b5 4 ≤ 0 := by omega
    rw [Bool.eq_false_iff.mpr (fun e => hlt (Nat.le_of_ble_eq_true e)), Bool.cond_false]
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.mul_zero, Nat.add_zero, Nat.sub_zero]
  · unfold clipN; dsimp only; rw [kMaxN_eq, max_eq_left hst5]
    by_cases hle : n ≤ kCeilN b3 b5 4
    · have heq : n = kCeilN b3 b5 4 := by omega
      rw [heq, Nat.ble_eq_true_of_le le_rfl, Bool.cond_true, Nat.sub_self]; rfl
    · rw [Bool.eq_false_iff.mpr (fun e => hle (Nat.le_of_ble_eq_true e)), Bool.cond_false]
      simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]

-- NEG3 2D collapse for each r < 3!
def negBand1 (r : ℕ) : ℕ :=
  let f1 := Nat.sub 1197 r
  let tN1 := trap 0 f1 12 12 (fun _ => 0) (fun f => Nat.sub 1197 (Nat.add f r)) (evalN1 r)
  let s1 := sumLin (fun f => sumLin (evalNegGen r f) (Nat.sub 1197 (Nat.add f r)) (Nat.sub 1202 (Nat.add f r))) 0 f1
  let tN2a := trap 0 f1 40 8 (fun f => Nat.sub 1202 (Nat.add f r)) (cUn3F r) (evalN2a r)
  let tN2b := trap 0 f1 60 6 (fun f => Nat.sub 1202 (Nat.add f r)) (cUn3F r) (evalN2b r)
  let tN3 := trap 0 f1 60 6 (cUn3F r) cEndF (evalN3 r)
  let s2 := sumLin (fun f => sumLin (evalNegGen r f) (cEndF f) (cmaxF f)) 0 f1
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add tN1 s1) tN2a) tN2b) tN3) s2

def negBand2 (r : ℕ) : ℕ :=
  sumLin (fun f => sumLin (evalNegGen r f) 0 (cmaxF f)) (Nat.sub 1197 r) (Nat.sub 1202 r)

def negBand3 (r : ℕ) : ℕ :=
  let f0 := Nat.sub 1202 r
  let tN2a := trap f0 1391 40 8 (fun _ => 0) (cUn3F r) (evalN2a r)
  let tN2b := trap f0 1391 60 6 (fun _ => 0) (cUn3F r) (evalN2b r)
  let tN3 := trap f0 1391 60 6 (cUn3F r) cEndF (evalN3 r)
  let s2 := sumLin (fun f => sumLin (evalNegGen r f) (cEndF f) (cmaxF f)) f0 1391
  Nat.add (Nat.add (Nat.add tN2a tN2b) tN3) s2

def negTotalR (r : ℕ) : ℕ := Nat.add (Nat.add (negBand1 r) (negBand2 r)) (negBand3 r)

private theorem negN1_bicub {r : ℕ} (hr : r < 3) (remf : ℕ) (hfl : 0 + remf < 1197 - r)
    (remc : ℕ) (hremc : remc < 12) :
    let nf := (1197 - r - (0 + remf) + 11) / 12
    let fAt := fun j => 0 + remf + j * 12
    IsBiCubOn nf (fun j => (1197 - (fAt j + r) - 0 + (11 - remc)) / 12)
      (fun j k => evalN1 r (fAt j) (0 + remc + k * 12)) := by
  intro nf fAt
  set nc := fun j => (1197 - (fAt j + r) - 0 + (11 - remc)) / 12
  have hfc := fc_affine (f0 := 0) (f1 := 1197 - r) (fstep := 12) (cstep := 12) (by decide) (by decide)
    (loF := fun _ => 0) (hiF := fun f => 1197 - (f + r)) (slo := 0)
    (fun _ _ _ => by simp) remf hfl remc hremc
  let fb := remf; let cb := remc
  let n0 : ℤ := ((4670 - r - (2 * cb + 3 * fb)) / 3 : ℕ)
  let b50 : ℤ := (b5F r fb cb : ℕ)
  let st50 : ℤ := ((34533 - b5F r fb cb + 11) / 12 : ℕ)
  have hpt (j : ℕ) (hj : j < nf) (k : ℕ) (hk : k < nc j) :
      (b5F r (fAt j) (0 + remc + k * 12) : ℤ) = b50 + 120 * j + 84 * k ∧
      (kCeilN 34533 (b5F r (fAt j) (0 + remc + k * 12)) 12 : ℤ) = st50 - 10 * j - 7 * k ∧
      (((4670 - r - (2 * (0 + remc + k * 12) + 3 * fAt j)) / 3 : ℕ) : ℤ) = n0 - 12 * j - 8 * k ∧
      34533 ≤ b5F r (fAt j) (0 + remc + k * 12) + 12 * kCeilN 34533 (b5F r (fAt j) (0 + remc + k * 12)) 12 ∧
      kCeilN 34533 (b5F r (fAt j) (0 + remc + k * 12)) 12 ≤
        (4670 - r - (2 * (0 + remc + k * 12) + 3 * fAt j)) / 3 := by
    obtain ⟨_, hfj, _, hclt, hfeq, hceq⟩ := hfc j hj k hk
    dsimp only [fAt] at hfj hclt hfeq ⊢
    have hb5 : (b5F r (0 + remf + j * 12) (0 + remc + k * 12) : ℤ) = b50 + 120 * j + 84 * k := by
      dsimp only [b50, fb, cb]; unfold b5F; simp only [Nat.add_eq, Nat.mul_eq]; push_cast; ring
    have hb5_le : b5F r (0 + remf + j * 12) (0 + remc + k * 12) ≤ 34533 := by
      unfold b5F; simp only [Nat.add_eq, Nat.mul_eq]; omega
    have hb50_le : b5F r fb cb ≤ 34533 := by
      dsimp only [fb, cb]; unfold b5F; simp only [Nat.add_eq, Nat.mul_eq]; omega
    have hst5_eq : kCeilN 34533 (b5F r (0 + remf + j * 12) (0 + remc + k * 12)) 12 =
        (34533 - b5F r (0 + remf + j * 12) (0 + remc + k * 12) + 11) / 12 :=
      kCeilN_eq_div (by decide) hb5_le
    have hst5 : (kCeilN 34533 (b5F r (0 + remf + j * 12) (0 + remc + k * 12)) 12 : ℤ) = st50 - 10 * j - 7 * k := by
      rw [hst5_eq]
      have hdiv := div_affine_eq (d := 12) (by decide)
        (A := 34533 - b5F r (0 + remf + j * 12) (0 + remc + k * 12) + 11)
        (B := 34533 - b5F r fb cb + 11) (s := -(10 * (j : ℤ) + 7 * k)) (by
          dsimp only [b50] at hb5; omega)
      rw [hdiv]; dsimp only [st50]; ring
    have hn_eq : (((4670 - r - (2 * (0 + remc + k * 12) + 3 * (0 + remf + j * 12))) / 3 : ℕ) : ℤ) = n0 - 12 * j - 8 * k := by
      have hdiv := div_affine_eq (d := 3) (by decide)
        (A := 4670 - r - (2 * (0 + remc + k * 12) + 3 * (0 + remf + j * 12)))
        (B := 4670 - r - (2 * cb + 3 * fb)) (s := -(12 * (j : ℤ) + 8 * k)) (by dsimp only [fb, cb]; omega)
      rw [hdiv]; dsimp only [n0]; ring
    have hge : 34533 ≤ b5F r (0 + remf + j * 12) (0 + remc + k * 12) +
        12 * kCeilN 34533 (b5F r (0 + remf + j * 12) (0 + remc + k * 12)) 12 := by
      rw [hst5_eq]; omega
    have hle : kCeilN 34533 (b5F r (0 + remf + j * 12) (0 + remc + k * 12)) 12 ≤
        (4670 - r - (2 * (0 + remc + k * 12) + 3 * (0 + remf + j * 12))) / 3 := by
      rw [hst5_eq]; unfold b5F; simp only [Nat.add_eq, Nat.mul_eq]; omega
    exact ⟨hb5, hst5, hn_eq, hge, hle⟩
  unfold evalN1
  refine poly6_isBiCubOn 12 (biAff_of_int (b50 + 12 * st50 - 34533) 0 0 ?_)
    (biAff_of_int (n0 - st50) (-2) (-1) ?_)
  · intro j hj k hk
    obtain ⟨hb5, hst5, _, hge, _⟩ := hpt j hj k hk
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]; omega
  · intro j hj k hk
    obtain ⟨_, hst5, hn_eq, _, hle⟩ := hpt j hj k hk
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega

private theorem negN2a_bicub {r f0 f1 : ℕ} (hr : r < 3) (hf1 : f1 ≤ 1391)
    {loF : ℕ → ℕ} {slo : ℤ} (hslo : slo = -40 ∨ slo = 0)
    (hlo_ge : ∀ f, f0 ≤ f → f < f1 → 1202 ≤ loF f + f + r)
    (hstep_lo : ∀ f, f0 ≤ f → f + 40 < f1 → (loF (f + 40) : ℤ) = (loF f : ℤ) + slo)
    (remf : ℕ) (hfl : f0 + remf < f1) (remc : ℕ) (hremc : remc < 8) :
    let nf := (f1 - (f0 + remf) + 39) / 40
    let fAt := fun j => f0 + remf + j * 40
    IsBiCubOn nf (fun j => (cUn3F r (fAt j) - loF (fAt j) + (7 - remc)) / 8)
      (fun j k => evalN2a r (fAt j) (loF (fAt j) + remc + k * 8)) := by
  intro nf fAt
  have hfc := fc_affine (f0 := f0) (f1 := f1) (fstep := 40) (cstep := 8) (by decide) (by decide)
    (loF := loF) (hiF := cUn3F r) (slo := slo) hstep_lo remf hfl remc hremc
  let fb := f0 + remf; let cb := loF fb + remc
  by_cases hcb_lt : cb < cUn3F r fb
  swap
  · refine ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fun j hj k hk => ?_⟩
    obtain ⟨_, hfj, _, hclt, hfeq, hceq⟩ := hfc j hj k hk
    have hstep_hi : (cUn3F r (fAt j) : ℤ) ≤ (cUn3F r fb : ℤ) - 56 * j := by
      dsimp only [fAt, fb]; unfold cUn3F; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega
    dsimp only [fAt, fb, cb] at hcb_lt hclt hfeq hceq hstep_hi
    push_cast at hfeq hceq
    rcases hslo with rfl | rfl <;> omega
  let b30 : ℤ := (b3F r fb cb : ℕ)
  let b50 : ℤ := (b5F r fb cb : ℕ)
  let st30 : ℤ := ((34533 - b3F r fb cb + 7) / 8 : ℕ)
  let s350 : ℤ := ((b3F r fb cb - b5F r fb cb + 3) / 4 : ℕ)
  let q_st3 : ℤ := (280 + 5 * slo) / 8
  let q_s35 : ℤ := (120 + 2 * slo) / 4
  have hdiv8 : 8 * q_st3 = 280 + 5 * slo := by rcases hslo with rfl | rfl <;> decide
  have hdiv4 : 4 * q_s35 = 120 + 2 * slo := by rcases hslo with rfl | rfl <;> decide
  have hb30 : b3F r fb cb ≤ 34533 ∧ b5F r fb cb ≤ b3F r fb cb := by
    unfold cUn3F at hcb_lt; unfold b3F b5F; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq] at hcb_lt ⊢; omega
  have hpt (j : ℕ) (hj : j < nf) (k : ℕ)
      (hk : k < (cUn3F r (fAt j) - loF (fAt j) + (7 - remc)) / 8) :
      (b3F r (fAt j) (loF (fAt j) + remc + k * 8) : ℤ) = b30 + (280 + 5 * slo) * j + 40 * k ∧
      (kCeilN 34533 (b3F r (fAt j) (loF (fAt j) + remc + k * 8)) 8 : ℤ) = st30 - q_st3 * j - 5 * k ∧
      (kCeilN (b3F r (fAt j) (loF (fAt j) + remc + k * 8))
              (b5F r (fAt j) (loF (fAt j) + remc + k * 8)) 4 : ℤ) = s350 - q_s35 * j - 4 * k ∧
      34533 ≤ b3F r (fAt j) (loF (fAt j) + remc + k * 8) +
        8 * kCeilN 34533 (b3F r (fAt j) (loF (fAt j) + remc + k * 8)) 8 ∧
      kCeilN 34533 (b3F r (fAt j) (loF (fAt j) + remc + k * 8)) 8 ≤
        kCeilN (b3F r (fAt j) (loF (fAt j) + remc + k * 8))
               (b5F r (fAt j) (loF (fAt j) + remc + k * 8)) 4 := by
    obtain ⟨hf0j, hfj, hloj, hclt, hfeq, hceq⟩ := hfc j hj k hk
    dsimp only [fAt] at hf0j hfj hloj hclt hfeq hceq
    have h1202 : 1202 ≤ loF (fAt j) + remc + k * 8 + fAt j + r := by
      have := hlo_ge (fAt j) hf0j hfj; omega
    have hb3_le : b3F r (fAt j) (loF (fAt j) + remc + k * 8) ≤ 34533 := by
      unfold cUn3F at hclt; unfold b3F; dsimp only [fAt]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq] at hclt ⊢; omega
    have hb5_le_b3 : b5F r (fAt j) (loF (fAt j) + remc + k * 8) ≤ b3F r (fAt j) (loF (fAt j) + remc + k * 8) := by
      unfold cUn3F at hclt; unfold b3F b5F; dsimp only [fAt]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq] at hclt ⊢; omega
    have hst3_eq := kCeilN_eq_div (a := 34533) (b := b3F r (fAt j) (loF (fAt j) + remc + k * 8)) (d := 8) (by decide) hb3_le
    have hs35_eq := kCeilN_eq_div (a := b3F r (fAt j) (loF (fAt j) + remc + k * 8))
      (b := b5F r (fAt j) (loF (fAt j) + remc + k * 8)) (d := 4) (by decide) hb5_le_b3
    have hb3 : (b3F r (fAt j) (loF (fAt j) + remc + k * 8) : ℤ) = b30 + (280 + 5 * slo) * j + 40 * k := by
      dsimp only [b30, fb, cb, fAt]; unfold b3F; simp only [Nat.add_eq, Nat.mul_eq]; push_cast at hfeq hceq ⊢; linear_combination 7 * hfeq + 5 * hceq
    have hb5 : (b5F r (fAt j) (loF (fAt j) + remc + k * 8) : ℤ) = b50 + (400 + 7 * slo) * j + 56 * k := by
      dsimp only [b50, fb, cb, fAt]; unfold b5F; simp only [Nat.add_eq, Nat.mul_eq]; push_cast at hfeq hceq ⊢; linear_combination 10 * hfeq + 7 * hceq
    have hst3 : (kCeilN 34533 (b3F r (fAt j) (loF (fAt j) + remc + k * 8)) 8 : ℤ) = st30 - q_st3 * j - 5 * k := by
      rw [hst3_eq]
      have hdiv := div_affine_eq (d := 8) (by decide)
        (A := 34533 - b3F r (fAt j) (loF (fAt j) + remc + k * 8) + 7)
        (B := 34533 - b3F r fb cb + 7) (s := -(q_st3 * j + 5 * k)) (by
          have hA : ((34533 - b3F r (fAt j) (loF (fAt j) + remc + k * 8) + 7 : ℕ) : ℤ) =
              34533 - (b3F r (fAt j) (loF (fAt j) + remc + k * 8) : ℤ) + 7 := by omega
          have hB : ((34533 - b3F r fb cb + 7 : ℕ) : ℤ) = 34533 - b30 + 7 := by dsimp only [b30]; omega
          rw [hA, hB, hb3]; push_cast; linear_combination (j : ℤ) * hdiv8)
      rw [hdiv]; dsimp only [st30]; ring
    have hs35 : (kCeilN (b3F r (fAt j) (loF (fAt j) + remc + k * 8))
        (b5F r (fAt j) (loF (fAt j) + remc + k * 8)) 4 : ℤ) = s350 - q_s35 * j - 4 * k := by
      rw [hs35_eq]
      have hdiv := div_affine_eq (d := 4) (by decide)
        (A := b3F r (fAt j) (loF (fAt j) + remc + k * 8) - b5F r (fAt j) (loF (fAt j) + remc + k * 8) + 3)
        (B := b3F r fb cb - b5F r fb cb + 3) (s := -(q_s35 * j + 4 * k)) (by
          have hA : ((b3F r (fAt j) (loF (fAt j) + remc + k * 8) - b5F r (fAt j) (loF (fAt j) + remc + k * 8) + 3 : ℕ) : ℤ) =
              (b3F r (fAt j) (loF (fAt j) + remc + k * 8) : ℤ) - (b5F r (fAt j) (loF (fAt j) + remc + k * 8) : ℤ) + 3 := by omega
          have hB : ((b3F r fb cb - b5F r fb cb + 3 : ℕ) : ℤ) = b30 - b50 + 3 := by dsimp only [b30, b50]; omega
          rw [hA, hB, hb3, hb5]; push_cast; linear_combination (j : ℤ) * hdiv4)
      rw [hdiv]; dsimp only [s350]; ring
    have hge : 34533 ≤ b3F r (fAt j) (loF (fAt j) + remc + k * 8) +
        8 * kCeilN 34533 (b3F r (fAt j) (loF (fAt j) + remc + k * 8)) 8 := by rw [hst3_eq]; omega
    have hle : kCeilN 34533 (b3F r (fAt j) (loF (fAt j) + remc + k * 8)) 8 ≤
        kCeilN (b3F r (fAt j) (loF (fAt j) + remc + k * 8)) (b5F r (fAt j) (loF (fAt j) + remc + k * 8)) 4 := by
      rw [hst3_eq, hs35_eq]; unfold b3F b5F at *; simp only [Nat.add_eq, Nat.mul_eq] at *; omega
    exact ⟨hb3, hst3, hs35, hge, hle⟩
  unfold evalN2a
  refine poly6_isBiCubOn 8 (biAff_of_int (b30 + 8 * st30 - 34533) 0 0 ?_)
    (biAff_of_int (s350 - st30) (q_st3 - q_s35) 1 ?_)
  · intro j hj k hk
    obtain ⟨hb3, hst3, _, hge, _⟩ := hpt j hj k hk
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
    have hsub : ((b3F r (fAt j) (loF (fAt j) + remc + k * 8) +
        8 * kCeilN 34533 (b3F r (fAt j) (loF (fAt j) + remc + k * 8)) 8 - 34533 : ℕ) : ℤ) =
        (b3F r (fAt j) (loF (fAt j) + remc + k * 8) : ℤ) +
        8 * (kCeilN 34533 (b3F r (fAt j) (loF (fAt j) + remc + k * 8)) 8 : ℤ) - 34533 := by omega
    rw [hsub, hb3, hst3]; linear_combination -(j : ℤ) * hdiv8
  · intro j hj k hk
    obtain ⟨_, hst3, hs35, _, hle⟩ := hpt j hj k hk
    simp only [Nat.sub_eq]
    have hsub : ((kCeilN (b3F r (fAt j) (loF (fAt j) + remc + k * 8))
        (b5F r (fAt j) (loF (fAt j) + remc + k * 8)) 4 -
        kCeilN 34533 (b3F r (fAt j) (loF (fAt j) + remc + k * 8)) 8 : ℕ) : ℤ) =
        (kCeilN (b3F r (fAt j) (loF (fAt j) + remc + k * 8))
          (b5F r (fAt j) (loF (fAt j) + remc + k * 8)) 4 : ℤ) -
        (kCeilN 34533 (b3F r (fAt j) (loF (fAt j) + remc + k * 8)) 8 : ℤ) := by omega
    rw [hsub, hs35, hst3]; ring

private theorem negN2b_bicub {r f0 f1 : ℕ} (hr : r < 3) (hf1 : f1 ≤ 1391)
    {loF hiF : ℕ → ℕ} {slo : ℤ} (hslo : slo = -60 ∨ slo = 0 ∨ slo = -84)
    (hlo_ge : ∀ f, f0 ≤ f → f < f1 → 1202 ≤ loF f + f + r)
    (hhi_le : ∀ f, f0 ≤ f → f < f1 → hiF f ≤ cEndF f)
    (hstep_lo : ∀ f, f0 ≤ f → f + 60 < f1 → (loF (f + 60) : ℤ) = (loF f : ℤ) + slo)
    (hhi_anti : ∀ f, f0 ≤ f → f + 60 < f1 → (hiF (f + 60) : ℤ) ≤ (hiF f : ℤ) + slo)
    (remf : ℕ) (hfl : f0 + remf < f1) (remc : ℕ) (hremc : remc < 6) :
    let nf := (f1 - (f0 + remf) + 59) / 60
    let fAt := fun j => f0 + remf + j * 60
    IsBiCubOn nf (fun j => (hiF (fAt j) - loF (fAt j) + (5 - remc)) / 6)
      (fun j k => evalN2b r (fAt j) (loF (fAt j) + remc + k * 6)) := by
  intro nf fAt
  have hfc := fc_affine (f0 := f0) (f1 := f1) (fstep := 60) (cstep := 6) (by decide) (by decide)
    (loF := loF) (hiF := hiF) (slo := slo) hstep_lo remf hfl remc hremc
  let fb := f0 + remf; let cb := loF fb + remc
  by_cases hcb_lt_hi : cb < hiF fb
  swap
  · refine ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fun j hj k hk => ?_⟩
    obtain ⟨_, hfj, _, hclt, _, hceq⟩ := hfc j hj k hk
    have hhi_ind : ∀ m, fb + m * 60 < f1 → (hiF (fb + m * 60) : ℤ) ≤ (hiF fb : ℤ) + slo * m := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have h1 := ih (by omega)
        have h2 := hhi_anti (fb + m * 60) (by dsimp only [fb]; omega) (by omega)
        have heq : fb + (m + 1) * 60 = fb + m * 60 + 60 := by ring
        rw [heq]; push_cast; linarith
    have hhi_j := hhi_ind j hfj
    dsimp only [fAt, fb, cb] at hcb_lt_hi hclt hceq hhi_j
    push_cast at hceq
    omega
  have hcb_lt : cb < cEndF fb := lt_of_lt_of_le hcb_lt_hi (hhi_le fb (by omega) hfl)
  let n0 : ℤ := ((4670 - r - (2 * cb + 3 * fb)) / 3 : ℕ)
  let b30 : ℤ := (b3F r fb cb : ℕ)
  let b50 : ℤ := (b5F r fb cb : ℕ)
  let s350 : ℤ := ((b3F r fb cb - b5F r fb cb + 3) / 4 : ℕ)
  let q_n : ℤ := (180 + 2 * slo) / 3
  let q_s35 : ℤ := (180 + 2 * slo) / 4
  have hd3 : 3 * q_n = 180 + 2 * slo := by rcases hslo with rfl | rfl | rfl <;> decide
  have hd4 : 4 * q_s35 = 180 + 2 * slo := by rcases hslo with rfl | rfl | rfl <;> decide
  have hb50_le : b5F r fb cb ≤ b3F r fb cb ∧ 2 * cb + 3 * fb ≤ 4670 - r := by
    unfold cEndF cmaxF at hcb_lt; unfold b3F b5F; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq] at hcb_lt ⊢; omega
  have hpt (j : ℕ) (hj : j < nf) (k : ℕ)
      (hk : k < (hiF (fAt j) - loF (fAt j) + (5 - remc)) / 6) :
      (b5F r (fAt j) (loF (fAt j) + remc + k * 6) : ℤ) = b50 + (600 + 7 * slo) * j + 42 * k ∧
      (kCeilN (b3F r (fAt j) (loF (fAt j) + remc + k * 6))
              (b5F r (fAt j) (loF (fAt j) + remc + k * 6)) 4 : ℤ) = s350 - q_s35 * j - 3 * k ∧
      (((4670 - r - (2 * (loF (fAt j) + remc + k * 6) + 3 * fAt j)) / 3 : ℕ) : ℤ) = n0 - q_n * j - 4 * k ∧
      34533 ≤ b5F r (fAt j) (loF (fAt j) + remc + k * 6) +
        12 * kCeilN (b3F r (fAt j) (loF (fAt j) + remc + k * 6)) (b5F r (fAt j) (loF (fAt j) + remc + k * 6)) 4 ∧
      kCeilN (b3F r (fAt j) (loF (fAt j) + remc + k * 6)) (b5F r (fAt j) (loF (fAt j) + remc + k * 6)) 4 ≤
        (4670 - r - (2 * (loF (fAt j) + remc + k * 6) + 3 * fAt j)) / 3 := by
    obtain ⟨hf0j, hfj, hloj, hclt, hfeq, hceq⟩ := hfc j hj k hk
    have hcEnd : loF (fAt j) + remc + k * 6 < cEndF (fAt j) := lt_of_lt_of_le hclt (hhi_le (fAt j) hf0j hfj)
    have h1202 : 1202 ≤ loF (fAt j) + remc + k * 6 + fAt j + r := by
      have := hlo_ge (fAt j) hf0j hfj; omega
    have hb5_le_b3 : b5F r (fAt j) (loF (fAt j) + remc + k * 6) ≤ b3F r (fAt j) (loF (fAt j) + remc + k * 6) := by
      unfold cEndF cmaxF at hcEnd; unfold b3F b5F; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq] at hcEnd ⊢; omega
    have hs35_eq := kCeilN_eq_div (a := b3F r (fAt j) (loF (fAt j) + remc + k * 6))
      (b := b5F r (fAt j) (loF (fAt j) + remc + k * 6)) (d := 4) (by decide) hb5_le_b3
    have hb3 : (b3F r (fAt j) (loF (fAt j) + remc + k * 6) : ℤ) = b30 + (420 + 5 * slo) * j + 30 * k := by
      dsimp only [b30, fb, cb, fAt] at hfeq hceq ⊢; unfold b3F; simp only [Nat.add_eq, Nat.mul_eq]; push_cast at hfeq hceq ⊢; linear_combination 7 * hfeq + 5 * hceq
    have hb5 : (b5F r (fAt j) (loF (fAt j) + remc + k * 6) : ℤ) = b50 + (600 + 7 * slo) * j + 42 * k := by
      dsimp only [b50, fb, cb, fAt] at hfeq hceq ⊢; unfold b5F; simp only [Nat.add_eq, Nat.mul_eq]; push_cast at hfeq hceq ⊢; linear_combination 10 * hfeq + 7 * hceq
    have hs35 : (kCeilN (b3F r (fAt j) (loF (fAt j) + remc + k * 6))
        (b5F r (fAt j) (loF (fAt j) + remc + k * 6)) 4 : ℤ) = s350 - q_s35 * j - 3 * k := by
      rw [hs35_eq]
      have hdiv := div_affine_eq (d := 4) (by decide)
        (A := b3F r (fAt j) (loF (fAt j) + remc + k * 6) - b5F r (fAt j) (loF (fAt j) + remc + k * 6) + 3)
        (B := b3F r fb cb - b5F r fb cb + 3) (s := -(q_s35 * j + 3 * k)) (by
          have hA : ((b3F r (fAt j) (loF (fAt j) + remc + k * 6) - b5F r (fAt j) (loF (fAt j) + remc + k * 6) + 3 : ℕ) : ℤ) =
              (b3F r (fAt j) (loF (fAt j) + remc + k * 6) : ℤ) - (b5F r (fAt j) (loF (fAt j) + remc + k * 6) : ℤ) + 3 := by omega
          have hB : ((b3F r fb cb - b5F r fb cb + 3 : ℕ) : ℤ) = b30 - b50 + 3 := by dsimp only [b30, b50]; omega
          rw [hA, hB, hb3, hb5]; push_cast; linear_combination (j : ℤ) * hd4)
      rw [hdiv]; dsimp only [s350]; ring
    have h2c3f : 2 * (loF (fAt j) + remc + k * 6) + 3 * fAt j ≤ 4670 - r := by
      unfold cEndF cmaxF at hcEnd; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq] at hcEnd; omega
    have hn_eq : (((4670 - r - (2 * (loF (fAt j) + remc + k * 6) + 3 * fAt j)) / 3 : ℕ) : ℤ) =
        n0 - q_n * j - 4 * k := by
      have hdiv := div_affine_eq (d := 3) (by decide)
        (A := 4670 - r - (2 * (loF (fAt j) + remc + k * 6) + 3 * fAt j))
        (B := 4670 - r - (2 * cb + 3 * fb)) (s := -(q_n * j + 4 * k)) (by
          have hA : ((4670 - r - (2 * (loF (fAt j) + remc + k * 6) + 3 * fAt j) : ℕ) : ℤ) =
              4670 - (r : ℤ) - (2 * ((loF (fAt j) + remc + k * 6 : ℕ) : ℤ) + 3 * (fAt j : ℤ)) := by omega
          have hB : ((4670 - r - (2 * cb + 3 * fb) : ℕ) : ℤ) = 4670 - (r : ℤ) - (2 * (cb : ℤ) + 3 * (fb : ℤ)) := by omega
          rw [hA, hB]; dsimp only [fAt, fb, cb] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢
          linear_combination -2 * hceq - 3 * hfeq + (j : ℤ) * hd3)
      rw [hdiv]; dsimp only [n0]; ring
    have hge : 34533 ≤ b5F r (fAt j) (loF (fAt j) + remc + k * 6) +
        12 * kCeilN (b3F r (fAt j) (loF (fAt j) + remc + k * 6)) (b5F r (fAt j) (loF (fAt j) + remc + k * 6)) 4 := by
      rw [hs35_eq]; unfold b3F b5F at *; simp only [Nat.add_eq, Nat.mul_eq] at *; omega
    have hle : kCeilN (b3F r (fAt j) (loF (fAt j) + remc + k * 6)) (b5F r (fAt j) (loF (fAt j) + remc + k * 6)) 4 ≤
        (4670 - r - (2 * (loF (fAt j) + remc + k * 6) + 3 * fAt j)) / 3 := by
      rw [hs35_eq]; unfold cEndF cmaxF at hcEnd; unfold b3F b5F; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq] at hcEnd ⊢; omega
    exact ⟨hb5, hs35, hn_eq, hge, hle⟩
  unfold evalN2b
  refine poly6_isBiCubOn 12
    (biAff_of_int (b50 + 12 * s350 - 34533) (600 + 7 * slo - 12 * q_s35) 6 ?_)
    (biAff_of_int (n0 - s350) (q_s35 - q_n) (-1) ?_)
  · intro j hj k hk
    obtain ⟨hb5, hs35, _, hge, _⟩ := hpt j hj k hk
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
    have hsub : ((b5F r (fAt j) (loF (fAt j) + remc + k * 6) +
        12 * kCeilN (b3F r (fAt j) (loF (fAt j) + remc + k * 6)) (b5F r (fAt j) (loF (fAt j) + remc + k * 6)) 4 - 34533 : ℕ) : ℤ) =
        (b5F r (fAt j) (loF (fAt j) + remc + k * 6) : ℤ) +
        12 * (kCeilN (b3F r (fAt j) (loF (fAt j) + remc + k * 6)) (b5F r (fAt j) (loF (fAt j) + remc + k * 6)) 4 : ℤ) - 34533 := by omega
    rw [hsub, hb5, hs35]; ring
  · intro j hj k hk
    obtain ⟨_, hs35, hn_eq, _, hle⟩ := hpt j hj k hk
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
    have hsub : (((4670 - r - (2 * (loF (fAt j) + remc + k * 6) + 3 * fAt j)) / 3 -
        kCeilN (b3F r (fAt j) (loF (fAt j) + remc + k * 6)) (b5F r (fAt j) (loF (fAt j) + remc + k * 6)) 4 : ℕ) : ℤ) =
        (((4670 - r - (2 * (loF (fAt j) + remc + k * 6) + 3 * fAt j)) / 3 : ℕ) : ℤ) -
        (kCeilN (b3F r (fAt j) (loF (fAt j) + remc + k * 6)) (b5F r (fAt j) (loF (fAt j) + remc + k * 6)) 4 : ℤ) := by omega
    rw [hsub, hn_eq, hs35]; ring

private theorem negN3_bicub {r f0 f1 : ℕ} (hr : r < 3) (hf1 : f1 ≤ 1391)
    (remf : ℕ) (hfl : f0 + remf < f1) (remc : ℕ) (hremc : remc < 6) :
    let nf := (f1 - (f0 + remf) + 59) / 60
    let fAt := fun j => f0 + remf + j * 60
    IsBiCubOn nf (fun j => (cEndF (fAt j) - cUn3F r (fAt j) + (5 - remc)) / 6)
      (fun j k => evalN3 r (fAt j) (cUn3F r (fAt j) + remc + k * 6)) := by
  intro nf fAt
  have hstep_u : ∀ f, f0 ≤ f → f + 60 < f1 → (cUn3F r (f + 60) : ℤ) = (cUn3F r f : ℤ) + (-84) := by
    intro f _ hff; unfold cUn3F; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega
  have hfc := fc_affine (f0 := f0) (f1 := f1) (fstep := 60) (cstep := 6) (by decide) (by decide)
    (loF := cUn3F r) (hiF := cEndF) (slo := -84) hstep_u remf hfl remc hremc
  let fb := f0 + remf; let cb := cUn3F r fb + remc
  let b30 : ℤ := (b3F r fb cb : ℕ)
  let b50 : ℤ := (b5F r fb cb : ℕ)
  let s350 : ℤ := ((b3F r fb cb - b5F r fb cb + 3) / 4 : ℕ)
  have hpart2 : IsBiCubOn nf (fun j => (cEndF (fAt j) - cUn3F r (fAt j) + (5 - remc)) / 6)
      (fun j k => evalN2b r (fAt j) (cUn3F r (fAt j) + remc + k * 6)) :=
    negN2b_bicub hr hf1 (Or.inr (Or.inr rfl))
      (fun f _ hff => by unfold cUn3F; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
      (fun _ _ _ => le_rfl) hstep_u
      (fun f _ hff => by unfold cEndF cmaxF; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
      remf hfl remc hremc
  have hpart1 : IsBiCubOn nf (fun j => (cEndF (fAt j) - cUn3F r (fAt j) + (5 - remc)) / 6)
      (fun j k => poly6 (Nat.sub (b3F r (fAt j) (cUn3F r (fAt j) + remc + k * 6)) 34533) 8
        (kCeilN (b3F r (fAt j) (cUn3F r (fAt j) + remc + k * 6))
                (b5F r (fAt j) (cUn3F r (fAt j) + remc + k * 6)) 4)) := by
    refine poly6_isBiCubOn 8 (biAff_of_int (b30 - 34533) 0 30 ?_)
      (biAff_of_int s350 (-3) (-3) ?_)
    · intro j hj k hk
      obtain ⟨_, hfj, hloj, hclt, hfeq, hceq⟩ := hfc j hj k hk
      dsimp only [fAt] at hfj hloj hclt hfeq hceq
      have hb3 : (b3F r (fAt j) (cUn3F r (fAt j) + remc + k * 6) : ℤ) = b30 + 30 * k := by
        dsimp only [b30, fb, cb, fAt]; unfold b3F; simp only [Nat.add_eq, Nat.mul_eq]; push_cast at hfeq hceq ⊢; linear_combination 7 * hfeq + 5 * hceq
      have hge : 34533 ≤ b3F r (fAt j) (cUn3F r (fAt j) + remc + k * 6) := by
        unfold b3F cUn3F; dsimp only [fAt]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega
      simp only [Nat.sub_eq]; omega
    · intro j hj k hk
      obtain ⟨_, hfj, hloj, hclt, hfeq, hceq⟩ := hfc j hj k hk
      dsimp only [fAt] at hfj hloj hclt hfeq hceq
      have hb5_le_b3 : b5F r (fAt j) (cUn3F r (fAt j) + remc + k * 6) ≤ b3F r (fAt j) (cUn3F r (fAt j) + remc + k * 6) := by
        unfold cEndF cmaxF at hclt; unfold b3F b5F; dsimp only [fAt]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq] at hclt ⊢; omega
      have hs35_eq := kCeilN_eq_div (a := b3F r (fAt j) (cUn3F r (fAt j) + remc + k * 6))
        (b := b5F r (fAt j) (cUn3F r (fAt j) + remc + k * 6)) (d := 4) (by decide) hb5_le_b3
      have hb3 : (b3F r (fAt j) (cUn3F r (fAt j) + remc + k * 6) : ℤ) = b30 + 30 * k := by
        dsimp only [b30, fb, cb, fAt]; unfold b3F; simp only [Nat.add_eq, Nat.mul_eq]; push_cast at hfeq hceq ⊢; linear_combination 7 * hfeq + 5 * hceq
      have hb5 : (b5F r (fAt j) (cUn3F r (fAt j) + remc + k * 6) : ℤ) = b50 + 12 * j + 42 * k := by
        dsimp only [b50, fb, cb, fAt]; unfold b5F; simp only [Nat.add_eq, Nat.mul_eq]; push_cast at hfeq hceq ⊢; linear_combination 10 * hfeq + 7 * hceq
      have hb50_le : b5F r fb cb ≤ b3F r fb cb := by
        dsimp only [fb, cb]; unfold b3F b5F cUn3F; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega
      rw [hs35_eq]
      have hdiv := div_affine_eq (d := 4) (by decide)
        (A := b3F r (fAt j) (cUn3F r (fAt j) + remc + k * 6) - b5F r (fAt j) (cUn3F r (fAt j) + remc + k * 6) + 3)
        (B := b3F r fb cb - b5F r fb cb + 3) (s := -(3 * (j : ℤ) + 3 * k)) (by
          have hA : ((b3F r (fAt j) (cUn3F r (fAt j) + remc + k * 6) - b5F r (fAt j) (cUn3F r (fAt j) + remc + k * 6) + 3 : ℕ) : ℤ) =
              (b3F r (fAt j) (cUn3F r (fAt j) + remc + k * 6) : ℤ) - (b5F r (fAt j) (cUn3F r (fAt j) + remc + k * 6) : ℤ) + 3 := by omega
          have hB : ((b3F r fb cb - b5F r fb cb + 3 : ℕ) : ℤ) = b30 - b50 + 3 := by dsimp only [b30, b50]; omega
          rw [hA, hB, hb3, hb5]; push_cast; ring)
      rw [hdiv]; dsimp only [s350]; ring
  exact biCubOn_add hpart1 hpart2

theorem negTotalR_eq {r : ℕ} (hr : r < 3) :
    negTotalR r = ∑ f ∈ range 1391, ∑ c ∈ range ((4669 - 3 * f) / 2), evalNegGen r f c := by
  have hsplit : ∑ f ∈ range 1391, ∑ c ∈ range ((4669 - 3 * f) / 2), evalNegGen r f c =
      (∑ f ∈ Ico 0 (1197 - r), ∑ c ∈ range (cmaxF f), evalNegGen r f c) +
      (∑ f ∈ Ico (1197 - r) (1202 - r), ∑ c ∈ range (cmaxF f), evalNegGen r f c) +
      (∑ f ∈ Ico (1202 - r) 1391, ∑ c ∈ range (cmaxF f), evalNegGen r f c) := by
    rw [range_eq_Ico,
      ← sum_Ico_consecutive _ (by omega : 0 ≤ 1202 - r) (by omega : 1202 - r ≤ 1391),
      ← sum_Ico_consecutive _ (by omega : 0 ≤ 1197 - r) (by omega : 1197 - r ≤ 1202 - r)]
    rfl
  rw [hsplit]
  unfold negTotalR
  simp only [Nat.add_eq]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · -- Band 1: f ∈ [0, 1197 - r)
    unfold negBand1
    dsimp only
    simp only [Nat.add_eq, Nat.sub_eq]
    have hN1 := trap_eq_lin 0 (1197 - r) 12 12 (by decide) (by decide)
      (fun _ => 0) (fun f => 1197 - (f + r)) (evalNegGen r) (evalN1 r) 0 (-1)
      (fun _ _ _ => Nat.zero_le _) (fun _ _ _ => by simp) (fun f _ hff => by omega)
      (fun f _ hff c _ hc => evalNegGen_eq_N1 hr (by omega) (by omega) (by unfold cEndF cmaxF; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega))
      (fun remf _ hfl remc hremc => negN1_bicub hr remf hfl remc hremc)
    have hN2a := trap_eq_lin 0 (1197 - r) 40 8 (by decide) (by decide)
      (fun f => 1202 - (f + r)) (cUn3F r) (evalN2a r) (evalN2a r) (-40) (-2)
      (fun f _ hff => by unfold cUn3F; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
      (fun f _ hff => by omega)
      (fun f _ hff => by unfold cUn3F; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
      (fun _ _ _ _ _ _ => rfl)
      (fun remf _ hfl remc hremc => negN2a_bicub hr (by omega) (loF := fun f => 1202 - (f + r)) (Or.inl rfl)
        (fun f _ hff => by omega)
        (fun f _ hff => by omega) remf hfl remc hremc)
    have hN2b := trap_eq_lin 0 (1197 - r) 60 6 (by decide) (by decide)
      (fun f => 1202 - (f + r)) (cUn3F r) (evalN2b r) (evalN2b r) (-60) (-4)
      (fun f _ hff => by unfold cUn3F; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
      (fun f _ hff => by omega)
      (fun f _ hff => by unfold cUn3F; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
      (fun _ _ _ _ _ _ => rfl)
      (fun remf _ hfl remc hremc => negN2b_bicub hr (by omega) (loF := fun f => 1202 - (f + r)) (hiF := cUn3F r) (Or.inl rfl)
        (fun f _ hff => by omega)
        (fun f _ hff => by unfold cUn3F cEndF cmaxF; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
        (fun f _ hff => by omega)
        (fun f _ hff => by unfold cUn3F; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
        remf hfl remc hremc)
    have hN3 := trap_eq_lin 0 (1197 - r) 60 6 (by decide) (by decide)
      (cUn3F r) cEndF (evalNegGen r) (evalN3 r) (-84) (-1)
      (fun f _ hff => by unfold cUn3F cEndF cmaxF; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
      (fun f _ hff => by unfold cUn3F; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
      (fun f _ hff => by
        have hcE : cEndF (f + 60) + 90 = cEndF f := by unfold cEndF cmaxF; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega
        have hcU : cUn3F r (f + 60) + 84 = cUn3F r f := by unfold cUn3F; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega
        have hle1 : cUn3F r f ≤ cEndF f := by unfold cUn3F cEndF cmaxF; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega
        have hle2 : cUn3F r (f + 60) ≤ cEndF (f + 60) := by unfold cUn3F cEndF cmaxF; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega
        omega)
      (fun f _ hff c hc1 hc2 => evalNegGen_eq_N3 hr (by omega) hc1 hc2)
      (fun remf _ hfl remc hremc => negN3_bicub hr (by omega) remf hfl remc hremc)
    rw [hN1, hN2a, hN2b, hN3, sumLin_eq, sumLin_eq]
    simp_rw [sumLin_eq, ← sum_add_distrib]
    refine sum_congr rfl fun f hf => ?_
    have hf1 := (mem_Ico.mp hf).2
    have hN2_comb : (∑ c ∈ Ico (1202 - (f + r)) (cUn3F r f), evalN2a r f c) +
        (∑ c ∈ Ico (1202 - (f + r)) (cUn3F r f), evalN2b r f c) =
        ∑ c ∈ Ico (1202 - (f + r)) (cUn3F r f), evalNegGen r f c := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun c hc => (evalNegGen_eq_N2 hr (by omega) (by have := (mem_Ico.mp hc).1; omega)
        (mem_Ico.mp hc).2 (by have := (mem_Ico.mp hc).2; unfold cUn3F cEndF cmaxF at *; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq] at *; omega)).symm
    have hbds : 0 ≤ 1197 - (f + r) ∧ 1197 - (f + r) ≤ 1202 - (f + r) ∧
        1202 - (f + r) ≤ cUn3F r f ∧ cUn3F r f ≤ cEndF f ∧ cEndF f ≤ cmaxF f := by
      unfold cUn3F cEndF cmaxF; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega
    rw [range_eq_Ico,
      ← sum_Ico_consecutive _ (by omega : 0 ≤ cEndF f) hbds.2.2.2.2,
      ← sum_Ico_consecutive _ (by omega : 0 ≤ cUn3F r f) hbds.2.2.2.1,
      ← sum_Ico_consecutive _ (by omega : 0 ≤ 1202 - (f + r)) hbds.2.2.1,
      ← sum_Ico_consecutive _ hbds.1 hbds.2.1, ← hN2_comb]
    omega
  · -- Band 2: f ∈ [1197 - r, 1202 - r)
    unfold negBand2; simp only [Nat.sub_eq]; rw [sumLin_eq]
    refine sum_congr rfl fun f _ => by rw [sumLin_eq, range_eq_Ico]
  · -- Band 3: f ∈ [1202 - r, 1391)
    unfold negBand3
    dsimp only
    simp only [Nat.add_eq, Nat.sub_eq]
    have hN2a := trap_eq_lin (1202 - r) 1391 40 8 (by decide) (by decide)
      (fun _ => 0) (cUn3F r) (evalN2a r) (evalN2a r) 0 (-7)
      (fun _ _ _ => Nat.zero_le _) (fun _ _ _ => by simp)
      (fun f _ hff => by unfold cUn3F; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
      (fun _ _ _ _ _ _ => rfl)
      (fun remf _ hfl remc hremc => negN2a_bicub hr le_rfl (loF := fun _ => 0) (Or.inr rfl)
        (fun f hf0 _ => by omega)
        (fun _ _ _ => by simp) remf hfl remc hremc)
    have hN2b := trap_eq_lin (1202 - r) 1391 60 6 (by decide) (by decide)
      (fun _ => 0) (cUn3F r) (evalN2b r) (evalN2b r) 0 (-14)
      (fun _ _ _ => Nat.zero_le _) (fun _ _ _ => by simp)
      (fun f _ hff => by unfold cUn3F; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
      (fun _ _ _ _ _ _ => rfl)
      (fun remf _ hfl remc hremc => negN2b_bicub hr le_rfl (loF := fun _ => 0) (hiF := cUn3F r) (Or.inr (Or.inl rfl))
        (fun f hf0 _ => by omega)
        (fun f _ hff => by unfold cUn3F cEndF cmaxF; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
        (fun _ _ _ => by simp)
        (fun f _ hff => by unfold cUn3F; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
        remf hfl remc hremc)
    have hN3 := trap_eq_lin (1202 - r) 1391 60 6 (by decide) (by decide)
      (cUn3F r) cEndF (evalNegGen r) (evalN3 r) (-84) (-1)
      (fun f _ hff => by unfold cUn3F cEndF cmaxF; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
      (fun f _ hff => by unfold cUn3F; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
      (fun f _ hff => by
        have hcE : cEndF (f + 60) + 90 = cEndF f := by unfold cEndF cmaxF; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega
        have hcU : cUn3F r (f + 60) + 84 = cUn3F r f := by unfold cUn3F; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega
        have hle1 : cUn3F r f ≤ cEndF f := by unfold cUn3F cEndF cmaxF; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega
        have hle2 : cUn3F r (f + 60) ≤ cEndF (f + 60) := by unfold cUn3F cEndF cmaxF; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega
        omega)
      (fun f _ hff c hc1 hc2 => evalNegGen_eq_N3 hr (by omega) hc1 hc2)
      (fun remf _ hfl remc hremc => negN3_bicub hr le_rfl remf hfl remc hremc)
    rw [hN2a, hN2b, hN3, sumLin_eq]
    simp_rw [sumLin_eq, ← sum_add_distrib]
    refine sum_congr rfl fun f hf => ?_
    obtain ⟨hf0, hf1⟩ := mem_Ico.mp hf
    have hN2_comb : (∑ c ∈ Ico 0 (cUn3F r f), evalN2a r f c) +
        (∑ c ∈ Ico 0 (cUn3F r f), evalN2b r f c) =
        ∑ c ∈ Ico 0 (cUn3F r f), evalNegGen r f c := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun c hc => (evalNegGen_eq_N2 hr (by omega) (by omega)
        (mem_Ico.mp hc).2 (by have := (mem_Ico.mp hc).2; unfold cUn3F cEndF cmaxF at *; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq] at *; omega)).symm
    have hbds : 0 ≤ cUn3F r f ∧ cUn3F r f ≤ cEndF f ∧ cEndF f ≤ cmaxF f := by
      unfold cUn3F cEndF cmaxF; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega
    rw [range_eq_Ico,
      ← sum_Ico_consecutive _ (by omega : 0 ≤ cEndF f) hbds.2.2,
      ← sum_Ico_consecutive _ hbds.1 hbds.2.1, ← hN2_comb, sum_add_distrib]

private theorem sum_range3_eq_int (F : ℕ → ℕ) (v0 v1 v2 V : ℕ)
    (h0 : F 0 = v0) (h1 : F 1 = v1) (h2 : F 2 = v2) (hsum : v0 + v1 + v2 = V) :
    ((∑ r ∈ range 3, F r : ℕ) : ℤ) = (V : ℤ) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, hsum]

private theorem negTotalR0_check : negTotalR 0 = 345610054797274 := by decide +kernel
private theorem negTotalR1_check : negTotalR 1 = 345601020782510 := by decide +kernel
private theorem negTotalR2_check : negTotalR 2 = 345594279094282 := by decide +kernel

theorem sum_evalNegGen_eq :
    (∑ r ∈ range 3, ∑ f ∈ range 1391, ∑ c ∈ range ((4669 - 3 * f) / 2), (evalNegGen r f c : ℤ)) =
      1036805354674066 := by
  simp_rw [← Nat.cast_sum]
  exact sum_range3_eq_int
    (fun r => ∑ f ∈ range 1391, ∑ c ∈ range ((4669 - 3 * f) / 2), evalNegGen r f c)
    345610054797274 345601020782510 345594279094282 1036805354674066
    ((negTotalR_eq (r := 0) (by decide)).symm.trans negTotalR0_check)
    ((negTotalR_eq (r := 1) (by decide)).symm.trans negTotalR1_check)
    ((negTotalR_eq (r := 2) (by decide)).symm.trans negTotalR2_check)
    (by decide)

/-! ### `POS7` Definitions, Exactness, & 2D Quartic Collapse -/

def b0LoF (r f c : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add 28666 r) (Nat.mul 2 c)) (Nat.mul 4 f)

def b0HiF (r f c : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add 27276 r) (Nat.mul 3 c)) (Nat.mul 5 f)

def evalR1 (r f c : ℕ) : ℕ :=
  let n := Nat.div (Nat.sub (Nat.sub 4670 r) (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))) 3
  let b0 := b0LoF r f c; let b1 := b1F r f c; let b3 := b3F r f c; let b5 := b5F r f c
  let st0 := kCeilN 30000 b0 3
  let s01 := kCeilN b0 b1 3
  let s13 := kCeilN b1 b3 2
  let s35 := kCeilN b3 b5 4
  Nat.add (Nat.add (Nat.add
    (poly6 (Nat.sub (Nat.add b0 (Nat.mul 3 st0)) 30000) 3 (Nat.sub s01 st0))
    (poly6 (Nat.sub (Nat.add b1 (Nat.mul 6 s01)) 30000) 6 (Nat.sub s13 s01)))
    (poly6 (Nat.sub (Nat.add b3 (Nat.mul 8 s13)) 30000) 8 (Nat.sub s35 s13)))
    (poly6 (Nat.sub (Nat.add b5 (Nat.mul 12 s35)) 30000) 12 (Nat.sub n s35))

def evalR2 (r f c : ℕ) : ℕ :=
  let n := Nat.div (Nat.sub (Nat.sub 4670 r) (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))) 3
  let b0 := b0LoF r f c; let b1 := b1F r f c; let b3 := b3F r f c; let b5 := b5F r f c
  let s01 := kCeilN b0 b1 3
  let s13 := kCeilN b1 b3 2
  let s35 := kCeilN b3 b5 4
  Nat.add (Nat.add (Nat.add
    (poly6 (Nat.sub b0 30000) 3 s01)
    (poly6 (Nat.sub (Nat.add b1 (Nat.mul 6 s01)) 30000) 6 (Nat.sub s13 s01)))
    (poly6 (Nat.sub (Nat.add b3 (Nat.mul 8 s13)) 30000) 8 (Nat.sub s35 s13)))
    (poly6 (Nat.sub (Nat.add b5 (Nat.mul 12 s35)) 30000) 12 (Nat.sub n s35))

def evalR3 (r f c : ℕ) : ℕ :=
  let n := Nat.div (Nat.sub (Nat.sub 4670 r) (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))) 3
  let b0 := b0LoF r f c; let b1 := b1F r f c; let b2 := b2F r f c
  let b3 := b3F r f c; let b5 := b5F r f c
  let s01 := kCeilN b0 b1 3
  let s12 := Nat.sub b1 b2
  let s23 := Nat.sub b2 b3
  let s35 := kCeilN b3 b5 4
  Nat.add (Nat.add (Nat.add (Nat.add
    (poly6 (Nat.sub b0 30000) 3 s01)
    (poly6 (Nat.sub (Nat.add b1 (Nat.mul 6 s01)) 30000) 6 (Nat.sub s12 s01)))
    (poly6 (Nat.sub (Nat.add b2 (Nat.mul 7 s12)) 30000) 7 (Nat.sub s23 s12)))
    (poly6 (Nat.sub (Nat.add b3 (Nat.mul 8 s23)) 30000) 8 (Nat.sub s35 s23)))
    (poly6 (Nat.sub (Nat.add b5 (Nat.mul 12 s35)) 30000) 12 (Nat.sub n s35))

def evalR4 (r f c : ℕ) : ℕ :=
  let n := Nat.div (Nat.sub (Nat.sub 4670 r) (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))) 3
  let b0 := b0HiF r f c; let b2 := b2F r f c; let b3 := b3F r f c; let b5 := b5F r f c
  let s02 := kCeilN b0 b2 4
  let s23 := Nat.sub b2 b3
  let s35 := kCeilN b3 b5 4
  Nat.add (Nat.add (Nat.add
    (poly6 (Nat.sub b0 30000) 3 s02)
    (poly6 (Nat.sub (Nat.add b2 (Nat.mul 7 s02)) 30000) 7 (Nat.sub s23 s02)))
    (poly6 (Nat.sub (Nat.add b3 (Nat.mul 8 s23)) 30000) 8 (Nat.sub s35 s23)))
    (poly6 (Nat.sub (Nat.add b5 (Nat.mul 12 s35)) 30000) 12 (Nat.sub n s35))

def evalR5 (r f c : ℕ) : ℕ :=
  let n := Nat.div (Nat.sub (Nat.sub 4670 r) (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))) 3
  let b3 := b3F r f c; let b5 := b5F r f c
  let s35 := kCeilN b3 b5 4
  Nat.add (poly6 (Nat.sub b3 30000) 8 s35) (poly6 (Nat.sub (Nat.add b5 (Nat.mul 12 s35)) 30000) 12 (Nat.sub n s35))

def evalR6 (r f c : ℕ) : ℕ :=
  let n := Nat.div (Nat.sub (Nat.sub 4670 r) (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))) 3
  let b0 := b0LoF r f c; let b1 := b1F r f c; let b2 := b2F r f c
  let b4 := b4F r f c; let b5 := b5F r f c
  let s01 := kCeilN b0 b1 3
  let s12 := Nat.sub b1 b2
  let s24 := kCeilN b2 b4 2
  let s45 := kCeilN b4 b5 3
  Nat.add (Nat.add (Nat.add (Nat.add
    (poly6 (Nat.sub b0 30000) 3 s01)
    (poly6 (Nat.sub (Nat.add b1 (Nat.mul 6 s01)) 30000) 6 (Nat.sub s12 s01)))
    (poly6 (Nat.sub (Nat.add b2 (Nat.mul 7 s12)) 30000) 7 (Nat.sub s24 s12)))
    (poly6 (Nat.sub (Nat.add b4 (Nat.mul 9 s24)) 30000) 9 (Nat.sub s45 s24)))
    (poly6 (Nat.sub (Nat.add b5 (Nat.mul 12 s45)) 30000) 12 (Nat.sub n s45))

def evalR7 (r f c : ℕ) : ℕ :=
  let n := Nat.div (Nat.sub (Nat.sub 4670 r) (Nat.add (Nat.mul 2 c) (Nat.mul 3 f))) 3
  let b0 := b0HiF r f c; let b2 := b2F r f c; let b4 := b4F r f c; let b5 := b5F r f c
  let s02 := kCeilN b0 b2 4
  let s24 := kCeilN b2 b4 2
  let s45 := kCeilN b4 b5 3
  Nat.add (Nat.add (Nat.add
    (poly6 (Nat.sub b0 30000) 3 s02)
    (poly6 (Nat.sub (Nat.add b2 (Nat.mul 7 s02)) 30000) 7 (Nat.sub s24 s02)))
    (poly6 (Nat.sub (Nat.add b4 (Nat.mul 9 s24)) 30000) 9 (Nat.sub s45 s24)))
    (poly6 (Nat.sub (Nat.add b5 (Nat.mul 12 s45)) 30000) 12 (Nat.sub n s45))

/-- Helper: `poly6` on an unclipped interval `Ico lo hi` equals `∑ x ∈ Ico lo hi, twiceTri (b + d * x - 30000)`. -/
private theorem poly6_eq_Ico_30000 {b d lo hi : ℕ} (hle : lo ≤ hi) (hge : 30000 ≤ b + d * lo) :
    (poly6 (b + d * lo - 30000) d (hi - lo) : ℤ) =
      ∑ x ∈ Ico lo hi, twiceTri ((b : ℤ) + (d : ℤ) * x - 30000) := by
  rw [poly6_eq, sum_Ico_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  exact congrArg twiceTri (by rw [Nat.cast_sub hge]; push_cast; ring)

private theorem poly6_eq_Ico0_30000 {b d hi : ℕ} (hge : 30000 ≤ b) :
    (poly6 (b - 30000) d hi : ℤ) =
      ∑ x ∈ Ico 0 hi, twiceTri ((b : ℤ) + (d : ℤ) * x - 30000) := by
  have h := poly6_eq_Ico_30000 (b := b) (d := d) (lo := 0) (hi := hi) (Nat.zero_le hi) (by omega)
  simpa only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero] using h

/-- Helper: `poly6` on a clipped initial interval `Ico 0 hi` with `st = kCeilN 30000 b d ≤ hi`. -/
private theorem poly6_eq_Ico_clip30000 {b d hi : ℕ} (hd : 0 < d) (hst : kCeilN 30000 b d ≤ hi) :
    (poly6 (b + d * kCeilN 30000 b d - 30000) d (hi - kCeilN 30000 b d) : ℤ) =
      ∑ x ∈ Ico 0 hi, twiceTri ((b : ℤ) + (d : ℤ) * x - 30000) := by
  have hclip := clipN_eq 30000 0 hi b d hd
  unfold clipN at hclip
  dsimp only at hclip
  rw [kMaxN_eq, max_eq_right (Nat.zero_le _)] at hclip
  by_cases heq : hi ≤ kCeilN 30000 b d
  · have hsame : hi = kCeilN 30000 b d := by omega
    rw [hsame, Nat.ble_eq_true_of_le le_rfl, Bool.cond_true] at hclip
    rw [hsame, Nat.sub_self]; simpa [poly6] using hclip
  · have hb : Nat.ble hi (kCeilN 30000 b d) = false :=
      Bool.eq_false_iff.mpr fun e => heq (Nat.le_of_ble_eq_true e)
    rw [hb, Bool.cond_false] at hclip
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq] at hclip
    exact hclip

-- Clean exact integer formulas for b0F..b5F on valid `(r, f, c)`!
private theorem b_formulas {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1390) (hc : 2 * c + 3 * f ≤ 4667) :
    (b0F r f c = if c + f ≤ 1390 then b0LoF r f c else b0HiF r f c) ∧
    (b0LoF r f c = 28666 + r + 2 * c + 4 * f) ∧
    (b0HiF r f c = 27276 + r + 3 * c + 5 * f) ∧
    (b1F r f c = 28666 + 2 * r + 3 * c + 4 * f - (4667 - c - 3 * f) / 2) ∧
    (b2F r f c = 28666 + 2 * r + 3 * c + 4 * f - (10724 - r - 4 * c - 7 * f) / 3) ∧
    (b3F r f c = 23999 + 3 * r + 5 * c + 7 * f) ∧
    (b4F r f c = 22609 + 3 * r + 5 * c + 8 * f) ∧
    (b5F r f c = 19332 + 4 * r + 7 * c + 10 * f) := by
  refine ⟨?_, rfl, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · unfold b0F b0LoF b0HiF; dsimp only; rw [kMinN_eq]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; split_ifs <;> omega
  · unfold b1F; dsimp only; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega
  · unfold b2F; dsimp only; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega

private theorem evalPosGen_eq_R1 {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1390)
    (hcf : c + f ≤ 892) (hclip : c < cClipF r f) :
    evalPosGen r f c = evalR1 r f c := by
  have hc : 2 * c + 3 * f ≤ 4667 := by omega
  obtain ⟨hb0, hb0L, _, hb1, hb2, hb3, hb4, hb5⟩ := b_formulas hr hf hc
  have hb0_eq : b0F r f c = b0LoF r f c := by rw [hb0, if_pos (by omega)]
  set n := (4670 - r - (2 * c + 3 * f)) / 3
  set b0 := b0LoF r f c; set b1 := b1F r f c; set b2 := b2F r f c
  set b3 := b3F r f c; set b4 := b4F r f c; set b5 := b5F r f c
  have hb1_lin : 52665 + 4 * r + 7 * c + 11 * f ≤ 2 * b1 ∧ 2 * b1 ≤ 52666 + 4 * r + 7 * c + 11 * f := by omega
  have hb2_lin : 75274 + 7 * r + 13 * c + 19 * f ≤ 3 * b2 ∧ 3 * b2 ≤ 75276 + 7 * r + 13 * c + 19 * f := by omega
  clear hb1 hb2
  have hst0_eq : kCeilN 30000 b0 3 = (30000 - b0 + 2) / 3 :=
    kCeilN_eq_div (by decide) (by unfold cClipF at hclip; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq] at hclip; omega)
  have hs01_eq : kCeilN b0 b1 3 = (b0 - b1 + 2) / 3 := kCeilN_eq_div (by decide) (by omega)
  have hs13_eq : kCeilN b1 b3 2 = (b1 - b3 + 1) / 2 := kCeilN_eq_div (by decide) (by omega)
  have hs35_eq : kCeilN b3 b5 4 = (b3 - b5 + 3) / 4 := kCeilN_eq_div (by decide) (by omega)
  set s01 := kCeilN b0 b1 3; set s13 := kCeilN b1 b3 2; set s35 := kCeilN b3 b5 4
  have hst0_lin : 30000 - b0 ≤ 3 * kCeilN 30000 b0 3 ∧ 3 * kCeilN 30000 b0 3 ≤ 30000 - b0 + 2 := by omega
  have hs01_lin : b0 - b1 ≤ 3 * s01 ∧ 3 * s01 ≤ b0 - b1 + 2 := by omega
  have hs13_lin : b1 - b3 ≤ 2 * s13 ∧ 2 * s13 ≤ b1 - b3 + 1 := by omega
  have hs35_lin : b3 - b5 ≤ 4 * s35 ∧ 4 * s35 ≤ b3 - b5 + 3 := by omega
  clear hst0_eq hs01_eq hs13_eq hs35_eq
  have hord : kCeilN 30000 b0 3 ≤ s01 ∧ s01 ≤ s13 ∧ s13 ≤ s35 ∧ s35 ≤ n := by
    unfold cClipF at hclip; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq] at hclip; dsimp [n]; omega
  refine (Nat.cast_inj (R := ℤ)).mp ?_
  rw [evalPosGen_eq]
  unfold evalR1; dsimp only
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, Nat.cast_add]
  rw [poly6_eq_Ico_clip30000 (by decide) hord.1,
      poly6_eq_Ico_30000 hord.2.1 (by omega),
      poly6_eq_Ico_30000 hord.2.2.1 (by omega),
      poly6_eq_Ico_30000 hord.2.2.2 (by omega)]
  rw [range_eq_Ico,
      ← sum_Ico_consecutive _ (Nat.zero_le s35) hord.2.2.2,
      ← sum_Ico_consecutive _ (Nat.zero_le s13) hord.2.2.1,
      ← sum_Ico_consecutive _ (Nat.zero_le s01) hord.2.1]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · refine sum_congr rfl fun x hx => ?_
    have hlt := (mem_Ico.mp hx).2; unfold max6At; rw [hb0_eq]; congr 1
    exact max6_eq_0 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine sum_congr rfl fun x hx => ?_
    obtain ⟨h1, h2⟩ := mem_Ico.mp hx; unfold max6At; rw [hb0_eq]; congr 1
    exact max6_eq_1 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine sum_congr rfl fun x hx => ?_
    obtain ⟨h1, h2⟩ := mem_Ico.mp hx; unfold max6At; rw [hb0_eq]; congr 1
    exact max6_eq_3 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine sum_congr rfl fun x hx => ?_
    obtain ⟨h1, h2⟩ := mem_Ico.mp hx; unfold max6At; rw [hb0_eq]; congr 1
    exact max6_eq_5 (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem evalPosGen_eq_R2 {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1390)
    (hcf : c + f ≤ 892) (hclip : 1334 ≤ 2 * c + 4 * f + r) :
    evalPosGen r f c = evalR2 r f c := by
  have hc : 2 * c + 3 * f ≤ 4667 := by omega
  obtain ⟨hb0, hb0L, _, hb1, hb2, hb3, hb4, hb5⟩ := b_formulas hr hf hc
  have hb0_eq : b0F r f c = b0LoF r f c := by rw [hb0, if_pos (by omega)]
  set n := (4670 - r - (2 * c + 3 * f)) / 3
  set b0 := b0LoF r f c; set b1 := b1F r f c; set b2 := b2F r f c
  set b3 := b3F r f c; set b4 := b4F r f c; set b5 := b5F r f c
  have hb1_lin : 52665 + 4 * r + 7 * c + 11 * f ≤ 2 * b1 ∧ 2 * b1 ≤ 52666 + 4 * r + 7 * c + 11 * f := by omega
  have hb2_lin : 75274 + 7 * r + 13 * c + 19 * f ≤ 3 * b2 ∧ 3 * b2 ≤ 75276 + 7 * r + 13 * c + 19 * f := by omega
  clear hb1 hb2
  have hs01_eq : kCeilN b0 b1 3 = (b0 - b1 + 2) / 3 := kCeilN_eq_div (by decide) (by omega)
  have hs13_eq : kCeilN b1 b3 2 = (b1 - b3 + 1) / 2 := kCeilN_eq_div (by decide) (by omega)
  have hs35_eq : kCeilN b3 b5 4 = (b3 - b5 + 3) / 4 := kCeilN_eq_div (by decide) (by omega)
  set s01 := kCeilN b0 b1 3; set s13 := kCeilN b1 b3 2; set s35 := kCeilN b3 b5 4
  have hs01_lin : b0 - b1 ≤ 3 * s01 ∧ 3 * s01 ≤ b0 - b1 + 2 := by omega
  have hs13_lin : b1 - b3 ≤ 2 * s13 ∧ 2 * s13 ≤ b1 - b3 + 1 := by omega
  have hs35_lin : b3 - b5 ≤ 4 * s35 ∧ 4 * s35 ≤ b3 - b5 + 3 := by omega
  clear hs01_eq hs13_eq hs35_eq
  have hord : s01 ≤ s13 ∧ s13 ≤ s35 ∧ s35 ≤ n := by dsimp [n]; omega
  refine (Nat.cast_inj (R := ℤ)).mp ?_
  rw [evalPosGen_eq]; unfold evalR2; dsimp only; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, Nat.cast_add]
  rw [poly6_eq_Ico0_30000 (by omega),
      poly6_eq_Ico_30000 hord.1 (by omega),
      poly6_eq_Ico_30000 hord.2.1 (by omega),
      poly6_eq_Ico_30000 hord.2.2 (by omega)]
  rw [range_eq_Ico,
      ← sum_Ico_consecutive _ (Nat.zero_le s35) hord.2.2,
      ← sum_Ico_consecutive _ (Nat.zero_le s13) hord.2.1,
      ← sum_Ico_consecutive _ (Nat.zero_le s01) hord.1]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · refine sum_congr rfl fun x hx => ?_; have hlt : x < s01 := (mem_Ico.mp hx).2; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_0 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine sum_congr rfl fun x hx => ?_; obtain ⟨h1, h2⟩ := mem_Ico.mp hx; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_1 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine sum_congr rfl fun x hx => ?_; obtain ⟨h1, h2⟩ := mem_Ico.mp hx; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_3 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine sum_congr rfl fun x hx => ?_; obtain ⟨h1, h2⟩ := mem_Ico.mp hx; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_5 (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem evalPosGen_eq_R3 {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1390)
    (hlo : 898 ≤ c + f) (hhi : c + f ≤ 1388) (hno4 : f ≤ 2 * c + 893) :
    evalPosGen r f c = evalR3 r f c := by
  have hc : 2 * c + 3 * f ≤ 4667 := by omega
  obtain ⟨hb0, hb0L, _, hb1, hb2, hb3, hb4, hb5⟩ := b_formulas hr hf hc
  have hb0_eq : b0F r f c = b0LoF r f c := by rw [hb0, if_pos (by omega)]
  set n := (4670 - r - (2 * c + 3 * f)) / 3
  set b0 := b0LoF r f c; set b1 := b1F r f c; set b2 := b2F r f c
  set b3 := b3F r f c; set b4 := b4F r f c; set b5 := b5F r f c
  have hb1_lin : 52665 + 4 * r + 7 * c + 11 * f ≤ 2 * b1 ∧ 2 * b1 ≤ 52666 + 4 * r + 7 * c + 11 * f := by omega
  have hb2_lin : 75274 + 7 * r + 13 * c + 19 * f ≤ 3 * b2 ∧ 3 * b2 ≤ 75276 + 7 * r + 13 * c + 19 * f := by omega
  clear hb1 hb2
  have hs01_eq : kCeilN b0 b1 3 = (b0 - b1 + 2) / 3 := kCeilN_eq_div (by decide) (by omega)
  have hs35_eq : kCeilN b3 b5 4 = (b3 - b5 + 3) / 4 := kCeilN_eq_div (by decide) (by omega)
  set s01 := kCeilN b0 b1 3; set s12 := b1 - b2; set s23 := b2 - b3; set s35 := kCeilN b3 b5 4
  have hs01_lin : b0 - b1 ≤ 3 * s01 ∧ 3 * s01 ≤ b0 - b1 + 2 := by omega
  have hs35_lin : b3 - b5 ≤ 4 * s35 ∧ 4 * s35 ≤ b3 - b5 + 3 := by omega
  clear hs01_eq hs35_eq
  have hord : s01 ≤ s12 ∧ s12 ≤ s23 ∧ s23 ≤ s35 ∧ s35 ≤ n := by dsimp [n]; omega
  refine (Nat.cast_inj (R := ℤ)).mp ?_
  rw [evalPosGen_eq]; unfold evalR3; dsimp only; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, Nat.cast_add]
  rw [poly6_eq_Ico0_30000 (by omega),
      poly6_eq_Ico_30000 hord.1 (by omega),
      poly6_eq_Ico_30000 hord.2.1 (by omega),
      poly6_eq_Ico_30000 hord.2.2.1 (by omega),
      poly6_eq_Ico_30000 hord.2.2.2 (by omega)]
  rw [range_eq_Ico,
      ← sum_Ico_consecutive _ (Nat.zero_le s35) hord.2.2.2,
      ← sum_Ico_consecutive _ (Nat.zero_le s23) hord.2.2.1,
      ← sum_Ico_consecutive _ (Nat.zero_le s12) hord.2.1,
      ← sum_Ico_consecutive _ (Nat.zero_le s01) hord.1]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
  · refine sum_congr rfl fun x hx => ?_; have hlt : x < s01 := (mem_Ico.mp hx).2; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_0 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine sum_congr rfl fun x hx => ?_; obtain ⟨h1, h2⟩ := mem_Ico.mp hx; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_1 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine sum_congr rfl fun x hx => ?_; obtain ⟨h1, h2⟩ := mem_Ico.mp hx; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_2 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine sum_congr rfl fun x hx => ?_; obtain ⟨h1, h2⟩ := mem_Ico.mp hx; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_3 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine sum_congr rfl fun x hx => ?_; obtain ⟨h1, h2⟩ := mem_Ico.mp hx; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_5 (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem evalPosGen_eq_R4 {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1390)
    (hlo : 1396 ≤ c + f) (hhi : c + f ≤ 1632) (hno4 : f ≤ 2 * c + 893) :
    evalPosGen r f c = evalR4 r f c := by
  have hc : 2 * c + 3 * f ≤ 4667 := by omega
  obtain ⟨hb0, _, hb0H, hb1, hb2, hb3, hb4, hb5⟩ := b_formulas hr hf hc
  have hb0_eq : b0F r f c = b0HiF r f c := by rw [hb0, if_neg (by omega)]
  set n := (4670 - r - (2 * c + 3 * f)) / 3
  set b0 := b0HiF r f c; set b1 := b1F r f c; set b2 := b2F r f c
  set b3 := b3F r f c; set b4 := b4F r f c; set b5 := b5F r f c
  have hb1_lin : 52665 + 4 * r + 7 * c + 11 * f ≤ 2 * b1 ∧ 2 * b1 ≤ 52666 + 4 * r + 7 * c + 11 * f := by omega
  have hb2_lin : 75274 + 7 * r + 13 * c + 19 * f ≤ 3 * b2 ∧ 3 * b2 ≤ 75276 + 7 * r + 13 * c + 19 * f := by omega
  clear hb1 hb2
  have hs02_eq : kCeilN b0 b2 4 = (b0 - b2 + 3) / 4 := kCeilN_eq_div (by decide) (by omega)
  have hs35_eq : kCeilN b3 b5 4 = (b3 - b5 + 3) / 4 := kCeilN_eq_div (by decide) (by omega)
  set s02 := kCeilN b0 b2 4; set s23 := b2 - b3; set s35 := kCeilN b3 b5 4
  have hs02_lin : b0 - b2 ≤ 4 * s02 ∧ 4 * s02 ≤ b0 - b2 + 3 := by omega
  have hs35_lin : b3 - b5 ≤ 4 * s35 ∧ 4 * s35 ≤ b3 - b5 + 3 := by omega
  clear hs02_eq hs35_eq
  have hord : s02 ≤ s23 ∧ s23 ≤ s35 ∧ s35 ≤ n := by dsimp [n]; omega
  refine (Nat.cast_inj (R := ℤ)).mp ?_
  rw [evalPosGen_eq]; unfold evalR4; dsimp only; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, Nat.cast_add]
  rw [poly6_eq_Ico0_30000 (by omega),
      poly6_eq_Ico_30000 hord.1 (by omega),
      poly6_eq_Ico_30000 hord.2.1 (by omega),
      poly6_eq_Ico_30000 hord.2.2 (by omega)]
  rw [range_eq_Ico,
      ← sum_Ico_consecutive _ (Nat.zero_le s35) hord.2.2,
      ← sum_Ico_consecutive _ (Nat.zero_le s23) hord.2.1,
      ← sum_Ico_consecutive _ (Nat.zero_le s02) hord.1]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · refine sum_congr rfl fun x hx => ?_; have hlt : x < s02 := (mem_Ico.mp hx).2; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_0 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine sum_congr rfl fun x hx => ?_; obtain ⟨h1, h2⟩ := mem_Ico.mp hx; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_2 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine sum_congr rfl fun x hx => ?_; obtain ⟨h1, h2⟩ := mem_Ico.mp hx; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_3 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine sum_congr rfl fun x hx => ?_; obtain ⟨h1, h2⟩ := mem_Ico.mp hx; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_5 (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem evalPosGen_eq_R5 {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1381)
    (hlo : 1640 ≤ c + f) (hhi : c < cEndF f) :
    evalPosGen r f c = evalR5 r f c := by
  have hc : 2 * c + 3 * f ≤ 4667 := by unfold cEndF cmaxF at hhi; simp only [Nat.sub_eq, Nat.mul_eq, nat_div_eq] at hhi; omega
  unfold cEndF cmaxF at hhi; simp only [Nat.sub_eq, Nat.mul_eq, nat_div_eq] at hhi
  obtain ⟨hb0, _, hb0H, hb1, hb2, hb3, hb4, hb5⟩ := b_formulas hr (by omega) hc
  have hb0_eq : b0F r f c = b0HiF r f c := by rw [hb0, if_neg (by omega)]
  set n := (4670 - r - (2 * c + 3 * f)) / 3
  set b1 := b1F r f c; set b2 := b2F r f c; set b3 := b3F r f c; set b5 := b5F r f c
  have hb1_lin : 52665 + 4 * r + 7 * c + 11 * f ≤ 2 * b1 ∧ 2 * b1 ≤ 52666 + 4 * r + 7 * c + 11 * f := by omega
  have hb2_ub : 3 * b2 ≤ 75276 + 7 * r + 13 * c + 19 * f := by omega
  clear hb1 hb2
  have hs35_eq : kCeilN b3 b5 4 = (b3 - b5 + 3) / 4 := kCeilN_eq_div (by decide) (by omega)
  set s35 := kCeilN b3 b5 4
  have hs35_lin : b3 - b5 ≤ 4 * s35 ∧ 4 * s35 ≤ b3 - b5 + 3 := by omega
  clear hs35_eq
  have hord : s35 ≤ n := by dsimp [n]; omega
  refine (Nat.cast_inj (R := ℤ)).mp ?_
  rw [evalPosGen_eq]; unfold evalR5; dsimp only; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, Nat.cast_add]
  rw [poly6_eq_Ico0_30000 (by omega), poly6_eq_Ico_30000 hord (by omega)]
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le s35) hord]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun x hx => ?_; have hlt : x < s35 := (mem_Ico.mp hx).2; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_3 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine sum_congr rfl fun x hx => ?_; obtain ⟨h1, h2⟩ := mem_Ico.mp hx; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_5 (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem evalPosGen_eq_R6 {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1390)
    (hlo : 898 ≤ f) (hhi : c + f ≤ 1388) (hhas4 : 2 * c + r + 895 < f) :
    evalPosGen r f c = evalR6 r f c := by
  have hc : 2 * c + 3 * f ≤ 4667 := by omega
  obtain ⟨hb0, hb0L, _, hb1, hb2, hb3, hb4, hb5⟩ := b_formulas hr hf hc
  have hb0_eq : b0F r f c = b0LoF r f c := by rw [hb0, if_pos (by omega)]
  set n := (4670 - r - (2 * c + 3 * f)) / 3
  set b0 := b0LoF r f c; set b1 := b1F r f c; set b2 := b2F r f c
  set b4 := b4F r f c; set b5 := b5F r f c
  have hb1_lin : 52665 + 4 * r + 7 * c + 11 * f ≤ 2 * b1 ∧ 2 * b1 ≤ 52666 + 4 * r + 7 * c + 11 * f := by omega
  have hb2_lin : 75274 + 7 * r + 13 * c + 19 * f ≤ 3 * b2 ∧ 3 * b2 ≤ 75276 + 7 * r + 13 * c + 19 * f := by omega
  clear hb1 hb2
  have hs01_eq : kCeilN b0 b1 3 = (b0 - b1 + 2) / 3 := kCeilN_eq_div (by decide) (by omega)
  have hs24_eq : kCeilN b2 b4 2 = (b2 - b4 + 1) / 2 := kCeilN_eq_div (by decide) (by omega)
  have hs45_eq : kCeilN b4 b5 3 = (b4 - b5 + 2) / 3 := kCeilN_eq_div (by decide) (by omega)
  set s01 := kCeilN b0 b1 3; set s12 := b1 - b2; set s24 := kCeilN b2 b4 2; set s45 := kCeilN b4 b5 3
  have hs01_lin : b0 - b1 ≤ 3 * s01 ∧ 3 * s01 ≤ b0 - b1 + 2 := by omega
  have hs24_lin : b2 - b4 ≤ 2 * s24 ∧ 2 * s24 ≤ b2 - b4 + 1 := by omega
  have hs45_lin : b4 - b5 ≤ 3 * s45 ∧ 3 * s45 ≤ b4 - b5 + 2 := by omega
  clear hs01_eq hs24_eq hs45_eq
  have hord : s01 ≤ s12 ∧ s12 ≤ s24 ∧ s24 ≤ s45 ∧ s45 ≤ n := by dsimp [n]; omega
  refine (Nat.cast_inj (R := ℤ)).mp ?_
  rw [evalPosGen_eq]; unfold evalR6; dsimp only; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, Nat.cast_add]
  rw [poly6_eq_Ico0_30000 (by omega),
      poly6_eq_Ico_30000 hord.1 (by omega),
      poly6_eq_Ico_30000 hord.2.1 (by omega),
      poly6_eq_Ico_30000 hord.2.2.1 (by omega),
      poly6_eq_Ico_30000 hord.2.2.2 (by omega)]
  rw [range_eq_Ico,
      ← sum_Ico_consecutive _ (Nat.zero_le s45) hord.2.2.2,
      ← sum_Ico_consecutive _ (Nat.zero_le s24) hord.2.2.1,
      ← sum_Ico_consecutive _ (Nat.zero_le s12) hord.2.1,
      ← sum_Ico_consecutive _ (Nat.zero_le s01) hord.1]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
  · refine sum_congr rfl fun x hx => ?_; have hlt : x < s01 := (mem_Ico.mp hx).2; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_0 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine sum_congr rfl fun x hx => ?_; obtain ⟨h1, h2⟩ := mem_Ico.mp hx; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_1 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine sum_congr rfl fun x hx => ?_; obtain ⟨h1, h2⟩ := mem_Ico.mp hx; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_2 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine sum_congr rfl fun x hx => ?_; obtain ⟨h1, h2⟩ := mem_Ico.mp hx; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_4 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine sum_congr rfl fun x hx => ?_; obtain ⟨h1, h2⟩ := mem_Ico.mp hx; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_5 (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem evalPosGen_eq_R7 {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1381)
    (hlo : 1396 ≤ c + f) (hhas4 : 2 * c + r + 895 < f) :
    evalPosGen r f c = evalR7 r f c := by
  have hc : 2 * c + 3 * f ≤ 4667 := by omega
  obtain ⟨hb0, _, hb0H, hb1, hb2, hb3, hb4, hb5⟩ := b_formulas hr (by omega) hc
  have hb0_eq : b0F r f c = b0HiF r f c := by rw [hb0, if_neg (by omega)]
  set n := (4670 - r - (2 * c + 3 * f)) / 3
  set b0 := b0HiF r f c; set b1 := b1F r f c; set b2 := b2F r f c; set b4 := b4F r f c; set b5 := b5F r f c
  have hb1_lin : 52665 + 4 * r + 7 * c + 11 * f ≤ 2 * b1 ∧ 2 * b1 ≤ 52666 + 4 * r + 7 * c + 11 * f := by omega
  have hb2_lin : 75274 + 7 * r + 13 * c + 19 * f ≤ 3 * b2 ∧ 3 * b2 ≤ 75276 + 7 * r + 13 * c + 19 * f := by omega
  clear hb1 hb2
  have hs02_eq : kCeilN b0 b2 4 = (b0 - b2 + 3) / 4 := kCeilN_eq_div (by decide) (by omega)
  have hs24_eq : kCeilN b2 b4 2 = (b2 - b4 + 1) / 2 := kCeilN_eq_div (by decide) (by omega)
  have hs45_eq : kCeilN b4 b5 3 = (b4 - b5 + 2) / 3 := kCeilN_eq_div (by decide) (by omega)
  set s02 := kCeilN b0 b2 4; set s24 := kCeilN b2 b4 2; set s45 := kCeilN b4 b5 3
  have hs02_lin : b0 - b2 ≤ 4 * s02 ∧ 4 * s02 ≤ b0 - b2 + 3 := by omega
  have hs24_lin : b2 - b4 ≤ 2 * s24 ∧ 2 * s24 ≤ b2 - b4 + 1 := by omega
  have hs45_lin : b4 - b5 ≤ 3 * s45 ∧ 3 * s45 ≤ b4 - b5 + 2 := by omega
  clear hs02_eq hs24_eq hs45_eq
  have hord : s02 ≤ s24 ∧ s24 ≤ s45 ∧ s45 ≤ n := by dsimp [n]; omega
  refine (Nat.cast_inj (R := ℤ)).mp ?_
  rw [evalPosGen_eq]; unfold evalR7; dsimp only; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, Nat.cast_add]
  rw [poly6_eq_Ico0_30000 (by omega),
      poly6_eq_Ico_30000 hord.1 (by omega),
      poly6_eq_Ico_30000 hord.2.1 (by omega),
      poly6_eq_Ico_30000 hord.2.2 (by omega)]
  rw [range_eq_Ico,
      ← sum_Ico_consecutive _ (Nat.zero_le s45) hord.2.2,
      ← sum_Ico_consecutive _ (Nat.zero_le s24) hord.2.1,
      ← sum_Ico_consecutive _ (Nat.zero_le s02) hord.1]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · refine sum_congr rfl fun x hx => ?_; have hlt : x < s02 := (mem_Ico.mp hx).2; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_0 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine sum_congr rfl fun x hx => ?_; obtain ⟨h1, h2⟩ := mem_Ico.mp hx; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_2 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine sum_congr rfl fun x hx => ?_; obtain ⟨h1, h2⟩ := mem_Ico.mp hx; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_4 (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine sum_congr rfl fun x hx => ?_; obtain ⟨h1, h2⟩ := mem_Ico.mp hx; unfold max6At; rw [hb0_eq]; congr 1; exact max6_eq_5 (by omega) (by omega) (by omega) (by omega) (by omega)

-- Universal `IsBiAffOn` helper for linear/div/kCeil terms on a `(fstep, cstep, slo)` trapezoid!
-- For `fAt j = fb + fstep * j`, `cAt j k = cb + slo * j + cstep * k`:
-- If `fstep ∈ {6, 12}` and `cstep ∈ {3, 6, 12}` and `slo ∈ {0, -6, -12, -24, 6}`:
-- ALL divisions (`n / 3`, `b1 / 2`, `b2 / 3`, `st0 / 3`, `s01 / 3`, `s13 / 2`, `s35 / 4`, `s02 / 4`, `s24 / 2`, `s45 / 3`)
-- have exact integer shifts! Let's prove one clean `IsBiAffOn` lemma per regime R1..R7!

private theorem b1_eq {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1390) (hc : 2 * c + 3 * f ≤ 4667) :
    b1F r f c = 28666 + 2 * r + 3 * c + 4 * f - (4667 - c - 3 * f) / 2 :=
  (b_formulas (f := f) (c := c) hr hf hc).2.2.2.1

private theorem b2_eq {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1390) (hc : 2 * c + 3 * f ≤ 4667) :
    b2F r f c = 28666 + 2 * r + 3 * c + 4 * f - (10724 - r - 4 * c - 7 * f) / 3 :=
  (b_formulas (f := f) (c := c) hr hf hc).2.2.2.2.1

private theorem b1_lin {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1390) (hc : 2 * c + 3 * f ≤ 4667) :
    52665 + 4 * r + 7 * c + 11 * f ≤ 2 * b1F r f c ∧ 2 * b1F r f c ≤ 52666 + 4 * r + 7 * c + 11 * f := by
  rw [b1_eq hr hf hc]; omega

private theorem b2_lin {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1390) (hc : 2 * c + 3 * f ≤ 4667)
    (hc2 : 4 * c + 7 * f + r ≤ 10724) :
    75274 + 7 * r + 13 * c + 19 * f ≤ 3 * b2F r f c ∧ 3 * b2F r f c ≤ 75276 + 7 * r + 13 * c + 19 * f := by
  rw [b2_eq hr hf hc]; omega

private theorem kCeilN_lin {a b d : ℕ} (hd : 0 < d) (h : b ≤ a) :
    a - b ≤ d * kCeilN a b d ∧ d * kCeilN a b d ≤ a - b + (d - 1) := by
  rw [kCeilN_eq_div hd h]
  have hm := Nat.div_add_mod (a - b + (d - 1)) d
  have hlt := Nat.mod_lt (a - b + (d - 1)) hd
  omega

private theorem b1_le_b0Lo {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1390) (hcf : c + f ≤ 1388) :
    b1F r f c ≤ b0LoF r f c := by
  have h1 := b1_lin (f := f) (c := c) hr hf (by omega)
  unfold b0LoF; simp only [Nat.add_eq, Nat.mul_eq]; omega

private theorem b3_le_b1 {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1390) (hcf : c + f ≤ 1388) :
    b3F r f c ≤ b1F r f c := by
  have h1 := b1_lin (f := f) (c := c) hr hf (by omega)
  unfold b3F; simp only [Nat.add_eq, Nat.mul_eq]; omega

private theorem b5_le_b3 {r f c : ℕ} (_hr : r < 3) (_hf : f ≤ 1390) (hc : 2 * c + 3 * f + r ≤ 4667) :
    b5F r f c ≤ b3F r f c := by
  unfold b3F b5F; simp only [Nat.add_eq, Nat.mul_eq]; omega

private theorem b2_le_b0Hi {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1390) (hcf : c + f ≤ 1636) :
    b2F r f c ≤ b0HiF r f c := by
  have h2 := b2_lin (f := f) (c := c) hr hf (by omega) (by omega)
  unfold b0HiF; simp only [Nat.add_eq, Nat.mul_eq]; omega

private theorem b4_le_b2 {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1390) (hcf : c + f ≤ 1636) :
    b4F r f c ≤ b2F r f c := by
  have h2 := b2_lin (f := f) (c := c) hr hf (by omega) (by omega)
  unfold b4F; simp only [Nat.add_eq, Nat.mul_eq]; omega

private theorem b5_le_b4 {r f c : ℕ} (hr : r < 3) (_hf : f ≤ 1390) (hcf : c + f ≤ 1636) :
    b5F r f c ≤ b4F r f c := by
  unfold b4F b5F; simp only [Nat.add_eq, Nat.mul_eq]; omega

private theorem b0Lo_eq (r f c : ℕ) : b0LoF r f c = 28666 + r + 2 * c + 4 * f := rfl
private theorem b0Hi_eq (r f c : ℕ) : b0HiF r f c = 27276 + r + 3 * c + 5 * f := rfl
private theorem b3_eq (r f c : ℕ) : b3F r f c = 23999 + 3 * r + 5 * c + 7 * f := rfl
private theorem b4_eq (r f c : ℕ) : b4F r f c = 22609 + 3 * r + 5 * c + 8 * f := rfl
private theorem b5_eq (r f c : ℕ) : b5F r f c = 19332 + 4 * r + 7 * c + 10 * f := rfl

-- Fast pure-linear ordering lemmas (ZERO `b*F`/`kCeilN` definitions inside `omega`!)
private theorem R1_ord {r f c : ℕ} (hr : r < 3) (hclip : 2 * c + 4 * f + r ≤ 1334) :
    let b0 := b0LoF r f c; let b1 := b1F r f c; let b3 := b3F r f c; let b5 := b5F r f c
    let st0 := kCeilN 30000 b0 3; let s01 := kCeilN b0 b1 3
    let s13 := kCeilN b1 b3 2; let s35 := kCeilN b3 b5 4
    let n := (4670 - r - (2 * c + 3 * f)) / 3
    30000 ≤ b0 + 3 * st0 ∧ st0 ≤ s01 ∧ s01 ≤ s13 ∧ s13 ≤ s35 ∧ s35 ≤ n ∧
    30000 ≤ b1 + 6 * s01 ∧ 30000 ≤ b3 + 8 * s13 ∧ 30000 ≤ b5 + 12 * s35 := by
  have hb0 : b0LoF r f c = 28666 + r + 2 * c + 4 * f := rfl
  have hb3 : b3F r f c = 23999 + 3 * r + 5 * c + 7 * f := rfl
  have hb5 : b5F r f c = 19332 + 4 * r + 7 * c + 10 * f := rfl
  have hb1 := b1_lin (r := r) (f := f) (c := c) hr (by omega) (by omega)
  have hst0 := kCeilN_lin (a := 30000) (b := b0LoF r f c) (d := 3) (by decide) (by omega)
  have hs01 := kCeilN_lin (a := b0LoF r f c) (b := b1F r f c) (d := 3) (by decide) (b1_le_b0Lo hr (by omega) (by omega))
  have hs13 := kCeilN_lin (a := b1F r f c) (b := b3F r f c) (d := 2) (by decide) (b3_le_b1 hr (by omega) (by omega))
  have hs35 := kCeilN_lin (a := b3F r f c) (b := b5F r f c) (d := 4) (by decide) (b5_le_b3 hr (by omega) (by omega))
  dsimp only
  generalize b0LoF r f c = v0 at hb0 hst0 hs01 ⊢
  generalize b1F r f c = v1 at hb1 hs01 hs13 ⊢
  generalize b3F r f c = v3 at hb3 hs13 hs35 ⊢
  generalize b5F r f c = v5 at hb5 hs35 ⊢
  generalize kCeilN 30000 v0 3 = vst0 at hst0 ⊢
  generalize kCeilN v0 v1 3 = vs01 at hs01 ⊢
  generalize kCeilN v1 v3 2 = vs13 at hs13 ⊢
  generalize kCeilN v3 v5 4 = vs35 at hs35 ⊢
  omega

private theorem R2_ord {r f c : ℕ} (hr : r < 3) (hcf : c + f ≤ 892) (hclip : 1334 ≤ 2 * c + 4 * f + r) :
    let b0 := b0LoF r f c; let b1 := b1F r f c; let b3 := b3F r f c; let b5 := b5F r f c
    let s01 := kCeilN b0 b1 3; let s13 := kCeilN b1 b3 2; let s35 := kCeilN b3 b5 4
    let n := (4670 - r - (2 * c + 3 * f)) / 3
    30000 ≤ b0 ∧ s01 ≤ s13 ∧ s13 ≤ s35 ∧ s35 ≤ n ∧
    30000 ≤ b1 + 6 * s01 ∧ 30000 ≤ b3 + 8 * s13 ∧ 30000 ≤ b5 + 12 * s35 := by
  have hb0 : b0LoF r f c = 28666 + r + 2 * c + 4 * f := rfl
  have hb3 : b3F r f c = 23999 + 3 * r + 5 * c + 7 * f := rfl
  have hb5 : b5F r f c = 19332 + 4 * r + 7 * c + 10 * f := rfl
  have hb1 := b1_lin (r := r) (f := f) (c := c) hr (by omega) (by omega)
  have hs01 := kCeilN_lin (a := b0LoF r f c) (b := b1F r f c) (d := 3) (by decide) (b1_le_b0Lo hr (by omega) (by omega))
  have hs13 := kCeilN_lin (a := b1F r f c) (b := b3F r f c) (d := 2) (by decide) (b3_le_b1 hr (by omega) (by omega))
  have hs35 := kCeilN_lin (a := b3F r f c) (b := b5F r f c) (d := 4) (by decide) (b5_le_b3 hr (by omega) (by omega))
  dsimp only
  generalize b0LoF r f c = v0 at hb0 hs01 ⊢
  generalize b1F r f c = v1 at hb1 hs01 hs13 ⊢
  generalize b3F r f c = v3 at hb3 hs13 hs35 ⊢
  generalize b5F r f c = v5 at hb5 hs35 ⊢
  generalize kCeilN v0 v1 3 = vs01 at hs01 ⊢
  generalize kCeilN v1 v3 2 = vs13 at hs13 ⊢
  generalize kCeilN v3 v5 4 = vs35 at hs35 ⊢
  omega

private theorem R3_ord {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1390) (hcf1 : 898 ≤ c + f) (hcf2 : c + f ≤ 1388)
    (hno4 : f ≤ 2 * c + 893) :
    let b0 := b0LoF r f c; let b1 := b1F r f c; let b2 := b2F r f c; let b3 := b3F r f c; let b5 := b5F r f c
    let s01 := kCeilN b0 b1 3; let s35 := kCeilN b3 b5 4
    let n := (4670 - r - (2 * c + 3 * f)) / 3
    30000 ≤ b0 ∧ b2 ≤ b1 ∧ b3 ≤ b2 ∧ s01 ≤ b1 - b2 ∧ b1 - b2 ≤ b2 - b3 ∧
    b2 - b3 ≤ s35 ∧ s35 ≤ n ∧ 30000 ≤ b1 + 6 * s01 ∧ 30000 ≤ b2 + 7 * (b1 - b2) ∧
    30000 ≤ b3 + 8 * (b2 - b3) ∧ 30000 ≤ b5 + 12 * s35 := by
  have hb0 : b0LoF r f c = 28666 + r + 2 * c + 4 * f := rfl
  have hb3 : b3F r f c = 23999 + 3 * r + 5 * c + 7 * f := rfl
  have hb5 : b5F r f c = 19332 + 4 * r + 7 * c + 10 * f := rfl
  have hb1 := b1_lin (r := r) (f := f) (c := c) hr hf (by omega)
  have hb2 := b2_lin (r := r) (f := f) (c := c) hr hf (by omega) (by omega)
  have hs01 := kCeilN_lin (a := b0LoF r f c) (b := b1F r f c) (d := 3) (by decide) (b1_le_b0Lo hr hf hcf2)
  have hs35 := kCeilN_lin (a := b3F r f c) (b := b5F r f c) (d := 4) (by decide) (b5_le_b3 hr hf (by omega))
  dsimp only
  generalize b0LoF r f c = v0 at hb0 hs01 ⊢
  generalize b1F r f c = v1 at hb1 hs01 ⊢
  generalize b2F r f c = v2 at hb2 ⊢
  generalize b3F r f c = v3 at hb3 hs35 ⊢
  generalize b5F r f c = v5 at hb5 hs35 ⊢
  generalize kCeilN v0 v1 3 = vs01 at hs01 ⊢
  generalize kCeilN v3 v5 4 = vs35 at hs35 ⊢
  omega

private theorem R4_ord {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1390) (hcf1 : 1396 ≤ c + f) (hcf2 : c + f ≤ 1632)
    (hno4 : f ≤ 2 * c + 893) :
    let b0 := b0HiF r f c; let b2 := b2F r f c; let b3 := b3F r f c; let b5 := b5F r f c
    let s02 := kCeilN b0 b2 4; let s35 := kCeilN b3 b5 4
    let n := (4670 - r - (2 * c + 3 * f)) / 3
    30000 ≤ b0 ∧ b3 ≤ b2 ∧ s02 ≤ b2 - b3 ∧ b2 - b3 ≤ s35 ∧ s35 ≤ n ∧
    30000 ≤ b2 + 7 * s02 ∧ 30000 ≤ b3 + 8 * (b2 - b3) ∧ 30000 ≤ b5 + 12 * s35 := by
  have hb0 : b0HiF r f c = 27276 + r + 3 * c + 5 * f := rfl
  have hb3 : b3F r f c = 23999 + 3 * r + 5 * c + 7 * f := rfl
  have hb5 : b5F r f c = 19332 + 4 * r + 7 * c + 10 * f := rfl
  have hb2 := b2_lin (r := r) (f := f) (c := c) hr hf (by omega) (by omega)
  have hs02 := kCeilN_lin (a := b0HiF r f c) (b := b2F r f c) (d := 4) (by decide) (b2_le_b0Hi hr hf (by omega))
  have hs35 := kCeilN_lin (a := b3F r f c) (b := b5F r f c) (d := 4) (by decide) (b5_le_b3 hr hf (by omega))
  dsimp only
  generalize b0HiF r f c = v0 at hb0 hs02 ⊢
  generalize b2F r f c = v2 at hb2 hs02 ⊢
  generalize b3F r f c = v3 at hb3 hs35 ⊢
  generalize b5F r f c = v5 at hb5 hs35 ⊢
  generalize kCeilN v0 v2 4 = vs02 at hs02 ⊢
  generalize kCeilN v3 v5 4 = vs35 at hs35 ⊢
  omega

private theorem R5_ord {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1390) (hcf : 1640 ≤ c + f) (hc : 2 * c + 3 * f + r ≤ 4667) :
    let b3 := b3F r f c; let b5 := b5F r f c; let s35 := kCeilN b3 b5 4
    let n := (4670 - r - (2 * c + 3 * f)) / 3
    30000 ≤ b3 ∧ s35 ≤ n ∧ 30000 ≤ b5 + 12 * s35 := by
  have hb3 : b3F r f c = 23999 + 3 * r + 5 * c + 7 * f := rfl
  have hb5 : b5F r f c = 19332 + 4 * r + 7 * c + 10 * f := rfl
  have hs35 := kCeilN_lin (a := b3F r f c) (b := b5F r f c) (d := 4) (by decide) (b5_le_b3 hr hf hc)
  dsimp only
  generalize b3F r f c = v3 at hb3 hs35 ⊢
  generalize b5F r f c = v5 at hb5 hs35 ⊢
  generalize kCeilN v3 v5 4 = vs35 at hs35 ⊢
  omega

private theorem R6_ord {r f c : ℕ} (hr : r < 3) (hf0 : 898 ≤ f) (hcf : c + f ≤ 1388) (hhas4 : 2 * c + r + 895 < f) :
    let b0 := b0LoF r f c; let b1 := b1F r f c; let b2 := b2F r f c; let b4 := b4F r f c; let b5 := b5F r f c
    let s01 := kCeilN b0 b1 3; let s24 := kCeilN b2 b4 2; let s45 := kCeilN b4 b5 3
    let n := (4670 - r - (2 * c + 3 * f)) / 3
    30000 ≤ b0 ∧ b2 ≤ b1 ∧ s01 ≤ b1 - b2 ∧ b1 - b2 ≤ s24 ∧ s24 ≤ s45 ∧ s45 ≤ n ∧
    30000 ≤ b1 + 6 * s01 ∧ 30000 ≤ b2 + 7 * (b1 - b2) ∧ 30000 ≤ b4 + 9 * s24 ∧ 30000 ≤ b5 + 12 * s45 := by
  have hb0 : b0LoF r f c = 28666 + r + 2 * c + 4 * f := rfl
  have hb4 : b4F r f c = 22609 + 3 * r + 5 * c + 8 * f := rfl
  have hb5 : b5F r f c = 19332 + 4 * r + 7 * c + 10 * f := rfl
  have hb1 := b1_lin (r := r) (f := f) (c := c) hr (by omega) (by omega)
  have hb2 := b2_lin (r := r) (f := f) (c := c) hr (by omega) (by omega) (by omega)
  have hs01 := kCeilN_lin (a := b0LoF r f c) (b := b1F r f c) (d := 3) (by decide) (b1_le_b0Lo hr (by omega) hcf)
  have hs24 := kCeilN_lin (a := b2F r f c) (b := b4F r f c) (d := 2) (by decide) (b4_le_b2 hr (by omega) (by omega))
  have hs45 := kCeilN_lin (a := b4F r f c) (b := b5F r f c) (d := 3) (by decide) (b5_le_b4 hr (by omega) (by omega))
  dsimp only
  generalize b0LoF r f c = v0 at hb0 hs01 ⊢
  generalize b1F r f c = v1 at hb1 hs01 ⊢
  generalize b2F r f c = v2 at hb2 hs24 ⊢
  generalize b4F r f c = v4 at hb4 hs24 hs45 ⊢
  generalize b5F r f c = v5 at hb5 hs45 ⊢
  generalize kCeilN v0 v1 3 = vs01 at hs01 ⊢
  generalize kCeilN v2 v4 2 = vs24 at hs24 ⊢
  generalize kCeilN v4 v5 3 = vs45 at hs45 ⊢
  omega

private theorem R7_ord {r f c : ℕ} (hr : r < 3) (hf : f ≤ 1381) (hcf1 : 1396 ≤ c + f) (hhas4 : 2 * c + r + 895 < f) :
    let b0 := b0HiF r f c; let b2 := b2F r f c; let b4 := b4F r f c; let b5 := b5F r f c
    let s02 := kCeilN b0 b2 4; let s24 := kCeilN b2 b4 2; let s45 := kCeilN b4 b5 3
    let n := (4670 - r - (2 * c + 3 * f)) / 3
    30000 ≤ b0 ∧ s02 ≤ s24 ∧ s24 ≤ s45 ∧ s45 ≤ n ∧
    30000 ≤ b2 + 7 * s02 ∧ 30000 ≤ b4 + 9 * s24 ∧ 30000 ≤ b5 + 12 * s45 := by
  have hb0 : b0HiF r f c = 27276 + r + 3 * c + 5 * f := rfl
  have hb4 : b4F r f c = 22609 + 3 * r + 5 * c + 8 * f := rfl
  have hb5 : b5F r f c = 19332 + 4 * r + 7 * c + 10 * f := rfl
  have hb2 := b2_lin (r := r) (f := f) (c := c) hr (by omega) (by omega) (by omega)
  have hs02 := kCeilN_lin (a := b0HiF r f c) (b := b2F r f c) (d := 4) (by decide) (b2_le_b0Hi hr (by omega) (by omega))
  have hs24 := kCeilN_lin (a := b2F r f c) (b := b4F r f c) (d := 2) (by decide) (b4_le_b2 hr (by omega) (by omega))
  have hs45 := kCeilN_lin (a := b4F r f c) (b := b5F r f c) (d := 3) (by decide) (b5_le_b4 hr (by omega) (by omega))
  dsimp only
  generalize b0HiF r f c = v0 at hb0 hs02 ⊢
  generalize b2F r f c = v2 at hb2 hs02 hs24 ⊢
  generalize b4F r f c = v4 at hb4 hs24 hs45 ⊢
  generalize b5F r f c = v5 at hb5 hs45 ⊢
  generalize kCeilN v0 v2 4 = vs02 at hs02 ⊢
  generalize kCeilN v2 v4 2 = vs24 at hs24 ⊢
  generalize kCeilN v4 v5 3 = vs45 at hs45 ⊢
  omega

private theorem R1_bicub {r : ℕ} (hr : r < 3) (remf : ℕ) (hfl : 0 + remf < 333)
    (remc : ℕ) (hremc : remc < 12) :
    let nf := (333 - (0 + remf) + 11) / 12
    let fAt := fun j => 0 + remf + j * 12
    IsBiCubOn nf (fun j => (cClipF r (fAt j) - 0 + (11 - remc)) / 12)
      (fun j k => evalR1 r (fAt j) (0 + remc + k * 12)) := by
  intro nf fAt
  have hfc := fc_affine (f0 := 0) (f1 := 333) (fstep := 12) (cstep := 12) (by decide) (by decide)
    (loF := fun _ => 0) (hiF := cClipF r) (slo := 0) (fun _ _ _ => by simp) remf hfl remc hremc
  let fb := remf; let cb := remc
  obtain ⟨b00, hb00⟩ : ∃ x : ℤ, x = (b0LoF r fb cb : ℕ) := ⟨_, rfl⟩
  obtain ⟨b10, hb10⟩ : ∃ x : ℤ, x = ((28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨b30, hb30⟩ : ∃ x : ℤ, x = (b3F r fb cb : ℕ) := ⟨_, rfl⟩
  obtain ⟨b50, hb50⟩ : ∃ x : ℤ, x = (b5F r fb cb : ℕ) := ⟨_, rfl⟩
  obtain ⟨n0, hn0⟩ : ∃ x : ℤ, x = ((4670 - r - (2 * cb + 3 * fb)) / 3 : ℕ) := ⟨_, rfl⟩
  obtain ⟨st00, hst00⟩ : ∃ x : ℤ, x = ((30000 - b0LoF r fb cb + 2) / 3 : ℕ) := ⟨_, rfl⟩
  obtain ⟨s010, hs010⟩ : ∃ x : ℤ, x = ((b0LoF r fb cb - (28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2) + 2) / 3 : ℕ) := ⟨_, rfl⟩
  obtain ⟨s130, hs130⟩ : ∃ x : ℤ, x = (((28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2) - b3F r fb cb + 1) / 2 : ℕ) := ⟨_, rfl⟩
  obtain ⟨s350, hs350⟩ : ∃ x : ℤ, x = ((b3F r fb cb - b5F r fb cb + 3) / 4 : ℕ) := ⟨_, rfl⟩
  have hpts (j : ℕ) (hj : j < nf) (k : ℕ)
      (hk : k < (cClipF r (fAt j) - 0 + (11 - remc)) / 12) :
      let f := fAt j; let c := 0 + remc + k * 12
      (b0LoF r f c : ℤ) = b00 + 48 * j + 24 * k ∧
      (b1F r f c : ℤ) = b10 + 66 * j + 42 * k ∧
      (b3F r f c : ℤ) = b30 + 84 * j + 60 * k ∧
      (b5F r f c : ℤ) = b50 + 120 * j + 84 * k ∧
      (((4670 - r - (2 * c + 3 * f)) / 3 : ℕ) : ℤ) = n0 - 12 * j - 8 * k ∧
      (kCeilN 30000 (b0LoF r f c) 3 : ℤ) = st00 - 16 * j - 8 * k ∧
      (kCeilN (b0LoF r f c) (b1F r f c) 3 : ℤ) = s010 - 6 * j - 6 * k ∧
      (kCeilN (b1F r f c) (b3F r f c) 2 : ℤ) = s130 - 9 * j - 9 * k ∧
      (kCeilN (b3F r f c) (b5F r f c) 4 : ℤ) = s350 - 9 * j - 6 * k ∧
      (30000 ≤ b0LoF r f c + 3 * kCeilN 30000 (b0LoF r f c) 3) ∧
      (kCeilN 30000 (b0LoF r f c) 3 ≤ kCeilN (b0LoF r f c) (b1F r f c) 3) ∧
      (kCeilN (b0LoF r f c) (b1F r f c) 3 ≤ kCeilN (b1F r f c) (b3F r f c) 2) ∧
      (kCeilN (b1F r f c) (b3F r f c) 2 ≤ kCeilN (b3F r f c) (b5F r f c) 4) ∧
      (kCeilN (b3F r f c) (b5F r f c) 4 ≤ (4670 - r - (2 * c + 3 * f)) / 3) ∧
      (30000 ≤ b1F r f c + 6 * kCeilN (b0LoF r f c) (b1F r f c) 3) ∧
      (30000 ≤ b3F r f c + 8 * kCeilN (b1F r f c) (b3F r f c) 2) ∧
      (30000 ≤ b5F r f c + 12 * kCeilN (b3F r f c) (b5F r f c) 4) := by
    obtain ⟨_, hfj, _, hclt, _, _⟩ := hfc j hj k hk
    clear hfc hj hk
    have hclip_lt : 2 * (0 + remc + k * 12) + 4 * fAt j + r ≤ 1334 := by
      unfold cClipF at hclt; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq] at hclt
      clear hb00 hb10 hb30 hb50 hn0 hst00 hs010 hs130 hs350; dsimp only [fAt] at *; omega
    clear hclt
    have hclip_fb : 2 * cb + 4 * fb + r ≤ 1334 := by
      clear hb00 hb10 hb30 hb50 hn0 hst00 hs010 hs130 hs350; dsimp only [fAt, fb, cb] at *; omega
    -- Step A: pure (f, c) arithmetic with ZERO b*F hypotheses in scope!
    have hd1 := div_affine_eq (d := 2) (by decide) (A := 4667 - (0 + remc + k * 12) - 3 * fAt j)
      (B := 4667 - cb - 3 * fb) (s := -(18 * (j : ℤ) + 6 * k))
      (by clear hb00 hb10 hb30 hb50 hn0 hst00 hs010 hs130 hs350; dsimp only [fAt, fb, cb] at *; omega)
    have hle_b1a : (4667 - (0 + remc + k * 12) - 3 * fAt j) / 2 ≤ 28666 + 2 * r + 3 * (0 + remc + k * 12) + 4 * fAt j := by
      clear hb00 hb10 hb30 hb50 hn0 hst00 hs010 hs130 hs350 hd1; dsimp only [fAt] at *; omega
    have hle_b1b : (4667 - cb - 3 * fb) / 2 ≤ 28666 + 2 * r + 3 * cb + 4 * fb := by
      clear hb00 hb10 hb30 hb50 hn0 hst00 hs010 hs130 hs350 hd1; dsimp only [fb, cb] at *; omega
    have hdn := div_affine_eq (d := 3) (by decide) (A := 4670 - r - (2 * (0 + remc + k * 12) + 3 * fAt j))
      (B := 4670 - r - (2 * cb + 3 * fb)) (s := -(12 * (j : ℤ) + 8 * k))
      (by clear hb00 hb10 hb30 hb50 hn0 hst00 hs010 hs130 hs350 hd1; dsimp only [fAt, fb, cb] at *; omega)
    have hf_le : fAt j ≤ 1390 := by clear hb00 hb10 hb30 hb50 hn0 hst00 hs010 hs130 hs350 hd1 hdn; dsimp only [fAt] at *; omega
    have hc_le : 2 * (0 + remc + k * 12) + 3 * fAt j + r ≤ 4667 := by clear hb00 hb10 hb30 hb50 hn0 hst00 hs010 hs130 hs350 hd1 hdn; dsimp only [fAt] at *; omega
    have hcf : 0 + remc + k * 12 + fAt j ≤ 1388 := by clear hb00 hb10 hb30 hb50 hn0 hst00 hs010 hs130 hs350 hd1 hdn; dsimp only [fAt] at *; omega
    have hle_fb0 : b0LoF r fb cb ≤ 30000 := by rw [b0Lo_eq]; clear hb00 hb10 hb30 hb50 hn0 hst00 hs010 hs130 hs350 hd1 hdn; dsimp only [fb, cb] at *; omega
    have hle_fb1 : 28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2 ≤ b0LoF r fb cb := by rw [b0Lo_eq]; clear hb00 hb10 hb30 hb50 hn0 hst00 hs010 hs130 hs350 hd1 hdn; dsimp only [fb, cb] at *; omega
    have hle_fb3 : b3F r fb cb ≤ 28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2 := by rw [b3_eq]; clear hb00 hb10 hb30 hb50 hn0 hst00 hs010 hs130 hs350 hd1 hdn; dsimp only [fb, cb] at *; omega
    have hle_fb5 : b5F r fb cb ≤ b3F r fb cb := by rw [b3_eq, b5_eq]; clear hb00 hb10 hb30 hb50 hn0 hst00 hs010 hs130 hs350 hd1 hdn; dsimp only [fb, cb] at *; omega
    -- Step B: pure algebra (ZERO omega!)
    have hb0_le30 : b0LoF r (fAt j) (0 + remc + k * 12) ≤ 30000 := by rw [b0Lo_eq]; linarith [hclip_lt]
    have hb1_le0 := b1_le_b0Lo hr hf_le hcf
    have hb3_le1 := b3_le_b1 hr hf_le hcf
    have hb5_le3 := b5_le_b3 hr hf_le hc_le
    have e0 : (b0LoF r (fAt j) (0 + remc + k * 12) : ℤ) = b00 + 48 * j + 24 * k := by
      rw [hb00, b0Lo_eq, b0Lo_eq]; dsimp only [fb, cb, fAt]; push_cast; ring
    have e1 : (b1F r (fAt j) (0 + remc + k * 12) : ℤ) = b10 + 66 * j + 42 * k := by
      rw [b1_eq hr hf_le (Nat.le_of_add_right_le hc_le), hb10, Nat.cast_sub hle_b1a, Nat.cast_sub hle_b1b, hd1]
      dsimp only [fAt, fb, cb]; push_cast; ring
    have e3 : (b3F r (fAt j) (0 + remc + k * 12) : ℤ) = b30 + 84 * j + 60 * k := by
      rw [hb30, b3_eq, b3_eq]; dsimp only [fb, cb, fAt]; push_cast; ring
    have e5 : (b5F r (fAt j) (0 + remc + k * 12) : ℤ) = b50 + 120 * j + 84 * k := by
      rw [hb50, b5_eq, b5_eq]; dsimp only [fb, cb, fAt]; push_cast; ring
    have en : (((4670 - r - (2 * (0 + remc + k * 12) + 3 * fAt j)) / 3 : ℕ) : ℤ) = n0 - 12 * j - 8 * k := by
      rw [hdn, hn0]; ring
    have est0 : (kCeilN 30000 (b0LoF r (fAt j) (0 + remc + k * 12)) 3 : ℤ) = st00 - 16 * j - 8 * k := by
      rw [kCeilN_eq_div (by decide) hb0_le30,
          div_affine_eq (d := 3) (by decide) (B := 30000 - b0LoF r fb cb + 2) (s := -(16 * (j : ℤ) + 8 * k))
            (by rw [Nat.cast_add, Nat.cast_sub hb0_le30, Nat.cast_add, Nat.cast_sub hle_fb0, ← hb00, e0]; ring),
          hst00]; ring
    have es01 : (kCeilN (b0LoF r (fAt j) (0 + remc + k * 12)) (b1F r (fAt j) (0 + remc + k * 12)) 3 : ℤ) = s010 - 6 * j - 6 * k := by
      rw [kCeilN_eq_div (by decide) hb1_le0,
          div_affine_eq (d := 3) (by decide) (B := b0LoF r fb cb - (28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2) + 2)
            (s := -(6 * (j : ℤ) + 6 * k))
            (by rw [Nat.cast_add, Nat.cast_sub hb1_le0, Nat.cast_add, Nat.cast_sub hle_fb1, ← hb00, ← hb10, e0, e1]; ring),
          hs010]; ring
    have es13 : (kCeilN (b1F r (fAt j) (0 + remc + k * 12)) (b3F r (fAt j) (0 + remc + k * 12)) 2 : ℤ) = s130 - 9 * j - 9 * k := by
      rw [kCeilN_eq_div (by decide) hb3_le1,
          div_affine_eq (d := 2) (by decide) (B := (28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2) - b3F r fb cb + 1)
            (s := -(9 * (j : ℤ) + 9 * k))
            (by rw [Nat.cast_add, Nat.cast_sub hb3_le1, Nat.cast_add, Nat.cast_sub hle_fb3, ← hb10, ← hb30, e1, e3]; ring),
          hs130]; ring
    have es35 : (kCeilN (b3F r (fAt j) (0 + remc + k * 12)) (b5F r (fAt j) (0 + remc + k * 12)) 4 : ℤ) = s350 - 9 * j - 6 * k := by
      rw [kCeilN_eq_div (by decide) hb5_le3,
          div_affine_eq (d := 4) (by decide) (B := b3F r fb cb - b5F r fb cb + 3) (s := -(9 * (j : ℤ) + 6 * k))
            (by rw [Nat.cast_add, Nat.cast_sub hb5_le3, Nat.cast_add, Nat.cast_sub hle_fb5, ← hb30, ← hb50, e3, e5]; ring),
          hs350]; ring
    have hord := R1_ord hr hclip_lt
    exact ⟨e0, e1, e3, e5, en, est0, es01, es13, es35, hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1,
      hord.2.2.2.2.1, hord.2.2.2.2.2.1, hord.2.2.2.2.2.2.1, hord.2.2.2.2.2.2.2⟩
  clear hb00 hb10 hb30 hb50 hn0 hst00 hs010 hs130 hs350 hfc
  unfold evalR1; dsimp only
  refine biCubOn_add (biCubOn_add (biCubOn_add
    (poly6_isBiCubOn 3
      (biAff_of_int (b00 + 3 * st00 - 30000) 0 0 fun j hj k hk => by
        obtain ⟨e0, _, _, _, _, est0, _, _, _, h0, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h0]; push_cast; linarith)
      (biAff_of_int (s010 - st00) 10 2 fun j hj k hk => by
        obtain ⟨_, _, _, _, _, est0, es01, _, _, _, h1, _⟩ := hpts j hj k hk
        simp only [Nat.sub_eq, nat_div_eq]; rw [Nat.cast_sub h1]; linarith))
    (poly6_isBiCubOn 6
      (biAff_of_int (b10 + 6 * s010 - 30000) 30 6 fun j hj k hk => by
        obtain ⟨_, e1, _, _, _, _, es01, _, _, _, _, _, _, _, h5, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h5]; push_cast; linarith)
      (biAff_of_int (s130 - s010) (-3) (-3) fun j hj k hk => by
        obtain ⟨_, _, _, _, _, _, es01, es13, _, _, _, h2, _⟩ := hpts j hj k hk
        simp only [Nat.sub_eq, nat_div_eq]; rw [Nat.cast_sub h2]; linarith)))
    (poly6_isBiCubOn 8
      (biAff_of_int (b30 + 8 * s130 - 30000) 12 (-12) fun j hj k hk => by
        obtain ⟨_, _, e3, _, _, _, _, es13, _, _, _, _, _, _, _, h6, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h6]; push_cast; linarith)
      (biAff_of_int (s350 - s130) 0 3 fun j hj k hk => by
        obtain ⟨_, _, _, _, _, _, _, es13, es35, _, _, _, h3, _⟩ := hpts j hj k hk
        simp only [Nat.sub_eq, nat_div_eq]; rw [Nat.cast_sub h3]; linarith)))
    (poly6_isBiCubOn 12
      (biAff_of_int (b50 + 12 * s350 - 30000) 12 12 fun j hj k hk => by
        obtain ⟨_, _, _, e5, _, _, _, _, es35, _, _, _, _, _, _, _, h7⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h7]; push_cast; linarith)
      (biAff_of_int (n0 - s350) (-3) (-2) fun j hj k hk => by
        obtain ⟨_, _, _, _, en, _, _, _, es35, _, _, _, _, h4, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h4]; linarith))

private theorem R2_bicub {r f0 f1 : ℕ} (hr : r < 3) (hf1 : f1 ≤ 893)
    {loF : ℕ → ℕ} {slo : ℤ} (hslo : slo = -24 ∨ slo = 0)
    (hlo_clip : ∀ f, f0 ≤ f → f < f1 → 1334 ≤ 2 * loF f + 4 * f + r ∧ loF f + f ≤ 893)
    (hstep_lo : ∀ f, f0 ≤ f → f + 12 < f1 → (loF (f + 12) : ℤ) = (loF f : ℤ) + slo)
    (remf : ℕ) (hfl : f0 + remf < f1) (remc : ℕ) (hremc : remc < 12) :
    let nf := (f1 - (f0 + remf) + 11) / 12
    let fAt := fun j => f0 + remf + j * 12
    IsBiCubOn nf (fun j => (893 - fAt j - loF (fAt j) + (11 - remc)) / 12)
      (fun j k => evalR2 r (fAt j) (loF (fAt j) + remc + k * 12)) := by
  intro nf fAt
  have hfc := fc_affine (f0 := f0) (f1 := f1) (fstep := 12) (cstep := 12) (by decide) (by decide)
    (loF := loF) (hiF := fun f => 893 - f) (slo := slo) hstep_lo remf hfl remc hremc
  let fb := f0 + remf; let cb := loF fb + remc
  have hfb_cb : cb + fb ≤ 904 := by
    have := (hlo_clip fb (by omega) hfl).2; dsimp only [fb, cb] at this ⊢; omega
  obtain ⟨b00, hb00⟩ : ∃ x : ℤ, x = (b0LoF r fb cb : ℕ) := ⟨_, rfl⟩
  obtain ⟨b10, hb10⟩ : ∃ x : ℤ, x = ((28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨b30, hb30⟩ : ∃ x : ℤ, x = (b3F r fb cb : ℕ) := ⟨_, rfl⟩
  obtain ⟨b50, hb50⟩ : ∃ x : ℤ, x = (b5F r fb cb : ℕ) := ⟨_, rfl⟩
  obtain ⟨n0, hn0⟩ : ∃ x : ℤ, x = ((4670 - r - (2 * cb + 3 * fb)) / 3 : ℕ) := ⟨_, rfl⟩
  obtain ⟨s010, hs010⟩ : ∃ x : ℤ, x = ((b0LoF r fb cb - (28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2) + 2) / 3 : ℕ) := ⟨_, rfl⟩
  obtain ⟨s130, hs130⟩ : ∃ x : ℤ, x = (((28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2) - b3F r fb cb + 1) / 2 : ℕ) := ⟨_, rfl⟩
  obtain ⟨s350, hs350⟩ : ∃ x : ℤ, x = ((b3F r fb cb - b5F r fb cb + 3) / 4 : ℕ) := ⟨_, rfl⟩
  obtain ⟨qs1, hqs1⟩ : ∃ x : ℤ, x = (36 + slo) / 2 := ⟨_, rfl⟩
  obtain ⟨qs01, hqs01⟩ : ∃ x : ℤ, x = (18 + 3 * slo / 2) / 3 := ⟨_, rfl⟩
  obtain ⟨qs13, hqs13⟩ : ∃ x : ℤ, x = (18 + 3 * slo / 2) / 2 := ⟨_, rfl⟩
  obtain ⟨qs35, hqs35⟩ : ∃ x : ℤ, x = (36 + 2 * slo) / 4 := ⟨_, rfl⟩
  obtain ⟨qn, hqn⟩ : ∃ x : ℤ, x = (36 + 2 * slo) / 3 := ⟨_, rfl⟩
  have hdivs : 2 * qs1 = 36 + slo ∧ 3 * qs01 = slo + qs1 ∧ 2 * qs13 = 36 + 2 * slo - qs1 ∧
      4 * qs35 = 36 + 2 * slo ∧ 3 * qn = 36 + 2 * slo := by
    rw [hqs1, hqs01, hqs13, hqs35, hqn]; rcases hslo with rfl | rfl <;> decide
  clear hqs1 hqs01 hqs13 hqs35 hqn
  have hpts (j : ℕ) (hj : j < nf) (k : ℕ)
      (hk : k < (893 - fAt j - loF (fAt j) + (11 - remc)) / 12) :
      let f := fAt j; let c := loF (fAt j) + remc + k * 12
      (b0LoF r f c : ℤ) = b00 + (48 + 2 * slo) * j + 24 * k ∧
      (b1F r f c : ℤ) = b10 + (48 + 3 * slo + qs1) * j + 42 * k ∧
      (b3F r f c : ℤ) = b30 + (84 + 5 * slo) * j + 60 * k ∧
      (b5F r f c : ℤ) = b50 + (120 + 7 * slo) * j + 84 * k ∧
      (((4670 - r - (2 * c + 3 * f)) / 3 : ℕ) : ℤ) = n0 - qn * j - 8 * k ∧
      (kCeilN (b0LoF r f c) (b1F r f c) 3 : ℤ) = s010 - qs01 * j - 6 * k ∧
      (kCeilN (b1F r f c) (b3F r f c) 2 : ℤ) = s130 - qs13 * j - 9 * k ∧
      (kCeilN (b3F r f c) (b5F r f c) 4 : ℤ) = s350 - qs35 * j - 6 * k ∧
      (30000 ≤ b0LoF r f c) ∧
      (kCeilN (b0LoF r f c) (b1F r f c) 3 ≤ kCeilN (b1F r f c) (b3F r f c) 2) ∧
      (kCeilN (b1F r f c) (b3F r f c) 2 ≤ kCeilN (b3F r f c) (b5F r f c) 4) ∧
      (kCeilN (b3F r f c) (b5F r f c) 4 ≤ (4670 - r - (2 * c + 3 * f)) / 3) ∧
      (30000 ≤ b1F r f c + 6 * kCeilN (b0LoF r f c) (b1F r f c) 3) ∧
      (30000 ≤ b3F r f c + 8 * kCeilN (b1F r f c) (b3F r f c) 2) ∧
      (30000 ≤ b5F r f c + 12 * kCeilN (b3F r f c) (b5F r f c) 4) := by
    obtain ⟨hf0j, hfj, hloj, hclt, hfeq, hceq⟩ := hfc j hj k hk
    clear hfc hj hk
    have hcl : 1334 ≤ 2 * (loF (fAt j) + remc + k * 12) + 4 * fAt j + r := by
      have := (hlo_clip (fAt j) hf0j hfj).1; clear hb00 hb10 hb30 hb50 hn0 hs010 hs130 hs350 hdivs; dsimp only [fAt] at *; omega
    have hcf : loF (fAt j) + remc + k * 12 + fAt j ≤ 892 := by
      clear hb00 hb10 hb30 hb50 hn0 hs010 hs130 hs350 hdivs; dsimp only [fAt] at *; omega
    clear hloj hclt hlo_clip hstep_lo
    -- Step A: pure (f, c) arithmetic
    have hf_le : fAt j ≤ 1390 := by clear hb00 hb10 hb30 hb50 hn0 hs010 hs130 hs350 hdivs; dsimp only [fAt] at *; omega
    have hc_le : 2 * (loF (fAt j) + remc + k * 12) + 3 * fAt j + r ≤ 4667 := by clear hb00 hb10 hb30 hb50 hn0 hs010 hs130 hs350 hdivs; dsimp only [fAt] at *; omega
    have hA1 : ((4667 - (loF (fAt j) + remc + k * 12) - 3 * fAt j : ℕ) : ℤ) =
        4667 - ((loF (fAt j) + remc + k * 12 : ℕ) : ℤ) - 3 * (fAt j : ℤ) := by
      clear hb00 hb10 hb30 hb50 hn0 hs010 hs130 hs350 hdivs; dsimp only [fAt] at *; omega
    have hB1 : ((4667 - cb - 3 * fb : ℕ) : ℤ) = 4667 - (cb : ℤ) - 3 * (fb : ℤ) := by
      clear hb00 hb10 hb30 hb50 hn0 hs010 hs130 hs350 hdivs; dsimp only [fb, cb] at *; omega
    have hd1 := div_affine_eq (d := 2) (by decide) (A := 4667 - (loF (fAt j) + remc + k * 12) - 3 * fAt j)
      (B := 4667 - cb - 3 * fb) (s := -(qs1 * j + 6 * k))
      (by rw [hA1, hB1]; dsimp only [fAt, fb, cb] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination -hceq - 3 * hfeq + (j : ℤ) * hdivs.1)
    have hle_b1a : (4667 - (loF (fAt j) + remc + k * 12) - 3 * fAt j) / 2 ≤ 28666 + 2 * r + 3 * (loF (fAt j) + remc + k * 12) + 4 * fAt j := by
      clear hb00 hb10 hb30 hb50 hn0 hs010 hs130 hs350 hdivs hd1 hA1 hB1; dsimp only [fAt] at *; omega
    have hle_b1b : (4667 - cb - 3 * fb) / 2 ≤ 28666 + 2 * r + 3 * cb + 4 * fb := by
      clear hb00 hb10 hb30 hb50 hn0 hs010 hs130 hs350 hdivs hd1 hA1 hB1; dsimp only [fb, cb] at *; omega
    have hAn : ((4670 - r - (2 * (loF (fAt j) + remc + k * 12) + 3 * fAt j) : ℕ) : ℤ) =
        4670 - (r : ℤ) - (2 * ((loF (fAt j) + remc + k * 12 : ℕ) : ℤ) + 3 * (fAt j : ℤ)) := by
      clear hb00 hb10 hb30 hb50 hn0 hs010 hs130 hs350 hdivs hd1 hA1 hB1; dsimp only [fAt] at *; omega
    have hBn : ((4670 - r - (2 * cb + 3 * fb) : ℕ) : ℤ) = 4670 - (r : ℤ) - (2 * (cb : ℤ) + 3 * (fb : ℤ)) := by
      clear hb00 hb10 hb30 hb50 hn0 hs010 hs130 hs350 hdivs hd1 hA1 hB1; dsimp only [fb, cb] at *; omega
    have hdn := div_affine_eq (d := 3) (by decide) (A := 4670 - r - (2 * (loF (fAt j) + remc + k * 12) + 3 * fAt j))
      (B := 4670 - r - (2 * cb + 3 * fb)) (s := -(qn * j + 8 * k))
      (by rw [hAn, hBn]; dsimp only [fAt, fb, cb] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination -2 * hceq - 3 * hfeq + (j : ℤ) * hdivs.2.2.2.2)
    have hle_fb1 : 28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2 ≤ b0LoF r fb cb := by
      rw [b0Lo_eq]; clear hb00 hb10 hb30 hb50 hn0 hs010 hs130 hs350 hdivs hd1 hdn hA1 hB1 hAn hBn; dsimp only [fb, cb] at *; omega
    have hle_fb3 : b3F r fb cb ≤ 28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2 := by
      rw [b3_eq]; clear hb00 hb10 hb30 hb50 hn0 hs010 hs130 hs350 hdivs hd1 hdn hA1 hB1 hAn hBn; dsimp only [fb, cb] at *; omega
    have hle_fb5 : b5F r fb cb ≤ b3F r fb cb := by rw [b3_eq, b5_eq]; clear hb00 hb10 hb30 hb50 hn0 hs010 hs130 hs350 hdivs hd1 hdn hA1 hB1 hAn hBn; dsimp only [fb, cb] at *; omega
    -- Step B: pure algebra
    have hb1_le0 := b1_le_b0Lo (c := loF (fAt j) + remc + k * 12) hr hf_le (by omega)
    have hb3_le1 := b3_le_b1 (c := loF (fAt j) + remc + k * 12) hr hf_le (by omega)
    have hb5_le3 := b5_le_b3 hr hf_le hc_le
    have e0 : (b0LoF r (fAt j) (loF (fAt j) + remc + k * 12) : ℤ) = b00 + (48 + 2 * slo) * j + 24 * k := by
      rw [hb00, b0Lo_eq, b0Lo_eq]; dsimp only [fb, cb, fAt] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination 4 * hfeq + 2 * hceq
    have e1 : (b1F r (fAt j) (loF (fAt j) + remc + k * 12) : ℤ) = b10 + (48 + 3 * slo + qs1) * j + 42 * k := by
      rw [b1_eq hr hf_le (Nat.le_of_add_right_le hc_le), hb10, Nat.cast_sub hle_b1a, Nat.cast_sub hle_b1b, hd1]
      dsimp only [fAt, fb, cb] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination 3 * hceq + 4 * hfeq
    have e3 : (b3F r (fAt j) (loF (fAt j) + remc + k * 12) : ℤ) = b30 + (84 + 5 * slo) * j + 60 * k := by
      rw [hb30, b3_eq, b3_eq]; dsimp only [fb, cb, fAt] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination 7 * hfeq + 5 * hceq
    have e5 : (b5F r (fAt j) (loF (fAt j) + remc + k * 12) : ℤ) = b50 + (120 + 7 * slo) * j + 84 * k := by
      rw [hb50, b5_eq, b5_eq]; dsimp only [fb, cb, fAt] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination 10 * hfeq + 7 * hceq
    have en : (((4670 - r - (2 * (loF (fAt j) + remc + k * 12) + 3 * fAt j)) / 3 : ℕ) : ℤ) = n0 - qn * j - 8 * k := by
      rw [hdn, hn0]; ring
    have es01 : (kCeilN (b0LoF r (fAt j) (loF (fAt j) + remc + k * 12)) (b1F r (fAt j) (loF (fAt j) + remc + k * 12)) 3 : ℤ) = s010 - qs01 * j - 6 * k := by
      rw [kCeilN_eq_div (by decide) hb1_le0,
          div_affine_eq (d := 3) (by decide) (B := b0LoF r fb cb - (28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2) + 2)
            (s := -(qs01 * j + 6 * k))
            (by rw [Nat.cast_add, Nat.cast_sub hb1_le0, Nat.cast_add, Nat.cast_sub hle_fb1, ← hb00, ← hb10, e0, e1]; linear_combination (j : ℤ) * hdivs.2.1),
          hs010]; ring
    have es13 : (kCeilN (b1F r (fAt j) (loF (fAt j) + remc + k * 12)) (b3F r (fAt j) (loF (fAt j) + remc + k * 12)) 2 : ℤ) = s130 - qs13 * j - 9 * k := by
      rw [kCeilN_eq_div (by decide) hb3_le1,
          div_affine_eq (d := 2) (by decide) (B := (28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2) - b3F r fb cb + 1)
            (s := -(qs13 * j + 9 * k))
            (by rw [Nat.cast_add, Nat.cast_sub hb3_le1, Nat.cast_add, Nat.cast_sub hle_fb3, ← hb10, ← hb30, e1, e3]; linear_combination (j : ℤ) * hdivs.2.2.1),
          hs130]; ring
    have es35 : (kCeilN (b3F r (fAt j) (loF (fAt j) + remc + k * 12)) (b5F r (fAt j) (loF (fAt j) + remc + k * 12)) 4 : ℤ) = s350 - qs35 * j - 6 * k := by
      rw [kCeilN_eq_div (by decide) hb5_le3,
          div_affine_eq (d := 4) (by decide) (B := b3F r fb cb - b5F r fb cb + 3) (s := -(qs35 * j + 6 * k))
            (by rw [Nat.cast_add, Nat.cast_sub hb5_le3, Nat.cast_add, Nat.cast_sub hle_fb5, ← hb30, ← hb50, e3, e5]; linear_combination (j : ℤ) * hdivs.2.2.2.1),
          hs350]; ring
    have hord := R2_ord hr hcf hcl
    exact ⟨e0, e1, e3, e5, en, es01, es13, es35, hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1,
      hord.2.2.2.2.1, hord.2.2.2.2.2.1, hord.2.2.2.2.2.2⟩
  clear hb00 hb10 hb30 hb50 hn0 hs010 hs130 hs350 hdivs hfc hlo_clip hstep_lo
  unfold evalR2; dsimp only
  refine biCubOn_add (biCubOn_add (biCubOn_add
    (poly6_isBiCubOn 3
      (biAff_of_int (b00 - 30000) (48 + 2 * slo) 24 fun j hj k hk => by
        obtain ⟨e0, _, _, _, _, _, _, _, h0, _⟩ := hpts j hj k hk
        simp only [Nat.sub_eq, nat_div_eq]; rw [Nat.cast_sub h0]; push_cast; linarith)
      (biAff_of_int s010 (-qs01) (-6) fun j hj k hk => by
        obtain ⟨_, _, _, _, _, es01, _⟩ := hpts j hj k hk; linarith))
    (poly6_isBiCubOn 6
      (biAff_of_int (b10 + 6 * s010 - 30000) (48 + 3 * slo + qs1 - 6 * qs01) 6 fun j hj k hk => by
        obtain ⟨_, e1, _, _, _, es01, _, _, _, _, _, _, h4, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h4]; push_cast; linarith)
      (biAff_of_int (s130 - s010) (qs01 - qs13) (-3) fun j hj k hk => by
        obtain ⟨_, _, _, _, _, es01, es13, _, _, h1, _⟩ := hpts j hj k hk
        simp only [Nat.sub_eq, nat_div_eq]; rw [Nat.cast_sub h1]; linarith)))
    (poly6_isBiCubOn 8
      (biAff_of_int (b30 + 8 * s130 - 30000) (84 + 5 * slo - 8 * qs13) (-12) fun j hj k hk => by
        obtain ⟨_, _, e3, _, _, _, es13, _, _, _, _, _, _, h5, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h5]; push_cast; linarith)
      (biAff_of_int (s350 - s130) (qs13 - qs35) 3 fun j hj k hk => by
        obtain ⟨_, _, _, _, _, _, es13, es35, _, _, h2, _⟩ := hpts j hj k hk
        simp only [Nat.sub_eq, nat_div_eq]; rw [Nat.cast_sub h2]; linarith)))
    (poly6_isBiCubOn 12
      (biAff_of_int (b50 + 12 * s350 - 30000) (120 + 7 * slo - 12 * qs35) 12 fun j hj k hk => by
        obtain ⟨_, _, _, e5, _, _, _, es35, _, _, _, _, _, _, h6⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h6]; push_cast; linarith)
      (biAff_of_int (n0 - s350) (qs35 - qn) (-2) fun j hj k hk => by
        obtain ⟨_, _, _, _, en, _, _, es35, _, _, _, h3, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h3]; linarith))

private theorem R3_bicub {r f0 f1 : ℕ} (hr : r < 3) (hf1 : f1 ≤ 1222)
    {loF : ℕ → ℕ} {slo : ℤ} (hslo : slo = -12 ∨ slo = 6)
    (hlo_ge : ∀ f, f0 ≤ f → f < f1 → 898 ≤ loF f + f ∧ f ≤ 2 * loF f + 893 ∧ loF f + f ≤ 1389)
    (hstep_lo : ∀ f, f0 ≤ f → f + 12 < f1 → (loF (f + 12) : ℤ) = (loF f : ℤ) + slo)
    (remf : ℕ) (hfl : f0 + remf < f1) (remc : ℕ) (hremc : remc < 6) :
    let nf := (f1 - (f0 + remf) + 11) / 12
    let fAt := fun j => f0 + remf + j * 12
    IsBiCubOn nf (fun j => (1389 - fAt j - loF (fAt j) + (5 - remc)) / 6)
      (fun j k => evalR3 r (fAt j) (loF (fAt j) + remc + k * 6)) := by
  intro nf fAt
  have hfc := fc_affine (f0 := f0) (f1 := f1) (fstep := 12) (cstep := 6) (by decide) (by decide)
    (loF := loF) (hiF := fun f => 1389 - f) (slo := slo) hstep_lo remf hfl remc hremc
  let fb := f0 + remf; let cb := loF fb + remc
  have hfb_cb : cb + fb ≤ 1394 ∧ 4 * cb + 7 * fb ≤ 10724 - r ∧ 2 * cb + 3 * fb ≤ 4667 := by
    have := hlo_ge fb (by omega) hfl; dsimp only [fb, cb] at this ⊢; omega
  obtain ⟨b00, hb00⟩ : ∃ x : ℤ, x = (b0LoF r fb cb : ℕ) := ⟨_, rfl⟩
  obtain ⟨b10, hb10⟩ : ∃ x : ℤ, x = ((28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨b20, hb20⟩ : ∃ x : ℤ, x = ((28666 + 2 * r + 3 * cb + 4 * fb - (10724 - r - 4 * cb - 7 * fb) / 3 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨b30, hb30⟩ : ∃ x : ℤ, x = (b3F r fb cb : ℕ) := ⟨_, rfl⟩
  obtain ⟨b50, hb50⟩ : ∃ x : ℤ, x = (b5F r fb cb : ℕ) := ⟨_, rfl⟩
  obtain ⟨n0, hn0⟩ : ∃ x : ℤ, x = ((4670 - r - (2 * cb + 3 * fb)) / 3 : ℕ) := ⟨_, rfl⟩
  obtain ⟨s010, hs010⟩ : ∃ x : ℤ, x = ((b0LoF r fb cb - (28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2) + 2) / 3 : ℕ) := ⟨_, rfl⟩
  obtain ⟨s350, hs350⟩ : ∃ x : ℤ, x = ((b3F r fb cb - b5F r fb cb + 3) / 4 : ℕ) := ⟨_, rfl⟩
  obtain ⟨qs1, hqs1⟩ : ∃ x : ℤ, x = (36 + slo) / 2 := ⟨_, rfl⟩
  obtain ⟨qs2, hqs2⟩ : ∃ x : ℤ, x = (84 + 4 * slo) / 3 := ⟨_, rfl⟩
  obtain ⟨qs01, hqs01⟩ : ∃ x : ℤ, x = (18 + 3 * (slo / 2)) / 3 := ⟨_, rfl⟩
  obtain ⟨qs35, hqs35⟩ : ∃ x : ℤ, x = (36 + 2 * slo) / 4 := ⟨_, rfl⟩
  obtain ⟨qn, hqn⟩ : ∃ x : ℤ, x = (36 + 2 * slo) / 3 := ⟨_, rfl⟩
  have hdivs : 2 * qs1 = 36 + slo ∧ 3 * qs2 = 84 + 4 * slo ∧ 3 * qs01 = slo + qs1 ∧
      4 * qs35 = 36 + 2 * slo ∧ 3 * qn = 36 + 2 * slo := by
    rw [hqs1, hqs2, hqs01, hqs35, hqn]; rcases hslo with rfl | rfl <;> decide
  clear hqs1 hqs2 hqs01 hqs35 hqn
  have hpts (j : ℕ) (hj : j < nf) (k : ℕ)
      (hk : k < (1389 - fAt j - loF (fAt j) + (5 - remc)) / 6) :
      let f := fAt j; let c := loF (fAt j) + remc + k * 6
      (b0LoF r f c : ℤ) = b00 + (48 + 2 * slo) * j + 12 * k ∧
      (b1F r f c : ℤ) = b10 + (48 + 3 * slo + qs1) * j + 21 * k ∧
      (b2F r f c : ℤ) = b20 + (48 + 3 * slo + qs2) * j + 26 * k ∧
      (b3F r f c : ℤ) = b30 + (84 + 5 * slo) * j + 30 * k ∧
      (b5F r f c : ℤ) = b50 + (120 + 7 * slo) * j + 42 * k ∧
      (((4670 - r - (2 * c + 3 * f)) / 3 : ℕ) : ℤ) = n0 - qn * j - 4 * k ∧
      (kCeilN (b0LoF r f c) (b1F r f c) 3 : ℤ) = s010 - qs01 * j - 3 * k ∧
      (kCeilN (b3F r f c) (b5F r f c) 4 : ℤ) = s350 - qs35 * j - 3 * k ∧
      (30000 ≤ b0LoF r f c) ∧ (b2F r f c ≤ b1F r f c) ∧ (b3F r f c ≤ b2F r f c) ∧
      (kCeilN (b0LoF r f c) (b1F r f c) 3 ≤ b1F r f c - b2F r f c) ∧
      (b1F r f c - b2F r f c ≤ b2F r f c - b3F r f c) ∧
      (b2F r f c - b3F r f c ≤ kCeilN (b3F r f c) (b5F r f c) 4) ∧
      (kCeilN (b3F r f c) (b5F r f c) 4 ≤ (4670 - r - (2 * c + 3 * f)) / 3) ∧
      (30000 ≤ b1F r f c + 6 * kCeilN (b0LoF r f c) (b1F r f c) 3) ∧
      (30000 ≤ b2F r f c + 7 * (b1F r f c - b2F r f c)) ∧
      (30000 ≤ b3F r f c + 8 * (b2F r f c - b3F r f c)) ∧
      (30000 ≤ b5F r f c + 12 * kCeilN (b3F r f c) (b5F r f c) 4) := by
    obtain ⟨hf0j, hfj, hloj, hclt, hfeq, hceq⟩ := hfc j hj k hk
    clear hfc hj hk
    have hcond := hlo_ge (fAt j) hf0j hfj
    have hcf1 : 898 ≤ loF (fAt j) + remc + k * 6 + fAt j := by clear hb00 hb10 hb20 hb30 hb50 hn0 hs010 hs350 hdivs; dsimp only [fAt] at *; omega
    have hcf2 : loF (fAt j) + remc + k * 6 + fAt j ≤ 1388 := by clear hb00 hb10 hb20 hb30 hb50 hn0 hs010 hs350 hdivs; dsimp only [fAt] at *; omega
    have hno4 : fAt j ≤ 2 * (loF (fAt j) + remc + k * 6) + 893 := by clear hb00 hb10 hb20 hb30 hb50 hn0 hs010 hs350 hdivs; dsimp only [fAt] at *; omega
    have hf_le : fAt j ≤ 1390 := by clear hb00 hb10 hb20 hb30 hb50 hn0 hs010 hs350 hdivs; dsimp only [fAt] at *; omega
    have hc_le : 2 * (loF (fAt j) + remc + k * 6) + 3 * fAt j + r ≤ 4667 := by clear hb00 hb10 hb20 hb30 hb50 hn0 hs010 hs350 hdivs; dsimp only [fAt] at *; omega
    clear hloj hclt hcond hlo_ge hstep_lo
    -- Step A: pure (f, c) arithmetic
    have hA1 : ((4667 - (loF (fAt j) + remc + k * 6) - 3 * fAt j : ℕ) : ℤ) =
        4667 - ((loF (fAt j) + remc + k * 6 : ℕ) : ℤ) - 3 * (fAt j : ℤ) := by clear hb00 hb10 hb20 hb30 hb50 hn0 hs010 hs350 hdivs; dsimp only [fAt] at *; omega
    have hB1 : ((4667 - cb - 3 * fb : ℕ) : ℤ) = 4667 - (cb : ℤ) - 3 * (fb : ℤ) := by clear hb00 hb10 hb20 hb30 hb50 hn0 hs010 hs350 hdivs; dsimp only [fb, cb] at *; omega
    have hd1 := div_affine_eq (d := 2) (by decide) (A := 4667 - (loF (fAt j) + remc + k * 6) - 3 * fAt j)
      (B := 4667 - cb - 3 * fb) (s := -(qs1 * j + 3 * k))
      (by rw [hA1, hB1]; dsimp only [fAt, fb, cb] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination -hceq - 3 * hfeq + (j : ℤ) * hdivs.1)
    have hle_b1a : (4667 - (loF (fAt j) + remc + k * 6) - 3 * fAt j) / 2 ≤ 28666 + 2 * r + 3 * (loF (fAt j) + remc + k * 6) + 4 * fAt j := by
      clear hb00 hb10 hb20 hb30 hb50 hn0 hs010 hs350 hdivs hd1 hA1 hB1; dsimp only [fAt] at *; omega
    have hle_b1b : (4667 - cb - 3 * fb) / 2 ≤ 28666 + 2 * r + 3 * cb + 4 * fb := by
      clear hb00 hb10 hb20 hb30 hb50 hn0 hs010 hs350 hdivs hd1 hA1 hB1; dsimp only [fb, cb] at *; omega
    have hA2 : ((10724 - r - 4 * (loF (fAt j) + remc + k * 6) - 7 * fAt j : ℕ) : ℤ) =
        10724 - (r : ℤ) - 4 * ((loF (fAt j) + remc + k * 6 : ℕ) : ℤ) - 7 * (fAt j : ℤ) := by clear hb00 hb10 hb20 hb30 hb50 hn0 hs010 hs350 hdivs hd1 hA1 hB1; dsimp only [fAt] at *; omega
    have hB2 : ((10724 - r - 4 * cb - 7 * fb : ℕ) : ℤ) = 10724 - (r : ℤ) - 4 * (cb : ℤ) - 7 * (fb : ℤ) := by clear hb00 hb10 hb20 hb30 hb50 hn0 hs010 hs350 hdivs hd1 hA1 hB1; dsimp only [fb, cb] at *; omega
    have hd2 := div_affine_eq (d := 3) (by decide) (A := 10724 - r - 4 * (loF (fAt j) + remc + k * 6) - 7 * fAt j)
      (B := 10724 - r - 4 * cb - 7 * fb) (s := -(qs2 * j + 8 * k))
      (by rw [hA2, hB2]; dsimp only [fAt, fb, cb] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination -4 * hceq - 7 * hfeq + (j : ℤ) * hdivs.2.1)
    have hle_b2a : (10724 - r - 4 * (loF (fAt j) + remc + k * 6) - 7 * fAt j) / 3 ≤ 28666 + 2 * r + 3 * (loF (fAt j) + remc + k * 6) + 4 * fAt j := by
      clear hb00 hb10 hb20 hb30 hb50 hn0 hs010 hs350 hdivs hd1 hd2 hA1 hB1 hA2 hB2; dsimp only [fAt] at *; omega
    have hle_b2b : (10724 - r - 4 * cb - 7 * fb) / 3 ≤ 28666 + 2 * r + 3 * cb + 4 * fb := by
      clear hb00 hb10 hb20 hb30 hb50 hn0 hs010 hs350 hdivs hd1 hd2 hA1 hB1 hA2 hB2; dsimp only [fb, cb] at *; omega
    have hAn : ((4670 - r - (2 * (loF (fAt j) + remc + k * 6) + 3 * fAt j) : ℕ) : ℤ) =
        4670 - (r : ℤ) - (2 * ((loF (fAt j) + remc + k * 6 : ℕ) : ℤ) + 3 * (fAt j : ℤ)) := by clear hb00 hb10 hb20 hb30 hb50 hn0 hs010 hs350 hdivs hd1 hd2 hA1 hB1 hA2 hB2; dsimp only [fAt] at *; omega
    have hBn : ((4670 - r - (2 * cb + 3 * fb) : ℕ) : ℤ) = 4670 - (r : ℤ) - (2 * (cb : ℤ) + 3 * (fb : ℤ)) := by clear hb00 hb10 hb20 hb30 hb50 hn0 hs010 hs350 hdivs hd1 hd2 hA1 hB1 hA2 hB2; dsimp only [fb, cb] at *; omega
    have hdn := div_affine_eq (d := 3) (by decide) (A := 4670 - r - (2 * (loF (fAt j) + remc + k * 6) + 3 * fAt j))
      (B := 4670 - r - (2 * cb + 3 * fb)) (s := -(qn * j + 4 * k))
      (by rw [hAn, hBn]; dsimp only [fAt, fb, cb] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination -2 * hceq - 3 * hfeq + (j : ℤ) * hdivs.2.2.2.2)
    have hle_fb1 : 28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2 ≤ b0LoF r fb cb := by
      rw [b0Lo_eq]; clear hb00 hb10 hb20 hb30 hb50 hn0 hs010 hs350 hdivs hd1 hd2 hdn hA1 hB1 hA2 hB2 hAn hBn hle_b1a hle_b1b hle_b2a hle_b2b; dsimp only [fb, cb] at *; omega
    have hle_fb5 : b5F r fb cb ≤ b3F r fb cb := by
      rw [b3_eq, b5_eq]; clear hb00 hb10 hb20 hb30 hb50 hn0 hs010 hs350 hdivs hd1 hd2 hdn hA1 hB1 hA2 hB2 hAn hBn hle_b1a hle_b1b hle_b2a hle_b2b hle_fb1; dsimp only [fb, cb] at *; omega
    -- Step B: pure algebra
    have hb1_le0 := b1_le_b0Lo hr hf_le hcf2
    have hb5_le3 := b5_le_b3 hr hf_le hc_le
    have e0 : (b0LoF r (fAt j) (loF (fAt j) + remc + k * 6) : ℤ) = b00 + (48 + 2 * slo) * j + 12 * k := by
      rw [hb00, b0Lo_eq, b0Lo_eq]; dsimp only [fb, cb, fAt] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination 4 * hfeq + 2 * hceq
    have e1 : (b1F r (fAt j) (loF (fAt j) + remc + k * 6) : ℤ) = b10 + (48 + 3 * slo + qs1) * j + 21 * k := by
      rw [b1_eq hr hf_le (Nat.le_of_add_right_le hc_le), hb10, Nat.cast_sub hle_b1a, Nat.cast_sub hle_b1b, hd1]
      dsimp only [fAt, fb, cb] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination 3 * hceq + 4 * hfeq
    have e2 : (b2F r (fAt j) (loF (fAt j) + remc + k * 6) : ℤ) = b20 + (48 + 3 * slo + qs2) * j + 26 * k := by
      rw [b2_eq hr hf_le (Nat.le_of_add_right_le hc_le), hb20, Nat.cast_sub hle_b2a, Nat.cast_sub hle_b2b, hd2]
      dsimp only [fAt, fb, cb] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination 3 * hceq + 4 * hfeq
    have e3 : (b3F r (fAt j) (loF (fAt j) + remc + k * 6) : ℤ) = b30 + (84 + 5 * slo) * j + 30 * k := by
      rw [hb30, b3_eq, b3_eq]; dsimp only [fb, cb, fAt] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination 7 * hfeq + 5 * hceq
    have e5 : (b5F r (fAt j) (loF (fAt j) + remc + k * 6) : ℤ) = b50 + (120 + 7 * slo) * j + 42 * k := by
      rw [hb50, b5_eq, b5_eq]; dsimp only [fb, cb, fAt] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination 10 * hfeq + 7 * hceq
    have en : (((4670 - r - (2 * (loF (fAt j) + remc + k * 6) + 3 * fAt j)) / 3 : ℕ) : ℤ) = n0 - qn * j - 4 * k := by
      rw [hdn, hn0]; ring
    have es01 : (kCeilN (b0LoF r (fAt j) (loF (fAt j) + remc + k * 6)) (b1F r (fAt j) (loF (fAt j) + remc + k * 6)) 3 : ℤ) = s010 - qs01 * j - 3 * k := by
      rw [kCeilN_eq_div (by decide) hb1_le0,
          div_affine_eq (d := 3) (by decide) (B := b0LoF r fb cb - (28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2) + 2)
            (s := -(qs01 * j + 3 * k))
            (by rw [Nat.cast_add, Nat.cast_sub hb1_le0, Nat.cast_add, Nat.cast_sub hle_fb1, ← hb00, ← hb10, e0, e1]; linear_combination (j : ℤ) * hdivs.2.2.1),
          hs010]; ring
    have es35 : (kCeilN (b3F r (fAt j) (loF (fAt j) + remc + k * 6)) (b5F r (fAt j) (loF (fAt j) + remc + k * 6)) 4 : ℤ) = s350 - qs35 * j - 3 * k := by
      rw [kCeilN_eq_div (by decide) hb5_le3,
          div_affine_eq (d := 4) (by decide) (B := b3F r fb cb - b5F r fb cb + 3) (s := -(qs35 * j + 3 * k))
            (by rw [Nat.cast_add, Nat.cast_sub hb5_le3, Nat.cast_add, Nat.cast_sub hle_fb5, ← hb30, ← hb50, e3, e5]; linear_combination (j : ℤ) * hdivs.2.2.2.1),
          hs350]; ring
    have hord := R3_ord hr hf_le hcf1 hcf2 hno4
    exact ⟨e0, e1, e2, e3, e5, en, es01, es35, hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1, hord.2.2.2.2.1,
      hord.2.2.2.2.2.1, hord.2.2.2.2.2.2.1, hord.2.2.2.2.2.2.2.1, hord.2.2.2.2.2.2.2.2.1,
      hord.2.2.2.2.2.2.2.2.2.1, hord.2.2.2.2.2.2.2.2.2.2⟩
  clear hb00 hb10 hb20 hb30 hb50 hn0 hs010 hs350 hdivs hfc hlo_ge hstep_lo
  unfold evalR3; dsimp only
  refine biCubOn_add (biCubOn_add (biCubOn_add (biCubOn_add
    (poly6_isBiCubOn 3
      (biAff_of_int (b00 - 30000) (48 + 2 * slo) 12 fun j hj k hk => by
        obtain ⟨e0, _, _, _, _, _, _, _, h0, _⟩ := hpts j hj k hk
        simp only [Nat.sub_eq, nat_div_eq]; rw [Nat.cast_sub h0]; push_cast; linarith)
      (biAff_of_int s010 (-qs01) (-3) fun j hj k hk => by
        obtain ⟨_, _, _, _, _, _, es01, _⟩ := hpts j hj k hk; linarith))
    (poly6_isBiCubOn 6
      (biAff_of_int (b10 + 6 * s010 - 30000) (48 + 3 * slo + qs1 - 6 * qs01) 3 fun j hj k hk => by
        obtain ⟨_, e1, _, _, _, _, es01, _, _, _, _, _, _, _, _, h7, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h7]; push_cast; linarith)
      (biAff_of_int (b10 - b20 - s010) (qs1 - qs2 + qs01) (-2) fun j hj k hk => by
        obtain ⟨_, e1, e2, _, _, _, es01, _, _, h1, _, h3, _⟩ := hpts j hj k hk
        simp only [Nat.sub_eq, nat_div_eq]; rw [Nat.cast_sub h3, Nat.cast_sub h1]; linarith)))
    (poly6_isBiCubOn 7
      (biAff_of_int (b20 + 7 * (b10 - b20) - 30000) (48 + 3 * slo + qs2 + 7 * (qs1 - qs2)) (-9) fun j hj k hk => by
        obtain ⟨_, e1, e2, _, _, _, _, _, _, h1, _, _, _, _, _, _, h8, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h8]; push_cast; rw [Nat.cast_sub h1]; linarith)
      (biAff_of_int (2 * b20 - b10 - b30) (2 * qs2 - qs1 - 36 - 2 * slo) 1 fun j hj k hk => by
        obtain ⟨_, e1, e2, e3, _, _, _, _, _, h1, h2, _, h4, _⟩ := hpts j hj k hk
        simp only [Nat.sub_eq, nat_div_eq]; rw [Nat.cast_sub h4, Nat.cast_sub h2, Nat.cast_sub h1]; linarith)))
    (poly6_isBiCubOn 8
      (biAff_of_int (b30 + 8 * (b20 - b30) - 30000) (84 + 5 * slo + 8 * (qs2 - 36 - 2 * slo)) (-2) fun j hj k hk => by
        obtain ⟨_, _, e2, e3, _, _, _, _, _, _, h2, _, _, _, _, _, _, h9, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h9]; push_cast; rw [Nat.cast_sub h2]; linarith)
      (biAff_of_int (s350 - (b20 - b30)) (36 + 2 * slo - qs2 - qs35) 1 fun j hj k hk => by
        obtain ⟨_, _, e2, e3, _, _, _, es35, _, _, h2, _, _, h5, _⟩ := hpts j hj k hk
        simp only [Nat.sub_eq, nat_div_eq]; rw [Nat.cast_sub h5, Nat.cast_sub h2]; linarith)))
    (poly6_isBiCubOn 12
      (biAff_of_int (b50 + 12 * s350 - 30000) (120 + 7 * slo - 12 * qs35) 6 fun j hj k hk => by
        obtain ⟨_, _, _, _, e5, _, _, es35, _, _, _, _, _, _, _, _, _, _, h10⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h10]; push_cast; linarith)
      (biAff_of_int (n0 - s350) (qs35 - qn) (-1) fun j hj k hk => by
        obtain ⟨_, _, _, _, _, en, _, es35, _, _, _, _, _, _, h6, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h6]; linarith))

private theorem R4_bicub {r f0 f1 : ℕ} (hr : r < 3) (hf1 : f1 ≤ 1382)
    {loF : ℕ → ℕ} {slo : ℤ} (hslo : slo = -12 ∨ slo = 6)
    (hlo_ge : ∀ f, f0 ≤ f → f < f1 → 1396 ≤ loF f + f ∧ f ≤ 2 * loF f + 893 ∧ loF f + f ≤ 1633)
    (hstep_lo : ∀ f, f0 ≤ f → f + 12 < f1 → (loF (f + 12) : ℤ) = (loF f : ℤ) + slo)
    (remf : ℕ) (hfl : f0 + remf < f1) (remc : ℕ) (hremc : remc < 6) :
    let nf := (f1 - (f0 + remf) + 11) / 12
    let fAt := fun j => f0 + remf + j * 12
    IsBiCubOn nf (fun j => (1633 - fAt j - loF (fAt j) + (5 - remc)) / 6)
      (fun j k => evalR4 r (fAt j) (loF (fAt j) + remc + k * 6)) := by
  intro nf fAt
  have hfc := fc_affine (f0 := f0) (f1 := f1) (fstep := 12) (cstep := 6) (by decide) (by decide)
    (loF := loF) (hiF := fun f => 1633 - f) (slo := slo) hstep_lo remf hfl remc hremc
  let fb := f0 + remf; let cb := loF fb + remc
  have hfb_cb : cb + fb ≤ 1638 ∧ 4 * cb + 7 * fb ≤ 10724 - r ∧ 2 * cb + 3 * fb ≤ 4667 := by
    have := hlo_ge fb (by omega) hfl; dsimp only [fb, cb] at this ⊢; omega
  obtain ⟨b00, hb00⟩ : ∃ x : ℤ, x = (b0HiF r fb cb : ℕ) := ⟨_, rfl⟩
  obtain ⟨b20, hb20⟩ : ∃ x : ℤ, x = ((28666 + 2 * r + 3 * cb + 4 * fb - (10724 - r - 4 * cb - 7 * fb) / 3 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨b30, hb30⟩ : ∃ x : ℤ, x = (b3F r fb cb : ℕ) := ⟨_, rfl⟩
  obtain ⟨b50, hb50⟩ : ∃ x : ℤ, x = (b5F r fb cb : ℕ) := ⟨_, rfl⟩
  obtain ⟨n0, hn0⟩ : ∃ x : ℤ, x = ((4670 - r - (2 * cb + 3 * fb)) / 3 : ℕ) := ⟨_, rfl⟩
  obtain ⟨s020, hs020⟩ : ∃ x : ℤ, x = ((b0HiF r fb cb - (28666 + 2 * r + 3 * cb + 4 * fb - (10724 - r - 4 * cb - 7 * fb) / 3) + 3) / 4 : ℕ) := ⟨_, rfl⟩
  obtain ⟨s350, hs350⟩ : ∃ x : ℤ, x = ((b3F r fb cb - b5F r fb cb + 3) / 4 : ℕ) := ⟨_, rfl⟩
  obtain ⟨qs2, hqs2⟩ : ∃ x : ℤ, x = (84 + 4 * slo) / 3 := ⟨_, rfl⟩
  obtain ⟨qs02, hqs02⟩ : ∃ x : ℤ, x = (qs2 - 12) / 4 := ⟨_, rfl⟩
  obtain ⟨qs35, hqs35⟩ : ∃ x : ℤ, x = (36 + 2 * slo) / 4 := ⟨_, rfl⟩
  obtain ⟨qn, hqn⟩ : ∃ x : ℤ, x = (36 + 2 * slo) / 3 := ⟨_, rfl⟩
  have hdivs : 3 * qs2 = 84 + 4 * slo ∧ 4 * qs02 = qs2 - 12 ∧ 4 * qs35 = 36 + 2 * slo ∧ 3 * qn = 36 + 2 * slo := by
    rw [hqs02, hqs2, hqs35, hqn]; rcases hslo with rfl | rfl <;> decide
  clear hqs2 hqs02 hqs35 hqn
  have hpts (j : ℕ) (hj : j < nf) (k : ℕ)
      (hk : k < (1633 - fAt j - loF (fAt j) + (5 - remc)) / 6) :
      let f := fAt j; let c := loF (fAt j) + remc + k * 6
      (b0HiF r f c : ℤ) = b00 + (60 + 3 * slo) * j + 18 * k ∧
      (b2F r f c : ℤ) = b20 + (48 + 3 * slo + qs2) * j + 26 * k ∧
      (b3F r f c : ℤ) = b30 + (84 + 5 * slo) * j + 30 * k ∧
      (b5F r f c : ℤ) = b50 + (120 + 7 * slo) * j + 42 * k ∧
      (((4670 - r - (2 * c + 3 * f)) / 3 : ℕ) : ℤ) = n0 - qn * j - 4 * k ∧
      (kCeilN (b0HiF r f c) (b2F r f c) 4 : ℤ) = s020 - qs02 * j - 2 * k ∧
      (kCeilN (b3F r f c) (b5F r f c) 4 : ℤ) = s350 - qs35 * j - 3 * k ∧
      (30000 ≤ b0HiF r f c) ∧ (b3F r f c ≤ b2F r f c) ∧
      (kCeilN (b0HiF r f c) (b2F r f c) 4 ≤ b2F r f c - b3F r f c) ∧
      (b2F r f c - b3F r f c ≤ kCeilN (b3F r f c) (b5F r f c) 4) ∧
      (kCeilN (b3F r f c) (b5F r f c) 4 ≤ (4670 - r - (2 * c + 3 * f)) / 3) ∧
      (30000 ≤ b2F r f c + 7 * kCeilN (b0HiF r f c) (b2F r f c) 4) ∧
      (30000 ≤ b3F r f c + 8 * (b2F r f c - b3F r f c)) ∧
      (30000 ≤ b5F r f c + 12 * kCeilN (b3F r f c) (b5F r f c) 4) := by
    obtain ⟨hf0j, hfj, hloj, hclt, hfeq, hceq⟩ := hfc j hj k hk
    clear hfc hj hk
    have hcond := hlo_ge (fAt j) hf0j hfj
    have hcf1 : 1396 ≤ loF (fAt j) + remc + k * 6 + fAt j := by clear hb00 hb20 hb30 hb50 hn0 hs020 hs350 hdivs; dsimp only [fAt] at *; omega
    have hcf2 : loF (fAt j) + remc + k * 6 + fAt j ≤ 1632 := by clear hb00 hb20 hb30 hb50 hn0 hs020 hs350 hdivs; dsimp only [fAt] at *; omega
    have hno4 : fAt j ≤ 2 * (loF (fAt j) + remc + k * 6) + 893 := by clear hb00 hb20 hb30 hb50 hn0 hs020 hs350 hdivs; dsimp only [fAt] at *; omega
    have hf_le : fAt j ≤ 1390 := by clear hb00 hb20 hb30 hb50 hn0 hs020 hs350 hdivs; dsimp only [fAt] at *; omega
    have hc_le : 2 * (loF (fAt j) + remc + k * 6) + 3 * fAt j + r ≤ 4667 := by clear hb00 hb20 hb30 hb50 hn0 hs020 hs350 hdivs; dsimp only [fAt] at *; omega
    clear hloj hclt hcond hlo_ge hstep_lo
    -- Step A: pure (f, c) arithmetic
    have hA2 : ((10724 - r - 4 * (loF (fAt j) + remc + k * 6) - 7 * fAt j : ℕ) : ℤ) =
        10724 - (r : ℤ) - 4 * ((loF (fAt j) + remc + k * 6 : ℕ) : ℤ) - 7 * (fAt j : ℤ) := by clear hb00 hb20 hb30 hb50 hn0 hs020 hs350 hdivs; dsimp only [fAt] at *; omega
    have hB2 : ((10724 - r - 4 * cb - 7 * fb : ℕ) : ℤ) = 10724 - (r : ℤ) - 4 * (cb : ℤ) - 7 * (fb : ℤ) := by clear hb00 hb20 hb30 hb50 hn0 hs020 hs350 hdivs; dsimp only [fb, cb] at *; omega
    have hd2 := div_affine_eq (d := 3) (by decide) (A := 10724 - r - 4 * (loF (fAt j) + remc + k * 6) - 7 * fAt j)
      (B := 10724 - r - 4 * cb - 7 * fb) (s := -(qs2 * j + 8 * k))
      (by rw [hA2, hB2]; dsimp only [fAt, fb, cb] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination -4 * hceq - 7 * hfeq + (j : ℤ) * hdivs.1)
    have hle_b2a : (10724 - r - 4 * (loF (fAt j) + remc + k * 6) - 7 * fAt j) / 3 ≤ 28666 + 2 * r + 3 * (loF (fAt j) + remc + k * 6) + 4 * fAt j := by
      clear hb00 hb20 hb30 hb50 hn0 hs020 hs350 hdivs hd2 hA2 hB2; dsimp only [fAt] at *; omega
    have hle_b2b : (10724 - r - 4 * cb - 7 * fb) / 3 ≤ 28666 + 2 * r + 3 * cb + 4 * fb := by
      clear hb00 hb20 hb30 hb50 hn0 hs020 hs350 hdivs hd2 hA2 hB2; dsimp only [fb, cb] at *; omega
    have hAn : ((4670 - r - (2 * (loF (fAt j) + remc + k * 6) + 3 * fAt j) : ℕ) : ℤ) =
        4670 - (r : ℤ) - (2 * ((loF (fAt j) + remc + k * 6 : ℕ) : ℤ) + 3 * (fAt j : ℤ)) := by clear hb00 hb20 hb30 hb50 hn0 hs020 hs350 hdivs hd2 hA2 hB2; dsimp only [fAt] at *; omega
    have hBn : ((4670 - r - (2 * cb + 3 * fb) : ℕ) : ℤ) = 4670 - (r : ℤ) - (2 * (cb : ℤ) + 3 * (fb : ℤ)) := by clear hb00 hb20 hb30 hb50 hn0 hs020 hs350 hdivs hd2 hA2 hB2; dsimp only [fb, cb] at *; omega
    have hdn := div_affine_eq (d := 3) (by decide) (A := 4670 - r - (2 * (loF (fAt j) + remc + k * 6) + 3 * fAt j))
      (B := 4670 - r - (2 * cb + 3 * fb)) (s := -(qn * j + 4 * k))
      (by rw [hAn, hBn]; dsimp only [fAt, fb, cb] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination -2 * hceq - 3 * hfeq + (j : ℤ) * hdivs.2.2.2)
    have hfb_cb2 : cb + fb ≤ 1632 := by
      have hsum : ((cb + fb : ℕ) : ℤ) + (12 + slo) * j + 6 * k = ((loF (fAt j) + remc + k * 6 + fAt j : ℕ) : ℤ) := by
        dsimp only [fAt, fb, cb] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination -hfeq - hceq
      have hge0 : (0 : ℤ) ≤ (12 + slo) * j := by rcases hslo with rfl | rfl <;> positivity
      have hle_z : ((cb + fb : ℕ) : ℤ) ≤ 1632 := by linarith [show ((loF (fAt j) + remc + k * 6 + fAt j : ℕ) : ℤ) ≤ 1632 from by exact_mod_cast hcf2]
      exact_mod_cast hle_z
    have hle_fb2 : 28666 + 2 * r + 3 * cb + 4 * fb - (10724 - r - 4 * cb - 7 * fb) / 3 ≤ b0HiF r fb cb := by
      rw [b0Hi_eq]; clear hb00 hb20 hb30 hb50 hn0 hs020 hs350 hdivs hd2 hdn hA2 hB2 hAn hBn hle_b2a hle_b2b; dsimp only [fb, cb] at *; omega
    have hle_fb5 : b5F r fb cb ≤ b3F r fb cb := by
      rw [b3_eq, b5_eq]; clear hb00 hb20 hb30 hb50 hn0 hs020 hs350 hdivs hd2 hdn hA2 hB2 hAn hBn hle_b2a hle_b2b hle_fb2; dsimp only [fb, cb] at *; omega
    -- Step B: pure algebra
    have hb2_le0 := b2_le_b0Hi (c := loF (fAt j) + remc + k * 6) hr hf_le (by omega)
    have hb5_le3 := b5_le_b3 hr hf_le hc_le
    have e0 : (b0HiF r (fAt j) (loF (fAt j) + remc + k * 6) : ℤ) = b00 + (60 + 3 * slo) * j + 18 * k := by
      rw [hb00, b0Hi_eq, b0Hi_eq]; dsimp only [fb, cb, fAt] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination 5 * hfeq + 3 * hceq
    have e2 : (b2F r (fAt j) (loF (fAt j) + remc + k * 6) : ℤ) = b20 + (48 + 3 * slo + qs2) * j + 26 * k := by
      rw [b2_eq hr hf_le (Nat.le_of_add_right_le hc_le), hb20, Nat.cast_sub hle_b2a, Nat.cast_sub hle_b2b, hd2]
      dsimp only [fAt, fb, cb] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination 3 * hceq + 4 * hfeq
    have e3 : (b3F r (fAt j) (loF (fAt j) + remc + k * 6) : ℤ) = b30 + (84 + 5 * slo) * j + 30 * k := by
      rw [hb30, b3_eq, b3_eq]; dsimp only [fb, cb, fAt] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination 7 * hfeq + 5 * hceq
    have e5 : (b5F r (fAt j) (loF (fAt j) + remc + k * 6) : ℤ) = b50 + (120 + 7 * slo) * j + 42 * k := by
      rw [hb50, b5_eq, b5_eq]; dsimp only [fb, cb, fAt] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination 10 * hfeq + 7 * hceq
    have en : (((4670 - r - (2 * (loF (fAt j) + remc + k * 6) + 3 * fAt j)) / 3 : ℕ) : ℤ) = n0 - qn * j - 4 * k := by
      rw [hdn, hn0]; ring
    have es02 : (kCeilN (b0HiF r (fAt j) (loF (fAt j) + remc + k * 6)) (b2F r (fAt j) (loF (fAt j) + remc + k * 6)) 4 : ℤ) = s020 - qs02 * j - 2 * k := by
      rw [kCeilN_eq_div (by decide) hb2_le0,
          div_affine_eq (d := 4) (by decide) (B := b0HiF r fb cb - (28666 + 2 * r + 3 * cb + 4 * fb - (10724 - r - 4 * cb - 7 * fb) / 3) + 3)
            (s := -(qs02 * j + 2 * k))
            (by rw [Nat.cast_add, Nat.cast_sub hb2_le0, Nat.cast_add, Nat.cast_sub hle_fb2, ← hb00, ← hb20, e0, e2]; linear_combination (j : ℤ) * hdivs.2.1),
          hs020]; ring
    have es35 : (kCeilN (b3F r (fAt j) (loF (fAt j) + remc + k * 6)) (b5F r (fAt j) (loF (fAt j) + remc + k * 6)) 4 : ℤ) = s350 - qs35 * j - 3 * k := by
      rw [kCeilN_eq_div (by decide) hb5_le3,
          div_affine_eq (d := 4) (by decide) (B := b3F r fb cb - b5F r fb cb + 3) (s := -(qs35 * j + 3 * k))
            (by rw [Nat.cast_add, Nat.cast_sub hb5_le3, Nat.cast_add, Nat.cast_sub hle_fb5, ← hb30, ← hb50, e3, e5]; linear_combination (j : ℤ) * hdivs.2.2.1),
          hs350]; ring
    have hord := R4_ord hr hf_le hcf1 hcf2 hno4
    exact ⟨e0, e2, e3, e5, en, es02, es35, hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1,
      hord.2.2.2.2.1, hord.2.2.2.2.2.1, hord.2.2.2.2.2.2.1, hord.2.2.2.2.2.2.2⟩
  clear hb00 hb20 hb30 hb50 hn0 hs020 hs350 hdivs hfc hlo_ge hstep_lo
  unfold evalR4; dsimp only
  refine biCubOn_add (biCubOn_add (biCubOn_add
    (poly6_isBiCubOn 3
      (biAff_of_int (b00 - 30000) (60 + 3 * slo) 18 fun j hj k hk => by
        obtain ⟨e0, _, _, _, _, _, _, h0, _⟩ := hpts j hj k hk
        simp only [Nat.sub_eq, nat_div_eq]; rw [Nat.cast_sub h0]; push_cast; linarith)
      (biAff_of_int s020 (-qs02) (-2) fun j hj k hk => by
        obtain ⟨_, _, _, _, _, es02, _⟩ := hpts j hj k hk; linarith))
    (poly6_isBiCubOn 7
      (biAff_of_int (b20 + 7 * s020 - 30000) (48 + 3 * slo + qs2 - 7 * qs02) 12 fun j hj k hk => by
        obtain ⟨_, e2, _, _, _, es02, _, _, _, _, _, _, h5, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h5]; push_cast; linarith)
      (biAff_of_int (b20 - b30 - s020) (qs2 - 36 - 2 * slo + qs02) (-2) fun j hj k hk => by
        obtain ⟨_, e2, e3, _, _, es02, _, _, h1, h2, _⟩ := hpts j hj k hk
        simp only [Nat.sub_eq, nat_div_eq]; rw [Nat.cast_sub h2, Nat.cast_sub h1]; linarith)))
    (poly6_isBiCubOn 8
      (biAff_of_int (b30 + 8 * (b20 - b30) - 30000) (84 + 5 * slo + 8 * (qs2 - 36 - 2 * slo)) (-2) fun j hj k hk => by
        obtain ⟨_, e2, e3, _, _, _, _, _, h1, _, _, _, _, h6, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h6]; push_cast; rw [Nat.cast_sub h1]; linarith)
      (biAff_of_int (s350 - (b20 - b30)) (36 + 2 * slo - qs2 - qs35) 1 fun j hj k hk => by
        obtain ⟨_, e2, e3, _, _, _, es35, _, h1, _, h3, _⟩ := hpts j hj k hk
        simp only [Nat.sub_eq, nat_div_eq]; rw [Nat.cast_sub h3, Nat.cast_sub h1]; linarith)))
    (poly6_isBiCubOn 12
      (biAff_of_int (b50 + 12 * s350 - 30000) (120 + 7 * slo - 12 * qs35) 6 fun j hj k hk => by
        obtain ⟨_, _, _, e5, _, _, es35, _, _, _, _, _, _, _, h7⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h7]; push_cast; linarith)
      (biAff_of_int (n0 - s350) (qs35 - qn) (-1) fun j hj k hk => by
        obtain ⟨_, _, _, _, en, _, es35, _, _, _, _, h4, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h4]; linarith))

private theorem R5_bicub {r f0 f1 : ℕ} (hr : r < 3) (hf1 : f1 ≤ 1382)
    (remf : ℕ) (hfl : f0 + remf < f1) (remc : ℕ) (hremc : remc < 6) :
    let nf := (f1 - (f0 + remf) + 11) / 12
    let fAt := fun j => f0 + remf + j * 12
    IsBiCubOn nf (fun j => (cEndF (fAt j) - (1640 - fAt j) + (5 - remc)) / 6)
      (fun j k => evalR5 r (fAt j) (1640 - fAt j + remc + k * 6)) := by
  intro nf fAt
  have hfc := fc_affine (f0 := f0) (f1 := f1) (fstep := 12) (cstep := 6) (by decide) (by decide)
    (loF := fun f => 1640 - f) (hiF := cEndF) (slo := -12) (fun f _ hff => by omega) remf hfl remc hremc
  let fb := f0 + remf; let cb := 1640 - fb + remc
  obtain ⟨b30, hb30⟩ : ∃ x : ℤ, x = (b3F r fb cb : ℕ) := ⟨_, rfl⟩
  obtain ⟨b50, hb50⟩ : ∃ x : ℤ, x = (b5F r fb cb : ℕ) := ⟨_, rfl⟩
  obtain ⟨n0, hn0⟩ : ∃ x : ℤ, x = ((4670 - r - (2 * cb + 3 * fb)) / 3 : ℕ) := ⟨_, rfl⟩
  obtain ⟨s350, hs350⟩ : ∃ x : ℤ, x = ((b3F r fb cb - b5F r fb cb + 3) / 4 : ℕ) := ⟨_, rfl⟩
  have hpts (j : ℕ) (hj : j < nf) (k : ℕ)
      (hk : k < (cEndF (fAt j) - (1640 - fAt j) + (5 - remc)) / 6) :
      let f := fAt j; let c := 1640 - fAt j + remc + k * 6
      (b3F r f c : ℤ) = b30 + 24 * j + 30 * k ∧
      (b5F r f c : ℤ) = b50 + 36 * j + 42 * k ∧
      (((4670 - r - (2 * c + 3 * f)) / 3 : ℕ) : ℤ) = n0 - 4 * j - 4 * k ∧
      (kCeilN (b3F r f c) (b5F r f c) 4 : ℤ) = s350 - 3 * j - 3 * k ∧
      (30000 ≤ b3F r f c) ∧ (kCeilN (b3F r f c) (b5F r f c) 4 ≤ (4670 - r - (2 * c + 3 * f)) / 3) ∧
      (30000 ≤ b5F r f c + 12 * kCeilN (b3F r f c) (b5F r f c) 4) := by
    obtain ⟨_, hfj, _, hclt, hfeq, hceq⟩ := hfc j hj k hk
    clear hfc hj hk
    have hc_le : 2 * (1640 - fAt j + remc + k * 6) + 3 * fAt j + r ≤ 4667 := by
      unfold cEndF cmaxF at hclt; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq] at hclt
      clear hb30 hb50 hn0 hs350; dsimp only [fAt] at *; omega
    clear hclt
    have hf_le : fAt j ≤ 1390 := by clear hb30 hb50 hn0 hs350; dsimp only [fAt] at *; omega
    have hcf : 1640 ≤ (1640 - fAt j + remc + k * 6) + fAt j := by clear hb30 hb50 hn0 hs350; dsimp only [fAt] at *; omega
    have hdn := div_affine_eq (d := 3) (by decide) (A := 4670 - r - (2 * (1640 - fAt j + remc + k * 6) + 3 * fAt j))
      (B := 4670 - r - (2 * cb + 3 * fb)) (s := -(4 * (j : ℤ) + 4 * k))
      (by clear hb30 hb50 hn0 hs350; dsimp only [fAt, fb, cb] at *; omega)
    have hle_fb5 : b5F r fb cb ≤ b3F r fb cb := by rw [b3_eq, b5_eq]; clear hb30 hb50 hn0 hs350; dsimp only [fb, cb] at *; omega
    have hb5_le3 := b5_le_b3 hr hf_le hc_le
    have e3 : (b3F r (fAt j) (1640 - fAt j + remc + k * 6) : ℤ) = b30 + 24 * j + 30 * k := by
      rw [hb30, b3_eq, b3_eq]; dsimp only [fb, cb, fAt] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination 7 * hfeq + 5 * hceq
    have e5 : (b5F r (fAt j) (1640 - fAt j + remc + k * 6) : ℤ) = b50 + 36 * j + 42 * k := by
      rw [hb50, b5_eq, b5_eq]; dsimp only [fb, cb, fAt] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination 10 * hfeq + 7 * hceq
    have en : (((4670 - r - (2 * (1640 - fAt j + remc + k * 6) + 3 * fAt j)) / 3 : ℕ) : ℤ) = n0 - 4 * j - 4 * k := by
      rw [hdn, hn0]; ring
    have es35 : (kCeilN (b3F r (fAt j) (1640 - fAt j + remc + k * 6)) (b5F r (fAt j) (1640 - fAt j + remc + k * 6)) 4 : ℤ) = s350 - 3 * j - 3 * k := by
      rw [kCeilN_eq_div (by decide) hb5_le3,
          div_affine_eq (d := 4) (by decide) (B := b3F r fb cb - b5F r fb cb + 3) (s := -(3 * (j : ℤ) + 3 * k))
            (by rw [Nat.cast_add, Nat.cast_sub hb5_le3, Nat.cast_add, Nat.cast_sub hle_fb5, ← hb30, ← hb50, e3, e5]; ring),
          hs350]; ring
    have hord := R5_ord hr hf_le hcf hc_le
    exact ⟨e3, e5, en, es35, hord.1, hord.2.1, hord.2.2⟩
  clear hb30 hb50 hn0 hs350 hfc
  unfold evalR5; dsimp only
  refine biCubOn_add
    (poly6_isBiCubOn 8
      (biAff_of_int (b30 - 30000) 24 30 fun j hj k hk => by
        obtain ⟨e3, _, _, _, h0, _⟩ := hpts j hj k hk
        simp only [Nat.sub_eq, nat_div_eq]; rw [Nat.cast_sub h0]; push_cast; linarith)
      (biAff_of_int s350 (-3) (-3) fun j hj k hk => by
        obtain ⟨_, _, _, es35, _⟩ := hpts j hj k hk; linarith))
    (poly6_isBiCubOn 12
      (biAff_of_int (b50 + 12 * s350 - 30000) 0 6 fun j hj k hk => by
        obtain ⟨_, e5, _, es35, _, _, h2⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h2]; push_cast; linarith)
      (biAff_of_int (n0 - s350) (-1) (-1) fun j hj k hk => by
        obtain ⟨_, _, en, es35, _, h1, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h1]; linarith))

private theorem R6_bicub {r f0 f1 : ℕ} (hr : r < 3) (hf0 : 898 ≤ f0) (hf1 : f1 ≤ 1389)
    {hiF : ℕ → ℕ}
    (hhi_le : ∀ f, f0 ≤ f → f < f1 → hiF f ≤ c4HiF r f ∧ hiF f + f ≤ 1389)
    (remf : ℕ) (hfl : f0 + remf < f1) (remc : ℕ) (hremc : remc < 6) :
    let nf := (f1 - (f0 + remf) + 11) / 12
    let fAt := fun j => f0 + remf + j * 12
    IsBiCubOn nf (fun j => (hiF (fAt j) - 0 + (5 - remc)) / 6)
      (fun j k => evalR6 r (fAt j) (0 + remc + k * 6)) := by
  intro nf fAt
  have hfc := fc_affine (f0 := f0) (f1 := f1) (fstep := 12) (cstep := 6) (by decide) (by decide)
    (loF := fun _ => 0) (hiF := hiF) (slo := 0) (fun _ _ _ => by simp) remf hfl remc hremc
  let fb := f0 + remf; let cb := remc
  obtain ⟨b00, hb00⟩ : ∃ x : ℤ, x = (b0LoF r fb cb : ℕ) := ⟨_, rfl⟩
  obtain ⟨b10, hb10⟩ : ∃ x : ℤ, x = ((28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨b20, hb20⟩ : ∃ x : ℤ, x = ((28666 + 2 * r + 3 * cb + 4 * fb - (10724 - r - 4 * cb - 7 * fb) / 3 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨b40, hb40⟩ : ∃ x : ℤ, x = (b4F r fb cb : ℕ) := ⟨_, rfl⟩
  obtain ⟨b50, hb50⟩ : ∃ x : ℤ, x = (b5F r fb cb : ℕ) := ⟨_, rfl⟩
  obtain ⟨n0, hn0⟩ : ∃ x : ℤ, x = ((4670 - r - (2 * cb + 3 * fb)) / 3 : ℕ) := ⟨_, rfl⟩
  obtain ⟨s010, hs010⟩ : ∃ x : ℤ, x = ((b0LoF r fb cb - (28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2) + 2) / 3 : ℕ) := ⟨_, rfl⟩
  obtain ⟨s240, hs240⟩ : ∃ x : ℤ, x = (((28666 + 2 * r + 3 * cb + 4 * fb - (10724 - r - 4 * cb - 7 * fb) / 3) - b4F r fb cb + 1) / 2 : ℕ) := ⟨_, rfl⟩
  obtain ⟨s450, hs450⟩ : ∃ x : ℤ, x = ((b4F r fb cb - b5F r fb cb + 2) / 3 : ℕ) := ⟨_, rfl⟩
  have hpts (j : ℕ) (hj : j < nf) (k : ℕ)
      (hk : k < (hiF (fAt j) - 0 + (5 - remc)) / 6) :
      let f := fAt j; let c := 0 + remc + k * 6
      (b0LoF r f c : ℤ) = b00 + 48 * j + 12 * k ∧
      (b1F r f c : ℤ) = b10 + 66 * j + 21 * k ∧
      (b2F r f c : ℤ) = b20 + 76 * j + 26 * k ∧
      (b4F r f c : ℤ) = b40 + 96 * j + 30 * k ∧
      (b5F r f c : ℤ) = b50 + 120 * j + 42 * k ∧
      (((4670 - r - (2 * c + 3 * f)) / 3 : ℕ) : ℤ) = n0 - 12 * j - 4 * k ∧
      (kCeilN (b0LoF r f c) (b1F r f c) 3 : ℤ) = s010 - 6 * j - 3 * k ∧
      (kCeilN (b2F r f c) (b4F r f c) 2 : ℤ) = s240 - 10 * j - 2 * k ∧
      (kCeilN (b4F r f c) (b5F r f c) 3 : ℤ) = s450 - 8 * j - 4 * k ∧
      (30000 ≤ b0LoF r f c) ∧ (b2F r f c ≤ b1F r f c) ∧
      (kCeilN (b0LoF r f c) (b1F r f c) 3 ≤ b1F r f c - b2F r f c) ∧
      (b1F r f c - b2F r f c ≤ kCeilN (b2F r f c) (b4F r f c) 2) ∧
      (kCeilN (b2F r f c) (b4F r f c) 2 ≤ kCeilN (b4F r f c) (b5F r f c) 3) ∧
      (kCeilN (b4F r f c) (b5F r f c) 3 ≤ (4670 - r - (2 * c + 3 * f)) / 3) ∧
      (30000 ≤ b1F r f c + 6 * kCeilN (b0LoF r f c) (b1F r f c) 3) ∧
      (30000 ≤ b2F r f c + 7 * (b1F r f c - b2F r f c)) ∧
      (30000 ≤ b4F r f c + 9 * kCeilN (b2F r f c) (b4F r f c) 2) ∧
      (30000 ≤ b5F r f c + 12 * kCeilN (b4F r f c) (b5F r f c) 3) := by
    obtain ⟨hf0j, hfj, _, hclt, _, _⟩ := hfc j hj k hk
    clear hfc hj hk
    have hhi := hhi_le (fAt j) hf0j hfj
    have hhas4 : 2 * (0 + remc + k * 6) + r + 895 < fAt j := by
      unfold c4HiF at hhi; simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq] at hhi
      clear hb00 hb10 hb20 hb40 hb50 hn0 hs010 hs240 hs450; dsimp only [fAt] at *; omega
    have hcf : 0 + remc + k * 6 + fAt j ≤ 1388 := by
      clear hb00 hb10 hb20 hb40 hb50 hn0 hs010 hs240 hs450; dsimp only [fAt] at *; omega
    have hf_ge : 898 ≤ fAt j := by clear hb00 hb10 hb20 hb40 hb50 hn0 hs010 hs240 hs450; dsimp only [fAt] at *; omega
    have hf_le : fAt j ≤ 1390 := by clear hb00 hb10 hb20 hb40 hb50 hn0 hs010 hs240 hs450; dsimp only [fAt] at *; omega
    have hc_le : 2 * (0 + remc + k * 6) + 3 * fAt j ≤ 4667 := by clear hb00 hb10 hb20 hb40 hb50 hn0 hs010 hs240 hs450; dsimp only [fAt] at *; omega
    clear hclt hhi hhi_le
    -- Step A: pure (f, c) arithmetic
    have hd1 := div_affine_eq (d := 2) (by decide) (A := 4667 - (0 + remc + k * 6) - 3 * fAt j)
      (B := 4667 - cb - 3 * fb) (s := -(18 * (j : ℤ) + 3 * k))
      (by clear hb00 hb10 hb20 hb40 hb50 hn0 hs010 hs240 hs450; dsimp only [fAt, fb, cb] at *; omega)
    have hle_b1a : (4667 - (0 + remc + k * 6) - 3 * fAt j) / 2 ≤ 28666 + 2 * r + 3 * (0 + remc + k * 6) + 4 * fAt j := by
      clear hb00 hb10 hb20 hb40 hb50 hn0 hs010 hs240 hs450 hd1; dsimp only [fAt] at *; omega
    have hle_b1b : (4667 - cb - 3 * fb) / 2 ≤ 28666 + 2 * r + 3 * cb + 4 * fb := by
      clear hb00 hb10 hb20 hb40 hb50 hn0 hs010 hs240 hs450 hd1; dsimp only [fb, cb] at *; omega
    have hd2 := div_affine_eq (d := 3) (by decide) (A := 10724 - r - 4 * (0 + remc + k * 6) - 7 * fAt j)
      (B := 10724 - r - 4 * cb - 7 * fb) (s := -(28 * (j : ℤ) + 8 * k))
      (by clear hb00 hb10 hb20 hb40 hb50 hn0 hs010 hs240 hs450 hd1; dsimp only [fAt, fb, cb] at *; omega)
    have hle_b2a : (10724 - r - 4 * (0 + remc + k * 6) - 7 * fAt j) / 3 ≤ 28666 + 2 * r + 3 * (0 + remc + k * 6) + 4 * fAt j := by
      clear hb00 hb10 hb20 hb40 hb50 hn0 hs010 hs240 hs450 hd1 hd2; dsimp only [fAt] at *; omega
    have hle_b2b : (10724 - r - 4 * cb - 7 * fb) / 3 ≤ 28666 + 2 * r + 3 * cb + 4 * fb := by
      clear hb00 hb10 hb20 hb40 hb50 hn0 hs010 hs240 hs450 hd1 hd2; dsimp only [fb, cb] at *; omega
    have hdn := div_affine_eq (d := 3) (by decide) (A := 4670 - r - (2 * (0 + remc + k * 6) + 3 * fAt j))
      (B := 4670 - r - (2 * cb + 3 * fb)) (s := -(12 * (j : ℤ) + 4 * k))
      (by clear hb00 hb10 hb20 hb40 hb50 hn0 hs010 hs240 hs450 hd1 hd2; dsimp only [fAt, fb, cb] at *; omega)
    have hle_fb1 : 28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2 ≤ b0LoF r fb cb := by
      rw [b0Lo_eq]; clear hb00 hb10 hb20 hb40 hb50 hn0 hs010 hs240 hs450 hd1 hd2 hdn hle_b1a hle_b1b hle_b2a hle_b2b; dsimp only [fb, cb] at *; omega
    have hle_fb4 : b4F r fb cb ≤ 28666 + 2 * r + 3 * cb + 4 * fb - (10724 - r - 4 * cb - 7 * fb) / 3 := by
      rw [b4_eq]; clear hb00 hb10 hb20 hb40 hb50 hn0 hs010 hs240 hs450 hd1 hd2 hdn hle_b1a hle_b1b hle_b2a hle_b2b hle_fb1; dsimp only [fb, cb] at *; omega
    have hle_fb5 : b5F r fb cb ≤ b4F r fb cb := by
      rw [b4_eq, b5_eq]; clear hb00 hb10 hb20 hb40 hb50 hn0 hs010 hs240 hs450 hd1 hd2 hdn hle_b1a hle_b1b hle_b2a hle_b2b hle_fb1 hle_fb4; dsimp only [fb, cb] at *; omega
    -- Step B: pure algebra
    have hb1_le0 := b1_le_b0Lo hr hf_le hcf
    have hb4_le2 := b4_le_b2 (c := 0 + remc + k * 6) hr hf_le (by omega)
    have hb5_le4 := b5_le_b4 (c := 0 + remc + k * 6) hr hf_le (by omega)
    have e0 : (b0LoF r (fAt j) (0 + remc + k * 6) : ℤ) = b00 + 48 * j + 12 * k := by
      rw [hb00, b0Lo_eq, b0Lo_eq]; dsimp only [fb, cb, fAt]; push_cast; ring
    have e1 : (b1F r (fAt j) (0 + remc + k * 6) : ℤ) = b10 + 66 * j + 21 * k := by
      rw [b1_eq hr hf_le hc_le, hb10, Nat.cast_sub hle_b1a, Nat.cast_sub hle_b1b, hd1]
      dsimp only [fAt, fb, cb]; push_cast; ring
    have e2 : (b2F r (fAt j) (0 + remc + k * 6) : ℤ) = b20 + 76 * j + 26 * k := by
      rw [b2_eq hr hf_le hc_le, hb20, Nat.cast_sub hle_b2a, Nat.cast_sub hle_b2b, hd2]
      dsimp only [fAt, fb, cb]; push_cast; ring
    have e4 : (b4F r (fAt j) (0 + remc + k * 6) : ℤ) = b40 + 96 * j + 30 * k := by
      rw [hb40, b4_eq, b4_eq]; dsimp only [fb, cb, fAt]; push_cast; ring
    have e5 : (b5F r (fAt j) (0 + remc + k * 6) : ℤ) = b50 + 120 * j + 42 * k := by
      rw [hb50, b5_eq, b5_eq]; dsimp only [fb, cb, fAt]; push_cast; ring
    have en : (((4670 - r - (2 * (0 + remc + k * 6) + 3 * fAt j)) / 3 : ℕ) : ℤ) = n0 - 12 * j - 4 * k := by
      rw [hdn, hn0]; ring
    have es01 : (kCeilN (b0LoF r (fAt j) (0 + remc + k * 6)) (b1F r (fAt j) (0 + remc + k * 6)) 3 : ℤ) = s010 - 6 * j - 3 * k := by
      rw [kCeilN_eq_div (by decide) hb1_le0,
          div_affine_eq (d := 3) (by decide) (B := b0LoF r fb cb - (28666 + 2 * r + 3 * cb + 4 * fb - (4667 - cb - 3 * fb) / 2) + 2)
            (s := -(6 * (j : ℤ) + 3 * k))
            (by rw [Nat.cast_add, Nat.cast_sub hb1_le0, Nat.cast_add, Nat.cast_sub hle_fb1, ← hb00, ← hb10, e0, e1]; ring),
          hs010]; ring
    have es24 : (kCeilN (b2F r (fAt j) (0 + remc + k * 6)) (b4F r (fAt j) (0 + remc + k * 6)) 2 : ℤ) = s240 - 10 * j - 2 * k := by
      rw [kCeilN_eq_div (by decide) hb4_le2,
          div_affine_eq (d := 2) (by decide) (B := (28666 + 2 * r + 3 * cb + 4 * fb - (10724 - r - 4 * cb - 7 * fb) / 3) - b4F r fb cb + 1)
            (s := -(10 * (j : ℤ) + 2 * k))
            (by rw [Nat.cast_add, Nat.cast_sub hb4_le2, Nat.cast_add, Nat.cast_sub hle_fb4, ← hb20, ← hb40, e2, e4]; ring),
          hs240]; ring
    have es45 : (kCeilN (b4F r (fAt j) (0 + remc + k * 6)) (b5F r (fAt j) (0 + remc + k * 6)) 3 : ℤ) = s450 - 8 * j - 4 * k := by
      rw [kCeilN_eq_div (by decide) hb5_le4,
          div_affine_eq (d := 3) (by decide) (B := b4F r fb cb - b5F r fb cb + 2) (s := -(8 * (j : ℤ) + 4 * k))
            (by rw [Nat.cast_add, Nat.cast_sub hb5_le4, Nat.cast_add, Nat.cast_sub hle_fb5, ← hb40, ← hb50, e4, e5]; ring),
          hs450]; ring
    have hord := R6_ord hr hf_ge hcf hhas4
    exact ⟨e0, e1, e2, e4, e5, en, es01, es24, es45, hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1,
      hord.2.2.2.2.1, hord.2.2.2.2.2.1, hord.2.2.2.2.2.2.1, hord.2.2.2.2.2.2.2.1,
      hord.2.2.2.2.2.2.2.2.1, hord.2.2.2.2.2.2.2.2.2⟩
  clear hb00 hb10 hb20 hb40 hb50 hn0 hs010 hs240 hs450 hfc hhi_le
  unfold evalR6; dsimp only
  refine biCubOn_add (biCubOn_add (biCubOn_add (biCubOn_add
    (poly6_isBiCubOn 3
      (biAff_of_int (b00 - 30000) 48 12 fun j hj k hk => by
        obtain ⟨e0, _, _, _, _, _, _, _, _, h0, _⟩ := hpts j hj k hk
        simp only [Nat.sub_eq, nat_div_eq]; rw [Nat.cast_sub h0]; push_cast; linarith)
      (biAff_of_int s010 (-6) (-3) fun j hj k hk => by
        obtain ⟨_, _, _, _, _, _, es01, _⟩ := hpts j hj k hk; linarith))
    (poly6_isBiCubOn 6
      (biAff_of_int (b10 + 6 * s010 - 30000) 30 3 fun j hj k hk => by
        obtain ⟨_, e1, _, _, _, _, es01, _, _, _, _, _, _, _, _, h6, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h6]; push_cast; linarith)
      (biAff_of_int (b10 - b20 - s010) (-4) (-2) fun j hj k hk => by
        obtain ⟨_, e1, e2, _, _, _, es01, _, _, _, h1, h2, _⟩ := hpts j hj k hk
        simp only [Nat.sub_eq, nat_div_eq]; rw [Nat.cast_sub h2, Nat.cast_sub h1]; linarith)))
    (poly6_isBiCubOn 7
      (biAff_of_int (b20 + 7 * (b10 - b20) - 30000) 6 (-9) fun j hj k hk => by
        obtain ⟨_, e1, e2, _, _, _, _, _, _, _, h1, _, _, _, _, _, h7, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h7]; push_cast; rw [Nat.cast_sub h1]; linarith)
      (biAff_of_int (s240 - (b10 - b20)) 0 3 fun j hj k hk => by
        obtain ⟨_, e1, e2, _, _, _, _, es24, _, _, h1, _, h3, _⟩ := hpts j hj k hk
        simp only [Nat.sub_eq, nat_div_eq]; rw [Nat.cast_sub h3, Nat.cast_sub h1]; linarith)))
    (poly6_isBiCubOn 9
      (biAff_of_int (b40 + 9 * s240 - 30000) 6 12 fun j hj k hk => by
        obtain ⟨_, _, _, e4, _, _, _, es24, _, _, _, _, _, _, _, _, _, h8, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h8]; push_cast; linarith)
      (biAff_of_int (s450 - s240) 2 (-2) fun j hj k hk => by
        obtain ⟨_, _, _, _, _, _, _, es24, es45, _, _, _, _, h4, _⟩ := hpts j hj k hk
        simp only [Nat.sub_eq, nat_div_eq]; rw [Nat.cast_sub h4]; linarith)))
    (poly6_isBiCubOn 12
      (biAff_of_int (b50 + 12 * s450 - 30000) 24 (-6) fun j hj k hk => by
        obtain ⟨_, _, _, _, e5, _, _, _, es45, _, _, _, _, _, _, _, _, _, h9⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h9]; push_cast; linarith)
      (biAff_of_int (n0 - s450) (-4) 0 fun j hj k hk => by
        obtain ⟨_, _, _, _, _, en, _, _, es45, _, _, _, _, _, h5, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h5]; linarith))

private theorem R7_bicub {r : ℕ} (hr : r < 3) (remf : ℕ) (hfl : 1232 + remf < 1382)
    (remc : ℕ) (hremc : remc < 3) :
    let nf := (1382 - (1232 + remf) + 5) / 6
    let fAt := fun j => 1232 + remf + j * 6
    IsBiCubOn nf (fun j => (c4HiF r (fAt j) - (1396 - fAt j) + (2 - remc)) / 3)
      (fun j k => evalR7 r (fAt j) (1396 - fAt j + remc + k * 3)) := by
  intro nf fAt
  have hfc := fc_affine (f0 := 1232) (f1 := 1382) (fstep := 6) (cstep := 3) (by decide) (by decide)
    (loF := fun f => 1396 - f) (hiF := c4HiF r) (slo := -6) (fun f _ hff => by omega) remf hfl remc hremc
  let fb := 1232 + remf; let cb := 1396 - fb + remc
  obtain ⟨b00, hb00⟩ : ∃ x : ℤ, x = (b0HiF r fb cb : ℕ) := ⟨_, rfl⟩
  obtain ⟨b20, hb20⟩ : ∃ x : ℤ, x = ((28666 + 2 * r + 3 * cb + 4 * fb - (10724 - r - 4 * cb - 7 * fb) / 3 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨b40, hb40⟩ : ∃ x : ℤ, x = (b4F r fb cb : ℕ) := ⟨_, rfl⟩
  obtain ⟨b50, hb50⟩ : ∃ x : ℤ, x = (b5F r fb cb : ℕ) := ⟨_, rfl⟩
  obtain ⟨n0, hn0⟩ : ∃ x : ℤ, x = ((4670 - r - (2 * cb + 3 * fb)) / 3 : ℕ) := ⟨_, rfl⟩
  obtain ⟨s020, hs020⟩ : ∃ x : ℤ, x = ((b0HiF r fb cb - (28666 + 2 * r + 3 * cb + 4 * fb - (10724 - r - 4 * cb - 7 * fb) / 3) + 3) / 4 : ℕ) := ⟨_, rfl⟩
  obtain ⟨s240, hs240⟩ : ∃ x : ℤ, x = (((28666 + 2 * r + 3 * cb + 4 * fb - (10724 - r - 4 * cb - 7 * fb) / 3) - b4F r fb cb + 1) / 2 : ℕ) := ⟨_, rfl⟩
  obtain ⟨s450, hs450⟩ : ∃ x : ℤ, x = ((b4F r fb cb - b5F r fb cb + 2) / 3 : ℕ) := ⟨_, rfl⟩
  have hpts (j : ℕ) (hj : j < nf) (k : ℕ)
      (hk : k < (c4HiF r (fAt j) - (1396 - fAt j) + (2 - remc)) / 3) :
      let f := fAt j; let c := 1396 - fAt j + remc + k * 3
      (b0HiF r f c : ℤ) = b00 + 12 * j + 9 * k ∧
      (b2F r f c : ℤ) = b20 + 12 * j + 13 * k ∧
      (b4F r f c : ℤ) = b40 + 18 * j + 15 * k ∧
      (b5F r f c : ℤ) = b50 + 18 * j + 21 * k ∧
      (((4670 - r - (2 * c + 3 * f)) / 3 : ℕ) : ℤ) = n0 - 2 * j - 2 * k ∧
      (kCeilN (b0HiF r f c) (b2F r f c) 4 : ℤ) = s020 - k ∧
      (kCeilN (b2F r f c) (b4F r f c) 2 : ℤ) = s240 - 3 * j - k ∧
      (kCeilN (b4F r f c) (b5F r f c) 3 : ℤ) = s450 - 2 * k ∧
      (30000 ≤ b0HiF r f c) ∧
      (kCeilN (b0HiF r f c) (b2F r f c) 4 ≤ kCeilN (b2F r f c) (b4F r f c) 2) ∧
      (kCeilN (b2F r f c) (b4F r f c) 2 ≤ kCeilN (b4F r f c) (b5F r f c) 3) ∧
      (kCeilN (b4F r f c) (b5F r f c) 3 ≤ (4670 - r - (2 * c + 3 * f)) / 3) ∧
      (30000 ≤ b2F r f c + 7 * kCeilN (b0HiF r f c) (b2F r f c) 4) ∧
      (30000 ≤ b4F r f c + 9 * kCeilN (b2F r f c) (b4F r f c) 2) ∧
      (30000 ≤ b5F r f c + 12 * kCeilN (b4F r f c) (b5F r f c) 3) := by
    obtain ⟨_, hfj, _, hclt, hfeq, hceq⟩ := hfc j hj k hk
    clear hfc hj hk
    have hhas4 : 2 * (1396 - fAt j + remc + k * 3) + r + 895 < fAt j := by
      unfold c4HiF at hclt; simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq] at hclt
      clear hb00 hb20 hb40 hb50 hn0 hs020 hs240 hs450; dsimp only [fAt] at *; omega
    clear hclt
    have hf81 : fAt j ≤ 1381 := by clear hb00 hb20 hb40 hb50 hn0 hs020 hs240 hs450; dsimp only [fAt] at *; omega
    have hcf1 : 1396 ≤ (1396 - fAt j + remc + k * 3) + fAt j := by clear hb00 hb20 hb40 hb50 hn0 hs020 hs240 hs450; dsimp only [fAt] at *; omega
    have hcf7 : 1396 - fAt j + remc + k * 3 + fAt j ≤ 1636 := by clear hb00 hb20 hb40 hb50 hn0 hs020 hs240 hs450; dsimp only [fAt] at *; omega
    have hf_le : fAt j ≤ 1390 := by omega
    have hc_le : 2 * (1396 - fAt j + remc + k * 3) + 3 * fAt j ≤ 4667 := by clear hb00 hb20 hb40 hb50 hn0 hs020 hs240 hs450; dsimp only [fAt] at *; omega
    -- Step A: pure (f, c) arithmetic
    have hd2 := div_affine_eq (d := 3) (by decide) (A := 10724 - r - 4 * (1396 - fAt j + remc + k * 3) - 7 * fAt j)
      (B := 10724 - r - 4 * cb - 7 * fb) (s := -(6 * (j : ℤ) + 4 * k))
      (by clear hb00 hb20 hb40 hb50 hn0 hs020 hs240 hs450; dsimp only [fAt, fb, cb] at *; omega)
    have hle_b2a : (10724 - r - 4 * (1396 - fAt j + remc + k * 3) - 7 * fAt j) / 3 ≤ 28666 + 2 * r + 3 * (1396 - fAt j + remc + k * 3) + 4 * fAt j := by
      clear hb00 hb20 hb40 hb50 hn0 hs020 hs240 hs450 hd2; dsimp only [fAt] at *; omega
    have hle_b2b : (10724 - r - 4 * cb - 7 * fb) / 3 ≤ 28666 + 2 * r + 3 * cb + 4 * fb := by
      clear hb00 hb20 hb40 hb50 hn0 hs020 hs240 hs450 hd2; dsimp only [fb, cb] at *; omega
    have hdn := div_affine_eq (d := 3) (by decide) (A := 4670 - r - (2 * (1396 - fAt j + remc + k * 3) + 3 * fAt j))
      (B := 4670 - r - (2 * cb + 3 * fb)) (s := -(2 * (j : ℤ) + 2 * k))
      (by clear hb00 hb20 hb40 hb50 hn0 hs020 hs240 hs450 hd2; dsimp only [fAt, fb, cb] at *; omega)
    have hle_fb2 : 28666 + 2 * r + 3 * cb + 4 * fb - (10724 - r - 4 * cb - 7 * fb) / 3 ≤ b0HiF r fb cb := by
      rw [b0Hi_eq]; clear hb00 hb20 hb40 hb50 hn0 hs020 hs240 hs450 hd2 hdn; dsimp only [fb, cb] at *; omega
    have hle_fb4 : b4F r fb cb ≤ 28666 + 2 * r + 3 * cb + 4 * fb - (10724 - r - 4 * cb - 7 * fb) / 3 := by
      rw [b4_eq]; clear hb00 hb20 hb40 hb50 hn0 hs020 hs240 hs450 hd2 hdn; dsimp only [fb, cb] at *; omega
    have hle_fb5 : b5F r fb cb ≤ b4F r fb cb := by rw [b4_eq, b5_eq]; clear hb00 hb20 hb40 hb50 hn0 hs020 hs240 hs450 hd2 hdn; dsimp only [fb, cb] at *; omega
    -- Step B: pure algebra
    have hb2_le0 := b2_le_b0Hi hr hf_le hcf7
    have hb4_le2 := b4_le_b2 hr hf_le hcf7
    have hb5_le4 := b5_le_b4 hr hf_le hcf7
    have e0 : (b0HiF r (fAt j) (1396 - fAt j + remc + k * 3) : ℤ) = b00 + 12 * j + 9 * k := by
      rw [hb00, b0Hi_eq, b0Hi_eq]; dsimp only [fb, cb, fAt] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination 5 * hfeq + 3 * hceq
    have e2 : (b2F r (fAt j) (1396 - fAt j + remc + k * 3) : ℤ) = b20 + 12 * j + 13 * k := by
      rw [b2_eq hr hf_le hc_le, hb20, Nat.cast_sub hle_b2a, Nat.cast_sub hle_b2b, hd2]
      dsimp only [fAt, fb, cb] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination 3 * hceq + 4 * hfeq
    have e4 : (b4F r (fAt j) (1396 - fAt j + remc + k * 3) : ℤ) = b40 + 18 * j + 15 * k := by
      rw [hb40, b4_eq, b4_eq]; dsimp only [fb, cb, fAt] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination 8 * hfeq + 5 * hceq
    have e5 : (b5F r (fAt j) (1396 - fAt j + remc + k * 3) : ℤ) = b50 + 18 * j + 21 * k := by
      rw [hb50, b5_eq, b5_eq]; dsimp only [fb, cb, fAt] at hfeq hceq ⊢; push_cast at hfeq hceq ⊢; linear_combination 10 * hfeq + 7 * hceq
    have en : (((4670 - r - (2 * (1396 - fAt j + remc + k * 3) + 3 * fAt j)) / 3 : ℕ) : ℤ) = n0 - 2 * j - 2 * k := by
      rw [hdn, hn0]; ring
    have es02 : (kCeilN (b0HiF r (fAt j) (1396 - fAt j + remc + k * 3)) (b2F r (fAt j) (1396 - fAt j + remc + k * 3)) 4 : ℤ) = s020 - k := by
      rw [kCeilN_eq_div (by decide) hb2_le0,
          div_affine_eq (d := 4) (by decide) (B := b0HiF r fb cb - (28666 + 2 * r + 3 * cb + 4 * fb - (10724 - r - 4 * cb - 7 * fb) / 3) + 3)
            (s := -(k : ℤ))
            (by rw [Nat.cast_add, Nat.cast_sub hb2_le0, Nat.cast_add, Nat.cast_sub hle_fb2, ← hb00, ← hb20, e0, e2]; ring),
          hs020]; ring
    have es24 : (kCeilN (b2F r (fAt j) (1396 - fAt j + remc + k * 3)) (b4F r (fAt j) (1396 - fAt j + remc + k * 3)) 2 : ℤ) = s240 - 3 * j - k := by
      rw [kCeilN_eq_div (by decide) hb4_le2,
          div_affine_eq (d := 2) (by decide) (B := (28666 + 2 * r + 3 * cb + 4 * fb - (10724 - r - 4 * cb - 7 * fb) / 3) - b4F r fb cb + 1)
            (s := -(3 * (j : ℤ) + k))
            (by rw [Nat.cast_add, Nat.cast_sub hb4_le2, Nat.cast_add, Nat.cast_sub hle_fb4, ← hb20, ← hb40, e2, e4]; ring),
          hs240]; ring
    have es45 : (kCeilN (b4F r (fAt j) (1396 - fAt j + remc + k * 3)) (b5F r (fAt j) (1396 - fAt j + remc + k * 3)) 3 : ℤ) = s450 - 2 * k := by
      rw [kCeilN_eq_div (by decide) hb5_le4,
          div_affine_eq (d := 3) (by decide) (B := b4F r fb cb - b5F r fb cb + 2) (s := -(2 * (k : ℤ)))
            (by rw [Nat.cast_add, Nat.cast_sub hb5_le4, Nat.cast_add, Nat.cast_sub hle_fb5, ← hb40, ← hb50, e4, e5]; ring),
          hs450]; ring
    have hord := R7_ord hr hf81 hcf1 hhas4
    exact ⟨e0, e2, e4, e5, en, es02, es24, es45, hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1,
      hord.2.2.2.2.1, hord.2.2.2.2.2.1, hord.2.2.2.2.2.2⟩
  clear hb00 hb20 hb40 hb50 hn0 hs020 hs240 hs450 hfc
  unfold evalR7; dsimp only
  refine biCubOn_add (biCubOn_add (biCubOn_add
    (poly6_isBiCubOn 3
      (biAff_of_int (b00 - 30000) 12 9 fun j hj k hk => by
        obtain ⟨e0, _, _, _, _, _, _, _, h0, _⟩ := hpts j hj k hk
        simp only [Nat.sub_eq, nat_div_eq]; rw [Nat.cast_sub h0]; push_cast; linarith)
      (biAff_of_int s020 0 (-1) fun j hj k hk => by
        obtain ⟨_, _, _, _, _, es02, _⟩ := hpts j hj k hk; linarith))
    (poly6_isBiCubOn 7
      (biAff_of_int (b20 + 7 * s020 - 30000) 12 6 fun j hj k hk => by
        obtain ⟨_, e2, _, _, _, es02, _, _, _, _, _, _, h4, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h4]; push_cast; linarith)
      (biAff_of_int (s240 - s020) (-3) 0 fun j hj k hk => by
        obtain ⟨_, _, _, _, _, es02, es24, _, _, h1, _⟩ := hpts j hj k hk
        simp only [Nat.sub_eq, nat_div_eq]; rw [Nat.cast_sub h1]; linarith)))
    (poly6_isBiCubOn 9
      (biAff_of_int (b40 + 9 * s240 - 30000) (-9) 6 fun j hj k hk => by
        obtain ⟨_, _, e4, _, _, _, es24, _, _, _, _, _, _, h5, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h5]; push_cast; linarith)
      (biAff_of_int (s450 - s240) 3 (-1) fun j hj k hk => by
        obtain ⟨_, _, _, _, _, _, es24, es45, _, _, h2, _⟩ := hpts j hj k hk
        simp only [Nat.sub_eq, nat_div_eq]; rw [Nat.cast_sub h2]; linarith)))
    (poly6_isBiCubOn 12
      (biAff_of_int (b50 + 12 * s450 - 30000) 18 (-3) fun j hj k hk => by
        obtain ⟨_, _, _, e5, _, _, _, es45, _, _, _, _, _, _, h6⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h6]; push_cast; linarith)
      (biAff_of_int (n0 - s450) (-2) 0 fun j hj k hk => by
        obtain ⟨_, _, _, _, en, _, _, es45, _, _, _, h3, _⟩ := hpts j hj k hk
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; rw [Nat.cast_sub h3]; linarith))

private theorem cEndF_add12 (f : ℕ) (hf : f + 12 < 1391) : cEndF (f + 12) + 18 = cEndF f := by
  unfold cEndF cmaxF; simp only [Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega
private theorem c4HiF_add12 (r f : ℕ) (hr : r < 3) (hf0 : 898 ≤ f) : c4HiF r (f + 12) = c4HiF r f + 6 := by
  unfold c4HiF; simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq]; omega
private theorem c4HiF_add6 (r f : ℕ) (hr : r < 3) (hf0 : 1232 ≤ f) : c4HiF r (f + 6) = c4HiF r f + 3 := by
  unfold c4HiF; simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq]; omega
private theorem cNo4F_add12 (f : ℕ) (hf0 : 898 ≤ f) : cNo4F (f + 12) = cNo4F f + 6 := by
  unfold cNo4F; simp only [Nat.sub_eq, nat_div_eq]; omega
private theorem cClipF_add12 (r f : ℕ) (hr : r < 3) (hf : f + 12 < 333) : cClipF r (f + 12) + 24 = cClipF r f := by
  unfold cClipF; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega

-- POS7 f-band definitions (matching `verify_fband_exact.cpp` 100% verbatim!)
def posSeam (r f0 f1 : ℕ) (loF hiF : ℕ → ℕ) : ℕ :=
  sumLin (fun f => sumLin (evalPosGen r f) (loF f) (hiF f)) f0 f1

def posRows (r f0 f1 : ℕ) : ℕ :=
  sumLin (fun f => sumLin (evalPosGen r f) 0 (cmaxF f)) f0 f1

def posBand1 (r : ℕ) : ℕ :=
  let t1 := trap 0 333 12 12 (fun _ => 0) (cClipF r) (evalR1 r)
  let t2 := trap 0 333 12 12 (cClipF r) (fun f => Nat.sub 893 f) (evalR2 r)
  let s1 := posSeam r 0 333 (fun f => Nat.sub 893 f) (fun f => Nat.sub 898 f)
  let t3 := trap 0 333 12 6 (fun f => Nat.sub 898 f) (fun f => Nat.sub 1389 f) (evalR3 r)
  let s2 := posSeam r 0 333 (fun f => Nat.sub 1389 f) (fun f => Nat.sub 1396 f)
  let t4 := trap 0 333 12 6 (fun f => Nat.sub 1396 f) (fun f => Nat.sub 1633 f) (evalR4 r)
  let s3 := posSeam r 0 333 (fun f => Nat.sub 1633 f) (fun f => Nat.sub 1640 f)
  let t5 := trap 0 333 12 6 (fun f => Nat.sub 1640 f) cEndF (evalR5 r)
  let s4 := posSeam r 0 333 cEndF cmaxF
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add t1 t2) s1) t3) s2) t4) s3) t5) s4

def posBand2 (r : ℕ) : ℕ :=
  let t2 := trap 334 893 12 12 (fun _ => 0) (fun f => Nat.sub 893 f) (evalR2 r)
  let s1 := posSeam r 334 893 (fun f => Nat.sub 893 f) (fun f => Nat.sub 898 f)
  let t3 := trap 334 893 12 6 (fun f => Nat.sub 898 f) (fun f => Nat.sub 1389 f) (evalR3 r)
  let s2 := posSeam r 334 893 (fun f => Nat.sub 1389 f) (fun f => Nat.sub 1396 f)
  let t4 := trap 334 893 12 6 (fun f => Nat.sub 1396 f) (fun f => Nat.sub 1633 f) (evalR4 r)
  let s3 := posSeam r 334 893 (fun f => Nat.sub 1633 f) (fun f => Nat.sub 1640 f)
  let t5 := trap 334 893 12 6 (fun f => Nat.sub 1640 f) cEndF (evalR5 r)
  let s4 := posSeam r 334 893 cEndF cmaxF
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add t2 s1) t3) s2) t4) s3) t5) s4

def posBand3 (r : ℕ) : ℕ :=
  let t6 := trap 898 1222 12 6 (fun _ => 0) (c4HiF r) (evalR6 r)
  let s0 := posSeam r 898 1222 (c4HiF r) cNo4F
  let t3 := trap 898 1222 12 6 cNo4F (fun f => Nat.sub 1389 f) (evalR3 r)
  let s2 := posSeam r 898 1222 (fun f => Nat.sub 1389 f) (fun f => Nat.sub 1396 f)
  let t4 := trap 898 1222 12 6 (fun f => Nat.sub 1396 f) (fun f => Nat.sub 1633 f) (evalR4 r)
  let s3 := posSeam r 898 1222 (fun f => Nat.sub 1633 f) (fun f => Nat.sub 1640 f)
  let t5 := trap 898 1222 12 6 (fun f => Nat.sub 1640 f) cEndF (evalR5 r)
  let s4 := posSeam r 898 1222 cEndF cmaxF
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add t6 s0) t3) s2) t4) s3) t5) s4

def posBand4 (r : ℕ) : ℕ :=
  let t6 := trap 1232 1382 12 6 (fun _ => 0) (fun f => Nat.sub 1389 f) (evalR6 r)
  let s1 := posSeam r 1232 1382 (fun f => Nat.sub 1389 f) (fun f => Nat.sub 1396 f)
  let t7 := trap 1232 1382 6 3 (fun f => Nat.sub 1396 f) (c4HiF r) (evalR7 r)
  let s2 := posSeam r 1232 1382 (c4HiF r) cNo4F
  let t4 := trap 1232 1382 12 6 cNo4F (fun f => Nat.sub 1633 f) (evalR4 r)
  let s3 := posSeam r 1232 1382 (fun f => Nat.sub 1633 f) (fun f => Nat.sub 1640 f)
  let t5 := trap 1232 1382 12 6 (fun f => Nat.sub 1640 f) cEndF (evalR5 r)
  let s4 := posSeam r 1232 1382 cEndF cmaxF
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add t6 s1) t7) s2) t4) s3) t5) s4

def posTotalR (r : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    (posBand1 r) (posRows r 333 334)) (posBand2 r)) (posRows r 893 898))
    (posBand3 r)) (posRows r 1222 1232)) (posBand4 r)) (posRows r 1382 1391)

private theorem posSeam_eq (r f0 f1 : ℕ) (loF hiF : ℕ → ℕ) :
    posSeam r f0 f1 loF hiF = ∑ f ∈ Ico f0 f1, ∑ c ∈ Ico (loF f) (hiF f), evalPosGen r f c := by
  unfold posSeam; rw [sumLin_eq]; exact sum_congr rfl fun f _ => sumLin_eq _ _ _

private theorem posRows_eq (r f0 f1 : ℕ) :
    posRows r f0 f1 = ∑ f ∈ Ico f0 f1, ∑ c ∈ range (cmaxF f), evalPosGen r f c := by
  unfold posRows; rw [sumLin_eq]; exact sum_congr rfl fun f _ => by rw [sumLin_eq, range_eq_Ico]

private theorem posBand1_eq {r : ℕ} (hr : r < 3) :
    posBand1 r = ∑ f ∈ Ico 0 333, ∑ c ∈ range (cmaxF f), evalPosGen r f c := by
  unfold posBand1; dsimp only; simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq]
  have h1 := trap_eq_lin 0 333 12 12 (by decide) (by decide) (fun _ => 0) (cClipF r) (evalPosGen r) (evalR1 r) 0 (-2)
    (fun _ _ _ => Nat.zero_le _) (fun _ _ _ => by simp)
    (fun f _ hff => by have := cClipF_add12 r f hr (by omega); omega)
    (fun f _ hff c _ hc => evalPosGen_eq_R1 hr (by omega) (by unfold cClipF at hc; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq] at hc; omega) hc)
    (fun remf _ hfl remc hremc => R1_bicub hr remf hfl remc hremc)
  have h2 := trap_eq_lin 0 333 12 12 (by decide) (by decide) (cClipF r) (fun f => 893 - f) (evalPosGen r) (evalR2 r) (-24) 1
    (fun f _ hff => by unfold cClipF; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
    (fun f _ hff => by have := cClipF_add12 r f hr (by omega); omega)
    (fun f _ hff => by have := cClipF_add12 r f hr (by omega); have hle : cClipF r f ≤ 893 - f := (by unfold cClipF; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega); omega)
    (fun f _ hff c hc1 hc2 => evalPosGen_eq_R2 hr (by omega) (by omega) (by unfold cClipF at hc1; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq] at hc1; omega))
    (fun remf _ hfl remc hremc => R2_bicub hr (by decide) (loF := cClipF r) (Or.inl rfl)
      (fun f _ hff => by unfold cClipF; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
      (fun f _ hff => by have := cClipF_add12 r f hr (by omega); omega) remf hfl remc hremc)
  have h3 := trap_eq_lin 0 333 12 6 (by decide) (by decide) (fun f => 898 - f) (fun f => 1389 - f) (evalPosGen r) (evalR3 r) (-12) 0
    (fun f _ hff => by omega) (fun f _ hff => by omega) (fun f _ hff => by omega)
    (fun f _ hff c hc1 hc2 => evalPosGen_eq_R3 hr (by omega) (by omega) (by omega) (by omega))
    (fun remf _ hfl remc hremc => R3_bicub hr (by decide) (loF := fun f => 898 - f) (Or.inl rfl) (fun f _ hff => by omega) (fun f _ hff => by omega) remf hfl remc hremc)
  have h4 := trap_eq_lin 0 333 12 6 (by decide) (by decide) (fun f => 1396 - f) (fun f => 1633 - f) (evalPosGen r) (evalR4 r) (-12) 0
    (fun f _ hff => by omega) (fun f _ hff => by omega) (fun f _ hff => by omega)
    (fun f _ hff c hc1 hc2 => evalPosGen_eq_R4 hr (by omega) (by omega) (by omega) (by omega))
    (fun remf _ hfl remc hremc => R4_bicub hr (by decide) (loF := fun f => 1396 - f) (Or.inl rfl) (fun f _ hff => by omega) (fun f _ hff => by omega) remf hfl remc hremc)
  have h5 := trap_eq_lin 0 333 12 6 (by decide) (by decide) (fun f => 1640 - f) cEndF (evalPosGen r) (evalR5 r) (-12) (-1)
    (fun f _ hff => by unfold cEndF cmaxF; simp only [Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
    (fun f _ hff => by omega)
    (fun f _ hff => by have := cEndF_add12 f (by omega); have hle : 1640 - (f + 12) ≤ cEndF (f + 12) := (by unfold cEndF cmaxF; simp only [Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega); omega)
    (fun f _ hff c hc1 hc2 => evalPosGen_eq_R5 hr (by omega) (by omega) hc2)
    (fun remf _ hfl remc hremc => R5_bicub hr (by decide) remf hfl remc hremc)
  rw [h1, h2, h3, h4, h5, posSeam_eq, posSeam_eq, posSeam_eq, posSeam_eq]
  simp_rw [← sum_add_distrib]
  refine sum_congr rfl fun f hf => ?_
  have hf1 := (mem_Ico.mp hf).2
  have hbds : 0 ≤ cClipF r f ∧ cClipF r f ≤ 893 - f ∧ 893 - f ≤ 898 - f ∧
      898 - f ≤ 1389 - f ∧ 1389 - f ≤ 1396 - f ∧ 1396 - f ≤ 1633 - f ∧
      1633 - f ≤ 1640 - f ∧ 1640 - f ≤ cEndF f ∧ cEndF f ≤ cmaxF f := by
    unfold cClipF cEndF cmaxF; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega
  rw [range_eq_Ico,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ cEndF f) hbds.2.2.2.2.2.2.2.2,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ 1640 - f) hbds.2.2.2.2.2.2.2.1,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ 1633 - f) hbds.2.2.2.2.2.2.1,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ 1396 - f) hbds.2.2.2.2.2.1,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ 1389 - f) hbds.2.2.2.2.1,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ 898 - f) hbds.2.2.2.1,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ 893 - f) hbds.2.2.1,
    ← sum_Ico_consecutive _ hbds.1 hbds.2.1]

private theorem posBand2_eq {r : ℕ} (hr : r < 3) :
    posBand2 r = ∑ f ∈ Ico 334 893, ∑ c ∈ range (cmaxF f), evalPosGen r f c := by
  unfold posBand2; dsimp only; simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq]
  have h2 := trap_eq_lin 334 893 12 12 (by decide) (by decide) (fun _ => 0) (fun f => 893 - f) (evalPosGen r) (evalR2 r) 0 (-1)
    (fun _ _ _ => Nat.zero_le _) (fun _ _ _ => by simp) (fun f _ hff => by omega)
    (fun f hf0 hff c _ hc => evalPosGen_eq_R2 hr (by omega) (by omega) (by omega))
    (fun remf _ hfl remc hremc => R2_bicub hr le_rfl (loF := fun _ => 0) (Or.inr rfl)
      (fun f hf0 hff => by omega) (fun _ _ _ => by simp) remf hfl remc hremc)
  have h3 := trap_eq_lin 334 893 12 6 (by decide) (by decide) (fun f => 898 - f) (fun f => 1389 - f) (evalPosGen r) (evalR3 r) (-12) 0
    (fun f _ hff => by omega) (fun f _ hff => by omega) (fun f _ hff => by omega)
    (fun f _ hff c hc1 hc2 => evalPosGen_eq_R3 hr (by omega) (by omega) (by omega) (by omega))
    (fun remf _ hfl remc hremc => R3_bicub hr (by decide) (loF := fun f => 898 - f) (Or.inl rfl) (fun f _ hff => by omega) (fun f _ hff => by omega) remf hfl remc hremc)
  have h4 := trap_eq_lin 334 893 12 6 (by decide) (by decide) (fun f => 1396 - f) (fun f => 1633 - f) (evalPosGen r) (evalR4 r) (-12) 0
    (fun f _ hff => by omega) (fun f _ hff => by omega) (fun f _ hff => by omega)
    (fun f _ hff c hc1 hc2 => evalPosGen_eq_R4 hr (by omega) (by omega) (by omega) (by omega))
    (fun remf _ hfl remc hremc => R4_bicub hr (by decide) (loF := fun f => 1396 - f) (Or.inl rfl) (fun f _ hff => by omega) (fun f _ hff => by omega) remf hfl remc hremc)
  have h5 := trap_eq_lin 334 893 12 6 (by decide) (by decide) (fun f => 1640 - f) cEndF (evalPosGen r) (evalR5 r) (-12) (-1)
    (fun f _ hff => by unfold cEndF cmaxF; simp only [Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
    (fun f _ hff => by omega)
    (fun f _ hff => by have := cEndF_add12 f (by omega); have hle : 1640 - (f + 12) ≤ cEndF (f + 12) := (by unfold cEndF cmaxF; simp only [Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega); omega)
    (fun f _ hff c hc1 hc2 => evalPosGen_eq_R5 hr (by omega) (by omega) hc2)
    (fun remf _ hfl remc hremc => R5_bicub hr (by decide) remf hfl remc hremc)
  rw [h2, h3, h4, h5, posSeam_eq, posSeam_eq, posSeam_eq, posSeam_eq]
  simp_rw [← sum_add_distrib]
  refine sum_congr rfl fun f hf => ?_
  obtain ⟨hf0, hf1⟩ := mem_Ico.mp hf
  have hbds : 0 ≤ 893 - f ∧ 893 - f ≤ 898 - f ∧ 898 - f ≤ 1389 - f ∧
      1389 - f ≤ 1396 - f ∧ 1396 - f ≤ 1633 - f ∧ 1633 - f ≤ 1640 - f ∧
      1640 - f ≤ cEndF f ∧ cEndF f ≤ cmaxF f := by
    unfold cEndF cmaxF; simp only [Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega
  rw [range_eq_Ico,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ cEndF f) hbds.2.2.2.2.2.2.2,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ 1640 - f) hbds.2.2.2.2.2.2.1,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ 1633 - f) hbds.2.2.2.2.2.1,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ 1396 - f) hbds.2.2.2.2.1,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ 1389 - f) hbds.2.2.2.1,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ 898 - f) hbds.2.2.1,
    ← sum_Ico_consecutive _ hbds.1 hbds.2.1]

private theorem posBand3_eq {r : ℕ} (hr : r < 3) :
    posBand3 r = ∑ f ∈ Ico 898 1222, ∑ c ∈ range (cmaxF f), evalPosGen r f c := by
  unfold posBand3; dsimp only; simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq]
  have h6 := trap_eq_lin 898 1222 12 6 (by decide) (by decide) (fun _ => 0) (c4HiF r) (evalPosGen r) (evalR6 r) 0 1
    (fun _ _ _ => Nat.zero_le _) (fun _ _ _ => by simp)
    (fun f hf0 hff => by have := c4HiF_add12 r f hr hf0; omega)
    (fun f hf0 hff c _ hc => evalPosGen_eq_R6 hr (by omega) hf0
      (by unfold c4HiF at hc; simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq] at hc; omega)
      (by unfold c4HiF at hc; simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq] at hc; omega))
    (fun remf _ hfl remc hremc => R6_bicub hr le_rfl (by decide)
      (fun f hf0 hff => ⟨le_rfl, by unfold c4HiF; simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq]; omega⟩) remf hfl remc hremc)
  have h3 := trap_eq_lin 898 1222 12 6 (by decide) (by decide) cNo4F (fun f => 1389 - f) (evalPosGen r) (evalR3 r) 6 (-3)
    (fun f hf0 hff => by unfold cNo4F; simp only [Nat.sub_eq, nat_div_eq]; omega)
    (fun f hf0 hff => by have := cNo4F_add12 f hf0; omega)
    (fun f hf0 hff => by have := cNo4F_add12 f hf0; have hle : cNo4F (f + 12) ≤ 1389 - (f + 12) := (by unfold cNo4F; simp only [Nat.sub_eq, nat_div_eq]; omega); omega)
    (fun f hf0 hff c hc1 hc2 => evalPosGen_eq_R3 hr (by omega) (by omega) (by omega) (by unfold cNo4F at hc1; simp only [Nat.sub_eq, nat_div_eq] at hc1; omega))
    (fun remf _ hfl remc hremc => R3_bicub hr le_rfl (loF := cNo4F) (Or.inr rfl)
      (fun f hf0 hff => by unfold cNo4F; simp only [Nat.sub_eq, nat_div_eq]; omega)
      (fun f hf0 hff => by have := cNo4F_add12 f hf0; omega) remf hfl remc hremc)
  have h4 := trap_eq_lin 898 1222 12 6 (by decide) (by decide) (fun f => 1396 - f) (fun f => 1633 - f) (evalPosGen r) (evalR4 r) (-12) 0
    (fun f _ hff => by omega) (fun f _ hff => by omega) (fun f _ hff => by omega)
    (fun f _ hff c hc1 hc2 => evalPosGen_eq_R4 hr (by omega) (by omega) (by omega) (by omega))
    (fun remf _ hfl remc hremc => R4_bicub hr (by decide) (loF := fun f => 1396 - f) (Or.inl rfl) (fun f _ hff => by omega) (fun f _ hff => by omega) remf hfl remc hremc)
  have h5 := trap_eq_lin 898 1222 12 6 (by decide) (by decide) (fun f => 1640 - f) cEndF (evalPosGen r) (evalR5 r) (-12) (-1)
    (fun f _ hff => by unfold cEndF cmaxF; simp only [Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
    (fun f _ hff => by omega)
    (fun f _ hff => by have := cEndF_add12 f (by omega); have hle : 1640 - (f + 12) ≤ cEndF (f + 12) := (by unfold cEndF cmaxF; simp only [Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega); omega)
    (fun f _ hff c hc1 hc2 => evalPosGen_eq_R5 hr (by omega) (by omega) hc2)
    (fun remf _ hfl remc hremc => R5_bicub hr (by decide) remf hfl remc hremc)
  rw [h6, h3, h4, h5, posSeam_eq, posSeam_eq, posSeam_eq, posSeam_eq]
  simp_rw [← sum_add_distrib]
  refine sum_congr rfl fun f hf => ?_
  obtain ⟨hf0, hf1⟩ := mem_Ico.mp hf
  have hbds : 0 ≤ c4HiF r f ∧ c4HiF r f ≤ cNo4F f ∧ cNo4F f ≤ 1389 - f ∧
      1389 - f ≤ 1396 - f ∧ 1396 - f ≤ 1633 - f ∧ 1633 - f ≤ 1640 - f ∧
      1640 - f ≤ cEndF f ∧ cEndF f ≤ cmaxF f := by
    unfold c4HiF cNo4F cEndF cmaxF; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega
  rw [range_eq_Ico,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ cEndF f) hbds.2.2.2.2.2.2.2,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ 1640 - f) hbds.2.2.2.2.2.2.1,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ 1633 - f) hbds.2.2.2.2.2.1,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ 1396 - f) hbds.2.2.2.2.1,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ 1389 - f) hbds.2.2.2.1,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ cNo4F f) hbds.2.2.1,
    ← sum_Ico_consecutive _ hbds.1 hbds.2.1]

private theorem posBand4_eq {r : ℕ} (hr : r < 3) :
    posBand4 r = ∑ f ∈ Ico 1232 1382, ∑ c ∈ range (cmaxF f), evalPosGen r f c := by
  unfold posBand4; dsimp only; simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq]
  have h6 := trap_eq_lin 1232 1382 12 6 (by decide) (by decide) (fun _ => 0) (fun f => 1389 - f) (evalPosGen r) (evalR6 r) 0 (-2)
    (fun _ _ _ => Nat.zero_le _) (fun _ _ _ => by simp) (fun f _ hff => by omega)
    (fun f hf0 hff c _ hc => evalPosGen_eq_R6 hr (by omega) (by omega) (by omega) (by omega))
    (fun remf _ hfl remc hremc => R6_bicub hr (by decide) (by decide)
      (fun f hf0 hff => ⟨by unfold c4HiF; simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq]; omega, by omega⟩) remf hfl remc hremc)
  have h7 := trap_eq_lin 1232 1382 6 3 (by decide) (by decide) (fun f => 1396 - f) (c4HiF r) (evalPosGen r) (evalR7 r) (-6) 3
    (fun f hf0 hff => by unfold c4HiF; simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq]; omega)
    (fun f _ hff => by omega)
    (fun f hf0 hff => by have := c4HiF_add6 r f hr hf0; have hle : 1396 - f ≤ c4HiF r f := (by unfold c4HiF; simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq]; omega); omega)
    (fun f hf0 hff c hc1 hc2 => evalPosGen_eq_R7 hr (by omega) (by omega)
      (by unfold c4HiF at hc2; simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq] at hc2; omega))
    (fun remf _ hfl remc hremc => R7_bicub hr remf hfl remc hremc)
  have h4 := trap_eq_lin 1232 1382 12 6 (by decide) (by decide) cNo4F (fun f => 1633 - f) (evalPosGen r) (evalR4 r) 6 (-3)
    (fun f hf0 hff => by unfold cNo4F; simp only [Nat.sub_eq, nat_div_eq]; omega)
    (fun f hf0 hff => by have := cNo4F_add12 f (by omega); omega)
    (fun f hf0 hff => by have := cNo4F_add12 f (by omega); have hle : cNo4F (f + 12) ≤ 1633 - (f + 12) := (by unfold cNo4F; simp only [Nat.sub_eq, nat_div_eq]; omega); omega)
    (fun f hf0 hff c hc1 hc2 => evalPosGen_eq_R4 hr (by omega)
      (by unfold cNo4F at hc1; simp only [Nat.sub_eq, nat_div_eq] at hc1; omega) (by omega)
      (by unfold cNo4F at hc1; simp only [Nat.sub_eq, nat_div_eq] at hc1; omega))
    (fun remf _ hfl remc hremc => R4_bicub hr le_rfl (loF := cNo4F) (Or.inr rfl)
      (fun f hf0 hff => by unfold cNo4F; simp only [Nat.sub_eq, nat_div_eq]; omega)
      (fun f hf0 hff => by have := cNo4F_add12 f (by omega); omega) remf hfl remc hremc)
  have h5 := trap_eq_lin 1232 1382 12 6 (by decide) (by decide) (fun f => 1640 - f) cEndF (evalPosGen r) (evalR5 r) (-12) (-1)
    (fun f _ hff => by unfold cEndF cmaxF; simp only [Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega)
    (fun f _ hff => by omega)
    (fun f _ hff => by have := cEndF_add12 f (by omega); have hle : 1640 - (f + 12) ≤ cEndF (f + 12) := (by unfold cEndF cmaxF; simp only [Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega); omega)
    (fun f _ hff c hc1 hc2 => evalPosGen_eq_R5 hr (by omega) (by omega) hc2)
    (fun remf _ hfl remc hremc => R5_bicub hr le_rfl remf hfl remc hremc)
  rw [h6, h7, h4, h5, posSeam_eq, posSeam_eq, posSeam_eq, posSeam_eq]
  simp_rw [← sum_add_distrib]
  refine sum_congr rfl fun f hf => ?_
  obtain ⟨hf0, hf1⟩ := mem_Ico.mp hf
  have hbds : 0 ≤ 1389 - f ∧ 1389 - f ≤ 1396 - f ∧ 1396 - f ≤ c4HiF r f ∧
      c4HiF r f ≤ cNo4F f ∧ cNo4F f ≤ 1633 - f ∧ 1633 - f ≤ 1640 - f ∧
      1640 - f ≤ cEndF f ∧ cEndF f ≤ cmaxF f := by
    unfold c4HiF cNo4F cEndF cmaxF; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]; omega
  rw [range_eq_Ico,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ cEndF f) hbds.2.2.2.2.2.2.2,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ 1640 - f) hbds.2.2.2.2.2.2.1,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ 1633 - f) hbds.2.2.2.2.2.1,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ cNo4F f) hbds.2.2.2.2.1,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ c4HiF r f) hbds.2.2.2.1,
    ← sum_Ico_consecutive _ (by omega : 0 ≤ 1396 - f) hbds.2.2.1,
    ← sum_Ico_consecutive _ hbds.1 hbds.2.1]

theorem posTotalR_eq {r : ℕ} (hr : r < 3) :
    posTotalR r = ∑ f ∈ range 1391, ∑ c ∈ range ((4669 - 3 * f) / 2), evalPosGen r f c := by
  have hrew : (∑ f ∈ range 1391, ∑ c ∈ range ((4669 - 3 * f) / 2), evalPosGen r f c) =
      ∑ f ∈ range 1391, ∑ c ∈ range (cmaxF f), evalPosGen r f c :=
    sum_congr rfl fun f _ => by unfold cmaxF; simp only [Nat.sub_eq, Nat.mul_eq, nat_div_eq]
  rw [hrew]
  unfold posTotalR; simp only [Nat.add_eq]
  rw [posBand1_eq hr, posBand2_eq hr, posBand3_eq hr, posBand4_eq hr,
      posRows_eq, posRows_eq, posRows_eq, posRows_eq]
  rw [range_eq_Ico,
      ← sum_Ico_consecutive _ (by decide : 0 ≤ 1382) (by decide : 1382 ≤ 1391),
      ← sum_Ico_consecutive _ (by decide : 0 ≤ 1232) (by decide : 1232 ≤ 1382),
      ← sum_Ico_consecutive _ (by decide : 0 ≤ 1222) (by decide : 1222 ≤ 1232),
      ← sum_Ico_consecutive _ (by decide : 0 ≤ 898) (by decide : 898 ≤ 1222),
      ← sum_Ico_consecutive _ (by decide : 0 ≤ 893) (by decide : 893 ≤ 898),
      ← sum_Ico_consecutive _ (by decide : 0 ≤ 334) (by decide : 334 ≤ 893),
      ← sum_Ico_consecutive _ (by decide : 0 ≤ 333) (by decide : 333 ≤ 334)]

private theorem posTotalR0_check : posTotalR 0 = 13270197652292074 := by decide +kernel
private theorem posTotalR1_check : posTotalR 1 = 13265364491288042 := by decide +kernel
private theorem posTotalR2_check : posTotalR 2 = 13260554245192774 := by decide +kernel

theorem sum_evalPosGen_eq :
    (∑ r ∈ range 3, ∑ f ∈ range 1391, ∑ c ∈ range ((4669 - 3 * f) / 2), (evalPosGen r f c : ℤ)) =
      39796116388772890 := by
  simp_rw [← Nat.cast_sum]
  exact sum_range3_eq_int
    (fun r => ∑ f ∈ range 1391, ∑ c ∈ range ((4669 - 3 * f) / 2), evalPosGen r f c)
    13270197652292074 13265364491288042 13260554245192774 39796116388772890
    ((posTotalR_eq (r := 0) (by decide)).symm.trans posTotalR0_check)
    ((posTotalR_eq (r := 1) (by decide)).symm.trans posTotalR1_check)
    ((posTotalR_eq (r := 2) (by decide)).symm.trans posTotalR2_check)
    (by decide)

/-- Final verified 4-pivot plateau rank bound (`19,379,655,517,049,412`) for `q ∈ [4667, 9200)`. -/
theorem plateau_sum_le8000 :
    (∑ i : BlockIndex8000, if plateau8000 i then debit8000 i else 0) ≤ 19379655517049412 := by
  have h1 := plateau_total8000
  have h2 := sum_triangle8000_le
  rw [sum_evalPosGen_eq, sum_evalNegGen_eq] at h2
  omega

end Koala6978.Jet4.Row4Bank8000.Plateau

