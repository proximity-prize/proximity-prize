import ProximityPrize.SubmissionLower.SexticPage
import ProximityPrize.SubmissionLower.DiagonalGrid
import ProximityPrize.SubmissionLower.QuinticSupply

section PackDiagonal6
-- Diagonal evaluation adapted from 0078710a and f58a7b44. The original row interface stays available.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
-- Diagonal page audit soundness proofs adapted from Meganpark's public 71.13 tree b4cd62dc0,
-- generalized to quoteHeight71 and extended with scanFlatPrefix_eq and DiagStamped.audit.
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {i j k u v : ℕ}

private theorem letN_eq (n : ℕ) (k : ℕ → ℕ) : letN n k = k n := by
  cases n <;> rfl

private theorem minN_eq (x y : ℕ) : minN x y = min x y := by
  unfold minN
  cases h : Nat.ble x y
  · have hnot : ¬ x ≤ y := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
    exact (Nat.min_eq_right (Nat.le_of_not_ge hnot)).symm
  · exact (Nat.min_eq_left (Nat.ble_eq.mp h)).symm

private theorem qg_div (x y : ℕ) : Nat.div x y = x / y := rfl
private theorem qg_mod (x y : ℕ) : Nat.mod x y = x % y := rfl
private theorem cond_eq_ite (b : Bool) (x y : ℕ) :
    cond b x y = if b = true then x else y := by
  cases b <;> rfl

private theorem divUp_le_iff {x y k : ℕ} (hy : 0 < y) : divUp x y ≤ k ↔ x ≤ k * y := by
  unfold divUp
  constructor
  · intro h
    have h1 : x + y - 1 < k * y + y := by
      have := (Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_of_le h)
      rwa [Nat.succ_mul] at this
    have hpos : 1 ≤ x + y := Nat.le_trans hy (Nat.le_add_left y x)
    have h2 : x + y ≤ k * y + y :=
      Nat.le_of_lt_succ (by rw [← Nat.sub_add_cancel hpos]; exact Nat.succ_lt_succ h1)
    exact Nat.le_of_add_le_add_right h2
  · intro h
    have hle : x + y ≤ k * y + y := Nat.add_le_add_right h y
    have hpos : 0 < x + y := Nat.lt_of_lt_of_le hy (Nat.le_add_left y x)
    have h1 : x + y - 1 < (k + 1) * y := by
      rw [Nat.succ_mul]
      exact Nat.lt_of_lt_of_le (Nat.sub_lt hpos (Nat.zero_lt_one)) hle
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hy).mpr h1)

private theorem q_le_680_iff (qtop D l m : ℕ) (hm : 0 < m) :
    divUp ((9961 + qtop) * 1000 * D * (1024 ^ 2 - l ^ 2) * 10000) (129 * 2130706433 * m * 1024 ^ 2) ≤ 680 ↔
      (9961 + qtop) * 78125 * D * (1048576 - l * l) ≤ 1531130415536209920 * m := by
  have hd : 0 < 129 * 2130706433 * m * 1024 ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.blt_eq.mp rfl) hm) (Nat.blt_eq.mp rfl)
  rw [divUp_le_iff hd]
  have hsq : 1024 ^ 2 - l ^ 2 = 1048576 - l * l := by
    rw [show (1024 : ℕ) ^ 2 = 1048576 from rfl, Nat.pow_two]
  have hlhs : (9961 + qtop) * 1000 * D * (1024 ^ 2 - l ^ 2) * 10000 =
      ((9961 + qtop) * 78125 * D * (1048576 - l * l)) * 128 := by
    rw [hsq]
    calc (9961 + qtop) * 1000 * D * (1048576 - l * l) * 10000
        = (9961 + qtop) * D * (1048576 - l * l) * (1000 * 10000) := by ac_rfl
      _ = (9961 + qtop) * D * (1048576 - l * l) * (78125 * 128) := by rw [show (1000 : ℕ) * 10000 = 78125 * 128 from rfl]
      _ = ((9961 + qtop) * 78125 * D * (1048576 - l * l)) * 128 := by ac_rfl
  have hrhs : 680 * (129 * 2130706433 * m * 1024 ^ 2) =
      (1531130415536209920 * m) * 128 := by
    calc 680 * (129 * 2130706433 * m * 1024 ^ 2)
        = (680 * (129 * 2130706433 * 1024 ^ 2)) * m := by ac_rfl
      _ = (1531130415536209920 * 128) * m := by rw [show (680 : ℕ) * (129 * 2130706433 * 1024 ^ 2) = 1531130415536209920 * 128 from rfl]
      _ = (1531130415536209920 * m) * 128 := by ac_rfl
  rw [hlhs, hrhs]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h (Nat.blt_eq.mp rfl), fun h => Nat.mul_le_mul_right 128 h⟩

private theorem K_eq_8900_of_q_le_681 {q : ℕ} (hq : q ≤ 681) :
    max 8900 (divUp (10000 * (4000 * 10000 + 4001 * (10000 - q))) ((10000 - q) ^ 2)) = 8900 := by
  apply Nat.max_eq_left
  have hy : 9319 ≤ 10000 - q := by omega
  have hypos : 0 < 10000 - q := Nat.lt_of_lt_of_le (Nat.blt_eq.mp rfl) hy
  have hy2 : 0 < (10000 - q) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_pos hypos hypos
  rw [divUp_le_iff hy2, Nat.pow_two]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hy
  rw [hk]
  have h1 : 10000 * (4000 * 10000 + 4001 * (9319 + k)) = 772853190000 + 40010000 * k := by
    rw [Nat.mul_add 4001, Nat.mul_add 10000, Nat.mul_add 10000, ← Nat.mul_assoc 10000 4001 k]
    have c1 : 10000 * (4000 * 10000) + 10000 * (4001 * 9319) = 772853190000 := rfl
    have c2 : 10000 * 4001 = 40010000 := rfl
    rw [← Nat.add_assoc, c1, c2]
  have h2 : 8900 * ((9319 + k) * (9319 + k)) =
      772909472900 + 165878200 * k + 8900 * (k * k) := by
    have hs : (9319 + k) * (9319 + k) = 86843761 + 18638 * k + k * k := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have c1 : 9319 * 9319 = 86843761 := rfl
      have c2 : 9319 * k + k * 9319 = 18638 * k := by
        rw [Nat.mul_comm k 9319, ← Nat.add_mul]
      rw [c1, Nat.add_assoc, ← Nat.add_assoc (9319 * k), c2, ← Nat.add_assoc]
    rw [hs, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 8900 18638 k]
  rw [h1, h2]
  have hk_le : 40010000 * k ≤ 165878200 * k := Nat.mul_le_mul_right k (Nat.ble_eq.mp rfl)
  have hbase : 772853190000 ≤ 772909472900 := Nat.ble_eq.mp rfl
  exact Nat.le_trans (Nat.add_le_add hbase hk_le) (Nat.le_add_right _ _)

private theorem decide_lt_eq_blt (x y : ℕ) : decide (x < y) = Nat.blt x y := by
  cases hb : Nat.blt x y
  · rw [decide_eq_false_iff_not]; intro hlt; have := Nat.blt_eq.mpr hlt; rw [hb] at this; cases this
  · rw [decide_eq_true_eq]; exact Nat.blt_eq.mp hb

private theorem decAnd116 (P Q : Prop) [Decidable P] [Decidable Q] :
    decide (P ∧ Q) = (decide P && decide Q) := by
  by_cases p : P <;> simp [p]

private theorem short113_eq (a : Page) {D T m l : ℕ} (hm : 0 < m)
    (hD : D < 2130706433) (hl : l ≤ 1024)
    (hq : (9961 + quoteHeight71 a.top) * 78125 * D * (1048576 - l * l) ≤ 1531130415536209920 * m) :
    short113 (a.M*1048576000) (D*T) ((T+1)*1048576000) m l (l*l) = a.stampTest D T m l := by
  have hq' := (q_le_680_iff (quoteHeight71 a.top) D l m hm).mpr hq
  have hK := K_eq_8900_of_q_le_681 (hq'.trans (by decide))
  have hqlt : divUp ((9961 + quoteHeight71 a.top) * 1000 * D * (1024 ^ 2 - l ^ 2) * 10000)
      (129 * 2130706433 * m * 1024 ^ 2) < 10000 :=
    Nat.lt_of_le_of_lt hq' (by decide)
  unfold stampTest short113
  dsimp only
  rw [hK, decide_eq_true hD, decide_eq_true hl, decide_eq_true hqlt]
  have he : (T+1)*m*1000*1024^2 = (T+1)*1048576000*m := by
    rw [show (1024 : ℕ)^2 = 1048576 from rfl,show (1048576000 : ℕ) = 1000*1048576 from rfl]
    ac_rfl
  have ht : a.M*m*m*1000*1024^2 = a.M*1048576000*m*m := by
    rw [show (1024 : ℕ)^2 = 1048576 from rfl,show (1048576000 : ℕ) = 1000*1048576 from rfl]
    ac_rfl
  have he3 (x : ℕ) : 3*x*1024 = 3072*x := by ring
  have ht3 (x : ℕ) : x*1024 = 1024*x := by ring
  have hl2 : 1000*l^2 = 1000*(l*l) := by rw [Nat.pow_two]
  have hl1 : 5200*l*1024 = 5324800*l := by ring
  rw [he,ht,he3,ht3 (a.M*1048576000*m*m),hl2,hl1]
  simp only [Bool.true_and,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,hq',true_and,
    decAnd116,decide_lt_eq_blt,show (8900:ℕ)*1024 = 9113600 from rfl,
    show (8900:ℕ)*1024^2 = 9332326400 from rfl]
  rw [Bool.or_comm]

private theorem slotConstDT_eq (a : Page) {D T m l : ℕ} (hm : 0 < m) (hD : D < 2130706433) :
    slotConstDT a (a.M * 1048576000) D T ((9961 + quoteHeight71 a.top) * 78125 * D) (D * T)
      ((T + 1) * 1048576000) ((T + 1) * 1048576) m l =
      if a.stampTest D T m l then (if l = 0 then 0 else D * T * l * l + (T + 1) * 1024 ^ 2) else reject := by
  unfold slotConstDT
  rw [letN_eq]
  simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq]
  have hs (x y t : ℕ) (i : ℕ) : cond (Nat.beq i 0) 0 (x*(i*i)+y*t) =
        (if i=0 then 0 else x*i*i+y*t) := by
    rw [Nat.mul_assoc x]
    cases i with
    | zero => rfl
    | succ k => rw [if_neg (Nat.succ_ne_zero _)];rfl
  have hl (x y a b : Bool) (h : x = true → y = true → a = b) :
      cond (x && y) a b = b := by
    cases x <;> cases y <;> first | rfl | exact h rfl rfl
  rw [show (1024:ℕ)^2=1048576 from rfl,hs]
  have ha := hl (Nat.ble l 1024)
      (Nat.ble ((9961+quoteHeight71 a.top)*78125*D*(1048576-l*l)) (1531130415536209920*m))
      _ _ (fun u v => short113_eq a (T:=T) hm hD (Nat.ble_eq.mp u) (Nat.ble_eq.mp v))
  rw [ha]
  exact cond_eq_ite _ _ _

private theorem slotFast_eq (a : Page) (i j m δ l : ℕ) :
    slotFast a ((9961 + quoteHeight71 a.top) * 78125) (a.M * 1048576000) a.B a.lo a.hi i j
      (a.D - 6 * i - j) (a.W - i - 2 * j) (a.cut + m + 1) δ l = a.slot i j m δ l := by
  unfold slotFast slot
  dsimp only
  rw [letN_eq, letN_eq, minN_eq]
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  let g := min (a.W - i - 2 * j + (δ - j)) (a.D - 6 * i - j + 2 * δ)
  let D := a.D - 6 * i - j + 5 * g
  cases hD : Nat.blt D 2130706433
  · have hnot : ¬ D < 2130706433 := fun h => by rw [Nat.blt_eq.mpr h] at hD; cases hD
    have hst : a.stampTest D (a.B + a.hi * (g - i) - a.lo * (i - g)) (a.cut + m + 1) l = false := by
      unfold stampTest; dsimp only; rw [decide_eq_false hnot]; simp only [Bool.false_and]
    rw [hst]; rfl
  · have hD' : D < 2130706433 := Nat.blt_eq.mp hD
    rw [letN_eq, letN_eq, letN_eq, letN_eq, letN_eq]
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.mul_comm 1048576000, Nat.mul_comm 1048576]
    exact slotConstDT_eq a (Nat.succ_pos _) hD'

private def stepNext (l rest prior : ℕ) : ℕ × ℕ :=
  match Nat.beq rest 1 with
  | true => (1, 0)
  | false =>
    let u := Nat.mod rest 8
    let rest' := Nat.div rest 8
    match Nat.beq u 7 with
    | true => (Nat.mod rest' 2048, Nat.div rest' 2048)
    | false =>
      let nl := match Nat.beq u 6 with
        | true => 0
        | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u
      match Nat.blt nl 2048 with
      | true => (nl, rest')
      | false => (Nat.mod nl 2048, Nat.add rest' (Nat.div nl 2048))

private theorem stepNext_eq {l rest prior : ℕ} (hl : l < 2048) :
    let p := stepNext l rest prior
    p.1 < 2048 ∧ p.2 * 2048 + p.1 = advance (rest * 2048 + l) prior := by
  have hzdiv : (rest * 2048 + l) / 2048 = rest := by omega
  have hzmod : (rest * 2048 + l) % 2048 = l := by omega
  unfold stepNext advance
  dsimp only
  rw [hzdiv, hzmod]
  cases hr1 : Nat.beq rest 1
  · have hne1 : rest ≠ 1 := fun h => by rw [h] at hr1; cases hr1
    rw [if_neg hne1]
    simp only [qg_mod, qg_div]
    cases hu7 : Nat.beq (rest % 8) 7
    · have hne7 : rest % 8 ≠ 7 := fun h => by rw [h] at hu7; cases hu7
      rw [if_neg hne7]
      dsimp only
      cases hu6 : Nat.beq (rest % 8) 6
      · have hne6 : rest % 8 ≠ 6 := fun h => by rw [h] at hu6; cases hu6
        rw [if_neg hne6]
        dsimp only
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
        let nl := 2 * l + 1 - prior - rest % 8
        cases hlt : Nat.blt nl 2048
        · dsimp only
          refine ⟨Nat.mod_lt _ (by decide), ?_⟩
          rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm (nl / 2048) 2048, Nat.div_add_mod]
        · have hlt' : nl < 2048 := Nat.blt_eq.mp hlt
          dsimp only; exact ⟨hlt', rfl⟩
      · have heq6 : rest % 8 = 6 := Nat.beq_eq.mp hu6
        rw [if_pos heq6]
        dsimp only
        rw [show Nat.blt 0 2048 = true from rfl]
        dsimp only
        exact ⟨by decide, by rw [Nat.add_zero]⟩
    · have heq7 : rest % 8 = 7 := Nat.beq_eq.mp hu7
      rw [if_pos heq7]
      dsimp only
      refine ⟨Nat.mod_lt _ (by decide), ?_⟩
      rw [Nat.mul_comm ((rest / 8) / 2048) 2048, Nat.div_add_mod]
  · have heq1 : rest = 1 := Nat.beq_eq.mp hr1
    rw [if_pos heq1]
    dsimp only
    exact ⟨by decide, rfl⟩

private theorem scanConst_eq (a : Page) (hc : 0 < a.c) (rad : ℕ) (i j : ℕ)
    (n m l rest prior acc : ℕ) (hl : l < 2048)
    (hcap : (rad) * a.c < a.τ * (m + a.step))
    (hD : let cap := rad
          let x := a.D - 6 * i - j
          let y0 := a.W - i - 2 * j
          let g := min (y0 + (cap - j)) (x + 2 * cap)
          x + 5 * g < 2130706433) :
    let cap := rad
    let x := a.D - 6 * i - j
    let y0 := a.W - i - 2 * j
    let g := min (y0 + (cap - j)) (x + 2 * cap)
    let D := x + 5 * g
    let T := a.B + a.hi * (g - i) - a.lo * (i - g)
    scanConst a (a.M * 1048576000) a.step D T ((9961 + quoteHeight71 a.top) * 78125 * D) (D * T)
      ((T + 1) * 1048576000) ((T + 1) * 1048576) n (a.cut + m + 1) l rest prior acc =
      a.step * acc + a.scanD850 i j rad n m (rest * 2048 + l) prior := by
  induction n generalizing m l rest prior acc with
  | zero =>
    dsimp only [scanConst, scanD850]
    simp only [Nat.add_eq, Nat.mul_eq]
  | succ n ih =>
    dsimp only
    let cap := rad
    let x := a.D - 6 * i - j
    let y0 := a.W - i - 2 * j
    let g := min (y0 + (cap - j)) (x + 2 * cap)
    let D := x + 5 * g
    let T := a.B + a.hi * (g - i) - a.lo * (i - g)
    have hδ : min cap ((a.τ * (m + a.step) - 1) / a.c) = cap := by
      apply Nat.min_eq_left
      exact (Nat.le_div_iff_mul_le hc).mpr (Nat.le_sub_one_of_lt hcap)
    have hcap_next : cap * a.c < a.τ * (m + a.step + a.step) :=
      Nat.lt_of_lt_of_le hcap (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    have hm_next : Nat.add (a.cut + m + 1) a.step = a.cut + (m + a.step) + 1 := by
      simp only [Nat.add_eq]; omega
    have hslot (ll : ℕ) :
        slotConstDT a (a.M * 1048576000) D T ((9961 + quoteHeight71 a.top) * 78125 * D) (D * T)
          ((T + 1) * 1048576000) ((T + 1) * 1048576) (a.cut + m + 1) ll =
        a.slot i j m cap ll := by
      rw [slotConstDT_eq a (Nat.succ_pos _) hD]; rfl
    cases rest with
    | zero =>
      rw [scanConst, scanD850]
      dsimp only
      cases hl1 : Nat.beq l 1
      · have hne1 : l ≠ 1 := fun h => by rw [h] at hl1; cases hl1
        have hz1 : 0 * 2048 + l ≠ 1 := by omega
        have hzmod : (0 * 2048 + l) % 2048 = l := by omega
        rw [if_neg hz1, hδ, hzmod]
        dsimp only
        rw [letN_eq, hslot, hm_next]
        have hadv : advance (0 * 2048 + l) prior =
            (match Nat.blt (2 * l + 1 - prior) 2048 with
             | true => 0 * 2048 + (2 * l + 1 - prior)
             | false => ((2 * l + 1 - prior) / 2048) * 2048 + (2 * l + 1 - prior) % 2048) := by
          unfold advance
          have h0 : (0 * 2048 + l) / 2048 = 0 := by omega
          rw [h0, hzmod]
          dsimp only
          simp only [show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) % 8 ≠ 7 by decide,
            show (0 : ℕ) % 8 ≠ 6 by decide, if_false, Nat.zero_div, Nat.zero_mod,
            Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
          cases Nat.blt (2 * l + 1 - prior) 2048
          · dsimp only; rw [Nat.mul_comm _ 2048, Nat.div_add_mod]
          · rfl
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, qg_mod, qg_div]
        cases hlt : Nat.blt (2 * l + 1 - prior) 2048
        · dsimp only
          rw [ih (m + a.step) _ _ l _ (Nat.mod_lt _ (by decide)) hcap_next]
          rw [hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
        · dsimp only
          rw [ih (m + a.step) _ _ l _ (Nat.blt_eq.mp hlt) hcap_next]
          rw [hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
      · have heq1 : l = 1 := Nat.beq_eq.mp hl1
        have hz1 : 0 * 2048 + l = 1 := by omega
        rw [if_pos hz1]
        dsimp only
        rw [letN_eq, hslot]
        simp only [Nat.add_eq, Nat.mul_eq]
        rfl
    | succ r' =>
      have hz1 : (r' + 1) * 2048 + l ≠ 1 := by omega
      have hzmod : ((r' + 1) * 2048 + l) % 2048 = l := by omega
      rw [scanConst, scanD850]
      dsimp only
      rw [if_neg hz1, hδ, hzmod, letN_eq, hslot, hm_next]
      have hst := stepNext_eq (l := l) (rest := r' + 1) (prior := prior) hl
      unfold stepNext at hst
      dsimp only at hst
      cases hr1 : Nat.beq (r' + 1) 1
      · rw [hr1] at hst; dsimp only at hst
        dsimp only; rw [letN_eq, letN_eq]
        cases hu7 : Nat.beq (Nat.mod (r' + 1) 8) 7
        · rw [hu7] at hst; dsimp only at hst
          dsimp only
          cases hu6 : Nat.beq (Nat.mod (r' + 1) 8) 6
          · rw [hu6] at hst; dsimp only at hst
            dsimp only
            cases hlt : Nat.blt (Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) (Nat.mod (r' + 1) 8)) 2048
            · rw [hlt] at hst; dsimp only at hst
              dsimp only; rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
            · rw [hlt] at hst; dsimp only at hst
              dsimp only; rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
          · rw [hu6] at hst; dsimp only at hst
            dsimp only
            rw [show Nat.blt 0 2048 = true from rfl] at hst ⊢; dsimp only at hst ⊢
            rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
        · rw [hu7] at hst; dsimp only at hst
          dsimp only; rw [letN_eq, letN_eq]
          rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
      · rw [hr1] at hst; dsimp only at hst
        dsimp only
        rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]

private theorem scanLoop_eq (a : Page) (hc : 0 < a.c) (rad : ℕ) (i j : ℕ)
    (n m l rest prior acc : ℕ) (hl : l < 2048) :
    let cap := rad
    scanLoop a ((9961 + quoteHeight71 a.top) * 78125) (a.M * 1048576000) a.B a.lo a.hi a.c a.step
      i j (a.D - 6 * i - j) (a.W - i - 2 * j) cap (cap * a.c) (a.τ * a.step)
      n (a.cut + m + 1) (a.τ * (m + a.step)) l rest prior acc =
      a.step * acc + a.scanD850 i j rad n m (rest * 2048 + l) prior := by
  induction n generalizing m l rest prior acc with
  | zero =>
    dsimp only [scanLoop, scanD850]
    simp only [Nat.add_eq, Nat.mul_eq]
  | succ n ih =>
    dsimp only
    let cap := rad
    rw [scanLoop.eq_def]
    dsimp only
    cases hblt : Nat.blt (cap * a.c) (a.τ * (m + a.step))
    · have hle : a.τ * (m + a.step) ≤ cap * a.c :=
        Nat.le_of_not_lt fun h => by rw [Nat.blt_eq.mpr h] at hblt; cases hblt
      have hδ : min cap ((a.τ * (m + a.step) - 1) / a.c) = (a.τ * (m + a.step) - 1) / a.c := by
        apply Nat.min_eq_right
        exact Nat.div_le_of_le_mul (Nat.le_trans (Nat.sub_le _ _) (Nat.mul_comm cap a.c ▸ hle))
      have hm_next : Nat.add (a.cut + m + 1) a.step = a.cut + (m + a.step) + 1 := by
        simp only [Nat.add_eq]; omega
      have htm_next : Nat.add (a.τ * (m + a.step)) (a.τ * a.step) = a.τ * (m + a.step + a.step) := by
        simp only [Nat.add_eq, Nat.mul_add]
      dsimp only
      cases rest with
      | zero =>
        rw [scanD850]
        dsimp only
        cases hl1 : Nat.beq l 1
        · dsimp only
          have hne1 : l ≠ 1 := fun h => by rw [h] at hl1; cases hl1
          have hz1 : 0 * 2048 + l ≠ 1 := by omega
          have hzmod : (0 * 2048 + l) % 2048 = l := by omega
          rw [if_neg hz1, hδ, hzmod, letN_eq, letN_eq, slotFast_eq, hm_next, htm_next]
          have hadv : advance (0 * 2048 + l) prior =
              (match Nat.blt (2 * l + 1 - prior) 2048 with
               | true => 0 * 2048 + (2 * l + 1 - prior)
               | false => ((2 * l + 1 - prior) / 2048) * 2048 + (2 * l + 1 - prior) % 2048) := by
            unfold advance
            have h0 : (0 * 2048 + l) / 2048 = 0 := by omega
            rw [h0, hzmod]; dsimp only
            simp only [show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) % 8 ≠ 7 by decide,
              show (0 : ℕ) % 8 ≠ 6 by decide, if_false, Nat.zero_div, Nat.zero_mod,
              Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
            cases Nat.blt (2 * l + 1 - prior) 2048
            · dsimp only; rw [Nat.mul_comm _ 2048, Nat.div_add_mod]
            · rfl
          simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, qg_mod, qg_div]
          cases hlt : Nat.blt (2 * l + 1 - prior) 2048
          · dsimp only; rw [ih (m + a.step) _ _ l _ (Nat.mod_lt _ (by decide)), hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
          · dsimp only; rw [ih (m + a.step) _ _ l _ (Nat.blt_eq.mp hlt), hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
        · dsimp only
          have heq1 : l = 1 := Nat.beq_eq.mp hl1
          have hz1 : 0 * 2048 + l = 1 := by omega
          rw [if_pos hz1, letN_eq, slotFast_eq]
          simp only [Nat.add_eq, Nat.mul_eq]
      | succ r' =>
        have hz1 : (r' + 1) * 2048 + l ≠ 1 := by omega
        have hzmod : ((r' + 1) * 2048 + l) % 2048 = l := by omega
        rw [scanD850]
        dsimp only
        rw [if_neg hz1, hδ, hzmod, letN_eq, letN_eq, slotFast_eq, hm_next, htm_next]
        have hst := stepNext_eq (l := l) (rest := r' + 1) (prior := prior) hl
        unfold stepNext at hst
        dsimp only at hst
        cases hr1 : Nat.beq (r' + 1) 1
        · rw [hr1] at hst; dsimp only at hst
          dsimp only; rw [letN_eq, letN_eq]
          cases hu7 : Nat.beq (Nat.mod (r' + 1) 8) 7
          · rw [hu7] at hst; dsimp only at hst
            dsimp only
            cases hu6 : Nat.beq (Nat.mod (r' + 1) 8) 6
            · rw [hu6] at hst; dsimp only at hst
              dsimp only
              cases hlt : Nat.blt (Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) (Nat.mod (r' + 1) 8)) 2048
              · rw [hlt] at hst; dsimp only at hst
                dsimp only; rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq, Nat.sub_eq, qg_div]; rw [Nat.mul_add, Nat.add_assoc]
              · rw [hlt] at hst; dsimp only at hst
                dsimp only; rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq, Nat.sub_eq, qg_div]; rw [Nat.mul_add, Nat.add_assoc]
            · rw [hu6] at hst; dsimp only at hst
              dsimp only
              rw [show Nat.blt 0 2048 = true from rfl] at hst ⊢; dsimp only at hst ⊢
              rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq, Nat.sub_eq, qg_div]; rw [Nat.mul_add, Nat.add_assoc]
          · rw [hu7] at hst; dsimp only at hst
            dsimp only; rw [letN_eq, letN_eq]
            rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq, Nat.sub_eq, qg_div]; rw [Nat.mul_add, Nat.add_assoc]
        · rw [hr1] at hst; dsimp only at hst
          dsimp only
          rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq, Nat.sub_eq, qg_div]; rw [Nat.mul_add, Nat.add_assoc]
    · have hcap' : cap * a.c < a.τ * (m + a.step) := Nat.blt_eq.mp hblt
      dsimp only
      rw [letN_eq, letN_eq, minN_eq]
      simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
      cases hD : Nat.blt (a.D - 6 * i - j + 5 * min (a.W - i - 2 * j + (cap - j)) (a.D - 6 * i - j + 2 * cap)) 2130706433
      · dsimp only
        have hm0 : a.cut + m + 1 - a.cut - 1 = m := by omega
        rw [hm0, Nat.mul_comm 2048 rest]
      · have hD' := Nat.blt_eq.mp hD
        dsimp only
        rw [letN_eq, letN_eq, letN_eq, letN_eq, letN_eq]
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.mul_comm 1048576000, Nat.mul_comm 1048576]
        exact scanConst_eq a hc rad i j (n + 1) m l rest prior acc hl hcap' hD'

private theorem scanFlat20_eq (a : Page) (hc : 0 < a.c) (rad : ℕ) (i j : ℕ)
    (n m l rest prior acc : ℕ) (hl : l < 2048)
    (hx : a.W-i-2*j ≤ a.D-6*i-j)
    (good : rad ≤ j ∨ a.τ*(144*a.step) ≤ (j+1)*a.c)
    (hd : a.D-6*i-j + 5*(a.W-i-2*j) < 2130706433)
    (hcap : m+n*a.step ≤ 144*a.step) :
    let cap := rad
    let x := a.D - 6 * i - j
    let y0 := a.W - i - 2 * j
    let g := y0
    let D := x + 5 * g
    let T := a.B + a.hi * (g - i) - a.lo * (i - g)
    scanFlat20 a (fun mm => slotFast a ((9961+quoteHeight71 a.top)*78125) (a.M*1048576000) a.B a.lo a.hi i j x y0 mm cap 0)
      (a.M * 1048576000) a.step D T ((9961 + quoteHeight71 a.top) * 78125 * D) (D * T)
      ((T + 1) * 1048576000) ((T + 1) * 1048576) n (a.cut + m + 1) l rest prior acc =
      a.step * acc + a.scanD850 i j rad n m (rest * 2048 + l) prior := by
  induction n generalizing m l rest prior acc with
  | zero =>
    dsimp only [scanFlat20, scanD850]
    simp only [Nat.add_eq, Nat.mul_eq]
  | succ n ih =>
    dsimp only
    let cap := rad
    let x := a.D - 6 * i - j
    let y0 := a.W - i - 2 * j
    let g := y0
    let D := x + 5 * g
    let T := a.B + a.hi * (g - i) - a.lo * (i - g)
    rw [Nat.succ_mul] at hcap
    have hcap_next : m + a.step + n*a.step ≤ 144*a.step := by omega
    have hδ : min cap ((a.τ*(m+a.step)-1)/a.c) ≤ j := by
      rcases good with hc'|hh
      · exact (min_le_left ..).trans hc'
      apply (min_le_right ..).trans
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hc).mpr
      have h1 := (Nat.mul_le_mul_left a.τ (show m+a.step ≤ 144*a.step by omega)).trans hh
      change a.τ*(m+a.step)-1 < (j+1)*a.c
      have h2 : 0 < (j+1)*a.c := Nat.mul_pos (Nat.succ_pos j) hc
      omega
    have hm_next : Nat.add (a.cut + m + 1) a.step = a.cut + (m + a.step) + 1 := by
      simp only [Nat.add_eq]; omega
    have hslot (ll : ℕ) :
        slotConstDT a (a.M * 1048576000) D T ((9961 + quoteHeight71 a.top) * 78125 * D) (D * T)
          ((T + 1) * 1048576000) ((T + 1) * 1048576) (a.cut + m + 1) ll =
        a.slot i j m (min cap ((a.τ*(m+a.step)-1)/a.c)) ll := by
      rw [slotConstDT_eq a (Nat.succ_pos _) hd]
      have hfix : min (y0+(min cap ((a.τ*(m+a.step)-1)/a.c)-j))
          (x+2*min cap ((a.τ*(m+a.step)-1)/a.c)) = y0 := by
        have : y0 ≤ x := hx
        omega
      unfold slot
      dsimp only
      rw [hfix]
    cases rest with
    | zero =>
      rw [scanFlat20, scanD850]
      dsimp only
      cases hl1 : Nat.beq l 1
      · have hne1 : l ≠ 1 := fun h => by rw [h] at hl1; cases hl1
        have hz1 : 0 * 2048 + l ≠ 1 := by omega
        have hzmod : (0 * 2048 + l) % 2048 = l := by omega
        rw [if_neg hz1, hzmod]
        dsimp only
        rw [letN_eq, hslot, hm_next]
        have hadv : advance (0 * 2048 + l) prior =
            (match Nat.blt (2 * l + 1 - prior) 2048 with
             | true => 0 * 2048 + (2 * l + 1 - prior)
             | false => ((2 * l + 1 - prior) / 2048) * 2048 + (2 * l + 1 - prior) % 2048) := by
          unfold advance
          have h0 : (0 * 2048 + l) / 2048 = 0 := by omega
          rw [h0, hzmod]
          dsimp only
          simp only [show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) % 8 ≠ 7 by decide,
            show (0 : ℕ) % 8 ≠ 6 by decide, if_false, Nat.zero_div, Nat.zero_mod,
            Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
          cases Nat.blt (2 * l + 1 - prior) 2048
          · dsimp only; rw [Nat.mul_comm _ 2048, Nat.div_add_mod]
          · rfl
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, qg_mod, qg_div]
        cases hlt : Nat.blt (2 * l + 1 - prior) 2048
        · dsimp only
          rw [ih (m + a.step) _ _ l _ (Nat.mod_lt _ (by decide)) hcap_next]
          rw [hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
        · dsimp only
          rw [ih (m + a.step) _ _ l _ (Nat.blt_eq.mp hlt) hcap_next]
          rw [hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
      · have heq1 : l = 1 := Nat.beq_eq.mp hl1
        have hz1 : 0 * 2048 + l = 1 := by omega
        rw [if_pos hz1]
        dsimp only
        rw [letN_eq, slotFast_eq]
        simp only [Nat.add_eq, Nat.mul_eq]
    | succ r' =>
      have hz1 : (r' + 1) * 2048 + l ≠ 1 := by omega
      have hzmod : ((r' + 1) * 2048 + l) % 2048 = l := by omega
      rw [scanFlat20, scanD850]
      dsimp only
      rw [if_neg hz1, hzmod, letN_eq, hslot, hm_next]
      have hst := stepNext_eq (l := l) (rest := r' + 1) (prior := prior) hl
      unfold stepNext at hst
      dsimp only at hst
      cases hr1 : Nat.beq (r' + 1) 1
      · rw [hr1] at hst; dsimp only at hst
        dsimp only; rw [letN_eq, letN_eq]
        cases hu7 : Nat.beq (Nat.mod (r' + 1) 8) 7
        · rw [hu7] at hst; dsimp only at hst
          dsimp only
          cases hu6 : Nat.beq (Nat.mod (r' + 1) 8) 6
          · rw [hu6] at hst; dsimp only at hst
            dsimp only
            cases hlt : Nat.blt (Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) (Nat.mod (r' + 1) 8)) 2048
            · rw [hlt] at hst; dsimp only at hst
              dsimp only; rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
            · rw [hlt] at hst; dsimp only at hst
              dsimp only; rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
          · rw [hu6] at hst; dsimp only at hst
            dsimp only
            rw [show Nat.blt 0 2048 = true from rfl] at hst ⊢; dsimp only at hst ⊢
            rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
        · rw [hu7] at hst; dsimp only at hst
          dsimp only; rw [letN_eq, letN_eq]
          rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
      · rw [hr1] at hst; dsimp only at hst
        dsimp only
        rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]

private theorem scanFlatPrefix_eq (a : Page) (hc : 0 < a.c) (rad : ℕ) (i j : ℕ)
    (n m l rest prior acc : ℕ) (hl : l < 2048)
    (hx : a.W-i-2*j ≤ a.D-6*i-j)
    (hd : a.D-6*i-j + 5*(a.W-i-2*j) < 2130706433) :
    let cap := rad
    let x := a.D - 6 * i - j
    let y0 := a.W - i - 2 * j
    let D := x + 5 * y0
    let T := a.B + a.hi * (y0 - i) - a.lo * (i - y0)
    scanFlatPrefix a ((9961 + quoteHeight71 a.top) * 78125) (a.M * 1048576000) a.B a.lo a.hi a.c a.step
      i j x y0 cap (cap * a.c) (a.τ * a.step) ((j + 1) * a.c)
      D T ((9961 + quoteHeight71 a.top) * 78125 * D) (D * T)
      ((T + 1) * 1048576000) ((T + 1) * 1048576) n (a.cut + m + 1) (a.τ * (m + a.step)) l rest prior acc =
      a.step * acc + a.scanD850 i j rad n m (rest * 2048 + l) prior := by
  induction n generalizing m l rest prior acc with
  | zero =>
    dsimp only [scanFlatPrefix, scanD850]
    simp only [Nat.add_eq, Nat.mul_eq]
  | succ n ih =>
    dsimp only
    let cap := rad
    let x := a.D - 6 * i - j
    let y0 := a.W - i - 2 * j
    let D := x + 5 * y0
    let T := a.B + a.hi * (y0 - i) - a.lo * (i - y0)
    rw [scanFlatPrefix.eq_def]
    dsimp only
    cases hle : Nat.ble (a.τ * (m + a.step)) ((j + 1) * a.c)
    · dsimp only
      exact scanLoop_eq a hc rad i j (n + 1) m l rest prior acc hl
    · have htm : a.τ * (m + a.step) ≤ (j + 1) * a.c := Nat.ble_eq.mp hle
      have hδ : min cap ((a.τ * (m + a.step) - 1) / a.c) ≤ j := by
        apply (min_le_right ..).trans
        apply Nat.le_of_lt_succ
        apply (Nat.div_lt_iff_lt_mul hc).mpr
        change a.τ * (m + a.step) - 1 < (j + 1) * a.c
        have hpos : 0 < (j + 1) * a.c := Nat.mul_pos (Nat.succ_pos j) hc
        omega
      have hm_next : Nat.add (a.cut + m + 1) a.step = a.cut + (m + a.step) + 1 := by
        simp only [Nat.add_eq]; omega
      have htm_next : Nat.add (a.τ * (m + a.step)) (a.τ * a.step) = a.τ * (m + a.step + a.step) := by
        simp only [Nat.add_eq, Nat.mul_add]
      have hslot (ll : ℕ) :
          slotConstDT a (a.M * 1048576000) D T ((9961 + quoteHeight71 a.top) * 78125 * D) (D * T)
            ((T + 1) * 1048576000) ((T + 1) * 1048576) (a.cut + m + 1) ll =
          a.slot i j m (min cap ((a.τ * (m + a.step) - 1) / a.c)) ll := by
        rw [slotConstDT_eq a (Nat.succ_pos _) hd]
        have hfix : min (y0 + (min cap ((a.τ * (m + a.step) - 1) / a.c) - j))
            (x + 2 * min cap ((a.τ * (m + a.step) - 1) / a.c)) = y0 := by
          have : y0 ≤ x := hx
          omega
        unfold slot
        dsimp only
        rw [hfix]
      cases rest with
      | zero =>
        rw [scanD850]
        dsimp only
        cases hl1 : Nat.beq l 1
        · have hne1 : l ≠ 1 := fun h => by rw [h] at hl1; cases hl1
          have hz1 : 0 * 2048 + l ≠ 1 := by omega
          have hzmod : (0 * 2048 + l) % 2048 = l := by omega
          rw [if_neg hz1, hzmod]
          dsimp only
          rw [letN_eq, hslot, hm_next, htm_next]
          have hadv : advance (0 * 2048 + l) prior =
              (match Nat.blt (2 * l + 1 - prior) 2048 with
               | true => 0 * 2048 + (2 * l + 1 - prior)
               | false => ((2 * l + 1 - prior) / 2048) * 2048 + (2 * l + 1 - prior) % 2048) := by
            unfold advance
            have h0 : (0 * 2048 + l) / 2048 = 0 := by omega
            rw [h0, hzmod]
            dsimp only
            simp only [show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) % 8 ≠ 7 by decide,
              show (0 : ℕ) % 8 ≠ 6 by decide, if_false, Nat.zero_div, Nat.zero_mod,
              Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
            cases Nat.blt (2 * l + 1 - prior) 2048
            · dsimp only; rw [Nat.mul_comm _ 2048, Nat.div_add_mod]
            · rfl
          simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, qg_mod, qg_div]
          cases hlt : Nat.blt (2 * l + 1 - prior) 2048
          · dsimp only
            rw [ih (m + a.step) _ _ l _ (Nat.mod_lt _ (by decide))]
            rw [hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
          · dsimp only
            rw [ih (m + a.step) _ _ l _ (Nat.blt_eq.mp hlt)]
            rw [hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
        · have heq1 : l = 1 := Nat.beq_eq.mp hl1
          have hz1 : 0 * 2048 + l = 1 := by omega
          rw [if_pos hz1]
          dsimp only
          rw [letN_eq, slotFast_eq]
          simp only [Nat.add_eq, Nat.mul_eq]
      | succ r' =>
        have hz1 : (r' + 1) * 2048 + l ≠ 1 := by omega
        have hzmod : ((r' + 1) * 2048 + l) % 2048 = l := by omega
        rw [scanD850]
        dsimp only
        rw [if_neg hz1, hzmod, letN_eq, hslot, hm_next, htm_next]
        have hst := stepNext_eq (l := l) (rest := r' + 1) (prior := prior) hl
        unfold stepNext at hst
        dsimp only at hst
        cases hr1 : Nat.beq (r' + 1) 1
        · rw [hr1] at hst; dsimp only at hst
          dsimp only; rw [letN_eq, letN_eq]
          cases hu7 : Nat.beq (Nat.mod (r' + 1) 8) 7
          · rw [hu7] at hst; dsimp only at hst
            dsimp only
            cases hu6 : Nat.beq (Nat.mod (r' + 1) 8) 6
            · rw [hu6] at hst; dsimp only at hst
              dsimp only
              cases hlt : Nat.blt (Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) (Nat.mod (r' + 1) 8)) 2048
              · rw [hlt] at hst; dsimp only at hst
                dsimp only; rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
              · rw [hlt] at hst; dsimp only at hst
                dsimp only; rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
            · rw [hu6] at hst; dsimp only at hst
              dsimp only
              rw [show Nat.blt 0 2048 = true from rfl] at hst ⊢; dsimp only at hst ⊢
              rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
          · rw [hu7] at hst; dsimp only at hst
            dsimp only; rw [letN_eq, letN_eq]
            rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
        · rw [hr1] at hst; dsimp only at hst
          dsimp only
          rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]

private theorem scanStart20_eq (a : Page) (hc : 0 < a.c) (rad : ℕ) (i j l r : ℕ) (hl : l < 2048) :
    let cap := rad
    scanStart20 a ((9961 + quoteHeight71 a.top) * 78125) (a.M * 1048576000) (a.τ * a.step) i j
      (a.D - 6*i - j) (a.W - i - 2*j) cap (cap*a.c) l r = a.scanD850 i j rad 144 0 (r*2048+l) 0 := by
  dsimp only
  unfold scanStart20
  cases hcond : Nat.ble (a.W - i - 2 * j) (a.D - 6 * i - j) &&
      Nat.blt (Nat.add (a.D - 6 * i - j) (Nat.mul 5 (a.W - i - 2 * j))) 2130706433
  · have h := scanLoop_eq a hc rad i j 144 0 l r 0 0 hl
    dsimp only at h
    rw [Nat.zero_add,Nat.mul_zero,Nat.zero_add,show a.cut+0+1=a.cut+1 by omega] at h
    exact h
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.add_eq, Nat.mul_eq] at hcond
    rw [letN_eq]
    simp only [Nat.add_eq, Nat.mul_eq]
    cases hflat : Nat.ble rad j || Nat.ble (144 * (a.τ * a.step)) ((j + 1) * a.c)
    · cases hpref : Nat.ble (a.τ * a.step) ((j + 1) * a.c)
      · have h := scanLoop_eq a hc rad i j 144 0 l r 0 0 hl
        dsimp only at h
        rw [Nat.zero_add,Nat.mul_zero,Nat.zero_add,show a.cut+0+1=a.cut+1 by omega] at h
        exact h
      · simp only [letN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.mul_comm 1048576000, Nat.mul_comm 1048576]
        have h := scanFlatPrefix_eq a hc rad i j 144 0 l r 0 0 hl hcond.1 hcond.2
        dsimp only at h
        rw [Nat.zero_add,Nat.mul_zero,Nat.zero_add,show a.cut+0+1=a.cut+1 by omega] at h
        exact h
    · simp only [Bool.or_eq_true, Nat.ble_eq] at hflat
      have ok : rad ≤ j ∨ a.τ * (144 * a.step) ≤ (j + 1) * a.c := by
        rcases hflat with h1 | h2
        · exact Or.inl h1
        · right; rw [← Nat.mul_assoc, Nat.mul_comm a.τ 144, Nat.mul_assoc]; exact h2
      simp only [letN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.mul_comm 1048576000, Nat.mul_comm 1048576]
      have h := scanFlat20_eq a hc rad i j 144 0 l r 0 0 hl hcond.1 ok hcond.2 (by omega)
      dsimp only at h
      rw [Nat.mul_zero,Nat.zero_add,show a.cut+0+1=a.cut+1 by omega] at h
      exact h

theorem evalD850_eq (a : Page) (hc : 0 < a.c) (i j rad z : ℕ) :
    a.evalD850 i j rad z = a.scanD850 i j rad 144 0 z 0 := by
  have h := scanStart20_eq a hc rad i j (z%2048) (z/2048) (Nat.mod_lt z (by decide))
  dsimp only at h
  rw [show z / 2048 * 2048 + z % 2048 = z by omega] at h
  exact h

end Iris71.Geo.Radial.Sextic.Page
end
end

section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {i j m n z r δ s e x h l b u v k : ℕ}

/-- The three stamp inequalities and the price are monotone in both sizes. -/
theorem shrink850 {d e D E m M p h l Q K : ℕ}
    (h₁ : d ≤ D) (h₂ : e ≤ E) (ht : Stamp D E m M p h l Q K) :
    Stamp d e m M p h l Q K ∧ units d e l ≤ units D E l := by
  have prod := Nat.mul_le_mul h₁ h₂
  have plus := Nat.add_le_add_right h₂ 1
  have cross := Nat.mul_le_mul_right (1024-l) prod
  have edge := Nat.mul_le_mul_right m plus
  constructor
  · refine ⟨ht.positive,h₁.trans_lt ht.power,ht.angle,ht.distance,ht.floor,ht.ceil,?_,?_⟩
    · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁))).trans ht.small
    · rcases ht.test with (h|h)|⟨hq,hl,h⟩
      · exact Or.inl (Or.inl (lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ cross)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ edge))) h))
      · exact Or.inl (Or.inr (lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ cross)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ edge))) h))
      · refine Or.inr ⟨hq,hl,?_⟩
        have hcoef : 5200*l*1024 ≤ 8900*1024^2+1000*l^2 := by
          have h1 : 5200*l*1024 ≤ 5200*1024*1024 :=
            Nat.mul_le_mul_right 1024 (Nat.mul_le_mul_left 5200 ht.angle)
          have h2 : 5200*1024*1024 ≤ 8900*1024^2 := by decide
          exact (h1.trans h2).trans (Nat.le_add_right _ _)
        have bound := Nat.mul_le_mul_left (D*E*(1024-l)-d*e*(1024-l)) hcoef
        rw [Nat.sub_mul, Nat.sub_mul] at bound
        have ha := Nat.mul_le_mul_right (8900*1024^2+1000*l^2) cross
        have hb := Nat.mul_le_mul_right (5200*l*1024) cross
        have hc := Nat.mul_le_mul_right 1024 (Nat.mul_le_mul_left 3
          (Nat.mul_le_mul_right (1024^2) (Nat.mul_le_mul_right 1000 edge)))
        omega
  · unfold units
    split
    · exact le_rfl
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ prod)) (Nat.mul_le_mul_right _ plus)

theorem cap_diag850 (hs : s ≤ i+j) (hi : v ≤ i) (hj : u ≤ j) :
    a.cap i-j ≤ a.radius850 s v u := by
  unfold cap radius850
  omega

theorem diag_geom850 (h : a.Matches q) (hj0 : 6*i+j ≤ a.D ∧ i+2*j ≤ a.W) (hs : s ≤ i+j)
    (hi : v ≤ i) (hj : u ≤ j) (δ : ℕ) :
    let x := a.D-s-5*v
    let y := a.W+v-2*s
    let g := min (y+(δ-u)) (x+2*δ)
    jetCap q i j δ ≤ x+5*g ∧ tagCap q.B a.lo a.hi i (reach q i j δ) ≤
      a.B+a.hi*(g-v)-a.lo*(v-g) := by
  let x := a.D-s-5*v
  let y := a.W+v-2*s
  let g := min (y+(δ-u)) (x+2*δ)
  have hh : reach q i j δ + v ≤ g+i := by
    unfold reach width
    rw [h.max]
    simp only [Tray.room,Tray.depth,h.six,h.linear,h.total,h.room,one_mul]
    unfold g x y
    omega
  constructor
  · unfold jetCap
    simp only [Tray.depth,h.six,h.total]
    change a.D-6*i-j + 5*reach q i j δ ≤ x+5*g
    unfold x
    omega
  · rw [tagCap,h.tags]
    change _ ≤ a.B+a.hi*(g-v)-a.lo*(v-g)
    have h₁ := Nat.mul_le_mul_left a.hi (show reach q i j δ-i ≤ g-v by omega)
    have h₂ := Nat.mul_le_mul_left a.lo (show v-g ≤ i-reach q i j δ by omega)
    omega

theorem diag_slot850 (h : a.Matches q) (hj0 : 6*i+j ≤ a.D ∧ i+2*j ≤ a.W) (hs : s ≤ i+j)
    (hi : v ≤ i) (hj : u ≤ j) (hm : m ≤ n)
    (hd : δ ≤ a.radius850 s v u)
    (hd' : shift a.τ a.c n ≤ δ ∨ a.radius850 s v u ≤ δ)
    (ht : (a.surface850 s v u).slot v u m δ l < reject) :
    a.paysAt q i j n ((a.surface850 s v u).slot v u m δ l) := by
  let b := a.surface850 s v u
  let x := a.D-s-5*v
  let y := a.W+v-2*s
  let g := min (y+(δ-u)) (x+2*δ)
  let D := x+5*g
  let E := a.B+a.hi*(g-v)-a.lo*(v-g)
  have heq : (a.surface850 s v u).slot v u m δ l =
      if b.stampTest D E (a.cut+m+1) l then units D E l else reject := by
    have hx : b.D-6*v-u=x := by unfold b surface850 x;dsimp only;omega
    have hy : b.W-v-2*u=y := by unfold b surface850 y;dsimp only;omega
    change b.slot v u m δ l = _
    rw [slot,hx,hy]
    rfl
  rw [heq] at ht ⊢
  have good : b.stampTest D E (a.cut+m+1) l = true := by
    split at ht
    · assumption
    exact False.elim ((lt_irrefl reject) ht)
  rw [ite_eq_left good]
  obtain ⟨Q,K,cert⟩ := stamp_ok (Nat.succ_pos _) good
  refine ⟨i,j,m,δ,l,Q,K,le_rfl,le_rfl,hm,?_,?_⟩
  · rw [h.max]
    exact hd'.imp_right (fun hh => (cap_diag850 hs hi hj).trans hh)
  obtain ⟨hd,he⟩ := diag_geom850 h hj0 hs hi hj δ
  exact shrink850 hd he cert

theorem scanD850_paid (h : a.Matches q) (hj0 : 6*i+j ≤ a.D ∧ i+2*j ≤ a.W) (hs : s ≤ i+j)
    (hi : v ≤ i) (hj : u ≤ j) (ha : 0 < a.step)
    (f m z prior : ℕ) (hm : m+f*a.step ≤ a.length)
    (ht : (a.surface850 s v u).scanD850 v u (a.radius850 s v u) f m z prior < reject) :
    a.Paid q i j m ((a.surface850 s v u).scanD850 v u (a.radius850 s v u) f m z prior) := by
  induction f generalizing m z prior with
  | zero => rw [scanD850] at ht;exact False.elim ((lt_irrefl _) ht)
  | succ f ih =>
    let b := a.surface850 s v u
    let t := a.radius850 s v u
    let δ := min t ((a.τ*(m+a.step)-1)/a.c)
    rw [scanD850] at ht ⊢
    by_cases hz : z = 1
    · simp only [hz,ite_true] at ht ⊢
      refine ⟨fun _ => 0,by simp,?_⟩
      intro k hk
      simp only [ite_self]
      have hy := diag_slot850 h hj0 hs hi hj hk (le_rfl : t ≤ a.radius850 s v u) (Or.inr le_rfl) ht
      have he : b.slot v u m t 0 = 0 := by
        change b.slot v u m t 0 < reject at ht
        simp only [slot,ite_true] at ht ⊢
        split at ht
        next hx => simp only [hx,ite_true]
        exact False.elim ((lt_irrefl _) ht)
      change a.paysAt q i j k (b.slot v u m t 0) at hy
      rwa [he] at hy
    · simp only [hz,ite_false] at ht ⊢
      rw [Nat.succ_mul] at hm
      change a.step*b.slot v u m δ (z%2048) +
        b.scanD850 v u t f (m+a.step) (advance z prior) (z%2048) < reject at ht
      have ht₀ : b.slot v u m δ (z%2048) < reject :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) ((Nat.le_add_right _ _).trans_lt ht)
      refine Paid.extend (ih (m+a.step) (advance z prior) (z%2048) (by omega) ((Nat.le_add_left _ _).trans_lt ht))
        (by omega) ?_
      intro k hk hk'
      refine diag_slot850 h hj0 hs hi hj hk (min_le_left _ _) ?_ ht₀
      have hh : shift a.τ a.c k ≤ (a.τ*(m+a.step)-1)/a.c :=
        Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left a.τ hk') _)
      change shift a.τ a.c k ≤ δ ∨ t ≤ δ
      omega

theorem leastD850 (h : a.Matches q) (hj0 : 6*i+j ≤ a.D ∧ i+2*j ≤ a.W) (hs : s ≤ i+j)
    (hi : v ≤ i) (hj : u ≤ j) (ha : 0 < a.step) (hc : 0 < a.c) (z : ℕ) :
    a.least q i j ≤ a.pointD850 s v u z := by
  rw [pointD850, evalD850_eq (a.surface850 s v u) hc]
  apply Nat.sInf_le
  by_cases hn : (a.surface850 s v u).scanD850 v u (a.radius850 s v u) 144 0 z 0 < reject
  · exact Or.inl (scanD850_paid h hj0 hs hi hj ha 144 0 z 0 (by unfold length;omega) hn)
  exact Or.inr (le_of_not_gt hn)

def lineD850 (a : Page) (q : Tray) (s : ℕ) :=
  ∑ j ∈ Ico (a.low850 s) (a.high850 s (s+1)), a.least q (s-j) j

theorem reindex850 (a : Page) (q : Tray)
    (ht : a.stop ≤ min (a.D/6) a.W + 1) :
    ∑ i ∈ Ico 0 a.stop, a.line q i = ∑ s ∈ Ico 0 a.maxD850, a.lineD850 q s := by
  unfold line lineD850
  rw [Finset.sum_sigma' (σ := fun _ : ℕ => ℕ),Finset.sum_sigma' (σ := fun _ : ℕ => ℕ)]
  refine Finset.sum_bij' (fun p _ => ⟨p.1+p.2,p.2⟩) (fun p _ => ⟨p.1-p.2,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hp
    simp only [mem_sigma,mem_Ico,mem_range,low850,high850,cap,maxD850] at hp ⊢
    omega
  · rintro ⟨s,j⟩ hp
    simp only [mem_sigma,mem_Ico,mem_range,low850,high850,cap,maxD850] at hp ⊢
    omega
  · rintro ⟨i,j⟩ hp
    simp only [Nat.add_sub_cancel]
  · rintro ⟨s,j⟩ hp
    simp only [mem_sigma,mem_Ico,high850] at hp
    simp only [Nat.sub_add_cancel (show j ≤ s by omega)]
  · rintro ⟨i,j⟩ hp
    simp only [Nat.add_sub_cancel]

def DiagAudit (a : Page) (i j v : ℕ) : Prop :=
  i ≤ j ∧ ∀ q, a.Matches q → ∑ x ∈ Ico i j, a.lineD850 q x ≤ v

theorem DiagAudit.append (h : a.DiagAudit i j u) (h' : a.DiagAudit j k v) :
    a.DiagAudit i k (u+v) := by
  refine ⟨h.1.trans h'.1,fun q hq => ?_⟩
  rw [← sum_Ico_consecutive _ h.1 h'.1]
  exact Nat.add_le_add (h.2 q hq) (h'.2 q hq)

theorem DiagAudit.done (h : a.DiagAudit 0 j u)
    (ok : a.stop ≤ min (a.D/6) a.W + 1 ∧ j = a.maxD850 ∧ u ≤ v) :
    a.Audit 0 a.stop v := by
  refine ⟨Nat.zero_le _,fun q hm => ?_⟩
  rw [reindex850 a q ok.1,← ok.2.1]
  exact (h.2 q hm).trans ok.2.2

theorem triStep101 (n : ℕ) : tri101 (n+1) = tri101 n + n := by
  have hn : n ≤ n*n := by
    by_cases hz : n = 0
    · simp [hz]
    exact Nat.le_mul_of_pos_right n (by omega)
  unfold tri101
  rw [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_sub, Nat.mul_one]
  omega

theorem sumClip101 (k : ℕ) (h : s ≤ e) :
    clip101 s e k = ∑ x ∈ Ico s e, (k-(x+1)) := by
  have ht : tri101 (k-s) = (∑ x ∈ Ico s e, (k-(x+1))) + tri101 (k-e) := by
    induction e, h using Nat.le_induction with
    | base => simp
    | succ e he ih =>
      rw [sum_Ico_succ_top he]
      by_cases hk : e < k
      · rw [show k-e = k-(e+1)+1 by omega, triStep101] at ih
        omega
      rw [show k-e = 0 by omega] at ih
      rw [show k-(e+1) = 0 by omega]
      omega
  unfold clip101
  omega

theorem weight_eq101 (h : s ≤ e) (hl : l ≤ b) :
    weight101 s e l b = ∑ x ∈ Ico s e, (min b (x+1)-l) := by
  have ht : (e-s)*(b-l)+clip101 s e l =
      (∑ x ∈ Ico s e, (min b (x+1)-l)) + clip101 s e b := by
    rw [sumClip101 l h, sumClip101 b h, ← sum_add_distrib,
      show (e-s)*(b-l) = ∑ _x ∈ Ico s e, (b-l) by rw [sum_const,Nat.card_Ico,smul_eq_mul],
      ← sum_add_distrib]
    exact sum_congr rfl (fun x _ => by omega)
  unfold weight101
  omega

theorem rowT101_ok (hm : a.Matches q) (ha : 0 < a.step) (hc : 0 < a.c)
    (hs : s ≤ e) (w : List (ℕ × ℕ))
    (hr : a.rowT101 s e (a.high850 s e) l w < reject) :
    ∑ x ∈ Ico s e, ∑ j ∈ Ico (max l (a.low850 x)) (a.high850 x (x+1)), a.least q (x-j) j ≤
      a.rowT101 s e (a.high850 s e) l w := by
  induction w generalizing l with
  | nil =>
    rw [rowT101] at hr
    split at hr
    · have he : ∀ x ∈ Ico s e, a.high850 x (x+1) ≤ max l (a.low850 x) := by
        intro x hx
        rw [mem_Ico] at hx
        unfold high850 at *
        omega
      rw [sum_eq_zero (fun x hx => by rw [Ico_eq_empty_of_le (he x hx),sum_empty])]
      exact Nat.zero_le _
    exact False.elim ((lt_irrefl _) hr)
  | cons w ws ih =>
    rcases w with ⟨b,z⟩
    rw [rowT101] at hr ⊢
    have hb : l ≤ b := by
      by_contra hb
      rw [if_neg hb] at hr
      exact (lt_irrefl _) hr
    rw [if_pos hb] at hr ⊢
    have htail := ih ((Nat.le_add_left _ _).trans_lt hr)
    refine le_trans ?_ (Nat.add_le_add le_rfl htail)
    rw [weight_eq101 hs hb, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    rw [mem_Ico] at hx
    let lns := max l (a.low850 x)
    let hnx := a.high850 x (x+1)
    let yn := max b (a.low850 x)
    change ∑ j ∈ Ico lns hnx, a.least q (x-j) j ≤ _
    by_cases hL : hnx ≤ lns
    · rw [Ico_eq_empty_of_le hL,sum_empty]
      exact Nat.zero_le _
    have hLY : lns ≤ yn := max_le_max_right _ hb
    rw [← sum_Ico_consecutive _ (show lns ≤ min yn hnx by omega) (min_le_right _ _)]
    apply Nat.add_le_add
    · calc
        _ ≤ ∑ _ ∈ Ico lns (min yn hnx), a.pointD850 s (s+1-b) l z := by
          apply sum_le_sum
          intro j hj
          simp only [mem_Ico,lns,yn,hnx,low850,high850] at hj
          exact leastD850 hm (by omega) (by omega) (by omega) (by omega) ha hc z
        _ ≤ _ := by
          rw [sum_const,Nat.card_Ico,smul_eq_mul]
          exact Nat.mul_le_mul_right _ (by unfold lns yn hnx high850;omega)
    · by_cases hy : yn ≤ hnx
      · rw [min_eq_left hy]
      rw [min_eq_right (le_of_not_ge hy),Ico_self,sum_empty]
      exact Nat.zero_le _

theorem gatherT101 (w : List (ℕ × ℕ))
    (cert : 0 < a.step ∧ 0 < a.c ∧ s < e ∧ v < reject ∧
      a.rowT101 s e (a.high850 s e) (a.low850 s) w ≤ v) : a.DiagAudit s e v := by
  obtain ⟨ha,hc,hs,hv,hw⟩ := cert
  refine ⟨hs.le,fun q hm => le_trans ?_ hw⟩
  refine le_trans ?_ (rowT101_ok hm ha hc hs.le w (hw.trans_lt hv))
  apply sum_le_sum
  intro x hx
  rw [mem_Ico] at hx
  have he : a.low850 s ≤ a.low850 x := by unfold low850;omega
  rw [max_eq_right he]
  exact le_rfl

theorem packT101_ok (ds : ℕ) (xs : List (List (ℕ × ℕ)))
    (cert : 0 < a.step ∧ 0 < a.c ∧ s ≤ e ∧ 0 < ds ∧ v < reject ∧
      a.packT101 e ds s xs ≤ v) : a.DiagAudit s e v := by
  induction xs generalizing s v with
  | nil =>
    obtain ⟨_,_,hs,_,hv,hw⟩ := cert
    rw [packT101] at hw
    split at hw
    · exact ⟨hs,fun _ _ => by rw [Ico_eq_empty_of_le (by omega),sum_empty];exact Nat.zero_le _⟩
    exact False.elim ((not_lt_of_ge hw) hv)
  | cons w ws ih =>
    obtain ⟨ha,hc,hs,hd,hv,hw⟩ := cert
    by_cases he : e ≤ s
    · exact ⟨hs,fun _ _ => by rw [Ico_eq_empty_of_le he,sum_empty];exact Nat.zero_le _⟩
    rw [packT101] at hw
    let t := min (s+ds) e
    let b := a.rowT101 s t (a.high850 s t) (a.low850 s) w
    let u := a.packT101 e ds t ws
    change b+u ≤ v at hw
    have hb : a.DiagAudit s t b :=
      gatherT101 w ⟨ha,hc,by unfold t;omega,by omega,le_rfl⟩
    have hu : a.DiagAudit t e u :=
      ih ⟨ha,hc,min_le_right _ _,hd,by omega,le_rfl⟩
    exact ⟨hs,fun q hq => ((hb.append hu).2 q hq).trans hw⟩

theorem DiagStamped.audit (h : a.DiagStamped s e v) : a.DiagAudit s e v := by
  induction h with
  | packT101 ds xs cert => exact packT101_ok ds xs cert
  | append _ _ hl hr => exact hl.append hr

end Iris71.Geo.Radial.Sextic.Page
end
end

section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Page
variable {a : Page} {i j v : ℕ}
theorem DStamp.audit (h : a.DStamp i j v) : a.Audit i j v := by
  cases h with
  | diag hd ok => exact hd.audit.done ok
end Iris71.Geo.Radial.Sextic.Page
end
end
end PackDiagonal6

section PackSexticSupply
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
open Iris71.Geo.Radial.Quintic (drift depthTail blocks_eq)

section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Sextic
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical

structure Book where
  p : Page
  x : Stock
  J : ℕ
  A : ℕ
  al : ℕ
  ah : ℕ
  lo : ℕ
  simple : ℕ
  save : ℕ
  fee : ℕ
  F : ℕ
  tailCount : ℕ
  V : ℕ

namespace Book
def rail (r : Book) (b : ℕ) := min r.p.stop ((r.p.B-1)/b+1)
def panel (r : Book) (a b : ℕ) : Tray := ⟨6,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent (h m : ℕ) := 47275+h-2*m
def breadth (r : Book) (h : ℕ) := 3*(h-r.save)
def full (r : Book) := jets6 (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail (r : Book) := r.tailCount*r.A*r.p.B
def margin (r : Book) (h : ℤ) : ℤ :=
  let y : ℤ := r.p.τ+h-r.lo
  let z : ℤ := r.p.c+3*(h-r.lo)
  6*1024^2*r.x.bank r.J r.A r.p.B h -
    36*(1024^2*(2*h*r.F+y*r.p.cut*r.full+z*r.tail)+6*y*p7000*r.V)

def Ready (r : Book) : Prop :=
  r.x.D=r.p.D ∧ r.x.W=r.p.W ∧ 0<r.A ∧ 0<r.p.B ∧ 0<r.p.lo ∧
  r.p.W < p7000 ∧ r.A+r.ah*(r.p.W+r.p.W/2) ≤ p7000 ∧
  (r.p.D < 6*r.p.stop ∨ r.p.W < r.p.stop ∨ r.p.B ≤ r.p.lo*r.p.stop) ∧
  r.p.c = 3*(r.lo-r.save) ∧ r.p.τ = 47275+r.lo-2*r.simple ∧
  0 < r.p.c ∧ r.p.c ≤ 3*r.p.τ ∧ 2*r.lo ≤ r.p.c ∧
  p7000*r.p.M+5000*p7000*r.p.hi ≤ r.fee*100000000000000 ∧
  970 ≤ r.lo ∧ r.lo < r.p.top ∧ r.p.top ≤ 5526 ∧ r.simple ≤ r.lo ∧
  Mixed.altitude r.x.S r.p.D r.p.W r.p.top ≤ 6*K1.p ∧
  2*r.J ≤ r.p.W ∧ r.p.W+2*r.J ≤ r.p.D ∧ 2*r.x.S+8*r.J ≤ r.p.W+2*r.p.D ∧
  r.p.D*(131071+r.lo-2*r.lo) ≤ r.x.S*178305+r.p.W ∧
  r.V < Page.reject ∧ 0 < r.margin (max r.lo (if r.lo = 1000 then 1209 else if r.lo = 1468 then 1635 else 1049) : ℕ) ∧ 0 < r.margin r.p.top ∧ (if r.lo = 1000 then 1209 else if r.lo = 1468 then 1635 else 1049) < r.p.top
instance (r : Book) : Decidable r.Ready := by unfold Ready;infer_instance

structure Checked (r : Book) : Prop where
  stock : r.x.Verified
  audit : r.p.Audit 0 r.p.stop r.V
  drift : Quintic.drift r.p.D r.p.W r.A r.p.B 6 r.al r.p.lo r.p.stop = r.F
  tails : depthTail r.p.D r.p.W = r.tailCount
  ready : r.Ready

variable {r : Book} {a b h m : ℕ}

theorem interpolate (r : Book) (l t h : ℤ) :
    (t-l)*r.margin h=(t-h)*r.margin l+(h-l)*r.margin t := by
  unfold margin Stock.bank
  ring

theorem profit (ok : r.Checked) (low : r.lo ≤ h) (cut : (if r.lo = 1000 then 1209 else if r.lo = 1468 then 1635 else 1049) ≤ h) (high : h ≤ r.p.top) : 0 < r.margin h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop⟩ := ok.ready
  have hl : ((max r.lo (if r.lo = 1000 then 1209 else if r.lo = 1468 then 1635 else 1049) : ℕ):ℤ) ≤ h := by exact_mod_cast (max_le low cut)
  have ht : (h:ℤ) ≤ r.p.top := by exact_mod_cast high
  have hl' : ((max r.lo (if r.lo = 1000 then 1209 else if r.lo = 1468 then 1635 else 1049) : ℕ):ℤ) < r.p.top := by omega
  have hm := interpolate r (max r.lo (if r.lo = 1000 then 1209 else if r.lo = 1468 then 1635 else 1049) : ℕ) r.p.top h
  have hh : 0 < ((r.p.top:ℤ)-((max r.lo (if r.lo = 1000 then 1209 else if r.lo = 1468 then 1635 else 1049) : ℕ):ℤ))*r.margin h := by
    rw [hm]
    rcases lt_or_eq_of_le hl with h'|h'
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
        (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
  exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)

theorem drift_le (ok : r.Checked) (ha : r.al ≤ a) (hb : r.p.lo ≤ b) :
    driftSix (r.panel a b) (r.rail b) ≤ r.F := by
  rw [← ok.drift,drift,blocks_eq]
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
  unfold driftSix
  apply sum_le_sum
  intro i _
  simp only [boxSix,panel,one_mul,Nat.sub_zero,mul_zero]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)

theorem tail_eq (ok : r.Checked) (a b : ℕ) :
    tailSix (r.panel a b) = r.tail := by
  rw [tail,← ok.tails,depthTail,blocks_eq]
  simp only [tailSix,limit,Tray.depth,Tray.room,panel,boxSix,mul_zero,Nat.sub_zero,sum_mul]

end Book
end Iris71.Geo.Radial.Sextic
end

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Sextic.Book
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable {r : Book} {a b h m : ℕ}

structure Window (r : Book) (a b h m : ℕ) : Prop where
  low : r.lo ≤ h
  cutoff : (if r.lo = 1000 then 1209 else if r.lo = 1468 then 1635 else 1049) ≤ h
  high : h ≤ r.p.top
  simple : r.simple ≤ m
  cap : m ≤ h
  tags : r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi

theorem fits (ok : r.Checked) (w : r.Window a b h m) : Mixed.Fits r.x.S r.p.D r.p.W r.J h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩ := ok.ready
  have low := w.low
  have high := w.high
  refine ⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
  · apply le_trans _ hh
    unfold Mixed.altitude
    gcongr
  · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase

theorem height (ok : r.Checked) (w : r.Window a b h m) :
    2*h ≤ r.breadth h ∧ tangent h m ≤ r.p.τ+(h-r.lo) ∧ r.breadth h = r.p.c+3*(h-r.lo) ∧
    tangent h m*r.p.c ≤ r.p.τ*r.breadth h := by
  obtain ⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩ := ok.ready
  have low := w.low
  have hn := w.simple
  have hy : tangent h m ≤ r.p.τ+(h-r.lo) := by unfold tangent;omega
  have hz : r.breadth h = r.p.c+3*(h-r.lo) := by unfold breadth;omega
  refine ⟨by omega,hy,hz,?_⟩
  rw [hz]
  linarith only [Nat.mul_le_mul_right r.p.c hy,Nat.mul_le_mul_right (h-r.lo) hs]

theorem within (ok : r.Checked) (w : r.Window a b h m) :
    r.p.Within (r.panel a b) (tangent h m) (r.breadth h) (r.rail b) r.fee := by
  obtain ⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩ := ok.ready
  obtain ⟨_,ha',hb,hb'⟩ := w.tags
  have hp : 0 < b := hlo.trans_le hb
  have hz := height ok w
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,hc,
    (by omega),hz.2.2.2,?_⟩
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
  · intro i hi
    change b*i < r.p.B
    have hu : i ≤ (r.p.B-1)/b := by unfold rail at hi;omega
    rw [mul_comm]
    have := (Nat.le_div_iff_mul_le hp).mp hu
    omega
  · simp only [panel]
    have hh := Nat.mul_le_mul_right r.p.stop hb
    have he : r.p.B-1 < ((r.p.B-1)/b+1)*b :=
      (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    rw [mul_comm _ b] at he
    unfold rail
    rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
    · rw [min_eq_left h];omega
    · rw [min_eq_right h];omega
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (5000*p7000) hb') (p7000*r.p.M)) hfee

end Iris71.Geo.Radial.Sextic.Book
end

section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Sextic.Book
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable {r : Book} {a b h m : ℕ}

theorem cash (ok : r.Checked) (w : r.Window a b h m) :
    36*(r.p.totalSix (r.panel a b) (tangent h m) (2*h) (r.breadth h) (r.rail b) r.V : ℤ) <
      6*1024^2*Mixed.income r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h := by
  obtain ⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := ok.ready
  have hx := profit ok w.low w.cutoff w.high
  have hs := Stock.bank_le ok.stock r.J r.A r.p.B h ha hB (fits ok w).stop
  rw [hd,hw] at hs
  have hy := height ok w
  have low := w.low
  have hh : (r.p.totalSix (r.panel a b) (tangent h m) (2*h) (r.breadth h) (r.rail b) r.V : ℤ) ≤
      1024^2*(2*(h:ℤ)*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
        (r.p.c+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*p7000*r.V := by
    have h₁ : (tangent h m:ℤ) ≤ r.p.τ+h-(r.lo:ℤ) := by omega
    have h₂ : (r.breadth h:ℤ) = r.p.c+3*((h:ℤ)-r.lo) := by omega
    have h₃ := drift_le ok w.tags.1 w.tags.2.2.1
    have h₄ : boxSix (r.panel a b) 0 0 = r.full := by simp [panel,boxSix,full]
    rw [Page.totalSix,h₄,tail_eq ok]
    push_cast
    rw [h₂]
    gcongr
  unfold margin at hx
  dsimp only at hx
  linarith only [hh,hx,hs]

theorem produce (ok : r.Checked) (w : r.Window a b h m) :
    ∃ f, Receipt (r.panel a b) (tangent h m) (2*h) (r.breadth h) r.x.S r.J h r.p.cut (r.rail b)
      r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩ := ok.ready
  exact ok.audit.receipt hv (within ok w) (cash ok w)

end Iris71.Geo.Radial.Sextic.Book
end

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
namespace Iris71.Geo.Radial.Sextic.Catalog

/-- A row of the price table, on an inclusive range of tags. -/
def Row (l t s k f A B x y : ℕ) : Prop :=
  ∀ a b, A ≤ a → a ≤ B → x ≤ b → b ≤ y →
    ∃ r : Book, r.Checked ∧ r.lo=l ∧ r.p.top=t ∧ r.simple=s ∧ r.save=k ∧
      r.fee=f ∧ r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi

theorem Row.single {r : Book} (ok : r.Checked) :
    Row r.lo r.p.top r.simple r.save r.fee r.al r.ah r.p.lo r.p.hi :=
  fun _ _ ha ha' hb hb' => ⟨r,ok,rfl,rfl,rfl,rfl,rfl,ha,ha',hb,hb'⟩

variable {l t s k f A B x y : ℕ}

theorem Row.extend (m : ℕ) (u : Row l t s k f A B x m) (v : Row l t s k f A B (m+1) y) :
    Row l t s k f A B x y := by
  intro a b ha ha' hb hb'
  rcases le_or_gt b m with h|h
  · exact u a b ha ha' hb h
  · exact v a b ha ha' h hb'


def charge (a : ℕ) : ℕ :=
  if a ≤ 900 then 760 else if a ≤ 3000 then 810 else if a ≤ 6000 then 860 else 930

def Lane (l t s k : ℕ) : Prop :=
  Row l t s k 760 1 900 1 24 ∧ Row l t s k 810 901 3000 1 24 ∧
  Row l t s k 860 3001 6000 1 24 ∧ Row l t s k 930 6001 11000 1 24

theorem Lane.find (u : Lane l t s k) {a b : ℕ}
    (ha : 0 < a) (ha' : a ≤ 11000) (hb : 0 < b) (hb' : b ≤ 24) :
    ∃ r : Book, r.Checked ∧ r.lo=l ∧ r.p.top=t ∧ r.simple=s ∧ r.save=k ∧
      r.fee=charge a ∧ r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi := by
  unfold charge
  split_ifs with r n q
  · exact u.1 a b ha r hb hb'
  · exact u.2.1 a b (by omega) n hb hb'
  · exact u.2.2.1 a b (by omega) q hb hb'
  · exact u.2.2.2 a b (by omega) ha' hb hb'

end Iris71.Geo.Radial.Sextic.Catalog
end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

/-- A single mixed lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem count_subset (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F = 6) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*43 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h τ c)
    (fit : Mixed.Fits S d₀ w₀ J h) (ht : 2*h ≤ c) (hA : 0 < A) (hB : 0 < B)
    (hi : d₀ < 6*I₀ ∨ w₀ < I₀ ∨ A ≤ planeA F*I₀ ∨ B ≤ planeB F*I₀)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, Pricing (tray F A B d₀ w₀) i τ (2*h) c cut p7000 M R₀ μ (b i))
    (hsurplus : 36 * bill (tray F A B d₀ w₀) τ (2*h) c cut I₀ R₀ b <
      (income S d₀ w₀ J (A-1) (B-1) h:ℚ)) :
    Γ.card < M + 5000*p7000*planeB F := by
  obtain ⟨nh,U,u⟩ := obtain_mixed (A-1) (B-1) ch agree he hlift fit ht
  have hh := fit.low
  refine bound l graph light hx hy ha ha' hb on₀ hprice hμ hr (by omega) ht u.cap
    (bundle g s U₀ A B d₀ w₀ τ (2*h) c) (fun _ => bundle_box_six F hA hB)
    (fun _ _ hv _ hz => bundle_contact _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
  · apply bin_empty
    simpa only [tray,hx,hy,one_mul,mul_zero,add_zero] using hi
  · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.sum_rank) (by norm_num)
end Iris71.Geo.Radial.Sextic
end
end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

variable {τ₀ c₀ lo hi top fee : ℕ}
theorem subset_of_receipt (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F = 6) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*43 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h τ c)
    (fit : Mixed.Fits S d₀ w₀ J h) (ht : 2*h ≤ c)
    (b : ℕ → ℕ → ℕ → ℕ) (hprice' : μ ≤ rate p7000 top)
    (rc : Receipt (tray F A B d₀ w₀) τ (2*h) c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b) :
    Γ.card < fee*100000000000000 := by
  have hc := rc.motion
  have hτ := hc.trans_le hlift.2.1
  refine lt_of_lt_of_le ?_ rc.cost
  refine count_subset l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
    rc.tag rc.span rc.endBox (fun i j m => quoteUnits p7000 (b i j m)) ?_ (surplus rc.surplus)
  intro i hi'
  exact (of_cells rc.low rc.high rc.tag rc.budget (rc.active i hi') rc.steps rc.motion rc.ceiling
    hμ hprice' (b i) (rc.cover i hi')).pricing hc hτ rc.char (2*h)
end Iris71.Geo.Radial.Sextic
end
end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

variable {book : Book} {m : ℕ}

/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem Book.label_bound (ok : book.Checked) (win : book.Window (planeA F) (planeB F) h m)
    (hx : planeX F = 6) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*43 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h (Book.tangent h m) (book.breadth h))
    (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hprice' : μ ≤ rate p7000 book.p.top) :
    Γ.card < book.fee*100000000000000 := by
  obtain ⟨b,hb'⟩ := Book.produce ok win
  have hf : tray F book.A book.p.B book.p.D book.p.W = book.panel (planeA F) (planeB F) := by
    simp only [tray,hx,hy,Book.panel]
  rw [← hf] at hb'
  exact subset_of_receipt l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
    (Book.fits ok win) (Book.height ok win).1 b hprice' hb'
end Iris71.Geo.Radial.Sextic
end
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Catalog
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d h m l t j k : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

theorem Lane.price (u : Lane l t j k) (cutoff : (if l = 1000 then 1209 else if l = 1468 then 1635 else 1049) ≤ h)
    (hl : l ≤ h) (hu : h ≤ t) (hm : j ≤ m) (hm' : m ≤ h) (hk : 3*k+m ≤ h)
    (hx : planeX F = 6) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (hb' : planeB F ≤ 24) (on₀ : On g s P Γ)
    (hp : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*43 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C)
    (law : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hw : μ ≤ rate p7000 h) :
    Γ.card < charge (planeA F)*100000000000000 := by
  obtain ⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩ := u.find ha ha' hb hb'
  have win : b.Window (planeA F) (planeB F) h m := ⟨by omega,by rw [h₀]; exact cutoff,by omega,by omega,hm',ht⟩
  have hi : h ≤ b.p.top := win.high
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩ := hc.ready
  have hh : HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h) := by
    unfold Book.tangent Book.breadth
    apply lif <;> omega
  rw [← h₄]
  apply Book.label_bound hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph light
  apply hw.trans
  have hprice := quoteMono71 hi
  unfold rate
  gcongr

end Iris71.Geo.Radial.Sextic.Catalog
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Catalog
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d h m : ℕ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

theorem weight_rate (h : ℕ) : weight72 h = rate p7000 h := by
  unfold weight72 rate
  norm_num [p7000]
  <;> ring

theorem weight_ceiling (hu : h ≤ 5526) : weight72 h * 43 ≤ 1/100 := by
  have hx : (quoteHeight71 h:ℚ) ≤ 5538 := by exact_mod_cast (quoteLe71 h).trans (by omega)
  unfold weight72
  norm_num [p7000]
  linarith

def Price6 (g : Decoders) (s : K) (U₀ : Finset K) (h m : ℕ) : Prop :=
  ∀ {P : Ideal R} {F : R} {H : Raw} {Γ : Finset K} {d : ℕ},
    Γ ⊆ U₀ → planeX F = 6 → planeY F = 1 → 0 < planeA F → planeA F ≤ 11000 →
    0 < planeB F → planeB F ≤ 24 → On g s P Γ →
    PlaneLaw P F d → InGraph P F H → TwoLight P →
    Γ.card < charge (planeA F)*100000000000000

theorem Lane.components (u : Lane 1049 1208 883 0)
    (hl : 1049 ≤ h) (hu : h ≤ 1208) (hm : m ≤ h) (hs : 883 ≤ m)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C) :
    Price6 g s U₀ h m := by
  intro P F H Γ d hsub hx hy ha ha' hb hb' on₀ law graph light
  exact u.price (by norm_num; omega) hl hu hs hm (by omega) hx hy ha ha' hb hb' on₀
    (samples72 ch agree he (by omega) (by omega) hsub) (weight_nn72 h) (weight_ceiling (by omega))
    hsub ch agree he lif law graph light (weight_rate h).le
end Iris71.Geo.Radial.Sextic.Catalog
end
end

-- Uniform estimates for the first price band
section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Sextic.Uniform
open ProximityPrize.Benchmark Atlas71.Physical Atlas71.Physical.Mixed

structure Receipt (q : Tray) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee : ℕ)
    (b : ℕ → ℕ → ℕ → ℕ) : Prop where
  tag : 0 < q.A
  span : 0 < q.B
  char : q.capW < p7000
  budget : q.A+q.a*(q.capW+q.capW/2) ≤ p7000
  low : lo ≤ q.b
  high : q.b ≤ hi
  active : ∀ i < I₀, q.b*i < q.B
  endBox : q.capD < 6*I₀ ∨ q.capW < I₀ ∨ q.A ≤ q.a*I₀ ∨ q.B ≤ q.b*I₀
  steps : 0 < c₀
  motion : 0 < c
  ceiling : τ*c₀ ≤ τ₀*c
  cost : p7000*M + 5000*p7000*q.b ≤ fee*100000000000000
  cover : ∀ i < I₀, ∀ j ≤ limit q i, ∀ m, Covers q lo hi τ₀ c₀ cut p7000 M top i j m
    (if m < R₀ then b i j m else 0)
  surplus : 36 * (spending q τ t c cut p7000 I₀ R₀ b:ℤ) <
    6*1024^2 * principal S q.capD q.capW J (q.A-1) (q.B-1) h

variable {a : Page} {q : Tray} {h J S τ c fee I₀ v : ℕ}
theorem fromAudit (ok : a.Audit 0 a.stop v) (hv : v < Page.reject) (fit : a.Within q τ c I₀ fee)
    (hs : 36*(a.totalSix q τ c c I₀ v:ℤ) <
      6*1024^2*Atlas71.Physical.Mixed.principal S q.capD q.capW J (q.A-1) (q.B-1) h) :
    ∃ b, Receipt q τ c c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b := by
  obtain ⟨b,hb,hc⟩ := ok.afford hv fit.matchesTray fit.bound
  refine ⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.endBox,
    fit.steps,fit.motion,fit.ceiling,fit.cost,hc,?_⟩
  have hh : spending q τ c c a.cut p7000 I₀ a.length b ≤ a.totalSix q τ c c I₀ v :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (by decide)) hs
end Iris71.Geo.Radial.Sextic.Uniform
end
section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Sextic.Uniform
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical

structure Book where
  p : Page
  x : Stock
  J : ℕ
  A : ℕ
  al : ℕ
  ah : ℕ
  lo : ℕ
  simple : ℕ
  save : ℕ
  fee : ℕ
  F : ℕ
  tailCount : ℕ
  V : ℕ

namespace Book
def rail (r : Book) (b : ℕ) := min r.p.stop ((r.p.B-1)/b+1)
def panel (r : Book) (a b : ℕ) : Tray := ⟨6,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent (h m : ℕ) := 47275+h-2*m
def breadth (r : Book) (h : ℕ) := 3*(h-r.save)
def full (r : Book) := jets6 (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail (r : Book) := r.tailCount*r.A*r.p.B
def margin (r : Book) (h : ℤ) : ℤ :=
  let y : ℤ := r.p.τ+h-r.lo
  let z : ℤ := r.p.c+3*(h-r.lo)
  6*1024^2*gross r.x r.J r.A r.p.B h -
    36*(1024^2*(z*r.F+y*r.p.cut*r.full+z*r.tail)+6*y*p7000*r.V)

def Ready (r : Book) : Prop :=
  r.x.D=r.p.D ∧ r.x.W=r.p.W ∧ 0<r.A ∧ 0<r.p.B ∧ 0<r.p.lo ∧
  r.p.W < p7000 ∧ r.A+r.ah*(r.p.W+r.p.W/2) ≤ p7000 ∧
  (r.p.D < 6*r.p.stop ∨ r.p.W < r.p.stop ∨ r.p.B ≤ r.p.lo*r.p.stop) ∧
  r.p.c = 3*(r.lo-r.save) ∧ r.p.τ = 47275+r.lo-2*r.simple ∧
  0 < r.p.c ∧ r.p.c ≤ 3*r.p.τ ∧ 2*r.lo ≤ r.p.c ∧
  p7000*r.p.M+5000*p7000*r.p.hi ≤ r.fee*100000000000000 ∧
  970 ≤ r.lo ∧ r.lo < r.p.top ∧ r.p.top ≤ 5526 ∧ r.simple ≤ r.lo ∧
  Mixed.altitude r.x.S r.p.D r.p.W r.p.top ≤ 6*K1.p ∧
  2*r.J ≤ r.p.W ∧ r.p.W+2*r.J ≤ r.p.D ∧ 2*r.x.S+8*r.J ≤ r.p.W+2*r.p.D ∧
  r.p.D*(131071+r.lo-2*r.lo) ≤ r.x.S*178305+r.p.W ∧
  r.V < Page.reject ∧ 0 < r.margin (max r.lo 1069 : ℕ) ∧ 0 < r.margin r.p.top ∧ 1069 < r.p.top
instance (r : Book) : Decidable r.Ready := by unfold Ready;infer_instance

structure Checked (r : Book) : Prop where
  stock : r.x.Verified
  audit : r.p.Audit 0 r.p.stop r.V
  drift : Quintic.drift r.p.D r.p.W r.A r.p.B 6 r.al r.p.lo r.p.stop = r.F
  tails : depthTail r.p.D r.p.W = r.tailCount
  ready : r.Ready

variable {r : Book} {a b h m : ℕ}

theorem interpolate (r : Book) (l t h : ℤ) :
    (t-l)*r.margin h=(t-h)*r.margin l+(h-l)*r.margin t := by
  unfold margin gross Stock.bank
  ring

theorem profit (ok : r.Checked) (low : r.lo ≤ h) (cut : 1069 ≤ h) (high : h ≤ r.p.top) : 0 < r.margin h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop⟩ := ok.ready
  have hl : ((max r.lo 1069 : ℕ):ℤ) ≤ h := by exact_mod_cast (max_le low cut)
  have ht : (h:ℤ) ≤ r.p.top := by exact_mod_cast high
  have hl' : ((max r.lo 1069 : ℕ):ℤ) < r.p.top := by omega
  have hm := interpolate r (max r.lo 1069 : ℕ) r.p.top h
  have hh : 0 < ((r.p.top:ℤ)-((max r.lo 1069 : ℕ):ℤ))*r.margin h := by
    rw [hm]
    rcases lt_or_eq_of_le hl with h'|h'
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
        (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
  exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)

theorem drift_le (ok : r.Checked) (ha : r.al ≤ a) (hb : r.p.lo ≤ b) :
    driftSix (r.panel a b) (r.rail b) ≤ r.F := by
  rw [← ok.drift,drift,blocks_eq]
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
  unfold driftSix
  apply sum_le_sum
  intro i _
  simp only [boxSix,panel,one_mul,Nat.sub_zero,mul_zero]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)

theorem tail_eq (ok : r.Checked) (a b : ℕ) :
    tailSix (r.panel a b) = r.tail := by
  rw [tail,← ok.tails,depthTail,blocks_eq]
  simp only [tailSix,limit,Tray.depth,Tray.room,panel,boxSix,mul_zero,Nat.sub_zero,sum_mul]

end Book
end Iris71.Geo.Radial.Sextic.Uniform
end

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Sextic.Uniform.Book
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable {r : Book} {a b h m : ℕ}

structure Window (r : Book) (a b h m : ℕ) : Prop where
  low : r.lo ≤ h
  cutoff : 1069 ≤ h
  high : h ≤ r.p.top
  simple : r.simple ≤ m
  cap : m ≤ h
  tags : r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi

theorem fits (ok : r.Checked) (w : r.Window a b h m) : Mixed.Fits r.x.S r.p.D r.p.W r.J h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩ := ok.ready
  have low := w.low
  have high := w.high
  refine ⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
  · apply le_trans _ hh
    unfold Mixed.altitude
    gcongr
  · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase

theorem height (ok : r.Checked) (w : r.Window a b h m) :
    2*h ≤ r.breadth h ∧ tangent h m ≤ r.p.τ+(h-r.lo) ∧ r.breadth h = r.p.c+3*(h-r.lo) ∧
    tangent h m*r.p.c ≤ r.p.τ*r.breadth h := by
  obtain ⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩ := ok.ready
  have low := w.low
  have hn := w.simple
  have hy : tangent h m ≤ r.p.τ+(h-r.lo) := by unfold tangent;omega
  have hz : r.breadth h = r.p.c+3*(h-r.lo) := by unfold breadth;omega
  refine ⟨by omega,hy,hz,?_⟩
  rw [hz]
  linarith only [Nat.mul_le_mul_right r.p.c hy,Nat.mul_le_mul_right (h-r.lo) hs]

theorem within (ok : r.Checked) (w : r.Window a b h m) :
    r.p.Within (r.panel a b) (tangent h m) (r.breadth h) (r.rail b) r.fee := by
  obtain ⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩ := ok.ready
  obtain ⟨_,ha',hb,hb'⟩ := w.tags
  have hp : 0 < b := hlo.trans_le hb
  have hz := height ok w
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,hc,
    (by omega),hz.2.2.2,?_⟩
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
  · intro i hi
    change b*i < r.p.B
    have hu : i ≤ (r.p.B-1)/b := by unfold rail at hi;omega
    rw [mul_comm]
    have := (Nat.le_div_iff_mul_le hp).mp hu
    omega
  · simp only [panel]
    have hh := Nat.mul_le_mul_right r.p.stop hb
    have he : r.p.B-1 < ((r.p.B-1)/b+1)*b :=
      (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    rw [mul_comm _ b] at he
    unfold rail
    rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
    · rw [min_eq_left h];omega
    · rw [min_eq_right h];omega
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (5000*p7000) hb') (p7000*r.p.M)) hfee

end Iris71.Geo.Radial.Sextic.Uniform.Book
end

section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Sextic.Uniform.Book
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable {r : Book} {a b h m : ℕ}

theorem cash (ok : r.Checked) (w : r.Window a b h m) :
    36*(r.p.totalSix (r.panel a b) (tangent h m) (r.breadth h) (r.breadth h) (r.rail b) r.V : ℤ) <
      6*1024^2*Mixed.principal r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h := by
  obtain ⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := ok.ready
  have hx := profit ok w.low w.cutoff w.high
  have hs := gross_le ok.stock r.J r.A r.p.B h ha hB (fits ok w).stop
  rw [hd,hw] at hs
  have hy := height ok w
  have low := w.low
  have hh : (r.p.totalSix (r.panel a b) (tangent h m) (r.breadth h) (r.breadth h) (r.rail b) r.V : ℤ) ≤
      1024^2*((r.p.c+3*((h:ℤ)-r.lo))*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
        (r.p.c+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*p7000*r.V := by
    have h₁ : (tangent h m:ℤ) ≤ r.p.τ+h-(r.lo:ℤ) := by omega
    have h₂ : (r.breadth h:ℤ) = r.p.c+3*((h:ℤ)-r.lo) := by omega
    have h₃ := drift_le ok w.tags.1 w.tags.2.2.1
    have h₄ : boxSix (r.panel a b) 0 0 = r.full := by simp [panel,boxSix,full]
    rw [Page.totalSix,h₄,tail_eq ok]
    push_cast
    have h₅ : 0 ≤ (r.p.c:ℤ)+3*((h:ℤ)-r.lo) := by omega
    rw [h₂]
    gcongr
  unfold margin at hx
  dsimp only at hx
  linarith only [hh,hx,hs]

theorem produce (ok : r.Checked) (w : r.Window a b h m) :
    ∃ f, Receipt (r.panel a b) (tangent h m) (r.breadth h) (r.breadth h) r.x.S r.J h r.p.cut (r.rail b)
      r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩ := ok.ready
  exact fromAudit ok.audit hv (within ok w) (cash ok w)

end Iris71.Geo.Radial.Sextic.Uniform.Book
end

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
namespace Iris71.Geo.Radial.Sextic.Uniform.Catalog

/-- A row of the price table, on an inclusive range of tags. -/
def Row (l t s k f A B x y : ℕ) : Prop :=
  ∀ a b, A ≤ a → a ≤ B → x ≤ b → b ≤ y →
    ∃ r : Book, r.Checked ∧ r.lo=l ∧ r.p.top=t ∧ r.simple=s ∧ r.save=k ∧
      r.fee=f ∧ r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi

theorem Row.single {r : Book} (ok : r.Checked) :
    Row r.lo r.p.top r.simple r.save r.fee r.al r.ah r.p.lo r.p.hi :=
  fun _ _ ha ha' hb hb' => ⟨r,ok,rfl,rfl,rfl,rfl,rfl,ha,ha',hb,hb'⟩

variable {l t s k f A B x y : ℕ}

theorem Row.extend (m : ℕ) (u : Row l t s k f A B x m) (v : Row l t s k f A B (m+1) y) :
    Row l t s k f A B x y := by
  intro a b ha ha' hb hb'
  rcases le_or_gt b m with h|h
  · exact u a b ha ha' hb h
  · exact v a b ha ha' h hb'


def Lane (l t s k : ℕ) : Prop :=
  Row l t s k 760 1 900 1 24 ∧ Row l t s k 810 901 3000 1 24 ∧
  Row l t s k 860 3001 6000 1 24 ∧ Row l t s k 930 6001 11000 1 24

theorem Lane.find (u : Lane l t s k) {a b : ℕ}
    (ha : 0 < a) (ha' : a ≤ 11000) (hb : 0 < b) (hb' : b ≤ 24) :
    ∃ r : Book, r.Checked ∧ r.lo=l ∧ r.p.top=t ∧ r.simple=s ∧ r.save=k ∧
      r.fee=Sextic.Catalog.charge a ∧ r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi := by
  unfold Sextic.Catalog.charge
  split_ifs with r n q
  · exact u.1 a b ha r hb hb'
  · exact u.2.1 a b (by omega) n hb hb'
  · exact u.2.2.1 a b (by omega) q hb hb'
  · exact u.2.2.2 a b (by omega) ha' hb hb'

end Iris71.Geo.Radial.Sextic.Uniform.Catalog
end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Uniform
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

/-- A single uniform lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem count_subset (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F = 6) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*43 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h τ c)
    (fit : Mixed.Fits S d₀ w₀ J h) (ht : 2*h ≤ c) (hA : 0 < A) (hB : 0 < B)
    (hi : d₀ < 6*I₀ ∨ w₀ < I₀ ∨ A ≤ planeA F*I₀ ∨ B ≤ planeB F*I₀)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, Pricing (tray F A B d₀ w₀) i τ c c cut p7000 M R₀ μ (b i))
    (hsurplus : 36 * bill (tray F A B d₀ w₀) τ c c cut I₀ R₀ b <
      (principal S d₀ w₀ J (A-1) (B-1) h:ℚ)) :
    Γ.card < M + 5000*p7000*planeB F := by
  obtain ⟨nh,U,u⟩ := obtain_uniform (A-1) (B-1) ch agree he hlift fit ht
  have hh := fit.low
  refine bound l graph light hx hy ha ha' hb on₀ hprice hμ hr (by omega) le_rfl u.cap
    (bundle g s U₀ A B d₀ w₀ τ c c) (fun _ => bundle_box_six F hA hB)
    (fun _ _ hv _ hz => bundle_contact _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
  · apply bin_empty
    simpa only [tray,hx,hy,one_mul,mul_zero,add_zero] using hi
  · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.sum_rank) (by norm_num)
end Iris71.Geo.Radial.Sextic.Uniform
end
end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Uniform
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

variable {τ₀ c₀ lo hi top fee : ℕ}
theorem subset_of_receipt (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F = 6) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*43 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h τ c)
    (fit : Mixed.Fits S d₀ w₀ J h) (ht : 2*h ≤ c)
    (b : ℕ → ℕ → ℕ → ℕ) (hprice' : μ ≤ rate p7000 top)
    (rc : Receipt (tray F A B d₀ w₀) τ c c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b) :
    Γ.card < fee*100000000000000 := by
  have hc := rc.motion
  have hτ := hc.trans_le hlift.2.1
  refine lt_of_lt_of_le ?_ rc.cost
  refine count_subset l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
    rc.tag rc.span rc.endBox (fun i j m => quoteUnits p7000 (b i j m)) ?_ (surplus rc.surplus)
  intro i hi'
  exact (of_cells rc.low rc.high rc.tag rc.budget (rc.active i hi') rc.steps rc.motion rc.ceiling
    hμ hprice' (b i) (rc.cover i hi')).pricing hc hτ rc.char c
end Iris71.Geo.Radial.Sextic.Uniform
end
end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Uniform
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

variable {book : Book} {m : ℕ}

/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem Book.label_bound (ok : book.Checked) (win : book.Window (planeA F) (planeB F) h m)
    (hx : planeX F = 6) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*43 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h (Book.tangent h m) (book.breadth h))
    (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hprice' : μ ≤ rate p7000 book.p.top) :
    Γ.card < book.fee*100000000000000 := by
  obtain ⟨b,hb'⟩ := Book.produce ok win
  have hf : tray F book.A book.p.B book.p.D book.p.W = book.panel (planeA F) (planeB F) := by
    simp only [tray,hx,hy,Book.panel]
  rw [← hf] at hb'
  exact subset_of_receipt l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
    (Book.fits ok win) (Book.height ok win).1 b hprice' hb'
end Iris71.Geo.Radial.Sextic.Uniform
end
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Uniform.Catalog
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d h m l t j k : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

theorem Lane.price (u : Lane 1004 1208 0 0)
    (hl : 1069 ≤ h) (hu : h ≤ 1208) (hm' : m ≤ h)
    (hx : planeX F = 6) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (hb' : planeB F ≤ 24) (on₀ : On g s P Γ)
    (hp : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*43 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C)
    (law : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hw : μ ≤ rate p7000 h) :
    Γ.card < Sextic.Catalog.charge (planeA F)*100000000000000 := by
  obtain ⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩ := u.find ha ha' hb hb'
  have win : b.Window (planeA F) (planeB F) h m := ⟨by omega,hl,by omega,by omega,hm',ht⟩
  have hi : h ≤ b.p.top := win.high
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩ := hc.ready
  have hh : HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h) := by
    unfold Book.tangent Book.breadth
    apply lif <;> omega
  rw [← h₄]
  apply Book.label_bound hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph light
  apply hw.trans
  have hprice := quoteMono71 hi
  unfold rate
  gcongr

theorem Lane.components (u : Lane 1004 1208 0 0)
    (hl : 1069 ≤ h) (hu : h ≤ 1208) (hm : m ≤ h)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C) :
    Sextic.Catalog.Price6 g s U₀ h m := by
  intro P F H Γ d hsub hx hy ha ha' hb hb' on₀ law graph light
  exact u.price hl hu hm hx hy ha ha' hb hb' on₀
    (samples72 ch agree he (by omega) (by omega) hsub) (weight_nn72 h) (Sextic.Catalog.weight_ceiling (by omega))
    hsub ch agree he lif law graph light (Sextic.Catalog.weight_rate h).le
end Iris71.Geo.Radial.Sextic.Uniform.Catalog
end
end
end PackSexticSupply
