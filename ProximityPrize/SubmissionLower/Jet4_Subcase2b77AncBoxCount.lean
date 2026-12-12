import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24Base

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
namespace Koala6978.Jet4.Subcase2b77AncBoxCount
open Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Subcase2bCertBase
open Koala6978.Jet4.Subcase2bPers24Base
@[inline] private def nmin (a b : ℕ) : ℕ := bif Nat.ble a b then a else b
private theorem ble_false_lt {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hle; push_neg at hle
  have := Nat.ble_eq_true_of_le hle; rw [h] at this; cases this

private theorem nmin_eq (a b : ℕ) : nmin a b = min a b := by
  unfold nmin
  cases h : Nat.ble a b
  · have := ble_false_lt h; simp [min_eq_right (le_of_lt this)]
  · have := Nat.le_of_ble_eq_true h; simp [min_eq_left this]

@[inline] private def denomNatFast (u : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.mul u (Nat.add (Nat.mul u (Nat.add (Nat.mul 2 u) 21)) 66)) 72) 72

private theorem denomNatFast_eq (u : ℕ) : denomNatFast u = denomNat u := by
  by_cases hu12 : u < 12
  · rcases u with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    all_goals first | omega | decide
  · unfold denomNatFast denomNat
    set q := u / 6
    set r := u % 6
    have hu : u = 6 * q + r := by omega
    have hr : r < 6 := Nat.mod_lt u (by decide)
    have hq : 2 ≤ q := by omega
    have heven : ∃ t, q * (q - 1) = 2 * t := by
      rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (q - 1), by rw [hk]; ring⟩
      · exact ⟨q * k, by rw [show q - 1 = 2 * k by omega]; ring⟩
    obtain ⟨t, ht⟩ := heven
    have hq2 : q * (q - 1) / 2 = t := by rw [ht]; omega
    rw [hu]
    rcases r with _ | _ | _ | _ | _ | _ | _
    · change ((6 * q + 0) * ((6 * q + 0) * (2 * (6 * q + 0) + 21) + 66) + 72) / 72 =
        1 + 0 * (0 + 1) / 2 + q * (22 + 7 * 0 + 0 * (0 - 1) / 2) + (57 + 6 * 0) * (q * (q - 1) / 2) + 6 * q * (q - 1) * (q - 2)
      rw [hq2]
      have hnum : (6 * q + 0) * ((6 * q + 0) * (2 * (6 * q + 0) + 21) + 66) + 72 =
          72 * (1 + 22 * q + 57 * t + 6 * q * (q - 1) * (q - 2)) := by
        zify [hq, show 1 ≤ q by omega] at ht ⊢; nlinarith
      rw [hnum]; omega
    · change ((6 * q + 1) * ((6 * q + 1) * (2 * (6 * q + 1) + 21) + 66) + 72) / 72 =
        1 + 1 * (1 + 1) / 2 + q * (22 + 7 * 1 + 1 * (1 - 1) / 2) + (57 + 6 * 1) * (q * (q - 1) / 2) + 6 * q * (q - 1) * (q - 2)
      rw [hq2]
      have hnum : (6 * q + 1) * ((6 * q + 1) * (2 * (6 * q + 1) + 21) + 66) + 72 =
          72 * (2 + 29 * q + 63 * t + 6 * q * (q - 1) * (q - 2)) + 17 := by
        zify [hq, show 1 ≤ q by omega] at ht ⊢; nlinarith
      rw [hnum]; omega
    · change ((6 * q + 2) * ((6 * q + 2) * (2 * (6 * q + 2) + 21) + 66) + 72) / 72 =
        1 + 2 * (2 + 1) / 2 + q * (22 + 7 * 2 + 2 * (2 - 1) / 2) + (57 + 6 * 2) * (q * (q - 1) / 2) + 6 * q * (q - 1) * (q - 2)
      rw [hq2]
      have hnum : (6 * q + 2) * ((6 * q + 2) * (2 * (6 * q + 2) + 21) + 66) + 72 =
          72 * (4 + 37 * q + 69 * t + 6 * q * (q - 1) * (q - 2)) + 16 := by
        zify [hq, show 1 ≤ q by omega] at ht ⊢; nlinarith
      rw [hnum]; omega
    · change ((6 * q + 3) * ((6 * q + 3) * (2 * (6 * q + 3) + 21) + 66) + 72) / 72 =
        1 + 3 * (3 + 1) / 2 + q * (22 + 7 * 3 + 3 * (3 - 1) / 2) + (57 + 6 * 3) * (q * (q - 1) / 2) + 6 * q * (q - 1) * (q - 2)
      rw [hq2]
      have hnum : (6 * q + 3) * ((6 * q + 3) * (2 * (6 * q + 3) + 21) + 66) + 72 =
          72 * (7 + 46 * q + 75 * t + 6 * q * (q - 1) * (q - 2)) + 9 := by
        zify [hq, show 1 ≤ q by omega] at ht ⊢; nlinarith
      rw [hnum]; omega
    · change ((6 * q + 4) * ((6 * q + 4) * (2 * (6 * q + 4) + 21) + 66) + 72) / 72 =
        1 + 4 * (4 + 1) / 2 + q * (22 + 7 * 4 + 4 * (4 - 1) / 2) + (57 + 6 * 4) * (q * (q - 1) / 2) + 6 * q * (q - 1) * (q - 2)
      rw [hq2]
      have hnum : (6 * q + 4) * ((6 * q + 4) * (2 * (6 * q + 4) + 21) + 66) + 72 =
          72 * (11 + 56 * q + 81 * t + 6 * q * (q - 1) * (q - 2)) + 8 := by
        zify [hq, show 1 ≤ q by omega] at ht ⊢; nlinarith
      rw [hnum]; omega
    · change ((6 * q + 5) * ((6 * q + 5) * (2 * (6 * q + 5) + 21) + 66) + 72) / 72 =
        1 + 5 * (5 + 1) / 2 + q * (22 + 7 * 5 + 5 * (5 - 1) / 2) + (57 + 6 * 5) * (q * (q - 1) / 2) + 6 * q * (q - 1) * (q - 2)
      rw [hq2]
      have hnum : (6 * q + 5) * ((6 * q + 5) * (2 * (6 * q + 5) + 21) + 66) + 72 =
          72 * (16 + 67 * q + 87 * t + 6 * q * (q - 1) * (q - 2)) + 25 := by
        zify [hq, show 1 ≤ q by omega] at ht ⊢; nlinarith
      rw [hnum]; omega
    · omega

@[inline] private def denomSubFast (v sub : ℕ) : ℕ :=
  bif Nat.ble sub v then denomNatFast (Nat.sub v sub) else 0

private theorem denomSubFast_eq (v sub : ℕ) : denomSubFast v sub = denomSub v sub := by
  unfold denomSubFast denomSub
  cases h : Nat.ble sub v
  · have hlt : v < sub := ble_false_lt h; simp [hlt]
  · have hle : sub ≤ v := Nat.le_of_ble_eq_true h; simp [show ¬ (v < sub) by omega, denomNatFast_eq]

private def cumulNatPureFast (d u : ℕ) : ℕ :=
  let v := nmin u (Nat.mul 3 d)
  bif Nat.ble v d then denomNatFast v else
  let neg := Nat.add (Nat.add (denomNatFast (Nat.sub v (Nat.add d 1))) (denomSubFast v (Nat.add d 2)))
                     (denomSubFast v (Nat.add d 3))
  let d2 := Nat.mul 2 d
  bif Nat.ble v (Nat.add d2 2) then Nat.sub (denomNatFast v) neg else
  let pos := Nat.add (Nat.add (denomNatFast v) (denomNatFast (Nat.sub v (Nat.add d2 3))))
                     (Nat.add (denomSubFast v (Nat.add d2 4)) (denomSubFast v (Nat.add d2 5)))
  Nat.sub pos neg

private theorem cumulNatPureFast_eq (d u : ℕ) : cumulNatPureFast d u = cumulNatPure d u := by
  unfold cumulNatPureFast cumulNatPure
  simp only [nmin_eq]
  set v := min u (3 * d)
  have hv3 : v ≤ 3 * d := min_le_right u (3 * d)
  have hds6 : denomSub v (3 * d + 6) = 0 := by unfold denomSub; rw [ite_eq_left (by omega)]
  cases h1 : Nat.ble v d
  · have hvd : d < v := ble_false_lt h1
    have hds1 : denomSub v (d + 1) = denomNat (v - (d + 1)) := by unfold denomSub; rw [ite_eq_right (by omega)]
    cases h2 : Nat.ble v (2 * d + 2)
    · have hv2 : 2 * d + 2 < v := ble_false_lt h2
      have hds23 : denomSub v (2 * d + 3) = denomNat (v - (2 * d + 3)) := by unfold denomSub; rw [ite_eq_right (by omega)]
      simp only [Bool.cond_false, denomNatFast_eq, denomSubFast_eq]
      change denomNat v + denomNat (v - (2 * d + 3)) + (denomSub v (2 * d + 4) + denomSub v (2 * d + 5)) -
          (denomNat (v - (d + 1)) + denomSub v (d + 2) + denomSub v (d + 3)) = _
      rw [hds6, hds1, hds23]; omega
    · have hv2 : v ≤ 2 * d + 2 := Nat.le_of_ble_eq_true h2
      have hds23 : denomSub v (2 * d + 3) = 0 := by unfold denomSub; rw [ite_eq_left (by omega)]
      have hds24 : denomSub v (2 * d + 4) = 0 := by unfold denomSub; rw [ite_eq_left (by omega)]
      have hds25 : denomSub v (2 * d + 5) = 0 := by unfold denomSub; rw [ite_eq_left (by omega)]
      simp only [Bool.cond_false, Bool.cond_true, denomNatFast_eq, denomSubFast_eq]
      change denomNat v - (denomNat (v - (d + 1)) + denomSub v (d + 2) + denomSub v (d + 3)) = _
      rw [hds6, hds1, hds23, hds24, hds25]; omega
  · have hvd : v ≤ d := Nat.le_of_ble_eq_true h1
    have hds1 : denomSub v (d + 1) = 0 := by unfold denomSub; rw [ite_eq_left (by omega)]
    have hds2 : denomSub v (d + 2) = 0 := by unfold denomSub; rw [ite_eq_left (by omega)]
    have hds3 : denomSub v (d + 3) = 0 := by unfold denomSub; rw [ite_eq_left (by omega)]
    have hds23 : denomSub v (2 * d + 3) = 0 := by unfold denomSub; rw [ite_eq_left (by omega)]
    have hds24 : denomSub v (2 * d + 4) = 0 := by unfold denomSub; rw [ite_eq_left (by omega)]
    have hds25 : denomSub v (2 * d + 5) = 0 := by unfold denomSub; rw [ite_eq_left (by omega)]
    simp only [Bool.cond_true, denomNatFast_eq]
    change denomNat v = _
    rw [hds1, hds2, hds3, hds6, hds23, hds24, hds25]; omega

private def cappedNatPureFast (d u cap : ℕ) : ℕ :=
  let c1 := cumulNatPureFast d u
  let cp1 := Nat.add cap 1
  let s := Nat.mul 3 cp1
  match Nat.ble cp1 d with
  | false => c1
  | true => bif Nat.ble s u then Nat.sub c1 (cumulNatPureFast (Nat.sub d cp1) (Nat.sub u s)) else c1

private theorem cappedNatPureFast_eq (d u cap : ℕ) : cappedNatPureFast d u cap = cappedNatPure d u cap := by
  unfold cappedNatPureFast cappedNatPure
  simp only [cumulNatPureFast_eq]
  cases h1 : Nat.ble (Nat.add cap 1) d
  · have hlt : d < cap + 1 := ble_false_lt h1; simp [hlt]
  · have hle : cap + 1 ≤ d := Nat.le_of_ble_eq_true h1
    cases h2 : Nat.ble (Nat.mul 3 (Nat.add cap 1)) u
    · have hlt : u < 3 * (cap + 1) := ble_false_lt h2; simp [hlt]
    · have hle2 : 3 * (cap + 1) ≤ u := Nat.le_of_ble_eq_true h2
      have hsub : d - (cap + 1) = d - cap - 1 := by omega
      simp [show ¬ (d < cap + 1) by omega, show ¬ (u < 3 * (cap + 1)) by omega, hsub]

private def exact4dO1Fast (b j t : ℕ) : ℕ :=
  let K := Nat.add (nmin (nmin t b) (Nat.div j 3)) 1
  let Km1 := Nat.sub K 1
  let d1 := Nat.div (Nat.mul K Km1) 2
  let d2 := Nat.div (Nat.mul (Nat.mul K Km1) (Nat.sub (Nat.mul 2 K) 1)) 6
  let d3 := Nat.mul d1 d1
  let C := Nat.add j 2
  let C2 := Nat.mul C C
  let bb2 := Nat.add (Nat.mul 2 b) 2
  let pos := Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul bb2 C2) K)
    (Nat.mul (Nat.add C2 (Nat.mul (Nat.mul 6 j) C)) d1))
    (Nat.mul (Nat.mul 9 bb2) d2)) (Nat.mul 9 d3)
  let neg := Nat.add (Nat.add (Nat.mul (Nat.mul j C2) K)
    (Nat.mul (Nat.mul (Nat.mul 6 bb2) C) d1))
    (Nat.mul (Nat.add (Nat.mul 9 j) (Nat.mul 6 C)) d2)
  let jpar := Nat.mod j 2
  let k0 := Nat.sub 1 jpar
  let cntOdd := Nat.div (Nat.add K jpar) 2
  let sumK := Nat.mul cntOdd (Nat.sub (Nat.add k0 cntOdd) 1)
  let oddCorr := Nat.add (Nat.mul (Nat.sub bb2 j) cntOdd) sumK
  Nat.div (Nat.sub (Nat.sub pos neg) oddCorr) 8

private theorem exact4dO1Fast_eq (b j t : ℕ) : exact4dO1Fast b j t = exact4dO1_8000 b j t := by
  unfold exact4dO1Fast exact4dO1_8000; simp only [nmin_eq]; rfl

@[inline] private def cap24000Fast (q : ℕ) : ℕ :=
  bif Nat.blt q 28800 then 13920 else Nat.div (Nat.sub 1041100 (Nat.mul 26 q)) 25

private theorem cap24000Fast_eq (q : ℕ) : cap24000Fast q = cap24000 q := by
  unfold cap24000Fast cap24000
  cases h : Nat.blt q 28800
  · have hge : ¬ (q < 28800) := by intro hlt; rw [Nat.blt_eq.mpr hlt] at h; cases h
    simp [hge]; rfl
  · have hlt : q < 28800 := Nat.blt_eq.mp h
    simp [hlt]

private def taperSumLB32_24Fast (B J T : ℕ) : ℕ :=
  let rem := Nat.sub B 28799
  let rec go (i acc : ℕ) : ℕ → ℕ
    | 0 => acc
    | fuel + 1 =>
      let prev := Nat.add 28799 (Nat.div (Nat.mul rem i) 32)
      let cur := Nat.add 28799 (Nat.div (Nat.mul rem (Nat.add i 1)) 32)
      go (Nat.add i 1) (Nat.add acc (Nat.mul (Nat.sub cur prev) (cappedNatPureFast (cap24000Fast cur) J T))) fuel
  go 0 0 32

private theorem taperSumLB32_24Fast_go_eq (rem J T : ℕ) :
    ∀ (fuel i acc : ℕ),
      taperSumLB32_24Fast.go J T rem i acc fuel =
        (List.range fuel).foldl (fun a k =>
          let prev := 28799 + (rem * (i + k)) / 32
          let cur := 28799 + (rem * (i + k + 1)) / 32
          a + (cur - prev) * cappedNatPure (cap24000 cur) J T) acc := by
  intro fuel
  induction fuel with
  | zero => intro i acc; rfl
  | succ f ih =>
    intro i acc
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    unfold taperSumLB32_24Fast.go
    simp only [cappedNatPureFast_eq, cap24000Fast_eq, ih]
    congr 1
    funext a k
    simp only [show i + 1 + k = i + (k + 1) by omega]

private theorem taperSumLB32_24Fast_eq (B J T : ℕ) : taperSumLB32_24Fast B J T = taperSumLB32_24 B J T := by
  unfold taperSumLB32_24Fast taperSumLB32_24
  rw [taperSumLB32_24Fast_go_eq]; simp only [Nat.zero_add]; rfl

def boxCount (B J T : ℕ) : ℕ :=
  let Bb := nmin B 32160
  let Jj := nmin (nmin J 13920) Bb
  let Tt := nmin T 4320
  bif Nat.blt Bb 28800 then exact4dO1Fast Bb Jj Tt
  else Nat.add (exact4dO1Fast 28799 Jj Tt) (taperSumLB32_24Fast Bb Jj Tt)

theorem boxCount_eq (B J T : ℕ) :
    boxCount B J T = ambCount24000_lb32 B J T := by
  unfold boxCount ambCount24000_lb32
  simp only [nmin_eq, exact4dO1Fast_eq, taperSumLB32_24Fast_eq]
  cases h : Nat.blt (min B 32160) 28800
  · have hge : ¬ (min B 32160 < 28800) := by intro hlt; rw [Nat.blt_eq.mpr hlt] at h; cases h
    simp [hge]
  · have hlt : min B 32160 < 28800 := Nat.blt_eq.mp h
    simp [hlt]


end Koala6978.Jet4.Subcase2b77AncBoxCount
