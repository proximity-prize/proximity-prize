import Mathlib.Data.Int.Basic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Rescue739.Rem8

abbrev SP := ℕ × ℕ

def spv (p : SP) : ℤ := (p.1 : ℤ) - (p.2 : ℤ)

def spAdd (a b : SP) : SP := (Nat.add a.1 b.1, Nat.add a.2 b.2)

def spSub (a b : SP) : SP := (Nat.add a.1 b.2, Nat.add a.2 b.1)

def spScale (k : ℕ) (a : SP) : SP := (Nat.mul k a.1, Nat.mul k a.2)

def kMinN (a b : ℕ) : ℕ := cond (Nat.ble a b) a b

def kMaxN (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

def denF (u : ℕ) : ℕ :=
  let q := Nat.div u 6
  let r := Nat.mod u 6
  let t1 := Nat.add 1 (Nat.div (Nat.mul r (Nat.add r 1)) 2)
  let t2 := Nat.mul q (Nat.add (Nat.add 22 (Nat.mul 7 r)) (Nat.div (Nat.mul r (Nat.sub r 1)) 2))
  let t3 := Nat.mul (Nat.add 57 (Nat.mul 6 r)) (Nat.div (Nat.mul q (Nat.sub q 1)) 2)
  let t4 := Nat.mul (Nat.mul (Nat.mul 6 q) (Nat.sub q 1)) (Nat.sub q 2)
  Nat.add (Nat.add (Nat.add t1 t2) t3) t4

def dgF (v c : ℕ) : ℕ := cond (Nat.ble c v) (denF (Nat.sub v c)) 0

def cumSP (d u : ℕ) : SP :=
  let V := kMinN u (Nat.mul 3 d)
  let p := Nat.add (Nat.add (Nat.add (denF V) (dgF V (Nat.add (Nat.mul 2 d) 3)))
                    (dgF V (Nat.add (Nat.mul 2 d) 4))) (dgF V (Nat.add (Nat.mul 2 d) 5))
  let n := Nat.add (Nat.add (Nat.add (dgF V (Nat.add d 1)) (dgF V (Nat.add d 2)))
                    (dgF V (Nat.add d 3))) (dgF V (Nat.add (Nat.mul 3 d) 6))
  (p, n)

def cappedSP (d u : ℕ) : SP :=
  cond (Nat.ble 1391 d && Nat.ble 4173 u)
    (spSub (cumSP d u) (cumSP (Nat.sub d 1391) (Nat.sub u 4173)))
    (cumSP d u)

def denPrefixF (n : ℕ) : ℕ :=
  let q := Nat.div n 6
  let r := Nat.mod n 6
  let q1 := Nat.sub q 1; let q2 := Nat.sub q 2; let q3 := Nat.sub q 3
  let r1 := Nat.sub r 1; let r2 := Nat.sub r 2
  let qq1 := Nat.mul q q1
  let qq12 := Nat.mul qq1 q2
  let t1 := Nat.add (Nat.mul 984 q) (Nat.add (Nat.mul 3084 qq1)
              (Nat.add (Nat.mul 1728 qq12) (Nat.mul 216 (Nat.mul qq12 q3))))
  let t2 := Nat.add (Nat.mul 24 r) (Nat.mul (Nat.mul (Nat.mul 4 r) r1) (Nat.add r 1))
  let t3 := Nat.mul (Nat.mul 12 q) (Nat.add (Nat.mul 44 r) (Nat.mul (Nat.mul 7 r) r1))
  let t4 := Nat.mul (Nat.mul (Nat.mul (Nat.mul 4 q) r) r1) r2
  let t5 := Nat.mul (Nat.mul 12 qq1) (Nat.add (Nat.mul 57 r) (Nat.mul (Nat.mul 3 r) r1))
  let t6 := Nat.mul (Nat.mul 144 r) qq12
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add t1 t2) t3) t4) t5) t6

def dpG (u c : ℕ) : ℕ := cond (Nat.ble c u) (denPrefixF (Nat.sub u c)) 0

def cumPrefixSP (d n : ℕ) : SP :=
  let u := kMinN n (Nat.add (Nat.mul 3 d) 1)
  let bp : SP :=
    (Nat.add (Nat.add (Nat.add (denPrefixF u) (dpG u (Nat.add (Nat.mul 2 d) 3)))
              (dpG u (Nat.add (Nat.mul 2 d) 4))) (dpG u (Nat.add (Nat.mul 2 d) 5)),
     Nat.add (Nat.add (Nat.add (dpG u (Nat.add d 1)) (dpG u (Nat.add d 2)))
              (dpG u (Nat.add d 3))) (dpG u (Nat.add (Nat.mul 3 d) 6)))
  spAdd bp (spScale (Nat.mul 24 (Nat.sub n u)) (cumSP d (Nat.mul 3 d)))

def capF (q : ℕ) : ℕ :=
  cond (Nat.blt q 9200) 4667 (Nat.div (Nat.sub 350050 (Nat.mul 26 q)) 25)

def cumLeadNatZ (d a b : ℕ) : SP :=
  cond (Nat.ble b a) (cumPrefixSP d (Nat.sub a b)) (0, 0)

def cappedPrefixNatZ8000 (d a b : ℕ) : SP :=
  cond (Nat.ble 1391 d)
    (spSub (cumLeadNatZ d a b) (cumLeadNatZ (Nat.sub d 1391) a (Nat.add b 4173)))
    (cumLeadNatZ d a b)

def cappedWindowNatZ8000 (d a b n : ℕ) : SP :=
  spSub (cappedPrefixNatZ8000 d (Nat.add a 1) b) (cappedPrefixNatZ8000 d (Nat.add a 1) (Nat.add b n))

def targetWindowNatZ8000 (d a b n : ℕ) : SP :=
  spSub (cumLeadNatZ d (Nat.add a 1) b) (cumLeadNatZ d (Nat.add a 1) (Nat.add b n))

def activeRunNat8000 (d : ℕ) (oldHi : SP) (lo n : ℕ) : SP :=
  spSub
    (cond (Nat.blt lo 8000) (spScale (Nat.mul 24 n) oldHi) (cappedWindowNatZ8000 d 12666 lo n))
    (cappedWindowNatZ8000 d 4666 lo n)

def targetRunNatR8000 (q d lo n rem : ℕ) : SP :=
  let ql := Nat.add q lo
  cond (Nat.ble rem d)
    (spAdd (spSub (spSub (targetWindowNatZ8000 d 12666 ql n)
        (targetWindowNatZ8000 (Nat.sub d rem) 12666 (Nat.add ql (Nat.mul 3 rem)) n))
      (targetWindowNatZ8000 d 4666 lo n))
      (targetWindowNatZ8000 (Nat.sub d rem) 4666 lo n))
    (spSub (targetWindowNatZ8000 d 12666 ql n) (targetWindowNatZ8000 d 4666 lo n))

def targetRunNat8000 (q d lo n : ℕ) : SP :=
  cond (Nat.blt (Nat.add 7999 d) q) (0, 0)
    (targetRunNatR8000 q d lo n (Nat.add (kMinN d (Nat.div (Nat.sub (Nat.add 7999 d) q) 4)) 1))

def acHead8000 (q : ℕ) : ℕ :=
  let aEnd := Nat.sub 12667 q
  let raw :=
    cond (Nat.blt q 1391) 0
      (cond (Nat.blt q 1940) (Nat.sub 7105 (Nat.div (Nat.mul (Nat.sub q 1391) 218) 100))
        (cond (Nat.blt q 2300) (Nat.sub 8010 q)
          (cond (Nat.blt q 4200) (Nat.sub 8004 q)
            (Nat.add (Nat.sub 8004 q) (Nat.div (Nat.sub q 4200) 14)))))
  kMinN raw (kMinN 8000 aEnd)

def headGradeSP (q : ℕ) : SP :=
  let ac := acHead8000 q
  let aEnd := Nat.sub 12667 q
  spAdd (activeRunNat8000 q (cappedSP q 4667) 0 ac) (targetRunNat8000 q q ac (Nat.sub aEnd ac))

def sumSP_rem (f : ℕ → SP) (lo len : ℕ) : SP :=
  let rec go (q rem : ℕ) (acc : SP) : SP :=
    match rem with
    | 0 => acc
    | rem1 + 1 => go (Nat.add q 1) rem1 (spAdd acc (f q))
  go lo len (0, 0)

def S1N (Q : ℕ) : ℕ := Nat.div (Nat.mul Q (Nat.sub Q 1)) 2

def S2N (Q : ℕ) : ℕ := Nat.div (Nat.mul (Nat.mul Q (Nat.sub Q 1)) (Nat.sub (Nat.mul 2 Q) 1)) 6

def S3N (Q : ℕ) : ℕ := let s := S1N Q; Nat.mul s s

def sumDenProg6F (m0 step Q : ℕ) : ℕ :=
  cond (Nat.beq Q 0) 0 (
    let q0 := Nat.div m0 6; let r := Nat.mod m0 6
    let p1 := S1N Q; let p2 := S2N Q; let p3 := S3N Q
    let sq1 := Nat.add (Nat.mul q0 Q) (Nat.mul step p1)
    let q02 := Nat.mul q0 q0; let st2 := Nat.mul step step
    let sq2 := Nat.add (Nat.add (Nat.mul q02 Q) (Nat.mul (Nat.mul (Nat.mul 2 q0) step) p1)) (Nat.mul st2 p2)
    let sq3 := Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul q02 q0) Q)
                 (Nat.mul (Nat.mul (Nat.mul 3 q02) step) p1))
                 (Nat.mul (Nat.mul (Nat.mul 3 q0) st2) p2)) (Nat.mul (Nat.mul st2 step) p3)
    let c0 := Nat.add 2 (Nat.mul r (Nat.add r 1))
    let c1 := Nat.add (Nat.add 11 (Nat.mul 7 r)) (Nat.mul r r)
    let c2 := Nat.add 21 (Nat.mul 6 r)
    Nat.div (Nat.add (Nat.add (Nat.add (Nat.mul c0 Q) (Nat.mul c1 sq1)) (Nat.mul c2 sq2)) (Nat.mul 12 sq3)) 2)

def sumDenStepF (a0 step n : ℕ) : ℕ :=
  cond (Nat.beq n 0) 0 (
    Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (sumDenProg6F a0 step (Nat.div (Nat.add n 5) 6))
      (sumDenProg6F (Nat.add a0 step) step (Nat.div (Nat.add n 4) 6)))
      (sumDenProg6F (Nat.add a0 (Nat.mul 2 step)) step (Nat.div (Nat.add n 3) 6)))
      (sumDenProg6F (Nat.add a0 (Nat.mul 3 step)) step (Nat.div (Nat.add n 2) 6)))
      (sumDenProg6F (Nat.add a0 (Nat.mul 4 step)) step (Nat.div (Nat.add n 1) 6)))
      (sumDenProg6F (Nat.add a0 (Nat.mul 5 step)) step (Nat.div n 6)))

def sumDenLinZ (A B : ℤ) (lo hi : ℕ) : ℕ :=
  if hi ≤ lo then 0
  else if B = 0 then
    if A < 0 then 0 else Nat.mul (Nat.sub hi lo) (denF A.toNat)
  else if 0 < B then
    let A0 := A + B * (lo : ℤ); let len := Nat.sub hi lo
    let skip := if 0 ≤ A0 then 0 else ((-A0) + B - 1).toNat / B.toNat
    if len ≤ skip then 0 else sumDenStepF (A0 + B * (skip : ℤ)).toNat B.toNat (Nat.sub len skip)
  else
    let step := (-B).toNat
    let A_last := A + B * ((hi - 1 : ℕ) : ℤ); let len := Nat.sub hi lo
    let skip := if 0 ≤ A_last then 0 else ((-A_last).toNat + step - 1) / step
    if len ≤ skip then 0 else sumDenStepF (A_last + (step : ℤ) * (skip : ℤ)).toNat step (Nat.sub len skip)

def sumCumLinBlock (aD bD aV bV : ℤ) (lo hi : ℕ) : SP :=
  let p := Nat.add (Nat.add (Nat.add
    (sumDenLinZ aV bV lo hi)
    (sumDenLinZ (aV - 2 * aD - 3) (bV - 2 * bD) lo hi))
    (sumDenLinZ (aV - 2 * aD - 4) (bV - 2 * bD) lo hi))
    (sumDenLinZ (aV - 2 * aD - 5) (bV - 2 * bD) lo hi)
  let n := Nat.add (Nat.add (Nat.add
    (sumDenLinZ (aV - aD - 1) (bV - bD) lo hi)
    (sumDenLinZ (aV - aD - 2) (bV - bD) lo hi))
    (sumDenLinZ (aV - aD - 3) (bV - bD) lo hi))
    (sumDenLinZ (aV - 3 * aD - 6) (bV - 3 * bD) lo hi)
  (p, n)

def sumCumLinZ (aD bD aU bU : ℤ) (lo hi : ℕ) : SP :=
  -- Active region: aD + bD*a ≥ 0 (a ≥ loD) ∧ aU + bU*a ≥ 0 (a < hiU)
  let loD := if 0 ≤ aD then 0 else ((-aD) + bD - 1).toNat / bD.toNat
  let hiU := if aU < 0 then 0 else if bU = 0 then hi else aU.toNat / (-bU).toNat + 1
  let lo1 := kMaxN lo loD
  let hi1 := kMinN hi hiU
  if hi1 ≤ lo1 then (0, 0)
  else
    -- Switch point: 3*(aD + bD*a) ≥ aU + bU*a <=> (3*bD - bU)*a ≥ aU - 3*aD
    let diff := aU - 3 * aD
    let slope := 3 * bD - bU
    let sw := if diff ≤ 0 then 0 else (diff + slope - 1).toNat / slope.toNat
    let mid := kMinN hi1 (kMaxN lo1 sw)
    -- On [lo1, mid): 3*D < U so v = 3*D; on [mid, hi1): U ≤ 3*D so v = U!
    spAdd (sumCumLinBlock aD bD (3 * aD) (3 * bD) lo1 mid)
          (sumCumLinBlock aD bD aU bU mid hi1)

def sumKl1SP (q lo hi : ℕ) : SP :=
  let qz : ℤ := q
  let t1 := sumCumLinZ (qz - 8000) 4 4667 0 lo hi
  let t2 := sumCumLinZ (qz - 9391) 4 494 0 lo hi
  let t3 := sumCumLinZ (qz - 9391) 4 493 (-1) lo hi
  let t4 := sumCumLinZ (qz - 8000) 4 (12666 - qz) (-1) lo hi
  let t5 := sumCumLinZ (qz - 8000) 3 (12666 - qz) (-4) lo hi
  let t6 := sumCumLinZ (qz - 8000) 3 4666 (-1) lo hi
  spSub (spAdd (spSub (spAdd (spSub t1 t2) t3) t4) t5) t6

def a2Tail8000 (q : ℕ) : ℕ := Nat.div (Nat.sub (Nat.add 7999 (capF q)) q) 4

def a1Tail8000 (q : ℕ) : ℕ :=
  kMinN (a2Tail8000 q) (cond (Nat.blt q 9665) (kMaxN 1 (Nat.div (Nat.mul (Nat.sub 9665 q) 3) 4)) 1)

def tailGradeSP (q : ℕ) : SP :=
  let d := capF q
  let aEnd := Nat.sub 12667 q
  let a1 := a1Tail8000 q
  let a2 := a2Tail8000 q
  -- `[0, a1) + [a1, a2)` both contribute `activeFee` ⇒ merge into ONE `activeRunNat8000 d (cappedSP d 4667) 0 a2`!
  -- Subtract `24 * sumKl1SP q a1 a2`, add `targetRunNat8000 q d a2 (aEnd - a2)`!
  spAdd (spSub (activeRunNat8000 d (cappedSP d 4667) 0 a2) (spScale 24 (sumKl1SP q a1 a2)))
        (targetRunNat8000 q d a2 (Nat.sub aEnd a2))

theorem go_cut (f : ℕ → SP) (q m n : ℕ) (a : SP) :
    sumSP_rem.go f q (m+n) a = sumSP_rem.go f (q+m) n (sumSP_rem.go f q m a) := by
  induction m generalizing q a with
  | zero => simp [sumSP_rem.go]
  | succ m ih =>
    rw [Nat.succ_add]
    change sumSP_rem.go f (q.add 1) (m+n) (spAdd a (f q)) =
      sumSP_rem.go f (q+(m+1)) n (sumSP_rem.go f (q.add 1) m (spAdd a (f q)))
    rw [ih, show (q.add 1) + m = q + (m + 1) by change q + 1 + m = q + (m + 1); omega]

theorem join (f : ℕ → SP) (q m n : ℕ) (a b c : SP)
    (first : sumSP_rem.go f q m a = b) (second : sumSP_rem.go f (q+m) n b = c) :
    sumSP_rem.go f q (m+n) a = c := (go_cut f q m n a).trans (by rw [first]; exact second)

theorem head_0 : sumSP_rem.go headGradeSP 0 160 (0,0) = (78088302957504,72733078278336) := by decide +kernel
theorem head_1 : sumSP_rem.go headGradeSP 160 160 (78088302957504,72733078278336) = (1178057591054208,1095316048755072) := by decide +kernel
theorem head_2 : sumSP_rem.go headGradeSP 320 160 (1178057591054208,1095316048755072) = (5626091194082112,5216686295366208) := by decide +kernel
theorem head_3 : sumSP_rem.go headGradeSP 480 160 (5626091194082112,5216686295366208) = (16731994401513216,15463769615487744) := by decide +kernel
theorem head_4 : sumSP_rem.go headGradeSP 640 160 (16731994401513216,15463769615487744) = (38306010641699520,35268362728735680) := by decide +kernel
theorem head_5 : sumSP_rem.go headGradeSP 800 160 (38306010641699520,35268362728735680) = (74175637661073024,67994015785766016) := by decide +kernel
theorem head_6 : sumSP_rem.go headGradeSP 960 160 (74175637661073024,67994015785766016) = (127702443703345728,116462914877074752) := by decide +kernel
theorem head_7 : sumSP_rem.go headGradeSP 1120 160 (127702443703345728,116462914877074752) = (201298883688709632,182482764541797888) := by decide +kernel
theorem head_8 : sumSP_rem.go headGradeSP 1280 160 (201298883688709632,182482764541797888) = (289507741415821848,259936338954657840) := by decide +kernel
theorem head_9 : sumSP_rem.go headGradeSP 1440 160 (289507741415821848,259936338954657840) = (382604086199818104,338405894897991048) := by decide +kernel
theorem head_10 : sumSP_rem.go headGradeSP 1600 160 (382604086199818104,338405894897991048) = (475338966450079128,411988188325073592) := by decide +kernel
theorem head_11 : sumSP_rem.go headGradeSP 1760 160 (475338966450079128,411988188325073592) = (562149054227970336,474661948183855464) := by decide +kernel
theorem head_12 : sumSP_rem.go headGradeSP 1920 160 (562149054227970336,474661948183855464) = (644739891137980248,528069819214801440) := by decide +kernel
theorem head_13 : sumSP_rem.go headGradeSP 2080 160 (644739891137980248,528069819214801440) = (724166754589600344,573568146424894944) := by decide +kernel
theorem head_14 : sumSP_rem.go headGradeSP 2240 160 (724166754589600344,573568146424894944) = (801024318531175200,612364850379599112) := by decide +kernel
theorem head_15 : sumSP_rem.go headGradeSP 2400 160 (801024318531175200,612364850379599112) = (875542032142363104,645525081743933832) := by decide +kernel
theorem head_16 : sumSP_rem.go headGradeSP 2560 160 (875542032142363104,645525081743933832) = (947839663460354208,673996962691577352) := by decide +kernel
theorem head_17 : sumSP_rem.go headGradeSP 2720 160 (947839663460354208,673996962691577352) = (1018018495378972512,698619356177025672) := by decide +kernel
theorem head_18 : sumSP_rem.go headGradeSP 2880 160 (1018018495378972512,698619356177025672) = (1086164487164522016,720128291306454792) := by decide +kernel
theorem head_19 : sumSP_rem.go headGradeSP 3040 160 (1086164487164522016,720128291306454792) = (1152349532746986720,739163254793720712) := by decide +kernel
theorem head_20 : sumSP_rem.go headGradeSP 3200 160 (1152349532746986720,739163254793720712) = (1216632719011933824,756273482416711032) := by decide +kernel
theorem head_21 : sumSP_rem.go headGradeSP 3360 160 (1216632719011933824,756273482416711032) = (1279061598725110608,771924257790043392) := by decide +kernel
theorem head_22 : sumSP_rem.go headGradeSP 3520 160 (1279061598725110608,771924257790043392) = (1339673703815038320,786503331316762416) := by decide +kernel
theorem head_23 : sumSP_rem.go headGradeSP 3680 160 (1339673703815038320,786503331316762416) = (1398498509525066304,800327564574766776) := by decide +kernel

theorem head_24 : sumSP_rem.go headGradeSP 3840 160 (1398498509525066304,800327564574766776) = (1455559528633263888,813649639737155136) := by decide +kernel
theorem head_25 : sumSP_rem.go headGradeSP 4000 160 (1455559528633263888,813649639737155136) = (1510876408604420400,826664770458626160) := by decide +kernel
theorem head_26 : sumSP_rem.go headGradeSP 4160 160 (1510876408604420400,826664770458626160) = (1564466657301145968,839517195718888296) := by decide +kernel
theorem head_27 : sumSP_rem.go headGradeSP 4320 160 (1564466657301145968,839517195718888296) = (1616346745503444672,852306144382013520) := by decide +kernel
theorem head_28 : sumSP_rem.go headGradeSP 4480 160 (1616346745503444672,852306144382013520) = (1666535154903189312,865093147384536624) := by decide +kernel
theorem head_29 : sumSP_rem.go headGradeSP 4640 27 (1666535154903189312,865093147384536624) = (1674839114489769096,867253324629793608) := by decide +kernel

theorem tail_0 : sumSP_rem.go tailGradeSP 9200 24 (0,0) = (4055807970440760,3640267093112784) := by decide +kernel
theorem tail_1 : sumSP_rem.go tailGradeSP 9224 24 (4055807970440760,3640267093112784) = (8129782025438544,7309477987510080) := by decide +kernel
theorem tail_2 : sumSP_rem.go tailGradeSP 9248 24 (8129782025438544,7309477987510080) = (12223062147000144,11008641113811312) := by decide +kernel
theorem tail_3 : sumSP_rem.go tailGradeSP 9272 24 (12223062147000144,11008641113811312) = (16336262645814432,14738246823827904) := by decide +kernel
theorem tail_4 : sumSP_rem.go tailGradeSP 9296 24 (16336262645814432,14738246823827904) = (20470508643198048,18499301896368336) := by decide +kernel
theorem tail_5 : sumSP_rem.go tailGradeSP 9320 24 (20470508643198048,18499301896368336) = (24626532540505320,22292423146885152) := by decide +kernel
theorem tail_6 : sumSP_rem.go tailGradeSP 9344 24 (24626532540505320,22292423146885152) = (28805460897757152,26118621620555904) := by decide +kernel
theorem tail_7 : sumSP_rem.go tailGradeSP 9368 24 (28805460897757152,26118621620555904) = (33008155767615216,29978642715300864) := by decide +kernel
theorem tail_8 : sumSP_rem.go tailGradeSP 9392 24 (33008155767615216,29978642715300864) = (37235762124013536,33873513592825056) := by decide +kernel
theorem tail_9 : sumSP_rem.go tailGradeSP 9416 24 (37235762124013536,33873513592825056) = (41489282650644768,37804118103285624) := by decide +kernel
theorem tail_10 : sumSP_rem.go tailGradeSP 9440 24 (41489282650644768,37804118103285624) = (45769897994961840,41771517157589472) := by decide +kernel
theorem tail_11 : sumSP_rem.go tailGradeSP 9464 24 (45769897994961840,41771517157589472) = (50078763104324448,45776745196266024) := by decide +kernel
theorem tail_12 : sumSP_rem.go tailGradeSP 9488 24 (50078763104324448,45776745196266024) = (54417111363494208,49820914451972376) := by decide +kernel
theorem tail_13 : sumSP_rem.go tailGradeSP 9512 24 (54417111363494208,49820914451972376) = (58786261006666776,53905221489664896) := by decide +kernel
theorem tail_14 : sumSP_rem.go tailGradeSP 9536 24 (58786261006666776,53905221489664896) = (63187515247372176,58030847464824048) := by decide +kernel
theorem tail_15 : sumSP_rem.go tailGradeSP 9560 24 (63187515247372176,58030847464824048) = (67622367300027432,62199163275955920) := by decide +kernel
theorem tail_16 : sumSP_rem.go tailGradeSP 9584 24 (67622367300027432,62199163275955920) = (72092207360482848,66411436821045408) := by decide +kernel
theorem tail_17 : sumSP_rem.go tailGradeSP 9608 24 (72092207360482848,66411436821045408) = (76598715393978096,70669225982488944) := by decide +kernel
theorem tail_18 : sumSP_rem.go tailGradeSP 9632 24 (76598715393978096,70669225982488944) = (81143387988276408,74973905158176240) := by decide +kernel
theorem tail_19 : sumSP_rem.go tailGradeSP 9656 24 (81143387988276408,74973905158176240) = (85713078175757064,79312204489071888) := by decide +kernel
theorem tail_20 : sumSP_rem.go tailGradeSP 9680 24 (85713078175757064,79312204489071888) = (90262342876055952,83638557224321256) := by decide +kernel
theorem tail_21 : sumSP_rem.go tailGradeSP 9704 24 (90262342876055952,83638557224321256) = (94788923997202992,87950581250080872) := by decide +kernel
theorem tail_22 : sumSP_rem.go tailGradeSP 9728 24 (94788923997202992,87950581250080872) = (99293420356874280,92248751051616936) := by decide +kernel
theorem tail_23 : sumSP_rem.go tailGradeSP 9752 24 (99293420356874280,92248751051616936) = (103776883053118536,96533992861664232) := by decide +kernel

theorem tail_24 : sumSP_rem.go tailGradeSP 9776 24 (103776883053118536,96533992861664232) = (108239860452639504,100806731813183736) := by decide +kernel
theorem tail_25 : sumSP_rem.go tailGradeSP 9800 24 (108239860452639504,100806731813183736) = (112683402420919968,105067889392293888) := by decide +kernel
theorem tail_26 : sumSP_rem.go tailGradeSP 9824 24 (112683402420919968,105067889392293888) = (117108073161076632,109317902600095608) := by decide +kernel
theorem tail_27 : sumSP_rem.go tailGradeSP 9848 24 (117108073161076632,109317902600095608) = (121514865327667560,113557635743588976) := by decide +kernel
theorem tail_28 : sumSP_rem.go tailGradeSP 9872 24 (121514865327667560,113557635743588976) = (125904384582455256,117787564936882056) := by decide +kernel
theorem tail_29 : sumSP_rem.go tailGradeSP 9896 24 (125904384582455256,117787564936882056) = (130277572423818336,122008500693443472) := by decide +kernel
theorem tail_30 : sumSP_rem.go tailGradeSP 9920 24 (130277572423818336,122008500693443472) = (134635077634591248,126220959309166200) := by decide +kernel
theorem tail_31 : sumSP_rem.go tailGradeSP 9944 24 (134635077634591248,126220959309166200) = (138977798220029760,130425704560526400) := by decide +kernel
theorem tail_32 : sumSP_rem.go tailGradeSP 9968 24 (138977798220029760,130425704560526400) = (143306428285055520,134623294498306632) := by decide +kernel
theorem tail_33 : sumSP_rem.go tailGradeSP 9992 24 (143306428285055520,134623294498306632) = (147621829639039728,138814452839997096) := by decide +kernel
theorem tail_34 : sumSP_rem.go tailGradeSP 10016 24 (147621829639039728,138814452839997096) = (151924743150392664,142999780223697072) := by decide +kernel
theorem tail_35 : sumSP_rem.go tailGradeSP 10040 24 (151924743150392664,142999780223697072) = (156216002117630016,147179967374866608) := by decide +kernel
theorem tail_36 : sumSP_rem.go tailGradeSP 10064 24 (156216002117630016,147179967374866608) = (160496396179950528,151355658891251760) := by decide +kernel
theorem tail_37 : sumSP_rem.go tailGradeSP 10088 24 (160496396179950528,151355658891251760) = (164766737768238696,155527519529840400) := by decide +kernel
theorem tail_38 : sumSP_rem.go tailGradeSP 10112 24 (164766737768238696,155527519529840400) = (169027866451725792,159696238400707680) := by decide +kernel
theorem tail_39 : sumSP_rem.go tailGradeSP 10136 24 (169027866451725792,159696238400707680) = (173280581646350640,163862461527195672) := by decide +kernel
theorem tail_40 : sumSP_rem.go tailGradeSP 10160 24 (173280581646350640,163862461527195672) = (177525774562383024,168026923604827800) := by decide +kernel
theorem tail_41 : sumSP_rem.go tailGradeSP 10184 24 (177525774562383024,168026923604827800) = (181764239725924704,172190259428907960) := by decide +kernel
theorem tail_42 : sumSP_rem.go tailGradeSP 10208 24 (181764239725924704,172190259428907960) = (185996920740093840,176353249428323352) := by decide +kernel
theorem tail_43 : sumSP_rem.go tailGradeSP 10232 24 (185996920740093840,176353249428323352) = (190224615362490984,180516524674020648) := by decide +kernel
theorem tail_44 : sumSP_rem.go tailGradeSP 10256 24 (190224615362490984,180516524674020648) = (194448320889723480,184680911987838000) := by decide +kernel
theorem tail_45 : sumSP_rem.go tailGradeSP 10280 24 (194448320889723480,184680911987838000) = (198668847059793888,188847046845942312) := by decide +kernel
theorem tail_46 : sumSP_rem.go tailGradeSP 10304 24 (198668847059793888,188847046845942312) = (202887245081894232,193015802081240976) := by decide +kernel
theorem tail_47 : sumSP_rem.go tailGradeSP 10328 24 (202887245081894232,193015802081240976) = (207104345156877072,197187825440104104) := by decide +kernel

theorem tail_48 : sumSP_rem.go tailGradeSP 10352 24 (207104345156877072,197187825440104104) = (211321253112001776,201364035822023592) := by decide +kernel
theorem tail_49 : sumSP_rem.go tailGradeSP 10376 24 (211321253112001776,201364035822023592) = (215538839468055720,205545115034325936) := by decide +kernel
theorem tail_50 : sumSP_rem.go tailGradeSP 10400 24 (215538839468055720,205545115034325936) = (219758243745599496,209732003624816160) := by decide +kernel
theorem tail_51 : sumSP_rem.go tailGradeSP 10424 24 (219758243745599496,209732003624816160) = (223980392897664000,213925427501248248) := by decide +kernel
theorem tail_52 : sumSP_rem.go tailGradeSP 10448 24 (223980392897664000,213925427501248248) = (228206449343045304,218126342710268976) := by decide +kernel
theorem tail_53 : sumSP_rem.go tailGradeSP 10472 24 (228206449343045304,218126342710268976) = (232437418992592992,222335543524727544) := by decide +kernel
theorem tail_54 : sumSP_rem.go tailGradeSP 10496 24 (232437418992592992,222335543524727544) = (236674484102708856,226553994838057152) := by decide +kernel
theorem tail_55 : sumSP_rem.go tailGradeSP 10520 24 (236674484102708856,226553994838057152) = (240918727859305872,230782556771600496) := by decide +kernel
theorem tail_56 : sumSP_rem.go tailGradeSP 10544 24 (240918727859305872,230782556771600496) = (245171359820344680,235022209672284888) := by decide +kernel
theorem tail_57 : sumSP_rem.go tailGradeSP 10568 24 (245171359820344680,235022209672284888) = (249433539539716224,239273877710479152) := by decide +kernel
theorem tail_58 : sumSP_rem.go tailGradeSP 10592 24 (249433539539716224,239273877710479152) = (253706511042628872,243538562992474968) := by decide +kernel
theorem tail_59 : sumSP_rem.go tailGradeSP 10616 24 (253706511042628872,243538562992474968) = (257991507823505880,247817250480070536) := by decide +kernel
theorem tail_60 : sumSP_rem.go tailGradeSP 10640 24 (257991507823505880,247817250480070536) = (262289816389345392,252110971196412432) := by decide +kernel
theorem tail_61 : sumSP_rem.go tailGradeSP 10664 4 (262289816389345392,252110971196412432) = (263007580188382224,252828118958096736) := by decide +kernel

private theorem headFold_0 : sumSP_rem.go headGradeSP 0 320 (0,0) = (1178057591054208,1095316048755072) :=
  join headGradeSP 0 160 160 (0,0) (78088302957504,72733078278336) (1178057591054208,1095316048755072) head_0 head_1
private theorem headFold_1 : sumSP_rem.go headGradeSP 320 320 (1178057591054208,1095316048755072) = (16731994401513216,15463769615487744) :=
  join headGradeSP 320 160 160 (1178057591054208,1095316048755072) (5626091194082112,5216686295366208) (16731994401513216,15463769615487744) head_2 head_3
private theorem headFold_2 : sumSP_rem.go headGradeSP 640 320 (16731994401513216,15463769615487744) = (74175637661073024,67994015785766016) :=
  join headGradeSP 640 160 160 (16731994401513216,15463769615487744) (38306010641699520,35268362728735680) (74175637661073024,67994015785766016) head_4 head_5
private theorem headFold_3 : sumSP_rem.go headGradeSP 960 320 (74175637661073024,67994015785766016) = (201298883688709632,182482764541797888) :=
  join headGradeSP 960 160 160 (74175637661073024,67994015785766016) (127702443703345728,116462914877074752) (201298883688709632,182482764541797888) head_6 head_7
private theorem headFold_4 : sumSP_rem.go headGradeSP 1280 320 (201298883688709632,182482764541797888) = (382604086199818104,338405894897991048) :=
  join headGradeSP 1280 160 160 (201298883688709632,182482764541797888) (289507741415821848,259936338954657840) (382604086199818104,338405894897991048) head_8 head_9
private theorem headFold_5 : sumSP_rem.go headGradeSP 1600 320 (382604086199818104,338405894897991048) = (562149054227970336,474661948183855464) :=
  join headGradeSP 1600 160 160 (382604086199818104,338405894897991048) (475338966450079128,411988188325073592) (562149054227970336,474661948183855464) head_10 head_11
private theorem headFold_6 : sumSP_rem.go headGradeSP 1920 320 (562149054227970336,474661948183855464) = (724166754589600344,573568146424894944) :=
  join headGradeSP 1920 160 160 (562149054227970336,474661948183855464) (644739891137980248,528069819214801440) (724166754589600344,573568146424894944) head_12 head_13
private theorem headFold_7 : sumSP_rem.go headGradeSP 2240 320 (724166754589600344,573568146424894944) = (875542032142363104,645525081743933832) :=
  join headGradeSP 2240 160 160 (724166754589600344,573568146424894944) (801024318531175200,612364850379599112) (875542032142363104,645525081743933832) head_14 head_15
private theorem headFold_8 : sumSP_rem.go headGradeSP 2560 320 (875542032142363104,645525081743933832) = (1018018495378972512,698619356177025672) :=
  join headGradeSP 2560 160 160 (875542032142363104,645525081743933832) (947839663460354208,673996962691577352) (1018018495378972512,698619356177025672) head_16 head_17
private theorem headFold_9 : sumSP_rem.go headGradeSP 2880 320 (1018018495378972512,698619356177025672) = (1152349532746986720,739163254793720712) :=
  join headGradeSP 2880 160 160 (1018018495378972512,698619356177025672) (1086164487164522016,720128291306454792) (1152349532746986720,739163254793720712) head_18 head_19
private theorem headFold_10 : sumSP_rem.go headGradeSP 3200 320 (1152349532746986720,739163254793720712) = (1279061598725110608,771924257790043392) :=
  join headGradeSP 3200 160 160 (1152349532746986720,739163254793720712) (1216632719011933824,756273482416711032) (1279061598725110608,771924257790043392) head_20 head_21
private theorem headFold_11 : sumSP_rem.go headGradeSP 3520 320 (1279061598725110608,771924257790043392) = (1398498509525066304,800327564574766776) :=
  join headGradeSP 3520 160 160 (1279061598725110608,771924257790043392) (1339673703815038320,786503331316762416) (1398498509525066304,800327564574766776) head_22 head_23
private theorem headFold_12 : sumSP_rem.go headGradeSP 3840 320 (1398498509525066304,800327564574766776) = (1510876408604420400,826664770458626160) :=
  join headGradeSP 3840 160 160 (1398498509525066304,800327564574766776) (1455559528633263888,813649639737155136) (1510876408604420400,826664770458626160) head_24 head_25
private theorem headFold_13 : sumSP_rem.go headGradeSP 4160 320 (1510876408604420400,826664770458626160) = (1616346745503444672,852306144382013520) :=
  join headGradeSP 4160 160 160 (1510876408604420400,826664770458626160) (1564466657301145968,839517195718888296) (1616346745503444672,852306144382013520) head_26 head_27
private theorem headFold_14 : sumSP_rem.go headGradeSP 4480 187 (1616346745503444672,852306144382013520) = (1674839114489769096,867253324629793608) :=
  join headGradeSP 4480 160 27 (1616346745503444672,852306144382013520) (1666535154903189312,865093147384536624) (1674839114489769096,867253324629793608) head_28 head_29
private theorem headFold_15 : sumSP_rem.go headGradeSP 0 640 (0,0) = (16731994401513216,15463769615487744) :=
  join headGradeSP 0 320 320 (0,0) (1178057591054208,1095316048755072) (16731994401513216,15463769615487744) headFold_0 headFold_1
private theorem headFold_16 : sumSP_rem.go headGradeSP 640 640 (16731994401513216,15463769615487744) = (201298883688709632,182482764541797888) :=
  join headGradeSP 640 320 320 (16731994401513216,15463769615487744) (74175637661073024,67994015785766016) (201298883688709632,182482764541797888) headFold_2 headFold_3
private theorem headFold_17 : sumSP_rem.go headGradeSP 1280 640 (201298883688709632,182482764541797888) = (562149054227970336,474661948183855464) :=
  join headGradeSP 1280 320 320 (201298883688709632,182482764541797888) (382604086199818104,338405894897991048) (562149054227970336,474661948183855464) headFold_4 headFold_5
private theorem headFold_18 : sumSP_rem.go headGradeSP 1920 640 (562149054227970336,474661948183855464) = (875542032142363104,645525081743933832) :=
  join headGradeSP 1920 320 320 (562149054227970336,474661948183855464) (724166754589600344,573568146424894944) (875542032142363104,645525081743933832) headFold_6 headFold_7
private theorem headFold_19 : sumSP_rem.go headGradeSP 2560 640 (875542032142363104,645525081743933832) = (1152349532746986720,739163254793720712) :=
  join headGradeSP 2560 320 320 (875542032142363104,645525081743933832) (1018018495378972512,698619356177025672) (1152349532746986720,739163254793720712) headFold_8 headFold_9
private theorem headFold_20 : sumSP_rem.go headGradeSP 3200 640 (1152349532746986720,739163254793720712) = (1398498509525066304,800327564574766776) :=
  join headGradeSP 3200 320 320 (1152349532746986720,739163254793720712) (1279061598725110608,771924257790043392) (1398498509525066304,800327564574766776) headFold_10 headFold_11
private theorem headFold_21 : sumSP_rem.go headGradeSP 3840 640 (1398498509525066304,800327564574766776) = (1616346745503444672,852306144382013520) :=
  join headGradeSP 3840 320 320 (1398498509525066304,800327564574766776) (1510876408604420400,826664770458626160) (1616346745503444672,852306144382013520) headFold_12 headFold_13
private theorem headFold_22 : sumSP_rem.go headGradeSP 0 1280 (0,0) = (201298883688709632,182482764541797888) :=
  join headGradeSP 0 640 640 (0,0) (16731994401513216,15463769615487744) (201298883688709632,182482764541797888) headFold_15 headFold_16
private theorem headFold_23 : sumSP_rem.go headGradeSP 1280 1280 (201298883688709632,182482764541797888) = (875542032142363104,645525081743933832) :=
  join headGradeSP 1280 640 640 (201298883688709632,182482764541797888) (562149054227970336,474661948183855464) (875542032142363104,645525081743933832) headFold_17 headFold_18
private theorem headFold_24 : sumSP_rem.go headGradeSP 2560 1280 (875542032142363104,645525081743933832) = (1398498509525066304,800327564574766776) :=
  join headGradeSP 2560 640 640 (875542032142363104,645525081743933832) (1152349532746986720,739163254793720712) (1398498509525066304,800327564574766776) headFold_19 headFold_20
private theorem headFold_25 : sumSP_rem.go headGradeSP 3840 827 (1398498509525066304,800327564574766776) = (1674839114489769096,867253324629793608) :=
  join headGradeSP 3840 640 187 (1398498509525066304,800327564574766776) (1616346745503444672,852306144382013520) (1674839114489769096,867253324629793608) headFold_21 headFold_14
private theorem headFold_26 : sumSP_rem.go headGradeSP 0 2560 (0,0) = (875542032142363104,645525081743933832) :=
  join headGradeSP 0 1280 1280 (0,0) (201298883688709632,182482764541797888) (875542032142363104,645525081743933832) headFold_22 headFold_23
private theorem headFold_27 : sumSP_rem.go headGradeSP 2560 2107 (875542032142363104,645525081743933832) = (1674839114489769096,867253324629793608) :=
  join headGradeSP 2560 1280 827 (875542032142363104,645525081743933832) (1398498509525066304,800327564574766776) (1674839114489769096,867253324629793608) headFold_24 headFold_25
private theorem headFold_28 : sumSP_rem.go headGradeSP 0 4667 (0,0) = (1674839114489769096,867253324629793608) :=
  join headGradeSP 0 2560 2107 (0,0) (875542032142363104,645525081743933832) (1674839114489769096,867253324629793608) headFold_26 headFold_27
theorem headOK : spv (sumSP_rem headGradeSP 0 4667) = 807585789859975488 :=
  (congrArg spv headFold_28).trans (show spv (1674839114489769096,867253324629793608) = 807585789859975488 by decide +kernel)

private theorem tailFold_0 : sumSP_rem.go tailGradeSP 9200 48 (0,0) = (8129782025438544,7309477987510080) :=
  join tailGradeSP 9200 24 24 (0,0) (4055807970440760,3640267093112784) (8129782025438544,7309477987510080) tail_0 tail_1
private theorem tailFold_1 : sumSP_rem.go tailGradeSP 9248 48 (8129782025438544,7309477987510080) = (16336262645814432,14738246823827904) :=
  join tailGradeSP 9248 24 24 (8129782025438544,7309477987510080) (12223062147000144,11008641113811312) (16336262645814432,14738246823827904) tail_2 tail_3
private theorem tailFold_2 : sumSP_rem.go tailGradeSP 9296 48 (16336262645814432,14738246823827904) = (24626532540505320,22292423146885152) :=
  join tailGradeSP 9296 24 24 (16336262645814432,14738246823827904) (20470508643198048,18499301896368336) (24626532540505320,22292423146885152) tail_4 tail_5
private theorem tailFold_3 : sumSP_rem.go tailGradeSP 9344 48 (24626532540505320,22292423146885152) = (33008155767615216,29978642715300864) :=
  join tailGradeSP 9344 24 24 (24626532540505320,22292423146885152) (28805460897757152,26118621620555904) (33008155767615216,29978642715300864) tail_6 tail_7
private theorem tailFold_4 : sumSP_rem.go tailGradeSP 9392 48 (33008155767615216,29978642715300864) = (41489282650644768,37804118103285624) :=
  join tailGradeSP 9392 24 24 (33008155767615216,29978642715300864) (37235762124013536,33873513592825056) (41489282650644768,37804118103285624) tail_8 tail_9
private theorem tailFold_5 : sumSP_rem.go tailGradeSP 9440 48 (41489282650644768,37804118103285624) = (50078763104324448,45776745196266024) :=
  join tailGradeSP 9440 24 24 (41489282650644768,37804118103285624) (45769897994961840,41771517157589472) (50078763104324448,45776745196266024) tail_10 tail_11
private theorem tailFold_6 : sumSP_rem.go tailGradeSP 9488 48 (50078763104324448,45776745196266024) = (58786261006666776,53905221489664896) :=
  join tailGradeSP 9488 24 24 (50078763104324448,45776745196266024) (54417111363494208,49820914451972376) (58786261006666776,53905221489664896) tail_12 tail_13
private theorem tailFold_7 : sumSP_rem.go tailGradeSP 9536 48 (58786261006666776,53905221489664896) = (67622367300027432,62199163275955920) :=
  join tailGradeSP 9536 24 24 (58786261006666776,53905221489664896) (63187515247372176,58030847464824048) (67622367300027432,62199163275955920) tail_14 tail_15
private theorem tailFold_8 : sumSP_rem.go tailGradeSP 9584 48 (67622367300027432,62199163275955920) = (76598715393978096,70669225982488944) :=
  join tailGradeSP 9584 24 24 (67622367300027432,62199163275955920) (72092207360482848,66411436821045408) (76598715393978096,70669225982488944) tail_16 tail_17
private theorem tailFold_9 : sumSP_rem.go tailGradeSP 9632 48 (76598715393978096,70669225982488944) = (85713078175757064,79312204489071888) :=
  join tailGradeSP 9632 24 24 (76598715393978096,70669225982488944) (81143387988276408,74973905158176240) (85713078175757064,79312204489071888) tail_18 tail_19
private theorem tailFold_10 : sumSP_rem.go tailGradeSP 9680 48 (85713078175757064,79312204489071888) = (94788923997202992,87950581250080872) :=
  join tailGradeSP 9680 24 24 (85713078175757064,79312204489071888) (90262342876055952,83638557224321256) (94788923997202992,87950581250080872) tail_20 tail_21
private theorem tailFold_11 : sumSP_rem.go tailGradeSP 9728 48 (94788923997202992,87950581250080872) = (103776883053118536,96533992861664232) :=
  join tailGradeSP 9728 24 24 (94788923997202992,87950581250080872) (99293420356874280,92248751051616936) (103776883053118536,96533992861664232) tail_22 tail_23
private theorem tailFold_12 : sumSP_rem.go tailGradeSP 9776 48 (103776883053118536,96533992861664232) = (112683402420919968,105067889392293888) :=
  join tailGradeSP 9776 24 24 (103776883053118536,96533992861664232) (108239860452639504,100806731813183736) (112683402420919968,105067889392293888) tail_24 tail_25
private theorem tailFold_13 : sumSP_rem.go tailGradeSP 9824 48 (112683402420919968,105067889392293888) = (121514865327667560,113557635743588976) :=
  join tailGradeSP 9824 24 24 (112683402420919968,105067889392293888) (117108073161076632,109317902600095608) (121514865327667560,113557635743588976) tail_26 tail_27
private theorem tailFold_14 : sumSP_rem.go tailGradeSP 9872 48 (121514865327667560,113557635743588976) = (130277572423818336,122008500693443472) :=
  join tailGradeSP 9872 24 24 (121514865327667560,113557635743588976) (125904384582455256,117787564936882056) (130277572423818336,122008500693443472) tail_28 tail_29
private theorem tailFold_15 : sumSP_rem.go tailGradeSP 9920 48 (130277572423818336,122008500693443472) = (138977798220029760,130425704560526400) :=
  join tailGradeSP 9920 24 24 (130277572423818336,122008500693443472) (134635077634591248,126220959309166200) (138977798220029760,130425704560526400) tail_30 tail_31
private theorem tailFold_16 : sumSP_rem.go tailGradeSP 9968 48 (138977798220029760,130425704560526400) = (147621829639039728,138814452839997096) :=
  join tailGradeSP 9968 24 24 (138977798220029760,130425704560526400) (143306428285055520,134623294498306632) (147621829639039728,138814452839997096) tail_32 tail_33
private theorem tailFold_17 : sumSP_rem.go tailGradeSP 10016 48 (147621829639039728,138814452839997096) = (156216002117630016,147179967374866608) :=
  join tailGradeSP 10016 24 24 (147621829639039728,138814452839997096) (151924743150392664,142999780223697072) (156216002117630016,147179967374866608) tail_34 tail_35
private theorem tailFold_18 : sumSP_rem.go tailGradeSP 10064 48 (156216002117630016,147179967374866608) = (164766737768238696,155527519529840400) :=
  join tailGradeSP 10064 24 24 (156216002117630016,147179967374866608) (160496396179950528,151355658891251760) (164766737768238696,155527519529840400) tail_36 tail_37
private theorem tailFold_19 : sumSP_rem.go tailGradeSP 10112 48 (164766737768238696,155527519529840400) = (173280581646350640,163862461527195672) :=
  join tailGradeSP 10112 24 24 (164766737768238696,155527519529840400) (169027866451725792,159696238400707680) (173280581646350640,163862461527195672) tail_38 tail_39
private theorem tailFold_20 : sumSP_rem.go tailGradeSP 10160 48 (173280581646350640,163862461527195672) = (181764239725924704,172190259428907960) :=
  join tailGradeSP 10160 24 24 (173280581646350640,163862461527195672) (177525774562383024,168026923604827800) (181764239725924704,172190259428907960) tail_40 tail_41
private theorem tailFold_21 : sumSP_rem.go tailGradeSP 10208 48 (181764239725924704,172190259428907960) = (190224615362490984,180516524674020648) :=
  join tailGradeSP 10208 24 24 (181764239725924704,172190259428907960) (185996920740093840,176353249428323352) (190224615362490984,180516524674020648) tail_42 tail_43
private theorem tailFold_22 : sumSP_rem.go tailGradeSP 10256 48 (190224615362490984,180516524674020648) = (198668847059793888,188847046845942312) :=
  join tailGradeSP 10256 24 24 (190224615362490984,180516524674020648) (194448320889723480,184680911987838000) (198668847059793888,188847046845942312) tail_44 tail_45
private theorem tailFold_23 : sumSP_rem.go tailGradeSP 10304 48 (198668847059793888,188847046845942312) = (207104345156877072,197187825440104104) :=
  join tailGradeSP 10304 24 24 (198668847059793888,188847046845942312) (202887245081894232,193015802081240976) (207104345156877072,197187825440104104) tail_46 tail_47
private theorem tailFold_24 : sumSP_rem.go tailGradeSP 10352 48 (207104345156877072,197187825440104104) = (215538839468055720,205545115034325936) :=
  join tailGradeSP 10352 24 24 (207104345156877072,197187825440104104) (211321253112001776,201364035822023592) (215538839468055720,205545115034325936) tail_48 tail_49
private theorem tailFold_25 : sumSP_rem.go tailGradeSP 10400 48 (215538839468055720,205545115034325936) = (223980392897664000,213925427501248248) :=
  join tailGradeSP 10400 24 24 (215538839468055720,205545115034325936) (219758243745599496,209732003624816160) (223980392897664000,213925427501248248) tail_50 tail_51
private theorem tailFold_26 : sumSP_rem.go tailGradeSP 10448 48 (223980392897664000,213925427501248248) = (232437418992592992,222335543524727544) :=
  join tailGradeSP 10448 24 24 (223980392897664000,213925427501248248) (228206449343045304,218126342710268976) (232437418992592992,222335543524727544) tail_52 tail_53
private theorem tailFold_27 : sumSP_rem.go tailGradeSP 10496 48 (232437418992592992,222335543524727544) = (240918727859305872,230782556771600496) :=
  join tailGradeSP 10496 24 24 (232437418992592992,222335543524727544) (236674484102708856,226553994838057152) (240918727859305872,230782556771600496) tail_54 tail_55
private theorem tailFold_28 : sumSP_rem.go tailGradeSP 10544 48 (240918727859305872,230782556771600496) = (249433539539716224,239273877710479152) :=
  join tailGradeSP 10544 24 24 (240918727859305872,230782556771600496) (245171359820344680,235022209672284888) (249433539539716224,239273877710479152) tail_56 tail_57
private theorem tailFold_29 : sumSP_rem.go tailGradeSP 10592 48 (249433539539716224,239273877710479152) = (257991507823505880,247817250480070536) :=
  join tailGradeSP 10592 24 24 (249433539539716224,239273877710479152) (253706511042628872,243538562992474968) (257991507823505880,247817250480070536) tail_58 tail_59
private theorem tailFold_30 : sumSP_rem.go tailGradeSP 10640 28 (257991507823505880,247817250480070536) = (263007580188382224,252828118958096736) :=
  join tailGradeSP 10640 24 4 (257991507823505880,247817250480070536) (262289816389345392,252110971196412432) (263007580188382224,252828118958096736) tail_60 tail_61
private theorem tailFold_31 : sumSP_rem.go tailGradeSP 9200 96 (0,0) = (16336262645814432,14738246823827904) :=
  join tailGradeSP 9200 48 48 (0,0) (8129782025438544,7309477987510080) (16336262645814432,14738246823827904) tailFold_0 tailFold_1
private theorem tailFold_32 : sumSP_rem.go tailGradeSP 9296 96 (16336262645814432,14738246823827904) = (33008155767615216,29978642715300864) :=
  join tailGradeSP 9296 48 48 (16336262645814432,14738246823827904) (24626532540505320,22292423146885152) (33008155767615216,29978642715300864) tailFold_2 tailFold_3
private theorem tailFold_33 : sumSP_rem.go tailGradeSP 9392 96 (33008155767615216,29978642715300864) = (50078763104324448,45776745196266024) :=
  join tailGradeSP 9392 48 48 (33008155767615216,29978642715300864) (41489282650644768,37804118103285624) (50078763104324448,45776745196266024) tailFold_4 tailFold_5
private theorem tailFold_34 : sumSP_rem.go tailGradeSP 9488 96 (50078763104324448,45776745196266024) = (67622367300027432,62199163275955920) :=
  join tailGradeSP 9488 48 48 (50078763104324448,45776745196266024) (58786261006666776,53905221489664896) (67622367300027432,62199163275955920) tailFold_6 tailFold_7
private theorem tailFold_35 : sumSP_rem.go tailGradeSP 9584 96 (67622367300027432,62199163275955920) = (85713078175757064,79312204489071888) :=
  join tailGradeSP 9584 48 48 (67622367300027432,62199163275955920) (76598715393978096,70669225982488944) (85713078175757064,79312204489071888) tailFold_8 tailFold_9
private theorem tailFold_36 : sumSP_rem.go tailGradeSP 9680 96 (85713078175757064,79312204489071888) = (103776883053118536,96533992861664232) :=
  join tailGradeSP 9680 48 48 (85713078175757064,79312204489071888) (94788923997202992,87950581250080872) (103776883053118536,96533992861664232) tailFold_10 tailFold_11
private theorem tailFold_37 : sumSP_rem.go tailGradeSP 9776 96 (103776883053118536,96533992861664232) = (121514865327667560,113557635743588976) :=
  join tailGradeSP 9776 48 48 (103776883053118536,96533992861664232) (112683402420919968,105067889392293888) (121514865327667560,113557635743588976) tailFold_12 tailFold_13
private theorem tailFold_38 : sumSP_rem.go tailGradeSP 9872 96 (121514865327667560,113557635743588976) = (138977798220029760,130425704560526400) :=
  join tailGradeSP 9872 48 48 (121514865327667560,113557635743588976) (130277572423818336,122008500693443472) (138977798220029760,130425704560526400) tailFold_14 tailFold_15
private theorem tailFold_39 : sumSP_rem.go tailGradeSP 9968 96 (138977798220029760,130425704560526400) = (156216002117630016,147179967374866608) :=
  join tailGradeSP 9968 48 48 (138977798220029760,130425704560526400) (147621829639039728,138814452839997096) (156216002117630016,147179967374866608) tailFold_16 tailFold_17
private theorem tailFold_40 : sumSP_rem.go tailGradeSP 10064 96 (156216002117630016,147179967374866608) = (173280581646350640,163862461527195672) :=
  join tailGradeSP 10064 48 48 (156216002117630016,147179967374866608) (164766737768238696,155527519529840400) (173280581646350640,163862461527195672) tailFold_18 tailFold_19
private theorem tailFold_41 : sumSP_rem.go tailGradeSP 10160 96 (173280581646350640,163862461527195672) = (190224615362490984,180516524674020648) :=
  join tailGradeSP 10160 48 48 (173280581646350640,163862461527195672) (181764239725924704,172190259428907960) (190224615362490984,180516524674020648) tailFold_20 tailFold_21
private theorem tailFold_42 : sumSP_rem.go tailGradeSP 10256 96 (190224615362490984,180516524674020648) = (207104345156877072,197187825440104104) :=
  join tailGradeSP 10256 48 48 (190224615362490984,180516524674020648) (198668847059793888,188847046845942312) (207104345156877072,197187825440104104) tailFold_22 tailFold_23
private theorem tailFold_43 : sumSP_rem.go tailGradeSP 10352 96 (207104345156877072,197187825440104104) = (223980392897664000,213925427501248248) :=
  join tailGradeSP 10352 48 48 (207104345156877072,197187825440104104) (215538839468055720,205545115034325936) (223980392897664000,213925427501248248) tailFold_24 tailFold_25
private theorem tailFold_44 : sumSP_rem.go tailGradeSP 10448 96 (223980392897664000,213925427501248248) = (240918727859305872,230782556771600496) :=
  join tailGradeSP 10448 48 48 (223980392897664000,213925427501248248) (232437418992592992,222335543524727544) (240918727859305872,230782556771600496) tailFold_26 tailFold_27
private theorem tailFold_45 : sumSP_rem.go tailGradeSP 10544 96 (240918727859305872,230782556771600496) = (257991507823505880,247817250480070536) :=
  join tailGradeSP 10544 48 48 (240918727859305872,230782556771600496) (249433539539716224,239273877710479152) (257991507823505880,247817250480070536) tailFold_28 tailFold_29
private theorem tailFold_46 : sumSP_rem.go tailGradeSP 9200 192 (0,0) = (33008155767615216,29978642715300864) :=
  join tailGradeSP 9200 96 96 (0,0) (16336262645814432,14738246823827904) (33008155767615216,29978642715300864) tailFold_31 tailFold_32
private theorem tailFold_47 : sumSP_rem.go tailGradeSP 9392 192 (33008155767615216,29978642715300864) = (67622367300027432,62199163275955920) :=
  join tailGradeSP 9392 96 96 (33008155767615216,29978642715300864) (50078763104324448,45776745196266024) (67622367300027432,62199163275955920) tailFold_33 tailFold_34
private theorem tailFold_48 : sumSP_rem.go tailGradeSP 9584 192 (67622367300027432,62199163275955920) = (103776883053118536,96533992861664232) :=
  join tailGradeSP 9584 96 96 (67622367300027432,62199163275955920) (85713078175757064,79312204489071888) (103776883053118536,96533992861664232) tailFold_35 tailFold_36
private theorem tailFold_49 : sumSP_rem.go tailGradeSP 9776 192 (103776883053118536,96533992861664232) = (138977798220029760,130425704560526400) :=
  join tailGradeSP 9776 96 96 (103776883053118536,96533992861664232) (121514865327667560,113557635743588976) (138977798220029760,130425704560526400) tailFold_37 tailFold_38
private theorem tailFold_50 : sumSP_rem.go tailGradeSP 9968 192 (138977798220029760,130425704560526400) = (173280581646350640,163862461527195672) :=
  join tailGradeSP 9968 96 96 (138977798220029760,130425704560526400) (156216002117630016,147179967374866608) (173280581646350640,163862461527195672) tailFold_39 tailFold_40
private theorem tailFold_51 : sumSP_rem.go tailGradeSP 10160 192 (173280581646350640,163862461527195672) = (207104345156877072,197187825440104104) :=
  join tailGradeSP 10160 96 96 (173280581646350640,163862461527195672) (190224615362490984,180516524674020648) (207104345156877072,197187825440104104) tailFold_41 tailFold_42
private theorem tailFold_52 : sumSP_rem.go tailGradeSP 10352 192 (207104345156877072,197187825440104104) = (240918727859305872,230782556771600496) :=
  join tailGradeSP 10352 96 96 (207104345156877072,197187825440104104) (223980392897664000,213925427501248248) (240918727859305872,230782556771600496) tailFold_43 tailFold_44
private theorem tailFold_53 : sumSP_rem.go tailGradeSP 10544 124 (240918727859305872,230782556771600496) = (263007580188382224,252828118958096736) :=
  join tailGradeSP 10544 96 28 (240918727859305872,230782556771600496) (257991507823505880,247817250480070536) (263007580188382224,252828118958096736) tailFold_45 tailFold_30
private theorem tailFold_54 : sumSP_rem.go tailGradeSP 9200 384 (0,0) = (67622367300027432,62199163275955920) :=
  join tailGradeSP 9200 192 192 (0,0) (33008155767615216,29978642715300864) (67622367300027432,62199163275955920) tailFold_46 tailFold_47
private theorem tailFold_55 : sumSP_rem.go tailGradeSP 9584 384 (67622367300027432,62199163275955920) = (138977798220029760,130425704560526400) :=
  join tailGradeSP 9584 192 192 (67622367300027432,62199163275955920) (103776883053118536,96533992861664232) (138977798220029760,130425704560526400) tailFold_48 tailFold_49
private theorem tailFold_56 : sumSP_rem.go tailGradeSP 9968 384 (138977798220029760,130425704560526400) = (207104345156877072,197187825440104104) :=
  join tailGradeSP 9968 192 192 (138977798220029760,130425704560526400) (173280581646350640,163862461527195672) (207104345156877072,197187825440104104) tailFold_50 tailFold_51
private theorem tailFold_57 : sumSP_rem.go tailGradeSP 10352 316 (207104345156877072,197187825440104104) = (263007580188382224,252828118958096736) :=
  join tailGradeSP 10352 192 124 (207104345156877072,197187825440104104) (240918727859305872,230782556771600496) (263007580188382224,252828118958096736) tailFold_52 tailFold_53
private theorem tailFold_58 : sumSP_rem.go tailGradeSP 9200 768 (0,0) = (138977798220029760,130425704560526400) :=
  join tailGradeSP 9200 384 384 (0,0) (67622367300027432,62199163275955920) (138977798220029760,130425704560526400) tailFold_54 tailFold_55
private theorem tailFold_59 : sumSP_rem.go tailGradeSP 9968 700 (138977798220029760,130425704560526400) = (263007580188382224,252828118958096736) :=
  join tailGradeSP 9968 384 316 (138977798220029760,130425704560526400) (207104345156877072,197187825440104104) (263007580188382224,252828118958096736) tailFold_56 tailFold_57
private theorem tailFold_60 : sumSP_rem.go tailGradeSP 9200 1468 (0,0) = (263007580188382224,252828118958096736) :=
  join tailGradeSP 9200 768 700 (0,0) (138977798220029760,130425704560526400) (263007580188382224,252828118958096736) tailFold_58 tailFold_59
theorem tailOK : spv (sumSP_rem tailGradeSP 9200 1468) = 10179461230285488 :=
  (congrArg spv tailFold_60).trans (show spv (263007580188382224,252828118958096736) = 10179461230285488 by decide +kernel)

end Rescue739.Rem8
