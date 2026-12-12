import Mathlib.Data.Int.Basic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Rescue739.Rem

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
  cond (Nat.ble 4321 d && Nat.ble 12963 u)
    (spSub (cumSP d u) (cumSP (Nat.sub d 4321) (Nat.sub u 12963)))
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
  cond (Nat.blt q 28800) 13920 (Nat.div (Nat.sub 1041100 (Nat.mul 26 q)) 25)

def cumLeadNatZ (d a b : ℕ) : SP :=
  cond (Nat.ble b a) (cumPrefixSP d (Nat.sub a b)) (0, 0)

def cappedPrefixNatZ24000 (d a b : ℕ) : SP :=
  cond (Nat.ble 4321 d)
    (spSub (cumLeadNatZ d a b) (cumLeadNatZ (Nat.sub d 4321) a (Nat.add b 12963)))
    (cumLeadNatZ d a b)

def cappedWindowNatZ24000 (d a b n : ℕ) : SP :=
  spSub (cappedPrefixNatZ24000 d (Nat.add a 1) b) (cappedPrefixNatZ24000 d (Nat.add a 1) (Nat.add b n))

def targetWindowNatZ24000 (d a b n : ℕ) : SP :=
  spSub (cumLeadNatZ d (Nat.add a 1) b) (cumLeadNatZ d (Nat.add a 1) (Nat.add b n))

def activeRunNat24000 (d : ℕ) (oldHi : SP) (lo n : ℕ) : SP :=
  spSub
    (cond (Nat.blt lo 24000) (spScale (Nat.mul 24 n) oldHi) (cappedWindowNatZ24000 d 37919 lo n))
    (cappedWindowNatZ24000 d 13919 lo n)

def targetRunNatR24000 (q d lo n rem : ℕ) : SP :=
  let ql := Nat.add q lo
  cond (Nat.ble rem d)
    (spAdd (spSub (spSub (targetWindowNatZ24000 d 37919 ql n)
        (targetWindowNatZ24000 (Nat.sub d rem) 37919 (Nat.add ql (Nat.mul 3 rem)) n))
      (targetWindowNatZ24000 d 13919 lo n))
      (targetWindowNatZ24000 (Nat.sub d rem) 13919 lo n))
    (spSub (targetWindowNatZ24000 d 37919 ql n) (targetWindowNatZ24000 d 13919 lo n))

def targetRunNat24000 (q d lo n : ℕ) : SP :=
  cond (Nat.blt (Nat.add 23999 d) q) (0, 0)
    (targetRunNatR24000 q d lo n (Nat.add (kMinN d (Nat.div (Nat.sub (Nat.add 23999 d) q) 4)) 1))

def acHead24000 (q : ℕ) : ℕ :=
  let aEnd := Nat.sub 37920 q
  let raw :=
    cond (Nat.blt q 4321) 0
      (cond (Nat.blt q 4980) (Nat.sub 20640 (Nat.div (Nat.mul (Nat.sub q 4321) 109) 50))
        (cond (Nat.blt q 5600) (Nat.sub 19200 (Nat.div (Nat.mul (Nat.sub q 4980) 5) 4))
          (cond (Nat.blt q 11500) (Nat.sub 24004 q)
            (Nat.add (Nat.sub 24004 q) (Nat.div (Nat.mul (Nat.sub q 11500) 3) 100)))))
  kMinN raw (kMinN 24000 aEnd)

def headGradeSP (q : ℕ) : SP :=
  let ac := acHead24000 q
  let aEnd := Nat.sub 37920 q
  let act := cond (Nat.beq ac 0) (0, 0) (activeRunNat24000 q (cappedSP q 13920) 0 ac)
  spAdd act (targetRunNat24000 q q ac (Nat.sub aEnd ac))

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
  let t1 := sumCumLinZ (qz - 24000) 4 13920 0 lo hi
  let t2 := sumCumLinZ (qz - 28321) 4 957 0 lo hi
  let t3 := sumCumLinZ (qz - 28321) 4 956 (-1) lo hi
  let t4 := sumCumLinZ (qz - 24000) 4 (37919 - qz) (-1) lo hi
  let t5 := sumCumLinZ (qz - 24000) 3 (37919 - qz) (-4) lo hi
  let t6 := sumCumLinZ (qz - 24000) 3 13919 (-1) lo hi
  spSub (spAdd (spSub (spAdd (spSub t1 t2) t3) t4) t5) t6

def a2Tail24000 (q : ℕ) : ℕ := Nat.div (Nat.sub (Nat.add 23999 (capF q)) q) 4

def a1Tail24000 (_q : ℕ) : ℕ := 1

def tailGradeSP (q : ℕ) : SP :=
  let d := capF q
  let aEnd := Nat.sub 37920 q
  let a1 := a1Tail24000 q
  let a2 := a2Tail24000 q
  -- `[0, a1) + [a1, a2)` both contribute `activeFee` ⇒ merge into ONE `activeRunNat24000 d (cappedSP d 13920) 0 a2`!
  -- Subtract `24 * sumKl1SP q a1 a2`, add `targetRunNat24000 q d a2 (aEnd - a2)`!
  spAdd (spSub (activeRunNat24000 d (cappedSP d 13920) 0 a2) (spScale 24 (sumKl1SP q a1 a2)))
        (targetRunNat24000 q d a2 (Nat.sub aEnd a2))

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

theorem head_0 : sumSP_rem.go headGradeSP 0 160 (0,0) = (160299318860352,144060597221184) := by decide +kernel
theorem head_1 : sumSP_rem.go headGradeSP 160 160 (160299318860352,144060597221184) = (2514905980927104,2261228497507968) := by decide +kernel
theorem head_2 : sumSP_rem.go headGradeSP 320 160 (2514905980927104,2261228497507968) = (12527541167384256,11258132280188352) := by decide +kernel
theorem head_3 : sumSP_rem.go headGradeSP 480 160 (12527541167384256,11258132280188352) = (38986064022935808,35008246701870336) := by decide +kernel
theorem head_4 : sumSP_rem.go headGradeSP 640 160 (38986064022935808,35008246701870336) = (93735713921405760,84095201291641920) := by decide +kernel
theorem head_5 : sumSP_rem.go headGradeSP 800 160 (93735713921405760,84095201291641920) = (191412352731338112,171556088946271104) := by decide +kernel
theorem head_6 : sumSP_rem.go headGradeSP 960 160 (191412352731338112,171556088946271104) = (349175707081596864,312624774525405888) := by decide +kernel
theorem head_7 : sumSP_rem.go headGradeSP 1120 160 (349175707081596864,312624774525405888) = (586442610626966016,524475203446774272) := by decide +kernel
theorem head_8 : sumSP_rem.go headGradeSP 1280 160 (586442610626966016,524475203446774272) = (924620246313749568,825964710281384256) := by decide +kernel
theorem head_9 : sumSP_rem.go headGradeSP 1440 160 (924620246313749568,825964710281384256) = (1386839388645371520,1237377327348723840) := by decide +kernel
theorem head_10 : sumSP_rem.go headGradeSP 1600 160 (1386839388645371520,1237377327348723840) = (1997687645947975872,1780167093311961024) := by decide +kernel
theorem head_11 : sumSP_rem.go headGradeSP 1760 160 (1997687645947975872,1780167093311961024) = (2782942702636026624,2476701361773143808) := by decide +kernel
theorem head_12 : sumSP_rem.go headGradeSP 1920 160 (2782942702636026624,2476701361773143808) = (3769305561477907776,3350004109868400192) := by decide +kernel
theorem head_13 : sumSP_rem.go headGradeSP 2080 160 (3769305561477907776,3350004109868400192) = (4984133785861523328,4423499246863138176) := by decide +kernel
theorem head_14 : sumSP_rem.go headGradeSP 2240 160 (4984133785861523328,4423499246863138176) = (6455174742059897280,5720753922747245760) := by decide +kernel
theorem head_15 : sumSP_rem.go headGradeSP 2400 160 (6455174742059897280,5720753922747245760) = (8210298841496773632,7265221836830290944) := by decide +kernel
theorem head_16 : sumSP_rem.go headGradeSP 2560 160 (8210298841496773632,7265221836830290944) = (10277232783012216384,9079986546336721728) := by decide +kernel
theorem head_17 : sumSP_rem.go headGradeSP 2720 160 (10277232783012216384,9079986546336721728) = (12683292795128209536,11187504775001066112) := by decide +kernel
theorem head_18 : sumSP_rem.go headGradeSP 2880 160 (12683292795128209536,11187504775001066112) = (15455117878314257088,13609349721663132096) := by decide +kernel
theorem head_19 : sumSP_rem.go headGradeSP 3040 160 (15455117878314257088,13609349721663132096) = (18618403047252983040,16365954368863207680) := by decide +kernel
theorem head_20 : sumSP_rem.go headGradeSP 3200 160 (18618403047252983040,16365954368863207680) = (22197632573105731392,19476354791437260864) := by decide +kernel
theorem head_21 : sumSP_rem.go headGradeSP 3360 160 (22197632573105731392,19476354791437260864) = (26215813225778166144,22957933465112139648) := by decide +kernel
theorem head_22 : sumSP_rem.go headGradeSP 3520 160 (26215813225778166144,22957933465112139648) = (30694207516185871296,26826162575100772032) := by decide +kernel
theorem head_23 : sumSP_rem.go headGradeSP 3680 160 (30694207516185871296,26826162575100772032) = (35652066938519950848,31094347324697366016) := by decide +kernel

theorem head_24 : sumSP_rem.go headGradeSP 3840 160 (35652066938519950848,31094347324697366016) = (41106365212512628800,35773369243872609600) := by decide +kernel
theorem head_25 : sumSP_rem.go headGradeSP 4000 160 (41106365212512628800,35773369243872609600) = (47071531525702849152,40871429497868870784) := by decide +kernel
theorem head_26 : sumSP_rem.go headGradeSP 4160 160 (47071531525702849152,40871429497868870784) = (53559183775701875904,46393792195795397568) := by decide +kernel
theorem head_27 : sumSP_rem.go headGradeSP 4320 160 (53559183775701875904,46393792195795397568) = (60578993283242057688,52343672131903513056) := by decide +kernel
theorem head_28 : sumSP_rem.go headGradeSP 4480 160 (60578993283242057688,52343672131903513056) = (68142460543564305576,58726160374732794624) := by decide +kernel
theorem head_29 : sumSP_rem.go headGradeSP 4640 160 (68142460543564305576,58726160374732794624) = (75868196798811950712,65153648414350244520) := by decide +kernel
theorem head_30 : sumSP_rem.go headGradeSP 4800 160 (75868196798811950712,65153648414350244520) = (83379669542383382520,71243636243370829032) := by decide +kernel
theorem head_31 : sumSP_rem.go headGradeSP 4960 160 (83379669542383382520,71243636243370829032) = (90701719768442347872,77015800347948036384) := by decide +kernel
theorem head_32 : sumSP_rem.go headGradeSP 5120 160 (90701719768442347872,77015800347948036384) = (97855847794546479456,82487800463845566336) := by decide +kernel
theorem head_33 : sumSP_rem.go headGradeSP 5280 160 (97855847794546479456,82487800463845566336) = (104859624060005770176,87674691327220523424) := by decide +kernel
theorem head_34 : sumSP_rem.go headGradeSP 5440 160 (104859624060005770176,87674691327220523424) = (111728734122994803840,92590860758731365312) := by decide +kernel
theorem head_35 : sumSP_rem.go headGradeSP 5600 160 (111728734122994803840,92590860758731365312) = (118477130183209845696,97250075716670930496) := by decide +kernel
theorem head_36 : sumSP_rem.go headGradeSP 5760 160 (118477130183209845696,97250075716670930496) = (125117078778732817152,101665493302139302080) := by decide +kernel
theorem head_37 : sumSP_rem.go headGradeSP 5920 160 (125117078778732817152,101665493302139302080) = (131659179117512006208,105849639883314656064) := by decide +kernel
theorem head_38 : sumSP_rem.go headGradeSP 6080 160 (131659179117512006208,105849639883314656064) = (138112502751539220864,109814517058030208448) := by decide +kernel
theorem head_39 : sumSP_rem.go headGradeSP 6240 160 (138112502751539220864,109814517058030208448) = (144484655233118589120,113571628077889415232) := by decide +kernel
theorem head_40 : sumSP_rem.go headGradeSP 6400 160 (144484655233118589120,113571628077889415232) = (150781837771135358976,117132004272381172416) := by decide +kernel
theorem head_41 : sumSP_rem.go headGradeSP 6560 160 (150781837771135358976,117132004272381172416) = (157008908887324698432,120506231472995016000) := by decide +kernel
theorem head_42 : sumSP_rem.go headGradeSP 6720 160 (157008908887324698432,120506231472995016000) = (163169446072540495488,123704476437336321984) := by decide +kernel
theorem head_43 : sumSP_rem.go headGradeSP 6880 160 (163169446072540495488,123704476437336321984) = (169265810183966533704,126736513268000674176) := by decide +kernel
theorem head_44 : sumSP_rem.go headGradeSP 7040 160 (169265810183966533704,126736513268000674176) = (175299414782540605128,129611748588928680576) := by decide +kernel
theorem head_45 : sumSP_rem.go headGradeSP 7200 160 (175299414782540605128,129611748588928680576) = (181271399763436750152,132339237903191573376) := by decide +kernel
theorem head_46 : sumSP_rem.go headGradeSP 7360 160 (181271399763436750152,132339237903191573376) = (187182849319541752776,134927693132207592576) := by decide +kernel
theorem head_47 : sumSP_rem.go headGradeSP 7520 160 (187182849319541752776,134927693132207592576) = (193034796042006717000,137385488912438818176) := by decide +kernel

theorem head_48 : sumSP_rem.go headGradeSP 7680 160 (193034796042006717000,137385488912438818176) = (198828222178538266824,139720668886847170176) := by decide +kernel
theorem head_49 : sumSP_rem.go headGradeSP 7840 160 (198828222178538266824,139720668886847170176) = (204564060891689746248,141940951996350408576) := by decide +kernel
theorem head_50 : sumSP_rem.go headGradeSP 8000 160 (204564060891689746248,141940951996350408576) = (210243197517152419272,144053738771278133376) := by decide +kernel
theorem head_51 : sumSP_rem.go headGradeSP 8160 160 (210243197517152419272,144053738771278133376) = (215866470822046669896,146066117622827784576) := by decide +kernel
theorem head_52 : sumSP_rem.go headGradeSP 8320 160 (215866470822046669896,146066117622827784576) = (221434674263213202120,147984871134520642176) := by decide +kernel
theorem head_53 : sumSP_rem.go headGradeSP 8480 160 (221434674263213202120,147984871134520642176) = (226948557245504239944,149816482353657826176) := by decide +kernel
theorem head_54 : sumSP_rem.go headGradeSP 8640 160 (226948557245504239944,149816482353657826176) = (232408826380074727368,151567141082776296576) := by decide +kernel
theorem head_55 : sumSP_rem.go headGradeSP 8800 160 (232408826380074727368,151567141082776296576) = (237816146742673528392,153242750171104853376) := by decide +kernel
theorem head_56 : sumSP_rem.go headGradeSP 8960 160 (237816146742673528392,153242750171104853376) = (243171143131934627016,154848931806020136576) := by decide +kernel
theorem head_57 : sumSP_rem.go headGradeSP 9120 160 (243171143131934627016,154848931806020136576) = (248474401327668327240,156391033804502626176) := by decide +kernel
theorem head_58 : sumSP_rem.go headGradeSP 9280 160 (248474401327668327240,156391033804502626176) = (253726469349152453064,157874135904592642176) := by decide +kernel
theorem head_59 : sumSP_rem.go headGradeSP 9440 160 (253726469349152453064,157874135904592642176) = (258927858713423548488,159303056056846344576) := by decide +kernel
theorem head_60 : sumSP_rem.go headGradeSP 9600 160 (258927858713423548488,159303056056846344576) = (264079045693568077512,160682356715791733376) := by decide +kernel
theorem head_61 : sumSP_rem.go headGradeSP 9760 160 (264079045693568077512,160682356715791733376) = (269180472577013624136,162016351131384648576) := by decide +kernel
theorem head_62 : sumSP_rem.go headGradeSP 9920 160 (269180472577013624136,162016351131384648576) = (274232548923820092360,163309109640464770176) := by decide +kernel
theorem head_63 : sumSP_rem.go headGradeSP 10080 160 (274232548923820092360,163309109640464770176) = (279235652831636059224,164564465961544194696) := by decide +kernel
theorem head_64 : sumSP_rem.go headGradeSP 10240 160 (279235652831636059224,164564465961544194696) = (284190132379135951416,165786023578836423480) := by decide +kernel
theorem head_65 : sumSP_rem.go headGradeSP 10400 160 (284190132379135951416,165786023578836423480) = (289096307530817006280,166977162356965243200) := by decide +kernel
theorem head_66 : sumSP_rem.go headGradeSP 10560 160 (289096307530817006280,166977162356965243200) = (293954472226830861144,168141045248190920520) := by decide +kernel
theorem head_67 : sumSP_rem.go headGradeSP 10720 160 (293954472226830861144,168141045248190920520) = (298764896480135553336,169280625003296602104) := by decide +kernel
theorem head_68 : sumSP_rem.go headGradeSP 10880 160 (298764896480135553336,169280625003296602104) = (303527828473647520200,170398650882474714624) := by decide +kernel
theorem head_69 : sumSP_rem.go headGradeSP 11040 160 (303527828473647520200,170398650882474714624) = (308243496657393599064,171497675366213364744) := by decide +kernel
theorem head_70 : sumSP_rem.go headGradeSP 11200 160 (308243496657393599064,171497675366213364744) = (312912111845663027256,172580060866182739128) := by decide +kernel
theorem head_71 : sumSP_rem.go headGradeSP 11360 160 (312912111845663027256,172580060866182739128) = (317533869314159442120,173647986436121504448) := by decide +kernel

theorem head_72 : sumSP_rem.go headGradeSP 11520 160 (317533869314159442120,173647986436121504448) = (322108949894513109624,174703453818327768312) := by decide +kernel
theorem head_73 : sumSP_rem.go headGradeSP 11680 160 (322108949894513109624,174703453818327768312) = (326637522391735092048,175748294052801808032) := by decide +kernel
theorem head_74 : sumSP_rem.go headGradeSP 11840 160 (326637522391735092048,175748294052801808032) = (331119746360026894320,176784174860795914032) := by decide +kernel
theorem head_75 : sumSP_rem.go headGradeSP 12000 160 (331119746360026894320,176784174860795914032) = (335555773339094143200,177812606961775123848) := by decide +kernel
theorem head_76 : sumSP_rem.go headGradeSP 12160 160 (335555773339094143200,177812606961775123848) = (339945748886878165608,178834950812032555896) := by decide +kernel
theorem head_77 : sumSP_rem.go headGradeSP 12320 160 (339945748886878165608,178834950812032555896) = (344289814557737940840,179852423226568132296) := by decide +kernel
theorem head_78 : sumSP_rem.go headGradeSP 12480 160 (344289814557737940840,179852423226568132296) = (348588109903094247024,180866104044633086928) := by decide +kernel
theorem head_79 : sumSP_rem.go headGradeSP 12640 160 (348588109903094247024,180866104044633086928) = (352840774480693618368,181876942815899430120) := by decide +kernel
theorem head_80 : sumSP_rem.go headGradeSP 12800 160 (352840774480693618368,181876942815899430120) = (357047949782616598896,182885765379858528696) := by decide +kernel
theorem head_81 : sumSP_rem.go headGradeSP 12960 160 (357047949782616598896,182885765379858528696) = (361209781408795095096,183893280760811754888) := by decide +kernel
theorem head_82 : sumSP_rem.go headGradeSP 13120 160 (361209781408795095096,183893280760811754888) = (365326420945816414680,184900087660069378200) := by decide +kernel
theorem head_83 : sumSP_rem.go headGradeSP 13280 160 (365326420945816414680,184900087660069378200) = (369398027959469250528,185906681130544803240) := by decide +kernel
theorem head_84 : sumSP_rem.go headGradeSP 13440 160 (369398027959469250528,185906681130544803240) = (373424772036469125696,186913459293752069112) := by decide +kernel
theorem head_85 : sumSP_rem.go headGradeSP 13600 160 (373424772036469125696,186913459293752069112) = (377406834564631794816,187920729811326532584) := by decide +kernel
theorem head_86 : sumSP_rem.go headGradeSP 13760 160 (377406834564631794816,187920729811326532584) = (381344411284392674520,188928717056972154336) := by decide +kernel

theorem tail_0 : sumSP_rem.go tailGradeSP 28800 24 (0,0) = (364973976607406040,345458963680153056) := by decide +kernel
theorem tail_1 : sumSP_rem.go tailGradeSP 28824 24 (364973976607406040,345458963680153056) = (729269217292802880,690477091117765728) := by decide +kernel
theorem tail_2 : sumSP_rem.go tailGradeSP 28848 24 (729269217292802880,690477091117765728) = (1092899624422855536,1035067165143610200) := by decide +kernel
theorem tail_3 : sumSP_rem.go tailGradeSP 28872 24 (1092899624422855536,1035067165143610200) = (1455867562652268744,1379230429988023896) := by decide +kernel
theorem tail_4 : sumSP_rem.go tailGradeSP 28896 24 (1455867562652268744,1379230429988023896) = (1818185603170733352,1722978334778489904) := by decide +kernel
theorem tail_5 : sumSP_rem.go tailGradeSP 28920 24 (1818185603170733352,1722978334778489904) = (2179857296980282584,2066313307181449056) := by decide +kernel
theorem tail_6 : sumSP_rem.go tailGradeSP 28944 24 (2179857296980282584,2066313307181449056) = (2540893910984335128,2409245488911521568) := by decide +kernel
theorem tail_7 : sumSP_rem.go tailGradeSP 28968 24 (2540893910984335128,2409245488911521568) = (2901300160479648792,2751778468480178232) := by decide +kernel
theorem tail_8 : sumSP_rem.go tailGradeSP 28992 24 (2901300160479648792,2751778468480178232) = (3261086038362625992,3093921109872171864) := by decide +kernel
theorem tail_9 : sumSP_rem.go tailGradeSP 29016 24 (3261086038362625992,3093921109872171864) = (3620257407513020808,3435678145060231416) := by decide +kernel
theorem tail_10 : sumSP_rem.go tailGradeSP 29040 24 (3620257407513020808,3435678145060231416) = (3978823014703976424,3777057187582940136) := by decide +kernel
theorem tail_11 : sumSP_rem.go tailGradeSP 29064 24 (3978823014703976424,3777057187582940136) = (4336789848281993640,4118064090225214968) := by decide +kernel
theorem tail_12 : sumSP_rem.go tailGradeSP 29088 24 (4336789848281993640,4118064090225214968) = (4694165438288969088,4458705244875374928) := by decide +kernel
theorem tail_13 : sumSP_rem.go tailGradeSP 29112 24 (4694165438288969088,4458705244875374928) = (5050957881726024960,4798987607640207720) := by decide +kernel
theorem tail_14 : sumSP_rem.go tailGradeSP 29136 24 (5050957881726024960,4798987607640207720) = (5407173520904466000,5138916377158589976) := by decide +kernel
theorem tail_15 : sumSP_rem.go tailGradeSP 29160 24 (5407173520904466000,5138916377158589976) = (5762821539174860424,5478499590027082896) := by decide +kernel
theorem tail_16 : sumSP_rem.go tailGradeSP 29184 24 (5762821539174860424,5478499590027082896) = (6117907119734646552,5817741279655882224) := by decide +kernel
theorem tail_17 : sumSP_rem.go tailGradeSP 29208 24 (6117907119734646552,5817741279655882224) = (6472440515257244976,6156650545420138848) := by decide +kernel
theorem tail_18 : sumSP_rem.go tailGradeSP 29232 24 (6472440515257244976,6156650545420138848) = (6826425780074728080,6495230285150271456) := by decide +kernel
theorem tail_19 : sumSP_rem.go tailGradeSP 29256 24 (6826425780074728080,6495230285150271456) = (7179874213563987576,6833490637859865984) := by decide +kernel
theorem tail_20 : sumSP_rem.go tailGradeSP 29280 24 (7179874213563987576,6833490637859865984) = (7532788769137715424,7171433393149734024) := by decide +kernel
theorem tail_21 : sumSP_rem.go tailGradeSP 29304 24 (7532788769137715424,7171433393149734024) = (7885181775514880304,7509069711618639984) := by decide +kernel
theorem tail_22 : sumSP_rem.go tailGradeSP 29328 24 (7885181775514880304,7509069711618639984) = (8237055116795574264,7846400305640526864) := by decide +kernel
theorem tail_23 : sumSP_rem.go tailGradeSP 29352 24 (8237055116795574264,7846400305640526864) = (8588422127925264120,8183437333757211960) := by decide +kernel

theorem tail_24 : sumSP_rem.go tailGradeSP 29376 24 (8588422127925264120,8183437333757211960) = (8939283703401771264,8520180579464249856) := by decide +kernel
theorem tail_25 : sumSP_rem.go tailGradeSP 29400 24 (8939283703401771264,8520180579464249856) = (9289653584105910696,8856642530278767696) := by decide +kernel
theorem tail_26 : sumSP_rem.go tailGradeSP 29424 24 (9289653584105910696,8856642530278767696) = (9639533203798110480,9192823430429816784) := by decide +kernel
theorem tail_27 : sumSP_rem.go tailGradeSP 29448 24 (9639533203798110480,9192823430429816784) = (9988935195532434312,9528734718105710760) := by decide +kernel
theorem tail_28 : sumSP_rem.go tailGradeSP 29472 24 (9988935195532434312,9528734718105710760) = (10337862107807063304,9864377742454511472) := by decide +kernel
theorem tail_29 : sumSP_rem.go tailGradeSP 29496 24 (10337862107807063304,9864377742454511472) = (10686325448661367416,10199762806556450544) := by decide +kernel
theorem tail_30 : sumSP_rem.go tailGradeSP 29520 24 (10686325448661367416,10199762806556450544) = (11034328863976791792,10534892346399252168) := by decide +kernel
theorem tail_31 : sumSP_rem.go tailGradeSP 29544 24 (11034328863976791792,10534892346399252168) = (11381882764353914232,10869775556911813584) := by decide +kernel
theorem tail_32 : sumSP_rem.go tailGradeSP 29568 24 (11381882764353914232,10869775556911813584) = (11728991869760112000,11204415937105449816) := by decide +kernel
theorem tail_33 : sumSP_rem.go tailGradeSP 29592 24 (11728991869760112000,11204415937105449816) = (12075665524760359440,11538821604546822144) := by decide +kernel
theorem tail_34 : sumSP_rem.go tailGradeSP 29616 24 (12075665524760359440,11538821604546822144) = (12421909505556851112,11872997102687436192) := by decide +kernel
theorem tail_35 : sumSP_rem.go tailGradeSP 29640 24 (12421909505556851112,11872997102687436192) = (12767732119832352744,12206949500266204728) := by decide +kernel
theorem tail_36 : sumSP_rem.go tailGradeSP 29664 24 (12767732119832352744,12206949500266204728) = (13113140176075082256,12540684360714466944) := by decide +kernel
theorem tail_37 : sumSP_rem.go tailGradeSP 29688 24 (13113140176075082256,12540684360714466944) = (13458140976100729872,12874207734344553096) := by decide +kernel
theorem tail_38 : sumSP_rem.go tailGradeSP 29712 24 (13458140976100729872,12874207734344553096) = (13802742342221725008,13207526185365862728) := by decide +kernel
theorem tail_39 : sumSP_rem.go tailGradeSP 29736 24 (13802742342221725008,13207526185365862728) = (14146950601270394040,13540644775929204120) := by decide +kernel
theorem tail_40 : sumSP_rem.go tailGradeSP 29760 24 (14146950601270394040,13540644775929204120) = (14490774564657841776,13873571045792364240) := by decide +kernel
theorem tail_41 : sumSP_rem.go tailGradeSP 29784 24 (14490774564657841776,13873571045792364240) = (14834219614943083488,14206309099040828400) := by decide +kernel
theorem tail_42 : sumSP_rem.go tailGradeSP 29808 24 (14834219614943083488,14206309099040828400) = (15177295533449319144,14538867431046303648) := by decide +kernel
theorem tail_43 : sumSP_rem.go tailGradeSP 29832 24 (15177295533449319144,14538867431046303648) = (15520006791236210352,14871249219984524784) := by decide +kernel
theorem tail_44 : sumSP_rem.go tailGradeSP 29856 24 (15520006791236210352,14871249219984524784) = (15862364113911493896,15203463890717099832) := by decide +kernel
theorem tail_45 : sumSP_rem.go tailGradeSP 29880 24 (15862364113911493896,15203463890717099832) = (16204371091516319616,15535513725377104824) := by decide +kernel
theorem tail_46 : sumSP_rem.go tailGradeSP 29904 24 (16204371091516319616,15535513725377104824) = (16546039373917541328,15867409057534566312) := by decide +kernel
theorem tail_47 : sumSP_rem.go tailGradeSP 29928 24 (16546039373917541328,15867409057534566312) = (16887371704969034856,16199151307493030208) := by decide +kernel

theorem tail_48 : sumSP_rem.go tailGradeSP 29952 24 (16887371704969034856,16199151307493030208) = (17228380632141910368,16530751690387546008) := by decide +kernel
theorem tail_49 : sumSP_rem.go tailGradeSP 29976 24 (17228380632141910368,16530751690387546008) = (17569068194069944200,16862210985680810016) := by decide +kernel
theorem tail_50 : sumSP_rem.go tailGradeSP 30000 24 (17569068194069944200,16862210985680810016) = (17909447258364685440,17193540631815366456) := by decide +kernel
theorem tail_51 : sumSP_rem.go tailGradeSP 30024 24 (17909447258364685440,17193540631815366456) = (18249520330870802976,17524741777754971368) := by decide +kernel
theorem tail_52 : sumSP_rem.go tailGradeSP 30048 24 (18249520330870802976,17524741777754971368) = (18589299437998656312,17855825083578635160) := by decide +kernel
theorem tail_53 : sumSP_rem.go tailGradeSP 30072 24 (18589299437998656312,17855825083578635160) = (18928788103577818200,18186792698664250152) := by decide +kernel
theorem tail_54 : sumSP_rem.go tailGradeSP 30096 24 (18928788103577818200,18186792698664250152) = (19267997443306476240,18517654354554058104) := by decide +kernel
theorem tail_55 : sumSP_rem.go tailGradeSP 30120 24 (19267997443306476240,18517654354554058104) = (19606931979117138264,18848413180384310568) := by decide +kernel
theorem tail_56 : sumSP_rem.go tailGradeSP 30144 24 (19606931979117138264,18848413180384310568) = (19945601946395452080,19179078008941190976) := by decide +kernel
theorem tail_57 : sumSP_rem.go tailGradeSP 30168 24 (19945601946395452080,19179078008941190976) = (20284012838207241984,19509652921679137176) := by decide +kernel
theorem tail_58 : sumSP_rem.go tailGradeSP 30192 24 (20284012838207241984,19509652921679137176) = (20622174044601591336,19840145886991439808) := by decide +kernel
theorem tail_59 : sumSP_rem.go tailGradeSP 30216 24 (20622174044601591336,19840145886991439808) = (20960092008888746280,20170561916979066384) := by decide +kernel
theorem tail_60 : sumSP_rem.go tailGradeSP 30240 24 (20960092008888746280,20170561916979066384) = (21297775308431453088,20500908147673996776) := by decide +kernel
theorem tail_61 : sumSP_rem.go tailGradeSP 30264 24 (21297775308431453088,20500908147673996776) = (21635231308575482760,20831190493152980904) := by decide +kernel
theorem tail_62 : sumSP_rem.go tailGradeSP 30288 24 (21635231308575482760,20831190493152980904) = (21972467808995688264,21161415291472415016) := by decide +kernel
theorem tail_63 : sumSP_rem.go tailGradeSP 30312 24 (21972467808995688264,21161415291472415016) = (22309493075063473776,21491589335882974272) := by decide +kernel
theorem tail_64 : sumSP_rem.go tailGradeSP 30336 24 (22309493075063473776,21491589335882974272) = (22646314163848425912,21821718200929739160) := by decide +kernel
theorem tail_65 : sumSP_rem.go tailGradeSP 30360 24 (22646314163848425912,21821718200929739160) = (22982940211174126488,22151809529010958128) := by decide +kernel
theorem tail_66 : sumSP_rem.go tailGradeSP 30384 24 (22982940211174126488,22151809529010958128) = (23319377566579802280,22481868165622669224) := by decide +kernel
theorem tail_67 : sumSP_rem.go tailGradeSP 30408 24 (23319377566579802280,22481868165622669224) = (23655636213096252744,22811902578264315336) := by decide +kernel
theorem tail_68 : sumSP_rem.go tailGradeSP 30432 24 (23655636213096252744,22811902578264315336) = (23991721830436281216,23141916920468765472) := by decide +kernel
theorem tail_69 : sumSP_rem.go tailGradeSP 30456 24 (23991721830436281216,23141916920468765472) = (24327645217774610712,23471920453329670032) := by decide +kernel
theorem tail_70 : sumSP_rem.go tailGradeSP 30480 24 (24327645217774610712,23471920453329670032) = (24663411420195879024,23801916673002427344) := by decide +kernel
theorem tail_71 : sumSP_rem.go tailGradeSP 30504 24 (24663411420195879024,23801916673002427344) = (24999032028424633152,24131915608769673816) := by decide +kernel

theorem tail_72 : sumSP_rem.go tailGradeSP 30528 24 (24999032028424633152,24131915608769673816) = (25334511493438606560,24461920139312841168) := by decide +kernel
theorem tail_73 : sumSP_rem.go tailGradeSP 30552 24 (25334511493438606560,24461920139312841168) = (25669862164833757440,24791941028990899608) := by decide +kernel
theorem tail_74 : sumSP_rem.go tailGradeSP 30576 24 (25669862164833757440,24791941028990899608) = (26005088144546400720,25121980864735835616) := by decide +kernel
theorem tail_75 : sumSP_rem.go tailGradeSP 30600 24 (26005088144546400720,25121980864735835616) = (26340201958015680720,25452050480436071448) := by decide +kernel
theorem tail_76 : sumSP_rem.go tailGradeSP 30624 24 (26340201958015680720,25452050480436071448) = (26675208054858463704,25782152704556233416) := by decide +kernel
theorem tail_77 : sumSP_rem.go tailGradeSP 30648 24 (26675208054858463704,25782152704556233416) = (27010118445776594256,26112297913032701832) := by decide +kernel
theorem tail_78 : sumSP_rem.go tailGradeSP 30672 24 (27010118445776594256,26112297913032701832) = (27344938480200135264,26442489808820506944) := by decide +kernel
theorem tail_79 : sumSP_rem.go tailGradeSP 30696 24 (27344938480200135264,26442489808820506944) = (27679679494927303128,26772738068401268232) := by decide +kernel
theorem tail_80 : sumSP_rem.go tailGradeSP 30720 24 (27679679494927303128,26772738068401268232) = (28014347714817074352,27103047244004034528) := by decide +kernel
theorem tail_81 : sumSP_rem.go tailGradeSP 30744 24 (28014347714817074352,27103047244004034528) = (28348953838049489640,27433426347322427280) := by decide +kernel
theorem tail_82 : sumSP_rem.go tailGradeSP 30768 24 (28348953838049489640,27433426347322427280) = (28683504931766533920,27763880746300584696) := by decide +kernel
theorem tail_83 : sumSP_rem.go tailGradeSP 30792 24 (28683504931766533920,27763880746300584696) = (29018011096451246904,28094418828153775512) := by decide +kernel
theorem tail_84 : sumSP_rem.go tailGradeSP 30816 24 (29018011096451246904,28094418828153775512) = (29352480215627113080,28425046749797134824) := by decide +kernel
theorem tail_85 : sumSP_rem.go tailGradeSP 30840 24 (29352480215627113080,28425046749797134824) = (29686921830377984496,28755772311647008728) := by decide +kernel
theorem tail_86 : sumSP_rem.go tailGradeSP 30864 24 (29686921830377984496,28755772311647008728) = (30021344605635845256,29086602424213736880) := by decide +kernel
theorem tail_87 : sumSP_rem.go tailGradeSP 30888 24 (30021344605635845256,29086602424213736880) = (30355757564350863168,29417544341768780016) := by decide +kernel
theorem tail_88 : sumSP_rem.go tailGradeSP 30912 24 (30355757564350863168,29417544341768780016) = (30690170125330716072,29748605700031561776) := by decide +kernel
theorem tail_89 : sumSP_rem.go tailGradeSP 30936 24 (30690170125330716072,29748605700031561776) = (31024590834912846936,30079793248031549880) := by decide +kernel
theorem tail_90 : sumSP_rem.go tailGradeSP 30960 24 (31024590834912846936,30079793248031549880) = (31359029828850399216,30411115309374565392) := by decide +kernel
theorem tail_91 : sumSP_rem.go tailGradeSP 30984 24 (31359029828850399216,30411115309374565392) = (31693495218382194936,30742578168740349264) := by decide +kernel
theorem tail_92 : sumSP_rem.go tailGradeSP 31008 24 (31693495218382194936,30742578168740349264) = (32027997826350942504,31074190806836993808) := by decide +kernel
theorem tail_93 : sumSP_rem.go tailGradeSP 31032 24 (32027997826350942504,31074190806836993808) = (32362545372611975376,31405959086935403784) := by decide +kernel
theorem tail_94 : sumSP_rem.go tailGradeSP 31056 24 (32362545372611975376,31405959086935403784) = (32697149326438482096,31737892605583042200) := by decide +kernel
theorem tail_95 : sumSP_rem.go tailGradeSP 31080 24 (32697149326438482096,31737892605583042200) = (33031817056579760136,32069996844068551968) := by decide +kernel

theorem tail_96 : sumSP_rem.go tailGradeSP 31104 24 (33031817056579760136,32069996844068551968) = (33366560645854637160,32402281980778155816) := by decide +kernel
theorem tail_97 : sumSP_rem.go tailGradeSP 31128 24 (33366560645854637160,32402281980778155816) = (33701387158787176680,32734753161041387880) := by decide +kernel
theorem tail_98 : sumSP_rem.go tailGradeSP 31152 24 (33701387158787176680,32734753161041387880) = (34036309248788653488,33067421101519195968) := by decide +kernel
theorem tail_99 : sumSP_rem.go tailGradeSP 31176 24 (34036309248788653488,33067421101519195968) = (34371334078980625872,33400291080424372896) := by decide +kernel
theorem tail_100 : sumSP_rem.go tailGradeSP 31200 24 (34371334078980625872,33400291080424372896) = (34706474248918463448,33733373658441874896) := by decide +kernel
theorem tail_101 : sumSP_rem.go tailGradeSP 31224 24 (34706474248918463448,33733373658441874896) = (35041737074622198912,34066674166001822952) := by decide +kernel
theorem tail_102 : sumSP_rem.go tailGradeSP 31248 24 (35041737074622198912,34066674166001822952) = (35377135044255001896,34400203087201062960) := by decide +kernel
theorem tail_103 : sumSP_rem.go tailGradeSP 31272 24 (35377135044255001896,34400203087201062960) = (35712676210255885128,34733966454446468112) := by decide +kernel
theorem tail_104 : sumSP_rem.go tailGradeSP 31296 24 (35712676210255885128,34733966454446468112) = (36048372648926678808,35067974305213016880) := by decide +kernel
theorem tail_105 : sumSP_rem.go tailGradeSP 31320 24 (36048372648926678808,35067974305213016880) = (36384233116516716816,35402233340135690592) := by decide +kernel
theorem tail_106 : sumSP_rem.go tailGradeSP 31344 24 (36384233116516716816,35402233340135690592) = (36720269317952625336,35736753189695034408) := by decide +kernel
theorem tail_107 : sumSP_rem.go tailGradeSP 31368 24 (36720269317952625336,35736753189695034408) = (37056490669720640544,36071541178594326528) := by decide +kernel
theorem tail_108 : sumSP_rem.go tailGradeSP 31392 24 (37056490669720640544,36071541178594326528) = (37392908552863744104,36406606576960745616) := by decide +kernel
theorem tail_109 : sumSP_rem.go tailGradeSP 31416 24 (37392908552863744104,36406606576960745616) = (37729533009468889776,36741957297777688008) := by decide +kernel
theorem tail_110 : sumSP_rem.go tailGradeSP 31440 24 (37729533009468889776,36741957297777688008) = (38066375141044340256,37077602294309526504) := by decide +kernel
theorem tail_111 : sumSP_rem.go tailGradeSP 31464 24 (38066375141044340256,37077602294309526504) = (38403445569289436952,37413550021256812368) := by decide +kernel
theorem tail_112 : sumSP_rem.go tailGradeSP 31488 24 (38403445569289436952,37413550021256812368) = (38740755164246808432,37749809162239738008) := by decide +kernel
theorem tail_113 : sumSP_rem.go tailGradeSP 31512 24 (38740755164246808432,37749809162239738008) = (39078315090450402000,38086388675733975216) := by decide +kernel
theorem tail_114 : sumSP_rem.go tailGradeSP 31536 24 (39078315090450402000,38086388675733975216) = (39416136034928693880,38423297023308999048) := by decide +kernel
theorem tail_115 : sumSP_rem.go tailGradeSP 31560 24 (39416136034928693880,38423297023308999048) = (39754229656521716112,38760543618124456320) := by decide +kernel
theorem tail_116 : sumSP_rem.go tailGradeSP 31584 24 (39754229656521716112,38760543618124456320) = (40092606507886435344,39098136747491311656) := by decide +kernel
theorem tail_117 : sumSP_rem.go tailGradeSP 31608 24 (40092606507886435344,39098136747491311656) = (40431278703135518256,39436086239042975736) := by decide +kernel
theorem tail_118 : sumSP_rem.go tailGradeSP 31632 24 (40431278703135518256,39436086239042975736) = (40770256713355331520,39774400257775149576) := by decide +kernel
theorem tail_119 : sumSP_rem.go tailGradeSP 31656 24 (40770256713355331520,39774400257775149576) = (41109553056737184024,40113088994050649664) := by decide +kernel

theorem tail_120 : sumSP_rem.go tailGradeSP 31680 24 (41109553056737184024,40113088994050649664) = (41449178172001970112,40452160538904618936) := by decide +kernel
theorem tail_121 : sumSP_rem.go tailGradeSP 31704 24 (41449178172001970112,40452160538904618936) = (41789144940016451208,40791625402836570744) := by decide +kernel
theorem tail_122 : sumSP_rem.go tailGradeSP 31728 24 (41789144940016451208,40791625402836570744) = (42129463824540363864,41131491659468107464) := by decide +kernel
theorem tail_123 : sumSP_rem.go tailGradeSP 31752 24 (42129463824540363864,41131491659468107464) = (42470148015131178192,41471770084912838352) := by decide +kernel
theorem tail_124 : sumSP_rem.go tailGradeSP 31776 24 (42470148015131178192,41471770084912838352) = (42811208630888762256,41812469397974551344) := by decide +kernel
theorem tail_125 : sumSP_rem.go tailGradeSP 31800 24 (42811208630888762256,41812469397974551344) = (43152658466114865624,42153599898559542096) := by decide +kernel
theorem tail_126 : sumSP_rem.go tailGradeSP 31824 24 (43152658466114865624,42153599898559542096) = (43494508498222359744,42495170086015716744) := by decide +kernel
theorem tail_127 : sumSP_rem.go tailGradeSP 31848 24 (43494508498222359744,42495170086015716744) = (43836771913232276568,42837190644064968240) := by decide +kernel
theorem tail_128 : sumSP_rem.go tailGradeSP 31872 24 (43836771913232276568,42837190644064968240) = (44179460201019222192,43179670539319637688) := by decide +kernel
theorem tail_129 : sumSP_rem.go tailGradeSP 31896 24 (44179460201019222192,43179670539319637688) = (44522586436830618504,43522620299247242304) := by decide +kernel
theorem tail_130 : sumSP_rem.go tailGradeSP 31920 24 (44522586436830618504,43522620299247242304) = (44866162581942164280,43866049315446946872) := by decide +kernel
theorem tail_131 : sumSP_rem.go tailGradeSP 31944 24 (44866162581942164280,43866049315446946872) = (45210201650323806696,44209968007769559048) := by decide +kernel
theorem tail_132 : sumSP_rem.go tailGradeSP 31968 24 (45210201650323806696,44209968007769559048) = (45554716019894632032,44554386137533190064) := by decide +kernel
theorem tail_133 : sumSP_rem.go tailGradeSP 31992 24 (45554716019894632032,44554386137533190064) = (45899718701528696928,44899314074304309960) := by decide +kernel
theorem tail_134 : sumSP_rem.go tailGradeSP 32016 24 (45899718701528696928,44899314074304309960) = (46245222446190007368,45244761904291002912) := by decide +kernel
theorem tail_135 : sumSP_rem.go tailGradeSP 32040 24 (46245222446190007368,45244761904291002912) = (46591240315954747920,45590740000215316968) := by decide +kernel
theorem tail_136 : sumSP_rem.go tailGradeSP 32064 24 (46591240315954747920,45590740000215316968) = (46937785377071411664,45937258714917991272) := by decide +kernel
theorem tail_137 : sumSP_rem.go tailGradeSP 32088 24 (46937785377071411664,45937258714917991272) = (47284870801721953560,46284328482331085472) := by decide +kernel
theorem tail_138 : sumSP_rem.go tailGradeSP 32112 24 (47284870801721953560,46284328482331085472) = (47632509925188988944,46631959874433336960) := by decide +kernel
theorem tail_139 : sumSP_rem.go tailGradeSP 32136 24 (47632509925188988944,46631959874433336960) = (47980716089128891704,46980163444877738808) := by decide +kernel
theorem tail_140 : sumSP_rem.go tailGradeSP 32160 1 (47980716089128891704,46980163444877738808) = (47995237280924413296,46994684598959234496) := by decide +kernel

private theorem headFold_0 : sumSP_rem.go headGradeSP 0 320 (0,0) = (2514905980927104,2261228497507968) :=
  join headGradeSP 0 160 160 (0,0) (160299318860352,144060597221184) (2514905980927104,2261228497507968) head_0 head_1
private theorem headFold_1 : sumSP_rem.go headGradeSP 320 320 (2514905980927104,2261228497507968) = (38986064022935808,35008246701870336) :=
  join headGradeSP 320 160 160 (2514905980927104,2261228497507968) (12527541167384256,11258132280188352) (38986064022935808,35008246701870336) head_2 head_3
private theorem headFold_2 : sumSP_rem.go headGradeSP 640 320 (38986064022935808,35008246701870336) = (191412352731338112,171556088946271104) :=
  join headGradeSP 640 160 160 (38986064022935808,35008246701870336) (93735713921405760,84095201291641920) (191412352731338112,171556088946271104) head_4 head_5
private theorem headFold_3 : sumSP_rem.go headGradeSP 960 320 (191412352731338112,171556088946271104) = (586442610626966016,524475203446774272) :=
  join headGradeSP 960 160 160 (191412352731338112,171556088946271104) (349175707081596864,312624774525405888) (586442610626966016,524475203446774272) head_6 head_7
private theorem headFold_4 : sumSP_rem.go headGradeSP 1280 320 (586442610626966016,524475203446774272) = (1386839388645371520,1237377327348723840) :=
  join headGradeSP 1280 160 160 (586442610626966016,524475203446774272) (924620246313749568,825964710281384256) (1386839388645371520,1237377327348723840) head_8 head_9
private theorem headFold_5 : sumSP_rem.go headGradeSP 1600 320 (1386839388645371520,1237377327348723840) = (2782942702636026624,2476701361773143808) :=
  join headGradeSP 1600 160 160 (1386839388645371520,1237377327348723840) (1997687645947975872,1780167093311961024) (2782942702636026624,2476701361773143808) head_10 head_11
private theorem headFold_6 : sumSP_rem.go headGradeSP 1920 320 (2782942702636026624,2476701361773143808) = (4984133785861523328,4423499246863138176) :=
  join headGradeSP 1920 160 160 (2782942702636026624,2476701361773143808) (3769305561477907776,3350004109868400192) (4984133785861523328,4423499246863138176) head_12 head_13
private theorem headFold_7 : sumSP_rem.go headGradeSP 2240 320 (4984133785861523328,4423499246863138176) = (8210298841496773632,7265221836830290944) :=
  join headGradeSP 2240 160 160 (4984133785861523328,4423499246863138176) (6455174742059897280,5720753922747245760) (8210298841496773632,7265221836830290944) head_14 head_15
private theorem headFold_8 : sumSP_rem.go headGradeSP 2560 320 (8210298841496773632,7265221836830290944) = (12683292795128209536,11187504775001066112) :=
  join headGradeSP 2560 160 160 (8210298841496773632,7265221836830290944) (10277232783012216384,9079986546336721728) (12683292795128209536,11187504775001066112) head_16 head_17
private theorem headFold_9 : sumSP_rem.go headGradeSP 2880 320 (12683292795128209536,11187504775001066112) = (18618403047252983040,16365954368863207680) :=
  join headGradeSP 2880 160 160 (12683292795128209536,11187504775001066112) (15455117878314257088,13609349721663132096) (18618403047252983040,16365954368863207680) head_18 head_19
private theorem headFold_10 : sumSP_rem.go headGradeSP 3200 320 (18618403047252983040,16365954368863207680) = (26215813225778166144,22957933465112139648) :=
  join headGradeSP 3200 160 160 (18618403047252983040,16365954368863207680) (22197632573105731392,19476354791437260864) (26215813225778166144,22957933465112139648) head_20 head_21
private theorem headFold_11 : sumSP_rem.go headGradeSP 3520 320 (26215813225778166144,22957933465112139648) = (35652066938519950848,31094347324697366016) :=
  join headGradeSP 3520 160 160 (26215813225778166144,22957933465112139648) (30694207516185871296,26826162575100772032) (35652066938519950848,31094347324697366016) head_22 head_23
private theorem headFold_12 : sumSP_rem.go headGradeSP 3840 320 (35652066938519950848,31094347324697366016) = (47071531525702849152,40871429497868870784) :=
  join headGradeSP 3840 160 160 (35652066938519950848,31094347324697366016) (41106365212512628800,35773369243872609600) (47071531525702849152,40871429497868870784) head_24 head_25
private theorem headFold_13 : sumSP_rem.go headGradeSP 4160 320 (47071531525702849152,40871429497868870784) = (60578993283242057688,52343672131903513056) :=
  join headGradeSP 4160 160 160 (47071531525702849152,40871429497868870784) (53559183775701875904,46393792195795397568) (60578993283242057688,52343672131903513056) head_26 head_27
private theorem headFold_14 : sumSP_rem.go headGradeSP 4480 320 (60578993283242057688,52343672131903513056) = (75868196798811950712,65153648414350244520) :=
  join headGradeSP 4480 160 160 (60578993283242057688,52343672131903513056) (68142460543564305576,58726160374732794624) (75868196798811950712,65153648414350244520) head_28 head_29
private theorem headFold_15 : sumSP_rem.go headGradeSP 4800 320 (75868196798811950712,65153648414350244520) = (90701719768442347872,77015800347948036384) :=
  join headGradeSP 4800 160 160 (75868196798811950712,65153648414350244520) (83379669542383382520,71243636243370829032) (90701719768442347872,77015800347948036384) head_30 head_31
private theorem headFold_16 : sumSP_rem.go headGradeSP 5120 320 (90701719768442347872,77015800347948036384) = (104859624060005770176,87674691327220523424) :=
  join headGradeSP 5120 160 160 (90701719768442347872,77015800347948036384) (97855847794546479456,82487800463845566336) (104859624060005770176,87674691327220523424) head_32 head_33
private theorem headFold_17 : sumSP_rem.go headGradeSP 5440 320 (104859624060005770176,87674691327220523424) = (118477130183209845696,97250075716670930496) :=
  join headGradeSP 5440 160 160 (104859624060005770176,87674691327220523424) (111728734122994803840,92590860758731365312) (118477130183209845696,97250075716670930496) head_34 head_35
private theorem headFold_18 : sumSP_rem.go headGradeSP 5760 320 (118477130183209845696,97250075716670930496) = (131659179117512006208,105849639883314656064) :=
  join headGradeSP 5760 160 160 (118477130183209845696,97250075716670930496) (125117078778732817152,101665493302139302080) (131659179117512006208,105849639883314656064) head_36 head_37
private theorem headFold_19 : sumSP_rem.go headGradeSP 6080 320 (131659179117512006208,105849639883314656064) = (144484655233118589120,113571628077889415232) :=
  join headGradeSP 6080 160 160 (131659179117512006208,105849639883314656064) (138112502751539220864,109814517058030208448) (144484655233118589120,113571628077889415232) head_38 head_39
private theorem headFold_20 : sumSP_rem.go headGradeSP 6400 320 (144484655233118589120,113571628077889415232) = (157008908887324698432,120506231472995016000) :=
  join headGradeSP 6400 160 160 (144484655233118589120,113571628077889415232) (150781837771135358976,117132004272381172416) (157008908887324698432,120506231472995016000) head_40 head_41
private theorem headFold_21 : sumSP_rem.go headGradeSP 6720 320 (157008908887324698432,120506231472995016000) = (169265810183966533704,126736513268000674176) :=
  join headGradeSP 6720 160 160 (157008908887324698432,120506231472995016000) (163169446072540495488,123704476437336321984) (169265810183966533704,126736513268000674176) head_42 head_43
private theorem headFold_22 : sumSP_rem.go headGradeSP 7040 320 (169265810183966533704,126736513268000674176) = (181271399763436750152,132339237903191573376) :=
  join headGradeSP 7040 160 160 (169265810183966533704,126736513268000674176) (175299414782540605128,129611748588928680576) (181271399763436750152,132339237903191573376) head_44 head_45
private theorem headFold_23 : sumSP_rem.go headGradeSP 7360 320 (181271399763436750152,132339237903191573376) = (193034796042006717000,137385488912438818176) :=
  join headGradeSP 7360 160 160 (181271399763436750152,132339237903191573376) (187182849319541752776,134927693132207592576) (193034796042006717000,137385488912438818176) head_46 head_47
private theorem headFold_24 : sumSP_rem.go headGradeSP 7680 320 (193034796042006717000,137385488912438818176) = (204564060891689746248,141940951996350408576) :=
  join headGradeSP 7680 160 160 (193034796042006717000,137385488912438818176) (198828222178538266824,139720668886847170176) (204564060891689746248,141940951996350408576) head_48 head_49
private theorem headFold_25 : sumSP_rem.go headGradeSP 8000 320 (204564060891689746248,141940951996350408576) = (215866470822046669896,146066117622827784576) :=
  join headGradeSP 8000 160 160 (204564060891689746248,141940951996350408576) (210243197517152419272,144053738771278133376) (215866470822046669896,146066117622827784576) head_50 head_51
private theorem headFold_26 : sumSP_rem.go headGradeSP 8320 320 (215866470822046669896,146066117622827784576) = (226948557245504239944,149816482353657826176) :=
  join headGradeSP 8320 160 160 (215866470822046669896,146066117622827784576) (221434674263213202120,147984871134520642176) (226948557245504239944,149816482353657826176) head_52 head_53
private theorem headFold_27 : sumSP_rem.go headGradeSP 8640 320 (226948557245504239944,149816482353657826176) = (237816146742673528392,153242750171104853376) :=
  join headGradeSP 8640 160 160 (226948557245504239944,149816482353657826176) (232408826380074727368,151567141082776296576) (237816146742673528392,153242750171104853376) head_54 head_55
private theorem headFold_28 : sumSP_rem.go headGradeSP 8960 320 (237816146742673528392,153242750171104853376) = (248474401327668327240,156391033804502626176) :=
  join headGradeSP 8960 160 160 (237816146742673528392,153242750171104853376) (243171143131934627016,154848931806020136576) (248474401327668327240,156391033804502626176) head_56 head_57
private theorem headFold_29 : sumSP_rem.go headGradeSP 9280 320 (248474401327668327240,156391033804502626176) = (258927858713423548488,159303056056846344576) :=
  join headGradeSP 9280 160 160 (248474401327668327240,156391033804502626176) (253726469349152453064,157874135904592642176) (258927858713423548488,159303056056846344576) head_58 head_59
private theorem headFold_30 : sumSP_rem.go headGradeSP 9600 320 (258927858713423548488,159303056056846344576) = (269180472577013624136,162016351131384648576) :=
  join headGradeSP 9600 160 160 (258927858713423548488,159303056056846344576) (264079045693568077512,160682356715791733376) (269180472577013624136,162016351131384648576) head_60 head_61
private theorem headFold_31 : sumSP_rem.go headGradeSP 9920 320 (269180472577013624136,162016351131384648576) = (279235652831636059224,164564465961544194696) :=
  join headGradeSP 9920 160 160 (269180472577013624136,162016351131384648576) (274232548923820092360,163309109640464770176) (279235652831636059224,164564465961544194696) head_62 head_63
private theorem headFold_32 : sumSP_rem.go headGradeSP 10240 320 (279235652831636059224,164564465961544194696) = (289096307530817006280,166977162356965243200) :=
  join headGradeSP 10240 160 160 (279235652831636059224,164564465961544194696) (284190132379135951416,165786023578836423480) (289096307530817006280,166977162356965243200) head_64 head_65
private theorem headFold_33 : sumSP_rem.go headGradeSP 10560 320 (289096307530817006280,166977162356965243200) = (298764896480135553336,169280625003296602104) :=
  join headGradeSP 10560 160 160 (289096307530817006280,166977162356965243200) (293954472226830861144,168141045248190920520) (298764896480135553336,169280625003296602104) head_66 head_67
private theorem headFold_34 : sumSP_rem.go headGradeSP 10880 320 (298764896480135553336,169280625003296602104) = (308243496657393599064,171497675366213364744) :=
  join headGradeSP 10880 160 160 (298764896480135553336,169280625003296602104) (303527828473647520200,170398650882474714624) (308243496657393599064,171497675366213364744) head_68 head_69
private theorem headFold_35 : sumSP_rem.go headGradeSP 11200 320 (308243496657393599064,171497675366213364744) = (317533869314159442120,173647986436121504448) :=
  join headGradeSP 11200 160 160 (308243496657393599064,171497675366213364744) (312912111845663027256,172580060866182739128) (317533869314159442120,173647986436121504448) head_70 head_71
private theorem headFold_36 : sumSP_rem.go headGradeSP 11520 320 (317533869314159442120,173647986436121504448) = (326637522391735092048,175748294052801808032) :=
  join headGradeSP 11520 160 160 (317533869314159442120,173647986436121504448) (322108949894513109624,174703453818327768312) (326637522391735092048,175748294052801808032) head_72 head_73
private theorem headFold_37 : sumSP_rem.go headGradeSP 11840 320 (326637522391735092048,175748294052801808032) = (335555773339094143200,177812606961775123848) :=
  join headGradeSP 11840 160 160 (326637522391735092048,175748294052801808032) (331119746360026894320,176784174860795914032) (335555773339094143200,177812606961775123848) head_74 head_75
private theorem headFold_38 : sumSP_rem.go headGradeSP 12160 320 (335555773339094143200,177812606961775123848) = (344289814557737940840,179852423226568132296) :=
  join headGradeSP 12160 160 160 (335555773339094143200,177812606961775123848) (339945748886878165608,178834950812032555896) (344289814557737940840,179852423226568132296) head_76 head_77
private theorem headFold_39 : sumSP_rem.go headGradeSP 12480 320 (344289814557737940840,179852423226568132296) = (352840774480693618368,181876942815899430120) :=
  join headGradeSP 12480 160 160 (344289814557737940840,179852423226568132296) (348588109903094247024,180866104044633086928) (352840774480693618368,181876942815899430120) head_78 head_79
private theorem headFold_40 : sumSP_rem.go headGradeSP 12800 320 (352840774480693618368,181876942815899430120) = (361209781408795095096,183893280760811754888) :=
  join headGradeSP 12800 160 160 (352840774480693618368,181876942815899430120) (357047949782616598896,182885765379858528696) (361209781408795095096,183893280760811754888) head_80 head_81
private theorem headFold_41 : sumSP_rem.go headGradeSP 13120 320 (361209781408795095096,183893280760811754888) = (369398027959469250528,185906681130544803240) :=
  join headGradeSP 13120 160 160 (361209781408795095096,183893280760811754888) (365326420945816414680,184900087660069378200) (369398027959469250528,185906681130544803240) head_82 head_83
private theorem headFold_42 : sumSP_rem.go headGradeSP 13440 320 (369398027959469250528,185906681130544803240) = (377406834564631794816,187920729811326532584) :=
  join headGradeSP 13440 160 160 (369398027959469250528,185906681130544803240) (373424772036469125696,186913459293752069112) (377406834564631794816,187920729811326532584) head_84 head_85
private theorem headFold_43 : sumSP_rem.go headGradeSP 0 640 (0,0) = (38986064022935808,35008246701870336) :=
  join headGradeSP 0 320 320 (0,0) (2514905980927104,2261228497507968) (38986064022935808,35008246701870336) headFold_0 headFold_1
private theorem headFold_44 : sumSP_rem.go headGradeSP 640 640 (38986064022935808,35008246701870336) = (586442610626966016,524475203446774272) :=
  join headGradeSP 640 320 320 (38986064022935808,35008246701870336) (191412352731338112,171556088946271104) (586442610626966016,524475203446774272) headFold_2 headFold_3
private theorem headFold_45 : sumSP_rem.go headGradeSP 1280 640 (586442610626966016,524475203446774272) = (2782942702636026624,2476701361773143808) :=
  join headGradeSP 1280 320 320 (586442610626966016,524475203446774272) (1386839388645371520,1237377327348723840) (2782942702636026624,2476701361773143808) headFold_4 headFold_5
private theorem headFold_46 : sumSP_rem.go headGradeSP 1920 640 (2782942702636026624,2476701361773143808) = (8210298841496773632,7265221836830290944) :=
  join headGradeSP 1920 320 320 (2782942702636026624,2476701361773143808) (4984133785861523328,4423499246863138176) (8210298841496773632,7265221836830290944) headFold_6 headFold_7
private theorem headFold_47 : sumSP_rem.go headGradeSP 2560 640 (8210298841496773632,7265221836830290944) = (18618403047252983040,16365954368863207680) :=
  join headGradeSP 2560 320 320 (8210298841496773632,7265221836830290944) (12683292795128209536,11187504775001066112) (18618403047252983040,16365954368863207680) headFold_8 headFold_9
private theorem headFold_48 : sumSP_rem.go headGradeSP 3200 640 (18618403047252983040,16365954368863207680) = (35652066938519950848,31094347324697366016) :=
  join headGradeSP 3200 320 320 (18618403047252983040,16365954368863207680) (26215813225778166144,22957933465112139648) (35652066938519950848,31094347324697366016) headFold_10 headFold_11
private theorem headFold_49 : sumSP_rem.go headGradeSP 3840 640 (35652066938519950848,31094347324697366016) = (60578993283242057688,52343672131903513056) :=
  join headGradeSP 3840 320 320 (35652066938519950848,31094347324697366016) (47071531525702849152,40871429497868870784) (60578993283242057688,52343672131903513056) headFold_12 headFold_13
private theorem headFold_50 : sumSP_rem.go headGradeSP 4480 640 (60578993283242057688,52343672131903513056) = (90701719768442347872,77015800347948036384) :=
  join headGradeSP 4480 320 320 (60578993283242057688,52343672131903513056) (75868196798811950712,65153648414350244520) (90701719768442347872,77015800347948036384) headFold_14 headFold_15
private theorem headFold_51 : sumSP_rem.go headGradeSP 5120 640 (90701719768442347872,77015800347948036384) = (118477130183209845696,97250075716670930496) :=
  join headGradeSP 5120 320 320 (90701719768442347872,77015800347948036384) (104859624060005770176,87674691327220523424) (118477130183209845696,97250075716670930496) headFold_16 headFold_17
private theorem headFold_52 : sumSP_rem.go headGradeSP 5760 640 (118477130183209845696,97250075716670930496) = (144484655233118589120,113571628077889415232) :=
  join headGradeSP 5760 320 320 (118477130183209845696,97250075716670930496) (131659179117512006208,105849639883314656064) (144484655233118589120,113571628077889415232) headFold_18 headFold_19
private theorem headFold_53 : sumSP_rem.go headGradeSP 6400 640 (144484655233118589120,113571628077889415232) = (169265810183966533704,126736513268000674176) :=
  join headGradeSP 6400 320 320 (144484655233118589120,113571628077889415232) (157008908887324698432,120506231472995016000) (169265810183966533704,126736513268000674176) headFold_20 headFold_21
private theorem headFold_54 : sumSP_rem.go headGradeSP 7040 640 (169265810183966533704,126736513268000674176) = (193034796042006717000,137385488912438818176) :=
  join headGradeSP 7040 320 320 (169265810183966533704,126736513268000674176) (181271399763436750152,132339237903191573376) (193034796042006717000,137385488912438818176) headFold_22 headFold_23
private theorem headFold_55 : sumSP_rem.go headGradeSP 7680 640 (193034796042006717000,137385488912438818176) = (215866470822046669896,146066117622827784576) :=
  join headGradeSP 7680 320 320 (193034796042006717000,137385488912438818176) (204564060891689746248,141940951996350408576) (215866470822046669896,146066117622827784576) headFold_24 headFold_25
private theorem headFold_56 : sumSP_rem.go headGradeSP 8320 640 (215866470822046669896,146066117622827784576) = (237816146742673528392,153242750171104853376) :=
  join headGradeSP 8320 320 320 (215866470822046669896,146066117622827784576) (226948557245504239944,149816482353657826176) (237816146742673528392,153242750171104853376) headFold_26 headFold_27
private theorem headFold_57 : sumSP_rem.go headGradeSP 8960 640 (237816146742673528392,153242750171104853376) = (258927858713423548488,159303056056846344576) :=
  join headGradeSP 8960 320 320 (237816146742673528392,153242750171104853376) (248474401327668327240,156391033804502626176) (258927858713423548488,159303056056846344576) headFold_28 headFold_29
private theorem headFold_58 : sumSP_rem.go headGradeSP 9600 640 (258927858713423548488,159303056056846344576) = (279235652831636059224,164564465961544194696) :=
  join headGradeSP 9600 320 320 (258927858713423548488,159303056056846344576) (269180472577013624136,162016351131384648576) (279235652831636059224,164564465961544194696) headFold_30 headFold_31
private theorem headFold_59 : sumSP_rem.go headGradeSP 10240 640 (279235652831636059224,164564465961544194696) = (298764896480135553336,169280625003296602104) :=
  join headGradeSP 10240 320 320 (279235652831636059224,164564465961544194696) (289096307530817006280,166977162356965243200) (298764896480135553336,169280625003296602104) headFold_32 headFold_33
private theorem headFold_60 : sumSP_rem.go headGradeSP 10880 640 (298764896480135553336,169280625003296602104) = (317533869314159442120,173647986436121504448) :=
  join headGradeSP 10880 320 320 (298764896480135553336,169280625003296602104) (308243496657393599064,171497675366213364744) (317533869314159442120,173647986436121504448) headFold_34 headFold_35
private theorem headFold_61 : sumSP_rem.go headGradeSP 11520 640 (317533869314159442120,173647986436121504448) = (335555773339094143200,177812606961775123848) :=
  join headGradeSP 11520 320 320 (317533869314159442120,173647986436121504448) (326637522391735092048,175748294052801808032) (335555773339094143200,177812606961775123848) headFold_36 headFold_37
private theorem headFold_62 : sumSP_rem.go headGradeSP 12160 640 (335555773339094143200,177812606961775123848) = (352840774480693618368,181876942815899430120) :=
  join headGradeSP 12160 320 320 (335555773339094143200,177812606961775123848) (344289814557737940840,179852423226568132296) (352840774480693618368,181876942815899430120) headFold_38 headFold_39
private theorem headFold_63 : sumSP_rem.go headGradeSP 12800 640 (352840774480693618368,181876942815899430120) = (369398027959469250528,185906681130544803240) :=
  join headGradeSP 12800 320 320 (352840774480693618368,181876942815899430120) (361209781408795095096,183893280760811754888) (369398027959469250528,185906681130544803240) headFold_40 headFold_41
private theorem headFold_64 : sumSP_rem.go headGradeSP 13440 480 (369398027959469250528,185906681130544803240) = (381344411284392674520,188928717056972154336) :=
  join headGradeSP 13440 320 160 (369398027959469250528,185906681130544803240) (377406834564631794816,187920729811326532584) (381344411284392674520,188928717056972154336) headFold_42 head_86
private theorem headFold_65 : sumSP_rem.go headGradeSP 0 1280 (0,0) = (586442610626966016,524475203446774272) :=
  join headGradeSP 0 640 640 (0,0) (38986064022935808,35008246701870336) (586442610626966016,524475203446774272) headFold_43 headFold_44
private theorem headFold_66 : sumSP_rem.go headGradeSP 1280 1280 (586442610626966016,524475203446774272) = (8210298841496773632,7265221836830290944) :=
  join headGradeSP 1280 640 640 (586442610626966016,524475203446774272) (2782942702636026624,2476701361773143808) (8210298841496773632,7265221836830290944) headFold_45 headFold_46
private theorem headFold_67 : sumSP_rem.go headGradeSP 2560 1280 (8210298841496773632,7265221836830290944) = (35652066938519950848,31094347324697366016) :=
  join headGradeSP 2560 640 640 (8210298841496773632,7265221836830290944) (18618403047252983040,16365954368863207680) (35652066938519950848,31094347324697366016) headFold_47 headFold_48
private theorem headFold_68 : sumSP_rem.go headGradeSP 3840 1280 (35652066938519950848,31094347324697366016) = (90701719768442347872,77015800347948036384) :=
  join headGradeSP 3840 640 640 (35652066938519950848,31094347324697366016) (60578993283242057688,52343672131903513056) (90701719768442347872,77015800347948036384) headFold_49 headFold_50
private theorem headFold_69 : sumSP_rem.go headGradeSP 5120 1280 (90701719768442347872,77015800347948036384) = (144484655233118589120,113571628077889415232) :=
  join headGradeSP 5120 640 640 (90701719768442347872,77015800347948036384) (118477130183209845696,97250075716670930496) (144484655233118589120,113571628077889415232) headFold_51 headFold_52
private theorem headFold_70 : sumSP_rem.go headGradeSP 6400 1280 (144484655233118589120,113571628077889415232) = (193034796042006717000,137385488912438818176) :=
  join headGradeSP 6400 640 640 (144484655233118589120,113571628077889415232) (169265810183966533704,126736513268000674176) (193034796042006717000,137385488912438818176) headFold_53 headFold_54
private theorem headFold_71 : sumSP_rem.go headGradeSP 7680 1280 (193034796042006717000,137385488912438818176) = (237816146742673528392,153242750171104853376) :=
  join headGradeSP 7680 640 640 (193034796042006717000,137385488912438818176) (215866470822046669896,146066117622827784576) (237816146742673528392,153242750171104853376) headFold_55 headFold_56
private theorem headFold_72 : sumSP_rem.go headGradeSP 8960 1280 (237816146742673528392,153242750171104853376) = (279235652831636059224,164564465961544194696) :=
  join headGradeSP 8960 640 640 (237816146742673528392,153242750171104853376) (258927858713423548488,159303056056846344576) (279235652831636059224,164564465961544194696) headFold_57 headFold_58
private theorem headFold_73 : sumSP_rem.go headGradeSP 10240 1280 (279235652831636059224,164564465961544194696) = (317533869314159442120,173647986436121504448) :=
  join headGradeSP 10240 640 640 (279235652831636059224,164564465961544194696) (298764896480135553336,169280625003296602104) (317533869314159442120,173647986436121504448) headFold_59 headFold_60
private theorem headFold_74 : sumSP_rem.go headGradeSP 11520 1280 (317533869314159442120,173647986436121504448) = (352840774480693618368,181876942815899430120) :=
  join headGradeSP 11520 640 640 (317533869314159442120,173647986436121504448) (335555773339094143200,177812606961775123848) (352840774480693618368,181876942815899430120) headFold_61 headFold_62
private theorem headFold_75 : sumSP_rem.go headGradeSP 12800 1120 (352840774480693618368,181876942815899430120) = (381344411284392674520,188928717056972154336) :=
  join headGradeSP 12800 640 480 (352840774480693618368,181876942815899430120) (369398027959469250528,185906681130544803240) (381344411284392674520,188928717056972154336) headFold_63 headFold_64
private theorem headFold_76 : sumSP_rem.go headGradeSP 0 2560 (0,0) = (8210298841496773632,7265221836830290944) :=
  join headGradeSP 0 1280 1280 (0,0) (586442610626966016,524475203446774272) (8210298841496773632,7265221836830290944) headFold_65 headFold_66
private theorem headFold_77 : sumSP_rem.go headGradeSP 2560 2560 (8210298841496773632,7265221836830290944) = (90701719768442347872,77015800347948036384) :=
  join headGradeSP 2560 1280 1280 (8210298841496773632,7265221836830290944) (35652066938519950848,31094347324697366016) (90701719768442347872,77015800347948036384) headFold_67 headFold_68
private theorem headFold_78 : sumSP_rem.go headGradeSP 5120 2560 (90701719768442347872,77015800347948036384) = (193034796042006717000,137385488912438818176) :=
  join headGradeSP 5120 1280 1280 (90701719768442347872,77015800347948036384) (144484655233118589120,113571628077889415232) (193034796042006717000,137385488912438818176) headFold_69 headFold_70
private theorem headFold_79 : sumSP_rem.go headGradeSP 7680 2560 (193034796042006717000,137385488912438818176) = (279235652831636059224,164564465961544194696) :=
  join headGradeSP 7680 1280 1280 (193034796042006717000,137385488912438818176) (237816146742673528392,153242750171104853376) (279235652831636059224,164564465961544194696) headFold_71 headFold_72
private theorem headFold_80 : sumSP_rem.go headGradeSP 10240 2560 (279235652831636059224,164564465961544194696) = (352840774480693618368,181876942815899430120) :=
  join headGradeSP 10240 1280 1280 (279235652831636059224,164564465961544194696) (317533869314159442120,173647986436121504448) (352840774480693618368,181876942815899430120) headFold_73 headFold_74
private theorem headFold_81 : sumSP_rem.go headGradeSP 0 5120 (0,0) = (90701719768442347872,77015800347948036384) :=
  join headGradeSP 0 2560 2560 (0,0) (8210298841496773632,7265221836830290944) (90701719768442347872,77015800347948036384) headFold_76 headFold_77
private theorem headFold_82 : sumSP_rem.go headGradeSP 5120 5120 (90701719768442347872,77015800347948036384) = (279235652831636059224,164564465961544194696) :=
  join headGradeSP 5120 2560 2560 (90701719768442347872,77015800347948036384) (193034796042006717000,137385488912438818176) (279235652831636059224,164564465961544194696) headFold_78 headFold_79
private theorem headFold_83 : sumSP_rem.go headGradeSP 10240 3680 (279235652831636059224,164564465961544194696) = (381344411284392674520,188928717056972154336) :=
  join headGradeSP 10240 2560 1120 (279235652831636059224,164564465961544194696) (352840774480693618368,181876942815899430120) (381344411284392674520,188928717056972154336) headFold_80 headFold_75
private theorem headFold_84 : sumSP_rem.go headGradeSP 0 10240 (0,0) = (279235652831636059224,164564465961544194696) :=
  join headGradeSP 0 5120 5120 (0,0) (90701719768442347872,77015800347948036384) (279235652831636059224,164564465961544194696) headFold_81 headFold_82
private theorem headFold_85 : sumSP_rem.go headGradeSP 0 13920 (0,0) = (381344411284392674520,188928717056972154336) :=
  join headGradeSP 0 10240 3680 (0,0) (279235652831636059224,164564465961544194696) (381344411284392674520,188928717056972154336) headFold_84 headFold_83
theorem headOK : spv (sumSP_rem headGradeSP 0 13920) = 192415694227420520184 :=
  (congrArg spv headFold_85).trans (show spv (381344411284392674520,188928717056972154336) = 192415694227420520184 by decide +kernel)

private theorem tailFold_0 : sumSP_rem.go tailGradeSP 28800 48 (0,0) = (729269217292802880,690477091117765728) :=
  join tailGradeSP 28800 24 24 (0,0) (364973976607406040,345458963680153056) (729269217292802880,690477091117765728) tail_0 tail_1
private theorem tailFold_1 : sumSP_rem.go tailGradeSP 28848 48 (729269217292802880,690477091117765728) = (1455867562652268744,1379230429988023896) :=
  join tailGradeSP 28848 24 24 (729269217292802880,690477091117765728) (1092899624422855536,1035067165143610200) (1455867562652268744,1379230429988023896) tail_2 tail_3
private theorem tailFold_2 : sumSP_rem.go tailGradeSP 28896 48 (1455867562652268744,1379230429988023896) = (2179857296980282584,2066313307181449056) :=
  join tailGradeSP 28896 24 24 (1455867562652268744,1379230429988023896) (1818185603170733352,1722978334778489904) (2179857296980282584,2066313307181449056) tail_4 tail_5
private theorem tailFold_3 : sumSP_rem.go tailGradeSP 28944 48 (2179857296980282584,2066313307181449056) = (2901300160479648792,2751778468480178232) :=
  join tailGradeSP 28944 24 24 (2179857296980282584,2066313307181449056) (2540893910984335128,2409245488911521568) (2901300160479648792,2751778468480178232) tail_6 tail_7
private theorem tailFold_4 : sumSP_rem.go tailGradeSP 28992 48 (2901300160479648792,2751778468480178232) = (3620257407513020808,3435678145060231416) :=
  join tailGradeSP 28992 24 24 (2901300160479648792,2751778468480178232) (3261086038362625992,3093921109872171864) (3620257407513020808,3435678145060231416) tail_8 tail_9
private theorem tailFold_5 : sumSP_rem.go tailGradeSP 29040 48 (3620257407513020808,3435678145060231416) = (4336789848281993640,4118064090225214968) :=
  join tailGradeSP 29040 24 24 (3620257407513020808,3435678145060231416) (3978823014703976424,3777057187582940136) (4336789848281993640,4118064090225214968) tail_10 tail_11
private theorem tailFold_6 : sumSP_rem.go tailGradeSP 29088 48 (4336789848281993640,4118064090225214968) = (5050957881726024960,4798987607640207720) :=
  join tailGradeSP 29088 24 24 (4336789848281993640,4118064090225214968) (4694165438288969088,4458705244875374928) (5050957881726024960,4798987607640207720) tail_12 tail_13
private theorem tailFold_7 : sumSP_rem.go tailGradeSP 29136 48 (5050957881726024960,4798987607640207720) = (5762821539174860424,5478499590027082896) :=
  join tailGradeSP 29136 24 24 (5050957881726024960,4798987607640207720) (5407173520904466000,5138916377158589976) (5762821539174860424,5478499590027082896) tail_14 tail_15
private theorem tailFold_8 : sumSP_rem.go tailGradeSP 29184 48 (5762821539174860424,5478499590027082896) = (6472440515257244976,6156650545420138848) :=
  join tailGradeSP 29184 24 24 (5762821539174860424,5478499590027082896) (6117907119734646552,5817741279655882224) (6472440515257244976,6156650545420138848) tail_16 tail_17
private theorem tailFold_9 : sumSP_rem.go tailGradeSP 29232 48 (6472440515257244976,6156650545420138848) = (7179874213563987576,6833490637859865984) :=
  join tailGradeSP 29232 24 24 (6472440515257244976,6156650545420138848) (6826425780074728080,6495230285150271456) (7179874213563987576,6833490637859865984) tail_18 tail_19
private theorem tailFold_10 : sumSP_rem.go tailGradeSP 29280 48 (7179874213563987576,6833490637859865984) = (7885181775514880304,7509069711618639984) :=
  join tailGradeSP 29280 24 24 (7179874213563987576,6833490637859865984) (7532788769137715424,7171433393149734024) (7885181775514880304,7509069711618639984) tail_20 tail_21
private theorem tailFold_11 : sumSP_rem.go tailGradeSP 29328 48 (7885181775514880304,7509069711618639984) = (8588422127925264120,8183437333757211960) :=
  join tailGradeSP 29328 24 24 (7885181775514880304,7509069711618639984) (8237055116795574264,7846400305640526864) (8588422127925264120,8183437333757211960) tail_22 tail_23
private theorem tailFold_12 : sumSP_rem.go tailGradeSP 29376 48 (8588422127925264120,8183437333757211960) = (9289653584105910696,8856642530278767696) :=
  join tailGradeSP 29376 24 24 (8588422127925264120,8183437333757211960) (8939283703401771264,8520180579464249856) (9289653584105910696,8856642530278767696) tail_24 tail_25
private theorem tailFold_13 : sumSP_rem.go tailGradeSP 29424 48 (9289653584105910696,8856642530278767696) = (9988935195532434312,9528734718105710760) :=
  join tailGradeSP 29424 24 24 (9289653584105910696,8856642530278767696) (9639533203798110480,9192823430429816784) (9988935195532434312,9528734718105710760) tail_26 tail_27
private theorem tailFold_14 : sumSP_rem.go tailGradeSP 29472 48 (9988935195532434312,9528734718105710760) = (10686325448661367416,10199762806556450544) :=
  join tailGradeSP 29472 24 24 (9988935195532434312,9528734718105710760) (10337862107807063304,9864377742454511472) (10686325448661367416,10199762806556450544) tail_28 tail_29
private theorem tailFold_15 : sumSP_rem.go tailGradeSP 29520 48 (10686325448661367416,10199762806556450544) = (11381882764353914232,10869775556911813584) :=
  join tailGradeSP 29520 24 24 (10686325448661367416,10199762806556450544) (11034328863976791792,10534892346399252168) (11381882764353914232,10869775556911813584) tail_30 tail_31
private theorem tailFold_16 : sumSP_rem.go tailGradeSP 29568 48 (11381882764353914232,10869775556911813584) = (12075665524760359440,11538821604546822144) :=
  join tailGradeSP 29568 24 24 (11381882764353914232,10869775556911813584) (11728991869760112000,11204415937105449816) (12075665524760359440,11538821604546822144) tail_32 tail_33
private theorem tailFold_17 : sumSP_rem.go tailGradeSP 29616 48 (12075665524760359440,11538821604546822144) = (12767732119832352744,12206949500266204728) :=
  join tailGradeSP 29616 24 24 (12075665524760359440,11538821604546822144) (12421909505556851112,11872997102687436192) (12767732119832352744,12206949500266204728) tail_34 tail_35
private theorem tailFold_18 : sumSP_rem.go tailGradeSP 29664 48 (12767732119832352744,12206949500266204728) = (13458140976100729872,12874207734344553096) :=
  join tailGradeSP 29664 24 24 (12767732119832352744,12206949500266204728) (13113140176075082256,12540684360714466944) (13458140976100729872,12874207734344553096) tail_36 tail_37
private theorem tailFold_19 : sumSP_rem.go tailGradeSP 29712 48 (13458140976100729872,12874207734344553096) = (14146950601270394040,13540644775929204120) :=
  join tailGradeSP 29712 24 24 (13458140976100729872,12874207734344553096) (13802742342221725008,13207526185365862728) (14146950601270394040,13540644775929204120) tail_38 tail_39
private theorem tailFold_20 : sumSP_rem.go tailGradeSP 29760 48 (14146950601270394040,13540644775929204120) = (14834219614943083488,14206309099040828400) :=
  join tailGradeSP 29760 24 24 (14146950601270394040,13540644775929204120) (14490774564657841776,13873571045792364240) (14834219614943083488,14206309099040828400) tail_40 tail_41
private theorem tailFold_21 : sumSP_rem.go tailGradeSP 29808 48 (14834219614943083488,14206309099040828400) = (15520006791236210352,14871249219984524784) :=
  join tailGradeSP 29808 24 24 (14834219614943083488,14206309099040828400) (15177295533449319144,14538867431046303648) (15520006791236210352,14871249219984524784) tail_42 tail_43
private theorem tailFold_22 : sumSP_rem.go tailGradeSP 29856 48 (15520006791236210352,14871249219984524784) = (16204371091516319616,15535513725377104824) :=
  join tailGradeSP 29856 24 24 (15520006791236210352,14871249219984524784) (15862364113911493896,15203463890717099832) (16204371091516319616,15535513725377104824) tail_44 tail_45
private theorem tailFold_23 : sumSP_rem.go tailGradeSP 29904 48 (16204371091516319616,15535513725377104824) = (16887371704969034856,16199151307493030208) :=
  join tailGradeSP 29904 24 24 (16204371091516319616,15535513725377104824) (16546039373917541328,15867409057534566312) (16887371704969034856,16199151307493030208) tail_46 tail_47
private theorem tailFold_24 : sumSP_rem.go tailGradeSP 29952 48 (16887371704969034856,16199151307493030208) = (17569068194069944200,16862210985680810016) :=
  join tailGradeSP 29952 24 24 (16887371704969034856,16199151307493030208) (17228380632141910368,16530751690387546008) (17569068194069944200,16862210985680810016) tail_48 tail_49
private theorem tailFold_25 : sumSP_rem.go tailGradeSP 30000 48 (17569068194069944200,16862210985680810016) = (18249520330870802976,17524741777754971368) :=
  join tailGradeSP 30000 24 24 (17569068194069944200,16862210985680810016) (17909447258364685440,17193540631815366456) (18249520330870802976,17524741777754971368) tail_50 tail_51
private theorem tailFold_26 : sumSP_rem.go tailGradeSP 30048 48 (18249520330870802976,17524741777754971368) = (18928788103577818200,18186792698664250152) :=
  join tailGradeSP 30048 24 24 (18249520330870802976,17524741777754971368) (18589299437998656312,17855825083578635160) (18928788103577818200,18186792698664250152) tail_52 tail_53
private theorem tailFold_27 : sumSP_rem.go tailGradeSP 30096 48 (18928788103577818200,18186792698664250152) = (19606931979117138264,18848413180384310568) :=
  join tailGradeSP 30096 24 24 (18928788103577818200,18186792698664250152) (19267997443306476240,18517654354554058104) (19606931979117138264,18848413180384310568) tail_54 tail_55
private theorem tailFold_28 : sumSP_rem.go tailGradeSP 30144 48 (19606931979117138264,18848413180384310568) = (20284012838207241984,19509652921679137176) :=
  join tailGradeSP 30144 24 24 (19606931979117138264,18848413180384310568) (19945601946395452080,19179078008941190976) (20284012838207241984,19509652921679137176) tail_56 tail_57
private theorem tailFold_29 : sumSP_rem.go tailGradeSP 30192 48 (20284012838207241984,19509652921679137176) = (20960092008888746280,20170561916979066384) :=
  join tailGradeSP 30192 24 24 (20284012838207241984,19509652921679137176) (20622174044601591336,19840145886991439808) (20960092008888746280,20170561916979066384) tail_58 tail_59
private theorem tailFold_30 : sumSP_rem.go tailGradeSP 30240 48 (20960092008888746280,20170561916979066384) = (21635231308575482760,20831190493152980904) :=
  join tailGradeSP 30240 24 24 (20960092008888746280,20170561916979066384) (21297775308431453088,20500908147673996776) (21635231308575482760,20831190493152980904) tail_60 tail_61
private theorem tailFold_31 : sumSP_rem.go tailGradeSP 30288 48 (21635231308575482760,20831190493152980904) = (22309493075063473776,21491589335882974272) :=
  join tailGradeSP 30288 24 24 (21635231308575482760,20831190493152980904) (21972467808995688264,21161415291472415016) (22309493075063473776,21491589335882974272) tail_62 tail_63
private theorem tailFold_32 : sumSP_rem.go tailGradeSP 30336 48 (22309493075063473776,21491589335882974272) = (22982940211174126488,22151809529010958128) :=
  join tailGradeSP 30336 24 24 (22309493075063473776,21491589335882974272) (22646314163848425912,21821718200929739160) (22982940211174126488,22151809529010958128) tail_64 tail_65
private theorem tailFold_33 : sumSP_rem.go tailGradeSP 30384 48 (22982940211174126488,22151809529010958128) = (23655636213096252744,22811902578264315336) :=
  join tailGradeSP 30384 24 24 (22982940211174126488,22151809529010958128) (23319377566579802280,22481868165622669224) (23655636213096252744,22811902578264315336) tail_66 tail_67
private theorem tailFold_34 : sumSP_rem.go tailGradeSP 30432 48 (23655636213096252744,22811902578264315336) = (24327645217774610712,23471920453329670032) :=
  join tailGradeSP 30432 24 24 (23655636213096252744,22811902578264315336) (23991721830436281216,23141916920468765472) (24327645217774610712,23471920453329670032) tail_68 tail_69
private theorem tailFold_35 : sumSP_rem.go tailGradeSP 30480 48 (24327645217774610712,23471920453329670032) = (24999032028424633152,24131915608769673816) :=
  join tailGradeSP 30480 24 24 (24327645217774610712,23471920453329670032) (24663411420195879024,23801916673002427344) (24999032028424633152,24131915608769673816) tail_70 tail_71
private theorem tailFold_36 : sumSP_rem.go tailGradeSP 30528 48 (24999032028424633152,24131915608769673816) = (25669862164833757440,24791941028990899608) :=
  join tailGradeSP 30528 24 24 (24999032028424633152,24131915608769673816) (25334511493438606560,24461920139312841168) (25669862164833757440,24791941028990899608) tail_72 tail_73
private theorem tailFold_37 : sumSP_rem.go tailGradeSP 30576 48 (25669862164833757440,24791941028990899608) = (26340201958015680720,25452050480436071448) :=
  join tailGradeSP 30576 24 24 (25669862164833757440,24791941028990899608) (26005088144546400720,25121980864735835616) (26340201958015680720,25452050480436071448) tail_74 tail_75
private theorem tailFold_38 : sumSP_rem.go tailGradeSP 30624 48 (26340201958015680720,25452050480436071448) = (27010118445776594256,26112297913032701832) :=
  join tailGradeSP 30624 24 24 (26340201958015680720,25452050480436071448) (26675208054858463704,25782152704556233416) (27010118445776594256,26112297913032701832) tail_76 tail_77
private theorem tailFold_39 : sumSP_rem.go tailGradeSP 30672 48 (27010118445776594256,26112297913032701832) = (27679679494927303128,26772738068401268232) :=
  join tailGradeSP 30672 24 24 (27010118445776594256,26112297913032701832) (27344938480200135264,26442489808820506944) (27679679494927303128,26772738068401268232) tail_78 tail_79
private theorem tailFold_40 : sumSP_rem.go tailGradeSP 30720 48 (27679679494927303128,26772738068401268232) = (28348953838049489640,27433426347322427280) :=
  join tailGradeSP 30720 24 24 (27679679494927303128,26772738068401268232) (28014347714817074352,27103047244004034528) (28348953838049489640,27433426347322427280) tail_80 tail_81
private theorem tailFold_41 : sumSP_rem.go tailGradeSP 30768 48 (28348953838049489640,27433426347322427280) = (29018011096451246904,28094418828153775512) :=
  join tailGradeSP 30768 24 24 (28348953838049489640,27433426347322427280) (28683504931766533920,27763880746300584696) (29018011096451246904,28094418828153775512) tail_82 tail_83
private theorem tailFold_42 : sumSP_rem.go tailGradeSP 30816 48 (29018011096451246904,28094418828153775512) = (29686921830377984496,28755772311647008728) :=
  join tailGradeSP 30816 24 24 (29018011096451246904,28094418828153775512) (29352480215627113080,28425046749797134824) (29686921830377984496,28755772311647008728) tail_84 tail_85
private theorem tailFold_43 : sumSP_rem.go tailGradeSP 30864 48 (29686921830377984496,28755772311647008728) = (30355757564350863168,29417544341768780016) :=
  join tailGradeSP 30864 24 24 (29686921830377984496,28755772311647008728) (30021344605635845256,29086602424213736880) (30355757564350863168,29417544341768780016) tail_86 tail_87
private theorem tailFold_44 : sumSP_rem.go tailGradeSP 30912 48 (30355757564350863168,29417544341768780016) = (31024590834912846936,30079793248031549880) :=
  join tailGradeSP 30912 24 24 (30355757564350863168,29417544341768780016) (30690170125330716072,29748605700031561776) (31024590834912846936,30079793248031549880) tail_88 tail_89
private theorem tailFold_45 : sumSP_rem.go tailGradeSP 30960 48 (31024590834912846936,30079793248031549880) = (31693495218382194936,30742578168740349264) :=
  join tailGradeSP 30960 24 24 (31024590834912846936,30079793248031549880) (31359029828850399216,30411115309374565392) (31693495218382194936,30742578168740349264) tail_90 tail_91
private theorem tailFold_46 : sumSP_rem.go tailGradeSP 31008 48 (31693495218382194936,30742578168740349264) = (32362545372611975376,31405959086935403784) :=
  join tailGradeSP 31008 24 24 (31693495218382194936,30742578168740349264) (32027997826350942504,31074190806836993808) (32362545372611975376,31405959086935403784) tail_92 tail_93
private theorem tailFold_47 : sumSP_rem.go tailGradeSP 31056 48 (32362545372611975376,31405959086935403784) = (33031817056579760136,32069996844068551968) :=
  join tailGradeSP 31056 24 24 (32362545372611975376,31405959086935403784) (32697149326438482096,31737892605583042200) (33031817056579760136,32069996844068551968) tail_94 tail_95
private theorem tailFold_48 : sumSP_rem.go tailGradeSP 31104 48 (33031817056579760136,32069996844068551968) = (33701387158787176680,32734753161041387880) :=
  join tailGradeSP 31104 24 24 (33031817056579760136,32069996844068551968) (33366560645854637160,32402281980778155816) (33701387158787176680,32734753161041387880) tail_96 tail_97
private theorem tailFold_49 : sumSP_rem.go tailGradeSP 31152 48 (33701387158787176680,32734753161041387880) = (34371334078980625872,33400291080424372896) :=
  join tailGradeSP 31152 24 24 (33701387158787176680,32734753161041387880) (34036309248788653488,33067421101519195968) (34371334078980625872,33400291080424372896) tail_98 tail_99
private theorem tailFold_50 : sumSP_rem.go tailGradeSP 31200 48 (34371334078980625872,33400291080424372896) = (35041737074622198912,34066674166001822952) :=
  join tailGradeSP 31200 24 24 (34371334078980625872,33400291080424372896) (34706474248918463448,33733373658441874896) (35041737074622198912,34066674166001822952) tail_100 tail_101
private theorem tailFold_51 : sumSP_rem.go tailGradeSP 31248 48 (35041737074622198912,34066674166001822952) = (35712676210255885128,34733966454446468112) :=
  join tailGradeSP 31248 24 24 (35041737074622198912,34066674166001822952) (35377135044255001896,34400203087201062960) (35712676210255885128,34733966454446468112) tail_102 tail_103
private theorem tailFold_52 : sumSP_rem.go tailGradeSP 31296 48 (35712676210255885128,34733966454446468112) = (36384233116516716816,35402233340135690592) :=
  join tailGradeSP 31296 24 24 (35712676210255885128,34733966454446468112) (36048372648926678808,35067974305213016880) (36384233116516716816,35402233340135690592) tail_104 tail_105
private theorem tailFold_53 : sumSP_rem.go tailGradeSP 31344 48 (36384233116516716816,35402233340135690592) = (37056490669720640544,36071541178594326528) :=
  join tailGradeSP 31344 24 24 (36384233116516716816,35402233340135690592) (36720269317952625336,35736753189695034408) (37056490669720640544,36071541178594326528) tail_106 tail_107
private theorem tailFold_54 : sumSP_rem.go tailGradeSP 31392 48 (37056490669720640544,36071541178594326528) = (37729533009468889776,36741957297777688008) :=
  join tailGradeSP 31392 24 24 (37056490669720640544,36071541178594326528) (37392908552863744104,36406606576960745616) (37729533009468889776,36741957297777688008) tail_108 tail_109
private theorem tailFold_55 : sumSP_rem.go tailGradeSP 31440 48 (37729533009468889776,36741957297777688008) = (38403445569289436952,37413550021256812368) :=
  join tailGradeSP 31440 24 24 (37729533009468889776,36741957297777688008) (38066375141044340256,37077602294309526504) (38403445569289436952,37413550021256812368) tail_110 tail_111
private theorem tailFold_56 : sumSP_rem.go tailGradeSP 31488 48 (38403445569289436952,37413550021256812368) = (39078315090450402000,38086388675733975216) :=
  join tailGradeSP 31488 24 24 (38403445569289436952,37413550021256812368) (38740755164246808432,37749809162239738008) (39078315090450402000,38086388675733975216) tail_112 tail_113
private theorem tailFold_57 : sumSP_rem.go tailGradeSP 31536 48 (39078315090450402000,38086388675733975216) = (39754229656521716112,38760543618124456320) :=
  join tailGradeSP 31536 24 24 (39078315090450402000,38086388675733975216) (39416136034928693880,38423297023308999048) (39754229656521716112,38760543618124456320) tail_114 tail_115
private theorem tailFold_58 : sumSP_rem.go tailGradeSP 31584 48 (39754229656521716112,38760543618124456320) = (40431278703135518256,39436086239042975736) :=
  join tailGradeSP 31584 24 24 (39754229656521716112,38760543618124456320) (40092606507886435344,39098136747491311656) (40431278703135518256,39436086239042975736) tail_116 tail_117
private theorem tailFold_59 : sumSP_rem.go tailGradeSP 31632 48 (40431278703135518256,39436086239042975736) = (41109553056737184024,40113088994050649664) :=
  join tailGradeSP 31632 24 24 (40431278703135518256,39436086239042975736) (40770256713355331520,39774400257775149576) (41109553056737184024,40113088994050649664) tail_118 tail_119
private theorem tailFold_60 : sumSP_rem.go tailGradeSP 31680 48 (41109553056737184024,40113088994050649664) = (41789144940016451208,40791625402836570744) :=
  join tailGradeSP 31680 24 24 (41109553056737184024,40113088994050649664) (41449178172001970112,40452160538904618936) (41789144940016451208,40791625402836570744) tail_120 tail_121
private theorem tailFold_61 : sumSP_rem.go tailGradeSP 31728 48 (41789144940016451208,40791625402836570744) = (42470148015131178192,41471770084912838352) :=
  join tailGradeSP 31728 24 24 (41789144940016451208,40791625402836570744) (42129463824540363864,41131491659468107464) (42470148015131178192,41471770084912838352) tail_122 tail_123
private theorem tailFold_62 : sumSP_rem.go tailGradeSP 31776 48 (42470148015131178192,41471770084912838352) = (43152658466114865624,42153599898559542096) :=
  join tailGradeSP 31776 24 24 (42470148015131178192,41471770084912838352) (42811208630888762256,41812469397974551344) (43152658466114865624,42153599898559542096) tail_124 tail_125
private theorem tailFold_63 : sumSP_rem.go tailGradeSP 31824 48 (43152658466114865624,42153599898559542096) = (43836771913232276568,42837190644064968240) :=
  join tailGradeSP 31824 24 24 (43152658466114865624,42153599898559542096) (43494508498222359744,42495170086015716744) (43836771913232276568,42837190644064968240) tail_126 tail_127
private theorem tailFold_64 : sumSP_rem.go tailGradeSP 31872 48 (43836771913232276568,42837190644064968240) = (44522586436830618504,43522620299247242304) :=
  join tailGradeSP 31872 24 24 (43836771913232276568,42837190644064968240) (44179460201019222192,43179670539319637688) (44522586436830618504,43522620299247242304) tail_128 tail_129
private theorem tailFold_65 : sumSP_rem.go tailGradeSP 31920 48 (44522586436830618504,43522620299247242304) = (45210201650323806696,44209968007769559048) :=
  join tailGradeSP 31920 24 24 (44522586436830618504,43522620299247242304) (44866162581942164280,43866049315446946872) (45210201650323806696,44209968007769559048) tail_130 tail_131
private theorem tailFold_66 : sumSP_rem.go tailGradeSP 31968 48 (45210201650323806696,44209968007769559048) = (45899718701528696928,44899314074304309960) :=
  join tailGradeSP 31968 24 24 (45210201650323806696,44209968007769559048) (45554716019894632032,44554386137533190064) (45899718701528696928,44899314074304309960) tail_132 tail_133
private theorem tailFold_67 : sumSP_rem.go tailGradeSP 32016 48 (45899718701528696928,44899314074304309960) = (46591240315954747920,45590740000215316968) :=
  join tailGradeSP 32016 24 24 (45899718701528696928,44899314074304309960) (46245222446190007368,45244761904291002912) (46591240315954747920,45590740000215316968) tail_134 tail_135
private theorem tailFold_68 : sumSP_rem.go tailGradeSP 32064 48 (46591240315954747920,45590740000215316968) = (47284870801721953560,46284328482331085472) :=
  join tailGradeSP 32064 24 24 (46591240315954747920,45590740000215316968) (46937785377071411664,45937258714917991272) (47284870801721953560,46284328482331085472) tail_136 tail_137
private theorem tailFold_69 : sumSP_rem.go tailGradeSP 32112 48 (47284870801721953560,46284328482331085472) = (47980716089128891704,46980163444877738808) :=
  join tailGradeSP 32112 24 24 (47284870801721953560,46284328482331085472) (47632509925188988944,46631959874433336960) (47980716089128891704,46980163444877738808) tail_138 tail_139
private theorem tailFold_70 : sumSP_rem.go tailGradeSP 28800 96 (0,0) = (1455867562652268744,1379230429988023896) :=
  join tailGradeSP 28800 48 48 (0,0) (729269217292802880,690477091117765728) (1455867562652268744,1379230429988023896) tailFold_0 tailFold_1
private theorem tailFold_71 : sumSP_rem.go tailGradeSP 28896 96 (1455867562652268744,1379230429988023896) = (2901300160479648792,2751778468480178232) :=
  join tailGradeSP 28896 48 48 (1455867562652268744,1379230429988023896) (2179857296980282584,2066313307181449056) (2901300160479648792,2751778468480178232) tailFold_2 tailFold_3
private theorem tailFold_72 : sumSP_rem.go tailGradeSP 28992 96 (2901300160479648792,2751778468480178232) = (4336789848281993640,4118064090225214968) :=
  join tailGradeSP 28992 48 48 (2901300160479648792,2751778468480178232) (3620257407513020808,3435678145060231416) (4336789848281993640,4118064090225214968) tailFold_4 tailFold_5
private theorem tailFold_73 : sumSP_rem.go tailGradeSP 29088 96 (4336789848281993640,4118064090225214968) = (5762821539174860424,5478499590027082896) :=
  join tailGradeSP 29088 48 48 (4336789848281993640,4118064090225214968) (5050957881726024960,4798987607640207720) (5762821539174860424,5478499590027082896) tailFold_6 tailFold_7
private theorem tailFold_74 : sumSP_rem.go tailGradeSP 29184 96 (5762821539174860424,5478499590027082896) = (7179874213563987576,6833490637859865984) :=
  join tailGradeSP 29184 48 48 (5762821539174860424,5478499590027082896) (6472440515257244976,6156650545420138848) (7179874213563987576,6833490637859865984) tailFold_8 tailFold_9
private theorem tailFold_75 : sumSP_rem.go tailGradeSP 29280 96 (7179874213563987576,6833490637859865984) = (8588422127925264120,8183437333757211960) :=
  join tailGradeSP 29280 48 48 (7179874213563987576,6833490637859865984) (7885181775514880304,7509069711618639984) (8588422127925264120,8183437333757211960) tailFold_10 tailFold_11
private theorem tailFold_76 : sumSP_rem.go tailGradeSP 29376 96 (8588422127925264120,8183437333757211960) = (9988935195532434312,9528734718105710760) :=
  join tailGradeSP 29376 48 48 (8588422127925264120,8183437333757211960) (9289653584105910696,8856642530278767696) (9988935195532434312,9528734718105710760) tailFold_12 tailFold_13
private theorem tailFold_77 : sumSP_rem.go tailGradeSP 29472 96 (9988935195532434312,9528734718105710760) = (11381882764353914232,10869775556911813584) :=
  join tailGradeSP 29472 48 48 (9988935195532434312,9528734718105710760) (10686325448661367416,10199762806556450544) (11381882764353914232,10869775556911813584) tailFold_14 tailFold_15
private theorem tailFold_78 : sumSP_rem.go tailGradeSP 29568 96 (11381882764353914232,10869775556911813584) = (12767732119832352744,12206949500266204728) :=
  join tailGradeSP 29568 48 48 (11381882764353914232,10869775556911813584) (12075665524760359440,11538821604546822144) (12767732119832352744,12206949500266204728) tailFold_16 tailFold_17
private theorem tailFold_79 : sumSP_rem.go tailGradeSP 29664 96 (12767732119832352744,12206949500266204728) = (14146950601270394040,13540644775929204120) :=
  join tailGradeSP 29664 48 48 (12767732119832352744,12206949500266204728) (13458140976100729872,12874207734344553096) (14146950601270394040,13540644775929204120) tailFold_18 tailFold_19
private theorem tailFold_80 : sumSP_rem.go tailGradeSP 29760 96 (14146950601270394040,13540644775929204120) = (15520006791236210352,14871249219984524784) :=
  join tailGradeSP 29760 48 48 (14146950601270394040,13540644775929204120) (14834219614943083488,14206309099040828400) (15520006791236210352,14871249219984524784) tailFold_20 tailFold_21
private theorem tailFold_81 : sumSP_rem.go tailGradeSP 29856 96 (15520006791236210352,14871249219984524784) = (16887371704969034856,16199151307493030208) :=
  join tailGradeSP 29856 48 48 (15520006791236210352,14871249219984524784) (16204371091516319616,15535513725377104824) (16887371704969034856,16199151307493030208) tailFold_22 tailFold_23
private theorem tailFold_82 : sumSP_rem.go tailGradeSP 29952 96 (16887371704969034856,16199151307493030208) = (18249520330870802976,17524741777754971368) :=
  join tailGradeSP 29952 48 48 (16887371704969034856,16199151307493030208) (17569068194069944200,16862210985680810016) (18249520330870802976,17524741777754971368) tailFold_24 tailFold_25
private theorem tailFold_83 : sumSP_rem.go tailGradeSP 30048 96 (18249520330870802976,17524741777754971368) = (19606931979117138264,18848413180384310568) :=
  join tailGradeSP 30048 48 48 (18249520330870802976,17524741777754971368) (18928788103577818200,18186792698664250152) (19606931979117138264,18848413180384310568) tailFold_26 tailFold_27
private theorem tailFold_84 : sumSP_rem.go tailGradeSP 30144 96 (19606931979117138264,18848413180384310568) = (20960092008888746280,20170561916979066384) :=
  join tailGradeSP 30144 48 48 (19606931979117138264,18848413180384310568) (20284012838207241984,19509652921679137176) (20960092008888746280,20170561916979066384) tailFold_28 tailFold_29
private theorem tailFold_85 : sumSP_rem.go tailGradeSP 30240 96 (20960092008888746280,20170561916979066384) = (22309493075063473776,21491589335882974272) :=
  join tailGradeSP 30240 48 48 (20960092008888746280,20170561916979066384) (21635231308575482760,20831190493152980904) (22309493075063473776,21491589335882974272) tailFold_30 tailFold_31
private theorem tailFold_86 : sumSP_rem.go tailGradeSP 30336 96 (22309493075063473776,21491589335882974272) = (23655636213096252744,22811902578264315336) :=
  join tailGradeSP 30336 48 48 (22309493075063473776,21491589335882974272) (22982940211174126488,22151809529010958128) (23655636213096252744,22811902578264315336) tailFold_32 tailFold_33
private theorem tailFold_87 : sumSP_rem.go tailGradeSP 30432 96 (23655636213096252744,22811902578264315336) = (24999032028424633152,24131915608769673816) :=
  join tailGradeSP 30432 48 48 (23655636213096252744,22811902578264315336) (24327645217774610712,23471920453329670032) (24999032028424633152,24131915608769673816) tailFold_34 tailFold_35
private theorem tailFold_88 : sumSP_rem.go tailGradeSP 30528 96 (24999032028424633152,24131915608769673816) = (26340201958015680720,25452050480436071448) :=
  join tailGradeSP 30528 48 48 (24999032028424633152,24131915608769673816) (25669862164833757440,24791941028990899608) (26340201958015680720,25452050480436071448) tailFold_36 tailFold_37
private theorem tailFold_89 : sumSP_rem.go tailGradeSP 30624 96 (26340201958015680720,25452050480436071448) = (27679679494927303128,26772738068401268232) :=
  join tailGradeSP 30624 48 48 (26340201958015680720,25452050480436071448) (27010118445776594256,26112297913032701832) (27679679494927303128,26772738068401268232) tailFold_38 tailFold_39
private theorem tailFold_90 : sumSP_rem.go tailGradeSP 30720 96 (27679679494927303128,26772738068401268232) = (29018011096451246904,28094418828153775512) :=
  join tailGradeSP 30720 48 48 (27679679494927303128,26772738068401268232) (28348953838049489640,27433426347322427280) (29018011096451246904,28094418828153775512) tailFold_40 tailFold_41
private theorem tailFold_91 : sumSP_rem.go tailGradeSP 30816 96 (29018011096451246904,28094418828153775512) = (30355757564350863168,29417544341768780016) :=
  join tailGradeSP 30816 48 48 (29018011096451246904,28094418828153775512) (29686921830377984496,28755772311647008728) (30355757564350863168,29417544341768780016) tailFold_42 tailFold_43
private theorem tailFold_92 : sumSP_rem.go tailGradeSP 30912 96 (30355757564350863168,29417544341768780016) = (31693495218382194936,30742578168740349264) :=
  join tailGradeSP 30912 48 48 (30355757564350863168,29417544341768780016) (31024590834912846936,30079793248031549880) (31693495218382194936,30742578168740349264) tailFold_44 tailFold_45
private theorem tailFold_93 : sumSP_rem.go tailGradeSP 31008 96 (31693495218382194936,30742578168740349264) = (33031817056579760136,32069996844068551968) :=
  join tailGradeSP 31008 48 48 (31693495218382194936,30742578168740349264) (32362545372611975376,31405959086935403784) (33031817056579760136,32069996844068551968) tailFold_46 tailFold_47
private theorem tailFold_94 : sumSP_rem.go tailGradeSP 31104 96 (33031817056579760136,32069996844068551968) = (34371334078980625872,33400291080424372896) :=
  join tailGradeSP 31104 48 48 (33031817056579760136,32069996844068551968) (33701387158787176680,32734753161041387880) (34371334078980625872,33400291080424372896) tailFold_48 tailFold_49
private theorem tailFold_95 : sumSP_rem.go tailGradeSP 31200 96 (34371334078980625872,33400291080424372896) = (35712676210255885128,34733966454446468112) :=
  join tailGradeSP 31200 48 48 (34371334078980625872,33400291080424372896) (35041737074622198912,34066674166001822952) (35712676210255885128,34733966454446468112) tailFold_50 tailFold_51
private theorem tailFold_96 : sumSP_rem.go tailGradeSP 31296 96 (35712676210255885128,34733966454446468112) = (37056490669720640544,36071541178594326528) :=
  join tailGradeSP 31296 48 48 (35712676210255885128,34733966454446468112) (36384233116516716816,35402233340135690592) (37056490669720640544,36071541178594326528) tailFold_52 tailFold_53
private theorem tailFold_97 : sumSP_rem.go tailGradeSP 31392 96 (37056490669720640544,36071541178594326528) = (38403445569289436952,37413550021256812368) :=
  join tailGradeSP 31392 48 48 (37056490669720640544,36071541178594326528) (37729533009468889776,36741957297777688008) (38403445569289436952,37413550021256812368) tailFold_54 tailFold_55
private theorem tailFold_98 : sumSP_rem.go tailGradeSP 31488 96 (38403445569289436952,37413550021256812368) = (39754229656521716112,38760543618124456320) :=
  join tailGradeSP 31488 48 48 (38403445569289436952,37413550021256812368) (39078315090450402000,38086388675733975216) (39754229656521716112,38760543618124456320) tailFold_56 tailFold_57
private theorem tailFold_99 : sumSP_rem.go tailGradeSP 31584 96 (39754229656521716112,38760543618124456320) = (41109553056737184024,40113088994050649664) :=
  join tailGradeSP 31584 48 48 (39754229656521716112,38760543618124456320) (40431278703135518256,39436086239042975736) (41109553056737184024,40113088994050649664) tailFold_58 tailFold_59
private theorem tailFold_100 : sumSP_rem.go tailGradeSP 31680 96 (41109553056737184024,40113088994050649664) = (42470148015131178192,41471770084912838352) :=
  join tailGradeSP 31680 48 48 (41109553056737184024,40113088994050649664) (41789144940016451208,40791625402836570744) (42470148015131178192,41471770084912838352) tailFold_60 tailFold_61
private theorem tailFold_101 : sumSP_rem.go tailGradeSP 31776 96 (42470148015131178192,41471770084912838352) = (43836771913232276568,42837190644064968240) :=
  join tailGradeSP 31776 48 48 (42470148015131178192,41471770084912838352) (43152658466114865624,42153599898559542096) (43836771913232276568,42837190644064968240) tailFold_62 tailFold_63
private theorem tailFold_102 : sumSP_rem.go tailGradeSP 31872 96 (43836771913232276568,42837190644064968240) = (45210201650323806696,44209968007769559048) :=
  join tailGradeSP 31872 48 48 (43836771913232276568,42837190644064968240) (44522586436830618504,43522620299247242304) (45210201650323806696,44209968007769559048) tailFold_64 tailFold_65
private theorem tailFold_103 : sumSP_rem.go tailGradeSP 31968 96 (45210201650323806696,44209968007769559048) = (46591240315954747920,45590740000215316968) :=
  join tailGradeSP 31968 48 48 (45210201650323806696,44209968007769559048) (45899718701528696928,44899314074304309960) (46591240315954747920,45590740000215316968) tailFold_66 tailFold_67
private theorem tailFold_104 : sumSP_rem.go tailGradeSP 32064 96 (46591240315954747920,45590740000215316968) = (47980716089128891704,46980163444877738808) :=
  join tailGradeSP 32064 48 48 (46591240315954747920,45590740000215316968) (47284870801721953560,46284328482331085472) (47980716089128891704,46980163444877738808) tailFold_68 tailFold_69
private theorem tailFold_105 : sumSP_rem.go tailGradeSP 28800 192 (0,0) = (2901300160479648792,2751778468480178232) :=
  join tailGradeSP 28800 96 96 (0,0) (1455867562652268744,1379230429988023896) (2901300160479648792,2751778468480178232) tailFold_70 tailFold_71
private theorem tailFold_106 : sumSP_rem.go tailGradeSP 28992 192 (2901300160479648792,2751778468480178232) = (5762821539174860424,5478499590027082896) :=
  join tailGradeSP 28992 96 96 (2901300160479648792,2751778468480178232) (4336789848281993640,4118064090225214968) (5762821539174860424,5478499590027082896) tailFold_72 tailFold_73
private theorem tailFold_107 : sumSP_rem.go tailGradeSP 29184 192 (5762821539174860424,5478499590027082896) = (8588422127925264120,8183437333757211960) :=
  join tailGradeSP 29184 96 96 (5762821539174860424,5478499590027082896) (7179874213563987576,6833490637859865984) (8588422127925264120,8183437333757211960) tailFold_74 tailFold_75
private theorem tailFold_108 : sumSP_rem.go tailGradeSP 29376 192 (8588422127925264120,8183437333757211960) = (11381882764353914232,10869775556911813584) :=
  join tailGradeSP 29376 96 96 (8588422127925264120,8183437333757211960) (9988935195532434312,9528734718105710760) (11381882764353914232,10869775556911813584) tailFold_76 tailFold_77
private theorem tailFold_109 : sumSP_rem.go tailGradeSP 29568 192 (11381882764353914232,10869775556911813584) = (14146950601270394040,13540644775929204120) :=
  join tailGradeSP 29568 96 96 (11381882764353914232,10869775556911813584) (12767732119832352744,12206949500266204728) (14146950601270394040,13540644775929204120) tailFold_78 tailFold_79
private theorem tailFold_110 : sumSP_rem.go tailGradeSP 29760 192 (14146950601270394040,13540644775929204120) = (16887371704969034856,16199151307493030208) :=
  join tailGradeSP 29760 96 96 (14146950601270394040,13540644775929204120) (15520006791236210352,14871249219984524784) (16887371704969034856,16199151307493030208) tailFold_80 tailFold_81
private theorem tailFold_111 : sumSP_rem.go tailGradeSP 29952 192 (16887371704969034856,16199151307493030208) = (19606931979117138264,18848413180384310568) :=
  join tailGradeSP 29952 96 96 (16887371704969034856,16199151307493030208) (18249520330870802976,17524741777754971368) (19606931979117138264,18848413180384310568) tailFold_82 tailFold_83
private theorem tailFold_112 : sumSP_rem.go tailGradeSP 30144 192 (19606931979117138264,18848413180384310568) = (22309493075063473776,21491589335882974272) :=
  join tailGradeSP 30144 96 96 (19606931979117138264,18848413180384310568) (20960092008888746280,20170561916979066384) (22309493075063473776,21491589335882974272) tailFold_84 tailFold_85
private theorem tailFold_113 : sumSP_rem.go tailGradeSP 30336 192 (22309493075063473776,21491589335882974272) = (24999032028424633152,24131915608769673816) :=
  join tailGradeSP 30336 96 96 (22309493075063473776,21491589335882974272) (23655636213096252744,22811902578264315336) (24999032028424633152,24131915608769673816) tailFold_86 tailFold_87
private theorem tailFold_114 : sumSP_rem.go tailGradeSP 30528 192 (24999032028424633152,24131915608769673816) = (27679679494927303128,26772738068401268232) :=
  join tailGradeSP 30528 96 96 (24999032028424633152,24131915608769673816) (26340201958015680720,25452050480436071448) (27679679494927303128,26772738068401268232) tailFold_88 tailFold_89
private theorem tailFold_115 : sumSP_rem.go tailGradeSP 30720 192 (27679679494927303128,26772738068401268232) = (30355757564350863168,29417544341768780016) :=
  join tailGradeSP 30720 96 96 (27679679494927303128,26772738068401268232) (29018011096451246904,28094418828153775512) (30355757564350863168,29417544341768780016) tailFold_90 tailFold_91
private theorem tailFold_116 : sumSP_rem.go tailGradeSP 30912 192 (30355757564350863168,29417544341768780016) = (33031817056579760136,32069996844068551968) :=
  join tailGradeSP 30912 96 96 (30355757564350863168,29417544341768780016) (31693495218382194936,30742578168740349264) (33031817056579760136,32069996844068551968) tailFold_92 tailFold_93
private theorem tailFold_117 : sumSP_rem.go tailGradeSP 31104 192 (33031817056579760136,32069996844068551968) = (35712676210255885128,34733966454446468112) :=
  join tailGradeSP 31104 96 96 (33031817056579760136,32069996844068551968) (34371334078980625872,33400291080424372896) (35712676210255885128,34733966454446468112) tailFold_94 tailFold_95
private theorem tailFold_118 : sumSP_rem.go tailGradeSP 31296 192 (35712676210255885128,34733966454446468112) = (38403445569289436952,37413550021256812368) :=
  join tailGradeSP 31296 96 96 (35712676210255885128,34733966454446468112) (37056490669720640544,36071541178594326528) (38403445569289436952,37413550021256812368) tailFold_96 tailFold_97
private theorem tailFold_119 : sumSP_rem.go tailGradeSP 31488 192 (38403445569289436952,37413550021256812368) = (41109553056737184024,40113088994050649664) :=
  join tailGradeSP 31488 96 96 (38403445569289436952,37413550021256812368) (39754229656521716112,38760543618124456320) (41109553056737184024,40113088994050649664) tailFold_98 tailFold_99
private theorem tailFold_120 : sumSP_rem.go tailGradeSP 31680 192 (41109553056737184024,40113088994050649664) = (43836771913232276568,42837190644064968240) :=
  join tailGradeSP 31680 96 96 (41109553056737184024,40113088994050649664) (42470148015131178192,41471770084912838352) (43836771913232276568,42837190644064968240) tailFold_100 tailFold_101
private theorem tailFold_121 : sumSP_rem.go tailGradeSP 31872 192 (43836771913232276568,42837190644064968240) = (46591240315954747920,45590740000215316968) :=
  join tailGradeSP 31872 96 96 (43836771913232276568,42837190644064968240) (45210201650323806696,44209968007769559048) (46591240315954747920,45590740000215316968) tailFold_102 tailFold_103
private theorem tailFold_122 : sumSP_rem.go tailGradeSP 32064 97 (46591240315954747920,45590740000215316968) = (47995237280924413296,46994684598959234496) :=
  join tailGradeSP 32064 96 1 (46591240315954747920,45590740000215316968) (47980716089128891704,46980163444877738808) (47995237280924413296,46994684598959234496) tailFold_104 tail_140
private theorem tailFold_123 : sumSP_rem.go tailGradeSP 28800 384 (0,0) = (5762821539174860424,5478499590027082896) :=
  join tailGradeSP 28800 192 192 (0,0) (2901300160479648792,2751778468480178232) (5762821539174860424,5478499590027082896) tailFold_105 tailFold_106
private theorem tailFold_124 : sumSP_rem.go tailGradeSP 29184 384 (5762821539174860424,5478499590027082896) = (11381882764353914232,10869775556911813584) :=
  join tailGradeSP 29184 192 192 (5762821539174860424,5478499590027082896) (8588422127925264120,8183437333757211960) (11381882764353914232,10869775556911813584) tailFold_107 tailFold_108
private theorem tailFold_125 : sumSP_rem.go tailGradeSP 29568 384 (11381882764353914232,10869775556911813584) = (16887371704969034856,16199151307493030208) :=
  join tailGradeSP 29568 192 192 (11381882764353914232,10869775556911813584) (14146950601270394040,13540644775929204120) (16887371704969034856,16199151307493030208) tailFold_109 tailFold_110
private theorem tailFold_126 : sumSP_rem.go tailGradeSP 29952 384 (16887371704969034856,16199151307493030208) = (22309493075063473776,21491589335882974272) :=
  join tailGradeSP 29952 192 192 (16887371704969034856,16199151307493030208) (19606931979117138264,18848413180384310568) (22309493075063473776,21491589335882974272) tailFold_111 tailFold_112
private theorem tailFold_127 : sumSP_rem.go tailGradeSP 30336 384 (22309493075063473776,21491589335882974272) = (27679679494927303128,26772738068401268232) :=
  join tailGradeSP 30336 192 192 (22309493075063473776,21491589335882974272) (24999032028424633152,24131915608769673816) (27679679494927303128,26772738068401268232) tailFold_113 tailFold_114
private theorem tailFold_128 : sumSP_rem.go tailGradeSP 30720 384 (27679679494927303128,26772738068401268232) = (33031817056579760136,32069996844068551968) :=
  join tailGradeSP 30720 192 192 (27679679494927303128,26772738068401268232) (30355757564350863168,29417544341768780016) (33031817056579760136,32069996844068551968) tailFold_115 tailFold_116
private theorem tailFold_129 : sumSP_rem.go tailGradeSP 31104 384 (33031817056579760136,32069996844068551968) = (38403445569289436952,37413550021256812368) :=
  join tailGradeSP 31104 192 192 (33031817056579760136,32069996844068551968) (35712676210255885128,34733966454446468112) (38403445569289436952,37413550021256812368) tailFold_117 tailFold_118
private theorem tailFold_130 : sumSP_rem.go tailGradeSP 31488 384 (38403445569289436952,37413550021256812368) = (43836771913232276568,42837190644064968240) :=
  join tailGradeSP 31488 192 192 (38403445569289436952,37413550021256812368) (41109553056737184024,40113088994050649664) (43836771913232276568,42837190644064968240) tailFold_119 tailFold_120
private theorem tailFold_131 : sumSP_rem.go tailGradeSP 31872 289 (43836771913232276568,42837190644064968240) = (47995237280924413296,46994684598959234496) :=
  join tailGradeSP 31872 192 97 (43836771913232276568,42837190644064968240) (46591240315954747920,45590740000215316968) (47995237280924413296,46994684598959234496) tailFold_121 tailFold_122
private theorem tailFold_132 : sumSP_rem.go tailGradeSP 28800 768 (0,0) = (11381882764353914232,10869775556911813584) :=
  join tailGradeSP 28800 384 384 (0,0) (5762821539174860424,5478499590027082896) (11381882764353914232,10869775556911813584) tailFold_123 tailFold_124
private theorem tailFold_133 : sumSP_rem.go tailGradeSP 29568 768 (11381882764353914232,10869775556911813584) = (22309493075063473776,21491589335882974272) :=
  join tailGradeSP 29568 384 384 (11381882764353914232,10869775556911813584) (16887371704969034856,16199151307493030208) (22309493075063473776,21491589335882974272) tailFold_125 tailFold_126
private theorem tailFold_134 : sumSP_rem.go tailGradeSP 30336 768 (22309493075063473776,21491589335882974272) = (33031817056579760136,32069996844068551968) :=
  join tailGradeSP 30336 384 384 (22309493075063473776,21491589335882974272) (27679679494927303128,26772738068401268232) (33031817056579760136,32069996844068551968) tailFold_127 tailFold_128
private theorem tailFold_135 : sumSP_rem.go tailGradeSP 31104 768 (33031817056579760136,32069996844068551968) = (43836771913232276568,42837190644064968240) :=
  join tailGradeSP 31104 384 384 (33031817056579760136,32069996844068551968) (38403445569289436952,37413550021256812368) (43836771913232276568,42837190644064968240) tailFold_129 tailFold_130
private theorem tailFold_136 : sumSP_rem.go tailGradeSP 28800 1536 (0,0) = (22309493075063473776,21491589335882974272) :=
  join tailGradeSP 28800 768 768 (0,0) (11381882764353914232,10869775556911813584) (22309493075063473776,21491589335882974272) tailFold_132 tailFold_133
private theorem tailFold_137 : sumSP_rem.go tailGradeSP 30336 1536 (22309493075063473776,21491589335882974272) = (43836771913232276568,42837190644064968240) :=
  join tailGradeSP 30336 768 768 (22309493075063473776,21491589335882974272) (33031817056579760136,32069996844068551968) (43836771913232276568,42837190644064968240) tailFold_134 tailFold_135
private theorem tailFold_138 : sumSP_rem.go tailGradeSP 28800 3072 (0,0) = (43836771913232276568,42837190644064968240) :=
  join tailGradeSP 28800 1536 1536 (0,0) (22309493075063473776,21491589335882974272) (43836771913232276568,42837190644064968240) tailFold_136 tailFold_137
private theorem tailFold_139 : sumSP_rem.go tailGradeSP 28800 3361 (0,0) = (47995237280924413296,46994684598959234496) :=
  join tailGradeSP 28800 3072 289 (0,0) (43836771913232276568,42837190644064968240) (47995237280924413296,46994684598959234496) tailFold_138 tailFold_131
theorem tailOK : spv (sumSP_rem tailGradeSP 28800 3361) = 1000552681965178800 :=
  (congrArg spv tailFold_139).trans (show spv (47995237280924413296,46994684598959234496) = 1000552681965178800 by decide +kernel)

end Rescue739.Rem
