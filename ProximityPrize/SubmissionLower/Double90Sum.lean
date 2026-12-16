import ProximityPrize.SubmissionLower.Double90Grad

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

namespace Koala6978.Jet4.Row4Bank24000.Double90
open Koala6978.Jet4.Row4Bank24000.Rem
open Finset
open K1_13_2 (denominator cumulative)
open Koala6978.Jet4.Row4Bank24000
open scoped BigOperators

theorem ac_strip (q : ℕ) (hq : 11600 ≤ q) (hq' : q < 13920) :
    q + acHead24000 q = 24002 := by
  have neg (t : ℕ) (h : t ≤ 11600) : Nat.blt q t = false :=
    Bool.eq_false_iff.mpr fun e => (not_lt_of_ge (h.trans hq)) (Nat.blt_eq.mp e)
  unfold acHead24000
  simp only [neg 4321 (by decide), neg 4980 (by decide), neg 5600 (by decide),
    neg 11600 (by decide), Bool.cond_false, kMinN_eq, Nat.add_eq, Nat.sub_eq]
  omega

/-- Partition a grade into eight intervals of constant residual powers. -/
def band (q : ℕ) := Nat.div (Nat.sub q 10088) 32
def pick (w i : ℕ) : ℕ :=
  cond (Nat.beq i 0) (Nat.mul 12 w)
    (Nat.div (Nat.mul (Nat.sub 30 (Nat.mul 4 i)) w) 3)

theorem pick_le (w i : ℕ) : pick w i ≤ 12*w := by
  unfold pick
  have h : Nat.mul (Nat.sub 30 (Nat.mul 4 i)) w ≤ 30*w :=
    Nat.mul_le_mul_right w (Nat.sub_le 30 _)
  cases Nat.beq i 0
  · change Nat.mul (Nat.sub 30 (Nat.mul 4 i)) w / 3 ≤ 12*w
    omega
  · exact le_rfl

theorem band_bound (q : ℕ) (hq : 11600 ≤ q) (hq' : q < 13920) :
    band q ≤ 119 ∧ 32*band q ≤ q-10088 := by
  change (q-10088)/32 ≤ 119 ∧ 32*((q-10088)/32) ≤ q-10088
  omega

private def fixedDen (k n : ℕ) : SP :=
  (Nat.mul (Nat.mul 24 n) (dgF 13920 k),0)
private theorem fixedDen_eq (k n : ℕ) :
    spv (fixedDen k n) = 24 * ∑ _i ∈ range n, denominator (13920-(k:ℤ)) := by
  have h : denominator (13920-(k:ℤ)) = (dgF 13920 k:ℤ) := by
    rw [dgF_eq]
    exact Low6969GateCell.den_eq 13920 k
  simp only [h, sum_const, card_range, nsmul_eq_mul, fixedDen, spv, Nat.mul_eq]
  push_cast
  ring

private def win (m k n : ℕ) : SP := targetWindowNatZ24000 40000 m k n
private theorem win_eq (m : ℕ) (hm : m ≤ 40000) (k n : ℕ) :
    spv (win m k n) = 24 * ∑ i ∈ range n, denominator ((m:ℤ)-k-i) := by
  rw [win, spv_targetWindowNatZ24000, targetWindow24000, ← prefix_range24000]
  congr 1
  exact sum_congr rfl fun i _ => cshort _ _ (by decide) (by omega)

def segment (q a r s n : ℕ) : SP :=
  let x := Nat.mul 2 r
  let y := Nat.mul 3 s
  let b := Nat.add q a
  let t := Nat.mul 2 s
  spAdd
    (spSub (spSub (spAdd (fixedDen x n) (fixedDen y n)) (fixedDen 0 n))
      (fixedDen (Nat.add x y) n))
    (spAdd
      (spSub (spSub (win 13919 a n) (win 13919 (Nat.add a r) n))
        (spSub (win 13919 (Nat.add a t) n) (win 13919 (Nat.add (Nat.add a r) t) n)))
      (spSub (spSub (win 37919 b n) (win 37919 (Nat.add b x) n))
        (spSub (win 37919 (Nat.add b y) n) (win 37919 (Nat.add (Nat.add b x) y) n))))

theorem segment_eq (q a r s n : ℕ) :
    spv (segment q a r s n) = 24 * ∑ i ∈ range n, stripGain q (a + (i:ℤ)) r s := by
  unfold segment
  dsimp only
  simp only [spv_add, spv_sub, fixedDen_eq, win_eq 13919 (by decide), win_eq 37919 (by decide)]
  simp only [← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib]
  apply congrArg (fun z : ℤ => 24 * z)
  refine sum_congr rfl fun i _ => ?_
  unfold stripGain
  simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero]
  ring_nf

def part (q i : ℕ) : SP :=
  let w := band q
  let s := pick w i
  segment q (Nat.add (acHead24000 q) (Nat.mul i w)) (Nat.mul 2 s) s w

def stripSP (q : ℕ) : SP := sumSP_rem (part q) 0 8

theorem stripSP_eq (q : ℕ) :
    spv (stripSP q) = ∑ i ∈ range 8, spv (part q i) := by
  rw [stripSP, spv_sumSP_rem, Nat.zero_add, ← range_eq_Ico]

private theorem sg0_145 : spv (sumSP_rem stripSP 11600 145) = 34489563537000 := by decide +kernel
private theorem sg145_290 : spv (sumSP_rem stripSP 11745 145) = 48923458247016 := by decide +kernel
private theorem sg0_290 : spv (sumSP_rem stripSP 11600 290) = 83413021784016 :=
  add_rem_slices stripSP 11600 145 145 34489563537000 48923458247016 sg0_145 sg145_290
private theorem sg290_435 : spv (sumSP_rem stripSP 11890 145) = 67479461554464 := by decide +kernel
private theorem sg435_580 : spv (sumSP_rem stripSP 12035 145) = 90872206303296 := by decide +kernel
private theorem sg290_580 : spv (sumSP_rem stripSP 11890 290) = 158351667857760 :=
  add_rem_slices stripSP 11890 145 145 67479461554464 90872206303296 sg290_435 sg435_580
private theorem sg0_580 : spv (sumSP_rem stripSP 11600 580) = 241764689641776 :=
  add_rem_slices stripSP 11600 290 290 83413021784016 158351667857760 sg0_290 sg290_580
private theorem sg580_725 : spv (sumSP_rem stripSP 12180 145) = 119880972088416 := by decide +kernel
private theorem sg725_870 : spv (sumSP_rem stripSP 12325 145) = 155338209541704 := by decide +kernel
private theorem sg580_870 : spv (sumSP_rem stripSP 12180 290) = 275219181630120 :=
  add_rem_slices stripSP 12180 145 145 119880972088416 155338209541704 sg580_725 sg725_870
private theorem sg870_1015 : spv (sumSP_rem stripSP 12470 145) = 198135683814912 := by decide +kernel
private theorem sg1015_1160 : spv (sumSP_rem stripSP 12615 145) = 249225628758264 := by decide +kernel
private theorem sg870_1160 : spv (sumSP_rem stripSP 12470 290) = 447361312573176 :=
  add_rem_slices stripSP 12470 145 145 198135683814912 249225628758264 sg870_1015 sg1015_1160
private theorem sg580_1160 : spv (sumSP_rem stripSP 12180 580) = 722580494203296 :=
  add_rem_slices stripSP 12180 290 290 275219181630120 447361312573176 sg580_870 sg870_1160
private theorem sg0_1160 : spv (sumSP_rem stripSP 11600 1160) = 964345183845072 :=
  add_rem_slices stripSP 11600 580 580 241764689641776 722580494203296 sg0_580 sg580_1160
private theorem sg1160_1305 : spv (sumSP_rem stripSP 12760 145) = 309610686262608 := by decide +kernel
private theorem sg1305_1450 : spv (sumSP_rem stripSP 12905 145) = 380362957423632 := by decide +kernel
private theorem sg1160_1450 : spv (sumSP_rem stripSP 12760 290) = 689973643686240 :=
  add_rem_slices stripSP 12760 145 145 309610686262608 380362957423632 sg1160_1305 sg1305_1450
private theorem sg1450_1595 : spv (sumSP_rem stripSP 13050 145) = 462597808953576 := by decide +kernel
private theorem sg1595_1740 : spv (sumSP_rem stripSP 13195 145) = 557503782550992 := by decide +kernel
private theorem sg1450_1740 : spv (sumSP_rem stripSP 13050 290) = 1020101591504568 :=
  add_rem_slices stripSP 13050 145 145 462597808953576 557503782550992 sg1450_1595 sg1595_1740
private theorem sg1160_1740 : spv (sumSP_rem stripSP 12760 580) = 1710075235190808 :=
  add_rem_slices stripSP 12760 290 290 689973643686240 1020101591504568 sg1160_1450 sg1450_1740
private theorem sg1740_1885 : spv (sumSP_rem stripSP 13340 145) = 666313019423688 := by decide +kernel
private theorem sg1885_2030 : spv (sumSP_rem stripSP 13485 145) = 790327386684504 := by decide +kernel
private theorem sg1740_2030 : spv (sumSP_rem stripSP 13340 290) = 1456640406108192 :=
  add_rem_slices stripSP 13340 145 145 666313019423688 790327386684504 sg1740_1885 sg1885_2030
private theorem sg2030_2175 : spv (sumSP_rem stripSP 13630 145) = 930897669402840 := by decide +kernel
private theorem sg2175_2320 : spv (sumSP_rem stripSP 13775 145) = 1089437501727768 := by decide +kernel
private theorem sg2030_2320 : spv (sumSP_rem stripSP 13630 290) = 2020335171130608 :=
  add_rem_slices stripSP 13630 145 145 930897669402840 1089437501727768 sg2030_2175 sg2175_2320
private theorem sg1740_2320 : spv (sumSP_rem stripSP 13340 580) = 3476975577238800 :=
  add_rem_slices stripSP 13340 290 290 1456640406108192 2020335171130608 sg1740_2030 sg2030_2320
private theorem sg1160_2320 : spv (sumSP_rem stripSP 12760 1160) = 5187050812429608 :=
  add_rem_slices stripSP 12760 580 580 1710075235190808 3476975577238800 sg1160_1740 sg1740_2320
private theorem sg0_2320 : spv (sumSP_rem stripSP 11600 2320) = 6151395996274680 :=
  add_rem_slices stripSP 11600 1160 1160 964345183845072 5187050812429608 sg0_1160 sg1160_2320

theorem stripSP_total : (∑ q ∈ Ico 11600 13920, spv (stripSP q)) = 6151395996274680 := by
  rw [← show 11600 + 2320 = 13920 from rfl, ← spv_sumSP_rem]
  exact sg0_2320
end Koala6978.Jet4.Row4Bank24000.Double90
