import ProximityPrize.SubmissionLower.PriceKernel7114
import ProximityPrize.SubmissionLower.QuinticFlight
import ProximityPrize.SubmissionLower.Sky060
set_option linter.all false
set_option Elab.async false
section
set_option maxRecDepth 32000
set_option maxHeartbeats 2600000
set_option autoImplicit false
namespace Iris71.Certificate.Corridor
namespace Settlement

def V : ℚ := 92151602049024/682029720077824
def A : ℚ := 3120000/88024
def B : ℚ := 276800/88024
def H : ℚ := 20*A*B*V
def scale : ℚ := 1000000000000000
def p : ℚ := 2130706433
def start : ℚ := 215/100000
def mid : ℚ := 9/1000
def last : ℚ := 45/100000
def frac : ℚ := 1673/10000

structure Frame where
  mass : ℚ
  slope : ℚ
  gate : ℚ
  stop : ℚ
  upper : ℚ

def mkFrame (M E : ℕ) (i j : Bin) : Frame :=
  ⟨value (M-1),E/1000,value (j.gap+215100),value i.stop,i.hi/200⟩
namespace Frame
variable (d : Frame)
def cut := d.gate - 1/1000000
def blend (x : ℚ) := frac / (d.mass-d.gate+frac*(d.gate-x))
def points := H*d.slope^3/(last*start*mid*d.cut)/scale
def curves := H*d.slope^2*710000000/(d.cut-last)/scale
def j := max d.points (2*d.curves)
def coeff := max 371882391 (6700000*d.slope)
def firstPay := d.j*(d.mass-d.gate)/d.mass
def reserve := max (d.coeff*H*d.slope/scale/(d.gate-d.stop))
    ((95/100-d.firstPay)*(d.mass-d.stop)/(d.mass-d.gate))
def secondPay := d.reserve*(d.mass-d.gate)/(d.mass-d.stop)
def pay := d.firstPay+d.secondPay
def four (b : ℚ) : ℚ := (392000*(p*b+30100)+296000000000)/scale
def trim := max (617/1000) (max (four 5-2373/1000*d.pay) (four 4-2055/1000*d.pay))
def left := d.upper*4*B*V*d.slope^2/(mid-start)
def right := d.upper*4*A*V*d.slope^2/(mid-start)
def surfaces := H*d.slope^3*d.blend start/((mid-start)*(d.cut-start))
def lines := H*d.slope^3*d.blend last/((start-last)*(mid-last)*(d.cut-last))
def rate := max 14175 (155/100000*(d.surfaces/p)^2*scale/p)
def extra := max 0 (14860000000-(mid-start)*scale/(4*B*V*d.slope^2))*d.left
def irregular := (29300000*d.right+d.rate*d.surfaces+d.extra)/scale
def bill := d.j*d.blend 0+d.reserve*d.blend d.stop+d.trim+d.irregular+973/1000
def safe (cost : ℕ) : Prop :=
  0 < d.slope ∧ d.slope ≤ 20 ∧ mid < d.stop ∧ d.stop < d.cut ∧ d.gate < d.mass ∧
  95/100 ≤ d.pay ∧ d.left ≤ 2813875 ∧ d.right ≤ 31717083 ∧
  d.surfaces ≤ 11*p ∧ 61/10*d.lines ≤ 28/1000*scale ∧
  (cost:ℚ)/10000000000000000 + d.bill < 25022/100
instance (cost : ℕ) : Decidable (d.safe cost) := by unfold safe;infer_instance
end Frame
end Settlement
end Iris71.Certificate.Corridor
end

section
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Iris71.Certificate.Corridor.Settlement
def audit (M E : ℕ) (cost : Bin → ℕ) (l : List Bin) :=
  l.all fun i => l.all fun j =>
    if i.lo = j.lo ∨ i.hi = j.lo then decide ((mkFrame M E i j).safe (cost i)) else true

theorem audit.safe {M E : ℕ} {cost : Bin → ℕ} {l : List Bin}
    (ok : audit M E cost l = true) {i j : Bin} (hi : i ∈ l) (hj : j ∈ l)
    (adjacent : i = j ∨ i.hi = j.lo) :
    (mkFrame M E i j).safe (cost i) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i hi) j hj
  have he : i.lo = j.lo ∨ i.hi = j.lo := adjacent.imp (fun h => congrArg Bin.lo h) id
  simpa only [ite_eq_left he,decide_eq_true_eq] using h

def lane : ℕ → List Bin
  | 0 => []
  | 1 => b1_0::lane1
  | 2 => b2_0::lane2
  | 3 => b3_0::lane3
  | 4 => b4_0::lane4
  | _ => []
def price0 (i : Bin) : ℕ :=
  if i.lo = 0 then 1798211553704456610 else
  if i.lo = 1900 then 2051097120540716691 else
  if i.lo = 3000 then 2221464875280321484 else
  if i.lo = 3900 then 2341314197650861561 else
  if i.lo = 4500 then 2387467449707212272 else
  if i.lo = 4830 then 2399456153675869737 else
  if i.lo = 5080 then 2389620085351354273 else
  if i.lo = 5250 then 2392597373327670678 else
  if i.lo = 5380 then 2401114866392334701 else
  if i.lo = 5480 then 2390897832474300936 else
  if i.lo = 5570 then 2398774087150533683 else
  if i.lo = 5650 then 2404331950050002739 else
  if i.lo = 5720 then 2400188269031702320 else
  if i.lo = 5780 then 2403244262533226540 else
  if i.lo = 5830 then 2400990026694457348 else
  if i.lo = 5870 then 2403278695866877796 else
  if i.lo = 5910 then 2399711948592466550 else
  if i.lo = 5940 then 2402535539123254281 else
  if i.lo = 5970 then 2401744899531372530 else
  if i.lo = 5987 then 2402002859817098258 else
  if i.lo = 6004 then 2402673313989566941 else
  if i.lo = 6021 then 2404645122673192708 else
  if i.lo = 6038 then 2405572674151329173 else
  if i.lo = 6055 then 2406017383517101202 else
  if i.lo = 6072 then 2407245780754960744 else
  if i.lo = 6089 then 2408222250780502880 else
  if i.lo = 6106 then 2399031481095870618 else
  if i.lo = 6123 then 2399952034654952064 else
  if i.lo = 6140 then 2401490342634110542 else
  if i.lo = 6160 then 2403266351361637482 else
  if i.lo = 6190 then 2405340637130641033 else
  if i.lo = 6220 then 2405777371596623476 else
  if i.lo = 6250 then 2406212295398015475 else
  if i.lo = 6280 then 2405359795193053851 else
  if i.lo = 6300 then 2404061202050420424 else
  if i.lo = 6320 then 2405151080077113142 else
  if i.lo = 6340 then 2406190832375253895 else
  if i.lo = 6360 then 2405599489732824465 else
  if i.lo = 6380 then 2406572783792290960 else
  if i.lo = 6400 then 2406447954481265323 else
  if i.lo = 6420 then 2407299715018625876 else
  if i.lo = 6440 then 2407331236583425184 else
  if i.lo = 6460 then 2407638357833819526 else
  if i.lo = 6480 then 2407920035248182346 else
  if i.lo = 6500 then 2402567013628769028 else
  if i.lo = 6520 then 2403341253481574853 else
  if i.lo = 6545 then 2402427406369905351 else
  if i.lo = 6570 then 2399148661743472699 else
  if i.lo = 6600 then 2397972197857931101 else
  if i.lo = 6630 then 2395839093971375944 else
  if i.lo = 6660 then 2386034167840189176 else
  if i.lo = 6700 then 2394031148199750421 else
  if i.lo = 6760 then 2398304158644896900 else
  if i.lo = 6820 then 2401619457878004005 else
  if i.lo = 6880 then 2403646616822376668 else
  if i.lo = 6920 then 2404262691149331740 else
  if i.lo = 6960 then 2407804042631042891 else
  if i.lo = 7000 then 2353462801206034057 else
  if i.lo = 7100 then 2361853735524308330 else
  if i.lo = 7250 then 2329680860002910880 else
  if i.lo = 7500 then 2236731673549116626 else
  if i.lo = 7800 then 1631086986643556615 else
  0
theorem audited0 : audit 11912438 15959 price0 (lane 0) = true := by decide +kernel
def price1 (i : Bin) : ℕ :=
  if i.lo = 0 then 1806159226435476537 else
  if i.lo = 2500 then 2039775743562224740 else
  if i.lo = 3700 then 2185734007607926252 else
  if i.lo = 4500 then 2244173450008501269 else
  if i.lo = 5000 then 2274311684844131290 else
  if i.lo = 5400 then 2272918301028491428 else
  if i.lo = 5700 then 2276139479254041119 else
  if i.lo = 6000 then 2269153273726108115 else
  if i.lo = 6300 then 2268236487777414093 else
  if i.lo = 6600 then 2194689892405652533 else
  if i.lo = 6900 then 2123963875175845939 else
  if i.lo = 7200 then 1901291637265151996 else
  if i.lo = 7500 then 1401719359967257280 else
  0
theorem audited1 : audit 12176043 16374 price1 (lane 1) = true := by decide +kernel
def price2 (i : Bin) : ℕ :=
  if i.lo = 0 then 1743261209704147399 else
  if i.lo = 2500 then 1966372008862068381 else
  if i.lo = 3700 then 2127389876727761653 else
  if i.lo = 4500 then 2174045602863129826 else
  if i.lo = 5000 then 2155331652215080040 else
  if i.lo = 5400 then 2171102412026357117 else
  if i.lo = 5700 then 2133130935265905428 else
  if i.lo = 6000 then 2092447480226909963 else
  if i.lo = 6300 then 2044376315576775224 else
  if i.lo = 6600 then 1826231569660409532 else
  if i.lo = 6900 then 1469650237606451040 else
  0
theorem audited2 : audit 12559854 17484 price2 (lane 2) = true := by decide +kernel
def price3 (i : Bin) : ℕ :=
  if i.lo = 0 then 1838539367360186319 else
  if i.lo = 2500 then 2071416542957323967 else
  if i.lo = 3700 then 2196736508295232311 else
  if i.lo = 4500 then 2267900277676305566 else
  if i.lo = 5000 then 2319356684759974412 else
  if i.lo = 5400 then 2299266758816845627 else
  if i.lo = 5700 then 2299095448410905414 else
  if i.lo = 6000 then 2305523617302904787 else
  if i.lo = 6300 then 2296234186954761615 else
  if i.lo = 6600 then 2234710210301004574 else
  if i.lo = 6900 then 2166910242943280210 else
  if i.lo = 7200 then 2054134413349357084 else
  if i.lo = 7500 then 1356974195360361264 else
  0
theorem audited3 : audit 12087628 16095 price3 (lane 3) = true := by decide +kernel
def price4 (_ : Bin) : ℕ := 2400638194889357784
theorem audited4 : audit 13706000 10751 price4 (lane 4) = true := by decide +kernel

def price (k : ℕ) : Bin → ℕ :=
  match k with
  | 0 => price0
  | 1 => price1
  | 2 => price2
  | 3 => price3
  | _ => price4
end Iris71.Certificate.Corridor.Settlement
end
section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

namespace Iris71.Certificate.Corridor
open Finset Iris71.Dual
namespace Auction
def coord (j : ℕ) (r : Entry) : ℚ := match j with
  | 0 => r.g
  | 1 => r.h
  | 2 => r.H
  | _ => r.J

namespace Lot
def pay (a : Lot) (r : Entry) := coord a.slot r * max 0 (value a.stop - r.t)
def price (a : Lot) :=
  a.weight * (if a.steps=0 then (a.denom+99999999)/100000000 else 100000000)

variable {ι : Type*} {I : Finset ι} {r : ι → Entry} {a : Lot}
def Full (a : Lot) (I : Finset ι) (r : ι → Entry) : Prop :=
  (∀ i ∈ I, 0 ≤ a.pay (r i)) ∧ (∑ i ∈ I, a.pay (r i)) ≤ budget a.denom

/-- Strict rounding lets us charge at most m units, even at equality in the moment bound. -/
theorem split (ha : a.Full I r) (u : ι → ℕ)
    (h : ∀ i ∈ I, 0 < u i → (u i:ℚ)*budget a.denom < ((a.steps:ℚ)+1)*a.pay (r i)) :
    ∑ i ∈ I, u i ≤ a.steps := by
  by_contra! bad
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ I, 0 < u i := by
    by_contra! hz
    rw [sum_eq_zero (fun j hj => Nat.eq_zero_of_le_zero (hz j hj))] at bad
    omega
  have lt : (∑ i ∈ I, (u i:ℚ)*budget a.denom) <
      ∑ i ∈ I, ((a.steps:ℚ)+1)*a.pay (r i) := by
    apply sum_lt_sum _ ⟨i,hi,h i hi hi'⟩
    intro j hj
    by_cases hu : 0 < u j
    · exact (h j hj hu).le
    rw [show u j = 0 by omega,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (ha.1 j hj)
  rw [← sum_mul,← Nat.cast_sum,← mul_sum] at lt
  have hu : (a.steps:ℚ)+1 ≤ (∑ i ∈ I, u i : ℕ) := by exact_mod_cast bad
  apply lt.not_ge
  exact le_trans (mul_le_mul_of_nonneg_left ha.2 (by positivity))
    (mul_le_mul_of_nonneg_right hu (by unfold budget;positivity))

def units (a : Lot) (r : Entry) : ℕ :=
  min a.steps (⌈(((a.steps:ℚ)+1)*a.pay r / budget a.denom)⌉₊ - 1)
def collect (a : Lot) (r : Entry) : ℚ :=
  if a.steps=0 then value a.weight * a.pay r else value a.weight * a.units r / a.steps

theorem earns (hd : 0 < a.denom) {i : Entry} {n : ℕ} (hn : n ≤ a.steps)
    (h : (n:ℚ)*budget a.denom < ((a.steps:ℚ)+1)*a.pay i) : n ≤ a.units i := by
  unfold units
  refine le_min hn (Nat.le_sub_one_of_lt ?_)
  exact Nat.lt_ceil.mpr ((lt_div_iff₀ (by unfold budget;positivity : 0 < budget a.denom)).mpr h)

theorem total (ha : a.Full I r) (hd : 0 < a.denom) :
    ∑ i ∈ I, a.collect (r i) ≤ budget a.price := by
  unfold collect price
  by_cases h : a.steps = 0
  · simp only [h,ite_true,← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left ha.2 (Dual.val_nn _)) ?_
    have hceil : a.denom ≤ (a.denom+99999999)/100000000*100000000 := by omega
    have hq := Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left a.weight hceil)
    unfold value rat budget
    push_cast at hq ⊢
    linarith only [hq]
  simp only [h,ite_false,← sum_div,← mul_sum,← Nat.cast_sum]
  have hu : ∑ i ∈ I, a.units (r i) ≤ a.steps := by
    apply split ha
    intro i _ hi
    have hlt : a.units (r i) < ⌈(((a.steps:ℚ)+1)*a.pay (r i) / budget a.denom)⌉₊ := by
      unfold units at *
      omega
    exact (lt_div_iff₀ (by unfold budget;positivity : 0 < budget a.denom)).mp (Nat.lt_ceil.mp hlt)
  apply (div_le_iff₀ (by positivity : (0:ℚ) < a.steps)).mpr
  have hq := Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left a.weight hu)
  unfold value rat budget
  push_cast at hq ⊢
  linarith only [hq]

end Lot
end Auction
end Iris71.Certificate.Corridor
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
namespace Iris71.Certificate.Corridor.Auction
open Finset Iris71.Dual
namespace Scheme
variable {ι : Type*} {I : Finset ι} {r : ι → Entry} {s : Scheme}

def price (s : Scheme) (upper : ℕ) :=
  s.main * upper * 500000 + (s.lots.map Lot.price).sum
def charge (s : Scheme) (r : Entry) :=
  value s.main*r.Q + (s.lots.map (fun a => a.collect r)).sum
def valid (s : Scheme) (upper limit : ℕ) : Bool :=
  decide (s.price upper = limit) && s.lots.all (fun a => decide (0 < a.denom))

def Covers (s : Scheme) (I : Finset ι) (r : ι → Entry) : Prop :=
  (∀ a ∈ s.lots, a.Full I r) ∧ ∀ i ∈ I, (r i).N ≤ s.charge (r i)

theorem total_lots {l : List Lot}
    (h : ∀ a ∈ l, a.Full I r) (hd : ∀ a ∈ l, 0 < a.denom) :
    ∑ i ∈ I, (l.map (fun a => a.collect (r i))).sum ≤ budget (l.map Lot.price).sum := by
  induction l with
  | nil => simp [budget]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    rw [show budget (a.price+(l.map Lot.price).sum) =
      budget a.price + budget (l.map Lot.price).sum by unfold budget;push_cast;ring]
    exact add_le_add (Lot.total (h a (by simp)) (hd a (by simp)))
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (fun x hx => hd x (List.mem_cons_of_mem _ hx)))

theorem total {upper limit : ℕ} (hs : s.valid upper limit = true) (hc : s.Covers I r)
    (hq : (∑ i ∈ I, (r i).Q) ≤ rat 200 upper) :
    ∑ i ∈ I, (r i).N ≤ budget limit := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
  rw [← hs.1,price]
  apply le_trans (sum_le_sum hc.2)
  unfold charge
  rw [sum_add_distrib,← mul_sum]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hq (Dual.val_nn s.main))
    (total_lots hc.1 hs.2)) ?_
  unfold budget value rat
  push_cast
  exact le_of_eq (by ring)

theorem below {i j : Bin} {limit M E : ℕ} (hs : s.valid i.hi limit = true)
    (hc : s.Covers I r) (hq : (∑ a ∈ I, (r a).Q) ≤ rat 200 i.hi)
    (hf : (Settlement.mkFrame M E i j).safe limit)
    {card : ℕ} (he : (card:ℚ)/Settlement.scale ≤
        (∑ a ∈ I, (r a).N) + (Settlement.mkFrame M E i j).bill) :
    card < 250220000000000000 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := hf
  have hu := total hs hc hq
  apply (Nat.cast_lt (α:=ℚ)).mp
  unfold budget at hu
  unfold Settlement.scale at he
  push_cast
  linarith only [he,hu,hb]
end Scheme
end Iris71.Certificate.Corridor.Auction
end

section
set_option maxRecDepth 28000
set_option maxHeartbeats 3200000
set_option autoImplicit false
namespace Iris71.Certificate.Corridor.Auction
open Settlement
def fees0 (b : Bin) : Scheme :=
  if b.lo = 0 then a0_0 else
  if b.lo = 1900 then a0_1 else
  if b.lo = 3000 then a0_2 else
  if b.lo = 3900 then a0_3 else
  if b.lo = 4500 then a0_4 else
  if b.lo = 4830 then a0_5 else
  if b.lo = 5080 then a0_6 else
  if b.lo = 5250 then a0_7 else
  if b.lo = 5380 then a0_8 else
  if b.lo = 5480 then a0_9 else
  if b.lo = 5570 then a0_10 else
  if b.lo = 5650 then a0_11 else
  if b.lo = 5720 then a0_12 else
  if b.lo = 5780 then a0_13 else
  if b.lo = 5830 then a0_14 else
  if b.lo = 5870 then a0_15 else
  if b.lo = 5910 then a0_16 else
  if b.lo = 5940 then a0_17 else
  if b.lo = 5970 then a0_18 else
  if b.lo = 5987 then a0_19 else
  if b.lo = 6004 then a0_20 else
  if b.lo = 6021 then a0_21 else
  if b.lo = 6038 then a0_22 else
  if b.lo = 6055 then a0_23 else
  if b.lo = 6072 then a0_24 else
  if b.lo = 6089 then a0_25 else
  if b.lo = 6106 then a0_26 else
  if b.lo = 6123 then a0_27 else
  if b.lo = 6140 then a0_28 else
  if b.lo = 6160 then a0_29 else
  if b.lo = 6190 then a0_30 else
  if b.lo = 6220 then a0_31 else
  if b.lo = 6250 then a0_32 else
  if b.lo = 6280 then a0_33 else
  if b.lo = 6300 then a0_34 else
  if b.lo = 6320 then a0_35 else
  if b.lo = 6340 then a0_36 else
  if b.lo = 6360 then a0_37 else
  if b.lo = 6380 then a0_38 else
  if b.lo = 6400 then a0_39 else
  if b.lo = 6420 then a0_40 else
  if b.lo = 6440 then a0_41 else
  if b.lo = 6460 then a0_42 else
  if b.lo = 6480 then a0_43 else
  if b.lo = 6500 then a0_44 else
  if b.lo = 6520 then a0_45 else
  if b.lo = 6545 then a0_46 else
  if b.lo = 6570 then a0_47 else
  if b.lo = 6600 then a0_48 else
  if b.lo = 6630 then a0_49 else
  if b.lo = 6660 then a0_50 else
  if b.lo = 6700 then a0_51 else
  if b.lo = 6760 then a0_52 else
  if b.lo = 6820 then a0_53 else
  if b.lo = 6880 then a0_54 else
  if b.lo = 6920 then a0_55 else
  if b.lo = 6960 then a0_56 else
  if b.lo = 7000 then a0_57 else
  if b.lo = 7100 then a0_58 else
  if b.lo = 7250 then a0_59 else
  if b.lo = 7500 then a0_60 else
  if b.lo = 7800 then a0_61 else
  ⟨0,[]⟩
def fees1 (b : Bin) : Scheme :=
  if b.lo = 0 then a1_0 else
  if b.lo = 2500 then a1_1 else
  if b.lo = 3700 then a1_2 else
  if b.lo = 4500 then a1_3 else
  if b.lo = 5000 then a1_4 else
  if b.lo = 5400 then a1_5 else
  if b.lo = 5700 then a1_6 else
  if b.lo = 6000 then a1_7 else
  if b.lo = 6300 then a1_8 else
  if b.lo = 6600 then a1_9 else
  if b.lo = 6900 then a1_10 else
  if b.lo = 7200 then a1_11 else
  if b.lo = 7500 then a1_12 else
  ⟨0,[]⟩
def fees2 (b : Bin) : Scheme :=
  if b.lo = 0 then a2_0 else
  if b.lo = 2500 then a2_1 else
  if b.lo = 3700 then a2_2 else
  if b.lo = 4500 then a2_3 else
  if b.lo = 5000 then a2_4 else
  if b.lo = 5400 then a2_5 else
  if b.lo = 5700 then a2_6 else
  if b.lo = 6000 then a2_7 else
  if b.lo = 6300 then a2_8 else
  if b.lo = 6600 then a2_9 else
  if b.lo = 6900 then a2_10 else
  ⟨0,[]⟩
def fees3 (b : Bin) : Scheme :=
  if b.lo = 0 then a3_0 else
  if b.lo = 2500 then a3_1 else
  if b.lo = 3700 then a3_2 else
  if b.lo = 4500 then a3_3 else
  if b.lo = 5000 then a3_4 else
  if b.lo = 5400 then a3_5 else
  if b.lo = 5700 then a3_6 else
  if b.lo = 6000 then a3_7 else
  if b.lo = 6300 then a3_8 else
  if b.lo = 6600 then a3_9 else
  if b.lo = 6900 then a3_10 else
  if b.lo = 7200 then a3_11 else
  if b.lo = 7500 then a3_12 else
  ⟨0,[]⟩
def fees4 (_ : Bin) : Scheme := a4_0

def fees (k : ℕ) :=
  match k with
  | 0 => fees0
  | 1 => fees1
  | 2 => fees2
  | 3 => fees3
  | _ => fees4
def ready (k : ℕ) := (lane k).all fun b => (fees k b).valid b.hi (price k b)
theorem verified (k : ℕ) (hk : k ≤ 4) (i : Bin) (hi : i ∈ lane k) :
    (fees k i).valid i.hi (price k i) = true := by
  have h : ready k = true := by interval_cases k <;> decide +kernel
  exact List.all_eq_true.mp h i hi
end Iris71.Certificate.Corridor.Auction
end
section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000
namespace Iris71.Certificate.Corridor.Auction
open Finset Iris71.Dual

/-- Each motion grid bounds *all* moments in the corresponding direction. -/
theorem Lot.of_grid {ι : Type*} {I : Finset ι} {r : ι → Entry} {a : Lot} {T₀ TE : ℚ}
    {n : ℕ} {w ℓ : ℕ → ℚ}
    (grid : Grid I (fun i => coord a.slot (r i)) (fun i => (r i).t) T₀ TE n w ℓ)
    (times : Mass I (fun i => coord a.slot (r i)) (fun i => (r i).t) T₀ TE)
    (cap : ∀ j ≤ n, w j * max 0 (value a.stop-ℓ j) ≤ budget a.denom) :
    a.Full I r := by
  refine ⟨fun i hi => mul_nonneg (times.nonneg i hi) (le_max_left ..),?_⟩
  exact grid.moment times (by unfold budget;positivity) cap

namespace Quote
structure Applies (x : Quote) (r : Entry) : Prop where
  nonneg : 0 ≤ r.N
  late : r.t ≤ value x.time
  child : value x.q * r.N ≤ r.Q
  slope : ∀ j, value (x.rate j) * r.N ≤ coord j r
  base : ∀ j, value (x.one j) ≤ coord j r
  count : value x.size * r.N ≤ 1
variable {x : Quote} {r : Entry} {a : Lot}
theorem time_pay (u : x.Applies r) : value (a.stop-x.time) ≤ max 0 (value a.stop-r.t) := by
  rcases le_total x.time a.stop with h|h
  · rw [value,rat_sub h]
    exact (sub_le_sub_left u.late _).trans (le_max_right ..)
  rw [Nat.sub_eq_zero_of_le h]
  simpa [value,rat] using (le_max_left (0:ℚ) (value a.stop-r.t))

theorem earns (u : x.Applies r) (hd : 0 < a.denom) : x.steps a ≤ a.units r := by
  by_cases hn : x.steps a = 0
  · rw [hn];exact Nat.zero_le _
  have ht : x.steps a*a.denom < x.one a.slot*((a.steps+1)*(a.stop-x.time)) := by
    have hm := Nat.mul_le_mul_right a.denom (min_le_right a.steps
      ((x.one a.slot*((a.steps+1)*(a.stop-x.time))-1)/a.denom))
    have hl := hm.trans (Nat.div_mul_le_self _ _)
    change x.steps a*a.denom ≤ _ at hl
    have hp : 0 < x.steps a*a.denom := Nat.mul_pos (Nat.pos_of_ne_zero hn) hd
    omega
  apply Lot.earns (n:=x.steps a) hd (min_le_left ..)
  have hh : value (x.one a.slot)*value (a.stop-x.time) ≤ a.pay r :=
    mul_le_mul (u.base _) (time_pay u) (Dual.val_nn _) ((Dual.val_nn _).trans (u.base _))
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (a.steps:ℚ)+1))
  have hq := (Nat.cast_lt (α:=ℚ)).mpr ht
  unfold budget value rat
  push_cast [Nat.cast_sub] at hq ⊢
  linarith only [hq]

theorem ordinary (u : x.Applies r) :
    budget (a.weight*(a.stop-x.time)/100000000*x.rate a.slot)*r.N ≤
      value a.weight*a.pay r := by
  have hw := (Nat.cast_le (α:=ℚ)).mpr (Nat.div_mul_le_self (a.weight*(a.stop-x.time)) 100000000)
  have hb : budget (a.weight*(a.stop-x.time)/100000000*x.rate a.slot) ≤
      value a.weight*(value (x.rate a.slot)*value (a.stop-x.time)) := by
    have ha := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℚ) (x.rate a.slot))
    unfold value rat budget
    push_cast at ha ⊢
    linarith only [ha]
  have hx : 0 ≤ coord a.slot r := (Dual.val_nn _).trans (u.base _)
  apply le_trans (mul_le_mul_of_nonneg_right hb u.nonneg)
  rw [mul_assoc,mul_right_comm _ (value (a.stop-x.time))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (u.slope _) (time_pay u) (Dual.val_nn _) hx) (Dual.val_nn _)
end Quote
end Iris71.Certificate.Corridor.Auction
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Iris71.Certificate.Corridor.Auction
open Finset Iris71.Dual
namespace Quote
variable {x : Quote} {r : Entry} {a : Lot} {s : Scheme}

theorem lower (u : x.Applies r) (hd : 0 < a.denom) :
    budget (x.earned a)*r.N ≤ a.collect r := by
  unfold earned Lot.collect
  by_cases h : a.steps = 0
  · simp only [h,ite_true]
    exact ordinary u
  simp only [h,ite_false]
  apply (le_div_iff₀ (by positivity : (0:ℚ) < a.steps)).mpr
  have hw := (Nat.cast_le (α:=ℚ)).mpr (Nat.div_mul_le_self (x.size*a.weight*x.steps a) a.steps)
  have hl : budget (x.size*a.weight*x.steps a/a.steps)*r.N*a.steps ≤
      (value x.size*r.N)*(value a.weight*x.steps a) := by
    have hy := mul_le_mul_of_nonneg_right hw u.nonneg
    unfold value rat budget
    push_cast at hy ⊢
    linarith only [hy]
  apply hl.trans
  apply le_trans (mul_le_mul_of_nonneg_right u.count (mul_nonneg (Dual.val_nn _) (Nat.cast_nonneg _)))
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (earns u hd)) (Dual.val_nn _)

theorem all (u : x.Applies r) {l : List Lot} (hd : ∀ a ∈ l, 0 < a.denom) :
    budget (l.map x.earned).sum*r.N ≤ (l.map (fun a => a.collect r)).sum := by
  induction l with
  | nil => simp [budget]
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    rw [show budget (x.earned a+(l.map x.earned).sum) =
      budget (x.earned a)+budget (l.map x.earned).sum by unfold budget;push_cast;ring,add_mul]
    exact add_le_add (lower u (hd a (by simp))) (ih (fun i hi => hd i (List.mem_cons_of_mem _ hi)))

theorem charge (u : x.Applies r) {upper limit : ℕ} (hs : s.valid upper limit = true)
    (hc : 10000000000000000 ≤ x.score s) : r.N ≤ s.charge r := by
  simp only [Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
  have hb : 1 ≤ budget (x.score s) := by
    unfold budget
    exact (one_le_div (by norm_num : (0:ℚ) < 10000000000000000)).mpr (by exact_mod_cast hc)
  have hp : budget (x.score s) = value s.main*value x.q + budget (s.lots.map x.earned).sum := by
    unfold score budget value rat;push_cast;ring
  rw [hp] at hb
  apply le_trans (le_mul_of_one_le_left u.nonneg hb)
  rw [add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left u.child (Dual.val_nn _)) (all u hs.2)
end Quote
theorem complete {ι : Type*} {I : Finset ι} {r : ι → Entry}
    {i j : Bin} {k M E card : ℕ} (hk : k ≤ 4) (hi : i ∈ Settlement.lane k)
    (hf : (Settlement.mkFrame M E i j).safe (Settlement.price k i))
    (hq : (∑ a ∈ I, (r a).Q) ≤ rat 200 i.hi)
    (hgrid : ∀ a ∈ (fees k i).lots, a.Full I r)
    (hrow : ∀ a ∈ I, ∃ x : Quote, x.Applies (r a) ∧ 10000000000000000 ≤ x.score (fees k i))
    (he : (card:ℚ)/Settlement.scale ≤ (∑ a ∈ I, (r a).N)+(Settlement.mkFrame M E i j).bill) :
    card < 250220000000000000 := by
  have hv := verified k hk i hi
  refine Scheme.below hv ⟨hgrid,?_⟩ hq hf he
  intro a ha
  obtain ⟨_,u,c⟩ := hrow a ha
  exact Quote.charge u hv c
end Iris71.Certificate.Corridor.Auction
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Dual
open scoped Classical
variable {M C G : ℕ} {N : Net Ω (Fin 5)} {E : ℚ} {L : Layers (value M)}
variable {k f : ℕ} {i j : Bin}

/-- A family of child components at the divisor cutoff. The upper time
    limit still belongs to the original motion window. -/
structure Children (N : Net Ω (Fin 5)) (C : ℕ) (i j : Bin) where
  nodes : Finset (Ideal R)
  dim : Ideal R → ℕ
  hours : Ideal R → ℚ
  separate : ∀ a ∈ nodes, ∀ b ∈ nodes, a ≤ b → a = b
  valid : ∀ a ∈ nodes, Child a (dim a)
  later : ∀ a ∈ nodes, Later N C a (dim a) (value 215000) (value j.gap) (value 170000) (hours a)
  nonneg : ∀ a ∈ nodes, 0 ≤ hours a
  stop : ∀ a ∈ nodes, hours a ≤ value (i.stop-215000)

def Children.due (c : Children N C i j) (p : Projection) (E : ℚ) :=
  ∑ a ∈ c.nodes, p.payment E (value 170000) (c.hours a) a (c.dim a)

theorem Children.both (c : Children N C i j)
    (s : Selection N G C E L f (Settlement.lane k) i j) :
    max (c.due firstProjection E) (c.due secondProjection E) < rat 200 i.hi := by
  apply max_lt
  · exact s.located.payment (Or.inl rfl) s.survey.left s.survey.weights s.survey.scale
      c.separate c.valid c.later c.nonneg c.stop
  exact s.located.payment (Or.inr rfl) s.survey.right s.survey.weights s.survey.scale
    c.separate c.valid c.later c.nonneg c.stop

def GridBound {ι : Type} (I : Finset ι) (r : ι → Entry) (a : Lot) :=
  ∃ (n : ℕ) (w ℓ : ℕ → ℚ) (lo hi : ℚ),
    Grid I (fun b => coord a.slot (r b)) (fun b => (r b).t) lo hi n w ℓ ∧
    Mass I (fun b => coord a.slot (r b)) (fun b => (r b).t) lo hi ∧
    ∀ b ≤ n, w b * max 0 (value a.stop-ℓ b) ≤ budget a.denom

/-- The remaining geometric and numerical input for the selected pair of windows. -/
structure Ledger (N : Net Ω (Fin 5)) (C M slope k : ℕ) (E : ℚ) (i j : Bin) (card : ℕ) where
  children : Children N C i j
  roots : Finset (Ideal R)
  row : Ideal R → Entry
  credit : (∑ a ∈ roots, (row a).Q) ≤ children.due firstProjection E
  grid : ∀ a ∈ (fees k i).lots, GridBound roots row a
  quotes : ∀ a ∈ roots, ∃ x : Quote, x.Applies (row a) ∧ 10000000000000000 ≤ x.score (fees k i)
  loss : (card:ℚ)/Settlement.scale ≤ (∑ a ∈ roots, (row a).N)+(Settlement.mkFrame M slope i j).bill

theorem Ledger.bound {slope card : ℕ} (a : Ledger N C M slope k E i j card) (hk : k ≤ 4)
    (s : Selection N G C E L f (Settlement.lane k) i j)
    (hf : (Settlement.mkFrame M slope i j).safe (Settlement.price k i)) :
    card < 250220000000000000 := by
  have hq := (max_lt_iff.mp (a.children.both s)).1
  refine complete hk s.located.row hf (a.credit.trans hq.le) ?_ a.quotes a.loss
  intro b hb
  obtain ⟨n,w,ℓ,lo,hi,hg,hm,hc⟩ := a.grid b hb
  exact Lot.of_grid hg hm hc
end Iris71.Certificate.Corridor.Auction
end
end
