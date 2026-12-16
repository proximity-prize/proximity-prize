import ProximityPrize.SubmissionLower.MiddleHistoryData6990
import ProximityPrize.SubmissionLower.MiddleRates6990

/- Integer payment schedule for the six-class opening, adapted from
   gunjoh001's Apache-2.0 Permit80 and the campaign math_6_cert receipt. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 23000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.MiddleTickets6990
noncomputable section

open Finset
open K1 (I K)
open K1_14 (Shape Jet)
open K1_14_1 (CRTLift PoleData MarkResidues nodeL)
open K1_14_2 (Ambient)
open K1_14_2_2 (Active Fits RowCaps dot mass sectionDegree)
open K1_14_2_2_2 (length_le_mass)
open Lower6960.Far6978RescueGeometry (Model Family)
open _root_.Band78A1.Early80 (Vec add dom)
open WideRows6990 (Rows Initial shape helperIndex helperShape history RatedAt ratedCheck rateCheck rated_sound)
open WideData (terminalShape)
open scoped Classical

def index (i : Fin 6) : Option (Fin 5) := if h : i.val < 5 then some ⟨i.val,h⟩ else none
def menu (i : Fin 6) : Vec := Opening6990.menu (index i)
def sectionCap (i : Fin 6) : Vec := Opening6990.sectionCap (index i)

def rankCredit : Vec := ![0,1,24577357084,0]
def dualCredit : Vec := ![2277429271804,87692362301,6896029551,653878078]
def retainedCredit : Vec := ![5000000000000,1490000000000,0,0]
def rankCap : Vec := ![0,68898,308403,0]
def dualCap : Vec := ![3020,39688,177550,1035771]

def extraCredit (i : Fin 25) : Vec :=
  match i.val with
  | 0 => ![1997447112,0,0,0]
  | 6 => ![614577126421,46355624157,4105024582,0]
  | 8 => ![4425159621640,199443847585,25873623175,1175931376]
  | 11 => ![65076127819,0,1042322626,0]
  | 20 => ![0,610457794558,127638298587,1371615224]
  | 21 => ![17385147081940,4264863422,270661761,0]
  | 22 => ![31512504785807,0,0,0]
  | 23 => ![3477011281491,601985503316,17307640792,0]
  | 24 => ![37191979836603,35604817559,0,0]
  | _ => fun _ => 0

def accrued (n : Fin 25) : Vec :=
  fun k => ∑ i : Fin 25, if i.val ≤ n.val then extraCredit i k else 0

def class2Credit : Vec := ![123767015575,0,809169979,0]

def creditFor (c : Fin 6) (n : Fin 25) : Vec :=
  add (menu c) (add (accrued n)
    (if c.val < 2 then dualCredit else if c = 2 then class2Credit else fun _ => 0))

def smallDual (c : Fin 6) : Vec :=
  if c.val < 2 then dualCap else sectionCap c

def fullCap (c : Fin 6) (n : Fin 25) : Vec :=
  fun k => min (sectionCap c k) (min (smallDual c k) (history n k))

def clip (c : Fin 6) (n : Fin 25) : Vec :=
  if h : 22 ≤ n.val then
    fun k => if k = 0 then
      min (fullCap c n 0) (WideLate6990.stageCap ⟨n.val-22, by have := n.isLt; omega⟩)
      else fullCap c n k
  else fullCap c n

abbrev envelope : Shape := ⟨0,5105,1121,349929⟩

def mainShape (n : Fin 25) : Shape :=
  if h : n.val < 23 then shape (.inl ⟨n.val+1,by omega⟩)
  else if n.val = 23 then envelope else terminalShape

def helperCutter (n : Fin 25) : Shape :=
  if h : n.val < 23 then helperShape (helperIndex (.inl ⟨n.val+1,by omega⟩))
  else mainShape n

def alternativeShape (n : Fin 25) : Shape :=
  if h : 22 ≤ n.val then (WideLate6990.auxiliary ⟨n.val-22,by have := n.isLt; omega⟩).shape
  else mainShape n

theorem charge_accrued (n i : Fin 25) (k : Fin 4) (le : i.val ≤ n.val) :
    extraCredit i k ≤ accrued n k := by
  unfold accrued
  simpa only [if_pos le] using (single_le_sum (fun (j : Fin 25) _ =>
    Nat.zero_le (if j.val ≤ n.val then extraCredit j k else 0)) (mem_univ i))

def tickets : Fin 6 → Fin 25 → ℕ × ℕ × ℕ × ℕ :=
  ![
    ![⟨26305018,15617242,118584718,3312718⟩, ⟨26959554,15233420,118584718,3312718⟩, ⟨26305018,15617242,118584718,3312718⟩, ⟨27250830,15067869,118584718,3312718⟩, ⟨29092578,14102626,118584718,3312718⟩,
      ⟨43660014,9330792,118584718,3312718⟩, ⟨26305018,15617242,94242881,4213649⟩, ⟨48555796,8371621,94242881,4213649⟩, ⟨26305018,15617242,41413456,9849488⟩, ⟨26305018,15617242,41413456,9849488⟩,
      ⟨32798148,12486700,52798918,7680403⟩, ⟨26305018,15617242,113911489,3452290⟩, ⟨26305018,15617242,113911489,3452290⟩, ⟨26305018,15617242,113911489,3452290⟩, ⟨26305018,15617242,52798918,7680403⟩,
      ⟨26305018,15617242,113911489,3452290⟩, ⟨26305018,15617242,113911489,3452290⟩, ⟨26305018,15617242,113911489,3452290⟩, ⟨26305018,15617242,52798918,7680403⟩, ⟨68428364,5884106,113911489,3452290⟩,
      ⟨58506504,6911020,62619978,6447033⟩, ⟨117301710,3348688,154843114,2493618⟩, ⟨96259285,4124544,145593003,2655049⟩, ⟨170282389,2236171,170282389,2236171⟩, ⟨186114948,2043896,186114948,2043896⟩],
    ![⟨26305018,15617242,118584718,3312718⟩, ⟨26959554,15233420,118584718,3312718⟩, ⟨26305018,15617242,118584718,3312718⟩, ⟨27250830,15067869,118584718,3312718⟩, ⟨29092578,14102626,118584718,3312718⟩,
      ⟨43660014,9330792,118584718,3312718⟩, ⟨26305018,15617242,94242881,4213649⟩, ⟨48555796,8371621,94242881,4213649⟩, ⟨26305018,15617242,41413456,9849488⟩, ⟨26305018,15617242,41413456,9849488⟩,
      ⟨32798148,12486700,52798918,7680403⟩, ⟨26305018,15617242,113911489,3452290⟩, ⟨26305018,15617242,113911489,3452290⟩, ⟨26305018,15617242,113911489,3452290⟩, ⟨26305018,15617242,52798918,7680403⟩,
      ⟨26305018,15617242,113911489,3452290⟩, ⟨26305018,15617242,113911489,3452290⟩, ⟨26305018,15617242,113911489,3452290⟩, ⟨26305018,15617242,52798918,7680403⟩, ⟨68428364,5884106,113911489,3452290⟩,
      ⟨58506504,6911020,62619978,6447033⟩, ⟨117301710,3348688,154843114,2493618⟩, ⟨96259285,4124544,145593003,2655049⟩, ⟨170282389,2236171,170282389,2236171⟩, ⟨186048798,2044696,186048798,2044696⟩],
    ![⟨26305018,15617242,102904256,3843272⟩, ⟨26305018,15617242,102904256,3843272⟩, ⟨26305018,15617242,102904256,3843272⟩, ⟨26305018,15617242,102904256,3843272⟩, ⟨26305018,15617242,102904256,3843272⟩,
      ⟨34774444,11766699,102904256,3843272⟩, ⟨26305018,15617242,83421752,4792757⟩, ⟨41000808,9949752,83421752,4792757⟩, ⟨26305018,15617242,41413456,9849488⟩, ⟨26305018,15617242,41413456,9849488⟩,
      ⟨32798148,12486700,52798918,7680403⟩, ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,52798918,7680403⟩,
      ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,52798918,7680403⟩, ⟨68428364,5884106,112211900,3511463⟩,
      ⟨58506504,6911020,62619978,6447033⟩, ⟨117301710,3348688,154843098,2493619⟩, ⟨96259285,4124544,145593003,2655049⟩, ⟨170282389,2236171,170282389,2236171⟩, ⟨183819085,2071662,183819085,2071662⟩],
    ![⟨26305018,15617242,98554078,4027409⟩, ⟨26305018,15617242,98554078,4027409⟩, ⟨26305018,15617242,98554078,4027409⟩, ⟨26305018,15617242,98554078,4027409⟩, ⟨26305018,15617242,98554078,4027409⟩,
      ⟨35499238,11521782,98554078,4027409⟩, ⟨26305018,15617242,88089490,4524852⟩, ⟨44036602,9248118,88089490,4524852⟩, ⟨26305018,15617242,41413456,9849488⟩, ⟨26305018,15617242,41413456,9849488⟩,
      ⟨32798148,12486700,52798918,7680403⟩, ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,52798918,7680403⟩,
      ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,52798918,7680403⟩, ⟨68428364,5884106,112211900,3511463⟩,
      ⟨58506504,6911020,62619978,6447033⟩, ⟨117301710,3348688,154843098,2493619⟩, ⟨96259285,4124544,145593003,2655049⟩, ⟨170282389,2236171,170282389,2236171⟩, ⟨183952528,2070048,183952528,2070048⟩],
    ![⟨26305018,15617242,92544654,4299535⟩, ⟨26305018,15617242,92544654,4299535⟩, ⟨26305018,15617242,92544654,4299535⟩, ⟨26305018,15617242,92544654,4299535⟩, ⟨26305018,15617242,92544654,4299535⟩,
      ⟨37428471,10917635,92544654,4299535⟩, ⟨26305018,15617242,94060217,4222887⟩, ⟨48101164,8450429,94060217,4222887⟩, ⟨26305018,15617242,41413456,9849488⟩, ⟨26305018,15617242,41413456,9849488⟩,
      ⟨32798148,12486700,52798918,7680403⟩, ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,52798918,7680403⟩,
      ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,52798918,7680403⟩, ⟨68428364,5884106,112211900,3511463⟩,
      ⟨58506504,6911020,62619978,6447033⟩, ⟨117301710,3348688,154843098,2493619⟩, ⟨96259285,4124544,145593003,2655049⟩, ⟨170282389,2236171,170282389,2236171⟩, ⟨183819085,2071662,183819085,2071662⟩],
    ![⟨26305018,15617242,91239626,4365536⟩, ⟨26305018,15617242,91239626,4365536⟩, ⟨26305018,15617242,91239626,4365536⟩, ⟨26305018,15617242,91239626,4365536⟩, ⟨26305018,15617242,91239626,4365536⟩,
      ⟨41039573,9940333,91239626,4365536⟩, ⟨26305018,15617242,94242881,4213649⟩, ⟨48555796,8371621,94242881,4213649⟩, ⟨26305018,15617242,41413456,9849488⟩, ⟨26305018,15617242,41413456,9849488⟩,
      ⟨32798148,12486700,52798918,7680403⟩, ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,52798918,7680403⟩,
      ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,112211900,3511463⟩, ⟨26305018,15617242,52798918,7680403⟩, ⟨68428364,5884106,112211900,3511463⟩,
      ⟨58506504,6911020,62619978,6447033⟩, ⟨117301710,3348688,154843098,2493619⟩, ⟨96259285,4124544,145593003,2655049⟩, ⟨170282389,2236171,170282389,2236171⟩, ⟨183819085,2071662,183819085,2071662⟩]]

private theorem rate0 : rateCheck 26305018 15617242 := by decide +kernel
private theorem rate1 : rateCheck 26959554 15233420 := by decide +kernel
private theorem rate2 : rateCheck 27250830 15067869 := by decide +kernel
private theorem rate3 : rateCheck 29092578 14102626 := by decide +kernel
private theorem rate4 : rateCheck 32798148 12486700 := by decide +kernel
private theorem rate5 : rateCheck 34774444 11766699 := by decide +kernel
private theorem rate6 : rateCheck 35499238 11521782 := by decide +kernel
private theorem rate7 : rateCheck 37428471 10917635 := by decide +kernel
private theorem rate8 : rateCheck 41000808 9949752 := by decide +kernel
private theorem rate9 : rateCheck 41039573 9940333 := by decide +kernel
private theorem rate10 : rateCheck 41413456 9849488 := by decide +kernel
private theorem rate11 : rateCheck 43660014 9330792 := by decide +kernel
private theorem rate12 : rateCheck 44036602 9248118 := by decide +kernel
private theorem rate13 : rateCheck 48101164 8450429 := by decide +kernel
private theorem rate14 : rateCheck 48555796 8371621 := by decide +kernel
private theorem rate15 : rateCheck 52798918 7680403 := by decide +kernel
private theorem rate16 : rateCheck 58506504 6911020 := by decide +kernel
private theorem rate17 : rateCheck 62619978 6447033 := by decide +kernel
private theorem rate18 : rateCheck 68428364 5884106 := by decide +kernel
private theorem rate19 : rateCheck 83421752 4792757 := by decide +kernel
private theorem rate20 : rateCheck 88089490 4524852 := by decide +kernel
private theorem rate21 : rateCheck 91239626 4365536 := by decide +kernel
private theorem rate22 : rateCheck 92544654 4299535 := by decide +kernel
private theorem rate23 : rateCheck 94060217 4222887 := by decide +kernel
private theorem rate24 : rateCheck 94242881 4213649 := by decide +kernel
private theorem rate25 : rateCheck 96259285 4124544 := by decide +kernel
private theorem rate26 : rateCheck 98554078 4027409 := by decide +kernel
private theorem rate27 : rateCheck 102904256 3843272 := by decide +kernel
private theorem rate28 : rateCheck 112211900 3511463 := by decide +kernel
private theorem rate29 : rateCheck 113911489 3452290 := by decide +kernel
private theorem rate30 : rateCheck 117301710 3348688 := by decide +kernel
private theorem rate31 : rateCheck 118584718 3312718 := by decide +kernel
private theorem rate32 : rateCheck 145593003 2655049 := by decide +kernel
private theorem rate33 : rateCheck 154843098 2493619 := by decide +kernel
private theorem rate34 : rateCheck 154843114 2493618 := by decide +kernel
private theorem rate35 : rateCheck 170282389 2236171 := by decide +kernel
private theorem rate36 : rateCheck 183819085 2071662 := by decide +kernel
private theorem rate37 : rateCheck 183952528 2070048 := by decide +kernel
private theorem rate38 : rateCheck 186048798 2044696 := by decide +kernel
private theorem rate39 : rateCheck 186114948 2043896 := by decide +kernel

private theorem source_rates (c : Fin 6) (i : Fin 25) :
    rateCheck (tickets c i).1 (tickets c i).2.1 ∧
    rateCheck (tickets c i).2.2.1 (tickets c i).2.2.2 := by
  fin_cases c <;> fin_cases i <;> constructor <;> first
    | exact rate0
    | exact rate1
    | exact rate2
    | exact rate3
    | exact rate4
    | exact rate5
    | exact rate6
    | exact rate7
    | exact rate8
    | exact rate9
    | exact rate10
    | exact rate11
    | exact rate12
    | exact rate13
    | exact rate14
    | exact rate15
    | exact rate16
    | exact rate17
    | exact rate18
    | exact rate19
    | exact rate20
    | exact rate21
    | exact rate22
    | exact rate23
    | exact rate24
    | exact rate25
    | exact rate26
    | exact rate27
    | exact rate28
    | exact rate29
    | exact rate30
    | exact rate31
    | exact rate32
    | exact rate33
    | exact rate34
    | exact rate35
    | exact rate36
    | exact rate37
    | exact rate38
    | exact rate39

theorem main_ticket (c : Fin 6) (i : Fin 25) :
    RatedAt (mainShape i) (clip c i) (creditFor c i) (tickets c i).1 (tickets c i).2.1 := by
  apply rated_sound (source_rates c i).1
  fin_cases c <;> fin_cases i <;> decide +kernel

theorem helper_ticket (c : Fin 6) (i : Fin 25) :
    RatedAt (helperCutter i) (clip c i) (creditFor c i)
      (tickets c i).2.2.1 (tickets c i).2.2.2 := by
  apply rated_sound (source_rates c i).2
  fin_cases c <;> fin_cases i <;> decide +kernel

theorem late_ticket (c : Fin 6) (i : Fin 25) (late : 22 ≤ i.val) :
    RatedAt (alternativeShape i) (fullCap c i) (creditFor c i)
      (tickets c i).1 (tickets c i).2.1 := by
  apply rated_sound (source_rates c i).1
  fin_cases c <;> fin_cases i <;> first | exact (by omega) | decide +kernel

theorem main_slope (i : Fin 25) : (mainShape i).J ≤ (mainShape i).B := by
  fin_cases i <;> decide +kernel

theorem helper_slope (i : Fin 25) : (helperCutter i).J ≤ (helperCutter i).B := by
  fin_cases i <;> decide +kernel

theorem alternative_slope (i : Fin 25) : (alternativeShape i).J ≤ (alternativeShape i).B := by
  fin_cases i <;> decide +kernel

theorem retained_paid (c : Fin 6) : dom retainedCredit (creditFor c 24) := by
  fin_cases c <;> intro k <;> fin_cases k <;> decide +kernel

theorem bill_class2 : dot class2Credit (sectionCap 2) = 467811579182788 := by decide +kernel

theorem bill_rank : dot rankCredit rankCap = 7579730656845750 := by decide +kernel
theorem bill_dual : dot dualCredit dualCap = 12259828873358356 := by decide +kernel
abbrev historyBill : ℕ := 62967922728710260

theorem bill_history : (∑ i : Fin 25, dot (extraCredit i) (history i)) = historyBill := by
  decide +kernel

#print axioms main_ticket
#print axioms helper_ticket
#print axioms late_ticket
#print axioms retained_paid
#print axioms bill_history

end
end Koala6978.Band78A1.MiddleTickets6990
