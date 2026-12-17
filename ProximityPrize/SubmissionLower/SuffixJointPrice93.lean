/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixOpenRows93
import ProximityPrize.SubmissionLower.Basis91
import ProximityPrize.SubmissionLower.Layer89Data

/-!
Joint grade bounds for products retained at the last four opening prices.
The physical rank test and split projection come from gunjoh001's
Apache-2.0 submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e. The sparse
new probes and price coefficients are in math_6_cert.txt.
-/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.SuffixJointPrice93
noncomputable section

open Finset Polynomial
open K1 (I p)
open K1_14 (Jet L Shape)
open K1_14_1 (CRTLift PoleData)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open P1_7_4_1 (own_J_le_B caps_iff)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2 (ordinaryBudget)
open GateMath93 (Check93 cover93 request93)
open Layer89 (Above Force Point Tail grade)
open Lower6960.HelperSource (WidthGuard cutoffCount)
open Research6969.PhysicalWindow (Cover)
open _root_.Band78A1.Early80 (Trip mul3)
open scoped Classical Polynomial

def stage (i : Fin 4) : Fin 5 := ⟨i.val + 1, by have := i.isLt; omega⟩
abbrev bank (i : Fin 4) := SuffixClassData93.bank (stage i)
abbrev side (i : Fin 4) := SuffixClassData93.side (stage i)
def cap : Fin 4 → Point :=
  ![⟨26,6,259⟩,⟨17,4,142⟩,⟨11,2,132⟩,⟨9,2,132⟩]

private def probeBox (i : Fin 4) (q : Point) : ℕ × ℕ :=
  match i with
  | ⟨0, _⟩ =>
    if q.b = 18 ∧ q.j = 0 ∧ q.u = 163 then (2223,2223) else
    if q.b = 21 ∧ q.j = 0 ∧ q.u = 121 then (2223,2223) else
    if q.b = 3 ∧ q.j = 3 ∧ q.u = 206 then (2442,2442) else
    if q.b = 4 ∧ q.j = 4 ∧ q.u = 175 then (2223,2223) else
    if q.b = 17 ∧ q.j = 4 ∧ q.u = 73 then (2223,2223) else
    if q.b = 19 ∧ q.j = 4 ∧ q.u = 46 then (2213,2213) else
    if q.b = 5 ∧ q.j = 5 ∧ q.u = 123 then (2223,2223) else
    if q.b = 13 ∧ q.j = 5 ∧ q.u = 60 then (2223,2223) else
    if q.b = 15 ∧ q.j = 5 ∧ q.u = 39 then (2213,2213) else
    if q.b = 6 ∧ q.j = 6 ∧ q.u = 48 then (2213,2213) else
    if q.b = 9 ∧ q.j = 0 ∧ q.u = 229 then (2213,2213) else
    if q.b = 12 ∧ q.j = 0 ∧ q.u = 213 then (2213,2213) else
    if q.b = 14 ∧ q.j = 0 ∧ q.u = 200 then (2213,2213) else
    if q.b = 16 ∧ q.j = 0 ∧ q.u = 183 then (2223,2223) else
    if q.b = 17 ∧ q.j = 0 ∧ q.u = 174 then (2213,2213) else
    if q.b = 19 ∧ q.j = 0 ∧ q.u = 150 then (2213,2213) else
    if q.b = 20 ∧ q.j = 0 ∧ q.u = 136 then (2213,2213) else
    if q.b = 23 ∧ q.j = 0 ∧ q.u = 86 then (2213,2213) else
    if q.b = 26 ∧ q.j = 0 ∧ q.u = 24 then (2213,2213) else
    if q.b = 12 ∧ q.j = 3 ∧ q.u = 159 then (2213,2213) else
    if q.b = 16 ∧ q.j = 3 ∧ q.u = 123 then (2213,2213) else
    if q.b = 19 ∧ q.j = 3 ∧ q.u = 84 then (2213,2213) else
    if q.b = 22 ∧ q.j = 3 ∧ q.u = 33 then (2213,2213) else
    if q.b = 9 ∧ q.j = 4 ∧ q.u = 146 then (2213,2213) else
    if q.b = 12 ∧ q.j = 4 ∧ q.u = 124 then (2213,2213) else
    if q.b = 13 ∧ q.j = 4 ∧ q.u = 115 then (2213,2213) else
    if q.b = 15 ∧ q.j = 4 ∧ q.u = 96 then (2213,2213) else
    if q.b = 16 ∧ q.j = 4 ∧ q.u = 85 then (2213,2213) else
    if q.b = 18 ∧ q.j = 4 ∧ q.u = 60 then (2213,2213) else
    if q.b = 20 ∧ q.j = 4 ∧ q.u = 30 then (2213,2213) else
    if q.b = 21 ∧ q.j = 4 ∧ q.u = 13 then (2213,2213) else
    if q.b = 9 ∧ q.j = 5 ∧ q.u = 94 then (2213,2213) else
    if q.b = 12 ∧ q.j = 5 ∧ q.u = 69 then (2213,2213) else
    if q.b = 14 ∧ q.j = 5 ∧ q.u = 50 then (2213,2213) else
    if q.b = 16 ∧ q.j = 5 ∧ q.u = 28 then (2213,2213) else
    if q.b = 17 ∧ q.j = 5 ∧ q.u = 16 then (2213,2213) else
    if q.b = 18 ∧ q.j = 5 ∧ q.u = 3 then (2213,2213) else
    if q.b = 10 ∧ q.j = 6 ∧ q.u = 14 then (2213,2213) else
    if q.b = 15 ∧ q.j = 0 ∧ q.u = 192 then (2442,2442) else
    if q.b = 24 ∧ q.j = 3 ∧ q.u = 1 then (2223,2223) else
    if q.b = 22 ∧ q.j = 4 ∧ q.u = 1 then (2223,2223) else
    if q.b = 19 ∧ q.j = 5 ∧ q.u = 1 then (2223,2223) else
    if q.b = 12 ∧ q.j = 6 ∧ q.u = 1 then (2223,2223) else
    (side i,side i)
  | ⟨1, _⟩ =>
    if q.b = 14 ∧ q.j = 0 ∧ q.u = 67 then (2695,2695) else
    if q.b = 15 ∧ q.j = 0 ∧ q.u = 53 then (2684,2684) else
    if q.b = 17 ∧ q.j = 0 ∧ q.u = 20 then (2684,2684) else
    if q.b = 13 ∧ q.j = 3 ∧ q.u = 8 then (2684,2684) else
    if q.b = 11 ∧ q.j = 0 ∧ q.u = 99 then (2960,2960) else
    if q.b = 16 ∧ q.j = 0 ∧ q.u = 38 then (2695,2695) else
    if q.b = 3 ∧ q.j = 3 ∧ q.u = 85 then (2695,2695) else
    if q.b = 4 ∧ q.j = 4 ∧ q.u = 28 then (2695,2695) else
    if q.b = 7 ∧ q.j = 4 ∧ q.u = 7 then (2684,2695) else
    if q.b = 10 ∧ q.j = 0 ∧ q.u = 107 then (2684,2684) else
    if q.b = 13 ∧ q.j = 0 ∧ q.u = 80 then (2684,2684) else
    if q.b = 10 ∧ q.j = 3 ∧ q.u = 40 then (2684,2684) else
    if q.b = 11 ∧ q.j = 3 ∧ q.u = 31 then (2684,2684) else
    if q.b = 14 ∧ q.j = 3 ∧ q.u = 1 then (2695,2695) else
    if q.b = 8 ∧ q.j = 4 ∧ q.u = 1 then (2695,2695) else
    if q.b = 16 ∧ q.j = 2 ∧ q.u = 1 then (2684,2684) else
    (side i,side i)
  | ⟨2, _⟩ =>
    if q.b = 6 ∧ q.j = 2 ∧ q.u = 36 then (5268,5268) else
    if q.b = 9 ∧ q.j = 0 ∧ q.u = 64 then (5788,5788) else
    if q.b = 10 ∧ q.j = 0 ∧ q.u = 42 then (5268,5268) else
    if q.b = 11 ∧ q.j = 0 ∧ q.u = 15 then (5247,5268) else
    if q.b = 2 ∧ q.j = 2 ∧ q.u = 75 then (6382,6382) else
    if q.b = 8 ∧ q.j = 0 ∧ q.u = 82 then (5247,5247) else
    if q.b = 5 ∧ q.j = 2 ∧ q.u = 48 then (5247,5247) else
    if q.b = 7 ∧ q.j = 2 ∧ q.u = 23 then (5247,5247) else
    if q.b = 8 ∧ q.j = 2 ∧ q.u = 7 then (5247,5247) else
    if q.b = 3 ∧ q.j = 2 ∧ q.u = 69 then (5788,6382) else
    if q.b = 6 ∧ q.j = 0 ∧ q.u = 93 then (1632,6530) else
    if q.b = 9 ∧ q.j = 2 ∧ q.u = 1 then (5268,5268) else
    (side i,side i)
  | _ =>
    if q.b = 8 ∧ q.j = 0 ∧ q.u = 51 then (10016,11004) else
    if q.b = 9 ∧ q.j = 0 ∧ q.u = 13 then (9975,10016) else
    if q.b = 2 ∧ q.j = 2 ∧ q.u = 35 then (10016,10016) else
    if q.b = 3 ∧ q.j = 2 ∧ q.u = 20 then (10016,10016) else
    if q.b = 4 ∧ q.j = 2 ∧ q.u = 3 then (9975,9975) else
    if q.b = 7 ∧ q.j = 0 ∧ q.u = 76 then (2116,13120) else
    if q.b = 9 ∧ q.j = 1 ∧ q.u = 1 then (11004,11004) else
    if q.b = 5 ∧ q.j = 2 ∧ q.u = 1 then (11004,11004) else
    if q.b = 6 ∧ q.j = 0 ∧ q.u = 100 then (3103,13120) else
    (side i,side i)

private def probeY (i : Fin 4) (q : Point) : ℕ := min (probeBox i q).2 (side i)
private def probeX (i : Fin 4) (q : Point) : ℕ := min (probeBox i q).1 (probeY i q)

def Probe (i : Fin 4) (q : Point) : Prop :=
  Tail (request93 (bank i) 0 q.b q.j q.u) ∧ ∃ ends,
    Cover (Check93 (request93 (bank i) 0 q.b q.j q.u) (probeX i q) (probeY i q)) 2669 2412 ends

def points : Fin 4 → List Point :=
  ![[⟨18,0,163⟩,⟨21,0,121⟩,⟨3,3,206⟩,⟨4,4,175⟩,⟨17,4,73⟩,⟨19,4,46⟩,⟨5,5,123⟩,⟨13,5,60⟩,⟨15,5,39⟩,⟨6,6,48⟩,⟨9,0,229⟩,⟨12,0,213⟩,⟨14,0,200⟩,⟨16,0,183⟩,⟨17,0,174⟩,⟨19,0,150⟩,⟨20,0,136⟩,⟨23,0,86⟩,⟨26,0,24⟩,⟨12,3,159⟩,⟨16,3,123⟩,⟨19,3,84⟩,⟨22,3,33⟩,⟨9,4,146⟩,⟨12,4,124⟩,⟨13,4,115⟩,⟨15,4,96⟩,⟨16,4,85⟩,⟨18,4,60⟩,⟨20,4,30⟩,⟨21,4,13⟩,⟨9,5,94⟩,⟨12,5,69⟩,⟨14,5,50⟩,⟨16,5,28⟩,⟨17,5,16⟩,⟨18,5,3⟩,⟨10,6,14⟩,⟨15,0,192⟩,⟨24,3,1⟩,⟨22,4,1⟩,⟨19,5,1⟩,⟨12,6,1⟩],[⟨14,0,67⟩,⟨15,0,53⟩,⟨17,0,20⟩,⟨13,3,8⟩,⟨11,0,99⟩,⟨16,0,38⟩,⟨3,3,85⟩,⟨4,4,28⟩,⟨7,4,7⟩,⟨10,0,107⟩,⟨13,0,80⟩,⟨10,3,40⟩,⟨11,3,31⟩,⟨14,3,1⟩,⟨8,4,1⟩,⟨16,2,1⟩],[⟨6,2,36⟩,⟨9,0,64⟩,⟨10,0,42⟩,⟨11,0,15⟩,⟨2,2,75⟩,⟨8,0,82⟩,⟨5,2,48⟩,⟨7,2,23⟩,⟨8,2,7⟩,⟨3,2,69⟩,⟨6,0,93⟩,⟨9,2,1⟩],[⟨8,0,51⟩,⟨9,0,13⟩,⟨2,2,35⟩,⟨3,2,20⟩,⟨4,2,3⟩,⟨7,0,76⟩,⟨9,1,1⟩,⟨5,2,1⟩,⟨6,0,100⟩]]

private theorem checks (i : Fin 4) (q : Point) (mem : q ∈ points i) :
    Probe i q := by
  fin_cases i
  · change q ∈ [⟨18,0,163⟩,⟨21,0,121⟩,⟨3,3,206⟩,⟨4,4,175⟩,⟨17,4,73⟩,⟨19,4,46⟩,⟨5,5,123⟩,⟨13,5,60⟩,⟨15,5,39⟩,⟨6,6,48⟩,⟨9,0,229⟩,⟨12,0,213⟩,⟨14,0,200⟩,⟨16,0,183⟩,⟨17,0,174⟩,⟨19,0,150⟩,⟨20,0,136⟩,⟨23,0,86⟩,⟨26,0,24⟩,⟨12,3,159⟩,⟨16,3,123⟩,⟨19,3,84⟩,⟨22,3,33⟩,⟨9,4,146⟩,⟨12,4,124⟩,⟨13,4,115⟩,⟨15,4,96⟩,⟨16,4,85⟩,⟨18,4,60⟩,⟨20,4,30⟩,⟨21,4,13⟩,⟨9,5,94⟩,⟨12,5,69⟩,⟨14,5,50⟩,⟨16,5,28⟩,⟨17,5,16⟩,⟨18,5,3⟩,⟨10,6,14⟩,⟨15,0,192⟩,⟨24,3,1⟩,⟨22,4,1⟩,⟨19,5,1⟩,⟨12,6,1⟩] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_0⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_1⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_2⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_3⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_4⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_5⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_6⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_7⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_8⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_9⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_10⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_11⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_12⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_13⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_14⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_15⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_16⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_17⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_18⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_19⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_20⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_21⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_22⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_23⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_24⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_25⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_26⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_27⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_28⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_29⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_30⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_31⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_32⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_33⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_34⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_35⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_36⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_37⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_38⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_39⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_40⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_41⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint0_42⟩
  · change q ∈ [⟨14,0,67⟩,⟨15,0,53⟩,⟨17,0,20⟩,⟨13,3,8⟩,⟨11,0,99⟩,⟨16,0,38⟩,⟨3,3,85⟩,⟨4,4,28⟩,⟨7,4,7⟩,⟨10,0,107⟩,⟨13,0,80⟩,⟨10,3,40⟩,⟨11,3,31⟩,⟨14,3,1⟩,⟨8,4,1⟩,⟨16,2,1⟩] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint1_0⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint1_1⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint1_2⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint1_3⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint1_4⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint1_5⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint1_6⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint1_7⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint1_8⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint1_9⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint1_10⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint1_11⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint1_12⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint1_13⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint1_14⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint1_15⟩
  · change q ∈ [⟨6,2,36⟩,⟨9,0,64⟩,⟨10,0,42⟩,⟨11,0,15⟩,⟨2,2,75⟩,⟨8,0,82⟩,⟨5,2,48⟩,⟨7,2,23⟩,⟨8,2,7⟩,⟨3,2,69⟩,⟨6,0,93⟩,⟨9,2,1⟩] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint2_0⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint2_1⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint2_2⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint2_3⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint2_4⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint2_5⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint2_6⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint2_7⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint2_8⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint2_9⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint2_10⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint2_11⟩
  · change q ∈ [⟨8,0,51⟩,⟨9,0,13⟩,⟨2,2,35⟩,⟨3,2,20⟩,⟨4,2,3⟩,⟨7,0,76⟩,⟨9,1,1⟩,⟨5,2,1⟩,⟨6,0,100⟩] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint3_0⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint3_1⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint3_2⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint3_3⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint3_4⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint3_5⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint3_6⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint3_7⟩
    · exact ⟨by decide, _, SuffixOpeningReceipts93.joint3_8⟩

def coeff : Fin 4 → Trip :=
  ![![285988073528578,1288435401574937,21221068737642],![124150922551237,759976964335497,5800931322287],![160209965915601,1378815410065737,10013122865741],![383762526882922,2348055513887664,14308386015862]]

def fee : Fin 4 → ℕ :=
  ![11632404468864373,3943769903289945,4099389284650728,6259777907338740]

def seedLimit (i : Fin 4) (a b : ℕ) : ℕ :=
  (points i).foldr (fun q n => if q.b ≤ a ∧ q.j ≤ b then min n (q.u-1) else n) (cap i).u

private theorem sparse_le (i : Fin 4) (G : Jet)
    (bound : seedDegree G ≤ (cap i).u)
    (avoids : ∀ q ∈ points i, ¬ Above q (grade G)) :
    seedDegree G ≤ seedLimit i (jetDegree G) G.natDegree := by
  unfold seedLimit
  generalize points i = qs at avoids ⊢
  induction qs with
  | nil => exact bound
  | cons q qs ih =>
    simp only [List.foldr_cons]
    have next := ih (fun z hz => avoids z (List.mem_cons_of_mem q hz))
    split
    next fits =>
      refine le_min next ?_
      by_contra! large
      exact avoids q (List.mem_cons_self ..) ⟨fits.1,fits.2,by change q.u ≤ seedDegree G; omega⟩
    · exact next

def nextShape : Fin 4 → Shape :=
  ![⟨0,376,84,3796⟩,⟨0,484,108,7421⟩,⟨0,632,139,14108⟩,⟨0,699,153,27266⟩]

def sectionCap : Fin 4 → Fin 4 → ℕ :=
  ![![2972,29800,129580,983164],![2532,32600,136644,1053782],![2098,38502,166992,1862256],![1779,59866,256158,3616536]]

def ordinary (i : Fin 4) (k : Fin 4) : ℕ :=
  if i = 3 then ordinaryBudget 132 9 k else 0

private theorem price_check (i : Fin 4) :
    ∀ a : Fin ((cap i).b+1), ∀ b : Fin ((cap i).j+1),
      b.val ≤ a.val → 0 < seedLimit i a.val b.val →
      (coeff i 0)*a.val + (coeff i 1)*b.val +
        (coeff i 2)*seedLimit i a.val b.val ≤ fee i ∧
      ∀ k, pairCap ⟨0,a.val,b.val,seedLimit i a.val b.val⟩ (nextShape i) k +
        ordinary i k ≤ sectionCap i k := by
  fin_cases i <;> decide +kernel

/-- Tests that pass on the entire product yield a joint bound for the
nonnegative projection increment of the corresponding class. -/
theorem physical_fee {h : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2669)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (i : Fin 4)
    {G : Jet} (nz : G ≠ 0) (positive : 0 < seedDegree G) (b : Above (grade G) (cap i))
    (force : Force Crt word (bank i).shape (cutoffCount (bank i).shape 179506 h 0) (side i) G) :
    mul3 (coeff i) ![jetDegree G,G.natDegree,seedDegree G] ≤ fee i ∧
    ∀ k, Layer89.fee (nextShape i) k G + ordinary i k ≤ sectionCap i k := by
  have declines (q : Point) (hq : q ∈ points i) : ¬ Above q (grade G) := by
    intro good
    obtain ⟨tail,ends,cert⟩ := checks i q hq
    exact SuffixRetain93.excludeRectangle cert (SuffixClassData93.bank_ok (stage i))
      (Nat.min_le_right ..) ((Nat.min_le_right ..).trans (by fin_cases i <;> decide)) (Nat.min_le_right ..)
      (by fin_cases i <;> decide) (by simp)
      (by fin_cases i <;> unfold WidthGuard <;> decide +kernel) tail (by decide) (by decide)
      lo hi (by omega) Crt word nz force good
  have seed := sparse_le i G b.2.2 declines
  have bill := price_check i ⟨jetDegree G, Nat.lt_succ_of_le b.1⟩
    ⟨G.natDegree, Nat.lt_succ_of_le b.2.1⟩ (own_J_le_B nz) (positive.trans_le seed)
  constructor
  · simp only [mul3,Fin.sum_univ_three]
    change coeff i 0 * jetDegree G + coeff i 1 * G.natDegree + coeff i 2 * seedDegree G ≤ fee i
    simpa only [add_assoc] using (Nat.add_le_add_left (Nat.mul_le_mul_left (coeff i 2) seed)
      ((coeff i 0)*jetDegree G + (coeff i 1)*G.natDegree)).trans bill.1
  · intro k
    have geom : K1_14_2_2.RowCaps G
        ⟨0,jetDegree G,G.natDegree,seedLimit i (jetDegree G) G.natDegree⟩ :=
      (caps_iff ..).mpr (fun j => by fin_cases j <;> first | exact le_rfl | exact seed)
    exact (Nat.add_le_add_right (Layer89.fee_le (t := nextShape i) (k := k)
      (by fin_cases i <;> decide) geom) _).trans (bill.2 k)

#print axioms physical_fee

end
end Koala6978.Band78A1.SuffixJointPrice93
