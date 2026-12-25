import ProximityPrize.SubmissionLower.TallTrial00
import ProximityPrize.SubmissionLower.TallTrial01
import ProximityPrize.SubmissionLower.TallTrial02
import ProximityPrize.SubmissionLower.TallTrial03
import ProximityPrize.SubmissionLower.TallTrial04
import ProximityPrize.SubmissionLower.TallTrial05
import ProximityPrize.SubmissionLower.TallTrial06
import ProximityPrize.SubmissionLower.TallTrial07
import ProximityPrize.SubmissionLower.TallTrial08
import ProximityPrize.SubmissionLower.TallTrial09
import ProximityPrize.SubmissionLower.TallTrial10
import ProximityPrize.SubmissionLower.TallTrial11
import ProximityPrize.SubmissionLower.Arc115

set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def priceBand (b u : ℕ) : ℕ :=
  if u=5 then (if b≤6 then 500 else if b≤7 then 752 else if b≤8 then 886 else if b≤9 then 941 else if b≤10 then 972 else if b≤11 then 1003 else if b≤12 then 1026 else if b≤13 then 1058 else if b≤14 then 1089 else if b≤15 then 1120 else if b≤16 then 1151 else 1177) else
  if u=6 then (if b≤3 then 906 else if b≤5 then 960 else if b≤7 then 1022 else if b≤8 then 1076 else if b≤9 then 1099 else if b≤10 then 1130 else if b≤12 then 1153 else 1160) else
  if u=7 then (if b≤3 then 1093 else if b≤4 then 1116 else if b≤7 then 1147 else 1162) else
  if u=8 then (if b≤5 then 1156 else if b≤12 then 1171 else if b≤18 then 1201 else 1231) else
  (1232)

def allowance (b u : ℕ) : ℕ :=
  if u=5 then
    if b=10 then 50 else
    if b=11 then 154 else
    if b=12 then 266 else
    if b=13 then 368 else 0
  else if u=6 then
    if b=5 then 223 else
    if b=6 then 296 else
    if b=7 then 356 else
    if b=8 then 335 else
    if b=9 then 346 else
    if b=10 then 349 else
    if b=11 then 359 else
    if b=12 then 367 else
    if b=13 then 394 else
    if b=14 then 427 else
    if b=15 then 441 else 0
  else if u=7 ∧ 4≤b ∧ b≤9 then 350 else 0

def income (b u : ℕ) : ℕ :=
  (if u=8 ∧ 22≤b then 1224 else if u=9 ∧ b≤10 then 1470 else if u=5 ∧ b=9 then 888 else priceBand b u + allowance b u) * 100000000000000

def day10_5 : {W : Trial // W.Checked} := ⟨neww10_5,Passw10_5.valid⟩
def day10_6 : {W : Trial // W.Checked} := ⟨neww10_6,Passw10_6.valid⟩
def day10_7 : {W : Trial // W.Checked} := ⟨neww10_7,Passw10_7.valid⟩
def day10_8 : {W : Trial // W.Checked} := ⟨neww10_8,Passw10_8.valid⟩
def day11_5 : {W : Trial // W.Checked} := ⟨neww11_5,Passw11_5.valid⟩
def day11_6 : {W : Trial // W.Checked} := ⟨neww11_6,Passw11_6.valid⟩
def day11_7 : {W : Trial // W.Checked} := ⟨neww11_7,Passw11_7.valid⟩
def day11_8 : {W : Trial // W.Checked} := ⟨neww11_8,Passw11_8.valid⟩
def day12_5 : {W : Trial // W.Checked} := ⟨neww12_5,Passw12_5.valid⟩
def day12_6 : {W : Trial // W.Checked} := ⟨neww12_6,Passw12_6.valid⟩
def day12_7 : {W : Trial // W.Checked} := ⟨neww12_7,Passw12_7.valid⟩
def day12_8 : {W : Trial // W.Checked} := ⟨neww12_8,Passw12_8.valid⟩
def day13_5 : {W : Trial // W.Checked} := ⟨neww13_5,Passw13_5.valid⟩
def day13_5plus : {W : Trial // W.Checked} := ⟨neww13_5plus,Passw13_5plus.valid⟩
def day13_6 : {W : Trial // W.Checked} := ⟨neww13_6,Passw13_6.valid⟩
def day13_7 : {W : Trial // W.Checked} := ⟨neww13_7,Passw13_7.valid⟩
def day13_8 : {W : Trial // W.Checked} := ⟨neww13_8,Passw13_8.valid⟩
def day14_5 : {W : Trial // W.Checked} := ⟨neww14_5,Passw14_5.valid⟩
def day14_6 : {W : Trial // W.Checked} := ⟨neww14_6,Passw14_6.valid⟩
def day14_7 : {W : Trial // W.Checked} := ⟨neww14_7,Passw14_7.valid⟩
def day14_8 : {W : Trial // W.Checked} := ⟨neww14_8,Passw14_8.valid⟩
def day15_5 : {W : Trial // W.Checked} := ⟨neww15_5,Passw15_5.valid⟩
def day15_6 : {W : Trial // W.Checked} := ⟨neww15_6,Passw15_6.valid⟩
def day15_7 : {W : Trial // W.Checked} := ⟨neww15_7,Passw15_7.valid⟩
def day15_8 : {W : Trial // W.Checked} := ⟨neww15_8,Passw15_8.valid⟩
def day16_5 : {W : Trial // W.Checked} := ⟨neww16_5,Passw16_5.valid⟩
def day16_6 : {W : Trial // W.Checked} := ⟨neww16_6,Passw16_6.valid⟩
def day16_7 : {W : Trial // W.Checked} := ⟨neww16_7,Passw16_7.valid⟩
def day16_8 : {W : Trial // W.Checked} := ⟨neww16_8,Passw16_8.valid⟩
def day16_9 : {W : Trial // W.Checked} := ⟨neww16_9,Passw16_9.valid⟩
def day17_5 : {W : Trial // W.Checked} := ⟨neww17_5,Passw17_5.valid⟩
def day17_6 : {W : Trial // W.Checked} := ⟨neww17_6,Passw17_6.valid⟩
def day17_7 : {W : Trial // W.Checked} := ⟨neww17_7,Passw17_7.valid⟩
def day17_8 : {W : Trial // W.Checked} := ⟨neww17_8,Passw17_8.valid⟩
def day17_9 : {W : Trial // W.Checked} := ⟨neww17_9,Passw17_9.valid⟩
def day18_5 : {W : Trial // W.Checked} := ⟨neww18_5,Passw18_5.valid⟩
def day18_6 : {W : Trial // W.Checked} := ⟨neww18_6,Passw18_6.valid⟩
def day18_7 : {W : Trial // W.Checked} := ⟨neww18_7,Passw18_7.valid⟩
def day18_8 : {W : Trial // W.Checked} := ⟨neww18_8,Passw18_8.valid⟩
def day18_9 : {W : Trial // W.Checked} := ⟨neww18_9,Passw18_9.valid⟩
def day19_6 : {W : Trial // W.Checked} := ⟨neww19_6,Passw19_6.valid⟩
def day19_7 : {W : Trial // W.Checked} := ⟨neww19_7,Passw19_7.valid⟩
def day19_8 : {W : Trial // W.Checked} := ⟨neww19_8,Passw19_8.valid⟩
def day20_6 : {W : Trial // W.Checked} := ⟨neww20_6,Passw20_6.valid⟩
def day20_7 : {W : Trial // W.Checked} := ⟨neww20_7,Passw20_7.valid⟩
def day20_8 : {W : Trial // W.Checked} := ⟨neww20_8,Passw20_8.valid⟩
def day21_7 : {W : Trial // W.Checked} := ⟨neww21_7,Passw21_7.valid⟩
def day21_8 : {W : Trial // W.Checked} := ⟨neww21_8,Passw21_8.valid⟩
def day2_5 : {W : Trial // W.Checked} := ⟨neww2_5,Passw2_5.valid⟩
def day2_6 : {W : Trial // W.Checked} := ⟨neww2_6,Passw2_6.valid⟩
def day3_5 : {W : Trial // W.Checked} := ⟨neww3_5,Passw3_5.valid⟩
def day3_6 : {W : Trial // W.Checked} := ⟨neww3_6,Passw3_6.valid⟩
def day3_7 : {W : Trial // W.Checked} := ⟨neww3_7,Passw3_7.valid⟩
def day3_8 : {W : Trial // W.Checked} := ⟨neww3_8,Passw3_8.valid⟩
def day4_5 : {W : Trial // W.Checked} := ⟨neww4_5,Passw4_5.valid⟩
def day4_6 : {W : Trial // W.Checked} := ⟨neww4_6,Passw4_6.valid⟩
def day4_7 : {W : Trial // W.Checked} := ⟨neww4_7,Passw4_7.valid⟩
def day4_8 : {W : Trial // W.Checked} := ⟨neww4_8,Passw4_8.valid⟩
def day5_5 : {W : Trial // W.Checked} := ⟨neww5_5,Passw5_5.valid⟩
def day5_6 : {W : Trial // W.Checked} := ⟨neww5_6,Passw5_6.valid⟩
def day5_7 : {W : Trial // W.Checked} := ⟨neww5_7,Passw5_7.valid⟩
def day5_8 : {W : Trial // W.Checked} := ⟨neww5_8,Passw5_8.valid⟩
def day6_5 : {W : Trial // W.Checked} := ⟨neww6_5,Passw6_5.valid⟩
def day6_6 : {W : Trial // W.Checked} := ⟨neww6_6,Passw6_6.valid⟩
def day6_7 : {W : Trial // W.Checked} := ⟨neww6_7,Passw6_7.valid⟩
def day6_8 : {W : Trial // W.Checked} := ⟨neww6_8,Passw6_8.valid⟩
def day7_5 : {W : Trial // W.Checked} := ⟨neww7_5,Passw7_5.valid⟩
def day7_6 : {W : Trial // W.Checked} := ⟨neww7_6,Passw7_6.valid⟩
def day7_7 : {W : Trial // W.Checked} := ⟨neww7_7,Passw7_7.valid⟩
def day7_8 : {W : Trial // W.Checked} := ⟨neww7_8,Passw7_8.valid⟩
def day8_5 : {W : Trial // W.Checked} := ⟨neww8_5,Passw8_5.valid⟩
def day8_6 : {W : Trial // W.Checked} := ⟨neww8_6,Passw8_6.valid⟩
def day8_7 : {W : Trial // W.Checked} := ⟨neww8_7,Passw8_7.valid⟩
def day8_8 : {W : Trial // W.Checked} := ⟨neww8_8,Passw8_8.valid⟩
def day9_5 : {W : Trial // W.Checked} := ⟨neww9_5,Passw9_5.valid⟩
def day9_6 : {W : Trial // W.Checked} := ⟨neww9_6,Passw9_6.valid⟩
def day9_7 : {W : Trial // W.Checked} := ⟨neww9_7,Passw9_7.valid⟩
def day9_8 : {W : Trial // W.Checked} := ⟨neww9_8,Passw9_8.valid⟩
def dusk0 : {V : Trial // goodLast V} := ⟨newv0,Passv0.valid,by decide +kernel⟩
def dusk1 : {V : Trial // goodLast V} := ⟨newv1,Passv1.valid,by decide +kernel⟩
def dusk2 : {V : Trial // goodLast V} := ⟨newv2,Passv2.valid,by decide +kernel⟩
def dusk3 : {V : Trial // goodLast V} := ⟨newv3,Passv3.valid,by decide +kernel⟩
def dusk4 : {V : Trial // goodLast V} := ⟨newv4,Passv4.valid,by decide +kernel⟩
def day (b u : ℕ) : {W : Trial // W.Checked} :=
  if u=6 ∧ b=21 then ⟨outerSix,PassouterSix.valid⟩ else
  if u=7 ∧ b=22 then ⟨outerSeven,PassouterSeven.valid⟩ else
  if u=8 ∧ 22≤b then ⟨outerEight,PassouterEight.valid⟩ else
  if u=9 ∧ b≤10 then ⟨gapNine,PassgapNine.valid⟩ else
  if u=9 ∧ (b≤15 ∨ 19≤b) then ⟨outerNine,PassouterNine.valid⟩ else
  if u=10 then ⟨outerTen,PassouterTen.valid⟩ else
  if u=5 then (if b≤2 then day2_5 else if b≤3 then day3_5 else if b≤4 then day4_5 else if b≤5 then day5_5 else if b≤6 then day6_5 else if b≤7 then day7_5 else if b≤8 then day8_5 else if b≤9 then day9_5 else if b≤10 then day10_5 else if b≤11 then day11_5 else if b≤12 then day12_5 else if b≤13 then day13_5 else if b≤14 then day14_5 else if b≤15 then day15_5 else if b≤16 then day16_5 else if b≤17 then day17_5 else day18_5) else
  if u=6 then (if b≤2 then day2_6 else if b≤3 then day3_6 else if b≤4 then day4_6 else if b≤5 then day5_6 else if b≤6 then day6_6 else if b≤7 then day7_6 else if b≤8 then day8_6 else if b≤9 then day9_6 else if b≤10 then day10_6 else if b≤11 then day11_6 else if b≤12 then day12_6 else if b≤13 then day13_6 else if b≤14 then day14_6 else if b≤15 then day15_6 else if b≤16 then day16_6 else if b≤17 then day17_6 else if b≤18 then day18_6 else if b≤19 then day19_6 else day20_6) else
  if u=7 then (if b≤3 then day3_7 else if b≤4 then day4_7 else if b≤5 then day5_7 else if b≤6 then day6_7 else if b≤7 then day7_7 else if b≤8 then day8_7 else if b≤9 then day9_7 else if b≤10 then day10_7 else if b≤11 then day11_7 else if b≤12 then day12_7 else if b≤13 then day13_7 else if b≤14 then day14_7 else if b≤15 then day15_7 else if b≤16 then day16_7 else if b≤17 then day17_7 else if b≤18 then day18_7 else if b≤19 then day19_7 else if b≤20 then day20_7 else day21_7) else
  if u=8 then (if b≤3 then day3_8 else if b≤4 then day4_8 else if b≤5 then day5_8 else if b≤6 then day6_8 else if b≤7 then day7_8 else if b≤8 then day8_8 else if b≤9 then day9_8 else if b≤10 then day10_8 else if b≤11 then day11_8 else if b≤12 then day12_8 else if b≤13 then day13_8 else if b≤14 then day14_8 else if b≤15 then day15_8 else if b≤16 then day16_8 else if b≤17 then day17_8 else if b≤18 then day18_8 else if b≤19 then day19_8 else if b≤20 then day20_8 else day21_8) else
  if b≤16 then day16_9 else if b≤17 then day17_9 else day18_9
def dusk (b u : ℕ) : {V : Trial // goodLast V} :=
  if u=8 then (dusk0) else
  if u=9 then (if b≤14 then dusk0 else if b≤17 then dusk1 else if b≤22 then dusk3 else dusk1) else
  if u=10 then (if b≤5 then dusk2 else if b≤14 then dusk0 else if b≤17 then dusk1 else dusk3) else
  if b≤5 then dusk2 else if b≤9 then dusk0 else dusk4
def night (b u e v : ℕ) : Trial := (dusk (b+e) (u+v)).val
def extra := day13_5plus
theorem extra_short : limits extra.val (fun e v => decide (v≤11 ∧ e≤broad.limit v)) = true := by decide +kernel
def middle (b u : ℕ) := if b=13 ∧ u=5 then 120000000000000000 else income b u
def schedule (b u : ℕ) :=
  passesI (day b u).val (night b u) b u (middle b u) (primary.price u) = true ∧
  (u=5 → graphI b u (income b u) (decide (b≤13))) ∧
  Below b u (206+b) (88+u) (income b u)
instance {b u : ℕ} : Decidable (schedule b u) := by unfold schedule; infer_instance
theorem extra_ok : passesI extra.val (night 13 5) 13 5 (income 13 5) (middle 13 5) = true := by decide +kernel
theorem priced5 {b : ℕ} (hl : 2 ≤ b) (hu : b ≤ 18) : schedule b 5 := by
  interval_cases b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem priced6 {b : ℕ} (hl : 2 ≤ b) (hu : b ≤ 21) : schedule b 6 := by
  interval_cases b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem priced7 {b : ℕ} (hl : 3 ≤ b) (hu : b ≤ 22) : schedule b 7 := by
  interval_cases b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem priced8 {b : ℕ} (hl : 3 ≤ b) (hu : b ≤ 24) : schedule b 8 := by
  interval_cases b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem priced9 {b : ℕ} (hl : 7 ≤ b) (hu : b ≤ 24) : schedule b 9 := by
  interval_cases b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem priced10 {b : ℕ} (hl : 15 ≤ b) (hu : b ≤ 18) : schedule b 10 := by
  interval_cases b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem priced {b u : ℕ} (hg : narrow b u) : schedule b u := by
  rcases hg with h|h|h|h|h|h <;> obtain ⟨rfl,hl,hu⟩ := h
  · exact priced5 hl hu
  · exact priced6 hl hu
  · exact priced7 hl hu
  · exact priced8 hl hu
  · exact priced9 hl hu
  · exact priced10 hl hu

def core (b u : ℕ) := narrow b u ∧ (u=5 → 14≤b)

end Aster71.Tests
end
/- AsterAlternatives71 -/
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]


open Tests
local notation "jets" => fieldJet E ρ fam
structure PrimeCase (fam : Family) (y : K → Coord → E) (R H : Form k) : Prop
    extends Rich fam y R H (income H.totalDegree (Raw.index H)) where
  band : core H.totalDegree (Raw.index H)
  mixed : Raw.index H = 5 → mixedLead E H
  high : slice H.totalDegree (Raw.index H) (206+H.totalDegree) (88+Raw.index H) <
    income H.totalDegree (Raw.index H)
end Aster71.Contact
end
end
