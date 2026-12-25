import ProximityPrize.SubmissionLower.PayBlock00
import ProximityPrize.SubmissionLower.PayBlock01
import ProximityPrize.SubmissionLower.PayBlock02
import ProximityPrize.SubmissionLower.PayBlock03
import ProximityPrize.SubmissionLower.PayBlock04
import ProximityPrize.SubmissionLower.PayBlock05
import ProximityPrize.SubmissionLower.PayBlock06
import ProximityPrize.SubmissionLower.PayBlock07
import ProximityPrize.SubmissionLower.PayBlock08
import ProximityPrize.SubmissionLower.PayBlock09
import ProximityPrize.SubmissionLower.PayBlock10
import ProximityPrize.SubmissionLower.PayBlock11
import ProximityPrize.SubmissionLower.PayBlock12
import ProximityPrize.SubmissionLower.PayBlock13
import ProximityPrize.SubmissionLower.PayBlock14
import ProximityPrize.SubmissionLower.PayBlock15
import ProximityPrize.SubmissionLower.Arc115
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def income (b u : ℕ) : ℕ :=
  (if u=5 then (if b≤6 then 5000 else if b≤7 then 7520 else if b≤8 then 8860 else if b≤9 then 8930 else if b≤10 then 10280 else if b≤11 then 11640 else if b≤12 then 12990 else if b≤13 then 14350 else if b≤14 then 15620 else if b≤15 then 11200 else if b≤16 then 11510 else if b≤17 then 11770 else 11810) else
  if u=6 then (if b≤2 then 9060 else if b≤3 then 9200 else if b≤4 then 10450 else if b≤5 then 11910 else if b≤6 then 13200 else if b≤7 then 14400 else if b≤8 then 14800 else if b≤9 then 15820 else if b≤10 then 15970 else if b≤11 then 16000 else if b≤12 then 16600 else if b≤13 then 16400 else if b≤14 then 16600 else if b≤15 then 16700 else if b≤16 then 16880 else 11600) else
  if u=7 then (if b≤3 then 10930 else if b≤4 then 14660 else if b≤7 then 14970 else if b≤9 then 15120 else if b≤10 then 12900 else 11620) else
  if u=8 then (if b≤5 then 11560 else if b≤12 then 11710 else if b≤18 then 12010 else if b≤21 then 12310 else 12240) else
  if u=9 then (if b≤10 then 14700 else 12320) else (12320)) * 10000000000000
def middle (b u : ℕ) : ℕ :=
  (if u=5 then (if b≤6 then 5000 else if b≤7 then 7520 else if b≤8 then 8860 else if b≤9 then 8930 else if b≤13 then 8000 else if b≤14 then 10880 else if b≤15 then 11200 else if b≤16 then 11510 else if b≤17 then 11770 else 11810) else
  if u=6 then (if b≤2 then 7450 else if b≤3 then 9200 else if b≤4 then 10450 else if b≤5 then 11910 else if b≤6 then 13200 else if b≤7 then 14400 else if b≤8 then 14800 else if b≤9 then 14440 else if b≤10 then 14780 else if b≤11 then 15110 else if b≤12 then 15190 else if b≤13 then 16400 else if b≤14 then 16600 else if b≤15 then 16700 else if b≤16 then 16880 else 11600) else
  if u=7 then (if b≤3 then 10930 else if b≤4 then 14660 else if b≤7 then 14970 else if b≤9 then 15120 else if b≤10 then 12900 else 11620) else
  if u=8 then (if b≤5 then 11560 else if b≤12 then 11710 else if b≤18 then 12010 else if b≤21 then 12310 else 12240) else
  if u=9 then (if b≤10 then 14700 else 12320) else (12320)) * 10000000000000

def pickpay00 : {V : Trial // V.Checked} := ⟨pay00,Passpay00.valid⟩
def pickpay01 : {V : Trial // V.Checked} := ⟨pay01,Passpay01.valid⟩
def pickpay02 : {V : Trial // V.Checked} := ⟨pay02,Passpay02.valid⟩
def pickpay03 : {V : Trial // V.Checked} := ⟨pay03,Passpay03.valid⟩
def pickpay04 : {V : Trial // V.Checked} := ⟨pay04,Passpay04.valid⟩
def pickpay05 : {V : Trial // V.Checked} := ⟨pay05,Passpay05.valid⟩
def pickpay06 : {V : Trial // V.Checked} := ⟨pay06,Passpay06.valid⟩
def pickpay07 : {V : Trial // V.Checked} := ⟨pay07,Passpay07.valid⟩
def pickpay08 : {V : Trial // V.Checked} := ⟨pay08,Passpay08.valid⟩
def pickpay09 : {V : Trial // V.Checked} := ⟨pay09,Passpay09.valid⟩
def pickpay10 : {V : Trial // V.Checked} := ⟨pay10,Passpay10.valid⟩
def pickpay11 : {V : Trial // V.Checked} := ⟨pay11,Passpay11.valid⟩
def pickpay12 : {V : Trial // V.Checked} := ⟨pay12,Passpay12.valid⟩
def pickpay13 : {V : Trial // V.Checked} := ⟨pay13,Passpay13.valid⟩
def pickpay14 : {V : Trial // V.Checked} := ⟨pay14,Passpay14.valid⟩
def pickpay15 : {V : Trial // V.Checked} := ⟨pay15,Passpay15.valid⟩
def pickpay16 : {V : Trial // V.Checked} := ⟨pay16,Passpay16.valid⟩
def pickpay17 : {V : Trial // V.Checked} := ⟨pay17,Passpay17.valid⟩
def pickpay18 : {V : Trial // V.Checked} := ⟨pay18,Passpay18.valid⟩
def pickpay19 : {V : Trial // V.Checked} := ⟨pay19,Passpay19.valid⟩
def pickpay20 : {V : Trial // V.Checked} := ⟨pay20,Passpay20.valid⟩
def pickpay21 : {V : Trial // V.Checked} := ⟨pay21,Passpay21.valid⟩
def pickpay22 : {V : Trial // V.Checked} := ⟨pay22,Passpay22.valid⟩
def pickpay23 : {V : Trial // V.Checked} := ⟨pay23,Passpay23.valid⟩
def pickpay24 : {V : Trial // V.Checked} := ⟨pay24,Passpay24.valid⟩
def pickpay25 : {V : Trial // V.Checked} := ⟨pay25,Passpay25.valid⟩
def pickpay26 : {V : Trial // V.Checked} := ⟨pay26,Passpay26.valid⟩
def pickpay27 : {V : Trial // V.Checked} := ⟨pay27,Passpay27.valid⟩
def pickpay28 : {V : Trial // V.Checked} := ⟨pay28,Passpay28.valid⟩
def pickpay29 : {V : Trial // V.Checked} := ⟨pay29,Passpay29.valid⟩
def pickpay30 : {V : Trial // V.Checked} := ⟨pay30,Passpay30.valid⟩
def pickpay31 : {V : Trial // V.Checked} := ⟨pay31,Passpay31.valid⟩
def pickpay32 : {V : Trial // V.Checked} := ⟨pay32,Passpay32.valid⟩
def pickpay33 : {V : Trial // V.Checked} := ⟨pay33,Passpay33.valid⟩
def pickpay34 : {V : Trial // V.Checked} := ⟨pay34,Passpay34.valid⟩
def pickpay35 : {V : Trial // V.Checked} := ⟨pay35,Passpay35.valid⟩
def pickpay36 : {V : Trial // V.Checked} := ⟨pay36,Passpay36.valid⟩
def picklastOf0 : {V : Trial // goodLast V} := ⟨lastOf0,PasslastOf0.valid,by decide +kernel⟩
def picklastOf1 : {V : Trial // goodLast V} := ⟨lastOf1,PasslastOf1.valid,by decide +kernel⟩
def picklastOf2 : {V : Trial // goodLast V} := ⟨lastOf2,PasslastOf2.valid,by decide +kernel⟩
def picklastOf3 : {V : Trial // goodLast V} := ⟨lastOf3,PasslastOf3.valid,by decide +kernel⟩
def picklastOf4 : {V : Trial // goodLast V} := ⟨lastOf4,PasslastOf4.valid,by decide +kernel⟩
def picklastOf5 : {V : Trial // goodLast V} := ⟨lastOf5,PasslastOf5.valid,by decide +kernel⟩
def picklastOf6 : {V : Trial // goodLast V} := ⟨lastOf6,PasslastOf6.valid,by decide +kernel⟩
def day (b u : ℕ) : {V : Trial // V.Checked} :=
  if u=5 then (if b≤6 then pickpay00 else if b≤10 then pickpay01 else if b≤13 then pickpay02 else pickpay03) else
  if u=6 then (if b≤2 then pickpay09 else if b≤3 then pickpay10 else if b≤4 then pickpay11 else if b≤5 then pickpay12 else if b≤6 then pickpay13 else if b≤7 then pickpay14 else if b≤9 then pickpay15 else if b≤12 then pickpay16 else if b≤13 then pickpay17 else if b≤15 then pickpay18 else if b≤16 then pickpay19 else if b≤17 then pickpay20 else pickpay21) else
  if u=7 then (if b≤8 then pickpay27 else if b≤10 then pickpay28 else if b≤12 then pickpay29 else if b≤17 then pickpay30 else pickpay31) else
  if u=8 then (if b≤5 then pickpay32 else if b≤10 then pickpay33 else pickpay34) else
  if u=9 then (pickpay35) else (pickpay36)
def encore (b u : ℕ) : {V : Trial // V.Checked} :=
  if u=5 then (if b≤6 then pickpay00 else if b≤9 then pickpay01 else if b≤10 then pickpay04 else if b≤11 then pickpay05 else if b≤12 then pickpay06 else if b≤13 then pickpay07 else if b≤14 then pickpay08 else pickpay03) else
  if u=6 then (if b≤2 then pickpay22 else if b≤3 then pickpay10 else if b≤4 then pickpay11 else if b≤5 then pickpay12 else if b≤6 then pickpay13 else if b≤7 then pickpay14 else if b≤8 then pickpay15 else if b≤9 then pickpay23 else if b≤10 then pickpay24 else if b≤11 then pickpay25 else if b≤12 then pickpay26 else if b≤13 then pickpay17 else if b≤15 then pickpay18 else if b≤16 then pickpay19 else if b≤17 then pickpay20 else pickpay21) else
  if u=7 then (if b≤8 then pickpay27 else if b≤10 then pickpay28 else if b≤12 then pickpay29 else if b≤17 then pickpay30 else pickpay31) else
  if u=8 then (if b≤5 then pickpay32 else if b≤10 then pickpay33 else pickpay34) else
  if u=9 then (pickpay35) else (pickpay36)
def dusk (b u : ℕ) : {V : Trial // goodLast V} :=
  if 24≤b ∧ 9≤u then picklastOf0 else
  if 17≤b ∧ b≤18 ∧ 10≤u then picklastOf1 else
  if 18≤b then picklastOf2 else
  if 12≤b ∧ 11≤u then picklastOf3 else
  if 11≤b ∧ 10≤u then picklastOf4 else
  if 9≤u then picklastOf5 else picklastOf6

def night (b u e v : ℕ) : Trial := (dusk (b+e) (u+v)).val
def shortI (V : Trial) := limits V (fun e v => decide (v≤12 ∧ e≤broad.limit v)) = true
instance {V} : Decidable (shortI V) := by unfold shortI; infer_instance
def event (b u : ℕ) :=
  middle b u = income b u ∨
    (passesI (encore b u).val (night b u) b u (income b u) (middle b u) = true ∧
      shortI (encore b u).val)
instance {b u} : Decidable (event b u) := by unfold event; infer_instance
def schedule (b u : ℕ) :=
  passesI (day b u).val (night b u) b u (middle b u) (primary.price u) = true ∧
  shortI (day b u).val ∧ event b u ∧
  (u=5 → graphI b u (income b u) (decide (b≤13))) ∧
  Below b u (197+b) (84+u) (income b u)
instance {b u : ℕ} : Decidable (schedule b u) := by unfold schedule; infer_instance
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
theorem priced9 {b : ℕ} (hl : 7 ≤ b) (hu : b ≤ 25) : schedule b 9 := by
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
theorem priced10 {b : ℕ} (hl : 16 ≤ b) (hu : b ≤ 20) : schedule b 10 := by
  interval_cases b
  · decide +kernel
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
  high : slice H.totalDegree (Raw.index H) (197+H.totalDegree) (84+Raw.index H) <
    income H.totalDegree (Raw.index H)
end Aster71.Contact
end
end
