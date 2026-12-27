-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart216
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option maxRecDepth 18000
namespace KShort
open P1_7_1_3 (blockEstimate block_append momentEstimate)
namespace Row0
def bank (w : ℕ) : P1_7.Bank := ⟨⟨760,1062,219,w⟩,12802161377280,33819070329⟩
private theorem receipt : momentEstimate 1062 219 = 33819070329 := MiscMom.moment_of_fast 1062 219 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=760) (B:=1062) (J:=219) (N:=12802161377280) (M:=33819070329)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row0
namespace Row1
def bank (w : ℕ) : P1_7.Bank := ⟨⟨871,1217,251,w⟩,19255759208448,58267679675⟩
private theorem receipt : momentEstimate 1217 251 = 58267679675 := MiscMom.moment_of_fast 1217 251 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=871) (B:=1217) (J:=251) (N:=19255759208448) (M:=58267679675)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row1
namespace Row3
def bank (w : ℕ) : P1_7.Bank := ⟨⟨977,1365,282,w⟩,27193228132352,92265005105⟩
private theorem receipt : momentEstimate 1365 282 = 92265005105 := MiscMom.moment_of_fast 1365 282 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=977) (B:=1365) (J:=282) (N:=27193228132352) (M:=92265005105)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row3
namespace Row5
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1237,1728,357,w⟩,55129899794432,236653480134⟩
private theorem receipt : momentEstimate 1728 357 = 236653480134 := MiscMom.moment_of_fast 1728 357 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1237) (B:=1728) (J:=357) (N:=55129899794432) (M:=236653480134)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row5
namespace Row10
def bank (w : ℕ) : P1_7.Bank := ⟨⟨2237,3127,645,w⟩,325236093878272,2528940567927⟩
private theorem receipt : momentEstimate 3127 645 = 2528940567927 := MiscMom.moment_of_fast 3127 645 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=2237) (B:=3127) (J:=645) (N:=325236093878272) (M:=2528940567927)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row10
namespace Row11
def bank (w : ℕ) : P1_7.Bank := ⟨⟨3627,5068,1048,w⟩,1387348936359936,17465162298552⟩
private theorem receipt : momentEstimate 5068 1048 = 17465162298552 := MiscMom.moment_of_fast 5068 1048 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=3627) (B:=5068) (J:=1048) (N:=1387348936359936) (M:=17465162298552)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row11
namespace Row13
def bank (w : ℕ) : P1_7.Bank := ⟨⟨4148,5796,1200,w⟩,2076785410310144,29899329427534⟩
private theorem receipt : momentEstimate 5796 1200 = 29899329427534 := MiscMom.moment_of_fast 5796 1200 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=4148) (B:=5796) (J:=1200) (N:=2076785410310144) (M:=29899329427534)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row13
namespace Row14
def bank (w : ℕ) : P1_7.Bank := ⟨⟨4769,6663,1379,w⟩,3154517829877760,52193807912618⟩
private theorem receipt : momentEstimate 6663 1379 = 52193807912618 := MiscMom.moment_of_fast 6663 1379 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=4769) (B:=6663) (J:=1379) (N:=3154517829877760) (M:=52193807912618)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row14
namespace Row17
def bank (w : ℕ) : P1_7.Bank := ⟨⟨452,630,132,w⟩,2732591153152,4263979417⟩
private theorem receipt : momentEstimate 630 132 = 4263979417 := MiscMom.moment_of_fast 630 132 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=452) (B:=630) (J:=132) (N:=2732591153152) (M:=4263979417)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row17
namespace Row18
def bank (w : ℕ) : P1_7.Bank := ⟨⟨513,715,150,w⟩,3993643515904,7069825871⟩
private theorem receipt : momentEstimate 715 150 = 7069825871 := MiscMom.moment_of_fast 715 150 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=513) (B:=715) (J:=150) (N:=3993643515904) (M:=7069825871)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row18
namespace Row22
def bank (w : ℕ) : P1_7.Bank := ⟨⟨590,822,175,w⟩,6134305914880,12472818008⟩
private theorem receipt : momentEstimate 822 175 = 12472818008 := MiscMom.moment_of_fast 822 175 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=590) (B:=822) (J:=175) (N:=6134305914880) (M:=12472818008)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row22
namespace Row23
def bank (w : ℕ) : P1_7.Bank := ⟨⟨759,1057,224,w⟩,12986430259200,33902411752⟩
private theorem receipt : momentEstimate 1057 224 = 33902411752 := MiscMom.moment_of_fast 1057 224 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=759) (B:=1057) (J:=224) (N:=12986430259200) (M:=33902411752)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row23
namespace Row27
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1040,1449,307,w⟩,33357674577920,119448313737⟩
private theorem receipt : momentEstimate 1449 307 = 119448313737 := MiscMom.moment_of_fast 1449 307 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1040) (B:=1449) (J:=307) (N:=33357674577920) (M:=119448313737)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row27
namespace Row28
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1410,1965,415,w⟩,82842096762880,402352377812⟩
private theorem receipt : momentEstimate 1965 415 = 402352377812 := MiscMom.moment_of_fast 1965 415 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1410) (B:=1965) (J:=415) (N:=82842096762880) (M:=402352377812)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row28
namespace Row29
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1563,2179,456,w⟩,112047562424320,603796303809⟩
private theorem receipt : momentEstimate 2179 456 = 603796303809 := MiscMom.moment_of_fast 2179 456 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1563) (B:=2179) (J:=456) (N:=112047562424320) (M:=603796303809)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row29
namespace Row31
def bank (w : ℕ) : P1_7.Bank := ⟨⟨3212,4477,943,w⟩,975550719983616,10792945467574⟩
private theorem receipt : momentEstimate 4477 943 = 10792945467574 := MiscMom.moment_of_fast 4477 943 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=3212) (B:=4477) (J:=943) (N:=975550719983616) (M:=10792945467574)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row31
namespace Row33
def bank (w : ℕ) : P1_7.Bank := ⟨⟨2790,3888,821,w⟩,640622005059584,6152853221308⟩
private theorem receipt : momentEstimate 3888 821 = 6152853221308 := MiscMom.moment_of_fast 3888 821 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=2790) (B:=3888) (J:=821) (N:=640622005059584) (M:=6152853221308)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row33
end KShort
end
