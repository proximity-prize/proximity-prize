-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart216
set_option linter.all false

set_option Elab.async false
-- Source module LegacyPart242
section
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
end

-- Source module LegacyPart243
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option maxRecDepth 18000
namespace KShort
open P1_7_1_3 (blockEstimate block_append momentEstimate)
namespace Row2
def bank (w : ℕ) : P1_7.Bank := ⟨⟨919,1284,265,w⟩,22622253875200,72210151616⟩
private theorem receipt : momentEstimate 1284 265 = 72210151616 := MiscMom.moment_of_fast 1284 265 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=919) (B:=1284) (J:=265) (N:=22622253875200) (M:=72210151616)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row2
namespace Row4
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1012,1414,292,w⟩,30208354680832,106185699747⟩
private theorem receipt : momentEstimate 1414 292 = 106185699747 := MiscMom.moment_of_fast 1414 292 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1012) (B:=1414) (J:=292) (N:=30208354680832) (M:=106185699747)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row4
namespace Row6
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1472,2057,425,w⟩,92868353196032,474846141224⟩
private theorem receipt : momentEstimate 2057 425 = 474846141224 := MiscMom.moment_of_fast 2057 425 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1472) (B:=2057) (J:=425) (N:=92868353196032) (M:=474846141224)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row6
namespace Row7
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1945,2718,562,w⟩,214195331399680,1446878611304⟩
private theorem receipt : momentEstimate 2718 562 = 1446878611304 := MiscMom.moment_of_fast 2718 562 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1945) (B:=2718) (J:=562) (N:=214195331399680) (M:=1446878611304)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row7
namespace Row8
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1370,1915,395,w⟩,74808329502720,356333429758⟩
private theorem receipt : momentEstimate 1915 395 = 356333429758 := MiscMom.moment_of_fast 1915 395 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1370) (B:=1915) (J:=395) (N:=74808329502720) (M:=356333429758)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row8
namespace Row9
def bank (w : ℕ) : P1_7.Bank := ⟨⟨1570,2195,453,w⟩,112599566647296,614971364555⟩
private theorem receipt : momentEstimate 2195 453 = 614971364555 := MiscMom.moment_of_fast 2195 453 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=1570) (B:=2195) (J:=453) (N:=112599566647296) (M:=614971364555)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row9
namespace Row12
def bank (w : ℕ) : P1_7.Bank := ⟨⟨3066,4286,885,w⟩,837581131218944,8926320004875⟩
private theorem receipt : momentEstimate 4286 885 = 8926320004875 := MiscMom.moment_of_fast 4286 885 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=3066) (B:=4286) (J:=885) (N:=837581131218944) (M:=8926320004875)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row12
namespace Row15
def bank (w : ℕ) : P1_7.Bank := ⟨⟨4113,5751,1186,w⟩,2019614409359360,28892382211357⟩
private theorem receipt : momentEstimate 5751 1186 = 28892382211357 := MiscMom.moment_of_fast 5751 1186 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=4113) (B:=5751) (J:=1186) (N:=2019614409359360) (M:=28892382211357)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row15
namespace Row16
def bank (w : ℕ) : P1_7.Bank := ⟨⟨5267,7352,1533,w⟩,4270504724135936,77812994093461⟩
private theorem receipt : momentEstimate 7352 1533 = 77812994093461 := MiscMom.moment_of_fast 7352 1533 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=5267) (B:=7352) (J:=1533) (N:=4270504724135936) (M:=77812994093461)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row16
namespace Row19
def bank (w : ℕ) : P1_7.Bank := ⟨⟨525,732,154,w⟩,4290000977920,7781470079⟩
private theorem receipt : momentEstimate 732 154 = 7781470079 := MiscMom.moment_of_fast 732 154 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=525) (B:=732) (J:=154) (N:=4290000977920) (M:=7781470079)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row19
namespace Row20
def bank (w : ℕ) : P1_7.Bank := ⟨⟨460,641,135,w⟩,2890541301760,4586988475⟩
private theorem receipt : momentEstimate 641 135 = 4586988475 := MiscMom.moment_of_fast 641 135 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=460) (B:=641) (J:=135) (N:=2890541301760) (M:=4586988475)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row20
namespace Row21
def bank (w : ℕ) : P1_7.Bank := ⟨⟨536,747,158,w⟩,4581550194688,8472441750⟩
private theorem receipt : momentEstimate 747 158 = 8472441750 := MiscMom.moment_of_fast 747 158 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=536) (B:=747) (J:=158) (N:=4581550194688) (M:=8472441750)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row21
namespace Row24
def bank (w : ℕ) : P1_7.Bank := ⟨⟨816,1137,241,w⟩,16139382161408,45372450751⟩
private theorem receipt : momentEstimate 1137 241 = 45372450751 := MiscMom.moment_of_fast 1137 241 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=816) (B:=1137) (J:=241) (N:=16139382161408) (M:=45372450751)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row24
namespace Row25
def bank (w : ℕ) : P1_7.Bank := ⟨⟨724,1009,210,w⟩,11126915727360,27767960714⟩
private theorem receipt : momentEstimate 1009 210 = 27767960714 := MiscMom.moment_of_fast 1009 210 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=724) (B:=1009) (J:=210) (N:=11126915727360) (M:=27767960714)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row25
namespace Row26
def bank (w : ℕ) : P1_7.Bank := ⟨⟨849,1183,251,w⟩,18187564351488,53198611685⟩
private theorem receipt : momentEstimate 1183 251 = 53198611685 := MiscMom.moment_of_fast 1183 251 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=849) (B:=1183) (J:=251) (N:=18187564351488) (M:=53198611685)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row26
namespace Row30
def bank (w : ℕ) : P1_7.Bank := ⟨⟨2673,3726,785,w⟩,562542020132864,5180954916759⟩
private theorem receipt : momentEstimate 3726 785 = 5180954916759 := MiscMom.moment_of_fast 3726 785 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=2673) (B:=3726) (J:=785) (N:=562542020132864) (M:=5180954916759)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row30
namespace Row32
def bank (w : ℕ) : P1_7.Bank := ⟨⟨3611,5033,1058,w⟩,1383761917247488,17207988050876⟩
private theorem receipt : momentEstimate 5033 1058 = 17207988050876 := MiscMom.moment_of_fast 5033 1058 _ (by decide +kernel)
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=3611) (B:=5033) (J:=1058) (N:=1383761917247488) (M:=17207988050876)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row32
end KShort
end
end
