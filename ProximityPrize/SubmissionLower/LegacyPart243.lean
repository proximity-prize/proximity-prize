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
