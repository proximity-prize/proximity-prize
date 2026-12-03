import ProximityPrize.SubmissionLower.R6970Height2308PrimaryExactSeed01
import ProximityPrize.SubmissionLower.R6970Height2308SeedTwoPrimary
import ProximityPrize.SubmissionLower.R6970Height2313MainFast
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem band2327_bank_ok (m b j u N P : ℕ)
    (jm : 2 * j ≤ m) (mb : m + j ≤ b + 1) (small : b < K1.p)
    (rows : 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j = 6 * N)
    (pole : P1_7_1.groupedPoleMoment b j ≤ P) :
    P3_7_1.BankOK ⟨⟨m, b, j, u⟩, N, P⟩ := by
  have actual := P1_7_1_2.six_nodeRows ⟨m, b, j, u⟩ jm mb
  change 6 * P1_7_1.nodeRows ⟨m, b, j, u⟩ = 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows ⟨m, b, j, u⟩ = N; omega, pole, small⟩

namespace Koala6971.Band2327.SeedOnePrimary
open Research6970.Height2313.Lower6960.Prefix6969Main
open _root_.Lower6960 _root_.Research6969 _root_.Research6969.PhysicalWindow

abbrev bank0 : P1_7.Bank := ⟨⟨104,144,32,1555⟩,35837181952,12729182⟩
theorem free0 : TransitionSources.Free 2326 0 bank0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 0 bank0) 2326 = 1332751039024 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 0 bank0) 2327 = 1703861644784 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedOnePrimary.bank_104_144_32 1555, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank1 : P1_7.Bank := ⟨⟨114,158,35,1693⟩,46942126080,18313194⟩
theorem free1 : TransitionSources.Free 2326 1 bank1 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 1 bank1) 2326 = 1843398911508 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 1 bank1) 2327 = 2405678577456 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedOnePrimary.bank_114_158_35 1693, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank2 : P1_7.Bank := ⟨⟨124,172,38,1832⟩,60131901440,25559185⟩
theorem free2 : TransitionSources.Free 2326 2 bank2 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 2 bank2) 2326 = 2353987018695 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 2 bank2) 2327 = 3179850801504 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedOnePrimary.bank_124_172_38 1832, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank3 : P1_7.Bank := ⟨⟨134,186,41,1974⟩,75585814528,34768135⟩
theorem free3 : TransitionSources.Free 2326 3 bank3 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 3 bank3) 2326 = 3155966220500 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 3 bank3) 2327 = 4339630966450 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedOnePrimary.bank_134_186_41 1974, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank4 : P1_7.Bank := ⟨⟨143,198,44,2135⟩,92044001280,44802338⟩
theorem free4 : TransitionSources.Free 2326 4 bank4 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 4 bank4) 2326 = 3952117609404 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 4 bank4) 2327 = 5606282620128 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedOnePrimary.bank_143_198_44 2135, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank5 : P1_7.Bank := ⟨⟨155,215,47,2251⟩,115657932800,61311840⟩
theorem free5 : TransitionSources.Free 2326 5 bank5 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 5 bank5) 2326 = 4793098004784 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 5 bank5) 2327 = 7066166852016 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedOnePrimary.bank_155_215_47 2251, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank6 : P1_7.Bank := ⟨⟨178,247,55,2421⟩,176946151424,107778015⟩
theorem free6 : TransitionSources.Free 2326 7 bank6 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 7 bank6) 2326 = 6522317406332 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 7 bank6) 2327 = 10444389873400 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedOnePrimary.bank_178_247_55 2421, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank7 : P1_7.Bank := ⟨⟨206,285,64,2879⟩,274418892800,191426557⟩
theorem free7 : TransitionSources.Free 2326 10 bank7 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 10 bank7) 2326 = 9508228181280 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 10 bank7) 2327 = 17844576197760 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedOnePrimary.bank_206_285_64 2879, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank8 : P1_7.Bank := ⟨⟨269,373,84,3612⟩,610154577920,559058208⟩
theorem free8 : TransitionSources.Free 2326 16 bank8 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 16 bank8) 2326 = 12917137548327 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 16 bank8) 2327 = 41044406711594 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedOnePrimary.bank_269_373_84 3612, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank9 : P1_7.Bank := ⟨⟨285,395,87,5551⟩,712706621440,690338549⟩
theorem free9 : TransitionSources.Free 2326 21 bank9 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 21 bank9) 2326 = 19842222256288 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 21 bank9) 2327 = 96495973315904 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedOnePrimary.bank_285_395_87 5551, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank10 : P1_7.Bank := ⟨⟨373,517,117,3697⟩,1624384208896,2058521540⟩
theorem free10 : TransitionSources.Free 2326 21 bank10 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 21 bank10) 2326 = 6812864042251 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 21 bank10) 2327 = 82254236032967 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedOnePrimary.bank_373_517_117 3697, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank11 : P1_7.Bank := ⟨⟨380,527,118,7513⟩,1704221474816,2203657519⟩
theorem free11 : TransitionSources.Free 2326 32 bank11 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 32 bank11) 2326 = 641603869088 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 32 bank11) 2327 = 326391706755751 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedOnePrimary.bank_380_527_118 7513, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank12 : P1_7.Bank := ⟨⟨463,642,142,40179⟩,3047210090496,4794203956⟩
theorem free12 : TransitionSources.Free 2326 51 bank12 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 51 bank12) 2326 = 5172159691580 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 51 bank12) 2327 = 16325863531464760 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedOnePrimary.bank_463_642_142 40179, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank13 : P1_7.Bank := ⟨⟨631,875,196,7856⟩,7766805577728,16648066377⟩
theorem free13 : TransitionSources.Free 2326 50 bank13 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 50 bank13) 2326 = 59325922922958 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 50 bank13) 2327 = 1616549343645060 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedOnePrimary.bank_631_875_196 7856, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank14 : P1_7.Bank := ⟨⟨1045,1450,323,13092⟩,35043840884736,124538640464⟩
theorem free14 : TransitionSources.Free 2326 90 bank14 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 90 bank14) 2326 = 464282467346372 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 90 bank14) 2327 = 19491988999504324 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedOnePrimary.bank_1045_1450_323 13092, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank15 : P1_7.Bank := ⟨⟨842,1169,258,101215⟩,18230973300736,52307500448⟩
theorem free15 : TransitionSources.Free 2326 103 bank15 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 103 bank15) 2326 = 38783027585680 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 103 bank15) 2327 = 597566435314668176 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedOnePrimary.bank_842_1169_258 101215, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank16 : P1_7.Bank := ⟨⟨828,1149,254,197662⟩,17353252536320,48886547370⟩
theorem free16 : TransitionSources.Free 2326 103 bank16 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 103 bank16) 2326 = 76210685364840 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 103 bank16) 2327 = 2168772903654697020 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedOnePrimary.bank_828_1149_254 197662, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank17 : P1_7.Bank := ⟨⟨151,210,41,4495⟩,98514239488,51220963⟩
theorem free17 : TransitionSources.Free 2326 5 bank17 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 5 bank17) 2326 = 22469204726336 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 5 bank17) 2327 = 30490493796160 := by decide +kernel
  refine ⟨Research6970.Height2308.SeedOnePrimary.bank_151_210_41 4495, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

def head : Request := ⟨_root_.Research6969.TransitionBanks.bank154 9876,12,3,2,436978,2⟩
private theorem headCover : Cover (Triangular head) 2335 2326 [2326, 2329, 2335] := ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 21, 32, 51, 50, 90, 103, 103, 5] i
  bank i := ![bank0, bank1, bank2, bank3, bank4, bank5, bank6, bank7, bank8, bank9, bank10, bank11, bank12, bank13, bank14, bank15, bank16, bank17] i
  head := head
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14235, 177674, 826431, 4525005],
    ![23965/2, 316735/2, 716851, 4180017],
    ![17372/3, 686728/9, 630208, 3356224],
    ![28151/8, 46281, 1120288/3, 2166136],
    ![60148/25, 797494/25, 900917/4, 5271315/4],
    ![16211/9, 423421/18, 900917/4, 5067001/4],
    ![18775/16, 477375/32, 132886, 664161],
    ![86978/121, 101954/11, 820515/8, 8288641/16],
    ![86978/121, 101954/11, 539351/6, 495446],
    ![64151/121, 356561/44, 16372784/225, 36547784/75],
    ![64151/121, 3667783/484, 15919952/225, 9127893/32],
    ![240939/512, 3663867/512, 719882/11, 9127893/32],
    ![588122/1875, 3663867/512, 719882/11, 9127893/32],
    ![588122/1875, 13084864/2401, 58825328/1225, 241081],
    ![588122/1875, 63199316/12615, 42747642/961, 56567259/256],
    ![210851/726, 63199316/12615, 42747642/961, 56567259/256],
    ![5606713/19602, 63199316/12615, 42747642/961, 56567259/256],
    ![5606713/19602, 63199316/12615, 42747642/961, 56567259/256]]

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 5, 5, 0, 0, 7, 7, 0, 0, 7, 6, 1, 1, 10, 0, 2, 0, 0, 0, 0, 2, 16, 15, 0, 4, 29, 27, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)

theorem sources (U : ℕ) (hU : 9876 ≤ U) :
    plan.Sources 2326 (Band.near).last (_root_.Research6969.TransitionBanks.bank154 U) 128637 2 1 308341 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 9876, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,
    by decide, by decide, by decide, rfl, rfl, rfl, hU, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, headCover⟩⟩
  intro i; fin_cases i
  · exact free0
  · exact free1
  · exact free2
  · exact free3
  · exact free4
  · exact free5
  · exact free6
  · exact free7
  · exact free8
  · exact free9
  · exact free10
  · exact free11
  · exact free12
  · exact free13
  · exact free14
  · exact free15
  · exact free16
  · exact free17

def price : Pricing :=
  ⟨360969211098403/689630775083008, 484849945960485586581989/709176585499974654492672, [388037878, 335541075, 210258457, 126096559, 81253494, 70238924, 43160106, 60229477, 55920813, 44969890, 65479191, 80641015, 74124446, 101794170, 116371213, 142030256, 26305018, 208315745], [882756, 1026587, 1774424, 3092174, 4906107, 5705447, 9412738, 6690603, 7219136, 9026186, 6133389, 4942465, 5396726, 3877791, 3363958, 2724628, 15567183, 1790392], ![110578163760900, 1634484788020, 193161148160, 4614571290], 207612566693374625⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 25 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 18 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 19 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 24 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 17 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 11 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 41 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.SeedOnePrimary

namespace Koala6971.Band2327.SeedTwoPrimary
open Research6970.Height2313.Lower6960.Prefix6969Main
open _root_.Lower6960 _root_.Research6969 _root_.Research6969.PhysicalWindow

abbrev bank0 : P1_7.Bank := ⟨⟨104,144,32,1555⟩,35837181952,12729182⟩
theorem free0 : TransitionSources.Free 2326 0 bank0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 0 bank0) 2326 = 1332751039024 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 0 bank0) 2327 = 1703861644784 := by decide +kernel
  refine ⟨(band2327_bank_ok 104 144 32 1555 35837181952 12729182 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 144 32 12729182 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank1 : P1_7.Bank := ⟨⟨114,158,35,1693⟩,46942126080,18313194⟩
theorem free1 : TransitionSources.Free 2326 1 bank1 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 1 bank1) 2326 = 1843398911508 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 1 bank1) 2327 = 2405678577456 := by decide +kernel
  refine ⟨(band2327_bank_ok 114 158 35 1693 46942126080 18313194 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 158 35 18313194 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank2 : P1_7.Bank := ⟨⟨124,172,38,1832⟩,60131901440,25559185⟩
theorem free2 : TransitionSources.Free 2326 2 bank2 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 2 bank2) 2326 = 2353987018695 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 2 bank2) 2327 = 3179850801504 := by decide +kernel
  refine ⟨(band2327_bank_ok 124 172 38 1832 60131901440 25559185 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 172 38 25559185 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank3 : P1_7.Bank := ⟨⟨137,190,42,1901⟩,80832888832,37902732⟩
theorem free3 : TransitionSources.Free 2326 3 bank3 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 3 bank3) 2326 = 2902786818570 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 3 bank3) 2327 = 4068927529644 := by decide +kernel
  refine ⟨(band2327_bank_ok 137 190 42 1901 80832888832 37902732 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 190 42 37902732 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank4 : P1_7.Bank := ⟨⟨155,215,47,2251⟩,115657932800,61311840⟩
theorem free4 : TransitionSources.Free 2326 5 bank4 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 5 bank4) 2326 = 4793098004784 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 5 bank4) 2327 = 7066166852016 := by decide +kernel
  refine ⟨(band2327_bank_ok 155 215 47 2251 115657932800 61311840 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 215 47 61311840 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank5 : P1_7.Bank := ⟨⟨192,266,59,2846⟩,220738355200,144192301⟩
theorem free5 : TransitionSources.Free 2326 9 bank5 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 9 bank5) 2326 = 8615810243196 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 9 bank5) 2327 = 15254131553622 := by decide +kernel
  refine ⟨(band2327_bank_ok 192 266 59 2846 220738355200 144192301 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 266 59 144192301 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank6 : P1_7.Bank := ⟨⟨206,285,64,3831⟩,274418892800,191426557⟩
theorem free6 : TransitionSources.Free 2326 12 bank6 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 12 bank6) 2326 = 16338240500652 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 12 bank6) 2327 = 31095243544144 := by decide +kernel
  refine ⟨(band2327_bank_ok 206 285 64 3831 274418892800 191426557 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 285 64 191426557 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank7 : P1_7.Bank := ⟨⟨214,297,66,2459⟩,305712857088,223698864⟩
theorem free7 : TransitionSources.Free 2326 9 bank7 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 9 bank7) 2326 = 6840417502890 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 9 bank7) 2327 = 13602396327690 := by decide +kernel
  refine ⟨(band2327_bank_ok 214 297 66 2459 305712857088 223698864 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 297 66 223698864 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank8 : P1_7.Bank := ⟨⟨253,351,78,2768⟩,503341383680,434522864⟩
theorem free8 : TransitionSources.Free 2326 12 bank8 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 12 bank8) 2326 = 7253614450368 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 12 bank8) 2327 = 20984325130041 := by decide +kernel
  refine ⟨(band2327_bank_ok 253 351 78 2768 503341383680 434522864 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 351 78 434522864 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank9 : P1_7.Bank := ⟨⟨272,377,83,5630⟩,619869372416,573233613⟩
theorem free9 : TransitionSources.Free 2326 20 bank9 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 20 bank9) 2326 = 25346666979132 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 20 bank9) 2327 = 94359079155414 := by decide +kernel
  refine ⟨(band2327_bank_ok 272 377 83 5630 619869372416 573233613 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 377 83 573233613 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank10 : P1_7.Bank := ⟨⟨310,430,97,3142⟩,933129093120,985806433⟩
theorem free10 : TransitionSources.Free 2326 16 bank10 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 16 bank10) 2326 = 4684576439900 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 16 bank10) 2327 = 36677946687046 := by decide +kernel
  refine ⟨(band2327_bank_ok 310 430 97 3142 933129093120 985806433 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 430 97 985806433 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank11 : P1_7.Bank := ⟨⟨276,383,86,8410⟩,657687052288,619714957⟩
theorem free11 : TransitionSources.Free 2326 23 bank11 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 23 bank11) 2326 = 55823023464884 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 23 bank11) 2327 = 219697419890260 := by decide +kernel
  refine ⟨(band2327_bank_ok 276 383 86 8410 657687052288 619714957 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 383 86 619714957 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank12 : P1_7.Bank := ⟨⟨388,538,121,3631⟩,1819511357440,2400933278⟩
theorem free12 : TransitionSources.Free 2326 21 bank12 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 21 bank12) 2326 = 6137397401920 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 21 bank12) 2327 = 87276146671712 := by decide +kernel
  refine ⟨(band2327_bank_ok 388 538 121 3631 1819511357440 2400933278 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 538 121 2400933278 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank13 : P1_7.Bank := ⟨⟨522,724,162,5861⟩,4400964698112,7812267014⟩
theorem free13 : TransitionSources.Free 2326 37 bank13 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 37 bank13) 2326 = 10865702077569 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 37 bank13) 2327 = 508750586225466 := by decide +kernel
  refine ⟨(band2327_bank_ok 522 724 162 5861 4400964698112 7812267014 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 724 162 7812267014 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank14 : P1_7.Bank := ⟨⟨399,553,124,9507⟩,1972895744000,2672787483⟩
theorem free14 : TransitionSources.Free 2326 36 bank14 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 36 bank14) 2326 = 7922032526422 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 36 bank14) 2327 = 608144384998444 := by decide +kernel
  refine ⟨(band2327_bank_ok 399 553 124 9507 1972895744000 2672787483 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 553 124 2672787483 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank15 : P1_7.Bank := ⟨⟨559,775,172,50530⟩,5366645522432,10184948042⟩
theorem free15 : TransitionSources.Free 2326 64 bank15 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 64 bank15) 2326 = 36508525821352 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 64 bank15) 2327 = 44833259565553472 := by decide +kernel
  refine ⟨(band2327_bank_ok 559 775 172 50530 5366645522432 10184948042 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 775 172 10184948042 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank16 : P1_7.Bank := ⟨⟨902,1251,281,11466⟩,22686661345280,69511525887⟩
theorem free16 : TransitionSources.Free 2326 77 bank16 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 77 bank16) 2326 = 174624574939154 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 77 bank16) 2327 = 9684170259562996 := by decide +kernel
  refine ⟨(band2327_bank_ok 902 1251 281 11466 22686661345280 69511525887 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 1251 281 69511525887 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank17 : P1_7.Bank := ⟨⟨828,1148,256,177967⟩,17456501882880,49047024630⟩
theorem free17 : TransitionSources.Free 2326 103 bank17 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 103 bank17) 2326 = 183724614682896 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 103 bank17) 2327 = 1766667978127826256 := by decide +kernel
  refine ⟨(band2327_bank_ok 828 1148 256 177967 17456501882880 49047024630 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 1148 256 49047024630 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank18 : P1_7.Bank := ⟨⟨273,380,79,46272⟩,602113310720,566001366⟩
theorem free18 : TransitionSources.Free 2326 25 bank18 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 25 bank18) 2326 = 2903619889171624 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 25 bank18) 2327 = 7500977267032828 := by decide +kernel
  refine ⟨(band2327_bank_ok 273 380 79 46272 602113310720 566001366 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 380 79 566001366 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank19 : P1_7.Bank := ⟨⟨279,388,83,62695⟩,656015360000,628633573⟩
theorem free19 : TransitionSources.Free 2326 27 bank19 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 27 bank19) 2326 = 3647578251320624 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 27 bank19) 2327 = 12742572955520608 := by decide +kernel
  refine ⟨(band2327_bank_ok 279 388 83 62695 656015360000 628633573 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 388 83 628633573 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank20 : P1_7.Bank := ⟨⟨273,380,80,29985⟩,607870255104,571535615⟩
theorem free20 : TransitionSources.Free 2326 25 bank20 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 25 bank20) 2326 = 1067193974855426 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 25 bank20) 2327 = 3009886366999666 := by decide +kernel
  refine ⟨(band2327_bank_ok 273 380 80 29985 607870255104 571535615 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 380 80 571535615 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

abbrev bank21 : P1_7.Bank := ⟨⟨1283,1781,395,17076⟩,64607380045824,282195384964⟩
theorem free21 : TransitionSources.Free 2326 116 bank21 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 116 bank21) 2326 = 745284361030870 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 116 bank21) 2327 = 60015850604360870 := by decide +kernel
  refine ⟨(band2327_bank_ok 1283 1781 395 17076 64607380045824 282195384964 (by decide) (by decide) (by decide) (by decide +kernel) (_root_.ZPoleFast.certified_of_fast 1781 395 282195384964 (by decide) (by decide +kernel))), by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

def head : Request := ⟨_root_.Research6969.TransitionBanks.bank154 9753,12,3,2,436971,3⟩
private theorem headCover : Cover (Triangular head) 2335 2326 [2326, 2329, 2335] := ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩

def plan : Plan where
  last := 21
  reserve i := ![0, 1, 2, 3, 5, 9, 12, 9, 12, 20, 16, 23, 21, 37, 36, 64, 77, 103, 25, 27, 25, 116] i
  bank i := ![bank0, bank1, bank2, bank3, bank4, bank5, bank6, bank7, bank8, bank9, bank10, bank11, bank12, bank13, bank14, bank15, bank16, bank17, bank18, bank19, bank20, bank21] i
  head := head
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 14, 13]
  historyValues := [![14018, 177323, 827091, 4674767],
    ![23965/2, 629165/4, 1423985/2, 16511829/4],
    ![17372/3, 682054/9, 630208, 3356224],
    ![3599, 183199/4, 3320642/9, 6180151/3],
    ![16211/9, 841061/36, 3834667/16, 5067001/4],
    ![40369/50, 1059247/100, 4791410/49, 27757038/49],
    ![86978/169, 1275462/169, 436734/5, 27757038/49],
    ![86978/169, 1275462/169, 436734/5, 23982627/49],
    ![86978/169, 1231294/169, 1943136/25, 8998768/27],
    ![86978/169, 1231294/169, 1943136/25, 8998768/27],
    ![86978/169, 1231294/169, 1943136/25, 8998768/27],
    ![233764/529, 1231294/169, 1943136/25, 8998768/27],
    ![233764/529, 1231294/169, 16100492/225, 35413143/128],
    ![233764/529, 15604661/2738, 8689398/169, 34351321/144],
    ![42665/108, 15604661/2738, 8689398/169, 34351321/144],
    ![588235/1922, 15604661/2738, 8689398/169, 34351321/144],
    ![588235/1922, 14069439/2738, 126316530/2809, 3651921/16],
    ![2809786/9801, 14069439/2738, 126316530/2809, 3651921/16],
    ![2809786/9801, 14069439/2738, 126316530/2809, 3651921/16],
    ![2809786/9801, 14069439/2738, 126316530/2809, 3651921/16],
    ![2809786/9801, 14069439/2738, 126316530/2809, 3651921/16],
    ![2809786/9801, 6755355/1369, 54994977/1280, 2024929/9]]

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 7, 6, 0, 1, 12, 11, 1, 0, 0, 0, 3, 0, 0, 0, 0, 4, 25, 23, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 37, 35] (by decide +kernel)

theorem sources (U : ℕ) (hU : 9753 ≤ U) :
    plan.Sources 2326 (Band.near).last (_root_.Research6969.TransitionBanks.bank154 U) 128637 2 2 308334 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 9753, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,
    by decide, by decide, by decide, rfl, rfl, rfl, hU, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, headCover⟩⟩
  intro i; fin_cases i
  · exact free0
  · exact free1
  · exact free2
  · exact free3
  · exact free4
  · exact free5
  · exact free6
  · exact free7
  · exact free8
  · exact free9
  · exact free10
  · exact free11
  · exact free12
  · exact free13
  · exact free14
  · exact free15
  · exact free16
  · exact free17
  · exact free18
  · exact free19
  · exact free20
  · exact free21

def price : Pricing :=
  ⟨3266691256554373/6194648735285248, 4594348983061954369380465/6357874940319421222617088, [384071470, 332593380, 209233567, 125395735, 72375067, 30874304, 26305018, 26305018, 45237720, 45237720, 45237720, 43818370, 62582029, 49444856, 80820631, 90940374, 140372020, 34741569, 50187847, 30072353, 121806880, 207050691], [893623, 1034663, 1782848, 3111760, 5535721, 13234532, 15567183, 15567183, 8971005, 8971005, 8971005, 9265452, 6430257, 8191166, 4931802, 4366629, 2760973, 11740338, 8063617, 13592152, 3212053, 1800790], ![109906647796620, 1635849817044, 190905947200, 4914441090], 205086185782914385⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 35 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 41 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 41 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 24 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 24 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 24 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 25 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 17 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 22 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 31 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 21 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 36 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.SeedTwoPrimary

namespace Koala6971.Band2327.SeedThreePrimary
open Research6970.Height2313.Lower6960.Prefix6969Main
open _root_.Lower6960 _root_.Research6969 _root_.Research6969.PhysicalWindow

def head : Request := ⟨_root_.Research6969.TransitionBanks.bank154 9630,12,3,2,436957,4⟩
private theorem headCover : Cover (Triangular head) 2335 2326 [2326, 2329, 2335] := ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩

def plan : Plan where
  last := 21
  reserve i := ![0, 1, 2, 3, 5, 9, 12, 9, 12, 20, 16, 23, 21, 37, 36, 64, 77, 103, 25, 27, 25, 116] i
  bank i := ![Koala6971.Band2327.SeedTwoPrimary.bank0, Koala6971.Band2327.SeedTwoPrimary.bank1, Koala6971.Band2327.SeedTwoPrimary.bank2, Koala6971.Band2327.SeedTwoPrimary.bank3, Koala6971.Band2327.SeedTwoPrimary.bank4, Koala6971.Band2327.SeedTwoPrimary.bank5, Koala6971.Band2327.SeedTwoPrimary.bank6, Koala6971.Band2327.SeedTwoPrimary.bank7, Koala6971.Band2327.SeedTwoPrimary.bank8, Koala6971.Band2327.SeedTwoPrimary.bank9, Koala6971.Band2327.SeedTwoPrimary.bank10, Koala6971.Band2327.SeedTwoPrimary.bank11, Koala6971.Band2327.SeedTwoPrimary.bank12, Koala6971.Band2327.SeedTwoPrimary.bank13, Koala6971.Band2327.SeedTwoPrimary.bank14, Koala6971.Band2327.SeedTwoPrimary.bank15, Koala6971.Band2327.SeedTwoPrimary.bank16, Koala6971.Band2327.SeedTwoPrimary.bank17, Koala6971.Band2327.SeedTwoPrimary.bank18, Koala6971.Band2327.SeedTwoPrimary.bank19, Koala6971.Band2327.SeedTwoPrimary.bank20, Koala6971.Band2327.SeedTwoPrimary.bank21] i
  head := head
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 14, 13]
  historyValues := [![14018, 176954, 825369, 4655825],
    ![23965/2, 156215, 707134, 8151795/2],
    ![17372/3, 677380/9, 630208, 3356224],
    ![3599, 363815/8, 3297272/9, 2034070],
    ![16211/9, 208820/9, 1904111/8, 5067001/4],
    ![40369/50, 105199/10, 4758692/49, 27406980/49],
    ![86978/169, 1267590/169, 436734/5, 27406980/49],
    ![86978/169, 1267590/169, 436734/5, 23680170/49],
    ![86978/169, 1221700/169, 1943136/25, 2961760/9],
    ![86978/169, 1221700/169, 1943136/25, 2961760/9],
    ![86978/169, 1221700/169, 1943136/25, 2961760/9],
    ![233764/529, 1221700/169, 1943136/25, 2961760/9],
    ![233764/529, 1221700/169, 15968144/225, 17483265/64],
    ![233764/529, 15485105/2738, 8622609/169, 34351321/144],
    ![42665/108, 15485105/2738, 8622609/169, 34351321/144],
    ![588235/1922, 15485105/2738, 8622609/169, 34351321/144],
    ![588235/1922, 6982875/1369, 125393292/2809, 681590/3],
    ![2809786/9801, 6982875/1369, 125393292/2809, 681590/3],
    ![2809786/9801, 6982875/1369, 125393292/2809, 681590/3],
    ![2809786/9801, 6982875/1369, 125393292/2809, 681590/3],
    ![2809786/9801, 6982875/1369, 125393292/2809, 681590/3],
    ![2809786/9801, 6706770/1369, 136501659/3200, 2024929/9]]

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 7, 6, 0, 1, 12, 11, 1, 0, 0, 0, 3, 0, 0, 0, 0, 4, 25, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 37, 35] (by decide +kernel)

theorem sources (U : ℕ) (hU : 9630 ≤ U) :
    plan.Sources 2326 (Band.near).last (_root_.Research6969.TransitionBanks.bank154 U) 128637 2 3 308320 := by
  refine ⟨?_, _root_.Research6969.TransitionBanks.rank154 9630, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,
    by decide, by decide, by decide, rfl, rfl, rfl, hU, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, headCover⟩⟩
  intro i; fin_cases i
  · exact Koala6971.Band2327.SeedTwoPrimary.free0
  · exact Koala6971.Band2327.SeedTwoPrimary.free1
  · exact Koala6971.Band2327.SeedTwoPrimary.free2
  · exact Koala6971.Band2327.SeedTwoPrimary.free3
  · exact Koala6971.Band2327.SeedTwoPrimary.free4
  · exact Koala6971.Band2327.SeedTwoPrimary.free5
  · exact Koala6971.Band2327.SeedTwoPrimary.free6
  · exact Koala6971.Band2327.SeedTwoPrimary.free7
  · exact Koala6971.Band2327.SeedTwoPrimary.free8
  · exact Koala6971.Band2327.SeedTwoPrimary.free9
  · exact Koala6971.Band2327.SeedTwoPrimary.free10
  · exact Koala6971.Band2327.SeedTwoPrimary.free11
  · exact Koala6971.Band2327.SeedTwoPrimary.free12
  · exact Koala6971.Band2327.SeedTwoPrimary.free13
  · exact Koala6971.Band2327.SeedTwoPrimary.free14
  · exact Koala6971.Band2327.SeedTwoPrimary.free15
  · exact Koala6971.Band2327.SeedTwoPrimary.free16
  · exact Koala6971.Band2327.SeedTwoPrimary.free17
  · exact Koala6971.Band2327.SeedTwoPrimary.free18
  · exact Koala6971.Band2327.SeedTwoPrimary.free19
  · exact Koala6971.Band2327.SeedTwoPrimary.free20
  · exact Koala6971.Band2327.SeedTwoPrimary.free21

def price : Pricing :=
  ⟨3270857999921527/6181851246886912, 9337228786227734231711581/12663265364600944235380736, [381832378, 329645685, 208208676, 124317254, 71775867, 30617797, 26305018, 26305018, 45042763, 45042763, 45042763, 43641313, 62016454, 49001384, 80353277, 90153682, 139742643, 34584225, 49951830, 29915009, 120781472, 206656892], [899758, 1042739, 1791272, 3141899, 5583330, 13347679, 15567183, 15567183, 9011172, 9011172, 9011172, 9305068, 6488210, 8267794, 4960037, 4406288, 2774768, 11794684, 8103567, 13665609, 3240709, 1804027], ![109697611411440, 1636274845468, 190049994480, 4958284770], 203439579714546335⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i; refine ⟨(bounds i).1, (bounds i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 35 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 41 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 41 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 24 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 24 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 24 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 25 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 17 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 22 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 31 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 22 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 36 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

end Koala6971.Band2327.SeedThreePrimary
