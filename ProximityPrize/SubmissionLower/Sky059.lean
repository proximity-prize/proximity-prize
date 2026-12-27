import ProximityPrize.SubmissionLower.SkyInvoice
import ProximityPrize.SubmissionLower.SkyProofTable01
import ProximityPrize.SubmissionLower.SkyProofTable02
import ProximityPrize.SubmissionLower.SkyProofTable03
import ProximityPrize.SubmissionLower.SkyProofTable04
import ProximityPrize.SubmissionLower.SkyProofTable05
import ProximityPrize.SubmissionLower.SkyProofTable06
import ProximityPrize.SubmissionLower.SkyProofTable07
import ProximityPrize.SubmissionLower.SkyProofTable08
import ProximityPrize.SubmissionLower.SkyProofTable09
import ProximityPrize.SubmissionLower.SkyProofTable10
import ProximityPrize.SubmissionLower.SkyProofTable11
import ProximityPrize.SubmissionLower.SkyProofTable12
import ProximityPrize.SubmissionLower.SkyProofTable13
import ProximityPrize.SubmissionLower.SkyProofTable14
import ProximityPrize.SubmissionLower.SkyProofTable15
import ProximityPrize.SubmissionLower.SkyProofTable16
import ProximityPrize.SubmissionLower.SkyProofTable17
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option linter.unusedSectionVars false
namespace Iris71.Certificate.Data
def gridWide : ℕ → Bin
  | 0 => tierWideStart
  | 1 => tierWideTier01
  | 2 => tierWideTier02
  | 3 => tierWideTier03
  | 4 => tierWideTier04
  | 5 => tierWideTier05
  | 6 => tierWideTier06
  | 7 => tierWideTier07
  | 8 => tierWideTier08
  | 9 => tierWideTier09
  | 10 => tierWideTier10
  | 11 => tierWideTier11
  | 12 => tierWideTier12
  | 13 => tierWideTier13
  | 14 => tierWideTier14
  | 15 => tierWideTier15
  | _ => tierWideTier16
def cutsWide : ℕ → Cutoffs880
  | 0 => ⟨paramsWide.U₀, paramsWide.U₁, paramsWide.h₀, paramsWide.h₁, paramsWide.B₀, paramsWide.B₁⟩
  | 1 => ⟨5580000, 5600000, 5380000, 5380000, 5980000, 6040000⟩
  | 2 => ⟨5660000, 5660000, 5400000, 5420000, 5800000, 6020000⟩
  | 3 => ⟨5820000, 5840000, 5480000, 5480000, 5734890, 6040000⟩
  | 4 => ⟨5820000, 5840000, 5520000, 5520000, 5680000, 6020000⟩
  | 5 => ⟨5800000, 5820000, 5580000, 5580000, 5660000, 6020000⟩
  | 6 => ⟨5800000, 5820000, 5600000, 5600000, 5680000, 6020000⟩
  | 7 => ⟨5800000, 5820000, 5600000, 5600000, 5660000, 6020000⟩
  | 8 => ⟨5820000, 5860000, 5480000, 5500000, 5600000, 5940000⟩
  | 9 => ⟨5820000, 5840000, 5480000, 5500000, 5560000, 5940000⟩
  | 10 => ⟨5840000, 5860000, 5480000, 5500000, 5540000, 5940000⟩
  | 11 => ⟨5820000, 5840000, 5560000, 5560000, 5600000, 5980000⟩
  | 12 => ⟨5800000, 5820000, 5620000, 5620000, 5620000, 6000000⟩
  | 13 => ⟨5800000, 5820000, 5620000, 5620000, 5700000, 6050547⟩
  | 14 => ⟨5740000, 5740000, 5580000, 5600000, 5740000, 6060000⟩
  | 15 => ⟨5580000, 5580000, 5520000, 5540000, 5840000, 6080000⟩
  | _ => ⟨5760000, 5760000, 5440000, 5440000, 6116799, 6138116⟩
def gridParamsWide (i : ℕ) : Parameters :=
  let w := cutsWide i
  { paramsWide with
    U₀ := w.g₀
    U₁ := w.g₁
    h₀ := w.h₀
    h₁ := w.h₁
    B₀ := w.c₀
    B₁ := w.c₁ }
theorem selectWide {ι κ : Type*} {Q : ℚ} {L : Layers (rat 100000000 paramsWide.mass)}
    (H : Pressure L (rat 100000000 250000) (rat 100000000 paramsWide.gap) (rat 100000000 205000) Q) :
    ∃ i < 17, (gridWide i).Selected L Q ∧ (gridWide i).LinkedValid (gridParamsWide i) Q ι κ := by
  rcases lt_or_ge Q (rat 200 900) with hi|lo1
  · exact ⟨0,by decide,⟨hi.le,X880_0pay⟩,validBinWideStart.link⟩
  rcases lt_or_ge Q (rat 200 3000) with hi|lo2
  · exact ⟨1,by decide,⟨hi.le,XWideTier01pay H lo1⟩,validBinWideTier01 lo1⟩
  rcases lt_or_ge Q (rat 200 4095) with hi|lo3
  · exact ⟨2,by decide,⟨hi.le,XWideTier02pay H lo2⟩,validBinWideTier02 lo2⟩
  rcases lt_or_ge Q (rat 200 4338) with hi|lo4
  · exact ⟨3,by decide,⟨hi.le,XWideTier03pay H lo3⟩,validBinWideTier03 lo3⟩
  rcases lt_or_ge Q (rat 200 4511) with hi|lo5
  · exact ⟨4,by decide,⟨hi.le,XWideTier04pay H lo4⟩,validBinWideTier04 lo4⟩
  rcases lt_or_ge Q (rat 200 4646) with hi|lo6
  · exact ⟨5,by decide,⟨hi.le,XWideTier05pay H lo5⟩,validBinWideTier05 lo5⟩
  rcases lt_or_ge Q (rat 200 4761) with hi|lo7
  · exact ⟨6,by decide,⟨hi.le,XWideTier06pay H lo6⟩,validBinWideTier06 lo6⟩
  rcases lt_or_ge Q (rat 200 4866) with hi|lo8
  · exact ⟨7,by decide,⟨hi.le,XWideTier07pay H lo7⟩,validBinWideTier07 lo7⟩
  rcases lt_or_ge Q (rat 200 4966) with hi|lo9
  · exact ⟨8,by decide,⟨hi.le,XWideTier08pay H lo8⟩,validBinWideTier08 lo8⟩
  rcases lt_or_ge Q (rat 200 5065) with hi|lo10
  · exact ⟨9,by decide,⟨hi.le,XWideTier09pay H lo9⟩,validBinWideTier09 lo9⟩
  rcases lt_or_ge Q (rat 200 5167) with hi|lo11
  · exact ⟨10,by decide,⟨hi.le,XWideTier10pay H lo10⟩,validBinWideTier10 lo10⟩
  rcases lt_or_ge Q (rat 200 5277) with hi|lo12
  · exact ⟨11,by decide,⟨hi.le,XWideTier11pay H lo11⟩,validBinWideTier11 lo11⟩
  rcases lt_or_ge Q (rat 200 5400) with hi|lo13
  · exact ⟨12,by decide,⟨hi.le,XWideTier12pay H lo12⟩,validBinWideTier12 lo12⟩
  rcases lt_or_ge Q (rat 200 5546) with hi|lo14
  · exact ⟨13,by decide,⟨hi.le,XWideTier13pay H lo13⟩,validBinWideTier13 lo13⟩
  rcases lt_or_ge Q (rat 200 5766) with hi|lo15
  · exact ⟨14,by decide,⟨hi.le,XWideTier14pay H lo14⟩,validBinWideTier14 lo14⟩
  rcases lt_or_ge Q (rat 200 6102) with hi|lo16
  · exact ⟨15,by decide,⟨hi.le,XWideTier15pay H lo15⟩,validBinWideTier15 lo15⟩
  exact ⟨16,by decide,⟨(capWide H).le,XWideTier16pay H lo16⟩,validBinWideTier16 lo16⟩
def grid880 : ℕ → Bin
  | 0 => tier880Start
  | 1 => tier880Tier01
  | 2 => tier880Tier02
  | 3 => tier880Tier03
  | 4 => tier880Tier04
  | 5 => tier880Tier05
  | 6 => tier880Tier06
  | 7 => tier880Tier07
  | 8 => tier880Tier08
  | 9 => tier880Tier09
  | 10 => tier880Tier10
  | 11 => tier880Tier11
  | 12 => tier880Tier12
  | 13 => tier880Tier13
  | 14 => tier880Tier14
  | 15 => tier880Tier15
  | 16 => tier880Tier16
  | _ => tier880Tier17
def cuts880 : ℕ → Cutoffs880
  | 0 => ⟨params880.U₀, params880.U₁, params880.h₀, params880.h₁, params880.B₀, params880.B₁⟩
  | 1 => ⟨5380000, 5380000, 5300000, 5300000, 5300000, 5520000⟩
  | 2 => ⟨5540000, 5560000, 5420000, 5440000, 5380000, 5610161⟩
  | 3 => ⟨5620000, 5640000, 5580000, 5600000, 5420000, 5680000⟩
  | 4 => ⟨5620000, 5640000, 5560000, 5580000, 5363982, 5660000⟩
  | 5 => ⟨5640000, 5660000, 5540000, 5560000, 5363093, 5669629⟩
  | 6 => ⟨5620000, 5620000, 5520000, 5540000, 5357281, 5660000⟩
  | 7 => ⟨5620000, 5620000, 5660000, 5680000, 5420000, 5646923⟩
  | 8 => ⟨5640000, 5640000, 5680000, 5700000, 5440000, 5658146⟩
  | 9 => ⟨5640000, 5640000, 5680000, 5680000, 5410915, 5646923⟩
  | 10 => ⟨5640000, 5640000, 5680000, 5680000, 5379959, 5646923⟩
  | 11 => ⟨5660000, 5660000, 5660000, 5680000, 5358162, 5646923⟩
  | 12 => ⟨5660000, 5660000, 5660000, 5680000, 5358162, 5646923⟩
  | 13 => ⟨5660000, 5660000, 5620000, 5640000, 5349883, 5660000⟩
  | 14 => ⟨5660000, 5660000, 5620000, 5640000, 5349883, 5660000⟩
  | 15 => ⟨5640000, 5640000, 5600000, 5620000, 5349883, 5660000⟩
  | 16 => ⟨5620000, 5640000, 5560000, 5580000, 5346814, 5680000⟩
  | _ => ⟨6060000, 6060000, 5480000, 5480000, 5360000, 5693530⟩
def gridParams880 (i : ℕ) : Parameters :=
  let w := cuts880 i
  { params880 with
    U₀ := w.g₀
    U₁ := w.g₁
    h₀ := w.h₀
    h₁ := w.h₁
    B₀ := w.c₀
    B₁ := w.c₁ }
theorem select880 {ι κ : Type*} {Q : ℚ} {L : Layers (rat 100000000 params880.mass)}
    (H : Pressure L (rat 100000000 250000) (rat 100000000 params880.gap) (rat 100000000 205000) Q) :
    ∃ i < 18, (grid880 i).Selected L Q ∧ (grid880 i).LinkedValid (gridParams880 i) Q ι κ := by
  rcases lt_or_ge Q (rat 200 900) with hi|lo1
  · exact ⟨0,by decide,⟨hi.le,X880_0pay⟩,validBin880Start.link⟩
  rcases lt_or_ge Q (rat 200 3000) with hi|lo2
  · exact ⟨1,by decide,⟨hi.le,X880Tier01pay H lo1⟩,validBin880Tier01 lo1⟩
  rcases lt_or_ge Q (rat 200 4269) with hi|lo3
  · exact ⟨2,by decide,⟨hi.le,X880Tier02pay H lo2⟩,validBin880Tier02 lo2⟩
  rcases lt_or_ge Q (rat 200 4595) with hi|lo4
  · exact ⟨3,by decide,⟨hi.le,X880Tier03pay H lo3⟩,validBin880Tier03 lo3⟩
  rcases lt_or_ge Q (rat 200 4851) with hi|lo5
  · exact ⟨4,by decide,⟨hi.le,X880Tier04pay H lo4⟩,validBin880Tier04 lo4⟩
  rcases lt_or_ge Q (rat 200 5056) with hi|lo6
  · exact ⟨5,by decide,⟨hi.le,X880Tier05pay H lo5⟩,validBin880Tier05 lo5⟩
  rcases lt_or_ge Q (rat 200 5225) with hi|lo7
  · exact ⟨6,by decide,⟨hi.le,X880Tier06pay H lo6⟩,validBin880Tier06 lo6⟩
  rcases lt_or_ge Q (rat 200 5389) with hi|lo8
  · exact ⟨7,by decide,⟨hi.le,X880Tier07pay H lo7⟩,validBin880Tier07 lo7⟩
  rcases lt_or_ge Q (rat 200 5536) with hi|lo9
  · exact ⟨8,by decide,⟨hi.le,X880Tier08pay H lo8⟩,validBin880Tier08 lo8⟩
  rcases lt_or_ge Q (rat 200 5669) with hi|lo10
  · exact ⟨9,by decide,⟨hi.le,X880Tier09pay H lo9⟩,validBin880Tier09 lo9⟩
  rcases lt_or_ge Q (rat 200 5795) with hi|lo11
  · exact ⟨10,by decide,⟨hi.le,X880Tier10pay H lo10⟩,validBin880Tier10 lo10⟩
  rcases lt_or_ge Q (rat 200 5918) with hi|lo12
  · exact ⟨11,by decide,⟨hi.le,X880Tier11pay H lo11⟩,validBin880Tier11 lo11⟩
  rcases lt_or_ge Q (rat 200 6043) with hi|lo13
  · exact ⟨12,by decide,⟨hi.le,X880Tier12pay H lo12⟩,validBin880Tier12 lo12⟩
  rcases lt_or_ge Q (rat 200 6179) with hi|lo14
  · exact ⟨13,by decide,⟨hi.le,X880Tier13pay H lo13⟩,validBin880Tier13 lo13⟩
  rcases lt_or_ge Q (rat 200 6338) with hi|lo15
  · exact ⟨14,by decide,⟨hi.le,X880Tier14pay H lo14⟩,validBin880Tier14 lo14⟩
  rcases lt_or_ge Q (rat 200 6547) with hi|lo16
  · exact ⟨15,by decide,⟨hi.le,X880Tier15pay H lo15⟩,validBin880Tier15 lo15⟩
  rcases lt_or_ge Q (rat 200 6872) with hi|lo17
  · exact ⟨16,by decide,⟨hi.le,X880Tier16pay H lo16⟩,validBin880Tier16 lo16⟩
  exact ⟨17,by decide,⟨(cap880 H).le,X880Tier17pay H lo17⟩,validBin880Tier17 lo17⟩
def gridBase : ℕ → Bin
  | 0 => tierBaseStart
  | 1 => tierBaseTier01
  | 2 => tierBaseTier02
  | 3 => tierBaseTier03
  | 4 => tierBaseTier04
  | 5 => tierBaseTier05
  | 6 => tierBaseTier06
  | 7 => tierBaseTier07
  | 8 => tierBaseTier08
  | 9 => tierBaseTier09
  | 10 => tierBaseTier10
  | 11 => tierBaseTier11
  | 12 => tierBaseTier12
  | 13 => tierBaseTier13
  | 14 => tierBaseTier14
  | 15 => tierBaseTier15
  | 16 => tierBaseTier16
  | 17 => tierBaseTier17
  | 18 => tierBaseTier18
  | 19 => tierBaseTier19
  | 20 => tierBaseTier20
  | 21 => tierBaseTier21
  | 22 => tierBaseTier22
  | _ => tierBaseTier23
def cutsBase : ℕ → Cutoffs880
  | 0 => ⟨paramsBase.U₀, paramsBase.U₁, paramsBase.h₀, paramsBase.h₁, paramsBase.B₀, paramsBase.B₁⟩
  | 1 => ⟨5300000, 5300000, 5300000, 5300000, 5300000, 5300000⟩
  | 2 => ⟨5300000, 5300000, 5400000, 5420000, 5300000, 5300000⟩
  | 3 => ⟨5340000, 5360000, 5460000, 5480000, 5300000, 5300000⟩
  | 4 => ⟨5380000, 5400000, 5480000, 5480000, 5345793, 5368808⟩
  | 5 => ⟨5420000, 5440000, 5520000, 5520000, 5383900, 5400000⟩
  | 6 => ⟨5460000, 5480000, 5540000, 5540000, 5422227, 5440000⟩
  | 7 => ⟨5500000, 5500000, 5560000, 5580000, 5455649, 5458594⟩
  | 8 => ⟨5500000, 5520000, 5600000, 5600000, 5480000, 5484910⟩
  | 9 => ⟨5500000, 5500000, 5620000, 5640000, 5500000, 5515247⟩
  | 10 => ⟨5500000, 5520000, 5660000, 5660000, 5537575, 5549687⟩
  | 11 => ⟨5500000, 5520000, 5640000, 5660000, 5540000, 5553286⟩
  | 12 => ⟨5500000, 5520000, 5620000, 5640000, 5540000, 5553286⟩
  | 13 => ⟨5500000, 5520000, 5600000, 5620000, 5540000, 5553286⟩
  | 14 => ⟨5520000, 5540000, 5580000, 5600000, 5541258, 5553025⟩
  | 15 => ⟨5500000, 5520000, 5560000, 5580000, 5549620, 5551322⟩
  | 16 => ⟨5520000, 5520000, 5540000, 5560000, 5549620, 5551322⟩
  | 17 => ⟨5600000, 5600000, 5520000, 5540000, 5549613, 5558212⟩
  | 18 => ⟨5680000, 5680000, 5480000, 5500000, 5549620, 5551322⟩
  | 19 => ⟨5780000, 5780000, 5440000, 5460000, 5549613, 5558212⟩
  | 20 => ⟨5920000, 5920000, 5400000, 5420000, 5544292, 5560000⟩
  | 21 => ⟨6080000, 6080000, 5440000, 5460000, 5544107, 5560000⟩
  | 22 => ⟨6320000, 6320000, 5440000, 5460000, 5544107, 5560000⟩
  | _ => ⟨6960000, 6960000, 5500000, 5500000, 5538824, 5560000⟩
def gridParamsBase (i : ℕ) : Parameters :=
  let w := cutsBase i
  { paramsBase with
    U₀ := w.g₀
    U₁ := w.g₁
    h₀ := w.h₀
    h₁ := w.h₁
    B₀ := w.c₀
    B₁ := w.c₁ }
theorem selectBase {ι κ : Type*} {Q : ℚ} {L : Layers (rat 100000000 paramsBase.mass)}
    (H : Pressure L (rat 100000000 250000) (rat 100000000 paramsBase.gap) (rat 100000000 205000) Q) :
    ∃ i < 24, (gridBase i).Selected L Q ∧ (gridBase i).LinkedValid (gridParamsBase i) Q ι κ := by
  rcases lt_or_ge Q (rat 200 900) with hi|lo1
  · exact ⟨0,by decide,⟨hi.le,XBase_0pay⟩,validBinBaseStart.link⟩
  rcases lt_or_ge Q (rat 200 3000) with hi|lo2
  · exact ⟨1,by decide,⟨hi.le,XBaseTier01pay H lo1⟩,validBinBaseTier01 lo1⟩
  rcases lt_or_ge Q (rat 200 4722) with hi|lo3
  · exact ⟨2,by decide,⟨hi.le,XBaseTier02pay H lo2⟩,validBinBaseTier02 lo2⟩
  rcases lt_or_ge Q (rat 200 5246) with hi|lo4
  · exact ⟨3,by decide,⟨hi.le,XBaseTier03pay H lo3⟩,validBinBaseTier03 lo3⟩
  rcases lt_or_ge Q (rat 200 5528) with hi|lo5
  · exact ⟨4,by decide,⟨hi.le,XBaseTier04pay H lo4⟩,validBinBaseTier04 lo4⟩
  rcases lt_or_ge Q (rat 200 5751) with hi|lo6
  · exact ⟨5,by decide,⟨hi.le,XBaseTier05pay H lo5⟩,validBinBaseTier05 lo5⟩
  rcases lt_or_ge Q (rat 200 5934) with hi|lo7
  · exact ⟨6,by decide,⟨hi.le,XBaseTier06pay H lo6⟩,validBinBaseTier06 lo6⟩
  rcases lt_or_ge Q (rat 200 6088) with hi|lo8
  · exact ⟨7,by decide,⟨hi.le,XBaseTier07pay H lo7⟩,validBinBaseTier07 lo7⟩
  rcases lt_or_ge Q (rat 200 6226) with hi|lo9
  · exact ⟨8,by decide,⟨hi.le,XBaseTier08pay H lo8⟩,validBinBaseTier08 lo8⟩
  rcases lt_or_ge Q (rat 200 6350) with hi|lo10
  · exact ⟨9,by decide,⟨hi.le,XBaseTier09pay H lo9⟩,validBinBaseTier09 lo9⟩
  rcases lt_or_ge Q (rat 200 6465) with hi|lo11
  · exact ⟨10,by decide,⟨hi.le,XBaseTier10pay H lo10⟩,validBinBaseTier10 lo10⟩
  rcases lt_or_ge Q (rat 200 6573) with hi|lo12
  · exact ⟨11,by decide,⟨hi.le,XBaseTier11pay H lo11⟩,validBinBaseTier11 lo11⟩
  rcases lt_or_ge Q (rat 200 6675) with hi|lo13
  · exact ⟨12,by decide,⟨hi.le,XBaseTier12pay H lo12⟩,validBinBaseTier12 lo12⟩
  rcases lt_or_ge Q (rat 200 6774) with hi|lo14
  · exact ⟨13,by decide,⟨hi.le,XBaseTier13pay H lo13⟩,validBinBaseTier13 lo13⟩
  rcases lt_or_ge Q (rat 200 6871) with hi|lo15
  · exact ⟨14,by decide,⟨hi.le,XBaseTier14pay H lo14⟩,validBinBaseTier14 lo14⟩
  rcases lt_or_ge Q (rat 200 6972) with hi|lo16
  · exact ⟨15,by decide,⟨hi.le,XBaseTier15pay H lo15⟩,validBinBaseTier15 lo15⟩
  rcases lt_or_ge Q (rat 200 7077) with hi|lo17
  · exact ⟨16,by decide,⟨hi.le,XBaseTier16pay H lo16⟩,validBinBaseTier16 lo16⟩
  rcases lt_or_ge Q (rat 200 7187) with hi|lo18
  · exact ⟨17,by decide,⟨hi.le,XBaseTier17pay H lo17⟩,validBinBaseTier17 lo17⟩
  rcases lt_or_ge Q (rat 200 7305) with hi|lo19
  · exact ⟨18,by decide,⟨hi.le,XBaseTier18pay H lo18⟩,validBinBaseTier18 lo18⟩
  rcases lt_or_ge Q (rat 200 7430) with hi|lo20
  · exact ⟨19,by decide,⟨hi.le,XBaseTier19pay H lo19⟩,validBinBaseTier19 lo19⟩
  rcases lt_or_ge Q (rat 200 7570) with hi|lo21
  · exact ⟨20,by decide,⟨hi.le,XBaseTier20pay H lo20⟩,validBinBaseTier20 lo20⟩
  rcases lt_or_ge Q (rat 200 7741) with hi|lo22
  · exact ⟨21,by decide,⟨hi.le,XBaseTier21pay H lo21⟩,validBinBaseTier21 lo21⟩
  rcases lt_or_ge Q (rat 200 8004) with hi|lo23
  · exact ⟨22,by decide,⟨hi.le,XBaseTier22pay H lo22⟩,validBinBaseTier22 lo22⟩
  exact ⟨23,by decide,⟨(capBase H).le,XBaseTier23pay H lo23⟩,validBinBaseTier23 lo23⟩
end Iris71.Certificate.Data

/- IrisDual -/
section
namespace Iris71.Dual
open Certificate Certificate.Data Data Finset
universe u v
variable {κ : Type v} {ι : Type u} {I : Finset ι} {r : ι → Entry} {Q : ℚ}
theorem boundWide {i : ℕ} (hi : i < 17) :
    Bound first (gridParamsWide i) catalog880 (gridWide i) 23792000000 := by
  interval_cases i
  · exact PlanWideStart.bound
  · exact PlanWideTier01.bound
  · exact PlanWideTier02.bound
  · exact PlanWideTier03.bound
  · exact PlanWideTier04.bound
  · exact PlanWideTier05.bound
  · exact PlanWideTier06.bound
  · exact PlanWideTier07.bound
  · exact PlanWideTier08.bound
  · exact PlanWideTier09.bound
  · exact PlanWideTier10.bound
  · exact PlanWideTier11.bound
  · exact PlanWideTier12.bound
  · exact PlanWideTier13.bound
  · exact PlanWideTier14.bound
  · exact PlanWideTier15.bound
  · exact PlanWideTier16.bound
theorem LinkedSources.boundWide {L : Layers (val paramsWide.mass)}
    (h : LinkedSources κ paramsWide first catalog880 I r L Q) :
    (∑ i ∈ I, (r i).N) ≤ 23792000000/100000000 := by
  obtain ⟨i,hi,hs,hv⟩ := selectWide (ι:=ι) (κ:=κ) h.pressure
  have hh : LinkedSources κ (gridParamsWide i) first catalog880 I r L Q :=
    ⟨⟨h.basic,h.localBound,h.total,h.pressure,h.sG,h.sH,h.sJ,h.g,h.h,h.H,h.J⟩,
      h.moveG,h.moveH,h.moveJ,h.weakG,h.weakH⟩
  apply (hh.sum_bound hs hv (Dual.boundWide hi)).trans
  norm_num [val,rat,unit]
theorem bound880 {i : ℕ} (hi : i < 18) :
    Bound first (gridParams880 i) catalog880 (grid880 i) 24017000000 := by
  interval_cases i
  · exact Plan880Start.bound
  · exact Plan880Tier01.bound
  · exact Plan880Tier02.bound
  · exact Plan880Tier03.bound
  · exact Plan880Tier04.bound
  · exact Plan880Tier05.bound
  · exact Plan880Tier06.bound
  · exact Plan880Tier07.bound
  · exact Plan880Tier08.bound
  · exact Plan880Tier09.bound
  · exact Plan880Tier10.bound
  · exact Plan880Tier11.bound
  · exact Plan880Tier12.bound
  · exact Plan880Tier13.bound
  · exact Plan880Tier14.bound
  · exact Plan880Tier15.bound
  · exact Plan880Tier16.bound
  · exact Plan880Tier17.bound
theorem LinkedSources.bound880 {L : Layers (val params880.mass)}
    (h : LinkedSources κ params880 first catalog880 I r L Q) :
    (∑ i ∈ I, (r i).N) ≤ 24017000000/100000000 := by
  obtain ⟨i,hi,hs,hv⟩ := select880 (ι:=ι) (κ:=κ) h.pressure
  have hh : LinkedSources κ (gridParams880 i) first catalog880 I r L Q :=
    ⟨⟨h.basic,h.localBound,h.total,h.pressure,h.sG,h.sH,h.sJ,h.g,h.h,h.H,h.J⟩,
      h.moveG,h.moveH,h.moveJ,h.weakG,h.weakH⟩
  apply (hh.sum_bound hs hv (Dual.bound880 hi)).trans
  norm_num [val,rat,unit]
theorem boundBase {i : ℕ} (hi : i < 24) :
    Bound first (gridParamsBase i) catalog880 (gridBase i) 24025000000 := by
  interval_cases i
  · exact PlanBaseStart.bound
  · exact PlanBaseTier01.bound
  · exact PlanBaseTier02.bound
  · exact PlanBaseTier03.bound
  · exact PlanBaseTier04.bound
  · exact PlanBaseTier05.bound
  · exact PlanBaseTier06.bound
  · exact PlanBaseTier07.bound
  · exact PlanBaseTier08.bound
  · exact PlanBaseTier09.bound
  · exact PlanBaseTier10.bound
  · exact PlanBaseTier11.bound
  · exact PlanBaseTier12.bound
  · exact PlanBaseTier13.bound
  · exact PlanBaseTier14.bound
  · exact PlanBaseTier15.bound
  · exact PlanBaseTier16.bound
  · exact PlanBaseTier17.bound
  · exact PlanBaseTier18.bound
  · exact PlanBaseTier19.bound
  · exact PlanBaseTier20.bound
  · exact PlanBaseTier21.bound
  · exact PlanBaseTier22.bound
  · exact PlanBaseTier23.bound
theorem LinkedSources.boundBase {L : Layers (val paramsBase.mass)}
    (h : LinkedSources κ paramsBase first catalog880 I r L Q) :
    (∑ i ∈ I, (r i).N) ≤ 24025000000/100000000 := by
  obtain ⟨i,hi,hs,hv⟩ := selectBase (ι:=ι) (κ:=κ) h.pressure
  have hh : LinkedSources κ (gridParamsBase i) first catalog880 I r L Q :=
    ⟨⟨h.basic,h.localBound,h.total,h.pressure,h.sG,h.sH,h.sJ,h.g,h.h,h.H,h.J⟩,
      h.moveG,h.moveH,h.moveJ,h.weakG,h.weakH⟩
  apply (hh.sum_bound hs hv (Dual.boundBase hi)).trans
  norm_num [val,rat,unit]
end Iris71.Dual
end

/- AtlasTotal71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data Iris71.Dual.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
theorem closeWide : DivisorBox.Clear paramsWide 1253020176 := by
  intro N G C Γ tab ss hh hc hSh
  obtain ⟨κ,U,M,ax,u,x,h,hi,hl,ht,hp,ha⟩ := hh
  have hu := (h.linked_sources ss hi hl ht hSh hp).boundWide
  rw [←hc] at ha
  norm_num [Census.scale] at ha
  linarith only [hu,ha]
theorem close880 : DivisorBox.Clear params880 1029795410 := by
  intro N G C Γ tab ss hh hc hSh
  obtain ⟨κ,U,M,ax,u,x,h,hi,hl,ht,hp,ha⟩ := hh
  have hu := (h.linked_sources ss hi hl ht hSh hp).bound880
  rw [←hc] at ha
  norm_num [Census.scale] at ha
  linarith only [hu,ha]
theorem closeBase : DivisorBox.Clear paramsBase 1024210244 := by
  intro N G C Γ tab ss hh hc hSh
  obtain ⟨κ,U,M,ax,u,x,h,hi,hl,ht,hp,ha⟩ := hh
  have hu := (h.linked_sources ss hi hl ht hSh hp).boundBase
  rw [←hc] at ha
  norm_num [Census.scale] at ha
  linarith only [hu,ha]
end Iris71.Geo
end
end
