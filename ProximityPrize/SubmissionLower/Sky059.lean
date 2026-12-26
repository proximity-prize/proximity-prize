import ProximityPrize.SubmissionLower.Sky065
import ProximityPrize.SubmissionLower.SkyBin1
import ProximityPrize.SubmissionLower.SkyBin2
import ProximityPrize.SubmissionLower.SkyBin3
import ProximityPrize.SubmissionLower.SkyBin4
import ProximityPrize.SubmissionLower.SkyBin5
import ProximityPrize.SubmissionLower.SkyBin6
import ProximityPrize.SubmissionLower.SkyBin7
import ProximityPrize.SubmissionLower.SkyBin8
import ProximityPrize.SubmissionLower.SkyBin9
import ProximityPrize.SubmissionLower.SkyBin10
import ProximityPrize.SubmissionLower.SkyBin11
import ProximityPrize.SubmissionLower.SkyBin12
import ProximityPrize.SubmissionLower.SkyBin13
import ProximityPrize.SubmissionLower.SkyBin14
import ProximityPrize.SubmissionLower.SkyBin15
import ProximityPrize.SubmissionLower.SkyBin16
import ProximityPrize.SubmissionLower.SkyBin17
import ProximityPrize.SubmissionLower.SkyBin18
import ProximityPrize.SubmissionLower.SkyBin19
import ProximityPrize.SubmissionLower.SkyBin20
import ProximityPrize.SubmissionLower.SkyBin21
import ProximityPrize.SubmissionLower.SkyBin22
import ProximityPrize.SubmissionLower.SkyBin23
import ProximityPrize.SubmissionLower.SkyVote0
import ProximityPrize.SubmissionLower.SkyVote1
import ProximityPrize.SubmissionLower.SkyVote2
import ProximityPrize.SubmissionLower.SkyVote3
import ProximityPrize.SubmissionLower.SkyVote4
import ProximityPrize.SubmissionLower.SkyVote5
import ProximityPrize.SubmissionLower.SkyVote6
import ProximityPrize.SubmissionLower.SkyVote7
import ProximityPrize.SubmissionLower.SkyVote8
import ProximityPrize.SubmissionLower.SkyVote9
import ProximityPrize.SubmissionLower.SkyVote10
import ProximityPrize.SubmissionLower.SkyVote11
import ProximityPrize.SubmissionLower.SkyVote12
import ProximityPrize.SubmissionLower.SkyVote13
import ProximityPrize.SubmissionLower.SkyVote14
import ProximityPrize.SubmissionLower.SkyVote15
import ProximityPrize.SubmissionLower.SkyVote16
import ProximityPrize.SubmissionLower.SkyVote17
import ProximityPrize.SubmissionLower.SkyVote18
import ProximityPrize.SubmissionLower.SkyVote19
import ProximityPrize.SubmissionLower.SkyVote20
import ProximityPrize.SubmissionLower.SkyVote21
import ProximityPrize.SubmissionLower.SkyVote22
import ProximityPrize.SubmissionLower.SkyVote23
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisSchedule -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Certificate.Data
theorem validBin880_1 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 3750 ≤ Q) :
    (bin880 1).LinkedValid (paramsFor880 1) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_1Gbound x hQ h, fun x h => rows880_1Hbound x hQ h,
    fun x h => rows880_1Jbound x hQ h,
    fun x h m => rows880_1gbound x hQ h m, fun x h m => rows880_1hbound x hQ h m,
    fun x h m => rows880_1Bbound x h m⟩
theorem validBin880_2 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 3950 ≤ Q) :
    (bin880 2).LinkedValid (paramsFor880 2) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_2Gbound x hQ h, fun x h => rows880_2Hbound x hQ h,
    fun x h => rows880_2Jbound x hQ h,
    fun x h m => rows880_2gbound x hQ h m, fun x h m => rows880_2hbound x hQ h m,
    fun x h m => rows880_2Bbound x h m⟩
theorem validBin880_3 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 4265 ≤ Q) :
    (bin880 3).LinkedValid (paramsFor880 3) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_3Gbound x hQ h, fun x h => rows880_3Hbound x hQ h,
    fun x h => rows880_3Jbound x hQ h,
    fun x h m => rows880_3gbound x hQ h m, fun x h m => rows880_3hbound x hQ h m,
    fun x h m => rows880_3Bbound x h m⟩
theorem validBin880_4 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 4510 ≤ Q) :
    (bin880 4).LinkedValid (paramsFor880 4) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_4Gbound x hQ h, fun x h => rows880_4Hbound x hQ h,
    fun x h => rows880_4Jbound x hQ h,
    fun x h m => rows880_4gbound x hQ h m, fun x h m => rows880_4hbound x hQ h m,
    fun x h m => rows880_4Bbound x h m⟩
theorem validBin880_5 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 4710 ≤ Q) :
    (bin880 5).LinkedValid (paramsFor880 5) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_5Gbound x hQ h, fun x h => rows880_5Hbound x hQ h,
    fun x h => rows880_5Jbound x hQ h,
    fun x h m => rows880_5gbound x hQ h m, fun x h m => rows880_5hbound x hQ h m,
    fun x h m => rows880_5Bbound x h m⟩
theorem validBin880_6 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 4845 ≤ Q) :
    (bin880 6).LinkedValid (paramsFor880 6) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_6Gbound x hQ h, fun x h => rows880_6Hbound x hQ h,
    fun x h => rows880_6Jbound x hQ h,
    fun x h m => rows880_6gbound x hQ h m, fun x h m => rows880_6hbound x hQ h m,
    fun x h m => rows880_6Bbound x h m⟩
theorem validBin880_7 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 4970 ≤ Q) :
    (bin880 7).LinkedValid (paramsFor880 7) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_7Gbound x hQ h, fun x h => rows880_7Hbound x hQ h,
    fun x h => rows880_7Jbound x hQ h,
    fun x h m => rows880_7gbound x hQ h m, fun x h m => rows880_7hbound x hQ h m,
    fun x h m => rows880_7Bbound x h m⟩
theorem validBin880_8 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 5065 ≤ Q) :
    (bin880 8).LinkedValid (paramsFor880 8) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_8Gbound x hQ h, fun x h => rows880_8Hbound x hQ h,
    fun x h => rows880_8Jbound x hQ h,
    fun x h m => rows880_8gbound x hQ h m, fun x h m => rows880_8hbound x hQ h m,
    fun x h m => rows880_8Bbound x h m⟩
theorem validBin880_9 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 5160 ≤ Q) :
    (bin880 9).LinkedValid (paramsFor880 9) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_9Gbound x hQ h, fun x h => rows880_9Hbound x hQ h,
    fun x h => rows880_9Jbound x hQ h,
    fun x h m => rows880_9gbound x hQ h m, fun x h m => rows880_9hbound x hQ h m,
    fun x h m => rows880_9Bbound x h m⟩
theorem validBin880_10 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 5280 ≤ Q) :
    (bin880 10).LinkedValid (paramsFor880 10) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_10Gbound x hQ h, fun x h => rows880_10Hbound x hQ h,
    fun x h => rows880_10Jbound x hQ h,
    fun x h m => rows880_10gbound x hQ h m, fun x h m => rows880_10hbound x hQ h m,
    fun x h m => rows880_10Bbound x h m⟩
theorem validBin880_11 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 5380 ≤ Q) :
    (bin880 11).LinkedValid (paramsFor880 11) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_11Gbound x hQ h, fun x h => rows880_11Hbound x hQ h,
    fun x h => rows880_11Jbound x hQ h,
    fun x h m => rows880_11gbound x hQ h m, fun x h m => rows880_11hbound x hQ h m,
    fun x h m => rows880_11Bbound x h m⟩
theorem validBin880_12 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 5480 ≤ Q) :
    (bin880 12).LinkedValid (paramsFor880 12) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_12Gbound x hQ h, fun x h => rows880_12Hbound x hQ h,
    fun x h => rows880_12Jbound x hQ h,
    fun x h m => rows880_12gbound x hQ h m, fun x h m => rows880_12hbound x hQ h m,
    fun x h m => rows880_12Bbound x h m⟩
theorem validBin880_13 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 5605 ≤ Q) :
    (bin880 13).LinkedValid (paramsFor880 13) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_13Gbound x hQ h, fun x h => rows880_13Hbound x hQ h,
    fun x h => rows880_13Jbound x hQ h,
    fun x h m => rows880_13gbound x hQ h m, fun x h m => rows880_13hbound x hQ h m,
    fun x h m => rows880_13Bbound x h m⟩
theorem validBin880_14 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 5730 ≤ Q) :
    (bin880 14).LinkedValid (paramsFor880 14) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_14Gbound x hQ h, fun x h => rows880_14Hbound x hQ h,
    fun x h => rows880_14Jbound x hQ h,
    fun x h m => rows880_14gbound x hQ h m, fun x h m => rows880_14hbound x hQ h m,
    fun x h m => rows880_14Bbound x h m⟩
theorem validBin880_15 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 5855 ≤ Q) :
    (bin880 15).LinkedValid (paramsFor880 15) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_15Gbound x hQ h, fun x h => rows880_15Hbound x hQ h,
    fun x h => rows880_15Jbound x hQ h,
    fun x h m => rows880_15gbound x hQ h m, fun x h m => rows880_15hbound x hQ h m,
    fun x h m => rows880_15Bbound x h m⟩
theorem validBin880_16 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 5980 ≤ Q) :
    (bin880 16).LinkedValid (paramsFor880 16) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_16Gbound x hQ h, fun x h => rows880_16Hbound x hQ h,
    fun x h => rows880_16Jbound x hQ h,
    fun x h m => rows880_16gbound x hQ h m, fun x h m => rows880_16hbound x hQ h m,
    fun x h m => rows880_16Bbound x h m⟩
theorem validBin880_17 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 6150 ≤ Q) :
    (bin880 17).LinkedValid (paramsFor880 17) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_17Gbound x hQ h, fun x h => rows880_17Hbound x hQ h,
    fun x h => rows880_17Jbound x hQ h,
    fun x h m => rows880_17gbound x hQ h m, fun x h m => rows880_17hbound x hQ h m,
    fun x h m => rows880_17Bbound x h m⟩
theorem validBin880_18 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 6360 ≤ Q) :
    (bin880 18).LinkedValid (paramsFor880 18) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_18Gbound x hQ h, fun x h => rows880_18Hbound x hQ h,
    fun x h => rows880_18Jbound x hQ h,
    fun x h m => rows880_18gbound x hQ h m, fun x h m => rows880_18hbound x hQ h m,
    fun x h m => rows880_18Bbound x h m⟩
theorem validBin880_19 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 6570 ≤ Q) :
    (bin880 19).LinkedValid (paramsFor880 19) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_19Gbound x hQ h, fun x h => rows880_19Hbound x hQ h,
    fun x h => rows880_19Jbound x hQ h,
    fun x h m => rows880_19gbound x hQ h m, fun x h m => rows880_19hbound x hQ h m,
    fun x h m => rows880_19Bbound x h m⟩
theorem validBin880_20 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 6800 ≤ Q) :
    (bin880 20).LinkedValid (paramsFor880 20) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_20Gbound x hQ h, fun x h => rows880_20Hbound x hQ h,
    fun x h => rows880_20Jbound x hQ h,
    fun x h m => rows880_20gbound x hQ h m, fun x h m => rows880_20hbound x hQ h m,
    fun x h m => rows880_20Bbound x h m⟩
theorem validBin880_21 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 7110 ≤ Q) :
    (bin880 21).LinkedValid (paramsFor880 21) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_21Gbound x hQ h, fun x h => rows880_21Hbound x hQ h,
    fun x h => rows880_21Jbound x hQ h,
    fun x h m => rows880_21gbound x hQ h m, fun x h m => rows880_21hbound x hQ h m,
    fun x h m => rows880_21Bbound x h m⟩
theorem select880 {ι κ : Type*} {Q : ℚ} {L : Layers (rat 100000000 params880.mass)}
    (H : Pressure L (rat 100000000 250000) (rat 100000000 params880.gap) (rat 100000000 205000) Q) :
    ∃ i < 22, (bin880 i).Selected L Q ∧ (bin880 i).LinkedValid (paramsFor880 i) Q ι κ := by
  rcases lt_or_ge Q (rat 200 3750) with hi|lo1
  · exact ⟨0,by decide,⟨hi.le,X880_0pay⟩,validBin880_0.link⟩
  rcases lt_or_ge Q (rat 200 3950) with hi|lo2
  · exact ⟨1,by decide,⟨hi.le,X880_1pay H lo1⟩,validBin880_1 lo1⟩
  rcases lt_or_ge Q (rat 200 4265) with hi|lo3
  · exact ⟨2,by decide,⟨hi.le,X880_2pay H lo2⟩,validBin880_2 lo2⟩
  rcases lt_or_ge Q (rat 200 4510) with hi|lo4
  · exact ⟨3,by decide,⟨hi.le,X880_3pay H lo3⟩,validBin880_3 lo3⟩
  rcases lt_or_ge Q (rat 200 4710) with hi|lo5
  · exact ⟨4,by decide,⟨hi.le,X880_4pay H lo4⟩,validBin880_4 lo4⟩
  rcases lt_or_ge Q (rat 200 4845) with hi|lo6
  · exact ⟨5,by decide,⟨hi.le,X880_5pay H lo5⟩,validBin880_5 lo5⟩
  rcases lt_or_ge Q (rat 200 4970) with hi|lo7
  · exact ⟨6,by decide,⟨hi.le,X880_6pay H lo6⟩,validBin880_6 lo6⟩
  rcases lt_or_ge Q (rat 200 5065) with hi|lo8
  · exact ⟨7,by decide,⟨hi.le,X880_7pay H lo7⟩,validBin880_7 lo7⟩
  rcases lt_or_ge Q (rat 200 5160) with hi|lo9
  · exact ⟨8,by decide,⟨hi.le,X880_8pay H lo8⟩,validBin880_8 lo8⟩
  rcases lt_or_ge Q (rat 200 5280) with hi|lo10
  · exact ⟨9,by decide,⟨hi.le,X880_9pay H lo9⟩,validBin880_9 lo9⟩
  rcases lt_or_ge Q (rat 200 5380) with hi|lo11
  · exact ⟨10,by decide,⟨hi.le,X880_10pay H lo10⟩,validBin880_10 lo10⟩
  rcases lt_or_ge Q (rat 200 5480) with hi|lo12
  · exact ⟨11,by decide,⟨hi.le,X880_11pay H lo11⟩,validBin880_11 lo11⟩
  rcases lt_or_ge Q (rat 200 5605) with hi|lo13
  · exact ⟨12,by decide,⟨hi.le,X880_12pay H lo12⟩,validBin880_12 lo12⟩
  rcases lt_or_ge Q (rat 200 5730) with hi|lo14
  · exact ⟨13,by decide,⟨hi.le,X880_13pay H lo13⟩,validBin880_13 lo13⟩
  rcases lt_or_ge Q (rat 200 5855) with hi|lo15
  · exact ⟨14,by decide,⟨hi.le,X880_14pay H lo14⟩,validBin880_14 lo14⟩
  rcases lt_or_ge Q (rat 200 5980) with hi|lo16
  · exact ⟨15,by decide,⟨hi.le,X880_15pay H lo15⟩,validBin880_15 lo15⟩
  rcases lt_or_ge Q (rat 200 6150) with hi|lo17
  · exact ⟨16,by decide,⟨hi.le,X880_16pay H lo16⟩,validBin880_16 lo16⟩
  rcases lt_or_ge Q (rat 200 6360) with hi|lo18
  · exact ⟨17,by decide,⟨hi.le,X880_17pay H lo17⟩,validBin880_17 lo17⟩
  rcases lt_or_ge Q (rat 200 6570) with hi|lo19
  · exact ⟨18,by decide,⟨hi.le,X880_18pay H lo18⟩,validBin880_18 lo18⟩
  rcases lt_or_ge Q (rat 200 6800) with hi|lo20
  · exact ⟨19,by decide,⟨hi.le,X880_19pay H lo19⟩,validBin880_19 lo19⟩
  rcases lt_or_ge Q (rat 200 7110) with hi|lo21
  · exact ⟨20,by decide,⟨hi.le,X880_20pay H lo20⟩,validBin880_20 lo20⟩
  exact ⟨21,by decide,⟨(cap880 H).le,X880_21pay H lo21⟩,validBin880_21 lo21⟩
theorem validBinBase_1 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 3610 ≤ Q) :
    (binBase 1).LinkedValid (paramsForBase 1) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_1Gbound x hQ h, fun x h => rowsBase_1Hbound x hQ h,
    fun x h => rowsBase_1Jbound x hQ h,
    fun x h m => rowsBase_1gbound x hQ h m, fun x h m => rowsBase_1hbound x hQ h m,
    fun x h m => rowsBase_1Bbound x h m⟩
theorem validBinBase_2 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 4440 ≤ Q) :
    (binBase 2).LinkedValid (paramsForBase 2) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_2Gbound x hQ h, fun x h => rowsBase_2Hbound x hQ h,
    fun x h => rowsBase_2Jbound x hQ h,
    fun x h m => rowsBase_2gbound x hQ h m, fun x h m => rowsBase_2hbound x hQ h m,
    fun x h m => rowsBase_2Bbound x h m⟩
theorem validBinBase_3 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 5050 ≤ Q) :
    (binBase 3).LinkedValid (paramsForBase 3) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_3Gbound x hQ h, fun x h => rowsBase_3Hbound x hQ h,
    fun x h => rowsBase_3Jbound x hQ h,
    fun x h m => rowsBase_3gbound x hQ h m, fun x h m => rowsBase_3hbound x hQ h m,
    fun x h m => rowsBase_3Bbound x h m⟩
theorem validBinBase_4 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 5440 ≤ Q) :
    (binBase 4).LinkedValid (paramsForBase 4) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_4Gbound x hQ h, fun x h => rowsBase_4Hbound x hQ h,
    fun x h => rowsBase_4Jbound x hQ h,
    fun x h m => rowsBase_4gbound x hQ h m, fun x h m => rowsBase_4hbound x hQ h m,
    fun x h m => rowsBase_4Bbound x h m⟩
theorem validBinBase_5 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 5590 ≤ Q) :
    (binBase 5).LinkedValid (paramsForBase 5) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_5Gbound x hQ h, fun x h => rowsBase_5Hbound x hQ h,
    fun x h => rowsBase_5Jbound x hQ h,
    fun x h m => rowsBase_5gbound x hQ h m, fun x h m => rowsBase_5hbound x hQ h m,
    fun x h m => rowsBase_5Bbound x h m⟩
theorem validBinBase_6 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 5730 ≤ Q) :
    (binBase 6).LinkedValid (paramsForBase 6) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_6Gbound x hQ h, fun x h => rowsBase_6Hbound x hQ h,
    fun x h => rowsBase_6Jbound x hQ h,
    fun x h m => rowsBase_6gbound x hQ h m, fun x h m => rowsBase_6hbound x hQ h m,
    fun x h m => rowsBase_6Bbound x h m⟩
theorem validBinBase_7 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 5906 ≤ Q) :
    (binBase 7).LinkedValid (paramsForBase 7) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_7Gbound x hQ h, fun x h => rowsBase_7Hbound x hQ h,
    fun x h => rowsBase_7Jbound x hQ h,
    fun x h m => rowsBase_7gbound x hQ h m, fun x h m => rowsBase_7hbound x hQ h m,
    fun x h m => rowsBase_7Bbound x h m⟩
theorem validBinBase_8 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 6074 ≤ Q) :
    (binBase 8).LinkedValid (paramsForBase 8) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_8Gbound x hQ h, fun x h => rowsBase_8Hbound x hQ h,
    fun x h => rowsBase_8Jbound x hQ h,
    fun x h m => rowsBase_8gbound x hQ h m, fun x h m => rowsBase_8hbound x hQ h m,
    fun x h m => rowsBase_8Bbound x h m⟩
theorem validBinBase_9 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 6230 ≤ Q) :
    (binBase 9).LinkedValid (paramsForBase 9) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_9Gbound x hQ h, fun x h => rowsBase_9Hbound x hQ h,
    fun x h => rowsBase_9Jbound x hQ h,
    fun x h m => rowsBase_9gbound x hQ h m, fun x h m => rowsBase_9hbound x hQ h m,
    fun x h m => rowsBase_9Bbound x h m⟩
theorem validBinBase_10 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 6380 ≤ Q) :
    (binBase 10).LinkedValid (paramsForBase 10) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_10Gbound x hQ h, fun x h => rowsBase_10Hbound x hQ h,
    fun x h => rowsBase_10Jbound x hQ h,
    fun x h m => rowsBase_10gbound x hQ h m, fun x h m => rowsBase_10hbound x hQ h m,
    fun x h m => rowsBase_10Bbound x h m⟩
theorem validBinBase_11 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 6495 ≤ Q) :
    (binBase 11).LinkedValid (paramsForBase 11) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_11Gbound x hQ h, fun x h => rowsBase_11Hbound x hQ h,
    fun x h => rowsBase_11Jbound x hQ h,
    fun x h m => rowsBase_11gbound x hQ h m, fun x h m => rowsBase_11hbound x hQ h m,
    fun x h m => rowsBase_11Bbound x h m⟩
theorem validBinBase_12 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 6610 ≤ Q) :
    (binBase 12).LinkedValid (paramsForBase 12) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_12Gbound x hQ h, fun x h => rowsBase_12Hbound x hQ h,
    fun x h => rowsBase_12Jbound x hQ h,
    fun x h m => rowsBase_12gbound x hQ h m, fun x h m => rowsBase_12hbound x hQ h m,
    fun x h m => rowsBase_12Bbound x h m⟩
theorem validBinBase_13 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 6720 ≤ Q) :
    (binBase 13).LinkedValid (paramsForBase 13) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_13Gbound x hQ h, fun x h => rowsBase_13Hbound x hQ h,
    fun x h => rowsBase_13Jbound x hQ h,
    fun x h m => rowsBase_13gbound x hQ h m, fun x h m => rowsBase_13hbound x hQ h m,
    fun x h m => rowsBase_13Bbound x h m⟩
theorem validBinBase_14 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 6830 ≤ Q) :
    (binBase 14).LinkedValid (paramsForBase 14) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_14Gbound x hQ h, fun x h => rowsBase_14Hbound x hQ h,
    fun x h => rowsBase_14Jbound x hQ h,
    fun x h m => rowsBase_14gbound x hQ h m, fun x h m => rowsBase_14hbound x hQ h m,
    fun x h m => rowsBase_14Bbound x h m⟩
theorem validBinBase_15 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 6935 ≤ Q) :
    (binBase 15).LinkedValid (paramsForBase 15) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_15Gbound x hQ h, fun x h => rowsBase_15Hbound x hQ h,
    fun x h => rowsBase_15Jbound x hQ h,
    fun x h m => rowsBase_15gbound x hQ h m, fun x h m => rowsBase_15hbound x hQ h m,
    fun x h m => rowsBase_15Bbound x h m⟩
theorem validBinBase_16 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 7030 ≤ Q) :
    (binBase 16).LinkedValid (paramsForBase 16) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_16Gbound x hQ h, fun x h => rowsBase_16Hbound x hQ h,
    fun x h => rowsBase_16Jbound x hQ h,
    fun x h m => rowsBase_16gbound x hQ h m, fun x h m => rowsBase_16hbound x hQ h m,
    fun x h m => rowsBase_16Bbound x h m⟩
theorem validBinBase_17 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 7125 ≤ Q) :
    (binBase 17).LinkedValid (paramsForBase 17) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_17Gbound x hQ h, fun x h => rowsBase_17Hbound x hQ h,
    fun x h => rowsBase_17Jbound x hQ h,
    fun x h m => rowsBase_17gbound x hQ h m, fun x h m => rowsBase_17hbound x hQ h m,
    fun x h m => rowsBase_17Bbound x h m⟩
theorem validBinBase_18 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 7220 ≤ Q) :
    (binBase 18).LinkedValid (paramsForBase 18) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_18Gbound x hQ h, fun x h => rowsBase_18Hbound x hQ h,
    fun x h => rowsBase_18Jbound x hQ h,
    fun x h m => rowsBase_18gbound x hQ h m, fun x h m => rowsBase_18hbound x hQ h m,
    fun x h m => rowsBase_18Bbound x h m⟩
theorem validBinBase_19 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 7357 ≤ Q) :
    (binBase 19).LinkedValid (paramsForBase 19) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_19Gbound x hQ h, fun x h => rowsBase_19Hbound x hQ h,
    fun x h => rowsBase_19Jbound x hQ h,
    fun x h m => rowsBase_19gbound x hQ h m, fun x h m => rowsBase_19hbound x hQ h m,
    fun x h m => rowsBase_19Bbound x h m⟩
theorem validBinBase_20 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 7500 ≤ Q) :
    (binBase 20).LinkedValid (paramsForBase 20) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_20Gbound x hQ h, fun x h => rowsBase_20Hbound x hQ h,
    fun x h => rowsBase_20Jbound x hQ h,
    fun x h m => rowsBase_20gbound x hQ h m, fun x h m => rowsBase_20hbound x hQ h m,
    fun x h m => rowsBase_20Bbound x h m⟩
theorem validBinBase_21 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 7675 ≤ Q) :
    (binBase 21).LinkedValid (paramsForBase 21) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_21Gbound x hQ h, fun x h => rowsBase_21Hbound x hQ h,
    fun x h => rowsBase_21Jbound x hQ h,
    fun x h m => rowsBase_21gbound x hQ h m, fun x h m => rowsBase_21hbound x hQ h m,
    fun x h m => rowsBase_21Bbound x h m⟩
theorem validBinBase_22 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 7900 ≤ Q) :
    (binBase 22).LinkedValid (paramsForBase 22) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_22Gbound x hQ h, fun x h => rowsBase_22Hbound x hQ h,
    fun x h => rowsBase_22Jbound x hQ h,
    fun x h m => rowsBase_22gbound x hQ h m, fun x h m => rowsBase_22hbound x hQ h m,
    fun x h m => rowsBase_22Bbound x h m⟩
theorem validBinBase_23 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 8095 ≤ Q) :
    (binBase 23).LinkedValid (paramsForBase 23) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_23Gbound x hQ h, fun x h => rowsBase_23Hbound x hQ h,
    fun x h => rowsBase_23Jbound x hQ h,
    fun x h m => rowsBase_23gbound x hQ h m, fun x h m => rowsBase_23hbound x hQ h m,
    fun x h m => rowsBase_23Bbound x h m⟩
theorem selectBase {ι κ : Type*} {Q : ℚ} {L : Layers (rat 100000000 paramsBase.mass)}
    (H : Pressure L (rat 100000000 250000) (rat 100000000 paramsBase.gap) (rat 100000000 205000) Q)
    (limit : Q ≤ rat 200 8342) :
    ∃ i < 24, (binBase i).Selected L Q ∧ (binBase i).LinkedValid (paramsForBase i) Q ι κ := by
  rcases lt_or_ge Q (rat 200 3610) with hi|lo1
  · exact ⟨0,by decide,⟨hi.le,XBase_0pay⟩,validBinBase_0.link⟩
  rcases lt_or_ge Q (rat 200 4440) with hi|lo2
  · exact ⟨1,by decide,⟨hi.le,XBase_1pay H lo1⟩,validBinBase_1 lo1⟩
  rcases lt_or_ge Q (rat 200 5050) with hi|lo3
  · exact ⟨2,by decide,⟨hi.le,XBase_2pay H lo2⟩,validBinBase_2 lo2⟩
  rcases lt_or_ge Q (rat 200 5440) with hi|lo4
  · exact ⟨3,by decide,⟨hi.le,XBase_3pay H lo3⟩,validBinBase_3 lo3⟩
  rcases lt_or_ge Q (rat 200 5590) with hi|lo5
  · exact ⟨4,by decide,⟨hi.le,XBase_4pay H lo4⟩,validBinBase_4 lo4⟩
  rcases lt_or_ge Q (rat 200 5730) with hi|lo6
  · exact ⟨5,by decide,⟨hi.le,XBase_5pay H lo5⟩,validBinBase_5 lo5⟩
  rcases lt_or_ge Q (rat 200 5906) with hi|lo7
  · exact ⟨6,by decide,⟨hi.le,XBase_6pay H lo6⟩,validBinBase_6 lo6⟩
  rcases lt_or_ge Q (rat 200 6074) with hi|lo8
  · exact ⟨7,by decide,⟨hi.le,XBase_7pay H lo7⟩,validBinBase_7 lo7⟩
  rcases lt_or_ge Q (rat 200 6230) with hi|lo9
  · exact ⟨8,by decide,⟨hi.le,XBase_8pay H lo8⟩,validBinBase_8 lo8⟩
  rcases lt_or_ge Q (rat 200 6380) with hi|lo10
  · exact ⟨9,by decide,⟨hi.le,XBase_9pay H lo9⟩,validBinBase_9 lo9⟩
  rcases lt_or_ge Q (rat 200 6495) with hi|lo11
  · exact ⟨10,by decide,⟨hi.le,XBase_10pay H lo10⟩,validBinBase_10 lo10⟩
  rcases lt_or_ge Q (rat 200 6610) with hi|lo12
  · exact ⟨11,by decide,⟨hi.le,XBase_11pay H lo11⟩,validBinBase_11 lo11⟩
  rcases lt_or_ge Q (rat 200 6720) with hi|lo13
  · exact ⟨12,by decide,⟨hi.le,XBase_12pay H lo12⟩,validBinBase_12 lo12⟩
  rcases lt_or_ge Q (rat 200 6830) with hi|lo14
  · exact ⟨13,by decide,⟨hi.le,XBase_13pay H lo13⟩,validBinBase_13 lo13⟩
  rcases lt_or_ge Q (rat 200 6935) with hi|lo15
  · exact ⟨14,by decide,⟨hi.le,XBase_14pay H lo14⟩,validBinBase_14 lo14⟩
  rcases lt_or_ge Q (rat 200 7030) with hi|lo16
  · exact ⟨15,by decide,⟨hi.le,XBase_15pay H lo15⟩,validBinBase_15 lo15⟩
  rcases lt_or_ge Q (rat 200 7125) with hi|lo17
  · exact ⟨16,by decide,⟨hi.le,XBase_16pay H lo16⟩,validBinBase_16 lo16⟩
  rcases lt_or_ge Q (rat 200 7220) with hi|lo18
  · exact ⟨17,by decide,⟨hi.le,XBase_17pay H lo17⟩,validBinBase_17 lo17⟩
  rcases lt_or_ge Q (rat 200 7357) with hi|lo19
  · exact ⟨18,by decide,⟨hi.le,XBase_18pay H lo18⟩,validBinBase_18 lo18⟩
  rcases lt_or_ge Q (rat 200 7500) with hi|lo20
  · exact ⟨19,by decide,⟨hi.le,XBase_19pay H lo19⟩,validBinBase_19 lo19⟩
  rcases lt_or_ge Q (rat 200 7675) with hi|lo21
  · exact ⟨20,by decide,⟨hi.le,XBase_20pay H lo20⟩,validBinBase_20 lo20⟩
  rcases lt_or_ge Q (rat 200 7900) with hi|lo22
  · exact ⟨21,by decide,⟨hi.le,XBase_21pay H lo21⟩,validBinBase_21 lo21⟩
  rcases lt_or_ge Q (rat 200 8095) with hi|lo23
  · exact ⟨22,by decide,⟨hi.le,XBase_22pay H lo22⟩,validBinBase_22 lo22⟩
  exact ⟨23,by decide,⟨limit,XBase_23pay H lo23⟩,validBinBase_23 lo23⟩
end Iris71.Certificate.Data
end

/- IrisDual -/
section
namespace Iris71.Dual
open Certificate Certificate.Data Data Finset
universe u v
variable {κ : Type v} {ι : Type u} {I : Finset ι} {r : ι → Entry} {Q : ℚ}
theorem bound880 {i : ℕ} (hi : i < 22) :
    Bound first (paramsFor880 i) catalog880 (bin880 i) 24159173045 := by
  interval_cases i
  · exact Plan880_0.bound0
  · exact Plan880_1.bound1
  · exact Plan880_2.bound2
  · exact Plan880_3.bound3
  · exact Plan880_4.bound4
  · exact Plan880_5.bound5
  · exact Plan880_6.bound6
  · exact Plan880_7.bound7
  · exact Plan880_8.bound8
  · exact Plan880_9.bound9
  · exact Plan880_10.bound10
  · exact Plan880_11.bound11
  · exact Plan880_12.bound12
  · exact Plan880_13.bound13
  · exact Plan880_14.bound14
  · exact Plan880_15.bound15
  · exact Plan880_16.bound16
  · exact Plan880_17.bound17
  · exact Plan880_18.bound18
  · exact Plan880_19.bound19
  · exact Plan880_20.bound20
  · exact Plan880_21.bound21
theorem boundBase {i : ℕ} (hi : i < 24) :
    Bound first (paramsForBase i) catalog880 (binBase i) 24236517434 := by
  interval_cases i
  · exact PlanBase_0.bound0
  · exact PlanBase_1.bound1
  · exact PlanBase_2.bound2
  · exact PlanBase_3.bound3
  · exact PlanBase_4.bound4
  · exact PlanBase_5.bound5
  · exact PlanBase_6.bound6
  · exact PlanBase_7.bound7
  · exact PlanBase_8.bound8
  · exact PlanBase_9.bound9
  · exact PlanBase_10.bound10
  · exact PlanBase_11.bound11
  · exact PlanBase_12.bound12
  · exact PlanBase_13.bound13
  · exact PlanBase_14.bound14
  · exact PlanBase_15.bound15
  · exact PlanBase_16.bound16
  · exact PlanBase_17.bound17
  · exact PlanBase_18.bound18
  · exact PlanBase_19.bound19
  · exact PlanBase_20.bound20
  · exact PlanBase_21.bound21
  · exact PlanBase_22.bound22
  · exact PlanBase_23.bound23
theorem bound1080 {i : ℕ} (hi : i < 3) :
    Bound second params1080 catalog1080 (bin1080 i) 21000000000 := by
  interval_cases i
  · exact Plan1080_0.bound0
  · exact Plan1080_0.bound1
  · exact Plan1080_0.bound2
theorem LinkedSources.bound880 {L : Layers (val params880.mass)}
    (h : LinkedSources κ params880 first catalog880 I r L Q) :
    (∑ i ∈ I, (r i).N) ≤ 24159173045/100000000 := by
  obtain ⟨i,hi,hs,hv⟩ := select880 (ι:=ι) (κ:=κ) h.pressure
  have hh : LinkedSources κ (paramsFor880 i) first catalog880 I r L Q :=
    ⟨⟨h.basic,h.localBound,h.total,h.pressure,h.sG,h.sH,h.sJ,h.g,h.h,h.H,h.J⟩,
      h.moveG,h.moveH,h.moveJ,h.weakG,h.weakH⟩
  apply (hh.sum_bound hs hv (Dual.bound880 hi)).trans
  norm_num [val,rat,unit]
theorem LinkedSources.boundBase {L : Layers (val paramsBase.mass)}
    (h : LinkedSources κ paramsBase first catalog880 I r L Q) (hq : Q ≤ rat 200 8342) :
    (∑ i ∈ I, (r i).N) ≤ 24236517434/100000000 := by
  obtain ⟨i,hi,hs,hv⟩ := selectBase (ι:=ι) (κ:=κ) h.pressure hq
  have hh : LinkedSources κ (paramsForBase i) first catalog880 I r L Q :=
    ⟨⟨h.basic,h.localBound,h.total,h.pressure,h.sG,h.sH,h.sJ,h.g,h.h,h.H,h.J⟩,
      h.moveG,h.moveH,h.moveJ,h.weakG,h.weakH⟩
  apply (hh.sum_bound hs hv (Dual.boundBase hi)).trans
  norm_num [val,rat,unit]
theorem Sources.bound1080 {L : Layers (val params1080.mass)}
    (h : Sources κ params1080 second catalog1080 I r L Q) :
    (∑ i ∈ I, (r i).N) ≤ 210000/1000 := by
  obtain ⟨i,hi,hs,hv⟩ := select1080.{u,v,u,v,u,v,u,v,u} h.pressure
  apply (h.sum_bound hs hv (Dual.bound1080 hi)).trans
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
theorem accounted_first {tab : Layers (val params880.mass)} (ss : Survey N G C Dual.E₁ params880 tab)
    (hh : Accounted N C Dual.E₁ params880 tab Dual.first catalog880 Γ (890826954/100000000*Census.scale))
    (hc : 250500000000000000 = Γ.card) : False := by
  obtain ⟨κ,U,M,ax,u,x,h,hi,hl,ht,hp,ha⟩ := hh
  have hSh : Shadow N C Certificate.shadowGate (Certificate.shadowRate (val params880.gap)) := by
    have h₀ : Certificate.shadowRate (val params880.gap) = 0 := by
      norm_num [Certificate.shadowRate,Certificate.shadowBase,params880,Dual.val,Dual.unit,Certificate.rat]
    rw [h₀]
    intro j r d hj q
    simpa using q.four.bound
  have hu := (h.linked_sources ss hi hl ht hSh hp).bound880
  rw [←hc] at ha
  norm_num [Census.scale] at ha
  linarith only [hu,ha]
theorem accounted_base {tab : Layers (val paramsBase.mass)} (ss : Survey N G C Dual.E₁ paramsBase tab)
    (hh : Accounted N C Dual.E₁ paramsBase tab Dual.first catalog880 Γ (813482565/100000000*Census.scale))
    (hc : 250500000000000000 = Γ.card)
    (hSh : Shadow N C Certificate.shadowGate (Certificate.shadowRate (val paramsBase.gap))) : False := by
  obtain ⟨κ,U,M,ax,u,x,h,hi,hl,ht,hp,ha⟩ := hh
  have hx := (capBase (hp.pressure ss.left)).le
  have hu := (h.linked_sources ss hi hl ht hSh hp).boundBase hx
  rw [←hc] at ha
  norm_num [Census.scale] at ha
  linarith only [hu,ha]
theorem accounted_second {tab : Layers (val params1080.mass)} (ss : Survey N G C Dual.E₂ params1080 tab)
    (hh : Accounted N C Dual.E₂ params1080 tab Dual.second catalog1080 Γ (3500/100*Census.scale))
    (hc : 250500000000000000 = Γ.card) : False := by
  obtain ⟨κ,U,M,ax,u,x,h,hi,hl,ht,hp,ha⟩ := hh
  have hu := (h.sources ss hi hl ht (hp.pressure ss.left)).bound1080
  rw [←hc] at ha
  norm_num [Census.scale] at ha
  linarith only [hu,ha]
theorem high_ranges (h₁ : FirstRange) (h₂ : SecondRange) : GoalPacket7101.ExcludeSea 250500000000000000 964 5411 := by
  intro r g Γ B V F a w H hc hv lo hi hlift
  obtain ⟨U,d⟩ := obtain_supply H hv lo hi hlift
  have hl : 964 ≤ B.natDegree-a := by omega
  have hu : B.natDegree-a ≤ 5411 := by omega
  have hp : Packet g w Γ (B.natDegree-a) := ⟨r,B,V,F,a,H,hv,by omega,hc,hlift⟩
  rcases lt_or_ge (B.natDegree-a) 1468 with h|h
  · exact accounted_first (first_survey d hl hu) (h₁ hp d hl hu (by omega)) hc
  exact accounted_second (second_survey d h hu) (h₂ hp d h hu) hc
end Iris71.Geo
end
end

/- AtlasJoin71 -/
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
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
variable {l₀ : Pane} {L₁ : Finset (Ideal R)}
open Iris71.Dual.Data
theorem all_high (l : Laws params880 Dual.first catalog880 Dual.E₁)
    (l' : Laws params1080 Dual.second catalog1080 Dual.E₂)
    (a : FirstDiv) (b : SecondDiv) : GoalPacket7101.ExcludeSea 250500000000000000 964 5411 := by
  apply high_ranges
  · intro g w Γ h U₁ pk d lo hi hm
    have ht := tuning_first lo hm
    obtain ⟨hq,hp⟩ := l pk ht (Or.inl le_rfl)
    exact (first_survey d lo hi).account designed880 sched880 pk ht (by norm_num [Dual.first])
      cheap_first (fun _ hz => (scale_first lo hi).sample hz) hq hp (a pk d lo hi hm) (by norm_num)
  intro g w Γ h U₁ pk d lo hi
  have ht := tuning_second lo hi
  obtain ⟨hq,hp⟩ := l' pk ht (Or.inr lo)
  exact (second_survey d lo hi).account designed1080 sched1080 pk ht (by norm_num [Dual.second])
    cheap_second (fun _ hz => (scale_second lo hi).sample hz) hq hp (b pk d lo hi) (by norm_num)
end Iris71.Geo
end
end

/- AtlasDivJoin71 -/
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
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {V₀ : Finset K}
open Iris71.Certificate.Data Iris71.Dual.Data
theorem first_cost (l : Laws params880 Dual.first catalog880 Dual.E₁) (sl : Slender) :
    FirstDiv := by
  intro g w Γ h U₁ pk d lo hi hm
  have ht := tuning_first lo hm
  obtain ⟨hq,hp⟩ := l pk ht (Or.inl le_rfl)
  rcases high_or_shadow d (scale_first lo hi) d.pattern_first (z:=gate params880)
      (by norm_num [gate,start,params880,Dual.val,Dual.unit,Certificate.rat]) (by decide)
    with th|hSh
  · exact priced th hq rfl (by norm_num [params880,cfg880G]) (sl pk lo hi)
      (Dual.val params880.mass-1/100000000)
       (by norm_num [jointPrice,Census.scale,gate,start,params880,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,params880,Dual.val,Dual.unit,Certificate.rat])
       (11251353/100000000) (89889303/100000000) (8669094/100000000) (530107250/100000000) (33398780/100000000) (128420924/100000000)
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
       (by norm_num [CheapStatic,params880,cfg880G]) (by norm_num [Dual.E₁])
  exfalso
  have hv : DivCost ((scale_first lo hi).net g w Γ) (3*h*1000) paramsBase g w Γ (33582565/100000000) := by
    have th := tight d (scale_first lo hi) d.pattern_first (z:=gate paramsBase)
      (by norm_num [gate,start,paramsBase,Dual.val,Dual.unit,Certificate.rat])
      (reserve_full _ (by norm_num [gate,start,paramsBase,Dual.val,Dual.unit,Certificate.rat])) (by decide)
    exact priced th.priced hq rfl (by norm_num [paramsBase,cfg880G]) (sl pk lo hi)
      (Dual.val paramsBase.mass-1/100000000)
       (by norm_num [jointPrice,Census.scale,gate,start,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (33469822/100000000) (107663695/100000000) (30887563/100000000) (466999759/100000000) (85882806/100000000) (61700000/100000000)
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
       (by norm_num [CheapStatic,paramsBase,cfg880G]) (by norm_num [Dual.E₁])
  have ss := survey d (scale_first lo hi) d.pattern_first recipeBase
  have hh := ss.account designedBase schedBase pk ht (by norm_num [Dual.first])
    (show CheapStatic paramsBase from cheap_first) (fun _ hz => (scale_first lo hi).sample hz)
    hq hp hv (τ:=813482565/100000000) (by norm_num)
  have hc : 250500000000000000 = Γ.card := by
    obtain ⟨_,_,_,_,_,_,_,_,hc,_⟩ := pk
    exact hc
  apply accounted_base ss hh hc
  have hs : Certificate.shadowRate (Dual.val paramsBase.gap) = 256/100 := by
    norm_num [Certificate.shadowRate,Certificate.shadowBase,Certificate.shadowSlope,
      paramsBase,Dual.val,Dual.unit,Certificate.rat]
  have hz : Certificate.shadowGate = gate params880 := by
    norm_num [Certificate.shadowGate,Certificate.shadowHigh,params880,gate,start,
      Dual.val,Dual.unit,Certificate.rat]
  rw [hs,hz]
  exact @hSh
theorem second_cost (l : Laws params1080 Dual.second catalog1080 Dual.E₂) (sl : Slender) :
    SecondDiv := by
  intro g w Γ h U₁ pk d lo hi
  have th := tight d (scale_second lo hi) (d.pattern_second lo) (z:=gate params1080)
    (by norm_num [gate,start,params1080,Dual.val,Dual.unit,Certificate.rat])
    (reserve_full _ (by norm_num [gate,start,params1080,Dual.val,Dual.unit,Certificate.rat])) (by decide)
  exact priced th.priced (l pk (tuning_second lo hi) (Or.inr lo)).1 rfl
    (by norm_num [params1080,cfg1080G]) (sl pk (by omega) hi) (Dual.val params1080.mass-1/100000000)
     (by norm_num [jointPrice,Census.scale,gate,start,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,params1080,Dual.val,Dual.unit,Certificate.rat])
     (7663687/100000000) (93929170/100000000) (5613966/100000000) (448693746/100000000) (18791726/100000000) (126084139/100000000)
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     (by norm_num [CheapStatic,params1080,cfg1080G]) (by norm_num [Dual.E₁])
theorem high (l : Laws params880 Dual.first catalog880 Dual.E₁)
    (l' : Laws params1080 Dual.second catalog1080 Dual.E₂) (sl : Slender) :
    GoalPacket7101.ExcludeSea 250500000000000000 964 5411 :=
  all_high l l' (first_cost l sl) (second_cost l' sl)
theorem high_four (l : Laws params880 Dual.first catalog880 Dual.E₁)
    (l' : Laws params1080 Dual.second catalog1080 Dual.E₂) (q : Four) : GoalPacket7101.ExcludeSea 250500000000000000 964 5411 :=
  high l l' (slender q)
end DivisorBox
end Iris71.Geo
end
end
