import ProximityPrize.SubmissionLower.Range88
import ProximityPrize.SubmissionLower.Tray89_0
import ProximityPrize.SubmissionLower.Tray89_10
import ProximityPrize.SubmissionLower.Tray89_11
import ProximityPrize.SubmissionLower.Tray89_13
import ProximityPrize.SubmissionLower.Tray89_14
import ProximityPrize.SubmissionLower.Tray89_15
import ProximityPrize.SubmissionLower.Tray89_16
import ProximityPrize.SubmissionLower.Tray89_17
import ProximityPrize.SubmissionLower.Tray89_18
import ProximityPrize.SubmissionLower.Tray89_19
import ProximityPrize.SubmissionLower.Tray89_20
import ProximityPrize.SubmissionLower.Tray89_22
import ProximityPrize.SubmissionLower.Tray89_23
import ProximityPrize.SubmissionLower.Tray89_25
import ProximityPrize.SubmissionLower.Tray89_26
import ProximityPrize.SubmissionLower.Tray89_27
import ProximityPrize.SubmissionLower.Tray89_28
import ProximityPrize.SubmissionLower.Tray89_29
import ProximityPrize.SubmissionLower.Tray89_3
import ProximityPrize.SubmissionLower.Tray89_37
import ProximityPrize.SubmissionLower.Tray89_5
import ProximityPrize.SubmissionLower.Tray89_6
import ProximityPrize.SubmissionLower.Tray89_9

set_option autoImplicit false
-- Elaborate synchronously: async bodies here block on kernel checks, holding a thread each.
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Proof07.Retained
noncomputable section
open Pass86 Solve12.Packs
private def EC66_11 : List Band := [
⟨391,.sb 236 (.sb 129 (.st 0 (.tile tY146_60 422 35 1 (.flat 28)) (.tile tY145_59 428 37 1 (.slice 397 false 47 5 432 85 2 415 15 13 [⟨17,tY148_58,425,24,2⟩,⟨26,tY148_58,424,24,2⟩,⟨34,tY142_59,428,19,2⟩,⟨51,tY142_59,428,10,4⟩,⟨68,tY142_59,428,19,2⟩,⟨69,tY137_60,422,45,1⟩]))) (.st 0 (.tile tY144_59 428 37 1 (.slice 394 false 47 5 432 8 1 416 7 1 [⟨34,tY148_58,424,48,1⟩,⟨68,tY142_59,428,37,1⟩,⟨69,tY137_60,422,45,1⟩])) (.tile tY144_59 428 37 1 (.slice 394 false 47 5 432 170 1 416 93 2 [⟨34,tY148_58,424,48,1⟩,⟨68,tY142_59,428,19,2⟩,⟨69,tY137_60,422,45,1⟩])))) (.tile tY148_58 425 5 10 (.flat 0))⟩]
theorem emit66_11:Eligible88 66 392 → Eligible88 66 386:=range_ok88 EC66_11 (by decide +kernel)
private def EC67_9 : List Band := [
⟨391,.sb 233 (.sb 128 (.st 0 (.tile tY146_60 422 35 1 (.flat 28)) (.tile tY145_59 428 37 1 (.slice 397 false 47 5 432 84 2 415 27 7 [⟨17,tY148_58,425,24,2⟩,⟨26,tY148_58,424,24,2⟩,⟨34,tY142_59,428,19,2⟩,⟨51,tY142_59,428,19,2⟩,⟨68,tY142_59,428,19,2⟩,⟨69,tY137_60,422,45,1⟩]))) (.st 0 (.tile tY144_59 428 37 1 (.slice 394 false 47 5 432 8 1 416 7 1 [⟨34,tY148_58,424,48,1⟩,⟨68,tY142_59,428,37,1⟩,⟨69,tY137_60,422,45,1⟩])) (.tile tY144_59 428 37 1 (.slice 394 false 47 5 432 167 1 416 92 2 [⟨34,tY148_58,424,48,1⟩,⟨68,tY142_59,428,19,2⟩,⟨69,tY137_60,422,45,1⟩])))) (.tile tY148_58 425 3 16 (.flat 0))⟩]
theorem emit67_9:Eligible88 67 392 → Eligible88 67 386:=range_ok88 EC67_9 (by decide +kernel)
private def EC76_6 : List Band := [
⟨391,.sb 230 (.sb 128 (.st 0 (.tile tY145_60 422 35 1 (.flat 28)) (.tile tY144_59 428 19 2 (.slice 395 false 47 5 432 143 1 416 80 2 [⟨17,tY147_58,426,23,2⟩,⟨34,tY142_59,428,19,2⟩,⟨68,tY142_59,428,19,2⟩,⟨69,tY137_60,422,45,1⟩]))) (.st 0 (.tile tY143_59 428 19 2 (.slice 393 false 47 5 432 6 1 415 8 1 [⟨34,tY147_58,426,46,1⟩,⟨68,tY142_59,427,38,1⟩,⟨69,tY137_60,422,45,1⟩])) (.tile tY144_59 428 37 1 (.slice 395 false 47 5 433 142 1 416 80 2 [⟨34,tY147_58,426,46,1⟩,⟨68,tY142_59,427,38,1⟩,⟨69,tY137_60,422,45,1⟩])))) (.tile tY147_58 426 1 46 (.flat 0))⟩]
theorem emit76_6:Eligible88 76 392 → Eligible88 76 385:=range_ok88 EC76_6 (by decide +kernel)
private def EC140_0 : List Band := [
⟨319,.void⟩,
⟨338,.tile tY119_56 392 46 1 (.flat 0)⟩,
⟨357,.tile tY121_58 407 50 1 (.flat 0)⟩,
⟨376,.tile tY126_59 420 56 1 (.flat 0)⟩,
⟨391,.sb 113 (.st 23 (.st 0 (.tile tY142_59 425 40 1 (.flat 28)) (.sb 80 (.tile tY132_60 422 7 9 (.flat 0)) (.tile tY132_60 422 16 4 (.flat 0)))) (.sb 80 (.tile tY135_60 422 51 1 (.slice 393 false 47 5 426 65 1 416 75 1 [⟨34,tY143_58,424,24,2⟩,⟨68,tY132_60,422,49,1⟩,⟨69,tY127_61,417,41,1⟩])) (.tile tY140_59 425 40 1 (.slice 393 false 47 5 424 67 1 416 75 1 [⟨34,tY143_58,423,49,1⟩,⟨68,tY132_60,422,49,1⟩,⟨69,tY127_61,417,41,1⟩])))) (.tile tY132_60 422 2 31 (.flat 0))⟩]
theorem emit140_0:Eligible88 140 392 → Eligible88 140 282:=range_ok88 EC140_0 (by decide +kernel)
private def EC66_0 : List Band := [
⟨300,.tile tY111_53 391 120 1 (.flat 0)⟩,
⟨319,.sb 62 (.tile tY101_59 402 22 6 (.slice 336 false 47 5 411 119 1 398 27 5 [⟨31,tY128_52,394,113,1⟩,⟨62,tY113_55,393,74,1⟩,⟨63,tY113_55,386,49,1⟩])) (.tile tY113_55 399 8 17 (.flat 0))⟩,
⟨322,.sb 52 (.tile tY113_58 403 15 9 (.slice 327 false 47 5 414 119 1 400 27 5 [⟨34,tY141_52,390,94,1⟩,⟨68,tY119_56,389,73,1⟩,⟨69,tY119_56,381,47,1⟩])) (.tile tY119_56 401 9 15 (.flat 0))⟩]
theorem emit66_0:Eligible88 66 323 → Eligible88 66 282:=range_ok88 EC66_0 (by decide +kernel)
private def EC74_5 : List Band := [
⟨391,.sb 234 (.sb 129 (.st 0 (.tile tY145_60 422 35 1 (.flat 28)) (.tile tY144_59 428 19 2 (.slice 395 false 47 5 432 148 1 416 82 2 [⟨17,tY147_58,426,23,2⟩,⟨34,tY142_59,428,19,2⟩,⟨68,tY142_59,428,19,2⟩,⟨69,tY137_60,422,45,1⟩]))) (.st 0 (.tile tY143_59 428 19 2 (.slice 393 false 47 5 432 6 1 415 8 1 [⟨34,tY147_58,426,46,1⟩,⟨68,tY142_59,427,38,1⟩,⟨69,tY137_60,422,45,1⟩])) (.tile tY144_59 428 37 1 (.slice 394 false 47 5 433 74 2 417 41 4 [⟨34,tY147_58,426,46,1⟩,⟨68,tY142_59,427,38,1⟩,⟨69,tY137_60,422,45,1⟩])))) (.tile tY147_58 426 3 16 (.flat 0))⟩]
theorem emit74_5:Eligible88 74 392 → Eligible88 74 385:=range_ok88 EC74_5 (by decide +kernel)
private def EC12_0 : List Band := [
⟨300,.void⟩,
⟨319,.tile tY149_48 415 21 1 (.flat 0)⟩,
⟨338,.tile tY155_49 407 48 1 (.flat 0)⟩,
⟨357,.sb 319 (.tile tY150_56 418 56 1 (.slice 388 false 47 5 416 58 1 413 21 3 [⟨34,tY153_52,410,30,1⟩,⟨51,tY153_52,418,32,1⟩,⟨60,tY153_52,418,40,1⟩,⟨64,tY153_52,418,44,1⟩,⟨68,tY153_52,417,17,3⟩,⟨69,tY153_52,417,17,3⟩])) (.tile tY153_52 416 42 1 (.flat 0))⟩,
⟨376,.sb 422 (.st 0 (.tile tY149_60 421 36 1 (.flat 43)) (.tile tY147_60 422 35 1 (.flat 43))) (.tile tY153_54 420 33 1 (.flat 0))⟩,
⟨391,.sb 506 (.st 0 (.tile tY150_60 421 36 1 (.flat 28)) (.tile tY148_60 422 35 1 (.flat 28))) (.tile tY148_57 426 29 1 (.flat 0))⟩]
theorem emit12_0:Eligible88 12 392 → Eligible88 12 282:=range_ok88 EC12_0 (by decide +kernel)
private def EC23_0 : List Band := [
⟨300,.tile tY138_48 386 61 1 (.flat 0)⟩,
⟨319,.tile tY149_48 411 55 1 (.flat 0)⟩,
⟨338,.sb 249 (.tile tY151_54 415 70 1 (.slice 370 false 47 5 404 81 1 399 43 2 [⟨34,tY159_48,433,14,0⟩,⟨68,tY151_50,414,22,3⟩,⟨69,tY151_50,408,66,1⟩])) (.tile tY151_50 416 51 1 (.flat 0))⟩,
⟨357,.sb 310 (.st 0 (.tile tY149_59 420 45 1 (.flat 62)) (.tile tY151_57 415 66 1 (.flat 62))) (.tile tY153_52 419 42 1 (.flat 0))⟩,
⟨376,.sb 400 (.st 0 (.tile tY147_59 426 39 1 (.flat 43)) (.sb 310 (.tile tY145_59 428 37 1 (.flat 43)) (.tile tY149_59 420 45 1 (.flat 43)))) (.tile tY148_55 424 33 1 (.flat 0))⟩,
⟨391,.sb 493 (.st 0 (.tile tY149_59 426 39 1 (.flat 28)) (.sb 356 (.tile tY148_59 427 38 1 (.flat 28)) (.tile tY148_60 422 35 1 (.flat 28)))) (.tile tY148_57 425 32 1 (.flat 0))⟩]
theorem emit23_0:Eligible88 23 392 → Eligible88 23 282:=range_ok88 EC23_0 (by decide +kernel)
private def EC21_0 : List Band := [
⟨300,.tile tY138_48 413 27 1 (.flat 0)⟩,
⟨319,.tile tY149_48 406 53 1 (.flat 0)⟩,
⟨338,.sb 250 (.tile tY153_53 411 67 1 (.slice 354 false 47 5 402 76 1 397 21 4 [⟨34,tY159_48,423,13,0⟩,⟨68,tY151_50,409,64,1⟩,⟨69,tY151_50,402,65,1⟩])) (.tile tY151_50 417 50 1 (.flat 0))⟩,
⟨357,.sb 312 (.st 0 (.tile tY150_59 417 48 1 (.flat 62)) (.tile tY147_58 424 48 1 (.flat 62))) (.tile tY153_52 419 41 1 (.flat 0))⟩,
⟨376,.sb 403 (.st 0 (.tile tY149_59 421 44 1 (.flat 43)) (.sb 316 (.tile tY145_59 428 37 1 (.flat 43)) (.tile tY150_59 418 47 1 (.flat 43)))) (.tile tY148_55 423 33 1 (.flat 0))⟩,
⟨391,.sb 496 (.st 0 (.tile tY146_60 422 35 1 (.flat 28)) (.tile tY145_59 428 37 1 (.flat 28))) (.tile tY148_57 425 31 1 (.flat 0))⟩]
theorem emit21_0:Eligible88 21 392 → Eligible88 21 282:=range_ok88 EC21_0 (by decide +kernel)
private def EC85_4 : List Band := [
⟨391,.sb 209 (.sb 119 (.st 0 (.tile tY146_60 422 35 1 (.flat 28)) (.tile tY144_59 428 37 1 (.slice 395 false 47 5 433 122 1 416 47 3 [⟨17,tY147_58,426,46,1⟩,⟨34,tY147_58,426,23,2⟩,⟨68,tY141_59,428,10,4⟩,⟨69,tY136_60,422,48,1⟩]))) (.st 0 (.tile tY143_59 428 37 1 (.slice 393 false 47 5 431 9 1 416 7 1 [⟨34,tY147_58,426,46,1⟩,⟨68,tY141_59,426,39,1⟩,⟨69,tY136_60,422,48,1⟩])) (.tile tY143_59 428 19 2 (.slice 394 false 47 5 430 125 1 415 140 1 [⟨34,tY147_58,426,46,1⟩,⟨68,tY141_59,427,38,1⟩,⟨69,tY136_60,422,48,1⟩])))) (.tile tY147_58 426 4 12 (.flat 0))⟩]
theorem emit85_4:Eligible88 85 392 → Eligible88 85 384:=range_ok88 EC85_4 (by decide +kernel)
private def EC142_0 : List Band := [
⟨319,.void⟩,
⟨338,.tile tY119_56 392 45 1 (.flat 0)⟩,
⟨357,.tile tY121_58 407 49 1 (.flat 0)⟩,
⟨376,.tile tY126_59 419 56 1 (.flat 0)⟩,
⟨391,.sb 65 (.st 29 (.tile tY132_60 422 21 3 (.flat 0)) (.tile tY135_60 422 51 1 (.slice 393 false 47 5 425 65 1 416 74 1 [⟨34,tY143_58,425,47,1⟩,⟨68,tY132_60,422,48,1⟩,⟨69,tY127_61,417,41,1⟩]))) (.tile tY132_60 422 1 62 (.flat 0))⟩]
theorem emit142_0:Eligible88 142 392 → Eligible88 142 282:=range_ok88 EC142_0 (by decide +kernel)
private def EC18_0 : List Band := [
⟨300,.void⟩,
⟨319,.tile tY149_48 399 52 1 (.flat 0)⟩,
⟨338,.sb 252 (.tile tY154_52 412 58 1 (.slice 343 false 47 5 409 61 1 405 65 1 [⟨34,tY159_48,416,13,0⟩,⟨68,tY151_50,407,57,1⟩,⟨69,tY141_52,397,62,1⟩])) (.tile tY151_50 415 51 1 (.flat 0))⟩,
⟨357,.sb 314 (.st 0 (.tile tY153_59 410 55 1 (.flat 62)) (.tile tY151_58 415 57 1 (.flat 62))) (.tile tY153_52 418 42 1 (.flat 0))⟩,
⟨376,.sb 409 (.st 0 (.tile tY146_60 422 35 1 (.flat 43)) (.tile tY145_59 428 37 1 (.flat 43))) (.tile tY148_55 422 33 1 (.flat 0))⟩,
⟨391,.sb 499 (.st 0 (.tile tY147_60 422 35 1 (.flat 28)) (.tile tY148_59 426 39 1 (.flat 28))) (.tile tY148_57 425 31 1 (.flat 0))⟩]
theorem emit18_0:Eligible88 18 392 → Eligible88 18 282:=range_ok88 EC18_0 (by decide +kernel)
private def EC141_0 : List Band := [
⟨319,.void⟩,
⟨338,.tile tY119_56 392 45 1 (.flat 0)⟩,
⟨357,.tile tY121_58 407 49 1 (.flat 0)⟩,
⟨376,.tile tY126_59 419 56 1 (.flat 0)⟩,
⟨391,.sb 98 (.st 24 (.st 0 (.tile tY139_60 422 38 1 (.flat 28)) (.tile tY132_60 422 16 4 (.flat 0))) (.tile tY135_60 422 51 1 (.slice 393 false 47 5 426 64 1 416 74 1 [⟨34,tY143_58,424,24,2⟩,⟨68,tY132_60,422,49,1⟩,⟨69,tY127_61,417,41,1⟩]))) (.tile tY132_60 422 2 31 (.flat 0))⟩]
theorem emit141_0:Eligible88 141 392 → Eligible88 141 282:=range_ok88 EC141_0 (by decide +kernel)
private def EC11_0 : List Band := [
⟨319,.void⟩,
⟨338,.tile tY155_49 406 47 1 (.flat 0)⟩,
⟨357,.sb 321 (.tile tY149_56 421 51 1 (.slice 384 false 47 5 415 57 1 411 31 2 [⟨34,tY164_48,426,11,1⟩,⟨51,tY153_52,416,32,1⟩,⟨60,tY153_52,417,39,1⟩,⟨68,tY153_52,417,48,1⟩,⟨69,tY153_52,416,50,1⟩])) (.tile tY153_52 415 42 1 (.flat 0))⟩,
⟨376,.sb 423 (.st 0 (.tile tY150_60 418 39 1 (.flat 43)) (.tile tY148_60 422 35 1 (.flat 43))) (.tile tY153_54 420 32 1 (.flat 0))⟩,
⟨391,.sb 507 (.st 0 (.tile tY150_60 421 36 1 (.flat 28)) (.tile tY149_60 421 36 1 (.flat 28))) (.tile tY148_57 426 29 1 (.flat 0))⟩]
theorem emit11_0:Eligible88 11 392 → Eligible88 11 282:=range_ok88 EC11_0 (by decide +kernel)

end
end Koala6979.Proof07.Retained
