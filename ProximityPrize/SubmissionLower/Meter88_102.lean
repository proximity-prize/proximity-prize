import ProximityPrize.SubmissionLower.Range88
import ProximityPrize.SubmissionLower.Tray89_0
import ProximityPrize.SubmissionLower.Tray89_1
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
import ProximityPrize.SubmissionLower.Tray89_21
import ProximityPrize.SubmissionLower.Tray89_22
import ProximityPrize.SubmissionLower.Tray89_23
import ProximityPrize.SubmissionLower.Tray89_24
import ProximityPrize.SubmissionLower.Tray89_26
import ProximityPrize.SubmissionLower.Tray89_27
import ProximityPrize.SubmissionLower.Tray89_3
import ProximityPrize.SubmissionLower.Tray89_33
import ProximityPrize.SubmissionLower.Tray89_37
import ProximityPrize.SubmissionLower.Tray89_6
import ProximityPrize.SubmissionLower.Tray89_7
import ProximityPrize.SubmissionLower.Tray89_8
import ProximityPrize.SubmissionLower.Tray89_9

set_option autoImplicit false
-- Elaborate synchronously: async bodies here block on kernel checks, holding a thread each.
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Proof07.Retained
noncomputable section
open Pass86 Solve12.Packs
private def EC136_0 : List Band := [
⟨319,.void⟩,
⟨338,.tile tY119_56 393 48 1 (.flat 0)⟩,
⟨357,.tile tY121_58 408 52 1 (.flat 0)⟩,
⟨376,.tile tY126_59 422 57 1 (.flat 0)⟩,
⟨391,.sb 173 (.st 23 (.st 0 (.tile tY140_59 426 39 1 (.slice 393 false 47 5 426 18 1 416 9 1 [⟨34,tY143_58,424,24,2⟩,⟨68,tY132_60,422,51,1⟩,⟨69,tY132_60,421,39,1⟩])) (.sb 109 (.sb 77 (.tile tY135_60 422 50 1 (.slice 393 false 47 5 426 15 1 416 7 1 [⟨34,tY143_58,424,24,2⟩,⟨68,tY132_60,422,51,1⟩,⟨69,tY132_60,421,39,1⟩])) (.tile tY135_60 422 50 1 (.slice 393 false 47 5 425 17 1 416 8 1 [⟨34,tY143_58,424,48,1⟩,⟨68,tY132_60,422,51,1⟩,⟨69,tY132_60,421,39,1⟩]))) (.sb 141 (.tile tY140_59 425 33 1 (.slice 393 false 47 5 424 19 1 416 9 1 [⟨34,tY143_58,423,49,1⟩,⟨68,tY132_60,422,51,1⟩,⟨69,tY132_60,421,39,1⟩])) (.tile tY140_59 425 33 1 (.slice 393 false 47 5 423 21 1 416 9 1 [⟨34,tY143_58,423,49,1⟩,⟨68,tY132_60,422,51,1⟩,⟨69,tY132_60,420,40,1⟩]))))) (.sb 109 (.sb 77 (.tile tY135_60 422 51 1 (.slice 394 false 47 5 426 68 1 416 78 1 [⟨34,tY143_58,424,24,2⟩,⟨68,tY132_60,422,51,1⟩,⟨69,tY132_60,421,39,1⟩])) (.tile tY135_60 422 51 1 (.slice 393 false 47 5 426 68 1 416 78 1 [⟨34,tY143_58,426,46,1⟩,⟨68,tY132_60,422,51,1⟩,⟨69,tY132_60,421,39,1⟩]))) (.sb 141 (.tile tY140_59 425 40 1 (.slice 393 false 47 5 424 70 1 416 78 1 [⟨34,tY143_58,423,49,1⟩,⟨68,tY132_60,422,51,1⟩,⟨69,tY132_60,421,39,1⟩])) (.tile tY140_59 425 40 1 (.slice 393 false 47 5 423 71 1 416 78 1 [⟨34,tY143_58,423,49,1⟩,⟨68,tY132_60,422,51,1⟩,⟨69,tY132_60,420,40,1⟩]))))) (.tile tY137_59 425 2 21 (.flat 0))⟩]
theorem emit136_0:Eligible88 136 392 → Eligible88 136 282:=range_ok88 EC136_0 (by decide +kernel)
private def EC134_0 : List Band := [
⟨319,.void⟩,
⟨338,.tile tY119_56 394 48 1 (.flat 0)⟩,
⟨357,.tile tY121_58 408 53 1 (.flat 0)⟩,
⟨376,.tile tY126_59 421 30 2 (.flat 0)⟩,
⟨391,.sb 189 (.st 22 (.st 0 (.tile tY140_59 427 38 1 (.slice 394 false 47 5 426 19 1 416 9 1 [⟨34,tY143_58,424,24,2⟩,⟨68,tY132_60,422,52,1⟩,⟨69,tY132_60,421,40,1⟩])) (.sb 117 (.sb 81 (.tile tY135_60 422 50 1 (.slice 394 false 47 5 426 15 1 415 7 1 [⟨34,tY143_58,424,24,2⟩,⟨68,tY132_60,422,52,1⟩,⟨69,tY132_60,421,40,1⟩])) (.tile tY135_60 422 50 1 (.slice 393 false 47 5 426 16 1 416 7 1 [⟨34,tY143_58,425,47,1⟩,⟨68,tY132_60,422,52,1⟩,⟨69,tY132_60,421,39,1⟩]))) (.sb 153 (.tile tY140_59 425 33 1 (.slice 393 false 47 5 424 19 1 416 9 1 [⟨34,tY143_58,423,49,1⟩,⟨68,tY132_60,422,52,1⟩,⟨69,tY132_60,421,39,1⟩])) (.tile tY140_59 425 33 1 (.slice 393 false 47 5 423 22 1 416 9 1 [⟨34,tY143_58,423,49,1⟩,⟨68,tY132_60,422,52,1⟩,⟨69,tY132_60,420,40,1⟩]))))) (.sb 117 (.sb 81 (.tile tY135_60 422 26 2 (.slice 394 false 47 5 426 69 1 415 80 1 [⟨34,tY143_58,425,24,2⟩,⟨68,tY132_60,422,52,1⟩,⟨69,tY132_60,421,40,1⟩])) (.tile tY135_60 422 51 1 (.slice 393 false 47 5 426 69 1 416 79 1 [⟨34,tY143_58,424,24,2⟩,⟨68,tY132_60,422,52,1⟩,⟨69,tY132_60,421,39,1⟩]))) (.sb 153 (.tile tY140_59 425 40 1 (.slice 393 false 47 5 424 71 1 416 79 1 [⟨34,tY143_58,423,49,1⟩,⟨68,tY132_60,422,52,1⟩,⟨69,tY132_60,421,39,1⟩])) (.tile tY140_59 425 40 1 (.slice 393 false 47 5 423 72 1 415 80 1 [⟨34,tY143_58,423,49,1⟩,⟨68,tY132_60,422,52,1⟩,⟨69,tY132_60,420,40,1⟩]))))) (.tile tY143_58 425 5 10 (.flat 0))⟩]
theorem emit134_0:Eligible88 134 392 → Eligible88 134 282:=range_ok88 EC134_0 (by decide +kernel)
private def EC60_0 : List Band := [
⟨300,.tile tY111_53 389 48 3 (.flat 0)⟩,
⟨319,.sb 112 (.st 0 (.tile tY131_58 401 87 1 (.flat 100)) (.sb 73 (.tile tY127_57 400 21 5 (.slice 336 false 47 5 403 75 2 399 26 6 [⟨31,tY145_49,395,99,1⟩,⟨62,tY113_55,394,82,1⟩,⟨63,tY113_55,387,54,1⟩])) (.tile tY128_55 398 12 9 (.slice 364 false 47 5 393 80 2 388 14 12 [⟨31,tY134_51,400,85,1⟩,⟨62,tY113_55,400,86,1⟩,⟨63,tY113_55,398,57,1⟩])))) (.tile tY123_53 397 4 31 (.flat 0))⟩,
⟨322,.sb 102 (.st 0 (.tile tY135_61 397 76 1 (.flat 97)) (.sb 68 (.tile tY124_58 403 19 6 (.slice 327 false 47 5 414 141 1 407 25 6 [⟨34,tY146_51,392,83,1⟩,⟨68,tY119_56,391,80,1⟩,⟨69,tY119_56,382,51,1⟩])) (.tile tY130_56 400 23 4 (.slice 351 false 47 5 398 79 2 393 18 9 [⟨34,tY141_52,397,74,1⟩,⟨68,tY119_56,396,83,1⟩,⟨69,tY119_56,392,53,1⟩])))) (.tile tY124_55 399 3 39 (.flat 0))⟩]
theorem emit60_0:Eligible88 60 323 → Eligible88 60 282:=range_ok88 EC60_0 (by decide +kernel)
private def EC28_0 : List Band := [
⟨300,.tile tY138_48 393 72 1 (.flat 0)⟩,
⟨319,.sb 203 (.tile tY151_51 406 78 1 (.slice 324 false 47 5 397 87 1 392 46 2 [⟨31,tY149_48,411,16,0⟩,⟨62,tY145_49,391,86,1⟩,⟨63,tY128_52,382,87,1⟩])) (.tile tY149_48 409 12 6 (.flat 0))⟩,
⟨338,.sb 244 (.st 0 (.tile tY155_57 405 76 1 (.flat 81)) (.tile tY149_57 413 68 1 (.slice 341 false 47 5 414 89 1 410 93 1 [⟨34,tY159_48,425,14,0⟩,⟨68,tY141_52,405,45,2⟩,⟨69,tY141_52,396,87,1⟩]))) (.tile tY151_50 419 26 2 (.flat 0))⟩,
⟨357,.sb 307 (.st 0 (.tile tY148_58 423 49 1 (.flat 62)) (.tile tY146_58 425 47 1 (.slice 361 false 47 5 425 97 1 417 105 1 [⟨34,tY153_52,411,33,1⟩,⟨51,tY153_52,412,54,1⟩,⟨60,tY153_52,412,70,1⟩,⟨68,tY142_54,412,47,2⟩,⟨69,tY136_55,412,86,1⟩]))) (.tile tY153_52 418 44 1 (.flat 0))⟩,
⟨376,.sb 396 (.sb 295 (.st 0 (.tile tY146_59 428 37 1 (.flat 43)) (.sb 245 (.sb 220 (.st 5 (.tile tY145_59 428 29 1 (.flat 43)) (.sb 207 (.tile tY144_59 428 37 1 (.flat 43)) (.tile tY144_59 428 37 1 (.flat 43)))) (.tile tY149_58 423 49 1 (.flat 43))) (.tile tY147_58 426 46 1 (.flat 43)))) (.st 0 (.tile tY147_60 421 36 1 (.flat 43)) (.tile tY147_59 425 40 1 (.slice 379 false 47 5 423 62 1 412 73 1 [⟨34,tY153_54,417,28,1⟩,⟨51,tY148_55,423,34,1⟩,⟨60,tY148_55,421,45,1⟩,⟨68,tY148_55,421,28,2⟩,⟨69,tY148_55,420,29,2⟩])))) (.tile tY148_55 424 34 1 (.flat 0))⟩,
⟨391,.sb 486 (.st 0 (.tile tY145_59 428 37 1 (.flat 28)) (.sb 340 (.sb 267 (.tile tY146_59 428 37 1 (.flat 28)) (.tile tY148_59 425 40 1 (.flat 28))) (.tile tY146_59 428 37 1 (.flat 28)))) (.tile tY148_57 425 33 1 (.flat 0))⟩]
theorem emit28_0:Eligible88 28 392 → Eligible88 28 282:=range_ok88 EC28_0 (by decide +kernel)
private def EC58_0 : List Band := [
⟨300,.tile tY111_53 389 38 4 (.flat 0)⟩,
⟨319,.sb 124 (.st 0 (.tile tY126_58 400 54 2 (.flat 100)) (.sb 84 (.tile tY137_56 399 30 3 (.slice 348 false 47 5 400 80 2 396 33 5 [⟨31,tY134_51,401,94,1⟩,⟨62,tY113_55,398,86,1⟩,⟨63,tY113_55,393,56,1⟩])) (.tile tY129_55 397 15 7 (.slice 384 false 47 5 391 85 2 388 43 4 [⟨31,tY134_51,406,29,3⟩,⟨62,tY113_55,406,46,2⟩,⟨63,tY113_55,407,61,1⟩])))) (.tile tY128_52 397 11 12 (.flat 0))⟩,
⟨322,.sb 114 (.st 0 (.tile tY137_60 398 69 1 (.flat 97)) (.sb 79 (.tile tY126_58 402 21 5 (.slice 335 false 47 5 415 148 1 406 40 4 [⟨34,tY146_51,395,79,1⟩,⟨68,tY119_56,393,84,1⟩,⟨69,tY119_56,386,53,1⟩])) (.tile tY130_56 400 13 7 (.slice 351 false 47 5 397 83 2 393 22 8 [⟨34,tY146_51,398,67,1⟩,⟨68,tY119_56,396,87,1⟩,⟨69,tY119_56,392,55,1⟩])))) (.tile tY130_54 399 5 22 (.flat 0))⟩]
theorem emit58_0:Eligible88 58 323 → Eligible88 58 282:=range_ok88 EC58_0 (by decide +kernel)
private def EC27_0 : List Band := [
⟨300,.tile tY138_48 393 68 1 (.flat 0)⟩,
⟨319,.sb 205 (.tile tY149_51 406 74 1 (.slice 324 false 47 5 396 84 1 391 89 1 [⟨31,tY149_48,410,16,0⟩,⟨62,tY145_49,391,82,1⟩,⟨63,tY134_51,382,83,1⟩])) (.tile tY149_48 410 17 4 (.flat 0))⟩,
⟨338,.sb 245 (.st 0 (.tile tY156_57 402 79 1 (.flat 81)) (.tile tY149_57 413 68 1 (.slice 341 false 47 5 412 87 1 409 90 1 [⟨34,tY159_48,424,14,0⟩,⟨68,tY141_52,405,43,2⟩,⟨69,tY141_52,396,87,1⟩]))) (.tile tY151_50 416 27 2 (.flat 0))⟩,
⟨357,.sb 308 (.st 0 (.tile tY149_58 420 52 1 (.flat 62)) (.tile tY146_58 424 48 1 (.slice 359 false 47 5 425 93 1 417 101 1 [⟨34,tY153_52,409,33,1⟩,⟨51,tY153_52,412,51,1⟩,⟨60,tY153_52,410,70,1⟩,⟨68,tY142_54,411,45,2⟩,⟨69,tY136_55,410,88,1⟩]))) (.tile tY153_52 418 44 1 (.flat 0))⟩,
⟨376,.sb 397 (.st 0 (.tile tY148_58 424 12 4 (.flat 43)) (.sb 298 (.sb 249 (.sb 224 (.tile tY148_58 424 6 8 (.flat 43)) (.tile tY149_58 423 49 1 (.flat 43))) (.tile tY148_58 423 49 1 (.flat 43))) (.tile tY147_59 425 40 1 (.slice 379 false 47 5 422 62 1 412 72 1 [⟨34,tY153_54,417,27,1⟩,⟨51,tY148_55,423,34,1⟩,⟨60,tY148_55,421,44,1⟩,⟨68,tY148_55,421,28,2⟩,⟨69,tY148_55,420,29,2⟩])))) (.tile tY148_55 424 33 1 (.flat 0))⟩,
⟨391,.sb 488 (.st 0 (.tile tY146_59 428 37 1 (.flat 28)) (.sb 344 (.sb 272 (.tile tY146_59 428 37 1 (.flat 28)) (.tile tY148_59 425 40 1 (.flat 28))) (.tile tY146_59 428 37 1 (.flat 28)))) (.tile tY148_57 425 32 1 (.flat 0))⟩]
theorem emit27_0:Eligible88 27 392 → Eligible88 27 282:=range_ok88 EC27_0 (by decide +kernel)
private def EC26_0 : List Band := [
⟨300,.tile tY138_48 394 63 1 (.flat 0)⟩,
⟨319,.sb 206 (.tile tY148_51 407 69 1 (.slice 324 false 47 5 395 81 1 389 87 1 [⟨31,tY149_48,408,15,0⟩,⟨62,tY145_49,391,78,1⟩,⟨63,tY134_51,382,80,1⟩])) (.tile tY149_48 414 31 2 (.flat 0))⟩,
⟨338,.sb 246 (.tile tY150_55 416 27 3 (.slice 384 false 16 16 401 94 1 397 33 3 [⟨34,tY155_49,411,32,1⟩,⟨51,tY151_50,415,42,1⟩,⟨60,tY151_50,415,54,1⟩,⟨68,tY151_50,415,23,3⟩,⟨69,tY151_50,414,35,2⟩])) (.tile tY151_50 417 52 1 (.flat 0))⟩,
⟨357,.sb 308 (.st 0 (.tile tY146_59 423 42 1 (.flat 62)) (.tile tY149_58 420 52 1 (.slice 359 false 47 5 424 90 1 415 99 1 [⟨34,tY153_52,408,33,1⟩,⟨51,tY153_52,412,50,1⟩,⟨60,tY153_52,410,67,1⟩,⟨68,tY142_54,411,44,2⟩,⟨69,tY142_54,410,89,1⟩]))) (.tile tY153_52 418 44 1 (.flat 0))⟩,
⟨376,.sb 398 (.st 0 (.tile tY144_59 428 37 1 (.flat 43)) (.sb 301 (.sb 253 (.tile tY144_59 428 37 1 (.flat 43)) (.tile tY146_59 428 37 1 (.flat 43))) (.tile tY150_58 418 54 1 (.flat 43)))) (.tile tY148_55 424 33 1 (.flat 0))⟩,
⟨391,.sb 489 (.st 0 (.tile tY147_59 428 37 1 (.flat 28)) (.sb 347 (.tile tY146_59 428 37 1 (.flat 28)) (.tile tY149_59 423 42 1 (.flat 28)))) (.tile tY148_57 425 32 1 (.flat 0))⟩]
theorem emit26_0:Eligible88 26 392 → Eligible88 26 282:=range_ok88 EC26_0 (by decide +kernel)
private def EC62_0 : List Band := [
⟨300,.tile tY111_53 389 68 2 (.flat 0)⟩,
⟨319,.sb 97 (.st 0 (.tile tY133_59 397 84 1 (.flat 100)) (.sb 61 (.tile tY121_58 401 43 3 (.slice 324 false 47 5 408 136 1 405 47 3 [⟨31,tY145_49,392,101,1⟩,⟨62,tY113_55,390,79,1⟩,⟨63,tY113_55,381,52,1⟩])) (.tile tY121_56 399 22 6 (.slice 356 false 47 5 395 75 2 391 20 8 [⟨31,tY134_51,398,90,1⟩,⟨62,tY113_55,398,82,1⟩,⟨63,tY113_55,394,55,1⟩])))) (.tile tY113_55 397 12 13 (.flat 0))⟩,
⟨322,.sb 86 (.tile tY115_59 404 6 24 (.slice 387 false 47 5 402 73 2 397 25 6 [⟨17,tY124_55,409,27,3⟩,⟨34,tY119_56,409,51,2⟩,⟨68,tY119_56,409,40,2⟩,⟨69,tY119_56,410,52,1⟩])) (.tile tY119_56 399 5 28 (.flat 0))⟩]
theorem emit62_0:Eligible88 62 323 → Eligible88 62 282:=range_ok88 EC62_0 (by decide +kernel)
private def EC137_0 : List Band := [
⟨319,.void⟩,
⟨338,.tile tY119_56 393 47 1 (.flat 0)⟩,
⟨357,.tile tY121_58 407 52 1 (.flat 0)⟩,
⟨376,.tile tY126_59 420 58 1 (.flat 0)⟩,
⟨391,.sb 159 (.st 23 (.st 0 (.tile tY140_59 426 39 1 (.slice 393 false 47 5 426 18 1 416 9 1 [⟨34,tY143_58,424,24,2⟩,⟨68,tY132_60,422,51,1⟩,⟨69,tY132_60,421,38,1⟩])) (.sb 102 (.tile tY135_60 422 50 1 (.slice 393 false 47 5 426 16 1 416 7 1 [⟨34,tY143_58,424,24,2⟩,⟨68,tY132_60,422,51,1⟩,⟨69,tY132_60,421,38,1⟩])) (.tile tY140_59 425 33 1 (.slice 393 false 47 5 424 20 1 416 9 1 [⟨34,tY143_58,423,49,1⟩,⟨68,tY132_60,422,51,1⟩,⟨69,tY132_60,421,38,1⟩])))) (.sb 102 (.tile tY135_60 422 51 1 (.slice 393 false 47 5 426 67 1 416 77 1 [⟨34,tY143_58,424,24,2⟩,⟨68,tY132_60,422,51,1⟩,⟨69,tY127_61,417,42,1⟩])) (.tile tY140_59 425 40 1 (.slice 393 false 47 5 425 68 1 416 77 1 [⟨34,tY143_58,423,49,1⟩,⟨68,tY132_60,422,51,1⟩,⟨69,tY132_60,421,38,1⟩])))) (.tile tY137_59 425 2 21 (.flat 0))⟩]
theorem emit137_0:Eligible88 137 392 → Eligible88 137 282:=range_ok88 EC137_0 (by decide +kernel)
private def EC25_0 : List Band := [
⟨300,.tile tY138_48 393 61 1 (.flat 0)⟩,
⟨319,.tile tY149_48 412 61 1 (.flat 0)⟩,
⟨338,.sb 247 (.tile tY154_54 408 28 3 (.slice 380 false 47 5 407 85 1 400 14 7 [⟨34,tY155_49,408,32,1⟩,⟨51,tY151_50,415,39,1⟩,⟨68,tY151_50,414,17,4⟩,⟨69,tY151_50,412,69,1⟩])) (.tile tY151_50 415 53 1 (.flat 0))⟩,
⟨357,.sb 309 (.st 0 (.tile tY147_59 422 43 1 (.flat 62)) (.tile tY149_58 420 52 1 (.slice 359 false 47 5 422 89 1 414 97 1 [⟨34,tY153_52,407,33,1⟩,⟨51,tY153_52,412,48,1⟩,⟨60,tY153_52,410,65,1⟩,⟨68,tY142_54,411,42,2⟩,⟨69,tY142_54,410,86,1⟩]))) (.tile tY153_52 418 43 1 (.flat 0))⟩,
⟨376,.sb 398 (.st 0 (.tile tY145_59 428 37 1 (.flat 43)) (.sb 304 (.sb 257 (.tile tY144_59 428 37 1 (.flat 43)) (.tile tY146_59 428 37 1 (.flat 43))) (.tile tY150_58 418 54 1 (.flat 43)))) (.tile tY148_55 424 33 1 (.flat 0))⟩,
⟨391,.sb 490 (.st 0 (.tile tY148_59 427 38 1 (.flat 28)) (.sb 350 (.tile tY146_59 428 37 1 (.flat 28)) (.tile tY149_59 422 43 1 (.flat 28)))) (.tile tY148_57 425 32 1 (.flat 0))⟩]
theorem emit25_0:Eligible88 25 392 → Eligible88 25 282:=range_ok88 EC25_0 (by decide +kernel)
private def EC76_0 : List Band := [
⟨300,.tile tY111_53 381 103 1 (.flat 0)⟩,
⟨319,.tile tY113_55 402 101 1 (.flat 0)⟩,
⟨338,.sb 110 (.tile tY104_61 411 23 5 (.slice 396 false 47 5 413 109 1 403 24 5 [⟨1,tY119_56,414,11,6⟩,⟨2,tY119_56,414,21,3⟩,⟨4,tY119_56,414,16,4⟩,⟨8,tY119_56,414,14,5⟩,⟨17,tY119_56,414,8,11⟩,⟨34,tY119_56,414,8,11⟩,⟨68,tY119_56,415,10,7⟩,⟨69,tY119_56,415,47,1⟩])) (.tile tY119_56 406 6 20 (.flat 0))⟩]
theorem emit76_0:Eligible88 76 339 → Eligible88 76 282:=range_ok88 EC76_0 (by decide +kernel)
private def EC139_0 : List Band := [
⟨319,.void⟩,
⟨338,.tile tY119_56 392 47 1 (.flat 0)⟩,
⟨357,.tile tY121_58 407 51 1 (.flat 0)⟩,
⟨376,.tile tY126_59 420 57 1 (.flat 0)⟩,
⟨391,.sb 138 (.st 23 (.st 0 (.tile tY134_60 422 28 2 (.slice 393 false 47 5 426 14 1 415 7 1 [⟨34,tY143_58,424,24,2⟩,⟨68,tY132_60,422,50,1⟩,⟨69,tY132_60,421,38,1⟩])) (.sb 92 (.tile tY135_60 422 50 1 (.slice 393 false 47 5 426 16 1 416 7 1 [⟨34,tY143_58,424,24,2⟩,⟨68,tY132_60,422,50,1⟩,⟨69,tY132_60,421,38,1⟩])) (.tile tY132_60 422 13 5 (.flat 0)))) (.sb 92 (.tile tY135_60 422 51 1 (.slice 393 false 47 5 426 66 1 416 76 1 [⟨34,tY143_58,424,24,2⟩,⟨68,tY132_60,422,50,1⟩,⟨69,tY127_61,417,42,1⟩])) (.tile tY140_59 425 40 1 (.slice 393 false 47 5 424 68 1 416 76 1 [⟨34,tY143_58,423,49,1⟩,⟨68,tY132_60,422,50,1⟩,⟨69,tY127_61,417,42,1⟩])))) (.tile tY137_59 425 2 21 (.flat 0))⟩]
theorem emit139_0:Eligible88 139 392 → Eligible88 139 282:=range_ok88 EC139_0 (by decide +kernel)
private def EC75_0 : List Band := [
⟨300,.tile tY111_53 381 105 1 (.flat 0)⟩,
⟨319,.tile tY113_55 398 54 2 (.flat 0)⟩,
⟨338,.sb 119 (.st 0 (.tile tY123_59 408 56 2 (.flat 81)) (.sb 72 (.tile tY111_60 410 13 9 (.slice 390 false 47 5 418 106 1 403 18 7 [⟨8,tY124_55,413,22,3⟩,⟨17,tY119_56,412,40,2⟩,⟨34,tY119_56,413,29,3⟩,⟨68,tY119_56,414,34,2⟩,⟨69,tY119_56,413,47,1⟩])) (.tile tY117_58 408 13 9 (.slice 355 false 47 5 409 115 1 400 14 9 [⟨34,tY141_52,403,74,1⟩,⟨68,tY119_56,402,68,1⟩,⟨69,tY119_56,397,46,1⟩])))) (.tile tY119_56 406 6 20 (.flat 0))⟩]
theorem emit75_0:Eligible88 75 339 → Eligible88 75 282:=range_ok88 EC75_0 (by decide +kernel)
private def EC24_0 : List Band := [
⟨300,.tile tY138_48 390 60 1 (.flat 0)⟩,
⟨319,.tile tY149_48 412 57 1 (.flat 0)⟩,
⟨338,.sb 248 (.tile tY152_54 412 26 3 (.slice 374 false 47 5 405 83 1 400 44 2 [⟨34,tY155_49,404,32,1⟩,⟨51,tY151_50,414,36,1⟩,⟨68,tY151_50,412,66,1⟩,⟨69,tY151_50,410,67,1⟩])) (.tile tY151_50 415 53 1 (.flat 0))⟩,
⟨357,.sb 310 (.st 0 (.tile tY148_59 422 43 1 (.flat 62)) (.tile tY149_58 420 52 1 (.slice 359 false 47 5 421 86 1 414 93 1 [⟨34,tY153_52,406,33,1⟩,⟨51,tY153_52,412,46,1⟩,⟨68,tY147_53,413,9,9⟩,⟨69,tY142_54,410,83,1⟩]))) (.tile tY153_52 418 43 1 (.flat 0))⟩,
⟨376,.sb 399 (.st 0 (.tile tY146_59 428 37 1 (.flat 43)) (.sb 307 (.sb 261 (.tile tY149_58 423 25 2 (.flat 43)) (.tile tY146_59 428 37 1 (.flat 43))) (.tile tY150_58 418 54 1 (.flat 43)))) (.tile tY148_55 424 33 1 (.flat 0))⟩,
⟨391,.sb 492 (.st 0 (.tile tY149_59 426 39 1 (.flat 28)) (.sb 353 (.tile tY146_59 428 37 1 (.flat 28)) (.tile tY150_59 421 44 1 (.flat 28)))) (.tile tY148_57 425 32 1 (.flat 0))⟩]
theorem emit24_0:Eligible88 24 392 → Eligible88 24 282:=range_ok88 EC24_0 (by decide +kernel)

end
end Koala6979.Proof07.Retained
