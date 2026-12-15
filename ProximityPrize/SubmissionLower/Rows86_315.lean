import ProximityPrize.SubmissionLower.Arithmetic86

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace Koala6979.Pass86
private def slice315_0:List Tree:=[
  (.leaf .Y141_53 0 406 17 1),
  (.leaf .Y141_53 0 407 17 1),
  (.leaf .Y141_53 0 408 17 1),
  (.splitT 0 (.leaf .Y141_53 0 409 18 1) (.leaf .Y141_53 0 409 18 1)),
  (.splitT 0 (.leaf .Y141_53 0 410 19 1) (.leaf .Y141_53 0 410 19 1)),
  (.splitT 0 (.leaf .Y141_53 0 412 18 1) (.leaf .Y141_53 0 412 18 1)),
  (.splitT 0 (.leaf .Y141_53 0 413 19 1) (.leaf .Y141_53 0 413 19 1)),
  (.splitT 0 (.leaf .Y141_53 0 414 20 1) (.leaf .Y141_53 0 414 20 1)),
  (.splitT 0 (.leaf .Y141_53 0 416 20 1) (.leaf .Y141_53 0 416 20 1)),
  (.splitT 0 (.leaf .Y141_53 0 417 20 1) (.leaf .Y141_53 0 417 20 1)),
  (.splitT 0 (.leaf .Y141_53 0 419 20 1) (.leaf .Y141_53 0 419 20 1)),
  (.splitT 0 (.leaf .Y141_53 0 420 21 1) (.leaf .Y141_53 0 420 21 1)),
  (.splitT 0 (.leaf .Y141_53 0 422 21 1) (.leaf .Y141_53 0 422 21 1)),
  (.splitT 0 (.leaf .Y141_53 0 424 22 1) (.leaf .Y141_53 0 424 22 1)),
  (.splitT 0 (.leaf .Y141_53 0 425 23 1) (.leaf .Y141_53 0 425 23 1)),
  (.splitT 0 (.leaf .Y141_53 0 427 23 1) (.leaf .Y141_53 0 427 23 1)),
  (.splitT 0 (.leaf .Y141_53 0 429 24 1) (.leaf .Y141_53 0 429 24 1)),
  (.splitT 0 (.leaf .Y141_53 0 431 24 1) (.leaf .Y141_53 0 431 24 1)),
  (.splitT 0 (.leaf .Y141_53 0 404 54 1) (.leaf .Y141_53 0 403 55 1)),
  (.splitT 0 (.leaf .Y141_53 0 407 54 1) (.leaf .Y141_53 0 406 55 1)),
  (.splitT 0 (.leaf .Y141_53 0 410 53 1) (.leaf .Y141_53 0 409 54 1)),
  (.splitT 0 (.leaf .Y141_53 0 413 53 1) (.leaf .Y141_53 0 412 54 1)),
  (.splitT 0 (.leaf .Y141_53 0 415 54 1) (.leaf .Y141_53 0 415 54 1)),
  (.splitT 0 (.leaf .Y141_53 0 418 55 1) (.leaf .Y141_53 0 416 57 1)),
  (.splitT 0 (.leaf .Y141_53 0 417 59 1) (.leaf .Y141_53 0 416 60 1)),
  (.splitT 0 (.leaf .Y141_53 0 417 63 1) (.leaf .Y141_53 0 416 64 1)),
  (.splitT 0 (.leaf .Y141_53 0 421 62 1) (.leaf .Y141_53 0 416 67 1)),
  (.splitT 0 (.leaf .Y141_53 0 429 58 1) (.leaf .Y141_53 0 420 67 1)),
  (.splitT 0 (.leaf .Y141_53 0 422 35 2) (.leaf .Y141_53 0 426 65 1)),
  (.splitT 0 (.leaf .Y141_53 0 416 27 3) (.leaf .Y141_53 0 421 38 2)),
  (.splitT 0 (.leaf .Y141_53 0 415 17 5) (.leaf .Y141_53 0 415 29 3)),
  (.splitT 0 (.leaf .Y141_53 0 417 11 8) (.leaf .Y141_53 0 415 30 3)),
  (.splitT 0 (.leaf .Y141_53 0 417 3 31) (.leaf .Y141_53 0 418 23 4)),
  (.splitT 0 (.splitB 171 (.leaf .Y145_59 108 407 58 1) (.leaf .Y141_53 0 418 1 95)) (.leaf .Y141_53 0 414 17 6)),
  (.splitT 0 (.splitB 169 (.leaf .Y145_59 108 407 58 1) (.leaf .Y141_53 0 416 2 50)) (.leaf .Y141_53 0 414 12 9)),
  (.splitT 0 (.splitB 166 (.leaf .Y145_59 108 407 58 1) (.leaf .Y141_53 0 416 1 100)) (.leaf .Y141_53 0 418 7 14)),
  (.splitT 0 (.splitB 164 (.leaf .Y145_59 108 407 58 1) (.leaf .Y141_53 0 416 2 50)) (.leaf .Y141_53 0 416 2 50)),
  (.splitT 0 (.splitB 161 (.leaf .Y145_59 108 407 58 1) (.leaf .Y141_53 0 416 1 100)) (.splitB 150 (.leaf .Y145_59 108 407 58 1) (.leaf .Y141_53 0 414 1 102)))]
private theorem readyslice315_0:Ready 315 326 0 38:=by
  apply ready_batch slice315_0 rfl
  decide +kernel
private def slice315_38:List Tree:=[
  (.splitT 0 (.splitB 158 (.leaf .Y145_59 108 407 58 1) (.leaf .Y141_53 0 414 1 102)) (.splitB 147 (.leaf .Y145_59 108 407 58 1) (.leaf .Y141_53 0 415 1 101))),
  (.splitT 0 (.splitB 156 (.leaf .Y145_59 108 406 59 1) (.leaf .Y141_53 0 412 3 35)) (.splitB 144 (.leaf .Y147_57 108 409 72 1) (.leaf .Y141_53 0 414 2 51))),
  (.splitT 0 (.splitB 153 (.leaf .Y145_59 108 406 59 1) (.leaf .Y141_53 0 414 2 51)) (.splitB 141 (.leaf .Y147_57 108 409 72 1) (.leaf .Y141_53 0 414 1 102))),
  (.splitT 0 (.splitB 150 (.leaf .Y145_59 108 406 59 1) (.leaf .Y141_53 0 414 2 51)) (.splitB 138 (.leaf .Y147_57 108 409 72 1) (.leaf .Y141_53 0 414 2 51))),
  (.splitT 0 (.splitB 146 (.leaf .Y145_59 108 406 59 1) (.leaf .Y141_53 0 412 1 104)) (.splitB 134 (.leaf .Y148_56 108 421 68 1) (.leaf .Y141_53 0 412 1 104)))]
private theorem readyslice315_38:Ready 315 326 38 43:=by
  apply ready_batch slice315_38 rfl
  decide +kernel
private def slice315_43:List Tree:=[
  (.splitT 0 (.splitB 143 (.leaf .Y145_59 108 406 59 1) (.leaf .Y141_53 0 413 1 103)) (.splitB 131 (.leaf .Y138_58 108 411 61 1) (.leaf .Y141_53 0 415 1 101))),
  (.splitT 0 (.splitB 140 (.leaf .Y145_59 108 406 59 1) (.leaf .Y141_53 0 412 2 52)) (.splitB 128 (.leaf .Y138_58 108 411 61 1) (.leaf .Y141_53 0 414 2 51))),
  (.splitT 0 (.splitB 137 (.leaf .Y145_59 108 406 59 1) (.leaf .Y141_53 0 412 2 52)) (.splitB 124 (.leaf .Y136_57 108 412 35 2) (.leaf .Y141_53 0 414 1 102))),
  (.splitT 0 (.splitB 133 (.leaf .Y145_59 108 406 59 1) (.leaf .Y141_53 0 412 1 104)) (.splitB 120 (.leaf .Y150_55 108 418 40 2) (.leaf .Y130_55 0 412 1 86))),
  (.splitT 0 (.splitB 130 (.leaf .Y145_59 108 406 59 1) (.leaf .Y130_55 0 410 2 44)) (.splitB 116 (.leaf .Y136_58 108 415 57 1) (.leaf .Y130_55 0 412 2 43)))]
private theorem readyslice315_43:Ready 315 326 43 48:=by
  apply ready_batch slice315_43 rfl
  decide +kernel
private def slice315_48:List Tree:=[
  (.splitT 0 (.splitB 125 (.leaf .Y145_59 108 406 59 1) (.leaf .Y130_55 0 411 1 87)) (.splitB 111 (.leaf .Y141_56 108 409 27 3) (.leaf .Y130_55 0 412 2 43))),
  (.splitT 0 (.splitB 121 (.leaf .Y145_59 108 406 59 1) (.leaf .Y130_55 0 410 2 44)) (.splitB 105 (.leaf .Y139_57 108 409 36 2) (.leaf .Y130_55 0 413 1 85))),
  (.splitT 0 (.splitB 116 (.leaf .Y145_59 108 406 59 1) (.leaf .Y130_55 0 410 2 44)) (.splitB 100 (.leaf .Y136_58 108 413 59 1) (.leaf .Y130_55 0 412 2 43))),
  (.splitT 0 (.splitB 110 (.leaf .Y145_59 108 406 59 1) (.leaf .Y125_56 0 410 1 101)) (.splitB 93 (.leaf .Y139_57 108 409 36 2) (.leaf .Y125_56 0 412 1 99))),
  (.splitT 0 (.splitB 105 (.leaf .Y145_59 108 406 59 1) (.leaf .Y125_56 0 411 2 50)) (.splitB 86 (.leaf .Y145_57 108 414 67 1) (.leaf .Y125_56 0 412 1 99)))]
private theorem readyslice315_48:Ready 315 326 48 53:=by
  apply ready_batch slice315_48 rfl
  decide +kernel
private def slice315_53:List Tree:=[
  (.splitT 0 (.splitB 98 (.leaf .Y145_59 108 406 59 1) (.leaf .Y125_56 0 409 1 102)) (.splitB 79 (.leaf .Y147_57 108 411 70 1) (.leaf .Y125_56 0 413 1 98))),
  (.splitT 0 (.splitB 92 (.leaf .Y145_59 108 406 59 1) (.leaf .Y120_57 0 410 2 61)) (.splitB 71 (.leaf .Y147_57 108 411 70 1) (.leaf .Y120_57 0 415 1 117))),
  (.splitT 0 (.splitB 84 (.leaf .Y145_59 108 406 59 1) (.leaf .Y120_57 0 412 1 120)) (.splitB 61 (.leaf .Y145_59 108 407 58 1) (.leaf .Y115_58 0 415 1 140))),
  (.splitT 0 (.splitB 76 (.leaf .Y145_59 108 406 59 1) (.leaf .Y115_58 0 413 1 142)) (.leaf .Y115_58 0 415 4 35))]
private theorem readyslice315_53:Ready 315 326 53 57:=by
  apply ready_batch slice315_53 rfl
  decide +kernel
private def slice315_57:List Tree:=[
  (.splitT 0 (.splitB 67 (.leaf .Y145_59 108 406 59 1) (.leaf .Y115_58 0 414 1 141)) (.leaf .Y115_58 0 413 9 16)),
  (.splitT 0 (.splitB 58 (.leaf .Y145_59 108 406 59 1) (.leaf .Y115_58 0 415 1 140)) (.leaf .Y115_58 0 415 14 10)),
  (.splitT 0 (.splitB 48 (.leaf .Y145_59 108 406 59 1) (.leaf .Y115_58 0 414 1 141)) (.leaf .Y115_58 0 413 18 8)),
  (.splitT 0 (.splitB 38 (.leaf .Y145_59 108 406 59 1) (.leaf .Y115_58 0 414 1 141)) (.leaf .Y115_58 0 417 23 6)),
  (.splitT 0 (.leaf .Y115_58 0 415 2 70) (.leaf .Y115_58 0 417 28 5)),
  (.splitT 0 (.leaf .Y115_58 0 414 7 20) (.leaf .Y115_58 0 419 33 4))]
private theorem readyslice315_57:Ready 315 326 57 63:=by
  apply ready_batch slice315_57 rfl
  decide +kernel
private def slice315_63:List Tree:=[
  (.splitT 0 (.leaf .Y115_58 0 415 12 11) (.leaf .Y115_58 0 413 34 4)),
  (.splitT 0 (.leaf .Y115_58 0 418 21 6) (.leaf .Y115_58 0 412 44 3)),
  (.splitT 0 (.leaf .Y115_58 0 411 26 5) (.leaf .Y115_58 0 411 44 3)),
  (.splitT 0 (.leaf .Y115_58 0 411 32 4) (.leaf .Y115_58 0 417 60 2)),
  (.splitT 0 (.leaf .Y115_58 0 410 42 3) (.leaf .Y115_58 0 411 62 2)),
  (.splitT 0 (.leaf .Y115_58 0 419 56 2) (.leaf .Y115_58 0 409 61 2)),
  (.splitT 0 (.leaf .Y115_58 0 411 59 2) (.leaf .Y115_58 0 409 60 2)),
  (.splitT 0 (.leaf .Y115_58 0 408 59 2) (.leaf .Y141_53 0 418 49 2)),
  (.splitT 0 (.leaf .Y115_58 0 407 58 2) (.leaf .Y141_53 0 410 53 2)),
  (.splitT 0 (.leaf .Y115_58 0 407 57 2) (.leaf .Y115_58 0 417 103 1)),
  (.splitT 0 (.leaf .Y141_53 0 411 53 2) (.leaf .Y115_58 0 413 104 1)),
  (.splitT 0 (.leaf .Y115_58 0 417 98 1) (.leaf .Y115_58 0 410 105 1)),
  (.splitT 0 (.leaf .Y115_58 0 412 100 1) (.leaf .Y115_58 0 407 105 1)),
  (.splitT 0 (.leaf .Y115_58 0 409 101 1) (.leaf .Y141_53 0 417 93 1)),
  (.splitT 0 (.leaf .Y123_54 0 420 87 1) (.leaf .Y141_53 0 412 95 1)),
  (.splitT 0 (.leaf .Y141_53 0 414 91 1) (.leaf .Y141_53 0 409 96 1)),
  (.splitT 0 (.leaf .Y141_53 0 410 93 1) (.leaf .Y141_53 0 406 97 1)),
  (.splitT 0 (.leaf .Y141_53 0 407 94 1) (.leaf .Y141_53 0 404 97 1)),
  (.splitT 0 (.leaf .Y141_53 0 404 94 1) (.leaf .Y141_53 0 403 95 1)),
  (.splitT 0 (.leaf .Y141_53 0 403 93 1) (.leaf .Y141_53 0 403 93 1)),
  (.splitT 0 (.leaf .Y141_53 0 403 91 1) (.leaf .Y141_53 0 402 92 1)),
  (.splitT 0 (.leaf .Y141_53 0 402 90 1) (.leaf .Y141_53 0 402 90 1)),
  (.splitT 0 (.leaf .Y141_53 0 402 88 1) (.leaf .Y141_53 0 401 89 1)),
  (.splitT 0 (.leaf .Y141_53 0 402 86 1) (.leaf .Y141_53 0 401 87 1)),
  (.splitT 0 (.leaf .Y141_53 0 401 86 1) (.leaf .Y141_53 0 401 86 1)),
  (.splitT 0 (.leaf .Y141_53 0 401 84 1) (.leaf .Y141_53 0 400 85 1)),
  (.splitT 0 (.leaf .Y141_53 0 400 83 1) (.leaf .Y141_53 0 400 83 1)),
  (.splitT 0 (.leaf .Y141_53 0 400 81 1) (.leaf .Y141_53 0 399 82 1)),
  (.splitT 0 (.leaf .Y141_53 0 400 79 1) (.leaf .Y141_53 0 399 80 1)),
  (.splitT 0 (.leaf .Y141_53 0 399 79 1) (.leaf .Y141_53 0 399 79 1)),
  (.splitT 0 (.leaf .Y141_53 0 399 77 1) (.leaf .Y141_53 0 398 78 1)),
  (.splitT 0 (.leaf .Y141_53 0 398 77 1) (.leaf .Y141_53 0 398 77 1)),
  (.splitT 0 (.leaf .Y141_53 0 398 75 1) (.leaf .Y141_53 0 397 76 1)),
  (.splitT 0 (.leaf .Y141_53 0 398 74 1) (.leaf .Y141_53 0 397 75 1)),
  (.splitT 0 (.leaf .Y141_53 0 397 73 1) (.leaf .Y141_53 0 397 73 1)),
  (.splitT 0 (.leaf .Y141_53 0 397 72 1) (.leaf .Y141_53 0 396 73 1)),
  (.splitT 0 (.leaf .Y141_53 0 397 70 1) (.leaf .Y141_53 0 396 71 1)),
  (.splitT 0 (.leaf .Y141_53 0 396 70 1) (.leaf .Y141_53 0 396 70 1)),
  (.splitT 0 (.leaf .Y141_53 0 396 68 1) (.leaf .Y141_53 0 395 69 1)),
  (.splitT 0 (.leaf .Y141_53 0 396 67 1) (.leaf .Y141_53 0 395 68 1)),
  (.splitT 0 (.leaf .Y141_53 0 395 67 1) (.leaf .Y141_53 0 395 67 1)),
  (.splitT 0 (.leaf .Y141_53 0 395 65 1) (.leaf .Y141_53 0 394 66 1)),
  (.splitT 0 (.leaf .Y141_53 0 395 64 1) (.leaf .Y141_53 0 394 65 1)),
  (.splitT 0 (.leaf .Y141_53 0 394 64 1) (.leaf .Y141_53 0 394 64 1)),
  (.splitT 0 (.leaf .Y141_53 0 394 63 1) (.leaf .Y141_53 0 393 64 1)),
  (.splitT 0 (.leaf .Y141_53 0 394 61 1) (.leaf .Y141_53 0 393 62 1)),
  (.splitT 0 (.leaf .Y141_53 0 393 61 1) (.leaf .Y141_53 0 393 61 1)),
  (.splitT 0 (.leaf .Y141_53 0 393 60 1) (.leaf .Y141_53 0 392 61 1)),
  (.splitT 0 (.leaf .Y141_53 0 393 59 1) (.leaf .Y141_53 0 392 60 1)),
  (.splitT 0 (.leaf .Y141_53 0 392 59 1) (.leaf .Y141_53 0 392 59 1))]
private theorem readyslice315_63:Ready 315 326 63 113:=by
  apply ready_batch slice315_63 rfl
  decide +kernel

theorem ready315:Ready 315 326 0 113:=
  (ready_append readyslice315_0 (ready_append readyslice315_38 (ready_append readyslice315_43 (ready_append readyslice315_48 (ready_append readyslice315_53 (ready_append readyslice315_57 readyslice315_63))))))

end Koala6979.Pass86
