import ProximityPrize.SubmissionLower.Arithmetic86

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace Koala6979.Pass86
private def slice327_0:List Tree:=[
  (.leaf .Y143_54 0 414 17 1),
  (.leaf .Y143_54 0 415 17 1),
  (.leaf .Y143_54 0 416 17 1),
  (.splitT 0 (.leaf .Y143_54 0 417 18 1) (.leaf .Y143_54 0 417 18 1)),
  (.splitT 0 (.leaf .Y143_54 0 419 18 1) (.leaf .Y143_54 0 419 18 1)),
  (.splitT 0 (.leaf .Y143_54 0 420 18 1) (.leaf .Y143_54 0 420 18 1)),
  (.splitT 0 (.leaf .Y143_54 0 421 19 1) (.leaf .Y143_54 0 421 19 1)),
  (.splitT 0 (.leaf .Y143_54 0 423 19 1) (.leaf .Y143_54 0 423 19 1)),
  (.splitT 0 (.leaf .Y143_54 0 424 20 1) (.leaf .Y143_54 0 424 20 1)),
  (.splitT 0 (.leaf .Y143_54 0 425 20 1) (.leaf .Y143_54 0 425 20 1)),
  (.splitT 0 (.leaf .Y143_54 0 427 20 1) (.leaf .Y143_54 0 427 20 1)),
  (.splitT 0 (.leaf .Y143_54 0 428 21 1) (.leaf .Y143_54 0 428 21 1)),
  (.splitT 0 (.leaf .Y143_54 0 430 21 1) (.leaf .Y143_54 0 430 21 1)),
  (.splitT 0 (.leaf .Y143_54 0 432 22 1) (.leaf .Y143_54 0 432 22 1)),
  (.splitT 0 (.leaf .Y143_54 0 434 22 1) (.leaf .Y143_54 0 434 22 1)),
  (.splitT 0 (.leaf .Y143_54 0 408 50 1) (.leaf .Y143_54 0 407 51 1)),
  (.splitT 0 (.leaf .Y143_54 0 410 51 1) (.leaf .Y143_54 0 410 51 1)),
  (.splitT 0 (.leaf .Y143_54 0 412 51 1) (.leaf .Y143_54 0 412 51 1)),
  (.splitT 0 (.leaf .Y143_54 0 414 52 1) (.leaf .Y143_54 0 414 52 1)),
  (.splitT 0 (.leaf .Y143_54 0 416 53 1) (.leaf .Y143_54 0 416 53 1)),
  (.splitT 0 (.leaf .Y143_54 0 418 53 1) (.leaf .Y143_54 0 418 53 1)),
  (.splitT 0 (.leaf .Y143_54 0 421 53 1) (.leaf .Y143_54 0 421 53 1)),
  (.splitT 0 (.leaf .Y143_54 0 423 54 1) (.leaf .Y143_54 0 422 55 1)),
  (.splitT 0 (.leaf .Y143_54 0 423 58 1) (.leaf .Y143_54 0 422 59 1)),
  (.splitT 0 (.leaf .Y143_54 0 426 58 1) (.leaf .Y143_54 0 421 63 1)),
  (.splitT 0 (.leaf .Y147_53 0 426 62 1) (.leaf .Y143_54 0 424 64 1)),
  (.splitT 0 (.leaf .Y147_53 0 432 59 1) (.leaf .Y143_54 0 429 62 1)),
  (.splitT 0 (.leaf .Y147_53 0 423 24 3) (.leaf .Y147_53 0 429 66 1)),
  (.splitT 0 (.leaf .Y151_52 0 423 16 5) (.leaf .Y147_53 0 429 35 2)),
  (.splitT 0 (.leaf .Y151_52 0 423 3 27) (.leaf .Y143_54 0 423 27 3)),
  (.splitT 0 (.splitB 187 (.leaf .Y145_59 100 414 51 1) (.leaf .Y151_52 0 423 1 83)) (.leaf .Y147_53 0 421 18 5)),
  (.splitT 0 (.splitB 186 (.leaf .Y145_59 100 414 51 1) (.leaf .Y147_53 0 424 2 41)) (.leaf .Y147_53 0 425 11 8)),
  (.splitT 0 (.splitB 184 (.leaf .Y145_59 100 414 51 1) (.leaf .Y147_53 0 420 2 44)) (.leaf .Y147_53 0 424 2 46)),
  (.splitT 0 (.splitB 182 (.leaf .Y145_59 100 413 52 1) (.leaf .Y147_53 0 422 1 88)) (.splitB 172 (.leaf .Y145_59 100 413 52 1) (.leaf .Y147_53 0 422 2 47))),
  (.splitT 0 (.splitB 180 (.leaf .Y145_59 100 413 52 1) (.leaf .Y147_53 0 421 1 91)) (.splitB 169 (.leaf .Y145_59 100 413 52 1) (.leaf .Y143_54 0 419 1 90)))]
private theorem readyslice327_0:Ready 327 334 0 35:=by
  apply ready_batch slice327_0 rfl
  decide +kernel
private def slice327_35:List Tree:=[
  (.splitT 0 (.splitB 178 (.leaf .Y145_59 100 413 52 1) (.leaf .Y147_53 0 420 1 94)) (.splitB 167 (.leaf .Y145_59 100 413 52 1) (.leaf .Y143_54 0 421 2 44))),
  (.splitT 0 (.splitB 176 (.leaf .Y145_59 100 413 52 1) (.leaf .Y143_54 0 420 1 89)) (.splitB 164 (.leaf .Y145_59 100 413 52 1) (.leaf .Y143_54 0 421 1 88))),
  (.splitT 0 (.splitB 174 (.leaf .Y145_59 100 413 52 1) (.leaf .Y143_54 0 419 2 45)) (.splitB 161 (.leaf .Y145_59 100 413 52 1) (.leaf .Y143_54 0 421 1 88))),
  (.splitT 0 (.splitB 171 (.leaf .Y145_59 100 413 52 1) (.leaf .Y143_54 0 419 1 90)) (.splitB 158 (.leaf .Y145_59 100 413 52 1) (.leaf .Y143_54 0 418 2 46))),
  (.splitT 0 (.splitB 169 (.leaf .Y145_59 100 413 52 1) (.leaf .Y143_54 0 419 2 45)) (.splitB 155 (.leaf .Y147_57 100 420 61 1) (.leaf .Y143_54 0 419 2 45)))]
private theorem readyslice327_35:Ready 327 334 35 40:=by
  apply ready_batch slice327_35 rfl
  decide +kernel
private def slice327_40:List Tree:=[
  (.splitT 0 (.splitB 166 (.leaf .Y145_59 100 413 52 1) (.leaf .Y143_54 0 417 2 46)) (.splitB 151 (.leaf .Y147_58 100 415 57 1) (.leaf .Y143_54 0 420 1 89))),
  (.splitT 0 (.splitB 163 (.leaf .Y145_59 100 413 52 1) (.leaf .Y143_54 0 418 1 91)) (.splitB 148 (.leaf .Y147_58 100 415 57 1) (.leaf .Y143_54 0 419 2 45))),
  (.splitT 0 (.splitB 160 (.leaf .Y145_59 100 413 52 1) (.leaf .Y143_54 0 418 1 91)) (.splitB 145 (.leaf .Y145_57 100 415 33 2) (.leaf .Y143_54 0 417 2 46))),
  (.splitT 0 (.splitB 157 (.leaf .Y145_59 100 413 52 1) (.leaf .Y143_54 0 418 1 91)) (.splitB 142 (.leaf .Y136_59 100 421 49 1) (.leaf .Y143_54 0 417 1 92))),
  (.splitT 0 (.splitB 154 (.leaf .Y145_59 100 413 52 1) (.leaf .Y143_54 0 415 2 47)) (.splitB 139 (.leaf .Y136_59 100 421 49 1) (.leaf .Y143_54 0 418 1 91)))]
private theorem readyslice327_40:Ready 327 334 40 45:=by
  apply ready_batch slice327_40 rfl
  decide +kernel
private def slice327_45:List Tree:=[
  (.splitT 0 (.splitB 151 (.leaf .Y145_59 100 413 52 1) (.leaf .Y143_54 0 415 2 47)) (.splitB 136 (.leaf .Y139_57 100 417 13 5) (.leaf .Y143_54 0 419 1 90))),
  (.splitT 0 (.splitB 148 (.leaf .Y145_59 100 413 52 1) (.leaf .Y143_54 0 415 2 46)) (.splitB 132 (.leaf .Y136_58 100 422 25 2) (.leaf .Y143_54 0 416 1 93))),
  (.splitT 0 (.splitB 145 (.leaf .Y145_59 100 413 52 1) (.leaf .Y143_54 0 417 2 45)) (.splitB 129 (.leaf .Y136_58 100 420 26 2) (.leaf .Y143_54 0 418 1 91))),
  (.splitT 0 (.splitB 141 (.leaf .Y145_59 100 413 52 1) (.leaf .Y143_54 0 415 1 92)) (.splitB 125 (.splitT 8 (.leaf .Y136_59 100 420 50 1) (.splitB 110 (.leaf .Y135_59 100 426 47 1) (.leaf .Y139_57 100 417 32 2))) (.leaf .Y132_56 0 415 1 74))),
  (.splitT 0 (.splitB 138 (.leaf .Y145_59 100 413 52 1) (.leaf .Y132_56 0 414 1 75)) (.splitB 120 (.leaf .Y136_57 100 420 1 61) (.leaf .Y132_56 0 415 1 74)))]
private theorem readyslice327_45:Ready 327 334 45 50:=by
  apply ready_batch slice327_45 rfl
  decide +kernel
private def slice327_50:List Tree:=[
  (.splitT 0 (.splitB 134 (.leaf .Y145_59 100 413 52 1) (.leaf .Y132_56 0 416 1 73)) (.splitB 115 (.leaf .Y135_58 100 423 25 2) (.leaf .Y132_56 0 416 1 73))),
  (.splitT 0 (.splitB 129 (.leaf .Y145_59 100 413 52 1) (.leaf .Y132_56 0 415 1 74)) (.splitB 110 (.leaf .Y130_58 100 417 3 25) (.leaf .Y132_56 0 417 1 72))),
  (.splitT 0 (.splitB 124 (.leaf .Y145_59 100 413 52 1) (.leaf .Y132_56 0 414 1 75)) (.splitB 104 (.leaf .Y139_57 100 417 16 4) (.leaf .Y132_56 0 415 1 74))),
  (.splitT 0 (.splitB 119 (.leaf .Y145_59 100 413 52 1) (.leaf .Y132_56 0 413 1 76)) (.splitB 98 (.leaf .Y136_58 100 415 29 2) (.leaf .Y127_57 0 416 1 87))),
  (.splitT 0 (.splitB 114 (.leaf .Y145_59 100 412 53 1) (.leaf .Y132_56 0 414 1 75)) (.splitB 92 (.leaf .Y139_57 100 420 21 3) (.leaf .Y127_57 0 418 1 85)))]
private theorem readyslice327_50:Ready 327 334 50 55:=by
  apply ready_batch slice327_50 rfl
  decide +kernel
private def slice327_55:List Tree:=[
  (.splitT 0 (.splitB 108 (.leaf .Y145_59 100 412 53 1) (.leaf .Y127_57 0 416 1 87)) (.splitB 84 (.leaf .Y138_58 100 426 46 1) (.leaf .Y127_57 0 417 1 86))),
  (.splitT 0 (.splitB 102 (.leaf .Y145_59 100 412 53 1) (.leaf .Y127_57 0 416 1 87)) (.splitB 75 (.leaf .Y147_58 100 413 59 1) (.leaf .Y122_58 0 418 1 105))),
  (.splitT 0 (.splitB 94 (.leaf .Y145_59 100 412 53 1) (.leaf .Y122_58 0 414 1 109)) (.splitB 66 (.leaf .Y145_59 100 413 52 1) (.leaf .Y122_58 0 418 1 105))),
  (.splitT 0 (.splitB 87 (.leaf .Y145_59 100 412 53 1) (.leaf .Y122_58 0 417 1 106)) (.splitB 55 (.leaf .Y145_59 100 413 52 1) (.leaf .Y117_59 0 420 1 126)))]
private theorem readyslice327_55:Ready 327 334 55 59:=by
  apply ready_batch slice327_55 rfl
  decide +kernel
private def slice327_59:List Tree:=[
  (.splitT 0 (.splitB 78 (.leaf .Y145_59 100 412 53 1) (.leaf .Y117_59 0 417 1 129)) (.splitB 42 (.leaf .Y145_59 100 413 52 1) (.leaf .Y117_59 0 420 1 126))),
  (.splitT 0 (.splitB 68 (.leaf .Y145_59 100 412 53 1) (.leaf .Y117_59 0 416 1 130)) (.leaf .Y117_59 0 420 3 42)),
  (.splitT 0 (.splitB 58 (.leaf .Y145_59 100 412 53 1) (.leaf .Y117_59 0 417 1 129)) (.leaf .Y117_59 0 420 9 14)),
  (.splitT 0 (.splitB 48 (.leaf .Y145_59 100 412 53 1) (.leaf .Y117_59 0 418 1 128)) (.leaf .Y117_59 0 420 14 9))]
private theorem readyslice327_59:Ready 327 334 59 63:=by
  apply ready_batch slice327_59 rfl
  decide +kernel
private def slice327_63:List Tree:=[
  (.splitT 0 (.splitB 37 (.leaf .Y145_59 100 412 53 1) (.leaf .Y117_59 0 417 1 129)) (.leaf .Y117_59 0 420 18 7)),
  (.splitT 0 (.splitB 26 (.leaf .Y145_59 100 411 54 1) (.leaf .Y117_59 0 418 1 128)) (.leaf .Y117_59 0 418 26 5)),
  (.splitT 0 (.leaf .Y117_59 0 417 5 26) (.leaf .Y117_59 0 417 33 4)),
  (.splitT 0 (.leaf .Y117_59 0 419 14 9) (.leaf .Y117_59 0 422 41 3)),
  (.splitT 0 (.leaf .Y117_59 0 416 21 6) (.leaf .Y117_59 0 416 42 3)),
  (.splitT 0 (.leaf .Y117_59 0 420 30 4) (.leaf .Y117_59 0 427 56 2)),
  (.splitT 0 (.leaf .Y117_59 0 422 38 3) (.leaf .Y117_59 0 419 59 2)),
  (.splitT 0 (.leaf .Y117_59 0 414 40 3) (.leaf .Y117_59 0 414 60 2)),
  (.splitT 0 (.leaf .Y117_59 0 414 39 3) (.leaf .Y117_59 0 413 59 2)),
  (.splitT 0 (.leaf .Y117_59 0 416 56 2) (.leaf .Y117_59 0 413 58 2)),
  (.splitT 0 (.leaf .Y117_59 0 412 57 2) (.leaf .Y117_59 0 412 57 2)),
  (.splitT 0 (.leaf .Y117_59 0 412 56 2) (.leaf .Y117_59 0 424 99 1)),
  (.splitT 0 (.leaf .Y117_59 0 411 55 2) (.leaf .Y117_59 0 420 100 1)),
  (.splitT 0 (.leaf .Y117_59 0 411 54 2) (.leaf .Y117_59 0 417 101 1)),
  (.splitT 0 (.leaf .Y117_59 0 422 93 1) (.leaf .Y117_59 0 414 101 1)),
  (.splitT 0 (.leaf .Y117_59 0 418 95 1) (.leaf .Y117_59 0 412 101 1)),
  (.splitT 0 (.leaf .Y117_59 0 415 96 1) (.leaf .Y117_59 0 409 102 1)),
  (.splitT 0 (.leaf .Y117_59 0 412 97 1) (.leaf .Y143_54 0 421 88 1)),
  (.splitT 0 (.leaf .Y117_59 0 409 97 1) (.leaf .Y143_54 0 416 90 1)),
  (.splitT 0 (.leaf .Y143_54 0 419 85 1) (.leaf .Y143_54 0 413 91 1)),
  (.splitT 0 (.leaf .Y143_54 0 415 87 1) (.leaf .Y143_54 0 410 92 1)),
  (.splitT 0 (.leaf .Y143_54 0 412 88 1) (.leaf .Y143_54 0 408 92 1)),
  (.splitT 0 (.leaf .Y143_54 0 409 89 1) (.leaf .Y143_54 0 407 91 1)),
  (.splitT 0 (.leaf .Y143_54 0 407 89 1) (.leaf .Y143_54 0 407 89 1)),
  (.splitT 0 (.leaf .Y143_54 0 407 88 1) (.leaf .Y143_54 0 407 88 1)),
  (.splitT 0 (.leaf .Y143_54 0 407 86 1) (.leaf .Y143_54 0 406 87 1)),
  (.splitT 0 (.leaf .Y143_54 0 407 84 1) (.leaf .Y143_54 0 406 85 1)),
  (.splitT 0 (.leaf .Y143_54 0 406 83 1) (.leaf .Y143_54 0 405 84 1)),
  (.splitT 0 (.leaf .Y143_54 0 406 81 1) (.leaf .Y143_54 0 405 82 1)),
  (.splitT 0 (.leaf .Y143_54 0 405 81 1) (.leaf .Y143_54 0 405 81 1)),
  (.splitT 0 (.leaf .Y143_54 0 405 79 1) (.leaf .Y143_54 0 404 80 1)),
  (.splitT 0 (.leaf .Y143_54 0 405 78 1) (.leaf .Y143_54 0 404 79 1)),
  (.splitT 0 (.leaf .Y143_54 0 404 77 1) (.leaf .Y143_54 0 404 77 1)),
  (.splitT 0 (.leaf .Y143_54 0 404 76 1) (.leaf .Y143_54 0 403 77 1)),
  (.splitT 0 (.leaf .Y143_54 0 403 75 1) (.leaf .Y143_54 0 403 75 1)),
  (.splitT 0 (.leaf .Y143_54 0 403 74 1) (.leaf .Y143_54 0 403 74 1)),
  (.splitT 0 (.leaf .Y143_54 0 403 72 1) (.leaf .Y143_54 0 402 73 1)),
  (.splitT 0 (.leaf .Y143_54 0 403 71 1) (.leaf .Y143_54 0 402 72 1)),
  (.splitT 0 (.leaf .Y143_54 0 402 70 1) (.leaf .Y143_54 0 402 70 1)),
  (.splitT 0 (.leaf .Y143_54 0 402 69 1) (.leaf .Y143_54 0 401 70 1)),
  (.splitT 0 (.leaf .Y143_54 0 402 68 1) (.leaf .Y143_54 0 401 69 1)),
  (.splitT 0 (.leaf .Y143_54 0 401 67 1) (.leaf .Y143_54 0 401 67 1)),
  (.splitT 0 (.leaf .Y143_54 0 401 66 1) (.leaf .Y143_54 0 400 67 1)),
  (.splitT 0 (.leaf .Y143_54 0 401 65 1) (.leaf .Y143_54 0 400 66 1)),
  (.splitT 0 (.leaf .Y143_54 0 400 65 1) (.leaf .Y143_54 0 400 65 1)),
  (.splitT 0 (.leaf .Y143_54 0 400 63 1) (.leaf .Y143_54 0 399 64 1)),
  (.splitT 0 (.leaf .Y143_54 0 400 62 1) (.leaf .Y143_54 0 399 63 1)),
  (.splitT 0 (.leaf .Y143_54 0 399 62 1) (.leaf .Y143_54 0 399 62 1)),
  (.splitT 0 (.leaf .Y143_54 0 399 61 1) (.leaf .Y143_54 0 399 61 1)),
  (.splitT 0 (.leaf .Y143_54 0 399 60 1) (.leaf .Y143_54 0 398 61 1)),
  (.splitT 0 (.leaf .Y143_54 0 399 59 1) (.leaf .Y143_54 0 398 60 1)),
  (.splitT 0 (.leaf .Y143_54 0 398 59 1) (.leaf .Y143_54 0 398 59 1)),
  (.splitT 0 (.leaf .Y143_54 0 398 58 1) (.leaf .Y143_54 0 397 59 1)),
  (.splitT 0 (.leaf .Y143_54 0 398 57 1) (.leaf .Y143_54 0 397 58 1)),
  (.splitT 0 (.leaf .Y143_54 0 397 56 1) (.leaf .Y143_54 0 397 56 1)),
  (.splitT 0 (.leaf .Y143_54 0 397 55 1) (.leaf .Y143_54 0 397 55 1)),
  (.splitT 0 (.leaf .Y143_54 0 397 54 1) (.leaf .Y143_54 0 396 55 1)),
  (.splitT 0 (.leaf .Y143_54 0 397 54 1) (.leaf .Y143_54 0 396 55 1))]
private theorem readyslice327_63:Ready 327 334 63 121:=by
  apply ready_batch slice327_63 rfl
  decide +kernel

theorem ready327:Ready 327 334 0 121:=
  (ready_append readyslice327_0 (ready_append readyslice327_35 (ready_append readyslice327_40 (ready_append readyslice327_45 (ready_append readyslice327_50 (ready_append readyslice327_55 (ready_append readyslice327_59 readyslice327_63)))))))

end Koala6979.Pass86
