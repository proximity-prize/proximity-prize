import ProximityPrize.SubmissionLower.Arithmetic86

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace Koala6979.Pass86
private def slice335_0:List Tree:=[
  (.leaf .Y143_54 0 420 17 1),
  (.leaf .Y143_54 0 421 17 1),
  (.leaf .Y143_54 0 422 17 1),
  (.splitT 0 (.leaf .Y143_54 0 423 18 1) (.leaf .Y143_54 0 423 18 1)),
  (.splitT 0 (.leaf .Y143_54 0 425 18 1) (.leaf .Y143_54 0 425 18 1)),
  (.splitT 0 (.leaf .Y143_54 0 426 18 1) (.leaf .Y143_54 0 426 18 1)),
  (.splitT 0 (.leaf .Y143_54 0 427 19 1) (.leaf .Y143_54 0 427 19 1)),
  (.splitT 0 (.leaf .Y143_54 0 429 19 1) (.leaf .Y143_54 0 429 19 1)),
  (.splitT 0 (.leaf .Y143_54 0 430 20 1) (.leaf .Y143_54 0 430 20 1)),
  (.splitT 0 (.leaf .Y143_54 0 431 20 1) (.leaf .Y143_54 0 431 20 1)),
  (.splitT 0 (.leaf .Y143_54 0 433 20 1) (.leaf .Y143_54 0 433 20 1)),
  (.splitT 0 (.leaf .Y143_54 0 435 20 1) (.leaf .Y143_54 0 435 20 1)),
  (.splitT 0 (.leaf .Y143_54 0 436 21 1) (.leaf .Y143_54 0 436 21 1)),
  (.splitT 0 (.leaf .Y143_54 0 438 22 1) (.leaf .Y143_54 0 410 50 1)),
  (.splitT 0 (.leaf .Y143_54 0 412 50 1) (.leaf .Y143_54 0 412 50 1)),
  (.splitT 0 (.leaf .Y143_54 0 414 50 1) (.leaf .Y143_54 0 414 50 1)),
  (.splitT 0 (.leaf .Y143_54 0 416 51 1) (.leaf .Y143_54 0 416 51 1)),
  (.splitT 0 (.leaf .Y143_54 0 418 51 1) (.leaf .Y143_54 0 418 51 1)),
  (.splitT 0 (.leaf .Y143_54 0 420 52 1) (.leaf .Y143_54 0 420 52 1)),
  (.splitT 0 (.leaf .Y143_54 0 422 53 1) (.leaf .Y143_54 0 422 53 1)),
  (.splitT 0 (.leaf .Y143_54 0 424 53 1) (.leaf .Y143_54 0 424 53 1)),
  (.splitT 0 (.leaf .Y143_55 0 427 53 1) (.leaf .Y143_54 0 427 53 1)),
  (.splitT 0 (.leaf .Y143_55 0 429 54 1) (.leaf .Y143_54 0 427 56 1)),
  (.splitT 0 (.leaf .Y148_54 0 428 59 1) (.leaf .Y143_54 0 431 56 1)),
  (.splitT 0 (.leaf .Y148_54 0 429 61 1) (.leaf .Y143_55 0 430 60 1)),
  (.splitT 0 (.leaf .Y148_54 0 429 33 2) (.leaf .Y148_54 0 427 67 1)),
  (.splitT 0 (.leaf .Y148_54 0 427 18 4) (.leaf .Y148_54 0 430 67 1)),
  (.splitT 0 (.leaf .Y148_54 0 428 4 19) (.leaf .Y148_54 0 426 25 3)),
  (.splitT 0 (.splitB 197 (.leaf .Y145_59 94 419 46 1) (.leaf .Y148_54 0 428 1 75)) (.leaf .Y148_54 0 425 27 3)),
  (.splitT 0 (.splitB 196 (.leaf .Y145_59 94 419 46 1) (.leaf .Y148_54 0 426 3 26)) (.leaf .Y148_54 0 425 17 5)),
  (.splitT 0 (.splitB 194 (.leaf .Y145_59 94 418 47 1) (.leaf .Y148_54 0 427 1 78)) (.leaf .Y148_54 0 427 7 12)),
  (.splitT 0 (.splitB 193 (.leaf .Y145_59 94 418 47 1) (.leaf .Y148_54 0 425 3 27)) (.splitB 180 (.leaf .Y145_59 94 418 47 1) (.leaf .Y148_54 0 425 1 84))),
  (.splitT 0 (.splitB 191 (.leaf .Y145_59 94 418 47 1) (.leaf .Y148_54 0 424 2 42)) (.splitB 179 (.leaf .Y145_59 94 418 47 1) (.leaf .Y148_54 0 425 3 28))),
  (.splitT 0 (.splitB 189 (.leaf .Y145_59 94 418 47 1) (.leaf .Y148_54 0 425 1 84)) (.splitB 177 (.leaf .Y145_59 94 418 47 1) (.leaf .Y148_54 0 425 3 28))),
  (.splitT 0 (.splitB 187 (.leaf .Y145_59 94 418 47 1) (.leaf .Y148_54 0 423 1 86)) (.splitB 174 (.leaf .Y145_59 94 418 47 1) (.leaf .Y148_54 0 424 1 85)))]
private theorem readyslice335_0:Ready 335 340 0 35:=by
  apply ready_batch slice335_0 rfl
  decide +kernel
private def slice335_35:List Tree:=[
  (.splitT 0 (.splitB 186 (.leaf .Y145_59 94 418 47 1) (.leaf .Y148_54 0 422 3 29)) (.splitB 172 (.leaf .Y145_59 94 418 47 1) (.leaf .Y148_54 0 425 1 84))),
  (.splitT 0 (.splitB 184 (.leaf .Y145_59 94 418 47 1) (.leaf .Y148_54 0 422 3 29)) (.splitB 170 (.leaf .Y145_59 94 418 47 1) (.leaf .Y148_54 0 423 2 43))),
  (.splitT 0 (.splitB 182 (.leaf .Y145_59 94 418 47 1) (.leaf .Y148_54 0 422 3 29)) (.splitB 167 (.leaf .Y145_59 94 418 47 1) (.leaf .Y143_55 0 422 1 76))),
  (.splitT 0 (.splitB 179 (.leaf .Y145_59 94 418 47 1) (.leaf .Y148_54 0 421 1 88)) (.splitB 164 (.leaf .Y145_59 94 419 46 1) (.leaf .Y143_55 0 422 2 38))),
  (.splitT 0 (.splitB 177 (.leaf .Y145_59 94 418 47 1) (.leaf .Y148_54 0 422 1 87)) (.splitB 160 (.leaf .Y147_58 94 419 53 1) (.leaf .Y143_55 0 422 1 76))),
  (.splitT 0 (.splitB 175 (.leaf .Y145_59 94 418 47 1) (.leaf .Y148_54 0 422 1 87)) (.splitB 157 (.leaf .Y147_58 94 419 53 1) (.leaf .Y143_55 0 423 1 75)))]
private theorem readyslice335_35:Ready 335 340 35 41:=by
  apply ready_batch slice335_35 rfl
  decide +kernel
private def slice335_41:List Tree:=[
  (.splitT 0 (.splitB 173 (.leaf .Y145_59 94 418 47 1) (.leaf .Y143_55 0 420 2 39)) (.splitB 154 (.leaf .Y147_58 94 419 53 1) (.leaf .Y143_55 0 421 1 77))),
  (.splitT 0 (.splitB 169 (.leaf .Y145_59 94 418 47 1) (.leaf .Y143_55 0 419 1 79)) (.splitB 152 (.leaf .Y147_57 94 421 30 2) (.leaf .Y143_55 0 422 2 38))),
  (.splitT 0 (.splitB 166 (.leaf .Y145_59 94 418 47 1) (.leaf .Y143_55 0 420 1 78)) (.splitB 149 (.leaf .Y143_58 94 431 41 1) (.leaf .Y143_55 0 422 2 38))),
  (.splitT 0 (.splitB 163 (.leaf .Y145_59 94 419 46 1) (.leaf .Y143_55 0 420 1 78)) (.splitB 146 (.leaf .Y138_59 94 425 40 1) (.leaf .Y143_55 0 422 2 38))),
  (.splitT 0 (.splitB 160 (.leaf .Y145_59 94 419 46 1) (.leaf .Y143_55 0 419 1 79)) (.splitB 143 (.splitT 8 (.leaf .Y145_58 94 424 48 1) (.leaf .Y137_58 94 421 3 17)) (.leaf .Y143_55 0 422 1 76))),
  (.splitT 0 (.splitB 157 (.leaf .Y145_59 94 420 45 1) (.leaf .Y143_55 0 418 1 80)) (.splitB 140 (.leaf .Y137_58 94 421 3 17) (.leaf .Y143_55 0 420 2 39)))]
private theorem readyslice335_41:Ready 335 340 41 47:=by
  apply ready_batch slice335_41 rfl
  decide +kernel
private def slice335_47:List Tree:=[
  (.splitT 0 (.splitB 154 (.leaf .Y145_59 94 420 45 1) (.leaf .Y143_55 0 417 1 81)) (.splitB 136 (.leaf .Y138_58 94 422 10 5) (.leaf .Y143_55 0 421 1 77))),
  (.splitT 0 (.splitB 151 (.leaf .Y145_59 94 421 44 1) (.leaf .Y143_55 0 418 1 80)) (.splitB 133 (.splitT 8 (.leaf .Y148_57 94 425 28 2) (.splitB 114 (.leaf .Y138_59 94 424 41 1) (.leaf .Y137_58 94 420 26 2))) (.leaf .Y143_55 0 420 2 39))),
  (.splitT 0 (.splitB 148 (.leaf .Y145_59 94 421 44 1) (.leaf .Y143_55 0 419 1 79)) (.splitB 129 (.splitT 8 (.leaf .Y136_59 94 421 25 2) (.splitB 109 (.leaf .Y145_58 94 425 47 1) (.leaf .Y138_58 94 419 27 2))) (.leaf .Y143_55 0 421 1 77))),
  (.splitT 0 (.splitB 145 (.leaf .Y145_59 94 421 44 1) (.leaf .Y143_55 0 419 1 79)) (.splitB 125 (.splitT 8 (.leaf .Y135_59 94 421 26 2) (.splitB 105 (.leaf .Y147_58 94 420 52 1) (.leaf .Y135_59 94 428 45 1))) (.leaf .Y143_55 0 419 1 79))),
  (.splitT 0 (.splitB 142 (.leaf .Y145_59 94 421 44 1) (.leaf .Y143_55 0 418 2 40)) (.splitB 121 (.splitT 9 (.leaf .Y139_58 94 421 17 3) (.splitB 100 (.leaf .Y138_59 94 422 43 1) (.leaf .Y139_57 94 419 11 6))) (.leaf .Y137_56 0 420 1 69)))]
private theorem readyslice335_47:Ready 335 340 47 52:=by
  apply ready_batch slice335_47 rfl
  decide +kernel
private def slice335_52:List Tree:=[
  (.splitT 0 (.splitB 138 (.leaf .Y145_59 94 421 44 1) (.leaf .Y137_56 0 419 1 70)) (.splitB 116 (.splitT 9 (.leaf .Y134_59 94 423 27 2) (.splitB 95 (.leaf .Y147_58 94 420 52 1) (.leaf .Y136_58 94 422 25 2))) (.leaf .Y132_57 0 420 1 64))),
  (.splitT 0 (.splitB 134 (.leaf .Y145_59 94 422 43 1) (.leaf .Y132_57 0 416 2 34)) (.splitB 110 (.splitT 9 (.leaf .Y134_59 94 421 28 2) (.splitB 90 (.leaf .Y147_58 94 420 52 1) (.leaf .Y135_59 94 424 49 1))) (.leaf .Y132_57 0 420 1 64))),
  (.splitT 0 (.splitB 129 (.leaf .Y145_59 94 421 44 1) (.leaf .Y132_57 0 416 2 34)) (.splitB 104 (.splitT 9 (.leaf .Y136_59 94 428 42 1) (.splitB 84 (.leaf .Y147_58 94 420 52 1) (.leaf .Y136_58 94 420 26 2))) (.leaf .Y132_57 0 419 1 65))),
  (.splitT 0 (.splitB 123 (.leaf .Y145_59 94 421 44 1) (.leaf .Y132_57 0 417 1 67)) (.splitB 98 (.leaf .Y135_58 94 423 7 8) (.leaf .Y132_57 0 420 1 64))),
  (.splitT 0 (.splitB 118 (.leaf .Y145_59 94 421 44 1) (.leaf .Y132_57 0 418 1 66)) (.splitB 90 (.leaf .Y138_58 94 428 22 2) (.leaf .Y127_58 0 421 1 82))),
  (.splitT 0 (.splitB 112 (.leaf .Y145_59 94 421 44 1) (.leaf .Y127_58 0 418 1 85)) (.splitB 82 (.leaf .Y138_58 94 424 24 2) (.leaf .Y127_58 0 420 1 83)))]
private theorem readyslice335_52:Ready 335 340 52 58:=by
  apply ready_batch slice335_52 rfl
  decide +kernel
private def slice335_58:List Tree:=[
  (.splitT 0 (.splitB 105 (.leaf .Y145_59 94 421 44 1) (.leaf .Y127_58 0 417 1 86)) (.splitB 73 (.leaf .Y147_58 94 419 53 1) (.leaf .Y122_59 0 421 1 102))),
  (.splitT 0 (.splitB 99 (.leaf .Y145_59 94 420 45 1) (.leaf .Y127_58 0 419 1 84)) (.splitB 63 (.leaf .Y145_59 94 418 47 1) (.leaf .Y122_59 0 423 1 100))),
  (.splitT 0 (.splitB 90 (.leaf .Y145_59 94 420 45 1) (.leaf .Y122_59 0 417 1 106)) (.splitB 50 (.leaf .Y145_59 94 418 47 1) (.leaf .Y117_60 0 422 1 124))),
  (.splitT 0 (.splitB 82 (.leaf .Y145_59 94 419 46 1) (.leaf .Y122_59 0 419 1 104)) (.splitB 35 (.leaf .Y145_59 94 417 48 1) (.leaf .Y117_60 0 424 1 122)))]
private theorem readyslice335_58:Ready 335 340 58 62:=by
  apply ready_batch slice335_58 rfl
  decide +kernel
private def slice335_62:List Tree:=[
  (.splitT 0 (.splitB 71 (.leaf .Y145_59 94 419 46 1) (.leaf .Y117_60 0 419 1 127)) (.leaf .Y117_60 0 423 4 31)),
  (.splitT 0 (.splitB 60 (.leaf .Y145_59 94 418 47 1) (.leaf .Y117_60 0 420 1 126)) (.leaf .Y117_60 0 424 10 13)),
  (.splitT 0 (.splitB 48 (.leaf .Y145_59 94 416 49 1) (.leaf .Y117_60 0 421 1 125)) (.leaf .Y117_60 0 423 18 7)),
  (.splitT 0 (.splitB 36 (.leaf .Y145_59 94 415 50 1) (.leaf .Y117_60 0 421 1 125)) (.leaf .Y117_60 0 421 25 5)),
  (.splitT 0 (.splitB 23 (.leaf .Y145_59 94 415 50 1) (.leaf .Y117_60 0 421 1 125)) (.leaf .Y117_60 0 422 31 4))]
private theorem readyslice335_62:Ready 335 340 62 67:=by
  apply ready_batch slice335_62 rfl
  decide +kernel
private def slice335_67:List Tree:=[
  (.splitT 0 (.leaf .Y117_60 0 420 8 16) (.leaf .Y117_60 0 426 40 3)),
  (.splitT 0 (.leaf .Y117_60 0 420 16 8) (.leaf .Y117_60 0 420 42 3)),
  (.splitT 0 (.leaf .Y117_60 0 419 21 6) (.leaf .Y117_60 0 419 41 3)),
  (.splitT 0 (.leaf .Y117_60 0 419 30 4) (.leaf .Y117_60 0 423 58 2)),
  (.splitT 0 (.leaf .Y117_60 0 423 38 3) (.leaf .Y117_60 0 419 59 2)),
  (.splitT 0 (.leaf .Y117_60 0 417 39 3) (.leaf .Y117_60 0 417 59 2)),
  (.splitT 0 (.leaf .Y117_60 0 417 38 3) (.leaf .Y117_59 0 423 54 2)),
  (.splitT 0 (.leaf .Y117_60 0 420 55 2) (.leaf .Y117_59 0 418 56 2)),
  (.splitT 0 (.leaf .Y117_60 0 416 55 2) (.leaf .Y117_60 0 428 98 1)),
  (.splitT 0 (.leaf .Y117_59 0 422 51 2) (.leaf .Y117_60 0 425 99 1)),
  (.splitT 0 (.leaf .Y117_59 0 416 53 2) (.leaf .Y117_60 0 421 100 1)),
  (.splitT 0 (.leaf .Y117_59 0 415 52 2) (.leaf .Y117_59 0 427 92 1)),
  (.splitT 0 (.leaf .Y117_60 0 425 92 1) (.leaf .Y117_59 0 423 94 1)),
  (.splitT 0 (.leaf .Y117_60 0 421 94 1) (.leaf .Y117_59 0 420 95 1)),
  (.splitT 0 (.leaf .Y117_59 0 426 86 1) (.leaf .Y143_55 0 424 74 1)),
  (.splitT 0 (.leaf .Y117_59 0 421 89 1) (.leaf .Y143_55 0 420 78 1)),
  (.splitT 0 (.leaf .Y117_59 0 418 90 1) (.leaf .Y143_55 0 418 80 1)),
  (.splitT 0 (.leaf .Y143_55 0 425 73 1) (.leaf .Y143_55 0 415 83 1)),
  (.splitT 0 (.leaf .Y143_55 0 420 78 1) (.leaf .Y143_54 0 422 82 1)),
  (.splitT 0 (.leaf .Y143_55 0 417 81 1) (.leaf .Y143_54 0 418 84 1)),
  (.splitT 0 (.leaf .Y143_54 0 422 79 1) (.leaf .Y143_54 0 416 85 1)),
  (.splitT 0 (.leaf .Y143_54 0 418 81 1) (.leaf .Y143_54 0 413 86 1)),
  (.splitT 0 (.leaf .Y143_54 0 415 82 1) (.leaf .Y143_54 0 411 86 1)),
  (.splitT 0 (.leaf .Y143_54 0 412 83 1) (.leaf .Y143_54 0 411 84 1)),
  (.splitT 0 (.leaf .Y143_54 0 411 82 1) (.leaf .Y143_54 0 410 83 1)),
  (.splitT 0 (.leaf .Y143_54 0 411 81 1) (.leaf .Y143_54 0 410 82 1)),
  (.splitT 0 (.leaf .Y143_54 0 410 80 1) (.leaf .Y143_54 0 410 80 1)),
  (.splitT 0 (.leaf .Y143_54 0 410 79 1) (.leaf .Y143_54 0 409 80 1)),
  (.splitT 0 (.leaf .Y143_54 0 410 77 1) (.leaf .Y143_54 0 409 78 1)),
  (.splitT 0 (.leaf .Y143_54 0 409 77 1) (.leaf .Y143_54 0 409 77 1)),
  (.splitT 0 (.leaf .Y143_54 0 409 75 1) (.leaf .Y143_54 0 408 76 1)),
  (.splitT 0 (.leaf .Y143_54 0 409 74 1) (.leaf .Y143_54 0 408 75 1)),
  (.splitT 0 (.leaf .Y143_54 0 408 73 1) (.leaf .Y143_54 0 408 73 1)),
  (.splitT 0 (.leaf .Y143_54 0 408 72 1) (.leaf .Y143_54 0 407 73 1)),
  (.splitT 0 (.leaf .Y143_54 0 408 70 1) (.leaf .Y143_54 0 407 71 1)),
  (.splitT 0 (.leaf .Y143_54 0 407 70 1) (.leaf .Y143_54 0 407 70 1)),
  (.splitT 0 (.leaf .Y143_54 0 407 69 1) (.leaf .Y143_54 0 406 70 1)),
  (.splitT 0 (.leaf .Y143_54 0 407 67 1) (.leaf .Y143_54 0 406 68 1)),
  (.splitT 0 (.leaf .Y143_54 0 407 66 1) (.leaf .Y143_54 0 406 67 1)),
  (.splitT 0 (.leaf .Y143_54 0 406 66 1) (.leaf .Y143_54 0 405 67 1)),
  (.splitT 0 (.leaf .Y143_54 0 406 65 1) (.leaf .Y143_54 0 405 66 1)),
  (.splitT 0 (.leaf .Y143_54 0 405 64 1) (.leaf .Y143_54 0 405 64 1)),
  (.splitT 0 (.leaf .Y143_54 0 405 63 1) (.leaf .Y143_54 0 405 63 1)),
  (.splitT 0 (.leaf .Y143_54 0 405 62 1) (.leaf .Y143_54 0 404 63 1)),
  (.splitT 0 (.leaf .Y143_54 0 405 61 1) (.leaf .Y143_54 0 404 62 1)),
  (.splitT 0 (.leaf .Y143_54 0 404 61 1) (.leaf .Y143_54 0 404 61 1)),
  (.splitT 0 (.leaf .Y143_54 0 404 60 1) (.leaf .Y143_54 0 403 61 1)),
  (.splitT 0 (.leaf .Y143_54 0 404 59 1) (.leaf .Y143_54 0 403 60 1)),
  (.splitT 0 (.leaf .Y143_54 0 403 59 1) (.leaf .Y143_54 0 403 59 1)),
  (.splitT 0 (.leaf .Y143_54 0 403 58 1) (.leaf .Y143_54 0 403 58 1)),
  (.splitT 0 (.leaf .Y143_54 0 403 56 1) (.leaf .Y143_54 0 402 57 1)),
  (.splitT 0 (.leaf .Y143_54 0 403 55 1) (.leaf .Y143_54 0 402 56 1)),
  (.splitT 0 (.leaf .Y143_54 0 402 55 1) (.leaf .Y143_54 0 402 55 1)),
  (.splitT 0 (.leaf .Y143_54 0 402 55 1) (.leaf .Y143_54 0 402 55 1)),
  (.splitT 0 (.leaf .Y143_54 0 402 54 1) (.leaf .Y143_54 0 401 55 1)),
  (.splitT 0 (.leaf .Y143_54 0 402 53 1) (.leaf .Y143_54 0 401 54 1)),
  (.splitT 0 (.leaf .Y143_54 0 401 53 1) (.leaf .Y143_54 0 401 53 1)),
  (.splitT 0 (.leaf .Y143_54 0 401 52 1) (.leaf .Y143_54 0 401 52 1)),
  (.splitT 0 (.leaf .Y143_54 0 401 51 1) (.leaf .Y143_54 0 400 52 1)),
  (.splitT 0 (.leaf .Y143_54 0 401 50 1) (.leaf .Y143_54 0 400 51 1))]
private theorem readyslice335_67:Ready 335 340 67 127:=by
  apply ready_batch slice335_67 rfl
  decide +kernel

theorem ready335:Ready 335 340 0 127:=
  (ready_append readyslice335_0 (ready_append readyslice335_35 (ready_append readyslice335_41 (ready_append readyslice335_47 (ready_append readyslice335_52 (ready_append readyslice335_58 (ready_append readyslice335_62 readyslice335_67)))))))

end Koala6979.Pass86
