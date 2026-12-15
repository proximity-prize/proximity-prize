import ProximityPrize.SubmissionLower.Arithmetic86

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace Koala6979.Pass86
private def slice350_0:List Tree:=[
  (.leaf .Y147_56 0 432 17 1),
  (.leaf .Y147_56 0 433 17 1),
  (.leaf .Y147_56 0 434 17 1),
  (.splitT 0 (.leaf .Y147_56 0 436 17 1) (.leaf .Y147_56 0 436 17 1)),
  (.splitT 0 (.leaf .Y147_56 0 437 18 1) (.leaf .Y147_56 0 437 18 1)),
  (.splitT 0 (.leaf .Y147_56 0 438 18 1) (.leaf .Y147_56 0 412 44 1)),
  (.splitT 0 (.leaf .Y147_56 0 413 45 1) (.leaf .Y147_56 0 413 45 1)),
  (.splitT 0 (.leaf .Y147_56 0 414 46 1) (.leaf .Y147_56 0 414 46 1)),
  (.splitT 0 (.leaf .Y147_56 0 415 47 1) (.leaf .Y147_56 0 415 47 1)),
  (.splitT 0 (.leaf .Y147_56 0 417 46 1) (.leaf .Y147_56 0 417 46 1)),
  (.splitT 0 (.leaf .Y147_56 0 418 47 1) (.leaf .Y147_56 0 418 47 1)),
  (.splitT 0 (.leaf .Y147_56 0 419 48 1) (.leaf .Y147_56 0 419 48 1)),
  (.splitT 0 (.leaf .Y147_56 0 421 48 1) (.leaf .Y147_56 0 421 48 1)),
  (.splitT 0 (.leaf .Y147_56 0 423 49 1) (.leaf .Y147_56 0 423 49 1)),
  (.splitT 0 (.leaf .Y147_56 0 424 50 1) (.leaf .Y147_56 0 424 50 1)),
  (.splitT 0 (.leaf .Y147_56 0 426 50 1) (.leaf .Y147_56 0 426 50 1)),
  (.splitT 0 (.leaf .Y147_56 0 428 51 1) (.leaf .Y147_56 0 428 51 1)),
  (.splitT 0 (.leaf .Y147_56 0 430 51 1) (.leaf .Y147_56 0 430 51 1)),
  (.splitT 0 (.leaf .Y147_56 0 432 52 1) (.leaf .Y147_56 0 432 52 1)),
  (.splitT 0 (.leaf .Y147_56 0 434 53 1) (.leaf .Y147_56 0 433 54 1)),
  (.splitT 0 (.leaf .Y147_56 0 434 55 1) (.leaf .Y147_56 0 433 56 1)),
  (.splitT 0 (.leaf .Y147_56 0 435 54 1) (.leaf .Y147_56 0 433 56 1)),
  (.splitT 0 (.leaf .Y147_56 0 434 6 10) (.leaf .Y147_56 0 433 56 1)),
  (.splitT 0 (.splitB 222 (.leaf .Y145_59 82 428 37 1) (.leaf .Y147_56 0 433 2 28)) (.leaf .Y147_56 0 433 56 1)),
  (.splitT 0 (.splitB 221 (.leaf .Y145_59 82 428 37 1) (.leaf .Y147_56 0 433 3 19)) (.leaf .Y147_56 0 433 56 1)),
  (.splitT 0 (.splitB 220 (.leaf .Y145_59 82 428 37 1) (.leaf .Y147_56 0 433 3 19)) (.leaf .Y147_56 0 433 19 3)),
  (.splitT 0 (.splitB 218 (.leaf .Y145_59 82 428 37 1) (.leaf .Y147_56 0 433 1 56)) (.leaf .Y147_56 0 433 10 6)),
  (.splitT 0 (.splitB 217 (.leaf .Y145_59 82 428 37 1) (.leaf .Y147_56 0 433 2 28)) (.splitB 200 (.leaf .Y145_59 82 428 37 1) (.leaf .Y147_56 0 433 2 28))),
  (.splitT 0 (.splitB 216 (.leaf .Y145_59 82 428 37 1) (.leaf .Y147_56 0 432 3 19)) (.splitB 198 (.leaf .Y145_59 82 428 37 1) (.leaf .Y147_56 0 433 2 28))),
  (.splitT 0 (.splitB 214 (.leaf .Y145_59 82 428 37 1) (.leaf .Y147_56 0 431 2 29)) (.splitB 196 (.leaf .Y145_59 82 428 37 1) (.leaf .Y147_56 0 432 3 19))),
  (.splitT 0 (.splitB 213 (.leaf .Y145_59 82 428 37 1) (.leaf .Y147_56 0 432 3 19)) (.splitB 193 (.leaf .Y145_59 82 428 37 1) (.leaf .Y147_56 0 433 1 56))),
  (.splitT 0 (.splitB 211 (.leaf .Y145_59 82 428 37 1) (.leaf .Y147_56 0 431 2 29)) (.splitB 191 (.leaf .Y145_59 82 428 37 1) (.leaf .Y147_56 0 431 3 20))),
  (.splitT 0 (.splitB 209 (.leaf .Y145_59 82 428 37 1) (.leaf .Y147_56 0 429 2 30)) (.splitB 187 (.leaf .Y145_59 82 428 37 1) (.leaf .Y147_56 0 431 1 58))),
  (.splitT 0 (.splitB 207 (.leaf .Y145_59 82 429 36 1) (.leaf .Y147_56 0 430 1 59)) (.splitB 184 (.leaf .Y145_59 82 428 37 1) (.leaf .Y147_56 0 432 2 29)))]
private theorem readyslice350_0:Ready 350 352 0 34:=by
  apply ready_batch slice350_0 rfl
  decide +kernel
private def slice350_34:List Tree:=[
  (.splitT 0 (.splitB 205 (.leaf .Y145_59 82 431 34 1) (.leaf .Y147_56 0 429 1 60)) (.splitB 180 (.leaf .Y145_59 82 428 37 1) (.leaf .Y147_56 0 431 1 58))),
  (.splitT 0 (.splitB 203 (.leaf .Y145_59 82 433 32 1) (.leaf .Y147_56 0 429 1 60)) (.splitB 177 (.leaf .Y145_59 82 428 37 1) (.leaf .Y147_56 0 431 1 58))),
  (.splitT 0 (.splitB 201 (.leaf .Y144_60 82 427 30 1) (.leaf .Y147_56 0 429 1 60)) (.splitB 175 (.leaf .Y145_59 82 428 37 1) (.leaf .Y147_56 0 430 2 30))),
  (.splitT 0 (.splitB 199 (.leaf .Y144_60 82 427 30 1) (.leaf .Y147_56 0 429 1 60)) (.splitB 172 (.leaf .Y145_59 82 428 37 1) (.leaf .Y147_56 0 429 1 60))),
  (.splitT 0 (.splitB 197 (.leaf .Y144_60 82 427 30 1) (.leaf .Y147_56 0 427 2 31)) (.splitB 170 (.leaf .Y145_59 82 427 38 1) (.leaf .Y147_56 0 429 1 60))),
  (.splitT 0 (.splitB 194 (.leaf .Y144_60 82 427 30 1) (.leaf .Y147_56 0 428 1 61)) (.splitB 168 (.leaf .Y145_59 82 427 38 1) (.leaf .Y147_56 0 429 1 60))),
  (.splitT 0 (.splitB 191 (.leaf .Y144_60 82 427 30 1) (.leaf .Y147_56 0 426 1 63)) (.splitB 166 (.leaf .Y145_59 82 427 38 1) (.leaf .Y147_56 0 429 1 60)))]
private theorem readyslice350_34:Ready 350 352 34 41:=by
  apply ready_batch slice350_34 rfl
  decide +kernel
private def slice350_41:List Tree:=[
  (.splitT 0 (.splitB 189 (.leaf .Y144_60 82 427 30 1) (.leaf .Y147_56 0 427 2 31)) (.splitB 164 (.leaf .Y145_59 82 427 38 1) (.leaf .Y147_56 0 429 1 60))),
  (.splitT 0 (.splitB 186 (.leaf .Y144_60 82 427 30 1) (.leaf .Y147_56 0 426 2 32)) (.splitB 162 (.leaf .Y143_59 82 429 36 1) (.leaf .Y147_56 0 429 1 60))),
  (.splitT 0 (.splitB 183 (.leaf .Y144_60 82 427 30 1) (.leaf .Y147_56 0 427 1 62)) (.splitB 160 (.leaf .Y143_59 82 430 35 1) (.leaf .Y147_56 0 429 2 30))),
  (.splitT 0 (.splitB 181 (.leaf .Y144_60 82 427 30 1) (.leaf .Y147_56 0 425 2 32)) (.splitB 157 (.leaf .Y143_59 82 431 34 1) (.leaf .Y147_56 0 429 1 60))),
  (.splitT 0 (.splitB 178 (.leaf .Y144_60 82 427 30 1) (.leaf .Y147_56 0 425 1 64)) (.splitB 155 (.splitT 8 (.leaf .Y145_59 82 427 38 1) (.splitB 132 (.leaf .Y145_59 82 427 38 1) (.leaf .Y147_58 82 427 45 1))) (.leaf .Y147_56 0 427 2 31))),
  (.splitT 0 (.splitB 176 (.leaf .Y144_60 82 427 30 1) (.leaf .Y147_56 0 426 1 63)) (.splitB 152 (.splitT 8 (.leaf .Y143_59 82 432 33 1) (.splitB 128 (.leaf .Y145_59 82 427 38 1) (.leaf .Y147_58 82 427 45 1))) (.leaf .Y147_56 0 428 1 61))),
  (.splitT 0 (.splitB 174 (.leaf .Y144_60 82 427 30 1) (.leaf .Y147_56 0 425 2 32)) (.splitB 149 (.splitT 8 (.leaf .Y141_59 82 431 17 2) (.splitB 124 (.leaf .Y145_59 82 427 38 1) (.leaf .Y147_58 82 428 44 1))) (.leaf .Y147_56 0 427 1 62)))]
private theorem readyslice350_41:Ready 350 352 41 48:=by
  apply ready_batch slice350_41 rfl
  decide +kernel
private def slice350_48:List Tree:=[
  (.splitT 0 (.splitB 171 (.leaf .Y144_60 82 427 30 1) (.leaf .Y147_56 0 425 1 64)) (.splitB 147 (.splitT 8 (.leaf .Y146_58 82 429 8 6) (.splitB 121 (.leaf .Y143_59 82 432 33 1) (.leaf .Y142_58 82 427 12 4))) (.leaf .Y147_56 0 425 2 32))),
  (.splitT 0 (.splitB 169 (.leaf .Y144_60 82 427 30 1) (.leaf .Y147_56 0 425 2 32)) (.splitB 144 (.splitT 8 (.leaf .Y139_59 82 431 1 34) (.splitB 117 (.leaf .Y145_59 82 427 38 1) (.leaf .Y138_59 82 427 19 2))) (.leaf .Y147_56 0 427 1 62))),
  (.splitT 0 (.splitB 166 (.leaf .Y144_60 82 425 32 1) (.leaf .Y147_56 0 425 1 64)) (.splitB 113 (.splitT 8 (.leaf .Y145_59 82 427 38 1) (.leaf .Y145_59 82 427 38 1)) (.splitB 141 (.splitT 8 (.leaf .Y147_58 82 428 44 1) (.leaf .Y138_59 82 427 19 2)) (.leaf .Y147_56 0 425 2 32)))),
  (.splitT 0 (.splitB 163 (.leaf .Y144_60 82 425 32 1) (.leaf .Y147_56 0 424 1 65)) (.splitB 109 (.splitT 9 (.leaf .Y145_59 82 427 38 1) (.leaf .Y143_59 82 430 35 1)) (.splitB 138 (.splitT 9 (.leaf .Y147_58 82 428 44 1) (.splitB 124 (.leaf .Y136_60 82 428 42 1) (.leaf .Y136_59 82 428 21 2))) (.leaf .Y136_58 0 425 1 47)))),
  (.splitT 0 (.splitB 161 (.leaf .Y144_60 82 425 32 1) (.leaf .Y147_56 0 423 2 33)) (.splitB 104 (.splitT 9 (.leaf .Y145_59 82 427 38 1) (.leaf .Y145_59 82 427 38 1)) (.splitB 133 (.splitT 9 (.leaf .Y147_58 82 428 44 1) (.splitB 119 (.leaf .Y147_58 82 428 44 1) (.leaf .Y138_59 82 429 36 1))) (.leaf .Y136_58 0 425 1 47)))),
  (.splitT 0 (.splitB 158 (.leaf .Y144_60 82 425 32 1) (.leaf .Y147_56 0 423 2 33)) (.splitB 99 (.splitT 9 (.leaf .Y145_59 82 427 38 1) (.leaf .Y145_59 82 427 38 1)) (.splitB 128 (.splitT 9 (.leaf .Y147_58 82 429 43 1) (.leaf .Y136_59 82 429 11 4)) (.leaf .Y136_58 0 426 1 46)))),
  (.splitT 0 (.splitB 155 (.leaf .Y144_60 82 425 32 1) (.leaf .Y147_56 0 423 2 33)) (.splitB 94 (.splitT 9 (.leaf .Y145_59 82 427 38 1) (.leaf .Y143_59 82 429 36 1)) (.splitB 123 (.splitT 9 (.leaf .Y147_58 82 429 43 1) (.splitB 109 (.leaf .Y147_58 82 429 43 1) (.leaf .Y136_59 82 425 23 2))) (.leaf .Y136_58 0 426 1 46))))]
private theorem readyslice350_48:Ready 350 352 48 55:=by
  apply ready_batch slice350_48 rfl
  decide +kernel
private def slice350_55:List Tree:=[
  (.splitT 0 (.splitB 151 (.leaf .Y144_60 82 425 32 1) (.leaf .Y136_58 0 424 1 48)) (.splitB 88 (.splitT 9 (.leaf .Y145_59 82 427 38 1) (.leaf .Y145_59 82 427 38 1)) (.splitB 117 (.splitT 9 (.leaf .Y147_58 82 430 42 1) (.leaf .Y135_59 82 428 5 9)) (.leaf .Y136_58 0 425 1 47)))),
  (.splitT 0 (.splitB 146 (.leaf .Y144_60 82 425 32 1) (.leaf .Y136_58 0 423 1 49)) (.splitB 83 (.splitT 9 (.leaf .Y145_59 82 427 38 1) (.leaf .Y145_59 82 427 38 1)) (.splitB 112 (.splitT 9 (.leaf .Y147_58 82 430 42 1) (.leaf .Y143_58 82 425 16 3)) (.leaf .Y136_58 0 427 1 45)))),
  (.splitT 0 (.splitB 141 (.leaf .Y144_60 82 425 32 1) (.leaf .Y136_58 0 423 1 49)) (.splitB 106 (.splitT 10 (.leaf .Y131_60 82 431 4 15) (.splitB 78 (.leaf .Y145_59 82 427 38 1) (.leaf .Y129_60 82 429 2 33))) (.leaf .Y136_58 0 426 1 46))),
  (.splitT 0 (.splitB 136 (.leaf .Y144_60 82 425 32 1) (.leaf .Y136_58 0 423 1 49)) (.splitB 98 (.splitT 10 (.leaf .Y133_60 82 433 24 2) (.splitB 71 (.leaf .Y145_59 82 427 38 1) (.leaf .Y139_59 82 430 35 1))) (.leaf .Y131_59 0 425 1 63))),
  (.splitT 0 (.splitB 131 (.leaf .Y144_60 82 425 32 1) (.leaf .Y136_58 0 423 1 49)) (.splitB 90 (.leaf .Y131_60 82 433 11 5) (.leaf .Y131_59 0 426 1 62))),
  (.splitT 0 (.splitB 126 (.leaf .Y144_60 82 425 32 1) (.leaf .Y136_58 0 423 1 49)) (.splitB 82 (.leaf .Y138_59 82 429 12 3) (.leaf .Y131_59 0 426 1 62)))]
private theorem readyslice350_55:Ready 350 352 55 61:=by
  apply ready_batch slice350_55 rfl
  decide +kernel
private def slice350_61:List Tree:=[
  (.splitT 0 (.splitB 119 (.leaf .Y144_60 82 425 32 1) (.leaf .Y131_59 0 422 1 66)) (.splitB 71 (.leaf .Y145_59 82 427 38 1) (.leaf .Y126_60 0 427 1 80))),
  (.splitT 0 (.splitB 113 (.leaf .Y144_60 82 425 32 1) (.leaf .Y131_59 0 424 1 64)) (.splitB 59 (.leaf .Y145_59 82 427 38 1) (.leaf .Y126_60 0 429 1 78))),
  (.splitT 0 (.splitB 106 (.leaf .Y144_60 82 425 32 1) (.leaf .Y131_59 0 424 1 64)) (.splitB 39 (.leaf .Y145_59 82 427 38 1) (.leaf .Y121_61 0 429 1 99))),
  (.splitT 0 (.splitB 97 (.leaf .Y144_60 82 425 32 1) (.leaf .Y126_60 0 423 1 84)) (.leaf .Y121_61 0 432 3 32)),
  (.splitT 0 (.splitB 88 (.leaf .Y144_60 82 423 34 1) (.leaf .Y126_60 0 424 1 83)) (.leaf .Y121_61 0 430 11 9)),
  (.splitT 0 (.splitB 78 (.leaf .Y144_60 82 423 34 1) (.leaf .Y121_61 0 425 1 103)) (.leaf .Y121_61 0 429 17 6))]
private theorem readyslice350_61:Ready 350 352 61 67:=by
  apply ready_batch slice350_61 rfl
  decide +kernel
private def slice350_67:List Tree:=[
  (.splitT 0 (.splitB 64 (.leaf .Y144_60 82 423 34 1) (.leaf .Y121_61 0 424 1 104)) (.leaf .Y121_61 0 431 25 4)),
  (.splitT 0 (.splitB 51 (.leaf .Y144_60 82 422 35 1) (.leaf .Y121_61 0 426 1 102)) (.leaf .Y121_61 0 432 32 3)),
  (.splitT 0 (.splitB 36 (.leaf .Y144_60 82 421 36 1) (.leaf .Y121_61 0 426 1 102)) (.leaf .Y121_61 0 428 34 3)),
  (.splitT 0 (.leaf .Y121_61 0 426 2 51) (.leaf .Y121_61 0 434 47 2)),
  (.splitT 0 (.leaf .Y121_61 0 426 9 12) (.leaf .Y121_61 0 430 49 2)),
  (.splitT 0 (.leaf .Y121_61 0 425 15 7) (.leaf .Y121_61 0 428 50 2)),
  (.splitT 0 (.leaf .Y121_61 0 425 21 5) (.leaf .Y121_61 0 425 52 2)),
  (.splitT 0 (.leaf .Y121_61 0 424 26 4) (.leaf .Y121_61 0 424 52 2)),
  (.splitT 0 (.leaf .Y121_61 0 427 34 3) (.leaf .Y121_61 0 424 52 2)),
  (.splitT 0 (.leaf .Y121_61 0 423 35 3) (.leaf .Y121_61 0 436 92 1)),
  (.splitT 0 (.leaf .Y121_61 0 423 35 3) (.leaf .Y121_61 0 433 95 1)),
  (.splitT 0 (.leaf .Y121_61 0 427 51 2) (.leaf .Y121_61 0 431 97 1)),
  (.splitT 0 (.leaf .Y121_61 0 424 52 2) (.leaf .Y121_61 0 430 98 1)),
  (.splitT 0 (.leaf .Y121_61 0 421 53 2) (.leaf .Y121_61 0 428 99 1)),
  (.splitT 0 (.leaf .Y121_61 0 421 52 2) (.leaf .Y121_61 0 426 98 1)),
  (.splitT 0 (.leaf .Y121_61 0 421 51 2) (.leaf .Y121_61 0 424 98 1)),
  (.splitT 0 (.leaf .Y136_58 0 429 43 1) (.leaf .Y139_57 0 431 50 1)),
  (.splitT 0 (.leaf .Y121_61 0 430 88 1) (.leaf .Y139_57 0 426 55 1)),
  (.splitT 0 (.leaf .Y121_61 0 427 89 1) (.leaf .Y139_57 0 423 58 1)),
  (.splitT 0 (.leaf .Y121_61 0 424 90 1) (.leaf .Y139_57 0 421 60 1)),
  (.splitT 0 (.leaf .Y121_61 0 422 91 1) (.leaf .Y147_56 0 428 61 1)),
  (.splitT 0 (.leaf .Y121_61 0 420 91 1) (.leaf .Y147_56 0 424 65 1)),
  (.splitT 0 (.leaf .Y139_57 0 425 56 1) (.leaf .Y147_56 0 422 67 1)),
  (.splitT 0 (.leaf .Y139_57 0 422 59 1) (.leaf .Y147_56 0 420 69 1)),
  (.splitT 0 (.leaf .Y139_57 0 420 61 1) (.leaf .Y147_56 0 419 70 1)),
  (.splitT 0 (.leaf .Y147_56 0 425 64 1) (.leaf .Y147_56 0 417 72 1)),
  (.splitT 0 (.leaf .Y147_56 0 422 67 1) (.leaf .Y147_56 0 417 72 1)),
  (.splitT 0 (.leaf .Y147_56 0 420 69 1) (.leaf .Y147_56 0 417 72 1)),
  (.splitT 0 (.leaf .Y147_56 0 419 70 1) (.leaf .Y147_56 0 416 73 1)),
  (.splitT 0 (.leaf .Y147_56 0 417 72 1) (.leaf .Y147_56 0 416 73 1)),
  (.splitT 0 (.leaf .Y147_56 0 416 73 1) (.leaf .Y147_56 0 415 74 1)),
  (.splitT 0 (.leaf .Y147_56 0 416 73 1) (.leaf .Y147_56 0 415 74 1)),
  (.splitT 0 (.leaf .Y147_56 0 416 73 1) (.leaf .Y147_56 0 415 74 1)),
  (.splitT 0 (.leaf .Y147_56 0 415 74 1) (.leaf .Y147_56 0 415 74 1)),
  (.splitT 0 (.leaf .Y147_56 0 415 74 1) (.leaf .Y147_56 0 415 74 1)),
  (.splitT 0 (.leaf .Y147_56 0 415 74 1) (.leaf .Y147_56 0 414 75 1)),
  (.splitT 0 (.leaf .Y147_56 0 415 73 1) (.leaf .Y147_56 0 414 74 1)),
  (.splitT 0 (.leaf .Y147_56 0 414 72 1) (.leaf .Y147_56 0 414 72 1)),
  (.splitT 0 (.leaf .Y147_56 0 414 71 1) (.leaf .Y147_56 0 413 72 1)),
  (.splitT 0 (.leaf .Y147_56 0 414 70 1) (.leaf .Y147_56 0 413 71 1)),
  (.splitT 0 (.leaf .Y147_56 0 413 70 1) (.leaf .Y147_56 0 413 70 1)),
  (.splitT 0 (.leaf .Y147_56 0 413 68 1) (.leaf .Y147_56 0 413 68 1)),
  (.splitT 0 (.leaf .Y147_56 0 413 67 1) (.leaf .Y147_56 0 412 68 1)),
  (.splitT 0 (.leaf .Y147_56 0 413 66 1) (.leaf .Y147_56 0 412 67 1)),
  (.splitT 0 (.leaf .Y147_56 0 413 65 1) (.leaf .Y147_56 0 412 66 1)),
  (.splitT 0 (.leaf .Y147_56 0 412 65 1) (.leaf .Y147_56 0 412 65 1)),
  (.splitT 0 (.leaf .Y147_56 0 412 64 1) (.leaf .Y147_56 0 411 65 1)),
  (.splitT 0 (.leaf .Y147_56 0 412 63 1) (.leaf .Y147_56 0 411 64 1)),
  (.splitT 0 (.leaf .Y147_56 0 411 63 1) (.leaf .Y147_56 0 411 63 1)),
  (.splitT 0 (.leaf .Y147_56 0 411 62 1) (.leaf .Y147_56 0 411 62 1)),
  (.splitT 0 (.leaf .Y147_56 0 411 60 1) (.leaf .Y147_56 0 411 60 1)),
  (.splitT 0 (.leaf .Y147_56 0 411 59 1) (.leaf .Y147_56 0 410 60 1)),
  (.splitT 0 (.leaf .Y147_56 0 411 58 1) (.leaf .Y147_56 0 410 59 1)),
  (.splitT 0 (.leaf .Y147_56 0 411 58 1) (.leaf .Y147_56 0 410 59 1)),
  (.splitT 0 (.leaf .Y147_56 0 410 58 1) (.leaf .Y147_56 0 410 58 1)),
  (.splitT 0 (.leaf .Y147_56 0 410 57 1) (.leaf .Y147_56 0 409 58 1)),
  (.splitT 0 (.leaf .Y147_56 0 410 56 1) (.leaf .Y147_56 0 409 57 1)),
  (.splitT 0 (.leaf .Y147_56 0 409 56 1) (.leaf .Y147_56 0 409 56 1)),
  (.splitT 0 (.leaf .Y147_56 0 409 55 1) (.leaf .Y147_56 0 409 55 1)),
  (.splitT 0 (.leaf .Y147_56 0 409 54 1) (.leaf .Y147_56 0 409 54 1)),
  (.splitT 0 (.leaf .Y147_56 0 409 53 1) (.leaf .Y147_56 0 408 54 1)),
  (.splitT 0 (.leaf .Y147_56 0 409 52 1) (.leaf .Y147_56 0 408 53 1)),
  (.splitT 0 (.leaf .Y147_56 0 409 51 1) (.leaf .Y147_56 0 408 52 1)),
  (.splitT 0 (.leaf .Y147_56 0 408 52 1) (.leaf .Y147_56 0 408 52 1)),
  (.splitT 0 (.leaf .Y147_56 0 408 51 1) (.leaf .Y147_56 0 407 52 1)),
  (.splitT 0 (.leaf .Y147_56 0 408 50 1) (.leaf .Y147_56 0 407 51 1)),
  (.splitT 0 (.leaf .Y147_56 0 408 49 1) (.leaf .Y147_56 0 407 50 1)),
  (.splitT 0 (.leaf .Y147_56 0 407 49 1) (.leaf .Y147_56 0 407 49 1)),
  (.splitT 0 (.leaf .Y147_56 0 407 49 1) (.leaf .Y147_56 0 407 49 1)),
  (.splitT 0 (.leaf .Y147_56 0 407 48 1) (.leaf .Y147_56 0 407 48 1)),
  (.splitT 0 (.leaf .Y147_56 0 407 47 1) (.leaf .Y147_56 0 406 48 1)),
  (.splitT 0 (.leaf .Y147_56 0 407 46 1) (.leaf .Y147_56 0 406 47 1)),
  (.splitT 0 (.leaf .Y147_56 0 407 46 1) (.leaf .Y147_56 0 406 47 1))]
private theorem readyslice350_67:Ready 350 352 67 140:=by
  apply ready_batch slice350_67 rfl
  decide +kernel
private def slice350_140:List Tree:=[
  (.splitT 0 (.leaf .Y147_56 0 406 46 1) (.leaf .Y147_56 0 406 46 1)),
  (.splitT 0 (.leaf .Y147_56 0 406 45 1) (.leaf .Y147_56 0 405 46 1)),
  (.splitT 0 (.leaf .Y147_56 0 406 45 1) (.leaf .Y147_56 0 405 46 1))]
private theorem readyslice350_140:Ready 350 352 140 143:=by
  apply ready_batch slice350_140 rfl
  decide +kernel

theorem ready350:Ready 350 352 0 143:=
  (ready_append readyslice350_0 (ready_append readyslice350_34 (ready_append readyslice350_41 (ready_append readyslice350_48 (ready_append readyslice350_55 (ready_append readyslice350_61 (ready_append readyslice350_67 readyslice350_140)))))))

end Koala6979.Pass86
