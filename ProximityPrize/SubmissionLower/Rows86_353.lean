import ProximityPrize.SubmissionLower.Arithmetic86

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace Koala6979.Pass86
private def slice353_0:List Tree:=[
  (.leaf .Y147_56 0 435 17 1),
  (.leaf .Y147_56 0 436 17 1),
  (.leaf .Y147_56 0 437 17 1),
  (.splitT 0 (.leaf .Y147_56 0 439 17 1) (.leaf .Y147_56 0 439 17 1)),
  (.splitT 0 (.leaf .Y147_56 0 440 18 1) (.leaf .Y147_56 0 413 45 1)),
  (.splitT 0 (.leaf .Y147_56 0 415 44 1) (.leaf .Y147_56 0 415 44 1)),
  (.splitT 0 (.leaf .Y147_56 0 416 45 1) (.leaf .Y147_56 0 416 45 1)),
  (.splitT 0 (.leaf .Y147_56 0 417 46 1) (.leaf .Y147_56 0 417 46 1)),
  (.splitT 0 (.leaf .Y147_56 0 418 47 1) (.leaf .Y147_56 0 418 47 1)),
  (.splitT 0 (.leaf .Y147_56 0 420 46 1) (.leaf .Y147_56 0 420 46 1)),
  (.splitT 0 (.leaf .Y147_56 0 421 47 1) (.leaf .Y147_56 0 421 47 1)),
  (.splitT 0 (.leaf .Y147_56 0 422 48 1) (.leaf .Y147_56 0 422 48 1)),
  (.splitT 0 (.leaf .Y147_56 0 424 48 1) (.leaf .Y147_56 0 424 48 1)),
  (.splitT 0 (.leaf .Y147_56 0 426 49 1) (.leaf .Y147_56 0 426 49 1)),
  (.splitT 0 (.leaf .Y147_56 0 427 50 1) (.leaf .Y147_56 0 427 50 1)),
  (.splitT 0 (.leaf .Y147_56 0 429 50 1) (.leaf .Y147_56 0 429 50 1)),
  (.splitT 0 (.leaf .Y147_56 0 431 51 1) (.leaf .Y147_56 0 431 51 1)),
  (.splitT 0 (.leaf .Y147_56 0 433 51 1) (.leaf .Y147_56 0 433 51 1)),
  (.splitT 0 (.leaf .Y147_56 0 434 53 1) (.leaf .Y147_56 0 433 54 1)),
  (.splitT 0 (.leaf .Y147_56 0 435 54 1) (.leaf .Y147_56 0 433 56 1)),
  (.splitT 0 (.leaf .Y148_56 0 432 15 4) (.leaf .Y147_56 0 433 56 1)),
  (.splitT 0 (.splitB 230 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 432 3 19)) (.leaf .Y147_56 0 433 56 1)),
  (.splitT 0 (.splitB 229 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 431 4 15)) (.leaf .Y147_56 0 434 55 1)),
  (.splitT 0 (.splitB 227 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 432 1 57)) (.leaf .Y148_56 0 431 20 3)),
  (.splitT 0 (.splitB 226 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 431 2 29)) (.leaf .Y148_56 0 431 10 6)),
  (.splitT 0 (.splitB 225 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 431 3 20)) (.leaf .Y148_56 0 431 3 20)),
  (.splitT 0 (.splitB 224 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 431 4 15)) (.splitB 207 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 431 2 29))),
  (.splitT 0 (.splitB 222 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 431 2 29)) (.splitB 205 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 430 2 30))),
  (.splitT 0 (.splitB 221 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 431 3 20)) (.splitB 203 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 430 2 30))),
  (.splitT 0 (.splitB 219 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 431 1 58)) (.splitB 201 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 430 2 30))),
  (.splitT 0 (.splitB 218 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 431 2 29)) (.splitB 199 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 430 2 30))),
  (.splitT 0 (.splitB 216 (.leaf .Y145_59 79 432 33 1) (.leaf .Y148_56 0 431 1 58)) (.splitB 196 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 430 1 59)))]
private theorem readyslice353_0:Ready 353 355 0 32:=by
  apply ready_batch slice353_0 rfl
  decide +kernel
private def slice353_32:List Tree:=[
  (.splitT 0 (.splitB 215 (.leaf .Y145_59 79 433 32 1) (.leaf .Y148_56 0 431 2 29)) (.splitB 194 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 430 2 30))),
  (.splitT 0 (.splitB 213 (.leaf .Y145_59 79 436 29 1) (.leaf .Y148_56 0 431 1 58)) (.splitB 190 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 430 1 59))),
  (.splitT 0 (.splitB 212 (.leaf .Y144_60 79 429 28 1) (.leaf .Y148_56 0 430 3 20)) (.splitB 187 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 430 2 30))),
  (.splitT 0 (.splitB 210 (.leaf .Y144_60 79 429 28 1) (.leaf .Y148_56 0 431 2 29)) (.splitB 184 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 430 2 30))),
  (.splitT 0 (.splitB 208 (.leaf .Y144_60 79 429 28 1) (.leaf .Y148_56 0 429 2 30)) (.splitB 181 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 430 2 30))),
  (.splitT 0 (.splitB 206 (.leaf .Y144_60 79 429 28 1) (.leaf .Y148_56 0 429 2 30)) (.splitB 178 (.leaf .Y145_59 79 430 35 1) (.leaf .Y148_56 0 430 1 59))),
  (.splitT 0 (.splitB 204 (.leaf .Y144_60 79 429 28 1) (.leaf .Y148_56 0 429 2 30)) (.splitB 176 (.leaf .Y145_59 79 431 34 1) (.leaf .Y148_56 0 430 1 59))),
  (.splitT 0 (.splitB 202 (.leaf .Y144_60 79 429 28 1) (.leaf .Y148_56 0 429 2 30)) (.splitB 175 (.leaf .Y145_59 79 431 34 1) (.leaf .Y148_56 0 430 2 30))),
  (.splitT 0 (.splitB 199 (.leaf .Y144_60 79 429 28 1) (.leaf .Y148_56 0 428 1 61)) (.splitB 173 (.leaf .Y145_59 79 431 34 1) (.leaf .Y148_56 0 429 2 30)))]
private theorem readyslice353_32:Ready 353 355 32 41:=by
  apply ready_batch slice353_32 rfl
  decide +kernel
private def slice353_41:List Tree:=[
  (.splitT 0 (.splitB 197 (.leaf .Y144_60 79 429 28 1) (.leaf .Y148_56 0 428 2 31)) (.splitB 171 (.leaf .Y145_59 79 431 34 1) (.leaf .Y148_56 0 429 2 30))),
  (.splitT 0 (.splitB 194 (.leaf .Y144_60 79 429 28 1) (.leaf .Y148_56 0 429 1 60)) (.splitB 169 (.leaf .Y147_58 79 431 14 3) (.leaf .Y148_56 0 429 2 30))),
  (.splitT 0 (.splitB 191 (.leaf .Y144_60 79 429 28 1) (.leaf .Y148_56 0 427 1 62)) (.splitB 167 (.leaf .Y147_58 79 433 13 3) (.leaf .Y143_57 0 428 2 27))),
  (.splitT 0 (.splitB 189 (.leaf .Y144_60 79 429 28 1) (.leaf .Y148_56 0 429 1 60)) (.splitB 164 (.leaf .Y147_58 79 432 8 5) (.leaf .Y143_57 0 430 1 51))),
  (.splitT 0 (.splitB 186 (.leaf .Y144_60 79 429 28 1) (.leaf .Y148_56 0 426 1 63)) (.splitB 161 (.splitT 8 (.leaf .Y139_60 79 431 29 1) (.splitB 135 (.leaf .Y145_59 79 431 34 1) (.leaf .Y147_58 79 430 42 1))) (.leaf .Y143_57 0 429 1 52))),
  (.splitT 0 (.splitB 184 (.leaf .Y144_60 79 429 28 1) (.leaf .Y148_56 0 427 1 62)) (.splitB 158 (.splitT 8 (.leaf .Y143_59 79 431 17 2) (.splitB 131 (.leaf .Y145_59 79 431 34 1) (.leaf .Y147_58 79 431 41 1))) (.leaf .Y143_57 0 429 1 52))),
  (.splitT 0 (.splitB 182 (.leaf .Y144_60 79 429 28 1) (.leaf .Y143_57 0 427 1 54)) (.splitB 155 (.splitT 8 (.leaf .Y141_59 79 433 4 8) (.splitB 127 (.leaf .Y145_59 79 431 34 1) (.leaf .Y147_58 79 432 40 1))) (.leaf .Y143_57 0 427 2 27)))]
private theorem readyslice353_41:Ready 353 355 41 48:=by
  apply ready_batch slice353_41 rfl
  decide +kernel
private def slice353_48:List Tree:=[
  (.splitT 0 (.splitB 179 (.leaf .Y144_60 79 429 28 1) (.leaf .Y143_57 0 426 1 55)) (.splitB 123 (.splitT 8 (.leaf .Y145_59 79 431 34 1) (.leaf .Y145_59 79 431 34 1)) (.splitB 152 (.splitT 8 (.leaf .Y145_59 79 427 38 1) (.splitB 138 (.leaf .Y147_58 79 432 40 1) (.leaf .Y145_58 79 432 40 1))) (.leaf .Y143_57 0 427 2 27)))),
  (.splitT 0 (.splitB 176 (.leaf .Y144_60 79 429 28 1) (.leaf .Y143_57 0 425 1 56)) (.splitB 119 (.splitT 8 (.leaf .Y145_59 79 431 34 1) (.leaf .Y145_59 79 431 34 1)) (.splitB 148 (.splitT 8 (.leaf .Y145_59 79 427 38 1) (.leaf .Y138_59 79 429 9 4)) (.leaf .Y143_57 0 428 1 53)))),
  (.splitT 0 (.splitB 173 (.leaf .Y144_60 79 429 28 1) (.leaf .Y143_57 0 425 1 56)) (.splitB 115 (.splitT 8 (.leaf .Y145_59 79 431 34 1) (.leaf .Y145_59 79 431 34 1)) (.splitB 145 (.splitT 8 (.leaf .Y147_58 79 433 39 1) (.leaf .Y139_59 79 429 18 2)) (.leaf .Y138_58 0 428 1 44)))),
  (.splitT 0 (.splitB 170 (.leaf .Y144_60 79 429 28 1) (.leaf .Y143_57 0 425 1 56)) (.splitB 110 (.splitT 9 (.leaf .Y145_59 79 431 34 1) (.leaf .Y143_59 79 439 26 1)) (.splitB 140 (.splitT 9 (.leaf .Y143_59 79 427 38 1) (.splitB 125 (.leaf .Y148_58 79 430 42 1) (.leaf .Y143_58 79 428 22 2))) (.leaf .Y138_58 0 427 1 45)))),
  (.splitT 0 (.splitB 167 (.leaf .Y144_60 79 429 28 1) (.leaf .Y143_57 0 425 1 56)) (.splitB 105 (.splitT 9 (.leaf .Y145_59 79 429 36 1) (.leaf .Y145_59 79 429 36 1)) (.splitB 136 (.splitT 9 (.leaf .Y143_59 79 427 38 1) (.splitB 121 (.leaf .Y143_59 79 427 38 1) (.leaf .Y139_59 79 432 33 1))) (.leaf .Y138_58 0 428 1 44)))),
  (.splitT 0 (.splitB 164 (.leaf .Y144_60 79 429 28 1) (.leaf .Y143_57 0 426 1 55)) (.splitB 100 (.splitT 9 (.leaf .Y145_59 79 429 36 1) (.leaf .Y145_59 79 429 36 1)) (.splitB 131 (.splitT 9 (.leaf .Y143_59 79 427 38 1) (.leaf .Y143_58 79 430 6 7)) (.leaf .Y138_58 0 427 1 45)))),
  (.splitT 0 (.splitB 161 (.leaf .Y144_60 79 427 30 1) (.leaf .Y138_58 0 423 2 25)) (.splitB 95 (.splitT 9 (.leaf .Y145_59 79 429 36 1) (.leaf .Y145_59 79 429 36 1)) (.splitB 126 (.splitT 9 (.leaf .Y143_59 79 427 38 1) (.splitB 111 (.leaf .Y136_60 79 431 39 1) (.leaf .Y142_58 79 428 15 3))) (.leaf .Y138_58 0 427 1 45))))]
private theorem readyslice353_48:Ready 353 355 48 55:=by
  apply ready_batch slice353_48 rfl
  decide +kernel
private def slice353_55:List Tree:=[
  (.splitT 0 (.splitB 156 (.leaf .Y144_60 79 427 30 1) (.leaf .Y138_58 0 424 1 48)) (.splitB 90 (.splitT 9 (.leaf .Y145_59 79 429 36 1) (.leaf .Y145_59 79 429 36 1)) (.splitB 121 (.splitT 9 (.leaf .Y143_59 79 427 38 1) (.splitB 106 (.leaf .Y145_59 79 427 38 1) (.leaf .Y139_59 79 431 34 1))) (.leaf .Y138_58 0 427 1 45)))),
  (.splitT 0 (.splitB 152 (.leaf .Y144_60 79 427 30 1) (.leaf .Y138_58 0 425 1 47)) (.splitB 85 (.splitT 9 (.leaf .Y145_59 79 429 36 1) (.leaf .Y145_59 79 429 36 1)) (.splitB 116 (.splitT 9 (.leaf .Y143_59 79 427 38 1) (.leaf .Y143_58 79 430 6 7)) (.leaf .Y138_58 0 428 1 44)))),
  (.splitT 0 (.splitB 148 (.leaf .Y144_60 79 427 30 1) (.leaf .Y138_58 0 425 1 47)) (.splitB 80 (.splitT 10 (.leaf .Y145_59 79 429 36 1) (.leaf .Y145_59 79 429 36 1)) (.splitB 111 (.splitT 10 (.leaf .Y143_59 79 427 38 1) (.splitB 96 (.leaf .Y143_59 79 427 38 1) (.leaf .Y143_58 79 432 20 2))) (.leaf .Y138_58 0 428 1 44)))),
  (.splitT 0 (.splitB 143 (.leaf .Y144_60 79 427 30 1) (.leaf .Y138_58 0 424 1 48)) (.splitB 75 (.splitT 10 (.leaf .Y145_59 79 429 36 1) (.leaf .Y145_59 79 429 36 1)) (.splitB 105 (.splitT 10 (.leaf .Y145_59 79 426 39 1) (.leaf .Y143_58 79 430 6 7)) (.leaf .Y138_58 0 427 1 45)))),
  (.splitT 0 (.splitB 139 (.leaf .Y144_60 79 427 30 1) (.leaf .Y138_58 0 425 1 47)) (.splitB 100 (.splitT 10 (.leaf .Y139_59 79 431 7 5) (.splitB 70 (.leaf .Y145_59 79 429 36 1) (.leaf .Y138_59 79 428 19 2))) (.leaf .Y138_58 0 428 1 44))),
  (.splitT 0 (.splitB 134 (.leaf .Y144_60 79 427 30 1) (.leaf .Y138_58 0 425 1 47)) (.splitB 94 (.splitT 10 (.leaf .Y134_60 79 431 22 2) (.splitB 64 (.leaf .Y145_59 79 429 36 1) (.leaf .Y131_60 79 432 14 4))) (.leaf .Y138_58 0 427 1 45))),
  (.splitT 0 (.splitB 129 (.leaf .Y144_60 79 427 30 1) (.leaf .Y138_58 0 425 1 47)) (.splitB 88 (.splitT 10 (.leaf .Y143_59 79 430 27 1) (.splitB 59 (.leaf .Y145_59 79 429 36 1) (.leaf .Y136_60 79 427 43 1))) (.leaf .Y138_58 0 427 1 45)))]
private theorem readyslice353_55:Ready 353 355 55 62:=by
  apply ready_batch slice353_55 rfl
  decide +kernel
private def slice353_62:List Tree:=[
  (.splitT 0 (.splitB 124 (.leaf .Y144_60 79 427 30 1) (.leaf .Y138_58 0 424 1 48)) (.splitB 80 (.leaf .Y133_60 79 437 22 2) (.leaf .Y127_60 0 428 1 75))),
  (.splitT 0 (.splitB 119 (.leaf .Y144_60 79 427 30 1) (.leaf .Y138_58 0 425 1 47)) (.splitB 69 (.leaf .Y143_59 79 431 34 1) (.leaf .Y127_60 0 429 1 74))),
  (.splitT 0 (.splitB 114 (.leaf .Y144_60 79 427 30 1) (.leaf .Y138_58 0 425 1 47)) (.splitB 52 (.leaf .Y145_59 79 428 37 1) (.leaf .Y122_61 0 430 1 93))),
  (.splitT 0 (.splitB 108 (.leaf .Y144_60 79 425 32 1) (.leaf .Y127_60 0 425 1 78)) (.splitB 28 (.leaf .Y145_59 79 428 37 1) (.leaf .Y122_61 0 432 1 91))),
  (.splitT 0 (.splitB 99 (.leaf .Y144_60 79 425 32 1) (.leaf .Y127_60 0 425 1 78)) (.leaf .Y122_61 0 433 6 15)),
  (.splitT 0 (.splitB 90 (.leaf .Y144_60 79 425 32 1) (.leaf .Y127_60 0 425 1 78)) (.leaf .Y122_61 0 432 13 7))]
private theorem readyslice353_62:Ready 353 355 62 68:=by
  apply ready_batch slice353_62 rfl
  decide +kernel
private def slice353_68:List Tree:=[
  (.splitT 0 (.splitB 78 (.leaf .Y144_60 79 425 32 1) (.leaf .Y122_61 0 425 1 98)) (.leaf .Y122_61 0 430 19 5)),
  (.splitT 0 (.splitB 65 (.leaf .Y144_60 79 423 34 1) (.leaf .Y122_61 0 426 1 97)) (.leaf .Y122_61 0 429 24 4)),
  (.splitT 0 (.splitB 51 (.leaf .Y144_60 79 423 34 1) (.leaf .Y122_61 0 427 1 96)) (.leaf .Y122_61 0 430 31 3)),
  (.splitT 0 (.splitB 37 (.leaf .Y144_60 79 423 34 1) (.leaf .Y122_61 0 428 1 95)) (.leaf .Y122_61 0 437 43 2)),
  (.splitT 0 (.leaf .Y122_61 0 429 1 94) (.leaf .Y122_61 0 432 46 2)),
  (.splitT 0 (.leaf .Y122_61 0 427 9 11) (.leaf .Y121_61 0 434 47 2)),
  (.splitT 0 (.leaf .Y122_61 0 429 16 6) (.leaf .Y121_61 0 430 49 2)),
  (.splitT 0 (.leaf .Y122_61 0 426 20 5) (.leaf .Y138_58 0 427 23 2)),
  (.splitT 0 (.leaf .Y122_61 0 425 25 4) (.leaf .Y138_58 0 425 24 2)),
  (.splitT 0 (.leaf .Y122_61 0 427 32 3) (.leaf .Y122_61 0 437 86 1)),
  (.splitT 0 (.leaf .Y121_61 0 427 34 3) (.leaf .Y122_61 0 435 88 1)),
  (.splitT 0 (.leaf .Y121_61 0 424 35 3) (.leaf .Y138_58 0 429 43 1)),
  (.splitT 0 (.leaf .Y122_61 0 427 48 2) (.leaf .Y138_58 0 427 45 1)),
  (.splitT 0 (.leaf .Y121_61 0 428 50 2) (.leaf .Y138_58 0 425 47 1)),
  (.splitT 0 (.leaf .Y138_58 0 424 24 2) (.leaf .Y138_58 0 423 49 1)),
  (.splitT 0 (.leaf .Y138_58 0 422 25 2) (.leaf .Y138_58 0 422 50 1)),
  (.splitT 0 (.leaf .Y138_58 0 422 25 2) (.leaf .Y138_58 0 421 51 1)),
  (.splitT 0 (.leaf .Y138_58 0 421 26 2) (.leaf .Y138_58 0 421 51 1)),
  (.splitT 0 (.leaf .Y138_58 0 426 46 1) (.leaf .Y138_58 0 421 51 1)),
  (.splitT 0 (.leaf .Y138_58 0 423 49 1) (.leaf .Y138_58 0 421 51 1)),
  (.splitT 0 (.leaf .Y138_58 0 421 51 1) (.leaf .Y138_58 0 420 52 1)),
  (.splitT 0 (.leaf .Y138_58 0 420 52 1) (.leaf .Y138_58 0 420 52 1)),
  (.splitT 0 (.leaf .Y138_58 0 420 52 1) (.leaf .Y148_56 0 430 59 1)),
  (.splitT 0 (.leaf .Y138_58 0 419 53 1) (.leaf .Y147_56 0 427 62 1)),
  (.splitT 0 (.leaf .Y138_58 0 419 53 1) (.leaf .Y147_56 0 424 65 1)),
  (.splitT 0 (.leaf .Y138_58 0 419 53 1) (.leaf .Y147_56 0 422 67 1)),
  (.splitT 0 (.leaf .Y138_58 0 419 53 1) (.leaf .Y147_56 0 421 68 1)),
  (.splitT 0 (.leaf .Y147_56 0 430 59 1) (.leaf .Y147_56 0 419 70 1)),
  (.splitT 0 (.leaf .Y147_56 0 425 64 1) (.leaf .Y147_56 0 419 70 1)),
  (.splitT 0 (.leaf .Y147_56 0 423 66 1) (.leaf .Y147_56 0 418 71 1)),
  (.splitT 0 (.leaf .Y147_56 0 421 68 1) (.leaf .Y147_56 0 418 71 1)),
  (.splitT 0 (.leaf .Y147_56 0 419 70 1) (.leaf .Y147_56 0 417 72 1)),
  (.splitT 0 (.leaf .Y147_56 0 418 71 1) (.leaf .Y147_56 0 417 72 1)),
  (.splitT 0 (.leaf .Y147_56 0 417 72 1) (.leaf .Y147_56 0 417 72 1)),
  (.splitT 0 (.leaf .Y147_56 0 417 72 1) (.leaf .Y147_56 0 417 72 1)),
  (.splitT 0 (.leaf .Y147_56 0 417 72 1) (.leaf .Y147_56 0 417 72 1)),
  (.splitT 0 (.leaf .Y147_56 0 417 72 1) (.leaf .Y147_56 0 416 73 1)),
  (.splitT 0 (.leaf .Y147_56 0 417 71 1) (.leaf .Y147_56 0 416 72 1)),
  (.splitT 0 (.leaf .Y147_56 0 416 71 1) (.leaf .Y147_56 0 416 71 1)),
  (.splitT 0 (.leaf .Y147_56 0 416 70 1) (.leaf .Y147_56 0 415 71 1)),
  (.splitT 0 (.leaf .Y147_56 0 416 68 1) (.leaf .Y147_56 0 415 69 1)),
  (.splitT 0 (.leaf .Y147_56 0 415 68 1) (.leaf .Y147_56 0 415 68 1))]
private theorem readyslice353_68:Ready 353 355 68 110:=by
  apply ready_batch slice353_68 rfl
  decide +kernel
private def slice353_110:List Tree:=[
  (.splitT 0 (.leaf .Y147_56 0 415 67 1) (.leaf .Y147_56 0 415 67 1)),
  (.splitT 0 (.leaf .Y147_56 0 415 66 1) (.leaf .Y147_56 0 415 66 1)),
  (.splitT 0 (.leaf .Y147_56 0 415 65 1) (.leaf .Y147_56 0 414 66 1)),
  (.splitT 0 (.leaf .Y147_56 0 415 64 1) (.leaf .Y147_56 0 414 65 1)),
  (.splitT 0 (.leaf .Y147_56 0 414 64 1) (.leaf .Y147_56 0 414 64 1)),
  (.splitT 0 (.leaf .Y147_56 0 414 63 1) (.leaf .Y147_56 0 413 64 1)),
  (.splitT 0 (.leaf .Y147_56 0 414 62 1) (.leaf .Y147_56 0 413 63 1)),
  (.splitT 0 (.leaf .Y147_56 0 414 60 1) (.leaf .Y147_56 0 413 61 1)),
  (.splitT 0 (.leaf .Y147_56 0 413 60 1) (.leaf .Y147_56 0 413 60 1)),
  (.splitT 0 (.leaf .Y147_56 0 413 59 1) (.leaf .Y147_56 0 413 59 1)),
  (.splitT 0 (.leaf .Y147_56 0 413 59 1) (.leaf .Y147_56 0 412 60 1)),
  (.splitT 0 (.leaf .Y147_56 0 413 58 1) (.leaf .Y147_56 0 412 59 1)),
  (.splitT 0 (.leaf .Y147_56 0 413 57 1) (.leaf .Y147_56 0 412 58 1)),
  (.splitT 0 (.leaf .Y147_56 0 412 57 1) (.leaf .Y147_56 0 412 57 1)),
  (.splitT 0 (.leaf .Y147_56 0 412 56 1) (.leaf .Y147_56 0 411 57 1)),
  (.splitT 0 (.leaf .Y147_56 0 412 55 1) (.leaf .Y147_56 0 411 56 1)),
  (.splitT 0 (.leaf .Y147_56 0 412 54 1) (.leaf .Y147_56 0 411 55 1)),
  (.splitT 0 (.leaf .Y147_56 0 411 54 1) (.leaf .Y147_56 0 411 54 1)),
  (.splitT 0 (.leaf .Y147_56 0 411 53 1) (.leaf .Y147_56 0 411 53 1)),
  (.splitT 0 (.leaf .Y147_56 0 411 52 1) (.leaf .Y147_56 0 411 52 1)),
  (.splitT 0 (.leaf .Y147_56 0 411 52 1) (.leaf .Y147_56 0 410 53 1)),
  (.splitT 0 (.leaf .Y147_56 0 411 51 1) (.leaf .Y147_56 0 410 52 1)),
  (.splitT 0 (.leaf .Y147_56 0 411 50 1) (.leaf .Y147_56 0 410 51 1)),
  (.splitT 0 (.leaf .Y147_56 0 410 50 1) (.leaf .Y147_56 0 410 50 1)),
  (.splitT 0 (.leaf .Y147_56 0 410 49 1) (.leaf .Y147_56 0 409 50 1)),
  (.splitT 0 (.leaf .Y147_56 0 410 49 1) (.leaf .Y147_56 0 409 50 1)),
  (.splitT 0 (.leaf .Y147_56 0 410 48 1) (.leaf .Y147_56 0 409 49 1)),
  (.splitT 0 (.leaf .Y147_56 0 409 48 1) (.leaf .Y147_56 0 409 48 1)),
  (.splitT 0 (.leaf .Y147_56 0 409 47 1) (.leaf .Y147_56 0 409 47 1)),
  (.splitT 0 (.leaf .Y147_56 0 409 47 1) (.leaf .Y147_56 0 409 47 1)),
  (.splitT 0 (.leaf .Y147_56 0 409 46 1) (.leaf .Y147_56 0 408 47 1)),
  (.splitT 0 (.leaf .Y147_56 0 409 45 1) (.leaf .Y147_56 0 408 46 1)),
  (.splitT 0 (.leaf .Y147_56 0 409 45 1) (.leaf .Y147_56 0 408 46 1)),
  (.splitT 0 (.leaf .Y147_56 0 408 45 1) (.leaf .Y147_56 0 408 45 1)),
  (.splitT 0 (.leaf .Y147_56 0 408 44 1) (.leaf .Y147_56 0 408 44 1)),
  (.splitT 0 (.leaf .Y147_56 0 408 44 1) (.leaf .Y147_56 0 407 45 1)),
  (.splitT 0 (.leaf .Y147_56 0 408 43 1) (.leaf .Y147_56 0 407 44 1))]
private theorem readyslice353_110:Ready 353 355 110 147:=by
  apply ready_batch slice353_110 rfl
  decide +kernel

theorem ready353:Ready 353 355 0 147:=
  (ready_append readyslice353_0 (ready_append readyslice353_32 (ready_append readyslice353_41 (ready_append readyslice353_48 (ready_append readyslice353_55 (ready_append readyslice353_62 (ready_append readyslice353_68 readyslice353_110)))))))

end Koala6979.Pass86
