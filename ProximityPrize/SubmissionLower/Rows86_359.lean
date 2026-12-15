import ProximityPrize.SubmissionLower.Arithmetic86

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace Koala6979.Pass86
private def slice359_0:List Tree:=[
  (.leaf .Y147_57 0 441 17 1),
  (.leaf .Y147_57 0 416 43 1),
  (.leaf .Y147_57 0 417 43 1),
  (.splitT 0 (.leaf .Y147_57 0 418 44 1) (.leaf .Y147_57 0 418 44 1)),
  (.splitT 0 (.leaf .Y147_57 0 419 45 1) (.leaf .Y147_57 0 419 45 1)),
  (.splitT 0 (.leaf .Y147_57 0 421 44 1) (.leaf .Y147_57 0 420 45 1)),
  (.splitT 0 (.leaf .Y147_57 0 422 45 1) (.leaf .Y147_57 0 422 45 1)),
  (.splitT 0 (.leaf .Y147_57 0 423 46 1) (.leaf .Y147_57 0 423 46 1)),
  (.splitT 0 (.leaf .Y147_57 0 424 47 1) (.leaf .Y147_57 0 424 47 1)),
  (.splitT 0 (.leaf .Y147_57 0 426 46 1) (.leaf .Y147_57 0 426 46 1)),
  (.splitT 0 (.leaf .Y147_57 0 427 47 1) (.leaf .Y147_57 0 427 47 1)),
  (.splitT 0 (.leaf .Y147_57 0 428 48 1) (.leaf .Y147_57 0 428 48 1)),
  (.splitT 0 (.leaf .Y147_57 0 430 48 1) (.leaf .Y147_57 0 430 48 1)),
  (.splitT 0 (.leaf .Y147_57 0 432 49 1) (.leaf .Y147_57 0 432 49 1)),
  (.splitT 0 (.leaf .Y147_57 0 433 48 1) (.leaf .Y147_57 0 433 48 1)),
  (.splitT 0 (.leaf .Y147_57 0 434 47 1) (.leaf .Y147_57 0 433 48 1)),
  (.splitT 0 (.leaf .Y147_57 0 434 47 1) (.leaf .Y147_57 0 433 48 1)),
  (.splitT 0 (.leaf .Y147_57 0 434 47 1) (.leaf .Y147_57 0 433 48 1)),
  (.splitT 0 (.leaf .Y147_57 0 435 46 1) (.leaf .Y147_57 0 433 48 1)),
  (.splitT 0 (.splitB 243 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 435 46 1)) (.leaf .Y147_57 0 433 48 1)),
  (.splitT 0 (.splitB 242 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 434 4 12)) (.leaf .Y147_57 0 433 48 1)),
  (.splitT 0 (.splitB 240 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 434 1 47)) (.leaf .Y147_57 0 433 48 1)),
  (.splitT 0 (.splitB 239 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 434 2 24)) (.leaf .Y147_57 0 434 47 1)),
  (.splitT 0 (.splitB 238 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 434 3 16)) (.leaf .Y147_57 0 433 24 2)),
  (.splitT 0 (.splitB 236 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 434 1 47)) (.leaf .Y147_57 0 433 24 2)),
  (.splitT 0 (.splitB 235 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 434 2 24)) (.splitB 211 (.leaf .Y145_59 73 434 31 1) (.leaf .Y147_57 0 433 24 2))),
  (.splitT 0 (.splitB 234 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 434 3 16)) (.splitB 207 (.leaf .Y145_59 73 434 31 1) (.leaf .Y147_57 0 433 24 2))),
  (.splitT 0 (.splitB 232 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 434 1 47)) (.splitB 202 (.leaf .Y145_59 73 434 31 1) (.leaf .Y147_57 0 433 1 48))),
  (.splitT 0 (.splitB 231 (.leaf .Y145_59 73 438 27 1) (.leaf .Y147_57 0 434 3 16)) (.splitB 198 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 434 2 24))),
  (.splitT 0 (.splitB 229 (.leaf .Y144_60 73 433 24 1) (.leaf .Y147_57 0 434 2 24)) (.splitB 194 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 434 2 24))),
  (.splitT 0 (.splitB 227 (.leaf .Y144_60 73 433 24 1) (.leaf .Y147_57 0 434 1 47)) (.splitB 191 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 434 1 47))),
  (.splitT 0 (.splitB 226 (.leaf .Y144_60 73 433 24 1) (.leaf .Y147_57 0 433 2 24)) (.splitB 189 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 433 2 24))),
  (.splitT 0 (.splitB 224 (.leaf .Y144_60 73 433 24 1) (.leaf .Y147_57 0 433 2 24)) (.splitB 186 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 433 1 48)))]
private theorem readyslice359_0:Ready 359 361 0 33:=by
  apply ready_batch slice359_0 rfl
  decide +kernel
private def slice359_33:List Tree:=[
  (.splitT 0 (.splitB 222 (.leaf .Y144_60 73 433 24 1) (.leaf .Y147_57 0 434 2 24)) (.splitB 185 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 433 2 24))),
  (.splitT 0 (.splitB 220 (.leaf .Y144_60 73 433 24 1) (.leaf .Y147_57 0 432 3 17)) (.splitB 183 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 433 1 48))),
  (.splitT 0 (.splitB 218 (.leaf .Y144_60 73 433 24 1) (.leaf .Y147_57 0 432 4 13)) (.splitB 182 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 433 2 24))),
  (.splitT 0 (.splitB 215 (.leaf .Y144_60 73 433 24 1) (.leaf .Y147_57 0 432 2 25)) (.splitB 180 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 433 1 48))),
  (.splitT 0 (.splitB 212 (.leaf .Y144_60 73 433 24 1) (.leaf .Y147_57 0 432 2 25)) (.splitB 178 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 433 1 48))),
  (.splitT 0 (.splitB 209 (.leaf .Y144_60 73 433 24 1) (.leaf .Y147_57 0 432 2 25)) (.splitB 176 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 433 1 48))),
  (.splitT 0 (.splitB 206 (.leaf .Y144_60 73 433 24 1) (.leaf .Y147_57 0 432 1 49)) (.splitB 175 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 433 2 24))),
  (.splitT 0 (.splitB 204 (.leaf .Y144_60 73 433 24 1) (.leaf .Y147_57 0 432 2 25)) (.splitB 173 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 433 2 24))),
  (.splitT 0 (.splitB 201 (.leaf .Y144_60 73 433 24 1) (.leaf .Y147_57 0 431 1 50)) (.splitB 171 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 433 2 24))),
  (.splitT 0 (.splitB 199 (.leaf .Y144_60 73 433 24 1) (.leaf .Y147_57 0 430 2 26)) (.splitB 169 (.leaf .Y145_59 73 435 30 1) (.leaf .Y147_57 0 433 2 24))),
  (.splitT 0 (.splitB 197 (.leaf .Y144_60 73 434 23 1) (.leaf .Y147_57 0 430 2 26)) (.splitB 167 (.leaf .Y145_59 73 436 29 1) (.leaf .Y147_57 0 433 2 24)))]
private theorem readyslice359_33:Ready 359 361 33 44:=by
  apply ready_batch slice359_33 rfl
  decide +kernel
private def slice359_44:List Tree:=[
  (.splitT 0 (.splitB 195 (.leaf .Y144_60 73 434 23 1) (.leaf .Y147_57 0 431 1 50)) (.splitB 164 (.leaf .Y145_59 73 437 28 1) (.leaf .Y147_57 0 432 1 49))),
  (.splitT 0 (.splitB 193 (.leaf .Y144_60 73 435 22 1) (.leaf .Y147_57 0 431 1 50)) (.splitB 162 (.splitT 8 (.leaf .Y145_59 73 439 26 1) (.splitB 136 (.leaf .Y145_59 73 439 26 1) (.leaf .Y145_59 73 431 34 1))) (.leaf .Y147_57 0 432 1 49))),
  (.splitT 0 (.splitB 191 (.leaf .Y144_60 73 435 22 1) (.leaf .Y147_57 0 429 2 26)) (.splitB 160 (.splitT 8 (.leaf .Y140_60 73 435 22 1) (.splitB 132 (.leaf .Y144_60 73 433 24 1) (.leaf .Y145_59 73 431 34 1))) (.leaf .Y147_57 0 433 1 48))),
  (.splitT 0 (.splitB 189 (.leaf .Y144_60 73 436 21 1) (.leaf .Y147_57 0 429 2 26)) (.splitB 157 (.splitT 8 (.leaf .Y139_60 73 435 13 2) (.splitB 128 (.leaf .Y144_60 73 433 24 1) (.leaf .Y145_59 73 431 34 1))) (.leaf .Y147_57 0 432 1 49))),
  (.splitT 0 (.splitB 187 (.leaf .Y144_60 73 437 20 1) (.leaf .Y147_57 0 429 2 26)) (.splitB 125 (.splitT 8 (.leaf .Y144_60 73 433 24 1) (.leaf .Y140_60 73 435 22 1)) (.splitB 155 (.splitT 8 (.leaf .Y145_59 73 431 34 1) (.leaf .Y146_58 73 433 7 6)) (.leaf .Y147_57 0 432 1 49)))),
  (.splitT 0 (.splitB 184 (.leaf .Y144_60 73 438 19 1) (.leaf .Y147_57 0 429 1 52)) (.splitB 121 (.splitT 8 (.leaf .Y144_60 73 433 24 1) (.leaf .Y140_60 73 435 22 1)) (.splitB 152 (.splitT 8 (.leaf .Y145_59 73 431 34 1) (.leaf .Y141_59 73 433 11 3)) (.leaf .Y147_57 0 431 1 50)))),
  (.splitT 0 (.splitB 182 (.leaf .Y141_61 73 432 21 1) (.leaf .Y147_57 0 430 1 51)) (.splitB 117 (.splitT 8 (.leaf .Y145_59 73 439 26 1) (.leaf .Y145_59 73 439 26 1)) (.splitB 150 (.splitT 8 (.leaf .Y145_59 73 431 34 1) (.leaf .Y147_58 73 431 14 3)) (.leaf .Y147_57 0 431 2 25)))),
  (.splitT 0 (.splitB 179 (.leaf .Y141_61 73 432 21 1) (.leaf .Y147_57 0 428 1 53)) (.splitB 113 (.splitT 9 (.leaf .Y145_59 73 438 27 1) (.leaf .Y145_59 73 439 26 1)) (.splitB 147 (.splitT 9 (.leaf .Y143_59 73 433 32 1) (.splitB 130 (.leaf .Y143_59 73 434 31 1) (.leaf .Y145_58 73 431 14 3))) (.leaf .Y147_57 0 431 1 50))))]
private theorem readyslice359_44:Ready 359 361 44 52:=by
  apply ready_batch slice359_44 rfl
  decide +kernel
private def slice359_52:List Tree:=[
  (.splitT 0 (.splitB 177 (.leaf .Y141_61 73 432 21 1) (.leaf .Y147_57 0 429 1 52)) (.splitB 109 (.splitT 9 (.leaf .Y145_59 73 438 27 1) (.leaf .Y145_59 73 438 27 1)) (.splitB 144 (.splitT 9 (.leaf .Y143_59 73 433 32 1) (.splitB 127 (.leaf .Y145_59 73 431 34 1) (.leaf .Y146_58 73 431 21 2))) (.leaf .Y147_57 0 431 1 50)))),
  (.splitT 0 (.splitB 174 (.leaf .Y141_61 73 432 21 1) (.leaf .Y147_57 0 428 1 53)) (.splitB 105 (.splitT 9 (.leaf .Y145_59 73 437 28 1) (.leaf .Y145_59 73 437 28 1)) (.splitB 141 (.splitT 9 (.leaf .Y136_60 73 436 17 2) (.splitB 123 (.leaf .Y145_59 73 431 34 1) (.leaf .Y141_59 73 436 29 1))) (.leaf .Y147_57 0 431 1 50)))),
  (.splitT 0 (.splitB 172 (.leaf .Y141_61 73 432 21 1) (.leaf .Y147_57 0 427 2 27)) (.splitB 101 (.splitT 9 (.leaf .Y145_59 73 437 28 1) (.leaf .Y145_59 73 437 28 1)) (.splitB 138 (.splitT 9 (.leaf .Y136_60 73 432 19 2) (.splitB 120 (.leaf .Y136_60 73 432 19 2) (.splitB 129 (.leaf .Y141_59 73 434 31 1) (.leaf .Y138_59 73 432 11 3)))) (.leaf .Y141_58 0 431 1 41)))),
  (.splitT 0 (.splitB 169 (.leaf .Y141_61 73 432 21 1) (.leaf .Y147_57 0 428 1 53)) (.splitB 97 (.splitT 9 (.leaf .Y145_59 73 437 28 1) (.leaf .Y145_59 73 437 28 1)) (.splitB 134 (.splitT 9 (.leaf .Y136_60 73 431 20 2) (.splitB 116 (.leaf .Y143_59 73 432 33 1) (.splitB 125 (.leaf .Y143_59 73 429 36 1) (.leaf .Y145_58 73 429 22 2)))) (.leaf .Y141_58 0 431 1 41)))),
  (.splitT 0 (.splitB 166 (.leaf .Y141_61 73 432 21 1) (.leaf .Y147_57 0 428 1 53)) (.splitB 92 (.splitT 9 (.leaf .Y145_59 73 437 28 1) (.leaf .Y145_59 73 437 28 1)) (.splitB 129 (.splitT 9 (.leaf .Y136_60 73 431 20 2) (.splitB 111 (.leaf .Y145_59 73 431 34 1) (.leaf .Y145_58 73 430 14 3))) (.leaf .Y136_59 0 430 1 40)))),
  (.splitT 0 (.splitB 163 (.leaf .Y141_61 73 432 21 1) (.leaf .Y147_57 0 427 1 54)) (.splitB 86 (.splitT 10 (.leaf .Y145_59 73 436 29 1) (.leaf .Y145_59 73 437 28 1)) (.splitB 123 (.splitT 10 (.leaf .Y136_60 73 431 20 2) (.splitB 105 (.leaf .Y143_59 73 433 32 1) (.splitB 114 (.leaf .Y136_60 73 435 35 1) (.leaf .Y138_59 73 429 12 3)))) (.leaf .Y136_59 0 430 1 40)))),
  (.splitT 0 (.splitB 160 (.leaf .Y141_61 73 432 21 1) (.leaf .Y147_57 0 427 1 54)) (.splitB 81 (.splitT 10 (.leaf .Y145_59 73 436 29 1) (.leaf .Y145_59 73 436 29 1)) (.splitB 117 (.splitT 10 (.leaf .Y136_60 73 431 20 2) (.splitB 99 (.leaf .Y145_59 73 430 35 1) (.leaf .Y139_59 73 430 12 3))) (.leaf .Y136_59 0 431 1 39))))]
private theorem readyslice359_52:Ready 359 361 52 59:=by
  apply ready_batch slice359_52 rfl
  decide +kernel
private def slice359_59:List Tree:=[
  (.splitT 0 (.splitB 157 (.leaf .Y141_61 73 432 21 1) (.leaf .Y141_58 0 428 1 44)) (.splitB 75 (.splitT 10 (.leaf .Y145_59 73 436 29 1) (.leaf .Y145_59 73 436 29 1)) (.splitB 110 (.splitT 10 (.leaf .Y143_59 73 433 32 1) (.splitB 93 (.leaf .Y145_59 73 430 35 1) (.leaf .Y136_60 73 434 36 1))) (.leaf .Y136_59 0 430 1 40)))),
  (.splitT 0 (.splitB 153 (.leaf .Y141_61 73 431 22 1) (.leaf .Y136_59 0 428 1 42)) (.splitB 69 (.splitT 10 (.leaf .Y145_59 73 436 29 1) (.leaf .Y145_59 73 436 29 1)) (.splitB 104 (.splitT 10 (.leaf .Y145_59 73 430 35 1) (.splitB 87 (.leaf .Y145_59 73 430 35 1) (.leaf .Y134_60 73 431 16 3))) (.leaf .Y136_59 0 431 1 39)))),
  (.splitT 0 (.splitB 147 (.leaf .Y141_61 73 431 22 1) (.leaf .Y136_59 0 426 1 44)) (.splitB 97 (.splitT 10 (.leaf .Y129_61 73 438 11 5) (.splitB 63 (.leaf .Y145_59 73 436 29 1) (.leaf .Y134_60 73 435 14 3))) (.leaf .Y136_59 0 431 1 39))),
  (.splitT 0 (.splitB 142 (.leaf .Y141_61 73 431 22 1) (.leaf .Y136_59 0 427 1 43)) (.splitB 86 (.leaf .Y128_61 73 437 3 21) (.leaf .Y131_60 0 431 1 57))),
  (.splitT 0 (.splitB 137 (.leaf .Y141_61 73 431 22 1) (.leaf .Y136_59 0 428 1 42)) (.splitB 76 (.leaf .Y136_60 73 435 18 2) (.leaf .Y131_60 0 432 1 56))),
  (.splitT 0 (.splitB 131 (.leaf .Y144_60 73 433 24 1) (.leaf .Y136_59 0 427 1 43)) (.splitB 59 (.leaf .Y145_59 73 434 31 1) (.leaf .Y126_61 0 433 1 74))),
  (.splitT 0 (.splitB 125 (.leaf .Y144_60 73 431 26 1) (.leaf .Y136_59 0 427 1 43)) (.leaf .Y121_62 0 435 1 93))]
private theorem readyslice359_59:Ready 359 361 59 66:=by
  apply ready_batch slice359_59 rfl
  decide +kernel
private def slice359_66:List Tree:=[
  (.splitT 0 (.splitB 118 (.leaf .Y144_60 73 429 28 1) (.leaf .Y131_60 0 428 1 60)) (.leaf .Y121_62 0 434 9 11)),
  (.splitT 0 (.splitB 110 (.leaf .Y144_60 73 429 28 1) (.leaf .Y131_60 0 428 1 60)) (.leaf .Y121_62 0 434 16 6)),
  (.splitT 0 (.splitB 101 (.leaf .Y144_60 73 429 28 1) (.leaf .Y131_60 0 427 1 61)) (.leaf .Y121_62 0 434 24 4)),
  (.splitT 0 (.splitB 91 (.leaf .Y144_60 73 429 28 1) (.leaf .Y126_61 0 428 1 79)) (.leaf .Y121_62 0 434 32 3)),
  (.splitT 0 (.splitB 79 (.leaf .Y144_60 73 427 30 1) (.leaf .Y126_61 0 429 1 78)) (.leaf .Y121_62 0 433 32 3)),
  (.splitT 0 (.splitB 62 (.leaf .Y144_60 73 427 30 1) (.leaf .Y121_62 0 429 1 99)) (.leaf .Y121_62 0 434 47 2)),
  (.splitT 0 (.splitB 40 (.leaf .Y144_60 73 427 30 1) (.leaf .Y121_62 0 431 1 97)) (.leaf .Y121_62 0 432 48 2)),
  (.splitT 0 (.leaf .Y121_62 0 432 3 32) (.leaf .Y121_62 0 431 49 2)),
  (.splitT 0 (.leaf .Y121_62 0 431 11 9) (.leaf .Y124_61 0 437 39 2)),
  (.splitT 0 (.leaf .Y121_62 0 431 17 6) (.leaf .Y126_61 0 440 67 1)),
  (.splitT 0 (.leaf .Y121_62 0 429 20 5) (.leaf .Y126_61 0 437 70 1)),
  (.splitT 0 (.leaf .Y121_62 0 429 25 4) (.leaf .Y131_60 0 437 51 1)),
  (.splitT 0 (.leaf .Y121_62 0 430 33 3) (.leaf .Y121_62 0 434 94 1)),
  (.splitT 0 (.leaf .Y121_62 0 428 34 3) (.leaf .Y124_61 0 440 75 1)),
  (.splitT 0 (.leaf .Y121_62 0 433 48 2) (.leaf .Y124_61 0 437 78 1)),
  (.splitT 0 (.leaf .Y121_62 0 430 49 2) (.leaf .Y124_61 0 436 79 1)),
  (.splitT 0 (.leaf .Y121_62 0 428 50 2) (.leaf .Y124_61 0 434 81 1)),
  (.splitT 0 (.leaf .Y121_62 0 427 51 2) (.leaf .Y124_61 0 432 83 1)),
  (.splitT 0 (.leaf .Y124_61 0 429 43 2) (.leaf .Y124_61 0 431 84 1))]
private theorem readyslice359_66:Ready 359 361 66 85:=by
  apply ready_batch slice359_66 rfl
  decide +kernel
private def slice359_85:List Tree:=[
  (.splitT 0 (.leaf .Y124_61 0 427 44 2) (.leaf .Y121_61 0 438 87 1)),
  (.splitT 0 (.leaf .Y121_62 0 436 87 1) (.leaf .Y138_58 0 432 40 1)),
  (.splitT 0 (.leaf .Y136_59 0 432 38 1) (.leaf .Y138_58 0 429 43 1)),
  (.splitT 0 (.leaf .Y136_59 0 427 43 1) (.leaf .Y138_58 0 426 46 1)),
  (.splitT 0 (.leaf .Y136_59 0 425 45 1) (.leaf .Y138_58 0 425 47 1)),
  (.splitT 0 (.leaf .Y124_61 0 436 79 1) (.leaf .Y147_57 0 432 49 1)),
  (.splitT 0 (.leaf .Y124_61 0 432 82 1) (.leaf .Y147_57 0 428 53 1)),
  (.splitT 0 (.leaf .Y121_61 0 436 77 1) (.leaf .Y147_57 0 426 55 1)),
  (.splitT 0 (.leaf .Y138_58 0 429 43 1) (.leaf .Y147_57 0 425 56 1)),
  (.splitT 0 (.leaf .Y138_58 0 426 46 1) (.leaf .Y147_57 0 423 58 1)),
  (.splitT 0 (.leaf .Y138_58 0 424 48 1) (.leaf .Y147_57 0 422 59 1)),
  (.splitT 0 (.leaf .Y138_58 0 423 49 1) (.leaf .Y147_57 0 422 59 1)),
  (.splitT 0 (.leaf .Y147_57 0 428 53 1) (.leaf .Y147_57 0 421 60 1)),
  (.splitT 0 (.leaf .Y147_57 0 426 55 1) (.leaf .Y147_57 0 421 60 1)),
  (.splitT 0 (.leaf .Y147_57 0 424 57 1) (.leaf .Y147_57 0 421 60 1)),
  (.splitT 0 (.leaf .Y147_57 0 422 59 1) (.leaf .Y147_57 0 421 60 1)),
  (.splitT 0 (.leaf .Y147_57 0 421 60 1) (.leaf .Y147_57 0 420 61 1)),
  (.splitT 0 (.leaf .Y147_57 0 421 60 1) (.leaf .Y147_57 0 420 61 1)),
  (.splitT 0 (.leaf .Y147_57 0 420 61 1) (.leaf .Y147_57 0 420 61 1)),
  (.splitT 0 (.leaf .Y147_57 0 420 61 1) (.leaf .Y147_57 0 420 61 1)),
  (.splitT 0 (.leaf .Y147_57 0 420 61 1) (.leaf .Y147_57 0 419 62 1)),
  (.splitT 0 (.leaf .Y147_57 0 420 61 1) (.leaf .Y147_57 0 419 62 1)),
  (.splitT 0 (.leaf .Y147_57 0 419 62 1) (.leaf .Y147_57 0 419 62 1)),
  (.splitT 0 (.leaf .Y147_57 0 419 62 1) (.leaf .Y147_57 0 419 62 1)),
  (.splitT 0 (.leaf .Y147_57 0 419 62 1) (.leaf .Y147_57 0 418 63 1)),
  (.splitT 0 (.leaf .Y147_57 0 419 62 1) (.leaf .Y147_57 0 418 63 1)),
  (.splitT 0 (.leaf .Y147_57 0 419 62 1) (.leaf .Y147_57 0 418 63 1)),
  (.splitT 0 (.leaf .Y147_57 0 418 63 1) (.leaf .Y147_57 0 418 63 1)),
  (.splitT 0 (.leaf .Y147_57 0 418 63 1) (.leaf .Y147_57 0 418 63 1)),
  (.splitT 0 (.leaf .Y147_57 0 418 63 1) (.leaf .Y147_57 0 417 64 1)),
  (.splitT 0 (.leaf .Y147_57 0 418 63 1) (.leaf .Y147_57 0 417 64 1)),
  (.splitT 0 (.leaf .Y147_57 0 417 64 1) (.leaf .Y147_57 0 417 64 1)),
  (.splitT 0 (.leaf .Y147_57 0 417 63 1) (.leaf .Y147_57 0 417 63 1)),
  (.splitT 0 (.leaf .Y147_57 0 417 62 1) (.leaf .Y147_57 0 416 63 1)),
  (.splitT 0 (.leaf .Y147_57 0 417 61 1) (.leaf .Y147_57 0 416 62 1)),
  (.splitT 0 (.leaf .Y147_57 0 417 61 1) (.leaf .Y147_57 0 416 62 1)),
  (.splitT 0 (.leaf .Y147_57 0 416 61 1) (.leaf .Y147_57 0 416 61 1)),
  (.splitT 0 (.leaf .Y147_57 0 416 60 1) (.leaf .Y147_57 0 416 60 1)),
  (.splitT 0 (.leaf .Y147_57 0 416 59 1) (.leaf .Y147_57 0 415 60 1)),
  (.splitT 0 (.leaf .Y147_57 0 416 58 1) (.leaf .Y147_57 0 415 59 1)),
  (.splitT 0 (.leaf .Y147_57 0 416 57 1) (.leaf .Y147_57 0 415 58 1)),
  (.splitT 0 (.leaf .Y147_57 0 415 57 1) (.leaf .Y147_57 0 415 57 1)),
  (.splitT 0 (.leaf .Y147_57 0 415 56 1) (.leaf .Y147_57 0 415 56 1)),
  (.splitT 0 (.leaf .Y147_57 0 415 55 1) (.leaf .Y147_57 0 414 56 1)),
  (.splitT 0 (.leaf .Y147_57 0 415 54 1) (.leaf .Y147_57 0 414 55 1)),
  (.splitT 0 (.leaf .Y147_57 0 415 54 1) (.leaf .Y147_57 0 414 55 1)),
  (.splitT 0 (.leaf .Y147_57 0 414 54 1) (.leaf .Y147_57 0 414 54 1)),
  (.splitT 0 (.leaf .Y147_57 0 414 53 1) (.leaf .Y147_57 0 414 53 1)),
  (.splitT 0 (.leaf .Y147_57 0 414 52 1) (.leaf .Y147_57 0 414 52 1)),
  (.splitT 0 (.leaf .Y147_57 0 414 51 1) (.leaf .Y147_57 0 413 52 1)),
  (.splitT 0 (.leaf .Y147_57 0 414 51 1) (.leaf .Y147_57 0 413 52 1)),
  (.splitT 0 (.leaf .Y147_57 0 414 50 1) (.leaf .Y147_57 0 413 51 1)),
  (.splitT 0 (.leaf .Y147_57 0 413 50 1) (.leaf .Y147_57 0 413 50 1)),
  (.splitT 0 (.leaf .Y147_57 0 413 49 1) (.leaf .Y147_57 0 413 49 1)),
  (.splitT 0 (.leaf .Y147_57 0 413 49 1) (.leaf .Y147_57 0 412 50 1)),
  (.splitT 0 (.leaf .Y147_57 0 413 48 1) (.leaf .Y147_57 0 412 49 1)),
  (.splitT 0 (.leaf .Y147_57 0 413 47 1) (.leaf .Y147_57 0 412 48 1)),
  (.splitT 0 (.leaf .Y147_57 0 413 47 1) (.leaf .Y147_57 0 412 48 1)),
  (.splitT 0 (.leaf .Y147_57 0 412 47 1) (.leaf .Y147_57 0 412 47 1)),
  (.splitT 0 (.leaf .Y147_57 0 412 46 1) (.leaf .Y147_57 0 412 46 1)),
  (.splitT 0 (.leaf .Y147_57 0 412 46 1) (.leaf .Y147_57 0 411 47 1)),
  (.splitT 0 (.leaf .Y147_57 0 412 45 1) (.leaf .Y147_57 0 411 46 1)),
  (.splitT 0 (.leaf .Y147_57 0 412 44 1) (.leaf .Y147_57 0 411 45 1)),
  (.splitT 0 (.leaf .Y147_57 0 412 44 1) (.leaf .Y147_57 0 411 45 1)),
  (.splitT 0 (.leaf .Y147_57 0 411 44 1) (.leaf .Y147_57 0 411 44 1)),
  (.splitT 0 (.leaf .Y147_57 0 411 43 1) (.leaf .Y147_57 0 411 43 1)),
  (.splitT 0 (.leaf .Y147_57 0 411 43 1) (.leaf .Y147_57 0 410 44 1)),
  (.splitT 0 (.leaf .Y147_57 0 411 42 1) (.leaf .Y147_57 0 410 43 1)),
  (.splitT 0 (.leaf .Y147_57 0 411 41 1) (.leaf .Y147_57 0 410 42 1)),
  (.splitT 0 (.leaf .Y147_57 0 411 41 1) (.leaf .Y147_57 0 410 42 1)),
  (.splitT 0 (.leaf .Y147_57 0 410 41 1) (.leaf .Y147_57 0 410 41 1)),
  (.splitT 0 (.leaf .Y147_57 0 410 41 1) (.leaf .Y147_57 0 410 41 1))]
private theorem readyslice359_85:Ready 359 361 85 157:=by
  apply ready_batch slice359_85 rfl
  decide +kernel

theorem ready359:Ready 359 361 0 157:=
  (ready_append readyslice359_0 (ready_append readyslice359_33 (ready_append readyslice359_44 (ready_append readyslice359_52 (ready_append readyslice359_59 (ready_append readyslice359_66 readyslice359_85))))))

end Koala6979.Pass86
