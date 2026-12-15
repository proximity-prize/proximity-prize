import ProximityPrize.SubmissionLower.Arithmetic86

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace Koala6979.Pass86
private def slice362_0:List Tree:=[
  (.leaf .Y147_57 0 418 43 1),
  (.leaf .Y147_57 0 419 43 1),
  (.leaf .Y147_57 0 420 43 1),
  (.splitT 0 (.leaf .Y147_57 0 421 44 1) (.leaf .Y147_57 0 421 44 1)),
  (.splitT 0 (.leaf .Y147_57 0 422 45 1) (.leaf .Y147_57 0 422 45 1)),
  (.splitT 0 (.leaf .Y147_57 0 424 44 1) (.leaf .Y147_57 0 423 45 1)),
  (.splitT 0 (.leaf .Y147_57 0 425 45 1) (.leaf .Y147_57 0 425 45 1)),
  (.splitT 0 (.leaf .Y147_57 0 426 46 1) (.leaf .Y147_57 0 426 46 1)),
  (.splitT 0 (.leaf .Y147_57 0 427 47 1) (.leaf .Y147_57 0 427 47 1)),
  (.splitT 0 (.leaf .Y147_57 0 429 46 1) (.leaf .Y147_57 0 429 46 1)),
  (.splitT 0 (.leaf .Y147_57 0 430 47 1) (.leaf .Y147_57 0 430 47 1)),
  (.splitT 0 (.leaf .Y147_57 0 431 48 1) (.leaf .Y147_57 0 431 48 1)),
  (.splitT 0 (.leaf .Y147_57 0 433 48 1) (.leaf .Y147_57 0 433 48 1)),
  (.splitT 0 (.leaf .Y147_57 0 434 47 1) (.leaf .Y147_57 0 434 47 1)),
  (.splitT 0 (.leaf .Y147_57 0 435 46 1) (.leaf .Y147_57 0 434 47 1)),
  (.splitT 0 (.leaf .Y147_57 0 435 46 1) (.leaf .Y147_57 0 434 47 1)),
  (.splitT 0 (.leaf .Y148_57 0 432 6 9) (.leaf .Y147_57 0 434 47 1)),
  (.splitT 0 (.splitB 252 (.leaf .Y145_59 70 437 28 1) (.leaf .Y148_57 0 432 2 25)) (.leaf .Y147_57 0 434 47 1)),
  (.splitT 0 (.splitB 251 (.leaf .Y145_59 70 437 28 1) (.leaf .Y148_57 0 432 2 25)) (.leaf .Y147_57 0 434 47 1)),
  (.splitT 0 (.splitB 250 (.leaf .Y145_59 70 437 28 1) (.leaf .Y148_57 0 432 3 17)) (.leaf .Y147_57 0 434 47 1)),
  (.splitT 0 (.splitB 248 (.leaf .Y145_59 70 437 28 1) (.leaf .Y148_57 0 432 1 49)) (.leaf .Y148_57 0 431 13 4)),
  (.splitT 0 (.splitB 247 (.leaf .Y145_59 70 437 28 1) (.leaf .Y148_57 0 432 2 25)) (.leaf .Y148_57 0 431 3 17)),
  (.splitT 0 (.splitB 246 (.leaf .Y145_59 70 437 28 1) (.leaf .Y148_57 0 432 3 17)) (.splitB 226 (.leaf .Y145_59 70 436 29 1) (.leaf .Y148_57 0 431 2 25))),
  (.splitT 0 (.splitB 244 (.leaf .Y145_59 70 437 28 1) (.leaf .Y148_57 0 432 1 49)) (.splitB 224 (.leaf .Y145_59 70 436 29 1) (.leaf .Y148_57 0 431 25 2))),
  (.splitT 0 (.splitB 243 (.leaf .Y145_59 70 437 28 1) (.leaf .Y148_57 0 432 2 25)) (.splitB 221 (.leaf .Y145_59 70 436 29 1) (.leaf .Y148_57 0 431 25 2))),
  (.splitT 0 (.splitB 242 (.leaf .Y145_59 70 437 28 1) (.leaf .Y148_57 0 432 3 17)) (.splitB 219 (.leaf .Y145_59 70 436 29 1) (.leaf .Y148_57 0 431 25 2))),
  (.splitT 0 (.splitB 240 (.leaf .Y145_59 70 439 26 1) (.leaf .Y148_57 0 432 2 25)) (.splitB 215 (.leaf .Y145_59 70 437 28 1) (.leaf .Y148_57 0 431 25 2))),
  (.splitT 0 (.splitB 239 (.leaf .Y144_60 70 435 22 1) (.leaf .Y148_57 0 432 3 17)) (.splitB 212 (.leaf .Y145_59 70 437 28 1) (.leaf .Y148_57 0 431 7 8))),
  (.splitT 0 (.splitB 237 (.leaf .Y144_60 70 435 22 1) (.leaf .Y148_57 0 432 2 25)) (.splitB 207 (.leaf .Y145_59 70 437 28 1) (.leaf .Y148_57 0 431 1 50))),
  (.splitT 0 (.splitB 235 (.leaf .Y144_60 70 435 22 1) (.leaf .Y148_57 0 432 1 49)) (.splitB 202 (.leaf .Y145_59 70 437 28 1) (.leaf .Y148_57 0 431 1 50))),
  (.splitT 0 (.splitB 234 (.leaf .Y144_60 70 435 22 1) (.leaf .Y148_57 0 432 3 17)) (.splitB 199 (.leaf .Y145_59 70 437 28 1) (.leaf .Y148_57 0 431 1 50)))]
private theorem readyslice362_0:Ready 362 364 0 31:=by
  apply ready_batch slice362_0 rfl
  decide +kernel
private def slice362_31:List Tree:=[
  (.splitT 0 (.splitB 232 (.leaf .Y144_60 70 435 22 1) (.leaf .Y148_57 0 431 2 25)) (.splitB 196 (.leaf .Y145_59 70 437 28 1) (.leaf .Y148_57 0 431 1 50))),
  (.splitT 0 (.splitB 230 (.leaf .Y144_60 70 435 22 1) (.leaf .Y148_57 0 432 1 49)) (.splitB 194 (.leaf .Y145_59 70 437 28 1) (.leaf .Y148_57 0 431 2 25))),
  (.splitT 0 (.splitB 228 (.leaf .Y144_60 70 435 22 1) (.leaf .Y148_57 0 432 1 49)) (.splitB 192 (.leaf .Y145_59 70 437 28 1) (.leaf .Y148_57 0 431 1 50))),
  (.splitT 0 (.splitB 226 (.leaf .Y144_60 70 435 22 1) (.leaf .Y148_57 0 432 1 49)) (.splitB 190 (.leaf .Y145_59 70 437 28 1) (.leaf .Y148_57 0 431 1 50))),
  (.splitT 0 (.splitB 224 (.leaf .Y144_60 70 435 22 1) (.leaf .Y148_57 0 432 1 49)) (.splitB 188 (.leaf .Y145_59 70 437 28 1) (.leaf .Y148_57 0 431 1 50))),
  (.splitT 0 (.splitB 222 (.leaf .Y144_60 70 435 22 1) (.leaf .Y148_57 0 431 2 25)) (.splitB 187 (.leaf .Y145_59 70 437 28 1) (.leaf .Y148_57 0 431 2 25))),
  (.splitT 0 (.splitB 219 (.leaf .Y144_60 70 435 22 1) (.leaf .Y148_57 0 432 1 49)) (.splitB 185 (.leaf .Y145_59 70 437 28 1) (.leaf .Y148_57 0 431 1 50))),
  (.splitT 0 (.splitB 216 (.leaf .Y144_60 70 435 22 1) (.leaf .Y148_57 0 431 1 50)) (.splitB 183 (.leaf .Y145_59 70 439 26 1) (.leaf .Y148_57 0 431 1 50)))]
private theorem readyslice362_31:Ready 362 364 31 39:=by
  apply ready_batch slice362_31 rfl
  decide +kernel
private def slice362_39:List Tree:=[
  (.splitT 0 (.splitB 213 (.leaf .Y144_60 70 436 21 1) (.leaf .Y148_57 0 431 1 50)) (.splitB 181 (.leaf .Y145_59 70 439 26 1) (.leaf .Y148_57 0 431 1 50))),
  (.splitT 0 (.splitB 211 (.leaf .Y144_60 70 436 21 1) (.leaf .Y148_57 0 431 2 25)) (.splitB 179 (.leaf .Y145_59 70 438 27 1) (.leaf .Y148_57 0 431 1 50))),
  (.splitT 0 (.splitB 208 (.leaf .Y144_60 70 437 20 1) (.leaf .Y148_57 0 431 1 50)) (.splitB 177 (.leaf .Y145_59 70 438 27 1) (.leaf .Y148_57 0 431 1 50))),
  (.splitT 0 (.splitB 206 (.leaf .Y144_60 70 439 18 1) (.leaf .Y148_57 0 431 1 50)) (.splitB 176 (.leaf .Y145_59 70 439 26 1) (.leaf .Y148_57 0 431 2 25))),
  (.splitT 0 (.splitB 204 (.leaf .Y141_61 70 435 18 1) (.leaf .Y148_57 0 431 1 50)) (.splitB 174 (.leaf .Y140_60 70 437 20 1) (.leaf .Y143_58 0 433 2 20))),
  (.splitT 0 (.splitB 202 (.leaf .Y141_61 70 435 18 1) (.leaf .Y148_57 0 431 1 50)) (.splitB 171 (.leaf .Y140_60 70 438 19 1) (.leaf .Y143_58 0 435 1 37))),
  (.splitT 0 (.splitB 200 (.leaf .Y141_61 70 435 18 1) (.leaf .Y148_57 0 431 1 50)) (.splitB 168 (.splitT 8 (.leaf .Y140_60 70 439 18 1) (.splitB 139 (.leaf .Y144_60 70 435 22 1) (.leaf .Y145_59 70 433 32 1))) (.leaf .Y143_58 0 434 1 38))),
  (.splitT 0 (.splitB 198 (.leaf .Y141_61 70 435 18 1) (.leaf .Y148_57 0 431 1 50)) (.splitB 165 (.splitT 8 (.leaf .Y140_60 70 439 18 1) (.splitB 135 (.leaf .Y144_60 70 435 22 1) (.leaf .Y145_59 70 433 32 1))) (.leaf .Y143_58 0 434 1 38)))]
private theorem readyslice362_39:Ready 362 364 39 47:=by
  apply ready_batch slice362_39 rfl
  decide +kernel
private def slice362_47:List Tree:=[
  (.splitT 0 (.splitB 196 (.leaf .Y141_61 70 435 18 1) (.leaf .Y148_57 0 431 1 50)) (.splitB 162 (.splitT 8 (.leaf .Y139_60 70 439 3 7) (.splitB 131 (.leaf .Y144_60 70 435 22 1) (.leaf .Y145_59 70 433 32 1))) (.leaf .Y143_58 0 434 1 38))),
  (.splitT 0 (.splitB 194 (.leaf .Y141_61 70 435 18 1) (.leaf .Y148_57 0 430 1 51)) (.splitB 127 (.splitT 8 (.leaf .Y144_60 70 435 22 1) (.leaf .Y140_60 70 437 20 1)) (.splitB 159 (.splitT 8 (.leaf .Y145_59 70 433 32 1) (.leaf .Y147_58 70 433 4 10)) (.leaf .Y143_58 0 434 1 38)))),
  (.splitT 0 (.splitB 192 (.leaf .Y141_61 70 434 19 1) (.leaf .Y148_57 0 430 1 51)) (.splitB 123 (.splitT 8 (.leaf .Y144_60 70 435 22 1) (.leaf .Y144_60 70 435 22 1)) (.splitB 156 (.splitT 8 (.leaf .Y145_59 70 433 32 1) (.leaf .Y147_58 70 433 2 20)) (.leaf .Y143_58 0 432 2 20)))),
  (.splitT 0 (.splitB 190 (.leaf .Y141_61 70 434 19 1) (.leaf .Y148_57 0 430 1 51)) (.splitB 118 (.splitT 8 (.leaf .Y144_60 70 435 22 1) (.leaf .Y144_60 70 435 22 1)) (.splitB 152 (.splitT 8 (.leaf .Y145_59 70 433 32 1) (.leaf .Y143_59 70 433 16 2)) (.leaf .Y143_58 0 433 1 39)))),
  (.splitT 0 (.splitB 188 (.leaf .Y141_61 70 434 19 1) (.leaf .Y143_58 0 429 2 22)) (.splitB 114 (.splitT 9 (.leaf .Y144_60 70 435 22 1) (.leaf .Y140_60 70 437 20 1)) (.splitB 149 (.splitT 9 (.leaf .Y145_59 70 433 32 1) (.splitB 132 (.leaf .Y145_59 70 433 32 1) (.leaf .Y141_59 70 433 16 2))) (.leaf .Y143_58 0 433 1 39)))),
  (.splitT 0 (.splitB 185 (.leaf .Y141_61 70 434 19 1) (.leaf .Y143_58 0 429 2 22)) (.splitB 110 (.splitT 9 (.leaf .Y144_60 70 435 22 1) (.leaf .Y140_60 70 437 20 1)) (.splitB 145 (.splitT 9 (.leaf .Y145_59 70 433 32 1) (.splitB 128 (.leaf .Y145_59 70 433 32 1) (.leaf .Y147_58 70 433 20 2))) (.leaf .Y143_58 0 432 1 40)))),
  (.splitT 0 (.splitB 182 (.leaf .Y141_61 70 434 19 1) (.leaf .Y143_58 0 429 2 22)) (.splitB 106 (.splitT 9 (.leaf .Y144_60 70 435 22 1) (.leaf .Y144_60 70 435 22 1)) (.splitB 142 (.splitT 9 (.leaf .Y138_60 70 435 28 1) (.splitB 124 (.leaf .Y145_59 70 433 32 1) (.leaf .Y143_59 70 432 33 1))) (.leaf .Y143_58 0 433 1 39)))),
  (.splitT 0 (.splitB 179 (.leaf .Y141_61 70 434 19 1) (.leaf .Y143_58 0 428 2 22)) (.splitB 101 (.splitT 9 (.leaf .Y144_60 70 435 22 1) (.leaf .Y140_60 70 437 20 1)) (.splitB 138 (.splitT 9 (.leaf .Y138_60 70 435 28 1) (.splitB 120 (.leaf .Y138_60 70 435 28 1) (.splitB 129 (.leaf .Y143_59 70 432 33 1) (.leaf .Y145_58 70 432 10 4)))) (.leaf .Y138_59 0 433 1 32))))]
private theorem readyslice362_47:Ready 362 364 47 55:=by
  apply ready_batch slice362_47 rfl
  decide +kernel
private def slice362_55:List Tree:=[
  (.splitT 0 (.splitB 175 (.leaf .Y141_61 70 434 19 1) (.leaf .Y143_58 0 429 1 43)) (.splitB 96 (.splitT 9 (.leaf .Y144_60 70 435 22 1) (.leaf .Y144_60 70 435 22 1)) (.splitB 132 (.splitT 9 (.leaf .Y138_60 70 434 29 1) (.splitB 114 (.leaf .Y145_59 70 433 32 1) (.leaf .Y141_59 70 432 17 2))) (.leaf .Y138_59 0 432 1 33)))),
  (.splitT 0 (.splitB 172 (.leaf .Y141_61 70 434 19 1) (.leaf .Y143_58 0 429 1 43)) (.splitB 91 (.splitT 9 (.leaf .Y144_60 70 435 22 1) (.leaf .Y144_60 70 435 22 1)) (.splitB 127 (.splitT 9 (.leaf .Y145_59 70 433 32 1) (.splitB 109 (.leaf .Y145_59 70 433 32 1) (.leaf .Y136_60 70 433 19 2))) (.leaf .Y138_59 0 433 1 32)))),
  (.splitT 0 (.splitB 169 (.leaf .Y141_61 70 434 19 1) (.leaf .Y143_58 0 429 1 43)) (.splitB 85 (.splitT 10 (.leaf .Y144_60 70 435 22 1) (.leaf .Y144_60 70 435 22 1)) (.splitB 121 (.splitT 10 (.leaf .Y138_60 70 433 30 1) (.splitB 103 (.leaf .Y145_59 70 433 32 1) (.splitB 112 (.leaf .Y145_59 70 431 34 1) (.leaf .Y136_60 70 431 20 2)))) (.leaf .Y138_59 0 432 1 33)))),
  (.splitT 0 (.splitB 165 (.leaf .Y141_61 70 434 19 1) (.leaf .Y143_58 0 428 1 44)) (.splitB 80 (.splitT 10 (.leaf .Y144_60 70 435 22 1) (.leaf .Y144_60 70 435 22 1)) (.splitB 115 (.splitT 10 (.leaf .Y145_59 70 433 32 1) (.splitB 98 (.leaf .Y145_59 70 433 32 1) (.leaf .Y136_60 70 433 19 2))) (.leaf .Y138_59 0 432 1 33)))),
  (.splitT 0 (.splitB 161 (.leaf .Y141_61 70 434 19 1) (.leaf .Y138_59 0 428 1 37)) (.splitB 74 (.splitT 10 (.leaf .Y144_60 70 435 22 1) (.leaf .Y144_60 70 435 22 1)) (.splitB 109 (.splitT 10 (.leaf .Y145_59 70 433 32 1) (.leaf .Y136_60 70 435 12 3)) (.leaf .Y138_59 0 432 1 33)))),
  (.splitT 0 (.splitB 157 (.leaf .Y141_61 70 434 19 1) (.leaf .Y138_59 0 429 1 36)) (.splitB 69 (.splitT 10 (.leaf .Y144_60 70 435 22 1) (.leaf .Y144_60 70 435 22 1)) (.splitB 103 (.splitT 10 (.leaf .Y145_59 70 433 32 1) (.splitB 86 (.leaf .Y145_59 70 433 32 1) (.leaf .Y136_60 70 433 19 2))) (.leaf .Y133_60 0 433 1 48)))),
  (.splitT 0 (.splitB 152 (.leaf .Y141_61 70 434 19 1) (.leaf .Y138_59 0 429 1 36)) (.splitB 93 (.splitT 10 (.leaf .Y145_59 70 437 20 1) (.splitB 61 (.leaf .Y144_60 70 435 22 1) (.leaf .Y145_59 70 433 32 1))) (.leaf .Y133_60 0 433 1 48))),
  (.splitT 0 (.splitB 147 (.leaf .Y141_61 70 433 20 1) (.leaf .Y138_59 0 429 1 36)) (.splitB 82 (.leaf .Y138_60 70 437 26 1) (.leaf .Y133_60 0 433 1 48)))]
private theorem readyslice362_55:Ready 362 364 55 63:=by
  apply ready_batch slice362_55 rfl
  decide +kernel
private def slice362_63:List Tree:=[
  (.splitT 0 (.splitB 142 (.leaf .Y141_61 70 433 20 1) (.leaf .Y138_59 0 429 1 36)) (.splitB 73 (.leaf .Y140_60 70 435 22 1) (.leaf .Y133_60 0 433 1 48))),
  (.splitT 0 (.splitB 137 (.leaf .Y141_61 70 433 20 1) (.leaf .Y138_59 0 429 1 36)) (.splitB 62 (.leaf .Y144_60 70 433 24 1) (.leaf .Y133_60 0 434 1 47))),
  (.splitT 0 (.splitB 131 (.leaf .Y141_61 70 432 21 1) (.leaf .Y138_59 0 427 1 38)) (.leaf .Y123_62 0 435 7 12)),
  (.splitT 0 (.splitB 123 (.leaf .Y144_60 70 436 21 1) (.leaf .Y133_60 0 428 1 53)) (.leaf .Y123_62 0 435 12 7)),
  (.splitT 0 (.splitB 116 (.leaf .Y144_60 70 433 24 1) (.leaf .Y133_60 0 429 1 52)) (.leaf .Y123_62 0 435 21 4)),
  (.splitT 0 (.splitB 108 (.leaf .Y144_60 70 431 26 1) (.leaf .Y133_60 0 428 1 53)) (.leaf .Y123_62 0 435 28 3)),
  (.splitT 0 (.splitB 101 (.leaf .Y144_60 70 431 26 1) (.leaf .Y133_60 0 429 1 52)) (.leaf .Y123_62 0 435 28 3)),
  (.splitT 0 (.splitB 93 (.leaf .Y144_60 70 429 28 1) (.leaf .Y133_60 0 429 1 52)) (.leaf .Y123_62 0 435 42 2)),
  (.splitT 0 (.splitB 75 (.leaf .Y144_60 70 429 28 1) (.leaf .Y123_62 0 430 1 89)) (.leaf .Y123_62 0 434 43 2)),
  (.splitT 0 (.splitB 53 (.leaf .Y144_60 70 429 28 1) (.leaf .Y123_62 0 431 1 88)) (.leaf .Y123_62 0 433 43 2))]
private theorem readyslice362_63:Ready 362 364 63 73:=by
  apply ready_batch slice362_63 rfl
  decide +kernel
private def slice362_73:List Tree:=[
  (.splitT 0 (.splitB 30 (.leaf .Y144_60 70 429 28 1) (.leaf .Y123_62 0 433 1 86)) (.leaf .Y123_62 0 433 43 2)),
  (.splitT 0 (.leaf .Y123_62 0 432 6 15) (.leaf .Y123_62 0 433 43 2)),
  (.splitT 0 (.leaf .Y123_62 0 433 13 7) (.leaf .Y123_62 0 431 44 2)),
  (.splitT 0 (.leaf .Y123_62 0 431 18 5) (.leaf .Y133_60 0 438 43 1)),
  (.splitT 0 (.leaf .Y123_62 0 431 22 4) (.leaf .Y123_62 0 435 84 1)),
  (.splitT 0 (.leaf .Y123_62 0 432 29 3) (.leaf .Y123_62 0 434 85 1)),
  (.splitT 0 (.leaf .Y123_62 0 429 30 3) (.leaf .Y123_62 0 433 86 1)),
  (.splitT 0 (.leaf .Y123_62 0 435 42 2) (.leaf .Y123_62 0 432 87 1)),
  (.splitT 0 (.leaf .Y123_62 0 431 44 2) (.leaf .Y123_62 0 431 88 1)),
  (.splitT 0 (.leaf .Y123_62 0 429 45 2) (.leaf .Y123_62 0 430 89 1)),
  (.splitT 0 (.leaf .Y123_62 0 428 46 2) (.leaf .Y123_62 0 429 90 1)),
  (.splitT 0 (.leaf .Y123_62 0 427 46 2) (.leaf .Y123_62 0 428 91 1)),
  (.splitT 0 (.leaf .Y123_62 0 427 46 2) (.leaf .Y123_62 0 427 92 1)),
  (.splitT 0 (.leaf .Y123_62 0 437 82 1) (.leaf .Y143_58 0 432 40 1)),
  (.splitT 0 (.leaf .Y123_62 0 435 84 1) (.leaf .Y143_58 0 429 43 1)),
  (.splitT 0 (.leaf .Y123_62 0 433 86 1) (.leaf .Y143_58 0 427 45 1)),
  (.splitT 0 (.leaf .Y123_62 0 432 87 1) (.leaf .Y143_58 0 426 46 1)),
  (.splitT 0 (.leaf .Y123_62 0 431 88 1) (.leaf .Y138_58 0 433 39 1)),
  (.splitT 0 (.leaf .Y123_62 0 429 88 1) (.leaf .Y138_58 0 429 43 1)),
  (.splitT 0 (.leaf .Y123_62 0 428 88 1) (.leaf .Y138_58 0 427 45 1)),
  (.splitT 0 (.leaf .Y123_62 0 426 88 1) (.leaf .Y138_58 0 426 46 1)),
  (.splitT 0 (.leaf .Y143_58 0 431 41 1) (.leaf .Y148_57 0 430 51 1)),
  (.splitT 0 (.leaf .Y143_58 0 428 44 1) (.leaf .Y147_57 0 429 52 1)),
  (.splitT 0 (.leaf .Y143_58 0 426 46 1) (.leaf .Y147_57 0 428 53 1)),
  (.splitT 0 (.leaf .Y138_58 0 430 42 1) (.leaf .Y147_57 0 426 55 1)),
  (.splitT 0 (.leaf .Y138_58 0 427 45 1) (.leaf .Y147_57 0 424 57 1)),
  (.splitT 0 (.leaf .Y138_58 0 425 47 1) (.leaf .Y147_57 0 423 58 1)),
  (.splitT 0 (.leaf .Y138_58 0 424 48 1) (.leaf .Y147_57 0 423 58 1)),
  (.splitT 0 (.leaf .Y147_57 0 430 51 1) (.leaf .Y147_57 0 423 58 1)),
  (.splitT 0 (.leaf .Y147_57 0 427 54 1) (.leaf .Y147_57 0 422 59 1)),
  (.splitT 0 (.leaf .Y147_57 0 425 56 1) (.leaf .Y147_57 0 422 59 1)),
  (.splitT 0 (.leaf .Y147_57 0 424 57 1) (.leaf .Y147_57 0 422 59 1)),
  (.splitT 0 (.leaf .Y147_57 0 422 59 1) (.leaf .Y147_57 0 422 59 1)),
  (.splitT 0 (.leaf .Y147_57 0 422 59 1) (.leaf .Y147_57 0 421 60 1)),
  (.splitT 0 (.leaf .Y147_57 0 422 59 1) (.leaf .Y147_57 0 421 60 1)),
  (.splitT 0 (.leaf .Y147_57 0 422 59 1) (.leaf .Y147_57 0 421 60 1)),
  (.splitT 0 (.leaf .Y147_57 0 421 60 1) (.leaf .Y147_57 0 421 60 1)),
  (.splitT 0 (.leaf .Y147_57 0 421 60 1) (.leaf .Y147_57 0 421 60 1)),
  (.splitT 0 (.leaf .Y147_57 0 421 60 1) (.leaf .Y147_57 0 420 61 1)),
  (.splitT 0 (.leaf .Y147_57 0 421 60 1) (.leaf .Y147_57 0 420 61 1)),
  (.splitT 0 (.leaf .Y147_57 0 420 61 1) (.leaf .Y147_57 0 420 61 1)),
  (.splitT 0 (.leaf .Y147_57 0 420 61 1) (.leaf .Y147_57 0 420 61 1)),
  (.splitT 0 (.leaf .Y147_57 0 420 61 1) (.leaf .Y147_57 0 419 62 1)),
  (.splitT 0 (.leaf .Y147_57 0 420 61 1) (.leaf .Y147_57 0 419 62 1)),
  (.splitT 0 (.leaf .Y147_57 0 420 61 1) (.leaf .Y147_57 0 419 62 1)),
  (.splitT 0 (.leaf .Y147_57 0 419 62 1) (.leaf .Y147_57 0 419 62 1)),
  (.splitT 0 (.leaf .Y147_57 0 419 62 1) (.leaf .Y147_57 0 419 62 1)),
  (.splitT 0 (.leaf .Y147_57 0 419 62 1) (.leaf .Y147_57 0 418 63 1)),
  (.splitT 0 (.leaf .Y147_57 0 419 61 1) (.leaf .Y147_57 0 418 62 1)),
  (.splitT 0 (.leaf .Y147_57 0 419 60 1) (.leaf .Y147_57 0 418 61 1)),
  (.splitT 0 (.leaf .Y147_57 0 418 60 1) (.leaf .Y147_57 0 418 60 1)),
  (.splitT 0 (.leaf .Y147_57 0 418 59 1) (.leaf .Y147_57 0 418 59 1)),
  (.splitT 0 (.leaf .Y147_57 0 418 58 1) (.leaf .Y147_57 0 417 59 1)),
  (.splitT 0 (.leaf .Y147_57 0 418 57 1) (.leaf .Y147_57 0 417 58 1)),
  (.splitT 0 (.leaf .Y147_57 0 418 56 1) (.leaf .Y147_57 0 417 57 1)),
  (.splitT 0 (.leaf .Y147_57 0 417 56 1) (.leaf .Y147_57 0 417 56 1)),
  (.splitT 0 (.leaf .Y147_57 0 417 55 1) (.leaf .Y147_57 0 417 55 1)),
  (.splitT 0 (.leaf .Y147_57 0 417 55 1) (.leaf .Y147_57 0 417 55 1)),
  (.splitT 0 (.leaf .Y147_57 0 417 54 1) (.leaf .Y147_57 0 416 55 1)),
  (.splitT 0 (.leaf .Y147_57 0 417 53 1) (.leaf .Y147_57 0 416 54 1)),
  (.splitT 0 (.leaf .Y147_57 0 417 52 1) (.leaf .Y147_57 0 416 53 1)),
  (.splitT 0 (.leaf .Y147_57 0 416 52 1) (.leaf .Y147_57 0 416 52 1)),
  (.splitT 0 (.leaf .Y147_57 0 416 52 1) (.leaf .Y147_57 0 416 52 1)),
  (.splitT 0 (.leaf .Y147_57 0 416 51 1) (.leaf .Y147_57 0 415 52 1)),
  (.splitT 0 (.leaf .Y147_57 0 416 50 1) (.leaf .Y147_57 0 415 51 1)),
  (.splitT 0 (.leaf .Y147_57 0 416 49 1) (.leaf .Y147_57 0 415 50 1)),
  (.splitT 0 (.leaf .Y147_57 0 416 49 1) (.leaf .Y147_57 0 415 50 1)),
  (.splitT 0 (.leaf .Y147_57 0 415 49 1) (.leaf .Y147_57 0 415 49 1)),
  (.splitT 0 (.leaf .Y147_57 0 415 48 1) (.leaf .Y147_57 0 415 48 1)),
  (.splitT 0 (.leaf .Y147_57 0 415 48 1) (.leaf .Y147_57 0 414 49 1)),
  (.splitT 0 (.leaf .Y147_57 0 415 47 1) (.leaf .Y147_57 0 414 48 1)),
  (.splitT 0 (.leaf .Y147_57 0 415 46 1) (.leaf .Y147_57 0 414 47 1)),
  (.splitT 0 (.leaf .Y147_57 0 415 46 1) (.leaf .Y147_57 0 414 47 1)),
  (.splitT 0 (.leaf .Y147_57 0 414 46 1) (.leaf .Y147_57 0 414 46 1)),
  (.splitT 0 (.leaf .Y147_57 0 414 45 1) (.leaf .Y147_57 0 414 45 1)),
  (.splitT 0 (.leaf .Y147_57 0 414 45 1) (.leaf .Y147_57 0 413 46 1)),
  (.splitT 0 (.leaf .Y147_57 0 414 44 1) (.leaf .Y147_57 0 413 45 1)),
  (.splitT 0 (.leaf .Y147_57 0 414 43 1) (.leaf .Y147_57 0 413 44 1)),
  (.splitT 0 (.leaf .Y147_57 0 414 43 1) (.leaf .Y147_57 0 413 44 1)),
  (.splitT 0 (.leaf .Y147_57 0 413 43 1) (.leaf .Y147_57 0 413 43 1)),
  (.splitT 0 (.leaf .Y147_57 0 413 42 1) (.leaf .Y147_57 0 413 42 1)),
  (.splitT 0 (.leaf .Y147_57 0 413 42 1) (.leaf .Y147_57 0 413 42 1)),
  (.splitT 0 (.leaf .Y147_57 0 413 41 1) (.leaf .Y147_57 0 412 42 1)),
  (.splitT 0 (.leaf .Y147_57 0 413 41 1) (.leaf .Y147_57 0 412 42 1)),
  (.splitT 0 (.leaf .Y147_57 0 413 40 1) (.leaf .Y147_57 0 412 41 1)),
  (.splitT 0 (.leaf .Y147_57 0 413 40 1) (.leaf .Y147_57 0 412 41 1)),
  (.splitT 0 (.leaf .Y147_57 0 412 40 1) (.leaf .Y147_57 0 412 40 1)),
  (.splitT 0 (.leaf .Y147_57 0 412 40 1) (.leaf .Y147_57 0 412 40 1)),
  (.splitT 0 (.leaf .Y147_57 0 412 39 1) (.leaf .Y147_57 0 412 39 1))]
private theorem readyslice362_73:Ready 362 364 73 162:=by
  apply ready_batch slice362_73 rfl
  decide +kernel

theorem ready362:Ready 362 364 0 162:=
  (ready_append readyslice362_0 (ready_append readyslice362_31 (ready_append readyslice362_39 (ready_append readyslice362_47 (ready_append readyslice362_55 (ready_append readyslice362_63 readyslice362_73))))))

end Koala6979.Pass86
