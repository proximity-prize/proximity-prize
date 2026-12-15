import ProximityPrize.SubmissionLower.Arithmetic86

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace Koala6979.Pass86
private def slice365_0:List Tree:=[
  (.leaf .Y147_57 0 421 43 1),
  (.leaf .Y147_57 0 422 43 1),
  (.leaf .Y147_57 0 423 43 1),
  (.splitT 0 (.leaf .Y147_57 0 424 44 1) (.leaf .Y147_57 0 424 44 1)),
  (.splitT 0 (.leaf .Y147_57 0 425 45 1) (.leaf .Y147_57 0 425 45 1)),
  (.splitT 0 (.leaf .Y147_57 0 426 45 1) (.leaf .Y147_57 0 426 45 1)),
  (.splitT 0 (.leaf .Y147_57 0 428 45 1) (.leaf .Y147_57 0 428 45 1)),
  (.splitT 0 (.leaf .Y147_57 0 429 46 1) (.leaf .Y147_57 0 429 46 1)),
  (.splitT 0 (.leaf .Y147_57 0 430 47 1) (.leaf .Y147_57 0 430 47 1)),
  (.splitT 0 (.leaf .Y147_57 0 432 46 1) (.leaf .Y147_57 0 432 46 1)),
  (.splitT 0 (.leaf .Y147_57 0 433 47 1) (.leaf .Y147_57 0 433 47 1)),
  (.splitT 0 (.leaf .Y147_57 0 434 47 1) (.leaf .Y147_57 0 434 47 1)),
  (.splitT 0 (.leaf .Y147_57 0 435 46 1) (.leaf .Y147_57 0 434 47 1)),
  (.splitT 0 (.leaf .Y148_57 0 434 47 1) (.leaf .Y147_57 0 434 47 1)),
  (.splitT 0 (.splitB 266 (.leaf .Y145_59 67 439 26 1) (.leaf .Y150_57 0 428 3 18)) (.leaf .Y147_57 0 434 47 1)),
  (.splitT 0 (.splitB 264 (.leaf .Y145_59 67 439 26 1) (.leaf .Y150_57 0 429 1 52)) (.leaf .Y147_57 0 434 47 1)),
  (.splitT 0 (.splitB 263 (.leaf .Y145_59 67 439 26 1) (.leaf .Y150_57 0 427 2 27)) (.leaf .Y147_57 0 434 47 1)),
  (.splitT 0 (.splitB 262 (.leaf .Y145_59 67 439 26 1) (.leaf .Y150_57 0 429 2 26)) (.leaf .Y145_58 0 439 33 1)),
  (.splitT 0 (.splitB 260 (.leaf .Y145_59 67 439 26 1) (.leaf .Y150_57 0 428 1 53)) (.leaf .Y145_58 0 439 33 1)),
  (.splitT 0 (.splitB 259 (.leaf .Y145_59 67 439 26 1) (.leaf .Y150_57 0 427 2 27)) (.leaf .Y145_58 0 439 33 1)),
  (.splitT 0 (.splitB 258 (.leaf .Y145_59 67 439 26 1) (.leaf .Y150_57 0 429 2 26)) (.leaf .Y145_58 0 439 33 1)),
  (.splitT 0 (.splitB 256 (.leaf .Y145_59 67 439 26 1) (.leaf .Y150_57 0 428 1 53)) (.leaf .Y145_58 0 439 33 1)),
  (.splitT 0 (.splitB 255 (.leaf .Y145_59 67 439 26 1) (.leaf .Y150_57 0 427 2 27)) (.leaf .Y145_58 0 439 33 1)),
  (.splitT 0 (.splitB 253 (.leaf .Y145_59 67 439 26 1) (.leaf .Y150_57 0 428 1 53)) (.leaf .Y145_58 0 439 33 1)),
  (.splitT 0 (.splitB 252 (.leaf .Y145_59 67 440 25 1) (.leaf .Y150_57 0 427 2 27)) (.leaf .Y145_58 0 439 17 2)),
  (.splitT 0 (.splitB 250 (.leaf .Y144_60 67 437 20 1) (.leaf .Y150_57 0 426 2 28)) (.leaf .Y145_58 0 439 17 2)),
  (.splitT 0 (.splitB 248 (.leaf .Y144_60 67 437 20 1) (.leaf .Y150_57 0 426 1 55)) (.leaf .Y145_58 0 439 11 3)),
  (.splitT 0 (.splitB 247 (.leaf .Y144_60 67 437 20 1) (.leaf .Y150_57 0 426 2 28)) (.leaf .Y145_58 0 439 9 4)),
  (.splitT 0 (.splitB 245 (.leaf .Y144_60 67 437 20 1) (.leaf .Y150_57 0 427 1 54)) (.leaf .Y145_58 0 439 1 33))]
private theorem readyslice365_0:Ready 365 367 0 29:=by
  apply ready_batch slice365_0 rfl
  decide +kernel
private def slice365_29:List Tree:=[
  (.splitT 0 (.splitB 243 (.leaf .Y144_60 67 437 20 1) (.leaf .Y150_57 0 427 1 54)) (.splitB 193 (.leaf .Y145_59 67 439 26 1) (.leaf .Y145_58 0 439 2 17))),
  (.splitT 0 (.splitB 241 (.leaf .Y144_60 67 437 20 1) (.leaf .Y150_57 0 426 1 55)) (.splitB 191 (.leaf .Y145_59 67 439 26 1) (.leaf .Y145_58 0 439 1 33))),
  (.splitT 0 (.splitB 239 (.leaf .Y144_60 67 437 20 1) (.leaf .Y145_58 0 435 19 2)) (.splitB 190 (.leaf .Y145_59 67 439 26 1) (.leaf .Y145_58 0 439 2 17))),
  (.splitT 0 (.splitB 236 (.leaf .Y144_60 67 437 20 1) (.leaf .Y145_58 0 435 19 2)) (.splitB 188 (.leaf .Y145_59 67 439 26 1) (.leaf .Y145_58 0 439 1 33))),
  (.splitT 0 (.splitB 231 (.leaf .Y144_60 67 437 20 1) (.leaf .Y145_58 0 435 6 7)) (.splitB 187 (.leaf .Y145_59 67 439 26 1) (.leaf .Y145_58 0 439 2 17))),
  (.splitT 0 (.splitB 228 (.leaf .Y144_60 67 437 20 1) (.leaf .Y145_58 0 436 5 8)) (.splitB 185 (.leaf .Y145_59 67 439 26 1) (.leaf .Y145_58 0 439 1 33))),
  (.splitT 0 (.splitB 225 (.leaf .Y144_60 67 437 20 1) (.leaf .Y145_58 0 435 4 10)) (.splitB 184 (.leaf .Y142_61 67 450 13 0) (.leaf .Y145_58 0 438 2 17))),
  (.splitT 0 (.splitB 222 (.leaf .Y144_60 67 438 19 1) (.leaf .Y145_58 0 435 2 19)) (.splitB 182 (.leaf .Y142_61 67 450 13 0) (.leaf .Y145_58 0 439 1 33))),
  (.splitT 0 (.splitB 219 (.leaf .Y144_60 67 439 18 1) (.leaf .Y145_58 0 434 1 38)) (.splitB 180 (.leaf .Y142_61 67 450 13 0) (.leaf .Y145_58 0 439 1 33))),
  (.splitT 0 (.splitB 217 (.leaf .Y144_60 67 440 17 1) (.leaf .Y145_58 0 435 1 37)) (.splitB 178 (.leaf .Y142_61 67 450 13 0) (.leaf .Y145_58 0 438 1 34))),
  (.splitT 0 (.splitB 215 (.leaf .Y141_61 67 436 17 1) (.leaf .Y145_58 0 435 1 37)) (.splitB 176 (.leaf .Y142_61 67 450 13 0) (.leaf .Y145_58 0 438 1 34))),
  (.splitT 0 (.splitB 213 (.leaf .Y141_61 67 437 16 1) (.leaf .Y145_58 0 434 1 38)) (.splitB 174 (.leaf .Y142_61 67 450 13 0) (.leaf .Y145_58 0 438 1 34)))]
private theorem readyslice365_29:Ready 365 367 29 41:=by
  apply ready_batch slice365_29 rfl
  decide +kernel
private def slice365_41:List Tree:=[
  (.splitT 0 (.splitB 211 (.leaf .Y141_61 67 437 16 1) (.leaf .Y145_58 0 433 1 39)) (.splitB 172 (.leaf .Y142_61 67 450 13 0) (.leaf .Y145_58 0 438 1 34))),
  (.splitT 0 (.splitB 209 (.leaf .Y141_61 67 437 16 1) (.leaf .Y145_58 0 433 1 39)) (.splitB 170 (.leaf .Y144_60 67 439 18 1) (.leaf .Y145_58 0 436 2 18))),
  (.splitT 0 (.splitB 207 (.leaf .Y142_61 67 450 13 0) (.leaf .Y145_58 0 433 1 39)) (.splitB 167 (.leaf .Y144_60 67 439 18 1) (.leaf .Y145_58 0 436 1 36))),
  (.splitT 0 (.splitB 205 (.leaf .Y142_61 67 450 13 0) (.leaf .Y145_58 0 433 1 39)) (.splitB 165 (.leaf .Y144_60 67 439 18 1) (.leaf .Y145_58 0 437 1 35))),
  (.splitT 0 (.splitB 203 (.leaf .Y142_61 67 450 13 0) (.leaf .Y145_58 0 433 1 39)) (.splitB 163 (.splitT 8 (.leaf .Y144_60 67 439 18 1) (.splitB 136 (.leaf .Y142_61 67 450 13 0) (.leaf .Y145_59 67 437 28 1))) (.leaf .Y145_58 0 436 2 18))),
  (.splitT 0 (.splitB 201 (.leaf .Y142_61 67 450 13 0) (.leaf .Y145_58 0 433 1 39)) (.splitB 160 (.splitT 8 (.leaf .Y144_60 67 439 18 1) (.splitB 132 (.leaf .Y142_61 67 450 13 0) (.leaf .Y145_59 67 436 29 1))) (.leaf .Y145_58 0 436 1 36))),
  (.splitT 0 (.splitB 199 (.leaf .Y141_61 67 437 16 1) (.leaf .Y145_58 0 432 2 20)) (.splitB 157 (.splitT 8 (.leaf .Y142_60 67 439 18 1) (.splitB 128 (.leaf .Y142_61 67 450 13 0) (.leaf .Y145_59 67 437 28 1))) (.leaf .Y145_58 0 435 1 37))),
  (.splitT 0 (.splitB 196 (.leaf .Y141_61 67 437 16 1) (.leaf .Y145_58 0 431 1 41)) (.splitB 155 (.splitT 8 (.leaf .Y141_60 67 439 18 1) (.splitB 125 (.leaf .Y144_60 67 439 18 1) (.leaf .Y145_59 67 435 30 1))) (.leaf .Y145_58 0 435 2 19))),
  (.splitT 0 (.splitB 194 (.leaf .Y141_61 67 437 16 1) (.leaf .Y145_58 0 432 1 40)) (.splitB 152 (.splitT 8 (.leaf .Y140_60 67 443 14 1) (.splitB 121 (.leaf .Y144_60 67 439 18 1) (.leaf .Y145_59 67 435 30 1))) (.leaf .Y145_58 0 435 1 37))),
  (.splitT 0 (.splitB 191 (.leaf .Y141_61 67 437 16 1) (.leaf .Y145_58 0 431 1 41)) (.splitB 117 (.splitT 8 (.leaf .Y142_61 67 450 13 0) (.leaf .Y142_61 67 450 13 0)) (.splitB 149 (.splitT 8 (.leaf .Y145_59 67 435 30 1) (.leaf .Y145_59 67 435 30 1)) (.leaf .Y145_58 0 435 1 37))))]
private theorem readyslice365_41:Ready 365 367 41 51:=by
  apply ready_batch slice365_41 rfl
  decide +kernel
private def slice365_51:List Tree:=[
  (.splitT 0 (.splitB 189 (.leaf .Y141_61 67 437 16 1) (.leaf .Y145_58 0 432 1 40)) (.splitB 113 (.splitT 9 (.leaf .Y142_61 67 450 13 0) (.leaf .Y144_60 67 439 18 1)) (.splitB 146 (.splitT 9 (.leaf .Y145_59 67 435 30 1) (.splitB 130 (.leaf .Y145_59 67 435 30 1) (.leaf .Y139_60 67 433 27 1))) (.leaf .Y145_58 0 435 1 37)))),
  (.splitT 0 (.splitB 186 (.leaf .Y141_61 67 437 16 1) (.leaf .Y145_58 0 431 1 41)) (.splitB 109 (.splitT 9 (.leaf .Y142_61 67 450 13 0) (.leaf .Y144_60 67 439 18 1)) (.splitB 143 (.splitT 9 (.leaf .Y145_59 67 435 30 1) (.splitB 126 (.leaf .Y145_59 67 435 30 1) (.leaf .Y145_59 67 433 32 1))) (.leaf .Y145_58 0 434 1 38)))),
  (.splitT 0 (.splitB 184 (.leaf .Y141_61 67 436 17 1) (.leaf .Y145_58 0 430 2 21)) (.splitB 105 (.splitT 9 (.leaf .Y142_61 67 450 13 0) (.leaf .Y144_60 67 439 18 1)) (.splitB 140 (.splitT 9 (.leaf .Y145_59 67 435 30 1) (.leaf .Y143_59 67 435 10 3)) (.leaf .Y145_58 0 435 1 37)))),
  (.splitT 0 (.splitB 181 (.leaf .Y141_61 67 436 17 1) (.leaf .Y145_58 0 431 1 41)) (.splitB 101 (.splitT 9 (.leaf .Y142_61 67 450 13 0) (.leaf .Y144_60 67 439 18 1)) (.splitB 137 (.splitT 9 (.leaf .Y145_59 67 435 30 1) (.splitB 119 (.leaf .Y145_59 67 435 30 1) (.leaf .Y141_59 67 435 2 15))) (.leaf .Y145_58 0 435 1 37)))),
  (.splitT 0 (.splitB 178 (.leaf .Y141_61 67 436 17 1) (.leaf .Y145_58 0 431 1 41)) (.splitB 97 (.splitT 9 (.leaf .Y142_61 67 450 13 0) (.leaf .Y144_60 67 437 20 1)) (.splitB 134 (.splitT 9 (.leaf .Y145_59 67 435 30 1) (.splitB 116 (.leaf .Y145_59 67 435 30 1) (.leaf .Y148_58 67 431 7 6))) (.leaf .Y145_58 0 433 2 20)))),
  (.splitT 0 (.splitB 175 (.leaf .Y141_61 67 436 17 1) (.leaf .Y145_58 0 431 1 41)) (.splitB 92 (.splitT 9 (.leaf .Y142_61 67 450 13 0) (.leaf .Y144_60 67 437 20 1)) (.splitB 130 (.splitT 9 (.leaf .Y145_59 67 435 30 1) (.splitB 111 (.leaf .Y145_59 67 435 30 1) (.leaf .Y143_59 67 440 25 1))) (.leaf .Y145_58 0 434 1 38)))),
  (.splitT 0 (.splitB 172 (.leaf .Y141_61 67 436 17 1) (.leaf .Y145_58 0 431 1 41)) (.splitB 88 (.splitT 10 (.leaf .Y142_61 67 450 13 0) (.leaf .Y144_60 67 437 20 1)) (.splitB 127 (.splitT 10 (.leaf .Y138_60 67 438 25 1) (.splitB 108 (.leaf .Y145_59 67 435 30 1) (.splitB 118 (.leaf .Y143_59 67 439 26 1) (.leaf .Y136_60 67 433 13 3)))) (.leaf .Y145_58 0 434 1 38)))),
  (.splitT 0 (.splitB 169 (.leaf .Y141_61 67 436 17 1) (.leaf .Y145_58 0 431 1 41)) (.splitB 84 (.splitT 10 (.leaf .Y142_61 67 450 13 0) (.leaf .Y144_60 67 437 20 1)) (.splitB 123 (.splitT 10 (.leaf .Y138_60 67 437 26 1) (.splitB 104 (.leaf .Y145_59 67 435 30 1) (.leaf .Y141_59 67 434 7 5))) (.leaf .Y145_58 0 433 1 39))))]
private theorem readyslice365_51:Ready 365 367 51 59:=by
  apply ready_batch slice365_51 rfl
  decide +kernel
private def slice365_59:List Tree:=[
  (.splitT 0 (.splitB 166 (.leaf .Y141_61 67 436 17 1) (.leaf .Y145_58 0 431 1 41)) (.splitB 79 (.splitT 10 (.leaf .Y142_61 67 450 13 0) (.leaf .Y142_61 67 450 13 0)) (.splitB 119 (.splitT 10 (.leaf .Y138_60 67 437 26 1) (.splitB 99 (.leaf .Y145_59 67 435 30 1) (.leaf .Y136_60 67 434 12 3))) (.leaf .Y139_59 0 433 1 32)))),
  (.splitT 0 (.splitB 163 (.leaf .Y141_61 67 436 17 1) (.leaf .Y145_58 0 429 2 22)) (.splitB 74 (.splitT 10 (.leaf .Y142_61 67 450 13 0) (.leaf .Y142_61 67 450 13 0)) (.splitB 114 (.splitT 10 (.leaf .Y138_60 67 436 27 1) (.splitB 94 (.leaf .Y145_59 67 435 30 1) (.splitB 104 (.leaf .Y145_59 67 433 32 1) (.leaf .Y141_59 67 435 15 2)))) (.leaf .Y139_59 0 433 1 32)))),
  (.splitT 0 (.splitB 159 (.leaf .Y141_61 67 436 17 1) (.leaf .Y145_58 0 429 1 43)) (.splitB 68 (.splitT 10 (.leaf .Y142_61 67 450 13 0) (.leaf .Y142_61 67 450 13 0)) (.splitB 106 (.splitT 10 (.leaf .Y145_59 67 435 22 1) (.splitB 87 (.leaf .Y145_59 67 436 29 1) (.leaf .Y143_59 67 433 16 2))) (.leaf .Y134_60 0 434 1 43)))),
  (.splitT 0 (.splitB 156 (.leaf .Y141_61 67 436 17 1) (.leaf .Y145_58 0 430 1 42)) (.splitB 96 (.splitT 10 (.leaf .Y138_60 67 441 21 1) (.splitB 60 (.leaf .Y144_60 67 437 20 1) (.leaf .Y145_59 67 437 28 1))) (.leaf .Y134_60 0 433 1 44))),
  (.splitT 0 (.splitB 152 (.leaf .Y141_61 67 435 18 1) (.leaf .Y145_58 0 429 1 43)) (.splitB 88 (.splitT 11 (.leaf .Y140_60 67 439 16 1) (.splitB 54 (.leaf .Y144_60 67 437 20 1) (.leaf .Y145_59 67 437 28 1))) (.leaf .Y134_60 0 435 1 42))),
  (.splitT 0 (.splitB 149 (.leaf .Y141_61 67 435 18 1) (.leaf .Y145_58 0 430 1 42)) (.splitB 75 (.leaf .Y140_60 67 437 20 1) (.leaf .Y129_61 0 435 1 60))),
  (.splitT 0 (.splitB 145 (.leaf .Y141_61 67 434 19 1) (.leaf .Y139_59 0 430 1 35)) (.splitB 50 (.leaf .Y144_60 67 435 22 1) (.leaf .Y129_61 0 437 1 58))),
  (.splitT 0 (.splitB 139 (.leaf .Y141_61 67 434 19 1) (.leaf .Y134_60 0 429 1 48)) (.leaf .Y124_62 0 435 4 20))]
private theorem readyslice365_59:Ready 365 367 59 67:=by
  apply ready_batch slice365_59 rfl
  decide +kernel
private def slice365_67:List Tree:=[
  (.splitT 0 (.splitB 132 (.leaf .Y141_61 67 433 20 1) (.leaf .Y134_60 0 429 1 48)) (.leaf .Y124_62 0 435 12 7)),
  (.splitT 0 (.splitB 125 (.leaf .Y141_61 67 432 21 1) (.leaf .Y134_60 0 429 1 48)) (.leaf .Y124_62 0 435 20 4)),
  (.splitT 0 (.splitB 118 (.leaf .Y144_60 67 436 21 1) (.leaf .Y134_60 0 429 1 48)) (.leaf .Y129_61 0 438 19 3)),
  (.splitT 0 (.splitB 111 (.leaf .Y144_60 67 433 24 1) (.leaf .Y134_60 0 430 1 47)) (.leaf .Y129_61 0 439 28 2)),
  (.splitT 0 (.splitB 100 (.leaf .Y144_60 67 431 26 1) (.leaf .Y129_61 0 430 1 65)) (.leaf .Y124_62 0 435 40 2)),
  (.splitT 0 (.splitB 88 (.leaf .Y144_60 67 431 26 1) (.leaf .Y129_61 0 430 1 65)) (.leaf .Y124_62 0 435 40 2)),
  (.splitT 0 (.splitB 73 (.leaf .Y144_60 67 431 26 1) (.leaf .Y124_62 0 431 1 84)) (.leaf .Y134_60 0 437 20 2)),
  (.splitT 0 (.splitB 50 (.leaf .Y144_60 67 430 27 1) (.leaf .Y124_62 0 433 1 82)) (.leaf .Y129_61 0 440 55 1)),
  (.splitT 0 (.leaf .Y124_62 0 434 1 81) (.leaf .Y129_61 0 439 56 1)),
  (.splitT 0 (.leaf .Y124_62 0 433 8 11) (.leaf .Y129_61 0 437 58 1)),
  (.splitT 0 (.leaf .Y124_62 0 434 14 6) (.leaf .Y134_60 0 439 38 1)),
  (.splitT 0 (.leaf .Y124_62 0 435 20 4) (.leaf .Y134_60 0 436 41 1)),
  (.splitT 0 (.leaf .Y124_62 0 431 21 4) (.leaf .Y134_60 0 434 43 1)),
  (.splitT 0 (.leaf .Y124_62 0 432 28 3) (.leaf .Y133_60 0 438 43 1)),
  (.splitT 0 (.leaf .Y123_62 0 435 28 3) (.leaf .Y123_62 0 435 84 1)),
  (.splitT 0 (.leaf .Y124_62 0 434 41 2) (.leaf .Y123_62 0 434 85 1)),
  (.splitT 0 (.leaf .Y123_62 0 437 41 2) (.leaf .Y123_62 0 433 86 1)),
  (.splitT 0 (.leaf .Y123_62 0 433 43 2) (.leaf .Y123_62 0 432 87 1)),
  (.splitT 0 (.leaf .Y123_62 0 431 44 2) (.leaf .Y123_62 0 431 88 1)),
  (.splitT 0 (.leaf .Y123_62 0 429 45 2) (.leaf .Y123_62 0 430 89 1))]
private theorem readyslice365_67:Ready 365 367 67 87:=by
  apply ready_batch slice365_67 rfl
  decide +kernel
private def slice365_87:List Tree:=[
  (.splitT 0 (.leaf .Y124_62 0 439 76 1) (.leaf .Y123_62 0 429 90 1)),
  (.splitT 0 (.leaf .Y124_62 0 437 78 1) (.leaf .Y145_58 0 433 39 1)),
  (.splitT 0 (.leaf .Y123_62 0 439 80 1) (.leaf .Y145_58 0 431 41 1)),
  (.splitT 0 (.leaf .Y123_62 0 437 82 1) (.leaf .Y145_58 0 429 43 1)),
  (.splitT 0 (.leaf .Y123_62 0 435 84 1) (.leaf .Y145_58 0 427 45 1)),
  (.splitT 0 (.leaf .Y123_62 0 433 86 1) (.leaf .Y145_58 0 427 45 1)),
  (.splitT 0 (.leaf .Y123_62 0 432 85 1) (.leaf .Y145_58 0 426 46 1)),
  (.splitT 0 (.leaf .Y123_62 0 430 86 1) (.leaf .Y145_58 0 426 46 1)),
  (.splitT 0 (.leaf .Y123_62 0 429 85 1) (.leaf .Y145_58 0 425 47 1)),
  (.splitT 0 (.leaf .Y123_62 0 428 85 1) (.leaf .Y145_58 0 425 47 1)),
  (.splitT 0 (.leaf .Y145_58 0 432 40 1) (.leaf .Y145_58 0 425 47 1)),
  (.splitT 0 (.leaf .Y145_58 0 429 43 1) (.leaf .Y145_58 0 425 47 1)),
  (.splitT 0 (.leaf .Y145_58 0 427 45 1) (.leaf .Y147_57 0 432 49 1)),
  (.splitT 0 (.leaf .Y145_58 0 425 47 1) (.leaf .Y147_57 0 429 52 1)),
  (.splitT 0 (.leaf .Y145_58 0 425 47 1) (.leaf .Y147_57 0 428 53 1)),
  (.splitT 0 (.leaf .Y145_58 0 424 48 1) (.leaf .Y147_57 0 426 55 1)),
  (.splitT 0 (.leaf .Y145_58 0 424 48 1) (.leaf .Y147_57 0 425 56 1)),
  (.splitT 0 (.leaf .Y145_58 0 423 49 1) (.leaf .Y147_57 0 424 57 1)),
  (.splitT 0 (.leaf .Y145_58 0 423 49 1) (.leaf .Y147_57 0 424 57 1)),
  (.splitT 0 (.leaf .Y147_57 0 429 52 1) (.leaf .Y147_57 0 424 57 1)),
  (.splitT 0 (.leaf .Y147_57 0 427 54 1) (.leaf .Y147_57 0 424 57 1)),
  (.splitT 0 (.leaf .Y147_57 0 426 55 1) (.leaf .Y147_57 0 423 58 1)),
  (.splitT 0 (.leaf .Y147_57 0 424 57 1) (.leaf .Y147_57 0 423 58 1)),
  (.splitT 0 (.leaf .Y147_57 0 423 58 1) (.leaf .Y147_57 0 423 58 1)),
  (.splitT 0 (.leaf .Y147_57 0 423 58 1) (.leaf .Y147_57 0 423 58 1)),
  (.splitT 0 (.leaf .Y147_57 0 423 58 1) (.leaf .Y147_57 0 422 59 1)),
  (.splitT 0 (.leaf .Y147_57 0 423 58 1) (.leaf .Y147_57 0 422 59 1)),
  (.splitT 0 (.leaf .Y147_57 0 423 58 1) (.leaf .Y147_57 0 422 59 1)),
  (.splitT 0 (.leaf .Y147_57 0 422 59 1) (.leaf .Y147_57 0 422 59 1)),
  (.splitT 0 (.leaf .Y147_57 0 422 59 1) (.leaf .Y147_57 0 422 59 1)),
  (.splitT 0 (.leaf .Y147_57 0 422 59 1) (.leaf .Y147_57 0 421 60 1)),
  (.splitT 0 (.leaf .Y147_57 0 422 59 1) (.leaf .Y147_57 0 421 60 1)),
  (.splitT 0 (.leaf .Y147_57 0 422 59 1) (.leaf .Y147_57 0 421 60 1)),
  (.splitT 0 (.leaf .Y147_57 0 421 60 1) (.leaf .Y147_57 0 421 60 1)),
  (.splitT 0 (.leaf .Y147_57 0 421 60 1) (.leaf .Y147_57 0 421 60 1)),
  (.splitT 0 (.leaf .Y147_57 0 421 60 1) (.leaf .Y147_57 0 420 61 1)),
  (.splitT 0 (.leaf .Y147_57 0 421 60 1) (.leaf .Y147_57 0 420 61 1)),
  (.splitT 0 (.leaf .Y147_57 0 421 59 1) (.leaf .Y147_57 0 420 60 1)),
  (.splitT 0 (.leaf .Y147_57 0 420 59 1) (.leaf .Y147_57 0 420 59 1)),
  (.splitT 0 (.leaf .Y147_57 0 420 58 1) (.leaf .Y147_57 0 420 58 1)),
  (.splitT 0 (.leaf .Y147_57 0 420 57 1) (.leaf .Y147_57 0 419 58 1)),
  (.splitT 0 (.leaf .Y147_57 0 420 56 1) (.leaf .Y147_57 0 419 57 1)),
  (.splitT 0 (.leaf .Y147_57 0 420 55 1) (.leaf .Y147_57 0 419 56 1)),
  (.splitT 0 (.leaf .Y147_57 0 419 56 1) (.leaf .Y147_57 0 419 56 1)),
  (.splitT 0 (.leaf .Y147_57 0 419 55 1) (.leaf .Y147_57 0 419 55 1)),
  (.splitT 0 (.leaf .Y147_57 0 419 54 1) (.leaf .Y147_57 0 419 54 1)),
  (.splitT 0 (.leaf .Y147_57 0 419 53 1) (.leaf .Y147_57 0 418 54 1)),
  (.splitT 0 (.leaf .Y147_57 0 419 52 1) (.leaf .Y147_57 0 418 53 1)),
  (.splitT 0 (.leaf .Y147_57 0 419 52 1) (.leaf .Y147_57 0 418 53 1)),
  (.splitT 0 (.leaf .Y147_57 0 418 52 1) (.leaf .Y147_57 0 418 52 1)),
  (.splitT 0 (.leaf .Y147_57 0 418 51 1) (.leaf .Y147_57 0 418 51 1)),
  (.splitT 0 (.leaf .Y147_57 0 418 50 1) (.leaf .Y147_57 0 418 50 1)),
  (.splitT 0 (.leaf .Y147_57 0 418 50 1) (.leaf .Y147_57 0 417 51 1)),
  (.splitT 0 (.leaf .Y147_57 0 418 49 1) (.leaf .Y147_57 0 417 50 1)),
  (.splitT 0 (.leaf .Y147_57 0 418 48 1) (.leaf .Y147_57 0 417 49 1)),
  (.splitT 0 (.leaf .Y147_57 0 417 49 1) (.leaf .Y147_57 0 417 49 1)),
  (.splitT 0 (.leaf .Y147_57 0 417 48 1) (.leaf .Y147_57 0 417 48 1)),
  (.splitT 0 (.leaf .Y147_57 0 417 47 1) (.leaf .Y147_57 0 417 47 1)),
  (.splitT 0 (.leaf .Y147_57 0 417 47 1) (.leaf .Y147_57 0 416 48 1)),
  (.splitT 0 (.leaf .Y147_57 0 417 46 1) (.leaf .Y147_57 0 416 47 1)),
  (.splitT 0 (.leaf .Y147_57 0 417 45 1) (.leaf .Y147_57 0 416 46 1)),
  (.splitT 0 (.leaf .Y147_57 0 417 45 1) (.leaf .Y147_57 0 416 46 1)),
  (.splitT 0 (.leaf .Y147_57 0 416 45 1) (.leaf .Y147_57 0 416 45 1)),
  (.splitT 0 (.leaf .Y147_57 0 416 44 1) (.leaf .Y147_57 0 416 44 1)),
  (.splitT 0 (.leaf .Y147_57 0 416 44 1) (.leaf .Y147_57 0 416 44 1)),
  (.splitT 0 (.leaf .Y147_57 0 416 43 1) (.leaf .Y147_57 0 415 44 1)),
  (.splitT 0 (.leaf .Y147_57 0 416 42 1) (.leaf .Y147_57 0 415 43 1)),
  (.splitT 0 (.leaf .Y147_57 0 416 42 1) (.leaf .Y147_57 0 415 43 1)),
  (.splitT 0 (.leaf .Y147_57 0 416 41 1) (.leaf .Y147_57 0 415 42 1)),
  (.splitT 0 (.leaf .Y147_57 0 415 42 1) (.leaf .Y147_57 0 415 42 1)),
  (.splitT 0 (.leaf .Y147_57 0 415 41 1) (.leaf .Y147_57 0 415 41 1)),
  (.splitT 0 (.leaf .Y147_57 0 415 41 1) (.leaf .Y147_57 0 415 41 1)),
  (.splitT 0 (.leaf .Y147_57 0 415 40 1) (.leaf .Y147_57 0 414 41 1)),
  (.splitT 0 (.leaf .Y147_57 0 415 40 1) (.leaf .Y147_57 0 414 41 1)),
  (.splitT 0 (.leaf .Y147_57 0 415 39 1) (.leaf .Y147_57 0 414 40 1)),
  (.splitT 0 (.leaf .Y147_57 0 414 39 1) (.leaf .Y147_57 0 414 39 1)),
  (.splitT 0 (.leaf .Y147_57 0 414 39 1) (.leaf .Y147_57 0 414 39 1)),
  (.splitT 0 (.leaf .Y147_57 0 414 38 1) (.leaf .Y147_57 0 414 38 1)),
  (.splitT 0 (.leaf .Y147_57 0 414 38 1) (.leaf .Y147_57 0 414 38 1)),
  (.splitT 0 (.leaf .Y147_57 0 414 37 1) (.leaf .Y147_57 0 413 38 1)),
  (.splitT 0 (.leaf .Y147_57 0 414 37 1) (.leaf .Y147_57 0 413 38 1))]
private theorem readyslice365_87:Ready 365 367 87 168:=by
  apply ready_batch slice365_87 rfl
  decide +kernel

theorem ready365:Ready 365 367 0 168:=
  (ready_append readyslice365_0 (ready_append readyslice365_29 (ready_append readyslice365_41 (ready_append readyslice365_51 (ready_append readyslice365_59 (ready_append readyslice365_67 readyslice365_87))))))

end Koala6979.Pass86
