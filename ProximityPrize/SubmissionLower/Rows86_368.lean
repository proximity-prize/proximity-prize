import ProximityPrize.SubmissionLower.Arithmetic86

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace Koala6979.Pass86
private def slice368_0:List Tree:=[
  (.leaf .Y147_58 0 424 43 1),
  (.leaf .Y147_58 0 425 43 1),
  (.leaf .Y147_58 0 426 43 1),
  (.splitT 0 (.leaf .Y147_58 0 427 44 1) (.leaf .Y147_58 0 427 44 1)),
  (.splitT 0 (.leaf .Y147_58 0 428 44 1) (.leaf .Y147_58 0 428 44 1)),
  (.splitT 0 (.leaf .Y147_58 0 429 43 1) (.leaf .Y147_58 0 429 43 1)),
  (.splitT 0 (.leaf .Y147_58 0 431 41 1) (.leaf .Y147_58 0 431 41 1)),
  (.splitT 0 (.leaf .Y147_58 0 432 40 1) (.leaf .Y147_58 0 432 40 1)),
  (.splitT 0 (.leaf .Y147_58 0 433 39 1) (.leaf .Y147_58 0 433 39 1)),
  (.splitT 0 (.leaf .Y147_58 0 434 38 1) (.leaf .Y147_58 0 434 38 1)),
  (.splitT 0 (.leaf .Y147_58 0 435 37 1) (.leaf .Y147_58 0 434 38 1)),
  (.splitT 0 (.leaf .Y147_58 0 435 37 1) (.leaf .Y147_58 0 434 38 1)),
  (.splitT 0 (.leaf .Y147_58 0 435 37 1) (.leaf .Y147_58 0 434 38 1)),
  (.splitT 0 (.leaf .Y147_58 0 435 37 1) (.leaf .Y147_58 0 434 38 1)),
  (.splitT 0 (.splitB 265 (.leaf .Y145_59 64 440 25 1) (.leaf .Y147_58 0 435 37 1)) (.leaf .Y147_58 0 434 38 1)),
  (.splitT 0 (.splitB 264 (.leaf .Y145_59 64 440 25 1) (.leaf .Y147_58 0 435 37 1)) (.leaf .Y147_58 0 434 38 1)),
  (.splitT 0 (.splitB 262 (.leaf .Y145_59 64 440 25 1) (.leaf .Y147_58 0 435 37 1)) (.leaf .Y147_58 0 434 38 1)),
  (.splitT 0 (.splitB 261 (.leaf .Y145_59 64 440 25 1) (.leaf .Y147_58 0 435 37 1)) (.leaf .Y147_58 0 434 38 1)),
  (.splitT 0 (.splitB 259 (.leaf .Y145_59 64 440 25 1) (.leaf .Y147_58 0 435 37 1)) (.leaf .Y147_58 0 434 38 1)),
  (.splitT 0 (.splitB 258 (.leaf .Y145_59 64 440 25 1) (.leaf .Y147_58 0 435 37 1)) (.leaf .Y147_58 0 434 38 1)),
  (.splitT 0 (.splitB 256 (.leaf .Y145_59 64 440 25 1) (.leaf .Y147_58 0 435 37 1)) (.leaf .Y147_58 0 434 38 1)),
  (.splitT 0 (.splitB 254 (.leaf .Y145_59 64 440 25 1) (.leaf .Y147_58 0 435 37 1)) (.leaf .Y147_58 0 434 38 1)),
  (.splitT 0 (.splitB 252 (.leaf .Y144_60 64 439 18 1) (.leaf .Y147_58 0 435 37 1)) (.leaf .Y147_58 0 434 38 1)),
  (.splitT 0 (.splitB 250 (.leaf .Y142_61 64 450 13 0) (.leaf .Y147_58 0 435 37 1)) (.leaf .Y147_58 0 434 19 2)),
  (.splitT 0 (.splitB 248 (.leaf .Y142_61 64 450 13 0) (.leaf .Y147_58 0 434 19 2)) (.leaf .Y147_58 0 434 19 2)),
  (.splitT 0 (.splitB 246 (.leaf .Y142_61 64 450 13 0) (.leaf .Y147_58 0 434 19 2)) (.leaf .Y147_58 0 434 19 2)),
  (.splitT 0 (.splitB 243 (.leaf .Y142_61 64 450 13 0) (.leaf .Y147_58 0 434 19 2)) (.leaf .Y147_58 0 434 13 3)),
  (.splitT 0 (.splitB 240 (.leaf .Y142_61 64 450 13 0) (.leaf .Y147_58 0 434 19 2)) (.leaf .Y147_58 0 434 13 3)),
  (.splitT 0 (.splitB 236 (.leaf .Y142_61 64 450 13 0) (.leaf .Y147_58 0 434 19 2)) (.leaf .Y147_58 0 434 7 6)),
  (.splitT 0 (.splitB 232 (.leaf .Y142_61 64 450 13 0) (.leaf .Y147_58 0 435 6 7)) (.leaf .Y147_58 0 434 2 19)),
  (.splitT 0 (.splitB 229 (.leaf .Y142_61 64 450 13 0) (.leaf .Y147_58 0 435 6 7)) (.splitB 187 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 434 1 38))),
  (.splitT 0 (.splitB 226 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 435 2 19)) (.splitB 186 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 434 2 19))),
  (.splitT 0 (.splitB 223 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 434 1 38)) (.splitB 184 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 434 2 19))),
  (.splitT 0 (.splitB 221 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 434 1 38)) (.splitB 182 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 434 1 38))),
  (.splitT 0 (.splitB 219 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 434 1 38)) (.splitB 180 (.leaf .Y142_61 64 450 11 0) (.leaf .Y147_58 0 434 1 38))),
  (.splitT 0 (.splitB 218 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 434 2 19)) (.splitB 179 (.leaf .Y142_61 64 450 11 0) (.leaf .Y147_58 0 434 2 19))),
  (.splitT 0 (.splitB 216 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 434 1 38)) (.splitB 177 (.leaf .Y142_61 64 450 11 0) (.leaf .Y147_58 0 434 2 19))),
  (.splitT 0 (.splitB 214 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 434 1 38)) (.splitB 175 (.leaf .Y142_61 64 450 11 0) (.leaf .Y147_58 0 434 1 38))),
  (.splitT 0 (.splitB 213 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 434 1 38)) (.splitB 173 (.leaf .Y142_61 64 450 11 0) (.leaf .Y147_58 0 434 1 38)))]
private theorem readyslice368_0:Ready 368 370 0 39:=by
  apply ready_batch slice368_0 rfl
  decide +kernel
private def slice368_39:List Tree:=[
  (.splitT 0 (.splitB 211 (.leaf .Y142_61 64 450 11 0) (.leaf .Y147_58 0 434 1 38)) (.splitB 171 (.leaf .Y142_61 64 450 11 0) (.leaf .Y147_58 0 434 1 38))),
  (.splitT 0 (.splitB 210 (.leaf .Y142_61 64 450 11 0) (.leaf .Y147_58 0 434 2 19)) (.splitB 169 (.leaf .Y142_61 64 450 11 0) (.leaf .Y147_58 0 434 1 38))),
  (.splitT 0 (.splitB 208 (.leaf .Y142_61 64 450 11 0) (.leaf .Y147_58 0 434 1 38)) (.splitB 167 (.leaf .Y142_61 64 450 11 0) (.leaf .Y147_58 0 434 2 19))),
  (.splitT 0 (.splitB 207 (.leaf .Y142_61 64 450 11 0) (.leaf .Y147_58 0 434 2 19)) (.splitB 165 (.leaf .Y144_60 64 441 16 1) (.leaf .Y147_58 0 434 2 19))),
  (.splitT 0 (.splitB 205 (.leaf .Y142_61 64 450 11 0) (.leaf .Y147_58 0 434 2 19)) (.splitB 163 (.leaf .Y144_60 64 441 16 1) (.leaf .Y147_58 0 434 2 19))),
  (.splitT 0 (.splitB 203 (.leaf .Y142_61 64 450 11 0) (.leaf .Y147_58 0 434 1 38)) (.splitB 160 (.leaf .Y144_60 64 441 16 1) (.leaf .Y147_58 0 434 1 38))),
  (.splitT 0 (.splitB 201 (.leaf .Y142_61 64 450 11 0) (.leaf .Y147_58 0 434 1 38)) (.splitB 158 (.leaf .Y142_60 64 441 16 1) (.leaf .Y147_58 0 434 1 38))),
  (.splitT 0 (.splitB 199 (.leaf .Y142_61 64 450 11 0) (.leaf .Y147_58 0 434 1 38)) (.splitB 156 (.leaf .Y142_60 64 441 16 1) (.leaf .Y147_58 0 434 2 19))),
  (.splitT 0 (.splitB 197 (.leaf .Y142_61 64 450 11 0) (.leaf .Y147_58 0 433 1 39)) (.splitB 153 (.leaf .Y142_60 64 441 16 1) (.leaf .Y147_58 0 434 1 38))),
  (.splitT 0 (.splitB 195 (.leaf .Y142_61 64 450 11 0) (.leaf .Y147_58 0 433 1 39)) (.splitB 151 (.splitT 8 (.leaf .Y144_60 64 441 16 1) (.splitB 123 (.leaf .Y142_61 64 450 11 0) (.leaf .Y140_60 64 439 18 1))) (.leaf .Y147_58 0 434 1 38))),
  (.splitT 0 (.splitB 193 (.leaf .Y142_61 64 450 11 0) (.leaf .Y147_58 0 433 1 39)) (.splitB 148 (.splitT 8 (.leaf .Y142_60 64 441 16 1) (.splitB 119 (.leaf .Y142_61 64 450 11 0) (.leaf .Y140_60 64 439 18 1))) (.leaf .Y147_58 0 434 1 38)))]
private theorem readyslice368_39:Ready 368 370 39 50:=by
  apply ready_batch slice368_39 rfl
  decide +kernel
private def slice368_50:List Tree:=[
  (.splitT 0 (.splitB 191 (.leaf .Y142_61 64 450 11 0) (.leaf .Y147_58 0 433 1 39)) (.splitB 146 (.splitT 8 (.leaf .Y142_60 64 441 16 1) (.splitB 115 (.leaf .Y142_61 64 450 11 0) (.leaf .Y140_60 64 437 20 1))) (.leaf .Y147_58 0 434 1 38))),
  (.splitT 0 (.splitB 189 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 433 1 39)) (.splitB 143 (.splitT 9 (.leaf .Y140_60 64 441 8 2) (.splitB 111 (.leaf .Y144_60 64 441 16 1) (.leaf .Y139_60 64 439 11 2))) (.leaf .Y147_58 0 433 1 39))),
  (.splitT 0 (.splitB 187 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 432 2 20)) (.splitB 107 (.splitT 9 (.leaf .Y142_61 64 450 11 0) (.leaf .Y142_61 64 450 11 0)) (.splitB 140 (.splitT 9 (.leaf .Y144_60 64 437 20 1) (.leaf .Y140_60 64 437 20 1)) (.leaf .Y147_58 0 433 1 39)))),
  (.splitT 0 (.splitB 184 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 432 1 40)) (.splitB 104 (.splitT 9 (.leaf .Y142_61 64 450 11 0) (.leaf .Y142_61 64 450 11 0)) (.splitB 138 (.splitT 9 (.leaf .Y144_60 64 437 20 1) (.leaf .Y140_60 64 437 20 1)) (.leaf .Y147_58 0 433 2 20)))),
  (.splitT 0 (.splitB 182 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 433 1 39)) (.splitB 100 (.splitT 9 (.leaf .Y142_61 64 450 11 0) (.leaf .Y144_60 64 441 16 1)) (.splitB 135 (.splitT 9 (.leaf .Y140_60 64 437 20 1) (.splitB 118 (.leaf .Y144_60 64 437 20 1) (.leaf .Y139_60 64 436 24 1))) (.leaf .Y147_58 0 434 1 38)))),
  (.splitT 0 (.splitB 179 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 431 1 41)) (.splitB 96 (.splitT 9 (.leaf .Y142_61 64 450 11 0) (.leaf .Y144_60 64 441 16 1)) (.splitB 132 (.splitT 9 (.leaf .Y140_60 64 437 20 1) (.splitB 114 (.leaf .Y144_60 64 437 20 1) (.leaf .Y145_59 64 435 30 1))) (.leaf .Y147_58 0 434 1 38)))),
  (.splitT 0 (.splitB 177 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 433 1 39)) (.splitB 91 (.splitT 9 (.leaf .Y142_61 64 450 11 0) (.leaf .Y142_61 64 450 11 0)) (.splitB 128 (.splitT 9 (.leaf .Y140_60 64 437 20 1) (.leaf .Y138_60 64 439 8 3)) (.leaf .Y141_59 0 436 1 29)))),
  (.splitT 0 (.splitB 174 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 432 1 40)) (.splitB 87 (.splitT 10 (.leaf .Y142_61 64 450 11 0) (.leaf .Y144_60 64 439 18 1)) (.splitB 124 (.splitT 10 (.leaf .Y140_60 64 437 20 1) (.splitB 106 (.leaf .Y144_60 64 435 22 1) (.leaf .Y143_59 64 436 10 3))) (.leaf .Y141_59 0 436 1 29)))),
  (.splitT 0 (.splitB 172 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 431 2 21)) (.splitB 81 (.splitT 10 (.leaf .Y142_61 64 450 11 0) (.leaf .Y142_61 64 450 11 0)) (.splitB 118 (.splitT 10 (.leaf .Y140_60 64 437 20 1) (.splitB 100 (.leaf .Y144_60 64 437 20 1) (.leaf .Y145_59 64 436 29 1))) (.leaf .Y136_60 0 435 1 35))))]
private theorem readyslice368_50:Ready 368 370 50 59:=by
  apply ready_batch slice368_50 rfl
  decide +kernel
private def slice368_59:List Tree:=[
  (.splitT 0 (.splitB 169 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 432 1 40)) (.splitB 109 (.splitT 10 (.leaf .Y133_61 64 442 19 2) (.splitB 74 (.leaf .Y142_61 64 450 11 0) (.leaf .Y140_60 64 437 20 1))) (.leaf .Y136_60 0 435 1 35))),
  (.splitT 0 (.splitB 166 (.leaf .Y142_61 64 450 12 0) (.leaf .Y147_58 0 432 1 40)) (.splitB 101 (.splitT 10 (.leaf .Y140_60 64 441 16 1) (.splitB 68 (.leaf .Y142_61 64 450 11 0) (.leaf .Y139_60 64 437 23 1))) (.leaf .Y136_60 0 435 1 35))),
  (.splitT 0 (.splitB 163 (.leaf .Y142_61 64 450 13 0) (.leaf .Y147_58 0 431 1 41)) (.splitB 93 (.splitT 10 (.leaf .Y144_60 64 439 18 1) (.splitB 61 (.leaf .Y142_61 64 450 11 0) (.leaf .Y140_60 64 437 20 1))) (.leaf .Y136_60 0 437 1 33))),
  (.splitT 0 (.splitB 160 (.leaf .Y142_61 64 450 13 0) (.leaf .Y147_58 0 431 1 41)) (.splitB 83 (.leaf .Y140_60 64 441 16 1) (.leaf .Y136_60 0 437 1 33))),
  (.splitT 0 (.splitB 157 (.leaf .Y142_61 64 450 13 0) (.leaf .Y141_59 0 431 1 34)) (.splitB 60 (.leaf .Y142_61 64 450 12 0) (.leaf .Y131_61 0 438 1 50))),
  (.splitT 0 (.splitB 153 (.leaf .Y142_61 64 450 13 0) (.leaf .Y141_59 0 432 1 33)) (.leaf .Y131_61 0 442 2 23)),
  (.splitT 0 (.splitB 147 (.leaf .Y141_61 64 436 17 1) (.leaf .Y136_60 0 431 1 39)) (.leaf .Y131_61 0 441 10 5)),
  (.splitT 0 (.splitB 141 (.leaf .Y141_61 64 436 17 1) (.leaf .Y136_60 0 431 1 39)) (.leaf .Y131_61 0 441 16 3)),
  (.splitT 0 (.splitB 134 (.leaf .Y141_61 64 435 18 1) (.leaf .Y136_60 0 431 1 39)) (.leaf .Y131_61 0 441 24 2)),
  (.splitT 0 (.splitB 128 (.leaf .Y141_61 64 435 18 1) (.leaf .Y136_60 0 431 1 39)) (.leaf .Y131_61 0 439 25 2)),
  (.splitT 0 (.splitB 121 (.leaf .Y141_61 64 434 19 1) (.leaf .Y136_60 0 431 1 39)) (.leaf .Y131_61 0 438 25 2))]
private theorem readyslice368_59:Ready 368 370 59 70:=by
  apply ready_batch slice368_59 rfl
  decide +kernel
private def slice368_70:List Tree:=[
  (.splitT 0 (.splitB 113 (.leaf .Y141_61 64 434 19 1) (.leaf .Y131_61 0 431 1 57)) (.leaf .Y131_61 0 438 25 2)),
  (.splitT 0 (.splitB 102 (.leaf .Y141_61 64 433 20 1) (.leaf .Y131_61 0 431 1 57)) (.leaf .Y131_61 0 441 47 1)),
  (.splitT 0 (.splitB 92 (.leaf .Y144_60 64 436 21 1) (.leaf .Y131_61 0 432 1 56)) (.leaf .Y131_61 0 440 48 1)),
  (.splitT 0 (.splitB 76 (.leaf .Y144_60 64 434 23 1) (.leaf .Y126_62 0 433 1 74)) (.leaf .Y131_61 0 439 49 1)),
  (.splitT 0 (.splitB 52 (.leaf .Y144_60 64 433 24 1) (.leaf .Y126_62 0 433 1 74)) (.leaf .Y131_61 0 438 50 1)),
  (.splitT 0 (.splitB 25 (.leaf .Y144_60 64 431 26 1) (.leaf .Y126_62 0 435 1 72)) (.leaf .Y136_60 0 439 31 1)),
  (.splitT 0 (.leaf .Y126_62 0 435 7 11) (.leaf .Y136_60 0 437 33 1)),
  (.splitT 0 (.leaf .Y126_62 0 435 12 6) (.leaf .Y136_60 0 436 34 1)),
  (.splitT 0 (.leaf .Y126_62 0 435 18 4) (.leaf .Y136_60 0 434 36 1)),
  (.splitT 0 (.leaf .Y126_62 0 435 24 3) (.leaf .Y136_60 0 433 37 1)),
  (.splitT 0 (.leaf .Y126_62 0 433 25 3) (.leaf .Y136_60 0 433 37 1)),
  (.splitT 0 (.leaf .Y126_62 0 437 35 2) (.leaf .Y136_60 0 433 37 1)),
  (.splitT 0 (.leaf .Y126_62 0 434 37 2) (.leaf .Y136_60 0 431 39 1)),
  (.splitT 0 (.leaf .Y131_61 0 434 27 2) (.leaf .Y136_60 0 431 39 1)),
  (.splitT 0 (.leaf .Y131_61 0 431 29 2) (.leaf .Y136_60 0 431 39 1)),
  (.splitT 0 (.leaf .Y136_60 0 434 18 2) (.leaf .Y123_62 0 435 84 1)),
  (.splitT 0 (.leaf .Y126_62 0 440 67 1) (.leaf .Y123_62 0 434 85 1)),
  (.splitT 0 (.leaf .Y126_62 0 438 69 1) (.leaf .Y123_62 0 433 86 1)),
  (.splitT 0 (.leaf .Y126_62 0 436 71 1) (.leaf .Y123_62 0 432 87 1)),
  (.splitT 0 (.leaf .Y131_61 0 435 53 1) (.leaf .Y123_62 0 432 87 1)),
  (.splitT 0 (.leaf .Y136_60 0 433 37 1) (.leaf .Y123_62 0 431 88 1)),
  (.splitT 0 (.leaf .Y136_60 0 431 39 1) (.leaf .Y147_58 0 432 40 1)),
  (.splitT 0 (.leaf .Y136_60 0 429 41 1) (.leaf .Y147_58 0 430 42 1)),
  (.splitT 0 (.leaf .Y123_62 0 439 80 1) (.leaf .Y147_58 0 429 43 1)),
  (.splitT 0 (.leaf .Y123_62 0 437 82 1) (.leaf .Y147_58 0 428 44 1)),
  (.splitT 0 (.leaf .Y123_62 0 435 82 1) (.leaf .Y147_58 0 427 45 1)),
  (.splitT 0 (.leaf .Y123_62 0 433 83 1) (.leaf .Y147_58 0 427 45 1)),
  (.splitT 0 (.leaf .Y123_62 0 432 82 1) (.leaf .Y147_58 0 427 45 1)),
  (.splitT 0 (.leaf .Y123_62 0 430 83 1) (.leaf .Y147_58 0 427 45 1)),
  (.splitT 0 (.leaf .Y123_62 0 429 82 1) (.leaf .Y147_58 0 427 45 1)),
  (.splitT 0 (.leaf .Y123_62 0 428 82 1) (.leaf .Y147_58 0 426 46 1)),
  (.splitT 0 (.leaf .Y147_58 0 430 42 1) (.leaf .Y147_58 0 426 46 1)),
  (.splitT 0 (.leaf .Y147_58 0 428 44 1) (.leaf .Y147_58 0 425 47 1)),
  (.splitT 0 (.leaf .Y147_58 0 426 46 1) (.leaf .Y147_58 0 425 47 1)),
  (.splitT 0 (.leaf .Y147_58 0 425 47 1) (.leaf .Y147_58 0 425 47 1)),
  (.splitT 0 (.leaf .Y147_58 0 425 47 1) (.leaf .Y147_58 0 425 47 1)),
  (.splitT 0 (.leaf .Y147_58 0 425 47 1) (.leaf .Y147_58 0 425 47 1)),
  (.splitT 0 (.leaf .Y147_58 0 425 47 1) (.leaf .Y147_58 0 425 47 1)),
  (.splitT 0 (.leaf .Y147_58 0 425 47 1) (.leaf .Y147_58 0 424 48 1)),
  (.splitT 0 (.leaf .Y147_58 0 424 48 1) (.leaf .Y147_58 0 424 48 1)),
  (.splitT 0 (.leaf .Y147_58 0 424 48 1) (.leaf .Y147_58 0 424 48 1)),
  (.splitT 0 (.leaf .Y147_58 0 424 48 1) (.leaf .Y147_58 0 423 49 1)),
  (.splitT 0 (.leaf .Y147_58 0 424 48 1) (.leaf .Y147_58 0 423 49 1)),
  (.splitT 0 (.leaf .Y147_58 0 423 49 1) (.leaf .Y147_58 0 423 49 1)),
  (.splitT 0 (.leaf .Y147_58 0 423 49 1) (.leaf .Y147_58 0 423 49 1)),
  (.splitT 0 (.leaf .Y147_58 0 423 49 1) (.leaf .Y147_58 0 423 49 1)),
  (.splitT 0 (.leaf .Y147_58 0 423 49 1) (.leaf .Y147_58 0 423 49 1)),
  (.splitT 0 (.leaf .Y147_58 0 423 49 1) (.leaf .Y147_58 0 422 50 1)),
  (.splitT 0 (.leaf .Y147_58 0 423 49 1) (.leaf .Y147_58 0 422 50 1)),
  (.splitT 0 (.leaf .Y147_58 0 422 50 1) (.leaf .Y147_58 0 422 50 1)),
  (.splitT 0 (.leaf .Y147_58 0 422 50 1) (.leaf .Y147_58 0 422 50 1)),
  (.splitT 0 (.leaf .Y147_58 0 422 50 1) (.leaf .Y147_58 0 421 51 1)),
  (.splitT 0 (.leaf .Y147_58 0 422 50 1) (.leaf .Y147_58 0 421 51 1)),
  (.splitT 0 (.leaf .Y147_58 0 421 51 1) (.leaf .Y147_58 0 421 51 1)),
  (.splitT 0 (.leaf .Y147_58 0 421 51 1) (.leaf .Y147_58 0 421 51 1)),
  (.splitT 0 (.leaf .Y147_58 0 421 51 1) (.leaf .Y147_58 0 421 51 1)),
  (.splitT 0 (.leaf .Y147_58 0 421 51 1) (.leaf .Y147_58 0 421 51 1)),
  (.splitT 0 (.leaf .Y147_58 0 421 51 1) (.leaf .Y147_58 0 421 51 1)),
  (.splitT 0 (.leaf .Y147_58 0 421 51 1) (.leaf .Y147_58 0 420 52 1)),
  (.splitT 0 (.leaf .Y147_58 0 421 51 1) (.leaf .Y147_58 0 420 52 1)),
  (.splitT 0 (.leaf .Y147_58 0 421 51 1) (.leaf .Y147_58 0 420 52 1)),
  (.splitT 0 (.leaf .Y147_58 0 420 52 1) (.leaf .Y147_58 0 420 52 1)),
  (.splitT 0 (.leaf .Y147_58 0 420 52 1) (.leaf .Y147_58 0 419 53 1)),
  (.splitT 0 (.leaf .Y147_58 0 420 52 1) (.leaf .Y147_58 0 419 53 1)),
  (.splitT 0 (.leaf .Y147_58 0 420 52 1) (.leaf .Y147_58 0 419 53 1)),
  (.splitT 0 (.leaf .Y147_58 0 420 52 1) (.leaf .Y147_58 0 419 53 1)),
  (.splitT 0 (.leaf .Y147_58 0 419 53 1) (.leaf .Y147_58 0 419 53 1)),
  (.splitT 0 (.leaf .Y147_58 0 419 53 1) (.leaf .Y147_58 0 419 53 1)),
  (.splitT 0 (.leaf .Y147_58 0 419 52 1) (.leaf .Y147_58 0 419 52 1))]
private theorem readyslice368_70:Ready 368 370 70 139:=by
  apply ready_batch slice368_70 rfl
  decide +kernel
private def slice368_139:List Tree:=[
  (.splitT 0 (.leaf .Y147_58 0 419 52 1) (.leaf .Y147_58 0 419 52 1)),
  (.splitT 0 (.leaf .Y147_58 0 419 51 1) (.leaf .Y147_58 0 418 52 1)),
  (.splitT 0 (.leaf .Y147_58 0 419 50 1) (.leaf .Y147_58 0 418 51 1)),
  (.splitT 0 (.leaf .Y147_58 0 419 50 1) (.leaf .Y147_58 0 418 51 1)),
  (.splitT 0 (.leaf .Y147_58 0 418 50 1) (.leaf .Y147_58 0 418 50 1)),
  (.splitT 0 (.leaf .Y147_58 0 418 49 1) (.leaf .Y147_58 0 418 49 1)),
  (.splitT 0 (.leaf .Y147_58 0 418 49 1) (.leaf .Y147_58 0 417 50 1)),
  (.splitT 0 (.leaf .Y147_58 0 418 48 1) (.leaf .Y147_58 0 417 49 1)),
  (.splitT 0 (.leaf .Y147_58 0 418 47 1) (.leaf .Y147_58 0 417 48 1)),
  (.splitT 0 (.leaf .Y147_58 0 418 47 1) (.leaf .Y147_58 0 417 48 1)),
  (.splitT 0 (.leaf .Y147_58 0 417 47 1) (.leaf .Y147_58 0 417 47 1)),
  (.splitT 0 (.leaf .Y147_58 0 417 46 1) (.leaf .Y147_58 0 417 46 1)),
  (.splitT 0 (.leaf .Y147_58 0 417 46 1) (.leaf .Y147_58 0 417 46 1)),
  (.splitT 0 (.leaf .Y147_58 0 417 45 1) (.leaf .Y147_58 0 417 45 1)),
  (.splitT 0 (.leaf .Y147_58 0 417 44 1) (.leaf .Y147_58 0 417 44 1)),
  (.splitT 0 (.leaf .Y147_58 0 417 44 1) (.leaf .Y147_58 0 416 45 1)),
  (.splitT 0 (.leaf .Y147_58 0 417 43 1) (.leaf .Y147_58 0 416 44 1)),
  (.splitT 0 (.leaf .Y147_58 0 417 43 1) (.leaf .Y147_58 0 416 44 1)),
  (.splitT 0 (.leaf .Y147_58 0 416 43 1) (.leaf .Y147_58 0 416 43 1)),
  (.splitT 0 (.leaf .Y147_58 0 416 43 1) (.leaf .Y147_58 0 416 43 1)),
  (.splitT 0 (.leaf .Y147_58 0 416 42 1) (.leaf .Y147_58 0 416 42 1)),
  (.splitT 0 (.leaf .Y147_58 0 416 42 1) (.leaf .Y147_58 0 415 43 1)),
  (.splitT 0 (.leaf .Y147_58 0 416 41 1) (.leaf .Y147_58 0 415 42 1)),
  (.splitT 0 (.leaf .Y147_58 0 416 40 1) (.leaf .Y147_58 0 415 41 1)),
  (.splitT 0 (.leaf .Y147_58 0 416 40 1) (.leaf .Y147_58 0 415 41 1)),
  (.splitT 0 (.leaf .Y147_58 0 415 40 1) (.leaf .Y147_58 0 415 40 1)),
  (.splitT 0 (.leaf .Y147_58 0 415 40 1) (.leaf .Y147_58 0 415 40 1)),
  (.splitT 0 (.leaf .Y147_58 0 415 39 1) (.leaf .Y147_58 0 415 39 1)),
  (.splitT 0 (.leaf .Y147_58 0 415 39 1) (.leaf .Y147_58 0 415 39 1)),
  (.splitT 0 (.leaf .Y147_58 0 415 38 1) (.leaf .Y147_58 0 415 38 1)),
  (.splitT 0 (.leaf .Y147_58 0 415 38 1) (.leaf .Y147_58 0 414 39 1)),
  (.splitT 0 (.leaf .Y147_58 0 415 37 1) (.leaf .Y147_58 0 414 38 1)),
  (.splitT 0 (.leaf .Y147_58 0 415 37 1) (.leaf .Y147_58 0 414 38 1)),
  (.splitT 0 (.leaf .Y147_58 0 415 36 1) (.leaf .Y147_58 0 414 37 1)),
  (.splitT 0 (.leaf .Y147_58 0 414 37 1) (.leaf .Y147_58 0 414 37 1)),
  (.splitT 0 (.leaf .Y147_58 0 414 37 1) (.leaf .Y147_58 0 414 37 1))]
private theorem readyslice368_139:Ready 368 370 139 175:=by
  apply ready_batch slice368_139 rfl
  decide +kernel

theorem ready368:Ready 368 370 0 175:=
  (ready_append readyslice368_0 (ready_append readyslice368_39 (ready_append readyslice368_50 (ready_append readyslice368_59 (ready_append readyslice368_70 readyslice368_139)))))

end Koala6979.Pass86
