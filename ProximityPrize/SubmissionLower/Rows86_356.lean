import ProximityPrize.SubmissionLower.Arithmetic86

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace Koala6979.Pass86
private def slice356_0:List Tree:=[
  (.leaf .Y147_56 0 438 17 1),
  (.leaf .Y147_56 0 439 17 1),
  (.leaf .Y147_56 0 440 17 1),
  (.splitT 0 (.leaf .Y147_56 0 415 44 1) (.leaf .Y147_56 0 415 44 1)),
  (.splitT 0 (.leaf .Y147_56 0 416 45 1) (.leaf .Y147_56 0 416 45 1)),
  (.splitT 0 (.leaf .Y147_56 0 418 44 1) (.leaf .Y147_56 0 418 44 1)),
  (.splitT 0 (.leaf .Y147_56 0 419 45 1) (.leaf .Y147_56 0 419 45 1)),
  (.splitT 0 (.leaf .Y147_56 0 420 46 1) (.leaf .Y147_56 0 420 46 1)),
  (.splitT 0 (.leaf .Y147_56 0 421 47 1) (.leaf .Y147_56 0 421 47 1)),
  (.splitT 0 (.leaf .Y147_56 0 423 46 1) (.leaf .Y147_56 0 423 46 1)),
  (.splitT 0 (.leaf .Y147_56 0 424 47 1) (.leaf .Y147_56 0 424 47 1)),
  (.splitT 0 (.leaf .Y147_56 0 425 48 1) (.leaf .Y147_56 0 425 48 1)),
  (.splitT 0 (.leaf .Y147_56 0 427 48 1) (.leaf .Y147_56 0 427 48 1)),
  (.splitT 0 (.leaf .Y147_56 0 429 49 1) (.leaf .Y147_56 0 429 49 1)),
  (.splitT 0 (.leaf .Y147_56 0 430 50 1) (.leaf .Y147_56 0 430 50 1)),
  (.splitT 0 (.leaf .Y147_56 0 432 50 1) (.leaf .Y147_56 0 432 50 1)),
  (.splitT 0 (.leaf .Y147_56 0 434 51 1) (.leaf .Y147_56 0 433 52 1)),
  (.splitT 0 (.leaf .Y147_56 0 435 52 1) (.leaf .Y147_56 0 433 54 1)),
  (.splitT 0 (.leaf .Y150_56 0 426 16 4) (.leaf .Y147_56 0 433 56 1)),
  (.splitT 0 (.leaf .Y150_56 0 426 4 16) (.leaf .Y147_56 0 433 56 1)),
  (.splitT 0 (.splitB 237 (.leaf .Y145_59 76 432 33 1) (.leaf .Y150_56 0 426 2 32)) (.leaf .Y145_57 0 436 45 1)),
  (.splitT 0 (.splitB 236 (.leaf .Y145_59 76 432 33 1) (.leaf .Y150_56 0 426 3 21)) (.leaf .Y145_57 0 436 45 1)),
  (.splitT 0 (.splitB 234 (.leaf .Y145_59 76 432 33 1) (.leaf .Y150_56 0 426 1 63)) (.leaf .Y145_57 0 436 45 1)),
  (.splitT 0 (.splitB 233 (.leaf .Y145_59 76 432 33 1) (.leaf .Y150_56 0 426 2 32)) (.leaf .Y150_56 0 426 3 21)),
  (.splitT 0 (.splitB 232 (.leaf .Y145_59 76 432 33 1) (.leaf .Y150_56 0 426 3 21)) (.splitB 217 (.leaf .Y145_59 76 432 33 1) (.leaf .Y150_56 0 425 2 32))),
  (.splitT 0 (.splitB 230 (.leaf .Y145_59 76 432 33 1) (.leaf .Y150_56 0 426 1 63)) (.splitB 215 (.leaf .Y145_59 76 432 33 1) (.leaf .Y150_56 0 425 2 32))),
  (.splitT 0 (.splitB 229 (.leaf .Y145_59 76 432 33 1) (.leaf .Y150_56 0 426 2 32)) (.splitB 213 (.leaf .Y145_59 76 432 33 1) (.leaf .Y150_56 0 425 2 32))),
  (.splitT 0 (.splitB 227 (.leaf .Y145_59 76 432 33 1) (.leaf .Y150_56 0 426 1 63)) (.splitB 211 (.leaf .Y145_59 76 432 33 1) (.leaf .Y150_56 0 425 2 32))),
  (.splitT 0 (.splitB 226 (.leaf .Y145_59 76 432 33 1) (.leaf .Y150_56 0 426 2 32)) (.splitB 209 (.leaf .Y145_59 76 432 33 1) (.leaf .Y150_56 0 425 2 32))),
  (.splitT 0 (.splitB 224 (.leaf .Y145_59 76 434 31 1) (.leaf .Y150_56 0 426 1 63)) (.splitB 206 (.leaf .Y145_59 76 432 33 1) (.leaf .Y145_57 0 434 24 2)))]
private theorem readyslice356_0:Ready 356 358 0 30:=by
  apply ready_batch slice356_0 rfl
  decide +kernel
private def slice356_30:List Tree:=[
  (.splitT 0 (.splitB 223 (.leaf .Y145_59 76 436 29 1) (.leaf .Y150_56 0 426 3 21)) (.splitB 202 (.leaf .Y145_59 76 432 33 1) (.leaf .Y145_57 0 435 5 10))),
  (.splitT 0 (.splitB 221 (.leaf .Y144_60 76 431 26 1) (.leaf .Y150_56 0 426 2 32)) (.splitB 197 (.leaf .Y145_59 76 432 33 1) (.leaf .Y145_57 0 435 3 16))),
  (.splitT 0 (.splitB 219 (.leaf .Y144_60 76 431 26 1) (.leaf .Y150_56 0 426 1 63)) (.splitB 192 (.leaf .Y145_59 76 433 32 1) (.leaf .Y145_57 0 434 1 47))),
  (.splitT 0 (.splitB 218 (.leaf .Y144_60 76 431 26 1) (.leaf .Y150_56 0 426 2 32)) (.splitB 190 (.leaf .Y145_59 76 433 32 1) (.leaf .Y145_57 0 433 2 24))),
  (.splitT 0 (.splitB 216 (.leaf .Y144_60 76 431 26 1) (.leaf .Y150_56 0 426 2 32)) (.splitB 187 (.leaf .Y145_59 76 433 32 1) (.leaf .Y145_57 0 434 2 24))),
  (.splitT 0 (.splitB 214 (.leaf .Y144_60 76 431 26 1) (.leaf .Y150_56 0 426 2 32)) (.splitB 185 (.leaf .Y145_59 76 433 32 1) (.leaf .Y145_57 0 433 2 24))),
  (.splitT 0 (.splitB 212 (.leaf .Y144_60 76 431 26 1) (.leaf .Y150_56 0 426 1 63)) (.splitB 183 (.leaf .Y145_59 76 433 32 1) (.leaf .Y145_57 0 433 2 24))),
  (.splitT 0 (.splitB 210 (.leaf .Y144_60 76 431 26 1) (.leaf .Y150_56 0 426 1 63)) (.splitB 181 (.leaf .Y145_59 76 433 32 1) (.leaf .Y145_57 0 433 2 24))),
  (.splitT 0 (.splitB 208 (.leaf .Y144_60 76 431 26 1) (.leaf .Y150_56 0 426 1 63)) (.splitB 179 (.leaf .Y145_59 76 433 32 1) (.leaf .Y145_57 0 433 2 24))),
  (.splitT 0 (.splitB 206 (.leaf .Y144_60 76 431 26 1) (.leaf .Y150_56 0 426 2 32)) (.splitB 177 (.leaf .Y145_59 76 433 32 1) (.leaf .Y145_57 0 433 2 24)))]
private theorem readyslice356_30:Ready 356 358 30 40:=by
  apply ready_batch slice356_30 rfl
  decide +kernel
private def slice356_40:List Tree:=[
  (.splitT 0 (.splitB 203 (.leaf .Y144_60 76 431 26 1) (.leaf .Y145_57 0 430 1 51)) (.splitB 174 (.leaf .Y145_59 76 433 32 1) (.leaf .Y145_57 0 432 1 49))),
  (.splitT 0 (.splitB 200 (.leaf .Y144_60 76 431 26 1) (.leaf .Y145_57 0 429 1 52)) (.splitB 172 (.leaf .Y145_59 76 433 32 1) (.leaf .Y145_57 0 431 2 25))),
  (.splitT 0 (.splitB 198 (.leaf .Y144_60 76 431 26 1) (.leaf .Y145_57 0 429 2 26)) (.splitB 170 (.leaf .Y143_59 76 433 16 2) (.leaf .Y145_57 0 431 2 25))),
  (.splitT 0 (.splitB 195 (.leaf .Y144_60 76 431 26 1) (.leaf .Y145_57 0 430 1 51)) (.splitB 167 (.leaf .Y143_59 76 433 16 2) (.leaf .Y145_57 0 432 1 49))),
  (.splitT 0 (.splitB 193 (.leaf .Y144_60 76 431 26 1) (.leaf .Y145_57 0 429 2 26)) (.splitB 164 (.leaf .Y139_60 76 435 25 1) (.leaf .Y145_57 0 430 1 51))),
  (.splitT 0 (.splitB 190 (.leaf .Y144_60 76 431 26 1) (.leaf .Y145_57 0 428 1 53)) (.splitB 162 (.splitT 8 (.leaf .Y145_59 76 433 32 1) (.splitB 136 (.leaf .Y145_59 76 434 31 1) (.leaf .Y143_59 76 430 35 1))) (.leaf .Y145_57 0 431 1 50))),
  (.splitT 0 (.splitB 188 (.leaf .Y144_60 76 431 26 1) (.leaf .Y145_57 0 429 1 52)) (.splitB 159 (.splitT 8 (.leaf .Y139_60 76 435 25 1) (.splitB 132 (.leaf .Y145_59 76 434 31 1) (.leaf .Y143_59 76 429 36 1))) (.leaf .Y145_57 0 430 1 51))),
  (.splitT 0 (.splitB 186 (.leaf .Y144_60 76 431 26 1) (.leaf .Y145_57 0 427 2 27)) (.splitB 156 (.splitT 8 (.leaf .Y143_59 76 433 11 3) (.splitB 128 (.leaf .Y145_59 76 434 31 1) (.leaf .Y145_59 76 429 36 1))) (.leaf .Y145_57 0 430 1 51)))]
private theorem readyslice356_40:Ready 356 358 40 48:=by
  apply ready_batch slice356_40 rfl
  decide +kernel
private def slice356_48:List Tree:=[
  (.splitT 0 (.splitB 183 (.leaf .Y144_60 76 431 26 1) (.leaf .Y145_57 0 428 1 53)) (.splitB 124 (.splitT 8 (.leaf .Y145_59 76 434 31 1) (.leaf .Y145_59 76 434 31 1)) (.splitB 154 (.splitT 8 (.leaf .Y145_59 76 429 36 1) (.leaf .Y139_59 76 433 4 8)) (.leaf .Y145_57 0 429 2 26)))),
  (.splitT 0 (.splitB 181 (.leaf .Y144_60 76 431 26 1) (.leaf .Y145_57 0 427 2 27)) (.splitB 120 (.splitT 8 (.leaf .Y145_59 76 434 31 1) (.leaf .Y145_59 76 434 31 1)) (.splitB 151 (.splitT 8 (.leaf .Y145_59 76 429 36 1) (.leaf .Y145_58 76 432 10 4)) (.leaf .Y145_57 0 429 2 26)))),
  (.splitT 0 (.splitB 178 (.leaf .Y144_60 76 431 26 1) (.leaf .Y145_57 0 428 1 53)) (.splitB 116 (.splitT 8 (.leaf .Y145_59 76 433 32 1) (.leaf .Y145_59 76 434 31 1)) (.splitB 148 (.splitT 8 (.leaf .Y145_59 76 429 36 1) (.leaf .Y145_58 76 432 10 4)) (.leaf .Y145_57 0 429 2 26)))),
  (.splitT 0 (.splitB 175 (.leaf .Y144_60 76 431 26 1) (.leaf .Y145_57 0 427 1 54)) (.splitB 112 (.splitT 9 (.leaf .Y145_59 76 433 32 1) (.leaf .Y145_59 76 433 32 1)) (.splitB 145 (.splitT 9 (.leaf .Y143_59 76 429 36 1) (.splitB 129 (.leaf .Y143_59 76 429 36 1) (.leaf .Y143_58 76 433 13 3))) (.leaf .Y145_57 0 429 2 26)))),
  (.splitT 0 (.splitB 172 (.leaf .Y144_60 76 432 25 1) (.leaf .Y145_57 0 426 1 55)) (.splitB 108 (.splitT 9 (.leaf .Y145_59 76 433 32 1) (.leaf .Y145_59 76 433 32 1)) (.splitB 141 (.splitT 9 (.leaf .Y143_59 76 429 36 1) (.splitB 125 (.leaf .Y143_59 76 429 36 1) (.leaf .Y145_58 76 429 22 2))) (.leaf .Y145_57 0 428 1 53)))),
  (.splitT 0 (.splitB 169 (.leaf .Y144_60 76 432 25 1) (.leaf .Y145_57 0 426 1 55)) (.splitB 104 (.splitT 9 (.leaf .Y145_59 76 433 32 1) (.leaf .Y145_59 76 433 32 1)) (.splitB 138 (.splitT 9 (.leaf .Y147_58 76 429 22 2) (.splitB 121 (.leaf .Y145_59 76 429 36 1) (.leaf .Y145_58 76 429 22 2))) (.leaf .Y145_57 0 429 1 52)))),
  (.splitT 0 (.splitB 166 (.leaf .Y144_60 76 432 25 1) (.leaf .Y145_57 0 425 1 56)) (.splitB 100 (.splitT 9 (.leaf .Y145_59 76 433 32 1) (.leaf .Y138_60 76 433 30 1)) (.splitB 135 (.splitT 9 (.leaf .Y141_59 76 437 28 1) (.splitB 118 (.leaf .Y147_58 76 429 22 2) (.splitB 127 (.leaf .Y145_58 76 427 23 2) (.leaf .Y142_58 76 428 15 3)))) (.leaf .Y145_57 0 430 1 51))))]
private theorem readyslice356_48:Ready 356 358 48 55:=by
  apply ready_batch slice356_48 rfl
  decide +kernel
private def slice356_55:List Tree:=[
  (.splitT 0 (.splitB 163 (.leaf .Y144_60 76 432 25 1) (.leaf .Y145_57 0 426 1 55)) (.splitB 95 (.splitT 9 (.leaf .Y145_59 76 433 32 1) (.leaf .Y145_59 76 433 32 1)) (.splitB 131 (.splitT 9 (.leaf .Y134_60 76 432 15 3) (.splitB 113 (.leaf .Y143_59 76 429 36 1) (.leaf .Y142_58 76 429 6 8))) (.leaf .Y145_57 0 429 1 52)))),
  (.splitT 0 (.splitB 160 (.leaf .Y144_60 76 432 25 1) (.leaf .Y145_57 0 426 1 55)) (.splitB 91 (.splitT 9 (.leaf .Y145_59 76 432 33 1) (.leaf .Y145_59 76 432 33 1)) (.splitB 127 (.splitT 9 (.leaf .Y134_60 76 429 16 3) (.splitB 109 (.leaf .Y145_59 76 428 37 1) (.leaf .Y138_59 76 429 18 2))) (.leaf .Y139_58 0 429 1 43)))),
  (.splitT 0 (.splitB 157 (.leaf .Y144_60 76 432 25 1) (.leaf .Y145_57 0 426 1 55)) (.splitB 86 (.splitT 10 (.leaf .Y145_59 76 432 33 1) (.leaf .Y145_59 76 432 33 1)) (.splitB 122 (.splitT 10 (.leaf .Y139_59 76 433 16 2) (.splitB 104 (.leaf .Y136_60 76 433 37 1) (.splitB 113 (.leaf .Y145_58 76 427 23 2) (.leaf .Y136_59 76 429 11 4)))) (.leaf .Y139_58 0 428 1 44)))),
  (.splitT 0 (.splitB 154 (.leaf .Y144_60 76 431 26 1) (.leaf .Y145_57 0 425 2 28)) (.splitB 80 (.splitT 10 (.leaf .Y145_59 76 432 33 1) (.leaf .Y145_59 76 432 33 1)) (.splitB 116 (.splitT 10 (.leaf .Y141_59 76 434 31 1) (.splitB 98 (.leaf .Y145_59 76 428 37 1) (.leaf .Y142_58 76 429 5 9))) (.leaf .Y134_59 0 429 1 48)))),
  (.splitT 0 (.splitB 150 (.leaf .Y144_60 76 431 26 1) (.leaf .Y145_57 0 425 1 56)) (.splitB 74 (.splitT 10 (.leaf .Y145_59 76 432 33 1) (.leaf .Y145_59 76 432 33 1)) (.splitB 109 (.splitT 10 (.leaf .Y136_60 76 432 38 1) (.splitB 92 (.leaf .Y145_59 76 428 37 1) (.leaf .Y145_58 76 428 22 2))) (.leaf .Y134_59 0 429 1 48)))),
  (.splitT 0 (.splitB 147 (.leaf .Y144_60 76 431 26 1) (.leaf .Y139_58 0 425 2 24)) (.splitB 68 (.splitT 10 (.leaf .Y145_59 76 432 33 1) (.leaf .Y145_59 76 432 33 1)) (.splitB 102 (.splitT 10 (.leaf .Y145_59 76 428 37 1) (.splitB 85 (.leaf .Y145_59 76 428 37 1) (.leaf .Y138_59 76 429 18 2))) (.leaf .Y134_59 0 429 1 48)))),
  (.splitT 0 (.splitB 142 (.leaf .Y144_60 76 431 26 1) (.leaf .Y139_58 0 426 1 46)) (.splitB 95 (.splitT 10 (.leaf .Y134_60 76 433 14 3) (.splitB 62 (.leaf .Y145_59 76 432 33 1) (.leaf .Y139_59 76 431 17 2))) (.leaf .Y134_59 0 430 1 47)))]
private theorem readyslice356_55:Ready 356 358 55 62:=by
  apply ready_batch slice356_55 rfl
  decide +kernel
private def slice356_62:List Tree:=[
  (.splitT 0 (.splitB 136 (.leaf .Y144_60 76 430 27 1) (.leaf .Y134_59 0 426 1 51)) (.splitB 85 (.splitT 10 (.leaf .Y145_59 76 431 24 1) (.splitB 55 (.leaf .Y145_59 76 431 34 1) (.leaf .Y145_59 76 428 37 1))) (.leaf .Y129_60 0 430 1 65))),
  (.splitT 0 (.splitB 130 (.leaf .Y144_60 76 430 27 1) (.leaf .Y134_59 0 426 1 51)) (.splitB 74 (.leaf .Y136_60 76 435 35 1) (.leaf .Y129_60 0 429 1 66))),
  (.splitT 0 (.splitB 124 (.leaf .Y144_60 76 429 28 1) (.leaf .Y134_59 0 426 1 51)) (.splitB 59 (.leaf .Y145_59 76 430 35 1) (.leaf .Y124_61 0 431 1 84))),
  (.splitT 0 (.splitB 118 (.leaf .Y144_60 76 429 28 1) (.leaf .Y134_59 0 426 1 51)) (.splitB 36 (.leaf .Y145_59 76 430 35 1) (.leaf .Y124_61 0 433 1 82))),
  (.splitT 0 (.splitB 109 (.leaf .Y144_60 76 427 30 1) (.leaf .Y129_60 0 425 1 70)) (.leaf .Y124_61 0 434 3 27)),
  (.splitT 0 (.splitB 101 (.leaf .Y144_60 76 427 30 1) (.leaf .Y129_60 0 427 1 68)) (.leaf .Y124_61 0 432 11 8))]
private theorem readyslice356_62:Ready 356 358 62 68:=by
  apply ready_batch slice356_62 rfl
  decide +kernel
private def slice356_68:List Tree:=[
  (.splitT 0 (.splitB 92 (.leaf .Y144_60 76 427 30 1) (.leaf .Y129_60 0 426 1 69)) (.leaf .Y124_61 0 432 17 5)),
  (.splitT 0 (.splitB 80 (.leaf .Y144_60 76 426 31 1) (.leaf .Y124_61 0 428 1 87)) (.leaf .Y124_61 0 431 21 4)),
  (.splitT 0 (.splitB 66 (.leaf .Y144_60 76 425 32 1) (.leaf .Y124_61 0 427 1 88)) (.leaf .Y124_61 0 431 28 3)),
  (.splitT 0 (.splitB 53 (.leaf .Y144_60 76 425 32 1) (.leaf .Y124_61 0 428 1 87)) (.leaf .Y124_61 0 437 39 2)),
  (.splitT 0 (.splitB 39 (.leaf .Y144_60 76 425 32 1) (.leaf .Y124_61 0 429 1 86)) (.leaf .Y124_61 0 433 41 2)),
  (.splitT 0 (.splitB 25 (.leaf .Y144_60 76 424 33 1) (.leaf .Y124_61 0 430 1 85)) (.leaf .Y124_61 0 430 43 2)),
  (.splitT 0 (.leaf .Y124_61 0 431 7 12) (.leaf .Y124_61 0 428 44 2)),
  (.splitT 0 (.leaf .Y124_61 0 428 13 7) (.leaf .Y124_61 0 428 44 2)),
  (.splitT 0 (.leaf .Y124_61 0 427 18 5) (.leaf .Y124_61 0 439 76 1)),
  (.splitT 0 (.leaf .Y124_61 0 427 22 4) (.leaf .Y124_61 0 436 79 1)),
  (.splitT 0 (.leaf .Y124_61 0 428 29 3) (.leaf .Y124_61 0 435 80 1)),
  (.splitT 0 (.leaf .Y124_61 0 426 30 3) (.leaf .Y124_61 0 433 82 1)),
  (.splitT 0 (.leaf .Y124_61 0 433 41 2) (.leaf .Y124_61 0 431 84 1)),
  (.splitT 0 (.leaf .Y124_61 0 427 44 2) (.leaf .Y124_61 0 430 85 1)),
  (.splitT 0 (.leaf .Y124_61 0 425 45 2) (.leaf .Y138_58 0 433 39 1)),
  (.splitT 0 (.leaf .Y124_61 0 424 46 2) (.leaf .Y138_58 0 428 44 1)),
  (.splitT 0 (.leaf .Y121_61 0 428 48 2) (.leaf .Y138_58 0 426 46 1)),
  (.splitT 0 (.leaf .Y121_61 0 425 49 2) (.leaf .Y138_58 0 424 48 1)),
  (.splitT 0 (.leaf .Y138_58 0 423 25 2) (.leaf .Y138_58 0 423 49 1)),
  (.splitT 0 (.leaf .Y124_61 0 433 82 1) (.leaf .Y138_58 0 423 49 1)),
  (.splitT 0 (.leaf .Y124_61 0 431 84 1) (.leaf .Y145_57 0 428 53 1)),
  (.splitT 0 (.leaf .Y138_58 0 430 42 1) (.leaf .Y145_57 0 426 55 1)),
  (.splitT 0 (.leaf .Y138_58 0 426 46 1) (.leaf .Y145_57 0 424 57 1)),
  (.splitT 0 (.leaf .Y138_58 0 423 49 1) (.leaf .Y145_57 0 422 59 1)),
  (.splitT 0 (.leaf .Y138_58 0 422 50 1) (.leaf .Y145_57 0 421 60 1)),
  (.splitT 0 (.leaf .Y138_58 0 421 51 1) (.leaf .Y145_57 0 421 60 1)),
  (.splitT 0 (.leaf .Y145_57 0 427 54 1) (.leaf .Y145_57 0 420 61 1)),
  (.splitT 0 (.leaf .Y145_57 0 424 57 1) (.leaf .Y147_56 0 427 62 1)),
  (.splitT 0 (.leaf .Y145_57 0 422 59 1) (.leaf .Y147_56 0 425 64 1)),
  (.splitT 0 (.leaf .Y145_57 0 421 60 1) (.leaf .Y147_56 0 423 66 1)),
  (.splitT 0 (.leaf .Y145_57 0 420 61 1) (.leaf .Y147_56 0 422 67 1)),
  (.splitT 0 (.leaf .Y147_56 0 430 59 1) (.leaf .Y147_56 0 421 68 1)),
  (.splitT 0 (.leaf .Y147_56 0 426 63 1) (.leaf .Y147_56 0 420 69 1)),
  (.splitT 0 (.leaf .Y147_56 0 424 65 1) (.leaf .Y147_56 0 419 70 1)),
  (.splitT 0 (.leaf .Y147_56 0 422 67 1) (.leaf .Y147_56 0 419 70 1)),
  (.splitT 0 (.leaf .Y147_56 0 420 69 1) (.leaf .Y147_56 0 419 70 1))]
private theorem readyslice356_68:Ready 356 358 68 104:=by
  apply ready_batch slice356_68 rfl
  decide +kernel
private def slice356_104:List Tree:=[
  (.splitT 0 (.leaf .Y147_56 0 419 70 1) (.leaf .Y147_56 0 419 70 1)),
  (.splitT 0 (.leaf .Y147_56 0 419 70 1) (.leaf .Y147_56 0 418 71 1)),
  (.splitT 0 (.leaf .Y147_56 0 419 70 1) (.leaf .Y147_56 0 418 71 1)),
  (.splitT 0 (.leaf .Y147_56 0 419 70 1) (.leaf .Y147_56 0 418 71 1)),
  (.splitT 0 (.leaf .Y147_56 0 418 69 1) (.leaf .Y147_56 0 417 70 1)),
  (.splitT 0 (.leaf .Y147_56 0 418 68 1) (.leaf .Y147_56 0 417 69 1)),
  (.splitT 0 (.leaf .Y147_56 0 418 67 1) (.leaf .Y147_56 0 417 68 1)),
  (.splitT 0 (.leaf .Y147_56 0 417 67 1) (.leaf .Y147_56 0 417 67 1)),
  (.splitT 0 (.leaf .Y147_56 0 417 66 1) (.leaf .Y147_56 0 417 66 1)),
  (.splitT 0 (.leaf .Y147_56 0 417 65 1) (.leaf .Y147_56 0 417 65 1)),
  (.splitT 0 (.leaf .Y147_56 0 417 64 1) (.leaf .Y147_56 0 416 65 1)),
  (.splitT 0 (.leaf .Y147_56 0 417 63 1) (.leaf .Y147_56 0 416 64 1)),
  (.splitT 0 (.leaf .Y147_56 0 416 63 1) (.leaf .Y147_56 0 416 63 1)),
  (.splitT 0 (.leaf .Y147_56 0 416 61 1) (.leaf .Y147_56 0 415 62 1)),
  (.splitT 0 (.leaf .Y147_56 0 416 60 1) (.leaf .Y147_56 0 415 61 1)),
  (.splitT 0 (.leaf .Y147_56 0 416 59 1) (.leaf .Y147_56 0 415 60 1)),
  (.splitT 0 (.leaf .Y147_56 0 415 60 1) (.leaf .Y147_56 0 415 60 1)),
  (.splitT 0 (.leaf .Y147_56 0 415 59 1) (.leaf .Y147_56 0 415 59 1)),
  (.splitT 0 (.leaf .Y147_56 0 415 58 1) (.leaf .Y147_56 0 415 58 1)),
  (.splitT 0 (.leaf .Y147_56 0 415 57 1) (.leaf .Y147_56 0 414 58 1)),
  (.splitT 0 (.leaf .Y147_56 0 415 56 1) (.leaf .Y147_56 0 414 57 1)),
  (.splitT 0 (.leaf .Y147_56 0 414 56 1) (.leaf .Y147_56 0 414 56 1)),
  (.splitT 0 (.leaf .Y147_56 0 414 55 1) (.leaf .Y147_56 0 414 55 1)),
  (.splitT 0 (.leaf .Y147_56 0 414 54 1) (.leaf .Y147_56 0 413 55 1)),
  (.splitT 0 (.leaf .Y147_56 0 414 53 1) (.leaf .Y147_56 0 413 54 1)),
  (.splitT 0 (.leaf .Y147_56 0 414 52 1) (.leaf .Y147_56 0 413 53 1)),
  (.splitT 0 (.leaf .Y147_56 0 413 53 1) (.leaf .Y147_56 0 413 53 1)),
  (.splitT 0 (.leaf .Y147_56 0 413 52 1) (.leaf .Y147_56 0 413 52 1)),
  (.splitT 0 (.leaf .Y147_56 0 413 51 1) (.leaf .Y147_56 0 412 52 1)),
  (.splitT 0 (.leaf .Y147_56 0 413 50 1) (.leaf .Y147_56 0 412 51 1)),
  (.splitT 0 (.leaf .Y147_56 0 413 49 1) (.leaf .Y147_56 0 412 50 1)),
  (.splitT 0 (.leaf .Y147_56 0 413 49 1) (.leaf .Y147_56 0 412 50 1)),
  (.splitT 0 (.leaf .Y147_56 0 412 49 1) (.leaf .Y147_56 0 412 49 1)),
  (.splitT 0 (.leaf .Y147_56 0 412 48 1) (.leaf .Y147_56 0 411 49 1)),
  (.splitT 0 (.leaf .Y147_56 0 412 47 1) (.leaf .Y147_56 0 411 48 1)),
  (.splitT 0 (.leaf .Y147_56 0 412 47 1) (.leaf .Y147_56 0 411 48 1)),
  (.splitT 0 (.leaf .Y147_56 0 411 47 1) (.leaf .Y147_56 0 411 47 1)),
  (.splitT 0 (.leaf .Y147_56 0 411 46 1) (.leaf .Y147_56 0 411 46 1)),
  (.splitT 0 (.leaf .Y147_56 0 411 46 1) (.leaf .Y147_56 0 411 46 1)),
  (.splitT 0 (.leaf .Y147_56 0 411 45 1) (.leaf .Y147_56 0 410 46 1)),
  (.splitT 0 (.leaf .Y147_56 0 411 44 1) (.leaf .Y147_56 0 410 45 1)),
  (.splitT 0 (.leaf .Y147_56 0 411 44 1) (.leaf .Y147_56 0 410 45 1)),
  (.splitT 0 (.leaf .Y147_56 0 410 44 1) (.leaf .Y147_56 0 410 44 1)),
  (.splitT 0 (.leaf .Y147_56 0 410 43 1) (.leaf .Y147_56 0 410 43 1)),
  (.splitT 0 (.leaf .Y147_56 0 410 43 1) (.leaf .Y147_56 0 409 44 1)),
  (.splitT 0 (.leaf .Y147_56 0 410 42 1) (.leaf .Y147_56 0 409 43 1)),
  (.splitT 0 (.leaf .Y147_56 0 410 41 1) (.leaf .Y147_56 0 409 42 1)),
  (.splitT 0 (.leaf .Y147_56 0 409 42 1) (.leaf .Y147_56 0 409 42 1))]
private theorem readyslice356_104:Ready 356 358 104 152:=by
  apply ready_batch slice356_104 rfl
  decide +kernel

theorem ready356:Ready 356 358 0 152:=
  (ready_append readyslice356_0 (ready_append readyslice356_30 (ready_append readyslice356_40 (ready_append readyslice356_48 (ready_append readyslice356_55 (ready_append readyslice356_62 (ready_append readyslice356_68 readyslice356_104)))))))

end Koala6979.Pass86
