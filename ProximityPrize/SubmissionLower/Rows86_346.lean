import ProximityPrize.SubmissionLower.Arithmetic86

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace Koala6979.Pass86
private def slice346_0:List Tree:=[
  (.leaf .Y150_55 0 429 17 1),
  (.leaf .Y150_55 0 430 17 1),
  (.leaf .Y150_55 0 431 17 1),
  (.splitT 0 (.leaf .Y150_55 0 432 18 1) (.leaf .Y150_55 0 432 18 1)),
  (.splitT 0 (.leaf .Y150_55 0 434 18 1) (.leaf .Y150_55 0 434 18 1)),
  (.splitT 0 (.leaf .Y150_55 0 435 18 1) (.leaf .Y150_55 0 409 44 1)),
  (.splitT 0 (.leaf .Y150_55 0 410 45 1) (.leaf .Y150_55 0 410 45 1)),
  (.splitT 0 (.leaf .Y150_55 0 411 46 1) (.leaf .Y150_55 0 411 46 1)),
  (.splitT 0 (.leaf .Y150_55 0 412 47 1) (.leaf .Y150_55 0 412 47 1)),
  (.splitT 0 (.leaf .Y150_55 0 414 46 1) (.leaf .Y150_55 0 414 46 1)),
  (.splitT 0 (.leaf .Y150_55 0 415 47 1) (.leaf .Y150_55 0 415 47 1)),
  (.splitT 0 (.leaf .Y150_55 0 417 47 1) (.leaf .Y150_55 0 417 47 1)),
  (.splitT 0 (.leaf .Y150_55 0 418 48 1) (.leaf .Y150_55 0 418 48 1)),
  (.splitT 0 (.leaf .Y150_55 0 420 49 1) (.leaf .Y150_55 0 420 49 1)),
  (.splitT 0 (.leaf .Y150_55 0 421 50 1) (.leaf .Y150_55 0 421 50 1)),
  (.splitT 0 (.leaf .Y150_55 0 423 50 1) (.leaf .Y150_55 0 423 50 1)),
  (.splitT 0 (.leaf .Y150_55 0 425 51 1) (.leaf .Y150_55 0 425 51 1)),
  (.splitT 0 (.leaf .Y150_55 0 426 52 1) (.leaf .Y150_55 0 425 53 1)),
  (.splitT 0 (.leaf .Y150_55 0 426 55 1) (.leaf .Y150_55 0 425 56 1)),
  (.splitT 0 (.leaf .Y150_55 0 426 58 1) (.leaf .Y150_55 0 425 59 1)),
  (.splitT 0 (.leaf .Y150_55 0 426 60 1) (.leaf .Y150_55 0 425 61 1)),
  (.splitT 0 (.leaf .Y150_55 0 432 57 1) (.leaf .Y150_55 0 425 64 1)),
  (.splitT 0 (.leaf .Y150_55 0 426 22 3) (.leaf .Y150_55 0 425 67 1)),
  (.splitT 0 (.leaf .Y150_55 0 426 14 5) (.leaf .Y150_55 0 427 35 2)),
  (.splitT 0 (.leaf .Y150_55 0 426 3 24) (.leaf .Y150_55 0 425 25 3)),
  (.splitT 0 (.splitB 213 (.leaf .Y145_59 85 426 39 1) (.leaf .Y150_55 0 426 4 18)) (.leaf .Y150_55 0 425 25 3)),
  (.splitT 0 (.splitB 211 (.leaf .Y145_59 85 426 39 1) (.leaf .Y150_55 0 426 2 36)) (.leaf .Y150_55 0 425 25 3)),
  (.splitT 0 (.splitB 210 (.leaf .Y145_59 85 426 39 1) (.leaf .Y150_55 0 426 3 24)) (.leaf .Y150_55 0 425 10 8)),
  (.splitT 0 (.splitB 208 (.leaf .Y145_59 85 426 39 1) (.leaf .Y150_55 0 426 1 72)) (.leaf .Y150_55 0 425 1 73)),
  (.splitT 0 (.splitB 207 (.leaf .Y145_59 85 426 39 1) (.leaf .Y150_55 0 426 2 36)) (.splitB 192 (.leaf .Y145_59 85 425 40 1) (.leaf .Y150_55 0 425 1 73))),
  (.splitT 0 (.splitB 205 (.leaf .Y145_59 85 426 39 1) (.leaf .Y150_55 0 426 1 72)) (.splitB 190 (.leaf .Y145_59 85 425 40 1) (.leaf .Y150_55 0 425 1 73))),
  (.splitT 0 (.splitB 204 (.leaf .Y145_59 85 426 39 1) (.leaf .Y150_55 0 426 2 36)) (.splitB 188 (.leaf .Y145_59 85 425 40 1) (.leaf .Y150_55 0 425 1 73)))]
private theorem readyslice346_0:Ready 346 349 0 32:=by
  apply ready_batch slice346_0 rfl
  decide +kernel
private def slice346_32:List Tree:=[
  (.splitT 0 (.splitB 202 (.leaf .Y145_59 85 425 40 1) (.leaf .Y150_55 0 426 1 72)) (.splitB 186 (.leaf .Y145_59 85 426 39 1) (.leaf .Y150_55 0 425 1 73))),
  (.splitT 0 (.splitB 201 (.leaf .Y145_59 85 425 40 1) (.leaf .Y150_55 0 426 3 24)) (.splitB 184 (.leaf .Y145_59 85 426 39 1) (.leaf .Y150_55 0 425 1 73))),
  (.splitT 0 (.splitB 199 (.leaf .Y145_59 85 425 40 1) (.leaf .Y150_55 0 426 2 36)) (.splitB 182 (.leaf .Y145_59 85 426 39 1) (.leaf .Y150_55 0 425 2 37))),
  (.splitT 0 (.splitB 197 (.leaf .Y145_59 85 427 38 1) (.leaf .Y150_55 0 426 1 72)) (.splitB 179 (.leaf .Y145_59 85 426 39 1) (.leaf .Y150_55 0 425 1 73))),
  (.splitT 0 (.splitB 196 (.leaf .Y145_59 85 428 37 1) (.leaf .Y150_55 0 426 3 24)) (.splitB 177 (.leaf .Y145_59 85 426 39 1) (.leaf .Y150_55 0 425 2 37))),
  (.splitT 0 (.splitB 194 (.leaf .Y145_59 85 429 36 1) (.leaf .Y150_55 0 426 2 36)) (.splitB 174 (.leaf .Y145_59 85 426 39 1) (.leaf .Y150_55 0 425 2 37))),
  (.splitT 0 (.splitB 192 (.leaf .Y145_59 85 431 34 1) (.leaf .Y150_55 0 426 2 36)) (.splitB 171 (.leaf .Y145_59 85 425 40 1) (.leaf .Y150_55 0 425 2 37)))]
private theorem readyslice346_32:Ready 346 349 32 39:=by
  apply ready_batch slice346_32 rfl
  decide +kernel
private def slice346_39:List Tree:=[
  (.splitT 0 (.splitB 190 (.leaf .Y145_59 85 435 30 1) (.leaf .Y150_55 0 426 2 36)) (.splitB 168 (.leaf .Y145_59 85 425 40 1) (.leaf .Y150_55 0 425 1 73))),
  (.splitT 0 (.splitB 188 (.leaf .Y144_60 85 423 34 1) (.leaf .Y150_55 0 426 2 36)) (.splitB 166 (.leaf .Y145_59 85 425 40 1) (.leaf .Y150_55 0 425 2 37))),
  (.splitT 0 (.splitB 186 (.leaf .Y144_60 85 423 34 1) (.leaf .Y150_55 0 425 3 25)) (.splitB 164 (.leaf .Y145_59 85 425 40 1) (.leaf .Y150_55 0 425 2 37))),
  (.splitT 0 (.splitB 183 (.leaf .Y144_60 85 423 34 1) (.leaf .Y150_55 0 425 1 73)) (.splitB 161 (.leaf .Y145_58 85 427 23 2) (.leaf .Y150_55 0 425 1 73))),
  (.splitT 0 (.splitB 181 (.leaf .Y144_60 85 423 34 1) (.leaf .Y150_55 0 424 2 37)) (.splitB 159 (.leaf .Y145_58 85 431 21 2) (.leaf .Y150_55 0 425 1 73))),
  (.splitT 0 (.splitB 178 (.leaf .Y144_60 85 423 34 1) (.leaf .Y150_55 0 425 1 73)) (.splitB 157 (.leaf .Y145_58 85 427 15 3) (.leaf .Y150_55 0 425 1 73))),
  (.splitT 0 (.splitB 176 (.leaf .Y144_60 85 423 34 1) (.leaf .Y150_55 0 424 2 37)) (.splitB 155 (.splitT 8 (.leaf .Y147_58 85 427 23 2) (.splitB 132 (.leaf .Y143_59 85 426 39 1) (.leaf .Y139_59 85 429 36 1))) (.leaf .Y150_55 0 424 2 37)))]
private theorem readyslice346_39:Ready 346 349 39 46:=by
  apply ready_batch slice346_39 rfl
  decide +kernel
private def slice346_46:List Tree:=[
  (.splitT 0 (.splitB 173 (.leaf .Y144_60 85 423 34 1) (.leaf .Y150_55 0 424 1 74)) (.splitB 152 (.splitT 8 (.leaf .Y141_59 85 427 19 2) (.splitB 128 (.leaf .Y145_59 85 425 40 1) (.leaf .Y145_58 85 428 44 1))) (.leaf .Y150_55 0 425 1 73))),
  (.splitT 0 (.splitB 171 (.leaf .Y144_60 85 423 34 1) (.leaf .Y150_55 0 422 2 38)) (.splitB 149 (.splitT 8 (.leaf .Y145_58 85 429 15 3) (.splitB 124 (.leaf .Y145_59 85 425 40 1) (.leaf .Y145_58 85 428 44 1))) (.leaf .Y139_57 0 425 1 56))),
  (.splitT 0 (.splitB 169 (.leaf .Y144_60 85 423 34 1) (.leaf .Y150_55 0 424 2 37)) (.splitB 146 (.splitT 8 (.leaf .Y138_59 85 430 5 7) (.splitB 120 (.leaf .Y147_58 85 427 23 2) (.leaf .Y145_57 85 426 5 11))) (.leaf .Y139_57 0 423 2 29))),
  (.splitT 0 (.splitB 166 (.leaf .Y144_60 85 423 34 1) (.leaf .Y150_55 0 423 1 75)) (.splitB 115 (.splitT 8 (.leaf .Y145_59 85 425 40 1) (.leaf .Y143_59 85 426 39 1)) (.splitB 141 (.splitT 8 (.leaf .Y147_58 85 424 48 1) (.leaf .Y136_59 85 425 15 3)) (.leaf .Y139_57 0 423 1 58)))),
  (.splitT 0 (.splitB 163 (.leaf .Y144_60 85 423 34 1) (.leaf .Y139_57 0 423 1 58)) (.splitB 111 (.splitT 8 (.leaf .Y145_59 85 425 40 1) (.leaf .Y145_59 85 425 40 1)) (.splitB 138 (.splitT 8 (.leaf .Y147_58 85 424 48 1) (.leaf .Y142_58 85 425 24 2)) (.leaf .Y139_57 0 423 2 29)))),
  (.splitT 0 (.splitB 159 (.leaf .Y144_60 85 423 34 1) (.leaf .Y139_57 0 422 1 59)) (.splitB 106 (.splitT 9 (.leaf .Y145_59 85 425 40 1) (.leaf .Y136_60 85 433 37 1)) (.splitB 133 (.splitT 9 (.leaf .Y147_58 85 424 48 1) (.splitB 120 (.leaf .Y145_58 85 430 42 1) (.leaf .Y135_59 85 425 24 2))) (.leaf .Y139_57 0 423 1 58))))]
private theorem readyslice346_46:Ready 346 349 46 52:=by
  apply ready_batch slice346_46 rfl
  decide +kernel
private def slice346_52:List Tree:=[
  (.splitT 0 (.splitB 156 (.leaf .Y144_60 85 423 34 1) (.leaf .Y139_57 0 421 2 30)) (.splitB 102 (.splitT 9 (.leaf .Y145_59 85 425 40 1) (.leaf .Y143_59 85 425 40 1)) (.splitB 129 (.splitT 9 (.leaf .Y147_58 85 424 48 1) (.leaf .Y139_58 85 425 6 8)) (.leaf .Y139_57 0 425 1 56)))),
  (.splitT 0 (.splitB 152 (.leaf .Y144_60 85 423 34 1) (.leaf .Y139_57 0 423 1 58)) (.splitB 97 (.splitT 9 (.leaf .Y145_59 85 425 40 1) (.leaf .Y145_59 85 425 40 1)) (.splitB 125 (.splitT 9 (.leaf .Y145_58 85 430 42 1) (.leaf .Y135_59 85 425 16 3)) (.leaf .Y139_57 0 423 2 29)))),
  (.splitT 0 (.splitB 148 (.leaf .Y144_60 85 423 34 1) (.leaf .Y139_57 0 423 1 58)) (.splitB 92 (.splitT 9 (.leaf .Y145_59 85 425 40 1) (.leaf .Y143_59 85 425 40 1)) (.splitB 120 (.splitT 9 (.leaf .Y147_58 85 424 48 1) (.splitB 106 (.leaf .Y145_58 85 430 42 1) (.leaf .Y138_58 85 427 15 3))) (.leaf .Y139_57 0 424 1 57)))),
  (.splitT 0 (.splitB 144 (.leaf .Y144_60 85 423 34 1) (.leaf .Y139_57 0 423 1 58)) (.splitB 87 (.splitT 9 (.leaf .Y145_59 85 425 40 1) (.leaf .Y145_59 85 425 40 1)) (.splitB 115 (.splitT 9 (.leaf .Y147_58 85 425 47 1) (.leaf .Y138_58 85 426 2 23)) (.leaf .Y139_57 0 424 1 57)))),
  (.splitT 0 (.splitB 140 (.leaf .Y144_60 85 423 34 1) (.leaf .Y139_57 0 421 2 30)) (.splitB 110 (.splitT 9 (.leaf .Y135_59 85 429 1 44) (.splitB 82 (.leaf .Y145_59 85 425 40 1) (.leaf .Y135_59 85 428 23 2))) (.leaf .Y139_57 0 424 1 57))),
  (.splitT 0 (.splitB 135 (.leaf .Y144_60 85 423 34 1) (.leaf .Y139_57 0 421 1 60)) (.splitB 78 (.splitT 10 (.leaf .Y145_59 85 425 40 1) (.leaf .Y145_59 85 425 40 1)) (.splitB 106 (.splitT 10 (.leaf .Y147_58 85 424 48 1) (.splitB 92 (.leaf .Y147_58 85 424 48 1) (.leaf .Y134_59 85 424 27 2))) (.leaf .Y139_57 0 425 1 56))))]
private theorem readyslice346_52:Ready 346 349 52 58:=by
  apply ready_batch slice346_52 rfl
  decide +kernel
private def slice346_58:List Tree:=[
  (.splitT 0 (.splitB 131 (.leaf .Y144_60 85 423 34 1) (.leaf .Y139_57 0 422 1 59)) (.splitB 100 (.splitT 10 (.leaf .Y129_60 85 429 8 8) (.splitB 72 (.leaf .Y145_59 85 425 40 1) (.leaf .Y134_59 85 425 18 3))) (.leaf .Y139_57 0 423 1 58))),
  (.splitT 0 (.splitB 126 (.leaf .Y144_60 85 423 34 1) (.leaf .Y139_57 0 420 1 61)) (.splitB 93 (.splitT 10 (.leaf .Y138_59 85 427 19 2) (.splitB 66 (.leaf .Y145_59 85 425 40 1) (.leaf .Y145_58 85 431 41 1))) (.leaf .Y128_59 0 425 1 74))),
  (.splitT 0 (.splitB 122 (.leaf .Y144_60 85 423 34 1) (.leaf .Y139_57 0 422 1 59)) (.splitB 84 (.splitT 10 (.leaf .Y143_59 85 425 40 1) (.splitB 59 (.leaf .Y145_59 85 425 40 1) (.leaf .Y138_59 85 425 40 1))) (.leaf .Y128_59 0 425 1 74))),
  (.splitT 0 (.splitB 117 (.leaf .Y144_60 85 423 34 1) (.leaf .Y139_57 0 422 1 59)) (.splitB 75 (.leaf .Y133_60 85 434 47 1) (.leaf .Y128_59 0 426 1 73))),
  (.splitT 0 (.splitB 109 (.leaf .Y144_60 85 423 34 1) (.leaf .Y128_59 0 421 1 78)) (.splitB 62 (.leaf .Y145_59 85 425 40 1) (.leaf .Y123_60 0 426 1 93)))]
private theorem readyslice346_58:Ready 346 349 58 63:=by
  apply ready_batch slice346_58 rfl
  decide +kernel
private def slice346_63:List Tree:=[
  (.splitT 0 (.splitB 102 (.leaf .Y144_60 85 423 34 1) (.leaf .Y128_59 0 423 1 76)) (.splitB 47 (.leaf .Y143_59 85 425 40 1) (.leaf .Y118_61 0 427 1 114))),
  (.splitT 0 (.splitB 94 (.leaf .Y144_60 85 421 36 1) (.leaf .Y128_59 0 422 1 77)) (.splitB 23 (.leaf .Y143_59 85 424 41 1) (.leaf .Y118_61 0 429 1 112))),
  (.splitT 0 (.splitB 84 (.leaf .Y144_60 85 421 36 1) (.leaf .Y123_60 0 423 1 96)) (.leaf .Y118_61 0 429 9 13)),
  (.splitT 0 (.splitB 73 (.leaf .Y144_60 85 421 36 1) (.leaf .Y123_60 0 423 1 96)) (.leaf .Y118_61 0 429 16 7)),
  (.splitT 0 (.splitB 58 (.leaf .Y145_59 85 428 37 1) (.leaf .Y118_61 0 423 1 118)) (.leaf .Y118_61 0 428 23 5))]
private theorem readyslice346_63:Ready 346 349 63 68:=by
  apply ready_batch slice346_63 rfl
  decide +kernel
private def slice346_68:List Tree:=[
  (.splitT 0 (.splitB 44 (.leaf .Y145_59 85 425 40 1) (.leaf .Y118_61 0 425 1 116)) (.leaf .Y118_61 0 427 29 4)),
  (.splitT 0 (.splitB 28 (.leaf .Y145_59 85 422 43 1) (.leaf .Y118_61 0 425 1 116)) (.leaf .Y118_61 0 430 37 3)),
  (.splitT 0 (.leaf .Y118_61 0 427 6 19) (.leaf .Y118_61 0 425 39 3)),
  (.splitT 0 (.leaf .Y118_61 0 424 13 9) (.leaf .Y118_61 0 433 54 2)),
  (.splitT 0 (.leaf .Y118_61 0 424 20 6) (.leaf .Y118_61 0 429 56 2)),
  (.splitT 0 (.leaf .Y118_61 0 423 24 5) (.leaf .Y118_61 0 426 57 2)),
  (.splitT 0 (.leaf .Y118_61 0 423 29 4) (.leaf .Y118_61 0 423 58 2)),
  (.splitT 0 (.leaf .Y118_61 0 424 37 3) (.leaf .Y120_60 0 430 51 2)),
  (.splitT 0 (.leaf .Y118_61 0 422 37 3) (.leaf .Y139_57 0 421 30 2)),
  (.splitT 0 (.leaf .Y118_61 0 427 52 2) (.leaf .Y118_61 0 433 97 1)),
  (.splitT 0 (.leaf .Y118_61 0 423 53 2) (.leaf .Y118_61 0 430 98 1)),
  (.splitT 0 (.leaf .Y118_61 0 420 53 2) (.leaf .Y118_61 0 427 99 1)),
  (.splitT 0 (.leaf .Y120_60 0 424 50 2) (.leaf .Y139_57 0 428 53 1)),
  (.splitT 0 (.leaf .Y139_57 0 421 30 2) (.leaf .Y139_57 0 425 56 1)),
  (.splitT 0 (.leaf .Y139_57 0 419 31 2) (.leaf .Y139_57 0 422 59 1)),
  (.splitT 0 (.leaf .Y118_61 0 428 89 1) (.leaf .Y139_57 0 420 61 1)),
  (.splitT 0 (.leaf .Y118_61 0 425 90 1) (.leaf .Y139_57 0 418 63 1)),
  (.splitT 0 (.leaf .Y139_57 0 427 54 1) (.leaf .Y139_57 0 417 64 1)),
  (.splitT 0 (.leaf .Y139_57 0 423 58 1) (.leaf .Y139_57 0 417 64 1)),
  (.splitT 0 (.leaf .Y139_57 0 420 61 1) (.leaf .Y139_57 0 417 64 1)),
  (.splitT 0 (.leaf .Y139_57 0 418 63 1) (.leaf .Y139_57 0 416 65 1)),
  (.splitT 0 (.leaf .Y139_57 0 416 65 1) (.leaf .Y150_55 0 425 73 1)),
  (.splitT 0 (.leaf .Y139_57 0 416 65 1) (.leaf .Y150_55 0 423 75 1)),
  (.splitT 0 (.leaf .Y139_57 0 416 65 1) (.leaf .Y150_55 0 420 78 1)),
  (.splitT 0 (.leaf .Y139_57 0 415 66 1) (.leaf .Y150_55 0 419 79 1)),
  (.splitT 0 (.leaf .Y150_55 0 424 74 1) (.leaf .Y150_55 0 417 81 1)),
  (.splitT 0 (.leaf .Y150_55 0 421 77 1) (.leaf .Y150_55 0 416 82 1)),
  (.splitT 0 (.leaf .Y150_55 0 418 78 1) (.leaf .Y150_55 0 415 81 1)),
  (.splitT 0 (.leaf .Y150_55 0 416 79 1) (.leaf .Y150_55 0 414 81 1)),
  (.splitT 0 (.leaf .Y150_55 0 415 78 1) (.leaf .Y150_55 0 414 79 1)),
  (.splitT 0 (.leaf .Y150_55 0 414 78 1) (.leaf .Y150_55 0 414 78 1)),
  (.splitT 0 (.leaf .Y150_55 0 414 76 1) (.leaf .Y150_55 0 413 77 1)),
  (.splitT 0 (.leaf .Y150_55 0 414 75 1) (.leaf .Y150_55 0 413 76 1)),
  (.splitT 0 (.leaf .Y150_55 0 413 74 1) (.leaf .Y150_55 0 413 74 1)),
  (.splitT 0 (.leaf .Y150_55 0 413 73 1) (.leaf .Y150_55 0 413 73 1)),
  (.splitT 0 (.leaf .Y150_55 0 413 72 1) (.leaf .Y150_55 0 412 73 1)),
  (.splitT 0 (.leaf .Y150_55 0 413 70 1) (.leaf .Y150_55 0 412 71 1)),
  (.splitT 0 (.leaf .Y150_55 0 412 70 1) (.leaf .Y150_55 0 412 70 1)),
  (.splitT 0 (.leaf .Y150_55 0 412 69 1) (.leaf .Y150_55 0 411 70 1)),
  (.splitT 0 (.leaf .Y150_55 0 412 68 1) (.leaf .Y150_55 0 411 69 1)),
  (.splitT 0 (.leaf .Y150_55 0 412 66 1) (.leaf .Y150_55 0 411 67 1)),
  (.splitT 0 (.leaf .Y150_55 0 411 66 1) (.leaf .Y150_55 0 411 66 1)),
  (.splitT 0 (.leaf .Y150_55 0 411 65 1) (.leaf .Y150_55 0 410 66 1)),
  (.splitT 0 (.leaf .Y150_55 0 411 64 1) (.leaf .Y150_55 0 410 65 1)),
  (.splitT 0 (.leaf .Y150_55 0 411 63 1) (.leaf .Y150_55 0 410 64 1)),
  (.splitT 0 (.leaf .Y150_55 0 410 63 1) (.leaf .Y150_55 0 410 63 1)),
  (.splitT 0 (.leaf .Y150_55 0 410 62 1) (.leaf .Y150_55 0 409 63 1)),
  (.splitT 0 (.leaf .Y150_55 0 410 61 1) (.leaf .Y150_55 0 409 62 1)),
  (.splitT 0 (.leaf .Y150_55 0 410 60 1) (.leaf .Y150_55 0 409 61 1)),
  (.splitT 0 (.leaf .Y150_55 0 409 59 1) (.leaf .Y150_55 0 409 59 1)),
  (.splitT 0 (.leaf .Y150_55 0 409 58 1) (.leaf .Y150_55 0 408 59 1)),
  (.splitT 0 (.leaf .Y150_55 0 409 57 1) (.leaf .Y150_55 0 408 58 1)),
  (.splitT 0 (.leaf .Y150_55 0 409 57 1) (.leaf .Y150_55 0 408 58 1)),
  (.splitT 0 (.leaf .Y150_55 0 408 57 1) (.leaf .Y150_55 0 408 57 1)),
  (.splitT 0 (.leaf .Y150_55 0 408 56 1) (.leaf .Y150_55 0 408 56 1)),
  (.splitT 0 (.leaf .Y150_55 0 408 55 1) (.leaf .Y150_55 0 407 56 1)),
  (.splitT 0 (.leaf .Y150_55 0 408 54 1) (.leaf .Y150_55 0 407 55 1)),
  (.splitT 0 (.leaf .Y150_55 0 408 53 1) (.leaf .Y150_55 0 407 54 1)),
  (.splitT 0 (.leaf .Y150_55 0 407 53 1) (.leaf .Y150_55 0 407 53 1)),
  (.splitT 0 (.leaf .Y150_55 0 407 52 1) (.leaf .Y150_55 0 406 53 1)),
  (.splitT 0 (.leaf .Y150_55 0 407 51 1) (.leaf .Y150_55 0 406 52 1)),
  (.splitT 0 (.leaf .Y150_55 0 407 50 1) (.leaf .Y150_55 0 406 51 1)),
  (.splitT 0 (.leaf .Y150_55 0 406 51 1) (.leaf .Y150_55 0 406 51 1)),
  (.splitT 0 (.leaf .Y150_55 0 406 50 1) (.leaf .Y150_55 0 406 50 1)),
  (.splitT 0 (.leaf .Y150_55 0 406 49 1) (.leaf .Y150_55 0 405 50 1)),
  (.splitT 0 (.leaf .Y150_55 0 406 48 1) (.leaf .Y150_55 0 405 49 1)),
  (.splitT 0 (.leaf .Y150_55 0 406 47 1) (.leaf .Y150_55 0 405 48 1)),
  (.splitT 0 (.leaf .Y150_55 0 405 48 1) (.leaf .Y150_55 0 405 48 1)),
  (.splitT 0 (.leaf .Y150_55 0 405 47 1) (.leaf .Y150_55 0 405 47 1)),
  (.splitT 0 (.leaf .Y150_55 0 405 46 1) (.leaf .Y150_55 0 404 47 1))]
private theorem readyslice346_68:Ready 346 349 68 138:=by
  apply ready_batch slice346_68 rfl
  decide +kernel

theorem ready346:Ready 346 349 0 138:=
  (ready_append readyslice346_0 (ready_append readyslice346_32 (ready_append readyslice346_39 (ready_append readyslice346_46 (ready_append readyslice346_52 (ready_append readyslice346_58 (ready_append readyslice346_63 readyslice346_68)))))))

end Koala6979.Pass86
