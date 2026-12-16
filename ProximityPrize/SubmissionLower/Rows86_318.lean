import ProximityPrize.SubmissionLower.Arithmetic86

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace Koala6979.Pass86
private def slice318_0:List Tree:=[
  (.leaf .Y144_52 0 412 17 1),
  (.leaf .Y144_52 0 413 17 1),
  (.leaf .Y144_52 0 414 17 1),
  (.splitT 0 (.leaf .Y144_52 0 415 18 1) (.leaf .Y144_52 0 415 18 1)),
  (.splitT 0 (.leaf .Y144_52 0 416 19 1) (.leaf .Y144_52 0 416 19 1)),
  (.splitT 0 (.leaf .Y144_52 0 418 18 1) (.leaf .Y144_52 0 418 18 1)),
  (.splitT 0 (.leaf .Y144_52 0 419 19 1) (.leaf .Y144_52 0 419 19 1)),
  (.splitT 0 (.leaf .Y144_52 0 420 20 1) (.leaf .Y144_52 0 420 20 1)),
  (.splitT 0 (.leaf .Y144_52 0 422 20 1) (.leaf .Y144_52 0 422 20 1)),
  (.splitT 0 (.leaf .Y144_52 0 423 20 1) (.leaf .Y144_52 0 423 20 1)),
  (.splitT 0 (.leaf .Y144_52 0 425 20 1) (.leaf .Y144_52 0 425 20 1)),
  (.splitT 0 (.leaf .Y144_52 0 426 21 1) (.leaf .Y144_52 0 426 21 1)),
  (.splitT 0 (.leaf .Y144_52 0 428 21 1) (.leaf .Y144_52 0 428 21 1)),
  (.splitT 0 (.leaf .Y144_52 0 430 22 1) (.leaf .Y144_52 0 430 22 1)),
  (.splitT 0 (.leaf .Y144_52 0 403 51 1) (.leaf .Y144_52 0 403 51 1)),
  (.splitT 0 (.leaf .Y144_52 0 406 50 1) (.leaf .Y144_52 0 406 50 1)),
  (.splitT 0 (.leaf .Y144_52 0 408 51 1) (.leaf .Y144_52 0 408 51 1)),
  (.splitT 0 (.leaf .Y144_52 0 410 51 1) (.leaf .Y144_52 0 410 51 1)),
  (.splitT 0 (.leaf .Y144_52 0 412 52 1) (.leaf .Y144_52 0 412 52 1)),
  (.splitT 0 (.leaf .Y144_52 0 414 53 1) (.leaf .Y144_52 0 414 53 1)),
  (.splitT 0 (.leaf .Y144_52 0 416 53 1) (.leaf .Y144_52 0 416 53 1)),
  (.splitT 0 (.leaf .Y144_52 0 418 54 1) (.leaf .Y144_52 0 418 54 1)),
  (.splitT 0 (.leaf .Y144_52 0 418 57 1) (.leaf .Y144_52 0 418 57 1)),
  (.splitT 0 (.leaf .Y144_52 0 422 57 1) (.leaf .Y144_52 0 421 58 1)),
  (.splitT 0 (.leaf .Y151_50 0 419 63 1) (.leaf .Y151_50 0 419 63 1)),
  (.splitT 0 (.leaf .Y144_52 0 425 31 2) (.leaf .Y144_52 0 425 31 2)),
  (.splitT 0 (.leaf .Y151_50 0 418 24 3) (.leaf .Y151_50 0 418 24 3)),
  (.splitT 0 (.leaf .Y151_50 0 418 15 5) (.leaf .Y151_50 0 418 15 5)),
  (.splitT 0 (.leaf .Y151_50 0 417 4 20) (.leaf .Y151_50 0 417 4 20)),
  (.splitB 192 (.splitT 0 (.leaf .Y143_58 96 407 65 1) (.leaf .Y143_58 96 407 65 1)) (.splitT 0 (.leaf .Y151_50 0 417 2 41) (.leaf .Y151_50 0 417 2 41))),
  (.splitT 0 (.splitB 190 (.leaf .Y143_58 96 407 65 1) (.leaf .Y151_50 0 417 1 84)) (.splitB 191 (.leaf .Y143_58 96 407 65 1) (.leaf .Y151_50 0 417 3 28)))]
private theorem readyslice318_0:Ready 318 332 0 31:=by
  apply ready_batch slice318_0 rfl
  decide +kernel
private def slice318_31:List Tree:=[
  (.splitB 189 (.splitT 0 (.leaf .Y143_58 96 407 65 1) (.leaf .Y143_58 96 407 65 1)) (.splitT 0 (.leaf .Y151_50 0 418 2 42) (.leaf .Y144_52 0 415 2 44))),
  (.splitB 187 (.splitT 0 (.leaf .Y143_58 96 407 65 1) (.leaf .Y143_58 96 407 65 1)) (.splitT 0 (.leaf .Y144_52 0 416 2 44) (.leaf .Y144_52 0 416 2 44))),
  (.splitB 185 (.splitT 0 (.leaf .Y143_58 96 407 65 1) (.leaf .Y148_56 96 409 80 1)) (.splitT 0 (.leaf .Y144_52 0 415 3 30) (.leaf .Y144_52 0 417 2 44))),
  (.splitB 182 (.splitT 0 (.leaf .Y143_58 96 407 65 1) (.leaf .Y148_56 96 410 79 1)) (.splitT 0 (.leaf .Y144_52 0 416 1 92) (.leaf .Y144_52 0 416 1 92)))]
private theorem readyslice318_31:Ready 318 332 31 35:=by
  apply ready_batch slice318_31 rfl
  decide +kernel
private def slice318_35:List Tree:=[
  (.splitB 180 (.splitT 0 (.leaf .Y143_58 96 407 65 1) (.leaf .Y148_56 96 411 78 1)) (.splitT 0 (.leaf .Y144_52 0 414 2 48) (.leaf .Y144_52 0 416 2 47))),
  (.splitB 177 (.splitT 0 (.leaf .Y143_58 96 408 64 1) (.leaf .Y148_55 96 411 44 2)) (.splitT 0 (.leaf .Y144_52 0 414 1 99) (.leaf .Y144_52 0 414 1 99))),
  (.splitB 175 (.splitT 0 (.leaf .Y143_58 96 407 65 1) (.leaf .Y148_55 96 411 44 2)) (.splitT 0 (.leaf .Y144_52 0 413 2 51) (.leaf .Y144_52 0 413 2 51)))]
private theorem readyslice318_35:Ready 318 332 35 38:=by
  apply ready_batch slice318_35 rfl
  decide +kernel
private def slice318_38:List Tree:=[
  (.splitB 172 (.splitT 0 (.leaf .Y143_58 96 407 65 1) (.leaf .Y148_55 96 410 44 2)) (.splitT 0 (.leaf .Y144_52 0 414 1 104) (.leaf .Y144_52 0 415 1 103))),
  (.splitB 169 (.splitT 0 (.leaf .Y143_58 96 408 64 1) (.leaf .Y141_55 96 411 11 8)) (.splitT 0 (.leaf .Y144_52 0 413 1 109) (.leaf .Y144_52 0 412 1 110)))]
private theorem readyslice318_38:Ready 318 332 38 40:=by
  apply ready_batch slice318_38 rfl
  decide +kernel
private def slice318_40:List Tree:=[
  (.splitB 167 (.splitT 0 (.leaf .Y143_58 96 407 65 1) (.leaf .Y141_55 96 412 10 9)) (.splitT 0 (.leaf .Y144_52 0 414 2 55) (.leaf .Y144_52 0 414 2 55))),
  (.splitB 164 (.splitT 0 (.leaf .Y143_58 96 407 65 1) (.leaf .Y141_55 96 411 8 11)) (.splitT 0 (.leaf .Y144_52 0 412 2 57) (.leaf .Y144_52 0 412 2 57))),
  (.splitB 161 (.splitT 0 (.leaf .Y143_58 96 408 64 1) (.splitT 7 (.leaf .Y144_55 96 411 22 4) (.splitB 143 (.leaf .Y138_56 96 414 15 5) (.leaf .Y139_55 96 410 18 5)))) (.splitT 0 (.leaf .Y144_52 0 412 2 57) (.leaf .Y144_52 0 413 1 113)))]
private theorem readyslice318_40:Ready 318 332 40 43:=by
  apply ready_batch slice318_40 rfl
  decide +kernel
private def slice318_43:List Tree:=[
  (.splitB 158 (.splitT 0 (.leaf .Y143_58 96 407 65 1) (.splitT 7 (.leaf .Y141_55 96 413 5 17) (.splitB 139 (.leaf .Y144_55 96 414 21 4) (.leaf .Y139_55 96 409 18 5)))) (.splitT 0 (.leaf .Y144_52 0 412 2 57) (.leaf .Y144_52 0 410 2 58))),
  (.splitB 155 (.splitT 0 (.leaf .Y143_58 96 407 65 1) (.splitT 7 (.leaf .Y141_55 96 414 4 21) (.splitB 135 (.leaf .Y145_55 96 410 22 4) (.leaf .Y140_55 96 409 23 4)))) (.splitT 0 (.leaf .Y144_52 0 412 2 57) (.leaf .Y144_52 0 412 2 57))),
  (.splitT 0 (.splitB 151 (.leaf .Y143_58 96 408 64 1) (.leaf .Y139_53 0 411 1 105)) (.splitB 131 (.splitT 8 (.leaf .Y143_56 96 410 40 2) (.splitB 120 (.leaf .Y145_55 96 411 22 4) (.leaf .Y141_55 96 410 15 6))) (.splitB 152 (.splitT 8 (.leaf .Y149_54 96 412 39 2) (.splitB 142 (.leaf .Y139_55 96 410 18 5) (.leaf .Y141_54 96 410 17 6))) (.leaf .Y144_52 0 410 2 58))))]
private theorem readyslice318_43:Ready 318 332 43 46:=by
  apply ready_batch slice318_43 rfl
  decide +kernel
private def slice318_46:List Tree:=[
  (.splitT 0 (.splitB 147 (.leaf .Y143_58 96 407 65 1) (.leaf .Y139_53 0 410 1 106)) (.splitB 126 (.splitT 8 (.leaf .Y143_56 96 410 40 2) (.leaf .Y136_56 96 411 3 26)) (.splitB 148 (.splitT 8 (.leaf .Y141_55 96 414 28 3) (.splitB 137 (.leaf .Y140_55 96 410 22 4) (.leaf .Y136_55 96 409 15 6))) (.leaf .Y139_53 0 412 1 104)))),
  (.splitB 144 (.splitT 0 (.leaf .Y143_58 96 407 65 1) (.splitB 122 (.splitT 8 (.leaf .Y132_58 96 416 34 2) (.leaf .Y136_56 96 412 4 20)) (.splitT 8 (.leaf .Y141_55 96 414 28 3) (.leaf .Y141_54 96 412 1 97)))) (.splitT 0 (.leaf .Y139_53 0 410 2 53) (.leaf .Y139_53 0 412 1 104)))]
private theorem readyslice318_46:Ready 318 332 46 48:=by
  apply ready_batch slice318_46 rfl
  decide +kernel
private def slice318_48:List Tree:=[
  (.splitT 0 (.splitB 140 (.leaf .Y143_58 96 408 64 1) (.leaf .Y139_53 0 411 1 105)) (.splitB 118 (.splitT 8 (.leaf .Y148_55 96 410 30 3) (.splitB 106 (.leaf .Y133_57 96 416 13 5) (.leaf .Y140_55 96 410 9 10))) (.splitB 141 (.splitT 8 (.leaf .Y140_55 96 409 23 4) (.splitB 124 (.leaf .Y139_55 96 409 18 5) (.splitB 130 (.leaf .Y136_55 96 410 11 8) (.splitB 136 (.leaf .Y138_54 96 410 3 33) (.leaf .Y138_54 96 410 11 9))))) (.leaf .Y139_53 0 409 2 54)))),
  (.splitT 0 (.splitB 136 (.leaf .Y143_58 96 407 65 1) (.leaf .Y139_53 0 411 1 105)) (.splitB 113 (.splitT 8 (.leaf .Y148_55 96 411 29 3) (.splitB 101 (.leaf .Y148_55 96 411 29 3) (.leaf .Y136_56 96 410 16 5))) (.splitB 137 (.splitT 8 (.leaf .Y139_55 96 409 18 5) (.splitB 125 (.leaf .Y138_55 96 409 13 7) (.leaf .Y138_54 96 411 2 49))) (.leaf .Y139_53 0 409 2 54))))]
private theorem readyslice318_48:Ready 318 332 48 50:=by
  apply ready_batch slice318_48 rfl
  decide +kernel
private def slice318_50:List Tree:=[
  (.splitT 0 (.splitB 132 (.leaf .Y143_58 96 407 65 1) (.leaf .Y139_53 0 410 1 106)) (.splitB 109 (.splitT 8 (.leaf .Y148_55 96 412 29 3) (.leaf .Y136_56 96 411 6 13)) (.splitB 133 (.splitT 8 (.leaf .Y138_55 96 410 15 6) (.splitB 121 (.leaf .Y140_55 96 409 23 4) (.leaf .Y138_54 96 410 3 33))) (.leaf .Y139_53 0 410 2 53)))),
  (.splitT 0 (.splitB 128 (.leaf .Y143_58 96 408 64 1) (.leaf .Y139_53 0 410 1 106)) (.splitB 104 (.splitT 9 (.leaf .Y141_56 96 410 27 3) (.splitB 92 (.leaf .Y141_56 96 410 27 3) (.leaf .Y141_55 96 414 14 6))) (.splitB 129 (.splitT 9 (.leaf .Y136_55 96 409 6 15) (.splitB 111 (.leaf .Y138_55 96 409 13 7) (.splitB 117 (.leaf .Y136_55 96 414 12 7) (.splitB 123 (.leaf .Y138_54 96 410 3 33) (.splitB 126 (.leaf .Y132_55 96 409 7 13) (.leaf .Y130_55 96 411 1 87)))))) (.leaf .Y139_53 0 410 1 106))))]
private theorem readyslice318_50:Ready 318 332 50 52:=by
  apply ready_batch slice318_50 rfl
  decide +kernel
private def slice318_52:List Tree:=[
  (.splitT 0 (.splitB 124 (.leaf .Y143_58 96 407 65 1) (.leaf .Y139_53 0 411 1 105)) (.splitB 100 (.splitT 9 (.leaf .Y148_55 96 414 28 3) (.splitB 87 (.leaf .Y143_56 96 413 38 2) (.leaf .Y136_56 96 413 19 4))) (.splitB 125 (.splitT 9 (.leaf .Y136_55 96 409 7 13) (.splitB 113 (.leaf .Y136_55 96 409 7 13) (.splitB 119 (.leaf .Y128_56 96 411 4 22) (.leaf .Y137_54 96 411 7 14)))) (.leaf .Y139_53 0 411 1 105)))),
  (.splitB 120 (.splitT 0 (.leaf .Y143_58 96 407 65 1) (.splitB 95 (.splitT 9 (.leaf .Y143_56 96 411 39 2) (.leaf .Y136_56 96 411 9 9)) (.splitT 9 (.leaf .Y136_55 96 410 8 11) (.splitB 108 (.leaf .Y139_55 96 409 18 5) (.leaf .Y132_55 96 410 4 22))))) (.splitT 0 (.leaf .Y139_53 0 411 1 105) (.leaf .Y139_53 0 410 1 106)))]
private theorem readyslice318_52:Ready 318 332 52 54:=by
  apply ready_batch slice318_52 rfl
  decide +kernel
private def slice318_54:List Tree:=[
  (.splitT 0 (.splitB 115 (.leaf .Y143_58 96 407 65 1) (.leaf .Y139_53 0 409 1 107)) (.splitB 90 (.splitT 9 (.leaf .Y143_56 96 411 39 2) (.splitB 77 (.leaf .Y143_56 96 413 38 2) (.leaf .Y136_56 96 410 20 4))) (.splitB 116 (.splitT 9 (.leaf .Y136_55 96 410 8 11) (.splitB 97 (.leaf .Y140_55 96 409 23 4) (.splitB 103 (.leaf .Y136_55 96 411 15 6) (.splitB 110 (.leaf .Y132_55 96 410 4 22) (.splitB 113 (.leaf .Y130_55 96 411 3 29) (.leaf .Y129_55 96 410 2 44)))))) (.leaf .Y128_55 0 409 1 90))))]
private theorem readyslice318_54:Ready 318 332 54 55:=by
  apply ready_batch slice318_54 rfl
  decide +kernel
private def slice318_55:List Tree:=[
  (.splitB 110 (.splitT 0 (.leaf .Y143_58 96 407 65 1) (.splitB 85 (.splitT 9 (.leaf .Y140_57 96 421 60 1) (.leaf .Y136_56 96 412 11 7)) (.splitT 9 (.leaf .Y138_55 96 413 17 5) (.splitB 98 (.leaf .Y138_55 96 409 15 6) (.splitB 104 (.leaf .Y136_55 96 414 21 4) (.leaf .Y132_55 96 410 11 8)))))) (.splitT 0 (.leaf .Y128_55 0 410 1 89) (.leaf .Y128_55 0 411 1 88))),
  (.splitT 0 (.splitB 104 (.leaf .Y143_58 96 407 65 1) (.leaf .Y128_55 0 411 1 88)) (.splitB 79 (.splitT 9 (.leaf .Y137_58 96 408 64 1) (.leaf .Y128_58 96 411 30 3)) (.splitB 103 (.splitT 9 (.leaf .Y141_55 96 408 23 4) (.splitB 91 (.leaf .Y136_56 96 408 27 3) (.leaf .Y141_54 96 410 11 9))) (.leaf .Y128_55 0 410 1 89))))]
private theorem readyslice318_55:Ready 318 332 55 57:=by
  apply ready_batch slice318_55 rfl
  decide +kernel
private def slice318_57:List Tree:=[
  (.splitB 97 (.splitT 0 (.leaf .Y143_58 96 407 65 1) (.splitB 73 (.splitT 10 (.leaf .Y137_58 96 408 64 1) (.leaf .Y128_58 96 411 30 3)) (.splitT 10 (.leaf .Y141_55 96 411 26 3) (.splitB 85 (.leaf .Y141_55 96 408 23 4) (.leaf .Y132_55 96 410 4 22))))) (.splitT 0 (.leaf .Y128_55 0 411 1 88) (.leaf .Y128_55 0 411 1 88))),
  (.splitT 0 (.splitB 89 (.leaf .Y143_58 96 407 65 1) (.leaf .Y123_56 0 411 1 108)) (.splitB 67 (.splitT 10 (.leaf .Y148_56 96 421 60 1) (.leaf .Y132_58 96 423 61 1)) (.splitB 90 (.splitT 10 (.leaf .Y144_55 96 411 36 2) (.leaf .Y128_56 96 413 2 43)) (.leaf .Y128_55 0 411 1 88))))]
private theorem readyslice318_57:Ready 318 332 57 59:=by
  apply ready_batch slice318_57 rfl
  decide +kernel
private def slice318_59:List Tree:=[
  (.splitB 81 (.splitT 0 (.leaf .Y143_58 96 406 66 1) (.splitT 10 (.leaf .Y138_56 96 410 22 3) (.splitB 60 (.leaf .Y137_58 96 408 64 1) (.leaf .Y136_56 96 409 27 3)))) (.splitT 0 (.leaf .Y123_56 0 412 1 107) (.leaf .Y123_56 0 412 1 107))),
  (.splitT 0 (.splitB 71 (.leaf .Y143_58 96 406 66 1) (.leaf .Y118_57 0 413 1 128)) (.splitB 73 (.leaf .Y118_58 96 415 1 126) (.leaf .Y123_56 0 411 1 108)))]
private theorem readyslice318_59:Ready 318 332 59 61:=by
  apply ready_batch slice318_59 rfl
  decide +kernel
private def slice318_61:List Tree:=[
  (.splitT 0 (.splitB 60 (.leaf .Y143_58 96 406 66 1) (.leaf .Y118_57 0 413 1 128)) (.splitB 62 (.leaf .Y128_58 96 411 44 2) (.leaf .Y118_57 0 413 1 128))),
  (.splitT 0 (.splitB 48 (.leaf .Y143_58 96 406 66 1) (.leaf .Y118_57 0 412 1 129)) (.splitB 50 (.leaf .Y128_58 96 410 45 2) (.leaf .Y118_57 0 413 1 128)))]
private theorem readyslice318_61:Ready 318 332 61 63:=by
  apply ready_batch slice318_61 rfl
  decide +kernel
private def slice318_63:List Tree:=[
  (.splitT 0 (.splitB 37 (.leaf .Y143_58 96 406 66 1) (.leaf .Y118_57 0 414 1 127)) (.splitB 41 (.leaf .Y118_58 96 413 16 8) (.leaf .Y118_57 0 413 1 128))),
  (.splitT 0 (.splitB 25 (.leaf .Y143_58 96 406 66 1) (.leaf .Y118_57 0 414 1 127)) (.splitB 28 (.leaf .Y118_58 96 412 22 6) (.leaf .Y118_57 0 413 1 128)))]
private theorem readyslice318_63:Ready 318 332 63 65:=by
  apply ready_batch slice318_63 rfl
  decide +kernel
private def slice318_65:List Tree:=[
  (.splitT 0 (.leaf .Y118_57 0 415 6 21) (.leaf .Y118_57 0 413 4 32)),
  (.splitT 0 (.leaf .Y118_57 0 415 14 9) (.leaf .Y118_57 0 412 10 13)),
  (.splitT 0 (.leaf .Y118_57 0 414 21 6) (.leaf .Y118_57 0 412 19 7)),
  (.splitT 0 (.leaf .Y118_57 0 411 26 5) (.leaf .Y118_57 0 411 26 5)),
  (.splitT 0 (.leaf .Y118_57 0 410 31 4) (.leaf .Y118_57 0 410 31 4)),
  (.splitT 0 (.leaf .Y118_57 0 411 40 3) (.leaf .Y118_57 0 414 39 3)),
  (.splitT 0 (.leaf .Y118_57 0 409 40 3) (.leaf .Y118_57 0 409 40 3)),
  (.splitT 0 (.leaf .Y118_57 0 416 55 2) (.leaf .Y118_57 0 409 39 3)),
  (.splitT 0 (.leaf .Y118_57 0 411 56 2) (.leaf .Y118_57 0 411 56 2)),
  (.splitT 0 (.leaf .Y118_57 0 407 57 2) (.leaf .Y118_57 0 407 57 2)),
  (.splitT 0 (.leaf .Y118_57 0 407 56 2) (.leaf .Y118_57 0 407 56 2)),
  (.splitT 0 (.leaf .Y118_57 0 406 55 2) (.leaf .Y118_57 0 406 55 2)),
  (.splitT 0 (.leaf .Y118_57 0 406 54 2) (.leaf .Y118_57 0 406 54 2)),
  (.splitT 0 (.leaf .Y118_57 0 417 94 1) (.leaf .Y139_53 0 411 50 2)),
  (.splitT 0 (.leaf .Y118_57 0 413 96 1) (.leaf .Y118_57 0 415 94 1)),
  (.splitT 0 (.leaf .Y118_57 0 410 97 1) (.leaf .Y118_57 0 411 96 1)),
  (.splitT 0 (.leaf .Y118_57 0 408 96 1) (.leaf .Y118_57 0 408 96 1)),
  (.splitT 0 (.leaf .Y118_57 0 405 97 1) (.leaf .Y118_57 0 406 96 1)),
  (.splitT 0 (.leaf .Y139_53 0 415 85 1) (.leaf .Y139_53 0 416 84 1)),
  (.splitT 0 (.leaf .Y144_52 0 417 81 1) (.leaf .Y139_53 0 412 86 1)),
  (.splitT 0 (.leaf .Y144_52 0 411 85 1) (.leaf .Y144_52 0 411 85 1)),
  (.splitT 0 (.leaf .Y144_52 0 408 86 1) (.leaf .Y144_52 0 408 86 1)),
  (.splitT 0 (.leaf .Y144_52 0 405 88 1) (.leaf .Y144_52 0 406 87 1)),
  (.splitT 0 (.leaf .Y144_52 0 403 88 1) (.leaf .Y144_52 0 403 88 1)),
  (.splitT 0 (.leaf .Y144_52 0 402 87 1) (.leaf .Y144_52 0 402 87 1)),
  (.splitT 0 (.leaf .Y144_52 0 402 85 1) (.leaf .Y144_52 0 402 85 1)),
  (.splitT 0 (.leaf .Y144_52 0 401 84 1) (.leaf .Y144_52 0 401 84 1)),
  (.splitT 0 (.leaf .Y144_52 0 401 83 1) (.leaf .Y144_52 0 401 83 1)),
  (.splitT 0 (.leaf .Y144_52 0 400 82 1) (.leaf .Y144_52 0 400 82 1)),
  (.splitT 0 (.leaf .Y144_52 0 400 81 1) (.leaf .Y144_52 0 400 81 1)),
  (.splitT 0 (.leaf .Y144_52 0 400 79 1) (.leaf .Y144_52 0 400 79 1)),
  (.splitT 0 (.leaf .Y144_52 0 400 78 1) (.leaf .Y144_52 0 400 78 1)),
  (.splitT 0 (.leaf .Y144_52 0 399 77 1) (.leaf .Y144_52 0 399 77 1)),
  (.splitT 0 (.leaf .Y144_52 0 399 76 1) (.leaf .Y144_52 0 399 76 1)),
  (.splitT 0 (.leaf .Y144_52 0 399 74 1) (.leaf .Y144_52 0 399 74 1)),
  (.splitT 0 (.leaf .Y144_52 0 398 74 1) (.leaf .Y144_52 0 398 74 1)),
  (.splitT 0 (.leaf .Y144_52 0 398 72 1) (.leaf .Y144_52 0 398 72 1)),
  (.splitT 0 (.leaf .Y144_52 0 398 71 1) (.leaf .Y144_52 0 398 71 1)),
  (.splitT 0 (.leaf .Y144_52 0 398 70 1) (.leaf .Y144_52 0 397 71 1)),
  (.splitT 0 (.leaf .Y144_52 0 397 69 1) (.leaf .Y144_52 0 397 69 1)),
  (.splitT 0 (.leaf .Y144_52 0 397 68 1) (.leaf .Y144_52 0 397 68 1)),
  (.splitT 0 (.leaf .Y144_52 0 397 67 1) (.leaf .Y144_52 0 397 67 1)),
  (.splitT 0 (.leaf .Y144_52 0 396 67 1) (.leaf .Y144_52 0 396 67 1)),
  (.splitT 0 (.leaf .Y144_52 0 396 65 1) (.leaf .Y144_52 0 396 65 1)),
  (.splitT 0 (.leaf .Y144_52 0 396 64 1) (.leaf .Y144_52 0 396 64 1)),
  (.splitT 0 (.leaf .Y144_52 0 396 63 1) (.leaf .Y144_52 0 396 63 1)),
  (.splitT 0 (.leaf .Y144_52 0 395 63 1) (.leaf .Y144_52 0 395 63 1)),
  (.splitT 0 (.leaf .Y144_52 0 395 62 1) (.leaf .Y144_52 0 395 62 1)),
  (.splitT 0 (.leaf .Y144_52 0 395 61 1) (.leaf .Y144_52 0 395 61 1)),
  (.splitT 0 (.leaf .Y144_52 0 394 61 1) (.leaf .Y144_52 0 394 61 1)),
  (.splitT 0 (.leaf .Y144_52 0 394 60 1) (.leaf .Y144_52 0 394 60 1))]
private theorem readyslice318_65:Ready 318 332 65 116:=by
  apply ready_batch slice318_65 rfl
  decide +kernel
private def slice318_116:List Tree:=[
  (.splitT 0 (.leaf .Y144_52 0 394 59 1) (.leaf .Y144_52 0 394 59 1)),
  (.splitT 0 (.leaf .Y144_52 0 394 57 1) (.leaf .Y144_52 0 394 57 1)),
  (.splitT 0 (.leaf .Y144_52 0 393 57 1) (.leaf .Y144_52 0 393 57 1)),
  (.splitT 0 (.leaf .Y144_52 0 393 56 1) (.leaf .Y144_52 0 393 56 1)),
  (.splitT 0 (.leaf .Y144_52 0 393 56 1) (.leaf .Y144_52 0 393 56 1)),
  (.splitT 0 (.leaf .Y144_52 0 393 55 1) (.leaf .Y144_52 0 393 55 1)),
  (.splitT 0 (.leaf .Y144_52 0 392 55 1) (.leaf .Y144_52 0 392 55 1)),
  (.splitT 0 (.leaf .Y144_52 0 392 54 1) (.leaf .Y144_52 0 392 54 1)),
  (.splitT 0 (.leaf .Y144_52 0 392 53 1) (.leaf .Y144_52 0 392 53 1))]
private theorem readyslice318_116:Ready 318 332 116 125:=by
  apply ready_batch slice318_116 rfl
  decide +kernel

theorem ready318:Ready 318 332 0 125:=
  (ready_append readyslice318_0 (ready_append readyslice318_31 (ready_append readyslice318_35 (ready_append readyslice318_38 (ready_append readyslice318_40 (ready_append readyslice318_43 (ready_append readyslice318_46 (ready_append readyslice318_48 (ready_append readyslice318_50 (ready_append readyslice318_52 (ready_append readyslice318_54 (ready_append readyslice318_55 (ready_append readyslice318_57 (ready_append readyslice318_59 (ready_append readyslice318_61 (ready_append readyslice318_63 (ready_append readyslice318_65 readyslice318_116)))))))))))))))))

end Koala6979.Pass86
