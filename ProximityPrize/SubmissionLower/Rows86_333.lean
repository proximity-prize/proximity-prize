import ProximityPrize.SubmissionLower.Arithmetic86

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace Koala6979.Pass86
private def slice333_0:List Tree:=[
  (.leaf .Y148_53 0 422 17 1),
  (.leaf .Y148_53 0 423 17 1),
  (.leaf .Y148_53 0 424 17 1),
  (.splitT 0 (.leaf .Y148_53 0 425 18 1) (.leaf .Y148_53 0 425 18 1)),
  (.splitT 0 (.leaf .Y148_53 0 427 18 1) (.leaf .Y148_53 0 427 18 1)),
  (.splitT 0 (.leaf .Y148_53 0 428 18 1) (.leaf .Y148_53 0 428 18 1)),
  (.splitT 0 (.leaf .Y148_53 0 429 19 1) (.leaf .Y148_53 0 429 19 1)),
  (.splitT 0 (.leaf .Y148_53 0 404 46 1) (.leaf .Y148_53 0 404 46 1)),
  (.splitT 0 (.leaf .Y148_53 0 405 47 1) (.leaf .Y148_53 0 405 47 1)),
  (.splitT 0 (.leaf .Y148_53 0 407 46 1) (.leaf .Y148_53 0 407 46 1)),
  (.splitT 0 (.leaf .Y148_53 0 408 47 1) (.leaf .Y148_53 0 408 47 1)),
  (.splitT 0 (.leaf .Y148_53 0 409 48 1) (.leaf .Y148_53 0 409 48 1)),
  (.splitT 0 (.leaf .Y148_53 0 411 48 1) (.leaf .Y148_53 0 411 48 1)),
  (.splitT 0 (.leaf .Y148_53 0 413 49 1) (.leaf .Y148_53 0 413 49 1)),
  (.splitT 0 (.leaf .Y148_53 0 414 50 1) (.leaf .Y148_53 0 414 50 1)),
  (.splitT 0 (.leaf .Y148_53 0 416 50 1) (.leaf .Y148_53 0 416 50 1)),
  (.splitT 0 (.leaf .Y148_53 0 418 51 1) (.leaf .Y148_53 0 418 51 1)),
  (.splitT 0 (.leaf .Y148_53 0 420 51 1) (.leaf .Y148_53 0 420 51 1)),
  (.splitT 0 (.leaf .Y148_53 0 422 52 1) (.leaf .Y148_53 0 422 52 1)),
  (.splitT 0 (.leaf .Y148_53 0 424 53 1) (.leaf .Y148_53 0 424 53 1)),
  (.splitT 0 (.leaf .Y148_53 0 424 55 1) (.leaf .Y148_53 0 424 55 1)),
  (.splitT 0 (.leaf .Y148_53 0 424 58 1) (.leaf .Y148_53 0 424 58 1)),
  (.splitT 0 (.leaf .Y148_53 0 424 61 1) (.leaf .Y148_53 0 424 61 1)),
  (.splitT 0 (.leaf .Y148_53 0 429 60 1) (.leaf .Y148_53 0 429 60 1)),
  (.splitT 0 (.leaf .Y148_53 0 423 18 4) (.leaf .Y148_53 0 423 18 4)),
  (.splitT 0 (.leaf .Y148_53 0 423 13 6) (.leaf .Y148_53 0 424 12 6)),
  (.splitT 0 (.leaf .Y148_53 0 425 2 37) (.leaf .Y148_53 0 423 2 38)),
  (.splitT 0 (.splitB 202 (.leaf .Y143_58 86 414 58 1) (.leaf .Y148_53 0 423 1 78)) (.splitB 203 (.leaf .Y143_58 86 414 58 1) (.leaf .Y148_53 0 422 3 26))),
  (.splitB 201 (.splitT 0 (.leaf .Y143_58 86 414 58 1) (.leaf .Y143_58 86 414 58 1)) (.splitT 0 (.leaf .Y148_53 0 422 3 27) (.leaf .Y148_53 0 424 2 39)))]
private theorem readyslice333_0:Ready 333 342 0 29:=by
  apply ready_batch slice333_0 rfl
  decide +kernel
private def slice333_29:List Tree:=[
  (.splitB 199 (.splitT 0 (.leaf .Y143_58 86 414 58 1) (.leaf .Y143_58 86 414 58 1)) (.splitT 0 (.leaf .Y148_53 0 423 2 40) (.leaf .Y148_53 0 421 2 41))),
  (.splitB 197 (.splitT 0 (.leaf .Y143_58 86 414 58 1) (.leaf .Y143_58 86 414 58 1)) (.splitT 0 (.leaf .Y148_53 0 421 2 42) (.leaf .Y148_53 0 421 1 84))),
  (.splitB 195 (.splitT 0 (.leaf .Y143_58 86 414 58 1) (.leaf .Y143_58 86 414 58 1)) (.splitT 0 (.leaf .Y148_53 0 422 1 85) (.leaf .Y148_53 0 421 1 86)))]
private theorem readyslice333_29:Ready 333 342 29 32:=by
  apply ready_batch slice333_29 rfl
  decide +kernel
private def slice333_32:List Tree:=[
  (.splitB 193 (.splitT 0 (.leaf .Y143_58 86 415 57 1) (.leaf .Y143_58 86 414 58 1)) (.splitT 0 (.leaf .Y148_53 0 422 1 86) (.leaf .Y148_53 0 421 1 87))),
  (.splitT 0 (.splitB 191 (.leaf .Y143_58 86 415 57 1) (.leaf .Y148_53 0 422 1 88)) (.splitB 192 (.leaf .Y143_58 86 415 57 1) (.leaf .Y148_53 0 421 2 44))),
  (.splitB 189 (.splitT 0 (.leaf .Y143_58 86 415 57 1) (.leaf .Y143_58 86 415 57 1)) (.splitT 0 (.leaf .Y148_53 0 421 1 91) (.leaf .Y148_53 0 420 1 92)))]
private theorem readyslice333_32:Ready 333 342 32 35:=by
  apply ready_batch slice333_32 rfl
  decide +kernel
private def slice333_35:List Tree:=[
  (.splitB 187 (.splitT 0 (.leaf .Y143_58 86 415 57 1) (.leaf .Y143_58 86 415 57 1)) (.splitT 0 (.leaf .Y148_53 0 420 2 47) (.leaf .Y148_53 0 421 1 93))),
  (.splitB 185 (.splitT 0 (.leaf .Y143_58 86 415 57 1) (.leaf .Y148_56 86 424 65 1)) (.splitT 0 (.leaf .Y148_53 0 421 2 47) (.leaf .Y148_53 0 420 1 95))),
  (.splitT 0 (.splitB 182 (.leaf .Y143_58 86 415 57 1) (.leaf .Y148_53 0 419 1 97)) (.splitB 183 (.leaf .Y148_56 86 425 64 1) (.leaf .Y148_53 0 420 2 48)))]
private theorem readyslice333_35:Ready 333 342 35 38:=by
  apply ready_batch slice333_35 rfl
  decide +kernel
private def slice333_38:List Tree:=[
  (.splitB 180 (.splitT 0 (.leaf .Y143_58 86 415 57 1) (.leaf .Y148_56 86 426 63 1)) (.splitT 0 (.leaf .Y148_53 0 418 2 49) (.leaf .Y148_53 0 419 1 97))),
  (.splitT 0 (.splitB 177 (.leaf .Y143_58 86 415 57 1) (.leaf .Y148_53 0 418 1 98)) (.splitB 178 (.leaf .Y144_56 86 420 23 3) (.leaf .Y148_53 0 419 1 97)))]
private theorem readyslice333_38:Ready 333 342 38 40:=by
  apply ready_batch slice333_38 rfl
  decide +kernel
private def slice333_40:List Tree:=[
  (.splitB 175 (.splitT 0 (.leaf .Y143_58 86 415 57 1) (.leaf .Y144_56 86 418 18 4)) (.splitT 0 (.leaf .Y148_53 0 417 2 50) (.leaf .Y148_53 0 417 1 99))),
  (.splitT 0 (.splitB 172 (.leaf .Y143_58 86 415 57 1) (.leaf .Y148_53 0 418 1 98)) (.splitB 173 (.leaf .Y144_56 86 418 18 4) (.leaf .Y148_53 0 418 2 49))),
  (.splitT 0 (.splitB 170 (.leaf .Y143_58 86 415 57 1) (.leaf .Y148_53 0 418 2 49)) (.splitB 171 (.splitT 7 (.leaf .Y146_56 86 423 33 2) (.splitB 148 (.leaf .Y146_56 86 425 32 2) (.leaf .Y141_56 86 416 19 4))) (.leaf .Y148_53 0 418 2 49)))]
private theorem readyslice333_40:Ready 333 342 40 43:=by
  apply ready_batch slice333_40 rfl
  decide +kernel
private def slice333_43:List Tree:=[
  (.splitT 0 (.splitB 167 (.leaf .Y143_58 86 415 57 1) (.leaf .Y148_53 0 416 2 50)) (.splitB 168 (.splitT 7 (.leaf .Y144_56 86 420 18 4) (.splitB 144 (.leaf .Y137_58 86 416 28 2) (.leaf .Y141_56 86 416 19 4))) (.leaf .Y148_53 0 418 2 49))),
  (.splitT 0 (.splitB 163 (.leaf .Y143_58 86 415 57 1) (.leaf .Y143_54 0 417 1 92)) (.splitB 164 (.splitT 7 (.leaf .Y143_56 86 419 9 8) (.splitB 139 (.leaf .Y138_58 86 427 45 1) (.leaf .Y143_56 86 423 33 2))) (.leaf .Y143_54 0 416 1 93))),
  (.splitT 0 (.splitB 159 (.leaf .Y143_58 86 415 57 1) (.leaf .Y143_54 0 416 1 93)) (.splitB 135 (.splitT 8 (.leaf .Y138_58 86 426 46 1) (.leaf .Y138_57 86 418 5 13)) (.splitB 161 (.splitT 8 (.leaf .Y146_56 86 422 53 1) (.splitB 148 (.leaf .Y148_55 86 415 28 3) (.leaf .Y144_55 86 415 21 4))) (.leaf .Y143_54 0 416 1 93))))]
private theorem readyslice333_43:Ready 333 342 43 46:=by
  apply ready_batch slice333_43 rfl
  decide +kernel
private def slice333_46:List Tree:=[
  (.splitT 0 (.splitB 156 (.leaf .Y143_58 86 415 57 1) (.leaf .Y143_54 0 417 1 92)) (.splitB 131 (.splitT 8 (.leaf .Y138_58 86 425 47 1) (.leaf .Y139_57 86 417 13 5)) (.splitB 157 (.splitT 8 (.leaf .Y143_56 86 419 34 2) (.splitB 144 (.leaf .Y144_56 86 416 37 2) (.leaf .Y145_55 86 417 27 3))) (.leaf .Y143_54 0 415 1 94)))),
  (.splitT 0 (.splitB 153 (.leaf .Y143_58 86 415 57 1) (.leaf .Y143_54 0 415 2 46)) (.splitB 127 (.splitT 8 (.leaf .Y138_58 86 424 48 1) (.leaf .Y146_56 86 418 24 3)) (.splitB 154 (.splitT 8 (.leaf .Y138_57 86 419 31 2) (.splitB 141 (.leaf .Y144_56 86 416 37 2) (.leaf .Y141_56 86 414 25 3))) (.leaf .Y143_54 0 417 1 92))))]
private theorem readyslice333_46:Ready 333 342 46 48:=by
  apply ready_batch slice333_46 rfl
  decide +kernel
private def slice333_48:List Tree:=[
  (.splitT 0 (.splitB 150 (.leaf .Y143_58 86 415 57 1) (.leaf .Y143_54 0 415 2 46)) (.splitB 123 (.splitT 8 (.leaf .Y138_58 86 423 49 1) (.splitB 109 (.leaf .Y148_56 86 421 34 2) (.leaf .Y144_56 86 417 24 3))) (.splitB 151 (.splitT 8 (.leaf .Y141_56 86 415 19 4) (.splitB 137 (.leaf .Y145_55 86 418 10 8) (.splitB 144 (.leaf .Y144_55 86 416 21 4) (.leaf .Y141_55 86 414 11 8)))) (.leaf .Y138_55 0 416 1 82)))),
  (.splitT 0 (.splitB 146 (.leaf .Y143_58 86 415 57 1) (.leaf .Y143_54 0 416 1 91)) (.splitB 118 (.splitT 8 (.leaf .Y137_58 86 429 43 1) (.leaf .Y143_56 86 417 3 24)) (.splitB 147 (.splitT 8 (.leaf .Y141_56 86 415 19 4) (.splitB 133 (.leaf .Y141_56 86 417 18 4) (.leaf .Y141_55 86 417 3 27))) (.leaf .Y138_55 0 417 1 81))))]
private theorem readyslice333_48:Ready 333 342 48 50:=by
  apply ready_batch slice333_48 rfl
  decide +kernel
private def slice333_50:List Tree:=[
  (.splitB 142 (.splitT 0 (.leaf .Y143_58 86 415 57 1) (.splitB 113 (.splitT 8 (.leaf .Y137_58 86 427 45 1) (.leaf .Y139_57 86 418 16 4)) (.splitT 8 (.leaf .Y141_56 86 415 19 4) (.splitB 128 (.leaf .Y143_56 86 414 25 3) (.leaf .Y138_56 86 419 14 5))))) (.splitT 0 (.leaf .Y138_55 0 415 1 83) (.leaf .Y138_55 0 416 1 82))),
  (.splitB 138 (.splitT 0 (.leaf .Y143_58 86 415 57 1) (.splitB 109 (.splitT 9 (.leaf .Y137_58 86 426 46 1) (.splitB 94 (.leaf .Y137_58 86 426 46 1) (.leaf .Y138_57 86 419 21 3))) (.splitT 9 (.leaf .Y144_55 86 415 3 28) (.splitB 117 (.leaf .Y148_55 86 414 21 4) (.splitB 124 (.leaf .Y145_55 86 418 16 5) (.splitB 131 (.leaf .Y136_56 86 415 2 37) (.splitB 135 (.leaf .Y141_55 86 414 10 9) (.leaf .Y140_55 86 414 9 10)))))))) (.splitT 0 (.leaf .Y138_55 0 416 1 82) (.leaf .Y138_55 0 415 1 83)))]
private theorem readyslice333_50:Ready 333 342 50 52:=by
  apply ready_batch slice333_50 rfl
  decide +kernel
private def slice333_52:List Tree:=[
  (.splitT 0 (.splitB 133 (.leaf .Y143_58 86 415 57 1) (.leaf .Y138_55 0 414 1 84)) (.splitB 104 (.splitT 9 (.leaf .Y137_58 86 425 47 1) (.leaf .Y143_56 86 419 2 35)) (.splitB 134 (.splitT 9 (.leaf .Y138_56 86 417 2 36) (.splitB 119 (.leaf .Y145_55 86 415 6 14) (.splitB 127 (.leaf .Y138_56 86 415 15 5) (.leaf .Y140_55 86 414 5 17)))) (.leaf .Y138_55 0 414 2 42)))),
  (.splitB 129 (.splitT 0 (.leaf .Y143_58 86 415 57 1) (.splitB 99 (.splitT 9 (.leaf .Y137_58 86 424 48 1) (.leaf .Y134_58 86 418 20 3)) (.splitT 9 (.leaf .Y133_57 86 418 3 21) (.splitB 114 (.leaf .Y148_55 86 418 20 4) (.leaf .Y136_56 86 417 3 24))))) (.splitT 0 (.leaf .Y138_55 0 416 1 82) (.leaf .Y138_55 0 416 1 82)))]
private theorem readyslice333_52:Ready 333 342 52 54:=by
  apply ready_batch slice333_52 rfl
  decide +kernel
private def slice333_54:List Tree:=[
  (.splitT 0 (.splitB 124 (.leaf .Y143_58 86 415 57 1) (.leaf .Y138_55 0 415 1 83)) (.splitB 95 (.splitT 9 (.leaf .Y137_58 86 423 49 1) (.splitB 80 (.leaf .Y137_58 86 423 49 1) (.leaf .Y140_57 86 416 33 2))) (.splitB 125 (.splitT 9 (.leaf .Y138_56 86 416 4 19) (.splitB 110 (.leaf .Y138_56 86 416 2 37) (.splitB 118 (.leaf .Y141_55 86 416 1 82) (.splitB 122 (.leaf .Y140_55 86 414 4 21) (.splitT 14 (.leaf .Y141_56 86 412 39 2) (.splitT 16 (.leaf .Y141_56 86 412 39 2) (.splitT 17 (.leaf .Y141_56 86 412 39 2) (.splitB 124 (.leaf .Y139_55 86 415 4 17) (.leaf .Y139_55 86 417 6 11))))))))) (.leaf .Y138_55 0 416 1 82))))]
private theorem readyslice333_54:Ready 333 342 54 55:=by
  apply ready_batch slice333_54 rfl
  decide +kernel
private def slice333_55:List Tree:=[
  (.splitT 0 (.splitB 119 (.leaf .Y143_58 86 415 57 1) (.leaf .Y138_55 0 414 1 84)) (.splitB 90 (.splitT 9 (.leaf .Y137_58 86 422 50 1) (.leaf .Y132_58 86 420 16 4)) (.splitB 120 (.splitT 9 (.leaf .Y133_57 86 418 7 9) (.splitB 105 (.leaf .Y133_57 86 416 5 13) (.splitB 113 (.leaf .Y138_56 86 414 15 5) (.leaf .Y140_55 86 414 4 21)))) (.leaf .Y138_55 0 416 1 82)))),
  (.splitB 115 (.splitT 0 (.leaf .Y143_58 86 414 58 1) (.splitB 85 (.splitT 9 (.leaf .Y148_57 86 417 64 1) (.leaf .Y136_58 86 425 47 1)) (.splitT 9 (.leaf .Y133_57 86 418 9 7) (.splitB 100 (.leaf .Y132_58 86 418 33 2) (.leaf .Y141_55 86 416 1 82))))) (.splitT 0 (.leaf .Y138_55 0 416 1 82) (.leaf .Y138_55 0 414 2 42)))]
private theorem readyslice333_55:Ready 333 342 55 57:=by
  apply ready_batch slice333_55 rfl
  decide +kernel
private def slice333_57:List Tree:=[
  (.splitB 110 (.splitT 0 (.leaf .Y143_58 86 414 58 1) (.splitB 80 (.splitT 10 (.leaf .Y148_57 86 417 64 1) (.leaf .Y132_58 86 421 21 3)) (.splitT 10 (.leaf .Y133_57 86 416 11 6) (.splitB 95 (.leaf .Y128_58 86 419 10 8) (.splitB 103 (.leaf .Y136_56 86 414 6 13) (.splitB 107 (.leaf .Y136_56 86 417 12 6) (.leaf .Y140_55 86 414 7 12))))))) (.splitT 0 (.leaf .Y138_55 0 416 1 82) (.leaf .Y138_55 0 415 1 83))),
  (.splitT 0 (.splitB 104 (.leaf .Y143_58 86 414 58 1) (.leaf .Y138_55 0 414 1 84)) (.splitB 75 (.splitT 10 (.leaf .Y143_58 86 414 58 1) (.leaf .Y137_58 86 420 52 1)) (.splitB 105 (.splitT 10 (.leaf .Y133_57 86 416 13 5) (.splitB 90 (.leaf .Y132_58 86 415 35 2) (.splitB 98 (.leaf .Y128_58 86 415 21 4) (.leaf .Y136_56 86 414 13 6)))) (.leaf .Y138_55 0 416 1 82))))]
private theorem readyslice333_57:Ready 333 342 57 59:=by
  apply ready_batch slice333_57 rfl
  decide +kernel
private def slice333_59:List Tree:=[
  (.splitB 99 (.splitT 0 (.leaf .Y143_58 86 414 58 1) (.splitB 69 (.splitT 10 (.leaf .Y143_58 86 414 57 1) (.leaf .Y148_57 86 418 63 1)) (.splitT 10 (.leaf .Y141_56 86 415 20 3) (.splitB 84 (.leaf .Y142_57 86 423 58 1) (.leaf .Y138_56 86 414 15 5))))) (.splitT 0 (.leaf .Y138_55 0 415 1 83) (.leaf .Y138_55 0 415 1 83))),
  (.splitT 0 (.splitB 92 (.leaf .Y143_58 86 414 58 1) (.leaf .Y127_57 0 415 1 88)) (.splitB 65 (.splitT 10 (.leaf .Y143_58 86 414 51 1) (.leaf .Y137_58 86 419 53 1)) (.splitB 95 (.splitT 10 (.leaf .Y143_56 86 415 30 2) (.splitB 80 (.leaf .Y127_59 86 418 43 2) (.splitB 88 (.leaf .Y128_58 86 418 27 3) (.leaf .Y136_56 86 414 15 5)))) (.leaf .Y138_55 0 416 1 82))))]
private theorem readyslice333_59:Ready 333 342 59 61:=by
  apply ready_batch slice333_59 rfl
  decide +kernel
private def slice333_61:List Tree:=[
  (.splitT 0 (.splitB 83 (.leaf .Y143_58 86 414 58 1) (.leaf .Y127_57 0 415 1 88)) (.splitB 86 (.splitT 10 (.leaf .Y128_58 86 418 8 10) (.splitB 58 (.leaf .Y137_58 86 418 54 1) (.leaf .Y138_56 86 415 5 15))) (.leaf .Y127_57 0 416 1 87))),
  (.splitT 0 (.splitB 74 (.leaf .Y143_58 86 414 58 1) (.leaf .Y127_57 0 416 1 87)) (.splitB 73 (.leaf .Y123_59 86 419 17 6) (.leaf .Y122_58 0 417 1 106)))]
private theorem readyslice333_61:Ready 333 342 61 63:=by
  apply ready_batch slice333_61 rfl
  decide +kernel
private def slice333_63:List Tree:=[
  (.splitB 61 (.splitT 0 (.leaf .Y143_58 86 414 58 1) (.leaf .Y138_57 86 416 22 3)) (.splitT 0 (.leaf .Y122_58 0 417 1 106) (.leaf .Y122_58 0 416 1 107))),
  (.splitB 48 (.splitT 0 (.leaf .Y143_58 86 413 59 1) (.leaf .Y132_58 86 416 34 2)) (.splitT 0 (.leaf .Y122_58 0 418 1 105) (.leaf .Y122_58 0 418 1 105)))]
private theorem readyslice333_63:Ready 333 342 63 65:=by
  apply ready_batch slice333_63 rfl
  decide +kernel
private def slice333_65:List Tree:=[
  (.splitB 34 (.splitT 0 (.leaf .Y143_58 86 412 60 1) (.leaf .Y132_58 86 416 34 2)) (.splitT 0 (.leaf .Y122_58 0 418 1 105) (.leaf .Y122_58 0 419 1 104))),
  (.splitT 0 (.leaf .Y122_58 0 420 1 103) (.splitB 22 (.leaf .Y124_58 86 418 11 9) (.leaf .Y122_58 0 419 1 104)))]
private theorem readyslice333_65:Ready 333 342 65 67:=by
  apply ready_batch slice333_65 rfl
  decide +kernel
private def slice333_67:List Tree:=[
  (.splitT 0 (.leaf .Y122_58 0 419 8 13) (.leaf .Y122_58 0 419 8 13)),
  (.splitT 0 (.leaf .Y122_58 0 418 15 7) (.leaf .Y122_58 0 418 15 7)),
  (.splitT 0 (.leaf .Y122_58 0 418 21 5) (.leaf .Y122_58 0 418 21 5)),
  (.splitT 0 (.leaf .Y122_58 0 417 27 4) (.leaf .Y122_58 0 418 27 4)),
  (.splitT 0 (.leaf .Y122_58 0 415 27 4) (.leaf .Y122_58 0 424 33 3)),
  (.splitT 0 (.leaf .Y122_58 0 415 36 3) (.leaf .Y122_58 0 416 36 3)),
  (.splitT 0 (.leaf .Y122_58 0 414 37 3) (.leaf .Y122_58 0 414 37 3)),
  (.splitT 0 (.leaf .Y122_58 0 420 52 2) (.leaf .Y122_58 0 421 51 2)),
  (.splitT 0 (.leaf .Y122_58 0 417 53 2) (.leaf .Y122_58 0 417 53 2)),
  (.splitT 0 (.leaf .Y122_58 0 414 55 2) (.leaf .Y122_58 0 414 55 2)),
  (.splitT 0 (.leaf .Y122_58 0 412 56 2) (.leaf .Y122_58 0 412 56 2)),
  (.splitT 0 (.leaf .Y122_58 0 412 55 2) (.leaf .Y122_58 0 412 55 2)),
  (.splitT 0 (.leaf .Y138_55 0 414 42 2) (.leaf .Y138_55 0 414 42 2)),
  (.splitT 0 (.leaf .Y138_55 0 411 44 2) (.leaf .Y138_55 0 411 44 2)),
  (.splitT 0 (.leaf .Y122_58 0 422 92 1) (.leaf .Y122_58 0 423 91 1)),
  (.splitT 0 (.leaf .Y122_58 0 419 93 1) (.leaf .Y122_58 0 419 93 1)),
  (.splitT 0 (.leaf .Y122_58 0 416 94 1) (.leaf .Y122_58 0 416 94 1)),
  (.splitT 0 (.leaf .Y122_58 0 414 94 1) (.leaf .Y122_58 0 414 94 1)),
  (.splitT 0 (.leaf .Y122_58 0 412 94 1) (.leaf .Y122_58 0 412 94 1)),
  (.splitT 0 (.leaf .Y138_55 0 419 79 1) (.leaf .Y138_55 0 419 79 1)),
  (.splitT 0 (.leaf .Y138_55 0 416 82 1) (.leaf .Y138_55 0 417 81 1)),
  (.splitT 0 (.leaf .Y138_55 0 414 84 1) (.leaf .Y138_55 0 414 84 1)),
  (.splitT 0 (.leaf .Y138_55 0 412 86 1) (.leaf .Y138_55 0 412 86 1)),
  (.splitT 0 (.leaf .Y138_55 0 410 87 1) (.leaf .Y138_55 0 411 86 1)),
  (.splitT 0 (.leaf .Y148_53 0 416 79 1) (.leaf .Y148_53 0 418 77 1)),
  (.splitT 0 (.leaf .Y148_53 0 414 80 1) (.leaf .Y148_53 0 414 80 1)),
  (.splitT 0 (.leaf .Y148_53 0 411 81 1) (.leaf .Y148_53 0 412 80 1)),
  (.splitT 0 (.leaf .Y148_53 0 409 82 1) (.leaf .Y148_53 0 409 82 1)),
  (.splitT 0 (.leaf .Y148_53 0 407 82 1) (.leaf .Y148_53 0 407 82 1)),
  (.splitT 0 (.leaf .Y148_53 0 406 82 1) (.leaf .Y148_53 0 406 82 1)),
  (.splitT 0 (.leaf .Y148_53 0 406 80 1) (.leaf .Y148_53 0 406 80 1)),
  (.splitT 0 (.leaf .Y148_53 0 406 79 1) (.leaf .Y148_53 0 406 79 1)),
  (.splitT 0 (.leaf .Y148_53 0 405 78 1) (.leaf .Y148_53 0 405 78 1)),
  (.splitT 0 (.leaf .Y148_53 0 405 77 1) (.leaf .Y148_53 0 405 77 1)),
  (.splitT 0 (.leaf .Y148_53 0 405 75 1) (.leaf .Y148_53 0 405 75 1)),
  (.splitT 0 (.leaf .Y148_53 0 405 74 1) (.leaf .Y148_53 0 405 74 1)),
  (.splitT 0 (.leaf .Y148_53 0 404 74 1) (.leaf .Y148_53 0 404 74 1)),
  (.splitT 0 (.leaf .Y148_53 0 404 72 1) (.leaf .Y148_53 0 404 72 1)),
  (.splitT 0 (.leaf .Y148_53 0 404 71 1) (.leaf .Y148_53 0 404 71 1)),
  (.splitT 0 (.leaf .Y148_53 0 404 70 1) (.leaf .Y148_53 0 404 70 1)),
  (.splitT 0 (.leaf .Y148_53 0 403 70 1) (.leaf .Y148_53 0 403 70 1)),
  (.splitT 0 (.leaf .Y148_53 0 403 68 1) (.leaf .Y148_53 0 403 68 1)),
  (.splitT 0 (.leaf .Y148_53 0 403 67 1) (.leaf .Y148_53 0 403 67 1)),
  (.splitT 0 (.leaf .Y148_53 0 403 66 1) (.leaf .Y148_53 0 403 66 1)),
  (.splitT 0 (.leaf .Y148_53 0 402 66 1) (.leaf .Y148_53 0 402 66 1)),
  (.splitT 0 (.leaf .Y148_53 0 402 65 1) (.leaf .Y148_53 0 402 65 1)),
  (.splitT 0 (.leaf .Y148_53 0 402 64 1) (.leaf .Y148_53 0 402 64 1)),
  (.splitT 0 (.leaf .Y148_53 0 402 63 1) (.leaf .Y148_53 0 402 63 1)),
  (.splitT 0 (.leaf .Y148_53 0 401 63 1) (.leaf .Y148_53 0 401 63 1)),
  (.splitT 0 (.leaf .Y148_53 0 401 62 1) (.leaf .Y148_53 0 401 62 1)),
  (.splitT 0 (.leaf .Y148_53 0 401 60 1) (.leaf .Y148_53 0 401 60 1)),
  (.splitT 0 (.leaf .Y148_53 0 401 59 1) (.leaf .Y148_53 0 401 59 1)),
  (.splitT 0 (.leaf .Y148_53 0 401 58 1) (.leaf .Y148_53 0 401 58 1)),
  (.splitT 0 (.leaf .Y148_53 0 400 59 1) (.leaf .Y148_53 0 400 59 1)),
  (.splitT 0 (.leaf .Y148_53 0 400 58 1) (.leaf .Y148_53 0 400 58 1)),
  (.splitT 0 (.leaf .Y148_53 0 400 57 1) (.leaf .Y148_53 0 400 57 1)),
  (.splitT 0 (.leaf .Y148_53 0 400 56 1) (.leaf .Y148_53 0 400 56 1)),
  (.splitT 0 (.leaf .Y148_53 0 399 56 1) (.leaf .Y148_53 0 399 56 1)),
  (.splitT 0 (.leaf .Y148_53 0 399 55 1) (.leaf .Y148_53 0 399 55 1)),
  (.splitT 0 (.leaf .Y148_53 0 399 54 1) (.leaf .Y148_53 0 399 54 1)),
  (.splitT 0 (.leaf .Y148_53 0 399 53 1) (.leaf .Y148_53 0 399 53 1))]
private theorem readyslice333_67:Ready 333 342 67 128:=by
  apply ready_batch slice333_67 rfl
  decide +kernel
private def slice333_128:List Tree:=[
  (.splitT 0 (.leaf .Y148_53 0 399 52 1) (.leaf .Y148_53 0 399 52 1)),
  (.splitT 0 (.leaf .Y148_53 0 398 52 1) (.leaf .Y148_53 0 398 52 1)),
  (.splitT 0 (.leaf .Y148_53 0 398 52 1) (.leaf .Y148_53 0 398 52 1)),
  (.splitT 0 (.leaf .Y148_53 0 398 51 1) (.leaf .Y148_53 0 398 51 1)),
  (.splitT 0 (.leaf .Y148_53 0 398 50 1) (.leaf .Y148_53 0 398 50 1)),
  (.splitT 0 (.leaf .Y148_53 0 398 49 1) (.leaf .Y148_53 0 398 49 1)),
  (.splitT 0 (.leaf .Y148_53 0 397 49 1) (.leaf .Y148_53 0 397 49 1)),
  (.splitT 0 (.leaf .Y148_53 0 397 49 1) (.leaf .Y148_53 0 397 49 1)),
  (.splitT 0 (.leaf .Y148_53 0 397 48 1) (.leaf .Y148_53 0 397 48 1))]
private theorem readyslice333_128:Ready 333 342 128 137:=by
  apply ready_batch slice333_128 rfl
  decide +kernel

theorem ready333:Ready 333 342 0 137:=
  (ready_append readyslice333_0 (ready_append readyslice333_29 (ready_append readyslice333_32 (ready_append readyslice333_35 (ready_append readyslice333_38 (ready_append readyslice333_40 (ready_append readyslice333_43 (ready_append readyslice333_46 (ready_append readyslice333_48 (ready_append readyslice333_50 (ready_append readyslice333_52 (ready_append readyslice333_54 (ready_append readyslice333_55 (ready_append readyslice333_57 (ready_append readyslice333_59 (ready_append readyslice333_61 (ready_append readyslice333_63 (ready_append readyslice333_65 (ready_append readyslice333_67 readyslice333_128)))))))))))))))))))

end Koala6979.Pass86
