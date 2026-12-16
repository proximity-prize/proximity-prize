import ProximityPrize.SubmissionLower.Arithmetic86

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace Koala6979.Pass86
private def slice343_0:List Tree:=[
  (.leaf .Y148_53 0 429 17 1),
  (.leaf .Y148_53 0 430 17 1),
  (.leaf .Y148_53 0 431 17 1),
  (.splitT 0 (.leaf .Y148_53 0 432 18 1) (.leaf .Y148_53 0 432 18 1)),
  (.splitT 0 (.leaf .Y148_53 0 434 18 1) (.leaf .Y148_53 0 434 18 1)),
  (.splitT 0 (.leaf .Y148_53 0 409 44 1) (.leaf .Y148_53 0 409 44 1)),
  (.splitT 0 (.leaf .Y148_53 0 410 45 1) (.leaf .Y148_53 0 410 45 1)),
  (.splitT 0 (.leaf .Y148_53 0 411 46 1) (.leaf .Y148_53 0 411 46 1)),
  (.splitT 0 (.leaf .Y148_53 0 412 47 1) (.leaf .Y148_53 0 412 47 1)),
  (.splitT 0 (.leaf .Y148_53 0 414 46 1) (.leaf .Y148_53 0 414 46 1)),
  (.splitT 0 (.leaf .Y148_53 0 415 47 1) (.leaf .Y148_53 0 415 47 1)),
  (.splitT 0 (.leaf .Y148_53 0 416 48 1) (.leaf .Y148_53 0 416 48 1)),
  (.splitT 0 (.leaf .Y148_53 0 418 48 1) (.leaf .Y148_53 0 418 48 1)),
  (.splitT 0 (.leaf .Y148_53 0 420 49 1) (.leaf .Y148_53 0 420 49 1)),
  (.splitT 0 (.leaf .Y148_53 0 421 50 1) (.leaf .Y148_53 0 421 50 1)),
  (.splitT 0 (.leaf .Y148_53 0 423 50 1) (.leaf .Y148_53 0 423 50 1)),
  (.splitT 0 (.leaf .Y148_53 0 425 51 1) (.leaf .Y148_53 0 425 51 1)),
  (.splitT 0 (.leaf .Y148_53 0 426 52 1) (.leaf .Y148_53 0 426 52 1)),
  (.splitT 0 (.leaf .Y148_53 0 426 55 1) (.leaf .Y148_53 0 426 55 1)),
  (.splitT 0 (.leaf .Y148_53 0 429 55 1) (.leaf .Y148_53 0 430 54 1)),
  (.splitT 0 (.leaf .Y149_54 0 423 63 1) (.leaf .Y149_54 0 423 63 1)),
  (.splitT 0 (.leaf .Y149_54 0 425 64 1) (.leaf .Y149_54 0 426 63 1)),
  (.splitT 0 (.leaf .Y149_54 0 423 23 3) (.leaf .Y149_54 0 423 23 3)),
  (.splitT 0 (.leaf .Y149_54 0 423 19 4) (.leaf .Y149_54 0 423 19 4)),
  (.splitT 0 (.leaf .Y149_54 0 425 13 6) (.leaf .Y149_54 0 423 11 7)),
  (.splitT 0 (.leaf .Y149_54 0 423 5 16) (.leaf .Y149_54 0 423 3 27)),
  (.splitB 206 (.splitT 0 (.leaf .Y143_58 79 419 53 1) (.leaf .Y143_58 79 419 53 1)) (.splitT 0 (.leaf .Y149_54 0 423 2 41) (.leaf .Y149_54 0 423 1 82))),
  (.splitT 0 (.splitB 204 (.leaf .Y143_58 79 419 53 1) (.leaf .Y149_54 0 423 2 42)) (.splitB 205 (.leaf .Y143_58 79 419 53 1) (.leaf .Y149_54 0 423 2 42)))]
private theorem readyslice343_0:Ready 343 349 0 28:=by
  apply ready_batch slice343_0 rfl
  decide +kernel
private def slice343_28:List Tree:=[
  (.splitT 0 (.splitB 202 (.leaf .Y143_58 79 419 53 1) (.leaf .Y149_54 0 423 2 43)) (.splitB 203 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 423 2 42))),
  (.splitT 0 (.splitB 200 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 423 1 86)) (.splitB 201 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 423 2 43))),
  (.splitT 0 (.splitB 198 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 423 1 86)) (.splitB 199 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 423 1 86)))]
private theorem readyslice343_28:Ready 343 349 28 31:=by
  apply ready_batch slice343_28 rfl
  decide +kernel
private def slice343_31:List Tree:=[
  (.splitT 0 (.splitB 196 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 423 1 86)) (.splitB 197 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 423 1 86))),
  (.splitT 0 (.splitB 194 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 423 2 43)) (.splitB 195 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 423 2 43))),
  (.splitT 0 (.splitB 192 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 423 2 43)) (.splitB 193 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 423 1 86)))]
private theorem readyslice343_31:Ready 343 349 31 34:=by
  apply ready_batch slice343_31 rfl
  decide +kernel
private def slice343_34:List Tree:=[
  (.splitT 0 (.splitB 190 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 423 2 43)) (.splitB 191 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 423 2 43))),
  (.splitT 0 (.splitB 187 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 423 1 86)) (.splitB 188 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 423 1 86))),
  (.splitT 0 (.splitB 185 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 423 2 43)) (.splitB 187 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 423 2 43)))]
private theorem readyslice343_34:Ready 343 349 34 37:=by
  apply ready_batch slice343_34 rfl
  decide +kernel
private def slice343_37:List Tree:=[
  (.splitT 0 (.splitB 182 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 422 1 87)) (.splitB 184 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 422 2 44))),
  (.splitT 0 (.splitB 180 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 422 2 44)) (.splitB 181 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 423 1 86))),
  (.splitT 0 (.splitB 177 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 422 1 87)) (.splitB 179 (.leaf .Y140_58 79 428 44 1) (.leaf .Y149_54 0 422 1 87)))]
private theorem readyslice343_37:Ready 343 349 37 40:=by
  apply ready_batch slice343_37 rfl
  decide +kernel
private def slice343_40:List Tree:=[
  (.splitT 0 (.splitB 174 (.leaf .Y143_58 79 420 52 1) (.leaf .Y149_54 0 421 1 88)) (.splitB 175 (.leaf .Y140_58 79 428 44 1) (.leaf .Y144_55 0 422 1 76))),
  (.splitB 170 (.splitT 0 (.leaf .Y143_58 79 420 52 1) (.leaf .Y140_58 79 427 45 1)) (.splitT 0 (.leaf .Y144_55 0 420 1 78) (.leaf .Y144_55 0 421 1 77)))]
private theorem readyslice343_40:Ready 343 349 40 42:=by
  apply ready_batch slice343_40 rfl
  decide +kernel
private def slice343_42:List Tree:=[
  (.splitB 167 (.splitT 0 (.leaf .Y143_58 79 420 52 1) (.splitT 7 (.leaf .Y143_58 79 420 52 1) (.leaf .Y146_56 79 425 8 8))) (.splitT 0 (.leaf .Y144_55 0 422 1 76) (.leaf .Y144_55 0 421 1 77))),
  (.splitB 164 (.splitT 0 (.leaf .Y143_58 79 420 52 1) (.leaf .Y146_56 79 423 6 11)) (.splitT 0 (.leaf .Y144_55 0 422 1 76) (.leaf .Y144_55 0 421 1 77)))]
private theorem readyslice343_42:Ready 343 349 42 44:=by
  apply ready_batch slice343_42 rfl
  decide +kernel
private def slice343_44:List Tree:=[
  (.splitB 161 (.splitT 0 (.leaf .Y143_58 79 420 52 1) (.leaf .Y141_57 79 423 7 9)) (.splitT 0 (.leaf .Y144_55 0 421 1 77) (.leaf .Y144_55 0 421 1 77))),
  (.splitB 158 (.splitT 0 (.leaf .Y143_58 79 420 52 1) (.splitT 8 (.leaf .Y138_58 79 424 24 2) (.splitB 134 (.leaf .Y140_58 79 426 46 1) (.leaf .Y140_57 79 420 16 4)))) (.splitT 0 (.leaf .Y144_55 0 421 1 77) (.leaf .Y144_55 0 420 1 78)))]
private theorem readyslice343_44:Ready 343 349 44 46:=by
  apply ready_batch slice343_44 rfl
  decide +kernel
private def slice343_46:List Tree:=[
  (.splitB 155 (.splitT 0 (.leaf .Y143_58 79 420 52 1) (.splitT 8 (.leaf .Y141_57 79 422 9 7) (.splitB 130 (.leaf .Y140_58 79 426 46 1) (.leaf .Y146_56 79 420 23 3)))) (.splitT 0 (.leaf .Y144_55 0 421 1 77) (.leaf .Y144_55 0 421 1 77))),
  (.splitB 152 (.splitT 0 (.leaf .Y143_58 79 420 52 1) (.splitT 8 (.leaf .Y146_56 79 423 1 66) (.splitB 126 (.leaf .Y140_58 79 425 47 1) (.leaf .Y146_56 79 420 23 3)))) (.splitT 0 (.leaf .Y144_55 0 421 1 77) (.leaf .Y144_55 0 419 2 40)))]
private theorem readyslice343_46:Ready 343 349 46 48:=by
  apply ready_batch slice343_46 rfl
  decide +kernel
private def slice343_48:List Tree:=[
  (.splitB 149 (.splitT 0 (.leaf .Y143_58 79 420 52 1) (.splitB 122 (.splitT 8 (.leaf .Y143_58 79 420 52 1) (.leaf .Y137_58 79 422 17 3)) (.splitT 8 (.leaf .Y138_58 79 427 45 1) (.splitB 136 (.leaf .Y137_58 79 419 27 2) (.leaf .Y144_56 79 420 23 3))))) (.splitT 0 (.leaf .Y144_55 0 420 2 39) (.leaf .Y144_55 0 421 1 77))),
  (.splitB 145 (.splitT 0 (.leaf .Y143_58 79 420 52 1) (.splitB 117 (.splitT 8 (.leaf .Y143_58 79 420 52 1) (.leaf .Y139_58 79 429 43 1)) (.splitT 8 (.leaf .Y138_58 79 427 45 1) (.splitB 131 (.leaf .Y138_58 79 427 45 1) (.leaf .Y144_56 79 420 23 3))))) (.splitT 0 (.leaf .Y144_55 0 420 1 78) (.leaf .Y144_55 0 419 1 79))),
  (.splitB 142 (.splitT 0 (.leaf .Y143_58 79 420 52 1) (.splitB 113 (.splitT 8 (.leaf .Y143_58 79 420 52 1) (.leaf .Y140_58 79 424 48 1)) (.splitT 8 (.leaf .Y148_56 79 419 35 2) (.leaf .Y143_56 79 421 2 34)))) (.splitT 0 (.leaf .Y144_55 0 421 1 77) (.leaf .Y144_55 0 421 1 77)))]
private theorem readyslice343_48:Ready 343 349 48 51:=by
  apply ready_batch slice343_48 rfl
  decide +kernel
private def slice343_51:List Tree:=[
  (.splitT 0 (.splitB 138 (.leaf .Y143_58 79 420 52 1) (.leaf .Y144_55 0 419 1 79)) (.splitB 109 (.splitT 9 (.leaf .Y143_58 79 420 52 1) (.leaf .Y137_58 79 426 23 2)) (.splitB 139 (.splitT 9 (.leaf .Y141_57 79 421 30 2) (.splitB 124 (.leaf .Y140_57 79 421 20 3) (.splitB 132 (.leaf .Y144_56 79 420 23 3) (.leaf .Y141_56 79 418 9 8)))) (.leaf .Y144_55 0 420 1 78)))),
  (.splitB 135 (.splitT 0 (.leaf .Y143_58 79 420 52 1) (.splitB 105 (.splitT 9 (.leaf .Y143_58 79 420 52 1) (.leaf .Y137_58 79 424 24 2)) (.splitT 9 (.leaf .Y146_56 79 420 23 3) (.splitB 120 (.leaf .Y141_57 79 423 29 2) (.leaf .Y141_56 79 421 2 34))))) (.splitT 0 (.leaf .Y144_55 0 420 1 78) (.leaf .Y144_55 0 420 1 78)))]
private theorem readyslice343_51:Ready 343 349 51 53:=by
  apply ready_batch slice343_51 rfl
  decide +kernel
private def slice343_53:List Tree:=[
  (.splitB 131 (.splitT 0 (.leaf .Y143_58 79 420 52 1) (.splitB 100 (.splitT 9 (.leaf .Y143_58 79 420 52 1) (.leaf .Y140_58 79 423 49 1)) (.splitT 9 (.leaf .Y140_57 79 419 21 3) (.splitB 116 (.leaf .Y137_58 79 429 43 1) (.leaf .Y143_56 79 421 17 4))))) (.splitT 0 (.leaf .Y144_55 0 420 1 78) (.leaf .Y144_55 0 419 1 79))),
  (.splitT 0 (.splitB 127 (.leaf .Y143_58 79 420 52 1) (.leaf .Y144_55 0 419 1 79)) (.splitB 96 (.splitT 9 (.leaf .Y143_58 79 420 52 1) (.leaf .Y137_58 79 422 25 2)) (.splitB 128 (.splitT 9 (.leaf .Y134_58 79 422 19 3) (.splitB 112 (.leaf .Y134_58 79 423 18 3) (.splitB 120 (.leaf .Y143_56 79 418 15 5) (.splitB 124 (.leaf .Y141_56 79 419 10 7) (.leaf .Y145_55 79 418 3 27))))) (.leaf .Y144_55 0 420 1 78))))]
private theorem readyslice343_53:Ready 343 349 53 55:=by
  apply ready_batch slice343_53 rfl
  decide +kernel
private def slice343_55:List Tree:=[
  (.splitT 0 (.splitB 123 (.leaf .Y143_58 79 420 52 1) (.leaf .Y144_55 0 418 1 80)) (.splitB 92 (.splitT 9 (.leaf .Y143_58 79 420 52 1) (.leaf .Y138_58 79 431 41 1)) (.splitB 124 (.splitT 9 (.leaf .Y139_57 79 421 20 3) (.splitB 108 (.leaf .Y141_57 79 421 30 2) (.splitB 116 (.leaf .Y134_58 79 421 28 2) (.leaf .Y141_56 79 418 11 7)))) (.leaf .Y144_55 0 420 1 78)))),
  (.splitB 120 (.splitT 0 (.leaf .Y143_58 79 420 52 1) (.splitB 87 (.splitT 9 (.leaf .Y143_58 79 420 52 1) (.leaf .Y138_58 79 429 43 1)) (.splitT 9 (.leaf .Y139_57 79 421 20 3) (.splitB 104 (.leaf .Y137_58 79 425 47 1) (.leaf .Y141_56 79 419 5 14))))) (.splitT 0 (.leaf .Y144_55 0 418 2 40) (.leaf .Y144_55 0 418 2 40))),
  (.splitT 0 (.splitB 115 (.leaf .Y143_58 79 420 52 1) (.leaf .Y138_56 0 419 1 70)) (.splitB 83 (.splitT 10 (.leaf .Y143_58 79 420 52 1) (.leaf .Y138_58 79 429 43 1)) (.splitB 116 (.splitT 10 (.leaf .Y138_57 79 421 15 4) (.splitB 100 (.leaf .Y134_58 79 419 20 3) (.splitB 108 (.leaf .Y143_56 79 421 17 4) (.splitB 112 (.leaf .Y141_56 79 417 12 6) (.leaf .Y145_55 79 418 2 40))))) (.leaf .Y144_55 0 419 1 79))))]
private theorem readyslice343_55:Ready 343 349 55 58:=by
  apply ready_batch slice343_55 rfl
  decide +kernel
private def slice343_58:List Tree:=[
  (.splitT 0 (.splitB 109 (.leaf .Y143_58 79 420 52 1) (.leaf .Y133_57 0 419 1 62)) (.splitB 78 (.splitT 10 (.leaf .Y143_58 79 420 52 1) (.leaf .Y148_57 79 426 55 1)) (.splitB 111 (.splitT 10 (.leaf .Y138_57 79 421 15 4) (.splitB 95 (.leaf .Y137_58 79 423 49 1) (.splitB 103 (.leaf .Y146_56 79 421 34 2) (.leaf .Y141_56 79 417 12 6)))) (.leaf .Y138_56 0 418 1 71)))),
  (.splitT 0 (.splitB 101 (.leaf .Y143_58 79 420 52 1) (.leaf .Y133_57 0 418 1 63)) (.splitB 72 (.splitT 10 (.leaf .Y143_58 79 420 51 1) (.leaf .Y143_58 79 420 52 1)) (.splitB 104 (.splitT 10 (.leaf .Y141_57 79 418 27 2) (.splitB 88 (.leaf .Y137_58 79 423 49 1) (.leaf .Y132_58 79 421 21 3))) (.leaf .Y133_57 0 419 1 62)))),
  (.splitT 0 (.splitB 94 (.leaf .Y143_58 79 420 52 1) (.leaf .Y133_57 0 419 1 62)) (.splitB 66 (.splitT 10 (.leaf .Y143_58 79 420 45 1) (.leaf .Y143_58 79 419 53 1)) (.splitB 97 (.splitT 10 (.leaf .Y137_58 79 419 46 1) (.splitB 82 (.leaf .Y137_58 79 423 49 1) (.leaf .Y141_56 79 421 2 34))) (.leaf .Y128_58 0 419 1 80))))]
private theorem readyslice343_58:Ready 343 349 58 61:=by
  apply ready_batch slice343_58 rfl
  decide +kernel
private def slice343_61:List Tree:=[
  (.splitB 86 (.splitT 0 (.leaf .Y143_58 79 419 53 1) (.splitT 10 (.leaf .Y142_57 79 422 23 2) (.splitB 58 (.leaf .Y143_58 79 419 53 1) (.leaf .Y134_58 79 421 28 2)))) (.splitT 0 (.leaf .Y128_58 0 419 1 80) (.leaf .Y128_58 0 420 1 79))),
  (.splitT 0 (.splitB 75 (.leaf .Y143_58 79 419 53 1) (.leaf .Y128_58 0 420 1 79)) (.splitB 74 (.leaf .Y137_58 79 428 44 1) (.leaf .Y128_58 0 419 1 80)))]
private theorem readyslice343_61:Ready 343 349 61 63:=by
  apply ready_batch slice343_61 rfl
  decide +kernel
private def slice343_63:List Tree:=[
  (.splitT 0 (.splitB 64 (.leaf .Y143_58 79 419 53 1) (.leaf .Y128_58 0 421 1 78)) (.splitB 65 (.leaf .Y137_58 79 427 45 1) (.leaf .Y128_58 0 421 1 78))),
  (.splitT 0 (.splitB 45 (.leaf .Y143_58 79 418 54 1) (.leaf .Y123_59 0 421 1 98)) (.splitB 49 (.leaf .Y137_58 79 425 47 1) (.leaf .Y123_59 0 422 1 97)))]
private theorem readyslice343_63:Ready 343 349 63 65:=by
  apply ready_batch slice343_63 rfl
  decide +kernel
private def slice343_65:List Tree:=[
  (.splitT 0 (.splitB 25 (.leaf .Y143_58 79 418 54 1) (.leaf .Y123_59 0 423 1 96)) (.splitB 27 (.leaf .Y137_58 79 423 49 1) (.leaf .Y123_59 0 423 1 96))),
  (.splitT 0 (.leaf .Y123_59 0 423 6 16) (.leaf .Y123_59 0 423 4 24)),
  (.splitT 0 (.leaf .Y123_59 0 422 13 8) (.leaf .Y123_59 0 423 12 8)),
  (.splitT 0 (.leaf .Y123_59 0 423 20 5) (.leaf .Y123_59 0 424 19 5)),
  (.splitT 0 (.leaf .Y123_59 0 422 25 4) (.leaf .Y123_59 0 427 23 4)),
  (.splitT 0 (.leaf .Y123_59 0 423 32 3) (.leaf .Y123_59 0 424 32 3)),
  (.splitT 0 (.leaf .Y128_58 0 421 26 3) (.leaf .Y128_58 0 422 26 3)),
  (.splitT 0 (.leaf .Y123_59 0 427 46 2) (.leaf .Y128_58 0 419 27 3)),
  (.splitT 0 (.leaf .Y128_58 0 425 37 2) (.leaf .Y128_58 0 423 38 2)),
  (.splitT 0 (.leaf .Y128_58 0 421 39 2) (.leaf .Y128_58 0 419 40 2)),
  (.splitT 0 (.leaf .Y128_58 0 418 41 2) (.leaf .Y128_58 0 417 41 2))]
private theorem readyslice343_65:Ready 343 349 65 76:=by
  apply ready_batch slice343_65 rfl
  decide +kernel
private def slice343_76:List Tree:=[
  (.splitT 0 (.leaf .Y128_58 0 417 41 2) (.leaf .Y128_58 0 417 41 2)),
  (.splitT 0 (.leaf .Y128_58 0 416 42 2) (.leaf .Y128_58 0 416 42 2)),
  (.splitT 0 (.leaf .Y128_58 0 416 42 2) (.leaf .Y128_58 0 416 42 2)),
  (.splitT 0 (.leaf .Y128_58 0 415 42 2) (.leaf .Y128_58 0 416 42 2)),
  (.splitT 0 (.leaf .Y128_58 0 426 73 1) (.leaf .Y128_58 0 427 72 1)),
  (.splitT 0 (.leaf .Y128_58 0 423 76 1) (.leaf .Y128_58 0 424 75 1)),
  (.splitT 0 (.leaf .Y128_58 0 421 78 1) (.leaf .Y128_58 0 422 77 1)),
  (.splitT 0 (.leaf .Y128_58 0 420 79 1) (.leaf .Y128_58 0 420 79 1)),
  (.splitT 0 (.leaf .Y128_58 0 418 81 1) (.leaf .Y128_58 0 418 81 1)),
  (.splitT 0 (.leaf .Y128_58 0 417 82 1) (.leaf .Y128_58 0 417 82 1)),
  (.splitT 0 (.leaf .Y128_58 0 415 84 1) (.leaf .Y128_58 0 415 84 1)),
  (.splitT 0 (.leaf .Y122_58 0 425 85 1) (.leaf .Y122_58 0 426 84 1)),
  (.splitT 0 (.leaf .Y122_58 0 421 87 1) (.leaf .Y122_58 0 422 86 1)),
  (.splitT 0 (.leaf .Y122_58 0 419 87 1) (.leaf .Y122_58 0 419 87 1)),
  (.splitT 0 (.leaf .Y122_58 0 417 87 1) (.leaf .Y122_58 0 417 87 1)),
  (.splitT 0 (.leaf .Y144_55 0 423 75 1) (.leaf .Y122_58 0 415 87 1)),
  (.splitT 0 (.leaf .Y144_55 0 419 79 1) (.leaf .Y144_55 0 420 78 1)),
  (.splitT 0 (.leaf .Y144_55 0 417 81 1) (.leaf .Y144_55 0 418 80 1)),
  (.splitT 0 (.leaf .Y144_55 0 415 83 1) (.leaf .Y144_55 0 416 82 1)),
  (.splitT 0 (.leaf .Y144_55 0 413 83 1) (.leaf .Y144_55 0 413 83 1)),
  (.splitT 0 (.leaf .Y144_55 0 412 83 1) (.leaf .Y144_55 0 412 83 1)),
  (.splitT 0 (.leaf .Y144_55 0 410 83 1) (.leaf .Y144_55 0 410 83 1)),
  (.splitT 0 (.leaf .Y148_53 0 423 69 1) (.leaf .Y144_55 0 409 83 1)),
  (.splitT 0 (.leaf .Y148_53 0 417 73 1) (.leaf .Y148_53 0 419 71 1)),
  (.splitT 0 (.leaf .Y148_53 0 415 74 1) (.leaf .Y148_53 0 416 73 1)),
  (.splitT 0 (.leaf .Y148_53 0 412 75 1) (.leaf .Y148_53 0 413 74 1)),
  (.splitT 0 (.leaf .Y148_53 0 411 75 1) (.leaf .Y148_53 0 411 75 1)),
  (.splitT 0 (.leaf .Y148_53 0 410 75 1) (.leaf .Y148_53 0 410 75 1)),
  (.splitT 0 (.leaf .Y148_53 0 410 73 1) (.leaf .Y148_53 0 410 73 1)),
  (.splitT 0 (.leaf .Y148_53 0 410 72 1) (.leaf .Y148_53 0 409 73 1)),
  (.splitT 0 (.leaf .Y148_53 0 409 72 1) (.leaf .Y148_53 0 409 72 1)),
  (.splitT 0 (.leaf .Y148_53 0 409 71 1) (.leaf .Y148_53 0 409 71 1)),
  (.splitT 0 (.leaf .Y148_53 0 409 69 1) (.leaf .Y148_53 0 409 69 1)),
  (.splitT 0 (.leaf .Y148_53 0 409 68 1) (.leaf .Y148_53 0 409 68 1)),
  (.splitT 0 (.leaf .Y148_53 0 408 68 1) (.leaf .Y148_53 0 408 68 1)),
  (.splitT 0 (.leaf .Y148_53 0 408 67 1) (.leaf .Y148_53 0 408 67 1)),
  (.splitT 0 (.leaf .Y148_53 0 408 66 1) (.leaf .Y148_53 0 408 66 1)),
  (.splitT 0 (.leaf .Y148_53 0 408 65 1) (.leaf .Y148_53 0 408 65 1)),
  (.splitT 0 (.leaf .Y148_53 0 408 64 1) (.leaf .Y148_53 0 407 65 1)),
  (.splitT 0 (.leaf .Y148_53 0 407 64 1) (.leaf .Y148_53 0 407 64 1)),
  (.splitT 0 (.leaf .Y148_53 0 407 63 1) (.leaf .Y148_53 0 407 63 1)),
  (.splitT 0 (.leaf .Y148_53 0 407 61 1) (.leaf .Y148_53 0 407 61 1)),
  (.splitT 0 (.leaf .Y148_53 0 407 60 1) (.leaf .Y148_53 0 407 60 1)),
  (.splitT 0 (.leaf .Y148_53 0 406 60 1) (.leaf .Y148_53 0 406 60 1)),
  (.splitT 0 (.leaf .Y148_53 0 406 60 1) (.leaf .Y148_53 0 406 60 1)),
  (.splitT 0 (.leaf .Y148_53 0 406 59 1) (.leaf .Y148_53 0 406 59 1)),
  (.splitT 0 (.leaf .Y148_53 0 406 58 1) (.leaf .Y148_53 0 406 58 1)),
  (.splitT 0 (.leaf .Y148_53 0 406 57 1) (.leaf .Y148_53 0 406 57 1)),
  (.splitT 0 (.leaf .Y148_53 0 405 57 1) (.leaf .Y148_53 0 405 57 1)),
  (.splitT 0 (.leaf .Y148_53 0 405 56 1) (.leaf .Y148_53 0 405 56 1)),
  (.splitT 0 (.leaf .Y148_53 0 405 55 1) (.leaf .Y148_53 0 405 55 1)),
  (.splitT 0 (.leaf .Y148_53 0 405 54 1) (.leaf .Y148_53 0 405 54 1)),
  (.splitT 0 (.leaf .Y148_53 0 405 53 1) (.leaf .Y148_53 0 405 53 1)),
  (.splitT 0 (.leaf .Y148_53 0 404 53 1) (.leaf .Y148_53 0 404 53 1)),
  (.splitT 0 (.leaf .Y148_53 0 404 53 1) (.leaf .Y148_53 0 404 53 1)),
  (.splitT 0 (.leaf .Y148_53 0 404 52 1) (.leaf .Y148_53 0 404 52 1)),
  (.splitT 0 (.leaf .Y148_53 0 404 51 1) (.leaf .Y148_53 0 404 51 1)),
  (.splitT 0 (.leaf .Y148_53 0 404 50 1) (.leaf .Y148_53 0 404 50 1)),
  (.splitT 0 (.leaf .Y148_53 0 403 50 1) (.leaf .Y148_53 0 403 50 1)),
  (.splitT 0 (.leaf .Y148_53 0 403 50 1) (.leaf .Y148_53 0 403 50 1)),
  (.splitT 0 (.leaf .Y148_53 0 403 49 1) (.leaf .Y148_53 0 403 49 1)),
  (.splitT 0 (.leaf .Y148_53 0 403 48 1) (.leaf .Y148_53 0 403 48 1)),
  (.splitT 0 (.leaf .Y148_53 0 403 47 1) (.leaf .Y148_53 0 403 47 1)),
  (.splitT 0 (.leaf .Y148_53 0 403 47 1) (.leaf .Y148_53 0 403 47 1)),
  (.splitT 0 (.leaf .Y148_53 0 402 47 1) (.leaf .Y148_53 0 402 47 1)),
  (.splitT 0 (.leaf .Y148_53 0 402 46 1) (.leaf .Y148_53 0 402 46 1)),
  (.splitT 0 (.leaf .Y148_53 0 402 46 1) (.leaf .Y148_53 0 402 46 1)),
  (.splitT 0 (.leaf .Y148_53 0 402 45 1) (.leaf .Y148_53 0 402 45 1)),
  (.splitT 0 (.leaf .Y148_53 0 402 44 1) (.leaf .Y148_53 0 402 44 1)),
  (.splitT 0 (.leaf .Y148_53 0 402 44 1) (.leaf .Y148_53 0 401 45 1)),
  (.splitT 0 (.leaf .Y148_53 0 401 44 1) (.leaf .Y148_53 0 401 44 1))]
private theorem readyslice343_76:Ready 343 349 76 147:=by
  apply ready_batch slice343_76 rfl
  decide +kernel

theorem ready343:Ready 343 349 0 147:=
  (ready_append readyslice343_0 (ready_append readyslice343_28 (ready_append readyslice343_31 (ready_append readyslice343_34 (ready_append readyslice343_37 (ready_append readyslice343_40 (ready_append readyslice343_42 (ready_append readyslice343_44 (ready_append readyslice343_46 (ready_append readyslice343_48 (ready_append readyslice343_51 (ready_append readyslice343_53 (ready_append readyslice343_55 (ready_append readyslice343_58 (ready_append readyslice343_61 (ready_append readyslice343_63 (ready_append readyslice343_65 readyslice343_76)))))))))))))))))

end Koala6979.Pass86
