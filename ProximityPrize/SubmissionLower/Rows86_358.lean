import ProximityPrize.SubmissionLower.Arithmetic86

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace Koala6979.Pass86
private def slice358_0:List Tree:=[
  (.leaf .Y148_56 0 421 43 1),
  (.leaf .Y148_56 0 422 43 1),
  (.leaf .Y148_56 0 423 43 1),
  (.splitT 0 (.leaf .Y148_56 0 424 44 1) (.leaf .Y148_56 0 424 44 1)),
  (.splitT 0 (.leaf .Y148_56 0 425 45 1) (.leaf .Y148_56 0 425 45 1)),
  (.splitT 0 (.leaf .Y148_56 0 426 45 1) (.leaf .Y148_56 0 426 45 1)),
  (.splitT 0 (.leaf .Y148_56 0 426 47 1) (.leaf .Y148_56 0 426 47 1)),
  (.splitT 0 (.leaf .Y148_56 0 426 49 1) (.leaf .Y148_56 0 426 49 1)),
  (.splitT 0 (.leaf .Y148_56 0 426 51 1) (.leaf .Y148_56 0 426 51 1)),
  (.splitT 0 (.leaf .Y148_56 0 426 52 1) (.leaf .Y148_56 0 426 52 1)),
  (.splitT 0 (.leaf .Y148_56 0 426 54 1) (.leaf .Y148_56 0 426 54 1)),
  (.splitT 0 (.leaf .Y148_56 0 426 56 1) (.leaf .Y148_56 0 426 56 1)),
  (.splitT 0 (.leaf .Y148_56 0 426 58 1) (.leaf .Y148_56 0 426 58 1)),
  (.splitT 0 (.leaf .Y148_56 0 426 61 1) (.leaf .Y148_56 0 426 61 1)),
  (.splitT 0 (.leaf .Y148_56 0 426 63 1) (.leaf .Y148_56 0 426 63 1)),
  (.splitT 0 (.leaf .Y148_56 0 427 62 1) (.leaf .Y148_56 0 427 62 1)),
  (.splitT 0 (.leaf .Y148_56 0 428 61 1) (.leaf .Y148_56 0 428 61 1)),
  (.splitT 0 (.leaf .Y148_56 0 429 60 1) (.leaf .Y148_56 0 429 60 1)),
  (.splitT 0 (.leaf .Y148_56 0 430 59 1) (.leaf .Y148_56 0 431 58 1)),
  (.splitT 0 (.leaf .Y148_56 0 428 21 3) (.leaf .Y148_56 0 427 2 31)),
  (.splitT 0 (.splitB 235 (.leaf .Y143_58 61 430 42 1) (.leaf .Y148_56 0 427 2 31)) (.splitB 236 (.leaf .Y143_58 61 430 42 1) (.leaf .Y148_56 0 426 2 32))),
  (.splitT 0 (.splitB 232 (.leaf .Y143_58 61 431 41 1) (.leaf .Y148_56 0 427 1 62)) (.splitB 234 (.leaf .Y143_58 61 431 41 1) (.leaf .Y148_56 0 426 2 32))),
  (.splitT 0 (.splitB 230 (.leaf .Y143_58 61 430 42 1) (.leaf .Y148_56 0 426 2 32)) (.splitB 231 (.leaf .Y143_58 61 431 41 1) (.leaf .Y148_56 0 427 1 62)))]
private theorem readyslice358_0:Ready 358 367 0 23:=by
  apply ready_batch slice358_0 rfl
  decide +kernel
private def slice358_23:List Tree:=[
  (.splitT 0 (.splitB 227 (.leaf .Y143_58 61 431 41 1) (.leaf .Y148_56 0 428 1 61)) (.splitB 228 (.leaf .Y143_58 61 431 41 1) (.leaf .Y148_56 0 427 1 62))),
  (.splitT 0 (.splitB 224 (.leaf .Y143_58 61 432 40 1) (.leaf .Y148_56 0 426 2 32)) (.splitB 226 (.leaf .Y143_58 61 431 41 1) (.leaf .Y148_56 0 426 2 32))),
  (.splitT 0 (.splitB 221 (.leaf .Y143_58 61 431 41 1) (.leaf .Y148_56 0 426 32 2)) (.splitB 222 (.leaf .Y143_58 61 432 40 1) (.leaf .Y148_56 0 426 32 2))),
  (.splitT 0 (.splitB 217 (.leaf .Y143_58 61 432 40 1) (.leaf .Y148_56 0 427 31 2)) (.splitB 218 (.leaf .Y143_58 61 432 40 1) (.leaf .Y148_56 0 427 31 2))),
  (.splitT 0 (.splitB 213 (.leaf .Y143_58 61 432 40 1) (.leaf .Y148_56 0 429 30 2)) (.splitB 215 (.leaf .Y143_58 61 432 40 1) (.leaf .Y148_56 0 429 30 2))),
  (.splitT 0 (.splitB 206 (.leaf .Y143_58 61 432 40 1) (.leaf .Y148_56 0 426 21 3)) (.splitB 209 (.leaf .Y143_58 61 432 40 1) (.leaf .Y148_56 0 426 1 63))),
  (.splitT 0 (.splitB 190 (.leaf .Y143_58 61 432 40 1) (.leaf .Y148_56 0 428 1 61)) (.splitB 194 (.leaf .Y143_58 61 432 40 1) (.leaf .Y148_56 0 427 1 62)))]
private theorem readyslice358_23:Ready 358 367 23 30:=by
  apply ready_batch slice358_23 rfl
  decide +kernel
private def slice358_30:List Tree:=[
  (.splitT 0 (.splitB 186 (.leaf .Y143_58 61 432 40 1) (.leaf .Y148_56 0 428 2 31)) (.splitB 189 (.leaf .Y143_58 61 432 40 1) (.leaf .Y148_56 0 427 1 62))),
  (.splitT 0 (.splitB 183 (.leaf .Y143_58 61 432 40 1) (.leaf .Y148_56 0 429 1 60)) (.splitB 185 (.leaf .Y143_58 61 432 40 1) (.leaf .Y148_56 0 428 1 61))),
  (.splitT 0 (.splitB 181 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 429 1 60)) (.splitB 182 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 428 1 61)))]
private theorem readyslice358_30:Ready 358 367 30 33:=by
  apply ready_batch slice358_30 rfl
  decide +kernel
private def slice358_33:List Tree:=[
  (.splitT 0 (.splitB 179 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 428 1 61)) (.splitB 181 (.leaf .Y143_58 61 432 40 1) (.leaf .Y148_56 0 427 1 62))),
  (.splitT 0 (.splitB 178 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 427 2 31)) (.splitB 179 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 428 1 61))),
  (.splitT 0 (.splitB 176 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 427 2 31)) (.splitB 177 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 428 1 61)))]
private theorem readyslice358_33:Ready 358 367 33 36:=by
  apply ready_batch slice358_33 rfl
  decide +kernel
private def slice358_36:List Tree:=[
  (.splitT 0 (.splitB 174 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 429 1 60)) (.splitB 176 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 428 1 61))),
  (.splitT 0 (.splitB 172 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 428 1 61)) (.splitB 173 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 427 1 62))),
  (.splitT 0 (.splitB 170 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 428 1 61)) (.splitB 171 (.leaf .Y143_58 61 434 38 1) (.leaf .Y148_56 0 427 1 62)))]
private theorem readyslice358_36:Ready 358 367 36 39:=by
  apply ready_batch slice358_36 rfl
  decide +kernel
private def slice358_39:List Tree:=[
  (.splitT 0 (.splitB 168 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 428 1 61)) (.splitB 170 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 427 1 62))),
  (.splitT 0 (.splitB 166 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 426 2 32)) (.splitB 167 (.leaf .Y143_58 61 434 38 1) (.leaf .Y148_56 0 426 1 63))),
  (.splitT 0 (.splitB 163 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 426 1 63)) (.splitB 165 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 427 1 62)))]
private theorem readyslice358_39:Ready 358 367 39 42:=by
  apply ready_batch slice358_39 rfl
  decide +kernel
private def slice358_42:List Tree:=[
  (.splitT 0 (.splitB 161 (.leaf .Y143_58 61 434 38 1) (.leaf .Y148_56 0 427 1 62)) (.splitB 163 (.leaf .Y143_58 61 434 38 1) (.leaf .Y148_56 0 426 1 63))),
  (.splitT 0 (.splitB 159 (.leaf .Y143_58 61 434 38 1) (.leaf .Y148_56 0 427 1 62)) (.splitB 161 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 427 1 62))),
  (.splitT 0 (.splitB 157 (.leaf .Y143_58 61 434 38 1) (.leaf .Y148_56 0 427 1 62)) (.splitB 158 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 426 1 63)))]
private theorem readyslice358_42:Ready 358 367 42 45:=by
  apply ready_batch slice358_42 rfl
  decide +kernel
private def slice358_45:List Tree:=[
  (.splitT 0 (.splitB 154 (.leaf .Y143_58 61 434 38 1) (.leaf .Y148_56 0 426 1 63)) (.splitB 157 (.leaf .Y140_58 61 434 4 10) (.leaf .Y148_56 0 427 1 62))),
  (.splitT 0 (.splitB 152 (.leaf .Y143_58 61 434 38 1) (.leaf .Y148_56 0 427 1 62)) (.splitB 154 (.leaf .Y140_58 61 434 6 7) (.leaf .Y148_56 0 426 1 63))),
  (.splitT 0 (.splitB 150 (.leaf .Y143_58 61 434 38 1) (.leaf .Y148_56 0 426 2 32)) (.splitB 151 (.leaf .Y140_58 61 434 8 5) (.leaf .Y148_56 0 426 1 63)))]
private theorem readyslice358_45:Ready 358 367 45 48:=by
  apply ready_batch slice358_45 rfl
  decide +kernel
private def slice358_48:List Tree:=[
  (.splitT 0 (.splitB 147 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 426 1 63)) (.splitB 150 (.splitT 8 (.leaf .Y143_58 61 433 39 1) (.splitB 122 (.leaf .Y143_58 61 433 39 1) (.leaf .Y140_58 61 433 20 2))) (.leaf .Y148_56 0 427 1 62))),
  (.splitT 0 (.splitB 145 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 427 1 62)) (.splitB 147 (.splitT 8 (.leaf .Y140_58 61 434 10 4) (.splitB 118 (.leaf .Y143_58 61 434 38 1) (.leaf .Y140_58 61 432 20 2))) (.leaf .Y148_56 0 426 1 63))),
  (.splitT 0 (.splitB 142 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 426 1 63)) (.splitB 144 (.splitT 8 (.leaf .Y140_58 61 434 13 3) (.splitB 114 (.leaf .Y143_58 61 433 39 1) (.leaf .Y140_58 61 431 21 2))) (.leaf .Y148_56 0 427 1 62)))]
private theorem readyslice358_48:Ready 358 367 48 51:=by
  apply ready_batch slice358_48 rfl
  decide +kernel
private def slice358_51:List Tree:=[
  (.splitT 0 (.splitB 139 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 426 1 63)) (.splitB 111 (.splitT 9 (.leaf .Y143_58 61 433 39 1) (.leaf .Y143_58 61 433 39 1)) (.splitB 142 (.splitT 9 (.leaf .Y143_58 61 430 42 1) (.splitB 127 (.leaf .Y143_58 61 430 42 1) (.leaf .Y140_58 61 429 22 2))) (.leaf .Y148_56 0 426 1 63)))),
  (.splitT 0 (.splitB 137 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 427 1 62)) (.splitB 107 (.splitT 9 (.leaf .Y143_58 61 433 39 1) (.leaf .Y143_58 61 433 39 1)) (.splitB 139 (.splitT 9 (.leaf .Y143_58 61 430 42 1) (.splitB 123 (.leaf .Y143_58 61 430 42 1) (.leaf .Y140_58 61 429 22 2))) (.leaf .Y148_56 0 426 1 63)))),
  (.splitT 0 (.splitB 134 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 426 1 63)) (.splitB 103 (.splitT 9 (.leaf .Y143_58 61 433 39 1) (.leaf .Y143_58 61 433 39 1)) (.splitB 136 (.splitT 9 (.leaf .Y148_57 61 431 50 1) (.leaf .Y139_58 61 432 8 5)) (.leaf .Y148_56 0 426 1 63))))]
private theorem readyslice358_51:Ready 358 367 51 54:=by
  apply ready_batch slice358_51 rfl
  decide +kernel
private def slice358_54:List Tree:=[
  (.splitT 0 (.splitB 131 (.leaf .Y143_58 61 432 40 1) (.leaf .Y148_56 0 426 1 63)) (.splitB 99 (.splitT 9 (.leaf .Y143_58 61 432 40 1) (.leaf .Y143_58 61 433 39 1)) (.splitB 134 (.splitT 9 (.leaf .Y140_58 61 430 21 2) (.splitB 117 (.leaf .Y140_58 61 430 21 2) (.splitB 126 (.leaf .Y140_58 61 429 22 2) (.leaf .Y138_58 61 429 5 9)))) (.leaf .Y148_56 0 426 1 63)))),
  (.splitT 0 (.splitB 129 (.leaf .Y143_58 61 433 39 1) (.leaf .Y148_56 0 427 1 62)) (.splitB 95 (.splitT 9 (.leaf .Y143_58 61 433 39 1) (.leaf .Y143_58 61 433 39 1)) (.splitB 131 (.splitT 9 (.leaf .Y140_58 61 430 21 2) (.splitB 113 (.leaf .Y143_58 61 429 43 1) (.leaf .Y138_58 61 430 3 14))) (.leaf .Y148_56 0 426 1 63)))),
  (.splitT 0 (.splitB 125 (.leaf .Y143_58 61 433 39 1) (.leaf .Y142_57 0 429 1 52)) (.splitB 91 (.splitT 9 (.leaf .Y143_58 61 433 39 1) (.leaf .Y143_58 61 432 40 1)) (.splitB 128 (.splitT 9 (.leaf .Y140_58 61 430 21 2) (.splitB 110 (.leaf .Y143_58 61 429 43 1) (.leaf .Y139_58 61 430 21 2))) (.leaf .Y148_56 0 426 1 63))))]
private theorem readyslice358_54:Ready 358 367 54 57:=by
  apply ready_batch slice358_54 rfl
  decide +kernel
private def slice358_57:List Tree:=[
  (.splitT 0 (.splitB 121 (.leaf .Y143_58 61 432 40 1) (.leaf .Y142_57 0 429 1 52)) (.splitB 87 (.splitT 10 (.leaf .Y143_58 61 432 40 1) (.leaf .Y143_58 61 432 40 1)) (.splitB 125 (.splitT 10 (.leaf .Y139_58 61 430 14 3) (.splitB 106 (.leaf .Y140_58 61 430 21 2) (.splitB 116 (.leaf .Y139_58 61 430 21 2) (.splitB 121 (.leaf .Y138_58 61 428 11 4) (.splitT 15 (.leaf .Y148_57 61 426 55 1) (.splitT 17 (.leaf .Y148_57 61 426 55 1) (.splitT 18 (.leaf .Y148_57 61 426 55 1) (.leaf .Y143_57 61 430 10 4)))))))) (.leaf .Y137_58 0 428 1 44)))),
  (.splitT 0 (.splitB 115 (.leaf .Y143_58 61 432 40 1) (.leaf .Y137_58 0 428 1 44)) (.splitB 80 (.splitT 10 (.leaf .Y143_58 61 432 40 1) (.leaf .Y143_58 61 432 40 1)) (.splitB 116 (.splitT 10 (.leaf .Y140_58 61 430 21 2) (.splitB 98 (.leaf .Y143_58 61 429 43 1) (.leaf .Y138_58 61 429 8 6))) (.leaf .Y137_58 0 429 1 43)))),
  (.splitB 107 (.splitT 0 (.leaf .Y143_58 61 432 40 1) (.splitB 73 (.splitT 10 (.leaf .Y143_58 61 432 39 1) (.leaf .Y143_58 61 432 40 1)) (.splitT 10 (.leaf .Y143_58 61 429 42 1) (.leaf .Y139_58 61 434 19 2)))) (.splitT 0 (.leaf .Y137_58 0 429 1 43) (.leaf .Y137_58 0 429 1 43)))]
private theorem readyslice358_57:Ready 358 367 57 60:=by
  apply ready_batch slice358_57 rfl
  decide +kernel
private def slice358_60:List Tree:=[
  (.splitT 0 (.splitB 98 (.leaf .Y143_58 61 432 40 1) (.leaf .Y137_58 0 430 1 42)) (.splitB 100 (.splitT 10 (.leaf .Y140_58 61 433 16 2) (.splitB 67 (.leaf .Y143_58 61 432 40 1) (.leaf .Y138_58 61 432 1 40))) (.leaf .Y137_58 0 430 1 42))),
  (.splitT 0 (.splitB 89 (.leaf .Y143_58 61 432 40 1) (.leaf .Y137_58 0 430 1 42)) (.splitB 90 (.splitT 10 (.leaf .Y143_58 61 432 31 1) (.splitB 60 (.leaf .Y143_58 61 432 40 1) (.leaf .Y140_58 61 435 37 1))) (.leaf .Y137_58 0 430 1 42))),
  (.splitB 80 (.splitT 0 (.leaf .Y143_58 61 432 40 1) (.leaf .Y143_58 61 432 40 1)) (.splitT 0 (.leaf .Y137_58 0 430 1 42) (.leaf .Y137_58 0 430 1 42))),
  (.splitT 0 (.splitB 64 (.leaf .Y143_58 61 432 40 1) (.leaf .Y132_59 0 428 1 56)) (.splitB 73 (.leaf .Y143_58 61 432 40 1) (.leaf .Y137_58 0 430 1 42)))]
private theorem readyslice358_60:Ready 358 367 60 64:=by
  apply ready_batch slice358_60 rfl
  decide +kernel
private def slice358_64:List Tree:=[
  (.splitT 0 (.splitB 42 (.leaf .Y143_58 61 431 41 1) (.leaf .Y132_59 0 428 1 56)) (.splitB 52 (.leaf .Y143_58 61 431 41 1) (.leaf .Y132_59 0 428 1 56))),
  (.splitT 0 (.leaf .Y132_59 0 428 1 56) (.splitB 28 (.leaf .Y143_58 61 430 42 1) (.leaf .Y132_59 0 428 1 56))),
  (.splitT 0 (.leaf .Y132_59 0 428 6 10) (.leaf .Y132_59 0 428 3 19)),
  (.splitT 0 (.leaf .Y132_59 0 428 10 6) (.leaf .Y132_59 0 428 8 7)),
  (.splitT 0 (.leaf .Y132_59 0 428 14 4) (.leaf .Y132_59 0 428 14 4)),
  (.splitT 0 (.leaf .Y132_59 0 428 19 3) (.leaf .Y132_59 0 428 14 4)),
  (.splitT 0 (.leaf .Y132_59 0 428 19 3) (.leaf .Y132_59 0 428 19 3)),
  (.splitT 0 (.leaf .Y132_59 0 428 28 2) (.leaf .Y132_59 0 428 28 2)),
  (.splitT 0 (.leaf .Y132_59 0 428 28 2) (.leaf .Y132_59 0 428 28 2)),
  (.splitT 0 (.leaf .Y137_58 0 430 21 2) (.leaf .Y137_58 0 432 20 2))]
private theorem readyslice358_64:Ready 358 367 64 74:=by
  apply ready_batch slice358_64 rfl
  decide +kernel
private def slice358_74:List Tree:=[
  (.splitT 0 (.leaf .Y137_58 0 428 22 2) (.leaf .Y137_58 0 429 22 2)),
  (.splitT 0 (.leaf .Y137_58 0 428 22 2) (.leaf .Y137_58 0 428 22 2)),
  (.splitT 0 (.leaf .Y137_58 0 427 23 2) (.leaf .Y137_58 0 427 23 2)),
  (.splitT 0 (.leaf .Y137_58 0 434 38 1) (.leaf .Y137_58 0 427 23 2)),
  (.splitT 0 (.leaf .Y137_58 0 432 40 1) (.leaf .Y137_58 0 433 39 1)),
  (.splitT 0 (.leaf .Y137_58 0 430 42 1) (.leaf .Y137_58 0 431 41 1)),
  (.splitT 0 (.leaf .Y137_58 0 429 43 1) (.leaf .Y137_58 0 429 43 1)),
  (.splitT 0 (.leaf .Y137_58 0 428 44 1) (.leaf .Y137_58 0 428 44 1)),
  (.splitT 0 (.leaf .Y137_58 0 426 46 1) (.leaf .Y137_58 0 427 45 1)),
  (.splitT 0 (.leaf .Y137_58 0 426 46 1) (.leaf .Y137_58 0 426 46 1)),
  (.splitT 0 (.leaf .Y137_58 0 425 47 1) (.leaf .Y137_58 0 425 47 1)),
  (.splitT 0 (.leaf .Y137_58 0 424 48 1) (.leaf .Y137_58 0 424 48 1)),
  (.splitT 0 (.leaf .Y137_58 0 424 48 1) (.leaf .Y137_58 0 424 48 1)),
  (.splitT 0 (.leaf .Y137_58 0 423 49 1) (.leaf .Y137_58 0 423 49 1)),
  (.splitT 0 (.leaf .Y137_58 0 423 49 1) (.leaf .Y137_58 0 423 49 1)),
  (.splitT 0 (.leaf .Y137_58 0 423 49 1) (.leaf .Y137_58 0 423 49 1)),
  (.splitT 0 (.leaf .Y137_58 0 422 50 1) (.leaf .Y137_58 0 422 50 1)),
  (.splitT 0 (.leaf .Y137_58 0 422 50 1) (.leaf .Y137_58 0 422 50 1)),
  (.splitT 0 (.leaf .Y137_58 0 422 50 1) (.leaf .Y137_58 0 422 50 1)),
  (.splitT 0 (.leaf .Y137_58 0 422 50 1) (.leaf .Y137_58 0 422 50 1)),
  (.splitT 0 (.leaf .Y137_58 0 421 51 1) (.leaf .Y137_58 0 421 51 1)),
  (.splitT 0 (.leaf .Y137_58 0 421 51 1) (.leaf .Y137_58 0 421 51 1)),
  (.splitT 0 (.leaf .Y137_58 0 420 52 1) (.leaf .Y137_58 0 421 51 1)),
  (.splitT 0 (.leaf .Y137_58 0 420 52 1) (.leaf .Y137_58 0 420 52 1)),
  (.splitT 0 (.leaf .Y137_58 0 420 52 1) (.leaf .Y137_58 0 420 52 1)),
  (.splitT 0 (.leaf .Y137_58 0 420 52 1) (.leaf .Y137_58 0 420 52 1)),
  (.splitT 0 (.leaf .Y137_58 0 420 52 1) (.leaf .Y137_58 0 420 52 1)),
  (.splitT 0 (.leaf .Y137_58 0 420 52 1) (.leaf .Y137_58 0 419 53 1)),
  (.splitT 0 (.leaf .Y148_56 0 426 63 1) (.leaf .Y137_58 0 419 53 1)),
  (.splitT 0 (.leaf .Y148_56 0 424 65 1) (.leaf .Y148_56 0 426 63 1)),
  (.splitT 0 (.leaf .Y148_56 0 423 66 1) (.leaf .Y148_56 0 424 65 1)),
  (.splitT 0 (.leaf .Y148_56 0 422 67 1) (.leaf .Y148_56 0 423 66 1)),
  (.splitT 0 (.leaf .Y148_56 0 421 68 1) (.leaf .Y148_56 0 422 67 1)),
  (.splitT 0 (.leaf .Y148_56 0 420 69 1) (.leaf .Y148_56 0 421 68 1)),
  (.splitT 0 (.leaf .Y148_56 0 419 70 1) (.leaf .Y148_56 0 420 69 1)),
  (.splitT 0 (.leaf .Y148_56 0 418 71 1) (.leaf .Y148_56 0 419 70 1)),
  (.splitT 0 (.leaf .Y148_56 0 418 71 1) (.leaf .Y148_56 0 418 71 1)),
  (.splitT 0 (.leaf .Y148_56 0 417 72 1) (.leaf .Y148_56 0 418 71 1)),
  (.splitT 0 (.leaf .Y148_56 0 417 72 1) (.leaf .Y148_56 0 417 72 1)),
  (.splitT 0 (.leaf .Y148_56 0 417 72 1) (.leaf .Y148_56 0 417 72 1)),
  (.splitT 0 (.leaf .Y148_56 0 417 72 1) (.leaf .Y148_56 0 417 72 1)),
  (.splitT 0 (.leaf .Y148_56 0 416 73 1) (.leaf .Y148_56 0 416 73 1)),
  (.splitT 0 (.leaf .Y148_56 0 416 72 1) (.leaf .Y148_56 0 416 72 1)),
  (.splitT 0 (.leaf .Y148_56 0 416 70 1) (.leaf .Y148_56 0 416 70 1)),
  (.splitT 0 (.leaf .Y148_56 0 416 69 1) (.leaf .Y148_56 0 416 69 1)),
  (.splitT 0 (.leaf .Y148_56 0 416 68 1) (.leaf .Y148_56 0 416 68 1)),
  (.splitT 0 (.leaf .Y148_56 0 416 68 1) (.leaf .Y148_56 0 416 68 1)),
  (.splitT 0 (.leaf .Y148_56 0 416 67 1) (.leaf .Y148_56 0 416 67 1)),
  (.splitT 0 (.leaf .Y148_56 0 415 67 1) (.leaf .Y148_56 0 415 67 1)),
  (.splitT 0 (.leaf .Y148_56 0 415 66 1) (.leaf .Y148_56 0 415 66 1)),
  (.splitT 0 (.leaf .Y148_56 0 415 65 1) (.leaf .Y148_56 0 415 65 1)),
  (.splitT 0 (.leaf .Y148_56 0 415 64 1) (.leaf .Y148_56 0 415 64 1)),
  (.splitT 0 (.leaf .Y148_56 0 415 63 1) (.leaf .Y148_56 0 415 63 1)),
  (.splitT 0 (.leaf .Y148_56 0 415 62 1) (.leaf .Y148_56 0 414 63 1)),
  (.splitT 0 (.leaf .Y148_56 0 414 62 1) (.leaf .Y148_56 0 414 62 1)),
  (.splitT 0 (.leaf .Y148_56 0 414 61 1) (.leaf .Y148_56 0 414 61 1)),
  (.splitT 0 (.leaf .Y148_56 0 414 61 1) (.leaf .Y148_56 0 414 61 1)),
  (.splitT 0 (.leaf .Y148_56 0 414 60 1) (.leaf .Y148_56 0 414 60 1)),
  (.splitT 0 (.leaf .Y148_56 0 414 59 1) (.leaf .Y148_56 0 414 59 1)),
  (.splitT 0 (.leaf .Y148_56 0 414 58 1) (.leaf .Y148_56 0 414 58 1)),
  (.splitT 0 (.leaf .Y148_56 0 414 57 1) (.leaf .Y148_56 0 413 58 1)),
  (.splitT 0 (.leaf .Y148_56 0 414 57 1) (.leaf .Y148_56 0 413 58 1)),
  (.splitT 0 (.leaf .Y148_56 0 413 57 1) (.leaf .Y148_56 0 413 57 1)),
  (.splitT 0 (.leaf .Y148_56 0 413 56 1) (.leaf .Y148_56 0 413 56 1)),
  (.splitT 0 (.leaf .Y148_56 0 413 55 1) (.leaf .Y148_56 0 413 55 1)),
  (.splitT 0 (.leaf .Y148_56 0 413 55 1) (.leaf .Y148_56 0 413 55 1)),
  (.splitT 0 (.leaf .Y148_56 0 413 54 1) (.leaf .Y148_56 0 413 54 1)),
  (.splitT 0 (.leaf .Y148_56 0 413 53 1) (.leaf .Y148_56 0 413 53 1)),
  (.splitT 0 (.leaf .Y148_56 0 412 54 1) (.leaf .Y148_56 0 412 54 1)),
  (.splitT 0 (.leaf .Y148_56 0 412 53 1) (.leaf .Y148_56 0 412 53 1)),
  (.splitT 0 (.leaf .Y148_56 0 412 52 1) (.leaf .Y148_56 0 412 52 1)),
  (.splitT 0 (.leaf .Y148_56 0 412 52 1) (.leaf .Y148_56 0 412 52 1)),
  (.splitT 0 (.leaf .Y148_56 0 412 51 1) (.leaf .Y148_56 0 412 51 1)),
  (.splitT 0 (.leaf .Y148_56 0 412 50 1) (.leaf .Y148_56 0 412 50 1)),
  (.splitT 0 (.leaf .Y148_56 0 412 50 1) (.leaf .Y148_56 0 412 50 1)),
  (.splitT 0 (.leaf .Y148_56 0 412 49 1) (.leaf .Y148_56 0 412 49 1)),
  (.splitT 0 (.leaf .Y148_56 0 412 48 1) (.leaf .Y148_56 0 411 49 1)),
  (.splitT 0 (.leaf .Y148_56 0 411 49 1) (.leaf .Y148_56 0 411 49 1)),
  (.splitT 0 (.leaf .Y148_56 0 411 48 1) (.leaf .Y148_56 0 411 48 1))]
private theorem readyslice358_74:Ready 358 367 74 153:=by
  apply ready_batch slice358_74 rfl
  decide +kernel
private def slice358_153:List Tree:=[
  (.splitT 0 (.leaf .Y148_56 0 411 47 1) (.leaf .Y148_56 0 411 47 1)),
  (.splitT 0 (.leaf .Y148_56 0 411 47 1) (.leaf .Y148_56 0 411 47 1)),
  (.splitT 0 (.leaf .Y148_56 0 411 46 1) (.leaf .Y148_56 0 411 46 1)),
  (.splitT 0 (.leaf .Y148_56 0 411 46 1) (.leaf .Y148_56 0 411 46 1)),
  (.splitT 0 (.leaf .Y148_56 0 411 45 1) (.leaf .Y148_56 0 411 45 1)),
  (.splitT 0 (.leaf .Y148_56 0 410 46 1) (.leaf .Y148_56 0 410 46 1)),
  (.splitT 0 (.leaf .Y148_56 0 410 45 1) (.leaf .Y148_56 0 410 45 1)),
  (.splitT 0 (.leaf .Y148_56 0 410 45 1) (.leaf .Y148_56 0 410 45 1)),
  (.splitT 0 (.leaf .Y148_56 0 410 44 1) (.leaf .Y148_56 0 410 44 1)),
  (.splitT 0 (.leaf .Y148_56 0 410 43 1) (.leaf .Y148_56 0 410 43 1)),
  (.splitT 0 (.leaf .Y148_56 0 410 43 1) (.leaf .Y148_56 0 410 43 1)),
  (.splitT 0 (.leaf .Y148_56 0 410 42 1) (.leaf .Y148_56 0 410 42 1)),
  (.splitT 0 (.leaf .Y148_56 0 410 42 1) (.leaf .Y148_56 0 410 42 1)),
  (.splitT 0 (.leaf .Y148_56 0 410 41 1) (.leaf .Y148_56 0 410 41 1)),
  (.splitT 0 (.leaf .Y148_56 0 410 41 1) (.leaf .Y148_56 0 410 41 1)),
  (.splitT 0 (.leaf .Y148_56 0 409 41 1) (.leaf .Y148_56 0 409 41 1)),
  (.splitT 0 (.leaf .Y148_56 0 409 41 1) (.leaf .Y148_56 0 409 41 1)),
  (.splitT 0 (.leaf .Y148_56 0 409 40 1) (.leaf .Y148_56 0 409 40 1)),
  (.splitT 0 (.leaf .Y148_56 0 409 40 1) (.leaf .Y148_56 0 409 40 1)),
  (.splitT 0 (.leaf .Y148_56 0 409 39 1) (.leaf .Y148_56 0 409 39 1)),
  (.splitT 0 (.leaf .Y148_56 0 409 39 1) (.leaf .Y148_56 0 409 39 1)),
  (.splitT 0 (.leaf .Y148_56 0 409 39 1) (.leaf .Y148_56 0 409 39 1)),
  (.splitT 0 (.leaf .Y148_56 0 409 38 1) (.leaf .Y148_56 0 409 38 1)),
  (.splitT 0 (.leaf .Y148_56 0 409 38 1) (.leaf .Y148_56 0 409 38 1)),
  (.splitT 0 (.leaf .Y148_56 0 408 38 1) (.leaf .Y148_56 0 408 38 1)),
  (.splitT 0 (.leaf .Y148_56 0 408 38 1) (.leaf .Y148_56 0 408 38 1)),
  (.splitT 0 (.leaf .Y148_56 0 408 37 1) (.leaf .Y148_56 0 408 37 1)),
  (.splitT 0 (.leaf .Y148_56 0 408 37 1) (.leaf .Y148_56 0 408 37 1))]
private theorem readyslice358_153:Ready 358 367 153 181:=by
  apply ready_batch slice358_153 rfl
  decide +kernel

theorem ready358:Ready 358 367 0 181:=
  (ready_append readyslice358_0 (ready_append readyslice358_23 (ready_append readyslice358_30 (ready_append readyslice358_33 (ready_append readyslice358_36 (ready_append readyslice358_39 (ready_append readyslice358_42 (ready_append readyslice358_45 (ready_append readyslice358_48 (ready_append readyslice358_51 (ready_append readyslice358_54 (ready_append readyslice358_57 (ready_append readyslice358_60 (ready_append readyslice358_64 (ready_append readyslice358_74 readyslice358_153)))))))))))))))

end Koala6979.Pass86
