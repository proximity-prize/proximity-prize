import ProximityPrize.SubmissionLower.Arithmetic86

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace Koala6979.Pass86
private def slice291_0:List Tree:=[
  (.leaf .Y137_50 0 397 17 1),
  (.leaf .Y137_50 0 398 17 1),
  (.leaf .Y137_50 0 399 17 1),
  (.splitT 0 (.leaf .Y137_50 0 400 18 1) (.leaf .Y137_50 0 400 18 1)),
  (.splitT 0 (.leaf .Y137_50 0 401 19 1) (.leaf .Y137_50 0 401 19 1)),
  (.splitT 0 (.leaf .Y137_50 0 403 18 1) (.leaf .Y137_50 0 403 18 1)),
  (.splitT 0 (.leaf .Y137_50 0 404 19 1) (.leaf .Y137_50 0 404 19 1)),
  (.splitT 0 (.leaf .Y137_50 0 405 20 1) (.leaf .Y137_50 0 405 20 1)),
  (.splitT 0 (.leaf .Y137_50 0 407 20 1) (.leaf .Y137_50 0 407 20 1)),
  (.splitT 0 (.leaf .Y137_50 0 408 20 1) (.leaf .Y137_50 0 408 20 1)),
  (.splitT 0 (.leaf .Y137_50 0 410 20 1) (.leaf .Y137_50 0 410 20 1)),
  (.splitT 0 (.leaf .Y137_50 0 411 21 1) (.leaf .Y137_50 0 411 21 1)),
  (.splitT 0 (.leaf .Y137_50 0 413 21 1) (.leaf .Y137_50 0 413 21 1)),
  (.splitT 0 (.leaf .Y137_50 0 414 23 1) (.leaf .Y137_50 0 414 23 1)),
  (.splitT 0 (.leaf .Y137_50 0 416 23 1) (.leaf .Y137_50 0 416 23 1)),
  (.splitT 0 (.leaf .Y137_50 0 418 23 1) (.leaf .Y137_50 0 418 23 1)),
  (.splitT 0 (.leaf .Y137_50 0 420 24 1) (.leaf .Y137_50 0 420 24 1)),
  (.splitT 0 (.leaf .Y137_50 0 422 24 1) (.leaf .Y137_50 0 422 24 1)),
  (.splitT 0 (.leaf .Y137_50 0 424 25 1) (.leaf .Y137_50 0 424 25 1)),
  (.splitT 0 (.leaf .Y137_50 0 426 26 1) (.leaf .Y137_50 0 426 26 1)),
  (.splitT 0 (.leaf .Y137_50 0 428 26 1) (.leaf .Y137_50 0 428 26 1)),
  (.splitT 0 (.leaf .Y137_50 0 397 60 1) (.leaf .Y137_50 0 397 60 1)),
  (.splitT 0 (.leaf .Y137_50 0 400 60 1) (.leaf .Y137_50 0 400 60 1)),
  (.splitT 0 (.leaf .Y137_50 0 403 61 1) (.leaf .Y137_50 0 403 61 1)),
  (.splitT 0 (.leaf .Y137_50 0 406 61 1) (.leaf .Y137_50 0 406 61 1)),
  (.splitT 0 (.leaf .Y137_50 0 409 62 1) (.leaf .Y137_50 0 409 62 1)),
  (.splitT 0 (.leaf .Y141_49 0 410 64 1) (.leaf .Y141_49 0 410 64 1)),
  (.splitT 0 (.leaf .Y141_49 0 416 62 1) (.leaf .Y141_49 0 416 62 1)),
  (.splitT 0 (.leaf .Y137_50 0 414 34 2) (.leaf .Y137_50 0 414 34 2)),
  (.splitT 0 (.leaf .Y141_49 0 419 34 2) (.leaf .Y141_49 0 419 34 2)),
  (.splitT 0 (.leaf .Y141_49 0 407 28 3) (.leaf .Y141_49 0 407 28 3)),
  (.splitT 0 (.leaf .Y141_49 0 407 18 5) (.leaf .Y141_49 0 407 18 5)),
  (.splitT 0 (.leaf .Y141_49 0 408 11 9) (.leaf .Y141_49 0 408 11 9)),
  (.splitT 0 (.leaf .Y141_49 0 407 4 25) (.leaf .Y141_49 0 407 4 25)),
  (.splitB 166 (.splitT 0 (.leaf .Y143_58 111 395 77 1) (.leaf .Y144_55 111 407 91 1)) (.splitT 0 (.leaf .Y141_49 0 408 2 51) (.leaf .Y141_49 0 408 2 51))),
  (.splitB 163 (.splitT 0 (.leaf .Y143_58 111 395 77 1) (.leaf .Y144_55 111 408 90 1)) (.splitT 0 (.leaf .Y141_49 0 406 1 108) (.leaf .Y141_49 0 407 1 107)))]
private theorem readyslice291_0:Ready 291 317 0 36:=by
  apply ready_batch slice291_0 rfl
  decide +kernel
private def slice291_36:List Tree:=[
  (.splitB 161 (.splitT 0 (.leaf .Y143_58 111 395 77 1) (.leaf .Y141_54 111 401 54 2)) (.splitT 0 (.leaf .Y141_49 0 406 2 55) (.leaf .Y141_49 0 406 2 55))),
  (.splitB 158 (.splitT 0 (.leaf .Y143_58 111 395 77 1) (.leaf .Y141_54 111 402 54 2)) (.splitT 0 (.leaf .Y141_49 0 406 1 114) (.leaf .Y141_49 0 406 1 114)))]
private theorem readyslice291_36:Ready 291 317 36 38:=by
  apply ready_batch slice291_36 rfl
  decide +kernel
private def slice291_38:List Tree:=[
  (.splitB 156 (.splitT 0 (.leaf .Y143_58 111 395 77 1) (.leaf .Y141_54 111 404 53 2)) (.splitT 0 (.leaf .Y141_49 0 404 3 40) (.leaf .Y141_49 0 405 3 39))),
  (.splitB 153 (.splitT 0 (.leaf .Y143_58 111 395 77 1) (.leaf .Y135_53 111 406 11 10)) (.splitT 0 (.leaf .Y137_50 0 406 2 60) (.leaf .Y137_50 0 404 2 61))),
  (.splitT 0 (.splitB 149 (.leaf .Y143_58 111 395 77 1) (.leaf .Y137_50 0 404 1 128)) (.splitB 150 (.leaf .Y128_55 111 401 9 11) (.leaf .Y137_50 0 406 2 62)))]
private theorem readyslice291_38:Ready 291 317 38 41:=by
  apply ready_batch slice291_38 rfl
  decide +kernel
private def slice291_41:List Tree:=[
  (.splitB 146 (.splitT 0 (.leaf .Y143_58 111 395 77 1) (.leaf .Y139_53 111 402 23 5)) (.splitT 0 (.leaf .Y137_50 0 405 1 131) (.leaf .Y137_50 0 405 1 131))),
  (.splitB 143 (.splitT 0 (.leaf .Y143_58 111 396 76 1) (.splitT 7 (.leaf .Y132_55 111 400 25 4) (.splitB 134 (.leaf .Y135_53 111 402 7 17) (.leaf .Y134_53 111 401 17 7)))) (.splitT 0 (.leaf .Y137_50 0 403 2 69) (.leaf .Y137_50 0 405 1 136)))]
private theorem readyslice291_41:Ready 291 317 41 43:=by
  apply ready_batch slice291_41 rfl
  decide +kernel
private def slice291_43:List Tree:=[
  (.splitT 0 (.splitB 139 (.leaf .Y143_58 111 396 76 1) (.leaf .Y137_50 0 403 1 143)) (.splitB 140 (.splitT 7 (.leaf .Y130_55 111 403 19 5) (.splitB 130 (.leaf .Y128_55 111 401 11 9) (.leaf .Y135_53 111 406 22 5))) (.leaf .Y137_50 0 404 2 71))),
  (.splitB 136 (.splitT 0 (.leaf .Y143_58 111 395 77 1) (.splitT 7 (.leaf .Y139_53 111 408 18 6) (.splitB 125 (.leaf .Y130_55 111 402 20 5) (.leaf .Y135_53 111 400 20 6)))) (.splitT 0 (.leaf .Y137_50 0 402 2 72) (.leaf .Y137_50 0 405 1 141)))]
private theorem readyslice291_43:Ready 291 317 43 45:=by
  apply ready_batch slice291_43 rfl
  decide +kernel
private def slice291_45:List Tree:=[
  (.splitT 0 (.splitB 132 (.leaf .Y143_58 111 395 77 1) (.leaf .Y132_51 0 404 1 137)) (.splitB 133 (.splitT 8 (.leaf .Y135_53 111 401 5 23) (.splitB 115 (.leaf .Y135_53 111 402 4 29) (.splitB 121 (.leaf .Y135_53 111 401 12 10) (.splitB 127 (.leaf .Y122_55 111 401 2 61) (.leaf .Y129_53 111 402 10 12))))) (.leaf .Y137_50 0 402 2 72)))]
private theorem readyslice291_45:Ready 291 317 45 46:=by
  apply ready_batch slice291_45 rfl
  decide +kernel
private def slice291_46:List Tree:=[
  (.splitT 0 (.splitB 128 (.leaf .Y143_58 111 395 77 1) (.leaf .Y132_51 0 404 1 137)) (.splitB 129 (.splitT 8 (.leaf .Y135_53 111 404 4 28) (.splitB 117 (.leaf .Y135_53 111 405 3 37) (.leaf .Y129_53 111 402 3 38))) (.leaf .Y132_51 0 403 2 69))),
  (.splitB 124 (.splitT 0 (.leaf .Y143_58 111 395 77 1) (.splitT 8 (.leaf .Y135_53 111 404 4 28) (.splitB 112 (.leaf .Y144_52 111 401 9 14) (.leaf .Y122_55 111 404 7 17)))) (.splitT 0 (.leaf .Y132_51 0 402 2 67) (.leaf .Y132_51 0 403 1 138)))]
private theorem readyslice291_46:Ready 291 317 46 48:=by
  apply ready_batch slice291_46 rfl
  decide +kernel
private def slice291_48:List Tree:=[
  (.splitT 0 (.splitB 119 (.leaf .Y143_58 111 395 77 1) (.leaf .Y132_51 0 402 1 134)) (.splitB 121 (.splitT 8 (.leaf .Y134_53 111 404 1 112) (.splitB 101 (.leaf .Y135_53 111 402 3 38) (.splitB 108 (.leaf .Y134_53 111 401 9 13) (.splitB 115 (.leaf .Y129_53 111 404 4 28) (.leaf .Y132_52 111 400 8 16))))) (.leaf .Y132_51 0 403 2 69)))]
private theorem readyslice291_48:Ready 291 317 48 49:=by
  apply ready_batch slice291_48 rfl
  decide +kernel
private def slice291_49:List Tree:=[
  (.splitT 0 (.splitB 115 (.leaf .Y143_58 111 395 77 1) (.leaf .Y132_51 0 404 1 132)) (.splitB 116 (.splitT 8 (.leaf .Y134_53 111 405 1 111) (.splitB 103 (.leaf .Y135_53 111 402 3 38) (.leaf .Y133_52 111 402 1 124))) (.leaf .Y132_51 0 401 2 70)))]
private theorem readyslice291_49:Ready 291 317 49 50:=by
  apply ready_batch slice291_49 rfl
  decide +kernel
private def slice291_50:List Tree:=[
  (.splitT 0 (.splitB 110 (.leaf .Y143_58 111 395 77 1) (.leaf .Y132_51 0 403 1 133)) (.splitB 111 (.splitT 8 (.leaf .Y135_53 111 404 4 28) (.splitB 98 (.leaf .Y144_52 111 401 7 18) (.leaf .Y129_53 111 402 6 19))) (.leaf .Y132_51 0 404 1 137)))]
private theorem readyslice291_50:Ready 291 317 50 51:=by
  apply ready_batch slice291_50 rfl
  decide +kernel
private def slice291_51:List Tree:=[
  (.splitT 0 (.splitB 105 (.leaf .Y143_58 111 395 77 1) (.leaf .Y132_51 0 401 1 135)) (.splitB 106 (.splitT 9 (.leaf .Y134_53 111 402 3 38) (.splitB 93 (.leaf .Y122_55 111 403 2 60) (.splitB 100 (.leaf .Y129_53 111 402 6 19) (.leaf .Y133_52 111 400 10 13)))) (.leaf .Y121_53 0 403 1 125)))]
private theorem readyslice291_51:Ready 291 317 51 52:=by
  apply ready_batch slice291_51 rfl
  decide +kernel
private def slice291_52:List Tree:=[
  (.splitB 100 (.splitT 0 (.leaf .Y143_58 111 395 77 1) (.splitT 9 (.leaf .Y135_53 111 402 6 19) (.splitB 87 (.leaf .Y139_53 111 404 14 8) (.leaf .Y129_53 111 402 6 19)))) (.splitT 0 (.leaf .Y121_53 0 402 2 63) (.leaf .Y121_53 0 404 1 124))),
  (.splitB 93 (.splitT 0 (.leaf .Y143_58 111 395 77 1) (.splitT 9 (.leaf .Y139_53 111 404 16 7) (.splitB 81 (.leaf .Y132_55 111 400 33 3) (.leaf .Y135_53 111 401 20 6)))) (.splitT 0 (.leaf .Y121_53 0 404 1 124) (.leaf .Y121_53 0 404 1 124)))]
private theorem readyslice291_52:Ready 291 317 52 54:=by
  apply ready_batch slice291_52 rfl
  decide +kernel
private def slice291_54:List Tree:=[
  (.splitT 0 (.splitB 86 (.leaf .Y143_58 111 395 77 1) (.leaf .Y121_53 0 402 1 126)) (.splitB 87 (.splitT 9 (.leaf .Y129_55 111 408 30 3) (.splitB 76 (.leaf .Y128_55 111 401 25 4) (.leaf .Y129_53 111 404 7 16))) (.leaf .Y121_53 0 404 1 124))),
  (.splitB 78 (.splitT 0 (.leaf .Y143_58 111 395 77 1) (.leaf .Y122_55 111 406 13 9)) (.splitT 0 (.leaf .Y111_55 0 405 1 166) (.leaf .Y111_55 0 405 1 166)))]
private theorem readyslice291_54:Ready 291 317 54 56:=by
  apply ready_batch slice291_54 rfl
  decide +kernel
private def slice291_56:List Tree:=[
  (.splitT 0 (.splitB 69 (.leaf .Y143_58 111 395 77 1) (.leaf .Y111_55 0 406 1 160)) (.splitB 68 (.leaf .Y128_56 111 403 48 2) (.leaf .Y111_55 0 404 1 162)))]
private theorem readyslice291_56:Ready 291 317 56 57:=by
  apply ready_batch slice291_56 rfl
  decide +kernel
private def slice291_57:List Tree:=[
  (.splitB 59 (.splitT 0 (.leaf .Y143_58 111 395 77 1) (.leaf .Y138_55 111 399 50 2)) (.splitT 0 (.leaf .Y111_55 0 405 1 157) (.leaf .Y111_55 0 404 1 158)))]
private theorem readyslice291_57:Ready 291 317 57 58:=by
  apply ready_batch slice291_57 rfl
  decide +kernel
private def slice291_58:List Tree:=[
  (.splitB 49 (.splitT 0 (.leaf .Y143_58 111 394 78 1) (.leaf .Y138_55 111 399 50 2)) (.splitT 0 (.leaf .Y111_55 0 405 1 153) (.leaf .Y111_55 0 405 1 153))),
  (.splitT 0 (.leaf .Y111_55 0 405 1 148) (.leaf .Y111_55 0 407 1 146))]
private theorem readyslice291_58:Ready 291 317 58 60:=by
  apply ready_batch slice291_58 rfl
  decide +kernel
private def slice291_60:List Tree:=[
  (.splitT 0 (.leaf .Y111_55 0 405 5 29) (.leaf .Y111_55 0 405 5 29)),
  (.splitT 0 (.leaf .Y111_55 0 406 10 14) (.leaf .Y111_55 0 406 10 14)),
  (.splitT 0 (.leaf .Y111_55 0 407 15 9) (.leaf .Y111_55 0 407 15 9)),
  (.splitT 0 (.leaf .Y111_55 0 405 19 7) (.leaf .Y111_55 0 405 19 7)),
  (.splitT 0 (.leaf .Y111_55 0 403 27 5) (.leaf .Y111_55 0 403 27 5)),
  (.splitT 0 (.leaf .Y111_55 0 402 33 4) (.leaf .Y111_55 0 402 33 4)),
  (.splitT 0 (.leaf .Y111_55 0 402 42 3) (.leaf .Y111_55 0 402 42 3)),
  (.splitT 0 (.leaf .Y111_55 0 401 42 3) (.leaf .Y111_55 0 401 42 3)),
  (.splitT 0 (.leaf .Y111_55 0 404 59 2) (.leaf .Y111_55 0 404 59 2)),
  (.splitT 0 (.leaf .Y111_55 0 400 60 2) (.leaf .Y111_55 0 400 60 2)),
  (.splitT 0 (.leaf .Y111_55 0 399 59 2) (.leaf .Y111_55 0 399 59 2)),
  (.splitT 0 (.leaf .Y111_55 0 399 58 2) (.leaf .Y111_55 0 399 58 2)),
  (.splitT 0 (.leaf .Y137_50 0 401 55 2) (.leaf .Y137_50 0 402 55 2)),
  (.splitT 0 (.leaf .Y111_55 0 409 99 1) (.leaf .Y111_55 0 409 99 1)),
  (.splitT 0 (.leaf .Y111_55 0 405 101 1) (.leaf .Y111_55 0 405 101 1)),
  (.splitT 0 (.leaf .Y111_55 0 401 102 1) (.leaf .Y111_55 0 401 102 1)),
  (.splitT 0 (.leaf .Y137_50 0 409 92 1) (.leaf .Y137_50 0 410 91 1)),
  (.splitT 0 (.leaf .Y137_50 0 404 94 1) (.leaf .Y137_50 0 404 94 1)),
  (.splitT 0 (.leaf .Y137_50 0 400 96 1) (.leaf .Y137_50 0 401 95 1)),
  (.splitT 0 (.leaf .Y137_50 0 397 97 1) (.leaf .Y137_50 0 397 97 1)),
  (.splitT 0 (.leaf .Y137_50 0 395 97 1) (.leaf .Y137_50 0 395 97 1)),
  (.splitT 0 (.leaf .Y137_50 0 394 95 1) (.leaf .Y137_50 0 394 95 1)),
  (.splitT 0 (.leaf .Y137_50 0 394 93 1) (.leaf .Y137_50 0 394 93 1)),
  (.splitT 0 (.leaf .Y137_50 0 394 91 1) (.leaf .Y137_50 0 394 91 1)),
  (.splitT 0 (.leaf .Y137_50 0 393 90 1) (.leaf .Y137_50 0 393 90 1)),
  (.splitT 0 (.leaf .Y137_50 0 393 88 1) (.leaf .Y137_50 0 393 88 1)),
  (.splitT 0 (.leaf .Y137_50 0 392 87 1) (.leaf .Y137_50 0 392 87 1)),
  (.splitT 0 (.leaf .Y137_50 0 392 86 1) (.leaf .Y137_50 0 392 86 1)),
  (.splitT 0 (.leaf .Y137_50 0 392 84 1) (.leaf .Y137_50 0 392 84 1)),
  (.splitT 0 (.leaf .Y137_50 0 391 83 1) (.leaf .Y137_50 0 391 83 1)),
  (.splitT 0 (.leaf .Y137_50 0 391 81 1) (.leaf .Y137_50 0 391 81 1)),
  (.splitT 0 (.leaf .Y137_50 0 390 80 1) (.leaf .Y137_50 0 390 80 1)),
  (.splitT 0 (.leaf .Y137_50 0 390 79 1) (.leaf .Y137_50 0 390 79 1)),
  (.splitT 0 (.leaf .Y137_50 0 390 77 1) (.leaf .Y137_50 0 390 77 1)),
  (.splitT 0 (.leaf .Y137_50 0 389 77 1) (.leaf .Y137_50 0 389 77 1)),
  (.splitT 0 (.leaf .Y137_50 0 389 75 1) (.leaf .Y137_50 0 389 75 1)),
  (.splitT 0 (.leaf .Y137_50 0 389 74 1) (.leaf .Y137_50 0 388 75 1)),
  (.splitT 0 (.leaf .Y137_50 0 388 73 1) (.leaf .Y137_50 0 388 73 1)),
  (.splitT 0 (.leaf .Y137_50 0 388 72 1) (.leaf .Y137_50 0 388 72 1)),
  (.splitT 0 (.leaf .Y137_50 0 388 70 1) (.leaf .Y137_50 0 388 70 1)),
  (.splitT 0 (.leaf .Y137_50 0 387 70 1) (.leaf .Y137_50 0 387 70 1)),
  (.splitT 0 (.leaf .Y137_50 0 387 68 1) (.leaf .Y137_50 0 387 68 1)),
  (.splitT 0 (.leaf .Y137_50 0 386 68 1) (.leaf .Y137_50 0 386 68 1)),
  (.splitT 0 (.leaf .Y137_50 0 386 67 1) (.leaf .Y137_50 0 386 67 1)),
  (.splitT 0 (.leaf .Y137_50 0 386 65 1) (.leaf .Y137_50 0 386 65 1))]
private theorem readyslice291_60:Ready 291 317 60 105:=by
  apply ready_batch slice291_60 rfl
  decide +kernel
private def slice291_105:List Tree:=[
  (.splitT 0 (.leaf .Y137_50 0 385 65 1) (.leaf .Y137_50 0 385 65 1)),
  (.splitT 0 (.leaf .Y137_50 0 385 64 1) (.leaf .Y137_50 0 385 64 1)),
  (.splitT 0 (.leaf .Y137_50 0 385 63 1) (.leaf .Y137_50 0 385 63 1)),
  (.splitT 0 (.leaf .Y137_50 0 384 62 1) (.leaf .Y137_50 0 384 62 1)),
  (.splitT 0 (.leaf .Y137_50 0 384 61 1) (.leaf .Y137_50 0 384 61 1))]
private theorem readyslice291_105:Ready 291 317 105 110:=by
  apply ready_batch slice291_105 rfl
  decide +kernel

theorem ready291:Ready 291 317 0 110:=
  (ready_append readyslice291_0 (ready_append readyslice291_36 (ready_append readyslice291_38 (ready_append readyslice291_41 (ready_append readyslice291_43 (ready_append readyslice291_45 (ready_append readyslice291_46 (ready_append readyslice291_48 (ready_append readyslice291_49 (ready_append readyslice291_50 (ready_append readyslice291_51 (ready_append readyslice291_52 (ready_append readyslice291_54 (ready_append readyslice291_56 (ready_append readyslice291_57 (ready_append readyslice291_58 (ready_append readyslice291_60 readyslice291_105)))))))))))))))))

end Koala6979.Pass86
