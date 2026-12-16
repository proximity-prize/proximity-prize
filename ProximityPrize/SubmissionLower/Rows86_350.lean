import ProximityPrize.SubmissionLower.Arithmetic86

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace Koala6979.Pass86
private def slice350_0:List Tree:=[
  (.leaf .Y148_55 0 411 43 1),
  (.leaf .Y148_55 0 412 43 1),
  (.leaf .Y148_55 0 413 43 1),
  (.splitT 0 (.leaf .Y148_55 0 414 44 1) (.leaf .Y148_55 0 414 44 1)),
  (.splitT 0 (.leaf .Y148_55 0 415 45 1) (.leaf .Y148_55 0 415 45 1)),
  (.splitT 0 (.leaf .Y148_55 0 416 45 1) (.leaf .Y148_55 0 416 45 1)),
  (.splitT 0 (.leaf .Y148_55 0 418 45 1) (.leaf .Y148_55 0 418 45 1)),
  (.splitT 0 (.leaf .Y148_55 0 419 46 1) (.leaf .Y148_55 0 419 46 1)),
  (.splitT 0 (.leaf .Y148_55 0 420 47 1) (.leaf .Y148_55 0 420 47 1)),
  (.splitT 0 (.leaf .Y148_55 0 422 46 1) (.leaf .Y148_55 0 422 46 1)),
  (.splitT 0 (.leaf .Y148_55 0 423 47 1) (.leaf .Y148_55 0 423 47 1)),
  (.splitT 0 (.leaf .Y148_55 0 424 48 1) (.leaf .Y148_55 0 424 48 1)),
  (.splitT 0 (.leaf .Y148_55 0 426 48 1) (.leaf .Y148_55 0 426 48 1)),
  (.splitT 0 (.leaf .Y148_55 0 426 51 1) (.leaf .Y148_55 0 426 51 1)),
  (.splitT 0 (.leaf .Y148_55 0 426 53 1) (.leaf .Y148_55 0 426 53 1)),
  (.splitT 0 (.leaf .Y148_55 0 426 55 1) (.leaf .Y148_55 0 426 55 1)),
  (.splitT 0 (.leaf .Y148_55 0 426 58 1) (.leaf .Y148_55 0 426 58 1)),
  (.splitT 0 (.leaf .Y148_55 0 426 60 1) (.leaf .Y148_55 0 426 60 1)),
  (.splitT 0 (.leaf .Y148_55 0 426 63 1) (.leaf .Y148_55 0 426 63 1)),
  (.splitT 0 (.leaf .Y148_55 0 429 63 1) (.leaf .Y148_55 0 430 62 1)),
  (.splitT 0 (.leaf .Y148_55 0 426 17 4) (.leaf .Y148_55 0 426 17 4)),
  (.splitT 0 (.leaf .Y148_55 0 426 9 8) (.leaf .Y148_55 0 426 9 8)),
  (.splitT 0 (.leaf .Y148_55 0 426 1 72) (.leaf .Y148_55 0 426 1 72)),
  (.splitB 222 (.splitT 0 (.leaf .Y143_58 71 424 48 1) (.leaf .Y143_58 71 424 48 1)) (.splitT 0 (.leaf .Y148_55 0 426 1 72) (.leaf .Y148_55 0 426 2 36)))]
private theorem readyslice350_0:Ready 350 357 0 24:=by
  apply ready_batch slice350_0 rfl
  decide +kernel
private def slice350_24:List Tree:=[
  (.splitB 220 (.splitT 0 (.leaf .Y143_58 71 424 48 1) (.leaf .Y143_58 71 424 48 1)) (.splitT 0 (.leaf .Y148_55 0 426 1 72) (.leaf .Y148_55 0 426 1 72))),
  (.splitB 218 (.splitT 0 (.leaf .Y143_58 71 424 48 1) (.leaf .Y143_58 71 425 47 1)) (.splitT 0 (.leaf .Y148_55 0 426 1 72) (.leaf .Y148_55 0 426 1 72))),
  (.splitB 216 (.splitT 0 (.leaf .Y143_58 71 425 47 1) (.leaf .Y143_58 71 425 47 1)) (.splitT 0 (.leaf .Y148_55 0 426 1 72) (.leaf .Y148_55 0 426 2 36)))]
private theorem readyslice350_24:Ready 350 357 24 27:=by
  apply ready_batch slice350_24 rfl
  decide +kernel
private def slice350_27:List Tree:=[
  (.splitB 214 (.splitT 0 (.leaf .Y143_58 71 425 47 1) (.leaf .Y143_58 71 425 47 1)) (.splitT 0 (.leaf .Y148_55 0 426 2 36) (.leaf .Y148_55 0 426 1 72))),
  (.splitB 212 (.splitT 0 (.leaf .Y143_58 71 425 47 1) (.leaf .Y143_58 71 425 47 1)) (.splitT 0 (.leaf .Y148_55 0 426 2 36) (.leaf .Y148_55 0 426 2 36))),
  (.splitB 209 (.splitT 0 (.leaf .Y143_58 71 425 47 1) (.leaf .Y143_58 71 425 47 1)) (.splitT 0 (.leaf .Y148_55 0 426 1 72) (.leaf .Y148_55 0 426 1 72)))]
private theorem readyslice350_27:Ready 350 357 27 30:=by
  apply ready_batch slice350_27 rfl
  decide +kernel
private def slice350_30:List Tree:=[
  (.splitB 207 (.splitT 0 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_58 71 425 47 1)) (.splitT 0 (.leaf .Y148_55 0 426 1 72) (.leaf .Y148_55 0 426 1 72))),
  (.splitB 205 (.splitT 0 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_58 71 426 46 1)) (.splitT 0 (.leaf .Y148_55 0 426 2 36) (.leaf .Y148_55 0 426 2 36))),
  (.splitB 202 (.splitT 0 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_58 71 426 46 1)) (.splitT 0 (.leaf .Y148_55 0 426 1 72) (.leaf .Y148_55 0 426 1 72)))]
private theorem readyslice350_30:Ready 350 357 30 33:=by
  apply ready_batch slice350_30 rfl
  decide +kernel
private def slice350_33:List Tree:=[
  (.splitT 0 (.splitB 199 (.leaf .Y143_58 71 426 46 1) (.leaf .Y148_55 0 426 1 72)) (.splitB 200 (.leaf .Y143_58 71 426 46 1) (.leaf .Y148_55 0 426 1 72))),
  (.splitB 197 (.splitT 0 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_58 71 426 46 1)) (.splitT 0 (.leaf .Y148_55 0 426 2 36) (.leaf .Y148_55 0 426 1 72))),
  (.splitB 194 (.splitT 0 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_58 71 426 46 1)) (.splitT 0 (.leaf .Y148_55 0 426 1 72) (.leaf .Y148_55 0 426 1 72)))]
private theorem readyslice350_33:Ready 350 357 33 36:=by
  apply ready_batch slice350_33 rfl
  decide +kernel
private def slice350_36:List Tree:=[
  (.splitB 191 (.splitT 0 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_58 71 426 46 1)) (.splitT 0 (.leaf .Y148_55 0 426 2 36) (.leaf .Y148_55 0 426 1 72))),
  (.splitB 187 (.splitT 0 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_58 71 426 46 1)) (.splitT 0 (.leaf .Y148_55 0 426 1 72) (.leaf .Y148_55 0 426 1 72))),
  (.splitB 182 (.splitT 0 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_58 71 426 46 1)) (.splitT 0 (.leaf .Y148_55 0 426 1 72) (.leaf .Y148_55 0 426 1 72)))]
private theorem readyslice350_36:Ready 350 357 36 39:=by
  apply ready_batch slice350_36 rfl
  decide +kernel
private def slice350_39:List Tree:=[
  (.splitT 0 (.splitB 178 (.leaf .Y143_58 71 426 46 1) (.leaf .Y148_55 0 426 1 72)) (.splitB 179 (.leaf .Y143_58 71 426 46 1) (.leaf .Y148_55 0 426 1 72))),
  (.splitB 175 (.splitT 0 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_58 71 426 46 1)) (.splitT 0 (.leaf .Y148_55 0 426 1 72) (.leaf .Y148_55 0 425 1 73))),
  (.splitB 173 (.splitT 0 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_58 71 426 46 1)) (.splitT 0 (.leaf .Y148_55 0 425 2 37) (.leaf .Y148_55 0 425 2 37)))]
private theorem readyslice350_39:Ready 350 357 39 42:=by
  apply ready_batch slice350_39 rfl
  decide +kernel
private def slice350_42:List Tree:=[
  (.splitB 171 (.splitT 0 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_57 71 430 1 51)) (.splitT 0 (.leaf .Y148_55 0 426 2 36) (.leaf .Y148_55 0 426 1 72))),
  (.splitT 0 (.splitB 168 (.leaf .Y143_58 71 426 46 1) (.leaf .Y148_55 0 425 1 73)) (.splitB 169 (.leaf .Y143_57 71 429 1 52) (.leaf .Y148_55 0 425 2 37)))]
private theorem readyslice350_42:Ready 350 357 42 44:=by
  apply ready_batch slice350_42 rfl
  decide +kernel
private def slice350_44:List Tree:=[
  (.splitB 166 (.splitT 0 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_57 71 429 1 52)) (.splitT 0 (.leaf .Y148_55 0 425 1 73) (.leaf .Y148_55 0 425 1 73))),
  (.splitT 0 (.splitB 164 (.leaf .Y143_58 71 426 46 1) (.leaf .Y148_55 0 425 1 73)) (.splitB 165 (.splitT 8 (.leaf .Y140_58 71 427 23 2) (.splitB 137 (.leaf .Y143_58 71 426 46 1) (.leaf .Y148_56 71 426 21 3))) (.leaf .Y148_55 0 424 2 37)))]
private theorem readyslice350_44:Ready 350 357 44 46:=by
  apply ready_batch slice350_44 rfl
  decide +kernel
private def slice350_46:List Tree:=[
  (.splitB 162 (.splitT 0 (.leaf .Y143_58 71 426 46 1) (.splitT 8 (.leaf .Y143_57 71 429 4 13) (.splitB 133 (.leaf .Y143_58 71 426 46 1) (.leaf .Y148_56 71 426 21 3)))) (.splitT 0 (.leaf .Y148_55 0 424 2 37) (.leaf .Y148_55 0 425 1 73))),
  (.splitT 0 (.splitB 158 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_56 0 423 1 66)) (.splitB 129 (.splitT 8 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_58 71 426 46 1)) (.splitB 159 (.splitT 8 (.leaf .Y148_57 71 423 58 1) (.leaf .Y138_58 71 425 16 3)) (.leaf .Y143_56 0 424 1 65)))),
  (.splitT 0 (.splitB 155 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_56 0 424 1 65)) (.splitB 126 (.splitT 8 (.leaf .Y143_58 71 426 46 1) (.leaf .Y140_58 71 427 23 2)) (.splitB 157 (.splitT 8 (.leaf .Y140_58 71 428 44 1) (.splitB 142 (.leaf .Y139_58 71 424 24 2) (.leaf .Y146_56 71 423 14 5))) (.leaf .Y143_56 0 425 1 64))))]
private theorem readyslice350_46:Ready 350 357 46 49:=by
  apply ready_batch slice350_46 rfl
  decide +kernel
private def slice350_49:List Tree:=[
  (.splitT 0 (.splitB 151 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_56 0 423 1 66)) (.splitB 121 (.splitT 8 (.leaf .Y143_58 71 426 46 1) (.leaf .Y140_58 71 434 38 1)) (.splitB 153 (.splitT 8 (.leaf .Y140_58 71 428 44 1) (.splitB 137 (.leaf .Y140_58 71 428 44 1) (.leaf .Y137_58 71 424 16 3))) (.leaf .Y143_56 0 425 1 64)))),
  (.splitT 0 (.splitB 148 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_56 0 424 1 65)) (.splitB 117 (.splitT 8 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_58 71 426 46 1)) (.splitB 149 (.splitT 8 (.leaf .Y140_58 71 427 45 1) (.splitB 133 (.leaf .Y140_58 71 427 45 1) (.leaf .Y138_58 71 423 25 2))) (.leaf .Y143_56 0 424 1 65)))),
  (.splitT 0 (.splitB 144 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_56 0 424 1 65)) (.splitB 113 (.splitT 9 (.leaf .Y143_58 71 426 46 1) (.leaf .Y139_58 71 430 21 2)) (.splitB 146 (.splitT 9 (.leaf .Y138_58 71 425 24 2) (.splitB 130 (.leaf .Y143_57 71 424 19 3) (.splitB 138 (.leaf .Y142_57 71 423 20 3) (.leaf .Y144_56 71 423 2 33)))) (.leaf .Y143_56 0 424 1 65))))]
private theorem readyslice350_49:Ready 350 357 49 52:=by
  apply ready_batch slice350_49 rfl
  decide +kernel
private def slice350_52:List Tree:=[
  (.splitT 0 (.splitB 140 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_56 0 422 1 67)) (.splitB 108 (.splitT 9 (.leaf .Y143_58 71 426 46 1) (.leaf .Y140_58 71 432 40 1)) (.splitB 142 (.splitT 9 (.leaf .Y137_58 71 427 15 3) (.splitB 125 (.leaf .Y139_58 71 432 40 1) (.splitB 134 (.leaf .Y137_58 71 428 22 2) (.leaf .Y146_56 71 422 17 4)))) (.leaf .Y143_56 0 424 1 65)))),
  (.splitT 0 (.splitB 137 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_56 0 424 1 65)) (.splitB 104 (.splitT 9 (.leaf .Y143_58 71 426 46 1) (.leaf .Y140_58 71 432 40 1)) (.splitB 138 (.splitT 9 (.leaf .Y142_57 71 424 15 4) (.splitB 121 (.leaf .Y140_58 71 426 46 1) (.leaf .Y146_56 71 423 11 6))) (.leaf .Y143_56 0 424 1 65)))),
  (.splitT 0 (.splitB 133 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_56 0 424 1 65)) (.splitB 100 (.splitT 9 (.leaf .Y143_58 71 426 46 1) (.leaf .Y139_58 71 427 23 2)) (.splitB 135 (.splitT 9 (.leaf .Y136_58 71 425 8 6) (.splitB 118 (.leaf .Y136_58 71 425 7 7) (.splitB 127 (.leaf .Y140_57 71 423 6 10) (.splitB 131 (.leaf .Y139_57 71 424 3 19) (.splitT 14 (.leaf .Y138_58 71 427 45 1) (.splitT 16 (.leaf .Y138_58 71 427 45 1) (.splitT 17 (.leaf .Y138_58 71 428 44 1) (.splitB 133 (.leaf .Y139_57 71 425 7 8) (.splitB 134 (.leaf .Y144_56 71 422 9 7) (.leaf .Y144_56 71 423 9 6)))))))))) (.leaf .Y143_56 0 424 1 65))))]
private theorem readyslice350_52:Ready 350 357 52 55:=by
  apply ready_batch slice350_52 rfl
  decide +kernel
private def slice350_55:List Tree:=[
  (.splitT 0 (.splitB 129 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_56 0 424 1 65)) (.splitB 95 (.splitT 9 (.leaf .Y143_58 71 426 46 1) (.leaf .Y140_58 71 431 41 1)) (.splitB 130 (.splitT 9 (.leaf .Y136_58 71 424 10 5) (.splitB 113 (.leaf .Y138_58 71 424 24 2) (.splitB 122 (.leaf .Y142_57 71 423 20 3) (.leaf .Y139_57 71 423 4 15)))) (.leaf .Y143_56 0 422 1 67)))),
  (.splitT 0 (.splitB 125 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_56 0 424 1 65)) (.splitB 90 (.splitT 9 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_58 71 426 46 1)) (.splitB 126 (.splitT 9 (.leaf .Y141_57 71 425 7 8) (.splitB 108 (.leaf .Y140_58 71 425 47 1) (.splitB 117 (.leaf .Y138_58 71 430 42 1) (.leaf .Y146_56 71 424 17 4)))) (.leaf .Y143_56 0 423 1 66))))]
private theorem readyslice350_55:Ready 350 357 55 57:=by
  apply ready_batch slice350_55 rfl
  decide +kernel
private def slice350_57:List Tree:=[
  (.splitT 0 (.splitB 121 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_56 0 424 1 65)) (.splitB 86 (.splitT 10 (.leaf .Y143_58 71 426 46 1) (.leaf .Y140_58 71 431 41 1)) (.splitB 105 (.splitT 10 (.leaf .Y143_58 71 422 50 1) (.leaf .Y136_58 71 424 12 4)) (.splitB 123 (.splitT 10 (.leaf .Y138_58 71 429 43 1) (.splitB 114 (.leaf .Y140_57 71 425 8 7) (.splitB 119 (.leaf .Y144_56 71 423 1 66) (.splitT 15 (.leaf .Y138_58 71 425 47 1) (.splitT 17 (.leaf .Y148_56 71 422 34 2) (.splitT 18 (.leaf .Y148_56 71 421 30 2) (.splitB 121 (.leaf .Y138_57 71 423 1 46) (.splitB 122 (.leaf .Y138_57 71 423 2 23) (.leaf .Y143_56 0 424 1 52))))))))) (.leaf .Y143_56 0 423 1 66)))))]
private theorem readyslice350_57:Ready 350 357 57 58:=by
  apply ready_batch slice350_57 rfl
  decide +kernel
private def slice350_58:List Tree:=[
  (.splitT 0 (.splitB 116 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_56 0 422 1 67)) (.splitB 81 (.splitT 10 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_58 71 425 47 1)) (.splitB 100 (.splitT 10 (.leaf .Y143_58 71 422 50 1) (.leaf .Y139_58 71 428 44 1)) (.splitB 118 (.splitT 10 (.leaf .Y138_58 71 428 44 1) (.splitB 109 (.leaf .Y137_58 71 422 25 2) (.splitB 114 (.leaf .Y141_57 71 421 20 3) (.leaf .Y139_57 71 422 10 6)))) (.leaf .Y143_56 0 423 1 66))))),
  (.splitT 0 (.splitB 112 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_56 0 423 1 66)) (.splitB 76 (.splitT 10 (.leaf .Y143_58 71 426 45 1) (.leaf .Y143_58 71 426 46 1)) (.splitB 113 (.splitT 10 (.leaf .Y141_57 71 426 9 5) (.splitB 95 (.leaf .Y138_58 71 433 39 1) (.leaf .Y139_57 71 425 1 56))) (.leaf .Y143_56 0 422 1 67))))]
private theorem readyslice350_58:Ready 350 357 58 60:=by
  apply ready_batch slice350_58 rfl
  decide +kernel
private def slice350_60:List Tree:=[
  (.splitT 0 (.splitB 108 (.leaf .Y143_58 71 426 46 1) (.leaf .Y143_56 0 424 1 65)) (.splitB 72 (.splitT 10 (.leaf .Y143_58 71 426 39 1) (.leaf .Y143_58 71 425 47 1)) (.splitB 110 (.splitT 10 (.leaf .Y140_57 71 426 1 43) (.splitB 91 (.leaf .Y138_58 71 432 40 1) (.splitB 101 (.leaf .Y141_57 71 422 15 4) (.splitB 106 (.leaf .Y139_57 71 423 9 7) (.splitT 15 (.leaf .Y137_58 71 423 42 1) (.splitT 18 (.leaf .Y137_58 71 427 45 1) (.splitT 19 (.leaf .Y137_58 71 423 42 1) (.splitB 108 (.leaf .Y139_57 71 421 12 4) (.leaf .Y138_57 71 422 6 8))))))))) (.leaf .Y143_56 0 422 1 67)))),
  (.splitT 0 (.splitB 103 (.leaf .Y143_58 71 425 47 1) (.leaf .Y143_56 0 423 1 66)) (.splitB 67 (.splitT 10 (.leaf .Y143_58 71 425 37 1) (.leaf .Y143_58 71 425 47 1)) (.splitB 105 (.splitT 10 (.leaf .Y136_58 71 426 21 2) (.splitB 86 (.leaf .Y138_58 71 430 42 1) (.splitB 96 (.leaf .Y138_58 71 426 46 1) (.leaf .Y139_57 71 422 9 7)))) (.leaf .Y132_58 0 423 1 61))))]
private theorem readyslice350_60:Ready 350 357 60 62:=by
  apply ready_batch slice350_60 rfl
  decide +kernel
private def slice350_62:List Tree:=[
  (.splitB 95 (.splitT 0 (.leaf .Y143_58 71 425 47 1) (.splitB 60 (.splitT 10 (.leaf .Y143_58 71 425 37 1) (.leaf .Y143_58 71 425 47 1)) (.splitT 10 (.leaf .Y137_58 71 430 35 1) (.splitB 78 (.leaf .Y143_58 71 422 50 1) (.leaf .Y137_58 71 432 40 1))))) (.splitT 0 (.leaf .Y132_58 0 423 1 61) (.leaf .Y132_58 0 424 1 60))),
  (.splitT 0 (.splitB 85 (.leaf .Y143_58 71 424 48 1) (.leaf .Y132_58 0 424 1 60)) (.splitB 86 (.splitT 11 (.leaf .Y136_58 71 428 10 4) (.splitB 53 (.leaf .Y143_58 71 425 47 1) (.leaf .Y134_58 71 425 4 13))) (.leaf .Y132_58 0 424 1 60))),
  (.splitB 75 (.splitT 0 (.leaf .Y143_58 71 424 48 1) (.leaf .Y136_58 71 427 12 4)) (.splitT 0 (.leaf .Y132_58 0 424 1 60) (.leaf .Y132_58 0 424 1 60)))]
private theorem readyslice350_62:Ready 350 357 62 65:=by
  apply ready_batch slice350_62 rfl
  decide +kernel
private def slice350_65:List Tree:=[
  (.splitT 0 (.splitB 58 (.leaf .Y143_58 71 424 48 1) (.leaf .Y127_59 0 425 1 78)) (.splitB 61 (.leaf .Y143_58 71 423 49 1) (.leaf .Y127_59 0 425 1 78))),
  (.splitT 0 (.splitB 36 (.leaf .Y143_58 71 423 49 1) (.leaf .Y127_59 0 426 1 77)) (.splitB 45 (.leaf .Y138_58 71 431 41 1) (.leaf .Y127_59 0 426 1 77)))]
private theorem readyslice350_65:Ready 350 357 65 67:=by
  apply ready_batch slice350_65 rfl
  decide +kernel
private def slice350_67:List Tree:=[
  (.splitT 0 (.leaf .Y127_59 0 428 3 25) (.leaf .Y127_59 0 428 1 75)),
  (.splitT 0 (.leaf .Y127_59 0 427 10 8) (.leaf .Y127_59 0 427 9 9)),
  (.splitT 0 (.leaf .Y127_59 0 427 16 5) (.leaf .Y127_59 0 427 13 6)),
  (.splitT 0 (.leaf .Y127_59 0 425 20 4) (.leaf .Y127_59 0 427 19 4)),
  (.splitT 0 (.leaf .Y127_59 0 426 26 3) (.leaf .Y127_59 0 427 26 3)),
  (.splitT 0 (.leaf .Y127_59 0 424 27 3) (.leaf .Y127_59 0 425 26 3)),
  (.splitT 0 (.leaf .Y127_59 0 427 38 2) (.leaf .Y127_59 0 423 27 3)),
  (.splitT 0 (.leaf .Y127_59 0 425 39 2) (.leaf .Y127_59 0 425 39 2)),
  (.splitT 0 (.leaf .Y127_59 0 423 40 2) (.leaf .Y127_59 0 423 40 2)),
  (.splitT 0 (.leaf .Y127_59 0 422 41 2) (.leaf .Y127_59 0 422 41 2)),
  (.splitT 0 (.leaf .Y127_59 0 422 41 2) (.leaf .Y127_59 0 421 41 2)),
  (.splitT 0 (.leaf .Y127_59 0 421 41 2) (.leaf .Y127_59 0 421 41 2)),
  (.splitT 0 (.leaf .Y127_59 0 421 41 2) (.leaf .Y127_59 0 421 41 2)),
  (.splitT 0 (.leaf .Y132_58 0 430 54 1) (.leaf .Y127_59 0 420 42 2)),
  (.splitT 0 (.leaf .Y127_59 0 427 76 1) (.leaf .Y132_58 0 428 56 1)),
  (.splitT 0 (.leaf .Y127_59 0 426 77 1) (.leaf .Y127_59 0 426 77 1)),
  (.splitT 0 (.leaf .Y127_59 0 424 79 1) (.leaf .Y127_59 0 425 78 1)),
  (.splitT 0 (.leaf .Y127_59 0 423 80 1) (.leaf .Y127_59 0 424 79 1)),
  (.splitT 0 (.leaf .Y127_59 0 422 81 1) (.leaf .Y127_59 0 422 81 1)),
  (.splitT 0 (.leaf .Y127_59 0 421 82 1) (.leaf .Y127_59 0 421 82 1)),
  (.splitT 0 (.leaf .Y127_59 0 420 83 1) (.leaf .Y127_59 0 421 82 1)),
  (.splitT 0 (.leaf .Y127_59 0 419 84 1) (.leaf .Y127_59 0 419 84 1)),
  (.splitT 0 (.leaf .Y127_59 0 418 85 1) (.leaf .Y127_59 0 418 85 1)),
  (.splitT 0 (.leaf .Y127_59 0 417 86 1) (.leaf .Y127_59 0 418 85 1)),
  (.splitT 0 (.leaf .Y127_59 0 416 87 1) (.leaf .Y127_59 0 417 86 1)),
  (.splitT 0 (.leaf .Y143_56 0 425 64 1) (.leaf .Y127_59 0 416 87 1)),
  (.splitT 0 (.leaf .Y143_56 0 422 67 1) (.leaf .Y143_56 0 424 65 1)),
  (.splitT 0 (.leaf .Y143_56 0 420 69 1) (.leaf .Y143_56 0 421 68 1)),
  (.splitT 0 (.leaf .Y143_56 0 419 70 1) (.leaf .Y143_56 0 420 69 1)),
  (.splitT 0 (.leaf .Y143_56 0 418 71 1) (.leaf .Y143_56 0 419 70 1)),
  (.splitT 0 (.leaf .Y143_56 0 416 73 1) (.leaf .Y143_56 0 417 72 1)),
  (.splitT 0 (.leaf .Y143_56 0 415 74 1) (.leaf .Y143_56 0 416 73 1)),
  (.splitT 0 (.leaf .Y143_56 0 414 75 1) (.leaf .Y143_56 0 415 74 1)),
  (.splitT 0 (.leaf .Y148_55 0 422 75 1) (.leaf .Y148_55 0 423 74 1)),
  (.splitT 0 (.leaf .Y148_55 0 419 76 1) (.leaf .Y148_55 0 419 76 1)),
  (.splitT 0 (.leaf .Y148_55 0 417 77 1) (.leaf .Y148_55 0 418 76 1)),
  (.splitT 0 (.leaf .Y148_55 0 416 77 1) (.leaf .Y148_55 0 416 77 1)),
  (.splitT 0 (.leaf .Y148_55 0 414 77 1) (.leaf .Y148_55 0 414 77 1)),
  (.splitT 0 (.leaf .Y148_55 0 413 77 1) (.leaf .Y148_55 0 413 77 1)),
  (.splitT 0 (.leaf .Y148_55 0 413 76 1) (.leaf .Y148_55 0 413 76 1)),
  (.splitT 0 (.leaf .Y148_55 0 412 76 1) (.leaf .Y148_55 0 412 76 1)),
  (.splitT 0 (.leaf .Y148_55 0 412 74 1) (.leaf .Y148_55 0 412 74 1))]
private theorem readyslice350_67:Ready 350 357 67 109:=by
  apply ready_batch slice350_67 rfl
  decide +kernel
private def slice350_109:List Tree:=[
  (.splitT 0 (.leaf .Y148_55 0 412 73 1) (.leaf .Y148_55 0 412 73 1)),
  (.splitT 0 (.leaf .Y148_55 0 412 72 1) (.leaf .Y148_55 0 412 72 1)),
  (.splitT 0 (.leaf .Y148_55 0 411 72 1) (.leaf .Y148_55 0 412 71 1)),
  (.splitT 0 (.leaf .Y148_55 0 411 71 1) (.leaf .Y148_55 0 411 71 1)),
  (.splitT 0 (.leaf .Y148_55 0 411 70 1) (.leaf .Y148_55 0 411 70 1)),
  (.splitT 0 (.leaf .Y148_55 0 411 69 1) (.leaf .Y148_55 0 411 69 1)),
  (.splitT 0 (.leaf .Y148_55 0 411 68 1) (.leaf .Y148_55 0 411 68 1)),
  (.splitT 0 (.leaf .Y148_55 0 411 67 1) (.leaf .Y148_55 0 411 67 1)),
  (.splitT 0 (.leaf .Y148_55 0 410 66 1) (.leaf .Y148_55 0 410 66 1)),
  (.splitT 0 (.leaf .Y148_55 0 410 65 1) (.leaf .Y148_55 0 410 65 1)),
  (.splitT 0 (.leaf .Y148_55 0 410 64 1) (.leaf .Y148_55 0 410 64 1)),
  (.splitT 0 (.leaf .Y148_55 0 410 64 1) (.leaf .Y148_55 0 410 64 1)),
  (.splitT 0 (.leaf .Y148_55 0 410 63 1) (.leaf .Y148_55 0 410 63 1)),
  (.splitT 0 (.leaf .Y148_55 0 409 63 1) (.leaf .Y148_55 0 409 63 1)),
  (.splitT 0 (.leaf .Y148_55 0 409 62 1) (.leaf .Y148_55 0 409 62 1)),
  (.splitT 0 (.leaf .Y148_55 0 409 61 1) (.leaf .Y148_55 0 409 61 1)),
  (.splitT 0 (.leaf .Y148_55 0 409 60 1) (.leaf .Y148_55 0 409 60 1)),
  (.splitT 0 (.leaf .Y148_55 0 409 59 1) (.leaf .Y148_55 0 409 59 1)),
  (.splitT 0 (.leaf .Y148_55 0 409 58 1) (.leaf .Y148_55 0 409 58 1)),
  (.splitT 0 (.leaf .Y148_55 0 408 58 1) (.leaf .Y148_55 0 408 58 1)),
  (.splitT 0 (.leaf .Y148_55 0 408 57 1) (.leaf .Y148_55 0 408 57 1)),
  (.splitT 0 (.leaf .Y148_55 0 408 57 1) (.leaf .Y148_55 0 408 57 1)),
  (.splitT 0 (.leaf .Y148_55 0 408 56 1) (.leaf .Y148_55 0 408 56 1)),
  (.splitT 0 (.leaf .Y148_55 0 408 55 1) (.leaf .Y148_55 0 408 55 1)),
  (.splitT 0 (.leaf .Y148_55 0 408 54 1) (.leaf .Y148_55 0 408 54 1)),
  (.splitT 0 (.leaf .Y148_55 0 408 53 1) (.leaf .Y148_55 0 407 54 1)),
  (.splitT 0 (.leaf .Y148_55 0 407 54 1) (.leaf .Y148_55 0 407 54 1)),
  (.splitT 0 (.leaf .Y148_55 0 407 53 1) (.leaf .Y148_55 0 407 53 1)),
  (.splitT 0 (.leaf .Y148_55 0 407 52 1) (.leaf .Y148_55 0 407 52 1)),
  (.splitT 0 (.leaf .Y148_55 0 407 51 1) (.leaf .Y148_55 0 407 51 1)),
  (.splitT 0 (.leaf .Y148_55 0 407 51 1) (.leaf .Y148_55 0 407 51 1)),
  (.splitT 0 (.leaf .Y148_55 0 407 50 1) (.leaf .Y148_55 0 407 50 1)),
  (.splitT 0 (.leaf .Y148_55 0 406 50 1) (.leaf .Y148_55 0 406 50 1)),
  (.splitT 0 (.leaf .Y148_55 0 406 50 1) (.leaf .Y148_55 0 406 50 1)),
  (.splitT 0 (.leaf .Y148_55 0 406 49 1) (.leaf .Y148_55 0 406 49 1)),
  (.splitT 0 (.leaf .Y148_55 0 406 48 1) (.leaf .Y148_55 0 406 48 1)),
  (.splitT 0 (.leaf .Y148_55 0 406 48 1) (.leaf .Y148_55 0 406 48 1)),
  (.splitT 0 (.leaf .Y148_55 0 406 47 1) (.leaf .Y148_55 0 406 47 1)),
  (.splitT 0 (.leaf .Y148_55 0 406 46 1) (.leaf .Y148_55 0 406 46 1)),
  (.splitT 0 (.leaf .Y148_55 0 405 47 1) (.leaf .Y148_55 0 405 47 1)),
  (.splitT 0 (.leaf .Y148_55 0 405 46 1) (.leaf .Y148_55 0 405 46 1)),
  (.splitT 0 (.leaf .Y148_55 0 405 45 1) (.leaf .Y148_55 0 405 45 1)),
  (.splitT 0 (.leaf .Y148_55 0 405 45 1) (.leaf .Y148_55 0 405 45 1)),
  (.splitT 0 (.leaf .Y148_55 0 405 44 1) (.leaf .Y148_55 0 405 44 1)),
  (.splitT 0 (.leaf .Y148_55 0 405 43 1) (.leaf .Y148_55 0 405 43 1)),
  (.splitT 0 (.leaf .Y148_55 0 405 43 1) (.leaf .Y148_55 0 405 43 1)),
  (.splitT 0 (.leaf .Y148_55 0 404 43 1) (.leaf .Y148_55 0 404 43 1)),
  (.splitT 0 (.leaf .Y148_55 0 404 43 1) (.leaf .Y148_55 0 404 43 1)),
  (.splitT 0 (.leaf .Y148_55 0 404 42 1) (.leaf .Y148_55 0 404 42 1)),
  (.splitT 0 (.leaf .Y148_55 0 404 42 1) (.leaf .Y148_55 0 404 42 1)),
  (.splitT 0 (.leaf .Y148_55 0 404 41 1) (.leaf .Y148_55 0 404 41 1)),
  (.splitT 0 (.leaf .Y148_55 0 404 41 1) (.leaf .Y148_55 0 404 41 1))]
private theorem readyslice350_109:Ready 350 357 109 161:=by
  apply ready_batch slice350_109 rfl
  decide +kernel

theorem ready350:Ready 350 357 0 161:=
  (ready_append readyslice350_0 (ready_append readyslice350_24 (ready_append readyslice350_27 (ready_append readyslice350_30 (ready_append readyslice350_33 (ready_append readyslice350_36 (ready_append readyslice350_39 (ready_append readyslice350_42 (ready_append readyslice350_44 (ready_append readyslice350_46 (ready_append readyslice350_49 (ready_append readyslice350_52 (ready_append readyslice350_55 (ready_append readyslice350_57 (ready_append readyslice350_58 (ready_append readyslice350_60 (ready_append readyslice350_62 (ready_append readyslice350_65 (ready_append readyslice350_67 readyslice350_109)))))))))))))))))))

end Koala6979.Pass86
