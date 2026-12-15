import ProximityPrize.SubmissionLower.Arithmetic86

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace Koala6979.Pass86
private def slice341_0:List Tree:=[
  (.leaf .Y143_54 0 425 17 1),
  (.leaf .Y143_54 0 426 17 1),
  (.leaf .Y143_54 0 427 17 1),
  (.splitT 0 (.leaf .Y143_54 0 428 18 1) (.leaf .Y143_54 0 428 18 1)),
  (.splitT 0 (.leaf .Y143_54 0 430 18 1) (.leaf .Y143_54 0 430 18 1)),
  (.splitT 0 (.leaf .Y143_54 0 431 18 1) (.leaf .Y143_54 0 431 18 1)),
  (.splitT 0 (.leaf .Y143_54 0 432 19 1) (.leaf .Y143_54 0 432 19 1)),
  (.splitT 0 (.leaf .Y143_54 0 434 19 1) (.leaf .Y143_54 0 434 19 1)),
  (.splitT 0 (.leaf .Y143_54 0 435 20 1) (.leaf .Y143_54 0 435 20 1)),
  (.splitT 0 (.leaf .Y143_54 0 437 19 1) (.leaf .Y143_54 0 437 19 1)),
  (.splitT 0 (.leaf .Y143_54 0 438 20 1) (.leaf .Y143_54 0 438 20 1)),
  (.splitT 0 (.leaf .Y143_54 0 440 20 1) (.leaf .Y143_54 0 440 20 1)),
  (.splitT 0 (.leaf .Y141_53 0 441 21 1) (.leaf .Y143_54 0 414 48 1)),
  (.splitT 0 (.leaf .Y141_53 0 443 22 1) (.leaf .Y143_54 0 416 49 1)),
  (.splitT 0 (.leaf .Y143_55 0 417 50 1) (.leaf .Y143_54 0 417 50 1)),
  (.splitT 0 (.leaf .Y143_55 0 419 50 1) (.leaf .Y143_54 0 419 50 1)),
  (.splitT 0 (.leaf .Y151_54 0 421 51 1) (.leaf .Y143_54 0 421 51 1)),
  (.splitT 0 (.leaf .Y151_54 0 423 51 1) (.leaf .Y143_54 0 423 51 1)),
  (.splitT 0 (.leaf .Y151_54 0 423 54 1) (.leaf .Y143_55 0 425 52 1)),
  (.splitT 0 (.leaf .Y151_54 0 423 57 1) (.leaf .Y143_55 0 427 53 1)),
  (.splitT 0 (.leaf .Y151_54 0 423 59 1) (.leaf .Y143_55 0 429 53 1)),
  (.splitT 0 (.leaf .Y151_54 0 424 61 1) (.leaf .Y143_55 0 431 54 1)),
  (.splitT 0 (.leaf .Y146_55 0 433 55 1) (.leaf .Y151_54 0 422 66 1)),
  (.splitT 0 (.leaf .Y146_55 0 433 30 2) (.leaf .Y151_54 0 426 66 1)),
  (.splitT 0 (.leaf .Y151_54 0 423 12 6) (.leaf .Y146_55 0 432 63 1)),
  (.splitT 0 (.leaf .Y151_54 0 423 2 38) (.leaf .Y146_55 0 434 32 2)),
  (.splitT 0 (.splitB 208 (.leaf .Y145_59 89 423 42 1) (.leaf .Y151_54 0 423 4 19)) (.leaf .Y151_54 0 422 27 3)),
  (.splitT 0 (.splitB 206 (.leaf .Y145_59 89 423 42 1) (.leaf .Y151_54 0 424 1 77)) (.leaf .Y151_54 0 422 12 7)),
  (.splitT 0 (.splitB 205 (.leaf .Y145_59 89 423 42 1) (.leaf .Y151_54 0 423 3 27)) (.leaf .Y151_54 0 422 4 22)),
  (.splitT 0 (.splitB 203 (.leaf .Y145_59 89 422 43 1) (.leaf .Y151_54 0 423 1 80)) (.splitB 192 (.leaf .Y145_59 89 422 43 1) (.leaf .Y151_54 0 422 3 29))),
  (.splitT 0 (.splitB 202 (.leaf .Y145_59 89 422 43 1) (.leaf .Y151_54 0 423 2 41)) (.splitB 190 (.leaf .Y145_59 89 422 43 1) (.leaf .Y151_54 0 422 2 44))),
  (.splitT 0 (.splitB 200 (.leaf .Y145_59 89 422 43 1) (.leaf .Y151_54 0 423 1 83)) (.splitB 188 (.leaf .Y145_59 89 422 43 1) (.leaf .Y151_54 0 422 2 44))),
  (.splitT 0 (.splitB 199 (.leaf .Y145_59 89 422 43 1) (.leaf .Y151_54 0 423 2 42)) (.splitB 186 (.leaf .Y145_59 89 422 43 1) (.leaf .Y151_54 0 422 1 87)))]
private theorem readyslice341_0:Ready 341 345 0 33:=by
  apply ready_batch slice341_0 rfl
  decide +kernel
private def slice341_33:List Tree:=[
  (.splitT 0 (.splitB 197 (.leaf .Y145_59 89 422 43 1) (.leaf .Y151_54 0 423 1 85)) (.splitB 184 (.leaf .Y145_59 89 422 43 1) (.leaf .Y151_54 0 422 1 87))),
  (.splitT 0 (.splitB 196 (.leaf .Y145_59 89 422 43 1) (.leaf .Y151_54 0 423 3 29)) (.splitB 182 (.leaf .Y145_59 89 422 43 1) (.leaf .Y151_54 0 422 1 87))),
  (.splitT 0 (.splitB 194 (.leaf .Y145_59 89 422 43 1) (.leaf .Y151_54 0 423 2 43)) (.splitB 180 (.leaf .Y145_59 89 422 43 1) (.leaf .Y146_55 0 426 1 72))),
  (.splitT 0 (.splitB 192 (.leaf .Y145_59 89 422 43 1) (.leaf .Y151_54 0 423 1 86)) (.splitB 178 (.leaf .Y145_59 89 422 43 1) (.leaf .Y146_55 0 426 2 36))),
  (.splitT 0 (.splitB 190 (.leaf .Y145_59 89 422 43 1) (.leaf .Y151_54 0 423 1 86)) (.splitB 175 (.leaf .Y145_59 89 422 43 1) (.leaf .Y146_55 0 425 2 37))),
  (.splitT 0 (.splitB 189 (.leaf .Y145_59 89 423 42 1) (.leaf .Y151_54 0 423 3 29)) (.splitB 172 (.leaf .Y145_59 89 423 42 1) (.leaf .Y146_55 0 427 2 36)))]
private theorem readyslice341_33:Ready 341 345 33 39:=by
  apply ready_batch slice341_33 rfl
  decide +kernel
private def slice341_39:List Tree:=[
  (.splitT 0 (.splitB 187 (.leaf .Y145_59 89 424 41 1) (.leaf .Y151_54 0 423 2 43)) (.splitB 168 (.leaf .Y147_58 89 423 49 1) (.leaf .Y146_55 0 425 1 73))),
  (.splitT 0 (.splitB 185 (.leaf .Y145_59 89 425 40 1) (.leaf .Y146_55 0 423 2 38)) (.splitB 165 (.leaf .Y147_58 89 423 49 1) (.leaf .Y146_55 0 425 1 73))),
  (.splitT 0 (.splitB 183 (.leaf .Y145_59 89 426 39 1) (.leaf .Y146_55 0 422 3 26)) (.splitB 163 (.leaf .Y147_58 89 423 49 1) (.leaf .Y146_55 0 426 2 36))),
  (.splitT 0 (.splitB 180 (.leaf .Y145_59 89 427 38 1) (.leaf .Y146_55 0 422 2 38)) (.splitB 160 (.leaf .Y143_58 89 424 24 2) (.leaf .Y146_55 0 425 1 73))),
  (.splitT 0 (.splitB 177 (.leaf .Y145_59 89 428 37 1) (.leaf .Y141_56 0 421 1 68)) (.splitB 157 (.leaf .Y143_58 89 427 23 2) (.leaf .Y146_55 0 423 1 75))),
  (.splitT 0 (.splitB 174 (.leaf .Y145_59 89 430 35 1) (.leaf .Y141_56 0 422 1 67)) (.splitB 154 (.leaf .Y138_59 89 425 20 2) (.leaf .Y141_56 0 423 1 66)))]
private theorem readyslice341_39:Ready 341 345 39 45:=by
  apply ready_batch slice341_39 rfl
  decide +kernel
private def slice341_45:List Tree:=[
  (.splitT 0 (.splitB 171 (.leaf .Y144_60 89 421 36 1) (.leaf .Y141_56 0 422 1 67)) (.splitB 151 (.splitT 8 (.leaf .Y141_59 89 425 40 1) (.splitB 130 (.leaf .Y147_58 89 428 44 1) (.leaf .Y147_57 89 421 30 2))) (.leaf .Y141_56 0 424 1 65))),
  (.splitT 0 (.splitB 168 (.leaf .Y144_60 89 421 36 1) (.leaf .Y141_56 0 421 1 68)) (.splitB 148 (.splitT 8 (.leaf .Y145_58 89 423 25 2) (.splitB 126 (.leaf .Y147_58 89 428 44 1) (.leaf .Y143_58 89 427 45 1))) (.leaf .Y141_56 0 423 2 33))),
  (.splitT 0 (.splitB 165 (.leaf .Y144_60 89 421 36 1) (.leaf .Y141_56 0 421 1 68)) (.splitB 144 (.splitT 8 (.leaf .Y138_59 89 425 20 2) (.splitB 122 (.leaf .Y147_58 89 429 43 1) (.leaf .Y143_58 89 428 44 1))) (.leaf .Y141_56 0 423 1 66))),
  (.splitT 0 (.splitB 162 (.leaf .Y144_60 89 421 36 1) (.leaf .Y141_56 0 421 1 68)) (.splitB 141 (.splitT 8 (.leaf .Y142_58 89 424 12 4) (.splitB 118 (.leaf .Y145_58 89 423 25 2) (.leaf .Y138_58 89 423 13 4))) (.leaf .Y141_56 0 423 1 66))),
  (.splitT 0 (.splitB 159 (.leaf .Y144_60 89 421 36 1) (.leaf .Y141_56 0 422 1 67)) (.splitB 137 (.splitT 8 (.leaf .Y136_59 89 425 9 5) (.splitB 113 (.leaf .Y147_58 89 429 43 1) (.leaf .Y134_59 89 423 18 3))) (.leaf .Y136_57 0 422 1 59))),
  (.splitT 0 (.splitB 156 (.leaf .Y144_60 89 421 36 1) (.leaf .Y141_56 0 421 2 34)) (.splitB 133 (.splitT 8 (.leaf .Y141_58 89 425 7 7) (.splitB 109 (.leaf .Y147_58 89 429 43 1) (.leaf .Y135_59 89 421 26 2))) (.leaf .Y136_57 0 423 1 58)))]
private theorem readyslice341_45:Ready 341 345 45 51:=by
  apply ready_batch slice341_45 rfl
  decide +kernel
private def slice341_51:List Tree:=[
  (.splitT 0 (.splitB 152 (.leaf .Y144_60 89 421 36 1) (.leaf .Y136_57 0 419 1 62)) (.splitB 104 (.splitT 9 (.leaf .Y145_59 89 423 42 1) (.leaf .Y139_59 89 431 34 1)) (.splitB 128 (.splitT 9 (.leaf .Y145_58 89 422 50 1) (.leaf .Y136_58 89 424 4 12)) (.leaf .Y136_57 0 422 1 59)))),
  (.splitT 0 (.splitB 148 (.leaf .Y144_60 89 421 36 1) (.leaf .Y136_57 0 420 1 61)) (.splitB 123 (.splitT 9 (.leaf .Y134_59 89 426 3 17) (.splitB 99 (.leaf .Y147_58 89 429 43 1) (.leaf .Y138_58 89 423 17 3))) (.leaf .Y136_57 0 421 1 60))),
  (.splitT 0 (.splitB 144 (.leaf .Y144_60 89 421 36 1) (.leaf .Y136_57 0 421 1 60)) (.splitB 118 (.splitT 9 (.leaf .Y134_59 89 425 6 9) (.splitB 94 (.leaf .Y145_59 89 423 42 1) (.leaf .Y134_59 89 424 27 2))) (.leaf .Y136_57 0 422 1 59))),
  (.splitT 0 (.splitB 139 (.leaf .Y144_60 89 421 36 1) (.leaf .Y136_57 0 419 1 62)) (.splitB 113 (.splitT 9 (.leaf .Y134_59 89 425 9 6) (.splitB 89 (.leaf .Y147_58 89 429 43 1) (.leaf .Y136_58 89 423 7 7))) (.leaf .Y136_57 0 422 1 59))),
  (.splitT 0 (.splitB 135 (.leaf .Y144_60 89 421 36 1) (.leaf .Y136_57 0 421 1 60)) (.splitB 108 (.splitT 9 (.leaf .Y135_59 89 425 16 3) (.splitB 84 (.leaf .Y145_59 89 421 44 1) (.leaf .Y139_58 89 424 24 2))) (.leaf .Y136_57 0 423 1 58)))]
private theorem readyslice341_51:Ready 341 345 51 56:=by
  apply ready_batch slice341_51 rfl
  decide +kernel
private def slice341_56:List Tree:=[
  (.splitT 0 (.splitB 130 (.leaf .Y144_60 89 421 36 1) (.leaf .Y136_57 0 420 1 61)) (.splitB 102 (.splitT 9 (.leaf .Y143_58 89 425 24 2) (.splitB 78 (.leaf .Y145_59 89 422 43 1) (.leaf .Y136_59 89 428 42 1))) (.leaf .Y136_57 0 422 1 59))),
  (.splitT 0 (.splitB 125 (.leaf .Y144_60 89 421 36 1) (.leaf .Y136_57 0 418 1 63)) (.splitB 97 (.splitT 10 (.leaf .Y143_58 89 424 24 2) (.splitB 73 (.leaf .Y145_59 89 422 43 1) (.leaf .Y139_58 89 423 25 2))) (.leaf .Y136_57 0 423 1 58))),
  (.splitT 0 (.splitB 121 (.leaf .Y144_60 89 421 36 1) (.leaf .Y136_57 0 419 2 31)) (.splitB 91 (.splitT 10 (.leaf .Y138_59 89 426 39 1) (.splitB 68 (.leaf .Y145_59 89 422 43 1) (.leaf .Y143_58 89 428 44 1))) (.leaf .Y136_57 0 422 1 59))),
  (.splitT 0 (.splitB 116 (.leaf .Y144_60 89 419 38 1) (.leaf .Y136_57 0 419 2 31)) (.splitB 84 (.leaf .Y134_59 89 429 24 2) (.leaf .Y130_58 0 422 1 69))),
  (.splitT 0 (.splitB 110 (.leaf .Y144_60 89 419 38 1) (.leaf .Y136_57 0 419 1 62)) (.splitB 74 (.leaf .Y138_59 89 425 40 1) (.leaf .Y125_59 0 423 1 88))),
  (.splitT 0 (.splitB 104 (.leaf .Y144_60 89 419 38 1) (.leaf .Y125_59 0 420 1 91)) (.splitB 63 (.leaf .Y145_59 89 421 44 1) (.leaf .Y120_60 0 424 1 108)))]
private theorem readyslice341_56:Ready 341 345 56 62:=by
  apply ready_batch slice341_56 rfl
  decide +kernel
private def slice341_62:List Tree:=[
  (.splitT 0 (.splitB 96 (.leaf .Y144_60 89 419 38 1) (.leaf .Y125_59 0 420 1 91)) (.splitB 49 (.leaf .Y145_59 89 421 44 1) (.leaf .Y120_60 0 425 1 107))),
  (.splitT 0 (.splitB 88 (.leaf .Y144_60 89 419 38 1) (.leaf .Y125_59 0 421 1 90)) (.splitB 35 (.leaf .Y138_59 89 423 42 1) (.leaf .Y120_60 0 426 1 106))),
  (.splitT 0 (.splitB 77 (.leaf .Y145_59 89 427 38 1) (.leaf .Y120_60 0 421 1 111)) (.leaf .Y120_60 0 426 2 53)),
  (.splitT 0 (.splitB 66 (.leaf .Y145_59 89 423 42 1) (.leaf .Y120_60 0 421 1 111)) (.leaf .Y120_60 0 425 10 11))]
private theorem readyslice341_62:Ready 341 345 62 66:=by
  apply ready_batch slice341_62 rfl
  decide +kernel
private def slice341_66:List Tree:=[
  (.splitT 0 (.splitB 55 (.leaf .Y145_59 89 421 44 1) (.leaf .Y120_60 0 422 1 110)) (.leaf .Y120_60 0 427 18 6)),
  (.splitT 0 (.splitB 44 (.leaf .Y145_59 89 419 46 1) (.leaf .Y120_60 0 424 1 108)) (.leaf .Y120_60 0 423 22 5)),
  (.splitT 0 (.splitB 32 (.leaf .Y145_59 89 418 47 1) (.leaf .Y120_60 0 424 1 108)) (.leaf .Y120_60 0 423 28 4)),
  (.splitT 0 (.leaf .Y120_60 0 423 3 37) (.leaf .Y120_60 0 425 36 3)),
  (.splitT 0 (.leaf .Y120_60 0 422 11 10) (.leaf .Y120_60 0 422 37 3)),
  (.splitT 0 (.leaf .Y120_60 0 424 18 6) (.leaf .Y120_60 0 430 51 2)),
  (.splitT 0 (.leaf .Y120_60 0 421 23 5) (.leaf .Y120_60 0 426 53 2)),
  (.splitT 0 (.leaf .Y120_60 0 421 28 4) (.leaf .Y136_57 0 422 30 2)),
  (.splitT 0 (.leaf .Y120_60 0 421 37 3) (.leaf .Y136_57 0 419 31 2)),
  (.splitT 0 (.leaf .Y120_60 0 419 38 3) (.leaf .Y136_57 0 419 31 2)),
  (.splitT 0 (.leaf .Y120_60 0 419 37 3) (.leaf .Y136_57 0 418 32 2)),
  (.splitT 0 (.leaf .Y120_60 0 421 53 2) (.leaf .Y136_57 0 429 52 1)),
  (.splitT 0 (.leaf .Y136_57 0 420 31 2) (.leaf .Y136_57 0 424 57 1)),
  (.splitT 0 (.leaf .Y136_57 0 417 32 2) (.leaf .Y136_57 0 421 60 1)),
  (.splitT 0 (.leaf .Y136_57 0 417 32 2) (.leaf .Y136_57 0 419 62 1)),
  (.splitT 0 (.leaf .Y136_57 0 417 32 2) (.leaf .Y136_57 0 417 64 1)),
  (.splitT 0 (.leaf .Y136_57 0 424 57 1) (.leaf .Y136_57 0 416 65 1)),
  (.splitT 0 (.leaf .Y136_57 0 421 60 1) (.leaf .Y136_57 0 415 66 1)),
  (.splitT 0 (.leaf .Y136_57 0 418 63 1) (.leaf .Y136_57 0 415 66 1)),
  (.splitT 0 (.leaf .Y136_57 0 416 65 1) (.leaf .Y136_57 0 415 66 1)),
  (.splitT 0 (.leaf .Y136_57 0 415 66 1) (.leaf .Y143_55 0 425 73 1)),
  (.splitT 0 (.leaf .Y136_57 0 414 67 1) (.leaf .Y143_55 0 422 76 1)),
  (.splitT 0 (.leaf .Y136_57 0 414 67 1) (.leaf .Y143_55 0 419 79 1)),
  (.splitT 0 (.leaf .Y143_55 0 426 72 1) (.leaf .Y143_55 0 417 81 1)),
  (.splitT 0 (.leaf .Y143_55 0 422 76 1) (.leaf .Y143_54 0 423 77 1)),
  (.splitT 0 (.leaf .Y143_54 0 428 70 1) (.leaf .Y143_54 0 419 79 1)),
  (.splitT 0 (.leaf .Y143_54 0 422 75 1) (.leaf .Y143_54 0 417 80 1)),
  (.splitT 0 (.leaf .Y143_54 0 419 76 1) (.leaf .Y143_54 0 414 81 1)),
  (.splitT 0 (.leaf .Y143_54 0 416 78 1) (.leaf .Y143_54 0 414 80 1)),
  (.splitT 0 (.leaf .Y143_54 0 414 78 1) (.leaf .Y143_54 0 413 79 1)),
  (.splitT 0 (.leaf .Y143_54 0 414 77 1) (.leaf .Y143_54 0 413 78 1)),
  (.splitT 0 (.leaf .Y143_54 0 413 76 1) (.leaf .Y143_54 0 413 76 1)),
  (.splitT 0 (.leaf .Y143_54 0 413 75 1) (.leaf .Y143_54 0 413 75 1)),
  (.splitT 0 (.leaf .Y143_54 0 413 73 1) (.leaf .Y143_54 0 412 74 1)),
  (.splitT 0 (.leaf .Y143_54 0 412 73 1) (.leaf .Y143_54 0 412 73 1)),
  (.splitT 0 (.leaf .Y143_54 0 412 71 1) (.leaf .Y143_54 0 411 72 1)),
  (.splitT 0 (.leaf .Y143_54 0 412 70 1) (.leaf .Y143_54 0 411 71 1)),
  (.splitT 0 (.leaf .Y143_54 0 411 70 1) (.leaf .Y143_54 0 411 70 1)),
  (.splitT 0 (.leaf .Y143_54 0 411 68 1) (.leaf .Y143_54 0 411 68 1)),
  (.splitT 0 (.leaf .Y143_54 0 411 67 1) (.leaf .Y143_54 0 410 68 1)),
  (.splitT 0 (.leaf .Y143_54 0 411 66 1) (.leaf .Y143_54 0 410 67 1)),
  (.splitT 0 (.leaf .Y143_54 0 410 66 1) (.leaf .Y143_54 0 410 66 1)),
  (.splitT 0 (.leaf .Y143_54 0 410 64 1) (.leaf .Y143_54 0 409 65 1)),
  (.splitT 0 (.leaf .Y143_54 0 410 63 1) (.leaf .Y143_54 0 409 64 1)),
  (.splitT 0 (.leaf .Y143_54 0 409 63 1) (.leaf .Y143_54 0 409 63 1)),
  (.splitT 0 (.leaf .Y143_54 0 409 62 1) (.leaf .Y143_54 0 409 62 1)),
  (.splitT 0 (.leaf .Y143_54 0 409 61 1) (.leaf .Y143_54 0 408 62 1)),
  (.splitT 0 (.leaf .Y143_54 0 409 60 1) (.leaf .Y143_54 0 408 61 1)),
  (.splitT 0 (.leaf .Y143_54 0 408 60 1) (.leaf .Y143_54 0 408 60 1)),
  (.splitT 0 (.leaf .Y143_54 0 408 59 1) (.leaf .Y143_54 0 407 60 1)),
  (.splitT 0 (.leaf .Y143_54 0 408 58 1) (.leaf .Y143_54 0 407 59 1)),
  (.splitT 0 (.leaf .Y143_54 0 407 57 1) (.leaf .Y143_54 0 407 57 1)),
  (.splitT 0 (.leaf .Y143_54 0 407 56 1) (.leaf .Y143_54 0 407 56 1)),
  (.splitT 0 (.leaf .Y143_54 0 407 55 1) (.leaf .Y143_54 0 406 56 1)),
  (.splitT 0 (.leaf .Y143_54 0 407 55 1) (.leaf .Y143_54 0 406 56 1)),
  (.splitT 0 (.leaf .Y143_54 0 407 54 1) (.leaf .Y143_54 0 406 55 1)),
  (.splitT 0 (.leaf .Y143_54 0 406 54 1) (.leaf .Y143_54 0 406 54 1)),
  (.splitT 0 (.leaf .Y143_54 0 406 53 1) (.leaf .Y143_54 0 405 54 1)),
  (.splitT 0 (.leaf .Y143_54 0 406 52 1) (.leaf .Y143_54 0 405 53 1)),
  (.splitT 0 (.leaf .Y143_54 0 405 52 1) (.leaf .Y143_54 0 405 52 1)),
  (.splitT 0 (.leaf .Y143_54 0 405 51 1) (.leaf .Y143_54 0 405 51 1)),
  (.splitT 0 (.leaf .Y143_54 0 405 50 1) (.leaf .Y143_54 0 404 51 1)),
  (.splitT 0 (.leaf .Y143_54 0 405 49 1) (.leaf .Y143_54 0 404 50 1)),
  (.splitT 0 (.leaf .Y143_54 0 405 48 1) (.leaf .Y143_54 0 404 49 1)),
  (.splitT 0 (.leaf .Y143_54 0 404 49 1) (.leaf .Y143_54 0 404 49 1)),
  (.splitT 0 (.leaf .Y143_54 0 404 48 1) (.leaf .Y143_54 0 403 49 1)),
  (.splitT 0 (.leaf .Y143_54 0 404 47 1) (.leaf .Y143_54 0 403 48 1))]
private theorem readyslice341_66:Ready 341 345 66 133:=by
  apply ready_batch slice341_66 rfl
  decide +kernel

theorem ready341:Ready 341 345 0 133:=
  (ready_append readyslice341_0 (ready_append readyslice341_33 (ready_append readyslice341_39 (ready_append readyslice341_45 (ready_append readyslice341_51 (ready_append readyslice341_56 (ready_append readyslice341_62 readyslice341_66)))))))

end Koala6979.Pass86
