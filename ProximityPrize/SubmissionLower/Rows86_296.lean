import ProximityPrize.SubmissionLower.Arithmetic86

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace Koala6979.Pass86
private def slice296_0:List Tree:=[
  (.leaf .Y123_54 0 393 18 1),
  (.leaf .Y123_54 0 395 17 1),
  (.leaf .Y123_54 0 396 17 1),
  (.splitT 0 (.leaf .Y123_54 0 397 18 1) (.leaf .Y123_54 0 397 18 1)),
  (.splitT 0 (.leaf .Y123_54 0 398 19 1) (.leaf .Y123_54 0 398 19 1)),
  (.splitT 0 (.leaf .Y123_54 0 400 18 1) (.leaf .Y123_54 0 400 18 1)),
  (.splitT 0 (.leaf .Y123_54 0 401 19 1) (.leaf .Y123_54 0 401 19 1)),
  (.splitT 0 (.leaf .Y123_54 0 402 20 1) (.leaf .Y123_54 0 402 20 1)),
  (.splitT 0 (.leaf .Y123_54 0 404 20 1) (.leaf .Y123_54 0 404 20 1)),
  (.splitT 0 (.leaf .Y123_54 0 405 20 1) (.leaf .Y123_54 0 405 20 1)),
  (.splitT 0 (.leaf .Y123_54 0 407 20 1) (.leaf .Y123_54 0 407 20 1)),
  (.splitT 0 (.leaf .Y123_54 0 408 21 1) (.leaf .Y123_54 0 408 21 1)),
  (.splitT 0 (.leaf .Y123_54 0 410 21 1) (.leaf .Y123_54 0 410 21 1)),
  (.splitT 0 (.leaf .Y123_54 0 411 23 1) (.leaf .Y123_54 0 411 23 1)),
  (.splitT 0 (.leaf .Y123_54 0 413 23 1) (.leaf .Y123_54 0 413 23 1)),
  (.splitT 0 (.leaf .Y123_54 0 415 23 1) (.leaf .Y123_54 0 415 23 1)),
  (.splitT 0 (.leaf .Y123_54 0 417 24 1) (.leaf .Y123_54 0 417 24 1)),
  (.splitT 0 (.leaf .Y123_54 0 419 24 1) (.leaf .Y123_54 0 419 24 1)),
  (.splitT 0 (.leaf .Y123_54 0 421 25 1) (.leaf .Y123_54 0 421 25 1)),
  (.splitT 0 (.leaf .Y123_54 0 423 26 1) (.leaf .Y123_54 0 423 26 1)),
  (.splitT 0 (.leaf .Y123_54 0 425 26 1) (.leaf .Y123_54 0 425 26 1)),
  (.splitT 0 (.leaf .Y123_54 0 427 27 1) (.leaf .Y123_54 0 427 27 1)),
  (.splitT 0 (.leaf .Y123_54 0 430 27 1) (.leaf .Y123_54 0 430 27 1)),
  (.splitT 0 (.leaf .Y123_54 0 432 29 1) (.leaf .Y123_54 0 432 29 1)),
  (.splitT 0 (.leaf .Y123_54 0 435 29 1) (.leaf .Y123_54 0 435 29 1)),
  (.splitT 0 (.leaf .Y139_51 0 409 59 1) (.leaf .Y139_51 0 408 60 1)),
  (.splitT 0 (.leaf .Y139_51 0 408 63 1) (.leaf .Y139_51 0 407 64 1)),
  (.splitT 0 (.leaf .Y139_51 0 408 67 1) (.leaf .Y139_51 0 407 68 1)),
  (.splitT 0 (.leaf .Y139_51 0 407 72 1) (.leaf .Y139_51 0 407 72 1)),
  (.splitT 0 (.leaf .Y139_51 0 410 74 1) (.leaf .Y139_51 0 406 78 1)),
  (.splitT 0 (.leaf .Y139_51 0 415 73 1) (.leaf .Y139_51 0 410 78 1)),
  (.splitT 0 (.leaf .Y139_51 0 406 44 2) (.leaf .Y139_51 0 416 77 1)),
  (.splitT 0 (.leaf .Y139_51 0 410 44 2) (.leaf .Y139_51 0 405 47 2)),
  (.splitT 0 (.leaf .Y139_51 0 406 33 3) (.leaf .Y139_51 0 405 50 2)),
  (.splitT 0 (.leaf .Y139_51 0 407 34 3) (.leaf .Y139_51 0 409 50 2)),
  (.splitT 0 (.leaf .Y139_51 0 405 28 4) (.leaf .Y139_51 0 405 37 3)),
  (.splitT 0 (.leaf .Y139_51 0 407 23 5) (.leaf .Y139_51 0 412 37 3)),
  (.splitT 0 (.leaf .Y139_51 0 406 18 7) (.leaf .Y139_51 0 404 32 4)),
  (.splitT 0 (.leaf .Y139_51 0 406 13 10) (.leaf .Y139_51 0 404 27 5)),
  (.splitT 0 (.leaf .Y139_51 0 405 8 17) (.leaf .Y139_51 0 404 23 6)),
  (.splitT 0 (.leaf .Y139_51 0 406 3 45) (.leaf .Y139_51 0 404 20 7)),
  (.splitT 0 (.splitB 130 (.leaf .Y145_59 120 396 69 1) (.leaf .Y139_51 0 405 2 68)) (.leaf .Y139_51 0 405 17 8)),
  (.splitT 0 (.splitB 126 (.leaf .Y145_59 120 396 69 1) (.leaf .Y139_51 0 405 1 136)) (.leaf .Y139_51 0 403 14 10)),
  (.splitT 0 (.splitB 123 (.leaf .Y145_59 120 396 69 1) (.leaf .Y128_53 0 404 2 56)) (.leaf .Y128_53 0 406 11 10)),
  (.splitT 0 (.splitB 119 (.leaf .Y145_59 120 396 69 1) (.leaf .Y128_53 0 406 2 55)) (.leaf .Y128_53 0 406 11 10)),
  (.splitT 0 (.splitB 114 (.leaf .Y145_59 120 396 69 1) (.leaf .Y128_53 0 406 1 110)) (.leaf .Y128_53 0 406 10 11))]
private theorem readyslice296_0:Ready 296 314 0 46:=by
  apply ready_batch slice296_0 rfl
  decide +kernel
private def slice296_46:List Tree:=[
  (.splitT 0 (.splitB 109 (.leaf .Y145_59 120 396 69 1) (.leaf .Y128_53 0 404 1 112)) (.leaf .Y128_53 0 406 10 11)),
  (.splitT 0 (.splitB 104 (.leaf .Y145_59 120 396 69 1) (.leaf .Y123_54 0 406 1 113)) (.leaf .Y128_53 0 406 10 11)),
  (.splitT 0 (.splitB 99 (.leaf .Y145_59 120 396 69 1) (.leaf .Y123_54 0 405 2 57)) (.leaf .Y123_54 0 409 11 10)),
  (.splitT 0 (.splitB 93 (.leaf .Y145_59 120 396 69 1) (.leaf .Y118_55 0 405 2 68)) (.leaf .Y123_54 0 403 13 9)),
  (.splitT 0 (.splitB 86 (.leaf .Y145_59 120 396 69 1) (.leaf .Y118_55 0 406 1 135)) (.leaf .Y123_54 0 403 15 8)),
  (.splitT 0 (.leaf .Y118_55 0 406 1 135) (.leaf .Y123_54 0 404 17 7)),
  (.splitT 0 (.leaf .Y118_55 0 406 3 45) (.leaf .Y123_54 0 405 19 6))]
private theorem readyslice296_46:Ready 296 314 46 53:=by
  apply ready_batch slice296_46 rfl
  decide +kernel
private def slice296_53:List Tree:=[
  (.splitT 0 (.leaf .Y118_55 0 404 6 23) (.leaf .Y123_54 0 409 22 5)),
  (.splitT 0 (.leaf .Y118_55 0 406 9 15) (.leaf .Y123_54 0 404 23 5)),
  (.splitT 0 (.leaf .Y118_55 0 409 12 11) (.leaf .Y123_54 0 411 27 4)),
  (.splitT 0 (.leaf .Y118_55 0 406 15 9) (.leaf .Y123_54 0 404 29 4)),
  (.splitT 0 (.leaf .Y118_55 0 408 19 7) (.leaf .Y123_54 0 403 29 4)),
  (.splitT 0 (.leaf .Y118_55 0 407 23 6) (.leaf .Y123_54 0 409 37 3)),
  (.splitT 0 (.leaf .Y118_55 0 411 26 5) (.leaf .Y123_54 0 405 38 3)),
  (.splitT 0 (.leaf .Y123_54 0 404 23 5) (.leaf .Y123_54 0 403 39 3)),
  (.splitT 0 (.leaf .Y123_54 0 407 28 4) (.leaf .Y123_54 0 403 39 3)),
  (.splitT 0 (.leaf .Y123_54 0 403 29 4) (.leaf .Y123_54 0 403 39 3)),
  (.splitT 0 (.leaf .Y123_54 0 408 37 3) (.leaf .Y123_54 0 410 55 2)),
  (.splitT 0 (.leaf .Y123_54 0 403 39 3) (.leaf .Y123_54 0 403 58 2)),
  (.splitT 0 (.leaf .Y123_54 0 409 55 2) (.leaf .Y123_54 0 402 59 2)),
  (.splitT 0 (.leaf .Y123_54 0 403 58 2) (.leaf .Y123_54 0 401 59 2)),
  (.splitT 0 (.leaf .Y123_54 0 401 59 2) (.leaf .Y123_54 0 401 59 2)),
  (.splitT 0 (.leaf .Y123_54 0 400 60 2) (.leaf .Y123_54 0 400 60 2)),
  (.splitT 0 (.leaf .Y123_54 0 400 58 2) (.leaf .Y123_54 0 412 104 1)),
  (.splitT 0 (.leaf .Y123_54 0 412 101 1) (.leaf .Y123_54 0 406 107 1)),
  (.splitT 0 (.leaf .Y123_54 0 407 104 1) (.leaf .Y123_54 0 403 108 1)),
  (.splitT 0 (.leaf .Y123_54 0 403 105 1) (.leaf .Y123_54 0 400 108 1)),
  (.splitT 0 (.leaf .Y123_54 0 399 106 1) (.leaf .Y123_54 0 397 108 1)),
  (.splitT 0 (.leaf .Y123_54 0 397 106 1) (.leaf .Y123_54 0 397 106 1)),
  (.splitT 0 (.leaf .Y123_54 0 396 104 1) (.leaf .Y123_54 0 396 104 1)),
  (.splitT 0 (.leaf .Y123_54 0 396 102 1) (.leaf .Y123_54 0 395 103 1)),
  (.splitT 0 (.leaf .Y123_54 0 395 100 1) (.leaf .Y123_54 0 395 100 1)),
  (.splitT 0 (.leaf .Y123_54 0 395 98 1) (.leaf .Y123_54 0 394 99 1)),
  (.splitT 0 (.leaf .Y123_54 0 394 97 1) (.leaf .Y123_54 0 394 97 1)),
  (.splitT 0 (.leaf .Y123_54 0 394 95 1) (.leaf .Y123_54 0 393 96 1)),
  (.splitT 0 (.leaf .Y123_54 0 393 93 1) (.leaf .Y123_54 0 393 93 1)),
  (.splitT 0 (.leaf .Y123_54 0 393 91 1) (.leaf .Y123_54 0 392 92 1)),
  (.splitT 0 (.leaf .Y123_54 0 392 90 1) (.leaf .Y123_54 0 392 90 1)),
  (.splitT 0 (.leaf .Y123_54 0 392 88 1) (.leaf .Y123_54 0 391 89 1)),
  (.splitT 0 (.leaf .Y123_54 0 391 87 1) (.leaf .Y123_54 0 391 87 1)),
  (.splitT 0 (.leaf .Y123_54 0 391 85 1) (.leaf .Y123_54 0 391 85 1)),
  (.splitT 0 (.leaf .Y123_54 0 391 84 1) (.leaf .Y123_54 0 390 85 1)),
  (.splitT 0 (.leaf .Y123_54 0 390 83 1) (.leaf .Y123_54 0 389 84 1)),
  (.splitT 0 (.leaf .Y123_54 0 390 81 1) (.leaf .Y123_54 0 389 82 1)),
  (.splitT 0 (.leaf .Y123_54 0 389 80 1) (.leaf .Y123_54 0 389 80 1)),
  (.splitT 0 (.leaf .Y123_54 0 389 78 1) (.leaf .Y123_54 0 388 79 1)),
  (.splitT 0 (.leaf .Y123_54 0 388 78 1) (.leaf .Y123_54 0 388 78 1)),
  (.splitT 0 (.leaf .Y123_54 0 388 76 1) (.leaf .Y123_54 0 387 77 1)),
  (.splitT 0 (.leaf .Y123_54 0 387 76 1) (.leaf .Y123_54 0 387 76 1)),
  (.splitT 0 (.leaf .Y123_54 0 387 74 1) (.leaf .Y123_54 0 387 74 1)),
  (.splitT 0 (.leaf .Y123_54 0 387 73 1) (.leaf .Y123_54 0 386 74 1)),
  (.splitT 0 (.leaf .Y123_54 0 386 72 1) (.leaf .Y123_54 0 386 72 1)),
  (.splitT 0 (.leaf .Y123_54 0 386 71 1) (.leaf .Y123_54 0 385 72 1)),
  (.splitT 0 (.leaf .Y123_54 0 385 70 1) (.leaf .Y123_54 0 385 70 1)),
  (.splitT 0 (.leaf .Y123_54 0 385 69 1) (.leaf .Y123_54 0 385 69 1)),
  (.splitT 0 (.leaf .Y123_54 0 385 67 1) (.leaf .Y123_54 0 384 68 1)),
  (.splitT 0 (.leaf .Y123_54 0 384 67 1) (.leaf .Y123_54 0 384 67 1))]
private theorem readyslice296_53:Ready 296 314 53 103:=by
  apply ready_batch slice296_53 rfl
  decide +kernel

theorem ready296:Ready 296 314 0 103:=
  (ready_append readyslice296_0 (ready_append readyslice296_46 readyslice296_53))

end Koala6979.Pass86
