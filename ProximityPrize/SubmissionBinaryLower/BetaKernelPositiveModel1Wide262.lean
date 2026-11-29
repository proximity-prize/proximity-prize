import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel1Wide259
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1
open BetaKernelPositiveModel1Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide262 (x : ℕ→ℚ) (one : x 0=1) (h : ((x 11) = (((-3 : ℚ) * (x 14)) + ((-3 : ℚ) * (x 15)) + ((-3 : ℚ) * (x 16)) + ((-3 : ℚ) * (x 17)) + ((-3 : ℚ) * (x 18)) + ((-3 : ℚ) * (x 19)) + ((-3 : ℚ) * (x 20)) + ((-3 : ℚ) * (x 21)) + ((-2 : ℚ) * (x 22)) + ((-2 : ℚ) * (x 23)) + ((-2 : ℚ) * (x 24)) + ((-2 : ℚ) * (x 25)) + ((-2 : ℚ) * (x 26)) + ((-1 : ℚ) * (x 27)) + ((-1 : ℚ) * (x 28)) + ((-1 : ℚ) * (x 29)) + ((-1 : ℚ) * (x 30)) + ((-1 : ℚ) * (x 31)) + (x 35) + (x 36) + (x 37) + ((2 : ℚ) * (x 38)) + ((3 : ℚ) * (x 39)) + ((4 : ℚ) * (x 40)) + ((5 : ℚ) * (x 41)) + ((6 : ℚ) * (x 42)) + (x 48) + (x 54) + (x 60) + (x 66) + (x 72) + (x 78) + (x 84) + (x 90) + (x 96) + ((-3 : ℚ) * (x 133)) + ((-2 : ℚ) * (x 134)) + ((-2 : ℚ) * (x 135)) + ((-2 : ℚ) * (x 136)) + ((-2 : ℚ) * (x 137)) + ((-2 : ℚ) * (x 138)) + ((-2 : ℚ) * (x 139)) + ((-1 : ℚ) * (x 140)) + ((-1 : ℚ) * (x 141)) + ((-1 : ℚ) * (x 142)) + ((-1 : ℚ) * (x 143)) + ((-1 : ℚ) * (x 144)) + (x 148) + (x 149) + (x 150) + ((2 : ℚ) * (x 151)) + ((3 : ℚ) * (x 152)) + ((3 : ℚ) * (x 153)) + ((4 : ℚ) * (x 154)) + ((5 : ℚ) * (x 155)) + ((5 : ℚ) * (x 156)) + ((6 : ℚ) * (x 157)) + (x 163) + (x 169) + (x 175) + (x 181) + (x 187) + (x 193) + (x 199) + (x 205) + (x 211) + (x 217) + (x 223) + (x 229) + (x 235) + (x 241) + (x 247) + (x 253) + (x 259) + (x 265) + (x 271) + (x 277) + (x 283) + ((-4 : ℚ) * (x 310)) + ((-3 : ℚ) * (x 311)) + ((-3 : ℚ) * (x 312)) + ((-3 : ℚ) * (x 313)) + ((-3 : ℚ) * (x 314)) + ((-3 : ℚ) * (x 315)) + ((-3 : ℚ) * (x 316)) + ((-3 : ℚ) * (x 317)) + ((-3 : ℚ) * (x 318)) + ((-2 : ℚ) * (x 319)) + ((-2 : ℚ) * (x 320)) + ((-2 : ℚ) * (x 321)) + ((-2 : ℚ) * (x 322)) + ((-2 : ℚ) * (x 323)) + ((-1 : ℚ) * (x 324)) + ((-1 : ℚ) * (x 325)) + ((-1 : ℚ) * (x 326)) + ((-1 : ℚ) * (x 327)) + (x 331) + ((2 : ℚ) * (x 332)) + ((2 : ℚ) * (x 333)) + ((3 : ℚ) * (x 334)) + ((4 : ℚ) * (x 335)) + ((4 : ℚ) * (x 336)) + ((5 : ℚ) * (x 337)) + ((6 : ℚ) * (x 338)) + ((6 : ℚ) * (x 339)) + (x 345) + (x 351) + (x 357) + (x 363) + (x 369) + (x 375) + (x 381) + (x 387) + (x 393) + (x 399) + (x 405) + (x 411) + (x 417) + (x 423) + (x 429) + (x 435) + (x 441) + (x 447) + (x 453) + (x 459) + (x 465) + ((-4 : ℚ) * (x 494)) + ((-3 : ℚ) * (x 495)) + ((-3 : ℚ) * (x 496)) + ((-3 : ℚ) * (x 497)) + ((-3 : ℚ) * (x 498)) + ((-3 : ℚ) * (x 499)) + ((-3 : ℚ) * (x 500)) + ((-2 : ℚ) * (x 501)) + ((-2 : ℚ) * (x 502)) + ((-2 : ℚ) * (x 503)) + ((-2 : ℚ) * (x 504)) + ((-2 : ℚ) * (x 505)) + ((-1 : ℚ) * (x 506)) + ((-1 : ℚ) * (x 507)) + ((-1 : ℚ) * (x 508)) + (x 512) + ((2 : ℚ) * (x 513)) + ((2 : ℚ) * (x 514)) + ((3 : ℚ) * (x 515)) + ((4 : ℚ) * (x 516)) + ((4 : ℚ) * (x 517)) + ((5 : ℚ) * (x 518)) + ((6 : ℚ) * (x 519)) + ((6 : ℚ) * (x 520)) + (x 526) + (x 532) + (x 538) + (x 544) + (x 550) + (x 556) + (x 562) + (x 568) + (x 574) + (x 580) + (x 586) + (x 592) + (x 598) + (x 604) + (x 610) + (x 616) + (x 622) + (x 628) + (x 634) + (x 640) + (x 646) + (x 8) + ((-1 : ℚ) * (x 97)) + ((-1 : ℚ) * (x 98)) + ((-1 : ℚ) * (x 99)) + ((-2 : ℚ) * (x 100)) + ((-2 : ℚ) * (x 101)) + ((-2 : ℚ) * (x 102)) + ((-3 : ℚ) * (x 103)) + ((-3 : ℚ) * (x 104)) + ((-3 : ℚ) * (x 105)) + ((-4 : ℚ) * (x 106)) + ((-4 : ℚ) * (x 107)) + ((-5 : ℚ) * (x 108)) + ((-5 : ℚ) * (x 109)) + ((-5 : ℚ) * (x 110)) + ((-6 : ℚ) * (x 111)) + ((-6 : ℚ) * (x 112)) + ((-7 : ℚ) * (x 113)) + ((-7 : ℚ) * (x 114)) + ((-7 : ℚ) * (x 115)) + ((-8 : ℚ) * (x 116)) + ((-8 : ℚ) * (x 117)) + ((-9 : ℚ) * (x 118)) + ((-9 : ℚ) * (x 119)) + ((-9 : ℚ) * (x 120)) + ((-10 : ℚ) * (x 121)) + ((-10 : ℚ) * (x 122)) + ((-10 : ℚ) * (x 123)) + ((-11 : ℚ) * (x 124)) + ((-11 : ℚ) * (x 125)) + ((-12 : ℚ) * (x 126)) + ((-12 : ℚ) * (x 127)) + ((-12 : ℚ) * (x 128)) + ((-1 : ℚ) * (x 131)) + ((-1 : ℚ) * (x 284)) + ((-2 : ℚ) * (x 285)) + ((-2 : ℚ) * (x 286)) + ((-3 : ℚ) * (x 287)) + ((-3 : ℚ) * (x 288)) + ((-3 : ℚ) * (x 289)) + ((-4 : ℚ) * (x 290)) + ((-5 : ℚ) * (x 291)) + ((-5 : ℚ) * (x 292)) + ((-6 : ℚ) * (x 293)) + ((-6 : ℚ) * (x 294)) + ((-6 : ℚ) * (x 295)) + ((-7 : ℚ) * (x 296)) + ((-8 : ℚ) * (x 297)) + ((-9 : ℚ) * (x 298)) + ((-9 : ℚ) * (x 299)) + ((-10 : ℚ) * (x 300)) + ((-10 : ℚ) * (x 301)) + ((-10 : ℚ) * (x 302)) + ((-11 : ℚ) * (x 303)) + ((-12 : ℚ) * (x 304)) + ((-12 : ℚ) * (x 305)) + ((-1 : ℚ) * (x 309)) + ((-1 : ℚ) * (x 466)) + ((-1 : ℚ) * (x 467)) + ((-2 : ℚ) * (x 468)) + ((-3 : ℚ) * (x 469)) + ((-3 : ℚ) * (x 470)) + ((-4 : ℚ) * (x 471)) + ((-4 : ℚ) * (x 472)) + ((-4 : ℚ) * (x 473)) + ((-5 : ℚ) * (x 474)) + ((-6 : ℚ) * (x 475)) + ((-6 : ℚ) * (x 476)) + ((-7 : ℚ) * (x 477)) + ((-7 : ℚ) * (x 478)) + ((-8 : ℚ) * (x 479)) + ((-8 : ℚ) * (x 480)) + ((-8 : ℚ) * (x 481)) + ((-9 : ℚ) * (x 482)) + ((-10 : ℚ) * (x 483)) + ((-10 : ℚ) * (x 484)) + ((-11 : ℚ) * (x 485)) + ((-11 : ℚ) * (x 486)) + ((-11 : ℚ) * (x 487)) + ((-12 : ℚ) * (x 488)) + ((-1 : ℚ) * (x 492)) + ((-1 : ℚ) * (x 647)) + ((-2 : ℚ) * (x 648)) + ((-3 : ℚ) * (x 649)) + ((-3 : ℚ) * (x 650)) + ((-4 : ℚ) * (x 651)) + ((-4 : ℚ) * (x 652)) + ((-4 : ℚ) * (x 653)) + ((-5 : ℚ) * (x 654)) + ((-6 : ℚ) * (x 655)) + ((-6 : ℚ) * (x 656)) + ((-7 : ℚ) * (x 657)) + ((-7 : ℚ) * (x 658)) + ((-7 : ℚ) * (x 659)) + ((-8 : ℚ) * (x 660)) + ((-9 : ℚ) * (x 661)) + ((-10 : ℚ) * (x 662)) + ((-10 : ℚ) * (x 663)) + ((-11 : ℚ) * (x 664)) + ((-11 : ℚ) * (x 665)) + ((-11 : ℚ) * (x 666)) + ((-12 : ℚ) * (x 667)) + ((-1 : ℚ) * (x 671))))) :
    positiveBeta1.Holds x 262 := by
  change r262.Holds x
  norm_num [r262,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide262 {v : Fin 4} (P : PackedInput v) (hm : v=1) (table : Fin 49→ℚ)
    (budget : P.scalar 11=((packedExteriorFold P (LevelOneRootColumn.order) ⟨0,0,0,0,1⟩+packedOriginalFold P (LevelOneRootColumn.order) ⟨0,0,0,0,1⟩ : ℤ):ℚ)+packedPoleR P+P.scalar 8) : positiveBeta1.Holds (packedPoint P hm table) 262 := by
  subst v
  apply semanticWide262 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta1.tableSlot table (packedBase P rfl))
  change ((packedPoint P rfl table 11) = (((-3 : ℚ) * (packedPoint P rfl table 14)) + ((-3 : ℚ) * (packedPoint P rfl table 15)) + ((-3 : ℚ) * (packedPoint P rfl table 16)) + ((-3 : ℚ) * (packedPoint P rfl table 17)) + ((-3 : ℚ) * (packedPoint P rfl table 18)) + ((-3 : ℚ) * (packedPoint P rfl table 19)) + ((-3 : ℚ) * (packedPoint P rfl table 20)) + ((-3 : ℚ) * (packedPoint P rfl table 21)) + ((-2 : ℚ) * (packedPoint P rfl table 22)) + ((-2 : ℚ) * (packedPoint P rfl table 23)) + ((-2 : ℚ) * (packedPoint P rfl table 24)) + ((-2 : ℚ) * (packedPoint P rfl table 25)) + ((-2 : ℚ) * (packedPoint P rfl table 26)) + ((-1 : ℚ) * (packedPoint P rfl table 27)) + ((-1 : ℚ) * (packedPoint P rfl table 28)) + ((-1 : ℚ) * (packedPoint P rfl table 29)) + ((-1 : ℚ) * (packedPoint P rfl table 30)) + ((-1 : ℚ) * (packedPoint P rfl table 31)) + (packedPoint P rfl table 35) + (packedPoint P rfl table 36) + (packedPoint P rfl table 37) + ((2 : ℚ) * (packedPoint P rfl table 38)) + ((3 : ℚ) * (packedPoint P rfl table 39)) + ((4 : ℚ) * (packedPoint P rfl table 40)) + ((5 : ℚ) * (packedPoint P rfl table 41)) + ((6 : ℚ) * (packedPoint P rfl table 42)) + (packedPoint P rfl table 48) + (packedPoint P rfl table 54) + (packedPoint P rfl table 60) + (packedPoint P rfl table 66) + (packedPoint P rfl table 72) + (packedPoint P rfl table 78) + (packedPoint P rfl table 84) + (packedPoint P rfl table 90) + (packedPoint P rfl table 96) + ((-3 : ℚ) * (packedPoint P rfl table 133)) + ((-2 : ℚ) * (packedPoint P rfl table 134)) + ((-2 : ℚ) * (packedPoint P rfl table 135)) + ((-2 : ℚ) * (packedPoint P rfl table 136)) + ((-2 : ℚ) * (packedPoint P rfl table 137)) + ((-2 : ℚ) * (packedPoint P rfl table 138)) + ((-2 : ℚ) * (packedPoint P rfl table 139)) + ((-1 : ℚ) * (packedPoint P rfl table 140)) + ((-1 : ℚ) * (packedPoint P rfl table 141)) + ((-1 : ℚ) * (packedPoint P rfl table 142)) + ((-1 : ℚ) * (packedPoint P rfl table 143)) + ((-1 : ℚ) * (packedPoint P rfl table 144)) + (packedPoint P rfl table 148) + (packedPoint P rfl table 149) + (packedPoint P rfl table 150) + ((2 : ℚ) * (packedPoint P rfl table 151)) + ((3 : ℚ) * (packedPoint P rfl table 152)) + ((3 : ℚ) * (packedPoint P rfl table 153)) + ((4 : ℚ) * (packedPoint P rfl table 154)) + ((5 : ℚ) * (packedPoint P rfl table 155)) + ((5 : ℚ) * (packedPoint P rfl table 156)) + ((6 : ℚ) * (packedPoint P rfl table 157)) + (packedPoint P rfl table 163) + (packedPoint P rfl table 169) + (packedPoint P rfl table 175) + (packedPoint P rfl table 181) + (packedPoint P rfl table 187) + (packedPoint P rfl table 193) + (packedPoint P rfl table 199) + (packedPoint P rfl table 205) + (packedPoint P rfl table 211) + (packedPoint P rfl table 217) + (packedPoint P rfl table 223) + (packedPoint P rfl table 229) + (packedPoint P rfl table 235) + (packedPoint P rfl table 241) + (packedPoint P rfl table 247) + (packedPoint P rfl table 253) + (packedPoint P rfl table 259) + (packedPoint P rfl table 265) + (packedPoint P rfl table 271) + (packedPoint P rfl table 277) + (packedPoint P rfl table 283) + ((-4 : ℚ) * (packedPoint P rfl table 310)) + ((-3 : ℚ) * (packedPoint P rfl table 311)) + ((-3 : ℚ) * (packedPoint P rfl table 312)) + ((-3 : ℚ) * (packedPoint P rfl table 313)) + ((-3 : ℚ) * (packedPoint P rfl table 314)) + ((-3 : ℚ) * (packedPoint P rfl table 315)) + ((-3 : ℚ) * (packedPoint P rfl table 316)) + ((-3 : ℚ) * (packedPoint P rfl table 317)) + ((-3 : ℚ) * (packedPoint P rfl table 318)) + ((-2 : ℚ) * (packedPoint P rfl table 319)) + ((-2 : ℚ) * (packedPoint P rfl table 320)) + ((-2 : ℚ) * (packedPoint P rfl table 321)) + ((-2 : ℚ) * (packedPoint P rfl table 322)) + ((-2 : ℚ) * (packedPoint P rfl table 323)) + ((-1 : ℚ) * (packedPoint P rfl table 324)) + ((-1 : ℚ) * (packedPoint P rfl table 325)) + ((-1 : ℚ) * (packedPoint P rfl table 326)) + ((-1 : ℚ) * (packedPoint P rfl table 327)) + (packedPoint P rfl table 331) + ((2 : ℚ) * (packedPoint P rfl table 332)) + ((2 : ℚ) * (packedPoint P rfl table 333)) + ((3 : ℚ) * (packedPoint P rfl table 334)) + ((4 : ℚ) * (packedPoint P rfl table 335)) + ((4 : ℚ) * (packedPoint P rfl table 336)) + ((5 : ℚ) * (packedPoint P rfl table 337)) + ((6 : ℚ) * (packedPoint P rfl table 338)) + ((6 : ℚ) * (packedPoint P rfl table 339)) + (packedPoint P rfl table 345) + (packedPoint P rfl table 351) + (packedPoint P rfl table 357) + (packedPoint P rfl table 363) + (packedPoint P rfl table 369) + (packedPoint P rfl table 375) + (packedPoint P rfl table 381) + (packedPoint P rfl table 387) + (packedPoint P rfl table 393) + (packedPoint P rfl table 399) + (packedPoint P rfl table 405) + (packedPoint P rfl table 411) + (packedPoint P rfl table 417) + (packedPoint P rfl table 423) + (packedPoint P rfl table 429) + (packedPoint P rfl table 435) + (packedPoint P rfl table 441) + (packedPoint P rfl table 447) + (packedPoint P rfl table 453) + (packedPoint P rfl table 459) + (packedPoint P rfl table 465) + ((-4 : ℚ) * (packedPoint P rfl table 494)) + ((-3 : ℚ) * (packedPoint P rfl table 495)) + ((-3 : ℚ) * (packedPoint P rfl table 496)) + ((-3 : ℚ) * (packedPoint P rfl table 497)) + ((-3 : ℚ) * (packedPoint P rfl table 498)) + ((-3 : ℚ) * (packedPoint P rfl table 499)) + ((-3 : ℚ) * (packedPoint P rfl table 500)) + ((-2 : ℚ) * (packedPoint P rfl table 501)) + ((-2 : ℚ) * (packedPoint P rfl table 502)) + ((-2 : ℚ) * (packedPoint P rfl table 503)) + ((-2 : ℚ) * (packedPoint P rfl table 504)) + ((-2 : ℚ) * (packedPoint P rfl table 505)) + ((-1 : ℚ) * (packedPoint P rfl table 506)) + ((-1 : ℚ) * (packedPoint P rfl table 507)) + ((-1 : ℚ) * (packedPoint P rfl table 508)) + (packedPoint P rfl table 512) + ((2 : ℚ) * (packedPoint P rfl table 513)) + ((2 : ℚ) * (packedPoint P rfl table 514)) + ((3 : ℚ) * (packedPoint P rfl table 515)) + ((4 : ℚ) * (packedPoint P rfl table 516)) + ((4 : ℚ) * (packedPoint P rfl table 517)) + ((5 : ℚ) * (packedPoint P rfl table 518)) + ((6 : ℚ) * (packedPoint P rfl table 519)) + ((6 : ℚ) * (packedPoint P rfl table 520)) + (packedPoint P rfl table 526) + (packedPoint P rfl table 532) + (packedPoint P rfl table 538) + (packedPoint P rfl table 544) + (packedPoint P rfl table 550) + (packedPoint P rfl table 556) + (packedPoint P rfl table 562) + (packedPoint P rfl table 568) + (packedPoint P rfl table 574) + (packedPoint P rfl table 580) + (packedPoint P rfl table 586) + (packedPoint P rfl table 592) + (packedPoint P rfl table 598) + (packedPoint P rfl table 604) + (packedPoint P rfl table 610) + (packedPoint P rfl table 616) + (packedPoint P rfl table 622) + (packedPoint P rfl table 628) + (packedPoint P rfl table 634) + (packedPoint P rfl table 640) + (packedPoint P rfl table 646) + (packedPoint P rfl table 8) + ((-1 : ℚ) * (packedPoint P rfl table 97)) + ((-1 : ℚ) * (packedPoint P rfl table 98)) + ((-1 : ℚ) * (packedPoint P rfl table 99)) + ((-2 : ℚ) * (packedPoint P rfl table 100)) + ((-2 : ℚ) * (packedPoint P rfl table 101)) + ((-2 : ℚ) * (packedPoint P rfl table 102)) + ((-3 : ℚ) * (packedPoint P rfl table 103)) + ((-3 : ℚ) * (packedPoint P rfl table 104)) + ((-3 : ℚ) * (packedPoint P rfl table 105)) + ((-4 : ℚ) * (packedPoint P rfl table 106)) + ((-4 : ℚ) * (packedPoint P rfl table 107)) + ((-5 : ℚ) * (packedPoint P rfl table 108)) + ((-5 : ℚ) * (packedPoint P rfl table 109)) + ((-5 : ℚ) * (packedPoint P rfl table 110)) + ((-6 : ℚ) * (packedPoint P rfl table 111)) + ((-6 : ℚ) * (packedPoint P rfl table 112)) + ((-7 : ℚ) * (packedPoint P rfl table 113)) + ((-7 : ℚ) * (packedPoint P rfl table 114)) + ((-7 : ℚ) * (packedPoint P rfl table 115)) + ((-8 : ℚ) * (packedPoint P rfl table 116)) + ((-8 : ℚ) * (packedPoint P rfl table 117)) + ((-9 : ℚ) * (packedPoint P rfl table 118)) + ((-9 : ℚ) * (packedPoint P rfl table 119)) + ((-9 : ℚ) * (packedPoint P rfl table 120)) + ((-10 : ℚ) * (packedPoint P rfl table 121)) + ((-10 : ℚ) * (packedPoint P rfl table 122)) + ((-10 : ℚ) * (packedPoint P rfl table 123)) + ((-11 : ℚ) * (packedPoint P rfl table 124)) + ((-11 : ℚ) * (packedPoint P rfl table 125)) + ((-12 : ℚ) * (packedPoint P rfl table 126)) + ((-12 : ℚ) * (packedPoint P rfl table 127)) + ((-12 : ℚ) * (packedPoint P rfl table 128)) + ((-1 : ℚ) * (packedPoint P rfl table 131)) + ((-1 : ℚ) * (packedPoint P rfl table 284)) + ((-2 : ℚ) * (packedPoint P rfl table 285)) + ((-2 : ℚ) * (packedPoint P rfl table 286)) + ((-3 : ℚ) * (packedPoint P rfl table 287)) + ((-3 : ℚ) * (packedPoint P rfl table 288)) + ((-3 : ℚ) * (packedPoint P rfl table 289)) + ((-4 : ℚ) * (packedPoint P rfl table 290)) + ((-5 : ℚ) * (packedPoint P rfl table 291)) + ((-5 : ℚ) * (packedPoint P rfl table 292)) + ((-6 : ℚ) * (packedPoint P rfl table 293)) + ((-6 : ℚ) * (packedPoint P rfl table 294)) + ((-6 : ℚ) * (packedPoint P rfl table 295)) + ((-7 : ℚ) * (packedPoint P rfl table 296)) + ((-8 : ℚ) * (packedPoint P rfl table 297)) + ((-9 : ℚ) * (packedPoint P rfl table 298)) + ((-9 : ℚ) * (packedPoint P rfl table 299)) + ((-10 : ℚ) * (packedPoint P rfl table 300)) + ((-10 : ℚ) * (packedPoint P rfl table 301)) + ((-10 : ℚ) * (packedPoint P rfl table 302)) + ((-11 : ℚ) * (packedPoint P rfl table 303)) + ((-12 : ℚ) * (packedPoint P rfl table 304)) + ((-12 : ℚ) * (packedPoint P rfl table 305)) + ((-1 : ℚ) * (packedPoint P rfl table 309)) + ((-1 : ℚ) * (packedPoint P rfl table 466)) + ((-1 : ℚ) * (packedPoint P rfl table 467)) + ((-2 : ℚ) * (packedPoint P rfl table 468)) + ((-3 : ℚ) * (packedPoint P rfl table 469)) + ((-3 : ℚ) * (packedPoint P rfl table 470)) + ((-4 : ℚ) * (packedPoint P rfl table 471)) + ((-4 : ℚ) * (packedPoint P rfl table 472)) + ((-4 : ℚ) * (packedPoint P rfl table 473)) + ((-5 : ℚ) * (packedPoint P rfl table 474)) + ((-6 : ℚ) * (packedPoint P rfl table 475)) + ((-6 : ℚ) * (packedPoint P rfl table 476)) + ((-7 : ℚ) * (packedPoint P rfl table 477)) + ((-7 : ℚ) * (packedPoint P rfl table 478)) + ((-8 : ℚ) * (packedPoint P rfl table 479)) + ((-8 : ℚ) * (packedPoint P rfl table 480)) + ((-8 : ℚ) * (packedPoint P rfl table 481)) + ((-9 : ℚ) * (packedPoint P rfl table 482)) + ((-10 : ℚ) * (packedPoint P rfl table 483)) + ((-10 : ℚ) * (packedPoint P rfl table 484)) + ((-11 : ℚ) * (packedPoint P rfl table 485)) + ((-11 : ℚ) * (packedPoint P rfl table 486)) + ((-11 : ℚ) * (packedPoint P rfl table 487)) + ((-12 : ℚ) * (packedPoint P rfl table 488)) + ((-1 : ℚ) * (packedPoint P rfl table 492)) + ((-1 : ℚ) * (packedPoint P rfl table 647)) + ((-2 : ℚ) * (packedPoint P rfl table 648)) + ((-3 : ℚ) * (packedPoint P rfl table 649)) + ((-3 : ℚ) * (packedPoint P rfl table 650)) + ((-4 : ℚ) * (packedPoint P rfl table 651)) + ((-4 : ℚ) * (packedPoint P rfl table 652)) + ((-4 : ℚ) * (packedPoint P rfl table 653)) + ((-5 : ℚ) * (packedPoint P rfl table 654)) + ((-6 : ℚ) * (packedPoint P rfl table 655)) + ((-6 : ℚ) * (packedPoint P rfl table 656)) + ((-7 : ℚ) * (packedPoint P rfl table 657)) + ((-7 : ℚ) * (packedPoint P rfl table 658)) + ((-7 : ℚ) * (packedPoint P rfl table 659)) + ((-8 : ℚ) * (packedPoint P rfl table 660)) + ((-9 : ℚ) * (packedPoint P rfl table 661)) + ((-10 : ℚ) * (packedPoint P rfl table 662)) + ((-10 : ℚ) * (packedPoint P rfl table 663)) + ((-11 : ℚ) * (packedPoint P rfl table 664)) + ((-11 : ℚ) * (packedPoint P rfl table 665)) + ((-11 : ℚ) * (packedPoint P rfl table 666)) + ((-12 : ℚ) * (packedPoint P rfl table 667)) + ((-1 : ℚ) * (packedPoint P rfl table 671))))
  have at494 : packedPoint P rfl table 494=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=494 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (494:ℕ)≠0),dite_eq_right none]
    rfl
  have at495 : packedPoint P rfl table 495=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=495 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (495:ℕ)≠0),dite_eq_right none]
    rfl
  have at504 : packedPoint P rfl table 504=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=504 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (504:ℕ)≠0),dite_eq_right none]
    rfl
  have at505 : packedPoint P rfl table 505=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=505 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (505:ℕ)≠0),dite_eq_right none]
    rfl
  have at506 : packedPoint P rfl table 506=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=506 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (506:ℕ)≠0),dite_eq_right none]
    rfl
  have at507 : packedPoint P rfl table 507=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=507 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (507:ℕ)≠0),dite_eq_right none]
    rfl
  have at508 : packedPoint P rfl table 508=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=508 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (508:ℕ)≠0),dite_eq_right none]
    rfl
  have at512 : packedPoint P rfl table 512=(P.nodeColumn .B ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=512 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (512:ℕ)≠0),dite_eq_right none]
    rfl
  have at513 : packedPoint P rfl table 513=(P.nodeColumn .B ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=513 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (513:ℕ)≠0),dite_eq_right none]
    rfl
  have at496 : packedPoint P rfl table 496=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=496 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (496:ℕ)≠0),dite_eq_right none]
    rfl
  have at514 : packedPoint P rfl table 514=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=514 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (514:ℕ)≠0),dite_eq_right none]
    rfl
  have at515 : packedPoint P rfl table 515=(P.nodeColumn .B ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=515 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (515:ℕ)≠0),dite_eq_right none]
    rfl
  have at516 : packedPoint P rfl table 516=(P.nodeColumn .B ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=516 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (516:ℕ)≠0),dite_eq_right none]
    rfl
  have at517 : packedPoint P rfl table 517=(P.nodeColumn .B ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=517 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (517:ℕ)≠0),dite_eq_right none]
    rfl
  have at518 : packedPoint P rfl table 518=(P.nodeColumn .B ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=518 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (518:ℕ)≠0),dite_eq_right none]
    rfl
  have at519 : packedPoint P rfl table 519=(P.nodeColumn .B ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=519 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (519:ℕ)≠0),dite_eq_right none]
    rfl
  have at520 : packedPoint P rfl table 520=(P.nodeColumn .B ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=520 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (520:ℕ)≠0),dite_eq_right none]
    rfl
  have at497 : packedPoint P rfl table 497=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=497 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (497:ℕ)≠0),dite_eq_right none]
    rfl
  have at498 : packedPoint P rfl table 498=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=498 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (498:ℕ)≠0),dite_eq_right none]
    rfl
  have at499 : packedPoint P rfl table 499=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=499 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (499:ℕ)≠0),dite_eq_right none]
    rfl
  have at500 : packedPoint P rfl table 500=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=500 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (500:ℕ)≠0),dite_eq_right none]
    rfl
  have at501 : packedPoint P rfl table 501=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=501 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (501:ℕ)≠0),dite_eq_right none]
    rfl
  have at502 : packedPoint P rfl table 502=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=502 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (502:ℕ)≠0),dite_eq_right none]
    rfl
  have at503 : packedPoint P rfl table 503=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=503 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (503:ℕ)≠0),dite_eq_right none]
    rfl
  have at133 : packedPoint P rfl table 133=(P.nodeColumn .H ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=133 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (133:ℕ)≠0),dite_eq_right none]
    rfl
  have at134 : packedPoint P rfl table 134=(P.nodeColumn .H ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=134 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (134:ℕ)≠0),dite_eq_right none]
    rfl
  have at143 : packedPoint P rfl table 143=(P.nodeColumn .H ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=143 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (143:ℕ)≠0),dite_eq_right none]
    rfl
  have at144 : packedPoint P rfl table 144=(P.nodeColumn .H ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=144 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (144:ℕ)≠0),dite_eq_right none]
    rfl
  have at148 : packedPoint P rfl table 148=(P.nodeColumn .H ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=148 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (148:ℕ)≠0),dite_eq_right none]
    rfl
  have at149 : packedPoint P rfl table 149=(P.nodeColumn .H ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=149 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (149:ℕ)≠0),dite_eq_right none]
    rfl
  have at150 : packedPoint P rfl table 150=(P.nodeColumn .H ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=150 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (150:ℕ)≠0),dite_eq_right none]
    rfl
  have at151 : packedPoint P rfl table 151=(P.nodeColumn .H ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=151 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (151:ℕ)≠0),dite_eq_right none]
    rfl
  have at152 : packedPoint P rfl table 152=(P.nodeColumn .H ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=152 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (152:ℕ)≠0),dite_eq_right none]
    rfl
  have at135 : packedPoint P rfl table 135=(P.nodeColumn .H ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=135 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (135:ℕ)≠0),dite_eq_right none]
    rfl
  have at153 : packedPoint P rfl table 153=(P.nodeColumn .H ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=153 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (153:ℕ)≠0),dite_eq_right none]
    rfl
  have at154 : packedPoint P rfl table 154=(P.nodeColumn .H ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=154 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (154:ℕ)≠0),dite_eq_right none]
    rfl
  have at155 : packedPoint P rfl table 155=(P.nodeColumn .H ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=155 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (155:ℕ)≠0),dite_eq_right none]
    rfl
  have at156 : packedPoint P rfl table 156=(P.nodeColumn .H ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=156 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (156:ℕ)≠0),dite_eq_right none]
    rfl
  have at157 : packedPoint P rfl table 157=(P.nodeColumn .H ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=157 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (157:ℕ)≠0),dite_eq_right none]
    rfl
  have at136 : packedPoint P rfl table 136=(P.nodeColumn .H ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=136 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (136:ℕ)≠0),dite_eq_right none]
    rfl
  have at137 : packedPoint P rfl table 137=(P.nodeColumn .H ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=137 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (137:ℕ)≠0),dite_eq_right none]
    rfl
  have at138 : packedPoint P rfl table 138=(P.nodeColumn .H ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=138 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (138:ℕ)≠0),dite_eq_right none]
    rfl
  have at139 : packedPoint P rfl table 139=(P.nodeColumn .H ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=139 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (139:ℕ)≠0),dite_eq_right none]
    rfl
  have at140 : packedPoint P rfl table 140=(P.nodeColumn .H ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=140 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (140:ℕ)≠0),dite_eq_right none]
    rfl
  have at141 : packedPoint P rfl table 141=(P.nodeColumn .H ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=141 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (141:ℕ)≠0),dite_eq_right none]
    rfl
  have at142 : packedPoint P rfl table 142=(P.nodeColumn .H ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=142 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (142:ℕ)≠0),dite_eq_right none]
    rfl
  have at310 : packedPoint P rfl table 310=(P.nodeColumn .T ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=310 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (310:ℕ)≠0),dite_eq_right none]
    rfl
  have at311 : packedPoint P rfl table 311=(P.nodeColumn .T ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=311 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (311:ℕ)≠0),dite_eq_right none]
    rfl
  have at320 : packedPoint P rfl table 320=(P.nodeColumn .T ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=320 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (320:ℕ)≠0),dite_eq_right none]
    rfl
  have at321 : packedPoint P rfl table 321=(P.nodeColumn .T ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=321 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (321:ℕ)≠0),dite_eq_right none]
    rfl
  have at322 : packedPoint P rfl table 322=(P.nodeColumn .T ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=322 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (322:ℕ)≠0),dite_eq_right none]
    rfl
  have at323 : packedPoint P rfl table 323=(P.nodeColumn .T ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=323 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (323:ℕ)≠0),dite_eq_right none]
    rfl
  have at324 : packedPoint P rfl table 324=(P.nodeColumn .T ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=324 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (324:ℕ)≠0),dite_eq_right none]
    rfl
  have at325 : packedPoint P rfl table 325=(P.nodeColumn .T ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=325 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (325:ℕ)≠0),dite_eq_right none]
    rfl
  have at326 : packedPoint P rfl table 326=(P.nodeColumn .T ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=326 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (326:ℕ)≠0),dite_eq_right none]
    rfl
  have at327 : packedPoint P rfl table 327=(P.nodeColumn .T ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=327 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (327:ℕ)≠0),dite_eq_right none]
    rfl
  have at312 : packedPoint P rfl table 312=(P.nodeColumn .T ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=312 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (312:ℕ)≠0),dite_eq_right none]
    rfl
  have at331 : packedPoint P rfl table 331=(P.nodeColumn .T ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=331 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (331:ℕ)≠0),dite_eq_right none]
    rfl
  have at332 : packedPoint P rfl table 332=(P.nodeColumn .T ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=332 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (332:ℕ)≠0),dite_eq_right none]
    rfl
  have at333 : packedPoint P rfl table 333=(P.nodeColumn .T ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=333 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (333:ℕ)≠0),dite_eq_right none]
    rfl
  have at334 : packedPoint P rfl table 334=(P.nodeColumn .T ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=334 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (334:ℕ)≠0),dite_eq_right none]
    rfl
  have at335 : packedPoint P rfl table 335=(P.nodeColumn .T ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=335 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (335:ℕ)≠0),dite_eq_right none]
    rfl
  have at336 : packedPoint P rfl table 336=(P.nodeColumn .T ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=336 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (336:ℕ)≠0),dite_eq_right none]
    rfl
  have at337 : packedPoint P rfl table 337=(P.nodeColumn .T ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=337 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (337:ℕ)≠0),dite_eq_right none]
    rfl
  have at338 : packedPoint P rfl table 338=(P.nodeColumn .T ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=338 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (338:ℕ)≠0),dite_eq_right none]
    rfl
  have at339 : packedPoint P rfl table 339=(P.nodeColumn .T ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=339 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (339:ℕ)≠0),dite_eq_right none]
    rfl
  have at313 : packedPoint P rfl table 313=(P.nodeColumn .T ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=313 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (313:ℕ)≠0),dite_eq_right none]
    rfl
  have at314 : packedPoint P rfl table 314=(P.nodeColumn .T ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=314 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (314:ℕ)≠0),dite_eq_right none]
    rfl
  have at315 : packedPoint P rfl table 315=(P.nodeColumn .T ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=315 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (315:ℕ)≠0),dite_eq_right none]
    rfl
  have at316 : packedPoint P rfl table 316=(P.nodeColumn .T ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=316 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (316:ℕ)≠0),dite_eq_right none]
    rfl
  have at317 : packedPoint P rfl table 317=(P.nodeColumn .T ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=317 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (317:ℕ)≠0),dite_eq_right none]
    rfl
  have at318 : packedPoint P rfl table 318=(P.nodeColumn .T ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=318 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (318:ℕ)≠0),dite_eq_right none]
    rfl
  have at319 : packedPoint P rfl table 319=(P.nodeColumn .T ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=319 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (319:ℕ)≠0),dite_eq_right none]
    rfl
  have at647 : packedPoint P rfl table 647=(P.nodePole (nodePaletteIndex 45) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=647 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (647:ℕ)≠0),dite_eq_right none]
    rfl
  have at648 : packedPoint P rfl table 648=(P.nodePole (nodePaletteIndex 46) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=648 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (648:ℕ)≠0),dite_eq_right none]
    rfl
  have at657 : packedPoint P rfl table 657=(P.nodePole (nodePaletteIndex 55) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=657 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (657:ℕ)≠0),dite_eq_right none]
    rfl
  have at658 : packedPoint P rfl table 658=(P.nodePole (nodePaletteIndex 56) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=658 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (658:ℕ)≠0),dite_eq_right none]
    rfl
  have at659 : packedPoint P rfl table 659=(P.nodePole (nodePaletteIndex 57) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=659 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (659:ℕ)≠0),dite_eq_right none]
    rfl
  have at660 : packedPoint P rfl table 660=(P.nodePole (nodePaletteIndex 58) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=660 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (660:ℕ)≠0),dite_eq_right none]
    rfl
  have at661 : packedPoint P rfl table 661=(P.nodePole (nodePaletteIndex 59) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=661 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (661:ℕ)≠0),dite_eq_right none]
    rfl
  have at662 : packedPoint P rfl table 662=(P.nodePole (nodePaletteIndex 60) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=662 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (662:ℕ)≠0),dite_eq_right none]
    rfl
  have at663 : packedPoint P rfl table 663=(P.nodePole (nodePaletteIndex 61) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=663 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (663:ℕ)≠0),dite_eq_right none]
    rfl
  have at664 : packedPoint P rfl table 664=(P.nodePole (nodePaletteIndex 62) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=664 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (664:ℕ)≠0),dite_eq_right none]
    rfl
  have at665 : packedPoint P rfl table 665=(P.nodePole (nodePaletteIndex 63) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=665 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (665:ℕ)≠0),dite_eq_right none]
    rfl
  have at666 : packedPoint P rfl table 666=(P.nodePole (nodePaletteIndex 64) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=666 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (666:ℕ)≠0),dite_eq_right none]
    rfl
  have at649 : packedPoint P rfl table 649=(P.nodePole (nodePaletteIndex 47) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=649 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (649:ℕ)≠0),dite_eq_right none]
    rfl
  have at667 : packedPoint P rfl table 667=(P.nodePole (nodePaletteIndex 65) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=667 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (667:ℕ)≠0),dite_eq_right none]
    rfl
  have at650 : packedPoint P rfl table 650=(P.nodePole (nodePaletteIndex 48) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=650 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (650:ℕ)≠0),dite_eq_right none]
    rfl
  have at651 : packedPoint P rfl table 651=(P.nodePole (nodePaletteIndex 49) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=651 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (651:ℕ)≠0),dite_eq_right none]
    rfl
  have at652 : packedPoint P rfl table 652=(P.nodePole (nodePaletteIndex 50) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=652 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (652:ℕ)≠0),dite_eq_right none]
    rfl
  have at653 : packedPoint P rfl table 653=(P.nodePole (nodePaletteIndex 51) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=653 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (653:ℕ)≠0),dite_eq_right none]
    rfl
  have at654 : packedPoint P rfl table 654=(P.nodePole (nodePaletteIndex 52) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=654 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (654:ℕ)≠0),dite_eq_right none]
    rfl
  have at655 : packedPoint P rfl table 655=(P.nodePole (nodePaletteIndex 53) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=655 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (655:ℕ)≠0),dite_eq_right none]
    rfl
  have at656 : packedPoint P rfl table 656=(P.nodePole (nodePaletteIndex 54) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=656 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (656:ℕ)≠0),dite_eq_right none]
    rfl
  have at284 : packedPoint P rfl table 284=(P.nodePole (nodePaletteIndex 0) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=284 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (284:ℕ)≠0),dite_eq_right none]
    rfl
  have at285 : packedPoint P rfl table 285=(P.nodePole (nodePaletteIndex 1) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=285 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (285:ℕ)≠0),dite_eq_right none]
    rfl
  have at294 : packedPoint P rfl table 294=(P.nodePole (nodePaletteIndex 10) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=294 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (294:ℕ)≠0),dite_eq_right none]
    rfl
  have at295 : packedPoint P rfl table 295=(P.nodePole (nodePaletteIndex 11) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=295 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (295:ℕ)≠0),dite_eq_right none]
    rfl
  have at296 : packedPoint P rfl table 296=(P.nodePole (nodePaletteIndex 12) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=296 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (296:ℕ)≠0),dite_eq_right none]
    rfl
  have at297 : packedPoint P rfl table 297=(P.nodePole (nodePaletteIndex 13) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=297 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (297:ℕ)≠0),dite_eq_right none]
    rfl
  have at298 : packedPoint P rfl table 298=(P.nodePole (nodePaletteIndex 14) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=298 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (298:ℕ)≠0),dite_eq_right none]
    rfl
  have at299 : packedPoint P rfl table 299=(P.nodePole (nodePaletteIndex 15) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=299 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (299:ℕ)≠0),dite_eq_right none]
    rfl
  have at300 : packedPoint P rfl table 300=(P.nodePole (nodePaletteIndex 16) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=300 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (300:ℕ)≠0),dite_eq_right none]
    rfl
  have at301 : packedPoint P rfl table 301=(P.nodePole (nodePaletteIndex 17) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=301 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (301:ℕ)≠0),dite_eq_right none]
    rfl
  have at302 : packedPoint P rfl table 302=(P.nodePole (nodePaletteIndex 18) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=302 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (302:ℕ)≠0),dite_eq_right none]
    rfl
  have at303 : packedPoint P rfl table 303=(P.nodePole (nodePaletteIndex 19) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=303 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (303:ℕ)≠0),dite_eq_right none]
    rfl
  have at286 : packedPoint P rfl table 286=(P.nodePole (nodePaletteIndex 2) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=286 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (286:ℕ)≠0),dite_eq_right none]
    rfl
  have at304 : packedPoint P rfl table 304=(P.nodePole (nodePaletteIndex 20) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=304 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (304:ℕ)≠0),dite_eq_right none]
    rfl
  have at305 : packedPoint P rfl table 305=(P.nodePole (nodePaletteIndex 21) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=305 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (305:ℕ)≠0),dite_eq_right none]
    rfl
  have at287 : packedPoint P rfl table 287=(P.nodePole (nodePaletteIndex 3) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=287 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (287:ℕ)≠0),dite_eq_right none]
    rfl
  have at288 : packedPoint P rfl table 288=(P.nodePole (nodePaletteIndex 4) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=288 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (288:ℕ)≠0),dite_eq_right none]
    rfl
  have at289 : packedPoint P rfl table 289=(P.nodePole (nodePaletteIndex 5) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=289 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (289:ℕ)≠0),dite_eq_right none]
    rfl
  have at290 : packedPoint P rfl table 290=(P.nodePole (nodePaletteIndex 6) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=290 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (290:ℕ)≠0),dite_eq_right none]
    rfl
  have at291 : packedPoint P rfl table 291=(P.nodePole (nodePaletteIndex 7) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=291 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (291:ℕ)≠0),dite_eq_right none]
    rfl
  have at292 : packedPoint P rfl table 292=(P.nodePole (nodePaletteIndex 8) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=292 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (292:ℕ)≠0),dite_eq_right none]
    rfl
  have at293 : packedPoint P rfl table 293=(P.nodePole (nodePaletteIndex 9) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=293 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (293:ℕ)≠0),dite_eq_right none]
    rfl
  have at466 : packedPoint P rfl table 466=(P.nodePole (nodePaletteIndex 22) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=466 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (466:ℕ)≠0),dite_eq_right none]
    rfl
  have at467 : packedPoint P rfl table 467=(P.nodePole (nodePaletteIndex 23) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=467 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (467:ℕ)≠0),dite_eq_right none]
    rfl
  have at476 : packedPoint P rfl table 476=(P.nodePole (nodePaletteIndex 32) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=476 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (476:ℕ)≠0),dite_eq_right none]
    rfl
  have at477 : packedPoint P rfl table 477=(P.nodePole (nodePaletteIndex 33) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=477 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (477:ℕ)≠0),dite_eq_right none]
    rfl
  have at478 : packedPoint P rfl table 478=(P.nodePole (nodePaletteIndex 34) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=478 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (478:ℕ)≠0),dite_eq_right none]
    rfl
  have at479 : packedPoint P rfl table 479=(P.nodePole (nodePaletteIndex 35) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=479 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (479:ℕ)≠0),dite_eq_right none]
    rfl
  have at480 : packedPoint P rfl table 480=(P.nodePole (nodePaletteIndex 36) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=480 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (480:ℕ)≠0),dite_eq_right none]
    rfl
  have at481 : packedPoint P rfl table 481=(P.nodePole (nodePaletteIndex 37) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=481 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (481:ℕ)≠0),dite_eq_right none]
    rfl
  have at482 : packedPoint P rfl table 482=(P.nodePole (nodePaletteIndex 38) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=482 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (482:ℕ)≠0),dite_eq_right none]
    rfl
  have at483 : packedPoint P rfl table 483=(P.nodePole (nodePaletteIndex 39) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=483 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (483:ℕ)≠0),dite_eq_right none]
    rfl
  have at484 : packedPoint P rfl table 484=(P.nodePole (nodePaletteIndex 40) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=484 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (484:ℕ)≠0),dite_eq_right none]
    rfl
  have at485 : packedPoint P rfl table 485=(P.nodePole (nodePaletteIndex 41) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=485 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (485:ℕ)≠0),dite_eq_right none]
    rfl
  have at468 : packedPoint P rfl table 468=(P.nodePole (nodePaletteIndex 24) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=468 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (468:ℕ)≠0),dite_eq_right none]
    rfl
  have at486 : packedPoint P rfl table 486=(P.nodePole (nodePaletteIndex 42) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=486 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (486:ℕ)≠0),dite_eq_right none]
    rfl
  have at487 : packedPoint P rfl table 487=(P.nodePole (nodePaletteIndex 43) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=487 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (487:ℕ)≠0),dite_eq_right none]
    rfl
  have at488 : packedPoint P rfl table 488=(P.nodePole (nodePaletteIndex 44) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=488 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (488:ℕ)≠0),dite_eq_right none]
    rfl
  have at469 : packedPoint P rfl table 469=(P.nodePole (nodePaletteIndex 25) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=469 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (469:ℕ)≠0),dite_eq_right none]
    rfl
  have at470 : packedPoint P rfl table 470=(P.nodePole (nodePaletteIndex 26) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=470 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (470:ℕ)≠0),dite_eq_right none]
    rfl
  have at471 : packedPoint P rfl table 471=(P.nodePole (nodePaletteIndex 27) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=471 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (471:ℕ)≠0),dite_eq_right none]
    rfl
  have at472 : packedPoint P rfl table 472=(P.nodePole (nodePaletteIndex 28) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=472 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (472:ℕ)≠0),dite_eq_right none]
    rfl
  have at473 : packedPoint P rfl table 473=(P.nodePole (nodePaletteIndex 29) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=473 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (473:ℕ)≠0),dite_eq_right none]
    rfl
  have at474 : packedPoint P rfl table 474=(P.nodePole (nodePaletteIndex 30) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=474 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (474:ℕ)≠0),dite_eq_right none]
    rfl
  have at475 : packedPoint P rfl table 475=(P.nodePole (nodePaletteIndex 31) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=475 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (475:ℕ)≠0),dite_eq_right none]
    rfl
  have at671 : packedPoint P rfl table 671=((P.originalBig 2).pole:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=671 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (671:ℕ)≠0),dite_eq_right none]
    rfl
  have at309 : packedPoint P rfl table 309=((P.originalBig 0).pole:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=309 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (309:ℕ)≠0),dite_eq_right none]
    rfl
  have at492 : packedPoint P rfl table 492=((P.originalBig 1).pole:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=492 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (492:ℕ)≠0),dite_eq_right none]
    rfl
  have at131 : packedPoint P rfl table 131=(P.exteriorBig.pole:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=131 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (131:ℕ)≠0),dite_eq_right none]
    rfl
  have at8 : packedPoint P rfl table 8=P.scalar 8 := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=8 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (8:ℕ)≠0),dite_eq_right none]
    rfl
  have at14 : packedPoint P rfl table 14=(P.extColumn ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=14 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (14:ℕ)≠0),dite_eq_right none]
    rfl
  have at15 : packedPoint P rfl table 15=(P.extColumn ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=15 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (15:ℕ)≠0),dite_eq_right none]
    rfl
  have at24 : packedPoint P rfl table 24=(P.extColumn ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=24 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (24:ℕ)≠0),dite_eq_right none]
    rfl
  have at25 : packedPoint P rfl table 25=(P.extColumn ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=25 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (25:ℕ)≠0),dite_eq_right none]
    rfl
  have at26 : packedPoint P rfl table 26=(P.extColumn ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=26 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (26:ℕ)≠0),dite_eq_right none]
    rfl
  have at27 : packedPoint P rfl table 27=(P.extColumn ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=27 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (27:ℕ)≠0),dite_eq_right none]
    rfl
  have at28 : packedPoint P rfl table 28=(P.extColumn ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=28 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (28:ℕ)≠0),dite_eq_right none]
    rfl
  have at29 : packedPoint P rfl table 29=(P.extColumn ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=29 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (29:ℕ)≠0),dite_eq_right none]
    rfl
  have at30 : packedPoint P rfl table 30=(P.extColumn ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=30 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (30:ℕ)≠0),dite_eq_right none]
    rfl
  have at31 : packedPoint P rfl table 31=(P.extColumn ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=31 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (31:ℕ)≠0),dite_eq_right none]
    rfl
  have at16 : packedPoint P rfl table 16=(P.extColumn ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=16 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (16:ℕ)≠0),dite_eq_right none]
    rfl
  have at35 : packedPoint P rfl table 35=(P.extColumn ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=35 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (35:ℕ)≠0),dite_eq_right none]
    rfl
  have at36 : packedPoint P rfl table 36=(P.extColumn ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=36 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (36:ℕ)≠0),dite_eq_right none]
    rfl
  have at37 : packedPoint P rfl table 37=(P.extColumn ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=37 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (37:ℕ)≠0),dite_eq_right none]
    rfl
  have at38 : packedPoint P rfl table 38=(P.extColumn ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=38 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (38:ℕ)≠0),dite_eq_right none]
    rfl
  have at39 : packedPoint P rfl table 39=(P.extColumn ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=39 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (39:ℕ)≠0),dite_eq_right none]
    rfl
  have at40 : packedPoint P rfl table 40=(P.extColumn ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=40 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (40:ℕ)≠0),dite_eq_right none]
    rfl
  have at41 : packedPoint P rfl table 41=(P.extColumn ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=41 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (41:ℕ)≠0),dite_eq_right none]
    rfl
  have at42 : packedPoint P rfl table 42=(P.extColumn ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=42 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (42:ℕ)≠0),dite_eq_right none]
    rfl
  have at17 : packedPoint P rfl table 17=(P.extColumn ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=17 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (17:ℕ)≠0),dite_eq_right none]
    rfl
  have at18 : packedPoint P rfl table 18=(P.extColumn ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=18 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (18:ℕ)≠0),dite_eq_right none]
    rfl
  have at19 : packedPoint P rfl table 19=(P.extColumn ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=19 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (19:ℕ)≠0),dite_eq_right none]
    rfl
  have at20 : packedPoint P rfl table 20=(P.extColumn ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=20 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (20:ℕ)≠0),dite_eq_right none]
    rfl
  have at21 : packedPoint P rfl table 21=(P.extColumn ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=21 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (21:ℕ)≠0),dite_eq_right none]
    rfl
  have at22 : packedPoint P rfl table 22=(P.extColumn ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=22 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (22:ℕ)≠0),dite_eq_right none]
    rfl
  have at23 : packedPoint P rfl table 23=(P.extColumn ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=23 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (23:ℕ)≠0),dite_eq_right none]
    rfl
  have at97 : packedPoint P rfl table 97=(P.extPole 0 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=97 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (97:ℕ)≠0),dite_eq_right none]
    rfl
  have at98 : packedPoint P rfl table 98=(P.extPole 1 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=98 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (98:ℕ)≠0),dite_eq_right none]
    rfl
  have at107 : packedPoint P rfl table 107=(P.extPole 10 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=107 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (107:ℕ)≠0),dite_eq_right none]
    rfl
  have at108 : packedPoint P rfl table 108=(P.extPole 11 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=108 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (108:ℕ)≠0),dite_eq_right none]
    rfl
  have at109 : packedPoint P rfl table 109=(P.extPole 12 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=109 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (109:ℕ)≠0),dite_eq_right none]
    rfl
  have at110 : packedPoint P rfl table 110=(P.extPole 13 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=110 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (110:ℕ)≠0),dite_eq_right none]
    rfl
  have at111 : packedPoint P rfl table 111=(P.extPole 14 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=111 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (111:ℕ)≠0),dite_eq_right none]
    rfl
  have at112 : packedPoint P rfl table 112=(P.extPole 15 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=112 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (112:ℕ)≠0),dite_eq_right none]
    rfl
  have at113 : packedPoint P rfl table 113=(P.extPole 16 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=113 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (113:ℕ)≠0),dite_eq_right none]
    rfl
  have at114 : packedPoint P rfl table 114=(P.extPole 17 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=114 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (114:ℕ)≠0),dite_eq_right none]
    rfl
  have at115 : packedPoint P rfl table 115=(P.extPole 18 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=115 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (115:ℕ)≠0),dite_eq_right none]
    rfl
  have at116 : packedPoint P rfl table 116=(P.extPole 19 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=116 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (116:ℕ)≠0),dite_eq_right none]
    rfl
  have at99 : packedPoint P rfl table 99=(P.extPole 2 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=99 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (99:ℕ)≠0),dite_eq_right none]
    rfl
  have at117 : packedPoint P rfl table 117=(P.extPole 20 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=117 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (117:ℕ)≠0),dite_eq_right none]
    rfl
  have at118 : packedPoint P rfl table 118=(P.extPole 21 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=118 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (118:ℕ)≠0),dite_eq_right none]
    rfl
  have at119 : packedPoint P rfl table 119=(P.extPole 22 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=119 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (119:ℕ)≠0),dite_eq_right none]
    rfl
  have at120 : packedPoint P rfl table 120=(P.extPole 23 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=120 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (120:ℕ)≠0),dite_eq_right none]
    rfl
  have at121 : packedPoint P rfl table 121=(P.extPole 24 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=121 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (121:ℕ)≠0),dite_eq_right none]
    rfl
  have at122 : packedPoint P rfl table 122=(P.extPole 25 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=122 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (122:ℕ)≠0),dite_eq_right none]
    rfl
  have at123 : packedPoint P rfl table 123=(P.extPole 26 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=123 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (123:ℕ)≠0),dite_eq_right none]
    rfl
  have at124 : packedPoint P rfl table 124=(P.extPole 27 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=124 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (124:ℕ)≠0),dite_eq_right none]
    rfl
  have at125 : packedPoint P rfl table 125=(P.extPole 28 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=125 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (125:ℕ)≠0),dite_eq_right none]
    rfl
  have at126 : packedPoint P rfl table 126=(P.extPole 29 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=126 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (126:ℕ)≠0),dite_eq_right none]
    rfl
  have at100 : packedPoint P rfl table 100=(P.extPole 3 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=100 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (100:ℕ)≠0),dite_eq_right none]
    rfl
  have at127 : packedPoint P rfl table 127=(P.extPole 30 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=127 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (127:ℕ)≠0),dite_eq_right none]
    rfl
  have at128 : packedPoint P rfl table 128=(P.extPole 31 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=128 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (128:ℕ)≠0),dite_eq_right none]
    rfl
  have at101 : packedPoint P rfl table 101=(P.extPole 4 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=101 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (101:ℕ)≠0),dite_eq_right none]
    rfl
  have at102 : packedPoint P rfl table 102=(P.extPole 5 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=102 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (102:ℕ)≠0),dite_eq_right none]
    rfl
  have at103 : packedPoint P rfl table 103=(P.extPole 6 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=103 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (103:ℕ)≠0),dite_eq_right none]
    rfl
  have at104 : packedPoint P rfl table 104=(P.extPole 7 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=104 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (104:ℕ)≠0),dite_eq_right none]
    rfl
  have at105 : packedPoint P rfl table 105=(P.extPole 8 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=105 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (105:ℕ)≠0),dite_eq_right none]
    rfl
  have at106 : packedPoint P rfl table 106=(P.extPole 9 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=106 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (106:ℕ)≠0),dite_eq_right none]
    rfl
  have at556 : packedPoint P rfl table 556=((P.originalBucket .largeOrder 2 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=556 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (556:ℕ)≠0),dite_eq_right none]
    rfl
  have at550 : packedPoint P rfl table 550=((P.originalBucket .highPole 2 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=550 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (550:ℕ)≠0),dite_eq_right none]
    rfl
  have at544 : packedPoint P rfl table 544=((P.originalBucket .remainder 2 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=544 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (544:ℕ)≠0),dite_eq_right none]
    rfl
  have at574 : packedPoint P rfl table 574=((P.originalBucket .largeOrder 2 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=574 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (574:ℕ)≠0),dite_eq_right none]
    rfl
  have at568 : packedPoint P rfl table 568=((P.originalBucket .highPole 2 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=568 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (568:ℕ)≠0),dite_eq_right none]
    rfl
  have at562 : packedPoint P rfl table 562=((P.originalBucket .remainder 2 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=562 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (562:ℕ)≠0),dite_eq_right none]
    rfl
  have at592 : packedPoint P rfl table 592=((P.originalBucket .largeOrder 2 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=592 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (592:ℕ)≠0),dite_eq_right none]
    rfl
  have at586 : packedPoint P rfl table 586=((P.originalBucket .highPole 2 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=586 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (586:ℕ)≠0),dite_eq_right none]
    rfl
  have at580 : packedPoint P rfl table 580=((P.originalBucket .remainder 2 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=580 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (580:ℕ)≠0),dite_eq_right none]
    rfl
  have at610 : packedPoint P rfl table 610=((P.originalBucket .largeOrder 2 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=610 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (610:ℕ)≠0),dite_eq_right none]
    rfl
  have at604 : packedPoint P rfl table 604=((P.originalBucket .highPole 2 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=604 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (604:ℕ)≠0),dite_eq_right none]
    rfl
  have at598 : packedPoint P rfl table 598=((P.originalBucket .remainder 2 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=598 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (598:ℕ)≠0),dite_eq_right none]
    rfl
  have at628 : packedPoint P rfl table 628=((P.originalBucket .largeOrder 2 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=628 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (628:ℕ)≠0),dite_eq_right none]
    rfl
  have at622 : packedPoint P rfl table 622=((P.originalBucket .highPole 2 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=622 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (622:ℕ)≠0),dite_eq_right none]
    rfl
  have at616 : packedPoint P rfl table 616=((P.originalBucket .remainder 2 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=616 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (616:ℕ)≠0),dite_eq_right none]
    rfl
  have at646 : packedPoint P rfl table 646=((P.originalBucket .largeOrder 2 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=646 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (646:ℕ)≠0),dite_eq_right none]
    rfl
  have at640 : packedPoint P rfl table 640=((P.originalBucket .highPole 2 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=640 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (640:ℕ)≠0),dite_eq_right none]
    rfl
  have at634 : packedPoint P rfl table 634=((P.originalBucket .remainder 2 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=634 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (634:ℕ)≠0),dite_eq_right none]
    rfl
  have at538 : packedPoint P rfl table 538=((P.originalBucket .largeOrder 2 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=538 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (538:ℕ)≠0),dite_eq_right none]
    rfl
  have at532 : packedPoint P rfl table 532=((P.originalBucket .highPole 2 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=532 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (532:ℕ)≠0),dite_eq_right none]
    rfl
  have at526 : packedPoint P rfl table 526=((P.originalBucket .remainder 2 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=526 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (526:ℕ)≠0),dite_eq_right none]
    rfl
  have at193 : packedPoint P rfl table 193=((P.originalBucket .largeOrder 0 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=193 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (193:ℕ)≠0),dite_eq_right none]
    rfl
  have at187 : packedPoint P rfl table 187=((P.originalBucket .highPole 0 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=187 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (187:ℕ)≠0),dite_eq_right none]
    rfl
  have at181 : packedPoint P rfl table 181=((P.originalBucket .remainder 0 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=181 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (181:ℕ)≠0),dite_eq_right none]
    rfl
  have at211 : packedPoint P rfl table 211=((P.originalBucket .largeOrder 0 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=211 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (211:ℕ)≠0),dite_eq_right none]
    rfl
  have at205 : packedPoint P rfl table 205=((P.originalBucket .highPole 0 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=205 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (205:ℕ)≠0),dite_eq_right none]
    rfl
  have at199 : packedPoint P rfl table 199=((P.originalBucket .remainder 0 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=199 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (199:ℕ)≠0),dite_eq_right none]
    rfl
  have at175 : packedPoint P rfl table 175=((P.originalBucket .largeOrder 0 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=175 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (175:ℕ)≠0),dite_eq_right none]
    rfl
  have at169 : packedPoint P rfl table 169=((P.originalBucket .highPole 0 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=169 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (169:ℕ)≠0),dite_eq_right none]
    rfl
  have at163 : packedPoint P rfl table 163=((P.originalBucket .remainder 0 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=163 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (163:ℕ)≠0),dite_eq_right none]
    rfl
  have at229 : packedPoint P rfl table 229=((P.originalBucket .largeOrder 0 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=229 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (229:ℕ)≠0),dite_eq_right none]
    rfl
  have at223 : packedPoint P rfl table 223=((P.originalBucket .highPole 0 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=223 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (223:ℕ)≠0),dite_eq_right none]
    rfl
  have at217 : packedPoint P rfl table 217=((P.originalBucket .remainder 0 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=217 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (217:ℕ)≠0),dite_eq_right none]
    rfl
  have at247 : packedPoint P rfl table 247=((P.originalBucket .largeOrder 0 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=247 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (247:ℕ)≠0),dite_eq_right none]
    rfl
  have at241 : packedPoint P rfl table 241=((P.originalBucket .highPole 0 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=241 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (241:ℕ)≠0),dite_eq_right none]
    rfl
  have at235 : packedPoint P rfl table 235=((P.originalBucket .remainder 0 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=235 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (235:ℕ)≠0),dite_eq_right none]
    rfl
  have at265 : packedPoint P rfl table 265=((P.originalBucket .largeOrder 0 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=265 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (265:ℕ)≠0),dite_eq_right none]
    rfl
  have at259 : packedPoint P rfl table 259=((P.originalBucket .highPole 0 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=259 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (259:ℕ)≠0),dite_eq_right none]
    rfl
  have at253 : packedPoint P rfl table 253=((P.originalBucket .remainder 0 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=253 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (253:ℕ)≠0),dite_eq_right none]
    rfl
  have at283 : packedPoint P rfl table 283=((P.originalBucket .largeOrder 0 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=283 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (283:ℕ)≠0),dite_eq_right none]
    rfl
  have at277 : packedPoint P rfl table 277=((P.originalBucket .highPole 0 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=277 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (277:ℕ)≠0),dite_eq_right none]
    rfl
  have at271 : packedPoint P rfl table 271=((P.originalBucket .remainder 0 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=271 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (271:ℕ)≠0),dite_eq_right none]
    rfl
  have at375 : packedPoint P rfl table 375=((P.originalBucket .largeOrder 1 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=375 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (375:ℕ)≠0),dite_eq_right none]
    rfl
  have at369 : packedPoint P rfl table 369=((P.originalBucket .highPole 1 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=369 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (369:ℕ)≠0),dite_eq_right none]
    rfl
  have at363 : packedPoint P rfl table 363=((P.originalBucket .remainder 1 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=363 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (363:ℕ)≠0),dite_eq_right none]
    rfl
  have at393 : packedPoint P rfl table 393=((P.originalBucket .largeOrder 1 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=393 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (393:ℕ)≠0),dite_eq_right none]
    rfl
  have at387 : packedPoint P rfl table 387=((P.originalBucket .highPole 1 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=387 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (387:ℕ)≠0),dite_eq_right none]
    rfl
  have at381 : packedPoint P rfl table 381=((P.originalBucket .remainder 1 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=381 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (381:ℕ)≠0),dite_eq_right none]
    rfl
  have at357 : packedPoint P rfl table 357=((P.originalBucket .largeOrder 1 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=357 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (357:ℕ)≠0),dite_eq_right none]
    rfl
  have at351 : packedPoint P rfl table 351=((P.originalBucket .highPole 1 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=351 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (351:ℕ)≠0),dite_eq_right none]
    rfl
  have at345 : packedPoint P rfl table 345=((P.originalBucket .remainder 1 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=345 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (345:ℕ)≠0),dite_eq_right none]
    rfl
  have at411 : packedPoint P rfl table 411=((P.originalBucket .largeOrder 1 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=411 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (411:ℕ)≠0),dite_eq_right none]
    rfl
  have at405 : packedPoint P rfl table 405=((P.originalBucket .highPole 1 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=405 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (405:ℕ)≠0),dite_eq_right none]
    rfl
  have at399 : packedPoint P rfl table 399=((P.originalBucket .remainder 1 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=399 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (399:ℕ)≠0),dite_eq_right none]
    rfl
  have at429 : packedPoint P rfl table 429=((P.originalBucket .largeOrder 1 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=429 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (429:ℕ)≠0),dite_eq_right none]
    rfl
  have at423 : packedPoint P rfl table 423=((P.originalBucket .highPole 1 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=423 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (423:ℕ)≠0),dite_eq_right none]
    rfl
  have at417 : packedPoint P rfl table 417=((P.originalBucket .remainder 1 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=417 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (417:ℕ)≠0),dite_eq_right none]
    rfl
  have at447 : packedPoint P rfl table 447=((P.originalBucket .largeOrder 1 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=447 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (447:ℕ)≠0),dite_eq_right none]
    rfl
  have at441 : packedPoint P rfl table 441=((P.originalBucket .highPole 1 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=441 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (441:ℕ)≠0),dite_eq_right none]
    rfl
  have at435 : packedPoint P rfl table 435=((P.originalBucket .remainder 1 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=435 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (435:ℕ)≠0),dite_eq_right none]
    rfl
  have at465 : packedPoint P rfl table 465=((P.originalBucket .largeOrder 1 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=465 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (465:ℕ)≠0),dite_eq_right none]
    rfl
  have at459 : packedPoint P rfl table 459=((P.originalBucket .highPole 1 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=459 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (459:ℕ)≠0),dite_eq_right none]
    rfl
  have at453 : packedPoint P rfl table 453=((P.originalBucket .remainder 1 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=453 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (453:ℕ)≠0),dite_eq_right none]
    rfl
  have at60 : packedPoint P rfl table 60=((P.exteriorBucket .largeOrder 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=60 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (60:ℕ)≠0),dite_eq_right none]
    rfl
  have at78 : packedPoint P rfl table 78=((P.exteriorBucket .largeOrder 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=78 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (78:ℕ)≠0),dite_eq_right none]
    rfl
  have at96 : packedPoint P rfl table 96=((P.exteriorBucket .largeOrder 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=96 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (96:ℕ)≠0),dite_eq_right none]
    rfl
  have at54 : packedPoint P rfl table 54=((P.exteriorBucket .highPole 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=54 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (54:ℕ)≠0),dite_eq_right none]
    rfl
  have at72 : packedPoint P rfl table 72=((P.exteriorBucket .highPole 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=72 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (72:ℕ)≠0),dite_eq_right none]
    rfl
  have at90 : packedPoint P rfl table 90=((P.exteriorBucket .highPole 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=90 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (90:ℕ)≠0),dite_eq_right none]
    rfl
  have at48 : packedPoint P rfl table 48=((P.exteriorBucket .remainder 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=48 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (48:ℕ)≠0),dite_eq_right none]
    rfl
  have at66 : packedPoint P rfl table 66=((P.exteriorBucket .remainder 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=66 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (66:ℕ)≠0),dite_eq_right none]
    rfl
  have at84 : packedPoint P rfl table 84=((P.exteriorBucket .remainder 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=84 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (84:ℕ)≠0),dite_eq_right none]
    rfl
  have at11 : packedPoint P rfl table 11=P.scalar 11 := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=11 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (11:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at494,at495,at504,at505,at506,at507,at508,at512,at513,at496,at514,at515,at516,at517,at518,at519,at520,at497,at498,at499,at500,at501,at502,at503,at133,at134,at143,at144,at148,at149,at150,at151,at152,at135,at153,at154,at155,at156,at157,at136,at137,at138,at139,at140,at141,at142,at310,at311,at320,at321,at322,at323,at324,at325,at326,at327,at312,at331,at332,at333,at334,at335,at336,at337,at338,at339,at313,at314,at315,at316,at317,at318,at319,at647,at648,at657,at658,at659,at660,at661,at662,at663,at664,at665,at666,at649,at667,at650,at651,at652,at653,at654,at655,at656,at284,at285,at294,at295,at296,at297,at298,at299,at300,at301,at302,at303,at286,at304,at305,at287,at288,at289,at290,at291,at292,at293,at466,at467,at476,at477,at478,at479,at480,at481,at482,at483,at484,at485,at468,at486,at487,at488,at469,at470,at471,at472,at473,at474,at475,at671,at309,at492,at131,at8,at14,at15,at24,at25,at26,at27,at28,at29,at30,at31,at16,at35,at36,at37,at38,at39,at40,at41,at42,at17,at18,at19,at20,at21,at22,at23,at97,at98,at107,at108,at109,at110,at111,at112,at113,at114,at115,at116,at99,at117,at118,at119,at120,at121,at122,at123,at124,at125,at126,at100,at127,at128,at101,at102,at103,at104,at105,at106,at556,at550,at544,at574,at568,at562,at592,at586,at580,at610,at604,at598,at628,at622,at616,at646,at640,at634,at538,at532,at526,at193,at187,at181,at211,at205,at199,at175,at169,at163,at229,at223,at217,at247,at241,at235,at265,at259,at253,at283,at277,at271,at375,at369,at363,at393,at387,at381,at357,at351,at345,at411,at405,at399,at429,at423,at417,at447,at441,at435,at465,at459,at453,at60,at78,at96,at54,at72,at90,at48,at66,at84,at11]
  simp only [packedExcess,packedOriginalCost,packedOriginalCount,packedExteriorFold,packedOriginalFold,
    packedPoleLeading,packedPoleR,packedPoleEven,packedEligibleHigh] at budget
  rw [sumOriginalKinds P (LevelOneRootColumn.order)] at budget
  try simp only [Fin.sum_univ_three,
    show nodeKindOfIndex (0 : Fin 3) = .H by rfl,
    show nodeKindOfIndex (1 : Fin 3) = .T by rfl,
    show nodeKindOfIndex (2 : Fin 3) = .B by rfl,
    Fin.val_zero,Fin.val_one,Fin.val_two] at budget
  try rw [sum_nodePalette] at budget
  try simp only [sumOrdinalExt] at budget
  try simp only [sumOrdinalH] at budget
  try simp only [sumOrdinalT] at budget
  try simp only [sumOrdinalB] at budget
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum25,finiteSum27,finiteSum29,finiteSum30] at budget
  try simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at budget
  try rw [asNumeral66_65] at budget
  try rw [asNumeral66_64] at budget
  try rw [asNumeral66_63] at budget
  try rw [asNumeral66_62] at budget
  try rw [asNumeral66_61] at budget
  try rw [asNumeral66_60] at budget
  try rw [asNumeral66_59] at budget
  try rw [asNumeral66_58] at budget
  try rw [asNumeral66_57] at budget
  try rw [asNumeral66_56] at budget
  try rw [asNumeral66_55] at budget
  try rw [asNumeral66_54] at budget
  try rw [asNumeral66_53] at budget
  try rw [asNumeral66_52] at budget
  try rw [asNumeral66_51] at budget
  try rw [asNumeral66_50] at budget
  try rw [asNumeral66_49] at budget
  try rw [asNumeral66_48] at budget
  try rw [asNumeral66_47] at budget
  try rw [asNumeral66_46] at budget
  try rw [asNumeral66_45] at budget
  try rw [asNumeral66_44] at budget
  try rw [asNumeral66_43] at budget
  try rw [asNumeral66_42] at budget
  try rw [asNumeral66_41] at budget
  try rw [asNumeral66_40] at budget
  try rw [asNumeral66_39] at budget
  try rw [asNumeral66_38] at budget
  try rw [asNumeral66_37] at budget
  try rw [asNumeral66_36] at budget
  try rw [asNumeral66_35] at budget
  try rw [asNumeral66_34] at budget
  try rw [asNumeral66_33] at budget
  try rw [asNumeral66_32] at budget
  try rw [asNumeral32_31] at budget
  try rw [asNumeral66_31] at budget
  try rw [asNumeral32_30] at budget
  try rw [asNumeral66_30] at budget
  try rw [asNumeral30_29] at budget
  try rw [asNumeral32_29] at budget
  try rw [asNumeral66_29] at budget
  try rw [asNumeral29_28] at budget
  try rw [asNumeral30_28] at budget
  try rw [asNumeral32_28] at budget
  try rw [asNumeral66_28] at budget
  try rw [asNumeral29_27] at budget
  try rw [asNumeral30_27] at budget
  try rw [asNumeral32_27] at budget
  try rw [asNumeral66_27] at budget
  try rw [asNumeral27_26] at budget
  try rw [asNumeral29_26] at budget
  try rw [asNumeral30_26] at budget
  try rw [asNumeral32_26] at budget
  try rw [asNumeral66_26] at budget
  try rw [asNumeral27_25] at budget
  try rw [asNumeral29_25] at budget
  try rw [asNumeral30_25] at budget
  try rw [asNumeral32_25] at budget
  try rw [asNumeral66_25] at budget
  try rw [asNumeral25_24] at budget
  try rw [asNumeral27_24] at budget
  try rw [asNumeral29_24] at budget
  try rw [asNumeral30_24] at budget
  try rw [asNumeral32_24] at budget
  try rw [asNumeral66_24] at budget
  try rw [asNumeral25_23] at budget
  try rw [asNumeral27_23] at budget
  try rw [asNumeral29_23] at budget
  try rw [asNumeral30_23] at budget
  try rw [asNumeral32_23] at budget
  try rw [asNumeral66_23] at budget
  try rw [asNumeral25_22] at budget
  try rw [asNumeral27_22] at budget
  try rw [asNumeral29_22] at budget
  try rw [asNumeral30_22] at budget
  try rw [asNumeral32_22] at budget
  try rw [asNumeral66_22] at budget
  try rw [asNumeral25_21] at budget
  try rw [asNumeral27_21] at budget
  try rw [asNumeral29_21] at budget
  try rw [asNumeral30_21] at budget
  try rw [asNumeral32_21] at budget
  try rw [asNumeral66_21] at budget
  try rw [asNumeral25_20] at budget
  try rw [asNumeral27_20] at budget
  try rw [asNumeral29_20] at budget
  try rw [asNumeral30_20] at budget
  try rw [asNumeral32_20] at budget
  try rw [asNumeral66_20] at budget
  try rw [asNumeral25_19] at budget
  try rw [asNumeral27_19] at budget
  try rw [asNumeral29_19] at budget
  try rw [asNumeral30_19] at budget
  try rw [asNumeral32_19] at budget
  try rw [asNumeral66_19] at budget
  try rw [asNumeral25_18] at budget
  try rw [asNumeral27_18] at budget
  try rw [asNumeral29_18] at budget
  try rw [asNumeral30_18] at budget
  try rw [asNumeral32_18] at budget
  try rw [asNumeral66_18] at budget
  try rw [asNumeral25_17] at budget
  try rw [asNumeral27_17] at budget
  try rw [asNumeral29_17] at budget
  try rw [asNumeral30_17] at budget
  try rw [asNumeral32_17] at budget
  try rw [asNumeral66_17] at budget
  try rw [asNumeral25_16] at budget
  try rw [asNumeral27_16] at budget
  try rw [asNumeral29_16] at budget
  try rw [asNumeral30_16] at budget
  try rw [asNumeral32_16] at budget
  try rw [asNumeral66_16] at budget
  try rw [asNumeral25_15] at budget
  try rw [asNumeral27_15] at budget
  try rw [asNumeral29_15] at budget
  try rw [asNumeral30_15] at budget
  try rw [asNumeral32_15] at budget
  try rw [asNumeral66_15] at budget
  try rw [asNumeral25_14] at budget
  try rw [asNumeral27_14] at budget
  try rw [asNumeral29_14] at budget
  try rw [asNumeral30_14] at budget
  try rw [asNumeral32_14] at budget
  try rw [asNumeral66_14] at budget
  try rw [asNumeral25_13] at budget
  try rw [asNumeral27_13] at budget
  try rw [asNumeral29_13] at budget
  try rw [asNumeral30_13] at budget
  try rw [asNumeral32_13] at budget
  try rw [asNumeral66_13] at budget
  try rw [asNumeral25_12] at budget
  try rw [asNumeral27_12] at budget
  try rw [asNumeral29_12] at budget
  try rw [asNumeral30_12] at budget
  try rw [asNumeral32_12] at budget
  try rw [asNumeral66_12] at budget
  try rw [asNumeral25_11] at budget
  try rw [asNumeral27_11] at budget
  try rw [asNumeral29_11] at budget
  try rw [asNumeral30_11] at budget
  try rw [asNumeral32_11] at budget
  try rw [asNumeral66_11] at budget
  try rw [asNumeral25_10] at budget
  try rw [asNumeral27_10] at budget
  try rw [asNumeral29_10] at budget
  try rw [asNumeral30_10] at budget
  try rw [asNumeral32_10] at budget
  try rw [asNumeral66_10] at budget
  try rw [asNumeral25_9] at budget
  try rw [asNumeral27_9] at budget
  try rw [asNumeral29_9] at budget
  try rw [asNumeral30_9] at budget
  try rw [asNumeral32_9] at budget
  try rw [asNumeral66_9] at budget
  try rw [asNumeral25_8] at budget
  try rw [asNumeral27_8] at budget
  try rw [asNumeral29_8] at budget
  try rw [asNumeral30_8] at budget
  try rw [asNumeral32_8] at budget
  try rw [asNumeral66_8] at budget
  try rw [asNumeral25_7] at budget
  try rw [asNumeral27_7] at budget
  try rw [asNumeral29_7] at budget
  try rw [asNumeral30_7] at budget
  try rw [asNumeral32_7] at budget
  try rw [asNumeral66_7] at budget
  try rw [asNumeral7_6] at budget
  try rw [asNumeral25_6] at budget
  try rw [asNumeral27_6] at budget
  try rw [asNumeral29_6] at budget
  try rw [asNumeral30_6] at budget
  try rw [asNumeral32_6] at budget
  try rw [asNumeral66_6] at budget
  try rw [asNumeral7_5] at budget
  try rw [asNumeral25_5] at budget
  try rw [asNumeral27_5] at budget
  try rw [asNumeral29_5] at budget
  try rw [asNumeral30_5] at budget
  try rw [asNumeral32_5] at budget
  try rw [asNumeral66_5] at budget
  try rw [asNumeral7_4] at budget
  try rw [asNumeral25_4] at budget
  try rw [asNumeral27_4] at budget
  try rw [asNumeral29_4] at budget
  try rw [asNumeral30_4] at budget
  try rw [asNumeral32_4] at budget
  try rw [asNumeral66_4] at budget
  try rw [asNumeral7_3] at budget
  try rw [asNumeral25_3] at budget
  try rw [asNumeral27_3] at budget
  try rw [asNumeral29_3] at budget
  try rw [asNumeral30_3] at budget
  try rw [asNumeral32_3] at budget
  try rw [asNumeral66_3] at budget
  try rw [asNumeral3_2] at budget
  try rw [asNumeral7_2] at budget
  try rw [asNumeral25_2] at budget
  try rw [asNumeral27_2] at budget
  try rw [asNumeral29_2] at budget
  try rw [asNumeral30_2] at budget
  try rw [asNumeral32_2] at budget
  try rw [asNumeral66_2] at budget
  try rw [asNumeral3_1] at budget
  try rw [asNumeral7_1] at budget
  try rw [asNumeral25_1] at budget
  try rw [asNumeral27_1] at budget
  try rw [asNumeral29_1] at budget
  try rw [asNumeral30_1] at budget
  try rw [asNumeral32_1] at budget
  try rw [asNumeral66_1] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,j0PaletteOrder0,j0PaletteOrder1,j0PaletteOrder2,j0PaletteOrder3,j0PaletteOrder4,j0PaletteOrder5,j0PaletteOrder6,j0PaletteOrder7,j0PaletteOrder8,j0PaletteOrder9,j0PaletteOrder10,j0PaletteOrder11,j0PaletteOrder12,j0PaletteOrder13,j0PaletteOrder14,j0PaletteOrder15,j0PaletteOrder16,j0PaletteOrder17,j0PaletteOrder18,j0PaletteOrder19,j0PaletteOrder20,j0PaletteOrder21,j0PaletteOrder22,j0PaletteOrder23,j0PaletteOrder24,j0PaletteOrder25,j0PaletteOrder26,j0PaletteOrder27,j0PaletteOrder28,j0PaletteOrder29,j0PaletteOrder30,j0PaletteOrder31,j0PaletteRho32,j0PaletteRho33,j0PaletteRho34,j0PaletteRho35,j0PaletteRho36,j0PaletteRho37,j0PaletteRho38,j0PaletteRho39,j0PaletteRho40,j0PaletteRho41,j0PaletteRho42,j0PaletteRho43,j0PaletteRho44,j0PaletteRho45,j0PaletteRho46,j0PaletteRho47,j0PaletteRho48,j0PaletteRho49,j0PaletteRho50,j0PaletteRho51,j0PaletteRho52,j0PaletteRho53,j0PaletteRho54,j0PaletteRho55,j0PaletteRho56,j0PaletteRho57,j0PaletteRho58,j0PaletteRho59,j0PaletteRho60,j0PaletteRho61,j0PaletteRho62,j0PaletteRho63,j0PaletteRho64,j0PaletteRho65,j0PaletteRho66,j0PaletteRho67,j0PaletteRho68,j0PaletteRho69,j0PaletteRho70,j0PaletteRho71,j0PaletteRho72,j0PaletteRho73,j0PaletteRho74,j0PaletteRho75,j0PaletteRho76,j0PaletteRho77,j0PaletteRho78,j0PaletteRho79,j0PaletteRho80,j0PaletteRho81,j0PaletteRho82,j0PaletteRho83,j0PaletteRho84,j0PaletteRho85,j0PaletteRho86,j0PaletteRho87,j0PaletteRho88,j0PaletteRho89,j0PaletteRho90,j0PaletteRho91,j0PaletteRho92,j0PaletteRho93,j0PaletteRho94,j0PaletteRho95,j0PaletteRho96,j0PaletteRho97] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1
