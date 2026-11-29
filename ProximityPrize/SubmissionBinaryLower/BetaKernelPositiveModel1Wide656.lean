import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel1Wide262
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1
open BetaKernelPositiveModel1Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide656 (x : ℕ→ℚ) (one : x 0=1) (h : (((x 682) + ((12 : ℚ) * (x 14)) + ((12 : ℚ) * (x 15)) + ((14 : ℚ) * (x 16)) + ((16 : ℚ) * (x 17)) + ((18 : ℚ) * (x 18)) + ((20 : ℚ) * (x 19)) + ((22 : ℚ) * (x 20)) + ((24 : ℚ) * (x 21)) + ((10 : ℚ) * (x 22)) + ((12 : ℚ) * (x 23)) + ((14 : ℚ) * (x 24)) + ((16 : ℚ) * (x 25)) + ((18 : ℚ) * (x 26)) + ((6 : ℚ) * (x 27)) + ((8 : ℚ) * (x 28)) + ((10 : ℚ) * (x 29)) + ((12 : ℚ) * (x 30)) + ((18 : ℚ) * (x 31)) + ((4 : ℚ) * (x 32)) + ((6 : ℚ) * (x 33)) + ((8 : ℚ) * (x 34)) + ((2 : ℚ) * (x 35)) + ((2 : ℚ) * (x 36)) + ((8 : ℚ) * (x 37)) + (x 45) + (-(x 44)) + (x 51) + (-(x 50)) + (x 57) + (-(x 56)) + (x 63) + (-(x 62)) + (x 69) + (-(x 68)) + (x 75) + (-(x 74)) + (x 81) + (-(x 80)) + (x 87) + (-(x 86)) + (x 93) + (-(x 92)) + ((22 : ℚ) * (x 133)) + ((8 : ℚ) * (x 134)) + ((10 : ℚ) * (x 135)) + ((12 : ℚ) * (x 136)) + ((14 : ℚ) * (x 137)) + ((16 : ℚ) * (x 138)) + ((18 : ℚ) * (x 139)) + ((8 : ℚ) * (x 140)) + ((10 : ℚ) * (x 141)) + ((12 : ℚ) * (x 142)) + ((14 : ℚ) * (x 143)) + ((18 : ℚ) * (x 144)) + ((4 : ℚ) * (x 145)) + ((6 : ℚ) * (x 146)) + ((8 : ℚ) * (x 147)) + ((2 : ℚ) * (x 148)) + ((4 : ℚ) * (x 149)) + ((14 : ℚ) * (x 150)) + ((10 : ℚ) * (x 153)) + ((6 : ℚ) * (x 156)) + (x 160) + (-(x 158)) + (x 166) + (-(x 164)) + (x 172) + (-(x 170)) + (x 178) + (-(x 176)) + (x 184) + (-(x 182)) + (x 190) + (-(x 188)) + (x 196) + (-(x 194)) + (x 202) + (-(x 200)) + (x 208) + (-(x 206)) + (x 214) + (-(x 212)) + (x 220) + (-(x 218)) + (x 226) + (-(x 224)) + (x 232) + (-(x 230)) + (x 238) + (-(x 236)) + (x 244) + (-(x 242)) + (x 250) + (-(x 248)) + (x 256) + (-(x 254)) + (x 262) + (-(x 260)) + (x 268) + (-(x 266)) + (x 274) + (-(x 272)) + (x 280) + (-(x 278)) + ((24 : ℚ) * (x 310)) + ((10 : ℚ) * (x 311)) + ((12 : ℚ) * (x 312)) + ((14 : ℚ) * (x 313)) + ((16 : ℚ) * (x 314)) + ((18 : ℚ) * (x 315)) + ((20 : ℚ) * (x 316)) + ((22 : ℚ) * (x 317)) + ((24 : ℚ) * (x 318)) + ((8 : ℚ) * (x 319)) + ((10 : ℚ) * (x 320)) + ((12 : ℚ) * (x 321)) + ((14 : ℚ) * (x 322)) + ((20 : ℚ) * (x 323)) + ((6 : ℚ) * (x 324)) + ((8 : ℚ) * (x 325)) + ((10 : ℚ) * (x 326)) + ((12 : ℚ) * (x 327)) + ((2 : ℚ) * (x 328)) + ((4 : ℚ) * (x 329)) + ((16 : ℚ) * (x 330)) + ((2 : ℚ) * (x 331)) + ((12 : ℚ) * (x 333)) + ((8 : ℚ) * (x 336)) + ((4 : ℚ) * (x 339)) + (x 342) + (-(x 340)) + (x 348) + (-(x 346)) + (x 354) + (-(x 352)) + (x 360) + (-(x 358)) + (x 366) + (-(x 364)) + (x 372) + (-(x 370)) + (x 378) + (-(x 376)) + (x 384) + (-(x 382)) + (x 390) + (-(x 388)) + (x 396) + (-(x 394)) + (x 402) + (-(x 400)) + (x 408) + (-(x 406)) + (x 414) + (-(x 412)) + (x 420) + (-(x 418)) + (x 426) + (-(x 424)) + (x 432) + (-(x 430)) + (x 438) + (-(x 436)) + (x 444) + (-(x 442)) + (x 450) + (-(x 448)) + (x 456) + (-(x 454)) + (x 462) + (-(x 460)) + ((24 : ℚ) * (x 494)) + ((10 : ℚ) * (x 495)) + ((12 : ℚ) * (x 496)) + ((14 : ℚ) * (x 497)) + ((16 : ℚ) * (x 498)) + ((18 : ℚ) * (x 499)) + ((20 : ℚ) * (x 500)) + ((8 : ℚ) * (x 501)) + ((10 : ℚ) * (x 502)) + ((12 : ℚ) * (x 503)) + ((14 : ℚ) * (x 504)) + ((20 : ℚ) * (x 505)) + ((6 : ℚ) * (x 506)) + ((8 : ℚ) * (x 507)) + ((10 : ℚ) * (x 508)) + ((2 : ℚ) * (x 509)) + ((4 : ℚ) * (x 510)) + ((16 : ℚ) * (x 511)) + ((12 : ℚ) * (x 514)) + ((8 : ℚ) * (x 517)) + ((4 : ℚ) * (x 520)) + (x 523) + (-(x 521)) + (x 529) + (-(x 527)) + (x 535) + (-(x 533)) + (x 541) + (-(x 539)) + (x 547) + (-(x 545)) + (x 553) + (-(x 551)) + (x 559) + (-(x 557)) + (x 565) + (-(x 563)) + (x 571) + (-(x 569)) + (x 577) + (-(x 575)) + (x 583) + (-(x 581)) + (x 589) + (-(x 587)) + (x 595) + (-(x 593)) + (x 601) + (-(x 599)) + (x 607) + (-(x 605)) + (x 613) + (-(x 611)) + (x 619) + (-(x 617)) + (x 625) + (-(x 623)) + (x 631) + (-(x 629)) + (x 637) + (-(x 635)) + (x 643) + (-(x 641)) + ((2 : ℚ) * (x 97)) + ((4 : ℚ) * (x 98)) + ((2 : ℚ) * (x 99)) + ((6 : ℚ) * (x 100)) + ((6 : ℚ) * (x 101)) + ((6 : ℚ) * (x 102)) + ((8 : ℚ) * (x 103)) + ((10 : ℚ) * (x 104)) + ((8 : ℚ) * (x 105)) + ((12 : ℚ) * (x 106)) + ((10 : ℚ) * (x 107)) + ((14 : ℚ) * (x 108)) + ((16 : ℚ) * (x 109)) + ((14 : ℚ) * (x 110)) + ((18 : ℚ) * (x 111)) + ((16 : ℚ) * (x 112)) + ((20 : ℚ) * (x 113)) + ((20 : ℚ) * (x 114)) + ((20 : ℚ) * (x 115)) + ((24 : ℚ) * (x 116)) + ((22 : ℚ) * (x 117)) + ((26 : ℚ) * (x 118)) + ((26 : ℚ) * (x 119)) + ((26 : ℚ) * (x 120)) + ((28 : ℚ) * (x 121)) + ((30 : ℚ) * (x 122)) + ((28 : ℚ) * (x 123)) + ((32 : ℚ) * (x 124)) + ((30 : ℚ) * (x 125)) + ((34 : ℚ) * (x 126)) + ((36 : ℚ) * (x 127)) + ((34 : ℚ) * (x 128)) + (x 129) + (-(x 132)) + ((4 : ℚ) * (x 284)) + ((6 : ℚ) * (x 285)) + ((8 : ℚ) * (x 286)) + ((10 : ℚ) * (x 287)) + ((10 : ℚ) * (x 288)) + ((12 : ℚ) * (x 289)) + ((12 : ℚ) * (x 290)) + ((14 : ℚ) * (x 291)) + ((16 : ℚ) * (x 292)) + ((18 : ℚ) * (x 293)) + ((18 : ℚ) * (x 294)) + ((20 : ℚ) * (x 295)) + ((20 : ℚ) * (x 296)) + ((24 : ℚ) * (x 297)) + ((26 : ℚ) * (x 298)) + ((28 : ℚ) * (x 299)) + ((30 : ℚ) * (x 300)) + ((30 : ℚ) * (x 301)) + ((32 : ℚ) * (x 302)) + ((32 : ℚ) * (x 303)) + ((34 : ℚ) * (x 304)) + ((36 : ℚ) * (x 305)) + (x 307) + (-(x 306)) + ((2 : ℚ) * (x 466)) + ((2 : ℚ) * (x 467)) + ((4 : ℚ) * (x 468)) + ((8 : ℚ) * (x 469)) + ((8 : ℚ) * (x 470)) + ((10 : ℚ) * (x 471)) + ((12 : ℚ) * (x 472)) + ((12 : ℚ) * (x 473)) + ((12 : ℚ) * (x 474)) + ((16 : ℚ) * (x 475)) + ((16 : ℚ) * (x 476)) + ((20 : ℚ) * (x 477)) + ((20 : ℚ) * (x 478)) + ((22 : ℚ) * (x 479)) + ((24 : ℚ) * (x 480)) + ((24 : ℚ) * (x 481)) + ((24 : ℚ) * (x 482)) + ((28 : ℚ) * (x 483)) + ((28 : ℚ) * (x 484)) + ((30 : ℚ) * (x 485)) + ((32 : ℚ) * (x 486)) + ((32 : ℚ) * (x 487)) + ((32 : ℚ) * (x 488)) + (x 490) + (-(x 489)) + ((4 : ℚ) * (x 648)) + ((8 : ℚ) * (x 649)) + ((8 : ℚ) * (x 650)) + ((10 : ℚ) * (x 651)) + ((12 : ℚ) * (x 652)) + ((12 : ℚ) * (x 653)) + ((12 : ℚ) * (x 654)) + ((16 : ℚ) * (x 655)) + ((16 : ℚ) * (x 656)) + ((18 : ℚ) * (x 657)) + ((20 : ℚ) * (x 658)) + ((20 : ℚ) * (x 659)) + ((20 : ℚ) * (x 660)) + ((24 : ℚ) * (x 661)) + ((28 : ℚ) * (x 662)) + ((28 : ℚ) * (x 663)) + ((30 : ℚ) * (x 664)) + ((32 : ℚ) * (x 665)) + ((32 : ℚ) * (x 666)) + ((32 : ℚ) * (x 667)) + (x 669) + (-(x 668))) ≤ (x 2))) :
    positiveBeta1.Holds x 656 := by
  change r656.Holds x
  norm_num [r656,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide656 {v : Fin 4} (P : PackedInput v) (hm : v=1) (table : Fin 49→ℚ)
    (budget : P.scalar 682+((packedExteriorFold P (fun c => PositiveLedger.evenOrder c.leading) ⟨-1,0,1,0,0⟩+packedOriginalFold P (fun c => PositiveLedger.evenOrder c.leading) ⟨-1,0,1,0,0⟩ : ℤ):ℚ)+packedPoleEven P≤P.scalar 2) : positiveBeta1.Holds (packedPoint P hm table) 656 := by
  subst v
  apply semanticWide656 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta1.tableSlot table (packedBase P rfl))
  change (((packedPoint P rfl table 682) + ((12 : ℚ) * (packedPoint P rfl table 14)) + ((12 : ℚ) * (packedPoint P rfl table 15)) + ((14 : ℚ) * (packedPoint P rfl table 16)) + ((16 : ℚ) * (packedPoint P rfl table 17)) + ((18 : ℚ) * (packedPoint P rfl table 18)) + ((20 : ℚ) * (packedPoint P rfl table 19)) + ((22 : ℚ) * (packedPoint P rfl table 20)) + ((24 : ℚ) * (packedPoint P rfl table 21)) + ((10 : ℚ) * (packedPoint P rfl table 22)) + ((12 : ℚ) * (packedPoint P rfl table 23)) + ((14 : ℚ) * (packedPoint P rfl table 24)) + ((16 : ℚ) * (packedPoint P rfl table 25)) + ((18 : ℚ) * (packedPoint P rfl table 26)) + ((6 : ℚ) * (packedPoint P rfl table 27)) + ((8 : ℚ) * (packedPoint P rfl table 28)) + ((10 : ℚ) * (packedPoint P rfl table 29)) + ((12 : ℚ) * (packedPoint P rfl table 30)) + ((18 : ℚ) * (packedPoint P rfl table 31)) + ((4 : ℚ) * (packedPoint P rfl table 32)) + ((6 : ℚ) * (packedPoint P rfl table 33)) + ((8 : ℚ) * (packedPoint P rfl table 34)) + ((2 : ℚ) * (packedPoint P rfl table 35)) + ((2 : ℚ) * (packedPoint P rfl table 36)) + ((8 : ℚ) * (packedPoint P rfl table 37)) + (packedPoint P rfl table 45) + (-(packedPoint P rfl table 44)) + (packedPoint P rfl table 51) + (-(packedPoint P rfl table 50)) + (packedPoint P rfl table 57) + (-(packedPoint P rfl table 56)) + (packedPoint P rfl table 63) + (-(packedPoint P rfl table 62)) + (packedPoint P rfl table 69) + (-(packedPoint P rfl table 68)) + (packedPoint P rfl table 75) + (-(packedPoint P rfl table 74)) + (packedPoint P rfl table 81) + (-(packedPoint P rfl table 80)) + (packedPoint P rfl table 87) + (-(packedPoint P rfl table 86)) + (packedPoint P rfl table 93) + (-(packedPoint P rfl table 92)) + ((22 : ℚ) * (packedPoint P rfl table 133)) + ((8 : ℚ) * (packedPoint P rfl table 134)) + ((10 : ℚ) * (packedPoint P rfl table 135)) + ((12 : ℚ) * (packedPoint P rfl table 136)) + ((14 : ℚ) * (packedPoint P rfl table 137)) + ((16 : ℚ) * (packedPoint P rfl table 138)) + ((18 : ℚ) * (packedPoint P rfl table 139)) + ((8 : ℚ) * (packedPoint P rfl table 140)) + ((10 : ℚ) * (packedPoint P rfl table 141)) + ((12 : ℚ) * (packedPoint P rfl table 142)) + ((14 : ℚ) * (packedPoint P rfl table 143)) + ((18 : ℚ) * (packedPoint P rfl table 144)) + ((4 : ℚ) * (packedPoint P rfl table 145)) + ((6 : ℚ) * (packedPoint P rfl table 146)) + ((8 : ℚ) * (packedPoint P rfl table 147)) + ((2 : ℚ) * (packedPoint P rfl table 148)) + ((4 : ℚ) * (packedPoint P rfl table 149)) + ((14 : ℚ) * (packedPoint P rfl table 150)) + ((10 : ℚ) * (packedPoint P rfl table 153)) + ((6 : ℚ) * (packedPoint P rfl table 156)) + (packedPoint P rfl table 160) + (-(packedPoint P rfl table 158)) + (packedPoint P rfl table 166) + (-(packedPoint P rfl table 164)) + (packedPoint P rfl table 172) + (-(packedPoint P rfl table 170)) + (packedPoint P rfl table 178) + (-(packedPoint P rfl table 176)) + (packedPoint P rfl table 184) + (-(packedPoint P rfl table 182)) + (packedPoint P rfl table 190) + (-(packedPoint P rfl table 188)) + (packedPoint P rfl table 196) + (-(packedPoint P rfl table 194)) + (packedPoint P rfl table 202) + (-(packedPoint P rfl table 200)) + (packedPoint P rfl table 208) + (-(packedPoint P rfl table 206)) + (packedPoint P rfl table 214) + (-(packedPoint P rfl table 212)) + (packedPoint P rfl table 220) + (-(packedPoint P rfl table 218)) + (packedPoint P rfl table 226) + (-(packedPoint P rfl table 224)) + (packedPoint P rfl table 232) + (-(packedPoint P rfl table 230)) + (packedPoint P rfl table 238) + (-(packedPoint P rfl table 236)) + (packedPoint P rfl table 244) + (-(packedPoint P rfl table 242)) + (packedPoint P rfl table 250) + (-(packedPoint P rfl table 248)) + (packedPoint P rfl table 256) + (-(packedPoint P rfl table 254)) + (packedPoint P rfl table 262) + (-(packedPoint P rfl table 260)) + (packedPoint P rfl table 268) + (-(packedPoint P rfl table 266)) + (packedPoint P rfl table 274) + (-(packedPoint P rfl table 272)) + (packedPoint P rfl table 280) + (-(packedPoint P rfl table 278)) + ((24 : ℚ) * (packedPoint P rfl table 310)) + ((10 : ℚ) * (packedPoint P rfl table 311)) + ((12 : ℚ) * (packedPoint P rfl table 312)) + ((14 : ℚ) * (packedPoint P rfl table 313)) + ((16 : ℚ) * (packedPoint P rfl table 314)) + ((18 : ℚ) * (packedPoint P rfl table 315)) + ((20 : ℚ) * (packedPoint P rfl table 316)) + ((22 : ℚ) * (packedPoint P rfl table 317)) + ((24 : ℚ) * (packedPoint P rfl table 318)) + ((8 : ℚ) * (packedPoint P rfl table 319)) + ((10 : ℚ) * (packedPoint P rfl table 320)) + ((12 : ℚ) * (packedPoint P rfl table 321)) + ((14 : ℚ) * (packedPoint P rfl table 322)) + ((20 : ℚ) * (packedPoint P rfl table 323)) + ((6 : ℚ) * (packedPoint P rfl table 324)) + ((8 : ℚ) * (packedPoint P rfl table 325)) + ((10 : ℚ) * (packedPoint P rfl table 326)) + ((12 : ℚ) * (packedPoint P rfl table 327)) + ((2 : ℚ) * (packedPoint P rfl table 328)) + ((4 : ℚ) * (packedPoint P rfl table 329)) + ((16 : ℚ) * (packedPoint P rfl table 330)) + ((2 : ℚ) * (packedPoint P rfl table 331)) + ((12 : ℚ) * (packedPoint P rfl table 333)) + ((8 : ℚ) * (packedPoint P rfl table 336)) + ((4 : ℚ) * (packedPoint P rfl table 339)) + (packedPoint P rfl table 342) + (-(packedPoint P rfl table 340)) + (packedPoint P rfl table 348) + (-(packedPoint P rfl table 346)) + (packedPoint P rfl table 354) + (-(packedPoint P rfl table 352)) + (packedPoint P rfl table 360) + (-(packedPoint P rfl table 358)) + (packedPoint P rfl table 366) + (-(packedPoint P rfl table 364)) + (packedPoint P rfl table 372) + (-(packedPoint P rfl table 370)) + (packedPoint P rfl table 378) + (-(packedPoint P rfl table 376)) + (packedPoint P rfl table 384) + (-(packedPoint P rfl table 382)) + (packedPoint P rfl table 390) + (-(packedPoint P rfl table 388)) + (packedPoint P rfl table 396) + (-(packedPoint P rfl table 394)) + (packedPoint P rfl table 402) + (-(packedPoint P rfl table 400)) + (packedPoint P rfl table 408) + (-(packedPoint P rfl table 406)) + (packedPoint P rfl table 414) + (-(packedPoint P rfl table 412)) + (packedPoint P rfl table 420) + (-(packedPoint P rfl table 418)) + (packedPoint P rfl table 426) + (-(packedPoint P rfl table 424)) + (packedPoint P rfl table 432) + (-(packedPoint P rfl table 430)) + (packedPoint P rfl table 438) + (-(packedPoint P rfl table 436)) + (packedPoint P rfl table 444) + (-(packedPoint P rfl table 442)) + (packedPoint P rfl table 450) + (-(packedPoint P rfl table 448)) + (packedPoint P rfl table 456) + (-(packedPoint P rfl table 454)) + (packedPoint P rfl table 462) + (-(packedPoint P rfl table 460)) + ((24 : ℚ) * (packedPoint P rfl table 494)) + ((10 : ℚ) * (packedPoint P rfl table 495)) + ((12 : ℚ) * (packedPoint P rfl table 496)) + ((14 : ℚ) * (packedPoint P rfl table 497)) + ((16 : ℚ) * (packedPoint P rfl table 498)) + ((18 : ℚ) * (packedPoint P rfl table 499)) + ((20 : ℚ) * (packedPoint P rfl table 500)) + ((8 : ℚ) * (packedPoint P rfl table 501)) + ((10 : ℚ) * (packedPoint P rfl table 502)) + ((12 : ℚ) * (packedPoint P rfl table 503)) + ((14 : ℚ) * (packedPoint P rfl table 504)) + ((20 : ℚ) * (packedPoint P rfl table 505)) + ((6 : ℚ) * (packedPoint P rfl table 506)) + ((8 : ℚ) * (packedPoint P rfl table 507)) + ((10 : ℚ) * (packedPoint P rfl table 508)) + ((2 : ℚ) * (packedPoint P rfl table 509)) + ((4 : ℚ) * (packedPoint P rfl table 510)) + ((16 : ℚ) * (packedPoint P rfl table 511)) + ((12 : ℚ) * (packedPoint P rfl table 514)) + ((8 : ℚ) * (packedPoint P rfl table 517)) + ((4 : ℚ) * (packedPoint P rfl table 520)) + (packedPoint P rfl table 523) + (-(packedPoint P rfl table 521)) + (packedPoint P rfl table 529) + (-(packedPoint P rfl table 527)) + (packedPoint P rfl table 535) + (-(packedPoint P rfl table 533)) + (packedPoint P rfl table 541) + (-(packedPoint P rfl table 539)) + (packedPoint P rfl table 547) + (-(packedPoint P rfl table 545)) + (packedPoint P rfl table 553) + (-(packedPoint P rfl table 551)) + (packedPoint P rfl table 559) + (-(packedPoint P rfl table 557)) + (packedPoint P rfl table 565) + (-(packedPoint P rfl table 563)) + (packedPoint P rfl table 571) + (-(packedPoint P rfl table 569)) + (packedPoint P rfl table 577) + (-(packedPoint P rfl table 575)) + (packedPoint P rfl table 583) + (-(packedPoint P rfl table 581)) + (packedPoint P rfl table 589) + (-(packedPoint P rfl table 587)) + (packedPoint P rfl table 595) + (-(packedPoint P rfl table 593)) + (packedPoint P rfl table 601) + (-(packedPoint P rfl table 599)) + (packedPoint P rfl table 607) + (-(packedPoint P rfl table 605)) + (packedPoint P rfl table 613) + (-(packedPoint P rfl table 611)) + (packedPoint P rfl table 619) + (-(packedPoint P rfl table 617)) + (packedPoint P rfl table 625) + (-(packedPoint P rfl table 623)) + (packedPoint P rfl table 631) + (-(packedPoint P rfl table 629)) + (packedPoint P rfl table 637) + (-(packedPoint P rfl table 635)) + (packedPoint P rfl table 643) + (-(packedPoint P rfl table 641)) + ((2 : ℚ) * (packedPoint P rfl table 97)) + ((4 : ℚ) * (packedPoint P rfl table 98)) + ((2 : ℚ) * (packedPoint P rfl table 99)) + ((6 : ℚ) * (packedPoint P rfl table 100)) + ((6 : ℚ) * (packedPoint P rfl table 101)) + ((6 : ℚ) * (packedPoint P rfl table 102)) + ((8 : ℚ) * (packedPoint P rfl table 103)) + ((10 : ℚ) * (packedPoint P rfl table 104)) + ((8 : ℚ) * (packedPoint P rfl table 105)) + ((12 : ℚ) * (packedPoint P rfl table 106)) + ((10 : ℚ) * (packedPoint P rfl table 107)) + ((14 : ℚ) * (packedPoint P rfl table 108)) + ((16 : ℚ) * (packedPoint P rfl table 109)) + ((14 : ℚ) * (packedPoint P rfl table 110)) + ((18 : ℚ) * (packedPoint P rfl table 111)) + ((16 : ℚ) * (packedPoint P rfl table 112)) + ((20 : ℚ) * (packedPoint P rfl table 113)) + ((20 : ℚ) * (packedPoint P rfl table 114)) + ((20 : ℚ) * (packedPoint P rfl table 115)) + ((24 : ℚ) * (packedPoint P rfl table 116)) + ((22 : ℚ) * (packedPoint P rfl table 117)) + ((26 : ℚ) * (packedPoint P rfl table 118)) + ((26 : ℚ) * (packedPoint P rfl table 119)) + ((26 : ℚ) * (packedPoint P rfl table 120)) + ((28 : ℚ) * (packedPoint P rfl table 121)) + ((30 : ℚ) * (packedPoint P rfl table 122)) + ((28 : ℚ) * (packedPoint P rfl table 123)) + ((32 : ℚ) * (packedPoint P rfl table 124)) + ((30 : ℚ) * (packedPoint P rfl table 125)) + ((34 : ℚ) * (packedPoint P rfl table 126)) + ((36 : ℚ) * (packedPoint P rfl table 127)) + ((34 : ℚ) * (packedPoint P rfl table 128)) + (packedPoint P rfl table 129) + (-(packedPoint P rfl table 132)) + ((4 : ℚ) * (packedPoint P rfl table 284)) + ((6 : ℚ) * (packedPoint P rfl table 285)) + ((8 : ℚ) * (packedPoint P rfl table 286)) + ((10 : ℚ) * (packedPoint P rfl table 287)) + ((10 : ℚ) * (packedPoint P rfl table 288)) + ((12 : ℚ) * (packedPoint P rfl table 289)) + ((12 : ℚ) * (packedPoint P rfl table 290)) + ((14 : ℚ) * (packedPoint P rfl table 291)) + ((16 : ℚ) * (packedPoint P rfl table 292)) + ((18 : ℚ) * (packedPoint P rfl table 293)) + ((18 : ℚ) * (packedPoint P rfl table 294)) + ((20 : ℚ) * (packedPoint P rfl table 295)) + ((20 : ℚ) * (packedPoint P rfl table 296)) + ((24 : ℚ) * (packedPoint P rfl table 297)) + ((26 : ℚ) * (packedPoint P rfl table 298)) + ((28 : ℚ) * (packedPoint P rfl table 299)) + ((30 : ℚ) * (packedPoint P rfl table 300)) + ((30 : ℚ) * (packedPoint P rfl table 301)) + ((32 : ℚ) * (packedPoint P rfl table 302)) + ((32 : ℚ) * (packedPoint P rfl table 303)) + ((34 : ℚ) * (packedPoint P rfl table 304)) + ((36 : ℚ) * (packedPoint P rfl table 305)) + (packedPoint P rfl table 307) + (-(packedPoint P rfl table 306)) + ((2 : ℚ) * (packedPoint P rfl table 466)) + ((2 : ℚ) * (packedPoint P rfl table 467)) + ((4 : ℚ) * (packedPoint P rfl table 468)) + ((8 : ℚ) * (packedPoint P rfl table 469)) + ((8 : ℚ) * (packedPoint P rfl table 470)) + ((10 : ℚ) * (packedPoint P rfl table 471)) + ((12 : ℚ) * (packedPoint P rfl table 472)) + ((12 : ℚ) * (packedPoint P rfl table 473)) + ((12 : ℚ) * (packedPoint P rfl table 474)) + ((16 : ℚ) * (packedPoint P rfl table 475)) + ((16 : ℚ) * (packedPoint P rfl table 476)) + ((20 : ℚ) * (packedPoint P rfl table 477)) + ((20 : ℚ) * (packedPoint P rfl table 478)) + ((22 : ℚ) * (packedPoint P rfl table 479)) + ((24 : ℚ) * (packedPoint P rfl table 480)) + ((24 : ℚ) * (packedPoint P rfl table 481)) + ((24 : ℚ) * (packedPoint P rfl table 482)) + ((28 : ℚ) * (packedPoint P rfl table 483)) + ((28 : ℚ) * (packedPoint P rfl table 484)) + ((30 : ℚ) * (packedPoint P rfl table 485)) + ((32 : ℚ) * (packedPoint P rfl table 486)) + ((32 : ℚ) * (packedPoint P rfl table 487)) + ((32 : ℚ) * (packedPoint P rfl table 488)) + (packedPoint P rfl table 490) + (-(packedPoint P rfl table 489)) + ((4 : ℚ) * (packedPoint P rfl table 648)) + ((8 : ℚ) * (packedPoint P rfl table 649)) + ((8 : ℚ) * (packedPoint P rfl table 650)) + ((10 : ℚ) * (packedPoint P rfl table 651)) + ((12 : ℚ) * (packedPoint P rfl table 652)) + ((12 : ℚ) * (packedPoint P rfl table 653)) + ((12 : ℚ) * (packedPoint P rfl table 654)) + ((16 : ℚ) * (packedPoint P rfl table 655)) + ((16 : ℚ) * (packedPoint P rfl table 656)) + ((18 : ℚ) * (packedPoint P rfl table 657)) + ((20 : ℚ) * (packedPoint P rfl table 658)) + ((20 : ℚ) * (packedPoint P rfl table 659)) + ((20 : ℚ) * (packedPoint P rfl table 660)) + ((24 : ℚ) * (packedPoint P rfl table 661)) + ((28 : ℚ) * (packedPoint P rfl table 662)) + ((28 : ℚ) * (packedPoint P rfl table 663)) + ((30 : ℚ) * (packedPoint P rfl table 664)) + ((32 : ℚ) * (packedPoint P rfl table 665)) + ((32 : ℚ) * (packedPoint P rfl table 666)) + ((32 : ℚ) * (packedPoint P rfl table 667)) + (packedPoint P rfl table 669) + (-(packedPoint P rfl table 668))) ≤ (packedPoint P rfl table 2))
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
  have at509 : packedPoint P rfl table 509=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=509 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (509:ℕ)≠0),dite_eq_right none]
    rfl
  have at510 : packedPoint P rfl table 510=(P.nodeColumn .B ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=510 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (510:ℕ)≠0),dite_eq_right none]
    rfl
  have at511 : packedPoint P rfl table 511=(P.nodeColumn .B ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=511 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (511:ℕ)≠0),dite_eq_right none]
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
  have at517 : packedPoint P rfl table 517=(P.nodeColumn .B ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=517 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (517:ℕ)≠0),dite_eq_right none]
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
  have at145 : packedPoint P rfl table 145=(P.nodeColumn .H ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=145 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (145:ℕ)≠0),dite_eq_right none]
    rfl
  have at146 : packedPoint P rfl table 146=(P.nodeColumn .H ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=146 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (146:ℕ)≠0),dite_eq_right none]
    rfl
  have at147 : packedPoint P rfl table 147=(P.nodeColumn .H ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=147 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (147:ℕ)≠0),dite_eq_right none]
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
  have at156 : packedPoint P rfl table 156=(P.nodeColumn .H ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=156 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (156:ℕ)≠0),dite_eq_right none]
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
  have at328 : packedPoint P rfl table 328=(P.nodeColumn .T ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=328 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (328:ℕ)≠0),dite_eq_right none]
    rfl
  have at329 : packedPoint P rfl table 329=(P.nodeColumn .T ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=329 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (329:ℕ)≠0),dite_eq_right none]
    rfl
  have at312 : packedPoint P rfl table 312=(P.nodeColumn .T ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=312 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (312:ℕ)≠0),dite_eq_right none]
    rfl
  have at330 : packedPoint P rfl table 330=(P.nodeColumn .T ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=330 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (330:ℕ)≠0),dite_eq_right none]
    rfl
  have at331 : packedPoint P rfl table 331=(P.nodeColumn .T ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=331 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (331:ℕ)≠0),dite_eq_right none]
    rfl
  have at333 : packedPoint P rfl table 333=(P.nodeColumn .T ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=333 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (333:ℕ)≠0),dite_eq_right none]
    rfl
  have at336 : packedPoint P rfl table 336=(P.nodeColumn .T ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=336 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (336:ℕ)≠0),dite_eq_right none]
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
  have at2 : packedPoint P rfl table 2=P.scalar 2 := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=2 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (2:ℕ)≠0),dite_eq_right none]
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
  have at32 : packedPoint P rfl table 32=(P.extColumn ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=32 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (32:ℕ)≠0),dite_eq_right none]
    rfl
  have at33 : packedPoint P rfl table 33=(P.extColumn ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=33 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (33:ℕ)≠0),dite_eq_right none]
    rfl
  have at16 : packedPoint P rfl table 16=(P.extColumn ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=16 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (16:ℕ)≠0),dite_eq_right none]
    rfl
  have at34 : packedPoint P rfl table 34=(P.extColumn ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=34 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (34:ℕ)≠0),dite_eq_right none]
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
  have at668 : packedPoint P rfl table 668=((P.originalBig 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=668 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (668:ℕ)≠0),dite_eq_right none]
    rfl
  have at306 : packedPoint P rfl table 306=((P.originalBig 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=306 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (306:ℕ)≠0),dite_eq_right none]
    rfl
  have at489 : packedPoint P rfl table 489=((P.originalBig 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=489 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (489:ℕ)≠0),dite_eq_right none]
    rfl
  have at551 : packedPoint P rfl table 551=((P.originalBucket .largeOrder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=551 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (551:ℕ)≠0),dite_eq_right none]
    rfl
  have at545 : packedPoint P rfl table 545=((P.originalBucket .highPole 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=545 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (545:ℕ)≠0),dite_eq_right none]
    rfl
  have at539 : packedPoint P rfl table 539=((P.originalBucket .remainder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=539 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (539:ℕ)≠0),dite_eq_right none]
    rfl
  have at569 : packedPoint P rfl table 569=((P.originalBucket .largeOrder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=569 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (569:ℕ)≠0),dite_eq_right none]
    rfl
  have at563 : packedPoint P rfl table 563=((P.originalBucket .highPole 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=563 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (563:ℕ)≠0),dite_eq_right none]
    rfl
  have at557 : packedPoint P rfl table 557=((P.originalBucket .remainder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=557 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (557:ℕ)≠0),dite_eq_right none]
    rfl
  have at587 : packedPoint P rfl table 587=((P.originalBucket .largeOrder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=587 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (587:ℕ)≠0),dite_eq_right none]
    rfl
  have at581 : packedPoint P rfl table 581=((P.originalBucket .highPole 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=581 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (581:ℕ)≠0),dite_eq_right none]
    rfl
  have at575 : packedPoint P rfl table 575=((P.originalBucket .remainder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=575 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (575:ℕ)≠0),dite_eq_right none]
    rfl
  have at605 : packedPoint P rfl table 605=((P.originalBucket .largeOrder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=605 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (605:ℕ)≠0),dite_eq_right none]
    rfl
  have at599 : packedPoint P rfl table 599=((P.originalBucket .highPole 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=599 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (599:ℕ)≠0),dite_eq_right none]
    rfl
  have at593 : packedPoint P rfl table 593=((P.originalBucket .remainder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=593 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (593:ℕ)≠0),dite_eq_right none]
    rfl
  have at623 : packedPoint P rfl table 623=((P.originalBucket .largeOrder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=623 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (623:ℕ)≠0),dite_eq_right none]
    rfl
  have at617 : packedPoint P rfl table 617=((P.originalBucket .highPole 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=617 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (617:ℕ)≠0),dite_eq_right none]
    rfl
  have at611 : packedPoint P rfl table 611=((P.originalBucket .remainder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=611 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (611:ℕ)≠0),dite_eq_right none]
    rfl
  have at641 : packedPoint P rfl table 641=((P.originalBucket .largeOrder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=641 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (641:ℕ)≠0),dite_eq_right none]
    rfl
  have at635 : packedPoint P rfl table 635=((P.originalBucket .highPole 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=635 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (635:ℕ)≠0),dite_eq_right none]
    rfl
  have at629 : packedPoint P rfl table 629=((P.originalBucket .remainder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=629 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (629:ℕ)≠0),dite_eq_right none]
    rfl
  have at533 : packedPoint P rfl table 533=((P.originalBucket .largeOrder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=533 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (533:ℕ)≠0),dite_eq_right none]
    rfl
  have at527 : packedPoint P rfl table 527=((P.originalBucket .highPole 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=527 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (527:ℕ)≠0),dite_eq_right none]
    rfl
  have at521 : packedPoint P rfl table 521=((P.originalBucket .remainder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=521 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (521:ℕ)≠0),dite_eq_right none]
    rfl
  have at188 : packedPoint P rfl table 188=((P.originalBucket .largeOrder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=188 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (188:ℕ)≠0),dite_eq_right none]
    rfl
  have at182 : packedPoint P rfl table 182=((P.originalBucket .highPole 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=182 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (182:ℕ)≠0),dite_eq_right none]
    rfl
  have at176 : packedPoint P rfl table 176=((P.originalBucket .remainder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=176 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (176:ℕ)≠0),dite_eq_right none]
    rfl
  have at206 : packedPoint P rfl table 206=((P.originalBucket .largeOrder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=206 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (206:ℕ)≠0),dite_eq_right none]
    rfl
  have at200 : packedPoint P rfl table 200=((P.originalBucket .highPole 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=200 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (200:ℕ)≠0),dite_eq_right none]
    rfl
  have at194 : packedPoint P rfl table 194=((P.originalBucket .remainder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=194 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (194:ℕ)≠0),dite_eq_right none]
    rfl
  have at170 : packedPoint P rfl table 170=((P.originalBucket .largeOrder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=170 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (170:ℕ)≠0),dite_eq_right none]
    rfl
  have at164 : packedPoint P rfl table 164=((P.originalBucket .highPole 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=164 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (164:ℕ)≠0),dite_eq_right none]
    rfl
  have at158 : packedPoint P rfl table 158=((P.originalBucket .remainder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=158 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (158:ℕ)≠0),dite_eq_right none]
    rfl
  have at224 : packedPoint P rfl table 224=((P.originalBucket .largeOrder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=224 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (224:ℕ)≠0),dite_eq_right none]
    rfl
  have at218 : packedPoint P rfl table 218=((P.originalBucket .highPole 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=218 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (218:ℕ)≠0),dite_eq_right none]
    rfl
  have at212 : packedPoint P rfl table 212=((P.originalBucket .remainder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=212 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (212:ℕ)≠0),dite_eq_right none]
    rfl
  have at242 : packedPoint P rfl table 242=((P.originalBucket .largeOrder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=242 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (242:ℕ)≠0),dite_eq_right none]
    rfl
  have at236 : packedPoint P rfl table 236=((P.originalBucket .highPole 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=236 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (236:ℕ)≠0),dite_eq_right none]
    rfl
  have at230 : packedPoint P rfl table 230=((P.originalBucket .remainder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=230 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (230:ℕ)≠0),dite_eq_right none]
    rfl
  have at260 : packedPoint P rfl table 260=((P.originalBucket .largeOrder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=260 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (260:ℕ)≠0),dite_eq_right none]
    rfl
  have at254 : packedPoint P rfl table 254=((P.originalBucket .highPole 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=254 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (254:ℕ)≠0),dite_eq_right none]
    rfl
  have at248 : packedPoint P rfl table 248=((P.originalBucket .remainder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=248 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (248:ℕ)≠0),dite_eq_right none]
    rfl
  have at278 : packedPoint P rfl table 278=((P.originalBucket .largeOrder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=278 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (278:ℕ)≠0),dite_eq_right none]
    rfl
  have at272 : packedPoint P rfl table 272=((P.originalBucket .highPole 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=272 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (272:ℕ)≠0),dite_eq_right none]
    rfl
  have at266 : packedPoint P rfl table 266=((P.originalBucket .remainder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=266 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (266:ℕ)≠0),dite_eq_right none]
    rfl
  have at370 : packedPoint P rfl table 370=((P.originalBucket .largeOrder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=370 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (370:ℕ)≠0),dite_eq_right none]
    rfl
  have at364 : packedPoint P rfl table 364=((P.originalBucket .highPole 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=364 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (364:ℕ)≠0),dite_eq_right none]
    rfl
  have at358 : packedPoint P rfl table 358=((P.originalBucket .remainder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=358 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (358:ℕ)≠0),dite_eq_right none]
    rfl
  have at388 : packedPoint P rfl table 388=((P.originalBucket .largeOrder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=388 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (388:ℕ)≠0),dite_eq_right none]
    rfl
  have at382 : packedPoint P rfl table 382=((P.originalBucket .highPole 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=382 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (382:ℕ)≠0),dite_eq_right none]
    rfl
  have at376 : packedPoint P rfl table 376=((P.originalBucket .remainder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=376 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (376:ℕ)≠0),dite_eq_right none]
    rfl
  have at352 : packedPoint P rfl table 352=((P.originalBucket .largeOrder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=352 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (352:ℕ)≠0),dite_eq_right none]
    rfl
  have at346 : packedPoint P rfl table 346=((P.originalBucket .highPole 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=346 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (346:ℕ)≠0),dite_eq_right none]
    rfl
  have at340 : packedPoint P rfl table 340=((P.originalBucket .remainder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=340 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (340:ℕ)≠0),dite_eq_right none]
    rfl
  have at406 : packedPoint P rfl table 406=((P.originalBucket .largeOrder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=406 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (406:ℕ)≠0),dite_eq_right none]
    rfl
  have at400 : packedPoint P rfl table 400=((P.originalBucket .highPole 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=400 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (400:ℕ)≠0),dite_eq_right none]
    rfl
  have at394 : packedPoint P rfl table 394=((P.originalBucket .remainder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=394 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (394:ℕ)≠0),dite_eq_right none]
    rfl
  have at424 : packedPoint P rfl table 424=((P.originalBucket .largeOrder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=424 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (424:ℕ)≠0),dite_eq_right none]
    rfl
  have at418 : packedPoint P rfl table 418=((P.originalBucket .highPole 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=418 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (418:ℕ)≠0),dite_eq_right none]
    rfl
  have at412 : packedPoint P rfl table 412=((P.originalBucket .remainder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=412 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (412:ℕ)≠0),dite_eq_right none]
    rfl
  have at442 : packedPoint P rfl table 442=((P.originalBucket .largeOrder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=442 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (442:ℕ)≠0),dite_eq_right none]
    rfl
  have at436 : packedPoint P rfl table 436=((P.originalBucket .highPole 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=436 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (436:ℕ)≠0),dite_eq_right none]
    rfl
  have at430 : packedPoint P rfl table 430=((P.originalBucket .remainder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=430 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (430:ℕ)≠0),dite_eq_right none]
    rfl
  have at460 : packedPoint P rfl table 460=((P.originalBucket .largeOrder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=460 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (460:ℕ)≠0),dite_eq_right none]
    rfl
  have at454 : packedPoint P rfl table 454=((P.originalBucket .highPole 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=454 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (454:ℕ)≠0),dite_eq_right none]
    rfl
  have at448 : packedPoint P rfl table 448=((P.originalBucket .remainder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=448 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (448:ℕ)≠0),dite_eq_right none]
    rfl
  have at132 : packedPoint P rfl table 132=(P.exteriorBig.count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=132 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (132:ℕ)≠0),dite_eq_right none]
    rfl
  have at56 : packedPoint P rfl table 56=((P.exteriorBucket .largeOrder 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=56 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (56:ℕ)≠0),dite_eq_right none]
    rfl
  have at74 : packedPoint P rfl table 74=((P.exteriorBucket .largeOrder 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=74 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (74:ℕ)≠0),dite_eq_right none]
    rfl
  have at92 : packedPoint P rfl table 92=((P.exteriorBucket .largeOrder 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=92 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (92:ℕ)≠0),dite_eq_right none]
    rfl
  have at50 : packedPoint P rfl table 50=((P.exteriorBucket .highPole 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=50 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (50:ℕ)≠0),dite_eq_right none]
    rfl
  have at68 : packedPoint P rfl table 68=((P.exteriorBucket .highPole 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=68 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (68:ℕ)≠0),dite_eq_right none]
    rfl
  have at86 : packedPoint P rfl table 86=((P.exteriorBucket .highPole 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=86 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (86:ℕ)≠0),dite_eq_right none]
    rfl
  have at44 : packedPoint P rfl table 44=((P.exteriorBucket .remainder 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=44 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (44:ℕ)≠0),dite_eq_right none]
    rfl
  have at62 : packedPoint P rfl table 62=((P.exteriorBucket .remainder 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=62 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (62:ℕ)≠0),dite_eq_right none]
    rfl
  have at80 : packedPoint P rfl table 80=((P.exteriorBucket .remainder 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=80 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (80:ℕ)≠0),dite_eq_right none]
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
  have at669 : packedPoint P rfl table 669=((P.originalBig 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=669 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (669:ℕ)≠0),dite_eq_right none]
    rfl
  have at307 : packedPoint P rfl table 307=((P.originalBig 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=307 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (307:ℕ)≠0),dite_eq_right none]
    rfl
  have at490 : packedPoint P rfl table 490=((P.originalBig 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=490 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (490:ℕ)≠0),dite_eq_right none]
    rfl
  have at553 : packedPoint P rfl table 553=((P.originalBucket .largeOrder 2 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=553 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (553:ℕ)≠0),dite_eq_right none]
    rfl
  have at547 : packedPoint P rfl table 547=((P.originalBucket .highPole 2 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=547 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (547:ℕ)≠0),dite_eq_right none]
    rfl
  have at541 : packedPoint P rfl table 541=((P.originalBucket .remainder 2 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=541 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (541:ℕ)≠0),dite_eq_right none]
    rfl
  have at571 : packedPoint P rfl table 571=((P.originalBucket .largeOrder 2 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=571 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (571:ℕ)≠0),dite_eq_right none]
    rfl
  have at565 : packedPoint P rfl table 565=((P.originalBucket .highPole 2 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=565 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (565:ℕ)≠0),dite_eq_right none]
    rfl
  have at559 : packedPoint P rfl table 559=((P.originalBucket .remainder 2 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=559 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (559:ℕ)≠0),dite_eq_right none]
    rfl
  have at589 : packedPoint P rfl table 589=((P.originalBucket .largeOrder 2 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=589 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (589:ℕ)≠0),dite_eq_right none]
    rfl
  have at583 : packedPoint P rfl table 583=((P.originalBucket .highPole 2 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=583 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (583:ℕ)≠0),dite_eq_right none]
    rfl
  have at577 : packedPoint P rfl table 577=((P.originalBucket .remainder 2 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=577 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (577:ℕ)≠0),dite_eq_right none]
    rfl
  have at607 : packedPoint P rfl table 607=((P.originalBucket .largeOrder 2 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=607 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (607:ℕ)≠0),dite_eq_right none]
    rfl
  have at601 : packedPoint P rfl table 601=((P.originalBucket .highPole 2 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=601 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (601:ℕ)≠0),dite_eq_right none]
    rfl
  have at595 : packedPoint P rfl table 595=((P.originalBucket .remainder 2 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=595 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (595:ℕ)≠0),dite_eq_right none]
    rfl
  have at625 : packedPoint P rfl table 625=((P.originalBucket .largeOrder 2 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=625 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (625:ℕ)≠0),dite_eq_right none]
    rfl
  have at619 : packedPoint P rfl table 619=((P.originalBucket .highPole 2 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=619 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (619:ℕ)≠0),dite_eq_right none]
    rfl
  have at613 : packedPoint P rfl table 613=((P.originalBucket .remainder 2 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=613 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (613:ℕ)≠0),dite_eq_right none]
    rfl
  have at643 : packedPoint P rfl table 643=((P.originalBucket .largeOrder 2 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=643 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (643:ℕ)≠0),dite_eq_right none]
    rfl
  have at637 : packedPoint P rfl table 637=((P.originalBucket .highPole 2 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=637 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (637:ℕ)≠0),dite_eq_right none]
    rfl
  have at631 : packedPoint P rfl table 631=((P.originalBucket .remainder 2 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=631 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (631:ℕ)≠0),dite_eq_right none]
    rfl
  have at535 : packedPoint P rfl table 535=((P.originalBucket .largeOrder 2 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=535 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (535:ℕ)≠0),dite_eq_right none]
    rfl
  have at529 : packedPoint P rfl table 529=((P.originalBucket .highPole 2 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=529 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (529:ℕ)≠0),dite_eq_right none]
    rfl
  have at523 : packedPoint P rfl table 523=((P.originalBucket .remainder 2 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=523 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (523:ℕ)≠0),dite_eq_right none]
    rfl
  have at190 : packedPoint P rfl table 190=((P.originalBucket .largeOrder 0 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=190 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (190:ℕ)≠0),dite_eq_right none]
    rfl
  have at184 : packedPoint P rfl table 184=((P.originalBucket .highPole 0 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=184 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (184:ℕ)≠0),dite_eq_right none]
    rfl
  have at178 : packedPoint P rfl table 178=((P.originalBucket .remainder 0 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=178 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (178:ℕ)≠0),dite_eq_right none]
    rfl
  have at208 : packedPoint P rfl table 208=((P.originalBucket .largeOrder 0 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=208 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (208:ℕ)≠0),dite_eq_right none]
    rfl
  have at202 : packedPoint P rfl table 202=((P.originalBucket .highPole 0 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=202 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (202:ℕ)≠0),dite_eq_right none]
    rfl
  have at196 : packedPoint P rfl table 196=((P.originalBucket .remainder 0 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=196 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (196:ℕ)≠0),dite_eq_right none]
    rfl
  have at172 : packedPoint P rfl table 172=((P.originalBucket .largeOrder 0 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=172 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (172:ℕ)≠0),dite_eq_right none]
    rfl
  have at166 : packedPoint P rfl table 166=((P.originalBucket .highPole 0 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=166 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (166:ℕ)≠0),dite_eq_right none]
    rfl
  have at160 : packedPoint P rfl table 160=((P.originalBucket .remainder 0 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=160 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (160:ℕ)≠0),dite_eq_right none]
    rfl
  have at226 : packedPoint P rfl table 226=((P.originalBucket .largeOrder 0 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=226 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (226:ℕ)≠0),dite_eq_right none]
    rfl
  have at220 : packedPoint P rfl table 220=((P.originalBucket .highPole 0 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=220 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (220:ℕ)≠0),dite_eq_right none]
    rfl
  have at214 : packedPoint P rfl table 214=((P.originalBucket .remainder 0 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=214 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (214:ℕ)≠0),dite_eq_right none]
    rfl
  have at244 : packedPoint P rfl table 244=((P.originalBucket .largeOrder 0 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=244 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (244:ℕ)≠0),dite_eq_right none]
    rfl
  have at238 : packedPoint P rfl table 238=((P.originalBucket .highPole 0 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=238 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (238:ℕ)≠0),dite_eq_right none]
    rfl
  have at232 : packedPoint P rfl table 232=((P.originalBucket .remainder 0 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=232 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (232:ℕ)≠0),dite_eq_right none]
    rfl
  have at262 : packedPoint P rfl table 262=((P.originalBucket .largeOrder 0 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=262 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (262:ℕ)≠0),dite_eq_right none]
    rfl
  have at256 : packedPoint P rfl table 256=((P.originalBucket .highPole 0 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=256 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (256:ℕ)≠0),dite_eq_right none]
    rfl
  have at250 : packedPoint P rfl table 250=((P.originalBucket .remainder 0 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=250 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (250:ℕ)≠0),dite_eq_right none]
    rfl
  have at280 : packedPoint P rfl table 280=((P.originalBucket .largeOrder 0 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=280 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (280:ℕ)≠0),dite_eq_right none]
    rfl
  have at274 : packedPoint P rfl table 274=((P.originalBucket .highPole 0 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=274 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (274:ℕ)≠0),dite_eq_right none]
    rfl
  have at268 : packedPoint P rfl table 268=((P.originalBucket .remainder 0 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=268 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (268:ℕ)≠0),dite_eq_right none]
    rfl
  have at372 : packedPoint P rfl table 372=((P.originalBucket .largeOrder 1 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=372 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (372:ℕ)≠0),dite_eq_right none]
    rfl
  have at366 : packedPoint P rfl table 366=((P.originalBucket .highPole 1 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=366 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (366:ℕ)≠0),dite_eq_right none]
    rfl
  have at360 : packedPoint P rfl table 360=((P.originalBucket .remainder 1 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=360 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (360:ℕ)≠0),dite_eq_right none]
    rfl
  have at390 : packedPoint P rfl table 390=((P.originalBucket .largeOrder 1 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=390 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (390:ℕ)≠0),dite_eq_right none]
    rfl
  have at384 : packedPoint P rfl table 384=((P.originalBucket .highPole 1 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=384 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (384:ℕ)≠0),dite_eq_right none]
    rfl
  have at378 : packedPoint P rfl table 378=((P.originalBucket .remainder 1 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=378 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (378:ℕ)≠0),dite_eq_right none]
    rfl
  have at354 : packedPoint P rfl table 354=((P.originalBucket .largeOrder 1 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=354 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (354:ℕ)≠0),dite_eq_right none]
    rfl
  have at348 : packedPoint P rfl table 348=((P.originalBucket .highPole 1 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=348 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (348:ℕ)≠0),dite_eq_right none]
    rfl
  have at342 : packedPoint P rfl table 342=((P.originalBucket .remainder 1 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=342 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (342:ℕ)≠0),dite_eq_right none]
    rfl
  have at408 : packedPoint P rfl table 408=((P.originalBucket .largeOrder 1 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=408 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (408:ℕ)≠0),dite_eq_right none]
    rfl
  have at402 : packedPoint P rfl table 402=((P.originalBucket .highPole 1 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=402 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (402:ℕ)≠0),dite_eq_right none]
    rfl
  have at396 : packedPoint P rfl table 396=((P.originalBucket .remainder 1 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=396 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (396:ℕ)≠0),dite_eq_right none]
    rfl
  have at426 : packedPoint P rfl table 426=((P.originalBucket .largeOrder 1 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=426 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (426:ℕ)≠0),dite_eq_right none]
    rfl
  have at420 : packedPoint P rfl table 420=((P.originalBucket .highPole 1 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=420 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (420:ℕ)≠0),dite_eq_right none]
    rfl
  have at414 : packedPoint P rfl table 414=((P.originalBucket .remainder 1 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=414 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (414:ℕ)≠0),dite_eq_right none]
    rfl
  have at444 : packedPoint P rfl table 444=((P.originalBucket .largeOrder 1 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=444 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (444:ℕ)≠0),dite_eq_right none]
    rfl
  have at438 : packedPoint P rfl table 438=((P.originalBucket .highPole 1 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=438 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (438:ℕ)≠0),dite_eq_right none]
    rfl
  have at432 : packedPoint P rfl table 432=((P.originalBucket .remainder 1 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=432 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (432:ℕ)≠0),dite_eq_right none]
    rfl
  have at462 : packedPoint P rfl table 462=((P.originalBucket .largeOrder 1 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=462 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (462:ℕ)≠0),dite_eq_right none]
    rfl
  have at456 : packedPoint P rfl table 456=((P.originalBucket .highPole 1 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=456 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (456:ℕ)≠0),dite_eq_right none]
    rfl
  have at450 : packedPoint P rfl table 450=((P.originalBucket .remainder 1 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=450 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (450:ℕ)≠0),dite_eq_right none]
    rfl
  have at129 : packedPoint P rfl table 129=(P.exteriorBig.leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=129 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (129:ℕ)≠0),dite_eq_right none]
    rfl
  have at57 : packedPoint P rfl table 57=((P.exteriorBucket .largeOrder 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=57 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (57:ℕ)≠0),dite_eq_right none]
    rfl
  have at75 : packedPoint P rfl table 75=((P.exteriorBucket .largeOrder 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=75 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (75:ℕ)≠0),dite_eq_right none]
    rfl
  have at93 : packedPoint P rfl table 93=((P.exteriorBucket .largeOrder 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=93 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (93:ℕ)≠0),dite_eq_right none]
    rfl
  have at51 : packedPoint P rfl table 51=((P.exteriorBucket .highPole 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=51 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (51:ℕ)≠0),dite_eq_right none]
    rfl
  have at69 : packedPoint P rfl table 69=((P.exteriorBucket .highPole 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=69 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (69:ℕ)≠0),dite_eq_right none]
    rfl
  have at87 : packedPoint P rfl table 87=((P.exteriorBucket .highPole 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=87 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (87:ℕ)≠0),dite_eq_right none]
    rfl
  have at45 : packedPoint P rfl table 45=((P.exteriorBucket .remainder 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=45 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (45:ℕ)≠0),dite_eq_right none]
    rfl
  have at63 : packedPoint P rfl table 63=((P.exteriorBucket .remainder 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=63 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (63:ℕ)≠0),dite_eq_right none]
    rfl
  have at81 : packedPoint P rfl table 81=((P.exteriorBucket .remainder 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=81 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (81:ℕ)≠0),dite_eq_right none]
    rfl
  have at682 : packedPoint P rfl table 682=P.scalar 682 := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=682 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (682:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at494,at495,at504,at505,at506,at507,at508,at509,at510,at511,at496,at514,at517,at520,at497,at498,at499,at500,at501,at502,at503,at133,at134,at143,at144,at145,at146,at147,at148,at149,at150,at135,at153,at156,at136,at137,at138,at139,at140,at141,at142,at310,at311,at320,at321,at322,at323,at324,at325,at326,at327,at328,at329,at312,at330,at331,at333,at336,at339,at313,at314,at315,at316,at317,at318,at319,at648,at657,at658,at659,at660,at661,at662,at663,at664,at665,at666,at649,at667,at650,at651,at652,at653,at654,at655,at656,at284,at285,at294,at295,at296,at297,at298,at299,at300,at301,at302,at303,at286,at304,at305,at287,at288,at289,at290,at291,at292,at293,at466,at467,at476,at477,at478,at479,at480,at481,at482,at483,at484,at485,at468,at486,at487,at488,at469,at470,at471,at472,at473,at474,at475,at2,at14,at15,at24,at25,at26,at27,at28,at29,at30,at31,at32,at33,at16,at34,at35,at36,at37,at17,at18,at19,at20,at21,at22,at23,at668,at306,at489,at551,at545,at539,at569,at563,at557,at587,at581,at575,at605,at599,at593,at623,at617,at611,at641,at635,at629,at533,at527,at521,at188,at182,at176,at206,at200,at194,at170,at164,at158,at224,at218,at212,at242,at236,at230,at260,at254,at248,at278,at272,at266,at370,at364,at358,at388,at382,at376,at352,at346,at340,at406,at400,at394,at424,at418,at412,at442,at436,at430,at460,at454,at448,at132,at56,at74,at92,at50,at68,at86,at44,at62,at80,at97,at98,at107,at108,at109,at110,at111,at112,at113,at114,at115,at116,at99,at117,at118,at119,at120,at121,at122,at123,at124,at125,at126,at100,at127,at128,at101,at102,at103,at104,at105,at106,at669,at307,at490,at553,at547,at541,at571,at565,at559,at589,at583,at577,at607,at601,at595,at625,at619,at613,at643,at637,at631,at535,at529,at523,at190,at184,at178,at208,at202,at196,at172,at166,at160,at226,at220,at214,at244,at238,at232,at262,at256,at250,at280,at274,at268,at372,at366,at360,at390,at384,at378,at354,at348,at342,at408,at402,at396,at426,at420,at414,at444,at438,at432,at462,at456,at450,at129,at57,at75,at93,at51,at69,at87,at45,at63,at81,at682]
  simp only [packedExcess,packedOriginalCost,packedOriginalCount,packedExteriorFold,packedOriginalFold,
    packedPoleLeading,packedPoleR,packedPoleEven,packedEligibleHigh] at budget
  rw [sumOriginalKinds P (fun c => PositiveLedger.evenOrder c.leading)] at budget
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
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,j0PaletteLeading0,j0PaletteLeading1,j0PaletteLeading2,j0PaletteLeading3,j0PaletteLeading4,j0PaletteLeading5,j0PaletteLeading6,j0PaletteLeading7,j0PaletteLeading8,j0PaletteLeading9,j0PaletteLeading10,j0PaletteLeading11,j0PaletteLeading12,j0PaletteLeading13,j0PaletteLeading14,j0PaletteLeading15,j0PaletteLeading16,j0PaletteLeading17,j0PaletteLeading18,j0PaletteLeading19,j0PaletteLeading20,j0PaletteLeading21,j0PaletteLeading22,j0PaletteLeading23,j0PaletteLeading24,j0PaletteLeading25,j0PaletteLeading26,j0PaletteLeading27,j0PaletteLeading28,j0PaletteLeading29,j0PaletteLeading30,j0PaletteLeading31,j0PaletteLeading32,j0PaletteLeading33,j0PaletteLeading34,j0PaletteLeading35,j0PaletteLeading36,j0PaletteLeading37,j0PaletteLeading38,j0PaletteLeading39,j0PaletteLeading40,j0PaletteLeading41,j0PaletteLeading42,j0PaletteLeading43,j0PaletteLeading44,j0PaletteLeading45,j0PaletteLeading46,j0PaletteLeading47,j0PaletteLeading48,j0PaletteLeading49,j0PaletteLeading50,j0PaletteLeading51,j0PaletteLeading52,j0PaletteLeading53,j0PaletteLeading54,j0PaletteLeading55,j0PaletteLeading56,j0PaletteLeading57,j0PaletteLeading58,j0PaletteLeading59,j0PaletteLeading60,j0PaletteLeading61,j0PaletteLeading62,j0PaletteLeading63,j0PaletteLeading64,j0PaletteLeading65,j0PaletteLeading66,j0PaletteLeading67,j0PaletteLeading68,j0PaletteLeading69,j0PaletteLeading70,j0PaletteLeading71,j0PaletteLeading72,j0PaletteLeading73,j0PaletteLeading74,j0PaletteLeading75,j0PaletteLeading76,j0PaletteLeading77,j0PaletteLeading78,j0PaletteLeading79,j0PaletteLeading80,j0PaletteLeading81,j0PaletteLeading82,j0PaletteLeading83,j0PaletteLeading84,j0PaletteLeading85,j0PaletteLeading86,j0PaletteLeading87,j0PaletteLeading88,j0PaletteLeading89,j0PaletteLeading90,j0PaletteLeading91,j0PaletteLeading92,j0PaletteLeading93,j0PaletteLeading94,j0PaletteLeading95,j0PaletteLeading96,j0PaletteLeading97] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1
