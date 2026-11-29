import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel3Wide249
set_option Elab.async false

-- merged module BetaKernelPositiveModel3Wide257
section Merged_BetaKernelPositiveModel3Wide257
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3
open BetaKernelPositiveModel3Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide257 (x : ℕ→ℚ) (one : x 0=1) (h : ((x 11) = (((-3 : ℚ) * (x 13)) + ((-3 : ℚ) * (x 14)) + ((-3 : ℚ) * (x 15)) + ((-3 : ℚ) * (x 16)) + ((-3 : ℚ) * (x 17)) + ((-3 : ℚ) * (x 18)) + ((-3 : ℚ) * (x 19)) + ((-3 : ℚ) * (x 20)) + ((-3 : ℚ) * (x 21)) + ((-3 : ℚ) * (x 22)) + ((-3 : ℚ) * (x 23)) + ((-3 : ℚ) * (x 24)) + ((-2 : ℚ) * (x 25)) + ((-2 : ℚ) * (x 26)) + ((-2 : ℚ) * (x 27)) + ((-2 : ℚ) * (x 28)) + ((-2 : ℚ) * (x 29)) + ((-2 : ℚ) * (x 30)) + ((-2 : ℚ) * (x 31)) + ((-2 : ℚ) * (x 32)) + ((-2 : ℚ) * (x 33)) + ((-2 : ℚ) * (x 34)) + ((-2 : ℚ) * (x 35)) + ((-1 : ℚ) * (x 36)) + ((-1 : ℚ) * (x 37)) + ((-1 : ℚ) * (x 38)) + ((-1 : ℚ) * (x 39)) + ((-1 : ℚ) * (x 40)) + ((-1 : ℚ) * (x 41)) + ((-1 : ℚ) * (x 42)) + ((-1 : ℚ) * (x 43)) + ((-1 : ℚ) * (x 44)) + ((-1 : ℚ) * (x 45)) + ((-1 : ℚ) * (x 46)) + (x 56) + (x 57) + (x 58) + (x 59) + (x 60) + (x 61) + (x 62) + (x 63) + (x 64) + ((2 : ℚ) * (x 65)) + ((2 : ℚ) * (x 66)) + ((2 : ℚ) * (x 67)) + ((2 : ℚ) * (x 68)) + ((2 : ℚ) * (x 69)) + ((2 : ℚ) * (x 70)) + ((3 : ℚ) * (x 71)) + ((3 : ℚ) * (x 72)) + ((3 : ℚ) * (x 73)) + ((3 : ℚ) * (x 74)) + ((3 : ℚ) * (x 75)) + ((3 : ℚ) * (x 76)) + ((4 : ℚ) * (x 77)) + ((4 : ℚ) * (x 78)) + ((4 : ℚ) * (x 79)) + ((4 : ℚ) * (x 80)) + ((5 : ℚ) * (x 81)) + ((5 : ℚ) * (x 82)) + ((5 : ℚ) * (x 83)) + ((5 : ℚ) * (x 84)) + ((6 : ℚ) * (x 85)) + ((7 : ℚ) * (x 86)) + ((7 : ℚ) * (x 87)) + ((7 : ℚ) * (x 88)) + ((8 : ℚ) * (x 89)) + ((9 : ℚ) * (x 90)) + ((10 : ℚ) * (x 91)) + ((11 : ℚ) * (x 92)) + ((12 : ℚ) * (x 93)) + (x 99) + (x 105) + (x 111) + (x 117) + (x 123) + (x 129) + (x 135) + (x 141) + (x 147) + ((-2 : ℚ) * (x 184)) + ((-2 : ℚ) * (x 185)) + ((-2 : ℚ) * (x 186)) + ((-2 : ℚ) * (x 187)) + ((-2 : ℚ) * (x 188)) + ((-2 : ℚ) * (x 189)) + ((-2 : ℚ) * (x 190)) + ((-2 : ℚ) * (x 191)) + ((-2 : ℚ) * (x 192)) + ((-2 : ℚ) * (x 193)) + ((-2 : ℚ) * (x 194)) + ((-2 : ℚ) * (x 195)) + ((-1 : ℚ) * (x 196)) + ((-1 : ℚ) * (x 197)) + ((-1 : ℚ) * (x 198)) + ((-1 : ℚ) * (x 199)) + ((-1 : ℚ) * (x 200)) + ((-1 : ℚ) * (x 201)) + ((-1 : ℚ) * (x 202)) + ((-1 : ℚ) * (x 203)) + ((-1 : ℚ) * (x 204)) + ((-1 : ℚ) * (x 205)) + (x 215) + (x 216) + (x 217) + (x 218) + (x 219) + (x 220) + (x 221) + (x 222) + ((2 : ℚ) * (x 223)) + ((2 : ℚ) * (x 224)) + ((2 : ℚ) * (x 225)) + ((2 : ℚ) * (x 226)) + ((2 : ℚ) * (x 227)) + ((2 : ℚ) * (x 228)) + ((2 : ℚ) * (x 229)) + ((3 : ℚ) * (x 230)) + ((3 : ℚ) * (x 231)) + ((3 : ℚ) * (x 232)) + ((3 : ℚ) * (x 233)) + ((3 : ℚ) * (x 234)) + ((4 : ℚ) * (x 235)) + ((4 : ℚ) * (x 236)) + ((4 : ℚ) * (x 237)) + ((4 : ℚ) * (x 238)) + ((5 : ℚ) * (x 239)) + ((5 : ℚ) * (x 240)) + ((5 : ℚ) * (x 241)) + ((6 : ℚ) * (x 242)) + ((6 : ℚ) * (x 243)) + ((7 : ℚ) * (x 244)) + ((8 : ℚ) * (x 245)) + ((9 : ℚ) * (x 246)) + ((9 : ℚ) * (x 247)) + ((10 : ℚ) * (x 248)) + ((11 : ℚ) * (x 249)) + ((11 : ℚ) * (x 250)) + ((12 : ℚ) * (x 251)) + (x 257) + (x 263) + (x 269) + (x 275) + (x 281) + (x 287) + (x 293) + (x 299) + (x 305) + (x 311) + (x 317) + (x 323) + (x 329) + (x 335) + (x 341) + (x 347) + (x 353) + (x 359) + (x 365) + (x 371) + (x 377) + ((-3 : ℚ) * (x 404)) + ((-3 : ℚ) * (x 405)) + ((-3 : ℚ) * (x 406)) + ((-3 : ℚ) * (x 407)) + ((-3 : ℚ) * (x 408)) + ((-3 : ℚ) * (x 409)) + ((-3 : ℚ) * (x 410)) + ((-3 : ℚ) * (x 411)) + ((-3 : ℚ) * (x 412)) + ((-3 : ℚ) * (x 413)) + ((-3 : ℚ) * (x 414)) + ((-3 : ℚ) * (x 415)) + ((-2 : ℚ) * (x 416)) + ((-2 : ℚ) * (x 417)) + ((-2 : ℚ) * (x 418)) + ((-2 : ℚ) * (x 419)) + ((-2 : ℚ) * (x 420)) + ((-2 : ℚ) * (x 421)) + ((-2 : ℚ) * (x 422)) + ((-2 : ℚ) * (x 423)) + ((-2 : ℚ) * (x 424)) + ((-2 : ℚ) * (x 425)) + ((-1 : ℚ) * (x 426)) + ((-1 : ℚ) * (x 427)) + ((-1 : ℚ) * (x 428)) + ((-1 : ℚ) * (x 429)) + ((-1 : ℚ) * (x 430)) + ((-1 : ℚ) * (x 431)) + ((-1 : ℚ) * (x 432)) + ((-1 : ℚ) * (x 433)) + ((-1 : ℚ) * (x 434)) + ((-1 : ℚ) * (x 435)) + (x 444) + (x 445) + (x 446) + (x 447) + (x 448) + (x 449) + (x 450) + ((2 : ℚ) * (x 451)) + ((2 : ℚ) * (x 452)) + ((2 : ℚ) * (x 453)) + ((2 : ℚ) * (x 454)) + ((2 : ℚ) * (x 455)) + ((3 : ℚ) * (x 456)) + ((3 : ℚ) * (x 457)) + ((3 : ℚ) * (x 458)) + ((3 : ℚ) * (x 459)) + ((3 : ℚ) * (x 460)) + ((4 : ℚ) * (x 461)) + ((4 : ℚ) * (x 462)) + ((4 : ℚ) * (x 463)) + ((5 : ℚ) * (x 464)) + ((5 : ℚ) * (x 465)) + ((6 : ℚ) * (x 466)) + ((7 : ℚ) * (x 467)) + ((8 : ℚ) * (x 468)) + ((8 : ℚ) * (x 469)) + ((9 : ℚ) * (x 470)) + ((10 : ℚ) * (x 471)) + ((10 : ℚ) * (x 472)) + ((11 : ℚ) * (x 473)) + ((12 : ℚ) * (x 474)) + ((12 : ℚ) * (x 475)) + (x 481) + (x 487) + (x 493) + (x 499) + (x 505) + (x 511) + (x 517) + (x 523) + (x 529) + (x 535) + (x 541) + (x 547) + (x 553) + (x 559) + (x 565) + (x 571) + (x 577) + (x 583) + (x 589) + (x 595) + (x 601) + ((-3 : ℚ) * (x 630)) + ((-3 : ℚ) * (x 631)) + ((-3 : ℚ) * (x 632)) + ((-3 : ℚ) * (x 633)) + ((-3 : ℚ) * (x 634)) + ((-3 : ℚ) * (x 635)) + ((-3 : ℚ) * (x 636)) + ((-3 : ℚ) * (x 637)) + ((-3 : ℚ) * (x 638)) + ((-3 : ℚ) * (x 639)) + ((-3 : ℚ) * (x 640)) + ((-3 : ℚ) * (x 641)) + ((-2 : ℚ) * (x 642)) + ((-2 : ℚ) * (x 643)) + ((-2 : ℚ) * (x 644)) + ((-2 : ℚ) * (x 645)) + ((-2 : ℚ) * (x 646)) + ((-2 : ℚ) * (x 647)) + ((-2 : ℚ) * (x 648)) + ((-2 : ℚ) * (x 649)) + ((-2 : ℚ) * (x 650)) + ((-2 : ℚ) * (x 651)) + ((-1 : ℚ) * (x 652)) + ((-1 : ℚ) * (x 653)) + ((-1 : ℚ) * (x 654)) + ((-1 : ℚ) * (x 655)) + ((-1 : ℚ) * (x 656)) + ((-1 : ℚ) * (x 657)) + ((-1 : ℚ) * (x 658)) + ((-1 : ℚ) * (x 659)) + ((-1 : ℚ) * (x 660)) + (x 669) + (x 670) + (x 671) + (x 672) + (x 673) + (x 674) + (x 675) + ((2 : ℚ) * (x 676)) + ((2 : ℚ) * (x 677)) + ((2 : ℚ) * (x 678)) + ((2 : ℚ) * (x 679)) + ((2 : ℚ) * (x 680)) + ((3 : ℚ) * (x 681)) + ((3 : ℚ) * (x 682)) + ((3 : ℚ) * (x 683)) + ((3 : ℚ) * (x 684)) + ((4 : ℚ) * (x 685)) + ((4 : ℚ) * (x 686)) + ((4 : ℚ) * (x 687)) + ((5 : ℚ) * (x 688)) + ((5 : ℚ) * (x 689)) + ((6 : ℚ) * (x 690)) + ((7 : ℚ) * (x 691)) + ((8 : ℚ) * (x 692)) + ((8 : ℚ) * (x 693)) + ((9 : ℚ) * (x 694)) + ((10 : ℚ) * (x 695)) + ((10 : ℚ) * (x 696)) + ((11 : ℚ) * (x 697)) + ((12 : ℚ) * (x 698)) + ((12 : ℚ) * (x 699)) + (x 705) + (x 711) + (x 717) + (x 723) + (x 729) + (x 735) + (x 741) + (x 747) + (x 753) + (x 759) + (x 765) + (x 771) + (x 777) + (x 783) + (x 789) + (x 795) + (x 801) + (x 807) + (x 813) + (x 819) + (x 825) + (x 8) + ((-1 : ℚ) * (x 148)) + ((-1 : ℚ) * (x 149)) + ((-1 : ℚ) * (x 150)) + ((-2 : ℚ) * (x 151)) + ((-2 : ℚ) * (x 152)) + ((-2 : ℚ) * (x 153)) + ((-3 : ℚ) * (x 154)) + ((-3 : ℚ) * (x 155)) + ((-3 : ℚ) * (x 156)) + ((-4 : ℚ) * (x 157)) + ((-4 : ℚ) * (x 158)) + ((-5 : ℚ) * (x 159)) + ((-5 : ℚ) * (x 160)) + ((-5 : ℚ) * (x 161)) + ((-6 : ℚ) * (x 162)) + ((-6 : ℚ) * (x 163)) + ((-7 : ℚ) * (x 164)) + ((-7 : ℚ) * (x 165)) + ((-7 : ℚ) * (x 166)) + ((-8 : ℚ) * (x 167)) + ((-8 : ℚ) * (x 168)) + ((-9 : ℚ) * (x 169)) + ((-9 : ℚ) * (x 170)) + ((-9 : ℚ) * (x 171)) + ((-10 : ℚ) * (x 172)) + ((-10 : ℚ) * (x 173)) + ((-10 : ℚ) * (x 174)) + ((-11 : ℚ) * (x 175)) + ((-11 : ℚ) * (x 176)) + ((-12 : ℚ) * (x 177)) + ((-12 : ℚ) * (x 178)) + ((-12 : ℚ) * (x 179)) + ((-1 : ℚ) * (x 182)) + ((-1 : ℚ) * (x 378)) + ((-2 : ℚ) * (x 379)) + ((-2 : ℚ) * (x 380)) + ((-3 : ℚ) * (x 381)) + ((-3 : ℚ) * (x 382)) + ((-3 : ℚ) * (x 383)) + ((-4 : ℚ) * (x 384)) + ((-5 : ℚ) * (x 385)) + ((-5 : ℚ) * (x 386)) + ((-6 : ℚ) * (x 387)) + ((-6 : ℚ) * (x 388)) + ((-6 : ℚ) * (x 389)) + ((-7 : ℚ) * (x 390)) + ((-8 : ℚ) * (x 391)) + ((-9 : ℚ) * (x 392)) + ((-9 : ℚ) * (x 393)) + ((-10 : ℚ) * (x 394)) + ((-10 : ℚ) * (x 395)) + ((-10 : ℚ) * (x 396)) + ((-11 : ℚ) * (x 397)) + ((-12 : ℚ) * (x 398)) + ((-12 : ℚ) * (x 399)) + ((-1 : ℚ) * (x 403)) + ((-1 : ℚ) * (x 602)) + ((-1 : ℚ) * (x 603)) + ((-2 : ℚ) * (x 604)) + ((-3 : ℚ) * (x 605)) + ((-3 : ℚ) * (x 606)) + ((-4 : ℚ) * (x 607)) + ((-4 : ℚ) * (x 608)) + ((-4 : ℚ) * (x 609)) + ((-5 : ℚ) * (x 610)) + ((-6 : ℚ) * (x 611)) + ((-6 : ℚ) * (x 612)) + ((-7 : ℚ) * (x 613)) + ((-7 : ℚ) * (x 614)) + ((-8 : ℚ) * (x 615)) + ((-8 : ℚ) * (x 616)) + ((-8 : ℚ) * (x 617)) + ((-9 : ℚ) * (x 618)) + ((-10 : ℚ) * (x 619)) + ((-10 : ℚ) * (x 620)) + ((-11 : ℚ) * (x 621)) + ((-11 : ℚ) * (x 622)) + ((-11 : ℚ) * (x 623)) + ((-12 : ℚ) * (x 624)) + ((-1 : ℚ) * (x 628)) + ((-1 : ℚ) * (x 826)) + ((-2 : ℚ) * (x 827)) + ((-3 : ℚ) * (x 828)) + ((-3 : ℚ) * (x 829)) + ((-4 : ℚ) * (x 830)) + ((-4 : ℚ) * (x 831)) + ((-4 : ℚ) * (x 832)) + ((-5 : ℚ) * (x 833)) + ((-6 : ℚ) * (x 834)) + ((-6 : ℚ) * (x 835)) + ((-7 : ℚ) * (x 836)) + ((-7 : ℚ) * (x 837)) + ((-7 : ℚ) * (x 838)) + ((-8 : ℚ) * (x 839)) + ((-9 : ℚ) * (x 840)) + ((-10 : ℚ) * (x 841)) + ((-10 : ℚ) * (x 842)) + ((-11 : ℚ) * (x 843)) + ((-11 : ℚ) * (x 844)) + ((-11 : ℚ) * (x 845)) + ((-12 : ℚ) * (x 846)) + ((-1 : ℚ) * (x 850))))) :
    positiveBeta3.Holds x 257 := by
  change r257.Holds x
  norm_num [r257,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide257 {v : Fin 4} (P : PackedInput v) (hm : v=3) (table : Fin 49→ℚ)
    (budget : P.scalar 11=((packedExteriorFold P (LevelOneRootColumn.order) ⟨0,0,0,0,1⟩+packedOriginalFold P (LevelOneRootColumn.order) ⟨0,0,0,0,1⟩ : ℤ):ℚ)+packedPoleR P+P.scalar 8) : positiveBeta3.Holds (packedPoint P hm table) 257 := by
  subst v
  apply semanticWide257 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta3.tableSlot table (packedBase P rfl))
  change ((packedPoint P rfl table 11) = (((-3 : ℚ) * (packedPoint P rfl table 13)) + ((-3 : ℚ) * (packedPoint P rfl table 14)) + ((-3 : ℚ) * (packedPoint P rfl table 15)) + ((-3 : ℚ) * (packedPoint P rfl table 16)) + ((-3 : ℚ) * (packedPoint P rfl table 17)) + ((-3 : ℚ) * (packedPoint P rfl table 18)) + ((-3 : ℚ) * (packedPoint P rfl table 19)) + ((-3 : ℚ) * (packedPoint P rfl table 20)) + ((-3 : ℚ) * (packedPoint P rfl table 21)) + ((-3 : ℚ) * (packedPoint P rfl table 22)) + ((-3 : ℚ) * (packedPoint P rfl table 23)) + ((-3 : ℚ) * (packedPoint P rfl table 24)) + ((-2 : ℚ) * (packedPoint P rfl table 25)) + ((-2 : ℚ) * (packedPoint P rfl table 26)) + ((-2 : ℚ) * (packedPoint P rfl table 27)) + ((-2 : ℚ) * (packedPoint P rfl table 28)) + ((-2 : ℚ) * (packedPoint P rfl table 29)) + ((-2 : ℚ) * (packedPoint P rfl table 30)) + ((-2 : ℚ) * (packedPoint P rfl table 31)) + ((-2 : ℚ) * (packedPoint P rfl table 32)) + ((-2 : ℚ) * (packedPoint P rfl table 33)) + ((-2 : ℚ) * (packedPoint P rfl table 34)) + ((-2 : ℚ) * (packedPoint P rfl table 35)) + ((-1 : ℚ) * (packedPoint P rfl table 36)) + ((-1 : ℚ) * (packedPoint P rfl table 37)) + ((-1 : ℚ) * (packedPoint P rfl table 38)) + ((-1 : ℚ) * (packedPoint P rfl table 39)) + ((-1 : ℚ) * (packedPoint P rfl table 40)) + ((-1 : ℚ) * (packedPoint P rfl table 41)) + ((-1 : ℚ) * (packedPoint P rfl table 42)) + ((-1 : ℚ) * (packedPoint P rfl table 43)) + ((-1 : ℚ) * (packedPoint P rfl table 44)) + ((-1 : ℚ) * (packedPoint P rfl table 45)) + ((-1 : ℚ) * (packedPoint P rfl table 46)) + (packedPoint P rfl table 56) + (packedPoint P rfl table 57) + (packedPoint P rfl table 58) + (packedPoint P rfl table 59) + (packedPoint P rfl table 60) + (packedPoint P rfl table 61) + (packedPoint P rfl table 62) + (packedPoint P rfl table 63) + (packedPoint P rfl table 64) + ((2 : ℚ) * (packedPoint P rfl table 65)) + ((2 : ℚ) * (packedPoint P rfl table 66)) + ((2 : ℚ) * (packedPoint P rfl table 67)) + ((2 : ℚ) * (packedPoint P rfl table 68)) + ((2 : ℚ) * (packedPoint P rfl table 69)) + ((2 : ℚ) * (packedPoint P rfl table 70)) + ((3 : ℚ) * (packedPoint P rfl table 71)) + ((3 : ℚ) * (packedPoint P rfl table 72)) + ((3 : ℚ) * (packedPoint P rfl table 73)) + ((3 : ℚ) * (packedPoint P rfl table 74)) + ((3 : ℚ) * (packedPoint P rfl table 75)) + ((3 : ℚ) * (packedPoint P rfl table 76)) + ((4 : ℚ) * (packedPoint P rfl table 77)) + ((4 : ℚ) * (packedPoint P rfl table 78)) + ((4 : ℚ) * (packedPoint P rfl table 79)) + ((4 : ℚ) * (packedPoint P rfl table 80)) + ((5 : ℚ) * (packedPoint P rfl table 81)) + ((5 : ℚ) * (packedPoint P rfl table 82)) + ((5 : ℚ) * (packedPoint P rfl table 83)) + ((5 : ℚ) * (packedPoint P rfl table 84)) + ((6 : ℚ) * (packedPoint P rfl table 85)) + ((7 : ℚ) * (packedPoint P rfl table 86)) + ((7 : ℚ) * (packedPoint P rfl table 87)) + ((7 : ℚ) * (packedPoint P rfl table 88)) + ((8 : ℚ) * (packedPoint P rfl table 89)) + ((9 : ℚ) * (packedPoint P rfl table 90)) + ((10 : ℚ) * (packedPoint P rfl table 91)) + ((11 : ℚ) * (packedPoint P rfl table 92)) + ((12 : ℚ) * (packedPoint P rfl table 93)) + (packedPoint P rfl table 99) + (packedPoint P rfl table 105) + (packedPoint P rfl table 111) + (packedPoint P rfl table 117) + (packedPoint P rfl table 123) + (packedPoint P rfl table 129) + (packedPoint P rfl table 135) + (packedPoint P rfl table 141) + (packedPoint P rfl table 147) + ((-2 : ℚ) * (packedPoint P rfl table 184)) + ((-2 : ℚ) * (packedPoint P rfl table 185)) + ((-2 : ℚ) * (packedPoint P rfl table 186)) + ((-2 : ℚ) * (packedPoint P rfl table 187)) + ((-2 : ℚ) * (packedPoint P rfl table 188)) + ((-2 : ℚ) * (packedPoint P rfl table 189)) + ((-2 : ℚ) * (packedPoint P rfl table 190)) + ((-2 : ℚ) * (packedPoint P rfl table 191)) + ((-2 : ℚ) * (packedPoint P rfl table 192)) + ((-2 : ℚ) * (packedPoint P rfl table 193)) + ((-2 : ℚ) * (packedPoint P rfl table 194)) + ((-2 : ℚ) * (packedPoint P rfl table 195)) + ((-1 : ℚ) * (packedPoint P rfl table 196)) + ((-1 : ℚ) * (packedPoint P rfl table 197)) + ((-1 : ℚ) * (packedPoint P rfl table 198)) + ((-1 : ℚ) * (packedPoint P rfl table 199)) + ((-1 : ℚ) * (packedPoint P rfl table 200)) + ((-1 : ℚ) * (packedPoint P rfl table 201)) + ((-1 : ℚ) * (packedPoint P rfl table 202)) + ((-1 : ℚ) * (packedPoint P rfl table 203)) + ((-1 : ℚ) * (packedPoint P rfl table 204)) + ((-1 : ℚ) * (packedPoint P rfl table 205)) + (packedPoint P rfl table 215) + (packedPoint P rfl table 216) + (packedPoint P rfl table 217) + (packedPoint P rfl table 218) + (packedPoint P rfl table 219) + (packedPoint P rfl table 220) + (packedPoint P rfl table 221) + (packedPoint P rfl table 222) + ((2 : ℚ) * (packedPoint P rfl table 223)) + ((2 : ℚ) * (packedPoint P rfl table 224)) + ((2 : ℚ) * (packedPoint P rfl table 225)) + ((2 : ℚ) * (packedPoint P rfl table 226)) + ((2 : ℚ) * (packedPoint P rfl table 227)) + ((2 : ℚ) * (packedPoint P rfl table 228)) + ((2 : ℚ) * (packedPoint P rfl table 229)) + ((3 : ℚ) * (packedPoint P rfl table 230)) + ((3 : ℚ) * (packedPoint P rfl table 231)) + ((3 : ℚ) * (packedPoint P rfl table 232)) + ((3 : ℚ) * (packedPoint P rfl table 233)) + ((3 : ℚ) * (packedPoint P rfl table 234)) + ((4 : ℚ) * (packedPoint P rfl table 235)) + ((4 : ℚ) * (packedPoint P rfl table 236)) + ((4 : ℚ) * (packedPoint P rfl table 237)) + ((4 : ℚ) * (packedPoint P rfl table 238)) + ((5 : ℚ) * (packedPoint P rfl table 239)) + ((5 : ℚ) * (packedPoint P rfl table 240)) + ((5 : ℚ) * (packedPoint P rfl table 241)) + ((6 : ℚ) * (packedPoint P rfl table 242)) + ((6 : ℚ) * (packedPoint P rfl table 243)) + ((7 : ℚ) * (packedPoint P rfl table 244)) + ((8 : ℚ) * (packedPoint P rfl table 245)) + ((9 : ℚ) * (packedPoint P rfl table 246)) + ((9 : ℚ) * (packedPoint P rfl table 247)) + ((10 : ℚ) * (packedPoint P rfl table 248)) + ((11 : ℚ) * (packedPoint P rfl table 249)) + ((11 : ℚ) * (packedPoint P rfl table 250)) + ((12 : ℚ) * (packedPoint P rfl table 251)) + (packedPoint P rfl table 257) + (packedPoint P rfl table 263) + (packedPoint P rfl table 269) + (packedPoint P rfl table 275) + (packedPoint P rfl table 281) + (packedPoint P rfl table 287) + (packedPoint P rfl table 293) + (packedPoint P rfl table 299) + (packedPoint P rfl table 305) + (packedPoint P rfl table 311) + (packedPoint P rfl table 317) + (packedPoint P rfl table 323) + (packedPoint P rfl table 329) + (packedPoint P rfl table 335) + (packedPoint P rfl table 341) + (packedPoint P rfl table 347) + (packedPoint P rfl table 353) + (packedPoint P rfl table 359) + (packedPoint P rfl table 365) + (packedPoint P rfl table 371) + (packedPoint P rfl table 377) + ((-3 : ℚ) * (packedPoint P rfl table 404)) + ((-3 : ℚ) * (packedPoint P rfl table 405)) + ((-3 : ℚ) * (packedPoint P rfl table 406)) + ((-3 : ℚ) * (packedPoint P rfl table 407)) + ((-3 : ℚ) * (packedPoint P rfl table 408)) + ((-3 : ℚ) * (packedPoint P rfl table 409)) + ((-3 : ℚ) * (packedPoint P rfl table 410)) + ((-3 : ℚ) * (packedPoint P rfl table 411)) + ((-3 : ℚ) * (packedPoint P rfl table 412)) + ((-3 : ℚ) * (packedPoint P rfl table 413)) + ((-3 : ℚ) * (packedPoint P rfl table 414)) + ((-3 : ℚ) * (packedPoint P rfl table 415)) + ((-2 : ℚ) * (packedPoint P rfl table 416)) + ((-2 : ℚ) * (packedPoint P rfl table 417)) + ((-2 : ℚ) * (packedPoint P rfl table 418)) + ((-2 : ℚ) * (packedPoint P rfl table 419)) + ((-2 : ℚ) * (packedPoint P rfl table 420)) + ((-2 : ℚ) * (packedPoint P rfl table 421)) + ((-2 : ℚ) * (packedPoint P rfl table 422)) + ((-2 : ℚ) * (packedPoint P rfl table 423)) + ((-2 : ℚ) * (packedPoint P rfl table 424)) + ((-2 : ℚ) * (packedPoint P rfl table 425)) + ((-1 : ℚ) * (packedPoint P rfl table 426)) + ((-1 : ℚ) * (packedPoint P rfl table 427)) + ((-1 : ℚ) * (packedPoint P rfl table 428)) + ((-1 : ℚ) * (packedPoint P rfl table 429)) + ((-1 : ℚ) * (packedPoint P rfl table 430)) + ((-1 : ℚ) * (packedPoint P rfl table 431)) + ((-1 : ℚ) * (packedPoint P rfl table 432)) + ((-1 : ℚ) * (packedPoint P rfl table 433)) + ((-1 : ℚ) * (packedPoint P rfl table 434)) + ((-1 : ℚ) * (packedPoint P rfl table 435)) + (packedPoint P rfl table 444) + (packedPoint P rfl table 445) + (packedPoint P rfl table 446) + (packedPoint P rfl table 447) + (packedPoint P rfl table 448) + (packedPoint P rfl table 449) + (packedPoint P rfl table 450) + ((2 : ℚ) * (packedPoint P rfl table 451)) + ((2 : ℚ) * (packedPoint P rfl table 452)) + ((2 : ℚ) * (packedPoint P rfl table 453)) + ((2 : ℚ) * (packedPoint P rfl table 454)) + ((2 : ℚ) * (packedPoint P rfl table 455)) + ((3 : ℚ) * (packedPoint P rfl table 456)) + ((3 : ℚ) * (packedPoint P rfl table 457)) + ((3 : ℚ) * (packedPoint P rfl table 458)) + ((3 : ℚ) * (packedPoint P rfl table 459)) + ((3 : ℚ) * (packedPoint P rfl table 460)) + ((4 : ℚ) * (packedPoint P rfl table 461)) + ((4 : ℚ) * (packedPoint P rfl table 462)) + ((4 : ℚ) * (packedPoint P rfl table 463)) + ((5 : ℚ) * (packedPoint P rfl table 464)) + ((5 : ℚ) * (packedPoint P rfl table 465)) + ((6 : ℚ) * (packedPoint P rfl table 466)) + ((7 : ℚ) * (packedPoint P rfl table 467)) + ((8 : ℚ) * (packedPoint P rfl table 468)) + ((8 : ℚ) * (packedPoint P rfl table 469)) + ((9 : ℚ) * (packedPoint P rfl table 470)) + ((10 : ℚ) * (packedPoint P rfl table 471)) + ((10 : ℚ) * (packedPoint P rfl table 472)) + ((11 : ℚ) * (packedPoint P rfl table 473)) + ((12 : ℚ) * (packedPoint P rfl table 474)) + ((12 : ℚ) * (packedPoint P rfl table 475)) + (packedPoint P rfl table 481) + (packedPoint P rfl table 487) + (packedPoint P rfl table 493) + (packedPoint P rfl table 499) + (packedPoint P rfl table 505) + (packedPoint P rfl table 511) + (packedPoint P rfl table 517) + (packedPoint P rfl table 523) + (packedPoint P rfl table 529) + (packedPoint P rfl table 535) + (packedPoint P rfl table 541) + (packedPoint P rfl table 547) + (packedPoint P rfl table 553) + (packedPoint P rfl table 559) + (packedPoint P rfl table 565) + (packedPoint P rfl table 571) + (packedPoint P rfl table 577) + (packedPoint P rfl table 583) + (packedPoint P rfl table 589) + (packedPoint P rfl table 595) + (packedPoint P rfl table 601) + ((-3 : ℚ) * (packedPoint P rfl table 630)) + ((-3 : ℚ) * (packedPoint P rfl table 631)) + ((-3 : ℚ) * (packedPoint P rfl table 632)) + ((-3 : ℚ) * (packedPoint P rfl table 633)) + ((-3 : ℚ) * (packedPoint P rfl table 634)) + ((-3 : ℚ) * (packedPoint P rfl table 635)) + ((-3 : ℚ) * (packedPoint P rfl table 636)) + ((-3 : ℚ) * (packedPoint P rfl table 637)) + ((-3 : ℚ) * (packedPoint P rfl table 638)) + ((-3 : ℚ) * (packedPoint P rfl table 639)) + ((-3 : ℚ) * (packedPoint P rfl table 640)) + ((-3 : ℚ) * (packedPoint P rfl table 641)) + ((-2 : ℚ) * (packedPoint P rfl table 642)) + ((-2 : ℚ) * (packedPoint P rfl table 643)) + ((-2 : ℚ) * (packedPoint P rfl table 644)) + ((-2 : ℚ) * (packedPoint P rfl table 645)) + ((-2 : ℚ) * (packedPoint P rfl table 646)) + ((-2 : ℚ) * (packedPoint P rfl table 647)) + ((-2 : ℚ) * (packedPoint P rfl table 648)) + ((-2 : ℚ) * (packedPoint P rfl table 649)) + ((-2 : ℚ) * (packedPoint P rfl table 650)) + ((-2 : ℚ) * (packedPoint P rfl table 651)) + ((-1 : ℚ) * (packedPoint P rfl table 652)) + ((-1 : ℚ) * (packedPoint P rfl table 653)) + ((-1 : ℚ) * (packedPoint P rfl table 654)) + ((-1 : ℚ) * (packedPoint P rfl table 655)) + ((-1 : ℚ) * (packedPoint P rfl table 656)) + ((-1 : ℚ) * (packedPoint P rfl table 657)) + ((-1 : ℚ) * (packedPoint P rfl table 658)) + ((-1 : ℚ) * (packedPoint P rfl table 659)) + ((-1 : ℚ) * (packedPoint P rfl table 660)) + (packedPoint P rfl table 669) + (packedPoint P rfl table 670) + (packedPoint P rfl table 671) + (packedPoint P rfl table 672) + (packedPoint P rfl table 673) + (packedPoint P rfl table 674) + (packedPoint P rfl table 675) + ((2 : ℚ) * (packedPoint P rfl table 676)) + ((2 : ℚ) * (packedPoint P rfl table 677)) + ((2 : ℚ) * (packedPoint P rfl table 678)) + ((2 : ℚ) * (packedPoint P rfl table 679)) + ((2 : ℚ) * (packedPoint P rfl table 680)) + ((3 : ℚ) * (packedPoint P rfl table 681)) + ((3 : ℚ) * (packedPoint P rfl table 682)) + ((3 : ℚ) * (packedPoint P rfl table 683)) + ((3 : ℚ) * (packedPoint P rfl table 684)) + ((4 : ℚ) * (packedPoint P rfl table 685)) + ((4 : ℚ) * (packedPoint P rfl table 686)) + ((4 : ℚ) * (packedPoint P rfl table 687)) + ((5 : ℚ) * (packedPoint P rfl table 688)) + ((5 : ℚ) * (packedPoint P rfl table 689)) + ((6 : ℚ) * (packedPoint P rfl table 690)) + ((7 : ℚ) * (packedPoint P rfl table 691)) + ((8 : ℚ) * (packedPoint P rfl table 692)) + ((8 : ℚ) * (packedPoint P rfl table 693)) + ((9 : ℚ) * (packedPoint P rfl table 694)) + ((10 : ℚ) * (packedPoint P rfl table 695)) + ((10 : ℚ) * (packedPoint P rfl table 696)) + ((11 : ℚ) * (packedPoint P rfl table 697)) + ((12 : ℚ) * (packedPoint P rfl table 698)) + ((12 : ℚ) * (packedPoint P rfl table 699)) + (packedPoint P rfl table 705) + (packedPoint P rfl table 711) + (packedPoint P rfl table 717) + (packedPoint P rfl table 723) + (packedPoint P rfl table 729) + (packedPoint P rfl table 735) + (packedPoint P rfl table 741) + (packedPoint P rfl table 747) + (packedPoint P rfl table 753) + (packedPoint P rfl table 759) + (packedPoint P rfl table 765) + (packedPoint P rfl table 771) + (packedPoint P rfl table 777) + (packedPoint P rfl table 783) + (packedPoint P rfl table 789) + (packedPoint P rfl table 795) + (packedPoint P rfl table 801) + (packedPoint P rfl table 807) + (packedPoint P rfl table 813) + (packedPoint P rfl table 819) + (packedPoint P rfl table 825) + (packedPoint P rfl table 8) + ((-1 : ℚ) * (packedPoint P rfl table 148)) + ((-1 : ℚ) * (packedPoint P rfl table 149)) + ((-1 : ℚ) * (packedPoint P rfl table 150)) + ((-2 : ℚ) * (packedPoint P rfl table 151)) + ((-2 : ℚ) * (packedPoint P rfl table 152)) + ((-2 : ℚ) * (packedPoint P rfl table 153)) + ((-3 : ℚ) * (packedPoint P rfl table 154)) + ((-3 : ℚ) * (packedPoint P rfl table 155)) + ((-3 : ℚ) * (packedPoint P rfl table 156)) + ((-4 : ℚ) * (packedPoint P rfl table 157)) + ((-4 : ℚ) * (packedPoint P rfl table 158)) + ((-5 : ℚ) * (packedPoint P rfl table 159)) + ((-5 : ℚ) * (packedPoint P rfl table 160)) + ((-5 : ℚ) * (packedPoint P rfl table 161)) + ((-6 : ℚ) * (packedPoint P rfl table 162)) + ((-6 : ℚ) * (packedPoint P rfl table 163)) + ((-7 : ℚ) * (packedPoint P rfl table 164)) + ((-7 : ℚ) * (packedPoint P rfl table 165)) + ((-7 : ℚ) * (packedPoint P rfl table 166)) + ((-8 : ℚ) * (packedPoint P rfl table 167)) + ((-8 : ℚ) * (packedPoint P rfl table 168)) + ((-9 : ℚ) * (packedPoint P rfl table 169)) + ((-9 : ℚ) * (packedPoint P rfl table 170)) + ((-9 : ℚ) * (packedPoint P rfl table 171)) + ((-10 : ℚ) * (packedPoint P rfl table 172)) + ((-10 : ℚ) * (packedPoint P rfl table 173)) + ((-10 : ℚ) * (packedPoint P rfl table 174)) + ((-11 : ℚ) * (packedPoint P rfl table 175)) + ((-11 : ℚ) * (packedPoint P rfl table 176)) + ((-12 : ℚ) * (packedPoint P rfl table 177)) + ((-12 : ℚ) * (packedPoint P rfl table 178)) + ((-12 : ℚ) * (packedPoint P rfl table 179)) + ((-1 : ℚ) * (packedPoint P rfl table 182)) + ((-1 : ℚ) * (packedPoint P rfl table 378)) + ((-2 : ℚ) * (packedPoint P rfl table 379)) + ((-2 : ℚ) * (packedPoint P rfl table 380)) + ((-3 : ℚ) * (packedPoint P rfl table 381)) + ((-3 : ℚ) * (packedPoint P rfl table 382)) + ((-3 : ℚ) * (packedPoint P rfl table 383)) + ((-4 : ℚ) * (packedPoint P rfl table 384)) + ((-5 : ℚ) * (packedPoint P rfl table 385)) + ((-5 : ℚ) * (packedPoint P rfl table 386)) + ((-6 : ℚ) * (packedPoint P rfl table 387)) + ((-6 : ℚ) * (packedPoint P rfl table 388)) + ((-6 : ℚ) * (packedPoint P rfl table 389)) + ((-7 : ℚ) * (packedPoint P rfl table 390)) + ((-8 : ℚ) * (packedPoint P rfl table 391)) + ((-9 : ℚ) * (packedPoint P rfl table 392)) + ((-9 : ℚ) * (packedPoint P rfl table 393)) + ((-10 : ℚ) * (packedPoint P rfl table 394)) + ((-10 : ℚ) * (packedPoint P rfl table 395)) + ((-10 : ℚ) * (packedPoint P rfl table 396)) + ((-11 : ℚ) * (packedPoint P rfl table 397)) + ((-12 : ℚ) * (packedPoint P rfl table 398)) + ((-12 : ℚ) * (packedPoint P rfl table 399)) + ((-1 : ℚ) * (packedPoint P rfl table 403)) + ((-1 : ℚ) * (packedPoint P rfl table 602)) + ((-1 : ℚ) * (packedPoint P rfl table 603)) + ((-2 : ℚ) * (packedPoint P rfl table 604)) + ((-3 : ℚ) * (packedPoint P rfl table 605)) + ((-3 : ℚ) * (packedPoint P rfl table 606)) + ((-4 : ℚ) * (packedPoint P rfl table 607)) + ((-4 : ℚ) * (packedPoint P rfl table 608)) + ((-4 : ℚ) * (packedPoint P rfl table 609)) + ((-5 : ℚ) * (packedPoint P rfl table 610)) + ((-6 : ℚ) * (packedPoint P rfl table 611)) + ((-6 : ℚ) * (packedPoint P rfl table 612)) + ((-7 : ℚ) * (packedPoint P rfl table 613)) + ((-7 : ℚ) * (packedPoint P rfl table 614)) + ((-8 : ℚ) * (packedPoint P rfl table 615)) + ((-8 : ℚ) * (packedPoint P rfl table 616)) + ((-8 : ℚ) * (packedPoint P rfl table 617)) + ((-9 : ℚ) * (packedPoint P rfl table 618)) + ((-10 : ℚ) * (packedPoint P rfl table 619)) + ((-10 : ℚ) * (packedPoint P rfl table 620)) + ((-11 : ℚ) * (packedPoint P rfl table 621)) + ((-11 : ℚ) * (packedPoint P rfl table 622)) + ((-11 : ℚ) * (packedPoint P rfl table 623)) + ((-12 : ℚ) * (packedPoint P rfl table 624)) + ((-1 : ℚ) * (packedPoint P rfl table 628)) + ((-1 : ℚ) * (packedPoint P rfl table 826)) + ((-2 : ℚ) * (packedPoint P rfl table 827)) + ((-3 : ℚ) * (packedPoint P rfl table 828)) + ((-3 : ℚ) * (packedPoint P rfl table 829)) + ((-4 : ℚ) * (packedPoint P rfl table 830)) + ((-4 : ℚ) * (packedPoint P rfl table 831)) + ((-4 : ℚ) * (packedPoint P rfl table 832)) + ((-5 : ℚ) * (packedPoint P rfl table 833)) + ((-6 : ℚ) * (packedPoint P rfl table 834)) + ((-6 : ℚ) * (packedPoint P rfl table 835)) + ((-7 : ℚ) * (packedPoint P rfl table 836)) + ((-7 : ℚ) * (packedPoint P rfl table 837)) + ((-7 : ℚ) * (packedPoint P rfl table 838)) + ((-8 : ℚ) * (packedPoint P rfl table 839)) + ((-9 : ℚ) * (packedPoint P rfl table 840)) + ((-10 : ℚ) * (packedPoint P rfl table 841)) + ((-10 : ℚ) * (packedPoint P rfl table 842)) + ((-11 : ℚ) * (packedPoint P rfl table 843)) + ((-11 : ℚ) * (packedPoint P rfl table 844)) + ((-11 : ℚ) * (packedPoint P rfl table 845)) + ((-12 : ℚ) * (packedPoint P rfl table 846)) + ((-1 : ℚ) * (packedPoint P rfl table 850))))
  have at630 : packedPoint P rfl table 630=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=630 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (630:ℕ)≠0),dite_eq_right none]
    rfl
  have at631 : packedPoint P rfl table 631=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=631 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (631:ℕ)≠0),dite_eq_right none]
    rfl
  have at640 : packedPoint P rfl table 640=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=640 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (640:ℕ)≠0),dite_eq_right none]
    rfl
  have at641 : packedPoint P rfl table 641=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=641 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (641:ℕ)≠0),dite_eq_right none]
    rfl
  have at642 : packedPoint P rfl table 642=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=642 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (642:ℕ)≠0),dite_eq_right none]
    rfl
  have at643 : packedPoint P rfl table 643=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=643 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (643:ℕ)≠0),dite_eq_right none]
    rfl
  have at644 : packedPoint P rfl table 644=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=644 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (644:ℕ)≠0),dite_eq_right none]
    rfl
  have at645 : packedPoint P rfl table 645=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=645 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (645:ℕ)≠0),dite_eq_right none]
    rfl
  have at646 : packedPoint P rfl table 646=(P.nodeColumn .B ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=646 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (646:ℕ)≠0),dite_eq_right none]
    rfl
  have at647 : packedPoint P rfl table 647=(P.nodeColumn .B ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=647 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (647:ℕ)≠0),dite_eq_right none]
    rfl
  have at648 : packedPoint P rfl table 648=(P.nodeColumn .B ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=648 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (648:ℕ)≠0),dite_eq_right none]
    rfl
  have at649 : packedPoint P rfl table 649=(P.nodeColumn .B ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=649 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (649:ℕ)≠0),dite_eq_right none]
    rfl
  have at632 : packedPoint P rfl table 632=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=632 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (632:ℕ)≠0),dite_eq_right none]
    rfl
  have at650 : packedPoint P rfl table 650=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=650 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (650:ℕ)≠0),dite_eq_right none]
    rfl
  have at651 : packedPoint P rfl table 651=(P.nodeColumn .B ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=651 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (651:ℕ)≠0),dite_eq_right none]
    rfl
  have at652 : packedPoint P rfl table 652=(P.nodeColumn .B ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=652 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (652:ℕ)≠0),dite_eq_right none]
    rfl
  have at653 : packedPoint P rfl table 653=(P.nodeColumn .B ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=653 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (653:ℕ)≠0),dite_eq_right none]
    rfl
  have at654 : packedPoint P rfl table 654=(P.nodeColumn .B ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=654 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (654:ℕ)≠0),dite_eq_right none]
    rfl
  have at655 : packedPoint P rfl table 655=(P.nodeColumn .B ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=655 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (655:ℕ)≠0),dite_eq_right none]
    rfl
  have at656 : packedPoint P rfl table 656=(P.nodeColumn .B ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=656 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (656:ℕ)≠0),dite_eq_right none]
    rfl
  have at657 : packedPoint P rfl table 657=(P.nodeColumn .B ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=657 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (657:ℕ)≠0),dite_eq_right none]
    rfl
  have at658 : packedPoint P rfl table 658=(P.nodeColumn .B ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=658 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (658:ℕ)≠0),dite_eq_right none]
    rfl
  have at659 : packedPoint P rfl table 659=(P.nodeColumn .B ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=659 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (659:ℕ)≠0),dite_eq_right none]
    rfl
  have at633 : packedPoint P rfl table 633=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=633 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (633:ℕ)≠0),dite_eq_right none]
    rfl
  have at660 : packedPoint P rfl table 660=(P.nodeColumn .B ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=660 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (660:ℕ)≠0),dite_eq_right none]
    rfl
  have at669 : packedPoint P rfl table 669=(P.nodeColumn .B ⟨39,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=669 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (669:ℕ)≠0),dite_eq_right none]
    rfl
  have at634 : packedPoint P rfl table 634=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=634 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (634:ℕ)≠0),dite_eq_right none]
    rfl
  have at670 : packedPoint P rfl table 670=(P.nodeColumn .B ⟨40,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=670 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (670:ℕ)≠0),dite_eq_right none]
    rfl
  have at671 : packedPoint P rfl table 671=(P.nodeColumn .B ⟨41,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=671 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (671:ℕ)≠0),dite_eq_right none]
    rfl
  have at672 : packedPoint P rfl table 672=(P.nodeColumn .B ⟨42,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=672 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (672:ℕ)≠0),dite_eq_right none]
    rfl
  have at673 : packedPoint P rfl table 673=(P.nodeColumn .B ⟨43,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=673 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (673:ℕ)≠0),dite_eq_right none]
    rfl
  have at674 : packedPoint P rfl table 674=(P.nodeColumn .B ⟨44,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=674 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (674:ℕ)≠0),dite_eq_right none]
    rfl
  have at675 : packedPoint P rfl table 675=(P.nodeColumn .B ⟨45,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=675 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (675:ℕ)≠0),dite_eq_right none]
    rfl
  have at676 : packedPoint P rfl table 676=(P.nodeColumn .B ⟨46,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=676 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (676:ℕ)≠0),dite_eq_right none]
    rfl
  have at677 : packedPoint P rfl table 677=(P.nodeColumn .B ⟨47,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=677 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (677:ℕ)≠0),dite_eq_right none]
    rfl
  have at678 : packedPoint P rfl table 678=(P.nodeColumn .B ⟨48,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=678 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (678:ℕ)≠0),dite_eq_right none]
    rfl
  have at679 : packedPoint P rfl table 679=(P.nodeColumn .B ⟨49,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=679 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (679:ℕ)≠0),dite_eq_right none]
    rfl
  have at635 : packedPoint P rfl table 635=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=635 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (635:ℕ)≠0),dite_eq_right none]
    rfl
  have at680 : packedPoint P rfl table 680=(P.nodeColumn .B ⟨50,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=680 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (680:ℕ)≠0),dite_eq_right none]
    rfl
  have at681 : packedPoint P rfl table 681=(P.nodeColumn .B ⟨51,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=681 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (681:ℕ)≠0),dite_eq_right none]
    rfl
  have at682 : packedPoint P rfl table 682=(P.nodeColumn .B ⟨52,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=682 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (682:ℕ)≠0),dite_eq_right none]
    rfl
  have at683 : packedPoint P rfl table 683=(P.nodeColumn .B ⟨53,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=683 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (683:ℕ)≠0),dite_eq_right none]
    rfl
  have at684 : packedPoint P rfl table 684=(P.nodeColumn .B ⟨54,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=684 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (684:ℕ)≠0),dite_eq_right none]
    rfl
  have at685 : packedPoint P rfl table 685=(P.nodeColumn .B ⟨55,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=685 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (685:ℕ)≠0),dite_eq_right none]
    rfl
  have at686 : packedPoint P rfl table 686=(P.nodeColumn .B ⟨56,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=686 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (686:ℕ)≠0),dite_eq_right none]
    rfl
  have at687 : packedPoint P rfl table 687=(P.nodeColumn .B ⟨57,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=687 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (687:ℕ)≠0),dite_eq_right none]
    rfl
  have at688 : packedPoint P rfl table 688=(P.nodeColumn .B ⟨58,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=688 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (688:ℕ)≠0),dite_eq_right none]
    rfl
  have at689 : packedPoint P rfl table 689=(P.nodeColumn .B ⟨59,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=689 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (689:ℕ)≠0),dite_eq_right none]
    rfl
  have at636 : packedPoint P rfl table 636=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=636 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (636:ℕ)≠0),dite_eq_right none]
    rfl
  have at690 : packedPoint P rfl table 690=(P.nodeColumn .B ⟨60,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=690 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (690:ℕ)≠0),dite_eq_right none]
    rfl
  have at691 : packedPoint P rfl table 691=(P.nodeColumn .B ⟨61,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=691 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (691:ℕ)≠0),dite_eq_right none]
    rfl
  have at692 : packedPoint P rfl table 692=(P.nodeColumn .B ⟨62,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=692 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (692:ℕ)≠0),dite_eq_right none]
    rfl
  have at693 : packedPoint P rfl table 693=(P.nodeColumn .B ⟨63,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=693 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (693:ℕ)≠0),dite_eq_right none]
    rfl
  have at694 : packedPoint P rfl table 694=(P.nodeColumn .B ⟨64,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=694 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (694:ℕ)≠0),dite_eq_right none]
    rfl
  have at695 : packedPoint P rfl table 695=(P.nodeColumn .B ⟨65,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=695 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (695:ℕ)≠0),dite_eq_right none]
    rfl
  have at696 : packedPoint P rfl table 696=(P.nodeColumn .B ⟨66,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=696 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (696:ℕ)≠0),dite_eq_right none]
    rfl
  have at697 : packedPoint P rfl table 697=(P.nodeColumn .B ⟨67,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=697 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (697:ℕ)≠0),dite_eq_right none]
    rfl
  have at698 : packedPoint P rfl table 698=(P.nodeColumn .B ⟨68,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=698 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (698:ℕ)≠0),dite_eq_right none]
    rfl
  have at699 : packedPoint P rfl table 699=(P.nodeColumn .B ⟨69,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=699 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (699:ℕ)≠0),dite_eq_right none]
    rfl
  have at637 : packedPoint P rfl table 637=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=637 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (637:ℕ)≠0),dite_eq_right none]
    rfl
  have at638 : packedPoint P rfl table 638=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=638 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (638:ℕ)≠0),dite_eq_right none]
    rfl
  have at639 : packedPoint P rfl table 639=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=639 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (639:ℕ)≠0),dite_eq_right none]
    rfl
  have at184 : packedPoint P rfl table 184=(P.nodeColumn .H ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=184 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (184:ℕ)≠0),dite_eq_right none]
    rfl
  have at185 : packedPoint P rfl table 185=(P.nodeColumn .H ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=185 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (185:ℕ)≠0),dite_eq_right none]
    rfl
  have at194 : packedPoint P rfl table 194=(P.nodeColumn .H ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=194 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (194:ℕ)≠0),dite_eq_right none]
    rfl
  have at195 : packedPoint P rfl table 195=(P.nodeColumn .H ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=195 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (195:ℕ)≠0),dite_eq_right none]
    rfl
  have at196 : packedPoint P rfl table 196=(P.nodeColumn .H ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=196 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (196:ℕ)≠0),dite_eq_right none]
    rfl
  have at197 : packedPoint P rfl table 197=(P.nodeColumn .H ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=197 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (197:ℕ)≠0),dite_eq_right none]
    rfl
  have at198 : packedPoint P rfl table 198=(P.nodeColumn .H ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=198 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (198:ℕ)≠0),dite_eq_right none]
    rfl
  have at199 : packedPoint P rfl table 199=(P.nodeColumn .H ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=199 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (199:ℕ)≠0),dite_eq_right none]
    rfl
  have at200 : packedPoint P rfl table 200=(P.nodeColumn .H ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=200 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (200:ℕ)≠0),dite_eq_right none]
    rfl
  have at201 : packedPoint P rfl table 201=(P.nodeColumn .H ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=201 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (201:ℕ)≠0),dite_eq_right none]
    rfl
  have at202 : packedPoint P rfl table 202=(P.nodeColumn .H ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=202 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (202:ℕ)≠0),dite_eq_right none]
    rfl
  have at203 : packedPoint P rfl table 203=(P.nodeColumn .H ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=203 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (203:ℕ)≠0),dite_eq_right none]
    rfl
  have at186 : packedPoint P rfl table 186=(P.nodeColumn .H ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=186 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (186:ℕ)≠0),dite_eq_right none]
    rfl
  have at204 : packedPoint P rfl table 204=(P.nodeColumn .H ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=204 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (204:ℕ)≠0),dite_eq_right none]
    rfl
  have at205 : packedPoint P rfl table 205=(P.nodeColumn .H ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=205 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (205:ℕ)≠0),dite_eq_right none]
    rfl
  have at187 : packedPoint P rfl table 187=(P.nodeColumn .H ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=187 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (187:ℕ)≠0),dite_eq_right none]
    rfl
  have at215 : packedPoint P rfl table 215=(P.nodeColumn .H ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=215 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (215:ℕ)≠0),dite_eq_right none]
    rfl
  have at216 : packedPoint P rfl table 216=(P.nodeColumn .H ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=216 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (216:ℕ)≠0),dite_eq_right none]
    rfl
  have at217 : packedPoint P rfl table 217=(P.nodeColumn .H ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=217 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (217:ℕ)≠0),dite_eq_right none]
    rfl
  have at218 : packedPoint P rfl table 218=(P.nodeColumn .H ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=218 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (218:ℕ)≠0),dite_eq_right none]
    rfl
  have at219 : packedPoint P rfl table 219=(P.nodeColumn .H ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=219 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (219:ℕ)≠0),dite_eq_right none]
    rfl
  have at220 : packedPoint P rfl table 220=(P.nodeColumn .H ⟨36,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=220 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (220:ℕ)≠0),dite_eq_right none]
    rfl
  have at221 : packedPoint P rfl table 221=(P.nodeColumn .H ⟨37,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=221 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (221:ℕ)≠0),dite_eq_right none]
    rfl
  have at222 : packedPoint P rfl table 222=(P.nodeColumn .H ⟨38,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=222 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (222:ℕ)≠0),dite_eq_right none]
    rfl
  have at223 : packedPoint P rfl table 223=(P.nodeColumn .H ⟨39,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=223 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (223:ℕ)≠0),dite_eq_right none]
    rfl
  have at188 : packedPoint P rfl table 188=(P.nodeColumn .H ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=188 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (188:ℕ)≠0),dite_eq_right none]
    rfl
  have at224 : packedPoint P rfl table 224=(P.nodeColumn .H ⟨40,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=224 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (224:ℕ)≠0),dite_eq_right none]
    rfl
  have at225 : packedPoint P rfl table 225=(P.nodeColumn .H ⟨41,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=225 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (225:ℕ)≠0),dite_eq_right none]
    rfl
  have at226 : packedPoint P rfl table 226=(P.nodeColumn .H ⟨42,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=226 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (226:ℕ)≠0),dite_eq_right none]
    rfl
  have at227 : packedPoint P rfl table 227=(P.nodeColumn .H ⟨43,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=227 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (227:ℕ)≠0),dite_eq_right none]
    rfl
  have at228 : packedPoint P rfl table 228=(P.nodeColumn .H ⟨44,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=228 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (228:ℕ)≠0),dite_eq_right none]
    rfl
  have at229 : packedPoint P rfl table 229=(P.nodeColumn .H ⟨45,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=229 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (229:ℕ)≠0),dite_eq_right none]
    rfl
  have at230 : packedPoint P rfl table 230=(P.nodeColumn .H ⟨46,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=230 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (230:ℕ)≠0),dite_eq_right none]
    rfl
  have at231 : packedPoint P rfl table 231=(P.nodeColumn .H ⟨47,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=231 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (231:ℕ)≠0),dite_eq_right none]
    rfl
  have at232 : packedPoint P rfl table 232=(P.nodeColumn .H ⟨48,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=232 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (232:ℕ)≠0),dite_eq_right none]
    rfl
  have at233 : packedPoint P rfl table 233=(P.nodeColumn .H ⟨49,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=233 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (233:ℕ)≠0),dite_eq_right none]
    rfl
  have at189 : packedPoint P rfl table 189=(P.nodeColumn .H ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=189 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (189:ℕ)≠0),dite_eq_right none]
    rfl
  have at234 : packedPoint P rfl table 234=(P.nodeColumn .H ⟨50,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=234 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (234:ℕ)≠0),dite_eq_right none]
    rfl
  have at235 : packedPoint P rfl table 235=(P.nodeColumn .H ⟨51,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=235 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (235:ℕ)≠0),dite_eq_right none]
    rfl
  have at236 : packedPoint P rfl table 236=(P.nodeColumn .H ⟨52,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=236 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (236:ℕ)≠0),dite_eq_right none]
    rfl
  have at237 : packedPoint P rfl table 237=(P.nodeColumn .H ⟨53,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=237 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (237:ℕ)≠0),dite_eq_right none]
    rfl
  have at238 : packedPoint P rfl table 238=(P.nodeColumn .H ⟨54,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=238 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (238:ℕ)≠0),dite_eq_right none]
    rfl
  have at239 : packedPoint P rfl table 239=(P.nodeColumn .H ⟨55,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=239 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (239:ℕ)≠0),dite_eq_right none]
    rfl
  have at240 : packedPoint P rfl table 240=(P.nodeColumn .H ⟨56,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=240 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (240:ℕ)≠0),dite_eq_right none]
    rfl
  have at241 : packedPoint P rfl table 241=(P.nodeColumn .H ⟨57,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=241 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (241:ℕ)≠0),dite_eq_right none]
    rfl
  have at242 : packedPoint P rfl table 242=(P.nodeColumn .H ⟨58,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=242 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (242:ℕ)≠0),dite_eq_right none]
    rfl
  have at243 : packedPoint P rfl table 243=(P.nodeColumn .H ⟨59,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=243 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (243:ℕ)≠0),dite_eq_right none]
    rfl
  have at190 : packedPoint P rfl table 190=(P.nodeColumn .H ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=190 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (190:ℕ)≠0),dite_eq_right none]
    rfl
  have at244 : packedPoint P rfl table 244=(P.nodeColumn .H ⟨60,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=244 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (244:ℕ)≠0),dite_eq_right none]
    rfl
  have at245 : packedPoint P rfl table 245=(P.nodeColumn .H ⟨61,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=245 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (245:ℕ)≠0),dite_eq_right none]
    rfl
  have at246 : packedPoint P rfl table 246=(P.nodeColumn .H ⟨62,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=246 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (246:ℕ)≠0),dite_eq_right none]
    rfl
  have at247 : packedPoint P rfl table 247=(P.nodeColumn .H ⟨63,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=247 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (247:ℕ)≠0),dite_eq_right none]
    rfl
  have at248 : packedPoint P rfl table 248=(P.nodeColumn .H ⟨64,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=248 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (248:ℕ)≠0),dite_eq_right none]
    rfl
  have at249 : packedPoint P rfl table 249=(P.nodeColumn .H ⟨65,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=249 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (249:ℕ)≠0),dite_eq_right none]
    rfl
  have at250 : packedPoint P rfl table 250=(P.nodeColumn .H ⟨66,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=250 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (250:ℕ)≠0),dite_eq_right none]
    rfl
  have at251 : packedPoint P rfl table 251=(P.nodeColumn .H ⟨67,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=251 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (251:ℕ)≠0),dite_eq_right none]
    rfl
  have at191 : packedPoint P rfl table 191=(P.nodeColumn .H ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=191 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (191:ℕ)≠0),dite_eq_right none]
    rfl
  have at192 : packedPoint P rfl table 192=(P.nodeColumn .H ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=192 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (192:ℕ)≠0),dite_eq_right none]
    rfl
  have at193 : packedPoint P rfl table 193=(P.nodeColumn .H ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=193 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (193:ℕ)≠0),dite_eq_right none]
    rfl
  have at404 : packedPoint P rfl table 404=(P.nodeColumn .T ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=404 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (404:ℕ)≠0),dite_eq_right none]
    rfl
  have at405 : packedPoint P rfl table 405=(P.nodeColumn .T ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=405 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (405:ℕ)≠0),dite_eq_right none]
    rfl
  have at414 : packedPoint P rfl table 414=(P.nodeColumn .T ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=414 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (414:ℕ)≠0),dite_eq_right none]
    rfl
  have at415 : packedPoint P rfl table 415=(P.nodeColumn .T ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=415 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (415:ℕ)≠0),dite_eq_right none]
    rfl
  have at416 : packedPoint P rfl table 416=(P.nodeColumn .T ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=416 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (416:ℕ)≠0),dite_eq_right none]
    rfl
  have at417 : packedPoint P rfl table 417=(P.nodeColumn .T ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=417 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (417:ℕ)≠0),dite_eq_right none]
    rfl
  have at418 : packedPoint P rfl table 418=(P.nodeColumn .T ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=418 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (418:ℕ)≠0),dite_eq_right none]
    rfl
  have at419 : packedPoint P rfl table 419=(P.nodeColumn .T ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=419 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (419:ℕ)≠0),dite_eq_right none]
    rfl
  have at420 : packedPoint P rfl table 420=(P.nodeColumn .T ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=420 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (420:ℕ)≠0),dite_eq_right none]
    rfl
  have at421 : packedPoint P rfl table 421=(P.nodeColumn .T ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=421 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (421:ℕ)≠0),dite_eq_right none]
    rfl
  have at422 : packedPoint P rfl table 422=(P.nodeColumn .T ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=422 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (422:ℕ)≠0),dite_eq_right none]
    rfl
  have at423 : packedPoint P rfl table 423=(P.nodeColumn .T ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=423 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (423:ℕ)≠0),dite_eq_right none]
    rfl
  have at406 : packedPoint P rfl table 406=(P.nodeColumn .T ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=406 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (406:ℕ)≠0),dite_eq_right none]
    rfl
  have at424 : packedPoint P rfl table 424=(P.nodeColumn .T ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=424 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (424:ℕ)≠0),dite_eq_right none]
    rfl
  have at425 : packedPoint P rfl table 425=(P.nodeColumn .T ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=425 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (425:ℕ)≠0),dite_eq_right none]
    rfl
  have at426 : packedPoint P rfl table 426=(P.nodeColumn .T ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=426 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (426:ℕ)≠0),dite_eq_right none]
    rfl
  have at427 : packedPoint P rfl table 427=(P.nodeColumn .T ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=427 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (427:ℕ)≠0),dite_eq_right none]
    rfl
  have at428 : packedPoint P rfl table 428=(P.nodeColumn .T ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=428 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (428:ℕ)≠0),dite_eq_right none]
    rfl
  have at429 : packedPoint P rfl table 429=(P.nodeColumn .T ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=429 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (429:ℕ)≠0),dite_eq_right none]
    rfl
  have at430 : packedPoint P rfl table 430=(P.nodeColumn .T ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=430 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (430:ℕ)≠0),dite_eq_right none]
    rfl
  have at431 : packedPoint P rfl table 431=(P.nodeColumn .T ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=431 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (431:ℕ)≠0),dite_eq_right none]
    rfl
  have at432 : packedPoint P rfl table 432=(P.nodeColumn .T ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=432 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (432:ℕ)≠0),dite_eq_right none]
    rfl
  have at433 : packedPoint P rfl table 433=(P.nodeColumn .T ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=433 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (433:ℕ)≠0),dite_eq_right none]
    rfl
  have at407 : packedPoint P rfl table 407=(P.nodeColumn .T ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=407 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (407:ℕ)≠0),dite_eq_right none]
    rfl
  have at434 : packedPoint P rfl table 434=(P.nodeColumn .T ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=434 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (434:ℕ)≠0),dite_eq_right none]
    rfl
  have at435 : packedPoint P rfl table 435=(P.nodeColumn .T ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=435 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (435:ℕ)≠0),dite_eq_right none]
    rfl
  have at408 : packedPoint P rfl table 408=(P.nodeColumn .T ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=408 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (408:ℕ)≠0),dite_eq_right none]
    rfl
  have at444 : packedPoint P rfl table 444=(P.nodeColumn .T ⟨40,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=444 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (444:ℕ)≠0),dite_eq_right none]
    rfl
  have at445 : packedPoint P rfl table 445=(P.nodeColumn .T ⟨41,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=445 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (445:ℕ)≠0),dite_eq_right none]
    rfl
  have at446 : packedPoint P rfl table 446=(P.nodeColumn .T ⟨42,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=446 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (446:ℕ)≠0),dite_eq_right none]
    rfl
  have at447 : packedPoint P rfl table 447=(P.nodeColumn .T ⟨43,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=447 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (447:ℕ)≠0),dite_eq_right none]
    rfl
  have at448 : packedPoint P rfl table 448=(P.nodeColumn .T ⟨44,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=448 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (448:ℕ)≠0),dite_eq_right none]
    rfl
  have at449 : packedPoint P rfl table 449=(P.nodeColumn .T ⟨45,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=449 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (449:ℕ)≠0),dite_eq_right none]
    rfl
  have at450 : packedPoint P rfl table 450=(P.nodeColumn .T ⟨46,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=450 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (450:ℕ)≠0),dite_eq_right none]
    rfl
  have at451 : packedPoint P rfl table 451=(P.nodeColumn .T ⟨47,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=451 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (451:ℕ)≠0),dite_eq_right none]
    rfl
  have at452 : packedPoint P rfl table 452=(P.nodeColumn .T ⟨48,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=452 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (452:ℕ)≠0),dite_eq_right none]
    rfl
  have at453 : packedPoint P rfl table 453=(P.nodeColumn .T ⟨49,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=453 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (453:ℕ)≠0),dite_eq_right none]
    rfl
  have at409 : packedPoint P rfl table 409=(P.nodeColumn .T ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=409 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (409:ℕ)≠0),dite_eq_right none]
    rfl
  have at454 : packedPoint P rfl table 454=(P.nodeColumn .T ⟨50,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=454 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (454:ℕ)≠0),dite_eq_right none]
    rfl
  have at455 : packedPoint P rfl table 455=(P.nodeColumn .T ⟨51,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=455 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (455:ℕ)≠0),dite_eq_right none]
    rfl
  have at456 : packedPoint P rfl table 456=(P.nodeColumn .T ⟨52,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=456 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (456:ℕ)≠0),dite_eq_right none]
    rfl
  have at457 : packedPoint P rfl table 457=(P.nodeColumn .T ⟨53,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=457 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (457:ℕ)≠0),dite_eq_right none]
    rfl
  have at458 : packedPoint P rfl table 458=(P.nodeColumn .T ⟨54,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=458 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (458:ℕ)≠0),dite_eq_right none]
    rfl
  have at459 : packedPoint P rfl table 459=(P.nodeColumn .T ⟨55,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=459 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (459:ℕ)≠0),dite_eq_right none]
    rfl
  have at460 : packedPoint P rfl table 460=(P.nodeColumn .T ⟨56,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=460 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (460:ℕ)≠0),dite_eq_right none]
    rfl
  have at461 : packedPoint P rfl table 461=(P.nodeColumn .T ⟨57,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=461 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (461:ℕ)≠0),dite_eq_right none]
    rfl
  have at462 : packedPoint P rfl table 462=(P.nodeColumn .T ⟨58,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=462 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (462:ℕ)≠0),dite_eq_right none]
    rfl
  have at463 : packedPoint P rfl table 463=(P.nodeColumn .T ⟨59,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=463 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (463:ℕ)≠0),dite_eq_right none]
    rfl
  have at410 : packedPoint P rfl table 410=(P.nodeColumn .T ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=410 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (410:ℕ)≠0),dite_eq_right none]
    rfl
  have at464 : packedPoint P rfl table 464=(P.nodeColumn .T ⟨60,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=464 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (464:ℕ)≠0),dite_eq_right none]
    rfl
  have at465 : packedPoint P rfl table 465=(P.nodeColumn .T ⟨61,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=465 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (465:ℕ)≠0),dite_eq_right none]
    rfl
  have at466 : packedPoint P rfl table 466=(P.nodeColumn .T ⟨62,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=466 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (466:ℕ)≠0),dite_eq_right none]
    rfl
  have at467 : packedPoint P rfl table 467=(P.nodeColumn .T ⟨63,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=467 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (467:ℕ)≠0),dite_eq_right none]
    rfl
  have at468 : packedPoint P rfl table 468=(P.nodeColumn .T ⟨64,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=468 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (468:ℕ)≠0),dite_eq_right none]
    rfl
  have at469 : packedPoint P rfl table 469=(P.nodeColumn .T ⟨65,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=469 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (469:ℕ)≠0),dite_eq_right none]
    rfl
  have at470 : packedPoint P rfl table 470=(P.nodeColumn .T ⟨66,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=470 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (470:ℕ)≠0),dite_eq_right none]
    rfl
  have at471 : packedPoint P rfl table 471=(P.nodeColumn .T ⟨67,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=471 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (471:ℕ)≠0),dite_eq_right none]
    rfl
  have at472 : packedPoint P rfl table 472=(P.nodeColumn .T ⟨68,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=472 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (472:ℕ)≠0),dite_eq_right none]
    rfl
  have at473 : packedPoint P rfl table 473=(P.nodeColumn .T ⟨69,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=473 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (473:ℕ)≠0),dite_eq_right none]
    rfl
  have at411 : packedPoint P rfl table 411=(P.nodeColumn .T ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=411 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (411:ℕ)≠0),dite_eq_right none]
    rfl
  have at474 : packedPoint P rfl table 474=(P.nodeColumn .T ⟨70,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=474 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (474:ℕ)≠0),dite_eq_right none]
    rfl
  have at475 : packedPoint P rfl table 475=(P.nodeColumn .T ⟨71,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=475 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (475:ℕ)≠0),dite_eq_right none]
    rfl
  have at412 : packedPoint P rfl table 412=(P.nodeColumn .T ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=412 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (412:ℕ)≠0),dite_eq_right none]
    rfl
  have at413 : packedPoint P rfl table 413=(P.nodeColumn .T ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=413 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (413:ℕ)≠0),dite_eq_right none]
    rfl
  have at826 : packedPoint P rfl table 826=(P.nodePole (nodePaletteIndex 45) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=826 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (826:ℕ)≠0),dite_eq_right none]
    rfl
  have at827 : packedPoint P rfl table 827=(P.nodePole (nodePaletteIndex 46) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=827 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (827:ℕ)≠0),dite_eq_right none]
    rfl
  have at836 : packedPoint P rfl table 836=(P.nodePole (nodePaletteIndex 55) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=836 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (836:ℕ)≠0),dite_eq_right none]
    rfl
  have at837 : packedPoint P rfl table 837=(P.nodePole (nodePaletteIndex 56) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=837 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (837:ℕ)≠0),dite_eq_right none]
    rfl
  have at838 : packedPoint P rfl table 838=(P.nodePole (nodePaletteIndex 57) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=838 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (838:ℕ)≠0),dite_eq_right none]
    rfl
  have at839 : packedPoint P rfl table 839=(P.nodePole (nodePaletteIndex 58) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=839 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (839:ℕ)≠0),dite_eq_right none]
    rfl
  have at840 : packedPoint P rfl table 840=(P.nodePole (nodePaletteIndex 59) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=840 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (840:ℕ)≠0),dite_eq_right none]
    rfl
  have at841 : packedPoint P rfl table 841=(P.nodePole (nodePaletteIndex 60) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=841 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (841:ℕ)≠0),dite_eq_right none]
    rfl
  have at842 : packedPoint P rfl table 842=(P.nodePole (nodePaletteIndex 61) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=842 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (842:ℕ)≠0),dite_eq_right none]
    rfl
  have at843 : packedPoint P rfl table 843=(P.nodePole (nodePaletteIndex 62) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=843 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (843:ℕ)≠0),dite_eq_right none]
    rfl
  have at844 : packedPoint P rfl table 844=(P.nodePole (nodePaletteIndex 63) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=844 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (844:ℕ)≠0),dite_eq_right none]
    rfl
  have at845 : packedPoint P rfl table 845=(P.nodePole (nodePaletteIndex 64) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=845 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (845:ℕ)≠0),dite_eq_right none]
    rfl
  have at828 : packedPoint P rfl table 828=(P.nodePole (nodePaletteIndex 47) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=828 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (828:ℕ)≠0),dite_eq_right none]
    rfl
  have at846 : packedPoint P rfl table 846=(P.nodePole (nodePaletteIndex 65) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=846 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (846:ℕ)≠0),dite_eq_right none]
    rfl
  have at829 : packedPoint P rfl table 829=(P.nodePole (nodePaletteIndex 48) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=829 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (829:ℕ)≠0),dite_eq_right none]
    rfl
  have at830 : packedPoint P rfl table 830=(P.nodePole (nodePaletteIndex 49) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=830 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (830:ℕ)≠0),dite_eq_right none]
    rfl
  have at831 : packedPoint P rfl table 831=(P.nodePole (nodePaletteIndex 50) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=831 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (831:ℕ)≠0),dite_eq_right none]
    rfl
  have at832 : packedPoint P rfl table 832=(P.nodePole (nodePaletteIndex 51) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=832 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (832:ℕ)≠0),dite_eq_right none]
    rfl
  have at833 : packedPoint P rfl table 833=(P.nodePole (nodePaletteIndex 52) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=833 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (833:ℕ)≠0),dite_eq_right none]
    rfl
  have at834 : packedPoint P rfl table 834=(P.nodePole (nodePaletteIndex 53) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=834 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (834:ℕ)≠0),dite_eq_right none]
    rfl
  have at835 : packedPoint P rfl table 835=(P.nodePole (nodePaletteIndex 54) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=835 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (835:ℕ)≠0),dite_eq_right none]
    rfl
  have at378 : packedPoint P rfl table 378=(P.nodePole (nodePaletteIndex 0) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=378 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (378:ℕ)≠0),dite_eq_right none]
    rfl
  have at379 : packedPoint P rfl table 379=(P.nodePole (nodePaletteIndex 1) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=379 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (379:ℕ)≠0),dite_eq_right none]
    rfl
  have at388 : packedPoint P rfl table 388=(P.nodePole (nodePaletteIndex 10) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=388 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (388:ℕ)≠0),dite_eq_right none]
    rfl
  have at389 : packedPoint P rfl table 389=(P.nodePole (nodePaletteIndex 11) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=389 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (389:ℕ)≠0),dite_eq_right none]
    rfl
  have at390 : packedPoint P rfl table 390=(P.nodePole (nodePaletteIndex 12) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=390 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (390:ℕ)≠0),dite_eq_right none]
    rfl
  have at391 : packedPoint P rfl table 391=(P.nodePole (nodePaletteIndex 13) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=391 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (391:ℕ)≠0),dite_eq_right none]
    rfl
  have at392 : packedPoint P rfl table 392=(P.nodePole (nodePaletteIndex 14) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=392 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (392:ℕ)≠0),dite_eq_right none]
    rfl
  have at393 : packedPoint P rfl table 393=(P.nodePole (nodePaletteIndex 15) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=393 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (393:ℕ)≠0),dite_eq_right none]
    rfl
  have at394 : packedPoint P rfl table 394=(P.nodePole (nodePaletteIndex 16) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=394 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (394:ℕ)≠0),dite_eq_right none]
    rfl
  have at395 : packedPoint P rfl table 395=(P.nodePole (nodePaletteIndex 17) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=395 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (395:ℕ)≠0),dite_eq_right none]
    rfl
  have at396 : packedPoint P rfl table 396=(P.nodePole (nodePaletteIndex 18) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=396 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (396:ℕ)≠0),dite_eq_right none]
    rfl
  have at397 : packedPoint P rfl table 397=(P.nodePole (nodePaletteIndex 19) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=397 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (397:ℕ)≠0),dite_eq_right none]
    rfl
  have at380 : packedPoint P rfl table 380=(P.nodePole (nodePaletteIndex 2) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=380 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (380:ℕ)≠0),dite_eq_right none]
    rfl
  have at398 : packedPoint P rfl table 398=(P.nodePole (nodePaletteIndex 20) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=398 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (398:ℕ)≠0),dite_eq_right none]
    rfl
  have at399 : packedPoint P rfl table 399=(P.nodePole (nodePaletteIndex 21) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=399 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (399:ℕ)≠0),dite_eq_right none]
    rfl
  have at381 : packedPoint P rfl table 381=(P.nodePole (nodePaletteIndex 3) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=381 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (381:ℕ)≠0),dite_eq_right none]
    rfl
  have at382 : packedPoint P rfl table 382=(P.nodePole (nodePaletteIndex 4) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=382 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (382:ℕ)≠0),dite_eq_right none]
    rfl
  have at383 : packedPoint P rfl table 383=(P.nodePole (nodePaletteIndex 5) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=383 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (383:ℕ)≠0),dite_eq_right none]
    rfl
  have at384 : packedPoint P rfl table 384=(P.nodePole (nodePaletteIndex 6) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=384 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (384:ℕ)≠0),dite_eq_right none]
    rfl
  have at385 : packedPoint P rfl table 385=(P.nodePole (nodePaletteIndex 7) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=385 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (385:ℕ)≠0),dite_eq_right none]
    rfl
  have at386 : packedPoint P rfl table 386=(P.nodePole (nodePaletteIndex 8) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=386 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (386:ℕ)≠0),dite_eq_right none]
    rfl
  have at387 : packedPoint P rfl table 387=(P.nodePole (nodePaletteIndex 9) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=387 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (387:ℕ)≠0),dite_eq_right none]
    rfl
  have at602 : packedPoint P rfl table 602=(P.nodePole (nodePaletteIndex 22) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=602 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (602:ℕ)≠0),dite_eq_right none]
    rfl
  have at603 : packedPoint P rfl table 603=(P.nodePole (nodePaletteIndex 23) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=603 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (603:ℕ)≠0),dite_eq_right none]
    rfl
  have at612 : packedPoint P rfl table 612=(P.nodePole (nodePaletteIndex 32) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=612 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (612:ℕ)≠0),dite_eq_right none]
    rfl
  have at613 : packedPoint P rfl table 613=(P.nodePole (nodePaletteIndex 33) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=613 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (613:ℕ)≠0),dite_eq_right none]
    rfl
  have at614 : packedPoint P rfl table 614=(P.nodePole (nodePaletteIndex 34) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=614 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (614:ℕ)≠0),dite_eq_right none]
    rfl
  have at615 : packedPoint P rfl table 615=(P.nodePole (nodePaletteIndex 35) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=615 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (615:ℕ)≠0),dite_eq_right none]
    rfl
  have at616 : packedPoint P rfl table 616=(P.nodePole (nodePaletteIndex 36) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=616 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (616:ℕ)≠0),dite_eq_right none]
    rfl
  have at617 : packedPoint P rfl table 617=(P.nodePole (nodePaletteIndex 37) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=617 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (617:ℕ)≠0),dite_eq_right none]
    rfl
  have at618 : packedPoint P rfl table 618=(P.nodePole (nodePaletteIndex 38) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=618 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (618:ℕ)≠0),dite_eq_right none]
    rfl
  have at619 : packedPoint P rfl table 619=(P.nodePole (nodePaletteIndex 39) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=619 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (619:ℕ)≠0),dite_eq_right none]
    rfl
  have at620 : packedPoint P rfl table 620=(P.nodePole (nodePaletteIndex 40) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=620 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (620:ℕ)≠0),dite_eq_right none]
    rfl
  have at621 : packedPoint P rfl table 621=(P.nodePole (nodePaletteIndex 41) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=621 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (621:ℕ)≠0),dite_eq_right none]
    rfl
  have at604 : packedPoint P rfl table 604=(P.nodePole (nodePaletteIndex 24) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=604 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (604:ℕ)≠0),dite_eq_right none]
    rfl
  have at622 : packedPoint P rfl table 622=(P.nodePole (nodePaletteIndex 42) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=622 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (622:ℕ)≠0),dite_eq_right none]
    rfl
  have at623 : packedPoint P rfl table 623=(P.nodePole (nodePaletteIndex 43) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=623 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (623:ℕ)≠0),dite_eq_right none]
    rfl
  have at624 : packedPoint P rfl table 624=(P.nodePole (nodePaletteIndex 44) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=624 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (624:ℕ)≠0),dite_eq_right none]
    rfl
  have at605 : packedPoint P rfl table 605=(P.nodePole (nodePaletteIndex 25) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=605 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (605:ℕ)≠0),dite_eq_right none]
    rfl
  have at606 : packedPoint P rfl table 606=(P.nodePole (nodePaletteIndex 26) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=606 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (606:ℕ)≠0),dite_eq_right none]
    rfl
  have at607 : packedPoint P rfl table 607=(P.nodePole (nodePaletteIndex 27) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=607 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (607:ℕ)≠0),dite_eq_right none]
    rfl
  have at608 : packedPoint P rfl table 608=(P.nodePole (nodePaletteIndex 28) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=608 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (608:ℕ)≠0),dite_eq_right none]
    rfl
  have at609 : packedPoint P rfl table 609=(P.nodePole (nodePaletteIndex 29) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=609 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (609:ℕ)≠0),dite_eq_right none]
    rfl
  have at610 : packedPoint P rfl table 610=(P.nodePole (nodePaletteIndex 30) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=610 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (610:ℕ)≠0),dite_eq_right none]
    rfl
  have at611 : packedPoint P rfl table 611=(P.nodePole (nodePaletteIndex 31) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=611 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (611:ℕ)≠0),dite_eq_right none]
    rfl
  have at850 : packedPoint P rfl table 850=((P.originalBig 2).pole:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=850 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (850:ℕ)≠0),dite_eq_right none]
    rfl
  have at403 : packedPoint P rfl table 403=((P.originalBig 0).pole:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=403 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (403:ℕ)≠0),dite_eq_right none]
    rfl
  have at628 : packedPoint P rfl table 628=((P.originalBig 1).pole:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=628 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (628:ℕ)≠0),dite_eq_right none]
    rfl
  have at182 : packedPoint P rfl table 182=(P.exteriorBig.pole:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=182 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (182:ℕ)≠0),dite_eq_right none]
    rfl
  have at8 : packedPoint P rfl table 8=P.scalar 8 := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=8 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (8:ℕ)≠0),dite_eq_right none]
    rfl
  have at13 : packedPoint P rfl table 13=(P.extColumn ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=13 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (13:ℕ)≠0),dite_eq_right none]
    rfl
  have at14 : packedPoint P rfl table 14=(P.extColumn ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=14 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (14:ℕ)≠0),dite_eq_right none]
    rfl
  have at23 : packedPoint P rfl table 23=(P.extColumn ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=23 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (23:ℕ)≠0),dite_eq_right none]
    rfl
  have at24 : packedPoint P rfl table 24=(P.extColumn ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=24 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (24:ℕ)≠0),dite_eq_right none]
    rfl
  have at25 : packedPoint P rfl table 25=(P.extColumn ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=25 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (25:ℕ)≠0),dite_eq_right none]
    rfl
  have at26 : packedPoint P rfl table 26=(P.extColumn ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=26 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (26:ℕ)≠0),dite_eq_right none]
    rfl
  have at27 : packedPoint P rfl table 27=(P.extColumn ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=27 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (27:ℕ)≠0),dite_eq_right none]
    rfl
  have at28 : packedPoint P rfl table 28=(P.extColumn ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=28 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (28:ℕ)≠0),dite_eq_right none]
    rfl
  have at29 : packedPoint P rfl table 29=(P.extColumn ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=29 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (29:ℕ)≠0),dite_eq_right none]
    rfl
  have at30 : packedPoint P rfl table 30=(P.extColumn ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=30 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (30:ℕ)≠0),dite_eq_right none]
    rfl
  have at31 : packedPoint P rfl table 31=(P.extColumn ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=31 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (31:ℕ)≠0),dite_eq_right none]
    rfl
  have at32 : packedPoint P rfl table 32=(P.extColumn ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=32 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (32:ℕ)≠0),dite_eq_right none]
    rfl
  have at15 : packedPoint P rfl table 15=(P.extColumn ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=15 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (15:ℕ)≠0),dite_eq_right none]
    rfl
  have at33 : packedPoint P rfl table 33=(P.extColumn ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=33 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (33:ℕ)≠0),dite_eq_right none]
    rfl
  have at34 : packedPoint P rfl table 34=(P.extColumn ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=34 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (34:ℕ)≠0),dite_eq_right none]
    rfl
  have at35 : packedPoint P rfl table 35=(P.extColumn ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=35 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (35:ℕ)≠0),dite_eq_right none]
    rfl
  have at36 : packedPoint P rfl table 36=(P.extColumn ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=36 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (36:ℕ)≠0),dite_eq_right none]
    rfl
  have at37 : packedPoint P rfl table 37=(P.extColumn ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=37 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (37:ℕ)≠0),dite_eq_right none]
    rfl
  have at38 : packedPoint P rfl table 38=(P.extColumn ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=38 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (38:ℕ)≠0),dite_eq_right none]
    rfl
  have at39 : packedPoint P rfl table 39=(P.extColumn ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=39 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (39:ℕ)≠0),dite_eq_right none]
    rfl
  have at40 : packedPoint P rfl table 40=(P.extColumn ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=40 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (40:ℕ)≠0),dite_eq_right none]
    rfl
  have at41 : packedPoint P rfl table 41=(P.extColumn ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=41 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (41:ℕ)≠0),dite_eq_right none]
    rfl
  have at42 : packedPoint P rfl table 42=(P.extColumn ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=42 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (42:ℕ)≠0),dite_eq_right none]
    rfl
  have at16 : packedPoint P rfl table 16=(P.extColumn ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=16 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (16:ℕ)≠0),dite_eq_right none]
    rfl
  have at43 : packedPoint P rfl table 43=(P.extColumn ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=43 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (43:ℕ)≠0),dite_eq_right none]
    rfl
  have at44 : packedPoint P rfl table 44=(P.extColumn ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=44 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (44:ℕ)≠0),dite_eq_right none]
    rfl
  have at45 : packedPoint P rfl table 45=(P.extColumn ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=45 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (45:ℕ)≠0),dite_eq_right none]
    rfl
  have at46 : packedPoint P rfl table 46=(P.extColumn ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=46 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (46:ℕ)≠0),dite_eq_right none]
    rfl
  have at17 : packedPoint P rfl table 17=(P.extColumn ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=17 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (17:ℕ)≠0),dite_eq_right none]
    rfl
  have at56 : packedPoint P rfl table 56=(P.extColumn ⟨43,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=56 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (56:ℕ)≠0),dite_eq_right none]
    rfl
  have at57 : packedPoint P rfl table 57=(P.extColumn ⟨44,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=57 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (57:ℕ)≠0),dite_eq_right none]
    rfl
  have at58 : packedPoint P rfl table 58=(P.extColumn ⟨45,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=58 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (58:ℕ)≠0),dite_eq_right none]
    rfl
  have at59 : packedPoint P rfl table 59=(P.extColumn ⟨46,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=59 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (59:ℕ)≠0),dite_eq_right none]
    rfl
  have at60 : packedPoint P rfl table 60=(P.extColumn ⟨47,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=60 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (60:ℕ)≠0),dite_eq_right none]
    rfl
  have at61 : packedPoint P rfl table 61=(P.extColumn ⟨48,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=61 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (61:ℕ)≠0),dite_eq_right none]
    rfl
  have at62 : packedPoint P rfl table 62=(P.extColumn ⟨49,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=62 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (62:ℕ)≠0),dite_eq_right none]
    rfl
  have at18 : packedPoint P rfl table 18=(P.extColumn ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=18 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (18:ℕ)≠0),dite_eq_right none]
    rfl
  have at63 : packedPoint P rfl table 63=(P.extColumn ⟨50,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=63 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (63:ℕ)≠0),dite_eq_right none]
    rfl
  have at64 : packedPoint P rfl table 64=(P.extColumn ⟨51,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=64 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (64:ℕ)≠0),dite_eq_right none]
    rfl
  have at65 : packedPoint P rfl table 65=(P.extColumn ⟨52,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=65 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (65:ℕ)≠0),dite_eq_right none]
    rfl
  have at66 : packedPoint P rfl table 66=(P.extColumn ⟨53,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=66 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (66:ℕ)≠0),dite_eq_right none]
    rfl
  have at67 : packedPoint P rfl table 67=(P.extColumn ⟨54,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=67 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (67:ℕ)≠0),dite_eq_right none]
    rfl
  have at68 : packedPoint P rfl table 68=(P.extColumn ⟨55,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=68 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (68:ℕ)≠0),dite_eq_right none]
    rfl
  have at69 : packedPoint P rfl table 69=(P.extColumn ⟨56,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=69 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (69:ℕ)≠0),dite_eq_right none]
    rfl
  have at70 : packedPoint P rfl table 70=(P.extColumn ⟨57,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=70 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (70:ℕ)≠0),dite_eq_right none]
    rfl
  have at71 : packedPoint P rfl table 71=(P.extColumn ⟨58,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=71 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (71:ℕ)≠0),dite_eq_right none]
    rfl
  have at72 : packedPoint P rfl table 72=(P.extColumn ⟨59,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=72 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (72:ℕ)≠0),dite_eq_right none]
    rfl
  have at19 : packedPoint P rfl table 19=(P.extColumn ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=19 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (19:ℕ)≠0),dite_eq_right none]
    rfl
  have at73 : packedPoint P rfl table 73=(P.extColumn ⟨60,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=73 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (73:ℕ)≠0),dite_eq_right none]
    rfl
  have at74 : packedPoint P rfl table 74=(P.extColumn ⟨61,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=74 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (74:ℕ)≠0),dite_eq_right none]
    rfl
  have at75 : packedPoint P rfl table 75=(P.extColumn ⟨62,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=75 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (75:ℕ)≠0),dite_eq_right none]
    rfl
  have at76 : packedPoint P rfl table 76=(P.extColumn ⟨63,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=76 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (76:ℕ)≠0),dite_eq_right none]
    rfl
  have at77 : packedPoint P rfl table 77=(P.extColumn ⟨64,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=77 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (77:ℕ)≠0),dite_eq_right none]
    rfl
  have at78 : packedPoint P rfl table 78=(P.extColumn ⟨65,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=78 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (78:ℕ)≠0),dite_eq_right none]
    rfl
  have at79 : packedPoint P rfl table 79=(P.extColumn ⟨66,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=79 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (79:ℕ)≠0),dite_eq_right none]
    rfl
  have at80 : packedPoint P rfl table 80=(P.extColumn ⟨67,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=80 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (80:ℕ)≠0),dite_eq_right none]
    rfl
  have at81 : packedPoint P rfl table 81=(P.extColumn ⟨68,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=81 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (81:ℕ)≠0),dite_eq_right none]
    rfl
  have at82 : packedPoint P rfl table 82=(P.extColumn ⟨69,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=82 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (82:ℕ)≠0),dite_eq_right none]
    rfl
  have at20 : packedPoint P rfl table 20=(P.extColumn ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=20 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (20:ℕ)≠0),dite_eq_right none]
    rfl
  have at83 : packedPoint P rfl table 83=(P.extColumn ⟨70,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=83 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (83:ℕ)≠0),dite_eq_right none]
    rfl
  have at84 : packedPoint P rfl table 84=(P.extColumn ⟨71,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=84 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (84:ℕ)≠0),dite_eq_right none]
    rfl
  have at85 : packedPoint P rfl table 85=(P.extColumn ⟨72,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=85 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (85:ℕ)≠0),dite_eq_right none]
    rfl
  have at86 : packedPoint P rfl table 86=(P.extColumn ⟨73,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=86 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (86:ℕ)≠0),dite_eq_right none]
    rfl
  have at87 : packedPoint P rfl table 87=(P.extColumn ⟨74,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=87 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (87:ℕ)≠0),dite_eq_right none]
    rfl
  have at88 : packedPoint P rfl table 88=(P.extColumn ⟨75,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=88 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (88:ℕ)≠0),dite_eq_right none]
    rfl
  have at89 : packedPoint P rfl table 89=(P.extColumn ⟨76,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=89 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (89:ℕ)≠0),dite_eq_right none]
    rfl
  have at90 : packedPoint P rfl table 90=(P.extColumn ⟨77,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=90 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (90:ℕ)≠0),dite_eq_right none]
    rfl
  have at91 : packedPoint P rfl table 91=(P.extColumn ⟨78,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=91 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (91:ℕ)≠0),dite_eq_right none]
    rfl
  have at92 : packedPoint P rfl table 92=(P.extColumn ⟨79,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=92 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (92:ℕ)≠0),dite_eq_right none]
    rfl
  have at21 : packedPoint P rfl table 21=(P.extColumn ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=21 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (21:ℕ)≠0),dite_eq_right none]
    rfl
  have at93 : packedPoint P rfl table 93=(P.extColumn ⟨80,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=93 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (93:ℕ)≠0),dite_eq_right none]
    rfl
  have at22 : packedPoint P rfl table 22=(P.extColumn ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=22 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (22:ℕ)≠0),dite_eq_right none]
    rfl
  have at148 : packedPoint P rfl table 148=(P.extPole 0 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=148 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (148:ℕ)≠0),dite_eq_right none]
    rfl
  have at149 : packedPoint P rfl table 149=(P.extPole 1 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=149 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (149:ℕ)≠0),dite_eq_right none]
    rfl
  have at158 : packedPoint P rfl table 158=(P.extPole 10 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=158 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (158:ℕ)≠0),dite_eq_right none]
    rfl
  have at159 : packedPoint P rfl table 159=(P.extPole 11 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=159 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (159:ℕ)≠0),dite_eq_right none]
    rfl
  have at160 : packedPoint P rfl table 160=(P.extPole 12 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=160 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (160:ℕ)≠0),dite_eq_right none]
    rfl
  have at161 : packedPoint P rfl table 161=(P.extPole 13 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=161 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (161:ℕ)≠0),dite_eq_right none]
    rfl
  have at162 : packedPoint P rfl table 162=(P.extPole 14 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=162 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (162:ℕ)≠0),dite_eq_right none]
    rfl
  have at163 : packedPoint P rfl table 163=(P.extPole 15 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=163 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (163:ℕ)≠0),dite_eq_right none]
    rfl
  have at164 : packedPoint P rfl table 164=(P.extPole 16 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=164 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (164:ℕ)≠0),dite_eq_right none]
    rfl
  have at165 : packedPoint P rfl table 165=(P.extPole 17 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=165 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (165:ℕ)≠0),dite_eq_right none]
    rfl
  have at166 : packedPoint P rfl table 166=(P.extPole 18 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=166 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (166:ℕ)≠0),dite_eq_right none]
    rfl
  have at167 : packedPoint P rfl table 167=(P.extPole 19 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=167 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (167:ℕ)≠0),dite_eq_right none]
    rfl
  have at150 : packedPoint P rfl table 150=(P.extPole 2 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=150 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (150:ℕ)≠0),dite_eq_right none]
    rfl
  have at168 : packedPoint P rfl table 168=(P.extPole 20 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=168 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (168:ℕ)≠0),dite_eq_right none]
    rfl
  have at169 : packedPoint P rfl table 169=(P.extPole 21 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=169 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (169:ℕ)≠0),dite_eq_right none]
    rfl
  have at170 : packedPoint P rfl table 170=(P.extPole 22 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=170 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (170:ℕ)≠0),dite_eq_right none]
    rfl
  have at171 : packedPoint P rfl table 171=(P.extPole 23 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=171 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (171:ℕ)≠0),dite_eq_right none]
    rfl
  have at172 : packedPoint P rfl table 172=(P.extPole 24 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=172 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (172:ℕ)≠0),dite_eq_right none]
    rfl
  have at173 : packedPoint P rfl table 173=(P.extPole 25 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=173 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (173:ℕ)≠0),dite_eq_right none]
    rfl
  have at174 : packedPoint P rfl table 174=(P.extPole 26 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=174 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (174:ℕ)≠0),dite_eq_right none]
    rfl
  have at175 : packedPoint P rfl table 175=(P.extPole 27 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=175 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (175:ℕ)≠0),dite_eq_right none]
    rfl
  have at176 : packedPoint P rfl table 176=(P.extPole 28 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=176 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (176:ℕ)≠0),dite_eq_right none]
    rfl
  have at177 : packedPoint P rfl table 177=(P.extPole 29 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=177 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (177:ℕ)≠0),dite_eq_right none]
    rfl
  have at151 : packedPoint P rfl table 151=(P.extPole 3 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=151 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (151:ℕ)≠0),dite_eq_right none]
    rfl
  have at178 : packedPoint P rfl table 178=(P.extPole 30 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=178 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (178:ℕ)≠0),dite_eq_right none]
    rfl
  have at179 : packedPoint P rfl table 179=(P.extPole 31 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=179 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (179:ℕ)≠0),dite_eq_right none]
    rfl
  have at152 : packedPoint P rfl table 152=(P.extPole 4 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=152 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (152:ℕ)≠0),dite_eq_right none]
    rfl
  have at153 : packedPoint P rfl table 153=(P.extPole 5 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=153 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (153:ℕ)≠0),dite_eq_right none]
    rfl
  have at154 : packedPoint P rfl table 154=(P.extPole 6 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=154 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (154:ℕ)≠0),dite_eq_right none]
    rfl
  have at155 : packedPoint P rfl table 155=(P.extPole 7 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=155 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (155:ℕ)≠0),dite_eq_right none]
    rfl
  have at156 : packedPoint P rfl table 156=(P.extPole 8 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=156 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (156:ℕ)≠0),dite_eq_right none]
    rfl
  have at157 : packedPoint P rfl table 157=(P.extPole 9 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=157 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (157:ℕ)≠0),dite_eq_right none]
    rfl
  have at735 : packedPoint P rfl table 735=((P.originalBucket .largeOrder 2 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=735 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (735:ℕ)≠0),dite_eq_right none]
    rfl
  have at729 : packedPoint P rfl table 729=((P.originalBucket .highPole 2 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=729 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (729:ℕ)≠0),dite_eq_right none]
    rfl
  have at723 : packedPoint P rfl table 723=((P.originalBucket .remainder 2 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=723 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (723:ℕ)≠0),dite_eq_right none]
    rfl
  have at753 : packedPoint P rfl table 753=((P.originalBucket .largeOrder 2 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=753 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (753:ℕ)≠0),dite_eq_right none]
    rfl
  have at747 : packedPoint P rfl table 747=((P.originalBucket .highPole 2 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=747 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (747:ℕ)≠0),dite_eq_right none]
    rfl
  have at741 : packedPoint P rfl table 741=((P.originalBucket .remainder 2 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=741 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (741:ℕ)≠0),dite_eq_right none]
    rfl
  have at771 : packedPoint P rfl table 771=((P.originalBucket .largeOrder 2 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=771 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (771:ℕ)≠0),dite_eq_right none]
    rfl
  have at765 : packedPoint P rfl table 765=((P.originalBucket .highPole 2 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=765 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (765:ℕ)≠0),dite_eq_right none]
    rfl
  have at759 : packedPoint P rfl table 759=((P.originalBucket .remainder 2 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=759 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (759:ℕ)≠0),dite_eq_right none]
    rfl
  have at789 : packedPoint P rfl table 789=((P.originalBucket .largeOrder 2 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=789 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (789:ℕ)≠0),dite_eq_right none]
    rfl
  have at783 : packedPoint P rfl table 783=((P.originalBucket .highPole 2 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=783 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (783:ℕ)≠0),dite_eq_right none]
    rfl
  have at777 : packedPoint P rfl table 777=((P.originalBucket .remainder 2 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=777 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (777:ℕ)≠0),dite_eq_right none]
    rfl
  have at807 : packedPoint P rfl table 807=((P.originalBucket .largeOrder 2 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=807 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (807:ℕ)≠0),dite_eq_right none]
    rfl
  have at801 : packedPoint P rfl table 801=((P.originalBucket .highPole 2 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=801 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (801:ℕ)≠0),dite_eq_right none]
    rfl
  have at795 : packedPoint P rfl table 795=((P.originalBucket .remainder 2 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=795 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (795:ℕ)≠0),dite_eq_right none]
    rfl
  have at825 : packedPoint P rfl table 825=((P.originalBucket .largeOrder 2 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=825 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (825:ℕ)≠0),dite_eq_right none]
    rfl
  have at819 : packedPoint P rfl table 819=((P.originalBucket .highPole 2 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=819 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (819:ℕ)≠0),dite_eq_right none]
    rfl
  have at813 : packedPoint P rfl table 813=((P.originalBucket .remainder 2 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=813 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (813:ℕ)≠0),dite_eq_right none]
    rfl
  have at717 : packedPoint P rfl table 717=((P.originalBucket .largeOrder 2 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=717 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (717:ℕ)≠0),dite_eq_right none]
    rfl
  have at711 : packedPoint P rfl table 711=((P.originalBucket .highPole 2 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=711 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (711:ℕ)≠0),dite_eq_right none]
    rfl
  have at705 : packedPoint P rfl table 705=((P.originalBucket .remainder 2 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=705 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (705:ℕ)≠0),dite_eq_right none]
    rfl
  have at287 : packedPoint P rfl table 287=((P.originalBucket .largeOrder 0 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=287 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (287:ℕ)≠0),dite_eq_right none]
    rfl
  have at281 : packedPoint P rfl table 281=((P.originalBucket .highPole 0 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=281 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (281:ℕ)≠0),dite_eq_right none]
    rfl
  have at275 : packedPoint P rfl table 275=((P.originalBucket .remainder 0 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=275 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (275:ℕ)≠0),dite_eq_right none]
    rfl
  have at305 : packedPoint P rfl table 305=((P.originalBucket .largeOrder 0 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=305 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (305:ℕ)≠0),dite_eq_right none]
    rfl
  have at299 : packedPoint P rfl table 299=((P.originalBucket .highPole 0 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=299 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (299:ℕ)≠0),dite_eq_right none]
    rfl
  have at293 : packedPoint P rfl table 293=((P.originalBucket .remainder 0 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=293 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (293:ℕ)≠0),dite_eq_right none]
    rfl
  have at269 : packedPoint P rfl table 269=((P.originalBucket .largeOrder 0 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=269 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (269:ℕ)≠0),dite_eq_right none]
    rfl
  have at263 : packedPoint P rfl table 263=((P.originalBucket .highPole 0 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=263 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (263:ℕ)≠0),dite_eq_right none]
    rfl
  have at257 : packedPoint P rfl table 257=((P.originalBucket .remainder 0 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=257 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (257:ℕ)≠0),dite_eq_right none]
    rfl
  have at323 : packedPoint P rfl table 323=((P.originalBucket .largeOrder 0 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=323 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (323:ℕ)≠0),dite_eq_right none]
    rfl
  have at317 : packedPoint P rfl table 317=((P.originalBucket .highPole 0 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=317 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (317:ℕ)≠0),dite_eq_right none]
    rfl
  have at311 : packedPoint P rfl table 311=((P.originalBucket .remainder 0 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=311 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (311:ℕ)≠0),dite_eq_right none]
    rfl
  have at341 : packedPoint P rfl table 341=((P.originalBucket .largeOrder 0 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=341 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (341:ℕ)≠0),dite_eq_right none]
    rfl
  have at335 : packedPoint P rfl table 335=((P.originalBucket .highPole 0 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=335 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (335:ℕ)≠0),dite_eq_right none]
    rfl
  have at329 : packedPoint P rfl table 329=((P.originalBucket .remainder 0 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=329 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (329:ℕ)≠0),dite_eq_right none]
    rfl
  have at359 : packedPoint P rfl table 359=((P.originalBucket .largeOrder 0 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=359 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (359:ℕ)≠0),dite_eq_right none]
    rfl
  have at353 : packedPoint P rfl table 353=((P.originalBucket .highPole 0 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=353 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (353:ℕ)≠0),dite_eq_right none]
    rfl
  have at347 : packedPoint P rfl table 347=((P.originalBucket .remainder 0 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=347 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (347:ℕ)≠0),dite_eq_right none]
    rfl
  have at377 : packedPoint P rfl table 377=((P.originalBucket .largeOrder 0 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=377 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (377:ℕ)≠0),dite_eq_right none]
    rfl
  have at371 : packedPoint P rfl table 371=((P.originalBucket .highPole 0 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=371 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (371:ℕ)≠0),dite_eq_right none]
    rfl
  have at365 : packedPoint P rfl table 365=((P.originalBucket .remainder 0 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=365 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (365:ℕ)≠0),dite_eq_right none]
    rfl
  have at511 : packedPoint P rfl table 511=((P.originalBucket .largeOrder 1 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=511 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (511:ℕ)≠0),dite_eq_right none]
    rfl
  have at505 : packedPoint P rfl table 505=((P.originalBucket .highPole 1 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=505 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (505:ℕ)≠0),dite_eq_right none]
    rfl
  have at499 : packedPoint P rfl table 499=((P.originalBucket .remainder 1 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=499 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (499:ℕ)≠0),dite_eq_right none]
    rfl
  have at529 : packedPoint P rfl table 529=((P.originalBucket .largeOrder 1 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=529 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (529:ℕ)≠0),dite_eq_right none]
    rfl
  have at523 : packedPoint P rfl table 523=((P.originalBucket .highPole 1 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=523 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (523:ℕ)≠0),dite_eq_right none]
    rfl
  have at517 : packedPoint P rfl table 517=((P.originalBucket .remainder 1 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=517 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (517:ℕ)≠0),dite_eq_right none]
    rfl
  have at493 : packedPoint P rfl table 493=((P.originalBucket .largeOrder 1 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=493 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (493:ℕ)≠0),dite_eq_right none]
    rfl
  have at487 : packedPoint P rfl table 487=((P.originalBucket .highPole 1 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=487 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (487:ℕ)≠0),dite_eq_right none]
    rfl
  have at481 : packedPoint P rfl table 481=((P.originalBucket .remainder 1 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=481 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (481:ℕ)≠0),dite_eq_right none]
    rfl
  have at547 : packedPoint P rfl table 547=((P.originalBucket .largeOrder 1 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=547 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (547:ℕ)≠0),dite_eq_right none]
    rfl
  have at541 : packedPoint P rfl table 541=((P.originalBucket .highPole 1 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=541 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (541:ℕ)≠0),dite_eq_right none]
    rfl
  have at535 : packedPoint P rfl table 535=((P.originalBucket .remainder 1 3).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=535 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (535:ℕ)≠0),dite_eq_right none]
    rfl
  have at565 : packedPoint P rfl table 565=((P.originalBucket .largeOrder 1 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=565 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (565:ℕ)≠0),dite_eq_right none]
    rfl
  have at559 : packedPoint P rfl table 559=((P.originalBucket .highPole 1 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=559 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (559:ℕ)≠0),dite_eq_right none]
    rfl
  have at553 : packedPoint P rfl table 553=((P.originalBucket .remainder 1 4).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=553 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (553:ℕ)≠0),dite_eq_right none]
    rfl
  have at583 : packedPoint P rfl table 583=((P.originalBucket .largeOrder 1 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=583 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (583:ℕ)≠0),dite_eq_right none]
    rfl
  have at577 : packedPoint P rfl table 577=((P.originalBucket .highPole 1 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=577 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (577:ℕ)≠0),dite_eq_right none]
    rfl
  have at571 : packedPoint P rfl table 571=((P.originalBucket .remainder 1 5).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=571 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (571:ℕ)≠0),dite_eq_right none]
    rfl
  have at601 : packedPoint P rfl table 601=((P.originalBucket .largeOrder 1 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=601 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (601:ℕ)≠0),dite_eq_right none]
    rfl
  have at595 : packedPoint P rfl table 595=((P.originalBucket .highPole 1 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=595 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (595:ℕ)≠0),dite_eq_right none]
    rfl
  have at589 : packedPoint P rfl table 589=((P.originalBucket .remainder 1 6).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=589 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (589:ℕ)≠0),dite_eq_right none]
    rfl
  have at111 : packedPoint P rfl table 111=((P.exteriorBucket .largeOrder 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=111 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (111:ℕ)≠0),dite_eq_right none]
    rfl
  have at129 : packedPoint P rfl table 129=((P.exteriorBucket .largeOrder 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=129 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (129:ℕ)≠0),dite_eq_right none]
    rfl
  have at147 : packedPoint P rfl table 147=((P.exteriorBucket .largeOrder 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=147 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (147:ℕ)≠0),dite_eq_right none]
    rfl
  have at105 : packedPoint P rfl table 105=((P.exteriorBucket .highPole 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=105 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (105:ℕ)≠0),dite_eq_right none]
    rfl
  have at123 : packedPoint P rfl table 123=((P.exteriorBucket .highPole 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=123 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (123:ℕ)≠0),dite_eq_right none]
    rfl
  have at141 : packedPoint P rfl table 141=((P.exteriorBucket .highPole 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=141 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (141:ℕ)≠0),dite_eq_right none]
    rfl
  have at99 : packedPoint P rfl table 99=((P.exteriorBucket .remainder 0).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=99 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (99:ℕ)≠0),dite_eq_right none]
    rfl
  have at117 : packedPoint P rfl table 117=((P.exteriorBucket .remainder 1).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=117 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (117:ℕ)≠0),dite_eq_right none]
    rfl
  have at135 : packedPoint P rfl table 135=((P.exteriorBucket .remainder 2).ROrder:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=135 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (135:ℕ)≠0),dite_eq_right none]
    rfl
  have at11 : packedPoint P rfl table 11=P.scalar 11 := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=11 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (11:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at630,at631,at640,at641,at642,at643,at644,at645,at646,at647,at648,at649,at632,at650,at651,at652,at653,at654,at655,at656,at657,at658,at659,at633,at660,at669,at634,at670,at671,at672,at673,at674,at675,at676,at677,at678,at679,at635,at680,at681,at682,at683,at684,at685,at686,at687,at688,at689,at636,at690,at691,at692,at693,at694,at695,at696,at697,at698,at699,at637,at638,at639,at184,at185,at194,at195,at196,at197,at198,at199,at200,at201,at202,at203,at186,at204,at205,at187,at215,at216,at217,at218,at219,at220,at221,at222,at223,at188,at224,at225,at226,at227,at228,at229,at230,at231,at232,at233,at189,at234,at235,at236,at237,at238,at239,at240,at241,at242,at243,at190,at244,at245,at246,at247,at248,at249,at250,at251,at191,at192,at193,at404,at405,at414,at415,at416,at417,at418,at419,at420,at421,at422,at423,at406,at424,at425,at426,at427,at428,at429,at430,at431,at432,at433,at407,at434,at435,at408,at444,at445,at446,at447,at448,at449,at450,at451,at452,at453,at409,at454,at455,at456,at457,at458,at459,at460,at461,at462,at463,at410,at464,at465,at466,at467,at468,at469,at470,at471,at472,at473,at411,at474,at475,at412,at413,at826,at827,at836,at837,at838,at839,at840,at841,at842,at843,at844,at845,at828,at846,at829,at830,at831,at832,at833,at834,at835,at378,at379,at388,at389,at390,at391,at392,at393,at394,at395,at396,at397,at380,at398,at399,at381,at382,at383,at384,at385,at386,at387,at602,at603,at612,at613,at614,at615,at616,at617,at618,at619,at620,at621,at604,at622,at623,at624,at605,at606,at607,at608,at609,at610,at611,at850,at403,at628,at182,at8,at13,at14,at23,at24,at25,at26,at27,at28,at29,at30,at31,at32,at15,at33,at34,at35,at36,at37,at38,at39,at40,at41,at42,at16,at43,at44,at45,at46,at17,at56,at57,at58,at59,at60,at61,at62,at18,at63,at64,at65,at66,at67,at68,at69,at70,at71,at72,at19,at73,at74,at75,at76,at77,at78,at79,at80,at81,at82,at20,at83,at84,at85,at86,at87,at88,at89,at90,at91,at92,at21,at93,at22,at148,at149,at158,at159,at160,at161,at162,at163,at164,at165,at166,at167,at150,at168,at169,at170,at171,at172,at173,at174,at175,at176,at177,at151,at178,at179,at152,at153,at154,at155,at156,at157,at735,at729,at723,at753,at747,at741,at771,at765,at759,at789,at783,at777,at807,at801,at795,at825,at819,at813,at717,at711,at705,at287,at281,at275,at305,at299,at293,at269,at263,at257,at323,at317,at311,at341,at335,at329,at359,at353,at347,at377,at371,at365,at511,at505,at499,at529,at523,at517,at493,at487,at481,at547,at541,at535,at565,at559,at553,at583,at577,at571,at601,at595,at589,at111,at129,at147,at105,at123,at141,at99,at117,at135,at11]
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
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum68,finiteSum70,finiteSum72,finiteSum81] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownExt29leading,knownExt29middle,knownExt29order,knownExt30leading,knownExt30middle,knownExt30order,knownExt31leading,knownExt31middle,knownExt31order,knownExt32leading,knownExt32middle,knownExt32order,knownExt33leading,knownExt33middle,knownExt33order,knownExt34leading,knownExt34middle,knownExt34order,knownExt35leading,knownExt35middle,knownExt35order,knownExt36leading,knownExt36middle,knownExt36order,knownExt37leading,knownExt37middle,knownExt37order,knownExt38leading,knownExt38middle,knownExt38order,knownExt39leading,knownExt39middle,knownExt39order,knownExt40leading,knownExt40middle,knownExt40order,knownExt41leading,knownExt41middle,knownExt41order,knownExt42leading,knownExt42middle,knownExt42order,knownExt43leading,knownExt43middle,knownExt43order,knownExt44leading,knownExt44middle,knownExt44order,knownExt45leading,knownExt45middle,knownExt45order,knownExt46leading,knownExt46middle,knownExt46order,knownExt47leading,knownExt47middle,knownExt47order,knownExt48leading,knownExt48middle,knownExt48order,knownExt49leading,knownExt49middle,knownExt49order,knownExt50leading,knownExt50middle,knownExt50order,knownExt51leading,knownExt51middle,knownExt51order,knownExt52leading,knownExt52middle,knownExt52order,knownExt53leading,knownExt53middle,knownExt53order,knownExt54leading,knownExt54middle,knownExt54order,knownExt55leading,knownExt55middle,knownExt55order,knownExt56leading,knownExt56middle,knownExt56order,knownExt57leading,knownExt57middle,knownExt57order,knownExt58leading,knownExt58middle,knownExt58order,knownExt59leading,knownExt59middle,knownExt59order,knownExt60leading,knownExt60middle,knownExt60order,knownExt61leading,knownExt61middle,knownExt61order,knownExt62leading,knownExt62middle,knownExt62order,knownExt63leading,knownExt63middle,knownExt63order,knownExt64leading,knownExt64middle,knownExt64order,knownExt65leading,knownExt65middle,knownExt65order,knownExt66leading,knownExt66middle,knownExt66order,knownExt67leading,knownExt67middle,knownExt67order,knownExt68leading,knownExt68middle,knownExt68order,knownExt69leading,knownExt69middle,knownExt69order,knownExt70leading,knownExt70middle,knownExt70order,knownExt71leading,knownExt71middle,knownExt71order,knownExt72leading,knownExt72middle,knownExt72order,knownExt73leading,knownExt73middle,knownExt73order,knownExt74leading,knownExt74middle,knownExt74order,knownExt75leading,knownExt75middle,knownExt75order,knownExt76leading,knownExt76middle,knownExt76order,knownExt77leading,knownExt77middle,knownExt77order,knownExt78leading,knownExt78middle,knownExt78order,knownExt79leading,knownExt79middle,knownExt79order,knownExt80leading,knownExt80middle,knownExt80order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownH25leading,knownH25middle,knownH25order,knownH26leading,knownH26middle,knownH26order,knownH27leading,knownH27middle,knownH27order,knownH28leading,knownH28middle,knownH28order,knownH29leading,knownH29middle,knownH29order,knownH30leading,knownH30middle,knownH30order,knownH31leading,knownH31middle,knownH31order,knownH32leading,knownH32middle,knownH32order,knownH33leading,knownH33middle,knownH33order,knownH34leading,knownH34middle,knownH34order,knownH35leading,knownH35middle,knownH35order,knownH36leading,knownH36middle,knownH36order,knownH37leading,knownH37middle,knownH37order,knownH38leading,knownH38middle,knownH38order,knownH39leading,knownH39middle,knownH39order,knownH40leading,knownH40middle,knownH40order,knownH41leading,knownH41middle,knownH41order,knownH42leading,knownH42middle,knownH42order,knownH43leading,knownH43middle,knownH43order,knownH44leading,knownH44middle,knownH44order,knownH45leading,knownH45middle,knownH45order,knownH46leading,knownH46middle,knownH46order,knownH47leading,knownH47middle,knownH47order,knownH48leading,knownH48middle,knownH48order,knownH49leading,knownH49middle,knownH49order,knownH50leading,knownH50middle,knownH50order,knownH51leading,knownH51middle,knownH51order,knownH52leading,knownH52middle,knownH52order,knownH53leading,knownH53middle,knownH53order,knownH54leading,knownH54middle,knownH54order,knownH55leading,knownH55middle,knownH55order,knownH56leading,knownH56middle,knownH56order,knownH57leading,knownH57middle,knownH57order,knownH58leading,knownH58middle,knownH58order,knownH59leading,knownH59middle,knownH59order,knownH60leading,knownH60middle,knownH60order,knownH61leading,knownH61middle,knownH61order,knownH62leading,knownH62middle,knownH62order,knownH63leading,knownH63middle,knownH63order,knownH64leading,knownH64middle,knownH64order,knownH65leading,knownH65middle,knownH65order,knownH66leading,knownH66middle,knownH66order,knownH67leading,knownH67middle,knownH67order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownT30leading,knownT30middle,knownT30order,knownT31leading,knownT31middle,knownT31order,knownT32leading,knownT32middle,knownT32order,knownT33leading,knownT33middle,knownT33order,knownT34leading,knownT34middle,knownT34order,knownT35leading,knownT35middle,knownT35order,knownT36leading,knownT36middle,knownT36order,knownT37leading,knownT37middle,knownT37order,knownT38leading,knownT38middle,knownT38order,knownT39leading,knownT39middle,knownT39order,knownT40leading,knownT40middle,knownT40order,knownT41leading,knownT41middle,knownT41order,knownT42leading,knownT42middle,knownT42order,knownT43leading,knownT43middle,knownT43order,knownT44leading,knownT44middle,knownT44order,knownT45leading,knownT45middle,knownT45order,knownT46leading,knownT46middle,knownT46order,knownT47leading,knownT47middle,knownT47order,knownT48leading,knownT48middle,knownT48order,knownT49leading,knownT49middle,knownT49order,knownT50leading,knownT50middle,knownT50order,knownT51leading,knownT51middle,knownT51order,knownT52leading,knownT52middle,knownT52order,knownT53leading,knownT53middle,knownT53order,knownT54leading,knownT54middle,knownT54order,knownT55leading,knownT55middle,knownT55order,knownT56leading,knownT56middle,knownT56order,knownT57leading,knownT57middle,knownT57order,knownT58leading,knownT58middle,knownT58order,knownT59leading,knownT59middle,knownT59order,knownT60leading,knownT60middle,knownT60order,knownT61leading,knownT61middle,knownT61order,knownT62leading,knownT62middle,knownT62order,knownT63leading,knownT63middle,knownT63order,knownT64leading,knownT64middle,knownT64order,knownT65leading,knownT65middle,knownT65order,knownT66leading,knownT66middle,knownT66order,knownT67leading,knownT67middle,knownT67order,knownT68leading,knownT68middle,knownT68order,knownT69leading,knownT69middle,knownT69order,knownT70leading,knownT70middle,knownT70order,knownT71leading,knownT71middle,knownT71order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,knownB27leading,knownB27middle,knownB27order,knownB28leading,knownB28middle,knownB28order,knownB29leading,knownB29middle,knownB29order,knownB30leading,knownB30middle,knownB30order,knownB31leading,knownB31middle,knownB31order,knownB32leading,knownB32middle,knownB32order,knownB33leading,knownB33middle,knownB33order,knownB34leading,knownB34middle,knownB34order,knownB35leading,knownB35middle,knownB35order,knownB36leading,knownB36middle,knownB36order,knownB37leading,knownB37middle,knownB37order,knownB38leading,knownB38middle,knownB38order,knownB39leading,knownB39middle,knownB39order,knownB40leading,knownB40middle,knownB40order,knownB41leading,knownB41middle,knownB41order,knownB42leading,knownB42middle,knownB42order,knownB43leading,knownB43middle,knownB43order,knownB44leading,knownB44middle,knownB44order,knownB45leading,knownB45middle,knownB45order,knownB46leading,knownB46middle,knownB46order,knownB47leading,knownB47middle,knownB47order,knownB48leading,knownB48middle,knownB48order,knownB49leading,knownB49middle,knownB49order,knownB50leading,knownB50middle,knownB50order,knownB51leading,knownB51middle,knownB51order,knownB52leading,knownB52middle,knownB52order,knownB53leading,knownB53middle,knownB53order,knownB54leading,knownB54middle,knownB54order,knownB55leading,knownB55middle,knownB55order,knownB56leading,knownB56middle,knownB56order,knownB57leading,knownB57middle,knownB57order,knownB58leading,knownB58middle,knownB58order,knownB59leading,knownB59middle,knownB59order,knownB60leading,knownB60middle,knownB60order,knownB61leading,knownB61middle,knownB61order,knownB62leading,knownB62middle,knownB62order,knownB63leading,knownB63middle,knownB63order,knownB64leading,knownB64middle,knownB64order,knownB65leading,knownB65middle,knownB65order,knownB66leading,knownB66middle,knownB66order,knownB67leading,knownB67middle,knownB67order,knownB68leading,knownB68middle,knownB68order,knownB69leading,knownB69middle,knownB69order,j0PaletteOrder0,j0PaletteOrder1,j0PaletteOrder2,j0PaletteOrder3,j0PaletteOrder4,j0PaletteOrder5,j0PaletteOrder6,j0PaletteOrder7,j0PaletteOrder8,j0PaletteOrder9,j0PaletteOrder10,j0PaletteOrder11,j0PaletteOrder12,j0PaletteOrder13,j0PaletteOrder14,j0PaletteOrder15,j0PaletteOrder16,j0PaletteOrder17,j0PaletteOrder18,j0PaletteOrder19,j0PaletteOrder20,j0PaletteOrder21,j0PaletteOrder22,j0PaletteOrder23,j0PaletteOrder24,j0PaletteOrder25,j0PaletteOrder26,j0PaletteOrder27,j0PaletteOrder28,j0PaletteOrder29,j0PaletteOrder30,j0PaletteOrder31,j0PaletteRho32,j0PaletteRho33,j0PaletteRho34,j0PaletteRho35,j0PaletteRho36,j0PaletteRho37,j0PaletteRho38,j0PaletteRho39,j0PaletteRho40,j0PaletteRho41,j0PaletteRho42,j0PaletteRho43,j0PaletteRho44,j0PaletteRho45,j0PaletteRho46,j0PaletteRho47,j0PaletteRho48,j0PaletteRho49,j0PaletteRho50,j0PaletteRho51,j0PaletteRho52,j0PaletteRho53,j0PaletteRho54,j0PaletteRho55,j0PaletteRho56,j0PaletteRho57,j0PaletteRho58,j0PaletteRho59,j0PaletteRho60,j0PaletteRho61,j0PaletteRho62,j0PaletteRho63,j0PaletteRho64,j0PaletteRho65,j0PaletteRho66,j0PaletteRho67,j0PaletteRho68,j0PaletteRho69,j0PaletteRho70,j0PaletteRho71,j0PaletteRho72,j0PaletteRho73,j0PaletteRho74,j0PaletteRho75,j0PaletteRho76,j0PaletteRho77,j0PaletteRho78,j0PaletteRho79,j0PaletteRho80,j0PaletteRho81,j0PaletteRho82,j0PaletteRho83,j0PaletteRho84,j0PaletteRho85,j0PaletteRho86,j0PaletteRho87,j0PaletteRho88,j0PaletteRho89,j0PaletteRho90,j0PaletteRho91,j0PaletteRho92,j0PaletteRho93,j0PaletteRho94,j0PaletteRho95,j0PaletteRho96,j0PaletteRho97] at budget
  try simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownExt29leading,knownExt29middle,knownExt29order,knownExt30leading,knownExt30middle,knownExt30order,knownExt31leading,knownExt31middle,knownExt31order,knownExt32leading,knownExt32middle,knownExt32order,knownExt33leading,knownExt33middle,knownExt33order,knownExt34leading,knownExt34middle,knownExt34order,knownExt35leading,knownExt35middle,knownExt35order,knownExt36leading,knownExt36middle,knownExt36order,knownExt37leading,knownExt37middle,knownExt37order,knownExt38leading,knownExt38middle,knownExt38order,knownExt39leading,knownExt39middle,knownExt39order,knownExt40leading,knownExt40middle,knownExt40order,knownExt41leading,knownExt41middle,knownExt41order,knownExt42leading,knownExt42middle,knownExt42order,knownExt43leading,knownExt43middle,knownExt43order,knownExt44leading,knownExt44middle,knownExt44order,knownExt45leading,knownExt45middle,knownExt45order,knownExt46leading,knownExt46middle,knownExt46order,knownExt47leading,knownExt47middle,knownExt47order,knownExt48leading,knownExt48middle,knownExt48order,knownExt49leading,knownExt49middle,knownExt49order,knownExt50leading,knownExt50middle,knownExt50order,knownExt51leading,knownExt51middle,knownExt51order,knownExt52leading,knownExt52middle,knownExt52order,knownExt53leading,knownExt53middle,knownExt53order,knownExt54leading,knownExt54middle,knownExt54order,knownExt55leading,knownExt55middle,knownExt55order,knownExt56leading,knownExt56middle,knownExt56order,knownExt57leading,knownExt57middle,knownExt57order,knownExt58leading,knownExt58middle,knownExt58order,knownExt59leading,knownExt59middle,knownExt59order,knownExt60leading,knownExt60middle,knownExt60order,knownExt61leading,knownExt61middle,knownExt61order,knownExt62leading,knownExt62middle,knownExt62order,knownExt63leading,knownExt63middle,knownExt63order,knownExt64leading,knownExt64middle,knownExt64order,knownExt65leading,knownExt65middle,knownExt65order,knownExt66leading,knownExt66middle,knownExt66order,knownExt67leading,knownExt67middle,knownExt67order,knownExt68leading,knownExt68middle,knownExt68order,knownExt69leading,knownExt69middle,knownExt69order,knownExt70leading,knownExt70middle,knownExt70order,knownExt71leading,knownExt71middle,knownExt71order,knownExt72leading,knownExt72middle,knownExt72order,knownExt73leading,knownExt73middle,knownExt73order,knownExt74leading,knownExt74middle,knownExt74order,knownExt75leading,knownExt75middle,knownExt75order,knownExt76leading,knownExt76middle,knownExt76order,knownExt77leading,knownExt77middle,knownExt77order,knownExt78leading,knownExt78middle,knownExt78order,knownExt79leading,knownExt79middle,knownExt79order,knownExt80leading,knownExt80middle,knownExt80order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownH25leading,knownH25middle,knownH25order,knownH26leading,knownH26middle,knownH26order,knownH27leading,knownH27middle,knownH27order,knownH28leading,knownH28middle,knownH28order,knownH29leading,knownH29middle,knownH29order,knownH30leading,knownH30middle,knownH30order,knownH31leading,knownH31middle,knownH31order,knownH32leading,knownH32middle,knownH32order,knownH33leading,knownH33middle,knownH33order,knownH34leading,knownH34middle,knownH34order,knownH35leading,knownH35middle,knownH35order,knownH36leading,knownH36middle,knownH36order,knownH37leading,knownH37middle,knownH37order,knownH38leading,knownH38middle,knownH38order,knownH39leading,knownH39middle,knownH39order,knownH40leading,knownH40middle,knownH40order,knownH41leading,knownH41middle,knownH41order,knownH42leading,knownH42middle,knownH42order,knownH43leading,knownH43middle,knownH43order,knownH44leading,knownH44middle,knownH44order,knownH45leading,knownH45middle,knownH45order,knownH46leading,knownH46middle,knownH46order,knownH47leading,knownH47middle,knownH47order,knownH48leading,knownH48middle,knownH48order,knownH49leading,knownH49middle,knownH49order,knownH50leading,knownH50middle,knownH50order,knownH51leading,knownH51middle,knownH51order,knownH52leading,knownH52middle,knownH52order,knownH53leading,knownH53middle,knownH53order,knownH54leading,knownH54middle,knownH54order,knownH55leading,knownH55middle,knownH55order,knownH56leading,knownH56middle,knownH56order,knownH57leading,knownH57middle,knownH57order,knownH58leading,knownH58middle,knownH58order,knownH59leading,knownH59middle,knownH59order,knownH60leading,knownH60middle,knownH60order,knownH61leading,knownH61middle,knownH61order,knownH62leading,knownH62middle,knownH62order,knownH63leading,knownH63middle,knownH63order,knownH64leading,knownH64middle,knownH64order,knownH65leading,knownH65middle,knownH65order,knownH66leading,knownH66middle,knownH66order,knownH67leading,knownH67middle,knownH67order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownT30leading,knownT30middle,knownT30order,knownT31leading,knownT31middle,knownT31order,knownT32leading,knownT32middle,knownT32order,knownT33leading,knownT33middle,knownT33order,knownT34leading,knownT34middle,knownT34order,knownT35leading,knownT35middle,knownT35order,knownT36leading,knownT36middle,knownT36order,knownT37leading,knownT37middle,knownT37order,knownT38leading,knownT38middle,knownT38order,knownT39leading,knownT39middle,knownT39order,knownT40leading,knownT40middle,knownT40order,knownT41leading,knownT41middle,knownT41order,knownT42leading,knownT42middle,knownT42order,knownT43leading,knownT43middle,knownT43order,knownT44leading,knownT44middle,knownT44order,knownT45leading,knownT45middle,knownT45order,knownT46leading,knownT46middle,knownT46order,knownT47leading,knownT47middle,knownT47order,knownT48leading,knownT48middle,knownT48order,knownT49leading,knownT49middle,knownT49order,knownT50leading,knownT50middle,knownT50order,knownT51leading,knownT51middle,knownT51order,knownT52leading,knownT52middle,knownT52order,knownT53leading,knownT53middle,knownT53order,knownT54leading,knownT54middle,knownT54order,knownT55leading,knownT55middle,knownT55order,knownT56leading,knownT56middle,knownT56order,knownT57leading,knownT57middle,knownT57order,knownT58leading,knownT58middle,knownT58order,knownT59leading,knownT59middle,knownT59order,knownT60leading,knownT60middle,knownT60order,knownT61leading,knownT61middle,knownT61order,knownT62leading,knownT62middle,knownT62order,knownT63leading,knownT63middle,knownT63order,knownT64leading,knownT64middle,knownT64order,knownT65leading,knownT65middle,knownT65order,knownT66leading,knownT66middle,knownT66order,knownT67leading,knownT67middle,knownT67order,knownT68leading,knownT68middle,knownT68order,knownT69leading,knownT69middle,knownT69order,knownT70leading,knownT70middle,knownT70order,knownT71leading,knownT71middle,knownT71order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,knownB27leading,knownB27middle,knownB27order,knownB28leading,knownB28middle,knownB28order,knownB29leading,knownB29middle,knownB29order,knownB30leading,knownB30middle,knownB30order,knownB31leading,knownB31middle,knownB31order,knownB32leading,knownB32middle,knownB32order,knownB33leading,knownB33middle,knownB33order,knownB34leading,knownB34middle,knownB34order,knownB35leading,knownB35middle,knownB35order,knownB36leading,knownB36middle,knownB36order,knownB37leading,knownB37middle,knownB37order,knownB38leading,knownB38middle,knownB38order,knownB39leading,knownB39middle,knownB39order,knownB40leading,knownB40middle,knownB40order,knownB41leading,knownB41middle,knownB41order,knownB42leading,knownB42middle,knownB42order,knownB43leading,knownB43middle,knownB43order,knownB44leading,knownB44middle,knownB44order,knownB45leading,knownB45middle,knownB45order,knownB46leading,knownB46middle,knownB46order,knownB47leading,knownB47middle,knownB47order,knownB48leading,knownB48middle,knownB48order,knownB49leading,knownB49middle,knownB49order,knownB50leading,knownB50middle,knownB50order,knownB51leading,knownB51middle,knownB51order,knownB52leading,knownB52middle,knownB52order,knownB53leading,knownB53middle,knownB53order,knownB54leading,knownB54middle,knownB54order,knownB55leading,knownB55middle,knownB55order,knownB56leading,knownB56middle,knownB56order,knownB57leading,knownB57middle,knownB57order,knownB58leading,knownB58middle,knownB58order,knownB59leading,knownB59middle,knownB59order,knownB60leading,knownB60middle,knownB60order,knownB61leading,knownB61middle,knownB61order,knownB62leading,knownB62middle,knownB62order,knownB63leading,knownB63middle,knownB63order,knownB64leading,knownB64middle,knownB64order,knownB65leading,knownB65middle,knownB65order,knownB66leading,knownB66middle,knownB66order,knownB67leading,knownB67middle,knownB67order,knownB68leading,knownB68middle,knownB68order,knownB69leading,knownB69middle,knownB69order,j0PaletteOrder0,j0PaletteOrder1,j0PaletteOrder2,j0PaletteOrder3,j0PaletteOrder4,j0PaletteOrder5,j0PaletteOrder6,j0PaletteOrder7,j0PaletteOrder8,j0PaletteOrder9,j0PaletteOrder10,j0PaletteOrder11,j0PaletteOrder12,j0PaletteOrder13,j0PaletteOrder14,j0PaletteOrder15,j0PaletteOrder16,j0PaletteOrder17,j0PaletteOrder18,j0PaletteOrder19,j0PaletteOrder20,j0PaletteOrder21,j0PaletteOrder22,j0PaletteOrder23,j0PaletteOrder24,j0PaletteOrder25,j0PaletteOrder26,j0PaletteOrder27,j0PaletteOrder28,j0PaletteOrder29,j0PaletteOrder30,j0PaletteOrder31,j0PaletteRho32,j0PaletteRho33,j0PaletteRho34,j0PaletteRho35,j0PaletteRho36,j0PaletteRho37,j0PaletteRho38,j0PaletteRho39,j0PaletteRho40,j0PaletteRho41,j0PaletteRho42,j0PaletteRho43,j0PaletteRho44,j0PaletteRho45,j0PaletteRho46,j0PaletteRho47,j0PaletteRho48,j0PaletteRho49,j0PaletteRho50,j0PaletteRho51,j0PaletteRho52,j0PaletteRho53,j0PaletteRho54,j0PaletteRho55,j0PaletteRho56,j0PaletteRho57,j0PaletteRho58,j0PaletteRho59,j0PaletteRho60,j0PaletteRho61,j0PaletteRho62,j0PaletteRho63,j0PaletteRho64,j0PaletteRho65,j0PaletteRho66,j0PaletteRho67,j0PaletteRho68,j0PaletteRho69,j0PaletteRho70,j0PaletteRho71,j0PaletteRho72,j0PaletteRho73,j0PaletteRho74,j0PaletteRho75,j0PaletteRho76,j0PaletteRho77,j0PaletteRho78,j0PaletteRho79,j0PaletteRho80,j0PaletteRho81,j0PaletteRho82,j0PaletteRho83,j0PaletteRho84,j0PaletteRho85,j0PaletteRho86,j0PaletteRho87,j0PaletteRho88,j0PaletteRho89,j0PaletteRho90,j0PaletteRho91,j0PaletteRho92,j0PaletteRho93,j0PaletteRho94,j0PaletteRho95,j0PaletteRho96,j0PaletteRho97] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3

end Merged_BetaKernelPositiveModel3Wide257

-- merged module BetaKernelPositiveModel3Wide760
section Merged_BetaKernelPositiveModel3Wide760
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3
open BetaKernelPositiveModel3Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide760 (x : ℕ→ℚ) (one : x 0=1) (h : (((x 861) + ((24 : ℚ) * (x 13)) + ((26 : ℚ) * (x 14)) + ((28 : ℚ) * (x 15)) + ((30 : ℚ) * (x 16)) + ((32 : ℚ) * (x 17)) + ((34 : ℚ) * (x 18)) + ((36 : ℚ) * (x 19)) + ((38 : ℚ) * (x 20)) + ((40 : ℚ) * (x 21)) + ((42 : ℚ) * (x 22)) + ((44 : ℚ) * (x 23)) + ((46 : ℚ) * (x 24)) + ((22 : ℚ) * (x 25)) + ((24 : ℚ) * (x 26)) + ((26 : ℚ) * (x 27)) + ((28 : ℚ) * (x 28)) + ((30 : ℚ) * (x 29)) + ((32 : ℚ) * (x 30)) + ((34 : ℚ) * (x 31)) + ((36 : ℚ) * (x 32)) + ((38 : ℚ) * (x 33)) + ((40 : ℚ) * (x 34)) + ((42 : ℚ) * (x 35)) + ((18 : ℚ) * (x 36)) + ((20 : ℚ) * (x 37)) + ((22 : ℚ) * (x 38)) + ((24 : ℚ) * (x 39)) + ((26 : ℚ) * (x 40)) + ((28 : ℚ) * (x 41)) + ((30 : ℚ) * (x 42)) + ((32 : ℚ) * (x 43)) + ((34 : ℚ) * (x 44)) + ((36 : ℚ) * (x 45)) + ((42 : ℚ) * (x 46)) + ((16 : ℚ) * (x 47)) + ((18 : ℚ) * (x 48)) + ((20 : ℚ) * (x 49)) + ((22 : ℚ) * (x 50)) + ((24 : ℚ) * (x 51)) + ((26 : ℚ) * (x 52)) + ((28 : ℚ) * (x 53)) + ((30 : ℚ) * (x 54)) + ((32 : ℚ) * (x 55)) + ((14 : ℚ) * (x 56)) + ((14 : ℚ) * (x 57)) + ((16 : ℚ) * (x 58)) + ((18 : ℚ) * (x 59)) + ((20 : ℚ) * (x 60)) + ((22 : ℚ) * (x 61)) + ((24 : ℚ) * (x 62)) + ((26 : ℚ) * (x 63)) + ((32 : ℚ) * (x 64)) + ((12 : ℚ) * (x 65)) + ((14 : ℚ) * (x 66)) + ((16 : ℚ) * (x 67)) + ((18 : ℚ) * (x 68)) + ((20 : ℚ) * (x 69)) + ((22 : ℚ) * (x 70)) + ((8 : ℚ) * (x 71)) + ((10 : ℚ) * (x 72)) + ((12 : ℚ) * (x 73)) + ((14 : ℚ) * (x 74)) + ((16 : ℚ) * (x 75)) + ((22 : ℚ) * (x 76)) + ((6 : ℚ) * (x 77)) + ((8 : ℚ) * (x 78)) + ((10 : ℚ) * (x 79)) + ((12 : ℚ) * (x 80)) + ((4 : ℚ) * (x 81)) + ((4 : ℚ) * (x 82)) + ((6 : ℚ) * (x 83)) + ((12 : ℚ) * (x 84)) + ((2 : ℚ) * (x 85)) + ((2 : ℚ) * (x 88)) + (x 96) + (-(x 95)) + (x 102) + (-(x 101)) + (x 108) + (-(x 107)) + (x 114) + (-(x 113)) + (x 120) + (-(x 119)) + (x 126) + (-(x 125)) + (x 132) + (-(x 131)) + (x 138) + (-(x 137)) + (x 144) + (-(x 143)) + ((20 : ℚ) * (x 184)) + ((22 : ℚ) * (x 185)) + ((24 : ℚ) * (x 186)) + ((26 : ℚ) * (x 187)) + ((28 : ℚ) * (x 188)) + ((30 : ℚ) * (x 189)) + ((32 : ℚ) * (x 190)) + ((34 : ℚ) * (x 191)) + ((36 : ℚ) * (x 192)) + ((38 : ℚ) * (x 193)) + ((40 : ℚ) * (x 194)) + ((42 : ℚ) * (x 195)) + ((20 : ℚ) * (x 196)) + ((22 : ℚ) * (x 197)) + ((24 : ℚ) * (x 198)) + ((26 : ℚ) * (x 199)) + ((28 : ℚ) * (x 200)) + ((30 : ℚ) * (x 201)) + ((32 : ℚ) * (x 202)) + ((34 : ℚ) * (x 203)) + ((36 : ℚ) * (x 204)) + ((38 : ℚ) * (x 205)) + ((16 : ℚ) * (x 206)) + ((18 : ℚ) * (x 207)) + ((20 : ℚ) * (x 208)) + ((22 : ℚ) * (x 209)) + ((24 : ℚ) * (x 210)) + ((26 : ℚ) * (x 211)) + ((28 : ℚ) * (x 212)) + ((30 : ℚ) * (x 213)) + ((32 : ℚ) * (x 214)) + ((14 : ℚ) * (x 215)) + ((16 : ℚ) * (x 216)) + ((18 : ℚ) * (x 217)) + ((20 : ℚ) * (x 218)) + ((22 : ℚ) * (x 219)) + ((24 : ℚ) * (x 220)) + ((26 : ℚ) * (x 221)) + ((28 : ℚ) * (x 222)) + ((10 : ℚ) * (x 223)) + ((12 : ℚ) * (x 224)) + ((14 : ℚ) * (x 225)) + ((16 : ℚ) * (x 226)) + ((18 : ℚ) * (x 227)) + ((20 : ℚ) * (x 228)) + ((22 : ℚ) * (x 229)) + ((10 : ℚ) * (x 230)) + ((12 : ℚ) * (x 231)) + ((14 : ℚ) * (x 232)) + ((16 : ℚ) * (x 233)) + ((18 : ℚ) * (x 234)) + ((6 : ℚ) * (x 235)) + ((8 : ℚ) * (x 236)) + ((10 : ℚ) * (x 237)) + ((12 : ℚ) * (x 238)) + ((4 : ℚ) * (x 239)) + ((6 : ℚ) * (x 240)) + ((8 : ℚ) * (x 241)) + ((2 : ℚ) * (x 243)) + ((46 : ℚ) * (x 247)) + ((42 : ℚ) * (x 250)) + (x 254) + (-(x 252)) + (x 260) + (-(x 258)) + (x 266) + (-(x 264)) + (x 272) + (-(x 270)) + (x 278) + (-(x 276)) + (x 284) + (-(x 282)) + (x 290) + (-(x 288)) + (x 296) + (-(x 294)) + (x 302) + (-(x 300)) + (x 308) + (-(x 306)) + (x 314) + (-(x 312)) + (x 320) + (-(x 318)) + (x 326) + (-(x 324)) + (x 332) + (-(x 330)) + (x 338) + (-(x 336)) + (x 344) + (-(x 342)) + (x 350) + (-(x 348)) + (x 356) + (-(x 354)) + (x 362) + (-(x 360)) + (x 368) + (-(x 366)) + (x 374) + (-(x 372)) + ((24 : ℚ) * (x 404)) + ((26 : ℚ) * (x 405)) + ((28 : ℚ) * (x 406)) + ((30 : ℚ) * (x 407)) + ((32 : ℚ) * (x 408)) + ((34 : ℚ) * (x 409)) + ((36 : ℚ) * (x 410)) + ((38 : ℚ) * (x 411)) + ((40 : ℚ) * (x 412)) + ((42 : ℚ) * (x 413)) + ((44 : ℚ) * (x 414)) + ((46 : ℚ) * (x 415)) + ((20 : ℚ) * (x 416)) + ((22 : ℚ) * (x 417)) + ((24 : ℚ) * (x 418)) + ((26 : ℚ) * (x 419)) + ((28 : ℚ) * (x 420)) + ((30 : ℚ) * (x 421)) + ((32 : ℚ) * (x 422)) + ((34 : ℚ) * (x 423)) + ((36 : ℚ) * (x 424)) + ((38 : ℚ) * (x 425)) + ((18 : ℚ) * (x 426)) + ((20 : ℚ) * (x 427)) + ((22 : ℚ) * (x 428)) + ((24 : ℚ) * (x 429)) + ((26 : ℚ) * (x 430)) + ((28 : ℚ) * (x 431)) + ((30 : ℚ) * (x 432)) + ((32 : ℚ) * (x 433)) + ((34 : ℚ) * (x 434)) + ((36 : ℚ) * (x 435)) + ((14 : ℚ) * (x 436)) + ((16 : ℚ) * (x 437)) + ((18 : ℚ) * (x 438)) + ((20 : ℚ) * (x 439)) + ((22 : ℚ) * (x 440)) + ((24 : ℚ) * (x 441)) + ((26 : ℚ) * (x 442)) + ((28 : ℚ) * (x 443)) + ((14 : ℚ) * (x 444)) + ((16 : ℚ) * (x 445)) + ((18 : ℚ) * (x 446)) + ((20 : ℚ) * (x 447)) + ((22 : ℚ) * (x 448)) + ((24 : ℚ) * (x 449)) + ((26 : ℚ) * (x 450)) + ((10 : ℚ) * (x 451)) + ((12 : ℚ) * (x 452)) + ((14 : ℚ) * (x 453)) + ((16 : ℚ) * (x 454)) + ((18 : ℚ) * (x 455)) + ((8 : ℚ) * (x 456)) + ((10 : ℚ) * (x 457)) + ((12 : ℚ) * (x 458)) + ((14 : ℚ) * (x 459)) + ((16 : ℚ) * (x 460)) + ((4 : ℚ) * (x 461)) + ((6 : ℚ) * (x 462)) + ((8 : ℚ) * (x 463)) + ((4 : ℚ) * (x 464)) + ((6 : ℚ) * (x 465)) + ((48 : ℚ) * (x 469)) + ((44 : ℚ) * (x 472)) + ((40 : ℚ) * (x 475)) + (x 478) + (-(x 476)) + (x 484) + (-(x 482)) + (x 490) + (-(x 488)) + (x 496) + (-(x 494)) + (x 502) + (-(x 500)) + (x 508) + (-(x 506)) + (x 514) + (-(x 512)) + (x 520) + (-(x 518)) + (x 526) + (-(x 524)) + (x 532) + (-(x 530)) + (x 538) + (-(x 536)) + (x 544) + (-(x 542)) + (x 550) + (-(x 548)) + (x 556) + (-(x 554)) + (x 562) + (-(x 560)) + (x 568) + (-(x 566)) + (x 574) + (-(x 572)) + (x 580) + (-(x 578)) + (x 586) + (-(x 584)) + (x 592) + (-(x 590)) + (x 598) + (-(x 596)) + ((22 : ℚ) * (x 630)) + ((24 : ℚ) * (x 631)) + ((26 : ℚ) * (x 632)) + ((28 : ℚ) * (x 633)) + ((30 : ℚ) * (x 634)) + ((32 : ℚ) * (x 635)) + ((34 : ℚ) * (x 636)) + ((36 : ℚ) * (x 637)) + ((38 : ℚ) * (x 638)) + ((40 : ℚ) * (x 639)) + ((42 : ℚ) * (x 640)) + ((44 : ℚ) * (x 641)) + ((20 : ℚ) * (x 642)) + ((22 : ℚ) * (x 643)) + ((24 : ℚ) * (x 644)) + ((26 : ℚ) * (x 645)) + ((28 : ℚ) * (x 646)) + ((30 : ℚ) * (x 647)) + ((32 : ℚ) * (x 648)) + ((34 : ℚ) * (x 649)) + ((36 : ℚ) * (x 650)) + ((38 : ℚ) * (x 651)) + ((18 : ℚ) * (x 652)) + ((20 : ℚ) * (x 653)) + ((22 : ℚ) * (x 654)) + ((24 : ℚ) * (x 655)) + ((26 : ℚ) * (x 656)) + ((28 : ℚ) * (x 657)) + ((30 : ℚ) * (x 658)) + ((32 : ℚ) * (x 659)) + ((34 : ℚ) * (x 660)) + ((14 : ℚ) * (x 661)) + ((16 : ℚ) * (x 662)) + ((18 : ℚ) * (x 663)) + ((20 : ℚ) * (x 664)) + ((22 : ℚ) * (x 665)) + ((24 : ℚ) * (x 666)) + ((26 : ℚ) * (x 667)) + ((28 : ℚ) * (x 668)) + ((12 : ℚ) * (x 669)) + ((14 : ℚ) * (x 670)) + ((16 : ℚ) * (x 671)) + ((18 : ℚ) * (x 672)) + ((20 : ℚ) * (x 673)) + ((22 : ℚ) * (x 674)) + ((24 : ℚ) * (x 675)) + ((10 : ℚ) * (x 676)) + ((12 : ℚ) * (x 677)) + ((14 : ℚ) * (x 678)) + ((16 : ℚ) * (x 679)) + ((18 : ℚ) * (x 680)) + ((8 : ℚ) * (x 681)) + ((10 : ℚ) * (x 682)) + ((12 : ℚ) * (x 683)) + ((14 : ℚ) * (x 684)) + ((4 : ℚ) * (x 685)) + ((6 : ℚ) * (x 686)) + ((8 : ℚ) * (x 687)) + ((2 : ℚ) * (x 688)) + ((4 : ℚ) * (x 689)) + ((48 : ℚ) * (x 693)) + ((44 : ℚ) * (x 696)) + ((40 : ℚ) * (x 699)) + (x 702) + (-(x 700)) + (x 708) + (-(x 706)) + (x 714) + (-(x 712)) + (x 720) + (-(x 718)) + (x 726) + (-(x 724)) + (x 732) + (-(x 730)) + (x 738) + (-(x 736)) + (x 744) + (-(x 742)) + (x 750) + (-(x 748)) + (x 756) + (-(x 754)) + (x 762) + (-(x 760)) + (x 768) + (-(x 766)) + (x 774) + (-(x 772)) + (x 780) + (-(x 778)) + (x 786) + (-(x 784)) + (x 792) + (-(x 790)) + (x 798) + (-(x 796)) + (x 804) + (-(x 802)) + (x 810) + (-(x 808)) + (x 816) + (-(x 814)) + (x 822) + (-(x 820)) + ((2 : ℚ) * (x 148)) + ((4 : ℚ) * (x 149)) + ((2 : ℚ) * (x 150)) + ((6 : ℚ) * (x 151)) + ((6 : ℚ) * (x 152)) + ((6 : ℚ) * (x 153)) + ((8 : ℚ) * (x 154)) + ((10 : ℚ) * (x 155)) + ((8 : ℚ) * (x 156)) + ((12 : ℚ) * (x 157)) + ((10 : ℚ) * (x 158)) + ((14 : ℚ) * (x 159)) + ((16 : ℚ) * (x 160)) + ((14 : ℚ) * (x 161)) + ((18 : ℚ) * (x 162)) + ((16 : ℚ) * (x 163)) + ((20 : ℚ) * (x 164)) + ((20 : ℚ) * (x 165)) + ((20 : ℚ) * (x 166)) + ((24 : ℚ) * (x 167)) + ((22 : ℚ) * (x 168)) + ((26 : ℚ) * (x 169)) + ((26 : ℚ) * (x 170)) + ((26 : ℚ) * (x 171)) + ((28 : ℚ) * (x 172)) + ((30 : ℚ) * (x 173)) + ((28 : ℚ) * (x 174)) + ((32 : ℚ) * (x 175)) + ((30 : ℚ) * (x 176)) + ((34 : ℚ) * (x 177)) + ((36 : ℚ) * (x 178)) + ((34 : ℚ) * (x 179)) + (x 180) + (-(x 183)) + ((4 : ℚ) * (x 378)) + ((6 : ℚ) * (x 379)) + ((8 : ℚ) * (x 380)) + ((10 : ℚ) * (x 381)) + ((10 : ℚ) * (x 382)) + ((12 : ℚ) * (x 383)) + ((12 : ℚ) * (x 384)) + ((14 : ℚ) * (x 385)) + ((16 : ℚ) * (x 386)) + ((18 : ℚ) * (x 387)) + ((18 : ℚ) * (x 388)) + ((20 : ℚ) * (x 389)) + ((20 : ℚ) * (x 390)) + ((24 : ℚ) * (x 391)) + ((26 : ℚ) * (x 392)) + ((28 : ℚ) * (x 393)) + ((30 : ℚ) * (x 394)) + ((30 : ℚ) * (x 395)) + ((32 : ℚ) * (x 396)) + ((32 : ℚ) * (x 397)) + ((34 : ℚ) * (x 398)) + ((36 : ℚ) * (x 399)) + (x 401) + (-(x 400)) + ((2 : ℚ) * (x 602)) + ((2 : ℚ) * (x 603)) + ((4 : ℚ) * (x 604)) + ((8 : ℚ) * (x 605)) + ((8 : ℚ) * (x 606)) + ((10 : ℚ) * (x 607)) + ((12 : ℚ) * (x 608)) + ((12 : ℚ) * (x 609)) + ((12 : ℚ) * (x 610)) + ((16 : ℚ) * (x 611)) + ((16 : ℚ) * (x 612)) + ((20 : ℚ) * (x 613)) + ((20 : ℚ) * (x 614)) + ((22 : ℚ) * (x 615)) + ((24 : ℚ) * (x 616)) + ((24 : ℚ) * (x 617)) + ((24 : ℚ) * (x 618)) + ((28 : ℚ) * (x 619)) + ((28 : ℚ) * (x 620)) + ((30 : ℚ) * (x 621)) + ((32 : ℚ) * (x 622)) + ((32 : ℚ) * (x 623)) + ((32 : ℚ) * (x 624)) + (x 626) + (-(x 625)) + ((4 : ℚ) * (x 827)) + ((8 : ℚ) * (x 828)) + ((8 : ℚ) * (x 829)) + ((10 : ℚ) * (x 830)) + ((12 : ℚ) * (x 831)) + ((12 : ℚ) * (x 832)) + ((12 : ℚ) * (x 833)) + ((16 : ℚ) * (x 834)) + ((16 : ℚ) * (x 835)) + ((18 : ℚ) * (x 836)) + ((20 : ℚ) * (x 837)) + ((20 : ℚ) * (x 838)) + ((20 : ℚ) * (x 839)) + ((24 : ℚ) * (x 840)) + ((28 : ℚ) * (x 841)) + ((28 : ℚ) * (x 842)) + ((30 : ℚ) * (x 843)) + ((32 : ℚ) * (x 844)) + ((32 : ℚ) * (x 845)) + ((32 : ℚ) * (x 846)) + (x 848) + (-(x 847))) ≤ (x 2))) :
    positiveBeta3.Holds x 760 := by
  change r760.Holds x
  norm_num [r760,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide760 {v : Fin 4} (P : PackedInput v) (hm : v=3) (table : Fin 49→ℚ)
    (budget : P.scalar 861+((packedExteriorFold P (fun c => PositiveLedger.evenOrder c.leading) ⟨-1,0,1,0,0⟩+packedOriginalFold P (fun c => PositiveLedger.evenOrder c.leading) ⟨-1,0,1,0,0⟩ : ℤ):ℚ)+packedPoleEven P≤P.scalar 2) : positiveBeta3.Holds (packedPoint P hm table) 760 := by
  subst v
  apply semanticWide760 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta3.tableSlot table (packedBase P rfl))
  change (((packedPoint P rfl table 861) + ((24 : ℚ) * (packedPoint P rfl table 13)) + ((26 : ℚ) * (packedPoint P rfl table 14)) + ((28 : ℚ) * (packedPoint P rfl table 15)) + ((30 : ℚ) * (packedPoint P rfl table 16)) + ((32 : ℚ) * (packedPoint P rfl table 17)) + ((34 : ℚ) * (packedPoint P rfl table 18)) + ((36 : ℚ) * (packedPoint P rfl table 19)) + ((38 : ℚ) * (packedPoint P rfl table 20)) + ((40 : ℚ) * (packedPoint P rfl table 21)) + ((42 : ℚ) * (packedPoint P rfl table 22)) + ((44 : ℚ) * (packedPoint P rfl table 23)) + ((46 : ℚ) * (packedPoint P rfl table 24)) + ((22 : ℚ) * (packedPoint P rfl table 25)) + ((24 : ℚ) * (packedPoint P rfl table 26)) + ((26 : ℚ) * (packedPoint P rfl table 27)) + ((28 : ℚ) * (packedPoint P rfl table 28)) + ((30 : ℚ) * (packedPoint P rfl table 29)) + ((32 : ℚ) * (packedPoint P rfl table 30)) + ((34 : ℚ) * (packedPoint P rfl table 31)) + ((36 : ℚ) * (packedPoint P rfl table 32)) + ((38 : ℚ) * (packedPoint P rfl table 33)) + ((40 : ℚ) * (packedPoint P rfl table 34)) + ((42 : ℚ) * (packedPoint P rfl table 35)) + ((18 : ℚ) * (packedPoint P rfl table 36)) + ((20 : ℚ) * (packedPoint P rfl table 37)) + ((22 : ℚ) * (packedPoint P rfl table 38)) + ((24 : ℚ) * (packedPoint P rfl table 39)) + ((26 : ℚ) * (packedPoint P rfl table 40)) + ((28 : ℚ) * (packedPoint P rfl table 41)) + ((30 : ℚ) * (packedPoint P rfl table 42)) + ((32 : ℚ) * (packedPoint P rfl table 43)) + ((34 : ℚ) * (packedPoint P rfl table 44)) + ((36 : ℚ) * (packedPoint P rfl table 45)) + ((42 : ℚ) * (packedPoint P rfl table 46)) + ((16 : ℚ) * (packedPoint P rfl table 47)) + ((18 : ℚ) * (packedPoint P rfl table 48)) + ((20 : ℚ) * (packedPoint P rfl table 49)) + ((22 : ℚ) * (packedPoint P rfl table 50)) + ((24 : ℚ) * (packedPoint P rfl table 51)) + ((26 : ℚ) * (packedPoint P rfl table 52)) + ((28 : ℚ) * (packedPoint P rfl table 53)) + ((30 : ℚ) * (packedPoint P rfl table 54)) + ((32 : ℚ) * (packedPoint P rfl table 55)) + ((14 : ℚ) * (packedPoint P rfl table 56)) + ((14 : ℚ) * (packedPoint P rfl table 57)) + ((16 : ℚ) * (packedPoint P rfl table 58)) + ((18 : ℚ) * (packedPoint P rfl table 59)) + ((20 : ℚ) * (packedPoint P rfl table 60)) + ((22 : ℚ) * (packedPoint P rfl table 61)) + ((24 : ℚ) * (packedPoint P rfl table 62)) + ((26 : ℚ) * (packedPoint P rfl table 63)) + ((32 : ℚ) * (packedPoint P rfl table 64)) + ((12 : ℚ) * (packedPoint P rfl table 65)) + ((14 : ℚ) * (packedPoint P rfl table 66)) + ((16 : ℚ) * (packedPoint P rfl table 67)) + ((18 : ℚ) * (packedPoint P rfl table 68)) + ((20 : ℚ) * (packedPoint P rfl table 69)) + ((22 : ℚ) * (packedPoint P rfl table 70)) + ((8 : ℚ) * (packedPoint P rfl table 71)) + ((10 : ℚ) * (packedPoint P rfl table 72)) + ((12 : ℚ) * (packedPoint P rfl table 73)) + ((14 : ℚ) * (packedPoint P rfl table 74)) + ((16 : ℚ) * (packedPoint P rfl table 75)) + ((22 : ℚ) * (packedPoint P rfl table 76)) + ((6 : ℚ) * (packedPoint P rfl table 77)) + ((8 : ℚ) * (packedPoint P rfl table 78)) + ((10 : ℚ) * (packedPoint P rfl table 79)) + ((12 : ℚ) * (packedPoint P rfl table 80)) + ((4 : ℚ) * (packedPoint P rfl table 81)) + ((4 : ℚ) * (packedPoint P rfl table 82)) + ((6 : ℚ) * (packedPoint P rfl table 83)) + ((12 : ℚ) * (packedPoint P rfl table 84)) + ((2 : ℚ) * (packedPoint P rfl table 85)) + ((2 : ℚ) * (packedPoint P rfl table 88)) + (packedPoint P rfl table 96) + (-(packedPoint P rfl table 95)) + (packedPoint P rfl table 102) + (-(packedPoint P rfl table 101)) + (packedPoint P rfl table 108) + (-(packedPoint P rfl table 107)) + (packedPoint P rfl table 114) + (-(packedPoint P rfl table 113)) + (packedPoint P rfl table 120) + (-(packedPoint P rfl table 119)) + (packedPoint P rfl table 126) + (-(packedPoint P rfl table 125)) + (packedPoint P rfl table 132) + (-(packedPoint P rfl table 131)) + (packedPoint P rfl table 138) + (-(packedPoint P rfl table 137)) + (packedPoint P rfl table 144) + (-(packedPoint P rfl table 143)) + ((20 : ℚ) * (packedPoint P rfl table 184)) + ((22 : ℚ) * (packedPoint P rfl table 185)) + ((24 : ℚ) * (packedPoint P rfl table 186)) + ((26 : ℚ) * (packedPoint P rfl table 187)) + ((28 : ℚ) * (packedPoint P rfl table 188)) + ((30 : ℚ) * (packedPoint P rfl table 189)) + ((32 : ℚ) * (packedPoint P rfl table 190)) + ((34 : ℚ) * (packedPoint P rfl table 191)) + ((36 : ℚ) * (packedPoint P rfl table 192)) + ((38 : ℚ) * (packedPoint P rfl table 193)) + ((40 : ℚ) * (packedPoint P rfl table 194)) + ((42 : ℚ) * (packedPoint P rfl table 195)) + ((20 : ℚ) * (packedPoint P rfl table 196)) + ((22 : ℚ) * (packedPoint P rfl table 197)) + ((24 : ℚ) * (packedPoint P rfl table 198)) + ((26 : ℚ) * (packedPoint P rfl table 199)) + ((28 : ℚ) * (packedPoint P rfl table 200)) + ((30 : ℚ) * (packedPoint P rfl table 201)) + ((32 : ℚ) * (packedPoint P rfl table 202)) + ((34 : ℚ) * (packedPoint P rfl table 203)) + ((36 : ℚ) * (packedPoint P rfl table 204)) + ((38 : ℚ) * (packedPoint P rfl table 205)) + ((16 : ℚ) * (packedPoint P rfl table 206)) + ((18 : ℚ) * (packedPoint P rfl table 207)) + ((20 : ℚ) * (packedPoint P rfl table 208)) + ((22 : ℚ) * (packedPoint P rfl table 209)) + ((24 : ℚ) * (packedPoint P rfl table 210)) + ((26 : ℚ) * (packedPoint P rfl table 211)) + ((28 : ℚ) * (packedPoint P rfl table 212)) + ((30 : ℚ) * (packedPoint P rfl table 213)) + ((32 : ℚ) * (packedPoint P rfl table 214)) + ((14 : ℚ) * (packedPoint P rfl table 215)) + ((16 : ℚ) * (packedPoint P rfl table 216)) + ((18 : ℚ) * (packedPoint P rfl table 217)) + ((20 : ℚ) * (packedPoint P rfl table 218)) + ((22 : ℚ) * (packedPoint P rfl table 219)) + ((24 : ℚ) * (packedPoint P rfl table 220)) + ((26 : ℚ) * (packedPoint P rfl table 221)) + ((28 : ℚ) * (packedPoint P rfl table 222)) + ((10 : ℚ) * (packedPoint P rfl table 223)) + ((12 : ℚ) * (packedPoint P rfl table 224)) + ((14 : ℚ) * (packedPoint P rfl table 225)) + ((16 : ℚ) * (packedPoint P rfl table 226)) + ((18 : ℚ) * (packedPoint P rfl table 227)) + ((20 : ℚ) * (packedPoint P rfl table 228)) + ((22 : ℚ) * (packedPoint P rfl table 229)) + ((10 : ℚ) * (packedPoint P rfl table 230)) + ((12 : ℚ) * (packedPoint P rfl table 231)) + ((14 : ℚ) * (packedPoint P rfl table 232)) + ((16 : ℚ) * (packedPoint P rfl table 233)) + ((18 : ℚ) * (packedPoint P rfl table 234)) + ((6 : ℚ) * (packedPoint P rfl table 235)) + ((8 : ℚ) * (packedPoint P rfl table 236)) + ((10 : ℚ) * (packedPoint P rfl table 237)) + ((12 : ℚ) * (packedPoint P rfl table 238)) + ((4 : ℚ) * (packedPoint P rfl table 239)) + ((6 : ℚ) * (packedPoint P rfl table 240)) + ((8 : ℚ) * (packedPoint P rfl table 241)) + ((2 : ℚ) * (packedPoint P rfl table 243)) + ((46 : ℚ) * (packedPoint P rfl table 247)) + ((42 : ℚ) * (packedPoint P rfl table 250)) + (packedPoint P rfl table 254) + (-(packedPoint P rfl table 252)) + (packedPoint P rfl table 260) + (-(packedPoint P rfl table 258)) + (packedPoint P rfl table 266) + (-(packedPoint P rfl table 264)) + (packedPoint P rfl table 272) + (-(packedPoint P rfl table 270)) + (packedPoint P rfl table 278) + (-(packedPoint P rfl table 276)) + (packedPoint P rfl table 284) + (-(packedPoint P rfl table 282)) + (packedPoint P rfl table 290) + (-(packedPoint P rfl table 288)) + (packedPoint P rfl table 296) + (-(packedPoint P rfl table 294)) + (packedPoint P rfl table 302) + (-(packedPoint P rfl table 300)) + (packedPoint P rfl table 308) + (-(packedPoint P rfl table 306)) + (packedPoint P rfl table 314) + (-(packedPoint P rfl table 312)) + (packedPoint P rfl table 320) + (-(packedPoint P rfl table 318)) + (packedPoint P rfl table 326) + (-(packedPoint P rfl table 324)) + (packedPoint P rfl table 332) + (-(packedPoint P rfl table 330)) + (packedPoint P rfl table 338) + (-(packedPoint P rfl table 336)) + (packedPoint P rfl table 344) + (-(packedPoint P rfl table 342)) + (packedPoint P rfl table 350) + (-(packedPoint P rfl table 348)) + (packedPoint P rfl table 356) + (-(packedPoint P rfl table 354)) + (packedPoint P rfl table 362) + (-(packedPoint P rfl table 360)) + (packedPoint P rfl table 368) + (-(packedPoint P rfl table 366)) + (packedPoint P rfl table 374) + (-(packedPoint P rfl table 372)) + ((24 : ℚ) * (packedPoint P rfl table 404)) + ((26 : ℚ) * (packedPoint P rfl table 405)) + ((28 : ℚ) * (packedPoint P rfl table 406)) + ((30 : ℚ) * (packedPoint P rfl table 407)) + ((32 : ℚ) * (packedPoint P rfl table 408)) + ((34 : ℚ) * (packedPoint P rfl table 409)) + ((36 : ℚ) * (packedPoint P rfl table 410)) + ((38 : ℚ) * (packedPoint P rfl table 411)) + ((40 : ℚ) * (packedPoint P rfl table 412)) + ((42 : ℚ) * (packedPoint P rfl table 413)) + ((44 : ℚ) * (packedPoint P rfl table 414)) + ((46 : ℚ) * (packedPoint P rfl table 415)) + ((20 : ℚ) * (packedPoint P rfl table 416)) + ((22 : ℚ) * (packedPoint P rfl table 417)) + ((24 : ℚ) * (packedPoint P rfl table 418)) + ((26 : ℚ) * (packedPoint P rfl table 419)) + ((28 : ℚ) * (packedPoint P rfl table 420)) + ((30 : ℚ) * (packedPoint P rfl table 421)) + ((32 : ℚ) * (packedPoint P rfl table 422)) + ((34 : ℚ) * (packedPoint P rfl table 423)) + ((36 : ℚ) * (packedPoint P rfl table 424)) + ((38 : ℚ) * (packedPoint P rfl table 425)) + ((18 : ℚ) * (packedPoint P rfl table 426)) + ((20 : ℚ) * (packedPoint P rfl table 427)) + ((22 : ℚ) * (packedPoint P rfl table 428)) + ((24 : ℚ) * (packedPoint P rfl table 429)) + ((26 : ℚ) * (packedPoint P rfl table 430)) + ((28 : ℚ) * (packedPoint P rfl table 431)) + ((30 : ℚ) * (packedPoint P rfl table 432)) + ((32 : ℚ) * (packedPoint P rfl table 433)) + ((34 : ℚ) * (packedPoint P rfl table 434)) + ((36 : ℚ) * (packedPoint P rfl table 435)) + ((14 : ℚ) * (packedPoint P rfl table 436)) + ((16 : ℚ) * (packedPoint P rfl table 437)) + ((18 : ℚ) * (packedPoint P rfl table 438)) + ((20 : ℚ) * (packedPoint P rfl table 439)) + ((22 : ℚ) * (packedPoint P rfl table 440)) + ((24 : ℚ) * (packedPoint P rfl table 441)) + ((26 : ℚ) * (packedPoint P rfl table 442)) + ((28 : ℚ) * (packedPoint P rfl table 443)) + ((14 : ℚ) * (packedPoint P rfl table 444)) + ((16 : ℚ) * (packedPoint P rfl table 445)) + ((18 : ℚ) * (packedPoint P rfl table 446)) + ((20 : ℚ) * (packedPoint P rfl table 447)) + ((22 : ℚ) * (packedPoint P rfl table 448)) + ((24 : ℚ) * (packedPoint P rfl table 449)) + ((26 : ℚ) * (packedPoint P rfl table 450)) + ((10 : ℚ) * (packedPoint P rfl table 451)) + ((12 : ℚ) * (packedPoint P rfl table 452)) + ((14 : ℚ) * (packedPoint P rfl table 453)) + ((16 : ℚ) * (packedPoint P rfl table 454)) + ((18 : ℚ) * (packedPoint P rfl table 455)) + ((8 : ℚ) * (packedPoint P rfl table 456)) + ((10 : ℚ) * (packedPoint P rfl table 457)) + ((12 : ℚ) * (packedPoint P rfl table 458)) + ((14 : ℚ) * (packedPoint P rfl table 459)) + ((16 : ℚ) * (packedPoint P rfl table 460)) + ((4 : ℚ) * (packedPoint P rfl table 461)) + ((6 : ℚ) * (packedPoint P rfl table 462)) + ((8 : ℚ) * (packedPoint P rfl table 463)) + ((4 : ℚ) * (packedPoint P rfl table 464)) + ((6 : ℚ) * (packedPoint P rfl table 465)) + ((48 : ℚ) * (packedPoint P rfl table 469)) + ((44 : ℚ) * (packedPoint P rfl table 472)) + ((40 : ℚ) * (packedPoint P rfl table 475)) + (packedPoint P rfl table 478) + (-(packedPoint P rfl table 476)) + (packedPoint P rfl table 484) + (-(packedPoint P rfl table 482)) + (packedPoint P rfl table 490) + (-(packedPoint P rfl table 488)) + (packedPoint P rfl table 496) + (-(packedPoint P rfl table 494)) + (packedPoint P rfl table 502) + (-(packedPoint P rfl table 500)) + (packedPoint P rfl table 508) + (-(packedPoint P rfl table 506)) + (packedPoint P rfl table 514) + (-(packedPoint P rfl table 512)) + (packedPoint P rfl table 520) + (-(packedPoint P rfl table 518)) + (packedPoint P rfl table 526) + (-(packedPoint P rfl table 524)) + (packedPoint P rfl table 532) + (-(packedPoint P rfl table 530)) + (packedPoint P rfl table 538) + (-(packedPoint P rfl table 536)) + (packedPoint P rfl table 544) + (-(packedPoint P rfl table 542)) + (packedPoint P rfl table 550) + (-(packedPoint P rfl table 548)) + (packedPoint P rfl table 556) + (-(packedPoint P rfl table 554)) + (packedPoint P rfl table 562) + (-(packedPoint P rfl table 560)) + (packedPoint P rfl table 568) + (-(packedPoint P rfl table 566)) + (packedPoint P rfl table 574) + (-(packedPoint P rfl table 572)) + (packedPoint P rfl table 580) + (-(packedPoint P rfl table 578)) + (packedPoint P rfl table 586) + (-(packedPoint P rfl table 584)) + (packedPoint P rfl table 592) + (-(packedPoint P rfl table 590)) + (packedPoint P rfl table 598) + (-(packedPoint P rfl table 596)) + ((22 : ℚ) * (packedPoint P rfl table 630)) + ((24 : ℚ) * (packedPoint P rfl table 631)) + ((26 : ℚ) * (packedPoint P rfl table 632)) + ((28 : ℚ) * (packedPoint P rfl table 633)) + ((30 : ℚ) * (packedPoint P rfl table 634)) + ((32 : ℚ) * (packedPoint P rfl table 635)) + ((34 : ℚ) * (packedPoint P rfl table 636)) + ((36 : ℚ) * (packedPoint P rfl table 637)) + ((38 : ℚ) * (packedPoint P rfl table 638)) + ((40 : ℚ) * (packedPoint P rfl table 639)) + ((42 : ℚ) * (packedPoint P rfl table 640)) + ((44 : ℚ) * (packedPoint P rfl table 641)) + ((20 : ℚ) * (packedPoint P rfl table 642)) + ((22 : ℚ) * (packedPoint P rfl table 643)) + ((24 : ℚ) * (packedPoint P rfl table 644)) + ((26 : ℚ) * (packedPoint P rfl table 645)) + ((28 : ℚ) * (packedPoint P rfl table 646)) + ((30 : ℚ) * (packedPoint P rfl table 647)) + ((32 : ℚ) * (packedPoint P rfl table 648)) + ((34 : ℚ) * (packedPoint P rfl table 649)) + ((36 : ℚ) * (packedPoint P rfl table 650)) + ((38 : ℚ) * (packedPoint P rfl table 651)) + ((18 : ℚ) * (packedPoint P rfl table 652)) + ((20 : ℚ) * (packedPoint P rfl table 653)) + ((22 : ℚ) * (packedPoint P rfl table 654)) + ((24 : ℚ) * (packedPoint P rfl table 655)) + ((26 : ℚ) * (packedPoint P rfl table 656)) + ((28 : ℚ) * (packedPoint P rfl table 657)) + ((30 : ℚ) * (packedPoint P rfl table 658)) + ((32 : ℚ) * (packedPoint P rfl table 659)) + ((34 : ℚ) * (packedPoint P rfl table 660)) + ((14 : ℚ) * (packedPoint P rfl table 661)) + ((16 : ℚ) * (packedPoint P rfl table 662)) + ((18 : ℚ) * (packedPoint P rfl table 663)) + ((20 : ℚ) * (packedPoint P rfl table 664)) + ((22 : ℚ) * (packedPoint P rfl table 665)) + ((24 : ℚ) * (packedPoint P rfl table 666)) + ((26 : ℚ) * (packedPoint P rfl table 667)) + ((28 : ℚ) * (packedPoint P rfl table 668)) + ((12 : ℚ) * (packedPoint P rfl table 669)) + ((14 : ℚ) * (packedPoint P rfl table 670)) + ((16 : ℚ) * (packedPoint P rfl table 671)) + ((18 : ℚ) * (packedPoint P rfl table 672)) + ((20 : ℚ) * (packedPoint P rfl table 673)) + ((22 : ℚ) * (packedPoint P rfl table 674)) + ((24 : ℚ) * (packedPoint P rfl table 675)) + ((10 : ℚ) * (packedPoint P rfl table 676)) + ((12 : ℚ) * (packedPoint P rfl table 677)) + ((14 : ℚ) * (packedPoint P rfl table 678)) + ((16 : ℚ) * (packedPoint P rfl table 679)) + ((18 : ℚ) * (packedPoint P rfl table 680)) + ((8 : ℚ) * (packedPoint P rfl table 681)) + ((10 : ℚ) * (packedPoint P rfl table 682)) + ((12 : ℚ) * (packedPoint P rfl table 683)) + ((14 : ℚ) * (packedPoint P rfl table 684)) + ((4 : ℚ) * (packedPoint P rfl table 685)) + ((6 : ℚ) * (packedPoint P rfl table 686)) + ((8 : ℚ) * (packedPoint P rfl table 687)) + ((2 : ℚ) * (packedPoint P rfl table 688)) + ((4 : ℚ) * (packedPoint P rfl table 689)) + ((48 : ℚ) * (packedPoint P rfl table 693)) + ((44 : ℚ) * (packedPoint P rfl table 696)) + ((40 : ℚ) * (packedPoint P rfl table 699)) + (packedPoint P rfl table 702) + (-(packedPoint P rfl table 700)) + (packedPoint P rfl table 708) + (-(packedPoint P rfl table 706)) + (packedPoint P rfl table 714) + (-(packedPoint P rfl table 712)) + (packedPoint P rfl table 720) + (-(packedPoint P rfl table 718)) + (packedPoint P rfl table 726) + (-(packedPoint P rfl table 724)) + (packedPoint P rfl table 732) + (-(packedPoint P rfl table 730)) + (packedPoint P rfl table 738) + (-(packedPoint P rfl table 736)) + (packedPoint P rfl table 744) + (-(packedPoint P rfl table 742)) + (packedPoint P rfl table 750) + (-(packedPoint P rfl table 748)) + (packedPoint P rfl table 756) + (-(packedPoint P rfl table 754)) + (packedPoint P rfl table 762) + (-(packedPoint P rfl table 760)) + (packedPoint P rfl table 768) + (-(packedPoint P rfl table 766)) + (packedPoint P rfl table 774) + (-(packedPoint P rfl table 772)) + (packedPoint P rfl table 780) + (-(packedPoint P rfl table 778)) + (packedPoint P rfl table 786) + (-(packedPoint P rfl table 784)) + (packedPoint P rfl table 792) + (-(packedPoint P rfl table 790)) + (packedPoint P rfl table 798) + (-(packedPoint P rfl table 796)) + (packedPoint P rfl table 804) + (-(packedPoint P rfl table 802)) + (packedPoint P rfl table 810) + (-(packedPoint P rfl table 808)) + (packedPoint P rfl table 816) + (-(packedPoint P rfl table 814)) + (packedPoint P rfl table 822) + (-(packedPoint P rfl table 820)) + ((2 : ℚ) * (packedPoint P rfl table 148)) + ((4 : ℚ) * (packedPoint P rfl table 149)) + ((2 : ℚ) * (packedPoint P rfl table 150)) + ((6 : ℚ) * (packedPoint P rfl table 151)) + ((6 : ℚ) * (packedPoint P rfl table 152)) + ((6 : ℚ) * (packedPoint P rfl table 153)) + ((8 : ℚ) * (packedPoint P rfl table 154)) + ((10 : ℚ) * (packedPoint P rfl table 155)) + ((8 : ℚ) * (packedPoint P rfl table 156)) + ((12 : ℚ) * (packedPoint P rfl table 157)) + ((10 : ℚ) * (packedPoint P rfl table 158)) + ((14 : ℚ) * (packedPoint P rfl table 159)) + ((16 : ℚ) * (packedPoint P rfl table 160)) + ((14 : ℚ) * (packedPoint P rfl table 161)) + ((18 : ℚ) * (packedPoint P rfl table 162)) + ((16 : ℚ) * (packedPoint P rfl table 163)) + ((20 : ℚ) * (packedPoint P rfl table 164)) + ((20 : ℚ) * (packedPoint P rfl table 165)) + ((20 : ℚ) * (packedPoint P rfl table 166)) + ((24 : ℚ) * (packedPoint P rfl table 167)) + ((22 : ℚ) * (packedPoint P rfl table 168)) + ((26 : ℚ) * (packedPoint P rfl table 169)) + ((26 : ℚ) * (packedPoint P rfl table 170)) + ((26 : ℚ) * (packedPoint P rfl table 171)) + ((28 : ℚ) * (packedPoint P rfl table 172)) + ((30 : ℚ) * (packedPoint P rfl table 173)) + ((28 : ℚ) * (packedPoint P rfl table 174)) + ((32 : ℚ) * (packedPoint P rfl table 175)) + ((30 : ℚ) * (packedPoint P rfl table 176)) + ((34 : ℚ) * (packedPoint P rfl table 177)) + ((36 : ℚ) * (packedPoint P rfl table 178)) + ((34 : ℚ) * (packedPoint P rfl table 179)) + (packedPoint P rfl table 180) + (-(packedPoint P rfl table 183)) + ((4 : ℚ) * (packedPoint P rfl table 378)) + ((6 : ℚ) * (packedPoint P rfl table 379)) + ((8 : ℚ) * (packedPoint P rfl table 380)) + ((10 : ℚ) * (packedPoint P rfl table 381)) + ((10 : ℚ) * (packedPoint P rfl table 382)) + ((12 : ℚ) * (packedPoint P rfl table 383)) + ((12 : ℚ) * (packedPoint P rfl table 384)) + ((14 : ℚ) * (packedPoint P rfl table 385)) + ((16 : ℚ) * (packedPoint P rfl table 386)) + ((18 : ℚ) * (packedPoint P rfl table 387)) + ((18 : ℚ) * (packedPoint P rfl table 388)) + ((20 : ℚ) * (packedPoint P rfl table 389)) + ((20 : ℚ) * (packedPoint P rfl table 390)) + ((24 : ℚ) * (packedPoint P rfl table 391)) + ((26 : ℚ) * (packedPoint P rfl table 392)) + ((28 : ℚ) * (packedPoint P rfl table 393)) + ((30 : ℚ) * (packedPoint P rfl table 394)) + ((30 : ℚ) * (packedPoint P rfl table 395)) + ((32 : ℚ) * (packedPoint P rfl table 396)) + ((32 : ℚ) * (packedPoint P rfl table 397)) + ((34 : ℚ) * (packedPoint P rfl table 398)) + ((36 : ℚ) * (packedPoint P rfl table 399)) + (packedPoint P rfl table 401) + (-(packedPoint P rfl table 400)) + ((2 : ℚ) * (packedPoint P rfl table 602)) + ((2 : ℚ) * (packedPoint P rfl table 603)) + ((4 : ℚ) * (packedPoint P rfl table 604)) + ((8 : ℚ) * (packedPoint P rfl table 605)) + ((8 : ℚ) * (packedPoint P rfl table 606)) + ((10 : ℚ) * (packedPoint P rfl table 607)) + ((12 : ℚ) * (packedPoint P rfl table 608)) + ((12 : ℚ) * (packedPoint P rfl table 609)) + ((12 : ℚ) * (packedPoint P rfl table 610)) + ((16 : ℚ) * (packedPoint P rfl table 611)) + ((16 : ℚ) * (packedPoint P rfl table 612)) + ((20 : ℚ) * (packedPoint P rfl table 613)) + ((20 : ℚ) * (packedPoint P rfl table 614)) + ((22 : ℚ) * (packedPoint P rfl table 615)) + ((24 : ℚ) * (packedPoint P rfl table 616)) + ((24 : ℚ) * (packedPoint P rfl table 617)) + ((24 : ℚ) * (packedPoint P rfl table 618)) + ((28 : ℚ) * (packedPoint P rfl table 619)) + ((28 : ℚ) * (packedPoint P rfl table 620)) + ((30 : ℚ) * (packedPoint P rfl table 621)) + ((32 : ℚ) * (packedPoint P rfl table 622)) + ((32 : ℚ) * (packedPoint P rfl table 623)) + ((32 : ℚ) * (packedPoint P rfl table 624)) + (packedPoint P rfl table 626) + (-(packedPoint P rfl table 625)) + ((4 : ℚ) * (packedPoint P rfl table 827)) + ((8 : ℚ) * (packedPoint P rfl table 828)) + ((8 : ℚ) * (packedPoint P rfl table 829)) + ((10 : ℚ) * (packedPoint P rfl table 830)) + ((12 : ℚ) * (packedPoint P rfl table 831)) + ((12 : ℚ) * (packedPoint P rfl table 832)) + ((12 : ℚ) * (packedPoint P rfl table 833)) + ((16 : ℚ) * (packedPoint P rfl table 834)) + ((16 : ℚ) * (packedPoint P rfl table 835)) + ((18 : ℚ) * (packedPoint P rfl table 836)) + ((20 : ℚ) * (packedPoint P rfl table 837)) + ((20 : ℚ) * (packedPoint P rfl table 838)) + ((20 : ℚ) * (packedPoint P rfl table 839)) + ((24 : ℚ) * (packedPoint P rfl table 840)) + ((28 : ℚ) * (packedPoint P rfl table 841)) + ((28 : ℚ) * (packedPoint P rfl table 842)) + ((30 : ℚ) * (packedPoint P rfl table 843)) + ((32 : ℚ) * (packedPoint P rfl table 844)) + ((32 : ℚ) * (packedPoint P rfl table 845)) + ((32 : ℚ) * (packedPoint P rfl table 846)) + (packedPoint P rfl table 848) + (-(packedPoint P rfl table 847))) ≤ (packedPoint P rfl table 2))
  have at630 : packedPoint P rfl table 630=(P.nodeColumn .B ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=630 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (630:ℕ)≠0),dite_eq_right none]
    rfl
  have at631 : packedPoint P rfl table 631=(P.nodeColumn .B ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=631 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (631:ℕ)≠0),dite_eq_right none]
    rfl
  have at640 : packedPoint P rfl table 640=(P.nodeColumn .B ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=640 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (640:ℕ)≠0),dite_eq_right none]
    rfl
  have at641 : packedPoint P rfl table 641=(P.nodeColumn .B ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=641 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (641:ℕ)≠0),dite_eq_right none]
    rfl
  have at642 : packedPoint P rfl table 642=(P.nodeColumn .B ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=642 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (642:ℕ)≠0),dite_eq_right none]
    rfl
  have at643 : packedPoint P rfl table 643=(P.nodeColumn .B ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=643 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (643:ℕ)≠0),dite_eq_right none]
    rfl
  have at644 : packedPoint P rfl table 644=(P.nodeColumn .B ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=644 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (644:ℕ)≠0),dite_eq_right none]
    rfl
  have at645 : packedPoint P rfl table 645=(P.nodeColumn .B ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=645 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (645:ℕ)≠0),dite_eq_right none]
    rfl
  have at646 : packedPoint P rfl table 646=(P.nodeColumn .B ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=646 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (646:ℕ)≠0),dite_eq_right none]
    rfl
  have at647 : packedPoint P rfl table 647=(P.nodeColumn .B ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=647 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (647:ℕ)≠0),dite_eq_right none]
    rfl
  have at648 : packedPoint P rfl table 648=(P.nodeColumn .B ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=648 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (648:ℕ)≠0),dite_eq_right none]
    rfl
  have at649 : packedPoint P rfl table 649=(P.nodeColumn .B ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=649 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (649:ℕ)≠0),dite_eq_right none]
    rfl
  have at632 : packedPoint P rfl table 632=(P.nodeColumn .B ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=632 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (632:ℕ)≠0),dite_eq_right none]
    rfl
  have at650 : packedPoint P rfl table 650=(P.nodeColumn .B ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=650 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (650:ℕ)≠0),dite_eq_right none]
    rfl
  have at651 : packedPoint P rfl table 651=(P.nodeColumn .B ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=651 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (651:ℕ)≠0),dite_eq_right none]
    rfl
  have at652 : packedPoint P rfl table 652=(P.nodeColumn .B ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=652 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (652:ℕ)≠0),dite_eq_right none]
    rfl
  have at653 : packedPoint P rfl table 653=(P.nodeColumn .B ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=653 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (653:ℕ)≠0),dite_eq_right none]
    rfl
  have at654 : packedPoint P rfl table 654=(P.nodeColumn .B ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=654 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (654:ℕ)≠0),dite_eq_right none]
    rfl
  have at655 : packedPoint P rfl table 655=(P.nodeColumn .B ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=655 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (655:ℕ)≠0),dite_eq_right none]
    rfl
  have at656 : packedPoint P rfl table 656=(P.nodeColumn .B ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=656 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (656:ℕ)≠0),dite_eq_right none]
    rfl
  have at657 : packedPoint P rfl table 657=(P.nodeColumn .B ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=657 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (657:ℕ)≠0),dite_eq_right none]
    rfl
  have at658 : packedPoint P rfl table 658=(P.nodeColumn .B ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=658 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (658:ℕ)≠0),dite_eq_right none]
    rfl
  have at659 : packedPoint P rfl table 659=(P.nodeColumn .B ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=659 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (659:ℕ)≠0),dite_eq_right none]
    rfl
  have at633 : packedPoint P rfl table 633=(P.nodeColumn .B ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=633 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (633:ℕ)≠0),dite_eq_right none]
    rfl
  have at660 : packedPoint P rfl table 660=(P.nodeColumn .B ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=660 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (660:ℕ)≠0),dite_eq_right none]
    rfl
  have at661 : packedPoint P rfl table 661=(P.nodeColumn .B ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=661 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (661:ℕ)≠0),dite_eq_right none]
    rfl
  have at662 : packedPoint P rfl table 662=(P.nodeColumn .B ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=662 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (662:ℕ)≠0),dite_eq_right none]
    rfl
  have at663 : packedPoint P rfl table 663=(P.nodeColumn .B ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=663 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (663:ℕ)≠0),dite_eq_right none]
    rfl
  have at664 : packedPoint P rfl table 664=(P.nodeColumn .B ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=664 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (664:ℕ)≠0),dite_eq_right none]
    rfl
  have at665 : packedPoint P rfl table 665=(P.nodeColumn .B ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=665 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (665:ℕ)≠0),dite_eq_right none]
    rfl
  have at666 : packedPoint P rfl table 666=(P.nodeColumn .B ⟨36,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=666 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (666:ℕ)≠0),dite_eq_right none]
    rfl
  have at667 : packedPoint P rfl table 667=(P.nodeColumn .B ⟨37,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=667 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (667:ℕ)≠0),dite_eq_right none]
    rfl
  have at668 : packedPoint P rfl table 668=(P.nodeColumn .B ⟨38,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=668 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (668:ℕ)≠0),dite_eq_right none]
    rfl
  have at669 : packedPoint P rfl table 669=(P.nodeColumn .B ⟨39,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=669 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (669:ℕ)≠0),dite_eq_right none]
    rfl
  have at634 : packedPoint P rfl table 634=(P.nodeColumn .B ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=634 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (634:ℕ)≠0),dite_eq_right none]
    rfl
  have at670 : packedPoint P rfl table 670=(P.nodeColumn .B ⟨40,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=670 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (670:ℕ)≠0),dite_eq_right none]
    rfl
  have at671 : packedPoint P rfl table 671=(P.nodeColumn .B ⟨41,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=671 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (671:ℕ)≠0),dite_eq_right none]
    rfl
  have at672 : packedPoint P rfl table 672=(P.nodeColumn .B ⟨42,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=672 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (672:ℕ)≠0),dite_eq_right none]
    rfl
  have at673 : packedPoint P rfl table 673=(P.nodeColumn .B ⟨43,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=673 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (673:ℕ)≠0),dite_eq_right none]
    rfl
  have at674 : packedPoint P rfl table 674=(P.nodeColumn .B ⟨44,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=674 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (674:ℕ)≠0),dite_eq_right none]
    rfl
  have at675 : packedPoint P rfl table 675=(P.nodeColumn .B ⟨45,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=675 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (675:ℕ)≠0),dite_eq_right none]
    rfl
  have at676 : packedPoint P rfl table 676=(P.nodeColumn .B ⟨46,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=676 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (676:ℕ)≠0),dite_eq_right none]
    rfl
  have at677 : packedPoint P rfl table 677=(P.nodeColumn .B ⟨47,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=677 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (677:ℕ)≠0),dite_eq_right none]
    rfl
  have at678 : packedPoint P rfl table 678=(P.nodeColumn .B ⟨48,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=678 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (678:ℕ)≠0),dite_eq_right none]
    rfl
  have at679 : packedPoint P rfl table 679=(P.nodeColumn .B ⟨49,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=679 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (679:ℕ)≠0),dite_eq_right none]
    rfl
  have at635 : packedPoint P rfl table 635=(P.nodeColumn .B ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=635 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (635:ℕ)≠0),dite_eq_right none]
    rfl
  have at680 : packedPoint P rfl table 680=(P.nodeColumn .B ⟨50,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=680 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (680:ℕ)≠0),dite_eq_right none]
    rfl
  have at681 : packedPoint P rfl table 681=(P.nodeColumn .B ⟨51,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=681 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (681:ℕ)≠0),dite_eq_right none]
    rfl
  have at682 : packedPoint P rfl table 682=(P.nodeColumn .B ⟨52,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=682 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (682:ℕ)≠0),dite_eq_right none]
    rfl
  have at683 : packedPoint P rfl table 683=(P.nodeColumn .B ⟨53,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=683 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (683:ℕ)≠0),dite_eq_right none]
    rfl
  have at684 : packedPoint P rfl table 684=(P.nodeColumn .B ⟨54,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=684 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (684:ℕ)≠0),dite_eq_right none]
    rfl
  have at685 : packedPoint P rfl table 685=(P.nodeColumn .B ⟨55,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=685 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (685:ℕ)≠0),dite_eq_right none]
    rfl
  have at686 : packedPoint P rfl table 686=(P.nodeColumn .B ⟨56,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=686 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (686:ℕ)≠0),dite_eq_right none]
    rfl
  have at687 : packedPoint P rfl table 687=(P.nodeColumn .B ⟨57,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=687 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (687:ℕ)≠0),dite_eq_right none]
    rfl
  have at688 : packedPoint P rfl table 688=(P.nodeColumn .B ⟨58,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=688 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (688:ℕ)≠0),dite_eq_right none]
    rfl
  have at689 : packedPoint P rfl table 689=(P.nodeColumn .B ⟨59,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=689 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (689:ℕ)≠0),dite_eq_right none]
    rfl
  have at636 : packedPoint P rfl table 636=(P.nodeColumn .B ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=636 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (636:ℕ)≠0),dite_eq_right none]
    rfl
  have at693 : packedPoint P rfl table 693=(P.nodeColumn .B ⟨63,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=693 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (693:ℕ)≠0),dite_eq_right none]
    rfl
  have at696 : packedPoint P rfl table 696=(P.nodeColumn .B ⟨66,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=696 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (696:ℕ)≠0),dite_eq_right none]
    rfl
  have at699 : packedPoint P rfl table 699=(P.nodeColumn .B ⟨69,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=699 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (699:ℕ)≠0),dite_eq_right none]
    rfl
  have at637 : packedPoint P rfl table 637=(P.nodeColumn .B ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=637 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (637:ℕ)≠0),dite_eq_right none]
    rfl
  have at638 : packedPoint P rfl table 638=(P.nodeColumn .B ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=638 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (638:ℕ)≠0),dite_eq_right none]
    rfl
  have at639 : packedPoint P rfl table 639=(P.nodeColumn .B ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=639 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (639:ℕ)≠0),dite_eq_right none]
    rfl
  have at184 : packedPoint P rfl table 184=(P.nodeColumn .H ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=184 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (184:ℕ)≠0),dite_eq_right none]
    rfl
  have at185 : packedPoint P rfl table 185=(P.nodeColumn .H ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=185 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (185:ℕ)≠0),dite_eq_right none]
    rfl
  have at194 : packedPoint P rfl table 194=(P.nodeColumn .H ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=194 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (194:ℕ)≠0),dite_eq_right none]
    rfl
  have at195 : packedPoint P rfl table 195=(P.nodeColumn .H ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=195 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (195:ℕ)≠0),dite_eq_right none]
    rfl
  have at196 : packedPoint P rfl table 196=(P.nodeColumn .H ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=196 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (196:ℕ)≠0),dite_eq_right none]
    rfl
  have at197 : packedPoint P rfl table 197=(P.nodeColumn .H ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=197 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (197:ℕ)≠0),dite_eq_right none]
    rfl
  have at198 : packedPoint P rfl table 198=(P.nodeColumn .H ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=198 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (198:ℕ)≠0),dite_eq_right none]
    rfl
  have at199 : packedPoint P rfl table 199=(P.nodeColumn .H ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=199 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (199:ℕ)≠0),dite_eq_right none]
    rfl
  have at200 : packedPoint P rfl table 200=(P.nodeColumn .H ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=200 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (200:ℕ)≠0),dite_eq_right none]
    rfl
  have at201 : packedPoint P rfl table 201=(P.nodeColumn .H ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=201 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (201:ℕ)≠0),dite_eq_right none]
    rfl
  have at202 : packedPoint P rfl table 202=(P.nodeColumn .H ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=202 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (202:ℕ)≠0),dite_eq_right none]
    rfl
  have at203 : packedPoint P rfl table 203=(P.nodeColumn .H ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=203 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (203:ℕ)≠0),dite_eq_right none]
    rfl
  have at186 : packedPoint P rfl table 186=(P.nodeColumn .H ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=186 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (186:ℕ)≠0),dite_eq_right none]
    rfl
  have at204 : packedPoint P rfl table 204=(P.nodeColumn .H ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=204 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (204:ℕ)≠0),dite_eq_right none]
    rfl
  have at205 : packedPoint P rfl table 205=(P.nodeColumn .H ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=205 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (205:ℕ)≠0),dite_eq_right none]
    rfl
  have at206 : packedPoint P rfl table 206=(P.nodeColumn .H ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=206 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (206:ℕ)≠0),dite_eq_right none]
    rfl
  have at207 : packedPoint P rfl table 207=(P.nodeColumn .H ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=207 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (207:ℕ)≠0),dite_eq_right none]
    rfl
  have at208 : packedPoint P rfl table 208=(P.nodeColumn .H ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=208 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (208:ℕ)≠0),dite_eq_right none]
    rfl
  have at209 : packedPoint P rfl table 209=(P.nodeColumn .H ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=209 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (209:ℕ)≠0),dite_eq_right none]
    rfl
  have at210 : packedPoint P rfl table 210=(P.nodeColumn .H ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=210 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (210:ℕ)≠0),dite_eq_right none]
    rfl
  have at211 : packedPoint P rfl table 211=(P.nodeColumn .H ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=211 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (211:ℕ)≠0),dite_eq_right none]
    rfl
  have at212 : packedPoint P rfl table 212=(P.nodeColumn .H ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=212 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (212:ℕ)≠0),dite_eq_right none]
    rfl
  have at213 : packedPoint P rfl table 213=(P.nodeColumn .H ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=213 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (213:ℕ)≠0),dite_eq_right none]
    rfl
  have at187 : packedPoint P rfl table 187=(P.nodeColumn .H ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=187 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (187:ℕ)≠0),dite_eq_right none]
    rfl
  have at214 : packedPoint P rfl table 214=(P.nodeColumn .H ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=214 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (214:ℕ)≠0),dite_eq_right none]
    rfl
  have at215 : packedPoint P rfl table 215=(P.nodeColumn .H ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=215 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (215:ℕ)≠0),dite_eq_right none]
    rfl
  have at216 : packedPoint P rfl table 216=(P.nodeColumn .H ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=216 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (216:ℕ)≠0),dite_eq_right none]
    rfl
  have at217 : packedPoint P rfl table 217=(P.nodeColumn .H ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=217 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (217:ℕ)≠0),dite_eq_right none]
    rfl
  have at218 : packedPoint P rfl table 218=(P.nodeColumn .H ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=218 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (218:ℕ)≠0),dite_eq_right none]
    rfl
  have at219 : packedPoint P rfl table 219=(P.nodeColumn .H ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=219 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (219:ℕ)≠0),dite_eq_right none]
    rfl
  have at220 : packedPoint P rfl table 220=(P.nodeColumn .H ⟨36,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=220 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (220:ℕ)≠0),dite_eq_right none]
    rfl
  have at221 : packedPoint P rfl table 221=(P.nodeColumn .H ⟨37,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=221 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (221:ℕ)≠0),dite_eq_right none]
    rfl
  have at222 : packedPoint P rfl table 222=(P.nodeColumn .H ⟨38,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=222 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (222:ℕ)≠0),dite_eq_right none]
    rfl
  have at223 : packedPoint P rfl table 223=(P.nodeColumn .H ⟨39,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=223 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (223:ℕ)≠0),dite_eq_right none]
    rfl
  have at188 : packedPoint P rfl table 188=(P.nodeColumn .H ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=188 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (188:ℕ)≠0),dite_eq_right none]
    rfl
  have at224 : packedPoint P rfl table 224=(P.nodeColumn .H ⟨40,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=224 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (224:ℕ)≠0),dite_eq_right none]
    rfl
  have at225 : packedPoint P rfl table 225=(P.nodeColumn .H ⟨41,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=225 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (225:ℕ)≠0),dite_eq_right none]
    rfl
  have at226 : packedPoint P rfl table 226=(P.nodeColumn .H ⟨42,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=226 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (226:ℕ)≠0),dite_eq_right none]
    rfl
  have at227 : packedPoint P rfl table 227=(P.nodeColumn .H ⟨43,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=227 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (227:ℕ)≠0),dite_eq_right none]
    rfl
  have at228 : packedPoint P rfl table 228=(P.nodeColumn .H ⟨44,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=228 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (228:ℕ)≠0),dite_eq_right none]
    rfl
  have at229 : packedPoint P rfl table 229=(P.nodeColumn .H ⟨45,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=229 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (229:ℕ)≠0),dite_eq_right none]
    rfl
  have at230 : packedPoint P rfl table 230=(P.nodeColumn .H ⟨46,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=230 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (230:ℕ)≠0),dite_eq_right none]
    rfl
  have at231 : packedPoint P rfl table 231=(P.nodeColumn .H ⟨47,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=231 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (231:ℕ)≠0),dite_eq_right none]
    rfl
  have at232 : packedPoint P rfl table 232=(P.nodeColumn .H ⟨48,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=232 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (232:ℕ)≠0),dite_eq_right none]
    rfl
  have at233 : packedPoint P rfl table 233=(P.nodeColumn .H ⟨49,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=233 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (233:ℕ)≠0),dite_eq_right none]
    rfl
  have at189 : packedPoint P rfl table 189=(P.nodeColumn .H ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=189 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (189:ℕ)≠0),dite_eq_right none]
    rfl
  have at234 : packedPoint P rfl table 234=(P.nodeColumn .H ⟨50,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=234 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (234:ℕ)≠0),dite_eq_right none]
    rfl
  have at235 : packedPoint P rfl table 235=(P.nodeColumn .H ⟨51,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=235 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (235:ℕ)≠0),dite_eq_right none]
    rfl
  have at236 : packedPoint P rfl table 236=(P.nodeColumn .H ⟨52,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=236 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (236:ℕ)≠0),dite_eq_right none]
    rfl
  have at237 : packedPoint P rfl table 237=(P.nodeColumn .H ⟨53,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=237 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (237:ℕ)≠0),dite_eq_right none]
    rfl
  have at238 : packedPoint P rfl table 238=(P.nodeColumn .H ⟨54,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=238 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (238:ℕ)≠0),dite_eq_right none]
    rfl
  have at239 : packedPoint P rfl table 239=(P.nodeColumn .H ⟨55,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=239 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (239:ℕ)≠0),dite_eq_right none]
    rfl
  have at240 : packedPoint P rfl table 240=(P.nodeColumn .H ⟨56,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=240 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (240:ℕ)≠0),dite_eq_right none]
    rfl
  have at241 : packedPoint P rfl table 241=(P.nodeColumn .H ⟨57,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=241 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (241:ℕ)≠0),dite_eq_right none]
    rfl
  have at243 : packedPoint P rfl table 243=(P.nodeColumn .H ⟨59,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=243 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (243:ℕ)≠0),dite_eq_right none]
    rfl
  have at190 : packedPoint P rfl table 190=(P.nodeColumn .H ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=190 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (190:ℕ)≠0),dite_eq_right none]
    rfl
  have at247 : packedPoint P rfl table 247=(P.nodeColumn .H ⟨63,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=247 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (247:ℕ)≠0),dite_eq_right none]
    rfl
  have at250 : packedPoint P rfl table 250=(P.nodeColumn .H ⟨66,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=250 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (250:ℕ)≠0),dite_eq_right none]
    rfl
  have at191 : packedPoint P rfl table 191=(P.nodeColumn .H ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=191 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (191:ℕ)≠0),dite_eq_right none]
    rfl
  have at192 : packedPoint P rfl table 192=(P.nodeColumn .H ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=192 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (192:ℕ)≠0),dite_eq_right none]
    rfl
  have at193 : packedPoint P rfl table 193=(P.nodeColumn .H ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=193 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (193:ℕ)≠0),dite_eq_right none]
    rfl
  have at404 : packedPoint P rfl table 404=(P.nodeColumn .T ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=404 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (404:ℕ)≠0),dite_eq_right none]
    rfl
  have at405 : packedPoint P rfl table 405=(P.nodeColumn .T ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=405 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (405:ℕ)≠0),dite_eq_right none]
    rfl
  have at414 : packedPoint P rfl table 414=(P.nodeColumn .T ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=414 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (414:ℕ)≠0),dite_eq_right none]
    rfl
  have at415 : packedPoint P rfl table 415=(P.nodeColumn .T ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=415 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (415:ℕ)≠0),dite_eq_right none]
    rfl
  have at416 : packedPoint P rfl table 416=(P.nodeColumn .T ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=416 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (416:ℕ)≠0),dite_eq_right none]
    rfl
  have at417 : packedPoint P rfl table 417=(P.nodeColumn .T ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=417 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (417:ℕ)≠0),dite_eq_right none]
    rfl
  have at418 : packedPoint P rfl table 418=(P.nodeColumn .T ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=418 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (418:ℕ)≠0),dite_eq_right none]
    rfl
  have at419 : packedPoint P rfl table 419=(P.nodeColumn .T ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=419 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (419:ℕ)≠0),dite_eq_right none]
    rfl
  have at420 : packedPoint P rfl table 420=(P.nodeColumn .T ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=420 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (420:ℕ)≠0),dite_eq_right none]
    rfl
  have at421 : packedPoint P rfl table 421=(P.nodeColumn .T ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=421 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (421:ℕ)≠0),dite_eq_right none]
    rfl
  have at422 : packedPoint P rfl table 422=(P.nodeColumn .T ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=422 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (422:ℕ)≠0),dite_eq_right none]
    rfl
  have at423 : packedPoint P rfl table 423=(P.nodeColumn .T ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=423 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (423:ℕ)≠0),dite_eq_right none]
    rfl
  have at406 : packedPoint P rfl table 406=(P.nodeColumn .T ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=406 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (406:ℕ)≠0),dite_eq_right none]
    rfl
  have at424 : packedPoint P rfl table 424=(P.nodeColumn .T ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=424 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (424:ℕ)≠0),dite_eq_right none]
    rfl
  have at425 : packedPoint P rfl table 425=(P.nodeColumn .T ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=425 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (425:ℕ)≠0),dite_eq_right none]
    rfl
  have at426 : packedPoint P rfl table 426=(P.nodeColumn .T ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=426 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (426:ℕ)≠0),dite_eq_right none]
    rfl
  have at427 : packedPoint P rfl table 427=(P.nodeColumn .T ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=427 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (427:ℕ)≠0),dite_eq_right none]
    rfl
  have at428 : packedPoint P rfl table 428=(P.nodeColumn .T ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=428 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (428:ℕ)≠0),dite_eq_right none]
    rfl
  have at429 : packedPoint P rfl table 429=(P.nodeColumn .T ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=429 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (429:ℕ)≠0),dite_eq_right none]
    rfl
  have at430 : packedPoint P rfl table 430=(P.nodeColumn .T ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=430 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (430:ℕ)≠0),dite_eq_right none]
    rfl
  have at431 : packedPoint P rfl table 431=(P.nodeColumn .T ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=431 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (431:ℕ)≠0),dite_eq_right none]
    rfl
  have at432 : packedPoint P rfl table 432=(P.nodeColumn .T ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=432 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (432:ℕ)≠0),dite_eq_right none]
    rfl
  have at433 : packedPoint P rfl table 433=(P.nodeColumn .T ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=433 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (433:ℕ)≠0),dite_eq_right none]
    rfl
  have at407 : packedPoint P rfl table 407=(P.nodeColumn .T ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=407 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (407:ℕ)≠0),dite_eq_right none]
    rfl
  have at434 : packedPoint P rfl table 434=(P.nodeColumn .T ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=434 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (434:ℕ)≠0),dite_eq_right none]
    rfl
  have at435 : packedPoint P rfl table 435=(P.nodeColumn .T ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=435 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (435:ℕ)≠0),dite_eq_right none]
    rfl
  have at436 : packedPoint P rfl table 436=(P.nodeColumn .T ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=436 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (436:ℕ)≠0),dite_eq_right none]
    rfl
  have at437 : packedPoint P rfl table 437=(P.nodeColumn .T ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=437 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (437:ℕ)≠0),dite_eq_right none]
    rfl
  have at438 : packedPoint P rfl table 438=(P.nodeColumn .T ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=438 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (438:ℕ)≠0),dite_eq_right none]
    rfl
  have at439 : packedPoint P rfl table 439=(P.nodeColumn .T ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=439 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (439:ℕ)≠0),dite_eq_right none]
    rfl
  have at440 : packedPoint P rfl table 440=(P.nodeColumn .T ⟨36,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=440 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (440:ℕ)≠0),dite_eq_right none]
    rfl
  have at441 : packedPoint P rfl table 441=(P.nodeColumn .T ⟨37,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=441 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (441:ℕ)≠0),dite_eq_right none]
    rfl
  have at442 : packedPoint P rfl table 442=(P.nodeColumn .T ⟨38,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=442 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (442:ℕ)≠0),dite_eq_right none]
    rfl
  have at443 : packedPoint P rfl table 443=(P.nodeColumn .T ⟨39,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=443 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (443:ℕ)≠0),dite_eq_right none]
    rfl
  have at408 : packedPoint P rfl table 408=(P.nodeColumn .T ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=408 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (408:ℕ)≠0),dite_eq_right none]
    rfl
  have at444 : packedPoint P rfl table 444=(P.nodeColumn .T ⟨40,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=444 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (444:ℕ)≠0),dite_eq_right none]
    rfl
  have at445 : packedPoint P rfl table 445=(P.nodeColumn .T ⟨41,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=445 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (445:ℕ)≠0),dite_eq_right none]
    rfl
  have at446 : packedPoint P rfl table 446=(P.nodeColumn .T ⟨42,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=446 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (446:ℕ)≠0),dite_eq_right none]
    rfl
  have at447 : packedPoint P rfl table 447=(P.nodeColumn .T ⟨43,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=447 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (447:ℕ)≠0),dite_eq_right none]
    rfl
  have at448 : packedPoint P rfl table 448=(P.nodeColumn .T ⟨44,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=448 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (448:ℕ)≠0),dite_eq_right none]
    rfl
  have at449 : packedPoint P rfl table 449=(P.nodeColumn .T ⟨45,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=449 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (449:ℕ)≠0),dite_eq_right none]
    rfl
  have at450 : packedPoint P rfl table 450=(P.nodeColumn .T ⟨46,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=450 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (450:ℕ)≠0),dite_eq_right none]
    rfl
  have at451 : packedPoint P rfl table 451=(P.nodeColumn .T ⟨47,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=451 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (451:ℕ)≠0),dite_eq_right none]
    rfl
  have at452 : packedPoint P rfl table 452=(P.nodeColumn .T ⟨48,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=452 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (452:ℕ)≠0),dite_eq_right none]
    rfl
  have at453 : packedPoint P rfl table 453=(P.nodeColumn .T ⟨49,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=453 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (453:ℕ)≠0),dite_eq_right none]
    rfl
  have at409 : packedPoint P rfl table 409=(P.nodeColumn .T ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=409 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (409:ℕ)≠0),dite_eq_right none]
    rfl
  have at454 : packedPoint P rfl table 454=(P.nodeColumn .T ⟨50,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=454 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (454:ℕ)≠0),dite_eq_right none]
    rfl
  have at455 : packedPoint P rfl table 455=(P.nodeColumn .T ⟨51,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=455 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (455:ℕ)≠0),dite_eq_right none]
    rfl
  have at456 : packedPoint P rfl table 456=(P.nodeColumn .T ⟨52,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=456 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (456:ℕ)≠0),dite_eq_right none]
    rfl
  have at457 : packedPoint P rfl table 457=(P.nodeColumn .T ⟨53,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=457 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (457:ℕ)≠0),dite_eq_right none]
    rfl
  have at458 : packedPoint P rfl table 458=(P.nodeColumn .T ⟨54,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=458 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (458:ℕ)≠0),dite_eq_right none]
    rfl
  have at459 : packedPoint P rfl table 459=(P.nodeColumn .T ⟨55,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=459 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (459:ℕ)≠0),dite_eq_right none]
    rfl
  have at460 : packedPoint P rfl table 460=(P.nodeColumn .T ⟨56,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=460 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (460:ℕ)≠0),dite_eq_right none]
    rfl
  have at461 : packedPoint P rfl table 461=(P.nodeColumn .T ⟨57,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=461 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (461:ℕ)≠0),dite_eq_right none]
    rfl
  have at462 : packedPoint P rfl table 462=(P.nodeColumn .T ⟨58,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=462 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (462:ℕ)≠0),dite_eq_right none]
    rfl
  have at463 : packedPoint P rfl table 463=(P.nodeColumn .T ⟨59,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=463 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (463:ℕ)≠0),dite_eq_right none]
    rfl
  have at410 : packedPoint P rfl table 410=(P.nodeColumn .T ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=410 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (410:ℕ)≠0),dite_eq_right none]
    rfl
  have at464 : packedPoint P rfl table 464=(P.nodeColumn .T ⟨60,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=464 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (464:ℕ)≠0),dite_eq_right none]
    rfl
  have at465 : packedPoint P rfl table 465=(P.nodeColumn .T ⟨61,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=465 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (465:ℕ)≠0),dite_eq_right none]
    rfl
  have at469 : packedPoint P rfl table 469=(P.nodeColumn .T ⟨65,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=469 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (469:ℕ)≠0),dite_eq_right none]
    rfl
  have at472 : packedPoint P rfl table 472=(P.nodeColumn .T ⟨68,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=472 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (472:ℕ)≠0),dite_eq_right none]
    rfl
  have at411 : packedPoint P rfl table 411=(P.nodeColumn .T ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=411 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (411:ℕ)≠0),dite_eq_right none]
    rfl
  have at475 : packedPoint P rfl table 475=(P.nodeColumn .T ⟨71,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=475 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (475:ℕ)≠0),dite_eq_right none]
    rfl
  have at412 : packedPoint P rfl table 412=(P.nodeColumn .T ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=412 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (412:ℕ)≠0),dite_eq_right none]
    rfl
  have at413 : packedPoint P rfl table 413=(P.nodeColumn .T ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=413 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (413:ℕ)≠0),dite_eq_right none]
    rfl
  have at827 : packedPoint P rfl table 827=(P.nodePole (nodePaletteIndex 46) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=827 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (827:ℕ)≠0),dite_eq_right none]
    rfl
  have at836 : packedPoint P rfl table 836=(P.nodePole (nodePaletteIndex 55) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=836 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (836:ℕ)≠0),dite_eq_right none]
    rfl
  have at837 : packedPoint P rfl table 837=(P.nodePole (nodePaletteIndex 56) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=837 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (837:ℕ)≠0),dite_eq_right none]
    rfl
  have at838 : packedPoint P rfl table 838=(P.nodePole (nodePaletteIndex 57) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=838 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (838:ℕ)≠0),dite_eq_right none]
    rfl
  have at839 : packedPoint P rfl table 839=(P.nodePole (nodePaletteIndex 58) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=839 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (839:ℕ)≠0),dite_eq_right none]
    rfl
  have at840 : packedPoint P rfl table 840=(P.nodePole (nodePaletteIndex 59) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=840 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (840:ℕ)≠0),dite_eq_right none]
    rfl
  have at841 : packedPoint P rfl table 841=(P.nodePole (nodePaletteIndex 60) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=841 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (841:ℕ)≠0),dite_eq_right none]
    rfl
  have at842 : packedPoint P rfl table 842=(P.nodePole (nodePaletteIndex 61) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=842 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (842:ℕ)≠0),dite_eq_right none]
    rfl
  have at843 : packedPoint P rfl table 843=(P.nodePole (nodePaletteIndex 62) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=843 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (843:ℕ)≠0),dite_eq_right none]
    rfl
  have at844 : packedPoint P rfl table 844=(P.nodePole (nodePaletteIndex 63) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=844 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (844:ℕ)≠0),dite_eq_right none]
    rfl
  have at845 : packedPoint P rfl table 845=(P.nodePole (nodePaletteIndex 64) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=845 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (845:ℕ)≠0),dite_eq_right none]
    rfl
  have at828 : packedPoint P rfl table 828=(P.nodePole (nodePaletteIndex 47) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=828 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (828:ℕ)≠0),dite_eq_right none]
    rfl
  have at846 : packedPoint P rfl table 846=(P.nodePole (nodePaletteIndex 65) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=846 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (846:ℕ)≠0),dite_eq_right none]
    rfl
  have at829 : packedPoint P rfl table 829=(P.nodePole (nodePaletteIndex 48) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=829 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (829:ℕ)≠0),dite_eq_right none]
    rfl
  have at830 : packedPoint P rfl table 830=(P.nodePole (nodePaletteIndex 49) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=830 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (830:ℕ)≠0),dite_eq_right none]
    rfl
  have at831 : packedPoint P rfl table 831=(P.nodePole (nodePaletteIndex 50) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=831 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (831:ℕ)≠0),dite_eq_right none]
    rfl
  have at832 : packedPoint P rfl table 832=(P.nodePole (nodePaletteIndex 51) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=832 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (832:ℕ)≠0),dite_eq_right none]
    rfl
  have at833 : packedPoint P rfl table 833=(P.nodePole (nodePaletteIndex 52) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=833 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (833:ℕ)≠0),dite_eq_right none]
    rfl
  have at834 : packedPoint P rfl table 834=(P.nodePole (nodePaletteIndex 53) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=834 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (834:ℕ)≠0),dite_eq_right none]
    rfl
  have at835 : packedPoint P rfl table 835=(P.nodePole (nodePaletteIndex 54) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=835 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (835:ℕ)≠0),dite_eq_right none]
    rfl
  have at378 : packedPoint P rfl table 378=(P.nodePole (nodePaletteIndex 0) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=378 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (378:ℕ)≠0),dite_eq_right none]
    rfl
  have at379 : packedPoint P rfl table 379=(P.nodePole (nodePaletteIndex 1) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=379 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (379:ℕ)≠0),dite_eq_right none]
    rfl
  have at388 : packedPoint P rfl table 388=(P.nodePole (nodePaletteIndex 10) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=388 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (388:ℕ)≠0),dite_eq_right none]
    rfl
  have at389 : packedPoint P rfl table 389=(P.nodePole (nodePaletteIndex 11) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=389 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (389:ℕ)≠0),dite_eq_right none]
    rfl
  have at390 : packedPoint P rfl table 390=(P.nodePole (nodePaletteIndex 12) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=390 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (390:ℕ)≠0),dite_eq_right none]
    rfl
  have at391 : packedPoint P rfl table 391=(P.nodePole (nodePaletteIndex 13) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=391 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (391:ℕ)≠0),dite_eq_right none]
    rfl
  have at392 : packedPoint P rfl table 392=(P.nodePole (nodePaletteIndex 14) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=392 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (392:ℕ)≠0),dite_eq_right none]
    rfl
  have at393 : packedPoint P rfl table 393=(P.nodePole (nodePaletteIndex 15) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=393 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (393:ℕ)≠0),dite_eq_right none]
    rfl
  have at394 : packedPoint P rfl table 394=(P.nodePole (nodePaletteIndex 16) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=394 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (394:ℕ)≠0),dite_eq_right none]
    rfl
  have at395 : packedPoint P rfl table 395=(P.nodePole (nodePaletteIndex 17) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=395 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (395:ℕ)≠0),dite_eq_right none]
    rfl
  have at396 : packedPoint P rfl table 396=(P.nodePole (nodePaletteIndex 18) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=396 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (396:ℕ)≠0),dite_eq_right none]
    rfl
  have at397 : packedPoint P rfl table 397=(P.nodePole (nodePaletteIndex 19) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=397 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (397:ℕ)≠0),dite_eq_right none]
    rfl
  have at380 : packedPoint P rfl table 380=(P.nodePole (nodePaletteIndex 2) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=380 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (380:ℕ)≠0),dite_eq_right none]
    rfl
  have at398 : packedPoint P rfl table 398=(P.nodePole (nodePaletteIndex 20) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=398 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (398:ℕ)≠0),dite_eq_right none]
    rfl
  have at399 : packedPoint P rfl table 399=(P.nodePole (nodePaletteIndex 21) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=399 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (399:ℕ)≠0),dite_eq_right none]
    rfl
  have at381 : packedPoint P rfl table 381=(P.nodePole (nodePaletteIndex 3) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=381 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (381:ℕ)≠0),dite_eq_right none]
    rfl
  have at382 : packedPoint P rfl table 382=(P.nodePole (nodePaletteIndex 4) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=382 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (382:ℕ)≠0),dite_eq_right none]
    rfl
  have at383 : packedPoint P rfl table 383=(P.nodePole (nodePaletteIndex 5) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=383 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (383:ℕ)≠0),dite_eq_right none]
    rfl
  have at384 : packedPoint P rfl table 384=(P.nodePole (nodePaletteIndex 6) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=384 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (384:ℕ)≠0),dite_eq_right none]
    rfl
  have at385 : packedPoint P rfl table 385=(P.nodePole (nodePaletteIndex 7) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=385 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (385:ℕ)≠0),dite_eq_right none]
    rfl
  have at386 : packedPoint P rfl table 386=(P.nodePole (nodePaletteIndex 8) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=386 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (386:ℕ)≠0),dite_eq_right none]
    rfl
  have at387 : packedPoint P rfl table 387=(P.nodePole (nodePaletteIndex 9) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=387 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (387:ℕ)≠0),dite_eq_right none]
    rfl
  have at602 : packedPoint P rfl table 602=(P.nodePole (nodePaletteIndex 22) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=602 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (602:ℕ)≠0),dite_eq_right none]
    rfl
  have at603 : packedPoint P rfl table 603=(P.nodePole (nodePaletteIndex 23) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=603 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (603:ℕ)≠0),dite_eq_right none]
    rfl
  have at612 : packedPoint P rfl table 612=(P.nodePole (nodePaletteIndex 32) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=612 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (612:ℕ)≠0),dite_eq_right none]
    rfl
  have at613 : packedPoint P rfl table 613=(P.nodePole (nodePaletteIndex 33) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=613 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (613:ℕ)≠0),dite_eq_right none]
    rfl
  have at614 : packedPoint P rfl table 614=(P.nodePole (nodePaletteIndex 34) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=614 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (614:ℕ)≠0),dite_eq_right none]
    rfl
  have at615 : packedPoint P rfl table 615=(P.nodePole (nodePaletteIndex 35) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=615 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (615:ℕ)≠0),dite_eq_right none]
    rfl
  have at616 : packedPoint P rfl table 616=(P.nodePole (nodePaletteIndex 36) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=616 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (616:ℕ)≠0),dite_eq_right none]
    rfl
  have at617 : packedPoint P rfl table 617=(P.nodePole (nodePaletteIndex 37) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=617 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (617:ℕ)≠0),dite_eq_right none]
    rfl
  have at618 : packedPoint P rfl table 618=(P.nodePole (nodePaletteIndex 38) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=618 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (618:ℕ)≠0),dite_eq_right none]
    rfl
  have at619 : packedPoint P rfl table 619=(P.nodePole (nodePaletteIndex 39) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=619 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (619:ℕ)≠0),dite_eq_right none]
    rfl
  have at620 : packedPoint P rfl table 620=(P.nodePole (nodePaletteIndex 40) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=620 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (620:ℕ)≠0),dite_eq_right none]
    rfl
  have at621 : packedPoint P rfl table 621=(P.nodePole (nodePaletteIndex 41) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=621 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (621:ℕ)≠0),dite_eq_right none]
    rfl
  have at604 : packedPoint P rfl table 604=(P.nodePole (nodePaletteIndex 24) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=604 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (604:ℕ)≠0),dite_eq_right none]
    rfl
  have at622 : packedPoint P rfl table 622=(P.nodePole (nodePaletteIndex 42) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=622 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (622:ℕ)≠0),dite_eq_right none]
    rfl
  have at623 : packedPoint P rfl table 623=(P.nodePole (nodePaletteIndex 43) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=623 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (623:ℕ)≠0),dite_eq_right none]
    rfl
  have at624 : packedPoint P rfl table 624=(P.nodePole (nodePaletteIndex 44) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=624 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (624:ℕ)≠0),dite_eq_right none]
    rfl
  have at605 : packedPoint P rfl table 605=(P.nodePole (nodePaletteIndex 25) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=605 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (605:ℕ)≠0),dite_eq_right none]
    rfl
  have at606 : packedPoint P rfl table 606=(P.nodePole (nodePaletteIndex 26) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=606 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (606:ℕ)≠0),dite_eq_right none]
    rfl
  have at607 : packedPoint P rfl table 607=(P.nodePole (nodePaletteIndex 27) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=607 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (607:ℕ)≠0),dite_eq_right none]
    rfl
  have at608 : packedPoint P rfl table 608=(P.nodePole (nodePaletteIndex 28) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=608 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (608:ℕ)≠0),dite_eq_right none]
    rfl
  have at609 : packedPoint P rfl table 609=(P.nodePole (nodePaletteIndex 29) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=609 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (609:ℕ)≠0),dite_eq_right none]
    rfl
  have at610 : packedPoint P rfl table 610=(P.nodePole (nodePaletteIndex 30) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=610 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (610:ℕ)≠0),dite_eq_right none]
    rfl
  have at611 : packedPoint P rfl table 611=(P.nodePole (nodePaletteIndex 31) : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=611 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (611:ℕ)≠0),dite_eq_right none]
    rfl
  have at2 : packedPoint P rfl table 2=P.scalar 2 := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=2 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (2:ℕ)≠0),dite_eq_right none]
    rfl
  have at13 : packedPoint P rfl table 13=(P.extColumn ⟨0,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=13 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (13:ℕ)≠0),dite_eq_right none]
    rfl
  have at14 : packedPoint P rfl table 14=(P.extColumn ⟨1,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=14 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (14:ℕ)≠0),dite_eq_right none]
    rfl
  have at23 : packedPoint P rfl table 23=(P.extColumn ⟨10,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=23 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (23:ℕ)≠0),dite_eq_right none]
    rfl
  have at24 : packedPoint P rfl table 24=(P.extColumn ⟨11,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=24 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (24:ℕ)≠0),dite_eq_right none]
    rfl
  have at25 : packedPoint P rfl table 25=(P.extColumn ⟨12,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=25 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (25:ℕ)≠0),dite_eq_right none]
    rfl
  have at26 : packedPoint P rfl table 26=(P.extColumn ⟨13,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=26 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (26:ℕ)≠0),dite_eq_right none]
    rfl
  have at27 : packedPoint P rfl table 27=(P.extColumn ⟨14,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=27 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (27:ℕ)≠0),dite_eq_right none]
    rfl
  have at28 : packedPoint P rfl table 28=(P.extColumn ⟨15,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=28 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (28:ℕ)≠0),dite_eq_right none]
    rfl
  have at29 : packedPoint P rfl table 29=(P.extColumn ⟨16,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=29 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (29:ℕ)≠0),dite_eq_right none]
    rfl
  have at30 : packedPoint P rfl table 30=(P.extColumn ⟨17,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=30 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (30:ℕ)≠0),dite_eq_right none]
    rfl
  have at31 : packedPoint P rfl table 31=(P.extColumn ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=31 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (31:ℕ)≠0),dite_eq_right none]
    rfl
  have at32 : packedPoint P rfl table 32=(P.extColumn ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=32 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (32:ℕ)≠0),dite_eq_right none]
    rfl
  have at15 : packedPoint P rfl table 15=(P.extColumn ⟨2,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=15 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (15:ℕ)≠0),dite_eq_right none]
    rfl
  have at33 : packedPoint P rfl table 33=(P.extColumn ⟨20,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=33 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (33:ℕ)≠0),dite_eq_right none]
    rfl
  have at34 : packedPoint P rfl table 34=(P.extColumn ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=34 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (34:ℕ)≠0),dite_eq_right none]
    rfl
  have at35 : packedPoint P rfl table 35=(P.extColumn ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=35 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (35:ℕ)≠0),dite_eq_right none]
    rfl
  have at36 : packedPoint P rfl table 36=(P.extColumn ⟨23,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=36 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (36:ℕ)≠0),dite_eq_right none]
    rfl
  have at37 : packedPoint P rfl table 37=(P.extColumn ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=37 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (37:ℕ)≠0),dite_eq_right none]
    rfl
  have at38 : packedPoint P rfl table 38=(P.extColumn ⟨25,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=38 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (38:ℕ)≠0),dite_eq_right none]
    rfl
  have at39 : packedPoint P rfl table 39=(P.extColumn ⟨26,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=39 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (39:ℕ)≠0),dite_eq_right none]
    rfl
  have at40 : packedPoint P rfl table 40=(P.extColumn ⟨27,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=40 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (40:ℕ)≠0),dite_eq_right none]
    rfl
  have at41 : packedPoint P rfl table 41=(P.extColumn ⟨28,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=41 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (41:ℕ)≠0),dite_eq_right none]
    rfl
  have at42 : packedPoint P rfl table 42=(P.extColumn ⟨29,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=42 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (42:ℕ)≠0),dite_eq_right none]
    rfl
  have at16 : packedPoint P rfl table 16=(P.extColumn ⟨3,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=16 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (16:ℕ)≠0),dite_eq_right none]
    rfl
  have at43 : packedPoint P rfl table 43=(P.extColumn ⟨30,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=43 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (43:ℕ)≠0),dite_eq_right none]
    rfl
  have at44 : packedPoint P rfl table 44=(P.extColumn ⟨31,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=44 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (44:ℕ)≠0),dite_eq_right none]
    rfl
  have at45 : packedPoint P rfl table 45=(P.extColumn ⟨32,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=45 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (45:ℕ)≠0),dite_eq_right none]
    rfl
  have at46 : packedPoint P rfl table 46=(P.extColumn ⟨33,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=46 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (46:ℕ)≠0),dite_eq_right none]
    rfl
  have at47 : packedPoint P rfl table 47=(P.extColumn ⟨34,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=47 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (47:ℕ)≠0),dite_eq_right none]
    rfl
  have at48 : packedPoint P rfl table 48=(P.extColumn ⟨35,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=48 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (48:ℕ)≠0),dite_eq_right none]
    rfl
  have at49 : packedPoint P rfl table 49=(P.extColumn ⟨36,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=49 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (49:ℕ)≠0),dite_eq_right none]
    rfl
  have at50 : packedPoint P rfl table 50=(P.extColumn ⟨37,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=50 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (50:ℕ)≠0),dite_eq_right none]
    rfl
  have at51 : packedPoint P rfl table 51=(P.extColumn ⟨38,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=51 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (51:ℕ)≠0),dite_eq_right none]
    rfl
  have at52 : packedPoint P rfl table 52=(P.extColumn ⟨39,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=52 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (52:ℕ)≠0),dite_eq_right none]
    rfl
  have at17 : packedPoint P rfl table 17=(P.extColumn ⟨4,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=17 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (17:ℕ)≠0),dite_eq_right none]
    rfl
  have at53 : packedPoint P rfl table 53=(P.extColumn ⟨40,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=53 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (53:ℕ)≠0),dite_eq_right none]
    rfl
  have at54 : packedPoint P rfl table 54=(P.extColumn ⟨41,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=54 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (54:ℕ)≠0),dite_eq_right none]
    rfl
  have at55 : packedPoint P rfl table 55=(P.extColumn ⟨42,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=55 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (55:ℕ)≠0),dite_eq_right none]
    rfl
  have at56 : packedPoint P rfl table 56=(P.extColumn ⟨43,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=56 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (56:ℕ)≠0),dite_eq_right none]
    rfl
  have at57 : packedPoint P rfl table 57=(P.extColumn ⟨44,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=57 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (57:ℕ)≠0),dite_eq_right none]
    rfl
  have at58 : packedPoint P rfl table 58=(P.extColumn ⟨45,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=58 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (58:ℕ)≠0),dite_eq_right none]
    rfl
  have at59 : packedPoint P rfl table 59=(P.extColumn ⟨46,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=59 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (59:ℕ)≠0),dite_eq_right none]
    rfl
  have at60 : packedPoint P rfl table 60=(P.extColumn ⟨47,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=60 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (60:ℕ)≠0),dite_eq_right none]
    rfl
  have at61 : packedPoint P rfl table 61=(P.extColumn ⟨48,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=61 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (61:ℕ)≠0),dite_eq_right none]
    rfl
  have at62 : packedPoint P rfl table 62=(P.extColumn ⟨49,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=62 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (62:ℕ)≠0),dite_eq_right none]
    rfl
  have at18 : packedPoint P rfl table 18=(P.extColumn ⟨5,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=18 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (18:ℕ)≠0),dite_eq_right none]
    rfl
  have at63 : packedPoint P rfl table 63=(P.extColumn ⟨50,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=63 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (63:ℕ)≠0),dite_eq_right none]
    rfl
  have at64 : packedPoint P rfl table 64=(P.extColumn ⟨51,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=64 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (64:ℕ)≠0),dite_eq_right none]
    rfl
  have at65 : packedPoint P rfl table 65=(P.extColumn ⟨52,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=65 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (65:ℕ)≠0),dite_eq_right none]
    rfl
  have at66 : packedPoint P rfl table 66=(P.extColumn ⟨53,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=66 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (66:ℕ)≠0),dite_eq_right none]
    rfl
  have at67 : packedPoint P rfl table 67=(P.extColumn ⟨54,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=67 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (67:ℕ)≠0),dite_eq_right none]
    rfl
  have at68 : packedPoint P rfl table 68=(P.extColumn ⟨55,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=68 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (68:ℕ)≠0),dite_eq_right none]
    rfl
  have at69 : packedPoint P rfl table 69=(P.extColumn ⟨56,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=69 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (69:ℕ)≠0),dite_eq_right none]
    rfl
  have at70 : packedPoint P rfl table 70=(P.extColumn ⟨57,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=70 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (70:ℕ)≠0),dite_eq_right none]
    rfl
  have at71 : packedPoint P rfl table 71=(P.extColumn ⟨58,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=71 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (71:ℕ)≠0),dite_eq_right none]
    rfl
  have at72 : packedPoint P rfl table 72=(P.extColumn ⟨59,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=72 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (72:ℕ)≠0),dite_eq_right none]
    rfl
  have at19 : packedPoint P rfl table 19=(P.extColumn ⟨6,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=19 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (19:ℕ)≠0),dite_eq_right none]
    rfl
  have at73 : packedPoint P rfl table 73=(P.extColumn ⟨60,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=73 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (73:ℕ)≠0),dite_eq_right none]
    rfl
  have at74 : packedPoint P rfl table 74=(P.extColumn ⟨61,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=74 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (74:ℕ)≠0),dite_eq_right none]
    rfl
  have at75 : packedPoint P rfl table 75=(P.extColumn ⟨62,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=75 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (75:ℕ)≠0),dite_eq_right none]
    rfl
  have at76 : packedPoint P rfl table 76=(P.extColumn ⟨63,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=76 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (76:ℕ)≠0),dite_eq_right none]
    rfl
  have at77 : packedPoint P rfl table 77=(P.extColumn ⟨64,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=77 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (77:ℕ)≠0),dite_eq_right none]
    rfl
  have at78 : packedPoint P rfl table 78=(P.extColumn ⟨65,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=78 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (78:ℕ)≠0),dite_eq_right none]
    rfl
  have at79 : packedPoint P rfl table 79=(P.extColumn ⟨66,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=79 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (79:ℕ)≠0),dite_eq_right none]
    rfl
  have at80 : packedPoint P rfl table 80=(P.extColumn ⟨67,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=80 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (80:ℕ)≠0),dite_eq_right none]
    rfl
  have at81 : packedPoint P rfl table 81=(P.extColumn ⟨68,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=81 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (81:ℕ)≠0),dite_eq_right none]
    rfl
  have at82 : packedPoint P rfl table 82=(P.extColumn ⟨69,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=82 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (82:ℕ)≠0),dite_eq_right none]
    rfl
  have at20 : packedPoint P rfl table 20=(P.extColumn ⟨7,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=20 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (20:ℕ)≠0),dite_eq_right none]
    rfl
  have at83 : packedPoint P rfl table 83=(P.extColumn ⟨70,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=83 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (83:ℕ)≠0),dite_eq_right none]
    rfl
  have at84 : packedPoint P rfl table 84=(P.extColumn ⟨71,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=84 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (84:ℕ)≠0),dite_eq_right none]
    rfl
  have at85 : packedPoint P rfl table 85=(P.extColumn ⟨72,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=85 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (85:ℕ)≠0),dite_eq_right none]
    rfl
  have at88 : packedPoint P rfl table 88=(P.extColumn ⟨75,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=88 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (88:ℕ)≠0),dite_eq_right none]
    rfl
  have at21 : packedPoint P rfl table 21=(P.extColumn ⟨8,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=21 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (21:ℕ)≠0),dite_eq_right none]
    rfl
  have at22 : packedPoint P rfl table 22=(P.extColumn ⟨9,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=22 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (22:ℕ)≠0),dite_eq_right none]
    rfl
  have at847 : packedPoint P rfl table 847=((P.originalBig 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=847 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (847:ℕ)≠0),dite_eq_right none]
    rfl
  have at400 : packedPoint P rfl table 400=((P.originalBig 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=400 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (400:ℕ)≠0),dite_eq_right none]
    rfl
  have at625 : packedPoint P rfl table 625=((P.originalBig 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=625 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (625:ℕ)≠0),dite_eq_right none]
    rfl
  have at730 : packedPoint P rfl table 730=((P.originalBucket .largeOrder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=730 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (730:ℕ)≠0),dite_eq_right none]
    rfl
  have at724 : packedPoint P rfl table 724=((P.originalBucket .highPole 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=724 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (724:ℕ)≠0),dite_eq_right none]
    rfl
  have at718 : packedPoint P rfl table 718=((P.originalBucket .remainder 2 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=718 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (718:ℕ)≠0),dite_eq_right none]
    rfl
  have at748 : packedPoint P rfl table 748=((P.originalBucket .largeOrder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=748 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (748:ℕ)≠0),dite_eq_right none]
    rfl
  have at742 : packedPoint P rfl table 742=((P.originalBucket .highPole 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=742 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (742:ℕ)≠0),dite_eq_right none]
    rfl
  have at736 : packedPoint P rfl table 736=((P.originalBucket .remainder 2 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=736 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (736:ℕ)≠0),dite_eq_right none]
    rfl
  have at766 : packedPoint P rfl table 766=((P.originalBucket .largeOrder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=766 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (766:ℕ)≠0),dite_eq_right none]
    rfl
  have at760 : packedPoint P rfl table 760=((P.originalBucket .highPole 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=760 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (760:ℕ)≠0),dite_eq_right none]
    rfl
  have at754 : packedPoint P rfl table 754=((P.originalBucket .remainder 2 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=754 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (754:ℕ)≠0),dite_eq_right none]
    rfl
  have at784 : packedPoint P rfl table 784=((P.originalBucket .largeOrder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=784 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (784:ℕ)≠0),dite_eq_right none]
    rfl
  have at778 : packedPoint P rfl table 778=((P.originalBucket .highPole 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=778 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (778:ℕ)≠0),dite_eq_right none]
    rfl
  have at772 : packedPoint P rfl table 772=((P.originalBucket .remainder 2 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=772 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (772:ℕ)≠0),dite_eq_right none]
    rfl
  have at802 : packedPoint P rfl table 802=((P.originalBucket .largeOrder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=802 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (802:ℕ)≠0),dite_eq_right none]
    rfl
  have at796 : packedPoint P rfl table 796=((P.originalBucket .highPole 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=796 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (796:ℕ)≠0),dite_eq_right none]
    rfl
  have at790 : packedPoint P rfl table 790=((P.originalBucket .remainder 2 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=790 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (790:ℕ)≠0),dite_eq_right none]
    rfl
  have at820 : packedPoint P rfl table 820=((P.originalBucket .largeOrder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=820 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (820:ℕ)≠0),dite_eq_right none]
    rfl
  have at814 : packedPoint P rfl table 814=((P.originalBucket .highPole 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=814 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (814:ℕ)≠0),dite_eq_right none]
    rfl
  have at808 : packedPoint P rfl table 808=((P.originalBucket .remainder 2 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=808 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (808:ℕ)≠0),dite_eq_right none]
    rfl
  have at712 : packedPoint P rfl table 712=((P.originalBucket .largeOrder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=712 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (712:ℕ)≠0),dite_eq_right none]
    rfl
  have at706 : packedPoint P rfl table 706=((P.originalBucket .highPole 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=706 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (706:ℕ)≠0),dite_eq_right none]
    rfl
  have at700 : packedPoint P rfl table 700=((P.originalBucket .remainder 2 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=700 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (700:ℕ)≠0),dite_eq_right none]
    rfl
  have at282 : packedPoint P rfl table 282=((P.originalBucket .largeOrder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=282 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (282:ℕ)≠0),dite_eq_right none]
    rfl
  have at276 : packedPoint P rfl table 276=((P.originalBucket .highPole 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=276 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (276:ℕ)≠0),dite_eq_right none]
    rfl
  have at270 : packedPoint P rfl table 270=((P.originalBucket .remainder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=270 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (270:ℕ)≠0),dite_eq_right none]
    rfl
  have at300 : packedPoint P rfl table 300=((P.originalBucket .largeOrder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=300 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (300:ℕ)≠0),dite_eq_right none]
    rfl
  have at294 : packedPoint P rfl table 294=((P.originalBucket .highPole 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=294 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (294:ℕ)≠0),dite_eq_right none]
    rfl
  have at288 : packedPoint P rfl table 288=((P.originalBucket .remainder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=288 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (288:ℕ)≠0),dite_eq_right none]
    rfl
  have at264 : packedPoint P rfl table 264=((P.originalBucket .largeOrder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=264 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (264:ℕ)≠0),dite_eq_right none]
    rfl
  have at258 : packedPoint P rfl table 258=((P.originalBucket .highPole 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=258 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (258:ℕ)≠0),dite_eq_right none]
    rfl
  have at252 : packedPoint P rfl table 252=((P.originalBucket .remainder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=252 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (252:ℕ)≠0),dite_eq_right none]
    rfl
  have at318 : packedPoint P rfl table 318=((P.originalBucket .largeOrder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=318 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (318:ℕ)≠0),dite_eq_right none]
    rfl
  have at312 : packedPoint P rfl table 312=((P.originalBucket .highPole 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=312 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (312:ℕ)≠0),dite_eq_right none]
    rfl
  have at306 : packedPoint P rfl table 306=((P.originalBucket .remainder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=306 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (306:ℕ)≠0),dite_eq_right none]
    rfl
  have at336 : packedPoint P rfl table 336=((P.originalBucket .largeOrder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=336 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (336:ℕ)≠0),dite_eq_right none]
    rfl
  have at330 : packedPoint P rfl table 330=((P.originalBucket .highPole 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=330 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (330:ℕ)≠0),dite_eq_right none]
    rfl
  have at324 : packedPoint P rfl table 324=((P.originalBucket .remainder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=324 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (324:ℕ)≠0),dite_eq_right none]
    rfl
  have at354 : packedPoint P rfl table 354=((P.originalBucket .largeOrder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=354 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (354:ℕ)≠0),dite_eq_right none]
    rfl
  have at348 : packedPoint P rfl table 348=((P.originalBucket .highPole 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=348 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (348:ℕ)≠0),dite_eq_right none]
    rfl
  have at342 : packedPoint P rfl table 342=((P.originalBucket .remainder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=342 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (342:ℕ)≠0),dite_eq_right none]
    rfl
  have at372 : packedPoint P rfl table 372=((P.originalBucket .largeOrder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=372 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (372:ℕ)≠0),dite_eq_right none]
    rfl
  have at366 : packedPoint P rfl table 366=((P.originalBucket .highPole 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=366 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (366:ℕ)≠0),dite_eq_right none]
    rfl
  have at360 : packedPoint P rfl table 360=((P.originalBucket .remainder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=360 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (360:ℕ)≠0),dite_eq_right none]
    rfl
  have at506 : packedPoint P rfl table 506=((P.originalBucket .largeOrder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=506 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (506:ℕ)≠0),dite_eq_right none]
    rfl
  have at500 : packedPoint P rfl table 500=((P.originalBucket .highPole 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=500 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (500:ℕ)≠0),dite_eq_right none]
    rfl
  have at494 : packedPoint P rfl table 494=((P.originalBucket .remainder 1 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=494 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (494:ℕ)≠0),dite_eq_right none]
    rfl
  have at524 : packedPoint P rfl table 524=((P.originalBucket .largeOrder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=524 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (524:ℕ)≠0),dite_eq_right none]
    rfl
  have at518 : packedPoint P rfl table 518=((P.originalBucket .highPole 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=518 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (518:ℕ)≠0),dite_eq_right none]
    rfl
  have at512 : packedPoint P rfl table 512=((P.originalBucket .remainder 1 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=512 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (512:ℕ)≠0),dite_eq_right none]
    rfl
  have at488 : packedPoint P rfl table 488=((P.originalBucket .largeOrder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=488 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (488:ℕ)≠0),dite_eq_right none]
    rfl
  have at482 : packedPoint P rfl table 482=((P.originalBucket .highPole 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=482 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (482:ℕ)≠0),dite_eq_right none]
    rfl
  have at476 : packedPoint P rfl table 476=((P.originalBucket .remainder 1 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=476 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (476:ℕ)≠0),dite_eq_right none]
    rfl
  have at542 : packedPoint P rfl table 542=((P.originalBucket .largeOrder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=542 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (542:ℕ)≠0),dite_eq_right none]
    rfl
  have at536 : packedPoint P rfl table 536=((P.originalBucket .highPole 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=536 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (536:ℕ)≠0),dite_eq_right none]
    rfl
  have at530 : packedPoint P rfl table 530=((P.originalBucket .remainder 1 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=530 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (530:ℕ)≠0),dite_eq_right none]
    rfl
  have at560 : packedPoint P rfl table 560=((P.originalBucket .largeOrder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=560 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (560:ℕ)≠0),dite_eq_right none]
    rfl
  have at554 : packedPoint P rfl table 554=((P.originalBucket .highPole 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=554 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (554:ℕ)≠0),dite_eq_right none]
    rfl
  have at548 : packedPoint P rfl table 548=((P.originalBucket .remainder 1 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=548 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (548:ℕ)≠0),dite_eq_right none]
    rfl
  have at578 : packedPoint P rfl table 578=((P.originalBucket .largeOrder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=578 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (578:ℕ)≠0),dite_eq_right none]
    rfl
  have at572 : packedPoint P rfl table 572=((P.originalBucket .highPole 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=572 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (572:ℕ)≠0),dite_eq_right none]
    rfl
  have at566 : packedPoint P rfl table 566=((P.originalBucket .remainder 1 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=566 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (566:ℕ)≠0),dite_eq_right none]
    rfl
  have at596 : packedPoint P rfl table 596=((P.originalBucket .largeOrder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=596 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (596:ℕ)≠0),dite_eq_right none]
    rfl
  have at590 : packedPoint P rfl table 590=((P.originalBucket .highPole 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=590 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (590:ℕ)≠0),dite_eq_right none]
    rfl
  have at584 : packedPoint P rfl table 584=((P.originalBucket .remainder 1 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=584 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (584:ℕ)≠0),dite_eq_right none]
    rfl
  have at183 : packedPoint P rfl table 183=(P.exteriorBig.count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=183 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (183:ℕ)≠0),dite_eq_right none]
    rfl
  have at107 : packedPoint P rfl table 107=((P.exteriorBucket .largeOrder 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=107 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (107:ℕ)≠0),dite_eq_right none]
    rfl
  have at125 : packedPoint P rfl table 125=((P.exteriorBucket .largeOrder 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=125 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (125:ℕ)≠0),dite_eq_right none]
    rfl
  have at143 : packedPoint P rfl table 143=((P.exteriorBucket .largeOrder 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=143 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (143:ℕ)≠0),dite_eq_right none]
    rfl
  have at101 : packedPoint P rfl table 101=((P.exteriorBucket .highPole 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=101 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (101:ℕ)≠0),dite_eq_right none]
    rfl
  have at119 : packedPoint P rfl table 119=((P.exteriorBucket .highPole 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=119 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (119:ℕ)≠0),dite_eq_right none]
    rfl
  have at137 : packedPoint P rfl table 137=((P.exteriorBucket .highPole 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=137 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (137:ℕ)≠0),dite_eq_right none]
    rfl
  have at95 : packedPoint P rfl table 95=((P.exteriorBucket .remainder 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=95 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (95:ℕ)≠0),dite_eq_right none]
    rfl
  have at113 : packedPoint P rfl table 113=((P.exteriorBucket .remainder 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=113 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (113:ℕ)≠0),dite_eq_right none]
    rfl
  have at131 : packedPoint P rfl table 131=((P.exteriorBucket .remainder 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=131 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (131:ℕ)≠0),dite_eq_right none]
    rfl
  have at148 : packedPoint P rfl table 148=(P.extPole 0 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=148 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (148:ℕ)≠0),dite_eq_right none]
    rfl
  have at149 : packedPoint P rfl table 149=(P.extPole 1 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=149 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (149:ℕ)≠0),dite_eq_right none]
    rfl
  have at158 : packedPoint P rfl table 158=(P.extPole 10 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=158 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (158:ℕ)≠0),dite_eq_right none]
    rfl
  have at159 : packedPoint P rfl table 159=(P.extPole 11 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=159 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (159:ℕ)≠0),dite_eq_right none]
    rfl
  have at160 : packedPoint P rfl table 160=(P.extPole 12 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=160 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (160:ℕ)≠0),dite_eq_right none]
    rfl
  have at161 : packedPoint P rfl table 161=(P.extPole 13 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=161 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (161:ℕ)≠0),dite_eq_right none]
    rfl
  have at162 : packedPoint P rfl table 162=(P.extPole 14 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=162 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (162:ℕ)≠0),dite_eq_right none]
    rfl
  have at163 : packedPoint P rfl table 163=(P.extPole 15 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=163 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (163:ℕ)≠0),dite_eq_right none]
    rfl
  have at164 : packedPoint P rfl table 164=(P.extPole 16 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=164 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (164:ℕ)≠0),dite_eq_right none]
    rfl
  have at165 : packedPoint P rfl table 165=(P.extPole 17 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=165 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (165:ℕ)≠0),dite_eq_right none]
    rfl
  have at166 : packedPoint P rfl table 166=(P.extPole 18 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=166 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (166:ℕ)≠0),dite_eq_right none]
    rfl
  have at167 : packedPoint P rfl table 167=(P.extPole 19 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=167 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (167:ℕ)≠0),dite_eq_right none]
    rfl
  have at150 : packedPoint P rfl table 150=(P.extPole 2 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=150 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (150:ℕ)≠0),dite_eq_right none]
    rfl
  have at168 : packedPoint P rfl table 168=(P.extPole 20 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=168 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (168:ℕ)≠0),dite_eq_right none]
    rfl
  have at169 : packedPoint P rfl table 169=(P.extPole 21 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=169 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (169:ℕ)≠0),dite_eq_right none]
    rfl
  have at170 : packedPoint P rfl table 170=(P.extPole 22 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=170 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (170:ℕ)≠0),dite_eq_right none]
    rfl
  have at171 : packedPoint P rfl table 171=(P.extPole 23 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=171 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (171:ℕ)≠0),dite_eq_right none]
    rfl
  have at172 : packedPoint P rfl table 172=(P.extPole 24 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=172 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (172:ℕ)≠0),dite_eq_right none]
    rfl
  have at173 : packedPoint P rfl table 173=(P.extPole 25 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=173 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (173:ℕ)≠0),dite_eq_right none]
    rfl
  have at174 : packedPoint P rfl table 174=(P.extPole 26 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=174 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (174:ℕ)≠0),dite_eq_right none]
    rfl
  have at175 : packedPoint P rfl table 175=(P.extPole 27 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=175 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (175:ℕ)≠0),dite_eq_right none]
    rfl
  have at176 : packedPoint P rfl table 176=(P.extPole 28 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=176 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (176:ℕ)≠0),dite_eq_right none]
    rfl
  have at177 : packedPoint P rfl table 177=(P.extPole 29 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=177 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (177:ℕ)≠0),dite_eq_right none]
    rfl
  have at151 : packedPoint P rfl table 151=(P.extPole 3 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=151 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (151:ℕ)≠0),dite_eq_right none]
    rfl
  have at178 : packedPoint P rfl table 178=(P.extPole 30 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=178 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (178:ℕ)≠0),dite_eq_right none]
    rfl
  have at179 : packedPoint P rfl table 179=(P.extPole 31 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=179 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (179:ℕ)≠0),dite_eq_right none]
    rfl
  have at152 : packedPoint P rfl table 152=(P.extPole 4 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=152 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (152:ℕ)≠0),dite_eq_right none]
    rfl
  have at153 : packedPoint P rfl table 153=(P.extPole 5 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=153 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (153:ℕ)≠0),dite_eq_right none]
    rfl
  have at154 : packedPoint P rfl table 154=(P.extPole 6 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=154 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (154:ℕ)≠0),dite_eq_right none]
    rfl
  have at155 : packedPoint P rfl table 155=(P.extPole 7 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=155 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (155:ℕ)≠0),dite_eq_right none]
    rfl
  have at156 : packedPoint P rfl table 156=(P.extPole 8 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=156 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (156:ℕ)≠0),dite_eq_right none]
    rfl
  have at157 : packedPoint P rfl table 157=(P.extPole 9 : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=157 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (157:ℕ)≠0),dite_eq_right none]
    rfl
  have at848 : packedPoint P rfl table 848=((P.originalBig 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=848 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (848:ℕ)≠0),dite_eq_right none]
    rfl
  have at401 : packedPoint P rfl table 401=((P.originalBig 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=401 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (401:ℕ)≠0),dite_eq_right none]
    rfl
  have at626 : packedPoint P rfl table 626=((P.originalBig 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=626 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (626:ℕ)≠0),dite_eq_right none]
    rfl
  have at732 : packedPoint P rfl table 732=((P.originalBucket .largeOrder 2 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=732 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (732:ℕ)≠0),dite_eq_right none]
    rfl
  have at726 : packedPoint P rfl table 726=((P.originalBucket .highPole 2 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=726 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (726:ℕ)≠0),dite_eq_right none]
    rfl
  have at720 : packedPoint P rfl table 720=((P.originalBucket .remainder 2 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=720 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (720:ℕ)≠0),dite_eq_right none]
    rfl
  have at750 : packedPoint P rfl table 750=((P.originalBucket .largeOrder 2 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=750 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (750:ℕ)≠0),dite_eq_right none]
    rfl
  have at744 : packedPoint P rfl table 744=((P.originalBucket .highPole 2 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=744 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (744:ℕ)≠0),dite_eq_right none]
    rfl
  have at738 : packedPoint P rfl table 738=((P.originalBucket .remainder 2 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=738 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (738:ℕ)≠0),dite_eq_right none]
    rfl
  have at768 : packedPoint P rfl table 768=((P.originalBucket .largeOrder 2 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=768 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (768:ℕ)≠0),dite_eq_right none]
    rfl
  have at762 : packedPoint P rfl table 762=((P.originalBucket .highPole 2 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=762 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (762:ℕ)≠0),dite_eq_right none]
    rfl
  have at756 : packedPoint P rfl table 756=((P.originalBucket .remainder 2 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=756 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (756:ℕ)≠0),dite_eq_right none]
    rfl
  have at786 : packedPoint P rfl table 786=((P.originalBucket .largeOrder 2 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=786 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (786:ℕ)≠0),dite_eq_right none]
    rfl
  have at780 : packedPoint P rfl table 780=((P.originalBucket .highPole 2 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=780 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (780:ℕ)≠0),dite_eq_right none]
    rfl
  have at774 : packedPoint P rfl table 774=((P.originalBucket .remainder 2 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=774 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (774:ℕ)≠0),dite_eq_right none]
    rfl
  have at804 : packedPoint P rfl table 804=((P.originalBucket .largeOrder 2 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=804 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (804:ℕ)≠0),dite_eq_right none]
    rfl
  have at798 : packedPoint P rfl table 798=((P.originalBucket .highPole 2 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=798 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (798:ℕ)≠0),dite_eq_right none]
    rfl
  have at792 : packedPoint P rfl table 792=((P.originalBucket .remainder 2 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=792 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (792:ℕ)≠0),dite_eq_right none]
    rfl
  have at822 : packedPoint P rfl table 822=((P.originalBucket .largeOrder 2 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=822 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (822:ℕ)≠0),dite_eq_right none]
    rfl
  have at816 : packedPoint P rfl table 816=((P.originalBucket .highPole 2 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=816 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (816:ℕ)≠0),dite_eq_right none]
    rfl
  have at810 : packedPoint P rfl table 810=((P.originalBucket .remainder 2 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=810 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (810:ℕ)≠0),dite_eq_right none]
    rfl
  have at714 : packedPoint P rfl table 714=((P.originalBucket .largeOrder 2 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=714 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (714:ℕ)≠0),dite_eq_right none]
    rfl
  have at708 : packedPoint P rfl table 708=((P.originalBucket .highPole 2 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=708 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (708:ℕ)≠0),dite_eq_right none]
    rfl
  have at702 : packedPoint P rfl table 702=((P.originalBucket .remainder 2 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=702 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (702:ℕ)≠0),dite_eq_right none]
    rfl
  have at284 : packedPoint P rfl table 284=((P.originalBucket .largeOrder 0 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=284 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (284:ℕ)≠0),dite_eq_right none]
    rfl
  have at278 : packedPoint P rfl table 278=((P.originalBucket .highPole 0 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=278 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (278:ℕ)≠0),dite_eq_right none]
    rfl
  have at272 : packedPoint P rfl table 272=((P.originalBucket .remainder 0 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=272 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (272:ℕ)≠0),dite_eq_right none]
    rfl
  have at302 : packedPoint P rfl table 302=((P.originalBucket .largeOrder 0 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=302 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (302:ℕ)≠0),dite_eq_right none]
    rfl
  have at296 : packedPoint P rfl table 296=((P.originalBucket .highPole 0 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=296 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (296:ℕ)≠0),dite_eq_right none]
    rfl
  have at290 : packedPoint P rfl table 290=((P.originalBucket .remainder 0 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=290 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (290:ℕ)≠0),dite_eq_right none]
    rfl
  have at266 : packedPoint P rfl table 266=((P.originalBucket .largeOrder 0 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=266 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (266:ℕ)≠0),dite_eq_right none]
    rfl
  have at260 : packedPoint P rfl table 260=((P.originalBucket .highPole 0 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=260 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (260:ℕ)≠0),dite_eq_right none]
    rfl
  have at254 : packedPoint P rfl table 254=((P.originalBucket .remainder 0 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=254 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (254:ℕ)≠0),dite_eq_right none]
    rfl
  have at320 : packedPoint P rfl table 320=((P.originalBucket .largeOrder 0 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=320 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (320:ℕ)≠0),dite_eq_right none]
    rfl
  have at314 : packedPoint P rfl table 314=((P.originalBucket .highPole 0 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=314 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (314:ℕ)≠0),dite_eq_right none]
    rfl
  have at308 : packedPoint P rfl table 308=((P.originalBucket .remainder 0 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=308 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (308:ℕ)≠0),dite_eq_right none]
    rfl
  have at338 : packedPoint P rfl table 338=((P.originalBucket .largeOrder 0 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=338 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (338:ℕ)≠0),dite_eq_right none]
    rfl
  have at332 : packedPoint P rfl table 332=((P.originalBucket .highPole 0 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=332 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (332:ℕ)≠0),dite_eq_right none]
    rfl
  have at326 : packedPoint P rfl table 326=((P.originalBucket .remainder 0 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=326 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (326:ℕ)≠0),dite_eq_right none]
    rfl
  have at356 : packedPoint P rfl table 356=((P.originalBucket .largeOrder 0 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=356 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (356:ℕ)≠0),dite_eq_right none]
    rfl
  have at350 : packedPoint P rfl table 350=((P.originalBucket .highPole 0 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=350 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (350:ℕ)≠0),dite_eq_right none]
    rfl
  have at344 : packedPoint P rfl table 344=((P.originalBucket .remainder 0 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=344 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (344:ℕ)≠0),dite_eq_right none]
    rfl
  have at374 : packedPoint P rfl table 374=((P.originalBucket .largeOrder 0 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=374 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (374:ℕ)≠0),dite_eq_right none]
    rfl
  have at368 : packedPoint P rfl table 368=((P.originalBucket .highPole 0 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=368 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (368:ℕ)≠0),dite_eq_right none]
    rfl
  have at362 : packedPoint P rfl table 362=((P.originalBucket .remainder 0 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=362 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (362:ℕ)≠0),dite_eq_right none]
    rfl
  have at508 : packedPoint P rfl table 508=((P.originalBucket .largeOrder 1 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=508 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (508:ℕ)≠0),dite_eq_right none]
    rfl
  have at502 : packedPoint P rfl table 502=((P.originalBucket .highPole 1 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=502 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (502:ℕ)≠0),dite_eq_right none]
    rfl
  have at496 : packedPoint P rfl table 496=((P.originalBucket .remainder 1 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=496 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (496:ℕ)≠0),dite_eq_right none]
    rfl
  have at526 : packedPoint P rfl table 526=((P.originalBucket .largeOrder 1 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=526 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (526:ℕ)≠0),dite_eq_right none]
    rfl
  have at520 : packedPoint P rfl table 520=((P.originalBucket .highPole 1 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=520 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (520:ℕ)≠0),dite_eq_right none]
    rfl
  have at514 : packedPoint P rfl table 514=((P.originalBucket .remainder 1 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=514 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (514:ℕ)≠0),dite_eq_right none]
    rfl
  have at490 : packedPoint P rfl table 490=((P.originalBucket .largeOrder 1 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=490 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (490:ℕ)≠0),dite_eq_right none]
    rfl
  have at484 : packedPoint P rfl table 484=((P.originalBucket .highPole 1 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=484 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (484:ℕ)≠0),dite_eq_right none]
    rfl
  have at478 : packedPoint P rfl table 478=((P.originalBucket .remainder 1 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=478 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (478:ℕ)≠0),dite_eq_right none]
    rfl
  have at544 : packedPoint P rfl table 544=((P.originalBucket .largeOrder 1 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=544 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (544:ℕ)≠0),dite_eq_right none]
    rfl
  have at538 : packedPoint P rfl table 538=((P.originalBucket .highPole 1 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=538 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (538:ℕ)≠0),dite_eq_right none]
    rfl
  have at532 : packedPoint P rfl table 532=((P.originalBucket .remainder 1 3).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=532 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (532:ℕ)≠0),dite_eq_right none]
    rfl
  have at562 : packedPoint P rfl table 562=((P.originalBucket .largeOrder 1 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=562 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (562:ℕ)≠0),dite_eq_right none]
    rfl
  have at556 : packedPoint P rfl table 556=((P.originalBucket .highPole 1 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=556 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (556:ℕ)≠0),dite_eq_right none]
    rfl
  have at550 : packedPoint P rfl table 550=((P.originalBucket .remainder 1 4).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=550 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (550:ℕ)≠0),dite_eq_right none]
    rfl
  have at580 : packedPoint P rfl table 580=((P.originalBucket .largeOrder 1 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=580 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (580:ℕ)≠0),dite_eq_right none]
    rfl
  have at574 : packedPoint P rfl table 574=((P.originalBucket .highPole 1 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=574 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (574:ℕ)≠0),dite_eq_right none]
    rfl
  have at568 : packedPoint P rfl table 568=((P.originalBucket .remainder 1 5).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=568 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (568:ℕ)≠0),dite_eq_right none]
    rfl
  have at598 : packedPoint P rfl table 598=((P.originalBucket .largeOrder 1 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=598 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (598:ℕ)≠0),dite_eq_right none]
    rfl
  have at592 : packedPoint P rfl table 592=((P.originalBucket .highPole 1 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=592 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (592:ℕ)≠0),dite_eq_right none]
    rfl
  have at586 : packedPoint P rfl table 586=((P.originalBucket .remainder 1 6).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=586 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (586:ℕ)≠0),dite_eq_right none]
    rfl
  have at180 : packedPoint P rfl table 180=(P.exteriorBig.leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=180 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (180:ℕ)≠0),dite_eq_right none]
    rfl
  have at108 : packedPoint P rfl table 108=((P.exteriorBucket .largeOrder 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=108 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (108:ℕ)≠0),dite_eq_right none]
    rfl
  have at126 : packedPoint P rfl table 126=((P.exteriorBucket .largeOrder 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=126 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (126:ℕ)≠0),dite_eq_right none]
    rfl
  have at144 : packedPoint P rfl table 144=((P.exteriorBucket .largeOrder 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=144 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (144:ℕ)≠0),dite_eq_right none]
    rfl
  have at102 : packedPoint P rfl table 102=((P.exteriorBucket .highPole 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=102 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (102:ℕ)≠0),dite_eq_right none]
    rfl
  have at120 : packedPoint P rfl table 120=((P.exteriorBucket .highPole 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=120 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (120:ℕ)≠0),dite_eq_right none]
    rfl
  have at138 : packedPoint P rfl table 138=((P.exteriorBucket .highPole 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=138 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (138:ℕ)≠0),dite_eq_right none]
    rfl
  have at96 : packedPoint P rfl table 96=((P.exteriorBucket .remainder 0).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=96 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (96:ℕ)≠0),dite_eq_right none]
    rfl
  have at114 : packedPoint P rfl table 114=((P.exteriorBucket .remainder 1).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=114 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (114:ℕ)≠0),dite_eq_right none]
    rfl
  have at132 : packedPoint P rfl table 132=((P.exteriorBucket .remainder 2).leading:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=132 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (132:ℕ)≠0),dite_eq_right none]
    rfl
  have at861 : packedPoint P rfl table 861=P.scalar 861 := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=861 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (861:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at630,at631,at640,at641,at642,at643,at644,at645,at646,at647,at648,at649,at632,at650,at651,at652,at653,at654,at655,at656,at657,at658,at659,at633,at660,at661,at662,at663,at664,at665,at666,at667,at668,at669,at634,at670,at671,at672,at673,at674,at675,at676,at677,at678,at679,at635,at680,at681,at682,at683,at684,at685,at686,at687,at688,at689,at636,at693,at696,at699,at637,at638,at639,at184,at185,at194,at195,at196,at197,at198,at199,at200,at201,at202,at203,at186,at204,at205,at206,at207,at208,at209,at210,at211,at212,at213,at187,at214,at215,at216,at217,at218,at219,at220,at221,at222,at223,at188,at224,at225,at226,at227,at228,at229,at230,at231,at232,at233,at189,at234,at235,at236,at237,at238,at239,at240,at241,at243,at190,at247,at250,at191,at192,at193,at404,at405,at414,at415,at416,at417,at418,at419,at420,at421,at422,at423,at406,at424,at425,at426,at427,at428,at429,at430,at431,at432,at433,at407,at434,at435,at436,at437,at438,at439,at440,at441,at442,at443,at408,at444,at445,at446,at447,at448,at449,at450,at451,at452,at453,at409,at454,at455,at456,at457,at458,at459,at460,at461,at462,at463,at410,at464,at465,at469,at472,at411,at475,at412,at413,at827,at836,at837,at838,at839,at840,at841,at842,at843,at844,at845,at828,at846,at829,at830,at831,at832,at833,at834,at835,at378,at379,at388,at389,at390,at391,at392,at393,at394,at395,at396,at397,at380,at398,at399,at381,at382,at383,at384,at385,at386,at387,at602,at603,at612,at613,at614,at615,at616,at617,at618,at619,at620,at621,at604,at622,at623,at624,at605,at606,at607,at608,at609,at610,at611,at2,at13,at14,at23,at24,at25,at26,at27,at28,at29,at30,at31,at32,at15,at33,at34,at35,at36,at37,at38,at39,at40,at41,at42,at16,at43,at44,at45,at46,at47,at48,at49,at50,at51,at52,at17,at53,at54,at55,at56,at57,at58,at59,at60,at61,at62,at18,at63,at64,at65,at66,at67,at68,at69,at70,at71,at72,at19,at73,at74,at75,at76,at77,at78,at79,at80,at81,at82,at20,at83,at84,at85,at88,at21,at22,at847,at400,at625,at730,at724,at718,at748,at742,at736,at766,at760,at754,at784,at778,at772,at802,at796,at790,at820,at814,at808,at712,at706,at700,at282,at276,at270,at300,at294,at288,at264,at258,at252,at318,at312,at306,at336,at330,at324,at354,at348,at342,at372,at366,at360,at506,at500,at494,at524,at518,at512,at488,at482,at476,at542,at536,at530,at560,at554,at548,at578,at572,at566,at596,at590,at584,at183,at107,at125,at143,at101,at119,at137,at95,at113,at131,at148,at149,at158,at159,at160,at161,at162,at163,at164,at165,at166,at167,at150,at168,at169,at170,at171,at172,at173,at174,at175,at176,at177,at151,at178,at179,at152,at153,at154,at155,at156,at157,at848,at401,at626,at732,at726,at720,at750,at744,at738,at768,at762,at756,at786,at780,at774,at804,at798,at792,at822,at816,at810,at714,at708,at702,at284,at278,at272,at302,at296,at290,at266,at260,at254,at320,at314,at308,at338,at332,at326,at356,at350,at344,at374,at368,at362,at508,at502,at496,at526,at520,at514,at490,at484,at478,at544,at538,at532,at562,at556,at550,at580,at574,at568,at598,at592,at586,at180,at108,at126,at144,at102,at120,at138,at96,at114,at132,at861]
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
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum68,finiteSum70,finiteSum72,finiteSum81] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownExt29leading,knownExt29middle,knownExt29order,knownExt30leading,knownExt30middle,knownExt30order,knownExt31leading,knownExt31middle,knownExt31order,knownExt32leading,knownExt32middle,knownExt32order,knownExt33leading,knownExt33middle,knownExt33order,knownExt34leading,knownExt34middle,knownExt34order,knownExt35leading,knownExt35middle,knownExt35order,knownExt36leading,knownExt36middle,knownExt36order,knownExt37leading,knownExt37middle,knownExt37order,knownExt38leading,knownExt38middle,knownExt38order,knownExt39leading,knownExt39middle,knownExt39order,knownExt40leading,knownExt40middle,knownExt40order,knownExt41leading,knownExt41middle,knownExt41order,knownExt42leading,knownExt42middle,knownExt42order,knownExt43leading,knownExt43middle,knownExt43order,knownExt44leading,knownExt44middle,knownExt44order,knownExt45leading,knownExt45middle,knownExt45order,knownExt46leading,knownExt46middle,knownExt46order,knownExt47leading,knownExt47middle,knownExt47order,knownExt48leading,knownExt48middle,knownExt48order,knownExt49leading,knownExt49middle,knownExt49order,knownExt50leading,knownExt50middle,knownExt50order,knownExt51leading,knownExt51middle,knownExt51order,knownExt52leading,knownExt52middle,knownExt52order,knownExt53leading,knownExt53middle,knownExt53order,knownExt54leading,knownExt54middle,knownExt54order,knownExt55leading,knownExt55middle,knownExt55order,knownExt56leading,knownExt56middle,knownExt56order,knownExt57leading,knownExt57middle,knownExt57order,knownExt58leading,knownExt58middle,knownExt58order,knownExt59leading,knownExt59middle,knownExt59order,knownExt60leading,knownExt60middle,knownExt60order,knownExt61leading,knownExt61middle,knownExt61order,knownExt62leading,knownExt62middle,knownExt62order,knownExt63leading,knownExt63middle,knownExt63order,knownExt64leading,knownExt64middle,knownExt64order,knownExt65leading,knownExt65middle,knownExt65order,knownExt66leading,knownExt66middle,knownExt66order,knownExt67leading,knownExt67middle,knownExt67order,knownExt68leading,knownExt68middle,knownExt68order,knownExt69leading,knownExt69middle,knownExt69order,knownExt70leading,knownExt70middle,knownExt70order,knownExt71leading,knownExt71middle,knownExt71order,knownExt72leading,knownExt72middle,knownExt72order,knownExt73leading,knownExt73middle,knownExt73order,knownExt74leading,knownExt74middle,knownExt74order,knownExt75leading,knownExt75middle,knownExt75order,knownExt76leading,knownExt76middle,knownExt76order,knownExt77leading,knownExt77middle,knownExt77order,knownExt78leading,knownExt78middle,knownExt78order,knownExt79leading,knownExt79middle,knownExt79order,knownExt80leading,knownExt80middle,knownExt80order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownH25leading,knownH25middle,knownH25order,knownH26leading,knownH26middle,knownH26order,knownH27leading,knownH27middle,knownH27order,knownH28leading,knownH28middle,knownH28order,knownH29leading,knownH29middle,knownH29order,knownH30leading,knownH30middle,knownH30order,knownH31leading,knownH31middle,knownH31order,knownH32leading,knownH32middle,knownH32order,knownH33leading,knownH33middle,knownH33order,knownH34leading,knownH34middle,knownH34order,knownH35leading,knownH35middle,knownH35order,knownH36leading,knownH36middle,knownH36order,knownH37leading,knownH37middle,knownH37order,knownH38leading,knownH38middle,knownH38order,knownH39leading,knownH39middle,knownH39order,knownH40leading,knownH40middle,knownH40order,knownH41leading,knownH41middle,knownH41order,knownH42leading,knownH42middle,knownH42order,knownH43leading,knownH43middle,knownH43order,knownH44leading,knownH44middle,knownH44order,knownH45leading,knownH45middle,knownH45order,knownH46leading,knownH46middle,knownH46order,knownH47leading,knownH47middle,knownH47order,knownH48leading,knownH48middle,knownH48order,knownH49leading,knownH49middle,knownH49order,knownH50leading,knownH50middle,knownH50order,knownH51leading,knownH51middle,knownH51order,knownH52leading,knownH52middle,knownH52order,knownH53leading,knownH53middle,knownH53order,knownH54leading,knownH54middle,knownH54order,knownH55leading,knownH55middle,knownH55order,knownH56leading,knownH56middle,knownH56order,knownH57leading,knownH57middle,knownH57order,knownH58leading,knownH58middle,knownH58order,knownH59leading,knownH59middle,knownH59order,knownH60leading,knownH60middle,knownH60order,knownH61leading,knownH61middle,knownH61order,knownH62leading,knownH62middle,knownH62order,knownH63leading,knownH63middle,knownH63order,knownH64leading,knownH64middle,knownH64order,knownH65leading,knownH65middle,knownH65order,knownH66leading,knownH66middle,knownH66order,knownH67leading,knownH67middle,knownH67order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownT30leading,knownT30middle,knownT30order,knownT31leading,knownT31middle,knownT31order,knownT32leading,knownT32middle,knownT32order,knownT33leading,knownT33middle,knownT33order,knownT34leading,knownT34middle,knownT34order,knownT35leading,knownT35middle,knownT35order,knownT36leading,knownT36middle,knownT36order,knownT37leading,knownT37middle,knownT37order,knownT38leading,knownT38middle,knownT38order,knownT39leading,knownT39middle,knownT39order,knownT40leading,knownT40middle,knownT40order,knownT41leading,knownT41middle,knownT41order,knownT42leading,knownT42middle,knownT42order,knownT43leading,knownT43middle,knownT43order,knownT44leading,knownT44middle,knownT44order,knownT45leading,knownT45middle,knownT45order,knownT46leading,knownT46middle,knownT46order,knownT47leading,knownT47middle,knownT47order,knownT48leading,knownT48middle,knownT48order,knownT49leading,knownT49middle,knownT49order,knownT50leading,knownT50middle,knownT50order,knownT51leading,knownT51middle,knownT51order,knownT52leading,knownT52middle,knownT52order,knownT53leading,knownT53middle,knownT53order,knownT54leading,knownT54middle,knownT54order,knownT55leading,knownT55middle,knownT55order,knownT56leading,knownT56middle,knownT56order,knownT57leading,knownT57middle,knownT57order,knownT58leading,knownT58middle,knownT58order,knownT59leading,knownT59middle,knownT59order,knownT60leading,knownT60middle,knownT60order,knownT61leading,knownT61middle,knownT61order,knownT62leading,knownT62middle,knownT62order,knownT63leading,knownT63middle,knownT63order,knownT64leading,knownT64middle,knownT64order,knownT65leading,knownT65middle,knownT65order,knownT66leading,knownT66middle,knownT66order,knownT67leading,knownT67middle,knownT67order,knownT68leading,knownT68middle,knownT68order,knownT69leading,knownT69middle,knownT69order,knownT70leading,knownT70middle,knownT70order,knownT71leading,knownT71middle,knownT71order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,knownB27leading,knownB27middle,knownB27order,knownB28leading,knownB28middle,knownB28order,knownB29leading,knownB29middle,knownB29order,knownB30leading,knownB30middle,knownB30order,knownB31leading,knownB31middle,knownB31order,knownB32leading,knownB32middle,knownB32order,knownB33leading,knownB33middle,knownB33order,knownB34leading,knownB34middle,knownB34order,knownB35leading,knownB35middle,knownB35order,knownB36leading,knownB36middle,knownB36order,knownB37leading,knownB37middle,knownB37order,knownB38leading,knownB38middle,knownB38order,knownB39leading,knownB39middle,knownB39order,knownB40leading,knownB40middle,knownB40order,knownB41leading,knownB41middle,knownB41order,knownB42leading,knownB42middle,knownB42order,knownB43leading,knownB43middle,knownB43order,knownB44leading,knownB44middle,knownB44order,knownB45leading,knownB45middle,knownB45order,knownB46leading,knownB46middle,knownB46order,knownB47leading,knownB47middle,knownB47order,knownB48leading,knownB48middle,knownB48order,knownB49leading,knownB49middle,knownB49order,knownB50leading,knownB50middle,knownB50order,knownB51leading,knownB51middle,knownB51order,knownB52leading,knownB52middle,knownB52order,knownB53leading,knownB53middle,knownB53order,knownB54leading,knownB54middle,knownB54order,knownB55leading,knownB55middle,knownB55order,knownB56leading,knownB56middle,knownB56order,knownB57leading,knownB57middle,knownB57order,knownB58leading,knownB58middle,knownB58order,knownB59leading,knownB59middle,knownB59order,knownB60leading,knownB60middle,knownB60order,knownB61leading,knownB61middle,knownB61order,knownB62leading,knownB62middle,knownB62order,knownB63leading,knownB63middle,knownB63order,knownB64leading,knownB64middle,knownB64order,knownB65leading,knownB65middle,knownB65order,knownB66leading,knownB66middle,knownB66order,knownB67leading,knownB67middle,knownB67order,knownB68leading,knownB68middle,knownB68order,knownB69leading,knownB69middle,knownB69order,j0PaletteLeading0,j0PaletteLeading1,j0PaletteLeading2,j0PaletteLeading3,j0PaletteLeading4,j0PaletteLeading5,j0PaletteLeading6,j0PaletteLeading7,j0PaletteLeading8,j0PaletteLeading9,j0PaletteLeading10,j0PaletteLeading11,j0PaletteLeading12,j0PaletteLeading13,j0PaletteLeading14,j0PaletteLeading15,j0PaletteLeading16,j0PaletteLeading17,j0PaletteLeading18,j0PaletteLeading19,j0PaletteLeading20,j0PaletteLeading21,j0PaletteLeading22,j0PaletteLeading23,j0PaletteLeading24,j0PaletteLeading25,j0PaletteLeading26,j0PaletteLeading27,j0PaletteLeading28,j0PaletteLeading29,j0PaletteLeading30,j0PaletteLeading31,j0PaletteLeading32,j0PaletteLeading33,j0PaletteLeading34,j0PaletteLeading35,j0PaletteLeading36,j0PaletteLeading37,j0PaletteLeading38,j0PaletteLeading39,j0PaletteLeading40,j0PaletteLeading41,j0PaletteLeading42,j0PaletteLeading43,j0PaletteLeading44,j0PaletteLeading45,j0PaletteLeading46,j0PaletteLeading47,j0PaletteLeading48,j0PaletteLeading49,j0PaletteLeading50,j0PaletteLeading51,j0PaletteLeading52,j0PaletteLeading53,j0PaletteLeading54,j0PaletteLeading55,j0PaletteLeading56,j0PaletteLeading57,j0PaletteLeading58,j0PaletteLeading59,j0PaletteLeading60,j0PaletteLeading61,j0PaletteLeading62,j0PaletteLeading63,j0PaletteLeading64,j0PaletteLeading65,j0PaletteLeading66,j0PaletteLeading67,j0PaletteLeading68,j0PaletteLeading69,j0PaletteLeading70,j0PaletteLeading71,j0PaletteLeading72,j0PaletteLeading73,j0PaletteLeading74,j0PaletteLeading75,j0PaletteLeading76,j0PaletteLeading77,j0PaletteLeading78,j0PaletteLeading79,j0PaletteLeading80,j0PaletteLeading81,j0PaletteLeading82,j0PaletteLeading83,j0PaletteLeading84,j0PaletteLeading85,j0PaletteLeading86,j0PaletteLeading87,j0PaletteLeading88,j0PaletteLeading89,j0PaletteLeading90,j0PaletteLeading91,j0PaletteLeading92,j0PaletteLeading93,j0PaletteLeading94,j0PaletteLeading95,j0PaletteLeading96,j0PaletteLeading97] at budget
  try simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownExt29leading,knownExt29middle,knownExt29order,knownExt30leading,knownExt30middle,knownExt30order,knownExt31leading,knownExt31middle,knownExt31order,knownExt32leading,knownExt32middle,knownExt32order,knownExt33leading,knownExt33middle,knownExt33order,knownExt34leading,knownExt34middle,knownExt34order,knownExt35leading,knownExt35middle,knownExt35order,knownExt36leading,knownExt36middle,knownExt36order,knownExt37leading,knownExt37middle,knownExt37order,knownExt38leading,knownExt38middle,knownExt38order,knownExt39leading,knownExt39middle,knownExt39order,knownExt40leading,knownExt40middle,knownExt40order,knownExt41leading,knownExt41middle,knownExt41order,knownExt42leading,knownExt42middle,knownExt42order,knownExt43leading,knownExt43middle,knownExt43order,knownExt44leading,knownExt44middle,knownExt44order,knownExt45leading,knownExt45middle,knownExt45order,knownExt46leading,knownExt46middle,knownExt46order,knownExt47leading,knownExt47middle,knownExt47order,knownExt48leading,knownExt48middle,knownExt48order,knownExt49leading,knownExt49middle,knownExt49order,knownExt50leading,knownExt50middle,knownExt50order,knownExt51leading,knownExt51middle,knownExt51order,knownExt52leading,knownExt52middle,knownExt52order,knownExt53leading,knownExt53middle,knownExt53order,knownExt54leading,knownExt54middle,knownExt54order,knownExt55leading,knownExt55middle,knownExt55order,knownExt56leading,knownExt56middle,knownExt56order,knownExt57leading,knownExt57middle,knownExt57order,knownExt58leading,knownExt58middle,knownExt58order,knownExt59leading,knownExt59middle,knownExt59order,knownExt60leading,knownExt60middle,knownExt60order,knownExt61leading,knownExt61middle,knownExt61order,knownExt62leading,knownExt62middle,knownExt62order,knownExt63leading,knownExt63middle,knownExt63order,knownExt64leading,knownExt64middle,knownExt64order,knownExt65leading,knownExt65middle,knownExt65order,knownExt66leading,knownExt66middle,knownExt66order,knownExt67leading,knownExt67middle,knownExt67order,knownExt68leading,knownExt68middle,knownExt68order,knownExt69leading,knownExt69middle,knownExt69order,knownExt70leading,knownExt70middle,knownExt70order,knownExt71leading,knownExt71middle,knownExt71order,knownExt72leading,knownExt72middle,knownExt72order,knownExt73leading,knownExt73middle,knownExt73order,knownExt74leading,knownExt74middle,knownExt74order,knownExt75leading,knownExt75middle,knownExt75order,knownExt76leading,knownExt76middle,knownExt76order,knownExt77leading,knownExt77middle,knownExt77order,knownExt78leading,knownExt78middle,knownExt78order,knownExt79leading,knownExt79middle,knownExt79order,knownExt80leading,knownExt80middle,knownExt80order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownH25leading,knownH25middle,knownH25order,knownH26leading,knownH26middle,knownH26order,knownH27leading,knownH27middle,knownH27order,knownH28leading,knownH28middle,knownH28order,knownH29leading,knownH29middle,knownH29order,knownH30leading,knownH30middle,knownH30order,knownH31leading,knownH31middle,knownH31order,knownH32leading,knownH32middle,knownH32order,knownH33leading,knownH33middle,knownH33order,knownH34leading,knownH34middle,knownH34order,knownH35leading,knownH35middle,knownH35order,knownH36leading,knownH36middle,knownH36order,knownH37leading,knownH37middle,knownH37order,knownH38leading,knownH38middle,knownH38order,knownH39leading,knownH39middle,knownH39order,knownH40leading,knownH40middle,knownH40order,knownH41leading,knownH41middle,knownH41order,knownH42leading,knownH42middle,knownH42order,knownH43leading,knownH43middle,knownH43order,knownH44leading,knownH44middle,knownH44order,knownH45leading,knownH45middle,knownH45order,knownH46leading,knownH46middle,knownH46order,knownH47leading,knownH47middle,knownH47order,knownH48leading,knownH48middle,knownH48order,knownH49leading,knownH49middle,knownH49order,knownH50leading,knownH50middle,knownH50order,knownH51leading,knownH51middle,knownH51order,knownH52leading,knownH52middle,knownH52order,knownH53leading,knownH53middle,knownH53order,knownH54leading,knownH54middle,knownH54order,knownH55leading,knownH55middle,knownH55order,knownH56leading,knownH56middle,knownH56order,knownH57leading,knownH57middle,knownH57order,knownH58leading,knownH58middle,knownH58order,knownH59leading,knownH59middle,knownH59order,knownH60leading,knownH60middle,knownH60order,knownH61leading,knownH61middle,knownH61order,knownH62leading,knownH62middle,knownH62order,knownH63leading,knownH63middle,knownH63order,knownH64leading,knownH64middle,knownH64order,knownH65leading,knownH65middle,knownH65order,knownH66leading,knownH66middle,knownH66order,knownH67leading,knownH67middle,knownH67order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownT30leading,knownT30middle,knownT30order,knownT31leading,knownT31middle,knownT31order,knownT32leading,knownT32middle,knownT32order,knownT33leading,knownT33middle,knownT33order,knownT34leading,knownT34middle,knownT34order,knownT35leading,knownT35middle,knownT35order,knownT36leading,knownT36middle,knownT36order,knownT37leading,knownT37middle,knownT37order,knownT38leading,knownT38middle,knownT38order,knownT39leading,knownT39middle,knownT39order,knownT40leading,knownT40middle,knownT40order,knownT41leading,knownT41middle,knownT41order,knownT42leading,knownT42middle,knownT42order,knownT43leading,knownT43middle,knownT43order,knownT44leading,knownT44middle,knownT44order,knownT45leading,knownT45middle,knownT45order,knownT46leading,knownT46middle,knownT46order,knownT47leading,knownT47middle,knownT47order,knownT48leading,knownT48middle,knownT48order,knownT49leading,knownT49middle,knownT49order,knownT50leading,knownT50middle,knownT50order,knownT51leading,knownT51middle,knownT51order,knownT52leading,knownT52middle,knownT52order,knownT53leading,knownT53middle,knownT53order,knownT54leading,knownT54middle,knownT54order,knownT55leading,knownT55middle,knownT55order,knownT56leading,knownT56middle,knownT56order,knownT57leading,knownT57middle,knownT57order,knownT58leading,knownT58middle,knownT58order,knownT59leading,knownT59middle,knownT59order,knownT60leading,knownT60middle,knownT60order,knownT61leading,knownT61middle,knownT61order,knownT62leading,knownT62middle,knownT62order,knownT63leading,knownT63middle,knownT63order,knownT64leading,knownT64middle,knownT64order,knownT65leading,knownT65middle,knownT65order,knownT66leading,knownT66middle,knownT66order,knownT67leading,knownT67middle,knownT67order,knownT68leading,knownT68middle,knownT68order,knownT69leading,knownT69middle,knownT69order,knownT70leading,knownT70middle,knownT70order,knownT71leading,knownT71middle,knownT71order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,knownB27leading,knownB27middle,knownB27order,knownB28leading,knownB28middle,knownB28order,knownB29leading,knownB29middle,knownB29order,knownB30leading,knownB30middle,knownB30order,knownB31leading,knownB31middle,knownB31order,knownB32leading,knownB32middle,knownB32order,knownB33leading,knownB33middle,knownB33order,knownB34leading,knownB34middle,knownB34order,knownB35leading,knownB35middle,knownB35order,knownB36leading,knownB36middle,knownB36order,knownB37leading,knownB37middle,knownB37order,knownB38leading,knownB38middle,knownB38order,knownB39leading,knownB39middle,knownB39order,knownB40leading,knownB40middle,knownB40order,knownB41leading,knownB41middle,knownB41order,knownB42leading,knownB42middle,knownB42order,knownB43leading,knownB43middle,knownB43order,knownB44leading,knownB44middle,knownB44order,knownB45leading,knownB45middle,knownB45order,knownB46leading,knownB46middle,knownB46order,knownB47leading,knownB47middle,knownB47order,knownB48leading,knownB48middle,knownB48order,knownB49leading,knownB49middle,knownB49order,knownB50leading,knownB50middle,knownB50order,knownB51leading,knownB51middle,knownB51order,knownB52leading,knownB52middle,knownB52order,knownB53leading,knownB53middle,knownB53order,knownB54leading,knownB54middle,knownB54order,knownB55leading,knownB55middle,knownB55order,knownB56leading,knownB56middle,knownB56order,knownB57leading,knownB57middle,knownB57order,knownB58leading,knownB58middle,knownB58order,knownB59leading,knownB59middle,knownB59order,knownB60leading,knownB60middle,knownB60order,knownB61leading,knownB61middle,knownB61order,knownB62leading,knownB62middle,knownB62order,knownB63leading,knownB63middle,knownB63order,knownB64leading,knownB64middle,knownB64order,knownB65leading,knownB65middle,knownB65order,knownB66leading,knownB66middle,knownB66order,knownB67leading,knownB67middle,knownB67order,knownB68leading,knownB68middle,knownB68order,knownB69leading,knownB69middle,knownB69order,j0PaletteLeading0,j0PaletteLeading1,j0PaletteLeading2,j0PaletteLeading3,j0PaletteLeading4,j0PaletteLeading5,j0PaletteLeading6,j0PaletteLeading7,j0PaletteLeading8,j0PaletteLeading9,j0PaletteLeading10,j0PaletteLeading11,j0PaletteLeading12,j0PaletteLeading13,j0PaletteLeading14,j0PaletteLeading15,j0PaletteLeading16,j0PaletteLeading17,j0PaletteLeading18,j0PaletteLeading19,j0PaletteLeading20,j0PaletteLeading21,j0PaletteLeading22,j0PaletteLeading23,j0PaletteLeading24,j0PaletteLeading25,j0PaletteLeading26,j0PaletteLeading27,j0PaletteLeading28,j0PaletteLeading29,j0PaletteLeading30,j0PaletteLeading31,j0PaletteLeading32,j0PaletteLeading33,j0PaletteLeading34,j0PaletteLeading35,j0PaletteLeading36,j0PaletteLeading37,j0PaletteLeading38,j0PaletteLeading39,j0PaletteLeading40,j0PaletteLeading41,j0PaletteLeading42,j0PaletteLeading43,j0PaletteLeading44,j0PaletteLeading45,j0PaletteLeading46,j0PaletteLeading47,j0PaletteLeading48,j0PaletteLeading49,j0PaletteLeading50,j0PaletteLeading51,j0PaletteLeading52,j0PaletteLeading53,j0PaletteLeading54,j0PaletteLeading55,j0PaletteLeading56,j0PaletteLeading57,j0PaletteLeading58,j0PaletteLeading59,j0PaletteLeading60,j0PaletteLeading61,j0PaletteLeading62,j0PaletteLeading63,j0PaletteLeading64,j0PaletteLeading65,j0PaletteLeading66,j0PaletteLeading67,j0PaletteLeading68,j0PaletteLeading69,j0PaletteLeading70,j0PaletteLeading71,j0PaletteLeading72,j0PaletteLeading73,j0PaletteLeading74,j0PaletteLeading75,j0PaletteLeading76,j0PaletteLeading77,j0PaletteLeading78,j0PaletteLeading79,j0PaletteLeading80,j0PaletteLeading81,j0PaletteLeading82,j0PaletteLeading83,j0PaletteLeading84,j0PaletteLeading85,j0PaletteLeading86,j0PaletteLeading87,j0PaletteLeading88,j0PaletteLeading89,j0PaletteLeading90,j0PaletteLeading91,j0PaletteLeading92,j0PaletteLeading93,j0PaletteLeading94,j0PaletteLeading95,j0PaletteLeading96,j0PaletteLeading97] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3

end Merged_BetaKernelPositiveModel3Wide760

-- merged module BetaKernelPositiveModel3Wide761
section Merged_BetaKernelPositiveModel3Wide761
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3
open BetaKernelPositiveModel3Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide761 (x : ℕ→ℚ) (one : x 0=1) (h : ((x 853) ≤ ((x 8) + (x 242) + (x 244) + (x 245) + (x 246) + (x 248) + (x 249) + (x 251) + (x 252) + (x 258) + (x 264) + (x 270) + (x 276) + (x 282) + (x 288) + (x 294) + (x 300) + (x 306) + (x 312) + (x 318) + (x 324) + (x 330) + (x 336) + (x 342) + (x 348) + (x 354) + (x 360) + (x 366) + (x 372)))) :
    positiveBeta3.Holds x 761 := by
  change r761.Holds x
  norm_num [r761,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide761 {v : Fin 4} (P : PackedInput v) (hm : v=3) (table : Fin 49→ℚ)
    (budget : P.scalar 853≤P.scalar 8+(packedEligibleHigh P:ℚ)) : positiveBeta3.Holds (packedPoint P hm table) 761 := by
  subst v
  apply semanticWide761 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta3.tableSlot table (packedBase P rfl))
  change ((packedPoint P rfl table 853) ≤ ((packedPoint P rfl table 8) + (packedPoint P rfl table 242) + (packedPoint P rfl table 244) + (packedPoint P rfl table 245) + (packedPoint P rfl table 246) + (packedPoint P rfl table 248) + (packedPoint P rfl table 249) + (packedPoint P rfl table 251) + (packedPoint P rfl table 252) + (packedPoint P rfl table 258) + (packedPoint P rfl table 264) + (packedPoint P rfl table 270) + (packedPoint P rfl table 276) + (packedPoint P rfl table 282) + (packedPoint P rfl table 288) + (packedPoint P rfl table 294) + (packedPoint P rfl table 300) + (packedPoint P rfl table 306) + (packedPoint P rfl table 312) + (packedPoint P rfl table 318) + (packedPoint P rfl table 324) + (packedPoint P rfl table 330) + (packedPoint P rfl table 336) + (packedPoint P rfl table 342) + (packedPoint P rfl table 348) + (packedPoint P rfl table 354) + (packedPoint P rfl table 360) + (packedPoint P rfl table 366) + (packedPoint P rfl table 372)))
  have at242 : packedPoint P rfl table 242=(P.nodeColumn .H ⟨58,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=242 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (242:ℕ)≠0),dite_eq_right none]
    rfl
  have at244 : packedPoint P rfl table 244=(P.nodeColumn .H ⟨60,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=244 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (244:ℕ)≠0),dite_eq_right none]
    rfl
  have at245 : packedPoint P rfl table 245=(P.nodeColumn .H ⟨61,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=245 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (245:ℕ)≠0),dite_eq_right none]
    rfl
  have at246 : packedPoint P rfl table 246=(P.nodeColumn .H ⟨62,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=246 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (246:ℕ)≠0),dite_eq_right none]
    rfl
  have at248 : packedPoint P rfl table 248=(P.nodeColumn .H ⟨64,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=248 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (248:ℕ)≠0),dite_eq_right none]
    rfl
  have at249 : packedPoint P rfl table 249=(P.nodeColumn .H ⟨65,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=249 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (249:ℕ)≠0),dite_eq_right none]
    rfl
  have at251 : packedPoint P rfl table 251=(P.nodeColumn .H ⟨67,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=251 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (251:ℕ)≠0),dite_eq_right none]
    rfl
  have at8 : packedPoint P rfl table 8=P.scalar 8 := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=8 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (8:ℕ)≠0),dite_eq_right none]
    rfl
  have at282 : packedPoint P rfl table 282=((P.originalBucket .largeOrder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=282 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (282:ℕ)≠0),dite_eq_right none]
    rfl
  have at276 : packedPoint P rfl table 276=((P.originalBucket .highPole 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=276 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (276:ℕ)≠0),dite_eq_right none]
    rfl
  have at270 : packedPoint P rfl table 270=((P.originalBucket .remainder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=270 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (270:ℕ)≠0),dite_eq_right none]
    rfl
  have at300 : packedPoint P rfl table 300=((P.originalBucket .largeOrder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=300 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (300:ℕ)≠0),dite_eq_right none]
    rfl
  have at294 : packedPoint P rfl table 294=((P.originalBucket .highPole 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=294 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (294:ℕ)≠0),dite_eq_right none]
    rfl
  have at288 : packedPoint P rfl table 288=((P.originalBucket .remainder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=288 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (288:ℕ)≠0),dite_eq_right none]
    rfl
  have at264 : packedPoint P rfl table 264=((P.originalBucket .largeOrder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=264 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (264:ℕ)≠0),dite_eq_right none]
    rfl
  have at258 : packedPoint P rfl table 258=((P.originalBucket .highPole 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=258 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (258:ℕ)≠0),dite_eq_right none]
    rfl
  have at252 : packedPoint P rfl table 252=((P.originalBucket .remainder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=252 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (252:ℕ)≠0),dite_eq_right none]
    rfl
  have at318 : packedPoint P rfl table 318=((P.originalBucket .largeOrder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=318 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (318:ℕ)≠0),dite_eq_right none]
    rfl
  have at312 : packedPoint P rfl table 312=((P.originalBucket .highPole 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=312 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (312:ℕ)≠0),dite_eq_right none]
    rfl
  have at306 : packedPoint P rfl table 306=((P.originalBucket .remainder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=306 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (306:ℕ)≠0),dite_eq_right none]
    rfl
  have at336 : packedPoint P rfl table 336=((P.originalBucket .largeOrder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=336 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (336:ℕ)≠0),dite_eq_right none]
    rfl
  have at330 : packedPoint P rfl table 330=((P.originalBucket .highPole 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=330 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (330:ℕ)≠0),dite_eq_right none]
    rfl
  have at324 : packedPoint P rfl table 324=((P.originalBucket .remainder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=324 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (324:ℕ)≠0),dite_eq_right none]
    rfl
  have at354 : packedPoint P rfl table 354=((P.originalBucket .largeOrder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=354 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (354:ℕ)≠0),dite_eq_right none]
    rfl
  have at348 : packedPoint P rfl table 348=((P.originalBucket .highPole 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=348 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (348:ℕ)≠0),dite_eq_right none]
    rfl
  have at342 : packedPoint P rfl table 342=((P.originalBucket .remainder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=342 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (342:ℕ)≠0),dite_eq_right none]
    rfl
  have at372 : packedPoint P rfl table 372=((P.originalBucket .largeOrder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=372 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (372:ℕ)≠0),dite_eq_right none]
    rfl
  have at366 : packedPoint P rfl table 366=((P.originalBucket .highPole 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=366 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (366:ℕ)≠0),dite_eq_right none]
    rfl
  have at360 : packedPoint P rfl table 360=((P.originalBucket .remainder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=360 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (360:ℕ)≠0),dite_eq_right none]
    rfl
  have at853 : packedPoint P rfl table 853=P.scalar 853 := by
    have none : ¬∃ k,Table.positiveBeta3.tableSlot k=853 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta3.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (853:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at242,at244,at245,at246,at248,at249,at251,at8,at282,at276,at270,at300,at294,at288,at264,at258,at252,at318,at312,at306,at336,at330,at324,at354,at348,at342,at372,at366,at360,at853]
  simp only [packedExcess,packedOriginalCost,packedOriginalCount,packedExteriorFold,packedOriginalFold,
    packedPoleLeading,packedPoleR,packedPoleEven,packedEligibleHigh] at budget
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
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum68,finiteSum70,finiteSum72,finiteSum81] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownExt29leading,knownExt29middle,knownExt29order,knownExt30leading,knownExt30middle,knownExt30order,knownExt31leading,knownExt31middle,knownExt31order,knownExt32leading,knownExt32middle,knownExt32order,knownExt33leading,knownExt33middle,knownExt33order,knownExt34leading,knownExt34middle,knownExt34order,knownExt35leading,knownExt35middle,knownExt35order,knownExt36leading,knownExt36middle,knownExt36order,knownExt37leading,knownExt37middle,knownExt37order,knownExt38leading,knownExt38middle,knownExt38order,knownExt39leading,knownExt39middle,knownExt39order,knownExt40leading,knownExt40middle,knownExt40order,knownExt41leading,knownExt41middle,knownExt41order,knownExt42leading,knownExt42middle,knownExt42order,knownExt43leading,knownExt43middle,knownExt43order,knownExt44leading,knownExt44middle,knownExt44order,knownExt45leading,knownExt45middle,knownExt45order,knownExt46leading,knownExt46middle,knownExt46order,knownExt47leading,knownExt47middle,knownExt47order,knownExt48leading,knownExt48middle,knownExt48order,knownExt49leading,knownExt49middle,knownExt49order,knownExt50leading,knownExt50middle,knownExt50order,knownExt51leading,knownExt51middle,knownExt51order,knownExt52leading,knownExt52middle,knownExt52order,knownExt53leading,knownExt53middle,knownExt53order,knownExt54leading,knownExt54middle,knownExt54order,knownExt55leading,knownExt55middle,knownExt55order,knownExt56leading,knownExt56middle,knownExt56order,knownExt57leading,knownExt57middle,knownExt57order,knownExt58leading,knownExt58middle,knownExt58order,knownExt59leading,knownExt59middle,knownExt59order,knownExt60leading,knownExt60middle,knownExt60order,knownExt61leading,knownExt61middle,knownExt61order,knownExt62leading,knownExt62middle,knownExt62order,knownExt63leading,knownExt63middle,knownExt63order,knownExt64leading,knownExt64middle,knownExt64order,knownExt65leading,knownExt65middle,knownExt65order,knownExt66leading,knownExt66middle,knownExt66order,knownExt67leading,knownExt67middle,knownExt67order,knownExt68leading,knownExt68middle,knownExt68order,knownExt69leading,knownExt69middle,knownExt69order,knownExt70leading,knownExt70middle,knownExt70order,knownExt71leading,knownExt71middle,knownExt71order,knownExt72leading,knownExt72middle,knownExt72order,knownExt73leading,knownExt73middle,knownExt73order,knownExt74leading,knownExt74middle,knownExt74order,knownExt75leading,knownExt75middle,knownExt75order,knownExt76leading,knownExt76middle,knownExt76order,knownExt77leading,knownExt77middle,knownExt77order,knownExt78leading,knownExt78middle,knownExt78order,knownExt79leading,knownExt79middle,knownExt79order,knownExt80leading,knownExt80middle,knownExt80order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownH25leading,knownH25middle,knownH25order,knownH26leading,knownH26middle,knownH26order,knownH27leading,knownH27middle,knownH27order,knownH28leading,knownH28middle,knownH28order,knownH29leading,knownH29middle,knownH29order,knownH30leading,knownH30middle,knownH30order,knownH31leading,knownH31middle,knownH31order,knownH32leading,knownH32middle,knownH32order,knownH33leading,knownH33middle,knownH33order,knownH34leading,knownH34middle,knownH34order,knownH35leading,knownH35middle,knownH35order,knownH36leading,knownH36middle,knownH36order,knownH37leading,knownH37middle,knownH37order,knownH38leading,knownH38middle,knownH38order,knownH39leading,knownH39middle,knownH39order,knownH40leading,knownH40middle,knownH40order,knownH41leading,knownH41middle,knownH41order,knownH42leading,knownH42middle,knownH42order,knownH43leading,knownH43middle,knownH43order,knownH44leading,knownH44middle,knownH44order,knownH45leading,knownH45middle,knownH45order,knownH46leading,knownH46middle,knownH46order,knownH47leading,knownH47middle,knownH47order,knownH48leading,knownH48middle,knownH48order,knownH49leading,knownH49middle,knownH49order,knownH50leading,knownH50middle,knownH50order,knownH51leading,knownH51middle,knownH51order,knownH52leading,knownH52middle,knownH52order,knownH53leading,knownH53middle,knownH53order,knownH54leading,knownH54middle,knownH54order,knownH55leading,knownH55middle,knownH55order,knownH56leading,knownH56middle,knownH56order,knownH57leading,knownH57middle,knownH57order,knownH58leading,knownH58middle,knownH58order,knownH59leading,knownH59middle,knownH59order,knownH60leading,knownH60middle,knownH60order,knownH61leading,knownH61middle,knownH61order,knownH62leading,knownH62middle,knownH62order,knownH63leading,knownH63middle,knownH63order,knownH64leading,knownH64middle,knownH64order,knownH65leading,knownH65middle,knownH65order,knownH66leading,knownH66middle,knownH66order,knownH67leading,knownH67middle,knownH67order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownT30leading,knownT30middle,knownT30order,knownT31leading,knownT31middle,knownT31order,knownT32leading,knownT32middle,knownT32order,knownT33leading,knownT33middle,knownT33order,knownT34leading,knownT34middle,knownT34order,knownT35leading,knownT35middle,knownT35order,knownT36leading,knownT36middle,knownT36order,knownT37leading,knownT37middle,knownT37order,knownT38leading,knownT38middle,knownT38order,knownT39leading,knownT39middle,knownT39order,knownT40leading,knownT40middle,knownT40order,knownT41leading,knownT41middle,knownT41order,knownT42leading,knownT42middle,knownT42order,knownT43leading,knownT43middle,knownT43order,knownT44leading,knownT44middle,knownT44order,knownT45leading,knownT45middle,knownT45order,knownT46leading,knownT46middle,knownT46order,knownT47leading,knownT47middle,knownT47order,knownT48leading,knownT48middle,knownT48order,knownT49leading,knownT49middle,knownT49order,knownT50leading,knownT50middle,knownT50order,knownT51leading,knownT51middle,knownT51order,knownT52leading,knownT52middle,knownT52order,knownT53leading,knownT53middle,knownT53order,knownT54leading,knownT54middle,knownT54order,knownT55leading,knownT55middle,knownT55order,knownT56leading,knownT56middle,knownT56order,knownT57leading,knownT57middle,knownT57order,knownT58leading,knownT58middle,knownT58order,knownT59leading,knownT59middle,knownT59order,knownT60leading,knownT60middle,knownT60order,knownT61leading,knownT61middle,knownT61order,knownT62leading,knownT62middle,knownT62order,knownT63leading,knownT63middle,knownT63order,knownT64leading,knownT64middle,knownT64order,knownT65leading,knownT65middle,knownT65order,knownT66leading,knownT66middle,knownT66order,knownT67leading,knownT67middle,knownT67order,knownT68leading,knownT68middle,knownT68order,knownT69leading,knownT69middle,knownT69order,knownT70leading,knownT70middle,knownT70order,knownT71leading,knownT71middle,knownT71order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,knownB27leading,knownB27middle,knownB27order,knownB28leading,knownB28middle,knownB28order,knownB29leading,knownB29middle,knownB29order,knownB30leading,knownB30middle,knownB30order,knownB31leading,knownB31middle,knownB31order,knownB32leading,knownB32middle,knownB32order,knownB33leading,knownB33middle,knownB33order,knownB34leading,knownB34middle,knownB34order,knownB35leading,knownB35middle,knownB35order,knownB36leading,knownB36middle,knownB36order,knownB37leading,knownB37middle,knownB37order,knownB38leading,knownB38middle,knownB38order,knownB39leading,knownB39middle,knownB39order,knownB40leading,knownB40middle,knownB40order,knownB41leading,knownB41middle,knownB41order,knownB42leading,knownB42middle,knownB42order,knownB43leading,knownB43middle,knownB43order,knownB44leading,knownB44middle,knownB44order,knownB45leading,knownB45middle,knownB45order,knownB46leading,knownB46middle,knownB46order,knownB47leading,knownB47middle,knownB47order,knownB48leading,knownB48middle,knownB48order,knownB49leading,knownB49middle,knownB49order,knownB50leading,knownB50middle,knownB50order,knownB51leading,knownB51middle,knownB51order,knownB52leading,knownB52middle,knownB52order,knownB53leading,knownB53middle,knownB53order,knownB54leading,knownB54middle,knownB54order,knownB55leading,knownB55middle,knownB55order,knownB56leading,knownB56middle,knownB56order,knownB57leading,knownB57middle,knownB57order,knownB58leading,knownB58middle,knownB58order,knownB59leading,knownB59middle,knownB59order,knownB60leading,knownB60middle,knownB60order,knownB61leading,knownB61middle,knownB61order,knownB62leading,knownB62middle,knownB62order,knownB63leading,knownB63middle,knownB63order,knownB64leading,knownB64middle,knownB64order,knownB65leading,knownB65middle,knownB65order,knownB66leading,knownB66middle,knownB66order,knownB67leading,knownB67middle,knownB67order,knownB68leading,knownB68middle,knownB68order,knownB69leading,knownB69middle,knownB69order] at budget
  try simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownExt29leading,knownExt29middle,knownExt29order,knownExt30leading,knownExt30middle,knownExt30order,knownExt31leading,knownExt31middle,knownExt31order,knownExt32leading,knownExt32middle,knownExt32order,knownExt33leading,knownExt33middle,knownExt33order,knownExt34leading,knownExt34middle,knownExt34order,knownExt35leading,knownExt35middle,knownExt35order,knownExt36leading,knownExt36middle,knownExt36order,knownExt37leading,knownExt37middle,knownExt37order,knownExt38leading,knownExt38middle,knownExt38order,knownExt39leading,knownExt39middle,knownExt39order,knownExt40leading,knownExt40middle,knownExt40order,knownExt41leading,knownExt41middle,knownExt41order,knownExt42leading,knownExt42middle,knownExt42order,knownExt43leading,knownExt43middle,knownExt43order,knownExt44leading,knownExt44middle,knownExt44order,knownExt45leading,knownExt45middle,knownExt45order,knownExt46leading,knownExt46middle,knownExt46order,knownExt47leading,knownExt47middle,knownExt47order,knownExt48leading,knownExt48middle,knownExt48order,knownExt49leading,knownExt49middle,knownExt49order,knownExt50leading,knownExt50middle,knownExt50order,knownExt51leading,knownExt51middle,knownExt51order,knownExt52leading,knownExt52middle,knownExt52order,knownExt53leading,knownExt53middle,knownExt53order,knownExt54leading,knownExt54middle,knownExt54order,knownExt55leading,knownExt55middle,knownExt55order,knownExt56leading,knownExt56middle,knownExt56order,knownExt57leading,knownExt57middle,knownExt57order,knownExt58leading,knownExt58middle,knownExt58order,knownExt59leading,knownExt59middle,knownExt59order,knownExt60leading,knownExt60middle,knownExt60order,knownExt61leading,knownExt61middle,knownExt61order,knownExt62leading,knownExt62middle,knownExt62order,knownExt63leading,knownExt63middle,knownExt63order,knownExt64leading,knownExt64middle,knownExt64order,knownExt65leading,knownExt65middle,knownExt65order,knownExt66leading,knownExt66middle,knownExt66order,knownExt67leading,knownExt67middle,knownExt67order,knownExt68leading,knownExt68middle,knownExt68order,knownExt69leading,knownExt69middle,knownExt69order,knownExt70leading,knownExt70middle,knownExt70order,knownExt71leading,knownExt71middle,knownExt71order,knownExt72leading,knownExt72middle,knownExt72order,knownExt73leading,knownExt73middle,knownExt73order,knownExt74leading,knownExt74middle,knownExt74order,knownExt75leading,knownExt75middle,knownExt75order,knownExt76leading,knownExt76middle,knownExt76order,knownExt77leading,knownExt77middle,knownExt77order,knownExt78leading,knownExt78middle,knownExt78order,knownExt79leading,knownExt79middle,knownExt79order,knownExt80leading,knownExt80middle,knownExt80order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownH25leading,knownH25middle,knownH25order,knownH26leading,knownH26middle,knownH26order,knownH27leading,knownH27middle,knownH27order,knownH28leading,knownH28middle,knownH28order,knownH29leading,knownH29middle,knownH29order,knownH30leading,knownH30middle,knownH30order,knownH31leading,knownH31middle,knownH31order,knownH32leading,knownH32middle,knownH32order,knownH33leading,knownH33middle,knownH33order,knownH34leading,knownH34middle,knownH34order,knownH35leading,knownH35middle,knownH35order,knownH36leading,knownH36middle,knownH36order,knownH37leading,knownH37middle,knownH37order,knownH38leading,knownH38middle,knownH38order,knownH39leading,knownH39middle,knownH39order,knownH40leading,knownH40middle,knownH40order,knownH41leading,knownH41middle,knownH41order,knownH42leading,knownH42middle,knownH42order,knownH43leading,knownH43middle,knownH43order,knownH44leading,knownH44middle,knownH44order,knownH45leading,knownH45middle,knownH45order,knownH46leading,knownH46middle,knownH46order,knownH47leading,knownH47middle,knownH47order,knownH48leading,knownH48middle,knownH48order,knownH49leading,knownH49middle,knownH49order,knownH50leading,knownH50middle,knownH50order,knownH51leading,knownH51middle,knownH51order,knownH52leading,knownH52middle,knownH52order,knownH53leading,knownH53middle,knownH53order,knownH54leading,knownH54middle,knownH54order,knownH55leading,knownH55middle,knownH55order,knownH56leading,knownH56middle,knownH56order,knownH57leading,knownH57middle,knownH57order,knownH58leading,knownH58middle,knownH58order,knownH59leading,knownH59middle,knownH59order,knownH60leading,knownH60middle,knownH60order,knownH61leading,knownH61middle,knownH61order,knownH62leading,knownH62middle,knownH62order,knownH63leading,knownH63middle,knownH63order,knownH64leading,knownH64middle,knownH64order,knownH65leading,knownH65middle,knownH65order,knownH66leading,knownH66middle,knownH66order,knownH67leading,knownH67middle,knownH67order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownT30leading,knownT30middle,knownT30order,knownT31leading,knownT31middle,knownT31order,knownT32leading,knownT32middle,knownT32order,knownT33leading,knownT33middle,knownT33order,knownT34leading,knownT34middle,knownT34order,knownT35leading,knownT35middle,knownT35order,knownT36leading,knownT36middle,knownT36order,knownT37leading,knownT37middle,knownT37order,knownT38leading,knownT38middle,knownT38order,knownT39leading,knownT39middle,knownT39order,knownT40leading,knownT40middle,knownT40order,knownT41leading,knownT41middle,knownT41order,knownT42leading,knownT42middle,knownT42order,knownT43leading,knownT43middle,knownT43order,knownT44leading,knownT44middle,knownT44order,knownT45leading,knownT45middle,knownT45order,knownT46leading,knownT46middle,knownT46order,knownT47leading,knownT47middle,knownT47order,knownT48leading,knownT48middle,knownT48order,knownT49leading,knownT49middle,knownT49order,knownT50leading,knownT50middle,knownT50order,knownT51leading,knownT51middle,knownT51order,knownT52leading,knownT52middle,knownT52order,knownT53leading,knownT53middle,knownT53order,knownT54leading,knownT54middle,knownT54order,knownT55leading,knownT55middle,knownT55order,knownT56leading,knownT56middle,knownT56order,knownT57leading,knownT57middle,knownT57order,knownT58leading,knownT58middle,knownT58order,knownT59leading,knownT59middle,knownT59order,knownT60leading,knownT60middle,knownT60order,knownT61leading,knownT61middle,knownT61order,knownT62leading,knownT62middle,knownT62order,knownT63leading,knownT63middle,knownT63order,knownT64leading,knownT64middle,knownT64order,knownT65leading,knownT65middle,knownT65order,knownT66leading,knownT66middle,knownT66order,knownT67leading,knownT67middle,knownT67order,knownT68leading,knownT68middle,knownT68order,knownT69leading,knownT69middle,knownT69order,knownT70leading,knownT70middle,knownT70order,knownT71leading,knownT71middle,knownT71order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order,knownB27leading,knownB27middle,knownB27order,knownB28leading,knownB28middle,knownB28order,knownB29leading,knownB29middle,knownB29order,knownB30leading,knownB30middle,knownB30order,knownB31leading,knownB31middle,knownB31order,knownB32leading,knownB32middle,knownB32order,knownB33leading,knownB33middle,knownB33order,knownB34leading,knownB34middle,knownB34order,knownB35leading,knownB35middle,knownB35order,knownB36leading,knownB36middle,knownB36order,knownB37leading,knownB37middle,knownB37order,knownB38leading,knownB38middle,knownB38order,knownB39leading,knownB39middle,knownB39order,knownB40leading,knownB40middle,knownB40order,knownB41leading,knownB41middle,knownB41order,knownB42leading,knownB42middle,knownB42order,knownB43leading,knownB43middle,knownB43order,knownB44leading,knownB44middle,knownB44order,knownB45leading,knownB45middle,knownB45order,knownB46leading,knownB46middle,knownB46order,knownB47leading,knownB47middle,knownB47order,knownB48leading,knownB48middle,knownB48order,knownB49leading,knownB49middle,knownB49order,knownB50leading,knownB50middle,knownB50order,knownB51leading,knownB51middle,knownB51order,knownB52leading,knownB52middle,knownB52order,knownB53leading,knownB53middle,knownB53order,knownB54leading,knownB54middle,knownB54order,knownB55leading,knownB55middle,knownB55order,knownB56leading,knownB56middle,knownB56order,knownB57leading,knownB57middle,knownB57order,knownB58leading,knownB58middle,knownB58order,knownB59leading,knownB59middle,knownB59order,knownB60leading,knownB60middle,knownB60order,knownB61leading,knownB61middle,knownB61order,knownB62leading,knownB62middle,knownB62order,knownB63leading,knownB63middle,knownB63order,knownB64leading,knownB64middle,knownB64order,knownB65leading,knownB65middle,knownB65order,knownB66leading,knownB66middle,knownB66order,knownB67leading,knownB67middle,knownB67order,knownB68leading,knownB68middle,knownB68order,knownB69leading,knownB69middle,knownB69order] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3

end Merged_BetaKernelPositiveModel3Wide761
