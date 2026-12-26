import ProximityPrize.SubmissionLower.QuartzPlans0
import ProximityPrize.SubmissionLower.QuartzPlans1
import ProximityPrize.SubmissionLower.QuartzPlans2
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71.Pressure.Deck.Adjust.Round
theorem QuartzCase0 {v : Profile} (hc : v.Condition) (hs : v.ordinary) (h : ¬Covered v false)
    (h5 : Row.Holds ⟨416745,0,-216720,-173006,-240084,320565,16858,-65964,44014954474⟩ v)
    : False := by
  have b := base v hc
  have t := ordinary_row v hs
  rcases miss10 hc h with h10 | h10 | h10 | h10
  · rcases miss2 hc h with h2 | h2 | h2 | h2
    · exact step4 hc b.h7 1650909 t 7507879 h10 56 h2 145
    · rcases miss12 hc h with h12 | h12 | h12 | h12
      · rcases miss7 hc h with h7 | h7 | h7 | h7
        · rcases miss4 hc h with h4 | h4 | h4 | h4
          · rcases miss15 hc h with h15 | h15 | h15 | h15
            · exact step4 hc t 8333333 h2 88672 h4 51 h15 128
            · exact step4 hc t 83333334 h7 1777 h4 384 h15 879878
            · exact step3 hc h2 628461 h7 3 h15 19226
            · exact step1 hc h15 1
          · exact step4 hc t 8333333 h10 32 h7 168 h4 190072
          · exact step2 hc h2 67 h4 1
          · exact step3 hc t 2 h2 1 h4 1
        · rcases miss32 hc h with h32 | h32 | h32 | h32
          · rcases miss56 hc h with h56 | h56 | h56 | h56
            · rcases miss13 hc h with h13 | h13 | h13 | h13
              · rcases miss14 hc h with h14 | h14 | h14 | h14
                · exact step4 hc t 833333333 h7 17098467 h13 7183 h14 11439
                · exact step4 hc t 333333333 h56 3491 h13 2950 h14 7846012
                · exact step3 hc h5 1 h7 116524 h14 2940
                · exact step2 hc h2 1 h14 1
              · exact step4 hc t 83333333 h10 192 h56 1096 h13 4266859
              · exact step2 hc h2 61 h13 1
              · exact step2 hc t 1 h13 1
            · exact step4 hc t 8333333 h10 35 h32 108 h56 462069
            · exact step2 hc h2 63 h56 1
            · exact step2 hc t 1 h56 1
          · rcases miss31 hc h with h31 | h31 | h31 | h31
            · rcases miss68 hc h with h68 | h68 | h68 | h68
              · exact step4 hc t 33333333 h10 316 h32 939975 h68 319
              · exact step4 hc t 3333333 h10 30 h31 41 h68 79292
              · exact step4 hc t 3333333 h32 622081 h31 49 h68 15912
              · exact step3 hc t 1 h2 1 h68 1
            · rcases miss68 hc h with h68 | h68 | h68 | h68
              · exact step4 hc t 8333333 h10 62 h31 371170 h68 83
              · rcases miss51 hc h with h51 | h51 | h51 | h51
                · exact step5 hc t 8333333 h10 35 h12 9 h68 563623 h51 100
                · exact step4 hc t 33333333 h12 585 h68 1914629 h51 1958737
                · exact step1 hc h51 1
                · exact step2 hc h32 1 h51 1
              · exact step4 hc t 8333333 h12 147 h31 1141686 h68 14388
              · exact step3 hc t 1 h2 1 h68 1
            · exact step2 hc h32 101 h31 5
            · exact step1 hc h31 1
          · exact step4 hc h5 1 h2 400 h7 137931 h32 9208
          · exact step2 hc h2 1 h32 1
        · exact step2 hc h2 35 h7 1
        · exact step2 hc h2 1 h7 1
      · rcases miss54 hc h with h54 | h54 | h54 | h54
        · rcases miss51 hc h with h51 | h51 | h51 | h51
          · exact step3 hc t 8333333 h12 1469278 h51 117
          · exact step4 hc t 33333333 h12 3498526 h54 387 h51 1959563
          · exact step1 hc h51 1
          · exact step2 hc h2 1 h51 1
        · exact step4 hc b.h12 52 t 83333 h5 1 h54 12431
        · exact step3 hc b.h6 1 h2 45 h54 1
        · exact step1 hc h54 1
      · exact step2 hc h2 32 h12 1
      · exact step2 hc h2 1 h12 1
    · exact step3 hc b.h7 28332 h10 1 h2 25
    · exact step2 hc t 1 h2 1
  · rcases miss54 hc h with h54 | h54 | h54 | h54
    · rcases miss56 hc h with h56 | h56 | h56 | h56
      · rcases miss11 hc h with h11 | h11 | h11 | h11
        · exact step4 hc t 166666667 h10 8799242 h56 2209 h11 356
        · rcases miss69 hc h with h69 | h69 | h69 | h69
          · exact step4 hc t 3333333333 h56 5413 h11 67650242 h69 64164
          · exact step3 hc t 16666667 h56 223 h69 1534065
          · exact step4 hc t 83333333 h56 1159 h11 5432458 h69 130558
          · exact step1 hc h69 1
        · exact step3 hc h5 1 h10 23442 h11 177
        · exact step2 hc h10 1 h11 1
      · rcases miss12 hc h with h12 | h12 | h12 | h12
        · rcases miss31 hc h with h31 | h31 | h31 | h31
          · rcases miss32 hc h with h32 | h32 | h32 | h32
            · rcases miss120 hc h with h120 | h120 | h120 | h120
              · exact step3 hc t 333333333 h56 28508462 h120 4423
              · rcases miss69 hc h with h69 | h69 | h69 | h69
                · exact step4 hc t 166666667 h32 163 h120 4238524 h69 3306
                · exact step3 hc t 8333333 h32 123 h69 780357
                · exact step4 hc t 333333333 h32 4647 h120 29522281 h69 545863
                · exact step3 hc b.h11 1 h10 1 h69 1
              · exact step4 hc t 83333333 h56 7429895 h32 1162 h120 172702
              · exact step3 hc b.h6 1 h56 1 h120 1
            · rcases miss68 hc h with h68 | h68 | h68 | h68
              · rcases miss120 hc h with h120 | h120 | h120 | h120
                · exact step3 hc t 333333333 h56 28508462 h120 4423
                · rcases miss69 hc h with h69 | h69 | h69 | h69
                  · exact step4 hc t 333333333 h68 279 h120 8600682 h69 6586
                  · exact step3 hc t 83333 h68 1 h69 7973
                  · exact step4 hc t 833333334 h68 9444 h120 75251531 h69 1293621
                  · exact step1 hc h69 1
                · exact step4 hc t 83333333 h32 15112492 h68 961 h120 1620984
                · exact step3 hc b.h6 1 h56 1 h120 1
              · exact step3 hc t 16666667 h31 241 h68 1728669
              · exact step4 hc t 3333333 h31 49 h32 622081 h68 15912
              · exact step3 hc b.h6 1 h32 1 h68 1
            · exact step4 hc t 833333 h56 76975 h31 12 h32 715
            · exact step2 hc b.h6 1 h32 1
          · rcases miss68 hc h with h68 | h68 | h68 | h68
            · exact step3 hc t 1666667 h31 206201 h68 19
            · rcases miss51 hc h with h51 | h51 | h51 | h51
              · exact step3 hc t 33333333 h68 3496005 h51 461
              · exact step4 hc t 33333333 h12 585 h68 1914629 h51 1958737
              · exact step3 hc b.h6 50 h10 17 h51 1
              · exact step3 hc b.h6 5 h10 2 h51 1
            · exact step4 hc t 8333333 h12 147 h31 1141686 h68 14388
            · exact step2 hc b.h6 1 h68 1
          · exact step3 hc h5 1 h56 291930 h31 13626
          · exact step3 hc b.h6 1 h56 1 h31 1
        · rcases miss51 hc h with h51 | h51 | h51 | h51
          · exact step3 hc t 8333333 h12 1469278 h51 117
          · exact step4 hc t 33333333 h54 387 h12 3498526 h51 1959563
          · exact step3 hc b.h6 50 h10 17 h51 1
          · exact step3 hc b.h6 5 h10 2 h51 1
        · exact step3 hc h5 1 h10 24313 h12 459
        · exact step2 hc h56 1 h12 1
      · exact step3 hc h5 1 h10 24203 h56 282
      · exact step3 hc b.h11 2 h10 1 h56 1
    · exact step4 hc b.h12 52 t 83333 h5 1 h54 12431
    · exact step3 hc h5 1 h10 32750 h54 561
    · exact step1 hc h54 1
  · exact step3 hc b.h6 2222 b.h7 6667 h10 1
  · exact step3 hc b.h7 2 b.h8 1 h10 1
theorem cover_ordinary {v : Profile} (hc : v.Condition) (hs : v.ordinary) : Covered v false := by
  by_contra h
  have b := base v hc
  have t := ordinary_row v hs
  rcases miss5 hc h with h5 | h5 | h5 | h5
  · exact QuartzCase0 hc hs h h5
  · exact edge3 hc b.h12 33 t 2164 h5 2164
  · exact step4 hc b.h6 582 b.h7 1509 b.h8 79 h5 1
  · exact step4 hc b.h7 1 b.h8 1 b.h11 1 h5 1
theorem cover_balanced {v : Profile} (hc : v.Condition) (hs : v.balanced) : Covered v false := by
  by_contra h
  have b := base v hc
  have t := balanced_row v hs
  rcases miss12 hc h with h12 | h12 | h12 | h12
  · exact step2 hc t 2000000 h12 21
  · exact step3 hc b.h12 147 t 100000 h12 1684
  · exact step4 hc b.h6 3557 b.h7 10000 t 224 h12 3
  · exact step4 hc b.h8 1 b.h11 1 t 2 h12 1
theorem QuartzCase2 {v : Profile} (hc : v.Condition) (hs : v.cubic) (h : ¬Covered v false)
    (h17 : Row.Holds ⟨661116,0,-232275,-171456,-262982,366750,16393,-51539,46513424819⟩ v)
    (h46 : Row.Holds ⟨792000,0,-100608,100540,-42464,125860,-19771,-11960,12994000552⟩ v)
    (h42 : Row.Holds ⟨75,0,0,25,-1,-1,-2,-13,-1197936⟩ v)
    : False := by
  have b := base v hc
  have t := cubic_row v hs
  rcases miss34 hc h with h34 | h34 | h34 | h34
  · rcases miss47 hc h with h47 | h47 | h47 | h47
    · rcases miss143 hc h with h143 | h143 | h143 | h143
      · rcases miss86 hc h with h86 | h86 | h86 | h86
        · rcases miss136 hc h with h136 | h136 | h136 | h136
          · exact edge3 hc t 17031769561 h86 186028 h136 250603
          · exact edge4 hc t 151631132 h47 1555 h86 206 h136 3860186
          · rcases miss114 hc h with h114 | h114 | h114 | h114
            · exact edge4 hc t 42790157 h86 463 h136 3756 h114 634
            · rcases miss139 hc h with h139 | h139 | h139 | h139
              · exact edge5 hc t 3035565135 h86 3969 h136 1191645 h114 82785062 h139 30957
              · exact edge5 hc t 303277326 h47 3111 h86 411 h136 1501 h139 7721335
              · exact edge5 hc t 75967623 h47 779 h86 100 h114 2075597 h139 29603
              · exact step1 hc h139 1
            · rcases miss138 hc h with h138 | h138 | h138 | h138
              · exact edge4 hc t 827877716 h86 7821 h114 136358 h138 14533
              · exact edge5 hc t 158458029 h47 1603 h86 109 h114 15595 h138 4507013
              · exact edge4 hc t 827794854 h143 14527 h86 7839 h138 175125
              · exact step2 hc h42 1 h138 1
            · exact step1 hc h114 1
          · exact step1 hc h136 1
        · rcases miss131 hc h with h131 | h131 | h131 | h131
          · exact edge3 hc t 6826130511 h86 231630370 h131 84169
          · exact edge4 hc t 163110259 h47 1651 h86 1006728 h131 3878653
          · rcases miss136 hc h with h136 | h136 | h136 | h136
            · rcases miss132 hc h with h132 | h132 | h132 | h132
              · exact edge4 hc t 851681626 h131 35738 h136 12523 h132 9252
              · exact edge4 hc t 68359976 h131 11217 h136 842 h132 2326153
              · exact edge4 hc t 682912463 h86 23192923 h136 8418 h132 26475
              · exact step2 hc h86 1 h132 1
            · exact edge5 hc t 163120491 h47 1651 h86 1006976 h131 1845 h136 3879130
            · rcases miss114 hc h with h114 | h114 | h114 | h114
              · exact edge4 hc t 1367479 h86 46021 h136 114 h114 17
              · rcases miss139 hc h with h139 | h139 | h139 | h139
                · exact edge5 hc t 325729544 h86 1943239 h136 120736 h114 8317556 h139 3279
                · exact edge5 hc t 163127693 h47 1651 h86 1007151 h136 1257 h139 3879466
                · exact edge5 hc t 163078675 h47 1651 h86 976590 h114 4170904 h139 59974
                · exact step1 hc h139 1
              · rcases miss138 hc h with h138 | h138 | h138 | h138
                · exact edge4 hc t 61550239781 h86 1847288241 h114 9150806 h138 925627
                · exact edge5 hc t 82275399 h47 827 h86 266250 h114 7931 h138 2259332
                · exact edge4 hc t 1232137697 h143 18517 h86 37059794 h138 235233
                · exact step2 hc h42 1 h138 1
              · exact step1 hc h114 1
            · exact step1 hc h136 1
          · exact step1 hc h131 1
        · exact edge4 hc t 731180741 h42 21316264 h143 8986 h86 209107
        · exact step2 hc h42 1 h86 1
      · exact edge4 hc t 3164070809 h46 2156 h47 32057 h143 89799195
      · exact edge5 hc t 773969805 h17 3864 h42 23155644 h34 5454 h143 232021
      · exact step2 hc h42 1 h143 1
    · rcases miss162 hc h with h162 | h162 | h162 | h162
      · exact edge4 hc t 31094036 h46 35 h47 811639 h162 315
      · exact edge4 hc t 15451146 h17 73 h34 113 h162 429674
      · exact edge5 hc t 78621515 h17 299 h34 629 h47 2109140 h162 8013
      · exact step1 hc h162 1
    · exact edge5 hc t 154476540 h17 783 h42 4605375 h34 1081 h47 40221
    · exact step1 hc h47 1
  · rcases miss147 hc h with h147 | h147 | h147 | h147
    · exact edge4 hc t 812962466 h46 353 h34 23648074 h147 8023
    · rcases miss167 hc h with h167 | h167 | h167 | h167
      · exact edge4 hc t 759399950 h17 3152 h147 21656755 h167 5946
      · exact edge4 hc t 160347140 h17 1877 h46 191 h167 3607673
      · exact edge5 hc t 150077115 h17 1848 h46 207 h147 3739835 h167 57339
      · exact step1 hc h167 1
    · rcases miss162 hc h with h162 | h162 | h162 | h162
      · exact edge5 hc t 813402199 h46 354 h34 23694154 h147 160294 h162 8129
      · exact edge5 hc t 749626908 h17 9241 h46 1027 h147 242555 h162 18647232
      · exact edge5 hc t 157911866 h17 1896 h46 135 h34 4184401 h162 32176
      · exact step1 hc h162 1
    · exact step1 hc h147 1
  · exact edge5 hc t 74736356 h17 926 h46 97 h42 1988120 h34 8821
  · exact step2 hc h42 1 h34 1
theorem QuartzCase3 {v : Profile} (hc : v.Condition) (hs : v.cubic) (h : ¬Covered v false)
    (h17 : Row.Holds ⟨87,0,0,21,-6,-1,5,-11,-1100505⟩ v)
    (h29 : Row.Holds ⟨175233,0,-248534,-186548,-277191,388206,17345,-53327,50092315346⟩ v)
    (h45 : Row.Holds ⟨792000,0,-100608,100540,-42464,125860,-19064,-11960,12993697270⟩ v)
    (h42 : Row.Holds ⟨75,0,0,25,-1,-1,-2,-13,-1197936⟩ v)
    (h36 : Row.Holds ⟨244626,0,-261366,-195142,-293104,409542,14119,-55078,52639687032⟩ v)
    : False := by
  have b := base v hc
  have t := cubic_row v hs
  rcases miss34 hc h with h34 | h34 | h34 | h34
  · rcases miss47 hc h with h47 | h47 | h47 | h47
    · rcases miss143 hc h with h143 | h143 | h143 | h143
      · rcases miss86 hc h with h86 | h86 | h86 | h86
        · rcases miss136 hc h with h136 | h136 | h136 | h136
          · exact edge3 hc t 17031769561 h86 186028 h136 250603
          · exact edge4 hc t 151631132 h47 1555 h86 206 h136 3860186
          · rcases miss114 hc h with h114 | h114 | h114 | h114
            · exact edge4 hc t 42790157 h86 463 h136 3756 h114 634
            · rcases miss139 hc h with h139 | h139 | h139 | h139
              · exact edge5 hc t 3035565135 h86 3969 h136 1191645 h114 82785062 h139 30957
              · exact edge5 hc t 303277326 h47 3111 h86 411 h136 1501 h139 7721335
              · exact edge5 hc t 75967623 h47 779 h86 100 h114 2075597 h139 29603
              · exact step2 hc h114 1 h139 1
            · rcases miss138 hc h with h138 | h138 | h138 | h138
              · exact edge4 hc t 827877716 h86 7821 h114 136358 h138 14533
              · exact edge5 hc t 158458029 h47 1603 h86 109 h114 15595 h138 4507013
              · exact edge4 hc t 827794854 h143 14527 h86 7839 h138 175125
              · exact step2 hc h42 1 h138 1
            · exact step2 hc h42 1 h114 1
          · exact step2 hc h42 1 h136 1
        · rcases miss131 hc h with h131 | h131 | h131 | h131
          · exact edge3 hc t 6826130511 h86 231630370 h131 84169
          · exact edge4 hc t 163110259 h47 1651 h86 1006728 h131 3878653
          · rcases miss136 hc h with h136 | h136 | h136 | h136
            · rcases miss132 hc h with h132 | h132 | h132 | h132
              · exact edge4 hc t 851681626 h131 35738 h136 12523 h132 9252
              · exact edge4 hc t 68359976 h131 11217 h136 842 h132 2326153
              · exact edge4 hc t 682912463 h86 23192923 h136 8418 h132 26475
              · exact step2 hc h86 1 h132 1
            · exact edge5 hc t 163120491 h47 1651 h86 1006976 h131 1845 h136 3879130
            · rcases miss114 hc h with h114 | h114 | h114 | h114
              · exact edge4 hc t 1367479 h86 46021 h136 114 h114 17
              · rcases miss139 hc h with h139 | h139 | h139 | h139
                · exact edge5 hc t 325729544 h86 1943239 h136 120736 h114 8317556 h139 3279
                · exact edge5 hc t 163127693 h47 1651 h86 1007151 h136 1257 h139 3879466
                · exact edge5 hc t 163078675 h47 1651 h86 976590 h114 4170904 h139 59974
                · exact step2 hc h114 1 h139 1
              · rcases miss138 hc h with h138 | h138 | h138 | h138
                · exact edge4 hc t 61550239781 h86 1847288241 h114 9150806 h138 925627
                · exact edge5 hc t 82275399 h47 827 h86 266250 h114 7931 h138 2259332
                · exact edge4 hc t 1232137697 h143 18517 h86 37059794 h138 235233
                · exact step2 hc h42 1 h138 1
              · exact step2 hc h42 1 h114 1
            · exact step2 hc h42 1 h136 1
          · exact step2 hc h42 1 h131 1
        · exact edge4 hc t 731180741 h42 21316264 h143 8986 h86 209107
        · exact step2 hc h42 1 h86 1
      · exact edge4 hc t 3164070809 h45 2156 h47 32057 h143 89799195
      · exact edge4 hc t 732906090 h42 21445291 h34 9046 h143 220152
      · exact step2 hc h42 1 h143 1
    · rcases miss162 hc h with h162 | h162 | h162 | h162
      · exact edge4 hc t 31094036 h45 35 h47 811639 h162 315
      · exact edge4 hc t 316392199 h36 1995 h34 1546 h162 9207300
      · exact edge4 hc t 753144787 h34 9068 h47 19861604 h162 79156
      · exact step2 hc h42 1 h162 1
    · exact edge4 hc t 146179621 h42 4260447 h34 1809 h47 38139
    · exact step2 hc h42 1 h47 1
  · rcases miss162 hc h with h162 | h162 | h162 | h162
    · rcases miss131 hc h with h131 | h131 | h131 | h131
      · exact edge4 hc t 39560620 h45 27 h34 1122837 h131 398
      · exact edge4 hc t 31094036 h45 35 h162 315 h131 811639
      · exact edge5 hc t 81494057 h45 36 h34 2379723 h162 813 h131 22825
      · exact step2 hc h42 1 h131 1
    · exact edge4 hc t 792877362 h45 472 h36 8509 h162 22755153
    · rcases miss43 hc h with h43 | h43 | h43 | h43
      · exact edge5 hc t 814931034 h45 362 h34 23788234 h162 153489 h43 8076
      · exact edge5 hc t 79506891 h45 49 h36 851 h162 17838 h43 2290499
      · exact edge5 hc t 84314680 h45 2 h36 878 h34 2566980 h43 3489
      · exact step2 hc h42 1 h43 1
    · exact step2 hc h42 1 h162 1
  · rcases miss19 hc h with h19 | h19 | h19 | h19
    · exact edge5 hc t 15064948 h45 21 h42 387690 h34 1767 h19 185
    · exact edge5 hc t 316213567 h45 72 h36 3447 h34 104514 h19 12551025
    · exact edge5 hc b.h7 90283 t 3605265 h17 148275 h29 37 h19 6588
    · exact step2 hc h17 1 h19 1
  · exact step2 hc h42 1 h34 1
theorem QuartzCase4 {v : Profile} (hc : v.Condition) (hs : v.cubic) (h : ¬Covered v false)
    (h45 : Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1100491⟩ v)
    (h36 : Row.Holds ⟨244626,0,-261366,-195142,-293104,409542,14119,-55078,52639687032⟩ v)
    (h34 : Row.Holds ⟨765396,0,-250176,-167068,-269681,388338,15255,-50201,49571325446⟩ v)
    : False := by
  have b := base v hc
  have t := cubic_row v hs
  rcases miss47 hc h with h47 | h47 | h47 | h47
  · rcases miss143 hc h with h143 | h143 | h143 | h143
    · rcases miss77 hc h with h77 | h77 | h77 | h77
      · exact edge3 hc t 8515673060 h47 126091 h77 92446
      · rcases miss131 hc h with h131 | h131 | h131 | h131
        · exact edge3 hc t 682613051 h77 23163037 h131 8417
        · exact edge4 hc t 163110259 h47 1651 h77 1006728 h131 3878653
        · rcases miss136 hc h with h136 | h136 | h136 | h136
          · exact edge4 hc t 6829776988 h77 231994345 h131 414550 h136 84181
          · exact edge5 hc t 163130611 h47 1651 h77 1007221 h131 1834 h136 3879602
          · rcases miss114 hc h with h114 | h114 | h114 | h114
            · exact edge4 hc t 1367479 h77 46021 h136 114 h114 17
            · rcases miss139 hc h with h139 | h139 | h139 | h139
              · exact edge5 hc t 325729544 h77 1943239 h136 120736 h114 8317556 h139 3279
              · exact edge5 hc t 163127693 h47 1651 h77 1007151 h136 1257 h139 3879466
              · exact edge5 hc t 163078675 h47 1651 h77 976590 h114 4170904 h139 59974
              · exact step2 hc h114 1 h139 1
            · rcases miss138 hc h with h138 | h138 | h138 | h138
              · exact edge4 hc t 2462009591 h77 73891530 h114 366032 h138 37025
              · exact edge5 hc t 82275399 h47 827 h77 266250 h114 7931 h138 2259332
              · exact edge4 hc t 1232137697 h143 18517 h77 37059794 h138 235233
              · exact step1 hc h138 1
            · exact step1 hc h114 1
          · exact step1 hc h136 1
        · exact step1 hc h131 1
      · rcases miss140 hc h with h140 | h140 | h140 | h140
        · rcases miss96 hc h with h96 | h96 | h96 | h96
          · exact edge4 hc t 604443627 h45 18372284 h77 80666 h96 9176
          · rcases miss136 hc h with h136 | h136 | h136 | h136
            · rcases miss132 hc h with h132 | h132 | h132 | h132
              · exact edge4 hc t 425841702 h77 11740 h136 6262 h132 4625
              · exact edge4 hc t 341492704 h77 37040 h136 4209 h132 11600102
              · exact edge5 hc t 346917048 h45 1779247 h96 8040995 h136 3317 h132 51054
              · exact step2 hc h45 1 h132 1
            · exact edge5 hc t 163119223 h45 1006945 h47 1651 h77 1212 h136 3879071
            · rcases miss139 hc h with h139 | h139 | h139 | h139
              · exact edge5 hc t 346817570 h45 1777227 h96 8036714 h136 54849 h139 3317
              · exact edge5 hc t 163127693 h45 1007151 h47 1651 h136 1257 h139 3879466
              · exact edge4 hc t 799468868 h140 9121 h96 19917098 h139 213671
              · exact step2 hc h96 1 h139 1
            · exact step2 hc h96 1 h136 1
          · rcases miss114 hc h with h114 | h114 | h114 | h114
            · exact edge4 hc t 136796299 h45 4606896 h96 13809 h114 1701
            · exact edge4 hc t 752981873 h96 464723 h140 9014 h114 21250832
            · rcases miss110 hc h with h110 | h110 | h110 | h110
              · exact edge4 hc t 68373842 h45 2301747 h114 5415 h110 856
              · exact edge5 hc t 7853866646 h47 28774 h114 2816348 h143 58465 h110 229371474
              · rcases miss107 hc h with h107 | h107 | h107 | h107
                · exact edge4 hc t 1350149 h45 46218 h110 116 h107 17
                · exact edge4 hc t 769444364 h110 297861 h143 9034 h107 20863993
                · exact edge4 hc t 615412248 h45 18463809 h140 9256 h107 81113
                · exact step1 hc h107 1
              · exact step1 hc h110 1
            · exact step1 hc h114 1
          · exact step1 hc h96 1
        · exact edge5 hc t 821792661 h45 2644991 h47 8266 h77 89837 h140 22541952
        · exact edge4 hc t 1232561372 h45 37102437 h143 18519 h140 234798
        · exact step1 hc h140 1
      · exact step2 hc h45 1 h77 1
    · exact edge4 hc t 3284477298 h45 10530897 h47 33059 h143 90023875
    · exact edge4 hc t 3083043767 h45 92965662 h34 46599 h143 569537
    · exact step1 hc h143 1
  · rcases miss162 hc h with h162 | h162 | h162 | h162
    · exact edge4 hc t 82647182 h45 422120 h47 2041941 h162 828
    · exact edge4 hc t 316392199 h36 1995 h34 1546 h162 9207300
    · exact edge4 hc t 753144787 h34 9068 h47 19861604 h162 79156
    · exact step1 hc h162 1
  · exact edge4 hc t 246387659 h45 7411501 h34 3727 h47 39594
  · exact step1 hc h47 1
end Quartz71.Pressure.Deck.Adjust.Round
end
