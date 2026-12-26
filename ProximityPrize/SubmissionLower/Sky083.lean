import ProximityPrize.SubmissionLower.Sky082
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71.Pressure.Deck.Adjust.Round
theorem QuartzCase5 {v : Profile} (hc : v.Condition) (hs : v.cubic) (h : ¬Covered v false)
    (h17 : Row.Holds ⟨87,0,0,21,-6,-1,5,-11,-1100505⟩ v)
    (h44 : Row.Holds ⟨762621,0,-95085,97530,-39881,118755,-20359,-11127,12137210317⟩ v)
    (h29 : Row.Holds ⟨175233,0,-248534,-186548,-277191,388206,17345,-53327,50092315346⟩ v)
    (h40 : Row.Holds ⟨742317,0,-260064,-194196,-293120,409248,15438,-62482,52270282915⟩ v)
    : False := by
  have b := base v hc
  have t := cubic_row v hs
  rcases miss45 hc h with h45 | h45 | h45 | h45
  · rcases miss42 hc h with h42 | h42 | h42 | h42
    · rcases miss77 hc h with h77 | h77 | h77 | h77
      · exact edge3 hc t 87299115 h42 1279 h77 916
      · rcases miss131 hc h with h131 | h131 | h131 | h131
        · exact edge3 hc t 682613051 h77 23163037 h131 8417
        · exact edge4 hc t 82909487 h42 834 h77 435805 h131 1980328
        · exact edge4 hc t 2776708761 h42 34273 h77 91706988 h131 354240
        · exact step1 hc h131 1
      · rcases miss193 hc h with h193 | h193 | h193 | h193
        · exact edge4 hc t 174571434 h42 2559 h77 12921 h193 1843
        · exact edge4 hc t 277569215 h42 3427 h77 41854 h193 9160608
        · rcases miss86 hc h with h86 | h86 | h86 | h86
          · exact edge4 hc t 872835911 h42 12793 h193 80685 h86 9217
          · exact edge4 hc t 6937786815 h42 85669 h193 608334 h86 228871931
          · rcases miss133 hc h with h133 | h133 | h133 | h133
            · exact edge4 hc t 436360269 h42 6393 h86 41048 h133 4619
            · exact edge4 hc t 69452878 h42 857 h86 6197 h133 2296164
            · exact edge4 hc t 872638603 h45 9251 h42 12783 h133 81362
            · exact step3 hc t 3 h17 1 h133 1
          · exact step3 hc t 3 h17 1 h86 1
        · exact step3 hc t 3 h17 1 h193 1
      · exact step1 hc h77 1
    · rcases miss36 hc h with h36 | h36 | h36 | h36
      · exact QuartzCase3 hc hs h h17 h29 h45 h42 h36
      · rcases miss43 hc h with h43 | h43 | h43 | h43
        · rcases miss47 hc h with h47 | h47 | h47 | h47
          · rcases miss131 hc h with h131 | h131 | h131 | h131
            · exact edge4 hc t 305153463 h45 408 h36 8387654 h131 3095
            · exact edge4 hc t 303262263 h45 411 h47 3111 h131 7720373
            · exact edge5 hc t 305740049 h45 412 h36 8430167 h47 3115 h131 69306
            · exact step2 hc h42 1 h131 1
          · rcases miss162 hc h with h162 | h162 | h162 | h162
            · exact edge4 hc t 31094036 h45 35 h47 811639 h162 315
            · exact edge4 hc t 7680656298 h45 7643 h43 78459 h162 210677730
            · exact edge5 hc t 1556649649 h45 1755 h43 15647 h47 40690957 h162 124433
            · exact step2 hc h42 1 h162 1
          · exact edge5 hc t 78615971 h45 89 h36 2230484 h43 784 h47 17566
          · exact step2 hc h42 1 h47 1
        · rcases miss37 hc h with h37 | h37 | h37 | h37
          · rcases miss27 hc h with h27 | h27 | h27 | h27
            · rcases miss167 hc h with h167 | h167 | h167 | h167
              · exact edge3 hc t 721983294 h43 20530283 h167 8796
              · exact edge4 hc t 81130524 h45 88 h27 777 h167 1978759
              · exact edge5 hc t 754627430 h45 962 h43 20463568 h27 7641 h167 272221
              · exact step2 hc h43 1 h167 1
            · exact edge4 hc t 82035283 h45 81 h37 790 h27 1972941
            · rcases miss90 hc h with h90 | h90 | h90 | h90
              · exact edge5 hc t 755205102 h45 966 h43 20513183 h27 217044 h90 7691
              · exact edge5 hc t 32853514 h45 33 h37 316 h27 3362 h90 791705
              · exact edge5 hc t 163917612 h45 153 h43 4210103 h37 1582 h90 35383
              · exact step2 hc h42 1 h90 1
            · exact step2 hc h43 1 h27 1
          · rcases miss90 hc h with h90 | h90 | h90 | h90
            · exact edge4 hc t 1443284757 h45 1050 h37 50611924 h90 15579
            · exact edge4 hc t 15941791 h40 166 h45 23 h90 352815
            · exact edge5 hc t 307294807 h40 3367 h45 278 h37 9357871 h90 65843
            · exact step2 hc h42 1 h90 1
          · exact edge5 hc t 159222581 h40 1665 h45 217 h43 3760144 h37 15339
          · exact step3 hc b.h11 1 h43 1 h37 1
        · exact edge5 hc t 161739781 h40 1663 h45 234 h36 3933098 h43 10011
        · exact step2 hc h42 1 h43 1
      · exact edge5 hc t 83410142 h17 3130844 h29 913 h45 22 h36 41226
      · exact step1 hc h36 1
    · exact edge5 hc b.h7 107361 t 8477692 h17 324634 h29 92 h42 2484
    · exact step2 hc t 1 h42 1
  · rcases miss36 hc h with h36 | h36 | h36 | h36
    · rcases miss34 hc h with h34 | h34 | h34 | h34
      · exact QuartzCase4 hc hs h h45 h36 h34
      · rcases miss47 hc h with h47 | h47 | h47 | h47
        · exact edge4 hc t 3284477298 h45 10530897 h34 90023875 h47 33059
        · rcases miss162 hc h with h162 | h162 | h162 | h162
          · exact edge4 hc t 82647182 h45 422120 h47 2041941 h162 828
          · exact edge4 hc t 819675380 h45 2246865 h36 8742 h162 22872401
          · rcases miss43 hc h with h43 | h43 | h43 | h43
            · exact edge5 hc t 1670829527 h45 3498276 h34 47705100 h162 311665 h43 16487
            · exact edge5 hc t 3290970 h45 9273 h36 35 h162 721 h43 92110
            · exact edge5 hc t 84432349 h45 9767 h36 879 h34 2567558 h43 3492
            · exact step1 hc h43 1
          · exact step1 hc h162 1
        · exact edge5 hc t 338292134 h45 48960 h36 3517 h34 10300543 h47 37012
        · exact step1 hc h47 1
      · rcases miss19 hc h with h19 | h19 | h19 | h19
        · exact edge5 hc t 16415079 h17 474493 h45 98777 h34 4848 h19 197
        · exact edge5 hc t 160139347 h45 170442 h36 1741 h34 52393 h19 6287838
        · exact edge5 hc b.h7 90283 t 3605265 h17 148275 h29 37 h19 6588
        · exact step2 hc h17 1 h19 1
      · exact step1 hc h34 1
    · rcases miss47 hc h with h47 | h47 | h47 | h47
      · rcases miss131 hc h with h131 | h131 | h131 | h131
        · exact edge4 hc t 327920942 h45 1995583 h36 8427564 h131 3283
        · exact edge4 hc t 163110259 h45 1006728 h47 1651 h131 3878653
        · exact edge5 hc t 821850984 h45 5037197 h36 21178701 h47 8266 h131 177779
        · exact step2 hc h17 1 h131 1
      · rcases miss37 hc h with h37 | h37 | h37 | h37
        · rcases miss43 hc h with h43 | h43 | h43 | h43
          · rcases miss162 hc h with h162 | h162 | h162 | h162
            · exact edge4 hc t 82647182 h45 422120 h47 2041941 h162 828
            · exact edge4 hc t 8111311328 h45 37046433 h43 81998 h162 211849771
            · exact edge5 hc t 82794053 h45 425733 h47 2047937 h43 823 h162 6732
            · exact step2 hc t 1 h162 1
          · rcases miss27 hc h with h27 | h27 | h27 | h27
            · rcases miss167 hc h with h167 | h167 | h167 | h167
              · exact edge3 hc t 721983294 h43 20530283 h167 8796
              · exact edge4 hc t 344336161 h45 1722192 h27 3269 h167 7953250
              · exact edge5 hc t 1617230166 h45 9430031 h43 41149038 h27 16159 h167 559772
              · exact step2 hc h43 1 h167 1
            · exact edge4 hc t 16398349 h44 17 h37 158 h27 394146
            · rcases miss90 hc h with h90 | h90 | h90 | h90
              · exact edge5 hc t 161881131 h45 946548 h43 4125163 h27 44623 h90 1627
              · exact edge5 hc t 34796594 h45 158700 h37 331 h27 3516 h90 796283
              · exact edge5 hc t 864853873 h45 3698406 h37 8266 h43 21163495 h90 180564
              · exact step2 hc h43 1 h90 1
            · exact step2 hc h43 1 h27 1
          · exact edge5 hc t 8842844 h45 41526 h36 221298 h37 83 h43 582
          · exact step2 hc t 1 h43 1
        · rcases miss90 hc h with h90 | h90 | h90 | h90
          · exact edge4 hc t 75090657 h45 256646 h37 2537869 h90 803
          · exact edge4 hc t 79647614 h44 118 h40 831 h90 1760922
          · exact edge5 hc t 809188467 h40 8766 h45 3426526 h37 23408951 h90 167161
          · exact step2 hc t 1 h90 1
        · rcases miss43 hc h with h43 | h43 | h43 | h43
          · exact edge5 hc t 83316189 h45 422567 h36 2229358 h37 7867 h43 824
          · exact edge5 hc t 171996736 h40 1773 h45 1068504 h37 15728 h43 3763641
          · exact edge5 hc t 351036706 h40 3559 h45 2304318 h36 7874329 h43 20743
          · exact step2 hc t 1 h43 1
        · exact step1 hc h37 1
      · rcases miss43 hc h with h43 | h43 | h43 | h43
        · exact edge5 hc t 3345550 h45 17208 h36 89824 h47 726 h43 33
        · exact edge5 hc t 3392577 h29 37 h45 7083 h47 1018 h43 97336
        · exact edge5 hc t 351036706 h40 3559 h45 2304318 h36 7874329 h43 20743
        · exact step2 hc t 1 h43 1
      · exact step2 hc h17 1 h47 1
    · exact edge5 hc t 3386862 h17 125590 h29 37 h45 4097 h36 1657
    · exact step1 hc h36 1
  · exact edge5 hc b.h7 60750 t 4270832 h17 165068 h29 46 h45 1697
  · exact step3 hc t 3 h17 1 h45 1
theorem QuartzCase6 {v : Profile} (hc : v.Condition) (hs : v.cubic) (h : ¬Covered v false)
    (h44 : Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1100520⟩ v)
    (h42 : Row.Holds ⟨75,0,0,25,-1,-1,-2,-13,-1197936⟩ v)
    (h36 : Row.Holds ⟨244626,0,-261366,-195142,-293104,409542,14119,-55078,52639687032⟩ v)
    (h43 : Row.Holds ⟨783747,0,-278124,-208216,-307930,437668,19061,-59136,55928934152⟩ v)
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
              · exact step2 hc h42 1 h138 1
            · exact step2 hc h42 1 h114 1
          · exact step2 hc h42 1 h136 1
        · exact step2 hc h42 1 h131 1
      · rcases miss96 hc h with h96 | h96 | h96 | h96
        · exact edge4 hc t 604443627 h44 18372284 h77 80666 h96 9176
        · rcases miss136 hc h with h136 | h136 | h136 | h136
          · rcases miss132 hc h with h132 | h132 | h132 | h132
            · exact edge4 hc t 425841702 h77 11740 h136 6262 h132 4625
            · exact edge4 hc t 341492704 h77 37040 h136 4209 h132 11600102
            · exact edge5 hc t 346917048 h44 1779247 h96 8040995 h136 3317 h132 51054
            · exact step2 hc h44 1 h132 1
          · exact edge5 hc t 163119223 h44 1006945 h47 1651 h77 1212 h136 3879071
          · rcases miss139 hc h with h139 | h139 | h139 | h139
            · exact edge5 hc t 346817570 h44 1777227 h96 8036714 h136 54849 h139 3317
            · exact edge5 hc t 15710895 h47 53 h143 122 h136 1150 h139 429249
            · exact edge5 hc t 846166644 h47 3474 h143 5312 h96 21994371 h139 191553
            · exact step2 hc h42 1 h139 1
          · exact step2 hc h42 1 h136 1
        · rcases miss140 hc h with h140 | h140 | h140 | h140
          · rcases miss114 hc h with h114 | h114 | h114 | h114
            · exact edge4 hc t 136796299 h44 4606896 h96 13809 h114 1701
            · exact edge4 hc t 752981873 h96 464723 h140 9014 h114 21250832
            · rcases miss110 hc h with h110 | h110 | h110 | h110
              · exact edge4 hc t 68373842 h44 2301747 h114 5415 h110 856
              · exact edge5 hc t 7853866646 h47 28774 h114 2816348 h143 58465 h110 229371474
              · rcases miss107 hc h with h107 | h107 | h107 | h107
                · exact edge4 hc t 1350149 h44 46218 h110 116 h107 17
                · exact edge4 hc t 769444364 h110 297861 h143 9034 h107 20863993
                · exact edge4 hc t 615412248 h44 18463809 h140 9256 h107 81113
                · exact step2 hc h42 1 h107 1
              · exact step2 hc h42 1 h110 1
            · exact step2 hc h42 1 h114 1
          · exact edge5 hc t 323352763 h47 2179 h143 1228 h96 59850 h140 9532654
          · exact edge4 hc t 1232561372 h44 37102437 h143 18519 h140 234798
          · exact step2 hc h42 1 h140 1
        · exact step2 hc h42 1 h96 1
      · exact step2 hc h44 1 h77 1
    · exact edge4 hc t 3284477298 h44 10530897 h47 33059 h143 90023875
    · exact edge5 hc t 798446836 h44 4314197 h42 21643441 h47 8224 h143 138477
    · exact step2 hc h42 1 h143 1
  · rcases miss162 hc h with h162 | h162 | h162 | h162
    · exact edge4 hc t 82647182 h44 422120 h47 2041941 h162 828
    · exact edge4 hc t 819675380 h44 2246865 h36 8742 h162 22872401
    · exact edge5 hc t 82794053 h44 425733 h43 823 h47 2047937 h162 6732
    · exact step2 hc h42 1 h162 1
  · exact edge5 hc t 809199796 h44 3486116 h42 22816299 h43 8196 h47 186335
  · exact step2 hc h42 1 h47 1
theorem QuartzCase7 {v : Profile} (hc : v.Condition) (hs : v.cubic) (h : ¬Covered v false)
    (h17 : Row.Holds ⟨87,0,0,21,-6,-1,5,-11,-1100505⟩ v)
    (h39 : Row.Holds ⟨733410,0,-261870,-198890,-291198,408030,16079,-51072,52831120714⟩ v)
    (h44 : Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1100520⟩ v)
    : False := by
  have b := base v hc
  have t := cubic_row v hs
  rcases miss38 hc h with h38 | h38 | h38 | h38
  · rcases miss42 hc h with h42 | h42 | h42 | h42
    · rcases miss193 hc h with h193 | h193 | h193 | h193
      · exact edge3 hc t 174579011 h42 2559 h193 1842
      · rcases miss131 hc h with h131 | h131 | h131 | h131
        · exact edge3 hc t 682613051 h193 23163037 h131 8417
        · exact edge4 hc t 82909487 h42 834 h193 435805 h131 1980328
        · exact edge4 hc t 694794726 h42 8571 h193 22988041 h131 158460
        · exact step1 hc h131 1
      · rcases miss132 hc h with h132 | h132 | h132 | h132
        · exact edge4 hc t 436468875 h42 6394 h193 36492 h132 4582
        · exact edge4 hc t 277632298 h42 3427 h193 43480 h132 9166870
        · exact edge4 hc t 173509300 h44 5728213 h42 2142 h132 14139
        · exact step2 hc h44 1 h132 1
      · exact step2 hc h44 1 h193 1
    · rcases miss36 hc h with h36 | h36 | h36 | h36
      · rcases miss24 hc h with h24 | h24 | h24 | h24
        · rcases miss43 hc h with h43 | h43 | h43 | h43
          · exact QuartzCase6 hc hs h h44 h42 h36 h43
          · exact edge4 hc t 8196753797 h44 22468651 h36 87419 h43 228724011
          · exact edge5 hc t 153969424 h44 821076 h42 4481207 h24 1869 h43 17108
          · exact step2 hc h42 1 h43 1
        · rcases miss47 hc h with h47 | h47 | h47 | h47
          · exact edge4 hc t 863188381 h44 6565376 h24 17846004 h47 8341
          · rcases miss194 hc h with h194 | h194 | h194 | h194
            · exact edge4 hc t 82589411 h44 420555 h47 2041023 h194 839
            · exact edge4 hc t 819675380 h44 2246865 h36 8742 h194 22872401
            · rcases miss34 hc h with h34 | h34 | h34 | h34
              · exact edge4 hc t 41110308 h24 1006905 h194 7284 h34 458
              · exact edge5 hc t 169294070 h44 27081 h36 1759 h194 22710 h34 5158243
              · exact edge5 hc t 3566861422 h44 18164535 h36 35519 h24 81401978 h34 80779
              · exact step2 hc h42 1 h34 1
            · exact step2 hc h42 1 h194 1
          · rcases miss34 hc h with h34 | h34 | h34 | h34
            · exact edge4 hc t 82090923 h24 2007119 h47 11877 h34 916
            · exact edge5 hc t 338292134 h44 48960 h36 3517 h47 37012 h34 10300543
            · exact edge5 hc t 3566861422 h44 18164535 h36 35519 h24 81401978 h34 80779
            · exact step2 hc h42 1 h34 1
          · exact step2 hc h42 1 h47 1
        · exact edge5 hc t 83076553 h17 3032572 h44 181590 h36 876 h24 76079
        · exact step1 hc h24 1
      · rcases miss47 hc h with h47 | h47 | h47 | h47
        · rcases miss131 hc h with h131 | h131 | h131 | h131
          · exact edge4 hc t 327920942 h44 1995583 h36 8427564 h131 3283
          · exact edge4 hc t 163110259 h44 1006728 h47 1651 h131 3878653
          · exact edge5 hc t 821850984 h44 5037197 h36 21178701 h47 8266 h131 177779
          · exact step2 hc h42 1 h131 1
        · rcases miss43 hc h with h43 | h43 | h43 | h43
          · rcases miss162 hc h with h162 | h162 | h162 | h162
            · exact edge4 hc t 82647182 h44 422120 h47 2041941 h162 828
            · exact edge4 hc t 8111311328 h44 37046433 h43 81998 h162 211849771
            · exact edge5 hc t 82794053 h44 425733 h47 2047937 h43 823 h162 6732
            · exact step2 hc h42 1 h162 1
          · rcases miss162 hc h with h162 | h162 | h162 | h162
            · exact edge4 hc t 162170450 h44 739422 h43 4236064 h162 1651
            · rcases miss167 hc h with h167 | h167 | h167 | h167
              · exact edge3 hc t 721983294 h162 20530283 h167 8796
              · exact edge4 hc t 87978165 h44 179361 h38 917 h167 2222147
              · exact edge5 hc t 3281759927 h44 9054129 h38 36205 h162 91689873 h167 886382
              · exact step2 hc h162 1 h167 1
            · exact edge5 hc t 164289621 h44 457402 h38 1811 h43 4594696 h162 35182
            · exact step2 hc h43 1 h162 1
          · exact edge5 hc t 168324052 h44 551350 h38 1819 h36 4798830 h43 8980
          · exact step2 hc h42 1 h43 1
        · exact edge5 hc t 337370146 h44 1119514 h38 3639 h36 9634194 h47 47640
        · exact step2 hc h42 1 h47 1
      · exact edge5 hc t 82317034 h17 2984315 h44 164886 h38 906 h36 34768
      · exact step1 hc h36 1
    · exact edge5 hc t 82424266 h17 2991337 h44 167223 h38 906 h42 20248
    · exact step1 hc h42 1
  · rcases miss30 hc h with h30 | h30 | h30 | h30
    · rcases miss41 hc h with h41 | h41 | h41 | h41
      · rcases miss47 hc h with h47 | h47 | h47 | h47
        · rcases miss131 hc h with h131 | h131 | h131 | h131
          · exact edge4 hc t 327920942 h44 1995583 h38 8427564 h131 3283
          · exact edge4 hc t 163110259 h44 1006728 h47 1651 h131 3878653
          · exact edge5 hc t 82354772 h44 507773 h38 2126388 h47 827 h131 30763
          · exact step2 hc h17 1 h131 1
        · rcases miss43 hc h with h43 | h43 | h43 | h43
          · rcases miss162 hc h with h162 | h162 | h162 | h162
            · exact edge4 hc t 82647182 h44 422120 h47 2041941 h162 828
            · exact edge4 hc t 8111311328 h44 37046433 h43 81998 h162 211849771
            · exact edge5 hc t 167169391 h44 857835 h38 4485738 h43 1649 h162 55050
            · exact step2 hc t 1 h162 1
          · rcases miss35 hc h with h35 | h35 | h35 | h35
            · rcases miss27 hc h with h27 | h27 | h27 | h27
              · rcases miss167 hc h with h167 | h167 | h167 | h167
                · exact edge3 hc t 721983294 h43 20530283 h167 8796
                · exact edge4 hc t 344336161 h44 1722192 h27 3269 h167 7953250
                · exact edge5 hc t 1617230166 h44 9430031 h43 41149038 h27 16159 h167 559772
                · exact step2 hc h47 1 h167 1
              · exact edge4 hc t 3114869 h41 9 h35 26 h27 82323
              · rcases miss90 hc h with h90 | h90 | h90 | h90
                · exact edge5 hc t 305561685 h43 8985924 h35 2356 h27 102840 h90 1055
                · exact edge5 hc t 15599051 h41 43 h35 132 h27 2496 h90 414099
                · exact edge4 hc t 145205935 h43 4159310 h35 1749 h90 43941
                · exact step2 hc h43 1 h90 1
              · exact step2 hc h43 1 h27 1
            · rcases miss90 hc h with h90 | h90 | h90 | h90
              · exact edge4 hc t 34421294 h44 171889 h35 795197 h90 329
              · exact edge4 hc t 352435607 h44 2457652 h41 3537 h90 6742219
              · rcases miss40 hc h with h40 | h40 | h40 | h40
                · exact edge5 hc t 91024346 h44 501538 h35 1825260 h90 10315 h40 896
                · exact edge5 hc t 81107339 h44 371112 h41 871 h90 5924 h40 2110369
                · exact edge5 hc b.h7 569088 t 8886406 h17 295096 h41 86 h40 5721
                · exact step1 hc h40 1
              · exact step2 hc h43 1 h90 1
            · exact edge5 hc t 877837542 h44 5939077 h41 8836 h43 17973482 h35 83233
            · exact step3 hc h47 1 h43 1 h35 1
          · exact edge5 hc t 35831796 h44 254653 h38 754065 h41 355 h43 3216
          · exact step2 hc t 1 h43 1
        · exact edge5 hc t 35963382 h44 257783 h38 760499 h41 355 h47 8558
        · exact step1 hc h47 1
      · rcases miss191 hc h with h191 | h191 | h191 | h191
        · exact edge3 hc t 152581613 h41 5374234 h191 1631
        · exact edge3 hc t 30453478 h30 379 h191 1158760
        · rcases miss29 hc h with h29 | h29 | h29 | h29
          · exact edge4 hc t 72814913 h41 2723571 h191 11333 h29 906
          · exact edge5 hc t 82796160 h44 192516 h30 961 h191 28826 h29 2783754
          · exact edge5 hc b.h7 193761 t 8393012 h17 331057 h30 96 h29 5495
          · exact step2 hc h38 1 h29 1
        · exact step2 hc t 1 h191 1
      · exact edge5 hc b.h7 1229802 t 34153139 h38 1085273 h30 381 h41 9589
      · exact step1 hc h41 1
    · rcases miss182 hc h with h182 | h182 | h182 | h182
      · exact edge4 hc t 89961446 h44 227559 h30 2481094 h182 842
      · rcases miss188 hc h with h188 | h188 | h188 | h188
        · exact edge3 hc t 148540495 h182 6025069 h188 1717
        · exact edge4 hc b.h7 1940473 t 88176759 h39 876 h188 2555075
        · exact edge4 hc t 148902553 h39 1729 h182 6059569 h188 61686
        · exact step2 hc h30 1 h188 1
      · rcases miss191 hc h with h191 | h191 | h191 | h191
        · exact edge5 hc t 90030854 h44 229256 h30 2483489 h182 2859 h191 836
        · exact edge4 hc t 148918599 h39 1729 h182 25650 h191 6061054
        · exact edge5 hc t 1701571004 h39 17569 h44 1106327 h30 56817006 h191 116922
        · exact step2 hc t 1 h191 1
      · exact step2 hc t 1 h182 1
    · exact edge5 hc t 8521396 h17 256953 h39 88 h38 86227 h30 12489
    · exact step1 hc h30 1
  · exact edge4 hc t 3299561 h17 137389 h39 35 h38 1539
  · exact step1 hc h38 1
end Quartz71.Pressure.Deck.Adjust.Round
end
