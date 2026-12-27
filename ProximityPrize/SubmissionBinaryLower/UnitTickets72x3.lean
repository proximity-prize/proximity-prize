import ProximityPrize.SubmissionBinaryLower.UnitChain72
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
private theorem unitBuy222x3row0 : UnitChain72 462575 502209 12000000000000000 222:=by
 refine unitStep72 2096930 6636 463 433079 520762 463 662 38443 268331 (by decide +kernel) ?_
 refine unitStep72 2090515 15052 451 428871 543692 447 703 50389 263949 (by decide +kernel) ?_
 refine unitStep72 2082099 16500 436 428147 547624 426 802 77707 264122 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy222x3row1 : UnitChain72 464875 497563 12000000000000000 222:=by
 refine unitStep72 2096930 6622 465 433086 516080 465 655 36548 268339 (by decide +kernel) ?_
 refine unitStep72 2090529 15126 453 428834 539250 449 694 48000 263902 (by decide +kernel) ?_
 refine unitStep72 2082025 16500 438 428147 542980 428 791 74673 264131 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy222x3 {l c:ℕ} (lo:222≤c) (hi:c≤235) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-6575),78,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy222x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy222x3row1
private theorem unitBuy222x8row0 : UnitChain72 424467 502111 5250000000000000 222:=by
 refine unitStep72 2096930 3876 425 434459 513102 425 843 88532 270043 (by decide +kernel) ?_
 refine unitStep72 2093275 7823 418 432485 523855 416 887 101168 268062 (by decide +kernel) ?_
 refine unitStep72 2089328 12240 411 430277 535889 406 943 117203 265833 (by decide +kernel) ?_
 refine unitStep72 2084911 16500 403 428147 547493 395 1018 138672 263766 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy222x8row1 : UnitChain72 426767 497465 5250000000000000 222:=by
 refine unitStep72 2096930 4178 427 434308 509282 427 830 84896 269856 (by decide +kernel) ?_
 refine unitStep72 2092973 8143 420 432325 520083 418 873 97206 267903 (by decide +kernel) ?_
 refine unitStep72 2089008 12546 413 430124 532079 408 926 112439 265685 (by decide +kernel) ?_
 refine unitStep72 2084605 16500 405 428147 542849 397 1001 133785 263804 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy222x8 {l c:ℕ} (lo:222≤c) (hi:c≤235) (s:8*l≤c):UnitCoupon72 l c 5250000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_25057,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(31533),29,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy222x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy222x8row1
private theorem unitBuy222x36row0 : UnitChain72 407131 502065 3743000000000000 222:=by
 refine unitStep72 2096930 2724 407 435035 509898 407 973 125512 270760 (by decide +kernel) ?_
 refine unitStep72 2094427 4918 403 433938 515875 402 1006 135083 269718 (by decide +kernel) ?_
 refine unitStep72 2092233 7536 399 432629 523008 396 1050 147742 268374 (by decide +kernel) ?_
 refine unitStep72 2089615 10664 394 431065 531530 389 1107 164132 266771 (by decide +kernel) ?_
 refine unitStep72 2086487 14366 388 429214 541615 381 1181 185394 264882 (by decide +kernel) ?_
 refine unitStep72 2082785 16500 382 428147 547426 372 1297 218847 264035 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy222x36row1 : UnitChain72 409431 497419 3743000000000000 222:=by
 refine unitStep72 2096930 2662 410 435066 505086 410 949 118667 270799 (by decide +kernel) ?_
 refine unitStep72 2094489 5239 405 433777 512106 404 988 129863 269510 (by decide +kernel) ?_
 refine unitStep72 2091912 8276 400 432259 520380 397 1037 143991 267957 (by decide +kernel) ?_
 refine unitStep72 2088875 11414 395 430690 528929 390 1092 159841 266402 (by decide +kernel) ?_
 refine unitStep72 2085737 15090 389 428852 538944 382 1164 180509 264530 (by decide +kernel) ?_
 refine unitStep72 2082061 16500 383 428147 542781 373 1283 214795 264127 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy222x36 {l c:ℕ} (lo:222≤c) (hi:c≤235) (s:36*l≤c):UnitCoupon72 l c 3743000000000000:=by
 refine ⟨⟨_,?_,_,ticket72_39514,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(48869),6,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy222x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy222x36row1
private theorem unitBuy236x3row0 : UnitChain72 463582 502233 12000000000000000 236:=by
 refine unitStep72 2096916 6121 464 433336 519383 464 660 37827 268651 (by decide +kernel) ?_
 refine unitStep72 2091030 14045 453 429374 540973 449 697 48699 264503 (by decide +kernel) ?_
 refine unitStep72 2083106 16500 439 428147 547651 430 780 71627 263994 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy236x3row1 : UnitChain72 465882 497587 12000000000000000 236:=by
 refine unitStep72 2096916 6100 466 433347 514682 466 653 35937 268665 (by decide +kernel) ?_
 refine unitStep72 2091051 14110 455 429342 536506 451 689 46520 264461 (by decide +kernel) ?_
 refine unitStep72 2083041 16500 441 428147 543007 432 770 68853 264002 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy236x3 {l c:ℕ} (lo:236≤c) (hi:c≤271) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-7582),90,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy236x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy236x3row1
private theorem unitBuy236x8row0 : UnitChain72 422373 502119 4421000000000000 236:=by
 refine unitStep72 2096916 842 422 435976 504837 422 874 97089 271934 (by decide +kernel) ?_
 refine unitStep72 2096309 1286 421 435754 506046 421 879 98540 271736 (by decide +kernel) ?_
 refine unitStep72 2095865 1316 421 435739 506128 421 879 98554 271775 (by decide +kernel) ?_
 refine unitStep72 2095835 1318 421 435738 506133 421 879 98555 271778 (by decide +kernel) ?_
 refine unitStep72 2095833 1720 420 435537 507228 420 884 99991 271527 (by decide +kernel) ?_
 refine unitStep72 2095431 2149 420 435322 508398 419 889 101445 271311 (by decide +kernel) ?_
 refine unitStep72 2095002 2581 419 435106 509574 418 894 102905 271098 (by decide +kernel) ?_
 refine unitStep72 2094570 3013 418 434890 510751 417 899 104370 270884 (by decide +kernel) ?_
 refine unitStep72 2094138 3849 417 434472 513029 415 910 107516 270420 (by decide +kernel) ?_
 refine unitStep72 2093302 4311 416 434241 514287 414 916 109228 270240 (by decide +kernel) ?_
 refine unitStep72 2092840 5152 415 433821 516579 412 927 112407 269777 (by decide +kernel) ?_
 refine unitStep72 2091999 5617 414 433588 517845 411 933 114136 269596 (by decide +kernel) ?_
 refine unitStep72 2091534 6055 413 433369 519038 410 939 115857 269383 (by decide +kernel) ?_
 refine unitStep72 2091096 6900 412 432947 521341 408 951 119298 268915 (by decide +kernel) ?_
 refine unitStep72 2090251 7778 410 432508 523732 406 963 122777 268479 (by decide +kernel) ?_
 refine unitStep72 2089373 8661 409 432066 526138 404 976 126502 268043 (by decide +kernel) ?_
 refine unitStep72 2088490 9963 407 431415 529686 401 995 132008 267349 (by decide +kernel) ?_
 refine unitStep72 2087188 10888 405 430953 532205 399 1010 136259 266943 (by decide +kernel) ?_
 refine unitStep72 2086263 12210 403 430292 535807 396 1031 142310 266243 (by decide +kernel) ?_
 refine unitStep72 2084941 13575 401 429609 539526 393 1054 148889 265566 (by decide +kernel) ?_
 refine unitStep72 2083576 15389 398 428702 544468 389 1085 157820 264619 (by decide +kernel) ?_
 refine unitStep72 2081762 16500 395 428147 547493 385 1125 169249 264165 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy236x8row1 : UnitChain72 424673 497473 4421000000000000 236:=by
 refine unitStep72 2096916 775 425 436009 500011 425 855 91725 271976 (by decide +kernel) ?_
 refine unitStep72 2096376 1212 424 435791 501201 424 860 93155 271774 (by decide +kernel) ?_
 refine unitStep72 2095939 1644 423 435575 502378 423 865 94586 271561 (by decide +kernel) ?_
 refine unitStep72 2095507 2474 422 435160 504640 421 875 97450 271100 (by decide +kernel) ?_
 refine unitStep72 2094677 2933 421 434930 505890 420 880 98908 270920 (by decide +kernel) ?_
 refine unitStep72 2094218 3768 420 434513 508165 418 890 101800 270460 (by decide +kernel) ?_
 refine unitStep72 2093383 4630 418 434082 510513 416 900 104724 270032 (by decide +kernel) ?_
 refine unitStep72 2092521 5496 417 433649 512873 414 911 107885 269604 (by decide +kernel) ?_
 refine unitStep72 2091655 6365 415 433214 515239 412 923 111285 269175 (by decide +kernel) ?_
 refine unitStep72 2090786 7236 414 432779 517613 410 934 114491 268746 (by decide +kernel) ?_
 refine unitStep72 2089915 8518 412 432138 521106 407 952 119651 268063 (by decide +kernel) ?_
 refine unitStep72 2088633 9428 410 431683 523584 405 965 123367 267663 (by decide +kernel) ?_
 refine unitStep72 2087723 10726 408 431034 527121 402 984 128839 266975 (by decide +kernel) ?_
 refine unitStep72 2086425 12062 406 430366 530761 399 1004 134603 266313 (by decide +kernel) ?_
 refine unitStep72 2085089 13834 403 429480 535588 395 1033 142884 265388 (by decide +kernel) ?_
 refine unitStep72 2083317 15660 400 428567 540563 391 1063 151522 264486 (by decide +kernel) ?_
 refine unitStep72 2081491 16500 397 428147 542849 387 1103 162935 264199 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy236x8 {l c:ℕ} (lo:236≤c) (hi:c≤271) (s:8*l≤c):UnitCoupon72 l c 4421000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_33222,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(33627),33,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy236x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy236x8row1
private theorem unitBuy236x36row0 : UnitChain72 403743 502067 3269000000000000 236:=by
 refine unitStep72 2096916 547 404 436123 503963 404 1009 135835 272118 (by decide +kernel) ?_
 refine unitStep72 2096604 968 403 435913 505109 403 1016 137860 271896 (by decide +kernel) ?_
 refine unitStep72 2096183 1398 402 435698 506280 402 1023 139897 271683 (by decide +kernel) ?_
 refine unitStep72 2095753 1428 402 435683 506362 402 1023 139916 271720 (by decide +kernel) ?_
 refine unitStep72 2095723 1832 402 435481 507464 401 1030 141942 271472 (by decide +kernel) ?_
 refine unitStep72 2095319 2264 401 435265 508640 400 1038 144217 271255 (by decide +kernel) ?_
 refine unitStep72 2094887 2699 400 435047 509825 399 1045 146275 271039 (by decide +kernel) ?_
 refine unitStep72 2094452 3136 399 434829 511015 398 1053 148568 270824 (by decide +kernel) ?_
 refine unitStep72 2094015 3574 399 434610 512209 397 1061 150868 270607 (by decide +kernel) ?_
 refine unitStep72 2093577 4014 398 434390 513408 396 1069 153176 270390 (by decide +kernel) ?_
 refine unitStep72 2093137 4455 397 434169 514609 395 1077 155492 270172 (by decide +kernel) ?_
 refine unitStep72 2092696 5313 396 433740 516947 393 1093 160125 269695 (by decide +kernel) ?_
 refine unitStep72 2091838 5788 395 433503 518241 392 1101 162486 269511 (by decide +kernel) ?_
 refine unitStep72 2091363 6659 394 433067 520614 390 1118 167397 269030 (by decide +kernel) ?_
 refine unitStep72 2090492 7564 392 432615 523079 388 1136 172593 268581 (by decide +kernel) ?_
 refine unitStep72 2089587 8481 391 432156 525578 386 1155 178057 268127 (by decide +kernel) ?_
 refine unitStep72 2088670 9407 389 431693 528100 384 1174 183559 267670 (by decide +kernel) ?_
 refine unitStep72 2087744 10782 387 431006 531846 381 1204 192205 266937 (by decide +kernel) ?_
 refine unitStep72 2086369 12212 385 430291 535742 378 1237 201667 266228 (by decide +kernel) ?_
 refine unitStep72 2084939 14128 382 429333 540962 374 1282 214639 265225 (by decide +kernel) ?_
 refine unitStep72 2083023 16127 379 428333 546409 370 1332 229003 264234 (by decide +kernel) ?_
 refine unitStep72 2081024 16500 375 428147 547421 364 1441 260629 264258 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy236x36row1 : UnitChain72 406043 497421 3269000000000000 236:=by
 refine unitStep72 2096916 898 406 435948 500275 406 990 130369 271899 (by decide +kernel) ?_
 refine unitStep72 2096253 1340 405 435727 501479 405 997 132389 271710 (by decide +kernel) ?_
 refine unitStep72 2095811 1768 404 435513 502645 404 1004 134406 271500 (by decide +kernel) ?_
 refine unitStep72 2095383 2598 403 435098 504907 402 1018 138441 271038 (by decide +kernel) ?_
 refine unitStep72 2094553 3056 402 434869 506154 401 1025 140496 270860 (by decide +kernel) ?_
 refine unitStep72 2094095 3896 401 434449 508443 399 1040 144799 270397 (by decide +kernel) ?_
 refine unitStep72 2093255 4358 400 434218 509701 398 1047 146877 270218 (by decide +kernel) ?_
 refine unitStep72 2092793 5206 399 433794 512012 396 1063 151451 269750 (by decide +kernel) ?_
 refine unitStep72 2091945 6087 397 433353 514412 394 1079 156073 269311 (by decide +kernel) ?_
 refine unitStep72 2091064 6976 396 432909 516834 392 1095 160729 268872 (by decide +kernel) ?_
 refine unitStep72 2090175 7874 394 432460 519280 390 1112 165646 268429 (by decide +kernel) ?_
 refine unitStep72 2089277 9204 392 431795 522904 387 1139 173407 267719 (by decide +kernel) ?_
 refine unitStep72 2087947 10582 390 431106 526658 384 1167 181501 267035 (by decide +kernel) ?_
 refine unitStep72 2086569 12425 387 430184 531679 380 1208 193251 266070 (by decide +kernel) ?_
 refine unitStep72 2084726 14342 384 429226 536902 376 1251 205657 265120 (by decide +kernel) ?_
 refine unitStep72 2082809 16500 381 428147 542781 371 1313 223467 264032 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy236x36 {l c:ℕ} (lo:236≤c) (hi:c≤271) (s:36*l≤c):UnitCoupon72 l c 3269000000000000:=by
 refine ⟨⟨_,?_,_,ticket72_52257,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(52257),7,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy236x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy236x36row1
private theorem unitBuy272x3row0 : UnitChain72 464477 502255 12000000000000000 272:=by
 refine unitStep72 2096880 6119 464 433337 519400 464 660 37828 268657 (by decide +kernel) ?_
 refine unitStep72 2091032 13558 454 429618 539669 450 695 48057 264804 (by decide +kernel) ?_
 refine unitStep72 2083593 16500 441 428147 547675 432 770 68834 263933 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy272x3row1 : UnitChain72 466777 497609 12000000000000000 272:=by
 refine unitStep72 2096880 5576 467 433609 513277 467 651 35328 268994 (by decide +kernel) ?_
 refine unitStep72 2091575 12596 457 430099 532403 454 682 44416 265328 (by decide +kernel) ?_
 refine unitStep72 2084555 16500 445 428147 543033 437 745 61979 263811 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy272x3 {l c:ℕ} (lo:272≤c) (hi:c≤303) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-8477),101,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy272x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy272x3row1
private theorem unitBuy272x8row0 : UnitChain72 417710 502127 4400000000000000 272:=by
 refine unitStep72 2096880 2330 418 435232 508897 418 894 102872 271012 (by decide +kernel) ?_
 refine unitStep72 2094821 4488 414 434153 514776 413 921 110676 269935 (by decide +kernel) ?_
 refine unitStep72 2092663 7077 410 432858 521829 407 956 120773 268603 (by decide +kernel) ?_
 refine unitStep72 2090074 9728 405 431533 529051 401 995 131980 267292 (by decide +kernel) ?_
 refine unitStep72 2087423 12426 401 430184 536402 395 1038 144315 265961 (by decide +kernel) ?_
 refine unitStep72 2084725 15614 396 428590 545087 388 1093 160100 264335 (by decide +kernel) ?_
 refine unitStep72 2081537 16500 390 428147 547496 380 1186 186790 264193 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy272x8row1 : UnitChain72 420010 497481 4400000000000000 272:=by
 refine unitStep72 2096880 2661 420 435066 505155 420 879 98651 270805 (by decide +kernel) ?_
 refine unitStep72 2094490 4836 416 433979 511080 415 905 106171 269761 (by decide +kernel) ?_
 refine unitStep72 2092315 7414 412 432690 518104 409 939 115952 268440 (by decide +kernel) ?_
 refine unitStep72 2089737 10462 407 431166 526408 402 983 128572 266881 (by decide +kernel) ?_
 refine unitStep72 2086689 13596 402 429599 534946 395 1032 142630 265332 (by decide +kernel) ?_
 refine unitStep72 2083555 16500 396 428147 542856 387 1100 162091 263937 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy272x8 {l c:ℕ} (lo:272≤c) (hi:c≤303) (s:8*l≤c):UnitCoupon72 l c 4400000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_33222,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(38290),37,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy272x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy272x8row1
private theorem unitBuy272x36row0 : UnitChain72 395840 502069 2875000000000000 272:=by
 refine unitStep72 2096880 570 396 436112 504019 396 1085 157814 272109 (by decide +kernel) ?_
 refine unitStep72 2096581 998 395 435898 505185 395 1093 160146 271881 (by decide +kernel) ?_
 refine unitStep72 2096153 1026 395 435884 505261 395 1093 160168 271919 (by decide +kernel) ?_
 refine unitStep72 2096125 1436 394 435679 506378 394 1101 162495 271667 (by decide +kernel) ?_
 refine unitStep72 2095715 1874 394 435460 507572 393 1110 165079 271447 (by decide +kernel) ?_
 refine unitStep72 2095277 2316 393 435239 508776 392 1118 167442 271228 (by decide +kernel) ?_
 refine unitStep72 2094835 2760 392 435017 509985 391 1127 170045 271008 (by decide +kernel) ?_
 refine unitStep72 2094391 3206 391 434794 511200 390 1136 172657 270788 (by decide +kernel) ?_
 refine unitStep72 2093945 3654 391 434570 512421 389 1146 175509 270567 (by decide +kernel) ?_
 refine unitStep72 2093497 4105 390 434344 513650 388 1155 178139 270343 (by decide +kernel) ?_
 refine unitStep72 2093046 4558 389 434118 514884 387 1165 181011 270120 (by decide +kernel) ?_
 refine unitStep72 2092593 5438 388 433678 517281 385 1184 186524 269631 (by decide +kernel) ?_
 refine unitStep72 2091713 5928 387 433433 518616 384 1194 189450 269440 (by decide +kernel) ?_
 refine unitStep72 2091223 6825 386 432984 521060 382 1215 195490 268945 (by decide +kernel) ?_
 refine unitStep72 2090326 7761 384 432516 523610 380 1236 201595 268479 (by decide +kernel) ?_
 refine unitStep72 2089390 9157 382 431818 527413 377 1270 211394 267733 (by decide +kernel) ?_
 refine unitStep72 2087994 10610 380 431092 531372 374 1306 221797 267012 (by decide +kernel) ?_
 refine unitStep72 2086541 12564 377 430115 536696 370 1357 236514 265988 (by decide +kernel) ?_
 refine unitStep72 2084587 14611 374 429091 542273 366 1414 252906 264971 (by decide +kernel) ?_
 refine unitStep72 2082540 16500 370 428147 547418 360 1521 283872 264066 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy272x36row1 : UnitChain72 398140 497423 2875000000000000 272:=by
 refine unitStep72 2096880 911 398 435941 500305 398 1063 151433 271895 (by decide +kernel) ?_
 refine unitStep72 2096240 1357 397 435718 501520 397 1071 153758 271700 (by decide +kernel) ?_
 refine unitStep72 2095794 1792 396 435501 502704 396 1079 156083 271487 (by decide +kernel) ?_
 refine unitStep72 2095359 2634 395 435080 504999 394 1095 160732 271019 (by decide +kernel) ?_
 refine unitStep72 2094517 3100 394 434847 506268 393 1104 163330 270838 (by decide +kernel) ?_
 refine unitStep72 2094051 3956 393 434419 508601 391 1121 168258 270365 (by decide +kernel) ?_
 refine unitStep72 2093195 4429 392 434182 509889 390 1130 170884 270180 (by decide +kernel) ?_
 refine unitStep72 2092722 5296 391 433749 512251 388 1148 176095 269703 (by decide +kernel) ?_
 refine unitStep72 2091855 6199 389 433297 514711 386 1167 181595 269253 (by decide +kernel) ?_
 refine unitStep72 2090952 7542 387 432626 518370 383 1197 190242 268535 (by decide +kernel) ?_
 refine unitStep72 2089609 8938 385 431928 522173 380 1229 199472 267841 (by decide +kernel) ?_
 refine unitStep72 2088213 10361 383 431216 526051 377 1262 209034 267138 (by decide +kernel) ?_
 refine unitStep72 2086790 12268 380 430263 531246 373 1310 222854 266139 (by decide +kernel) ?_
 refine unitStep72 2084883 14260 377 429267 536673 369 1362 237846 265151 (by decide +kernel) ?_
 refine unitStep72 2082891 16500 373 428147 542775 364 1437 259428 264021 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy272x36 {l c:ℕ} (lo:272≤c) (hi:c≤303) (s:36*l≤c):UnitCoupon72 l c 2875000000000000:=by
 refine ⟨⟨_,?_,_,ticket72_52257,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(60160),8,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy272x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy272x36row1
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
