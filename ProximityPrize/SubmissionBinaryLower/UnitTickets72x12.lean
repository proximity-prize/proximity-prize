import ProximityPrize.SubmissionBinaryLower.UnitChain72
set_option linter.all false
set_option Elab.async false
section ProofsUnitTickets72x12
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
private theorem unitBuy851x8row0 : UnitChain72 335897 506926 2400000000000000 851:=by
 refine unitStep72 2096301 16500 335 428147 552240 3344043 2391 537785 262333 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy851x8row1 : UnitChain72 338197 502280 2400000000000000 851:=by
 refine unitStep72 2096301 16500 337 428147 547596 3364043 2280 505215 262333 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy851x8 {l c:ℕ} (lo:851≤c) (s:8*l≤c):UnitCoupon72 l c 2400000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_67008,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(120103),2062,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy851x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy851x8row1
private theorem unitBuy851x7row0 : UnitChain72 349000 507516 3000000000000000 851:=by
 refine unitStep72 2096301 16500 348 428147 552843 3474043 1822 371167 262333 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy851x7row1 : UnitChain72 351300 502870 3000000000000000 851:=by
 refine unitStep72 2096301 16500 350 428147 548199 3494043 1759 352775 262333 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy851x7 {l c:ℕ} (lo:851≤c) (s:7*l≤c):UnitCoupon72 l c 3000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_67008,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(107000),2357,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy851x7row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy851x7row1
private theorem unitBuy851x36row0 : UnitChain72 268667 503718 90000010000 851:=by
 refine unitStep72 2096301 16500 268 428147 548965 2674043 79999999999 26159963118135 262333 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy851x36row1 : UnitChain72 270967 499072 90000010000 851:=by
 refine unitStep72 2096301 16500 270 428147 544321 2694043 79999999999 25965773898601 262333 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy851x36 {l c:ℕ} (lo:851≤c) (s:36*l≤c):UnitCoupon72 l c 90000010000:=by
 refine ⟨⟨_,?_,_,ticket54_186596,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(187333),458,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy851x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy851x36row1
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end ProofsUnitTickets72x12

section ProofsUnitTickets72x9
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
private theorem unitBuy444x3row0 : UnitChain72 469289 503118 12000000000000000 444:=by
 refine unitStep72 2096708 3514 469 434640 513167 4686892 650 34855 270297 (by decide +kernel) ?_
 refine unitStep72 2093637 7958 463 432418 525275 4605395 668 40232 267933 (by decide +kernel) ?_
 refine unitStep72 2089193 13789 455 429502 541162 4494287 696 48443 264894 (by decide +kernel) ?_
 refine unitStep72 2083362 16500 445 428147 548542 4353470 753 64200 263962 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy444x3row1 : UnitChain72 471589 498472 12000000000000000 444:=by
 refine unitStep72 2096708 3460 471 434667 508375 4706892 644 33179 270331 (by decide +kernel) ?_
 refine unitStep72 2093691 7428 466 432683 519187 4635773 659 37695 268255 (by decide +kernel) ?_
 refine unitStep72 2089723 12654 459 430070 533426 4537997 682 44508 265528 (by decide +kernel) ?_
 refine unitStep72 2084497 16500 449 428147 543900 4401415 730 57913 263818 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy444x3 {l c:ℕ} (lo:444≤c) (hi:c≤475) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-13289),158,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy444x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy444x3row1
private theorem unitBuy444x8row0 : UnitChain72 393091 502920 3400000000000000 444:=by
 refine unitStep72 2096708 5952 393 433421 519539 3926892 1086 158183 268783 (by decide +kernel) ?_
 refine unitStep72 2091199 12303 383 430245 536841 3788329 1216 195614 265556 (by decide +kernel) ?_
 refine unitStep72 2084848 16500 371 428147 548270 3623872 1464 267281 263774 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy444x8row1 : UnitChain72 395391 498274 3400000000000000 444:=by
 refine unitStep72 2096708 6257 395 433268 515726 3946892 1064 151826 268593 (by decide +kernel) ?_
 refine unitStep72 2090894 12650 385 430072 533143 3806194 1191 188342 265381 (by decide +kernel) ?_
 refine unitStep72 2084501 16500 373 428147 543626 3641443 1430 257400 263818 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy444x8 {l c:ℕ} (lo:444≤c) (hi:c≤475) (s:8*l≤c):UnitCoupon72 l c 3400000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_46455,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(62909),59,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy444x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy444x8row1
private theorem unitBuy444x36row0 : UnitChain72 358261 502828 1819000000000000 444:=by
 refine unitStep72 2096708 6155 358 433319 519965 3576892 1663 326802 268657 (by decide +kernel) ?_
 refine unitStep72 2090996 14362 348 429216 542327 3436908 2010 427156 264313 (by decide +kernel) ?_
 refine unitStep72 2082789 16500 333 428147 548140 3229459 3478 859840 264034 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy444x36row1 : UnitChain72 360561 498182 1819000000000000 444:=by
 refine unitStep72 2096708 6244 360 433275 515564 3596892 1611 311478 268602 (by decide +kernel) ?_
 refine unitStep72 2090907 14274 350 429260 537443 3456285 1937 405759 264379 (by decide +kernel) ?_
 refine unitStep72 2082877 16500 335 428147 543496 3250075 3235 787990 264023 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy444x36 {l c:ℕ} (lo:444≤c) (hi:c≤475) (s:36*l≤c):UnitCoupon72 l c 1819000000000000:=by
 refine ⟨⟨_,?_,_,ticket72_72578,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(97739),13,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy444x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy444x36row1
private theorem unitBuy476x3row0 : UnitChain72 475303 503262 12394000000000000 476:=by
 refine unitStep72 2096676 996 475 435899 506453 4746668 637 30993 271869 (by decide +kernel) ?_
 refine unitStep72 2096155 1784 474 435505 508600 4733021 641 32059 271446 (by decide +kernel) ?_
 refine unitStep72 2095367 2687 473 435053 511060 4717505 643 32790 270984 (by decide +kernel) ?_
 refine unitStep72 2094464 4166 471 434314 515090 4691184 648 34341 270181 (by decide +kernel) ?_
 refine unitStep72 2092985 6401 468 433196 521180 4650831 657 36999 268982 (by decide +kernel) ?_
 refine unitStep72 2090750 9428 464 431683 529427 4595186 670 40826 267392 (by decide +kernel) ?_
 refine unitStep72 2087723 13210 459 429792 539732 4523997 688 46078 265438 (by decide +kernel) ?_
 refine unitStep72 2083941 16500 452 428147 548693 4427523 719 54883 263888 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy476x3row1 : UnitChain72 477603 498616 12394000000000000 476:=by
 refine unitStep72 2096676 880 477 435957 501492 4766668 631 29349 271942 (by decide +kernel) ?_
 refine unitStep72 2096271 1073 477 435860 502018 4763833 633 29794 271873 (by decide +kernel) ?_
 refine unitStep72 2096078 1716 476 435539 503770 4752482 634 30230 271498 (by decide +kernel) ?_
 refine unitStep72 2095435 2566 475 435114 506086 4737981 637 31122 271052 (by decide +kernel) ?_
 refine unitStep72 2094585 4043 473 434375 510111 4712031 643 32843 270241 (by decide +kernel) ?_
 refine unitStep72 2093108 5784 471 433505 514855 4681692 648 34487 269350 (by decide +kernel) ?_
 refine unitStep72 2091367 8132 468 432331 521252 4639505 658 37380 268116 (by decide +kernel) ?_
 refine unitStep72 2089019 11701 463 430546 530976 4573069 673 41853 266205 (by decide +kernel) ?_
 refine unitStep72 2085450 16172 457 428311 543158 4488086 694 48058 263900 (by decide +kernel) ?_
 refine unitStep72 2080979 16500 449 428147 544044 4376789 743 61450 264264 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy476x3 {l c:ℕ} (lo:476≤c) (hi:c≤690) (s:3*l≤c):UnitCoupon72 l c 12394000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-19303),230,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy476x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy476x3row1
private theorem unitBuy476x8row0 : UnitChain72 388587 502974 2561000000000000 476:=by
 refine unitStep72 2096676 906 388 435944 505832 3876668 1175 184090 271926 (by decide +kernel) ?_
 refine unitStep72 2096245 1482 387 435656 507401 3863651 1188 187855 271622 (by decide +kernel) ?_
 refine unitStep72 2095669 2114 386 435340 509123 3849619 1202 191937 271303 (by decide +kernel) ?_
 refine unitStep72 2095037 2771 385 435011 510913 3835195 1217 196298 270975 (by decide +kernel) ?_
 refine unitStep72 2094380 3443 384 434675 512744 3820596 1233 200929 270641 (by decide +kernel) ?_
 refine unitStep72 2093708 4126 383 434334 514605 3805892 1249 205589 270303 (by decide +kernel) ?_
 refine unitStep72 2093025 4819 382 433987 516493 3791111 1266 210514 269960 (by decide +kernel) ?_
 refine unitStep72 2092332 5966 380 433414 519618 3766260 1295 218919 269337 (by decide +kernel) ?_
 refine unitStep72 2091185 7308 378 432743 523274 3738231 1330 229055 268651 (by decide +kernel) ?_
 refine unitStep72 2089843 8753 376 432020 527211 3708837 1369 240346 267926 (by decide +kernel) ?_
 refine unitStep72 2088398 10746 373 431024 532641 3668722 1426 256817 266876 (by decide +kernel) ?_
 refine unitStep72 2086405 13033 370 429880 538872 3624771 1495 276734 265715 (by decide +kernel) ?_
 refine unitStep72 2084118 16053 366 428370 547101 3568762 1594 305219 264141 (by decide +kernel) ?_
 refine unitStep72 2081098 16500 360 428147 548313 3487622 1826 373090 264249 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy476x8row1 : UnitChain72 390887 498328 2561000000000000 476:=by
 refine unitStep72 2096676 810 391 435992 500928 3906668 1140 173898 271986 (by decide +kernel) ?_
 refine unitStep72 2096341 1342 390 435726 502377 3894323 1152 177342 271697 (by decide +kernel) ?_
 refine unitStep72 2095809 1946 389 435424 504022 3880599 1164 180885 271390 (by decide +kernel) ?_
 refine unitStep72 2095205 2581 388 435106 505752 3866371 1178 184942 271071 (by decide +kernel) ?_
 refine unitStep72 2094570 3232 387 434781 507526 3851926 1193 189267 270749 (by decide +kernel) ?_
 refine unitStep72 2093919 3894 386 434450 509330 3837369 1208 193621 270421 (by decide +kernel) ?_
 refine unitStep72 2093257 4995 384 433899 512329 3812735 1234 201153 269820 (by decide +kernel) ?_
 refine unitStep72 2092156 6277 382 433258 515822 3785028 1265 210139 269165 (by decide +kernel) ?_
 refine unitStep72 2090874 7650 380 432572 519562 3756054 1299 220011 268478 (by decide +kernel) ?_
 refine unitStep72 2089501 9084 378 431855 523469 3726443 1337 230981 267765 (by decide +kernel) ?_
 refine unitStep72 2088067 11041 375 430876 528801 3686405 1391 246582 266735 (by decide +kernel) ?_
 refine unitStep72 2086110 13272 372 429761 534880 3642706 1456 265343 265605 (by decide +kernel) ?_
 refine unitStep72 2083879 16500 367 428147 543674 3577089 1569 297873 263896 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy476x8 {l c:ℕ} (lo:476≤c) (hi:c≤690) (s:8*l≤c):UnitCoupon72 l c 2561000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_67008,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(67413),86,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy476x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy476x8row1
private theorem unitBuy476x36row0 : UnitChain72 351327 502840 1254000000000000 476:=by
 refine unitStep72 2096676 891 351 435951 505620 3506668 1959 415743 271934 (by decide +kernel) ?_
 refine unitStep72 2096260 1647 350 435573 507680 3493756 1996 426558 271517 (by decide +kernel) ?_
 refine unitStep72 2095504 2578 349 435108 510217 3478464 2042 440018 271035 (by decide +kernel) ?_
 refine unitStep72 2094573 4207 347 434293 514656 3451947 2127 464800 270141 (by decide +kernel) ?_
 refine unitStep72 2092944 6881 344 432956 521942 3410544 2273 507342 268689 (by decide +kernel) ?_
 refine unitStep72 2090270 11682 339 430556 535025 3341826 2566 592286 266058 (by decide +kernel) ?_
 refine unitStep72 2085469 16500 331 428147 548150 3228219 3461 854469 263695 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy476x36row1 : UnitChain72 353627 498194 1254000000000000 476:=by
 refine unitStep72 2096676 890 353 435952 500974 3526668 1888 394624 271936 (by decide +kernel) ?_
 refine unitStep72 2096261 1078 353 435858 501486 3523763 1897 397247 271872 (by decide +kernel) ?_
 refine unitStep72 2096073 1709 352 435542 503205 3512447 1926 405748 271502 (by decide +kernel) ?_
 refine unitStep72 2095442 2556 351 435119 505513 3498030 1967 417714 271057 (by decide +kernel) ?_
 refine unitStep72 2094595 3519 350 434637 508137 3482101 2014 431451 270566 (by decide +kernel) ?_
 refine unitStep72 2093632 5146 348 433824 512570 3455360 2097 455653 269679 (by decide +kernel) ?_
 refine unitStep72 2092005 7790 345 432502 519775 3413971 2240 497265 268246 (by decide +kernel) ?_
 refine unitStep72 2089361 12516 340 430139 532653 3345463 2524 579540 265659 (by decide +kernel) ?_
 refine unitStep72 2084635 16500 332 428147 543505 3232381 3418 841900 263801 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy476x36 {l c:ℕ} (lo:476≤c) (hi:c≤690) (s:36*l≤c):UnitCoupon72 l c 1254000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_104493,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(104673),19,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy476x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy476x36row1
private theorem unitBuy691x3row0 : UnitChain72 479779 503368 14004000000000000 691:=by
 refine unitStep72 2096461 1441 479 435676 507776 4785163 626 27905 271619 (by decide +kernel) ?_
 refine unitStep72 2095710 2380 478 435207 510334 4769906 628 28612 271132 (by decide +kernel) ?_
 refine unitStep72 2094771 3960 476 434417 514639 4743333 633 30136 270270 (by decide +kernel) ?_
 refine unitStep72 2093191 6362 473 433216 521184 4702273 640 32371 268980 (by decide +kernel) ?_
 refine unitStep72 2090789 9617 469 431588 530053 4645459 653 36141 267269 (by decide +kernel) ?_
 refine unitStep72 2087534 14177 463 429308 542478 4562674 671 41551 264865 (by decide +kernel) ?_
 refine unitStep72 2082974 16500 455 428147 548802 4450754 710 52383 264011 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy691x3row1 : UnitChain72 482079 498722 14004000000000000 691:=by
 refine unitStep72 2096461 1242 481 435776 502589 4805163 620 26294 271744 (by decide +kernel) ?_
 refine unitStep72 2095909 2098 480 435348 504922 4791299 622 26964 271282 (by decide +kernel) ?_
 refine unitStep72 2095053 3095 479 434849 507638 4775307 624 27684 270771 (by decide +kernel) ?_
 refine unitStep72 2094056 4715 477 434039 512053 4748328 630 29399 269892 (by decide +kernel) ?_
 refine unitStep72 2092436 7152 474 432821 518693 4706988 637 31631 268587 (by decide +kernel) ?_
 refine unitStep72 2089999 10442 470 431176 527657 4649929 648 35009 266860 (by decide +kernel) ?_
 refine unitStep72 2086709 15040 464 428877 540186 4566899 667 40592 264438 (by decide +kernel) ?_
 refine unitStep72 2082111 16500 456 428147 544157 4454713 709 52082 264120 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy691x3 {l c:ℕ} (lo:691≤c) (hi:c≤850) (s:3*l≤c):UnitCoupon72 l c 14004000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-23779),283,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy691x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy691x3row1
private theorem unitBuy691x8row0 : UnitChain72 358421 503014 2400000000000000 691:=by
 refine unitStep72 2096461 13144 358 429825 539203 3575163 1582 301824 264373 (by decide +kernel) ?_
 refine unitStep72 2084007 16500 335 428147 548328 3257985 3143 760598 263880 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy691x8row1 : UnitChain72 360721 498368 2400000000000000 691:=by
 refine unitStep72 2096461 13217 360 429788 534758 3595163 1535 288084 264327 (by decide +kernel) ?_
 refine unitStep72 2083934 16500 337 428147 543684 3277474 2955 705122 263889 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy691x8 {l c:ℕ} (lo:691≤c) (hi:c≤850) (s:8*l≤c):UnitCoupon72 l c 2400000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_67008,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(97579),106,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy691x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy691x8row1
private theorem unitBuy691x36row0 : UnitChain72 304151 502848 900000000000000 691:=by
 refine unitStep72 2096461 16500 303 428147 548130 3025163 12883 3636198 262313 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy691x36row1 : UnitChain72 306451 498202 900000000000000 691:=by
 refine unitStep72 2096461 16500 306 428147 543487 3055163 8992 2486042 262313 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy691x36 {l c:ℕ} (lo:691≤c) (hi:c≤850) (s:36*l≤c):UnitCoupon72 l c 900000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_104493,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(151849),23,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy691x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy691x36row1
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end ProofsUnitTickets72x9

section ProofsUnitTickets72x6
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
private theorem unitBuy304x3row0 : UnitChain72 465204 503020 12000000000000000 304:=by
 refine unitStep72 2096848 5550 465 433622 518615 4647872 658 37277 269015 (by decide +kernel) ?_
 refine unitStep72 2091601 12316 456 430239 537050 4521143 689 46369 265498 (by decide +kernel) ?_
 refine unitStep72 2084835 16500 444 428147 548443 4353781 751 63740 263775 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy304x3row1 : UnitChain72 467504 498374 12000000000000000 304:=by
 refine unitStep72 2096848 5524 467 433635 513900 4667872 651 35390 269031 (by decide +kernel) ?_
 refine unitStep72 2091627 12356 458 430219 532515 4541325 681 44206 265470 (by decide +kernel) ?_
 refine unitStep72 2084795 16500 446 428147 543799 4373501 742 61248 263780 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy304x3 {l c:ℕ} (lo:304≤c) (hi:c≤329) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-9204),109,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy304x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy304x3row1
private theorem unitBuy304x8row0 : UnitChain72 413205 502884 4400000000000000 304:=by
 refine unitStep72 2096848 4249 413 434272 514880 4127872 921 110733 269822 (by decide +kernel) ?_
 refine unitStep72 2092902 8508 406 432143 526483 4030250 980 127741 267686 (by decide +kernel) ?_
 refine unitStep72 2088643 13413 398 429690 539846 3920437 1059 150387 265196 (by decide +kernel) ?_
 refine unitStep72 2083738 16500 390 428147 548253 3806102 1174 183379 263914 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy304x8row1 : UnitChain72 415505 498238 4400000000000000 304:=by
 refine unitStep72 2096848 4573 415 434110 511119 4147872 905 106216 269620 (by decide +kernel) ?_
 refine unitStep72 2092578 8928 408 431933 522984 4047982 964 123163 267468 (by decide +kernel) ?_
 refine unitStep72 2088223 13834 400 429480 536350 3937497 1040 144974 264990 (by decide +kernel) ?_
 refine unitStep72 2083317 16500 391 428147 543608 3813155 1166 181068 263968 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy304x8 {l c:ℕ} (lo:304≤c) (hi:c≤329) (s:8*l≤c):UnitCoupon72 l c 4400000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_33222,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(42795),41,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy304x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy304x8row1
private theorem unitBuy304x36row0 : UnitChain72 388905 502820 2627000000000000 304:=by
 refine unitStep72 2096848 1100 389 435847 506208 3887872 1160 179706 271782 (by decide +kernel) ?_
 refine unitStep72 2096051 2226 387 435284 509276 3862293 1185 186948 271184 (by decide +kernel) ?_
 refine unitStep72 2094925 3488 385 434653 512714 3834411 1213 195104 270543 (by decide +kernel) ?_
 refine unitStep72 2093663 4820 383 433987 516343 3805577 1244 204108 269878 (by decide +kernel) ?_
 refine unitStep72 2092331 6202 381 433296 520108 3776253 1278 213944 269190 (by decide +kernel) ?_
 refine unitStep72 2090949 8081 378 432356 525227 3736579 1326 227855 268200 (by decide +kernel) ?_
 refine unitStep72 2089070 10210 375 431292 531028 3693426 1384 244613 267122 (by decide +kernel) ?_
 refine unitStep72 2086941 13000 371 429897 538629 3638523 1466 268246 265668 (by decide +kernel) ?_
 refine unitStep72 2084151 16500 366 428147 548165 3568993 1587 303146 263862 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy304x36row1 : UnitChain72 391205 498174 2627000000000000 304:=by
 refine unitStep72 2096848 1419 391 435687 502434 3907872 1135 172401 271583 (by decide +kernel) ?_
 refine unitStep72 2095732 2646 389 435074 505776 3880060 1160 179707 270963 (by decide +kernel) ?_
 refine unitStep72 2094505 3930 387 434432 509275 3851471 1189 188067 270323 (by decide +kernel) ?_
 refine unitStep72 2093221 5254 385 433770 512882 3822483 1219 196768 269665 (by decide +kernel) ?_
 refine unitStep72 2091897 7052 382 432871 517780 3783215 1262 209223 268718 (by decide +kernel) ?_
 refine unitStep72 2090099 9078 379 431858 523300 3740629 1313 223979 267692 (by decide +kernel) ?_
 refine unitStep72 2088073 11720 375 430537 530498 3686447 1385 244744 266315 (by decide +kernel) ?_
 refine unitStep72 2085431 14727 371 429033 538691 3627953 1473 270101 264792 (by decide +kernel) ?_
 refine unitStep72 2082424 16500 365 428147 543518 3546904 1648 320974 264081 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy304x36 {l c:ℕ} (lo:304≤c) (hi:c≤329) (s:36*l≤c):UnitCoupon72 l c 2627000000000000:=by
 refine ⟨⟨_,?_,_,ticket72_52257,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(67095),9,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy304x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy304x36row1
private theorem unitBuy330x3row0 : UnitChain72 466463 503050 12000000000000000 330:=by
 refine unitStep72 2096822 5040 466 433877 517256 4657690 656 36668 269334 (by decide +kernel) ?_
 refine unitStep72 2092111 11116 458 430839 533811 4544713 684 44810 266174 (by decide +kernel) ?_
 refine unitStep72 2086035 16500 447 428147 548476 4392181 733 58777 263624 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy330x3row1 : UnitChain72 468763 498404 12000000000000000 330:=by
 refine unitStep72 2096822 4482 469 434156 511091 4687690 648 34370 269681 (by decide +kernel) ?_
 refine unitStep72 2092669 10418 461 431188 527265 4578619 673 41746 266534 (by decide +kernel) ?_
 refine unitStep72 2086733 16500 451 428147 543834 4437067 713 53315 263535 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy330x3 {l c:ℕ} (lo:330≤c) (hi:c≤374) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-10463),124,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy330x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy330x3row1
private theorem unitBuy330x8row0 : UnitChain72 409342 502894 3586000000000000 330:=by
 refine unitStep72 2096822 750 409 436022 505348 4087690 967 123820 272004 (by decide +kernel) ?_
 refine unitStep72 2096401 1296 408 435749 506835 4074743 976 126371 271718 (by decide +kernel) ?_
 refine unitStep72 2095855 1486 408 435654 507353 4070921 978 126998 271670 (by decide +kernel) ?_
 refine unitStep72 2095665 1953 407 435420 508625 4059591 986 129262 271403 (by decide +kernel) ?_
 refine unitStep72 2095198 2518 406 435138 510165 4046322 994 131630 271112 (by decide +kernel) ?_
 refine unitStep72 2094633 3120 405 434837 511805 4032367 1004 134489 270810 (by decide +kernel) ?_
 refine unitStep72 2094031 3738 404 434528 513488 4018153 1014 137375 270503 (by decide +kernel) ?_
 refine unitStep72 2093413 4363 403 434215 515191 4003827 1024 140280 270193 (by decide +kernel) ?_
 refine unitStep72 2092788 4994 402 433900 516910 3989452 1035 143428 269882 (by decide +kernel) ?_
 refine unitStep72 2092157 5630 401 433582 518643 3975035 1046 146593 269568 (by decide +kernel) ?_
 refine unitStep72 2091521 6270 400 433262 520387 3960583 1056 149550 269252 (by decide +kernel) ?_
 refine unitStep72 2090881 6915 399 432939 522144 3946103 1068 152975 268933 (by decide +kernel) ?_
 refine unitStep72 2090236 7985 397 432404 525059 3921588 1088 158720 268352 (by decide +kernel) ?_
 refine unitStep72 2089166 9221 395 431786 528426 3894098 1111 165367 267722 (by decide +kernel) ?_
 refine unitStep72 2087930 10534 393 431130 532003 3865446 1136 172602 267067 (by decide +kernel) ?_
 refine unitStep72 2086617 11893 391 430450 535706 3836255 1165 180865 266393 (by decide +kernel) ?_
 refine unitStep72 2085258 13734 388 429530 540721 3796742 1203 191861 265428 (by decide +kernel) ?_
 refine unitStep72 2083417 15804 385 428495 546361 3753855 1251 205566 264384 (by decide +kernel) ?_
 refine unitStep72 2081347 16500 381 428147 548254 3699365 1332 229043 264217 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy330x8row1 : UnitChain72 411642 498248 3586000000000000 330:=by
 refine unitStep72 2096822 702 412 436046 500574 4117690 944 117206 272034 (by decide +kernel) ?_
 refine unitStep72 2096449 1227 411 435783 502004 4105079 952 119489 271754 (by decide +kernel) ?_
 refine unitStep72 2095924 1806 410 435494 503582 4091404 960 121831 271462 (by decide +kernel) ?_
 refine unitStep72 2095345 2406 409 435194 505216 4077351 969 124423 271163 (by decide +kernel) ?_
 refine unitStep72 2094745 3014 408 434890 506873 4063151 978 127034 270862 (by decide +kernel) ?_
 refine unitStep72 2094137 3628 407 434583 508545 4048895 988 129884 270558 (by decide +kernel) ?_
 refine unitStep72 2093523 4246 406 434274 510229 4034597 997 132526 270253 (by decide +kernel) ?_
 refine unitStep72 2092905 5273 404 433760 513027 4010271 1014 137409 269693 (by decide +kernel) ?_
 refine unitStep72 2091878 6044 403 433375 515127 3993082 1026 140908 269347 (by decide +kernel) ?_
 refine unitStep72 2091107 7139 401 432827 518110 3967685 1045 146368 268765 (by decide +kernel) ?_
 refine unitStep72 2090012 8360 399 432217 521437 3940020 1067 152676 268148 (by decide +kernel) ?_
 refine unitStep72 2088791 9640 397 431577 524924 3911473 1091 159547 267511 (by decide +kernel) ?_
 refine unitStep72 2087511 10955 395 430919 528507 3882513 1115 166507 266859 (by decide +kernel) ?_
 refine unitStep72 2086196 12734 392 430030 533353 3843308 1150 176595 265927 (by decide +kernel) ?_
 refine unitStep72 2084417 14723 389 429035 538772 3800855 1192 188638 264924 (by decide +kernel) ?_
 refine unitStep72 2082428 16500 386 428147 543613 3756932 1242 202980 264080 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy330x8 {l c:ℕ} (lo:330≤c) (hi:c≤374) (s:8*l≤c):UnitCoupon72 l c 3586000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_46455,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(46658),46,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy330x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy330x8row1
private theorem unitBuy330x36row0 : UnitChain72 383422 502822 2341000000000000 330:=by
 refine unitStep72 2096822 764 383 436015 505288 3827690 1239 202813 271995 (by decide +kernel) ?_
 refine unitStep72 2096387 924 383 435935 505724 3824645 1243 203962 271952 (by decide +kernel) ?_
 refine unitStep72 2096227 1411 382 435691 507051 3813525 1255 207457 271668 (by decide +kernel) ?_
 refine unitStep72 2095740 2024 381 435385 508721 3800116 1270 211835 271350 (by decide +kernel) ?_
 refine unitStep72 2095127 2690 380 435052 510535 3785825 1287 216769 271014 (by decide +kernel) ?_
 refine unitStep72 2094461 3380 379 434707 512415 3771163 1305 221993 270671 (by decide +kernel) ?_
 refine unitStep72 2093771 4088 378 434353 514344 3756333 1324 227493 270319 (by decide +kernel) ?_
 refine unitStep72 2093063 4808 377 433993 516306 3741377 1343 233031 269962 (by decide +kernel) ?_
 refine unitStep72 2092343 6000 375 433397 519553 3716337 1376 242614 269314 (by decide +kernel) ?_
 refine unitStep72 2091151 7401 373 432696 523371 3687993 1417 254469 268597 (by decide +kernel) ?_
 refine unitStep72 2089750 8918 371 431938 527504 3658186 1462 267525 267836 (by decide +kernel) ?_
 refine unitStep72 2088233 11016 368 430889 533220 3617567 1528 286632 266730 (by decide +kernel) ?_
 refine unitStep72 2086135 13965 364 429414 541255 3562881 1629 315746 265173 (by decide +kernel) ?_
 refine unitStep72 2083186 16500 359 428147 548160 3492238 1804 366564 263984 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy330x36row1 : UnitChain72 385722 498176 2341000000000000 330:=by
 refine unitStep72 2096822 642 386 436076 500313 3857690 1200 191418 272071 (by decide +kernel) ?_
 refine unitStep72 2096509 1174 385 435810 501762 3845499 1213 195169 271780 (by decide +kernel) ?_
 refine unitStep72 2095977 1791 384 435501 503443 3831775 1227 199270 271464 (by decide +kernel) ?_
 refine unitStep72 2095360 2443 383 435175 505219 3817456 1243 203904 271137 (by decide +kernel) ?_
 refine unitStep72 2094708 3114 382 434840 507047 3802892 1259 208577 270804 (by decide +kernel) ?_
 refine unitStep72 2094037 3797 381 434498 508908 3788195 1277 213758 270465 (by decide +kernel) ?_
 refine unitStep72 2093354 4933 379 433930 512003 3763414 1306 222197 269846 (by decide +kernel) ?_
 refine unitStep72 2092218 6262 377 433266 515624 3735462 1342 232614 269167 (by decide +kernel) ?_
 refine unitStep72 2090889 7692 375 432551 519520 3706159 1381 243953 268450 (by decide +kernel) ?_
 refine unitStep72 2089459 9668 372 431563 524903 3666149 1439 260732 267408 (by decide +kernel) ?_
 refine unitStep72 2087483 11935 369 430429 531080 3622317 1510 281221 266256 (by decide +kernel) ?_
 refine unitStep72 2085216 14932 365 428931 539246 3566448 1610 310071 264694 (by decide +kernel) ?_
 refine unitStep72 2082219 16500 359 428147 543514 3485469 1829 373932 264107 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy330x36 {l c:ℕ} (lo:330≤c) (hi:c≤374) (s:36*l≤c):UnitCoupon72 l c 2341000000000000:=by
 refine ⟨⟨_,?_,_,ticket72_72578,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(72578),10,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy330x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy330x36row1
private theorem unitBuy375x3row0 : UnitChain72 468393 503096 12000000000000000 375:=by
 refine unitStep72 2096777 4012 468 434391 514501 4677375 653 35645 269979 (by decide +kernel) ?_
 refine unitStep72 2093139 8681 462 432056 527223 4591909 671 41137 267548 (by decide +kernel) ?_
 refine unitStep72 2088470 15054 453 428870 544587 4469226 703 50462 264206 (by decide +kernel) ?_
 refine unitStep72 2082097 16500 442 428147 548517 4314615 772 69488 264122 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy375x3row1 : UnitChain72 470693 498450 12000000000000000 375:=by
 refine unitStep72 2096777 3433 471 434680 508280 4707375 644 33167 270338 (by decide +kernel) ?_
 refine unitStep72 2093718 7932 465 432431 520538 4625962 661 38306 267939 (by decide +kernel) ?_
 refine unitStep72 2089219 13849 457 429472 536660 4514469 689 46456 264854 (by decide +kernel) ?_
 refine unitStep72 2083302 16500 446 428147 543875 4363050 748 62860 263969 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy375x3 {l c:ℕ} (lo:375≤c) (hi:c≤443) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-12393),147,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy375x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy375x3row1
private theorem unitBuy375x8row0 : UnitChain72 403069 502912 3400000000000000 375:=by
 refine unitStep72 2096777 1836 403 435479 508320 4027375 1013 137049 271333 (by decide +kernel) ?_
 refine unitStep72 2095315 3566 400 434614 513033 3987141 1042 145445 270444 (by decide +kernel) ?_
 refine unitStep72 2093585 5416 397 433689 518074 3945031 1074 154740 269517 (by decide +kernel) ?_
 refine unitStep72 2091735 7339 394 432727 523313 3902081 1110 165132 268560 (by decide +kernel) ?_
 refine unitStep72 2089812 9756 390 431519 529897 3848620 1159 179228 267308 (by decide +kernel) ?_
 refine unitStep72 2087395 12425 386 430184 537169 3791701 1216 195662 265965 (by decide +kernel) ?_
 refine unitStep72 2084726 15743 381 428525 546209 3723018 1294 218070 264255 (by decide +kernel) ?_
 refine unitStep72 2081408 16500 375 428147 548266 3639792 1440 260359 264210 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy375x8row1 : UnitChain72 405369 498266 3400000000000000 375:=by
 refine unitStep72 2096777 2176 405 435309 504603 4047375 993 131353 271121 (by decide +kernel) ?_
 refine unitStep72 2094975 4013 402 434390 509608 4004761 1023 140010 270210 (by decide +kernel) ?_
 refine unitStep72 2093138 5887 399 433453 514713 3961902 1057 149713 269281 (by decide +kernel) ?_
 refine unitStep72 2091264 8220 395 432287 521069 3908784 1098 161654 268075 (by decide +kernel) ?_
 refine unitStep72 2088931 10776 391 431009 528033 3852453 1149 176305 266789 (by decide +kernel) ?_
 refine unitStep72 2086375 13930 386 429432 536626 3784561 1217 195842 265165 (by decide +kernel) ?_
 refine unitStep72 2083221 16500 381 428147 543626 3712483 1307 221792 263980 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy375x8 {l c:ℕ} (lo:375≤c) (hi:c≤443) (s:8*l≤c):UnitCoupon72 l c 3400000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_46455,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(52931),55,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy375x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy375x8row1
private theorem unitBuy375x36row0 : UnitChain72 373341 502826 1957000000000000 375:=by
 refine unitStep72 2096777 722 373 436036 505168 3727375 1396 248929 272027 (by decide +kernel) ?_
 refine unitStep72 2096429 857 373 435968 505536 3724939 1400 250089 271988 (by decide +kernel) ?_
 refine unitStep72 2096294 1364 372 435715 506917 3713994 1416 254719 271690 (by decide +kernel) ?_
 refine unitStep72 2095787 2022 371 435386 508709 3700445 1436 260547 271345 (by decide +kernel) ?_
 refine unitStep72 2095129 2746 370 435024 510682 3685839 1458 266976 270979 (by decide +kernel) ?_
 refine unitStep72 2094405 3506 369 434644 512753 3670771 1482 273964 270599 (by decide +kernel) ?_
 refine unitStep72 2093645 4289 368 434252 514886 3655451 1507 281254 270210 (by decide +kernel) ?_
 refine unitStep72 2092862 5580 366 433607 518404 3629970 1550 293765 269508 (by decide +kernel) ?_
 refine unitStep72 2091571 7117 364 432838 522591 3600933 1604 309422 268719 (by decide +kernel) ?_
 refine unitStep72 2090034 9326 361 431734 528610 3560174 1685 332910 267546 (by decide +kernel) ?_
 refine unitStep72 2087825 12488 357 430153 537226 3504711 1810 369073 265872 (by decide +kernel) ?_
 refine unitStep72 2084663 16500 351 428147 548156 3422577 2053 439522 263797 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy375x36row1 : UnitChain72 375641 498180 1957000000000000 375:=by
 refine unitStep72 2096777 964 375 435915 501183 3747375 1360 238274 271876 (by decide +kernel) ?_
 refine unitStep72 2096187 1634 374 435580 503009 3733245 1379 243824 271535 (by decide +kernel) ?_
 refine unitStep72 2095517 2343 373 435225 504941 3718555 1400 249929 271179 (by decide +kernel) ?_
 refine unitStep72 2094808 3074 372 434860 506932 3703592 1421 256086 270816 (by decide +kernel) ?_
 refine unitStep72 2094077 3823 371 434485 508973 3688475 1444 262772 270444 (by decide +kernel) ?_
 refine unitStep72 2093328 5060 369 433867 512343 3663232 1483 274119 269771 (by decide +kernel) ?_
 refine unitStep72 2092091 6524 367 433135 516332 3634573 1531 288061 269021 (by decide +kernel) ?_
 refine unitStep72 2090627 8622 364 432086 522048 3594325 1604 309218 267907 (by decide +kernel) ?_
 refine unitStep72 2088529 11081 361 430856 528748 3549639 1694 335298 266651 (by decide +kernel) ?_
 refine unitStep72 2086070 14946 356 428924 539279 3482426 1850 380320 264577 (by decide +kernel) ?_
 refine unitStep72 2082205 16500 349 428147 543508 3385371 2235 493174 264108 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy375x36 {l c:ℕ} (lo:375≤c) (hi:c≤443) (s:36*l≤c):UnitCoupon72 l c 1957000000000000:=by
 refine ⟨⟨_,?_,_,ticket72_72578,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(82659),12,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy375x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy375x36row1
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end ProofsUnitTickets72x6

section ProofsUnitTickets72x3
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
private theorem unitBuy222x3row0 : UnitChain72 462575 502958 12000000000000000 222:=by
 refine unitStep72 2096930 6552 463 433121 521282 4628446 662 38494 268383 (by decide +kernel) ?_
 refine unitStep72 2090599 15158 451 428818 544730 4464129 704 50753 263873 (by decide +kernel) ?_
 refine unitStep72 2081993 16500 436 428147 548373 4253887 804 78364 264135 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy222x3row1 : UnitChain72 464875 498312 12000000000000000 222:=by
 refine unitStep72 2096930 6539 465 433127 516603 4648446 655 36597 268390 (by decide +kernel) ?_
 refine unitStep72 2090612 14749 454 429022 538972 4494220 693 47717 264123 (by decide +kernel) ?_
 refine unitStep72 2082402 16500 439 428147 543730 4286750 786 73376 264083 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy222x3 {l c:ℕ} (lo:222≤c) (hi:c≤235) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-6575),78,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy222x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy222x3row1
private theorem unitBuy222x8row0 : UnitChain72 424467 502860 5250000000000000 222:=by
 refine unitStep72 2096930 3758 425 434518 513530 4248446 844 88833 270117 (by decide +kernel) ?_
 refine unitStep72 2093393 7894 418 432450 524798 4153687 890 102081 268004 (by decide +kernel) ?_
 refine unitStep72 2089257 12285 411 430254 536760 4054735 946 118117 265814 (by decide +kernel) ?_
 refine unitStep72 2084866 16500 403 428147 548242 3943998 1023 140135 263771 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy222x8row1 : UnitChain72 426767 498214 5250000000000000 222:=by
 refine unitStep72 2096930 4061 427 434366 509712 4268446 832 85404 269928 (by decide +kernel) ?_
 refine unitStep72 2093090 8300 420 432247 521260 4171566 876 98184 267791 (by decide +kernel) ?_
 refine unitStep72 2088851 13130 412 429832 534419 4061893 937 115585 265344 (by decide +kernel) ?_
 refine unitStep72 2084021 16500 404 428147 543597 3948083 1020 139287 263878 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy222x8 {l c:ℕ} (lo:222≤c) (hi:c≤235) (s:8*l≤c):UnitCoupon72 l c 5250000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_25057,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(31533),29,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy222x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy222x8row1
private theorem unitBuy222x36row0 : UnitChain72 407131 502814 3743000000000000 222:=by
 refine unitStep72 2096930 2602 407 435096 510315 4068446 974 125852 270836 (by decide +kernel) ?_
 refine unitStep72 2094549 5062 403 433866 517017 4011779 1012 136835 269613 (by decide +kernel) ?_
 refine unitStep72 2092089 7590 399 432602 523904 3954559 1054 148965 268359 (by decide +kernel) ?_
 refine unitStep72 2089561 10622 394 431086 532164 3886863 1111 165272 266804 (by decide +kernel) ?_
 refine unitStep72 2086529 13933 389 429430 541185 3815639 1176 184014 265143 (by decide +kernel) ?_
 refine unitStep72 2083218 16500 383 428147 548176 3732462 1276 212826 263980 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy222x36row1 : UnitChain72 409431 498168 3743000000000000 222:=by
 refine unitStep72 2096930 2540 410 435127 505503 4098446 950 119000 270875 (by decide +kernel) ?_
 refine unitStep72 2094611 5362 405 433716 513190 4032213 992 131134 269419 (by decide +kernel) ?_
 refine unitStep72 2091789 8413 400 432190 521502 3962459 1042 145524 267887 (by decide +kernel) ?_
 refine unitStep72 2088738 11621 395 430586 530242 3891102 1100 162168 266291 (by decide +kernel) ?_
 refine unitStep72 2085530 15426 389 428684 540609 3808646 1176 183962 264349 (by decide +kernel) ?_
 refine unitStep72 2081725 16500 382 428147 543529 3712011 1311 222940 264169 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy222x36 {l c:ℕ} (lo:222≤c) (hi:c≤235) (s:36*l≤c):UnitCoupon72 l c 3743000000000000:=by
 refine ⟨⟨_,?_,_,ticket72_39514,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(48869),6,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy222x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy222x36row1
private theorem unitBuy236x3row0 : UnitChain72 463582 502982 12000000000000000 236:=by
 refine unitStep72 2096916 6042 464 433376 519917 4638348 660 37880 268701 (by decide +kernel) ?_
 refine unitStep72 2091109 13983 453 429405 541553 4487699 699 49167 264532 (by decide +kernel) ?_
 refine unitStep72 2083168 16500 439 428147 548400 4292112 783 72533 263986 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy236x3row1 : UnitChain72 465882 498336 12000000000000000 236:=by
 refine unitStep72 2096916 6023 466 433385 515221 4658348 654 36180 268712 (by decide +kernel) ?_
 refine unitStep72 2091128 13556 456 429619 535746 4517832 687 45954 264793 (by decide +kernel) ?_
 refine unitStep72 2083595 16500 442 428147 543757 4325101 766 67836 263932 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy236x3 {l c:ℕ} (lo:236≤c) (hi:c≤271) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-7582),90,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy236x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy236x3row1
private theorem unitBuy236x8row0 : UnitChain72 422373 502868 4421000000000000 236:=by
 refine unitStep72 2096916 726 422 436034 505270 4218348 874 97188 272007 (by decide +kernel) ?_
 refine unitStep72 2096425 898 422 435948 505738 4214911 876 97756 271963 (by decide +kernel) ?_
 refine unitStep72 2096253 1359 421 435717 506994 4203707 882 99455 271697 (by decide +kernel) ?_
 refine unitStep72 2095792 1922 420 435436 508528 4190480 888 101243 271407 (by decide +kernel) ?_
 refine unitStep72 2095229 2522 419 435136 510162 4176539 896 103501 271106 (by decide +kernel) ?_
 refine unitStep72 2094629 3135 418 434829 511833 4162339 903 105563 270801 (by decide +kernel) ?_
 refine unitStep72 2094016 3754 417 434520 513519 4148048 911 107857 270495 (by decide +kernel) ?_
 refine unitStep72 2093397 4376 416 434209 515213 4133715 919 110163 270188 (by decide +kernel) ?_
 refine unitStep72 2092775 5001 415 433896 516916 4119361 928 112700 269879 (by decide +kernel) ?_
 refine unitStep72 2092150 5628 414 433583 518624 4104986 935 114812 269570 (by decide +kernel) ?_
 refine unitStep72 2091523 6256 413 433269 520335 4090597 944 117374 269260 (by decide +kernel) ?_
 refine unitStep72 2090895 6888 412 432953 522057 4076201 953 119948 268949 (by decide +kernel) ?_
 refine unitStep72 2090263 7932 410 432431 524901 4051777 968 124268 268382 (by decide +kernel) ?_
 refine unitStep72 2089219 8718 409 432038 527043 4034469 979 127456 268028 (by decide +kernel) ?_
 refine unitStep72 2088433 9829 407 431482 530069 4008967 996 132332 267439 (by decide +kernel) ?_
 refine unitStep72 2087322 11065 405 430864 533437 3981190 1015 137810 266815 (by decide +kernel) ?_
 refine unitStep72 2086086 12358 403 430218 536959 3952538 1036 143832 266174 (by decide +kernel) ?_
 refine unitStep72 2084793 13684 401 429555 540572 3923487 1059 150384 265518 (by decide +kernel) ?_
 refine unitStep72 2083467 15468 398 428663 545432 3884205 1090 159301 264585 (by decide +kernel) ?_
 refine unitStep72 2081683 16500 395 428147 548242 3841717 1134 171873 264175 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy236x8row1 : UnitChain72 424673 498222 4421000000000000 236:=by
 refine unitStep72 2096916 658 425 436068 500441 4248348 856 92035 272049 (by decide +kernel) ?_
 refine unitStep72 2096493 1206 424 435794 501934 4235387 862 93779 271762 (by decide +kernel) ?_
 refine unitStep72 2095945 1798 423 435498 503547 4221551 869 95780 271464 (by decide +kernel) ?_
 refine unitStep72 2095353 2406 422 435194 505203 4207407 876 97803 271162 (by decide +kernel) ?_
 refine unitStep72 2094745 3020 421 434887 506876 4193151 883 99840 270858 (by decide +kernel) ?_
 refine unitStep72 2094131 3638 420 434578 508560 4178853 892 102319 270553 (by decide +kernel) ?_
 refine unitStep72 2093513 4256 419 434269 510243 4164527 898 104163 270248 (by decide +kernel) ?_
 refine unitStep72 2092895 4876 418 433959 511932 4150201 906 106450 269942 (by decide +kernel) ?_
 refine unitStep72 2092275 5902 416 433446 514727 4125861 919 110215 269384 (by decide +kernel) ?_
 refine unitStep72 2091249 6670 415 433062 516820 4108679 929 113092 269039 (by decide +kernel) ?_
 refine unitStep72 2090481 7755 413 432519 519776 4083303 945 117614 268463 (by decide +kernel) ?_
 refine unitStep72 2089396 8958 411 431918 523053 4055708 961 122277 267856 (by decide +kernel) ?_
 refine unitStep72 2088193 10211 409 431291 526467 4027287 979 127463 267233 (by decide +kernel) ?_
 refine unitStep72 2086940 11491 407 430651 529954 3998516 999 133161 266601 (by decide +kernel) ?_
 refine unitStep72 2085660 13210 404 429792 534637 3959556 1025 140704 265701 (by decide +kernel) ?_
 refine unitStep72 2083941 15114 401 428840 539824 3917523 1057 149857 264743 (by decide +kernel) ?_
 refine unitStep72 2082037 16500 398 428147 543599 3874195 1097 161257 264130 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy236x8 {l c:ℕ} (lo:236≤c) (hi:c≤271) (s:8*l≤c):UnitCoupon72 l c 4421000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_33222,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(33627),33,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy236x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy236x8row1
private theorem unitBuy236x36row0 : UnitChain72 403743 502816 3269000000000000 236:=by
 refine unitStep72 2096916 428 404 436183 504387 4038348 1010 136189 272193 (by decide +kernel) ?_
 refine unitStep72 2096723 896 403 435949 505662 4026997 1018 138496 271926 (by decide +kernel) ?_
 refine unitStep72 2096255 1060 403 435867 506109 4023721 1020 139111 271884 (by decide +kernel) ?_
 refine unitStep72 2096091 1520 402 435637 507362 4012573 1028 141418 271619 (by decide +kernel) ?_
 refine unitStep72 2095631 1680 402 435557 507798 4009353 1031 142261 271578 (by decide +kernel) ?_
 refine unitStep72 2095471 2141 401 435326 509054 3998233 1039 144577 271311 (by decide +kernel) ?_
 refine unitStep72 2095010 2710 400 435042 510604 3985006 1049 147467 271017 (by decide +kernel) ?_
 refine unitStep72 2094441 3319 399 434737 512263 3971023 1060 150636 270711 (by decide +kernel) ?_
 refine unitStep72 2093832 3946 398 434424 513971 3956760 1071 153836 270399 (by decide +kernel) ?_
 refine unitStep72 2093205 4582 397 434106 515704 3942371 1083 157287 270085 (by decide +kernel) ?_
 refine unitStep72 2092569 5225 396 433784 517456 3927919 1095 160757 269766 (by decide +kernel) ?_
 refine unitStep72 2091926 5874 395 433460 519224 3913418 1107 164248 269446 (by decide +kernel) ?_
 refine unitStep72 2091277 6530 394 433132 521011 3898875 1120 167988 269122 (by decide +kernel) ?_
 refine unitStep72 2090621 7617 392 432588 523972 3874283 1142 174334 268531 (by decide +kernel) ?_
 refine unitStep72 2089534 8446 391 432174 526231 3856674 1158 179002 268156 (by decide +kernel) ?_
 refine unitStep72 2088705 9620 389 431587 529430 3830871 1183 186211 267534 (by decide +kernel) ?_
 refine unitStep72 2087531 10941 387 430926 533029 3802653 1212 194568 266866 (by decide +kernel) ?_
 refine unitStep72 2086210 12340 385 430227 536840 3773406 1245 204011 266169 (by decide +kernel) ?_
 refine unitStep72 2084811 14252 382 429271 542049 3733613 1290 217003 265165 (by decide +kernel) ?_
 refine unitStep72 2082899 16422 379 428186 547962 3690229 1345 232800 264069 (by decide +kernel) ?_
 refine unitStep72 2080729 16500 375 428147 548170 3635039 1450 263323 264296 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy236x36row1 : UnitChain72 406043 498170 3269000000000000 236:=by
 refine unitStep72 2096916 778 406 436008 500697 4058348 991 130718 271974 (by decide +kernel) ?_
 refine unitStep72 2096373 1364 405 435715 502294 4044547 1000 133346 271679 (by decide +kernel) ?_
 refine unitStep72 2095787 1967 404 435413 503937 4030445 1010 136226 271379 (by decide +kernel) ?_
 refine unitStep72 2095184 2578 403 435108 505601 4016224 1020 139126 271077 (by decide +kernel) ?_
 refine unitStep72 2094573 3195 402 434799 507282 4001947 1031 142267 270771 (by decide +kernel) ?_
 refine unitStep72 2093956 3816 401 434489 508974 3987628 1041 145201 270464 (by decide +kernel) ?_
 refine unitStep72 2093335 4443 400 434175 510682 3973281 1052 148376 270154 (by decide +kernel) ?_
 refine unitStep72 2092708 5074 399 433860 512401 3958892 1064 151798 269843 (by decide +kernel) ?_
 refine unitStep72 2092077 6123 397 433335 515259 3934475 1084 157536 269271 (by decide +kernel) ?_
 refine unitStep72 2091028 6915 396 432939 517417 3917132 1098 161624 268914 (by decide +kernel) ?_
 refine unitStep72 2090236 8041 394 432376 520484 3891588 1120 167967 268317 (by decide +kernel) ?_
 refine unitStep72 2089110 9302 392 431746 523920 3863706 1145 175195 267680 (by decide +kernel) ?_
 refine unitStep72 2087849 10630 390 431082 527538 3834879 1174 183475 267018 (by decide +kernel) ?_
 refine unitStep72 2086521 12444 387 430175 532480 3795583 1213 194744 266065 (by decide +kernel) ?_
 refine unitStep72 2084707 14486 384 429154 538043 3752885 1260 208266 265034 (by decide +kernel) ?_
 refine unitStep72 2082665 16500 380 428147 543529 3698591 1331 228727 264050 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy236x36 {l c:ℕ} (lo:236≤c) (hi:c≤271) (s:36*l≤c):UnitCoupon72 l c 3269000000000000:=by
 refine ⟨⟨_,?_,_,ticket72_52257,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(52257),7,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy236x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy236x36row1
private theorem unitBuy272x3row0 : UnitChain72 464477 503004 12000000000000000 272:=by
 refine unitStep72 2096880 6053 464 433370 519969 4638096 660 37886 268698 (by decide +kernel) ?_
 refine unitStep72 2091098 13500 454 429647 540259 4497622 695 48134 264831 (by decide +kernel) ?_
 refine unitStep72 2083651 16500 441 428147 548424 4315493 771 69200 263925 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy272x3row1 : UnitChain72 466777 498358 12000000000000000 272:=by
 refine unitStep72 2096880 5514 467 433640 513857 4668096 651 35384 269033 (by decide +kernel) ?_
 refine unitStep72 2091637 12847 457 429973 533836 4531395 683 44836 265165 (by decide +kernel) ?_
 refine unitStep72 2084304 16500 444 428147 543781 4350064 754 64493 263843 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy272x3 {l c:ℕ} (lo:272≤c) (hi:c≤303) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-8477),101,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy272x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy272x3row1
private theorem unitBuy272x8row0 : UnitChain72 417710 502876 4400000000000000 272:=by
 refine unitStep72 2096880 2224 418 435285 509357 4178096 894 102985 271078 (by decide +kernel) ?_
 refine unitStep72 2094927 4524 414 434135 515623 4124425 924 111586 269899 (by decide +kernel) ?_
 refine unitStep72 2092627 6966 410 432914 522276 4068325 957 121113 268678 (by decide +kernel) ?_
 refine unitStep72 2090185 9488 406 431653 529147 4011231 994 131756 267427 (by decide +kernel) ?_
 refine unitStep72 2087663 12500 401 430147 537352 3943577 1042 145552 265885 (by decide +kernel) ?_
 refine unitStep72 2084651 15767 396 428513 546253 3872493 1100 162122 264250 (by decide +kernel) ?_
 refine unitStep72 2081384 16500 390 428147 548245 3789624 1199 190577 264213 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy272x8row1 : UnitChain72 420010 498230 4400000000000000 272:=by
 refine unitStep72 2096880 2554 420 435120 505613 4198096 880 98976 270872 (by decide +kernel) ?_
 refine unitStep72 2094597 4964 416 433915 512178 4142115 910 107593 269668 (by decide +kernel) ?_
 refine unitStep72 2092187 7434 412 432680 518908 4085245 942 116850 268444 (by decide +kernel) ?_
 refine unitStep72 2089717 10366 407 431214 526895 4017955 984 128934 266943 (by decide +kernel) ?_
 refine unitStep72 2086785 13517 402 429638 535480 3947431 1034 143248 265367 (by decide +kernel) ?_
 refine unitStep72 2083634 16500 396 428147 543605 3865374 1104 163295 263927 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy272x8 {l c:ℕ} (lo:272≤c) (hi:c≤303) (s:8*l≤c):UnitCoupon72 l c 4400000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_33222,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(38290),37,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy272x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy272x8row1
private theorem unitBuy272x36row0 : UnitChain72 395840 502818 2875000000000000 272:=by
 refine unitStep72 2096880 462 396 436166 504474 3958096 1086 158202 272176 (by decide +kernel) ?_
 refine unitStep72 2096689 530 396 436132 504659 3956759 1087 158505 272159 (by decide +kernel) ?_
 refine unitStep72 2096621 962 395 435916 505836 3946283 1096 161081 271898 (by decide +kernel) ?_
 refine unitStep72 2096189 1114 395 435840 506250 3943259 1099 161941 271859 (by decide +kernel) ?_
 refine unitStep72 2096037 1578 394 435608 507514 3932195 1108 164562 271589 (by decide +kernel) ?_
 refine unitStep72 2095573 2156 393 435319 509089 3918947 1121 168241 271289 (by decide +kernel) ?_
 refine unitStep72 2094995 2777 392 435008 510781 3904901 1132 171521 270976 (by decide +kernel) ?_
 refine unitStep72 2094374 3418 391 434688 512527 3890554 1145 175299 270658 (by decide +kernel) ?_
 refine unitStep72 2093733 4071 390 434361 514306 3876067 1159 179335 270334 (by decide +kernel) ?_
 refine unitStep72 2093080 4732 389 434031 516107 3861496 1173 183397 270007 (by decide +kernel) ?_
 refine unitStep72 2092419 5402 388 433696 517932 3846869 1187 187481 269676 (by decide +kernel) ?_
 refine unitStep72 2091749 6080 387 433357 519780 3832179 1203 192059 269341 (by decide +kernel) ?_
 refine unitStep72 2091071 7202 385 432796 522836 3807433 1228 199333 268731 (by decide +kernel) ?_
 refine unitStep72 2089949 8509 383 432142 526397 3779579 1259 208291 268063 (by decide +kernel) ?_
 refine unitStep72 2088642 9910 381 431442 530214 3750430 1293 218133 267363 (by decide +kernel) ?_
 refine unitStep72 2087241 11375 379 430709 534206 3720623 1332 229310 266634 (by decide +kernel) ?_
 refine unitStep72 2085776 13369 376 429712 539638 3680368 1385 244625 265587 (by decide +kernel) ?_
 refine unitStep72 2083782 16140 372 428327 547188 3626410 1465 267636 264131 (by decide +kernel) ?_
 refine unitStep72 2081011 16500 367 428147 548164 3557013 1626 314580 264260 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy272x36row1 : UnitChain72 398140 498172 2875000000000000 272:=by
 refine unitStep72 2096880 802 398 435996 500757 3978096 1064 151815 271964 (by decide +kernel) ?_
 refine unitStep72 2096349 1392 397 435701 502364 3964379 1075 154999 271665 (by decide +kernel) ?_
 refine unitStep72 2095759 2004 396 435395 504031 3950249 1087 158450 271360 (by decide +kernel) ?_
 refine unitStep72 2095147 2629 395 435082 505734 3935965 1099 161925 271049 (by decide +kernel) ?_
 refine unitStep72 2094522 3261 394 434766 507456 3921590 1111 165423 270736 (by decide +kernel) ?_
 refine unitStep72 2093890 3900 393 434447 509197 3907166 1124 169172 270421 (by decide +kernel) ?_
 refine unitStep72 2093251 4545 392 434124 510954 3892693 1137 172942 270101 (by decide +kernel) ?_
 refine unitStep72 2092606 5618 390 433588 513877 3868178 1159 179341 269518 (by decide +kernel) ?_
 refine unitStep72 2091533 6434 389 433180 516101 3850667 1177 184512 269149 (by decide +kernel) ?_
 refine unitStep72 2090717 7594 387 432600 519261 3824955 1203 192014 268533 (by decide +kernel) ?_
 refine unitStep72 2089557 8898 385 431948 522813 3796835 1232 200441 267873 (by decide +kernel) ?_
 refine unitStep72 2088253 10279 383 431257 526576 3767707 1265 209960 267183 (by decide +kernel) ?_
 refine unitStep72 2086872 12172 380 430311 531733 3728040 1313 223772 266188 (by decide +kernel) ?_
 refine unitStep72 2084979 14321 377 429236 537589 3684789 1370 240181 265101 (by decide +kernel) ?_
 refine unitStep72 2082830 16500 373 428147 543524 3629746 1456 265024 264029 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy272x36 {l c:ℕ} (lo:272≤c) (hi:c≤303) (s:36*l≤c):UnitCoupon72 l c 2875000000000000:=by
 refine ⟨⟨_,?_,_,ticket72_52257,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(60160),8,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy272x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy272x36row1
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end ProofsUnitTickets72x3
