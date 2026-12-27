import ProximityPrize.SubmissionBinaryLower.UnitChain72
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
private theorem unitBuy0x3row0 : UnitChain72 459302 502131 12000000000000000 0:=by
 refine unitStep72 2097152 8156 460 432319 524825 460 669 40492 267361 (by decide +kernel) ?_
 refine unitStep72 2088995 16500 445 428147 547555 440 729 57636 263250 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy0x3row1 : UnitChain72 461602 497485 12000000000000000 0:=by
 refine unitStep72 2097152 8161 462 432316 520194 462 662 38580 267358 (by decide +kernel) ?_
 refine unitStep72 2088990 16500 447 428147 542911 442 720 55191 263251 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy0x3 {l c:ℕ} (lo:0≤c) (hi:c≤118) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-3302),39,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy0x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy0x3row1
private theorem unitBuy0x8row0 : UnitChain72 456000 502081 8000000000000000 0:=by
 refine unitStep72 2097152 702 456 436046 504451 456 704 49308 271991 (by decide +kernel) ?_
 refine unitStep72 2096449 1215 455 435789 505849 455 707 50171 271762 (by decide +kernel) ?_
 refine unitStep72 2095936 1712 454 435541 507202 454 710 51035 271519 (by decide +kernel) ?_
 refine unitStep72 2095439 2660 453 435067 509786 452 716 52760 270993 (by decide +kernel) ?_
 refine unitStep72 2094491 3186 452 434804 511219 451 719 53637 270787 (by decide +kernel) ?_
 refine unitStep72 2093965 4128 451 434333 513785 449 725 55378 270269 (by decide +kernel) ?_
 refine unitStep72 2093023 5097 449 433848 516425 447 731 57136 269787 (by decide +kernel) ?_
 refine unitStep72 2092054 6507 447 433143 520267 444 740 59786 269036 (by decide +kernel) ?_
 refine unitStep72 2090644 7940 445 432427 524171 441 750 62671 268328 (by decide +kernel) ?_
 refine unitStep72 2089211 9805 442 431494 529252 437 764 66686 267354 (by decide +kernel) ?_
 refine unitStep72 2087346 11691 439 430551 534390 433 778 70760 266425 (by decide +kernel) ?_
 refine unitStep72 2085460 14434 435 429180 541864 427 801 77361 264970 (by decide +kernel) ?_
 refine unitStep72 2082717 16500 431 428147 547491 421 829 85297 264044 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy0x8row1 : UnitChain72 458300 497435 8000000000000000 0:=by
 refine unitStep72 2097152 378 459 436208 498925 459 694 46453 272193 (by decide +kernel) ?_
 refine unitStep72 2096773 873 458 435960 500273 458 696 47103 271933 (by decide +kernel) ?_
 refine unitStep72 2096278 1376 457 435709 501643 457 699 47956 271684 (by decide +kernel) ?_
 refine unitStep72 2095775 1876 456 435459 503005 456 702 48811 271438 (by decide +kernel) ?_
 refine unitStep72 2095275 2833 455 434980 505613 454 707 50322 270905 (by decide +kernel) ?_
 refine unitStep72 2094318 3364 454 434715 507060 453 710 51192 270699 (by decide +kernel) ?_
 refine unitStep72 2093787 4313 453 434240 509646 451 716 52917 270176 (by decide +kernel) ?_
 refine unitStep72 2092838 5739 451 433527 513531 448 725 55526 269412 (by decide +kernel) ?_
 refine unitStep72 2091412 7634 448 432580 518694 444 737 59044 268419 (by decide +kernel) ?_
 refine unitStep72 2089517 9548 445 431623 523908 440 750 62816 267475 (by decide +kernel) ?_
 refine unitStep72 2087603 11447 442 430673 529082 436 764 66840 266543 (by decide +kernel) ?_
 refine unitStep72 2085704 14202 438 429296 536588 430 786 73155 265082 (by decide +kernel) ?_
 refine unitStep72 2082949 16500 433 428147 542847 424 812 80533 264014 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy0x8 {l c:ℕ} (lo:0≤c) (hi:c≤118) (s:8*l≤c):UnitCoupon72 l c 8000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_0,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(0),14,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy0x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy0x8row1
private theorem unitBuy0x36row0 : UnitChain72 456000 502059 8000000000000000 0:=by
 refine unitStep72 2097152 706 456 436044 504440 456 704 49308 271989 (by decide +kernel) ?_
 refine unitStep72 2096445 1220 455 435787 505840 455 707 50171 271760 (by decide +kernel) ?_
 refine unitStep72 2095931 1718 454 435538 507197 454 710 51034 271516 (by decide +kernel) ?_
 refine unitStep72 2095433 2666 453 435064 509780 452 716 52759 270990 (by decide +kernel) ?_
 refine unitStep72 2094485 3192 452 434801 511213 451 719 53637 270785 (by decide +kernel) ?_
 refine unitStep72 2093959 4134 451 434330 513780 449 725 55378 270266 (by decide +kernel) ?_
 refine unitStep72 2093017 5102 449 433846 516417 447 731 57136 269785 (by decide +kernel) ?_
 refine unitStep72 2092049 6512 447 433141 520258 444 740 59785 269034 (by decide +kernel) ?_
 refine unitStep72 2090639 7946 445 432424 524165 441 750 62670 268325 (by decide +kernel) ?_
 refine unitStep72 2089205 9811 442 431491 529246 437 764 66685 267351 (by decide +kernel) ?_
 refine unitStep72 2087340 11696 439 430549 534382 433 778 70759 266423 (by decide +kernel) ?_
 refine unitStep72 2085455 14439 435 429177 541855 427 801 77360 264967 (by decide +kernel) ?_
 refine unitStep72 2082712 16500 431 428147 547469 421 829 85297 264044 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy0x36row1 : UnitChain72 458300 497413 8000000000000000 0:=by
 refine unitStep72 2097152 384 459 436205 498919 459 694 46452 272190 (by decide +kernel) ?_
 refine unitStep72 2096767 879 458 435957 500268 458 696 47103 271930 (by decide +kernel) ?_
 refine unitStep72 2096272 1381 457 435706 501635 457 699 47955 271681 (by decide +kernel) ?_
 refine unitStep72 2095770 1881 456 435456 502997 456 702 48811 271434 (by decide +kernel) ?_
 refine unitStep72 2095270 2838 455 434978 505605 454 707 50322 270904 (by decide +kernel) ?_
 refine unitStep72 2094313 3369 454 434712 507051 453 710 51191 270696 (by decide +kernel) ?_
 refine unitStep72 2093782 4319 453 434237 509640 451 716 52917 270173 (by decide +kernel) ?_
 refine unitStep72 2092832 5744 451 433525 513523 448 725 55526 269410 (by decide +kernel) ?_
 refine unitStep72 2091407 7640 448 432577 518688 444 737 59044 268416 (by decide +kernel) ?_
 refine unitStep72 2089511 9553 445 431620 523900 440 750 62816 267472 (by decide +kernel) ?_
 refine unitStep72 2087598 11452 442 430671 529074 436 764 66839 266541 (by decide +kernel) ?_
 refine unitStep72 2085699 14207 438 429293 536580 430 786 73154 265079 (by decide +kernel) ?_
 refine unitStep72 2082944 16500 433 428147 542825 424 812 80533 264015 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy0x36 {l c:ℕ} (lo:0≤c) (hi:c≤118) (s:36*l≤c):UnitCoupon72 l c 8000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_0,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(0),3,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy0x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy0x36row1
private theorem unitBuy119x3row0 : UnitChain72 460952 502171 12000000000000000 119:=by
 refine unitStep72 2097033 7652 461 432571 523492 461 667 39873 267688 (by decide +kernel) ?_
 refine unitStep72 2089499 16500 448 428147 547598 443 715 53865 263187 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy119x3row1 : UnitChain72 463252 497525 12000000000000000 119:=by
 refine unitStep72 2097033 7138 464 432828 517448 464 657 37159 268007 (by decide +kernel) ?_
 refine unitStep72 2090013 16138 451 428328 541969 447 700 49684 263344 (by decide +kernel) ?_
 refine unitStep72 2081013 16500 435 428147 542939 424 814 81023 264260 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy119x3 {l c:ℕ} (lo:119≤c) (hi:c≤177) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-4952),59,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy119x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy119x3row1
private theorem unitBuy119x8row0 : UnitChain72 439107 502097 6300000000000000 119:=by
 refine unitStep72 2097033 2520 439 435137 509406 439 773 68696 270874 (by decide +kernel) ?_
 refine unitStep72 2094631 4808 435 433993 515639 434 792 74174 269760 (by decide +kernel) ?_
 refine unitStep72 2092343 7494 431 432650 522957 428 816 81101 268386 (by decide +kernel) ?_
 refine unitStep72 2089657 10622 426 431086 531479 421 847 89987 266792 (by decide +kernel) ?_
 refine unitStep72 2086529 14206 420 429294 541243 413 886 101157 264975 (by decide +kernel) ?_
 refine unitStep72 2082945 16500 414 428147 547490 405 936 115384 264015 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy119x8row1 : UnitChain72 441407 497451 6300000000000000 119:=by
 refine unitStep72 2097033 2346 442 435224 504289 442 759 64782 270982 (by decide +kernel) ?_
 refine unitStep72 2094805 4633 438 434080 510519 437 777 69983 269846 (by decide +kernel) ?_
 refine unitStep72 2092518 7328 434 432733 517862 431 800 76616 268467 (by decide +kernel) ?_
 refine unitStep72 2089823 10458 429 431168 526389 424 829 84971 266872 (by decide +kernel) ?_
 refine unitStep72 2086693 14037 423 429378 536139 416 867 95786 265058 (by decide +kernel) ?_
 refine unitStep72 2083114 16500 417 428147 542847 408 914 109135 263993 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy119x8 {l c:ℕ} (lo:119≤c) (hi:c≤177) (s:8*l≤c):UnitCoupon72 l c 6300000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_16329,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(16893),22,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy119x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy119x8row1
private theorem unitBuy119x36row0 : UnitChain72 429630 502061 5064000000000000 119:=by
 refine unitStep72 2097033 952 430 435921 505087 430 825 83241 271851 (by decide +kernel) ?_
 refine unitStep72 2096199 1826 428 435484 507467 428 834 85821 271414 (by decide +kernel) ?_
 refine unitStep72 2095325 2701 427 435046 509851 426 843 88419 270981 (by decide +kernel) ?_
 refine unitStep72 2094450 3578 425 434608 512240 424 852 91034 270549 (by decide +kernel) ?_
 refine unitStep72 2093573 4454 424 434170 514627 422 862 93880 270117 (by decide +kernel) ?_
 refine unitStep72 2092697 5740 422 433527 518131 419 876 97955 269430 (by decide +kernel) ?_
 refine unitStep72 2091411 7057 420 432868 521719 416 892 102514 268777 (by decide +kernel) ?_
 refine unitStep72 2090094 8380 417 432207 525322 413 908 107121 268125 (by decide +kernel) ?_
 refine unitStep72 2088771 9708 415 431543 528941 410 925 111990 267471 (by decide +kernel) ?_
 refine unitStep72 2087443 11044 413 430875 532580 407 942 116909 266814 (by decide +kernel) ?_
 refine unitStep72 2086107 12804 410 429995 537375 403 967 124041 265895 (by decide +kernel) ?_
 refine unitStep72 2084347 14612 407 429091 542301 399 993 131505 265002 (by decide +kernel) ?_
 refine unitStep72 2082539 16500 404 428147 547444 394 1030 142087 264066 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy119x36row1 : UnitChain72 431930 497415 5064000000000000 119:=by
 refine unitStep72 2097033 1259 432 435767 501280 432 813 79863 271659 (by decide +kernel) ?_
 refine unitStep72 2095892 2156 430 435319 503723 430 822 82426 271248 (by decide +kernel) ?_
 refine unitStep72 2094995 3034 429 434880 506115 428 831 85000 270817 (by decide +kernel) ?_
 refine unitStep72 2094117 4317 427 434238 509611 425 844 88773 270131 (by decide +kernel) ?_
 refine unitStep72 2092834 5629 425 433582 513185 422 858 92807 269481 (by decide +kernel) ?_
 refine unitStep72 2091522 6945 422 432924 516770 419 872 96882 268832 (by decide +kernel) ?_
 refine unitStep72 2090206 8264 420 432265 520363 416 888 101428 268183 (by decide +kernel) ?_
 refine unitStep72 2088887 9586 418 431604 523965 413 904 106020 267532 (by decide +kernel) ?_
 refine unitStep72 2087565 11325 415 430734 528702 409 926 112343 266623 (by decide +kernel) ?_
 refine unitStep72 2085826 13106 412 429844 533554 405 950 119202 265744 (by decide +kernel) ?_
 refine unitStep72 2084045 15324 409 428735 539598 400 981 128111 264601 (by decide +kernel) ?_
 refine unitStep72 2081827 16500 405 428147 542799 395 1022 139769 264156 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy119x36 {l c:ℕ} (lo:119≤c) (hi:c≤177) (s:36*l≤c):UnitCoupon72 l c 5064000000000000:=by
 refine ⟨⟨_,?_,_,ticket72_25644,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(26370),4,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy119x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy119x36row1
private theorem unitBuy178x3row0 : UnitChain72 462183 502199 12000000000000000 178:=by
 refine unitStep72 2096974 7144 462 432825 522136 462 664 39061 268010 (by decide +kernel) ?_
 refine unitStep72 2090007 16049 450 428372 546399 445 708 51891 263399 (by decide +kernel) ?_
 refine unitStep72 2081102 16500 434 428147 547612 423 819 82461 264248 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy178x3row1 : UnitChain72 464483 497553 12000000000000000 178:=by
 refine unitStep72 2096974 6620 465 433087 516065 465 655 36547 268335 (by decide +kernel) ?_
 refine unitStep72 2090531 15128 453 428833 539245 449 694 48000 263900 (by decide +kernel) ?_
 refine unitStep72 2082023 16500 438 428147 542970 428 791 74673 264132 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy178x3 {l c:ℕ} (lo:178≤c) (hi:c≤221) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-6183),73,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy178x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy178x3row1
private theorem unitBuy178x8row0 : UnitChain72 430740 502107 5250000000000000 178:=by
 refine unitStep72 2096974 1418 431 435688 506404 431 818 81281 271568 (by decide +kernel) ?_
 refine unitStep72 2095733 2325 429 435234 508874 429 827 83856 271163 (by decide +kernel) ?_
 refine unitStep72 2094826 3616 427 434589 512392 426 840 87619 270477 (by decide +kernel) ?_
 refine unitStep72 2093535 4936 425 433929 515988 423 854 91642 269822 (by decide +kernel) ?_
 refine unitStep72 2092215 6668 422 433063 520706 419 873 97126 268916 (by decide +kernel) ?_
 refine unitStep72 2090483 8433 419 432180 525515 415 893 102911 268042 (by decide +kernel) ?_
 refine unitStep72 2088718 10208 416 431293 530351 411 915 109208 267168 (by decide +kernel) ?_
 refine unitStep72 2086943 12410 413 430192 536350 406 944 117509 266032 (by decide +kernel) ?_
 refine unitStep72 2084741 14664 409 429065 542491 401 975 126404 264920 (by decide +kernel) ?_
 refine unitStep72 2082487 16500 405 428147 547491 395 1021 139502 264073 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy178x8row1 : UnitChain72 433040 497461 5250000000000000 178:=by
 refine unitStep72 2096974 1718 433 435538 502578 433 806 77926 271381 (by decide +kernel) ?_
 refine unitStep72 2095433 3466 430 434664 507340 429 823 82808 270491 (by decide +kernel) ?_
 refine unitStep72 2093685 5227 427 433783 512137 425 841 87971 269621 (by decide +kernel) ?_
 refine unitStep72 2091924 6988 424 432903 516935 421 859 93202 268754 (by decide +kernel) ?_
 refine unitStep72 2090163 8752 421 432021 521740 417 879 98932 267886 (by decide +kernel) ?_
 refine unitStep72 2088399 10934 418 430930 527686 412 905 106402 266760 (by decide +kernel) ?_
 refine unitStep72 2086217 13160 414 429817 533750 407 934 114663 265661 (by decide +kernel) ?_
 refine unitStep72 2083991 15829 410 428482 541021 401 970 125008 264295 (by decide +kernel) ?_
 refine unitStep72 2081322 16500 405 428147 542845 394 1032 142617 264221 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy178x8 {l c:ℕ} (lo:178≤c) (hi:c≤221) (s:8*l≤c):UnitCoupon72 l c 5250000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_25057,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(25260),27,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy178x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy178x8row1
private theorem unitBuy178x36row0 : UnitChain72 416486 502065 4020000000000000 178:=by
 refine unitStep72 2096974 501 417 436146 503848 417 908 106811 272139 (by decide +kernel) ?_
 refine unitStep72 2096650 922 416 435936 504995 416 914 108506 271919 (by decide +kernel) ?_
 refine unitStep72 2096229 1349 415 435722 506158 415 919 109992 271707 (by decide +kernel) ?_
 refine unitStep72 2095802 1378 415 435708 506237 415 919 110008 271745 (by decide +kernel) ?_
 refine unitStep72 2095773 1381 415 435706 506245 415 919 110008 271746 (by decide +kernel) ?_
 refine unitStep72 2095770 1780 414 435507 507332 414 925 111704 271498 (by decide +kernel) ?_
 refine unitStep72 2095371 2208 414 435293 508499 413 931 113418 271283 (by decide +kernel) ?_
 refine unitStep72 2094943 2638 413 435078 509670 412 936 114920 271070 (by decide +kernel) ?_
 refine unitStep72 2094513 3069 412 434862 510844 411 942 116647 270857 (by decide +kernel) ?_
 refine unitStep72 2094082 3903 411 434445 513116 409 954 120102 270393 (by decide +kernel) ?_
 refine unitStep72 2093248 4365 410 434214 514374 408 961 122082 270213 (by decide +kernel) ?_
 refine unitStep72 2092786 5206 409 433794 516666 406 973 125574 269751 (by decide +kernel) ?_
 refine unitStep72 2091945 5672 408 433561 517935 405 980 127574 269569 (by decide +kernel) ?_
 refine unitStep72 2091479 6112 407 433341 519134 404 986 129344 269356 (by decide +kernel) ?_
 refine unitStep72 2091039 6960 406 432917 521444 402 1000 133328 268885 (by decide +kernel) ?_
 refine unitStep72 2090191 7842 404 432476 523847 400 1013 137132 268447 (by decide +kernel) ?_
 refine unitStep72 2089309 8731 403 432031 526269 398 1028 141411 268008 (by decide +kernel) ?_
 refine unitStep72 2088420 10045 401 431374 529849 395 1050 147752 267307 (by decide +kernel) ?_
 refine unitStep72 2087106 11402 399 430696 533546 392 1074 154631 266635 (by decide +kernel) ?_
 refine unitStep72 2085749 12778 396 430008 537294 389 1099 161808 265957 (by decide +kernel) ?_
 refine unitStep72 2084373 14173 394 429310 541095 386 1125 169287 265269 (by decide +kernel) ?_
 refine unitStep72 2082978 16030 391 428382 546154 382 1162 179891 264300 (by decide +kernel) ?_
 refine unitStep72 2081121 16500 388 428147 547432 377 1227 198594 264246 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy178x36row1 : UnitChain72 418786 497419 4020000000000000 178:=by
 refine unitStep72 2096974 845 419 435974 500142 419 893 102540 271924 (by decide +kernel) ?_
 refine unitStep72 2096306 1288 418 435753 501349 418 899 104230 271735 (by decide +kernel) ?_
 refine unitStep72 2095863 1716 417 435539 502514 417 904 105702 271526 (by decide +kernel) ?_
 refine unitStep72 2095435 2542 416 435126 504765 415 915 108862 271067 (by decide +kernel) ?_
 refine unitStep72 2094609 2998 415 434898 506007 414 920 110363 270889 (by decide +kernel) ?_
 refine unitStep72 2094153 3829 414 434482 508271 412 932 113773 270430 (by decide +kernel) ?_
 refine unitStep72 2093322 4688 412 434053 510611 410 943 117002 270004 (by decide +kernel) ?_
 refine unitStep72 2092463 5554 411 433620 512971 408 956 120693 269576 (by decide +kernel) ?_
 refine unitStep72 2091597 6422 409 433186 515335 406 968 124188 269148 (by decide +kernel) ?_
 refine unitStep72 2090729 7296 408 432749 517716 404 981 127929 268717 (by decide +kernel) ?_
 refine unitStep72 2089855 8582 406 432106 521220 401 1001 133681 268031 (by decide +kernel) ?_
 refine unitStep72 2088569 9910 404 431442 524838 398 1022 139732 267372 (by decide +kernel) ?_
 refine unitStep72 2087241 11252 401 430771 528493 395 1045 146297 266711 (by decide +kernel) ?_
 refine unitStep72 2085899 12608 399 430093 532188 392 1068 152930 266043 (by decide +kernel) ?_
 refine unitStep72 2084543 13982 397 429406 535931 389 1093 160084 265366 (by decide +kernel) ?_
 refine unitStep72 2083169 15808 394 428493 540906 385 1127 169866 264413 (by decide +kernel) ?_
 refine unitStep72 2081343 16500 391 428147 542789 380 1186 186807 264218 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy178x36 {l c:ℕ} (lo:178≤c) (hi:c≤221) (s:36*l≤c):UnitCoupon72 l c 4020000000000000:=by
 refine ⟨⟨_,?_,_,ticket72_39514,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(39514),6,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy178x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy178x36row1
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
