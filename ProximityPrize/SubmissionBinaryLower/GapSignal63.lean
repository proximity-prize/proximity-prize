import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.UnitChain72
set_option Elab.async false
set_option linter.all false
section ProofsGapSignal63
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open ubY ubY.Mt ubl udD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
local notation "I" => BinaryIRSProfile.Index
noncomputable def u0P (D:Mt):=
 min D.n0 ((318675+2*D.n3 -(D.Mg+1 -5*wY))/4)
theorem Jmo (D:Mt):u0P D<=D.n0:=min_le_left _ _
theorem SGy (D:Mt):
  u0P D=0 \/4*u0P D+(D.Mg+1 -5*wY)<=318675+2*D.n3:=by
 unfold u0P
 omega
def uzw (D:Mt) (F:Finset I):Prop:=
 1476660<=(F \ (Finset.univ.filter fun i=>D.k i=0)).card+u0P D/\
 ∃A:Finset I,1476660<=A.card/\ VJ D.Mg D.k A<82995/\
  ∀i∈A,D.k i≠0→i∈F
theorem Jmp (D:Mt) (A F:Finset I)
  (many:1476660<=A.card)
  (O1:VJ D.Mg D.k A<82995)
  (D1t:∀i∈A,D.k i≠0→i∈F):
  uzw D F:=by
 refine ⟨?_,A,many,O1,D1t⟩
 classical
 let ABn:=Finset.univ.filter fun i=>D.k i=0
 let AmG:=A.filter fun i=>D.k i=0
 let BXT:=A.filter fun i=>D.k i=1
 let A8U:=A.filter fun i=>D.k i=2
 let CMy:=A.filter fun i=>3<=D.k i
 have a0:AmG.card<=D.n0:=by
  unfold n0<;>apply Finset.card_le_card<;>intro i hi<;>exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
 have a3:CMy.card<=D.n3:=by
  unfold n3<;>apply Finset.card_le_card<;>intro i hi<;>exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
 have ss:BXT∪A8U∪CMy⊆F\ABn:=by
  intro i hi
  simp only [BXT,A8U,CMy,Finset.mem_union,Finset.mem_filter] at hi
  have g:i∈A/\D.k i≠0:=by rcases hi with (⟨m,k⟩|⟨m,k⟩)|⟨m,k⟩<;>exact ⟨m,by omega⟩
  exact Finset.mem_sdiff.mpr ⟨D1t i g.1 g.2,fun h=>g.2 (Finset.mem_filter.mp h).2⟩
 have dj:Disjoint BXT A8U:=by
  apply Finset.disjoint_left.mpr
  intro i a b
  have x:=(Finset.mem_filter.mp a).2
  have y:=(Finset.mem_filter.mp b).2
  omega
 have dk:Disjoint (BXT∪A8U) CMy:=by
  apply Finset.disjoint_left.mpr
  intro i a b
  have y:=(Finset.mem_filter.mp b).2
  rcases Finset.mem_union.mp a with a|a<;>have x:=(Finset.mem_filter.mp a).2<;>omega
 have le:=Finset.card_le_card ss
 rw[Finset.card_union_of_disjoint dk,Finset.card_union_of_disjoint dj] at le
 have FLy:A⊆AmG∪(F\ABn):=by
  intro i hi
  by_cases h:D.k i=0
  .exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
  exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨D1t i hi h,fun g=>h (Finset.mem_filter.mp g).2⟩)
 have n:=many.trans ((Finset.card_le_card FLy).trans (Finset.card_union_le _ _))
 change (D.Mg:ℤ)-((1048574:ℕ):ℤ)-((BXT.card+3*A8U.card+5*CMy.card:ℕ):ℤ)+(AmG.card:ℤ)<82995 at O1
 change 1476660<=(F\ABn).card+min D.n0 ((318675+2*D.n3 -(D.Mg+1-5*1048575))/4)
 have hw:D.Mg+1>=5*1048575:=D.ARc
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end ProofsGapSignal63
section ProofsUnitTickets72x0
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
private theorem Lw:ulC 457695 505876 12000000000000000 0:=by
 refine Nj 8663 457 679 43242 ?_
 refine Nj 16500 442 748 62831 ?_
 exact unZ
private theorem Lx:ulC 458514 504476 12000000000000000 0:=by
 refine Nj 8475 458 676 42388 ?_
 refine Nj 16500 443 743 61432 ?_
 exact unZ
private theorem M5:ulC 459522 502822 12000000000000000 0:=by
 refine Nj 8340 459 672 41339 ?_
 refine Nj 16500 444 737 59853 ?_
 exact unZ
private theorem L7:ulC 460566 500785 12000000000000000 0:=by
 refine Nj 8285 460 669 40480 ?_
 refine Nj 16500 445 733 58704 ?_
 exact unZ
private theorem K4:ulC 461602 498676 12000000000000000 0:=by
 refine Nj 8242 461 665 39430 ?_
 refine Nj 16500 446 728 57363 ?_
 exact unZ
theorem S78 {l c:ℕ} (lo:0<=c) (hi:c<=118) (s:3*l<=c):uvC l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,Dtl,by unfold uxU;omega⟩,?_⟩
 .decide
 intro Kw
 refine ⟨(-3302),39,by omega,by omega,?_,?_,?_,?_,?_⟩
 .exact una (by exact_mod_cast lo) Lw
 .exact una (by exact_mod_cast lo) Lx
 .exact una (by exact_mod_cast lo) M5
 .exact una (by exact_mod_cast lo) L7
 .exact una (by exact_mod_cast lo) K4
private theorem M8:ulC 454393 505826 8000000000000000 0:=by
 refine Nj 580 454 713 51737 ?_
 refine Nj 1264 453 717 52913 ?_
 refine Nj 1986 452 721 54114 ?_
 refine Nj 3169 450 729 56400 ?_
 refine Nj 4523 448 738 59002 ?_
 refine Nj 5933 446 747 61662 ?_
 refine Nj 7796 443 761 65663 ?_
 refine Nj 9816 440 776 70022 ?_
 refine Nj 12320 436 797 76021 ?_
 refine Nj 14994 432 820 82660 ?_
 refine Nj 16500 427 858 93321 ?_
 exact unZ
private theorem M9:ulC 455212 504426 8000000000000000 0:=by
 refine Nj 446 455 709 50642 ?_
 refine Nj 1080 454 713 51787 ?_
 refine Nj 1785 453 717 52973 ?_
 refine Nj 2965 451 725 55246 ?_
 refine Nj 4323 449 733 57634 ?_
 refine Nj 5739 447 743 60486 ?_
 refine Nj 7608 444 756 64268 ?_
 refine Nj 9636 441 771 68608 ?_
 refine Nj 12145 437 791 74377 ?_
 refine Nj 14823 433 814 80986 ?_
 refine Nj 16500 428 851 91352 ?_
 exact unZ
private theorem MM:ulC 456220 502772 8000000000000000 0:=by
 refine Nj 368 456 706 49744 ?_
 refine Nj 973 455 709 50670 ?_
 refine Nj 1670 454 713 51845 ?_
 refine Nj 2399 453 718 53244 ?_
 refine Nj 3588 451 725 55323 ?_
 refine Nj 4948 449 734 57914 ?_
 refine Nj 6365 447 743 60564 ?_
 refine Nj 8233 444 756 64348 ?_
 refine Nj 10260 441 772 68892 ?_
 refine Nj 12768 437 792 74663 ?_
 refine Nj 15444 433 815 81275 ?_
 refine Nj 16500 428 854 92199 ?_
 exact unZ
private theorem L8:ulC 457264 500735 8000000000000000 0:=by
 refine Nj 376 457 702 48642 ?_
 refine Nj 987 456 705 49565 ?_
 refine Nj 1688 455 709 50736 ?_
 refine Nj 2422 454 713 51931 ?_
 refine Nj 3618 452 721 54201 ?_
 refine Nj 4985 450 729 56582 ?_
 refine Nj 6408 448 739 59423 ?_
 refine Nj 8284 445 752 63191 ?_
 refine Nj 10318 442 767 67515 ?_
 refine Nj 12832 438 787 73262 ?_
 refine Nj 15514 434 810 79847 ?_
 refine Nj 16500 429 848 90529 ?_
 exact unZ
private theorem K5:ulC 458300 498626 8000000000000000 0:=by
 refine Nj 396 458 698 47543 ?_
 refine Nj 1018 457 701 48466 ?_
 refine Nj 1728 456 705 49634 ?_
 refine Nj 2468 455 709 50825 ?_
 refine Nj 3671 453 717 53086 ?_
 refine Nj 5046 451 725 55459 ?_
 refine Nj 6476 449 734 58089 ?_
 refine Nj 8359 446 747 61841 ?_
 refine Nj 10400 443 762 66147 ?_
 refine Nj 12921 439 782 71871 ?_
 refine Nj 15608 435 804 78221 ?_
 refine Nj 16500 430 842 88874 ?_
 exact unZ
theorem JsS {l c:ℕ} (lo:0<=c) (hi:c<=118) (s:8*l<=c):uvC l c 8000000000000000:=by
 refine ⟨⟨_,?_,_,JtZ,by unfold uxU;omega⟩,?_⟩
 .decide
 intro Kw
 refine ⟨(0),14,by omega,by omega,?_,?_,?_,?_,?_⟩
 .exact una (by exact_mod_cast lo) M8
 .exact una (by exact_mod_cast lo) M9
 .exact una (by exact_mod_cast lo) MM
 .exact una (by exact_mod_cast lo) L8
 .exact una (by exact_mod_cast lo) K5
private theorem Lo:ulC 454393 505804 8000000000000000 0:=by
 refine Nj 585 454 713 51736 ?_
 refine Nj 1272 453 717 52913 ?_
 refine Nj 1994 452 721 54115 ?_
 refine Nj 3177 450 729 56401 ?_
 refine Nj 4531 448 738 59003 ?_
 refine Nj 5942 446 747 61663 ?_
 refine Nj 7804 443 761 65664 ?_
 refine Nj 9826 440 776 70022 ?_
 refine Nj 12328 436 797 76022 ?_
 refine Nj 15002 432 820 82661 ?_
 refine Nj 16500 427 858 93324 ?_
 exact unZ
private theorem Lq:ulC 455212 504404 8000000000000000 0:=by
 refine Nj 451 455 709 50641 ?_
 refine Nj 1087 454 713 51787 ?_
 refine Nj 1792 453 717 52974 ?_
 refine Nj 2973 451 725 55247 ?_
 refine Nj 4331 449 733 57635 ?_
 refine Nj 5747 447 743 60487 ?_
 refine Nj 7616 444 756 64269 ?_
 refine Nj 9644 441 771 68609 ?_
 refine Nj 12154 437 791 74378 ?_
 refine Nj 14832 433 815 81195 ?_
 refine Nj 16500 428 851 91355 ?_
 exact unZ
private theorem Ls:ulC 456220 502750 8000000000000000 0:=by
 refine Nj 373 456 706 49743 ?_
 refine Nj 980 455 709 50670 ?_
 refine Nj 1678 454 713 51846 ?_
 refine Nj 2408 453 718 53245 ?_
 refine Nj 3597 451 725 55324 ?_
 refine Nj 4957 449 734 57915 ?_
 refine Nj 6373 447 743 60566 ?_
 refine Nj 8241 444 756 64349 ?_
 refine Nj 10268 441 772 68893 ?_
 refine Nj 12776 437 792 74664 ?_
 refine Nj 15453 433 815 81276 ?_
 refine Nj 16500 428 854 92202 ?_
 exact unZ
private theorem L6:ulC 457264 500713 8000000000000000 0:=by
 refine Nj 380 457 702 48641 ?_
 refine Nj 993 456 705 49565 ?_
 refine Nj 1696 455 709 50737 ?_
 refine Nj 2430 454 713 51932 ?_
 refine Nj 3626 452 721 54202 ?_
 refine Nj 4993 450 729 56583 ?_
 refine Nj 6416 448 739 59424 ?_
 refine Nj 8292 445 752 63193 ?_
 refine Nj 10326 442 767 67516 ?_
 refine Nj 12840 438 787 73263 ?_
 refine Nj 15522 434 810 79848 ?_
 refine Nj 16500 429 848 90532 ?_
 exact unZ
private theorem K3:ulC 458300 498604 8000000000000000 0:=by
 refine Nj 402 458 698 47542 ?_
 refine Nj 1026 457 701 48466 ?_
 refine Nj 1736 456 705 49635 ?_
 refine Nj 2476 455 709 50826 ?_
 refine Nj 3679 453 717 53087 ?_
 refine Nj 5054 451 725 55460 ?_
 refine Nj 6484 449 734 58090 ?_
 refine Nj 8368 446 747 61842 ?_
 refine Nj 10409 443 762 66148 ?_
 refine Nj 12930 439 782 71872 ?_
 refine Nj 15616 435 804 78223 ?_
 refine Nj 16500 430 842 88877 ?_
 exact unZ
theorem S79 {l c:ℕ} (lo:0<=c) (hi:c<=118) (s:36*l<=c):uvC l c 8000000000000000:=by
 refine ⟨⟨_,?_,_,JtZ,by unfold uxU;omega⟩,?_⟩
 .decide
 intro Kw
 refine ⟨(0),3,by omega,by omega,?_,?_,?_,?_,?_⟩
 .exact una (by exact_mod_cast lo) Lo
 .exact una (by exact_mod_cast lo) Lq
 .exact una (by exact_mod_cast lo) Ls
 .exact una (by exact_mod_cast lo) L6
 .exact una (by exact_mod_cast lo) K3
private theorem MZ:ulC 459345 505916 12000000000000000 119:=by
 refine Nj 7710 459 674 41814 ?_
 refine Nj 16500 445 731 58154 ?_
 exact unZ
private theorem Mc:ulC 460164 504516 12000000000000000 119:=by
 refine Nj 8018 459 673 41590 ?_
 refine Nj 16500 445 732 58434 ?_
 exact unZ
private theorem Md:ulC 461172 502862 12000000000000000 119:=by
 refine Nj 7880 460 670 40737 ?_
 refine Nj 16500 446 727 57070 ?_
 exact unZ
private theorem LC:ulC 462216 500825 12000000000000000 119:=by
 refine Nj 7316 462 665 39261 ?_
 refine Nj 16500 449 712 52984 ?_
 exact unZ
private theorem K7:ulC 463252 498716 12000000000000000 119:=by
 refine Nj 7268 463 661 38216 ?_
 refine Nj 16500 450 708 51867 ?_
 exact unZ
theorem S8A {l c:ℕ} (lo:119<=c) (hi:c<=177) (s:3*l<=c):uvC l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,Dtl,by unfold uxU;omega⟩,?_⟩
 .decide
 intro Kw
 refine ⟨(-4952),59,by omega,by omega,?_,?_,?_,?_,?_⟩
 .exact una (by exact_mod_cast lo) MZ
 .exact una (by exact_mod_cast lo) Mc
 .exact una (by exact_mod_cast lo) Md
 .exact una (by exact_mod_cast lo) LC
 .exact una (by exact_mod_cast lo) K7
private theorem Mo:ulC 437500 505842 6300000000000000 119:=by
 refine Nj 2331 437 784 71758 ?_
 refine Nj 4829 433 806 78083 ?_
 refine Nj 7840 428 834 86184 ?_
 refine Nj 11037 423 868 95878 ?_
 refine Nj 14738 417 910 107949 ?_
 refine Nj 16500 410 980 127811 ?_
 exact unZ
private theorem Mp:ulC 438319 504442 6300000000000000 119:=by
 refine Nj 2241 438 780 70577 ?_
 refine Nj 4709 434 801 76648 ?_
 refine Nj 7711 429 829 84707 ?_
 refine Nj 10903 424 861 93935 ?_
 refine Nj 14599 418 903 105949 ?_
 refine Nj 16500 412 963 122952 ?_
 exact unZ
private theorem Mr:ulC 439327 502788 6300000000000000 119:=by
 refine Nj 2210 439 775 69186 ?_
 refine Nj 4670 435 795 75016 ?_
 refine Nj 7671 430 823 83037 ?_
 refine Nj 10863 425 855 92223 ?_
 refine Nj 14554 419 896 103971 ?_
 refine Nj 16500 413 954 120442 ?_
 exact unZ
private theorem LI:ulC 440371 500751 6300000000000000 119:=by
 refine Nj 2270 440 770 67787 ?_
 refine Nj 4756 436 790 73605 ?_
 refine Nj 7768 431 817 81389 ?_
 refine Nj 10964 426 849 90536 ?_
 refine Nj 14654 420 889 102020 ?_
 refine Nj 16500 413 955 120703 ?_
 exact unZ
private theorem K8:ulC 441407 498642 6300000000000000 119:=by
 refine Nj 2345 441 765 66393 ?_
 refine Nj 4863 437 785 72201 ?_
 refine Nj 7890 432 812 79958 ?_
 refine Nj 11092 427 843 88861 ?_
 refine Nj 14781 421 883 100296 ?_
 refine Nj 16500 414 948 118712 ?_
 exact unZ
theorem S8C {l c:ℕ} (lo:119<=c) (hi:c<=177) (s:8*l<=c):uvC l c 6300000000000000:=by
 refine ⟨⟨_,?_,_,S2h,by unfold uxU;omega⟩,?_⟩
 .decide
 intro Kw
 refine ⟨(16893),22,by omega,by omega,?_,?_,?_,?_,?_⟩
 .exact una (by exact_mod_cast lo) Mo
 .exact una (by exact_mod_cast lo) Mp
 .exact una (by exact_mod_cast lo) Mr
 .exact una (by exact_mod_cast lo) LI
 .exact una (by exact_mod_cast lo) K8
private theorem MN:ulC 428023 505806 5064000000000000 119:=by
 refine Nj 1118 427 843 88284 ?_
 refine Nj 1881 426 851 90588 ?_
 refine Nj 2968 424 863 94041 ?_
 refine Nj 4170 422 876 97827 ?_
 refine Nj 5416 420 891 102112 ?_
 refine Nj 6681 418 906 106450 ?_
 refine Nj 8370 415 927 112524 ?_
 refine Nj 10222 412 952 119686 ?_
 refine Nj 12150 409 979 127443 ?_
 refine Nj 14126 406 1009 136005 ?_
 refine Nj 16500 402 1048 147201 ?_
 exact unZ
private theorem MP:ulC 428842 504406 5064000000000000 119:=by
 refine Nj 1050 428 837 86609 ?_
 refine Nj 2195 426 849 90074 ?_
 refine Nj 3418 424 863 94053 ?_
 refine Nj 4669 422 877 98091 ?_
 refine Nj 5932 420 891 102176 ?_
 refine Nj 7204 418 907 106735 ?_
 refine Nj 8895 415 928 112813 ?_
 refine Nj 10749 412 953 119977 ?_
 refine Nj 12678 409 980 127738 ?_
 refine Nj 14656 406 1010 136302 ?_
 refine Nj 16500 402 1053 148585 ?_
 exact unZ
private theorem MT:ulC 429850 502752 5064000000000000 119:=by
 refine Nj 1042 429 832 85142 ?_
 refine Nj 2185 427 843 88377 ?_
 refine Nj 3406 425 856 92126 ?_
 refine Nj 4656 423 870 96145 ?_
 refine Nj 5918 421 885 100425 ?_
 refine Nj 7188 419 900 104749 ?_
 refine Nj 8875 416 921 110799 ?_
 refine Nj 10724 413 945 117713 ?_
 refine Nj 12646 410 972 125437 ?_
 refine Nj 14614 407 1001 133740 ?_
 refine Nj 16500 403 1043 145721 ?_
 exact unZ
private theorem L9:ulC 430894 500715 5064000000000000 119:=by
 refine Nj 1127 430 826 83452 ?_
 refine Nj 2301 428 838 86906 ?_
 refine Nj 3532 426 850 90435 ?_
 refine Nj 4785 424 864 94439 ?_
 refine Nj 6048 422 878 98487 ?_
 refine Nj 7316 420 893 102792 ?_
 refine Nj 9000 417 914 108815 ?_
 refine Nj 10844 414 938 115698 ?_
 refine Nj 12760 411 964 123167 ?_
 refine Nj 15143 407 999 133183 ?_
 refine Nj 16500 403 1047 146876 ?_
 exact unZ
private theorem K6:ulC 431930 498606 5064000000000000 119:=by
 refine Nj 1229 431 820 81768 ?_
 refine Nj 2440 429 832 85232 ?_
 refine Nj 3685 427 845 88966 ?_
 refine Nj 4942 425 858 92745 ?_
 refine Nj 6205 423 872 96776 ?_
 refine Nj 7881 420 891 102286 ?_
 refine Nj 9712 417 914 108855 ?_
 refine Nj 11608 414 939 116000 ?_
 refine Nj 13544 411 965 123488 ?_
 refine Nj 15936 407 1000 133514 ?_
 refine Nj 16500 403 1053 148614 ?_
 exact unZ
theorem S8B {l c:ℕ} (lo:119<=c) (hi:c<=177) (s:36*l<=c):uvC l c 5064000000000000:=by
 refine ⟨⟨_,?_,_,S2i,by unfold uxU;omega⟩,?_⟩
 .decide
 intro Kw
 refine ⟨(26370),4,by omega,by omega,?_,?_,?_,?_,?_⟩
 .exact una (by exact_mod_cast lo) MN
 .exact una (by exact_mod_cast lo) MP
 .exact una (by exact_mod_cast lo) MT
 .exact una (by exact_mod_cast lo) L9
 .exact una (by exact_mod_cast lo) K6
private theorem N2:ulC 460576 505944 12000000000000000 178:=by
 refine Nj 7228 460 672 41200 ?_
 refine Nj 16494 447 720 55187 ?_
 refine Nj 16500 430 847 90227 ?_
 exact unZ
private theorem N4:ulC 461395 504544 12000000000000000 178:=by
 refine Nj 7033 461 669 40354 ?_
 refine Nj 16256 448 716 54054 ?_
 refine Nj 16500 432 834 86575 ?_
 exact unZ
private theorem N5:ulC 462403 502890 12000000000000000 178:=by
 refine Nj 6890 462 666 39505 ?_
 refine Nj 16096 449 712 52928 ?_
 refine Nj 16500 433 827 84646 ?_
 exact unZ
private theorem LP:ulC 463447 500853 12000000000000000 178:=by
 refine Nj 6826 463 663 38653 ?_
 refine Nj 15573 451 705 50967 ?_
 refine Nj 16500 435 813 80754 ?_
 exact unZ
private theorem Kj:ulC 464483 498744 12000000000000000 178:=by
 refine Nj 6775 464 659 37611 ?_
 refine Nj 15544 452 701 49862 ?_
 refine Nj 16500 436 807 79105 ?_
 exact unZ
theorem S8D {l c:ℕ} (lo:178<=c) (hi:c<=221) (s:3*l<=c):uvC l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,Dtl,by unfold uxU;omega⟩,?_⟩
 .decide
 intro Kw
 refine ⟨(-6183),73,by omega,by omega,?_,?_,?_,?_,?_⟩
 .exact una (by exact_mod_cast lo) N2
 .exact una (by exact_mod_cast lo) N4
 .exact una (by exact_mod_cast lo) N5
 .exact una (by exact_mod_cast lo) LP
 .exact una (by exact_mod_cast lo) Kj
private theorem LR:ulC 429133 505852 5250000000000000 178:=by
 refine Nj 1610 428 836 86306 ?_
 refine Nj 2941 426 849 90110 ?_
 refine Nj 4644 423 868 95555 ?_
 refine Nj 6486 420 889 101605 ?_
 refine Nj 8384 417 912 108214 ?_
 refine Nj 10312 414 936 115154 ?_
 refine Nj 12686 410 969 124587 ?_
 refine Nj 15256 406 1007 135449 ?_
 refine Nj 16500 401 1068 152873 ?_
 exact unZ
private theorem Lg:ulC 429952 504452 5250000000000000 178:=by
 refine Nj 1538 429 830 84642 ?_
 refine Nj 2843 427 843 88410 ?_
 refine Nj 4538 424 861 93611 ?_
 refine Nj 6374 421 882 99632 ?_
 refine Nj 8267 418 904 105993 ?_
 refine Nj 10190 415 929 113116 ?_
 refine Nj 12557 411 961 122288 ?_
 refine Nj 15116 407 998 132879 ?_
 refine Nj 16500 402 1056 149488 ?_
 exact unZ
private theorem Ln:ulC 430960 502798 5250000000000000 178:=by
 refine Nj 1528 430 825 83184 ?_
 refine Nj 2830 428 837 86722 ?_
 refine Nj 4522 425 855 91900 ?_
 refine Nj 6356 422 875 97680 ?_
 refine Nj 8246 419 898 104227 ?_
 refine Nj 10166 416 921 110885 ?_
 refine Nj 12526 412 953 120014 ?_
 refine Nj 15074 408 989 130335 ?_
 refine Nj 16500 403 1046 146618 ?_
 exact unZ
private theorem L5:ulC 432004 500761 5250000000000000 178:=by
 refine Nj 1610 431 819 81505 ?_
 refine Nj 2941 429 832 85259 ?_
 refine Nj 4644 426 849 90210 ?_
 refine Nj 6481 423 869 95967 ?_
 refine Nj 8370 420 891 102273 ?_
 refine Nj 10700 416 920 110579 ?_
 refine Nj 13208 412 953 120047 ?_
 refine Nj 15812 408 990 130635 ?_
 refine Nj 16500 403 1052 148328 ?_
 exact unZ
private theorem K2:ulC 433040 498652 5250000000000000 178:=by
 refine Nj 1708 432 813 79832 ?_
 refine Nj 3484 429 830 84763 ?_
 refine Nj 5347 426 849 90248 ?_
 refine Nj 7241 423 870 96262 ?_
 refine Nj 9150 420 892 102586 ?_
 refine Nj 11488 416 921 110901 ?_
 refine Nj 14001 412 954 120374 ?_
 refine Nj 16500 407 1001 133768 ?_
 exact unZ
theorem S7r {l c:ℕ} (lo:178<=c) (hi:c<=221) (s:8*l<=c):uvC l c 5250000000000000:=by
 refine ⟨⟨_,?_,_,M8w,by unfold uxU;omega⟩,?_⟩
 .decide
 intro Kw
 refine ⟨(25260),27,by omega,by omega,?_,?_,?_,?_,?_⟩
 .exact una (by exact_mod_cast lo) LR
 .exact una (by exact_mod_cast lo) Lg
 .exact una (by exact_mod_cast lo) Ln
 .exact una (by exact_mod_cast lo) L5
 .exact una (by exact_mod_cast lo) K2
private theorem Mx:ulC 414879 505810 4020000000000000 178:=by
 refine Nj 644 414 930 113087 ?_
 refine Nj 1207 413 938 115378 ?_
 refine Nj 1806 412 946 117709 ?_
 refine Nj 2419 411 955 120282 ?_
 refine Nj 3038 410 964 122873 ?_
 refine Nj 3662 409 973 125478 ?_
 refine Nj 4289 408 982 128097 ?_
 refine Nj 4919 407 991 130730 ?_
 refine Nj 5553 406 1001 133600 ?_
 refine Nj 6603 404 1018 138489 ?_
 refine Nj 7811 402 1038 144242 ?_
 refine Nj 9088 400 1059 150333 ?_
 refine Nj 10402 398 1083 157191 ?_
 refine Nj 11746 396 1107 164129 ?_
 refine Nj 13554 393 1142 174178 ?_
 refine Nj 15576 390 1183 185943 ?_
 refine Nj 16500 386 1253 206109 ?_
 exact unZ
private theorem N0:ulC 415698 504410 4020000000000000 178:=by
 refine Nj 587 415 923 111080 ?_
 refine Nj 1130 414 931 113344 ?_
 refine Nj 1720 413 939 115658 ?_
 refine Nj 2328 412 947 117998 ?_
 refine Nj 2944 411 956 120576 ?_
 refine Nj 3565 410 964 122946 ?_
 refine Nj 4189 409 974 125774 ?_
 refine Nj 4816 408 983 128395 ?_
 refine Nj 5447 407 992 131028 ?_
 refine Nj 6493 405 1009 135894 ?_
 refine Nj 7280 404 1021 139383 ?_
 refine Nj 8395 402 1040 144824 ?_
 refine Nj 9639 400 1061 150884 ?_
 refine Nj 10943 398 1084 157504 ?_
 refine Nj 12716 395 1117 166989 ?_
 refine Nj 14698 392 1156 178171 ?_
 refine Nj 16500 389 1202 191362 ?_
 exact unZ
private theorem N1:ulC 416706 502756 4020000000000000 178:=by
 refine Nj 593 416 916 109067 ?_
 refine Nj 1137 415 923 111104 ?_
 refine Nj 1727 414 931 113408 ?_
 refine Nj 2334 413 939 115737 ?_
 refine Nj 2948 412 948 118303 ?_
 refine Nj 3566 411 957 120883 ?_
 refine Nj 4188 410 966 123477 ?_
 refine Nj 4813 409 975 126084 ?_
 refine Nj 5442 408 984 128705 ?_
 refine Nj 6482 406 1000 133327 ?_
 refine Nj 7265 405 1012 136798 ?_
 refine Nj 8374 403 1030 141989 ?_
 refine Nj 9611 401 1051 148019 ?_
 refine Nj 10906 399 1074 154608 ?_
 refine Nj 12238 397 1098 161510 ?_
 refine Nj 14034 394 1132 171284 ?_
 refine Nj 16040 391 1172 182765 ?_
 refine Nj 16500 387 1244 203517 ?_
 exact unZ
private theorem LL:ulC 417750 500719 4020000000000000 178:=by
 refine Nj 694 417 909 107040 ?_
 refine Nj 1272 416 916 109098 ?_
 refine Nj 1872 415 924 111402 ?_
 refine Nj 2482 414 932 113724 ?_
 refine Nj 3096 413 941 116280 ?_
 refine Nj 3713 412 949 118629 ?_
 refine Nj 4333 411 958 121210 ?_
 refine Nj 5361 409 973 125545 ?_
 refine Nj 6132 408 984 128741 ?_
 refine Nj 7224 406 1001 133634 ?_
 refine Nj 8440 404 1021 139352 ?_
 refine Nj 9710 402 1042 145393 ?_
 refine Nj 11012 400 1064 151739 ?_
 refine Nj 12767 397 1096 160911 ?_
 refine Nj 14721 394 1133 171531 ?_
 refine Nj 16500 391 1176 183896 ?_
 exact unZ
private theorem K9:ulC 418786 498610 4020000000000000 178:=by
 refine Nj 814 418 901 104803 ?_
 refine Nj 1432 417 909 107103 ?_
 refine Nj 2046 416 917 109409 ?_
 refine Nj 2659 415 925 111725 ?_
 refine Nj 3674 413 939 115759 ?_
 refine Nj 4432 412 949 118671 ?_
 refine Nj 5506 410 965 123250 ?_
 refine Nj 6697 408 983 128415 ?_
 refine Nj 7938 406 1002 133892 ?_
 refine Nj 9208 404 1022 139662 ?_
 refine Nj 10498 402 1043 145724 ?_
 refine Nj 12232 399 1073 154356 ?_
 refine Nj 14158 396 1109 164643 ?_
 refine Nj 16191 393 1148 175842 ?_
 refine Nj 16500 389 1218 196005 ?_
 exact unZ
theorem S8E {l c:ℕ} (lo:178<=c) (hi:c<=221) (s:36*l<=c):uvC l c 4020000000000000:=by
 refine ⟨⟨_,?_,_,M8x,by unfold uxU;omega⟩,?_⟩
 .decide
 intro Kw
 refine ⟨(39514),6,by omega,by omega,?_,?_,?_,?_,?_⟩
 .exact una (by exact_mod_cast lo) Mx
 .exact una (by exact_mod_cast lo) N0
 .exact una (by exact_mod_cast lo) N1
 .exact una (by exact_mod_cast lo) LL
 .exact una (by exact_mod_cast lo) K9
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end ProofsUnitTickets72x0
