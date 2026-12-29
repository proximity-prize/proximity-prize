import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.UnitChain72
set_option Elab.async false
set_option linter.all false
section ProofsGapSignal63
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open ubY ubY.ubN ubl udD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
local notation "I" => BinaryIRSProfile.Index
noncomputable def u0P (D:ubN) :=
 min D.n0 ((318051 + 2*D.n3 - (D.W_F + 1 - 5*wY))/4)
theorem uAe6 (D:ubN) : u0P D <= D.n0 := min_le_left _ _
theorem uCHw (D:ubN) :
  u0P D=0 \/ 4*u0P D + (D.W_F + 1 - 5*wY) <= 318051 + 2*D.n3 := by
 unfold u0P
 omega
def uzw (D:ubN) (F:Finset I):Prop:=
 1476740<=(F \ (Finset.univ.filter fun i=>D.k i=0)).card+u0P D /\
 ∃A:Finset I,1476740<=A.card /\ G_val D.W_F D.k A<82131 /\
  ∀i∈A,D.k i≠0→i∈F
theorem uAe8 (D:ubN) (A F:Finset I)
  (many:1476740<=A.card)
  (gap:G_val D.W_F D.k A<82131)
  (covers:∀i∈A,D.k i≠0→i∈F):
  uzw D F:=by
 refine ⟨?_,A,many,gap,covers⟩
 classical
 let Z₀:=Finset.univ.filter fun i=>D.k i=0
 let A₀:=A.filter fun i=>D.k i=0
 let A₁:=A.filter fun i=>D.k i=1
 let A₂:=A.filter fun i=>D.k i=2
 let A₃:=A.filter fun i=>3<=D.k i
 have a0:A₀.card<=D.n0:=by
  unfold n0 <;> apply Finset.card_le_card <;> intro i hi <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
 have a3:A₃.card<=D.n3:=by
  unfold n3 <;> apply Finset.card_le_card <;> intro i hi <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
 have ss:A₁∪A₂∪A₃⊆F\Z₀:=by
  intro i hi
  simp only [A₁,A₂,A₃,Finset.mem_union,Finset.mem_filter] at hi
  have g:i∈A/\D.k i≠0:=by rcases hi with (⟨m,k⟩|⟨m,k⟩)|⟨m,k⟩<;>exact ⟨m,by omega⟩
  exact Finset.mem_sdiff.mpr ⟨covers i g.1 g.2,fun h=>g.2 (Finset.mem_filter.mp h).2⟩
 have dj:Disjoint A₁ A₂:=by
  apply Finset.disjoint_left.mpr
  intro i a b
  have x:=(Finset.mem_filter.mp a).2
  have y:=(Finset.mem_filter.mp b).2
  omega
 have dk:Disjoint (A₁∪A₂) A₃:=by
  apply Finset.disjoint_left.mpr
  intro i a b
  have y:=(Finset.mem_filter.mp b).2
  rcases Finset.mem_union.mp a with a|a <;>have x:=(Finset.mem_filter.mp a).2 <;>omega
 have le:=Finset.card_le_card ss
 rw[Finset.card_union_of_disjoint dk,Finset.card_union_of_disjoint dj] at le
 have whole:A⊆A₀∪(F\Z₀):=by
  intro i hi
  by_cases h:D.k i=0
  .exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
  exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨covers i hi h,fun g=>h (Finset.mem_filter.mp g).2⟩)
 have n:=many.trans ((Finset.card_le_card whole).trans (Finset.card_union_le _ _))
 change (D.W_F:ℤ)-((1048574:ℕ):ℤ)-((A₁.card+3*A₂.card+5*A₃.card:ℕ):ℤ)+(A₀.card:ℤ)<82131 at gap
 change 1476740<=(F\Z₀).card + min D.n0 ((318051 + 2*D.n3 - (D.W_F+1-5*1048575))/4)
 have hw:D.W_F+1>=5*1048575:=D.hWF_lo
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end ProofsGapSignal63
section ProofsUnitTickets72x0
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
private theorem uDza : ulC 457695 505876 12000000000000000 0:=by
 refine unroll77 8334 458 676 42382 ?_
 refine unroll77 16500 443 742 61186 ?_
 exact unZ
private theorem uDzb : ulC 458514 504476 12000000000000000 0:=by
 refine unroll77 8143 459 673 41509 ?_
 refine unroll77 16500 444 737 59741 ?_
 exact unZ
private theorem uDzc : ulC 459522 502822 12000000000000000 0:=by
 refine unroll77 8004 460 670 40615 ?_
 refine unroll77 16500 446 727 57163 ?_
 exact unZ
private theorem uDzcr : ulC 460566 500785 12000000000000000 0:=by
 refine unroll77 7946 461 666 39682 ?_
 refine unroll77 16500 447 723 55914 ?_
 exact unZ
private theorem uDzcrx77 : ulC 461602 498676 12000000000000000 0:=by
 refine unroll77 7900 462 663 38754 ?_
 refine unroll77 16500 448 718 54695 ?_
 exact unZ
theorem uDzV {l c:ℕ} (lo:0<=c) (hi:c<=118) (s:3*l<=c):uvC l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,uAmr,by unfold uxU;omega⟩,?_⟩
 .decide
 intro cap
 refine ⟨(-3302),39,by omega,by omega,?_,?_,?_,?_,?_⟩
 .exact una (by exact_mod_cast lo) uDza
 .exact una (by exact_mod_cast lo) uDzb
 .exact una (by exact_mod_cast lo) uDzc
 .exact una (by exact_mod_cast lo) uDzcr
 .exact una (by exact_mod_cast lo) uDzcrx77
private theorem uDzd : ulC 454393 505826 8000000000000000 0:=by
 refine unroll77 298 455 710 50828 ?_
 refine unroll77 874 454 713 51816 ?_
 refine unroll77 1556 453 717 53002 ?_
 refine unroll77 2276 452 722 54280 ?_
 refine unroll77 3009 451 726 55604 ?_
 refine unroll77 4191 449 734 57825 ?_
 refine unroll77 5539 447 743 60440 ?_
 refine unroll77 6942 445 753 63273 ?_
 refine unroll77 8796 442 766 67223 ?_
 refine unroll77 10809 439 782 71746 ?_
 refine unroll77 13305 435 803 77760 ?_
 refine unroll77 15974 431 827 84672 ?_
 refine unroll77 16500 426 869 96497 ?_
 exact unZ
private theorem uDze : ulC 455212 504426 8000000000000000 0:=by
 refine unroll77 162 456 706 49822 ?_
 refine unroll77 686 455 709 50709 ?_
 refine unroll77 1350 454 713 51843 ?_
 refine unroll77 2067 453 717 53087 ?_
 refine unroll77 2801 452 722 54389 ?_
 refine unroll77 3538 451 726 55728 ?_
 refine unroll77 4722 449 734 57955 ?_
 refine unroll77 6069 447 743 60577 ?_
 refine unroll77 7472 445 753 63413 ?_
 refine unroll77 9324 442 767 67371 ?_
 refine unroll77 11336 439 782 71903 ?_
 refine unroll77 13832 435 803 77927 ?_
 refine unroll77 16500 431 828 84854 ?_
 exact unZ
private theorem uDzf : ulC 456220 502772 8000000000000000 0:=by
 refine unroll77 82 457 703 48790 ?_
 refine unroll77 116 457 703 48842 ?_
 refine unroll77 129 457 703 48862 ?_
 refine unroll77 594 456 705 49644 ?_
 refine unroll77 780 456 706 49939 ?_
 refine unroll77 1312 455 710 50842 ?_
 refine unroll77 1979 454 713 51983 ?_
 refine unroll77 2696 453 718 53234 ?_
 refine unroll77 3430 452 722 54538 ?_
 refine unroll77 4168 451 727 55878 ?_
 refine unroll77 5350 449 735 58113 ?_
 refine unroll77 6696 447 744 60739 ?_
 refine unroll77 8097 445 753 63580 ?_
 refine unroll77 9948 442 767 67545 ?_
 refine unroll77 11959 439 783 72086 ?_
 refine unroll77 14453 435 804 78126 ?_
 refine unroll77 16500 431 831 85691 ?_
 exact unZ
private theorem uDzfr : ulC 457264 500735 8000000000000000 0:=by
 refine unroll77 87 458 699 47713 ?_
 refine unroll77 122 458 699 47768 ?_
 refine unroll77 137 458 699 47789 ?_
 refine unroll77 143 458 699 47798 ?_
 refine unroll77 146 458 699 47802 ?_
 refine unroll77 609 457 702 48565 ?_
 refine unroll77 794 457 703 48855 ?_
 refine unroll77 1328 456 706 49744 ?_
 refine unroll77 1999 455 709 50869 ?_
 refine unroll77 2720 454 714 52103 ?_
 refine unroll77 3459 453 718 53390 ?_
 refine unroll77 4200 452 723 54713 ?_
 refine unroll77 5388 450 730 56915 ?_
 refine unroll77 6740 448 739 59506 ?_
 refine unroll77 8148 446 749 62308 ?_
 refine unroll77 10005 443 762 66216 ?_
 refine unroll77 12022 440 778 70691 ?_
 refine unroll77 14520 436 799 76640 ?_
 refine unroll77 16500 432 825 84154 ?_
 exact unZ
private theorem uDzfrx77 : ulC 458300 498626 8000000000000000 0:=by
 refine unroll77 106 459 695 46643 ?_
 refine unroll77 149 459 695 46707 ?_
 refine unroll77 166 459 695 46735 ?_
 refine unroll77 638 458 698 47494 ?_
 refine unroll77 828 458 699 47784 ?_
 refine unroll77 1366 457 702 48664 ?_
 refine unroll77 2042 456 705 49774 ?_
 refine unroll77 2768 455 710 50992 ?_
 refine unroll77 3511 454 714 52262 ?_
 refine unroll77 4708 452 721 54395 ?_
 refine unroll77 6074 450 730 56906 ?_
 refine unroll77 7496 448 739 59625 ?_
 refine unroll77 9369 445 752 63413 ?_
 refine unroll77 11400 442 767 67749 ?_
 refine unroll77 13912 438 788 73505 ?_
 refine unroll77 16500 434 811 80198 ?_
 exact unZ
theorem uAnC {l c:ℕ} (lo:0<=c) (hi:c<=118) (s:8*l<=c):uvC l c 8000000000000000:=by
 refine ⟨⟨_,?_,_,uBPJ,by unfold uxU;omega⟩,?_⟩
 .decide
 intro cap
 refine ⟨(0),14,by omega,by omega,?_,?_,?_,?_,?_⟩
 .exact una (by exact_mod_cast lo) uDzd
 .exact una (by exact_mod_cast lo) uDze
 .exact una (by exact_mod_cast lo) uDzf
 .exact una (by exact_mod_cast lo) uDzfr
 .exact una (by exact_mod_cast lo) uDzfrx77
private theorem uDzX : ulC 454393 505804 8000000000000000 0:=by
 refine unroll77 304 455 710 50824 ?_
 refine unroll77 881 454 713 51816 ?_
 refine unroll77 1564 453 717 53003 ?_
 refine unroll77 2285 452 722 54280 ?_
 refine unroll77 3018 451 726 55607 ?_
 refine unroll77 4200 449 734 57829 ?_
 refine unroll77 5548 447 743 60444 ?_
 refine unroll77 6951 445 753 63275 ?_
 refine unroll77 8805 442 766 67224 ?_
 refine unroll77 10818 439 782 71749 ?_
 refine unroll77 13314 435 803 77763 ?_
 refine unroll77 15983 431 827 84674 ?_
 refine unroll77 16500 426 869 96510 ?_
 exact unZ
private theorem uDzY : ulC 455212 504404 8000000000000000 0:=by
 refine unroll77 167 456 706 49817 ?_
 refine unroll77 692 455 709 50709 ?_
 refine unroll77 1358 454 713 51843 ?_
 refine unroll77 2075 453 717 53089 ?_
 refine unroll77 2809 452 722 54391 ?_
 refine unroll77 3547 451 726 55728 ?_
 refine unroll77 4730 449 734 57958 ?_
 refine unroll77 6078 447 743 60579 ?_
 refine unroll77 7480 445 753 63416 ?_
 refine unroll77 9333 442 767 67372 ?_
 refine unroll77 11345 439 782 71904 ?_
 refine unroll77 13840 435 803 77931 ?_
 refine unroll77 16500 431 828 84865 ?_
 exact unZ
private theorem uDzZ : ulC 456220 502750 8000000000000000 0:=by
 refine unroll77 87 457 703 48786 ?_
 refine unroll77 122 457 703 48841 ?_
 refine unroll77 597 456 705 49635 ?_
 refine unroll77 786 456 706 49937 ?_
 refine unroll77 1320 455 710 50843 ?_
 refine unroll77 1987 454 713 51985 ?_
 refine unroll77 2704 453 718 53236 ?_
 refine unroll77 3438 452 722 54540 ?_
 refine unroll77 4176 451 727 55880 ?_
 refine unroll77 5358 449 735 58115 ?_
 refine unroll77 6704 447 744 60741 ?_
 refine unroll77 8105 445 753 63582 ?_
 refine unroll77 9956 442 767 67548 ?_
 refine unroll77 11967 439 783 72088 ?_
 refine unroll77 14461 435 804 78128 ?_
 refine unroll77 16500 431 831 85702 ?_
 exact unZ
private theorem uDzZr : ulC 457264 500713 8000000000000000 0:=by
 refine unroll77 92 458 699 47711 ?_
 refine unroll77 130 458 699 47767 ?_
 refine unroll77 145 458 699 47790 ?_
 refine unroll77 151 458 699 47800 ?_
 refine unroll77 616 457 702 48564 ?_
 refine unroll77 802 457 703 48856 ?_
 refine unroll77 1337 456 706 49745 ?_
 refine unroll77 2008 455 709 50871 ?_
 refine unroll77 2729 454 714 52104 ?_
 refine unroll77 3468 453 718 53392 ?_
 refine unroll77 4209 452 723 54715 ?_
 refine unroll77 5396 450 730 56918 ?_
 refine unroll77 6749 448 739 59507 ?_
 refine unroll77 8156 446 749 62311 ?_
 refine unroll77 10013 443 762 66218 ?_
 refine unroll77 12030 440 778 70693 ?_
 refine unroll77 14528 436 799 76642 ?_
 refine unroll77 16500 432 825 84165 ?_
 exact unZ
private theorem uDzZrx77 : ulC 458300 498604 8000000000000000 0:=by
 refine unroll77 111 459 695 46639 ?_
 refine unroll77 156 459 695 46708 ?_
 refine unroll77 174 459 695 46735 ?_
 refine unroll77 646 458 698 47496 ?_
 refine unroll77 836 458 699 47785 ?_
 refine unroll77 1374 457 702 48666 ?_
 refine unroll77 2050 456 705 49776 ?_
 refine unroll77 2776 455 710 50994 ?_
 refine unroll77 3520 454 714 52265 ?_
 refine unroll77 4717 452 721 54396 ?_
 refine unroll77 6083 450 730 56907 ?_
 refine unroll77 7504 448 739 59628 ?_
 refine unroll77 9377 445 752 63415 ?_
 refine unroll77 11408 442 767 67752 ?_
 refine unroll77 13920 438 788 73508 ?_
 refine unroll77 16500 434 811 80208 ?_
 exact unZ
theorem uDzW {l c:ℕ} (lo:0<=c) (hi:c<=118) (s:36*l<=c):uvC l c 8000000000000000:=by
 refine ⟨⟨_,?_,_,uBPJ,by unfold uxU;omega⟩,?_⟩
 .decide
 intro cap
 refine ⟨(0),3,by omega,by omega,?_,?_,?_,?_,?_⟩
 .exact una (by exact_mod_cast lo) uDzX
 .exact una (by exact_mod_cast lo) uDzY
 .exact una (by exact_mod_cast lo) uDzZ
 .exact una (by exact_mod_cast lo) uDzZr
 .exact una (by exact_mod_cast lo) uDzZrx77
private theorem uDzl : ulC 459345 505916 12000000000000000 119:=by
 refine unroll77 7376 460 672 41097 ?_
 refine unroll77 16500 447 721 55358 ?_
 exact unZ
private theorem uDzm : ulC 460164 504516 12000000000000000 119:=by
 refine unroll77 7684 460 671 40908 ?_
 refine unroll77 16500 447 722 55659 ?_
 exact unZ
private theorem uDzn : ulC 461172 502862 12000000000000000 119:=by
 refine unroll77 7543 461 668 40021 ?_
 refine unroll77 16500 448 717 54352 ?_
 exact unZ
private theorem uDznr : ulC 462216 500825 12000000000000000 119:=by
 refine unroll77 6973 463 662 38451 ?_
 refine unroll77 16286 450 707 51682 ?_
 refine unroll77 16500 433 828 84899 ?_
 exact unZ
private theorem uDznrx77 : ulC 463252 498716 12000000000000000 119:=by
 refine unroll77 6921 464 659 37541 ?_
 refine unroll77 16260 451 703 50537 ?_
 refine unroll77 16500 434 822 83252 ?_
 exact unZ
theorem uDzg {l c:ℕ} (lo:119<=c) (hi:c<=177) (s:3*l<=c):uvC l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,uAmr,by unfold uxU;omega⟩,?_⟩
 .decide
 intro cap
 refine ⟨(-4952),59,by omega,by omega,?_,?_,?_,?_,?_⟩
 .exact una (by exact_mod_cast lo) uDzl
 .exact una (by exact_mod_cast lo) uDzm
 .exact una (by exact_mod_cast lo) uDzn
 .exact una (by exact_mod_cast lo) uDznr
 .exact una (by exact_mod_cast lo) uDznrx77
private theorem uDzp : ulC 437500 505842 6300000000000000 119:=by
 refine unroll77 2089 438 780 70644 ?_
 refine unroll77 4501 434 801 76586 ?_
 refine unroll77 7063 430 824 83371 ?_
 refine unroll77 10095 425 855 92123 ?_
 refine unroll77 13306 420 890 102264 ?_
 refine unroll77 16500 414 938 116001 ?_
 exact unZ
private theorem uDzq : ulC 438319 504442 6300000000000000 119:=by
 refine unroll77 1998 439 776 69343 ?_
 refine unroll77 4380 435 796 75115 ?_
 refine unroll77 6933 431 819 81760 ?_
 refine unroll77 9962 426 848 90355 ?_
 refine unroll77 13168 421 883 100313 ?_
 refine unroll77 16500 415 930 113604 ?_
 exact unZ
private theorem uDzr : ulC 439327 502788 6300000000000000 119:=by
 refine unroll77 1966 440 771 68010 ?_
 refine unroll77 4340 436 790 73665 ?_
 refine unroll77 6893 432 813 80195 ?_
 refine unroll77 9922 427 842 88646 ?_
 refine unroll77 13126 422 877 98432 ?_
 refine unroll77 16500 416 922 111421 ?_
 exact unZ
private theorem uDzrr : ulC 440371 500751 6300000000000000 119:=by
 refine unroll77 2025 441 766 66620 ?_
 refine unroll77 4424 437 785 72234 ?_
 refine unroll77 6988 433 808 78683 ?_
 refine unroll77 10022 428 837 87007 ?_
 refine unroll77 13228 423 870 96634 ?_
 refine unroll77 16500 417 915 109523 ?_
 exact unZ
private theorem uDzrrx77 : ulC 441407 498642 6300000000000000 119:=by
 refine unroll77 2099 442 761 65240 ?_
 refine unroll77 4530 438 780 70824 ?_
 refine unroll77 7110 434 802 77197 ?_
 refine unroll77 10150 429 831 85403 ?_
 refine unroll77 13356 424 864 94880 ?_
 refine unroll77 16500 418 909 107700 ?_
 exact unZ
theorem uDzo {l c:ℕ} (lo:119<=c) (hi:c<=177) (s:8*l<=c):uvC l c 6300000000000000:=by
 refine ⟨⟨_,?_,_,uDim,by unfold uxU;omega⟩,?_⟩
 .decide
 intro cap
 refine ⟨(16893),22,by omega,by omega,?_,?_,?_,?_,?_⟩
 .exact una (by exact_mod_cast lo) uDzp
 .exact una (by exact_mod_cast lo) uDzq
 .exact una (by exact_mod_cast lo) uDzr
 .exact una (by exact_mod_cast lo) uDzrr
 .exact una (by exact_mod_cast lo) uDzrrx77
private theorem uDzi : ulC 428023 505806 5064000000000000 119:=by
 refine unroll77 895 428 838 86849 ?_
 refine unroll77 1578 427 845 88880 ?_
 refine unroll77 2228 426 852 90854 ?_
 refine unroll77 2867 425 859 92832 ?_
 refine unroll77 3910 423 870 96183 ?_
 refine unroll77 5098 421 884 100106 ?_
 refine unroll77 6340 419 899 104353 ?_
 refine unroll77 7606 417 914 108841 ?_
 refine unroll77 8886 415 931 113549 ?_
 refine unroll77 10176 413 948 118481 ?_
 refine unroll77 11896 410 972 125396 ?_
 refine unroll77 13789 407 1000 133384 ?_
 refine unroll77 15769 404 1031 142201 ?_
 refine unroll77 16500 400 1082 157004 ?_
 exact unZ
private theorem uDzj : ulC 428842 504406 5064000000000000 119:=by
 refine unroll77 826 429 833 85291 ?_
 refine unroll77 1484 428 839 87220 ?_
 refine unroll77 2126 427 846 89135 ?_
 refine unroll77 2762 426 853 91072 ?_
 refine unroll77 3803 424 864 94360 ?_
 refine unroll77 4990 422 877 98212 ?_
 refine unroll77 6230 420 892 102384 ?_
 refine unroll77 7494 418 907 106787 ?_
 refine unroll77 8770 416 923 111407 ?_
 refine unroll77 10056 414 940 116243 ?_
 refine unroll77 11770 411 964 123020 ?_
 refine unroll77 13655 408 991 130842 ?_
 refine unroll77 15625 405 1021 139469 ?_
 refine unroll77 16500 401 1071 153679 ?_
 exact unZ
private theorem uDzk : ulC 429850 502752 5064000000000000 119:=by
 refine unroll77 818 430 827 83696 ?_
 refine unroll77 1475 429 833 85584 ?_
 refine unroll77 2116 428 840 87468 ?_
 refine unroll77 2750 427 847 89373 ?_
 refine unroll77 3791 425 858 92603 ?_
 refine unroll77 4569 424 866 95041 ?_
 refine unroll77 5662 422 879 98626 ?_
 refine unroll77 6870 420 893 102704 ?_
 refine unroll77 8122 418 908 107084 ?_
 refine unroll77 9394 416 924 111705 ?_
 refine unroll77 11094 413 947 118197 ?_
 refine unroll77 12962 410 973 125686 ?_
 refine unroll77 14912 407 1002 133927 ?_
 refine unroll77 16500 404 1035 143541 ?_
 exact unZ
private theorem uDzkr : ulC 430894 500715 5064000000000000 119:=by
 refine unroll77 903 431 821 82037 ?_
 refine unroll77 1590 430 828 83977 ?_
 refine unroll77 2242 429 834 85858 ?_
 refine unroll77 3288 427 845 88995 ?_
 refine unroll77 4475 425 858 92651 ?_
 refine unroll77 5712 423 871 96603 ?_
 refine unroll77 6970 421 886 100769 ?_
 refine unroll77 8238 419 901 105132 ?_
 refine unroll77 9514 417 917 109691 ?_
 refine unroll77 11212 414 939 116074 ?_
 refine unroll77 13076 411 965 123423 ?_
 refine unroll77 15018 408 993 131508 ?_
 refine unroll77 16500 404 1036 143778 ?_
 exact unZ
private theorem uDzkrx77 : ulC 431930 498606 5064000000000000 119:=by
 refine unroll77 1005 432 815 80388 ?_
 refine unroll77 1729 431 822 82392 ?_
 refine unroll77 2801 429 833 85487 ?_
 refine unroll77 3997 427 845 89042 ?_
 refine unroll77 5236 425 858 92864 ?_
 refine unroll77 6493 423 872 96881 ?_
 refine unroll77 7758 421 887 101085 ?_
 refine unroll77 9440 418 907 106963 ?_
 refine unroll77 11279 415 931 113713 ?_
 refine unroll77 13189 412 957 121108 ?_
 refine unroll77 15142 409 985 129107 ?_
 refine unroll77 16500 405 1028 141349 ?_
 exact unZ
theorem uDzh {l c:ℕ} (lo:119<=c) (hi:c<=177) (s:36*l<=c):uvC l c 5064000000000000:=by
 refine ⟨⟨_,?_,_,uDio,by unfold uxU;omega⟩,?_⟩
 .decide
 intro cap
 refine ⟨(26370),4,by omega,by omega,?_,?_,?_,?_,?_⟩
 .exact una (by exact_mod_cast lo) uDzi
 .exact una (by exact_mod_cast lo) uDzj
 .exact una (by exact_mod_cast lo) uDzk
 .exact una (by exact_mod_cast lo) uDzkr
 .exact una (by exact_mod_cast lo) uDzkrx77
private theorem uDzx : ulC 460576 505944 12000000000000000 178:=by
 refine unroll77 6892 461 670 40466 ?_
 refine unroll77 15582 449 713 53240 ?_
 refine unroll77 16500 433 825 83959 ?_
 exact unZ
private theorem uDzy : ulC 461395 504544 12000000000000000 178:=by
 refine unroll77 6694 462 666 39620 ?_
 refine unroll77 15339 450 709 52090 ?_
 refine unroll77 16500 434 818 82044 ?_
 exact unZ
private theorem uDzz : ulC 462403 502890 12000000000000000 178:=by
 refine unroll77 6548 463 663 38752 ?_
 refine unroll77 15172 451 705 50951 ?_
 refine unroll77 16500 436 806 78726 ?_
 exact unZ
private theorem uDzzr : ulC 463447 500853 12000000000000000 178:=by
 refine unroll77 6480 464 660 37848 ?_
 refine unroll77 15120 452 701 49820 ?_
 refine unroll77 16500 437 800 77149 ?_
 exact unZ
private theorem uDzzrx77 : ulC 464483 498744 12000000000000000 178:=by
 refine unroll77 6426 465 657 36946 ?_
 refine unroll77 15088 453 697 48703 ?_
 refine unroll77 16500 438 795 75620 ?_
 exact unZ
theorem uDzs {l c:ℕ} (lo:178<=c) (hi:c<=221) (s:3*l<=c):uvC l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,uAmr,by unfold uxU;omega⟩,?_⟩
 .decide
 intro cap
 refine ⟨(-6183),73,by omega,by omega,?_,?_,?_,?_,?_⟩
 .exact una (by exact_mod_cast lo) uDzx
 .exact una (by exact_mod_cast lo) uDzy
 .exact una (by exact_mod_cast lo) uDzz
 .exact una (by exact_mod_cast lo) uDzzr
 .exact una (by exact_mod_cast lo) uDzzrx77
private theorem uDz1 : ulC 429133 505852 5250000000000000 178:=by
 refine unroll77 1384 429 831 84819 ?_
 refine unroll77 2634 427 843 88477 ?_
 refine unroll77 3899 425 857 92323 ?_
 refine unroll77 5171 423 871 96338 ?_
 refine unroll77 6858 420 890 101946 ?_
 refine unroll77 8700 417 912 108375 ?_
 refine unroll77 10609 414 937 115406 ?_
 refine unroll77 12557 411 963 122991 ?_
 refine unroll77 14963 407 998 133016 ?_
 refine unroll77 16500 403 1045 146411 ?_
 exact unZ
private theorem uDz2 : ulC 429952 504452 5250000000000000 178:=by
 refine unroll77 1312 430 825 83294 ?_
 refine unroll77 2537 428 838 86821 ?_
 refine unroll77 3793 426 851 90577 ?_
 refine unroll77 5060 424 864 94516 ?_
 refine unroll77 6744 421 883 100018 ?_
 refine unroll77 8583 418 905 106327 ?_
 refine unroll77 10487 415 929 113224 ?_
 refine unroll77 12428 412 955 120662 ?_
 refine unroll77 14825 408 990 130478 ?_
 refine unroll77 16500 404 1035 143348 ?_
 exact unZ
private theorem uDz3 : ulC 430960 502798 5250000000000000 178:=by
 refine unroll77 1302 431 820 81731 ?_
 refine unroll77 2523 429 832 85193 ?_
 refine unroll77 3778 427 845 88883 ?_
 refine unroll77 5044 425 858 92754 ?_
 refine unroll77 6726 422 877 98161 ?_
 refine unroll77 8562 419 898 104359 ?_
 refine unroll77 10462 416 922 111129 ?_
 refine unroll77 12398 413 947 118423 ?_
 refine unroll77 14786 409 981 128048 ?_
 refine unroll77 16500 405 1025 140572 ?_
 exact unZ
private theorem uDz3r : ulC 432004 500761 5250000000000000 178:=by
 refine unroll77 1383 432 814 80107 ?_
 refine unroll77 2634 430 826 83589 ?_
 refine unroll77 3900 428 839 87248 ?_
 refine unroll77 5579 425 856 92361 ?_
 refine unroll77 7409 422 877 98211 ?_
 refine unroll77 9298 419 899 104591 ?_
 refine unroll77 11218 416 923 111447 ?_
 refine unroll77 13580 412 954 120473 ?_
 refine unroll77 16130 408 991 130914 ?_
 refine unroll77 16500 403 1055 149095 ?_
 exact unZ
private theorem uDz3rx77 : ulC 433040 498652 5250000000000000 178:=by
 refine unroll77 1482 433 808 78494 ?_
 refine unroll77 2768 431 820 82012 ?_
 refine unroll77 4047 429 833 85644 ?_
 refine unroll77 5731 426 851 90688 ?_
 refine unroll77 7561 423 871 96448 ?_
 refine unroll77 9448 420 892 102722 ?_
 refine unroll77 11364 417 916 109459 ?_
 refine unroll77 13720 413 947 118322 ?_
 refine unroll77 16262 409 983 128565 ?_
 refine unroll77 16500 404 1046 146587 ?_
 exact unZ
theorem uDz0 {l c:ℕ} (lo:178<=c) (hi:c<=221) (s:8*l<=c):uvC l c 5250000000000000:=by
 refine ⟨⟨_,?_,_,uDin,by unfold uxU;omega⟩,?_⟩
 .decide
 intro cap
 refine ⟨(25260),27,by omega,by omega,?_,?_,?_,?_,?_⟩
 .exact una (by exact_mod_cast lo) uDz1
 .exact una (by exact_mod_cast lo) uDz2
 .exact una (by exact_mod_cast lo) uDz3
 .exact una (by exact_mod_cast lo) uDz3r
 .exact una (by exact_mod_cast lo) uDz3rx77
private theorem uDzu : ulC 414879 505810 4020000000000000 178:=by
 refine unroll77 430 415 924 111335 ?_
 refine unroll77 518 415 925 111657 ?_
 refine unroll77 949 414 931 113348 ?_
 refine unroll77 1100 414 933 113906 ?_
 refine unroll77 1553 413 939 115716 ?_
 refine unroll77 1712 413 941 116314 ?_
 refine unroll77 2169 412 948 118174 ?_
 refine unroll77 2732 411 956 120473 ?_
 refine unroll77 3334 410 964 122965 ?_
 refine unroll77 3952 409 973 125565 ?_
 refine unroll77 4577 408 982 128245 ?_
 refine unroll77 5206 407 992 131000 ?_
 refine unroll77 5840 406 1002 133819 ?_
 refine unroll77 6478 405 1012 136712 ?_
 refine unroll77 7120 404 1022 139678 ?_
 refine unroll77 7766 403 1033 142720 ?_
 refine unroll77 8834 401 1051 147940 ?_
 refine unroll77 10068 399 1072 154115 ?_
 refine unroll77 11374 397 1096 160895 ?_
 refine unroll77 12724 395 1121 168155 ?_
 refine unroll77 14548 392 1157 178486 ?_
 refine unroll77 16500 389 1200 190842 ?_
 exact unZ
private theorem uDzv : ulC 415698 504410 4020000000000000 178:=by
 refine unroll77 374 416 917 109364 ?_
 refine unroll77 443 416 918 109608 ?_
 refine unroll77 866 415 924 111248 ?_
 refine unroll77 1013 415 925 111785 ?_
 refine unroll77 1464 414 932 113558 ?_
 refine unroll77 1622 414 934 114142 ?_
 refine unroll77 2078 413 940 115967 ?_
 refine unroll77 2640 412 948 118220 ?_
 refine unroll77 3240 411 956 120664 ?_
 refine unroll77 3855 410 965 123212 ?_
 refine unroll77 4477 409 974 125839 ?_
 refine unroll77 5104 408 983 128533 ?_
 refine unroll77 5735 407 993 131294 ?_
 refine unroll77 6369 406 1003 134126 ?_
 refine unroll77 7008 405 1013 137029 ?_
 refine unroll77 7650 404 1023 140006 ?_
 refine unroll77 8713 402 1041 145108 ?_
 refine unroll77 9518 401 1054 149004 ?_
 refine unroll77 10656 399 1075 154764 ?_
 refine unroll77 11929 397 1098 161395 ?_
 refine unroll77 13268 395 1123 168621 ?_
 refine unroll77 15090 392 1159 178969 ?_
 refine unroll77 16500 389 1206 192529 ?_
 exact unZ
private theorem uDzw : ulC 416706 502756 4020000000000000 178:=by
 refine unroll77 381 417 910 107351 ?_
 refine unroll77 452 417 911 107602 ?_
 refine unroll77 875 416 917 109213 ?_
 refine unroll77 1022 416 918 109742 ?_
 refine unroll77 1472 415 924 111484 ?_
 refine unroll77 1630 415 926 112054 ?_
 refine unroll77 2085 414 933 113846 ?_
 refine unroll77 2644 413 940 116060 ?_
 refine unroll77 3242 412 948 118456 ?_
 refine unroll77 3856 411 957 120954 ?_
 refine unroll77 4476 410 966 123530 ?_
 refine unroll77 5100 409 975 126172 ?_
 refine unroll77 5728 408 985 128878 ?_
 refine unroll77 6360 407 994 131651 ?_
 refine unroll77 6995 406 1004 134492 ?_
 refine unroll77 7634 405 1014 137406 ?_
 refine unroll77 8692 403 1032 142404 ?_
 refine unroll77 9492 402 1045 146211 ?_
 refine unroll77 10623 400 1064 151844 ?_
 refine unroll77 11888 398 1087 158328 ?_
 refine unroll77 13216 396 1111 165386 ?_
 refine unroll77 15024 393 1147 175484 ?_
 refine unroll77 16500 390 1192 188531 ?_
 exact unZ
private theorem uDzwr : ulC 417750 500719 4020000000000000 178:=by
 refine unroll77 482 418 903 105264 ?_
 refine unroll77 986 417 909 107129 ?_
 refine unroll77 1560 416 917 109273 ?_
 refine unroll77 2159 415 924 111547 ?_
 refine unroll77 2768 414 933 113904 ?_
 refine unroll77 3382 413 941 116322 ?_
 refine unroll77 4000 412 950 118799 ?_
 refine unroll77 4620 411 958 121335 ?_
 refine unroll77 5242 410 967 123930 ?_
 refine unroll77 5868 409 977 126584 ?_
 refine unroll77 6497 408 986 129303 ?_
 refine unroll77 7129 407 996 132089 ?_
 refine unroll77 8176 405 1012 136873 ?_
 refine unroll77 8966 404 1025 140504 ?_
 refine unroll77 10084 402 1044 145882 ?_
 refine unroll77 11332 400 1065 152062 ?_
 refine unroll77 12640 398 1088 158776 ?_
 refine unroll77 14420 395 1122 168375 ?_
 refine unroll77 16410 392 1161 179652 ?_
 refine unroll77 16500 389 1220 196712 ?_
 exact unZ
private theorem uDzwrx77 : ulC 418786 498610 4020000000000000 178:=by
 refine unroll77 602 419 895 103193 ?_
 refine unroll77 1147 418 902 105165 ?_
 refine unroll77 1734 417 910 107324 ?_
 refine unroll77 2337 416 918 109576 ?_
 refine unroll77 2946 415 926 111898 ?_
 refine unroll77 3560 414 934 114274 ?_
 refine unroll77 4175 413 942 116707 ?_
 refine unroll77 4793 412 951 119195 ?_
 refine unroll77 5414 411 960 121742 ?_
 refine unroll77 6037 410 969 124348 ?_
 refine unroll77 7070 408 984 128825 ?_
 refine unroll77 7846 407 996 132211 ?_
 refine unroll77 8946 405 1013 137225 ?_
 refine unroll77 10170 403 1033 142980 ?_
 refine unroll77 11451 401 1055 149208 ?_
 refine unroll77 12766 399 1078 155846 ?_
 refine unroll77 14539 396 1111 165261 ?_
 refine unroll77 16500 393 1150 176323 ?_
 exact unZ
theorem uDzt {l c:ℕ} (lo:178<=c) (hi:c<=221) (s:36*l<=c):uvC l c 4020000000000000:=by
 refine ⟨⟨_,?_,_,uDip,by unfold uxU;omega⟩,?_⟩
 .decide
 intro cap
 refine ⟨(39514),6,by omega,by omega,?_,?_,?_,?_,?_⟩
 .exact una (by exact_mod_cast lo) uDzu
 .exact una (by exact_mod_cast lo) uDzv
 .exact una (by exact_mod_cast lo) uDzw
 .exact una (by exact_mod_cast lo) uDzwr
 .exact una (by exact_mod_cast lo) uDzwrx77
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end ProofsUnitTickets72x0
