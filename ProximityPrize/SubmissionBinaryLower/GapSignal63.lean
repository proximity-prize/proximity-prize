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
 min D.n0 ((318981 + 2*D.n3 - (D.W_F + 1 - 5*wY))/4)
theorem uAe6 (D:ubN) : u0P D <= D.n0 := min_le_left _ _
theorem uCHw (D:ubN) :
  u0P D=0 \/ 4*u0P D + (D.W_F + 1 - 5*wY) <= 318981 + 2*D.n3 := by
 unfold u0P
 omega
def uzw (D:ubN) (F:Finset I):Prop:=
 1476660<=(F \ (Finset.univ.filter fun i=>D.k i=0)).card+u0P D /\
 ∃A:Finset I,1476660<=A.card /\ G_val D.W_F D.k A<83301 /\
  ∀i∈A,D.k i≠0→i∈F
theorem uAe8 (D:ubN) (A F:Finset I)
  (many:1476660<=A.card)
  (gap:G_val D.W_F D.k A<83301)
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
 change (D.W_F:ℤ)-((1048574:ℕ):ℤ)-((A₁.card+3*A₂.card+5*A₃.card:ℕ):ℤ)+(A₀.card:ℤ)<83301 at gap
 change 1476660<=(F\Z₀).card + min D.n0 ((318981 + 2*D.n3 - (D.W_F+1-5*1048575))/4)
 have hw:D.W_F+1>=5*1048575:=D.hWF_lo
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end ProofsGapSignal63
section ProofsUnitTickets72x0
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
private theorem uDza : ulC 457695 505876 12000000000000000 0:=by
 refine unroll77 8330 458 676 42382 ?_
 refine unroll77 16500 443 676 42382 ?_
 exact unZ
private theorem uDzb : ulC 458514 504476 12000000000000000 0:=by
 refine unroll77 8140 459 673 41509 ?_
 refine unroll77 16500 444 673 41509 ?_
 exact unZ
private theorem uDzc : ulC 459522 502822 12000000000000000 0:=by
 refine unroll77 8002 460 670 40615 ?_
 refine unroll77 16500 446 670 40615 ?_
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
 refine unroll77 338 455 710 50828 ?_
 refine unroll77 905 454 713 51816 ?_
 refine unroll77 1556 453 717 53002 ?_
 refine unroll77 2253 452 722 54280 ?_
 refine unroll77 2976 451 726 55604 ?_
 refine unroll77 3706 450 734 57825 ?_
 refine unroll77 4881 448 743 60440 ?_
 refine unroll77 6220 446 753 63273 ?_
 refine unroll77 7612 444 753 63273 ?_
 refine unroll77 9456 441 766 67223 ?_
 refine unroll77 11461 438 782 71746 ?_
 refine unroll77 13950 434 803 77760 ?_
 refine unroll77 16500 430 827 84672 ?_
 exact unZ
private theorem uDze : ulC 455212 504426 8000000000000000 0:=by
 refine unroll77 208 456 706 49822 ?_
 refine unroll77 728 455 709 50709 ?_
 refine unroll77 1363 454 713 51843 ?_
 refine unroll77 2048 453 717 53087 ?_
 refine unroll77 2770 452 722 54389 ?_
 refine unroll77 3502 451 726 55728 ?_
 refine unroll77 4682 449 734 57955 ?_
 refine unroll77 6028 447 743 60577 ?_
 refine unroll77 7430 445 753 63413 ?_
 refine unroll77 9281 442 767 67371 ?_
 refine unroll77 11292 439 782 71903 ?_
 refine unroll77 13786 435 803 77927 ?_
 refine unroll77 16454 431 828 84854 ?_
 refine unroll77 16500 426 828 84854 ?_
 exact unZ
private theorem uDzf : ulC 456220 502772 8000000000000000 0:=by
 refine unroll77 132 457 703 48790 ?_
 refine unroll77 624 456 705 49644 ?_
 refine unroll77 812 456 706 49939 ?_
 refine unroll77 1324 455 710 50842 ?_
 refine unroll77 1961 454 713 51983 ?_
 refine unroll77 2666 453 718 53234 ?_
 refine unroll77 3395 452 722 54538 ?_
 refine unroll77 4130 451 727 55878 ?_
 refine unroll77 5310 449 735 58113 ?_
 refine unroll77 6655 447 744 60739 ?_
 refine unroll77 8055 445 753 63580 ?_
 refine unroll77 9906 442 767 67545 ?_
 refine unroll77 11915 439 783 72086 ?_
 refine unroll77 14408 435 804 78126 ?_
 refine unroll77 16500 431 804 78126 ?_
 exact unZ
private theorem uDzfr : ulC 457264 500735 8000000000000000 0:=by
 refine unroll77 138 458 699 47713 ?_
 refine unroll77 191 458 699 47798 ?_
 refine unroll77 655 457 702 48565 ?_
 refine unroll77 833 457 703 48855 ?_
 refine unroll77 1342 456 706 49744 ?_
 refine unroll77 1982 455 709 50869 ?_
 refine unroll77 2691 454 714 52103 ?_
 refine unroll77 3424 453 718 53390 ?_
 refine unroll77 4163 452 723 54713 ?_
 refine unroll77 5348 450 730 56915 ?_
 refine unroll77 6700 448 739 59506 ?_
 refine unroll77 8106 446 749 62308 ?_
 refine unroll77 9962 443 762 66216 ?_
 refine unroll77 11978 440 778 70691 ?_
 refine unroll77 14476 436 799 76640 ?_
 refine unroll77 16500 432 799 76640 ?_
 exact unZ
private theorem uDzfrx77 : ulC 458300 498626 8000000000000000 0:=by
 refine unroll77 156 459 695 46643 ?_
 refine unroll77 216 459 695 46735 ?_
 refine unroll77 686 458 698 47494 ?_
 refine unroll77 867 458 699 47784 ?_
 refine unroll77 1380 457 702 48664 ?_
 refine unroll77 2026 456 705 49774 ?_
 refine unroll77 2740 455 710 50992 ?_
 refine unroll77 3477 454 714 52262 ?_
 refine unroll77 4220 453 721 54395 ?_
 refine unroll77 5411 451 730 56906 ?_
 refine unroll77 6768 449 739 59625 ?_
 refine unroll77 8176 447 739 59625 ?_
 refine unroll77 10037 444 752 63413 ?_
 refine unroll77 12058 441 767 67749 ?_
 refine unroll77 14562 437 788 73505 ?_
 refine unroll77 16500 433 811 80198 ?_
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
 refine unroll77 344 455 710 50824 ?_
 refine unroll77 912 454 713 51816 ?_
 refine unroll77 1564 453 717 53003 ?_
 refine unroll77 2262 452 722 54280 ?_
 refine unroll77 2986 451 726 55607 ?_
 refine unroll77 3716 450 734 57829 ?_
 refine unroll77 4890 448 743 60444 ?_
 refine unroll77 6229 446 753 63275 ?_
 refine unroll77 7621 444 753 63275 ?_
 refine unroll77 9464 441 766 67224 ?_
 refine unroll77 11469 438 782 71749 ?_
 refine unroll77 13958 434 803 77763 ?_
 refine unroll77 16500 430 827 84674 ?_
 exact unZ
private theorem uDzY : ulC 455212 504404 8000000000000000 0:=by
 refine unroll77 213 456 706 49817 ?_
 refine unroll77 734 455 709 50709 ?_
 refine unroll77 1370 454 713 51843 ?_
 refine unroll77 2056 453 717 53089 ?_
 refine unroll77 2778 452 722 54391 ?_
 refine unroll77 3511 451 726 55728 ?_
 refine unroll77 4692 449 734 57958 ?_
 refine unroll77 6038 447 743 60579 ?_
 refine unroll77 7438 445 753 63416 ?_
 refine unroll77 9290 442 767 67372 ?_
 refine unroll77 11301 439 782 71904 ?_
 refine unroll77 13795 435 803 77931 ?_
 refine unroll77 16462 431 828 84865 ?_
 refine unroll77 16500 426 828 84865 ?_
 exact unZ
private theorem uDzZ : ulC 456220 502750 8000000000000000 0:=by
 refine unroll77 137 457 703 48786 ?_
 refine unroll77 631 456 705 49635 ?_
 refine unroll77 820 456 706 49937 ?_
 refine unroll77 1332 455 710 50843 ?_
 refine unroll77 1969 454 713 51985 ?_
 refine unroll77 2674 453 718 53236 ?_
 refine unroll77 3403 452 722 54540 ?_
 refine unroll77 4138 451 727 55880 ?_
 refine unroll77 5318 449 735 58115 ?_
 refine unroll77 6663 447 744 60741 ?_
 refine unroll77 8063 445 753 63582 ?_
 refine unroll77 9914 442 767 67548 ?_
 refine unroll77 11924 439 783 72088 ?_
 refine unroll77 14416 435 804 78128 ?_
 refine unroll77 16500 431 804 78128 ?_
 exact unZ
private theorem uDzZr : ulC 457264 500713 8000000000000000 0:=by
 refine unroll77 142 458 699 47711 ?_
 refine unroll77 198 458 699 47790 ?_
 refine unroll77 662 457 702 48564 ?_
 refine unroll77 840 457 703 48856 ?_
 refine unroll77 1350 456 706 49745 ?_
 refine unroll77 1990 455 709 50871 ?_
 refine unroll77 2700 454 714 52104 ?_
 refine unroll77 3433 453 718 53392 ?_
 refine unroll77 4172 452 723 54715 ?_
 refine unroll77 5358 450 730 56918 ?_
 refine unroll77 6708 448 739 59507 ?_
 refine unroll77 8114 446 749 62311 ?_
 refine unroll77 9970 443 762 66218 ?_
 refine unroll77 11986 440 778 70693 ?_
 refine unroll77 14484 436 799 76642 ?_
 refine unroll77 16500 432 799 76642 ?_
 exact unZ
private theorem uDzZrx77 : ulC 458300 498604 8000000000000000 0:=by
 refine unroll77 161 459 695 46639 ?_
 refine unroll77 223 459 695 46735 ?_
 refine unroll77 694 458 699 47785 ?_
 refine unroll77 875 458 699 47785 ?_
 refine unroll77 1388 457 702 48666 ?_
 refine unroll77 2034 456 705 49776 ?_
 refine unroll77 2748 455 710 50994 ?_
 refine unroll77 3486 454 714 52265 ?_
 refine unroll77 4229 453 721 54396 ?_
 refine unroll77 5420 451 730 56907 ?_
 refine unroll77 6776 449 739 59628 ?_
 refine unroll77 8184 447 739 59628 ?_
 refine unroll77 10045 444 752 63415 ?_
 refine unroll77 12066 441 767 67752 ?_
 refine unroll77 14570 437 788 73508 ?_
 refine unroll77 16500 433 811 80208 ?_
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
 refine unroll77 7374 460 672 41097 ?_
 refine unroll77 16500 447 721 55358 ?_
 exact unZ
private theorem uDzm : ulC 460164 504516 12000000000000000 119:=by
 refine unroll77 7681 460 671 40908 ?_
 refine unroll77 16500 447 671 40908 ?_
 exact unZ
private theorem uDzn : ulC 461172 502862 12000000000000000 119:=by
 refine unroll77 7542 461 668 40021 ?_
 refine unroll77 16500 448 668 40021 ?_
 exact unZ
private theorem uDznr : ulC 462216 500825 12000000000000000 119:=by
 refine unroll77 6973 463 662 38451 ?_
 refine unroll77 16277 450 707 51682 ?_
 refine unroll77 16500 433 707 51682 ?_
 exact unZ
private theorem uDznrx77 : ulC 463252 498716 12000000000000000 119:=by
 refine unroll77 6922 464 659 37541 ?_
 refine unroll77 16251 451 703 50537 ?_
 refine unroll77 16500 434 703 50537 ?_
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
 refine unroll77 2054 438 780 70644 ?_
 refine unroll77 4452 434 801 76586 ?_
 refine unroll77 7009 430 824 83371 ?_
 refine unroll77 10039 425 855 92123 ?_
 refine unroll77 13250 420 890 102264 ?_
 refine unroll77 16500 414 890 102264 ?_
 exact unZ
private theorem uDzq : ulC 438319 504442 6300000000000000 119:=by
 refine unroll77 1963 439 776 69343 ?_
 refine unroll77 4331 435 796 75115 ?_
 refine unroll77 6879 431 819 81760 ?_
 refine unroll77 9906 426 848 90355 ?_
 refine unroll77 13112 421 883 100313 ?_
 refine unroll77 16500 415 883 100313 ?_
 exact unZ
private theorem uDzr : ulC 439327 502788 6300000000000000 119:=by
 refine unroll77 1932 440 771 68010 ?_
 refine unroll77 4292 436 790 73665 ?_
 refine unroll77 6839 432 813 80195 ?_
 refine unroll77 9446 428 842 88646 ?_
 refine unroll77 12495 423 877 98432 ?_
 refine unroll77 16143 417 922 111421 ?_
 refine unroll77 16500 411 922 111421 ?_
 exact unZ
private theorem uDzrr : ulC 440371 500751 6300000000000000 119:=by
 refine unroll77 1990 441 766 66620 ?_
 refine unroll77 4376 437 785 72234 ?_
 refine unroll77 6935 433 808 78683 ?_
 refine unroll77 9967 428 837 87007 ?_
 refine unroll77 13172 423 870 96634 ?_
 refine unroll77 16500 417 870 96634 ?_
 exact unZ
private theorem uDzrrx77 : ulC 441407 498642 6300000000000000 119:=by
 refine unroll77 2064 442 761 65240 ?_
 refine unroll77 4482 438 780 70824 ?_
 refine unroll77 7056 434 802 77197 ?_
 refine unroll77 10094 429 831 85403 ?_
 refine unroll77 13300 424 864 94880 ?_
 refine unroll77 16500 418 864 94880 ?_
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
 refine unroll77 892 428 838 86849 ?_
 refine unroll77 1546 427 845 88880 ?_
 refine unroll77 2174 426 852 90854 ?_
 refine unroll77 2805 425 859 92832 ?_
 refine unroll77 3845 423 870 96183 ?_
 refine unroll77 4623 422 884 100106 ?_
 refine unroll77 5717 420 899 104353 ?_
 refine unroll77 6928 418 914 108841 ?_
 refine unroll77 8185 416 931 113549 ?_
 refine unroll77 9464 414 948 118481 ?_
 refine unroll77 11176 411 972 125396 ?_
 refine unroll77 13060 408 1000 133384 ?_
 refine unroll77 15030 405 1031 142201 ?_
 refine unroll77 16500 401 1031 142201 ?_
 exact unZ
private theorem uDzj : ulC 428842 504406 5064000000000000 119:=by
 refine unroll77 826 429 833 85291 ?_
 refine unroll77 1458 428 839 87220 ?_
 refine unroll77 2074 427 846 89135 ?_
 refine unroll77 2700 426 853 91072 ?_
 refine unroll77 3738 424 864 94360 ?_
 refine unroll77 4515 423 877 98212 ?_
 refine unroll77 5608 421 892 102384 ?_
 refine unroll77 6816 419 907 106787 ?_
 refine unroll77 8070 417 923 111407 ?_
 refine unroll77 9346 415 940 116243 ?_
 refine unroll77 10633 413 940 116243 ?_
 refine unroll77 12352 410 964 123020 ?_
 refine unroll77 14247 407 991 130842 ?_
 refine unroll77 16230 404 1021 139469 ?_
 refine unroll77 16500 400 1071 153679 ?_
 exact unZ
private theorem uDzk : ulC 429850 502752 5064000000000000 119:=by
 refine unroll77 819 430 827 83696 ?_
 refine unroll77 1448 429 833 85584 ?_
 refine unroll77 2063 428 840 87468 ?_
 refine unroll77 2689 427 847 89373 ?_
 refine unroll77 3318 426 858 92603 ?_
 refine unroll77 4358 424 866 95041 ?_
 refine unroll77 5135 423 879 98626 ?_
 refine unroll77 6228 421 893 102704 ?_
 refine unroll77 7438 419 908 107084 ?_
 refine unroll77 8692 417 924 111705 ?_
 refine unroll77 9965 415 924 111705 ?_
 refine unroll77 11670 412 947 118197 ?_
 refine unroll77 13548 409 973 125686 ?_
 refine unroll77 15510 406 1002 133927 ?_
 refine unroll77 16500 402 1035 143541 ?_
 exact unZ
private theorem uDzkr : ulC 430894 500715 5064000000000000 119:=by
 refine unroll77 900 431 821 82037 ?_
 refine unroll77 1558 430 828 83977 ?_
 refine unroll77 2188 429 834 85858 ?_
 refine unroll77 3226 427 845 88995 ?_
 refine unroll77 4002 426 858 92651 ?_
 refine unroll77 5092 424 871 96603 ?_
 refine unroll77 6296 422 886 100769 ?_
 refine unroll77 7543 420 901 105132 ?_
 refine unroll77 8810 418 917 109691 ?_
 refine unroll77 10085 416 917 109691 ?_
 refine unroll77 11787 413 939 116074 ?_
 refine unroll77 13658 410 965 123423 ?_
 refine unroll77 15611 407 993 131508 ?_
 refine unroll77 16500 403 1036 143778 ?_
 exact unZ
private theorem uDzkrx77 : ulC 431930 498606 5064000000000000 119:=by
 refine unroll77 998 432 815 80388 ?_
 refine unroll77 1689 431 822 82392 ?_
 refine unroll77 2744 429 833 85487 ?_
 refine unroll77 3933 427 845 89042 ?_
 refine unroll77 5171 425 858 92864 ?_
 refine unroll77 6427 423 872 96881 ?_
 refine unroll77 7692 421 887 101085 ?_
 refine unroll77 8962 419 907 106963 ?_
 refine unroll77 10652 416 931 113713 ?_
 refine unroll77 12503 413 957 121108 ?_
 refine unroll77 14429 410 985 129107 ?_
 refine unroll77 16500 406 985 129107 ?_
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
 refine unroll77 6890 461 670 40466 ?_
 refine unroll77 15570 449 713 53240 ?_
 refine unroll77 16500 433 713 53240 ?_
 exact unZ
private theorem uDzy : ulC 461395 504544 12000000000000000 178:=by
 refine unroll77 6692 462 666 39620 ?_
 refine unroll77 15328 450 709 52090 ?_
 refine unroll77 16500 434 709 52090 ?_
 exact unZ
private theorem uDzz : ulC 462403 502890 12000000000000000 178:=by
 refine unroll77 6547 463 663 38752 ?_
 refine unroll77 15162 451 705 50951 ?_
 refine unroll77 16500 436 705 50951 ?_
 exact unZ
private theorem uDzzr : ulC 463447 500853 12000000000000000 178:=by
 refine unroll77 6482 464 660 37848 ?_
 refine unroll77 15112 452 701 49820 ?_
 refine unroll77 16500 437 701 49820 ?_
 exact unZ
private theorem uDzzrx77 : ulC 464483 498744 12000000000000000 178:=by
 refine unroll77 6428 465 657 36946 ?_
 refine unroll77 15080 453 697 48703 ?_
 refine unroll77 16500 438 697 48703 ?_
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
 refine unroll77 1362 429 831 84819 ?_
 refine unroll77 2584 427 843 88477 ?_
 refine unroll77 3840 425 857 92323 ?_
 refine unroll77 5108 423 871 96338 ?_
 refine unroll77 6794 420 890 101946 ?_
 refine unroll77 8636 417 912 108375 ?_
 refine unroll77 10546 414 937 115406 ?_
 refine unroll77 12495 411 963 122991 ?_
 refine unroll77 14903 407 998 133016 ?_
 refine unroll77 16500 403 998 133016 ?_
 exact unZ
private theorem uDz2 : ulC 429952 504452 5250000000000000 178:=by
 refine unroll77 1294 430 825 83294 ?_
 refine unroll77 2488 428 838 86821 ?_
 refine unroll77 3734 426 851 90577 ?_
 refine unroll77 4998 424 864 94516 ?_
 refine unroll77 6680 421 883 100018 ?_
 refine unroll77 8519 418 905 106327 ?_
 refine unroll77 10424 415 929 113224 ?_
 refine unroll77 12366 412 955 120662 ?_
 refine unroll77 14764 408 990 130478 ?_
 refine unroll77 16500 404 990 130478 ?_
 exact unZ
private theorem uDz3 : ulC 430960 502798 5250000000000000 178:=by
 refine unroll77 1283 431 820 81731 ?_
 refine unroll77 2474 429 832 85193 ?_
 refine unroll77 3718 427 845 88883 ?_
 refine unroll77 4981 425 858 92754 ?_
 refine unroll77 6662 422 877 98161 ?_
 refine unroll77 8498 419 898 104359 ?_
 refine unroll77 10399 416 922 111129 ?_
 refine unroll77 12336 413 947 118423 ?_
 refine unroll77 14725 409 981 128048 ?_
 refine unroll77 16500 405 981 128048 ?_
 exact unZ
private theorem uDz3r : ulC 432004 500761 5250000000000000 178:=by
 refine unroll77 1362 432 814 80107 ?_
 refine unroll77 2584 430 826 83589 ?_
 refine unroll77 3840 428 839 87248 ?_
 refine unroll77 5106 426 856 92361 ?_
 refine unroll77 6786 423 877 98211 ?_
 refine unroll77 8620 420 899 104591 ?_
 refine unroll77 10516 417 923 111447 ?_
 refine unroll77 12441 414 954 120473 ?_
 refine unroll77 14814 410 991 130914 ?_
 refine unroll77 16500 406 991 130914 ?_
 exact unZ
private theorem uDz3rx77 : ulC 433040 498652 5250000000000000 178:=by
 refine unroll77 1456 433 808 78494 ?_
 refine unroll77 2717 431 820 82012 ?_
 refine unroll77 3986 429 833 85644 ?_
 refine unroll77 5668 426 851 90688 ?_
 refine unroll77 7497 423 871 96448 ?_
 refine unroll77 9384 420 892 102722 ?_
 refine unroll77 11301 417 916 109459 ?_
 refine unroll77 13658 413 947 118322 ?_
 refine unroll77 16201 409 983 128565 ?_
 refine unroll77 16500 404 983 128565 ?_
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
 refine unroll77 443 415 925 111657 ?_
 refine unroll77 531 415 925 111657 ?_
 refine unroll77 944 414 931 113348 ?_
 refine unroll77 1082 414 933 113906 ?_
 refine unroll77 1512 413 939 115716 ?_
 refine unroll77 1656 413 939 115716 ?_
 refine unroll77 2101 412 948 118174 ?_
 refine unroll77 2256 412 948 118174 ?_
 refine unroll77 2715 411 956 120473 ?_
 refine unroll77 3280 410 964 122965 ?_
 refine unroll77 3886 409 973 125565 ?_
 refine unroll77 4506 408 982 128245 ?_
 refine unroll77 5135 407 992 131000 ?_
 refine unroll77 5769 406 1002 133819 ?_
 refine unroll77 6407 405 1012 136712 ?_
 refine unroll77 7049 404 1022 139678 ?_
 refine unroll77 7696 403 1033 142720 ?_
 refine unroll77 8346 402 1051 147940 ?_
 refine unroll77 9421 400 1072 154115 ?_
 refine unroll77 10663 398 1096 160895 ?_
 refine unroll77 11982 396 1121 168155 ?_
 refine unroll77 13341 394 1121 168155 ?_
 refine unroll77 15183 391 1157 178486 ?_
 refine unroll77 16500 388 1200 190842 ?_
 exact unZ
private theorem uDzv : ulC 415698 504410 4020000000000000 178:=by
 refine unroll77 388 416 917 109364 ?_
 refine unroll77 842 415 924 111248 ?_
 refine unroll77 993 415 925 111785 ?_
 refine unroll77 1426 414 932 113558 ?_
 refine unroll77 1572 414 934 114142 ?_
 refine unroll77 2012 413 940 115967 ?_
 refine unroll77 2166 413 940 115967 ?_
 refine unroll77 2622 412 948 118220 ?_
 refine unroll77 3185 411 956 120664 ?_
 refine unroll77 3788 410 965 123212 ?_
 refine unroll77 4406 409 974 125839 ?_
 refine unroll77 5032 408 983 128533 ?_
 refine unroll77 5663 407 993 131294 ?_
 refine unroll77 6298 406 1003 134126 ?_
 refine unroll77 6936 405 1013 137029 ?_
 refine unroll77 7579 404 1023 140006 ?_
 refine unroll77 8226 403 1041 145108 ?_
 refine unroll77 9298 401 1054 149004 ?_
 refine unroll77 10534 399 1075 154764 ?_
 refine unroll77 11844 397 1098 161395 ?_
 refine unroll77 13196 395 1123 168621 ?_
 refine unroll77 15025 392 1159 178969 ?_
 refine unroll77 16500 389 1159 178969 ?_
 exact unZ
private theorem uDzw : ulC 416706 502756 4020000000000000 178:=by
 refine unroll77 395 417 910 107351 ?_
 refine unroll77 849 416 917 109213 ?_
 refine unroll77 1001 416 918 109742 ?_
 refine unroll77 1434 415 924 111484 ?_
 refine unroll77 1578 415 924 111484 ?_
 refine unroll77 2018 414 933 113846 ?_
 refine unroll77 2171 414 933 113846 ?_
 refine unroll77 2626 413 940 116060 ?_
 refine unroll77 3188 412 948 118456 ?_
 refine unroll77 3788 411 957 120954 ?_
 refine unroll77 4404 410 966 123530 ?_
 refine unroll77 5028 409 975 126172 ?_
 refine unroll77 5656 408 985 128878 ?_
 refine unroll77 6288 407 994 131651 ?_
 refine unroll77 6924 406 1004 134492 ?_
 refine unroll77 7563 405 1014 137406 ?_
 refine unroll77 8206 404 1032 142404 ?_
 refine unroll77 9272 402 1045 146211 ?_
 refine unroll77 10078 401 1064 151844 ?_
 refine unroll77 11217 399 1087 158328 ?_
 refine unroll77 12492 397 1111 165386 ?_
 refine unroll77 13828 395 1111 165386 ?_
 refine unroll77 15652 392 1147 175484 ?_
 refine unroll77 16500 389 1192 188531 ?_
 exact unZ
private theorem uDzwr : ulC 417750 500719 4020000000000000 178:=by
 refine unroll77 492 418 903 105264 ?_
 refine unroll77 978 417 909 107129 ?_
 refine unroll77 1522 416 917 109273 ?_
 refine unroll77 1702 416 917 109273 ?_
 refine unroll77 2160 415 924 111547 ?_
 refine unroll77 2720 414 933 113904 ?_
 refine unroll77 3317 413 941 116322 ?_
 refine unroll77 3928 412 950 118799 ?_
 refine unroll77 4546 411 958 121335 ?_
 refine unroll77 5169 410 967 123930 ?_
 refine unroll77 5796 409 977 126584 ?_
 refine unroll77 6425 408 986 129303 ?_
 refine unroll77 7058 407 996 132089 ?_
 refine unroll77 7693 406 1012 136873 ?_
 refine unroll77 8748 404 1025 140504 ?_
 refine unroll77 9542 403 1044 145882 ?_
 refine unroll77 10667 401 1065 152062 ?_
 refine unroll77 11924 399 1088 158776 ?_
 refine unroll77 13240 397 1088 158776 ?_
 refine unroll77 15035 394 1122 168375 ?_
 refine unroll77 16500 391 1161 179652 ?_
 exact unZ
private theorem uDzwrx77 : ulC 418786 498610 4020000000000000 178:=by
 refine unroll77 607 419 895 103193 ?_
 refine unroll77 1130 418 902 105165 ?_
 refine unroll77 1685 417 910 107324 ?_
 refine unroll77 2271 416 918 109576 ?_
 refine unroll77 2874 415 926 111898 ?_
 refine unroll77 3486 414 934 114274 ?_
 refine unroll77 4101 413 942 116707 ?_
 refine unroll77 4719 412 951 119195 ?_
 refine unroll77 5340 411 960 121742 ?_
 refine unroll77 5964 410 969 124348 ?_
 refine unroll77 6590 409 984 128825 ?_
 refine unroll77 7630 407 996 132211 ?_
 refine unroll77 8410 406 1013 137225 ?_
 refine unroll77 9515 404 1033 142980 ?_
 refine unroll77 10748 402 1055 149208 ?_
 refine unroll77 12038 400 1078 155846 ?_
 refine unroll77 13360 398 1078 155846 ?_
 refine unroll77 15148 395 1111 165261 ?_
 refine unroll77 16500 392 1150 176323 ?_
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
