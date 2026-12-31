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
 min D.n0 ((321203+2*D.n3-(D.W_F+1-5*wY))/4)
theorem uAe6(D:ubN):u0P D<=D.n0:=min_le_left _ _
theorem uCHw(D:ubN) :
  u0P D=0\/4*u0P D+(D.W_F+1-5*wY)<=321203+2*D.n3:=by
 unfold u0P
 omega
def uzw(D:ubN)(F:Finset I):Prop:=
 1476501<=(F \ (Finset.univ.filter fun i=>D.k i=0)).card+u0P D /\
 ∃A:Finset I,1476501<=A.card/\G_val D.W_F D.k A<86001 /\
  ∀i∈A,D.k i≠0->i∈F
theorem uAe8(D:ubN)(A F:Finset I)
  (many:1476501<=A.card)
  (gap:G_val D.W_F D.k A<86001)
  (covers:∀i∈A,D.k i≠0->i∈F):
  uzw D F:=by
 refine⟨?_,A,many,gap,covers⟩
 classical
 let Z₀:=Finset.univ.filter fun i=>D.k i=0
 let A₀:=A.filter fun i=>D.k i=0
 let A₁:=A.filter fun i=>D.k i=1
 let A₂:=A.filter fun i=>D.k i=2
 let A₃:=A.filter fun i=>3<=D.k i
 have a0:A₀.card<=D.n0:=by
  unfold n0<;>apply Finset.card_le_card<;>intro i hi<;>exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
 have a3:A₃.card<=D.n3:=by
  unfold n3<;>apply Finset.card_le_card<;>intro i hi<;>exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
 have ss:A₁∪A₂∪A₃⊆F\Z₀:=by
  intro i hi
  simp only[A₁,A₂,A₃,Finset.mem_union,Finset.mem_filter] at hi
  have g:i∈A/\D.k i≠0:=by rcases hi with (⟨m,k⟩|⟨m,k⟩)|⟨m,k⟩<;>exact⟨m,by omega⟩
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
  rcases Finset.mem_union.mp a with a|a<;>have x:=(Finset.mem_filter.mp a).2<;>omega
 have le:=Finset.card_le_card ss
 rw[Finset.card_union_of_disjoint dk,Finset.card_union_of_disjoint dj] at le
 have whole:A⊆A₀∪(F\Z₀):=by
  intro i hi
  by_cases h:D.k i=0
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
  exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨covers i hi h,fun g=>h (Finset.mem_filter.mp g).2⟩)
 have n:=many.trans ((Finset.card_le_card whole).trans (Finset.card_union_le _ _))
 change (D.W_F:ℤ)-((1048574:ℕ):ℤ)-((A₁.card+3*A₂.card+5*A₃.card:ℕ):ℤ)+(A₀.card:ℤ)<86001 at gap
 change 1476501<=(F\Z₀).card+min D.n0 ((321203+2*D.n3-(D.W_F+1-5*1048575))/4)
 have hw:D.W_F+1>=5*1048575:=D.hWF_lo
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end ProofsGapSignal63
section ProofsUnitTickets72x0
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
theorem relaxU78{a w a' w' c c':ℤ}{B:ℕ}(lo:c<=c')(t:ulC a w B c)
 (h:a'<=a/\w'<=w:=by decide):ulC a' w' B c':=by
 intro z l r
 obtain⟨n,hn,s,d,m,e,x,y,p,b1,b2,b3,b4,b5,b6,ok⟩:=t z (lo.trans l) r
 exact⟨n,hn,s,d,m,e,x,y,p,b1,b2,b3,by omega,b5,by omega,ok⟩
private theorem cash80xunitSpan78x0x0:ulC 468801 507908 12000000000000000 0:=by
 refine unroll77 2376 469 654 35723 ?_
 refine unroll77 5390 465 667 39541 ?_
 refine unroll77 9065 460 685 44697 ?_
 refine unroll77 13825 453 711 52303 ?_
 refine unroll77 16500 444 760 66127 ?_
 exact unZ
private theorem cash80xunitSpan78x0x10:ulC 471561 503382 12000000000000000 0:=by
 refine unroll77 1789 472 646 33362 ?_
 refine unroll77 4104 469 655 36090 ?_
 refine unroll77 7081 465 668 39899 ?_
 refine unroll77 11203 459 688 45792 ?_
 refine unroll77 16114 452 716 53830 ?_
 refine unroll77 16500 443 775 70065 ?_
 exact unZ
theorem unitSpan78x0{l c:ℕ}(lo:0<=c)(hi:c<=475)(s:3*l<=c):uvC l c 12000000000000000:=by
 refine⟨⟨_,?_,_,uAmr,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine⟨(-13261),158,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x0x10
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x0x10
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x0x10
theorem uDzV{l c:ℕ}(lo:0<=c)(hi:c<=118)(s:3*l<=c):uvC l c 12000000000000000:=
 unitSpan78x0 (by omega) (by omega) s
private theorem cash80xuAnCx0:ulC 454074 507620 8000000000000000 0:=by
 refine unroll77 46 455 712 51307 ?_
 refine unroll77 504 454 715 52149 ?_
 refine unroll77 679 454 716 52452 ?_
 refine unroll77 1184 453 719 53395 ?_
 refine unroll77 1812 452 723 54573 ?_
 refine unroll77 2484 451 727 55858 ?_
 refine unroll77 3170 450 732 57196 ?_
 refine unroll77 3858 449 737 58569 ?_
 refine unroll77 4545 448 742 59967 ?_
 refine unroll77 5656 446 750 62316 ?_
 refine unroll77 6918 444 759 65066 ?_
 refine unroll77 8228 442 770 68037 ?_
 refine unroll77 9550 440 780 71156 ?_
 refine unroll77 11290 437 795 75486 ?_
 refine unroll77 13177 434 813 80428 ?_
 refine unroll77 15113 431 831 85795 ?_
 refine unroll77 16500 427 860 93900 ?_
 exact unZ
private theorem cash80xuAnCx6:ulC 454560 506530 8000000000000000 0:=by
 refine unroll77 288 455 711 51138 ?_
 refine unroll77 399 455 712 51327 ?_
 refine unroll77 882 454 715 52212 ?_
 refine unroll77 1504 453 719 53358 ?_
 refine unroll77 2176 452 723 54617 ?_
 refine unroll77 2865 451 728 55934 ?_
 refine unroll77 3557 450 732 57284 ?_
 refine unroll77 4248 449 737 58664 ?_
 refine unroll77 5362 447 745 60978 ?_
 refine unroll77 6629 445 754 63684 ?_
 refine unroll77 7944 443 764 66609 ?_
 refine unroll77 9272 441 775 69678 ?_
 refine unroll77 11016 438 790 73941 ?_
 refine unroll77 12906 435 807 78801 ?_
 refine unroll77 14844 432 825 84077 ?_
 refine unroll77 16500 428 852 91752 ?_
 exact unZ
private theorem cash80xuAnCx8:ulC 454958 505391 8000000000000000 0:=by
 refine unroll77 541 455 710 50961 ?_
 refine unroll77 1189 454 714 52127 ?_
 refine unroll77 1874 453 719 53384 ?_
 refine unroll77 2570 452 723 54687 ?_
 refine unroll77 3268 451 728 56022 ?_
 refine unroll77 3963 450 732 57381 ?_
 refine unroll77 5084 448 740 59659 ?_
 refine unroll77 6356 446 750 62329 ?_
 refine unroll77 7677 444 760 65208 ?_
 refine unroll77 9008 442 770 68232 ?_
 refine unroll77 10758 439 785 72423 ?_
 refine unroll77 12652 436 801 77204 ?_
 refine unroll77 14592 433 819 82393 ?_
 refine unroll77 16500 429 845 89673 ?_
 exact unZ
private theorem cash80xuAnCx9:ulC 455540 504458 8000000000000000 0:=by
 refine unroll77 306 456 707 50021 ?_
 refine unroll77 866 455 711 51020 ?_
 refine unroll77 1521 454 715 52197 ?_
 refine unroll77 2208 453 719 53461 ?_
 refine unroll77 2905 452 723 54765 ?_
 refine unroll77 3602 451 728 56104 ?_
 refine unroll77 4297 450 733 57463 ?_
 refine unroll77 5418 448 741 59744 ?_
 refine unroll77 6690 446 750 62416 ?_
 refine unroll77 8010 444 760 65299 ?_
 refine unroll77 9341 442 770 68324 ?_
 refine unroll77 11090 439 785 72523 ?_
 refine unroll77 12983 436 802 77309 ?_
 refine unroll77 14922 433 820 82505 ?_
 refine unroll77 16500 429 847 90137 ?_
 exact unZ
private theorem cash80xuAnCx10:ulC 456330 503094 8000000000000000 0:=by
 refine unroll77 165 457 704 49029 ?_
 refine unroll77 229 457 704 49135 ?_
 refine unroll77 698 456 707 49963 ?_
 refine unroll77 878 456 708 50266 ?_
 refine unroll77 1389 455 711 51182 ?_
 refine unroll77 2024 454 715 52332 ?_
 refine unroll77 2704 453 719 53582 ?_
 refine unroll77 3398 452 724 54887 ?_
 refine unroll77 4094 451 728 56223 ?_
 refine unroll77 5218 449 736 58468 ?_
 refine unroll77 6495 447 745 61098 ?_
 refine unroll77 7820 445 755 63939 ?_
 refine unroll77 9156 443 765 66920 ?_
 refine unroll77 10910 440 780 71052 ?_
 refine unroll77 12807 437 796 75761 ?_
 refine unroll77 14750 434 814 80872 ?_
 refine unroll77 16500 430 840 88202 ?_
 exact unZ
private theorem cash80xuAnCx11:ulC 457300 501243 8000000000000000 0:=by
 refine unroll77 130 458 700 47977 ?_
 refine unroll77 180 458 700 48059 ?_
 refine unroll77 646 457 703 48866 ?_
 refine unroll77 826 457 704 49163 ?_
 refine unroll77 1338 456 707 50066 ?_
 refine unroll77 1977 455 711 51197 ?_
 refine unroll77 2660 454 715 52432 ?_
 refine unroll77 3358 453 719 53718 ?_
 refine unroll77 4058 452 724 55037 ?_
 refine unroll77 5188 450 732 57250 ?_
 refine unroll77 6471 448 741 59844 ?_
 refine unroll77 7802 446 750 62643 ?_
 refine unroll77 9143 444 760 65582 ?_
 refine unroll77 10902 441 775 69653 ?_
 refine unroll77 12804 438 791 74293 ?_
 refine unroll77 14750 435 808 79322 ?_
 refine unroll77 16500 431 834 86536 ?_
 exact unZ
private theorem cash80xuAnCx12:ulC 458300 498969 8000000000000000 0:=by
 refine unroll77 184 459 696 46881 ?_
 refine unroll77 705 458 699 47756 ?_
 refine unroll77 907 458 700 48082 ?_
 refine unroll77 1431 457 703 48986 ?_
 refine unroll77 2077 456 707 50109 ?_
 refine unroll77 2766 455 711 51329 ?_
 refine unroll77 3468 454 715 52600 ?_
 refine unroll77 4172 453 720 53903 ?_
 refine unroll77 5307 451 727 56084 ?_
 refine unroll77 6596 449 736 58644 ?_
 refine unroll77 7932 447 746 61408 ?_
 refine unroll77 9278 445 756 64306 ?_
 refine unroll77 11042 442 770 68317 ?_
 refine unroll77 12948 439 786 72889 ?_
 refine unroll77 15315 435 807 78971 ?_
 refine unroll77 16500 431 837 87308 ?_
 exact unZ
theorem uAnC{l c:ℕ}(lo:0<=c)(hi:c<=118)(s:8*l<=c):uvC l c 8000000000000000:=by
 refine⟨⟨_,?_,_,uBPJ,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine⟨(0),14,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuAnCx0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuAnCx0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuAnCx0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuAnCx0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuAnCx0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuAnCx0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuAnCx6
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuAnCx6
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuAnCx8
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuAnCx9
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuAnCx10
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuAnCx11
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuAnCx12
theorem uDzW{l c:ℕ}(lo:0<=c)(hi:c<=118)(s:36*l<=c):uvC l c 8000000000000000:=
 uAnC lo hi (by omega)
theorem uDzg{l c:ℕ}(lo:119<=c)(hi:c<=177)(s:3*l<=c):uvC l c 12000000000000000:=
 unitSpan78x0 (by omega) (by omega) s
private theorem cash80xuDzox0:ulC 438065 507636 6300000000000000 119:=by
 refine unroll77 1752 438 783 71313 ?_
 refine unroll77 3552 435 799 75961 ?_
 refine unroll77 5403 432 816 81019 ?_
 refine unroll77 7268 429 835 86421 ?_
 refine unroll77 9542 425 860 93475 ?_
 refine unroll77 11965 421 888 101535 ?_
 refine unroll77 14455 417 919 110449 ?_
 refine unroll77 16500 413 956 120897 ?_
 exact unZ
private theorem cash80xuDzox9:ulC 441407 504474 6300000000000000 119:=by
 refine unroll77 839 442 766 66630 ?_
 refine unroll77 1916 440 775 69232 ?_
 refine unroll77 3115 438 786 72220 ?_
 refine unroll77 4354 436 797 75424 ?_
 refine unroll77 5602 434 809 78783 ?_
 refine unroll77 6852 432 821 82278 ?_
 refine unroll77 8101 430 833 85908 ?_
 refine unroll77 9752 427 851 90971 ?_
 refine unroll77 11548 424 871 96748 ?_
 refine unroll77 13400 421 893 103042 ?_
 refine unroll77 15280 418 917 109804 ?_
 refine unroll77 16500 414 953 120169 ?_
 exact unZ
theorem uDzo{l c:ℕ}(lo:119<=c)(hi:c<=177)(s:8*l<=c):uvC l c 6300000000000000:=by
 refine⟨⟨_,?_,_,uDim,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine⟨(16893),22,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzox0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzox0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzox0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzox0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzox0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzox0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzox0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzox0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzox0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzox9
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzox9
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzox9
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzox9
private theorem cash80xuDzhx0:ulC 427903 507600 5064000000000000 119:=by
 refine unroll77 587 428 841 87599 ?_
 refine unroll77 1140 427 847 89349 ?_
 refine unroll77 1723 426 853 91215 ?_
 refine unroll77 2315 425 860 93153 ?_
 refine unroll77 2911 424 867 95138 ?_
 refine unroll77 3509 423 874 97166 ?_
 refine unroll77 4108 422 881 99237 ?_
 refine unroll77 4707 421 888 101350 ?_
 refine unroll77 5308 420 896 103509 ?_
 refine unroll77 5910 419 904 105713 ?_
 refine unroll77 6513 418 911 107961 ?_
 refine unroll77 7118 417 919 110262 ?_
 refine unroll77 7725 416 928 112611 ?_
 refine unroll77 8732 414 942 116655 ?_
 refine unroll77 9484 413 952 119690 ?_
 refine unroll77 10550 411 968 124201 ?_
 refine unroll77 11734 409 986 129352 ?_
 refine unroll77 12968 407 1005 134911 ?_
 refine unroll77 14231 405 1026 140809 ?_
 refine unroll77 15514 403 1048 147042 ?_
 refine unroll77 16500 400 1083 157135 ?_
 exact unZ
private theorem cash80xuDzhx7:ulC 429170 506044 5064000000000000 119:=by
 refine unroll77 557 429 835 85989 ?_
 refine unroll77 708 429 837 86433 ?_
 refine unroll77 1152 428 842 87835 ?_
 refine unroll77 1304 428 843 88290 ?_
 refine unroll77 1749 427 848 89719 ?_
 refine unroll77 1902 427 850 90186 ?_
 refine unroll77 2346 426 855 91645 ?_
 refine unroll77 2892 425 861 93441 ?_
 refine unroll77 3471 424 868 95381 ?_
 refine unroll77 4063 423 875 97395 ?_
 refine unroll77 4660 422 882 99466 ?_
 refine unroll77 5259 421 889 101581 ?_
 refine unroll77 5860 420 897 103745 ?_
 refine unroll77 6462 419 904 105953 ?_
 refine unroll77 7065 418 912 108209 ?_
 refine unroll77 7670 417 920 110515 ?_
 refine unroll77 8277 416 928 112870 ?_
 refine unroll77 8886 415 937 115280 ?_
 refine unroll77 9498 414 945 117743 ?_
 refine unroll77 10112 413 954 120263 ?_
 refine unroll77 11131 411 969 124598 ?_
 refine unroll77 11893 410 981 127868 ?_
 refine unroll77 12976 408 998 132718 ?_
 refine unroll77 14180 406 1017 138275 ?_
 refine unroll77 15438 404 1038 144287 ?_
 refine unroll77 16500 402 1062 151060 ?_
 exact unZ
private theorem cash80xuDzhx10:ulC 430930 503074 5064000000000000 119:=by
 refine unroll77 464 431 824 82881 ?_
 refine unroll77 582 431 825 83218 ?_
 refine unroll77 1016 430 830 84543 ?_
 refine unroll77 1165 430 831 84971 ?_
 refine unroll77 1608 429 836 86353 ?_
 refine unroll77 1760 429 838 86801 ?_
 refine unroll77 2204 428 843 88212 ?_
 refine unroll77 2750 427 849 89945 ?_
 refine unroll77 3329 426 855 91819 ?_
 refine unroll77 3920 425 862 93767 ?_
 refine unroll77 4516 424 869 95764 ?_
 refine unroll77 5113 423 876 97806 ?_
 refine unroll77 5712 422 883 99891 ?_
 refine unroll77 6312 421 891 102022 ?_
 refine unroll77 6913 420 898 104194 ?_
 refine unroll77 7516 419 906 106416 ?_
 refine unroll77 8120 418 914 108684 ?_
 refine unroll77 8725 417 922 111002 ?_
 refine unroll77 9332 416 930 113370 ?_
 refine unroll77 9942 415 938 115791 ?_
 refine unroll77 10554 414 947 118268 ?_
 refine unroll77 11570 412 962 122532 ?_
 refine unroll77 12330 411 973 125741 ?_
 refine unroll77 13408 409 990 130507 ?_
 refine unroll77 14607 407 1009 135960 ?_
 refine unroll77 15859 405 1029 141859 ?_
 refine unroll77 16500 403 1055 149184 ?_
 exact unZ
private theorem cash80xuDzhx12:ulC 431930 498949 5064000000000000 119:=by
 refine unroll77 1032 432 817 80778 ?_
 refine unroll77 1739 431 824 82839 ?_
 refine unroll77 2766 429 835 85972 ?_
 refine unroll77 3903 427 847 89540 ?_
 refine unroll77 5078 425 860 93361 ?_
 refine unroll77 6266 423 874 97376 ?_
 refine unroll77 7462 421 889 101569 ?_
 refine unroll77 8664 419 904 105943 ?_
 refine unroll77 9871 417 920 110507 ?_
 refine unroll77 11086 415 937 115276 ?_
 refine unroll77 12711 412 960 121982 ?_
 refine unroll77 14089 410 980 127869 ?_
 refine unroll77 15800 407 1007 135600 ?_
 refine unroll77 16500 404 1045 146240 ?_
 exact unZ
theorem uDzh{l c:ℕ}(lo:119<=c)(hi:c<=177)(s:36*l<=c):uvC l c 5064000000000000:=by
 refine⟨⟨_,?_,_,uDio,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine⟨(26370),4,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzhx0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzhx0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzhx0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzhx0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzhx0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzhx0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzhx0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzhx7
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzhx7
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzhx7
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzhx10
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzhx10
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDzhx12
theorem uDzs{l c:ℕ}(lo:178<=c)(hi:c<=221)(s:3*l<=c):uvC l c 12000000000000000:=
 unitSpan78x0 (by omega) (by omega) s
private theorem cash80xunitSpan78x1x0:ulC 429300 507650 5250000000000000 178:=by
 refine unroll77 1060 429 834 85572 ?_
 refine unroll77 1758 428 841 87705 ?_
 refine unroll77 2394 427 848 89691 ?_
 refine unroll77 3401 425 859 92967 ?_
 refine unroll77 4143 424 868 95403 ?_
 refine unroll77 5189 422 880 98993 ?_
 refine unroll77 6342 420 894 103073 ?_
 refine unroll77 7536 418 909 107445 ?_
 refine unroll77 8748 416 925 112051 ?_
 refine unroll77 9972 414 942 116878 ?_
 refine unroll77 11207 412 960 121932 ?_
 refine unroll77 12453 410 978 127228 ?_
 refine unroll77 14122 407 1004 134691 ?_
 refine unroll77 15963 404 1035 143324 ?_
 refine unroll77 16500 401 1076 155242 ?_
 exact unZ
private theorem cash80xunitSpan78x1x8:ulC 431070 505421 5250000000000000 178:=by
 refine unroll77 789 431 823 82643 ?_
 refine unroll77 1394 430 830 84447 ?_
 refine unroll77 1998 429 836 86274 ?_
 refine unroll77 2600 428 842 88136 ?_
 refine unroll77 3201 427 849 90033 ?_
 refine unroll77 3803 426 856 91965 ?_
 refine unroll77 4404 425 862 93937 ?_
 refine unroll77 5006 424 869 95947 ?_
 refine unroll77 5609 423 877 97997 ?_
 refine unroll77 6609 421 889 101520 ?_
 refine unroll77 7352 420 898 104159 ?_
 refine unroll77 8404 418 912 108069 ?_
 refine unroll77 9567 416 927 112519 ?_
 refine unroll77 10774 414 944 117306 ?_
 refine unroll77 12004 412 961 122357 ?_
 refine unroll77 13249 410 980 127669 ?_
 refine unroll77 14508 408 999 133248 ?_
 refine unroll77 16198 405 1027 141116 ?_
 refine unroll77 16500 402 1068 152865 ?_
 exact unZ
private theorem cash80xunitSpan78x1x11:ulC 433040 501273 5250000000000000 178:=by
 refine unroll77 963 433 812 79385 ?_
 refine unroll77 1629 432 818 81291 ?_
 refine unroll77 2253 431 825 83121 ?_
 refine unroll77 3258 429 835 86173 ?_
 refine unroll77 3998 428 843 88448 ?_
 refine unroll77 5041 426 855 91798 ?_
 refine unroll77 6190 424 868 95601 ?_
 refine unroll77 7377 422 882 99669 ?_
 refine unroll77 8580 420 897 103950 ?_
 refine unroll77 9791 418 913 108426 ?_
 refine unroll77 11010 416 929 113105 ?_
 refine unroll77 12238 414 946 117996 ?_
 refine unroll77 13476 412 964 123114 ?_
 refine unroll77 15134 409 989 130322 ?_
 refine unroll77 16500 406 1021 139356 ?_
 exact unZ
theorem unitSpan78x1{l c:ℕ}(lo:178<=c)(hi:c<=235)(s:8*l<=c):uvC l c 5250000000000000:=by
 refine⟨⟨_,?_,_,uDin,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine⟨(25260),29,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x1x0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x1x0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x1x0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x1x0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x1x0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x1x0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x1x0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x1x0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x1x8
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x1x8
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x1x8
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x1x11
 ·exact relaxU78 (by exact_mod_cast lo) cash80xunitSpan78x1x11
theorem uDz0{l c:ℕ}(lo:178<=c)(hi:c<=221)(s:8*l<=c):uvC l c 5250000000000000:=
 unitSpan78x1 (by omega) (by omega) s
private theorem cash80xuDztx0:ulC 414216 507604 4020000000000000 178:=by
 refine unroll77 516 414 933 113851 ?_
 refine unroll77 630 414 934 114295 ?_
 refine unroll77 668 414 935 114446 ?_
 refine unroll77 682 414 935 114495 ?_
 refine unroll77 1072 413 941 116153 ?_
 refine unroll77 1204 413 943 116674 ?_
 refine unroll77 1248 413 943 116851 ?_
 refine unroll77 1650 412 949 118583 ?_
 refine unroll77 1786 412 951 119132 ?_
 refine unroll77 2220 411 958 121028 ?_
 refine unroll77 2367 411 960 121633 ?_
 refine unroll77 2806 410 966 123584 ?_
 refine unroll77 2955 410 969 124209 ?_
 refine unroll77 3396 409 976 126208 ?_
 refine unroll77 3547 409 978 126848 ?_
 refine unroll77 3990 408 985 128894 ?_
 refine unroll77 4142 408 987 129552 ?_
 refine unroll77 4588 407 994 131643 ?_
 refine unroll77 5135 406 1003 134223 ?_
 refine unroll77 5720 405 1013 137021 ?_
 refine unroll77 6320 404 1023 139941 ?_
 refine unroll77 6928 403 1034 142953 ?_
 refine unroll77 7541 402 1044 146048 ?_
 refine unroll77 8159 401 1055 149227 ?_
 refine unroll77 8782 400 1067 152494 ?_
 refine unroll77 9410 399 1078 155847 ?_
 refine unroll77 10044 398 1090 159291 ?_
 refine unroll77 10683 397 1103 162836 ?_
 refine unroll77 11746 395 1124 168941 ?_
 refine unroll77 12552 394 1140 173612 ?_
 refine unroll77 13696 392 1164 180549 ?_
 refine unroll77 14982 390 1192 188581 ?_
 refine unroll77 16341 388 1223 197383 ?_
 refine unroll77 16500 385 1281 214134 ?_
 exact unZ
private theorem cash80xuDztx2:ulC 414331 507320 4020000000000000 178:=by
 refine unroll77 198 415 927 112162 ?_
 refine unroll77 590 414 933 113795 ?_
 refine unroll77 722 414 934 114307 ?_
 refine unroll77 766 414 935 114483 ?_
 refine unroll77 1167 413 941 116178 ?_
 refine unroll77 1302 413 943 116716 ?_
 refine unroll77 1735 412 949 118568 ?_
 refine unroll77 1882 412 951 119160 ?_
 refine unroll77 2320 411 958 121072 ?_
 refine unroll77 2468 411 960 121685 ?_
 refine unroll77 2907 410 967 123636 ?_
 refine unroll77 3056 410 969 124264 ?_
 refine unroll77 3498 409 976 126261 ?_
 refine unroll77 3648 409 978 126907 ?_
 refine unroll77 4092 408 985 128948 ?_
 refine unroll77 4637 407 994 131471 ?_
 refine unroll77 5218 406 1003 134203 ?_
 refine unroll77 5815 405 1013 137050 ?_
 refine unroll77 6419 404 1023 139992 ?_
 refine unroll77 7028 403 1034 143015 ?_
 refine unroll77 7642 402 1044 146113 ?_
 refine unroll77 8261 401 1056 149294 ?_
 refine unroll77 8884 400 1067 152566 ?_
 refine unroll77 9513 399 1079 155918 ?_
 refine unroll77 10146 398 1090 159370 ?_
 refine unroll77 10786 397 1103 162914 ?_
 refine unroll77 11848 395 1124 169025 ?_
 refine unroll77 12654 394 1140 173697 ?_
 refine unroll77 13800 392 1164 180637 ?_
 refine unroll77 15086 390 1192 188680 ?_
 refine unroll77 16445 388 1223 197488 ?_
 refine unroll77 16500 385 1282 214505 ?_
 exact unZ
private theorem cash80xuDztx4:ulC 414425 507051 4020000000000000 178:=by
 refine unroll77 261 415 927 112083 ?_
 refine unroll77 674 414 933 113798 ?_
 refine unroll77 814 414 934 114338 ?_
 refine unroll77 1247 413 941 116160 ?_
 refine unroll77 1393 413 943 116740 ?_
 refine unroll77 1829 412 949 118609 ?_
 refine unroll77 1977 412 951 119206 ?_
 refine unroll77 2415 411 958 121120 ?_
 refine unroll77 2564 411 960 121731 ?_
 refine unroll77 3003 410 967 123687 ?_
 refine unroll77 3152 410 969 124316 ?_
 refine unroll77 3594 409 976 126314 ?_
 refine unroll77 4136 408 984 128779 ?_
 refine unroll77 4715 407 994 131446 ?_
 refine unroll77 5308 406 1003 134231 ?_
 refine unroll77 5909 405 1013 137098 ?_
 refine unroll77 6514 404 1023 140049 ?_
 refine unroll77 7124 403 1034 143073 ?_
 refine unroll77 7739 402 1045 146174 ?_
 refine unroll77 8358 401 1056 149362 ?_
 refine unroll77 8981 400 1067 152630 ?_
 refine unroll77 9610 399 1079 155990 ?_
 refine unroll77 10244 398 1091 159441 ?_
 refine unroll77 11298 396 1111 165390 ?_
 refine unroll77 12096 395 1127 169931 ?_
 refine unroll77 13230 393 1151 176681 ?_
 refine unroll77 14503 391 1178 184486 ?_
 refine unroll77 15847 389 1208 193031 ?_
 refine unroll77 16500 386 1260 208092 ?_
 exact unZ
private theorem cash80xuDztx5:ulC 414560 506830 4020000000000000 178:=by
 refine unroll77 313 415 926 112017 ?_
 refine unroll77 744 414 933 113800 ?_
 refine unroll77 890 414 935 114365 ?_
 refine unroll77 1324 413 941 116198 ?_
 refine unroll77 1471 413 943 116777 ?_
 refine unroll77 1908 412 949 118649 ?_
 refine unroll77 2055 412 951 119246 ?_
 refine unroll77 2494 411 958 121158 ?_
 refine unroll77 2642 411 960 121773 ?_
 refine unroll77 3082 410 967 123729 ?_
 refine unroll77 3231 410 969 124355 ?_
 refine unroll77 3673 409 976 126354 ?_
 refine unroll77 4216 408 985 128823 ?_
 refine unroll77 4794 407 994 131495 ?_
 refine unroll77 5387 406 1003 134277 ?_
 refine unroll77 5988 405 1013 137148 ?_
 refine unroll77 6594 404 1024 140098 ?_
 refine unroll77 7204 403 1034 143124 ?_
 refine unroll77 7818 402 1045 146230 ?_
 refine unroll77 8437 401 1056 149414 ?_
 refine unroll77 9061 400 1067 152684 ?_
 refine unroll77 9689 399 1079 156046 ?_
 refine unroll77 10323 398 1091 159499 ?_
 refine unroll77 11377 396 1112 165450 ?_
 refine unroll77 12176 395 1127 169994 ?_
 refine unroll77 13310 393 1151 176751 ?_
 refine unroll77 14584 391 1178 184559 ?_
 refine unroll77 15928 389 1208 193113 ?_
 refine unroll77 16500 386 1261 208370 ?_
 exact unZ
private theorem cash80xuDztx6:ulC 414759 506514 4020000000000000 178:=by
 refine unroll77 388 415 926 111925 ?_
 refine unroll77 459 415 927 112197 ?_
 refine unroll77 868 414 933 113897 ?_
 refine unroll77 1005 414 935 114434 ?_
 refine unroll77 1438 413 941 116253 ?_
 refine unroll77 1584 413 943 116835 ?_
 refine unroll77 2020 412 950 118708 ?_
 refine unroll77 2168 412 952 119304 ?_
 refine unroll77 2606 411 958 121218 ?_
 refine unroll77 2754 411 960 121830 ?_
 refine unroll77 3194 410 967 123786 ?_
 refine unroll77 3344 410 969 124415 ?_
 refine unroll77 3786 409 976 126416 ?_
 refine unroll77 4328 408 985 128886 ?_
 refine unroll77 4906 407 994 131558 ?_
 refine unroll77 5500 406 1004 134344 ?_
 refine unroll77 6101 405 1014 137216 ?_
 refine unroll77 6706 404 1024 140170 ?_
 refine unroll77 7316 403 1034 143194 ?_
 refine unroll77 7931 402 1045 146299 ?_
 refine unroll77 8550 401 1056 149491 ?_
 refine unroll77 9174 400 1068 152765 ?_
 refine unroll77 9803 399 1079 156125 ?_
 refine unroll77 10437 398 1091 159581 ?_
 refine unroll77 11492 396 1112 165539 ?_
 refine unroll77 12290 395 1128 170090 ?_
 refine unroll77 13425 393 1151 176844 ?_
 refine unroll77 14699 391 1178 184663 ?_
 refine unroll77 16044 389 1208 193223 ?_
 refine unroll77 16500 386 1262 208770 ?_
 exact unZ
private theorem cash80xuDztx7:ulC 415046 506048 4020000000000000 178:=by
 refine unroll77 498 415 926 111791 ?_
 refine unroll77 606 415 927 112203 ?_
 refine unroll77 1028 414 933 113950 ?_
 refine unroll77 1170 414 935 114505 ?_
 refine unroll77 1603 413 941 116333 ?_
 refine unroll77 1749 413 943 116914 ?_
 refine unroll77 2186 412 950 118788 ?_
 refine unroll77 2334 412 952 119388 ?_
 refine unroll77 2772 411 959 121304 ?_
 refine unroll77 2920 411 961 121917 ?_
 refine unroll77 3360 410 967 123874 ?_
 refine unroll77 3900 409 976 126290 ?_
 refine unroll77 4084 409 979 127078 ?_
 refine unroll77 4539 408 986 129174 ?_
 refine unroll77 5088 407 995 131722 ?_
 refine unroll77 5672 406 1004 134463 ?_
 refine unroll77 6269 405 1014 137324 ?_
 refine unroll77 6874 404 1024 140273 ?_
 refine unroll77 7484 403 1035 143304 ?_
 refine unroll77 8098 402 1046 146414 ?_
 refine unroll77 8718 401 1057 149603 ?_
 refine unroll77 9342 400 1068 152882 ?_
 refine unroll77 9970 399 1080 156251 ?_
 refine unroll77 10605 398 1092 159705 ?_
 refine unroll77 11660 396 1112 165671 ?_
 refine unroll77 12459 395 1128 170222 ?_
 refine unroll77 13594 393 1152 176994 ?_
 refine unroll77 14868 391 1179 184820 ?_
 refine unroll77 16214 389 1209 193388 ?_
 refine unroll77 16500 386 1264 209359 ?_
 exact unZ
private theorem cash80xuDztx8:ulC 415444 505375 4020000000000000 178:=by
 refine unroll77 272 416 919 110019 ?_
 refine unroll77 688 415 925 111716 ?_
 refine unroll77 828 415 927 112252 ?_
 refine unroll77 1260 414 933 114043 ?_
 refine unroll77 1406 414 935 114611 ?_
 refine unroll77 1841 413 942 116446 ?_
 refine unroll77 1988 413 944 117032 ?_
 refine unroll77 2425 412 950 118907 ?_
 refine unroll77 2573 412 952 119505 ?_
 refine unroll77 3011 411 959 121425 ?_
 refine unroll77 3160 411 961 122039 ?_
 refine unroll77 3600 410 968 124002 ?_
 refine unroll77 4140 409 976 126418 ?_
 refine unroll77 4716 408 985 129035 ?_
 refine unroll77 5307 407 995 131761 ?_
 refine unroll77 5905 406 1004 134570 ?_
 refine unroll77 6508 405 1014 137458 ?_
 refine unroll77 7114 404 1025 140421 ?_
 refine unroll77 7724 403 1035 143456 ?_
 refine unroll77 8340 402 1046 146567 ?_
 refine unroll77 8960 401 1057 149767 ?_
 refine unroll77 9584 400 1069 153052 ?_
 refine unroll77 10213 399 1080 156421 ?_
 refine unroll77 10848 398 1092 159887 ?_
 refine unroll77 11904 396 1113 165860 ?_
 refine unroll77 12702 395 1129 170427 ?_
 refine unroll77 13838 393 1153 177202 ?_
 refine unroll77 15114 391 1180 185044 ?_
 refine unroll77 16460 389 1210 193633 ?_
 refine unroll77 16500 386 1267 210213 ?_
 exact unZ
private theorem cash80xuDztx9:ulC 416026 504442 4020000000000000 178:=by
 refine unroll77 492 416 919 109751 ?_
 refine unroll77 598 416 920 110150 ?_
 refine unroll77 1018 415 926 111864 ?_
 refine unroll77 1159 415 928 112405 ?_
 refine unroll77 1592 414 934 114200 ?_
 refine unroll77 1738 414 936 114770 ?_
 refine unroll77 2173 413 942 116608 ?_
 refine unroll77 2320 413 944 117195 ?_
 refine unroll77 2757 412 951 119074 ?_
 refine unroll77 2904 412 953 119676 ?_
 refine unroll77 3343 411 959 121593 ?_
 refine unroll77 3492 411 962 122212 ?_
 refine unroll77 3932 410 968 124176 ?_
 refine unroll77 4472 409 977 126600 ?_
 refine unroll77 5049 408 986 129218 ?_
 refine unroll77 5640 407 995 131951 ?_
 refine unroll77 6238 406 1005 134767 ?_
 refine unroll77 6841 405 1015 137657 ?_
 refine unroll77 7448 404 1025 140626 ?_
 refine unroll77 8059 403 1036 143668 ?_
 refine unroll77 8674 402 1047 146791 ?_
 refine unroll77 9294 401 1058 149994 ?_
 refine unroll77 9919 400 1069 153281 ?_
 refine unroll77 10549 399 1081 156662 ?_
 refine unroll77 11184 398 1093 160138 ?_
 refine unroll77 12240 396 1114 166125 ?_
 refine unroll77 13461 394 1139 173231 ?_
 refine unroll77 14759 392 1166 181052 ?_
 refine unroll77 16104 390 1195 189472 ?_
 refine unroll77 16500 388 1234 200683 ?_
 exact unZ
private theorem cash80xuDztx10:ulC 416816 503078 4020000000000000 178:=by
 refine unroll77 430 417 912 107816 ?_
 refine unroll77 515 417 913 108129 ?_
 refine unroll77 928 416 919 109829 ?_
 refine unroll77 1066 416 920 110310 ?_
 refine unroll77 1497 415 926 112066 ?_
 refine unroll77 1642 415 928 112625 ?_
 refine unroll77 2076 414 935 114430 ?_
 refine unroll77 2222 414 937 115003 ?_
 refine unroll77 2658 413 943 116846 ?_
 refine unroll77 2805 413 945 117433 ?_
 refine unroll77 3242 412 952 119319 ?_
 refine unroll77 3778 411 960 121641 ?_
 refine unroll77 3960 411 962 122393 ?_
 refine unroll77 4412 410 969 124408 ?_
 refine unroll77 4956 409 978 126854 ?_
 refine unroll77 5535 408 987 129485 ?_
 refine unroll77 6126 407 996 132229 ?_
 refine unroll77 6724 406 1006 135054 ?_
 refine unroll77 7328 405 1016 137951 ?_
 refine unroll77 7936 404 1026 140927 ?_
 refine unroll77 8547 403 1037 143980 ?_
 refine unroll77 9164 402 1048 147112 ?_
 refine unroll77 9784 401 1059 150327 ?_
 refine unroll77 10409 400 1071 153626 ?_
 refine unroll77 11040 399 1082 157017 ?_
 refine unroll77 12089 397 1103 162864 ?_
 refine unroll77 12882 396 1118 167323 ?_
 refine unroll77 14010 394 1141 173950 ?_
 refine unroll77 15275 392 1168 181611 ?_
 refine unroll77 16500 390 1198 190223 ?_
 exact unZ
private theorem cash80xuDztx11:ulC 417786 501227 4020000000000000 178:=by
 refine unroll77 484 418 905 105775 ?_
 refine unroll77 970 417 911 107672 ?_
 refine unroll77 1133 417 913 108276 ?_
 refine unroll77 1571 416 919 110035 ?_
 refine unroll77 2103 415 927 112177 ?_
 refine unroll77 2668 414 935 114485 ?_
 refine unroll77 3244 413 943 116884 ?_
 refine unroll77 3826 412 952 119350 ?_
 refine unroll77 4412 411 960 121874 ?_
 refine unroll77 5001 410 969 124459 ?_
 refine unroll77 5592 409 978 127110 ?_
 refine unroll77 6186 408 988 129820 ?_
 refine unroll77 6784 407 998 132595 ?_
 refine unroll77 7385 406 1007 135437 ?_
 refine unroll77 7990 405 1017 138352 ?_
 refine unroll77 8598 404 1028 141343 ?_
 refine unroll77 9210 403 1039 144409 ?_
 refine unroll77 9827 402 1049 147549 ?_
 refine unroll77 10448 401 1061 150780 ?_
 refine unroll77 11484 399 1080 156349 ?_
 refine unroll77 12264 398 1095 160583 ?_
 refine unroll77 13374 396 1117 166880 ?_
 refine unroll77 14616 394 1142 174147 ?_
 refine unroll77 15924 392 1170 182073 ?_
 refine unroll77 16500 390 1205 192236 ?_
 exact unZ
private theorem cash80xuDztx12:ulC 418786 498953 4020000000000000 178:=by
 refine unroll77 638 419 897 103655 ?_
 refine unroll77 1175 418 904 105703 ?_
 refine unroll77 1738 417 912 107888 ?_
 refine unroll77 2311 416 920 110257 ?_
 refine unroll77 2888 415 928 112469 ?_
 refine unroll77 3468 414 936 114843 ?_
 refine unroll77 4050 413 944 117269 ?_
 refine unroll77 4634 412 953 119754 ?_
 refine unroll77 5221 411 962 122291 ?_
 refine unroll77 5810 410 971 124892 ?_
 refine unroll77 6402 409 980 127551 ?_
 refine unroll77 6997 408 989 130272 ?_
 refine unroll77 7596 407 999 133061 ?_
 refine unroll77 8198 406 1009 135920 ?_
 refine unroll77 8803 405 1019 138848 ?_
 refine unroll77 9812 403 1037 143912 ?_
 refine unroll77 10568 402 1050 147727 ?_
 refine unroll77 11646 400 1070 153418 ?_
 refine unroll77 12849 398 1093 159957 ?_
 refine unroll77 14111 396 1117 167062 ?_
 refine unroll77 15410 394 1144 174661 ?_
 refine unroll77 16500 392 1174 183234 ?_
 exact unZ
theorem uDzt{l c:ℕ}(lo:178<=c)(hi:c<=221)(s:36*l<=c):uvC l c 4020000000000000:=by
 refine⟨⟨_,?_,_,uDip,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine⟨(39514),6,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDztx0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDztx0
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDztx2
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDztx2
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDztx4
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDztx5
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDztx6
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDztx7
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDztx8
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDztx9
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDztx10
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDztx11
 ·exact relaxU78 (by exact_mod_cast lo) cash80xuDztx12
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end ProofsUnitTickets72x0
