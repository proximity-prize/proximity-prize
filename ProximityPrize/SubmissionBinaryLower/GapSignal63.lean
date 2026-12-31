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

/-- Upper bound on the number of missing agreements after removing the locations of order zero. -/
noncomputable def u0P (D:ubN) :=
 min D.n0 ((320440 + 2*D.n3 - (D.W_F + 1 - 5*wY))/4)

theorem uAe6 (D:ubN) : u0P D ≤ D.n0 := min_le_left _ _

theorem uCHw (D:ubN) :
  u0P D=0 ∨ 4*u0P D + (D.W_F + 1 - 5*wY) ≤ 320440 + 2*D.n3 := by
 unfold u0P
 omega

/-- Keep a witness to the original agreements, so the scalar argument
can account for their orders even after the zero-order sites are removed. -/
def uzw (D:ubN) (F:Finset I):Prop:=
 1476580≤(F \ (Finset.univ.filter fun i=>D.k i=0)).card+u0P D ∧
 ∃A:Finset I,1476580≤A.card ∧ G_val D.W_F D.k A<85001 ∧
  ∀i∈A,D.k i≠0→i∈F

theorem uAe8 (D:ubN) (A F:Finset I)
  (many:1476580≤A.card)
  (gap:G_val D.W_F D.k A<85001)
  (covers:∀i∈A,D.k i≠0→i∈F):
  uzw D F:=by
 refine ⟨?_,A,many,gap,covers⟩
 classical
 let Z₀:=Finset.univ.filter fun i=>D.k i=0
 let A₀:=A.filter fun i=>D.k i=0
 let A₁:=A.filter fun i=>D.k i=1
 let A₂:=A.filter fun i=>D.k i=2
 let A₃:=A.filter fun i=>3≤D.k i
 have a0:A₀.card≤D.n0:=by
  unfold n0 <;> apply Finset.card_le_card <;> intro i hi <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
 have a3:A₃.card≤D.n3:=by
  unfold n3 <;> apply Finset.card_le_card <;> intro i hi <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
 have ss:A₁∪A₂∪A₃⊆F\Z₀:=by
  intro i hi
  simp only [A₁,A₂,A₃,Finset.mem_union,Finset.mem_filter] at hi
  have g:i∈A∧D.k i≠0:=by rcases hi with (⟨m,k⟩|⟨m,k⟩)|⟨m,k⟩<;>exact ⟨m,by omega⟩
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
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
  exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨covers i hi h,fun g=>h (Finset.mem_filter.mp g).2⟩)
 have n:=many.trans ((Finset.card_le_card whole).trans (Finset.card_union_le _ _))
 change (D.W_F:ℤ)-((1048574:ℕ):ℤ)-((A₁.card+3*A₂.card+5*A₃.card:ℕ):ℤ)+(A₀.card:ℤ)<85001 at gap
 change 1476580≤(F\Z₀).card + min D.n0 ((320440 + 2*D.n3 - (D.W_F+1-5*1048575))/4)
 have hw:D.W_F+1≥5*1048575:=D.hWF_lo
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end ProofsGapSignal63

section ProofsUnitTickets72x0
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
/-- A certificate for the larger two coordinates works throughout the rectangle. -/
theorem relaxU78 {a w a' w' c c':ℤ} {B:ℕ} (lo:c≤c') (t:ulC a w B c)
 (h:a'≤a ∧ w'≤w:=by decide):ulC a' w' B c':=by
 intro z l r
 obtain ⟨n,hn,s,d,m,e,x,y,p,b1,b2,b3,b4,b5,b6,ok⟩:=t z (lo.trans l) r
 exact ⟨n,hn,s,d,m,e,x,y,p,b1,b2,b3,by omega,b5,by omega,ok⟩
private theorem cash79xunitSpan78x0x0 : ulC 471561 507613 12000000000000000 0:=by
 refine unroll77 939 472 648 33835 ?_
 refine unroll77 2420 470 654 35499 ?_
 refine unroll77 4123 468 660 37489 ?_
 refine unroll77 6404 465 670 40326 ?_
 refine unroll77 9383 461 683 44328 ?_
 refine unroll77 13550 455 705 50554 ?_
 refine unroll77 16500 448 741 60675 ?_
 exact unZ
theorem unitSpan78x0 {l c:ℕ} (lo:0≤c) (hi:c≤475) (s:3*l≤c):uvC l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,uAmr,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-13261),158,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x0x0
theorem uDzV {l c:ℕ} (lo:0≤c) (hi:c≤118) (s:3*l≤c):uvC l c 12000000000000000:=
 unitSpan78x0 (by omega) (by omega) s
private theorem cash79xuAnCx0 : ulC 454198 507325 8000000000000000 0:=by
 refine unroll77 116 455 712 51258 ?_
 refine unroll77 618 454 715 52133 ?_
 refine unroll77 816 454 716 52463 ?_
 refine unroll77 1348 453 719 53407 ?_
 refine unroll77 2010 452 723 54588 ?_
 refine unroll77 2719 451 727 55878 ?_
 refine unroll77 3444 450 732 57225 ?_
 refine unroll77 4618 448 740 59488 ?_
 refine unroll77 5958 446 749 62154 ?_
 refine unroll77 7353 444 759 65039 ?_
 refine unroll77 9198 441 773 69069 ?_
 refine unroll77 11204 438 789 73684 ?_
 refine unroll77 13262 435 806 78703 ?_
 refine unroll77 15766 431 829 85257 ?_
 refine unroll77 16500 426 870 96668 ?_
 exact unZ
private theorem cash79xuAnCx3 : ulC 454885 506194 8000000000000000 0:=by
 refine unroll77 376 455 711 51077 ?_
 refine unroll77 526 455 712 51320 ?_
 refine unroll77 1041 454 715 52217 ?_
 refine unroll77 1244 454 716 52557 ?_
 refine unroll77 1778 453 719 53505 ?_
 refine unroll77 2440 452 723 54690 ?_
 refine unroll77 3149 451 728 55982 ?_
 refine unroll77 3874 450 732 57330 ?_
 refine unroll77 5047 448 740 59597 ?_
 refine unroll77 6386 446 749 62266 ?_
 refine unroll77 7780 444 759 65156 ?_
 refine unroll77 9625 441 773 69190 ?_
 refine unroll77 11630 438 789 73814 ?_
 refine unroll77 14120 434 811 79965 ?_
 refine unroll77 16500 430 837 87331 ?_
 exact unZ
private theorem cash79xuAnCx5 : ulC 455362 504800 8000000000000000 0:=by
 refine unroll77 239 456 707 50068 ?_
 refine unroll77 792 455 710 51008 ?_
 refine unroll77 1468 454 714 52165 ?_
 refine unroll77 2188 453 719 53424 ?_
 refine unroll77 2923 452 723 54733 ?_
 refine unroll77 3661 451 728 56077 ?_
 refine unroll77 4842 449 736 58317 ?_
 refine unroll77 6188 447 745 60949 ?_
 refine unroll77 7590 445 754 63796 ?_
 refine unroll77 9441 442 768 67769 ?_
 refine unroll77 11452 439 784 72321 ?_
 refine unroll77 13946 435 805 78374 ?_
 refine unroll77 16500 431 830 85444 ?_
 exact unZ
private theorem cash79xuAnCx6 : ulC 455892 503832 8000000000000000 0:=by
 refine unroll77 462 456 707 49915 ?_
 refine unroll77 646 456 708 50210 ?_
 refine unroll77 1177 455 711 51115 ?_
 refine unroll77 1844 454 715 52261 ?_
 refine unroll77 2560 453 719 53515 ?_
 refine unroll77 3293 452 723 54823 ?_
 refine unroll77 4477 450 731 57021 ?_
 refine unroll77 5829 448 740 59611 ?_
 refine unroll77 7236 446 750 62416 ?_
 refine unroll77 9094 443 763 66327 ?_
 refine unroll77 11111 440 779 70804 ?_
 refine unroll77 13611 436 799 76755 ?_
 refine unroll77 16282 432 823 83594 ?_
 refine unroll77 16500 427 866 95625 ?_
 exact unZ
private theorem cash79xuAnCx7 : ulC 456514 502757 8000000000000000 0:=by
 refine unroll77 248 457 703 48973 ?_
 refine unroll77 348 457 704 49129 ?_
 refine unroll77 848 456 707 49967 ?_
 refine unroll77 1505 455 710 51073 ?_
 refine unroll77 2220 454 715 52302 ?_
 refine unroll77 2956 453 719 53588 ?_
 refine unroll77 3696 452 724 54913 ?_
 refine unroll77 4884 450 731 57118 ?_
 refine unroll77 6236 448 740 59714 ?_
 refine unroll77 7642 446 750 62523 ?_
 refine unroll77 9500 443 763 66438 ?_
 refine unroll77 11516 440 779 70924 ?_
 refine unroll77 14015 436 800 76882 ?_
 refine unroll77 16500 432 824 83914 ?_
 exact unZ
private theorem cash79xuAnCx8 : ulC 457232 501495 8000000000000000 0:=by
 refine unroll77 76 458 700 48013 ?_
 refine unroll77 107 458 700 48060 ?_
 refine unroll77 120 458 700 48080 ?_
 refine unroll77 125 458 700 48087 ?_
 refine unroll77 127 458 700 48090 ?_
 refine unroll77 128 458 700 48092 ?_
 refine unroll77 590 457 703 48857 ?_
 refine unroll77 775 457 704 49146 ?_
 refine unroll77 1308 456 707 50040 ?_
 refine unroll77 1978 455 711 51169 ?_
 refine unroll77 2699 454 715 52406 ?_
 refine unroll77 3436 453 719 53699 ?_
 refine unroll77 4177 452 724 55025 ?_
 refine unroll77 5363 450 732 57236 ?_
 refine unroll77 6714 448 740 59836 ?_
 refine unroll77 8120 446 750 62648 ?_
 refine unroll77 9976 443 764 66571 ?_
 refine unroll77 11992 440 779 71062 ?_
 refine unroll77 14490 436 800 77033 ?_
 refine unroll77 16500 432 827 84548 ?_
 exact unZ
private theorem cash79xuAnCx9 : ulC 457960 500038 8000000000000000 0:=by
 refine unroll77 410 458 699 47789 ?_
 refine unroll77 576 458 700 48043 ?_
 refine unroll77 1104 457 703 48910 ?_
 refine unroll77 1774 456 707 50019 ?_
 refine unroll77 2498 455 711 51236 ?_
 refine unroll77 3240 454 715 52510 ?_
 refine unroll77 3986 453 720 53819 ?_
 refine unroll77 5178 451 727 55998 ?_
 refine unroll77 6536 449 736 58559 ?_
 refine unroll77 7949 447 745 61331 ?_
 refine unroll77 9812 444 759 65195 ?_
 refine unroll77 11834 441 774 69619 ?_
 refine unroll77 14338 437 795 75494 ?_
 refine unroll77 16500 433 820 82741 ?_
 exact unZ
private theorem cash79xuAnCx10 : ulC 458300 498560 8000000000000000 0:=by
 refine unroll77 285 459 696 46812 ?_
 refine unroll77 864 458 699 47739 ?_
 refine unroll77 1559 457 702 48860 ?_
 refine unroll77 2296 456 707 50074 ?_
 refine unroll77 3046 455 711 51336 ?_
 refine unroll77 4250 453 718 53445 ?_
 refine unroll77 5624 451 727 55928 ?_
 refine unroll77 7052 449 736 58617 ?_
 refine unroll77 8932 446 749 62360 ?_
 refine unroll77 10970 443 764 66643 ?_
 refine unroll77 13488 439 784 72326 ?_
 refine unroll77 16173 435 806 78844 ?_
 refine unroll77 16500 430 847 90192 ?_
 exact unZ
theorem uAnC {l c:ℕ} (lo:0≤c) (hi:c≤118) (s:8*l≤c):uvC l c 8000000000000000:=by
 refine ⟨⟨_,?_,_,uBPJ,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(0),14,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuAnCx0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuAnCx0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuAnCx0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuAnCx3
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuAnCx3
 ·exact una (by exact_mod_cast lo) cash79xuAnCx5
 ·exact una (by exact_mod_cast lo) cash79xuAnCx6
 ·exact una (by exact_mod_cast lo) cash79xuAnCx7
 ·exact una (by exact_mod_cast lo) cash79xuAnCx8
 ·exact una (by exact_mod_cast lo) cash79xuAnCx9
 ·exact una (by exact_mod_cast lo) cash79xuAnCx10
theorem uDzW {l c:ℕ} (lo:0≤c) (hi:c≤118) (s:36*l≤c):uvC l c 8000000000000000:=
 uAnC lo hi (by omega)
theorem uDzg {l c:ℕ} (lo:119≤c) (hi:c≤177) (s:3*l≤c):uvC l c 12000000000000000:=
 unitSpan78x0 (by omega) (by omega) s
private theorem cash79xuDzox0 : ulC 439621 507341 6300000000000000 119:=by
 refine unroll77 1040 440 775 69158 ?_
 refine unroll77 2226 438 785 71973 ?_
 refine unroll77 3506 436 796 75113 ?_
 refine unroll77 4817 434 808 78451 ?_
 refine unroll77 6556 431 824 83118 ?_
 refine unroll77 8449 428 842 88458 ?_
 refine unroll77 10398 425 862 94277 ?_
 refine unroll77 12794 421 889 101926 ?_
 refine unroll77 15366 417 920 110731 ?_
 refine unroll77 16500 412 970 124926 ?_
 exact unZ
private theorem cash79xuDzox8 : ulC 441407 501511 6300000000000000 119:=by
 refine unroll77 1574 442 764 66027 ?_
 refine unroll77 3386 439 778 70191 ?_
 refine unroll77 5320 436 795 74879 ?_
 refine unroll77 7709 432 816 81087 ?_
 refine unroll77 10258 428 841 88202 ?_
 refine unroll77 13286 423 873 97409 ?_
 refine unroll77 16500 418 910 108115 ?_
 exact unZ
theorem uDzo {l c:ℕ} (lo:119≤c) (hi:c≤177) (s:8*l≤c):uvC l c 6300000000000000:=by
 refine ⟨⟨_,?_,_,uDim,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(16893),22,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzox0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzox0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzox0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzox0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzox0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzox0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzox0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzox0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzox8
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzox8
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzox8
private theorem cash79xuDzhx0 : ulC 428515 507305 5064000000000000 119:=by
 refine unroll77 274 429 836 86273 ?_
 refine unroll77 329 429 837 86428 ?_
 refine unroll77 756 428 841 87717 ?_
 refine unroll77 908 428 843 88148 ?_
 refine unroll77 1369 427 848 89558 ?_
 refine unroll77 1533 427 849 90033 ?_
 refine unroll77 1998 426 854 91486 ?_
 refine unroll77 2572 425 860 93278 ?_
 refine unroll77 3184 424 867 95221 ?_
 refine unroll77 3809 423 874 97244 ?_
 refine unroll77 4440 422 881 99324 ?_
 refine unroll77 5074 421 889 101451 ?_
 refine unroll77 5710 420 896 103625 ?_
 refine unroll77 6347 419 904 105846 ?_
 refine unroll77 6986 418 912 108115 ?_
 refine unroll77 8038 416 925 111993 ?_
 refine unroll77 8830 415 936 114931 ?_
 refine unroll77 9946 413 951 119258 ?_
 refine unroll77 11184 411 968 124209 ?_
 refine unroll77 12476 409 986 129553 ?_
 refine unroll77 13796 407 1006 135225 ?_
 refine unroll77 15568 404 1034 143223 ?_
 refine unroll77 16500 401 1073 154283 ?_
 exact unZ
private theorem cash79xuDzhx5 : ulC 430144 504780 5064000000000000 119:=by
 refine unroll77 476 430 830 84458 ?_
 refine unroll77 604 430 831 84807 ?_
 refine unroll77 650 430 831 84932 ?_
 refine unroll77 1074 429 836 86192 ?_
 refine unroll77 1224 429 837 86615 ?_
 refine unroll77 1684 428 842 88002 ?_
 refine unroll77 1848 428 844 88469 ?_
 refine unroll77 2314 427 849 89897 ?_
 refine unroll77 2887 426 855 91663 ?_
 refine unroll77 3498 425 861 93576 ?_
 refine unroll77 4123 424 868 95566 ?_
 refine unroll77 4754 423 875 97613 ?_
 refine unroll77 5387 422 883 99706 ?_
 refine unroll77 6022 421 890 101845 ?_
 refine unroll77 6658 420 898 104030 ?_
 refine unroll77 7296 419 905 106261 ?_
 refine unroll77 7935 418 913 108541 ?_
 refine unroll77 8988 416 927 112436 ?_
 refine unroll77 10195 414 943 117016 ?_
 refine unroll77 11464 412 960 122002 ?_
 refine unroll77 12763 410 979 127293 ?_
 refine unroll77 14082 408 998 132875 ?_
 refine unroll77 15847 405 1025 140727 ?_
 refine unroll77 16500 402 1065 152026 ?_
 exact unZ
private theorem cash79xuDzhx8 : ulC 431930 501475 5064000000000000 119:=by
 refine unroll77 460 432 819 81322 ?_
 refine unroll77 582 432 820 81645 ?_
 refine unroll77 1034 431 824 82935 ?_
 refine unroll77 1194 431 826 83370 ?_
 refine unroll77 1659 430 830 84722 ?_
 refine unroll77 2231 429 836 86396 ?_
 refine unroll77 2842 428 843 88210 ?_
 refine unroll77 3466 427 849 90097 ?_
 refine unroll77 4096 426 856 92035 ?_
 refine unroll77 4727 425 863 94016 ?_
 refine unroll77 5360 424 870 96040 ?_
 refine unroll77 5993 423 877 98104 ?_
 refine unroll77 6627 422 884 100212 ?_
 refine unroll77 7672 420 897 103811 ?_
 refine unroll77 8456 419 906 106534 ?_
 refine unroll77 9559 417 920 110540 ?_
 refine unroll77 10782 415 936 115114 ?_
 refine unroll77 12054 413 953 120041 ?_
 refine unroll77 13351 411 971 125255 ?_
 refine unroll77 15089 408 997 132600 ?_
 refine unroll77 16500 405 1030 141917 ?_
 exact unZ
theorem uDzh {l c:ℕ} (lo:119≤c) (hi:c≤177) (s:36*l≤c):uvC l c 5064000000000000:=by
 refine ⟨⟨_,?_,_,uDio,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(26370),4,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzhx0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzhx0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzhx0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzhx0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzhx0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzhx5
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzhx5
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzhx5
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzhx8
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzhx8
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDzhx8
theorem uDzs {l c:ℕ} (lo:178≤c) (hi:c≤221) (s:3*l≤c):uvC l c 12000000000000000:=
 unitSpan78x0 (by omega) (by omega) s
private theorem cash79xunitSpan78x1x0 : ulC 430632 507355 5250000000000000 178:=by
 refine unroll77 352 431 825 83068 ?_
 refine unroll77 824 430 830 84427 ?_
 refine unroll77 993 430 831 84887 ?_
 refine unroll77 1463 429 836 86266 ?_
 refine unroll77 2040 428 842 87970 ?_
 refine unroll77 2655 427 848 89813 ?_
 refine unroll77 3284 426 855 91733 ?_
 refine unroll77 3918 425 862 93705 ?_
 refine unroll77 4555 424 869 95719 ?_
 refine unroll77 5193 423 876 97778 ?_
 refine unroll77 5832 422 883 99881 ?_
 refine unroll77 6472 421 891 102027 ?_
 refine unroll77 7524 419 903 105689 ?_
 refine unroll77 8316 418 913 108461 ?_
 refine unroll77 9429 416 927 112541 ?_
 refine unroll77 10663 414 943 117200 ?_
 refine unroll77 11949 412 961 122223 ?_
 refine unroll77 13260 410 979 127546 ?_
 refine unroll77 15017 407 1006 135038 ?_
 refine unroll77 16500 404 1039 144473 ?_
 exact unZ
private theorem cash79xunitSpan78x1x7 : ulC 433040 502787 5250000000000000 178:=by
 refine unroll77 634 433 813 79695 ?_
 refine unroll77 1208 432 818 81272 ?_
 refine unroll77 1822 431 824 82989 ?_
 refine unroll77 2452 430 830 84776 ?_
 refine unroll77 3086 429 837 86614 ?_
 refine unroll77 3722 428 843 88492 ?_
 refine unroll77 4358 427 850 90409 ?_
 refine unroll77 4994 426 857 92364 ?_
 refine unroll77 5632 425 864 94356 ?_
 refine unroll77 6679 423 875 97754 ?_
 refine unroll77 7464 422 884 100325 ?_
 refine unroll77 8568 420 898 104102 ?_
 refine unroll77 9790 418 913 108408 ?_
 refine unroll77 11059 416 929 113040 ?_
 refine unroll77 12351 414 946 117934 ?_
 refine unroll77 14079 411 970 124818 ?_
 refine unroll77 15984 408 998 132781 ?_
 refine unroll77 16500 405 1037 143903 ?_
 exact unZ
theorem unitSpan78x1 {l c:ℕ} (lo:178≤c) (hi:c≤235) (s:8*l≤c):uvC l c 5250000000000000:=by
 refine ⟨⟨_,?_,_,uDin,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(25260),29,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x1x0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x1x0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x1x0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x1x0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x1x0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x1x0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x1x0
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x1x7
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x1x7
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x1x7
 ·exact relaxU78 (by exact_mod_cast lo) cash79xunitSpan78x1x7
theorem uDz0 {l c:ℕ} (lo:178≤c) (hi:c≤221) (s:8*l≤c):uvC l c 5250000000000000:=
 unitSpan78x1 (by omega) (by omega) s
private theorem cash79xuDztx0 : ulC 414256 507309 4020000000000000 178:=by
 refine unroll77 608 414 932 113735 ?_
 refine unroll77 758 414 934 114294 ?_
 refine unroll77 1212 413 941 116107 ?_
 refine unroll77 1371 413 943 116707 ?_
 refine unroll77 1828 412 949 118574 ?_
 refine unroll77 2392 411 957 120876 ?_
 refine unroll77 2994 410 966 123377 ?_
 refine unroll77 3612 409 975 125984 ?_
 refine unroll77 4237 408 984 128671 ?_
 refine unroll77 4867 407 994 131431 ?_
 refine unroll77 5501 406 1003 134259 ?_
 refine unroll77 6139 405 1013 137160 ?_
 refine unroll77 6781 404 1024 140134 ?_
 refine unroll77 7428 403 1034 143186 ?_
 refine unroll77 8498 401 1052 148417 ?_
 refine unroll77 9732 399 1074 154614 ?_
 refine unroll77 11039 397 1098 161409 ?_
 refine unroll77 12389 395 1123 168691 ?_
 refine unroll77 14214 392 1159 179051 ?_
 refine unroll77 16260 389 1201 191246 ?_
 refine unroll77 16500 385 1280 213841 ?_
 exact unZ
private theorem cash79xuDztx1 : ulC 414436 507047 4020000000000000 178:=by
 refine unroll77 272 415 927 112070 ?_
 refine unroll77 705 414 933 113776 ?_
 refine unroll77 856 414 934 114340 ?_
 refine unroll77 1310 413 941 116155 ?_
 refine unroll77 1469 413 943 116754 ?_
 refine unroll77 1926 412 949 118622 ?_
 refine unroll77 2490 411 957 120927 ?_
 refine unroll77 3092 410 966 123428 ?_
 refine unroll77 3710 409 975 126037 ?_
 refine unroll77 4336 408 984 128726 ?_
 refine unroll77 4966 407 994 131488 ?_
 refine unroll77 5600 406 1004 134319 ?_
 refine unroll77 6238 405 1014 137221 ?_
 refine unroll77 6880 404 1024 140197 ?_
 refine unroll77 7527 403 1035 143247 ?_
 refine unroll77 8597 401 1053 148482 ?_
 refine unroll77 9831 399 1074 154684 ?_
 refine unroll77 11139 397 1098 161483 ?_
 refine unroll77 12490 395 1123 168772 ?_
 refine unroll77 14316 392 1159 179139 ?_
 refine unroll77 16362 389 1202 191346 ?_
 refine unroll77 16500 385 1281 214204 ?_
 exact unZ
private theorem cash79xuDztx2 : ulC 414684 506682 4020000000000000 178:=by
 refine unroll77 362 415 926 111959 ?_
 refine unroll77 426 415 927 112195 ?_
 refine unroll77 848 414 933 113864 ?_
 refine unroll77 996 414 935 114411 ?_
 refine unroll77 1448 413 941 116226 ?_
 refine unroll77 1607 413 943 116822 ?_
 refine unroll77 2064 412 949 118691 ?_
 refine unroll77 2628 411 957 120997 ?_
 refine unroll77 3230 410 966 123501 ?_
 refine unroll77 3848 409 975 126111 ?_
 refine unroll77 4474 408 984 128803 ?_
 refine unroll77 5104 407 994 131566 ?_
 refine unroll77 5738 406 1004 134400 ?_
 refine unroll77 6376 405 1014 137304 ?_
 refine unroll77 7019 404 1024 140280 ?_
 refine unroll77 7666 403 1035 143337 ?_
 refine unroll77 8736 401 1053 148577 ?_
 refine unroll77 9970 399 1075 154784 ?_
 refine unroll77 11278 397 1098 161589 ?_
 refine unroll77 12629 395 1124 168882 ?_
 refine unroll77 14456 392 1160 179259 ?_
 refine unroll77 16500 389 1202 191485 ?_
 exact unZ
private theorem cash79xuDztx3 : ulC 415028 506178 4020000000000000 178:=by
 refine unroll77 485 415 926 111805 ?_
 refine unroll77 592 415 927 112199 ?_
 refine unroll77 1030 414 933 113923 ?_
 refine unroll77 1183 414 935 114491 ?_
 refine unroll77 1637 413 941 116313 ?_
 refine unroll77 1796 413 943 116916 ?_
 refine unroll77 2254 412 950 118784 ?_
 refine unroll77 2818 411 958 121095 ?_
 refine unroll77 3420 410 966 123601 ?_
 refine unroll77 4038 409 975 126214 ?_
 refine unroll77 4664 408 985 128908 ?_
 refine unroll77 5294 407 994 131676 ?_
 refine unroll77 5929 406 1004 134508 ?_
 refine unroll77 6567 405 1014 137418 ?_
 refine unroll77 7210 404 1025 140399 ?_
 refine unroll77 7857 403 1035 143459 ?_
 refine unroll77 8927 401 1053 148703 ?_
 refine unroll77 10162 399 1075 154918 ?_
 refine unroll77 11471 397 1099 161732 ?_
 refine unroll77 12823 395 1124 169037 ?_
 refine unroll77 14650 392 1160 179431 ?_
 refine unroll77 16500 389 1204 192090 ?_
 exact unZ
private theorem cash79xuDztx4 : ulC 415371 505480 4020000000000000 178:=by
 refine unroll77 256 416 920 110039 ?_
 refine unroll77 684 415 925 111695 ?_
 refine unroll77 833 415 927 112239 ?_
 refine unroll77 1285 414 933 114019 ?_
 refine unroll77 1443 414 935 114607 ?_
 refine unroll77 1899 413 942 116437 ?_
 refine unroll77 2461 412 949 118699 ?_
 refine unroll77 3061 411 958 121152 ?_
 refine unroll77 3676 410 967 123711 ?_
 refine unroll77 4299 409 976 126344 ?_
 refine unroll77 4926 408 985 129051 ?_
 refine unroll77 5558 407 995 131822 ?_
 refine unroll77 6193 406 1005 134663 ?_
 refine unroll77 6832 405 1015 137577 ?_
 refine unroll77 7474 404 1025 140567 ?_
 refine unroll77 8538 402 1043 145687 ?_
 refine unroll77 9344 401 1057 149597 ?_
 refine unroll77 10484 399 1077 155377 ?_
 refine unroll77 11758 397 1100 162040 ?_
 refine unroll77 13098 395 1125 169293 ?_
 refine unroll77 14922 392 1161 179680 ?_
 refine unroll77 16500 389 1207 192939 ?_
 exact unZ
private theorem cash79xuDztx5 : ulC 415848 504784 4020000000000000 178:=by
 refine unroll77 427 416 919 109829 ?_
 refine unroll77 514 416 920 110143 ?_
 refine unroll77 944 415 926 111812 ?_
 refine unroll77 1094 415 928 112360 ?_
 refine unroll77 1546 414 934 114145 ?_
 refine unroll77 1704 414 936 114733 ?_
 refine unroll77 2161 413 942 116564 ?_
 refine unroll77 2723 412 950 118829 ?_
 refine unroll77 3323 411 958 121286 ?_
 refine unroll77 3939 410 967 123846 ?_
 refine unroll77 4562 409 976 126487 ?_
 refine unroll77 5190 408 986 129196 ?_
 refine unroll77 5821 407 995 131973 ?_
 refine unroll77 6456 406 1005 134820 ?_
 refine unroll77 7095 405 1015 137735 ?_
 refine unroll77 7738 404 1026 140728 ?_
 refine unroll77 8803 402 1044 145857 ?_
 refine unroll77 9609 401 1057 149775 ?_
 refine unroll77 10749 399 1077 155565 ?_
 refine unroll77 12024 397 1100 162240 ?_
 refine unroll77 13365 395 1126 169505 ?_
 refine unroll77 15190 392 1162 179914 ?_
 refine unroll77 16500 389 1210 193782 ?_
 exact unZ
private theorem cash79xuDztx6 : ulC 416378 503816 4020000000000000 178:=by
 refine unroll77 266 417 912 108011 ?_
 refine unroll77 696 416 918 109652 ?_
 refine unroll77 845 416 920 110189 ?_
 refine unroll77 1296 415 926 111940 ?_
 refine unroll77 1454 415 928 112515 ?_
 refine unroll77 1909 414 934 114311 ?_
 refine unroll77 2469 413 942 116531 ?_
 refine unroll77 3068 412 950 118937 ?_
 refine unroll77 3681 411 959 121446 ?_
 refine unroll77 4301 410 968 124030 ?_
 refine unroll77 4926 409 977 126682 ?_
 refine unroll77 5554 408 986 129400 ?_
 refine unroll77 6186 407 996 132181 ?_
 refine unroll77 6822 406 1006 135034 ?_
 refine unroll77 7462 405 1016 137958 ?_
 refine unroll77 8520 403 1034 142976 ?_
 refine unroll77 9320 402 1047 146798 ?_
 refine unroll77 10454 400 1066 152449 ?_
 refine unroll77 11720 398 1089 158961 ?_
 refine unroll77 13050 396 1114 166046 ?_
 refine unroll77 14859 393 1149 176185 ?_
 refine unroll77 16500 390 1193 188943 ?_
 exact unZ
private theorem cash79xuDztx7 : ulC 417000 502741 4020000000000000 178:=by
 refine unroll77 530 417 911 107696 ?_
 refine unroll77 652 417 913 108130 ?_
 refine unroll77 1093 416 919 109812 ?_
 refine unroll77 1246 416 921 110368 ?_
 refine unroll77 1699 415 927 112123 ?_
 refine unroll77 2258 414 934 114299 ?_
 refine unroll77 2854 413 942 116657 ?_
 refine unroll77 3466 412 951 119114 ?_
 refine unroll77 4084 411 960 121646 ?_
 refine unroll77 4706 410 969 124242 ?_
 refine unroll77 5331 409 978 126900 ?_
 refine unroll77 5960 408 987 129624 ?_
 refine unroll77 6592 407 997 132414 ?_
 refine unroll77 7228 406 1007 135273 ?_
 refine unroll77 8282 404 1024 140180 ?_
 refine unroll77 9078 403 1037 143913 ?_
 refine unroll77 10203 401 1056 149439 ?_
 refine unroll77 11460 399 1078 155793 ?_
 refine unroll77 12780 397 1102 162702 ?_
 refine unroll77 14575 394 1137 172586 ?_
 refine unroll77 16500 391 1178 184391 ?_
 exact unZ
private theorem cash79xuDztx8 : ulC 417718 501479 4020000000000000 178:=by
 refine unroll77 441 418 905 105825 ?_
 refine unroll77 930 417 911 107650 ?_
 refine unroll77 1100 417 913 108252 ?_
 refine unroll77 1558 416 919 109997 ?_
 refine unroll77 2117 415 927 112137 ?_
 refine unroll77 2712 414 935 114453 ?_
 refine unroll77 3322 413 943 116862 ?_
 refine unroll77 3938 412 952 119343 ?_
 refine unroll77 4558 411 960 121887 ?_
 refine unroll77 5181 410 969 124491 ?_
 refine unroll77 5807 409 979 127157 ?_
 refine unroll77 6436 408 988 129891 ?_
 refine unroll77 7070 407 998 132687 ?_
 refine unroll77 8118 405 1014 137492 ?_
 refine unroll77 8908 404 1027 141141 ?_
 refine unroll77 10028 402 1046 146540 ?_
 refine unroll77 11277 400 1067 152750 ?_
 refine unroll77 12586 398 1091 159496 ?_
 refine unroll77 13934 396 1116 166697 ?_
 refine unroll77 15754 393 1152 176928 ?_
 refine unroll77 16500 390 1203 191703 ?_
 exact unZ
private theorem cash79xuDztx9 : ulC 418786 500022 4020000000000000 178:=by
 refine unroll77 401 419 898 103930 ?_
 refine unroll77 478 419 899 104198 ?_
 refine unroll77 902 418 905 105769 ?_
 refine unroll77 1050 418 906 106280 ?_
 refine unroll77 1500 417 912 107969 ?_
 refine unroll77 1656 417 914 108524 ?_
 refine unroll77 2109 416 920 110257 ?_
 refine unroll77 2666 415 927 112399 ?_
 refine unroll77 3261 414 935 114716 ?_
 refine unroll77 3870 413 944 117134 ?_
 refine unroll77 4486 412 952 119620 ?_
 refine unroll77 5106 411 961 122172 ?_
 refine unroll77 5730 410 970 124782 ?_
 refine unroll77 6356 409 980 127459 ?_
 refine unroll77 6986 408 989 130197 ?_
 refine unroll77 7620 407 999 133005 ?_
 refine unroll77 8257 406 1009 135881 ?_
 refine unroll77 9312 404 1026 140819 ?_
 refine unroll77 10109 403 1039 144575 ?_
 refine unroll77 11236 401 1058 150138 ?_
 refine unroll77 12496 399 1081 156534 ?_
 refine unroll77 13818 397 1105 163495 ?_
 refine unroll77 15618 394 1140 173449 ?_
 refine unroll77 16500 391 1189 187519 ?_
 exact unZ
theorem uDzt {l c:ℕ} (lo:178≤c) (hi:c≤221) (s:36*l≤c):uvC l c 4020000000000000:=by
 refine ⟨⟨_,?_,_,uDip,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(39514),6,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) cash79xuDztx0
 ·exact una (by exact_mod_cast lo) cash79xuDztx1
 ·exact una (by exact_mod_cast lo) cash79xuDztx2
 ·exact una (by exact_mod_cast lo) cash79xuDztx3
 ·exact una (by exact_mod_cast lo) cash79xuDztx4
 ·exact una (by exact_mod_cast lo) cash79xuDztx5
 ·exact una (by exact_mod_cast lo) cash79xuDztx6
 ·exact una (by exact_mod_cast lo) cash79xuDztx7
 ·exact una (by exact_mod_cast lo) cash79xuDztx8
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDztx9
 ·exact relaxU78 (by exact_mod_cast lo) cash79xuDztx9
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end ProofsUnitTickets72x0
