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
 min D.n0 ((318680 + 2*D.n3 - (D.W_F + 1 - 5*wY))/4)

theorem uAe6 (D:ubN) : u0P D ≤ D.n0 := min_le_left _ _

theorem uCHw (D:ubN) :
  u0P D=0 ∨ 4*u0P D + (D.W_F + 1 - 5*wY) ≤ 318680 + 2*D.n3 := by
 unfold u0P
 omega

/-- Keep a witness to the original agreements, so the scalar argument
can account for their orders even after the zero-order sites are removed. -/
def uzw (D:ubN) (F:Finset I):Prop:=
 1476660≤(F \ (Finset.univ.filter fun i=>D.k i=0)).card+u0P D ∧
 ∃A:Finset I,1476660≤A.card ∧ G_val D.W_F D.k A<83001 ∧
  ∀i∈A,D.k i≠0→i∈F

theorem uAe8 (D:ubN) (A F:Finset I)
  (many:1476660≤A.card)
  (gap:G_val D.W_F D.k A<83001)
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
 change (D.W_F:ℤ)-((1048574:ℕ):ℤ)-((A₁.card+3*A₂.card+5*A₃.card:ℕ):ℤ)+(A₀.card:ℤ)<83001 at gap
 change 1476660≤(F\Z₀).card + min D.n0 ((318680 + 2*D.n3 - (D.W_F+1-5*1048575))/4)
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
private theorem spanCert78x0x0 : ulC 471561 506863 12000000000000000 0:=by
 refine unroll77 920 472 647 33603 ?_
 refine unroll77 2396 470 652 35250 ?_
 refine unroll77 4099 468 659 37229 ?_
 refine unroll77 6382 465 669 40055 ?_
 refine unroll77 9366 461 682 44042 ?_
 refine unroll77 13541 455 703 50242 ?_
 refine unroll77 16500 448 739 60325 ?_
 exact unZ
theorem unitSpan78x0 {l c:ℕ} (lo:0≤c) (hi:c≤475) (s:3*l≤c):uvC l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,uAmr,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-13261),158,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact relaxU78 (by exact_mod_cast lo) spanCert78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) spanCert78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) spanCert78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) spanCert78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) spanCert78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) spanCert78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) spanCert78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) spanCert78x0x0
 ·exact relaxU78 (by exact_mod_cast lo) spanCert78x0x0
theorem uDzV {l c:ℕ} (lo:0≤c) (hi:c≤118) (s:3*l≤c):uvC l c 12000000000000000:=
 unitSpan78x0 (by omega) (by omega) s
private theorem sU78x1x0 : ulC 454221 506575 8000000000000000 0:=by
 refine unroll77 126 455 710 50948 ?_
 refine unroll77 633 454 713 51825 ?_
 refine unroll77 834 454 714 52157 ?_
 refine unroll77 1367 453 718 53098 ?_
 refine unroll77 2029 452 722 54276 ?_
 refine unroll77 2740 451 726 55562 ?_
 refine unroll77 3466 450 731 56904 ?_
 refine unroll77 4640 448 738 59160 ?_
 refine unroll77 5981 446 748 61814 ?_
 refine unroll77 7377 444 758 64689 ?_
 refine unroll77 9224 441 771 68704 ?_
 refine unroll77 11231 438 787 73302 ?_
 refine unroll77 13289 435 805 78302 ?_
 refine unroll77 15793 431 828 84830 ?_
 refine unroll77 16500 426 868 96225 ?_
 exact unZ
private theorem sU78x1x1 : ulC 454649 505399 8000000000000000 0:=by
 refine unroll77 397 455 710 50759 ?_
 refine unroll77 1011 454 713 51811 ?_
 refine unroll77 1708 453 717 53023 ?_
 refine unroll77 2436 452 722 54310 ?_
 refine unroll77 3170 451 726 55642 ?_
 refine unroll77 4352 449 734 57866 ?_
 refine unroll77 5701 447 743 60482 ?_
 refine unroll77 7104 445 753 63316 ?_
 refine unroll77 8958 442 766 67267 ?_
 refine unroll77 10970 439 782 71795 ?_
 refine unroll77 13466 435 803 77811 ?_
 refine unroll77 16134 431 827 84729 ?_
 refine unroll77 16500 426 870 96737 ?_
 exact unZ
private theorem sU78x1x2 : ulC 455148 504530 8000000000000000 0:=by
 refine unroll77 138 456 706 49838 ?_
 refine unroll77 652 455 709 50710 ?_
 refine unroll77 1312 454 713 51838 ?_
 refine unroll77 2028 453 717 53080 ?_
 refine unroll77 2762 452 722 54381 ?_
 refine unroll77 3500 451 726 55718 ?_
 refine unroll77 4683 449 734 57946 ?_
 refine unroll77 6030 447 743 60568 ?_
 refine unroll77 7432 445 753 63404 ?_
 refine unroll77 9285 442 767 67359 ?_
 refine unroll77 11297 439 782 71890 ?_
 refine unroll77 13792 435 803 77916 ?_
 refine unroll77 16461 431 828 84839 ?_
 refine unroll77 16500 426 872 97231 ?_
 exact unZ
private theorem sU78x1x3 : ulC 455709 503518 8000000000000000 0:=by
 refine unroll77 371 456 706 49678 ?_
 refine unroll77 520 456 706 49914 ?_
 refine unroll77 1037 455 709 50793 ?_
 refine unroll77 1698 454 713 51926 ?_
 refine unroll77 2414 453 718 53169 ?_
 refine unroll77 3147 452 722 54472 ?_
 refine unroll77 3884 451 727 55811 ?_
 refine unroll77 5066 449 734 58042 ?_
 refine unroll77 6413 447 743 60665 ?_
 refine unroll77 7815 445 753 63504 ?_
 refine unroll77 9667 442 767 67466 ?_
 refine unroll77 11679 439 783 72003 ?_
 refine unroll77 14173 435 804 78037 ?_
 refine unroll77 16500 431 829 85313 ?_
 exact unZ
private theorem sU78x1x4 : ulC 456357 502380 8000000000000000 0:=by
 refine unroll77 172 457 702 48729 ?_
 refine unroll77 242 457 703 48837 ?_
 refine unroll77 730 456 705 49653 ?_
 refine unroll77 924 456 707 49963 ?_
 refine unroll77 1460 455 710 50872 ?_
 refine unroll77 2128 454 714 52017 ?_
 refine unroll77 2846 453 718 53267 ?_
 refine unroll77 3580 452 722 54574 ?_
 refine unroll77 4765 450 730 56766 ?_
 refine unroll77 6118 448 739 59348 ?_
 refine unroll77 7526 446 748 62146 ?_
 refine unroll77 9384 443 762 66046 ?_
 refine unroll77 11402 440 777 70511 ?_
 refine unroll77 13902 436 798 76445 ?_
 refine unroll77 16500 432 822 83335 ?_
 exact unZ
private theorem sU78x1x5 : ulC 457037 501065 8000000000000000 0:=by
 refine unroll77 12 458 699 47764 ?_
 refine unroll77 17 458 699 47772 ?_
 refine unroll77 19 458 699 47775 ?_
 refine unroll77 20 458 699 47776 ?_
 refine unroll77 482 457 702 48538 ?_
 refine unroll77 668 457 703 48826 ?_
 refine unroll77 1202 456 706 49716 ?_
 refine unroll77 1873 455 709 50840 ?_
 refine unroll77 2594 454 714 52074 ?_
 refine unroll77 3333 453 718 53360 ?_
 refine unroll77 4074 452 723 54684 ?_
 refine unroll77 5262 450 730 56884 ?_
 refine unroll77 6615 448 739 59473 ?_
 refine unroll77 8022 446 749 62276 ?_
 refine unroll77 9880 443 762 66181 ?_
 refine unroll77 11897 440 778 70654 ?_
 refine unroll77 14396 436 799 76600 ?_
 refine unroll77 16500 432 825 83990 ?_
 exact unZ
private theorem sU78x1x6 : ulC 457726 499685 8000000000000000 0:=by
 refine unroll77 328 458 698 47553 ?_
 refine unroll77 460 458 699 47756 ?_
 refine unroll77 976 457 702 48598 ?_
 refine unroll77 1642 456 705 49694 ?_
 refine unroll77 2366 455 709 50904 ?_
 refine unroll77 3108 454 714 52172 ?_
 refine unroll77 3854 453 718 53475 ?_
 refine unroll77 5048 451 726 55644 ?_
 refine unroll77 6407 449 734 58195 ?_
 refine unroll77 7821 447 744 60955 ?_
 refine unroll77 9686 444 757 64803 ?_
 refine unroll77 11710 441 773 69208 ?_
 refine unroll77 14215 437 793 75058 ?_
 refine unroll77 16500 433 818 82156 ?_
 exact unZ
private theorem sU78x1x7 : ulC 458300 498286 8000000000000000 0:=by
 refine unroll77 184 459 695 46591 ?_
 refine unroll77 723 458 698 47452 ?_
 refine unroll77 1402 457 701 48545 ?_
 refine unroll77 2134 456 705 49743 ?_
 refine unroll77 2883 455 710 50996 ?_
 refine unroll77 3634 454 714 52284 ?_
 refine unroll77 4835 452 721 54420 ?_
 refine unroll77 6202 450 730 56936 ?_
 refine unroll77 7624 448 739 59657 ?_
 refine unroll77 9497 445 752 63447 ?_
 refine unroll77 11528 442 768 67785 ?_
 refine unroll77 14040 438 788 73543 ?_
 refine unroll77 16500 434 812 80363 ?_
 exact unZ
theorem uAnC {l c:ℕ} (lo:0≤c) (hi:c≤118) (s:8*l≤c):uvC l c 8000000000000000:=by
 refine ⟨⟨_,?_,_,uBPJ,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(0),14,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact relaxU78 (by exact_mod_cast lo) sU78x1x0
 ·exact relaxU78 (by exact_mod_cast lo) sU78x1x0
 ·exact una (by exact_mod_cast lo) sU78x1x1
 ·exact una (by exact_mod_cast lo) sU78x1x2
 ·exact una (by exact_mod_cast lo) sU78x1x3
 ·exact una (by exact_mod_cast lo) sU78x1x4
 ·exact una (by exact_mod_cast lo) sU78x1x5
 ·exact una (by exact_mod_cast lo) sU78x1x6
 ·exact una (by exact_mod_cast lo) sU78x1x7
theorem uDzW {l c:ℕ} (lo:0≤c) (hi:c≤118) (s:36*l≤c):uvC l c 8000000000000000:=
 uAnC lo hi (by omega)
theorem uDzg {l c:ℕ} (lo:119≤c) (hi:c≤177) (s:3*l≤c):uvC l c 12000000000000000:=
 unitSpan78x0 (by omega) (by omega) s
private theorem sU78x4x0 : ulC 438255 506591 6300000000000000 119:=by
 refine unroll77 1488 439 777 69777 ?_
 refine unroll77 3260 436 792 74056 ?_
 refine unroll77 5172 433 809 78920 ?_
 refine unroll77 7549 429 831 85390 ?_
 refine unroll77 10094 425 857 92825 ?_
 refine unroll77 12706 421 886 101048 ?_
 refine unroll77 15782 416 923 111599 ?_
 refine unroll77 16500 410 987 129913 ?_
 exact unZ
private theorem sU78x4x1 : ulC 441407 503534 6300000000000000 119:=by
 refine unroll77 939 442 765 66189 ?_
 refine unroll77 2094 440 774 68825 ?_
 refine unroll77 3366 438 784 71828 ?_
 refine unroll77 4678 436 795 75040 ?_
 refine unroll77 6420 433 811 79536 ?_
 refine unroll77 8314 430 829 84684 ?_
 refine unroll77 10263 427 848 90280 ?_
 refine unroll77 12654 423 874 97635 ?_
 refine unroll77 15217 419 903 106084 ?_
 refine unroll77 16500 415 943 117251 ?_
 exact unZ
theorem uDzo {l c:ℕ} (lo:119≤c) (hi:c≤177) (s:8*l≤c):uvC l c 6300000000000000:=by
 refine ⟨⟨_,?_,_,uDim,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(16893),22,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact relaxU78 (by exact_mod_cast lo) sU78x4x0
 ·exact relaxU78 (by exact_mod_cast lo) sU78x4x0
 ·exact relaxU78 (by exact_mod_cast lo) sU78x4x0
 ·exact relaxU78 (by exact_mod_cast lo) sU78x4x0
 ·exact relaxU78 (by exact_mod_cast lo) sU78x4x1
 ·exact relaxU78 (by exact_mod_cast lo) sU78x4x1
 ·exact relaxU78 (by exact_mod_cast lo) sU78x4x1
 ·exact relaxU78 (by exact_mod_cast lo) sU78x4x1
 ·exact relaxU78 (by exact_mod_cast lo) sU78x4x1
private theorem sU78x5x0 : ulC 428279 506555 5064000000000000 119:=by
 refine unroll77 306 429 834 85807 ?_
 refine unroll77 780 428 839 87221 ?_
 refine unroll77 1356 427 845 88948 ?_
 refine unroll77 1968 426 852 90812 ?_
 refine unroll77 2594 425 858 92748 ?_
 refine unroll77 3224 424 865 94739 ?_
 refine unroll77 3856 423 872 96773 ?_
 refine unroll77 4489 422 880 98851 ?_
 refine unroll77 5124 421 887 100973 ?_
 refine unroll77 5760 420 894 103139 ?_
 refine unroll77 6807 418 907 106838 ?_
 refine unroll77 7593 417 917 109638 ?_
 refine unroll77 8700 415 931 113762 ?_
 refine unroll77 9929 413 948 118467 ?_
 refine unroll77 11208 411 965 123546 ?_
 refine unroll77 12513 409 984 128923 ?_
 refine unroll77 14262 406 1011 136505 ?_
 refine unroll77 16198 403 1041 145305 ?_
 refine unroll77 16500 400 1086 158064 ?_
 exact unZ
private theorem sU78x5x1 : ulC 429339 504510 5064000000000000 119:=by
 refine unroll77 393 430 828 84111 ?_
 refine unroll77 898 429 834 85588 ?_
 refine unroll77 1486 428 840 87316 ?_
 refine unroll77 2102 427 846 89162 ?_
 refine unroll77 2728 426 853 91073 ?_
 refine unroll77 3358 425 859 93031 ?_
 refine unroll77 3990 424 866 95032 ?_
 refine unroll77 4623 423 873 97075 ?_
 refine unroll77 5256 422 881 99163 ?_
 refine unroll77 6300 420 893 102722 ?_
 refine unroll77 7494 418 907 106902 ?_
 refine unroll77 8745 416 923 111437 ?_
 refine unroll77 10022 414 940 116242 ?_
 refine unroll77 11315 412 958 121289 ?_
 refine unroll77 13042 409 982 128383 ?_
 refine unroll77 14946 406 1011 136591 ?_
 refine unroll77 16500 403 1045 146370 ?_
 exact unZ
private theorem sU78x5x2 : ulC 430667 502360 5064000000000000 119:=by
 refine unroll77 506 431 822 82420 ?_
 refine unroll77 1052 430 828 83979 ?_
 refine unroll77 1653 429 834 85720 ?_
 refine unroll77 2274 428 840 87550 ?_
 refine unroll77 2902 427 847 89435 ?_
 refine unroll77 3532 426 853 91365 ?_
 refine unroll77 4164 425 860 93334 ?_
 refine unroll77 4796 424 867 95346 ?_
 refine unroll77 5430 423 874 97396 ?_
 refine unroll77 6472 421 886 100899 ?_
 refine unroll77 7254 420 896 103543 ?_
 refine unroll77 8354 418 909 107439 ?_
 refine unroll77 9572 416 925 111880 ?_
 refine unroll77 10838 414 941 116662 ?_
 refine unroll77 12128 412 959 121718 ?_
 refine unroll77 13855 409 984 128836 ?_
 refine unroll77 15760 406 1013 137081 ?_
 refine unroll77 16500 403 1052 148238 ?_
 exact unZ
private theorem sU78x5x3 : ulC 431930 499665 5064000000000000 119:=by
 refine unroll77 750 432 816 80631 ?_
 refine unroll77 1382 431 822 82395 ?_
 refine unroll77 2014 430 828 84193 ?_
 refine unroll77 2646 429 835 86026 ?_
 refine unroll77 3278 428 841 87893 ?_
 refine unroll77 3910 427 848 89798 ?_
 refine unroll77 4950 425 859 93043 ?_
 refine unroll77 5728 424 868 95493 ?_
 refine unroll77 6821 422 880 99095 ?_
 refine unroll77 8028 420 894 103196 ?_
 refine unroll77 9280 418 910 107601 ?_
 refine unroll77 10554 416 926 112244 ?_
 refine unroll77 12256 413 949 118777 ?_
 refine unroll77 14127 410 975 126311 ?_
 refine unroll77 16080 407 1004 134610 ?_
 refine unroll77 16500 403 1054 148978 ?_
 exact unZ
theorem uDzh {l c:ℕ} (lo:119≤c) (hi:c≤177) (s:36*l≤c):uvC l c 5064000000000000:=by
 refine ⟨⟨_,?_,_,uDio,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(26370),4,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact relaxU78 (by exact_mod_cast lo) sU78x5x0
 ·exact relaxU78 (by exact_mod_cast lo) sU78x5x0
 ·exact relaxU78 (by exact_mod_cast lo) sU78x5x0
 ·exact relaxU78 (by exact_mod_cast lo) sU78x5x1
 ·exact relaxU78 (by exact_mod_cast lo) sU78x5x1
 ·exact relaxU78 (by exact_mod_cast lo) sU78x5x2
 ·exact relaxU78 (by exact_mod_cast lo) sU78x5x2
 ·exact relaxU78 (by exact_mod_cast lo) sU78x5x3
 ·exact relaxU78 (by exact_mod_cast lo) sU78x5x3
theorem uDzs {l c:ℕ} (lo:178≤c) (hi:c≤221) (s:3*l≤c):uvC l c 12000000000000000:=
 unitSpan78x0 (by omega) (by omega) s
private theorem spanCert78x1x0 : ulC 430449 506605 5250000000000000 178:=by
 refine unroll77 384 431 823 82615 ?_
 refine unroll77 868 430 828 83999 ?_
 refine unroll77 1450 429 834 85677 ?_
 refine unroll77 2067 428 840 87482 ?_
 refine unroll77 2696 427 846 89361 ?_
 refine unroll77 3330 426 853 91285 ?_
 refine unroll77 3966 425 860 93254 ?_
 refine unroll77 4604 424 867 95264 ?_
 refine unroll77 5242 423 874 97316 ?_
 refine unroll77 5880 422 881 99410 ?_
 refine unroll77 6931 420 894 102979 ?_
 refine unroll77 8132 418 908 107175 ?_
 refine unroll77 9392 416 924 111726 ?_
 refine unroll77 10680 414 941 116547 ?_
 refine unroll77 11983 412 959 121618 ?_
 refine unroll77 13723 409 983 128738 ?_
 refine unroll77 15642 406 1012 136982 ?_
 refine unroll77 16500 403 1051 147968 ?_
 exact unZ
private theorem spanCert78x1x1 : ulC 433040 502410 5250000000000000 178:=by
 refine unroll77 576 433 812 79340 ?_
 refine unroll77 719 433 813 79708 ?_
 refine unroll77 1180 432 817 80991 ?_
 refine unroll77 1754 431 823 82597 ?_
 refine unroll77 2369 430 829 84338 ?_
 refine unroll77 2998 429 835 86154 ?_
 refine unroll77 3632 428 842 88018 ?_
 refine unroll77 4267 427 848 89923 ?_
 refine unroll77 4904 426 855 91869 ?_
 refine unroll77 5540 425 862 93854 ?_
 refine unroll77 6178 424 869 95878 ?_
 refine unroll77 7226 422 881 99331 ?_
 refine unroll77 8012 421 890 101941 ?_
 refine unroll77 9118 419 903 105780 ?_
 refine unroll77 10342 417 919 110159 ?_
 refine unroll77 11614 415 935 114872 ?_
 refine unroll77 12910 413 952 119853 ?_
 refine unroll77 14644 410 977 126864 ?_
 refine unroll77 16500 407 1006 135063 ?_
 exact unZ
theorem unitSpan78x1 {l c:ℕ} (lo:178≤c) (hi:c≤235) (s:8*l≤c):uvC l c 5250000000000000:=by
 refine ⟨⟨_,?_,_,uDin,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(25260),29,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact relaxU78 (by exact_mod_cast lo) spanCert78x1x0
 ·exact relaxU78 (by exact_mod_cast lo) spanCert78x1x0
 ·exact relaxU78 (by exact_mod_cast lo) spanCert78x1x0
 ·exact relaxU78 (by exact_mod_cast lo) spanCert78x1x0
 ·exact relaxU78 (by exact_mod_cast lo) spanCert78x1x0
 ·exact relaxU78 (by exact_mod_cast lo) spanCert78x1x1
 ·exact relaxU78 (by exact_mod_cast lo) spanCert78x1x1
 ·exact relaxU78 (by exact_mod_cast lo) spanCert78x1x1
 ·exact relaxU78 (by exact_mod_cast lo) spanCert78x1x1
theorem uDz0 {l c:ℕ} (lo:178≤c) (hi:c≤221) (s:8*l≤c):uvC l c 5250000000000000:=
 unitSpan78x1 (by omega) (by omega) s
private theorem sU78x8x0 : ulC 414371 506559 4020000000000000 178:=by
 refine unroll77 247 415 925 111560 ?_
 refine unroll77 671 414 931 113229 ?_
 refine unroll77 819 414 932 113776 ?_
 refine unroll77 1272 413 939 115581 ?_
 refine unroll77 1430 413 941 116178 ?_
 refine unroll77 1887 412 947 118033 ?_
 refine unroll77 2450 411 955 120329 ?_
 refine unroll77 3052 410 964 122818 ?_
 refine unroll77 3669 409 973 125414 ?_
 refine unroll77 4294 408 982 128090 ?_
 refine unroll77 4924 407 991 130838 ?_
 refine unroll77 5557 406 1001 133655 ?_
 refine unroll77 6194 405 1011 136544 ?_
 refine unroll77 6836 404 1022 139503 ?_
 refine unroll77 7482 403 1032 142540 ?_
 refine unroll77 8550 401 1050 147749 ?_
 refine unroll77 9782 399 1072 153917 ?_
 refine unroll77 11088 397 1095 160680 ?_
 refine unroll77 12437 395 1120 167925 ?_
 refine unroll77 14260 392 1156 178237 ?_
 refine unroll77 16302 389 1199 190372 ?_
 refine unroll77 16500 386 1262 208638 ?_
 exact unZ
private theorem sU78x8x1 : ulC 414707 506065 4020000000000000 178:=by
 refine unroll77 368 415 924 111412 ?_
 refine unroll77 434 415 925 111655 ?_
 refine unroll77 857 414 931 113318 ?_
 refine unroll77 1005 414 933 113865 ?_
 refine unroll77 1457 413 939 115671 ?_
 refine unroll77 1616 413 941 116267 ?_
 refine unroll77 2073 412 947 118125 ?_
 refine unroll77 2636 411 955 120424 ?_
 refine unroll77 3238 410 964 122914 ?_
 refine unroll77 3856 409 973 125513 ?_
 refine unroll77 4480 408 982 128194 ?_
 refine unroll77 5110 407 992 130943 ?_
 refine unroll77 5744 406 1002 133763 ?_
 refine unroll77 6382 405 1012 136654 ?_
 refine unroll77 7023 404 1022 139618 ?_
 refine unroll77 7669 403 1032 142658 ?_
 refine unroll77 8738 401 1051 147873 ?_
 refine unroll77 9971 399 1072 154048 ?_
 refine unroll77 11277 397 1096 160820 ?_
 refine unroll77 12626 395 1121 168079 ?_
 refine unroll77 14450 392 1157 178400 ?_
 refine unroll77 16493 389 1199 190551 ?_
 refine unroll77 16500 386 1264 209299 ?_
 exact unZ
private theorem sU78x8x2 : ulC 415135 505383 4020000000000000 178:=by
 refine unroll77 535 415 924 111205 ?_
 refine unroll77 660 415 925 111660 ?_
 refine unroll77 1103 414 931 113400 ?_
 refine unroll77 1258 414 933 113974 ?_
 refine unroll77 1712 413 939 115792 ?_
 refine unroll77 1872 413 941 116391 ?_
 refine unroll77 2330 412 948 118253 ?_
 refine unroll77 2893 411 956 120554 ?_
 refine unroll77 3495 410 964 123048 ?_
 refine unroll77 4112 409 973 125653 ?_
 refine unroll77 4738 408 983 128333 ?_
 refine unroll77 5368 407 992 131090 ?_
 refine unroll77 6002 406 1002 133914 ?_
 refine unroll77 6640 405 1012 136809 ?_
 refine unroll77 7282 404 1022 139778 ?_
 refine unroll77 7928 403 1033 142824 ?_
 refine unroll77 8997 401 1051 148045 ?_
 refine unroll77 10230 399 1073 154232 ?_
 refine unroll77 11537 397 1096 161013 ?_
 refine unroll77 12888 395 1122 168283 ?_
 refine unroll77 14712 392 1158 178630 ?_
 refine unroll77 16500 389 1202 191351 ?_
 exact unZ
private theorem sU78x8x3 : ulC 415634 504514 4020000000000000 178:=by
 refine unroll77 348 416 917 109396 ?_
 refine unroll77 408 416 918 109609 ?_
 refine unroll77 828 415 924 111237 ?_
 refine unroll77 975 415 925 111767 ?_
 refine unroll77 1426 414 932 113541 ?_
 refine unroll77 1584 414 934 114124 ?_
 refine unroll77 2039 413 940 115948 ?_
 refine unroll77 2600 412 948 118202 ?_
 refine unroll77 3200 411 956 120644 ?_
 refine unroll77 3816 410 965 123191 ?_
 refine unroll77 4438 409 974 125818 ?_
 refine unroll77 5065 408 983 128511 ?_
 refine unroll77 5696 407 993 131274 ?_
 refine unroll77 6330 406 1003 134105 ?_
 refine unroll77 6968 405 1013 137006 ?_
 refine unroll77 7610 404 1023 139981 ?_
 refine unroll77 8674 402 1041 145082 ?_
 refine unroll77 9478 401 1054 148979 ?_
 refine unroll77 10617 399 1074 154731 ?_
 refine unroll77 11890 397 1097 161368 ?_
 refine unroll77 13228 395 1123 168592 ?_
 refine unroll77 15050 392 1159 178932 ?_
 refine unroll77 16500 389 1206 192404 ?_
 exact unZ
private theorem sU78x8x4 : ulC 416195 503502 4020000000000000 178:=by
 refine unroll77 596 416 916 109094 ?_
 refine unroll77 742 416 918 109617 ?_
 refine unroll77 1192 415 924 111354 ?_
 refine unroll77 1349 415 926 111925 ?_
 refine unroll77 1804 414 932 113713 ?_
 refine unroll77 2364 413 940 115922 ?_
 refine unroll77 2962 412 948 118316 ?_
 refine unroll77 3575 411 957 120810 ?_
 refine unroll77 4194 410 966 123383 ?_
 refine unroll77 4819 409 975 126017 ?_
 refine unroll77 5447 408 984 128721 ?_
 refine unroll77 6078 407 994 131492 ?_
 refine unroll77 6713 406 1004 134327 ?_
 refine unroll77 7351 405 1014 137235 ?_
 refine unroll77 8409 403 1031 142223 ?_
 refine unroll77 9208 402 1044 146027 ?_
 refine unroll77 10339 400 1064 151648 ?_
 refine unroll77 11603 398 1086 158120 ?_
 refine unroll77 12930 396 1111 165164 ?_
 refine unroll77 14737 393 1146 175239 ?_
 refine unroll77 16500 390 1189 187658 ?_
 exact unZ
private theorem sU78x8x5 : ulC 416843 502364 4020000000000000 178:=by
 refine unroll77 477 417 910 107236 ?_
 refine unroll77 980 416 916 109129 ?_
 refine unroll77 1155 416 918 109754 ?_
 refine unroll77 1615 415 925 111532 ?_
 refine unroll77 2176 414 932 113707 ?_
 refine unroll77 2772 413 940 116057 ?_
 refine unroll77 3384 412 949 118501 ?_
 refine unroll77 4001 411 957 121021 ?_
 refine unroll77 4623 410 966 123603 ?_
 refine unroll77 5248 409 975 126251 ?_
 refine unroll77 5876 408 985 128961 ?_
 refine unroll77 6508 407 994 131735 ?_
 refine unroll77 7143 406 1004 134579 ?_
 refine unroll77 8196 404 1021 139461 ?_
 refine unroll77 8990 403 1034 143175 ?_
 refine unroll77 10114 401 1053 148670 ?_
 refine unroll77 11369 399 1075 154988 ?_
 refine unroll77 12686 397 1099 161859 ?_
 refine unroll77 14042 395 1125 169202 ?_
 refine unroll77 15874 392 1161 179632 ?_
 refine unroll77 16500 389 1215 195000 ?_
 exact unZ
private theorem sU78x8x6 : ulC 417523 501049 4020000000000000 178:=by
 refine unroll77 402 418 903 105358 ?_
 refine unroll77 878 417 909 107127 ?_
 refine unroll77 1442 416 917 109237 ?_
 refine unroll77 2037 415 924 111498 ?_
 refine unroll77 2644 414 932 113849 ?_
 refine unroll77 3258 413 941 116263 ?_
 refine unroll77 3875 412 949 118736 ?_
 refine unroll77 4495 411 958 121269 ?_
 refine unroll77 5118 410 967 123863 ?_
 refine unroll77 5744 409 976 126517 ?_
 refine unroll77 6372 408 986 129236 ?_
 refine unroll77 7004 407 995 132018 ?_
 refine unroll77 8052 405 1012 136796 ?_
 refine unroll77 8841 404 1025 140427 ?_
 refine unroll77 9959 402 1043 145798 ?_
 refine unroll77 11206 400 1065 151976 ?_
 refine unroll77 12514 398 1088 158683 ?_
 refine unroll77 14293 395 1122 168273 ?_
 refine unroll77 16283 392 1161 179538 ?_
 refine unroll77 16500 389 1219 196305 ?_
 exact unZ
private theorem sU78x8x7 : ulC 418212 499669 4020000000000000 178:=by
 refine unroll77 740 418 902 104962 ?_
 refine unroll77 1333 417 909 107135 ?_
 refine unroll77 1938 416 917 109392 ?_
 refine unroll77 2548 415 925 111712 ?_
 refine unroll77 3161 414 933 114084 ?_
 refine unroll77 3776 413 942 116514 ?_
 refine unroll77 4394 412 950 118997 ?_
 refine unroll77 5014 411 959 121538 ?_
 refine unroll77 5638 410 968 124137 ?_
 refine unroll77 6264 409 977 126800 ?_
 refine unroll77 7302 407 993 131371 ?_
 refine unroll77 8082 406 1005 134834 ?_
 refine unroll77 9187 404 1023 139960 ?_
 refine unroll77 10418 402 1043 145847 ?_
 refine unroll77 11708 400 1066 152224 ?_
 refine unroll77 13032 398 1089 159027 ?_
 refine unroll77 14818 395 1123 168680 ?_
 refine unroll77 16500 392 1165 180622 ?_
 exact unZ
private theorem sU78x8x8 : ulC 418786 498270 4020000000000000 178:=by
 refine unroll77 686 419 895 103095 ?_
 refine unroll77 1260 418 902 105169 ?_
 refine unroll77 1857 417 910 107362 ?_
 refine unroll77 2463 416 918 109628 ?_
 refine unroll77 3074 415 926 111955 ?_
 refine unroll77 3687 414 934 114335 ?_
 refine unroll77 4303 413 942 116769 ?_
 refine unroll77 4921 412 951 119260 ?_
 refine unroll77 5946 410 966 123540 ?_
 refine unroll77 6714 409 977 126770 ?_
 refine unroll77 7802 407 994 131555 ?_
 refine unroll77 9013 405 1013 137031 ?_
 refine unroll77 10277 403 1033 142958 ?_
 refine unroll77 11573 401 1055 149256 ?_
 refine unroll77 13319 398 1086 158188 ?_
 refine unroll77 15262 395 1123 168619 ?_
 refine unroll77 16500 392 1169 181915 ?_
 exact unZ
theorem uDzt {l c:ℕ} (lo:178≤c) (hi:c≤221) (s:36*l≤c):uvC l c 4020000000000000:=by
 refine ⟨⟨_,?_,_,uDip,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(39514),6,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) sU78x8x0
 ·exact una (by exact_mod_cast lo) sU78x8x1
 ·exact una (by exact_mod_cast lo) sU78x8x2
 ·exact una (by exact_mod_cast lo) sU78x8x3
 ·exact una (by exact_mod_cast lo) sU78x8x4
 ·exact una (by exact_mod_cast lo) sU78x8x5
 ·exact una (by exact_mod_cast lo) sU78x8x6
 ·exact una (by exact_mod_cast lo) sU78x8x7
 ·exact una (by exact_mod_cast lo) sU78x8x8
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end ProofsUnitTickets72x0
