import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.UnitChain72
set_option Elab.async false
set_option linter.all false
section ProofsGapSignal63
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open lY lY.kA ubl udD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
local notation "I" => BinaryIRSProfile.Index
noncomputable def u0P (D:kA):=
 min D.n0 ((320963+2*D.n3-(D.W_F+1-5*wY))/4)
lemma fqQ(D:kA):u0P D<=D.n0:=min_le_left _ _
lemma lSs(D:kA):
  u0P D=0\/4*u0P D+(D.W_F+1-5*wY)<=320963+2*D.n3:=by
 unfold u0P
 omega
def uzw(D:kA)(F:Finset I):Prop:=
 1476421<=(F \ (Finset.univ.filter fun i=>D.k i=0)).card+u0P D /\
 ∃A:Finset I,1476421<=A.card/\G_val D.W_F D.k A<86001 /\
  ∀i∈A,D.k i≠0->i∈F
lemma fqR(D:kA)(A F:Finset I)
  (p:1476421<=A.card)
  (r:G_val D.W_F D.k A<86001)
  (c:∀i∈A,D.k i≠0->i∈F):
  uzw D F:=by
 refine⟨?_,A,p,r,c⟩
 classical
 let l:=Finset.univ.filter fun i=>D.k i=0
 let j:=A.filter fun i=>D.k i=0
 let d:=A.filter fun i=>D.k i=1
 let e:=A.filter fun i=>D.k i=2
 let f:=A.filter fun i=>3<=D.k i
 have w:j.card<=D.n0:=by
  unfold n0<;>apply Finset.card_le_card<;>intro i o<;>exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp o).2⟩
 have z:f.card<=D.n3:=by
  unfold n3<;>apply Finset.card_le_card<;>intro i o<;>exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp o).2⟩
 have v:d∪e∪f⊆F\l:=by
  intro i o
  simp only[d,e,f,Finset.mem_union,Finset.mem_filter] at o
  have g:i∈A/\D.k i≠0:=by rcases o with (⟨m,k⟩|⟨m,k⟩)|⟨m,k⟩<;>exact⟨m,by omega⟩
  exact Finset.mem_sdiff.mpr ⟨c i g.1 g.2,fun h=>g.2 (Finset.mem_filter.mp h).2⟩
 have s:Disjoint d e:=by
  apply Finset.disjoint_left.mpr
  intro i a b
  have x:=(Finset.mem_filter.mp a).2
  have y:=(Finset.mem_filter.mp b).2
  omega
 have t:Disjoint (d∪e) f:=by
  apply Finset.disjoint_left.mpr
  intro i a b
  have y:=(Finset.mem_filter.mp b).2
  rcases Finset.mem_union.mp a with a|a<;>have x:=(Finset.mem_filter.mp a).2<;>omega
 have u:=Finset.card_le_card v
 rw[Finset.card_union_of_disjoint t,Finset.card_union_of_disjoint s] at u
 have q:A⊆j∪(F\l):=by
  intro i o
  by_cases h:D.k i=0
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨o,h⟩)
  exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨c i o h,fun g=>h (Finset.mem_filter.mp g).2⟩)
 have n:=p.trans ((Finset.card_le_card q).trans (Finset.card_union_le _ _))
 change (D.W_F:ℤ)-((1048574:ℕ):ℤ)-((d.card+3*e.card+5*f.card:ℕ):ℤ)+(j.card:ℤ)<86001 at r
 change 1476421<=(F\l).card+min D.n0 ((320963+2*D.n3-(D.W_F+1-5*1048575))/4)
 have B:D.W_F+1>=5*1048575:=D.hWF_lo
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end ProofsGapSignal63
section ProofsUnitTickets72x0
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
lemma qg{a w b f c c':ℤ}{B:ℕ}(g:c<=c')(t:ulC a w B c)
 (h:b<=a/\f<=w:=by decide):ulC b f B c':=by
 intro z l r
 obtain⟨n,hn,s,d,m,e,x,y,p,b1,b2,b3,b4,b5,b6,ok⟩:=t z (g.trans l) r
 exact⟨n,hn,s,d,m,e,x,y,p,b1,b2,b3,by omega,b5,by omega,ok⟩
private lemma hYD:ulC 453845 507620 8000000000000000 0:=by
 refine jV 352 454 715 52274 ?_
 refine jV 486 454 716 52509 ?_
 refine jV 976 453 719 53423 ?_
 refine jV 1162 453 720 53755 ?_
 refine jV 1668 452 724 54721 ?_
 refine jV 2294 451 728 55922 ?_
 refine jV 2963 450 732 57228 ?_
 refine jV 3645 449 737 58588 ?_
 refine jV 4330 448 742 59983 ?_
 refine jV 5012 447 747 61405 ?_
 refine jV 6118 445 755 63792 ?_
 refine jV 7374 443 765 66590 ?_
 refine jV 8680 441 775 69610 ?_
 refine jV 9998 439 786 72785 ?_
 refine jV 11734 436 801 77194 ?_
 refine jV 13618 433 819 82227 ?_
 refine jV 15552 430 838 87698 ?_
 refine jV 16500 426 869 96453 ?_
 exact unZ
private lemma m6V:ulC 454074 507067 8000000000000000 0:=by
 refine jV 34 455 712 51376 ?_
 refine jV 48 455 712 51399 ?_
 refine jV 493 454 715 52219 ?_
 refine jV 663 454 716 52516 ?_
 refine jV 1166 453 719 53455 ?_
 refine jV 1793 452 723 54633 ?_
 refine jV 2464 451 728 55920 ?_
 refine jV 3150 450 732 57258 ?_
 refine jV 3839 449 737 58629 ?_
 refine jV 4526 448 742 60030 ?_
 refine jV 5636 446 750 62381 ?_
 refine jV 6897 444 759 65133 ?_
 refine jV 8208 442 770 68105 ?_
 refine jV 9530 440 781 71228 ?_
 refine jV 11270 437 796 75560 ?_
 refine jV 13157 434 813 80505 ?_
 refine jV 15093 431 832 85878 ?_
 refine jV 16500 427 860 93971 ?_
 exact unZ
private lemma nxi:ulC 454273 506530 8000000000000000 0:=by
 refine jV 154 455 712 51293 ?_
 refine jV 654 454 715 52205 ?_
 refine jV 844 454 716 52540 ?_
 refine jV 1354 453 719 53492 ?_
 refine jV 1984 452 723 54677 ?_
 refine jV 2657 451 728 55963 ?_
 refine jV 3343 450 732 57304 ?_
 refine jV 4031 449 737 58678 ?_
 refine jV 4718 448 742 60079 ?_
 refine jV 5828 446 750 62431 ?_
 refine jV 7089 444 760 65185 ?_
 refine jV 8399 442 770 68158 ?_
 refine jV 9722 440 781 71282 ?_
 refine jV 11462 437 796 75620 ?_
 refine jV 13348 434 813 80570 ?_
 refine jV 15284 431 832 85946 ?_
 refine jV 16500 427 861 94253 ?_
 exact unZ
private lemma nxj:ulC 454560 506064 8000000000000000 0:=by
 refine jV 258 455 711 51220 ?_
 refine jV 356 455 712 51391 ?_
 refine jV 834 454 715 52267 ?_
 refine jV 1016 454 716 52587 ?_
 refine jV 1524 453 719 53533 ?_
 refine jV 2153 452 723 54717 ?_
 refine jV 2825 451 728 56005 ?_
 refine jV 3510 450 733 57346 ?_
 refine jV 4198 449 737 58720 ?_
 refine jV 4884 448 742 60122 ?_
 refine jV 5994 446 750 62474 ?_
 refine jV 7255 444 760 65230 ?_
 refine jV 8565 442 770 68204 ?_
 refine jV 9887 440 781 71330 ?_
 refine jV 11627 437 796 75669 ?_
 refine jV 13513 434 813 80623 ?_
 refine jV 15448 431 832 86004 ?_
 refine jV 16500 427 862 94495 ?_
 exact unZ
private lemma nxk:ulC 454958 505391 8000000000000000 0:=by
 refine jV 408 455 711 51116 ?_
 refine jV 564 455 712 51385 ?_
 refine jV 1064 454 715 52300 ?_
 refine jV 1254 454 716 52634 ?_
 refine jV 1764 453 720 53587 ?_
 refine jV 2394 452 724 54774 ?_
 refine jV 3066 451 728 56063 ?_
 refine jV 3752 450 733 57405 ?_
 refine jV 4440 449 737 58781 ?_
 refine jV 5554 447 745 61095 ?_
 refine jV 6819 445 755 63807 ?_
 refine jV 8134 443 765 66735 ?_
 refine jV 9460 441 776 69811 ?_
 refine jV 11204 438 790 74076 ?_
 refine jV 13094 435 807 78944 ?_
 refine jV 15032 432 826 84229 ?_
 refine jV 16500 428 854 92121 ?_
 exact unZ
private lemma nxl:ulC 455249 504458 8000000000000000 0:=by
 refine jV 172 456 708 50175 ?_
 refine jV 681 455 711 51085 ?_
 refine jV 876 455 712 51420 ?_
 refine jV 1390 454 715 52362 ?_
 refine jV 2024 453 719 53531 ?_
 refine jV 2700 452 724 54802 ?_
 refine jV 3390 451 728 56124 ?_
 refine jV 4082 450 733 57480 ?_
 refine jV 5201 448 741 59757 ?_
 refine jV 6473 446 750 62428 ?_
 refine jV 7793 444 760 65311 ?_
 refine jV 9124 442 770 68339 ?_
 refine jV 10873 439 785 72535 ?_
 refine jV 12766 436 802 77323 ?_
 refine jV 14706 433 820 82518 ?_
 refine jV 16500 429 846 89927 ?_
 exact unZ
private lemma m6W:ulC 455935 503782 8000000000000000 0:=by
 refine jV 323 456 707 50070 ?_
 refine jV 448 456 708 50281 ?_
 refine jV 496 456 708 50361 ?_
 refine jV 514 456 708 50393 ?_
 refine jV 520 456 708 50406 ?_
 refine jV 964 455 711 51209 ?_
 refine jV 1135 455 712 51500 ?_
 refine jV 1640 454 715 52427 ?_
 refine jV 2270 453 719 53592 ?_
 refine jV 2944 452 724 54862 ?_
 refine jV 3633 451 728 56183 ?_
 refine jV 4325 450 733 57539 ?_
 refine jV 5014 449 738 58923 ?_
 refine jV 6128 447 746 61243 ?_
 refine jV 7393 445 755 63960 ?_
 refine jV 8707 443 765 66893 ?_
 refine jV 10033 441 776 69974 ?_
 refine jV 11776 438 791 74250 ?_
 refine jV 13665 435 808 79127 ?_
 refine jV 15602 432 826 84425 ?_
 refine jV 16500 428 857 92948 ?_
 exact unZ
private lemma nxm:ulC 456330 502176 8000000000000000 0:=by
 refine jV 235 457 704 49041 ?_
 refine jV 770 456 707 49978 ?_
 refine jV 1418 455 711 51123 ?_
 refine jV 2105 454 715 52363 ?_
 refine jV 2804 453 719 53651 ?_
 refine jV 3505 452 724 54968 ?_
 refine jV 4204 451 729 56312 ?_
 refine jV 5329 449 736 58561 ?_
 refine jV 6606 447 745 61196 ?_
 refine jV 7931 445 755 64039 ?_
 refine jV 9267 443 766 67024 ?_
 refine jV 11020 440 780 71161 ?_
 refine jV 12917 437 796 75877 ?_
 refine jV 14860 434 814 80993 ?_
 refine jV 16500 430 841 88448 ?_
 exact unZ
private lemma nxn:ulC 456815 501243 8000000000000000 0:=by
 refine jV 442 457 703 48901 ?_
 refine jV 614 457 704 49183 ?_
 refine jV 1124 456 707 50081 ?_
 refine jV 1761 455 711 51211 ?_
 refine jV 2444 454 715 52445 ?_
 refine jV 3141 453 720 53731 ?_
 refine jV 3840 452 724 55051 ?_
 refine jV 4970 450 732 57262 ?_
 refine jV 6253 448 741 59856 ?_
 refine jV 7585 446 750 62655 ?_
 refine jV 8926 444 761 65596 ?_
 refine jV 10685 441 775 69665 ?_
 refine jV 12587 438 791 74304 ?_
 refine jV 14533 435 808 79335 ?_
 refine jV 16500 431 833 86330 ?_
 exact unZ
private lemma nxo:ulC 457300 500115 8000000000000000 0:=by
 refine jV 246 458 700 47959 ?_
 refine jV 787 457 703 48888 ?_
 refine jV 1440 456 707 50021 ?_
 refine jV 2133 455 711 51244 ?_
 refine jV 2837 454 715 52516 ?_
 refine jV 3542 453 720 53818 ?_
 refine jV 4678 451 727 55998 ?_
 refine jV 5968 449 736 58554 ?_
 refine jV 7306 447 746 61312 ?_
 refine jV 8653 445 756 64207 ?_
 refine jV 10418 442 770 68214 ?_
 refine jV 12325 439 785 72779 ?_
 refine jV 14275 436 803 77727 ?_
 refine jV 16500 432 826 84350 ?_
 exact unZ
private lemma nww:ulC 457800 498969 8000000000000000 0:=by
 refine jV 500 458 699 47788 ?_
 refine jV 1140 457 703 48878 ?_
 refine jV 1830 456 707 50074 ?_
 refine jV 2536 455 711 51324 ?_
 refine jV 3246 454 716 52604 ?_
 refine jV 4388 452 723 54753 ?_
 refine jV 5685 450 732 57270 ?_
 refine jV 7030 448 741 59989 ?_
 refine jV 8384 446 751 62843 ?_
 refine jV 10155 443 765 66786 ?_
 refine jV 12068 440 780 71280 ?_
 refine jV 14022 437 797 76149 ?_
 refine jV 16402 433 819 82509 ?_
 refine jV 16500 429 855 92357 ?_
 exact unZ
private lemma nwx:ulC 458300 497806 8000000000000000 0:=by
 refine jV 309 459 696 46855 ?_
 refine jV 877 458 699 47810 ?_
 refine jV 1544 457 703 48942 ?_
 refine jV 2244 456 707 50157 ?_
 refine jV 2954 455 711 51415 ?_
 refine jV 4101 453 719 53527 ?_
 refine jV 5404 451 727 56009 ?_
 refine jV 6756 449 736 58688 ?_
 refine jV 8116 447 746 61499 ?_
 refine jV 9895 444 760 65381 ?_
 refine jV 11814 441 775 69806 ?_
 refine jV 13774 438 792 74595 ?_
 refine jV 16157 434 814 80850 ?_
 refine jV 16500 430 847 90274 ?_
 exact unZ
lemma ei5 {l c:ℕ} (a:0<=c) (d:c<=118) (s:8*l<=c):uvC l c 8000000000000000:=by
 refine⟨⟨_,?_,_,iaK,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(0),14,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) hYD
 ·exact qg (by exact_mod_cast a) hYD
 ·exact qg (by exact_mod_cast a) hYD
 ·exact qg (by exact_mod_cast a) hYD
 ·exact qg (by exact_mod_cast a) m6V
 ·exact qg (by exact_mod_cast a) m6V
 ·exact qg (by exact_mod_cast a) nxi
 ·exact qg (by exact_mod_cast a) nxj
 ·exact qg (by exact_mod_cast a) nxk
 ·exact qg (by exact_mod_cast a) nxl
 ·exact qg (by exact_mod_cast a) m6W
 ·exact qg (by exact_mod_cast a) m6W
 ·exact qg (by exact_mod_cast a) nxm
 ·exact qg (by exact_mod_cast a) nxn
 ·exact qg (by exact_mod_cast a) nxo
 ·exact qg (by exact_mod_cast a) nww
 ·exact qg (by exact_mod_cast a) nwx
private lemma bYE:ulC 461490 507668 12000000000000000 0:=by
 refine jV 5780 462 670 40350 ?_
 refine jV 12896 452 707 51085 ?_
 refine jV 16500 439 782 72038 ?_
 exact unZ
lemma nue {l c:ℕ} (a:0<=c) (d:c<=114) (s:3*l<=c):uvC l c 12000000000000000:=by
 refine⟨⟨_,?_,_,bbY,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(-3190),38,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) bYE
 ·exact qg (by exact_mod_cast a) bYE
 ·exact qg (by exact_mod_cast a) bYE
 ·exact qg (by exact_mod_cast a) bYE
 ·exact qg (by exact_mod_cast a) bYE
 ·exact qg (by exact_mod_cast a) bYE
 ·exact qg (by exact_mod_cast a) bYE
 ·exact qg (by exact_mod_cast a) bYE
 ·exact qg (by exact_mod_cast a) bYE
 ·exact qg (by exact_mod_cast a) bYE
 ·exact qg (by exact_mod_cast a) bYE
 ·exact qg (by exact_mod_cast a) bYE
 ·exact qg (by exact_mod_cast a) bYE
 ·exact qg (by exact_mod_cast a) bYE
 ·exact qg (by exact_mod_cast a) bYE
 ·exact qg (by exact_mod_cast a) bYE
 ·exact qg (by exact_mod_cast a) bYE
private lemma bXs:ulC 461574 507670 12000000000000000 115:=by
 refine jV 5828 462 670 40413 ?_
 refine jV 12914 452 707 51116 ?_
 refine jV 16500 439 782 72059 ?_
 exact unZ
lemma nsr {l c:ℕ} (a:115<=c) (d:c<=118) (s:3*l<=c):uvC l c 12000000000000000:=by
 refine⟨⟨_,?_,_,bbY,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(-3274),39,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) bXs
 ·exact qg (by exact_mod_cast a) bXs
 ·exact qg (by exact_mod_cast a) bXs
 ·exact qg (by exact_mod_cast a) bXs
 ·exact qg (by exact_mod_cast a) bXs
 ·exact qg (by exact_mod_cast a) bXs
 ·exact qg (by exact_mod_cast a) bXs
 ·exact qg (by exact_mod_cast a) bXs
 ·exact qg (by exact_mod_cast a) bXs
 ·exact qg (by exact_mod_cast a) bXs
 ·exact qg (by exact_mod_cast a) bXs
 ·exact qg (by exact_mod_cast a) bXs
 ·exact qg (by exact_mod_cast a) bXs
 ·exact qg (by exact_mod_cast a) bXs
 ·exact qg (by exact_mod_cast a) bXs
 ·exact qg (by exact_mod_cast a) bXs
 ·exact qg (by exact_mod_cast a) bXs
private lemma bXt:ulC 441808 507620 8000000000000000 115:=by
 refine jV 5579 442 751 62861 ?_
 refine jV 11795 432 803 77653 ?_
 refine jV 16500 421 882 99974 ?_
 exact unZ
lemma nss {l c:ℕ} (a:115<=c) (d:c<=118) (s:8*l<=c):uvC l c 8000000000000000:=by
 refine⟨⟨_,?_,_,iaK,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(16492),14,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) bXt
 ·exact qg (by exact_mod_cast a) bXt
 ·exact qg (by exact_mod_cast a) bXt
 ·exact qg (by exact_mod_cast a) bXt
 ·exact qg (by exact_mod_cast a) bXt
 ·exact qg (by exact_mod_cast a) bXt
 ·exact qg (by exact_mod_cast a) bXt
 ·exact qg (by exact_mod_cast a) bXt
 ·exact qg (by exact_mod_cast a) bXt
 ·exact qg (by exact_mod_cast a) bXt
 ·exact qg (by exact_mod_cast a) bXt
 ·exact qg (by exact_mod_cast a) bXt
 ·exact qg (by exact_mod_cast a) bXt
 ·exact qg (by exact_mod_cast a) bXt
 ·exact qg (by exact_mod_cast a) bXt
 ·exact qg (by exact_mod_cast a) bXt
 ·exact qg (by exact_mod_cast a) bXt
private lemma bW8:ulC 432898 507598 7701200000000000 115:=by
 refine jV 8468 433 785 72579 ?_
 refine jV 16500 418 883 100456 ?_
 exact unZ
lemma nrA {l c:ℕ} (a:115<=c) (d:c<=118) (s:36*l<=c):uvC l c 7701200000000000:=by
 refine⟨⟨_,?_,_,iBP,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(25402),3,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) bW8
 ·exact qg (by exact_mod_cast a) bW8
 ·exact qg (by exact_mod_cast a) bW8
 ·exact qg (by exact_mod_cast a) bW8
 ·exact qg (by exact_mod_cast a) bW8
 ·exact qg (by exact_mod_cast a) bW8
 ·exact qg (by exact_mod_cast a) bW8
 ·exact qg (by exact_mod_cast a) bW8
 ·exact qg (by exact_mod_cast a) bW8
 ·exact qg (by exact_mod_cast a) bW8
 ·exact qg (by exact_mod_cast a) bW8
 ·exact qg (by exact_mod_cast a) bW8
 ·exact qg (by exact_mod_cast a) bW8
 ·exact qg (by exact_mod_cast a) bW8
 ·exact qg (by exact_mod_cast a) bW8
 ·exact qg (by exact_mod_cast a) bW8
 ·exact qg (by exact_mod_cast a) bW8
private lemma bXu:ulC 463000 507704 12040800000000000 119:=by
 refine jV 5409 463 668 39704 ?_
 refine jV 11891 454 700 49238 ?_
 refine jV 16500 442 763 66745 ?_
 exact unZ
lemma nst {l c:ℕ} (a:119<=c) (d:c<=170) (s:3*l<=c):uvC l c 12040800000000000:=by
 refine⟨⟨_,?_,_,bbY,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(-4700),56,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) bXu
 ·exact qg (by exact_mod_cast a) bXu
 ·exact qg (by exact_mod_cast a) bXu
 ·exact qg (by exact_mod_cast a) bXu
 ·exact qg (by exact_mod_cast a) bXu
 ·exact qg (by exact_mod_cast a) bXu
 ·exact qg (by exact_mod_cast a) bXu
 ·exact qg (by exact_mod_cast a) bXu
 ·exact qg (by exact_mod_cast a) bXu
 ·exact qg (by exact_mod_cast a) bXu
 ·exact qg (by exact_mod_cast a) bXu
 ·exact qg (by exact_mod_cast a) bXu
 ·exact qg (by exact_mod_cast a) bXu
 ·exact qg (by exact_mod_cast a) bXu
 ·exact qg (by exact_mod_cast a) bXu
 ·exact qg (by exact_mod_cast a) bXu
 ·exact qg (by exact_mod_cast a) bXu
private lemma hXu:ulC 436952 507634 6321420000000000 119:=by
 refine jV 2098 437 787 72496 ?_
 refine jV 4020 434 804 77521 ?_
 refine jV 6318 430 827 83980 ?_
 refine jV 8745 426 852 91306 ?_
 refine jV 11221 422 880 99363 ?_
 refine jV 14135 417 916 109691 ?_
 refine jV 16500 412 962 122705 ?_
 exact unZ
private lemma fDT:ulC 438065 507081 6321420000000000 119:=by
 refine jV 1817 438 783 71331 ?_
 refine jV 3641 435 799 76038 ?_
 refine jV 5502 432 817 81124 ?_
 refine jV 7372 429 836 86540 ?_
 refine jV 9648 425 860 93606 ?_
 refine jV 12074 421 888 101678 ?_
 refine jV 14565 417 920 110607 ?_
 refine jV 16500 412 965 123523 ?_
 exact unZ
private lemma ejV:ulC 441407 504472 6321420000000000 119:=by
 refine jV 778 442 767 66755 ?_
 refine jV 1424 441 772 68293 ?_
 refine jV 2472 439 781 70881 ?_
 refine jV 3659 437 792 73900 ?_
 refine jV 4892 435 803 77154 ?_
 refine jV 6138 433 815 80572 ?_
 refine jV 7386 431 827 84134 ?_
 refine jV 8635 429 840 87834 ?_
 refine jV 10288 426 858 92996 ?_
 refine jV 12086 423 879 98896 ?_
 refine jV 13942 420 901 105325 ?_
 refine jV 15828 417 925 112237 ?_
 refine jV 16500 413 965 123617 ?_
 exact unZ
lemma nsu {l c:ℕ} (a:119<=c) (d:c<=170) (s:8*l<=c):uvC l c 6321420000000000:=by
 refine⟨⟨_,?_,_,fzW,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(16893),21,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) hXu
 ·exact qg (by exact_mod_cast a) hXu
 ·exact qg (by exact_mod_cast a) hXu
 ·exact qg (by exact_mod_cast a) hXu
 ·exact qg (by exact_mod_cast a) fDT
 ·exact qg (by exact_mod_cast a) fDT
 ·exact qg (by exact_mod_cast a) fDT
 ·exact qg (by exact_mod_cast a) fDT
 ·exact qg (by exact_mod_cast a) fDT
 ·exact qg (by exact_mod_cast a) ejV
 ·exact qg (by exact_mod_cast a) ejV
 ·exact qg (by exact_mod_cast a) ejV
 ·exact qg (by exact_mod_cast a) ejV
 ·exact qg (by exact_mod_cast a) ejV
 ·exact qg (by exact_mod_cast a) ejV
 ·exact qg (by exact_mod_cast a) ejV
 ·exact qg (by exact_mod_cast a) ejV
private lemma fA2:ulC 427569 507600 5081217600000000 119:=by
 refine jV 523 428 841 87753 ?_
 refine jV 1054 427 847 89438 ?_
 refine jV 1630 426 854 91284 ?_
 refine jV 2220 425 860 93215 ?_
 refine jV 2816 424 867 95198 ?_
 refine jV 3413 423 874 97226 ?_
 refine jV 4012 422 881 99298 ?_
 refine jV 4612 421 889 101412 ?_
 refine jV 5213 420 896 103569 ?_
 refine jV 5815 419 904 105774 ?_
 refine jV 6419 418 912 108025 ?_
 refine jV 7024 417 920 110328 ?_
 refine jV 8030 415 933 114283 ?_
 refine jV 8779 414 944 117253 ?_
 refine jV 9842 412 959 121663 ?_
 refine jV 11022 410 977 126698 ?_
 refine jV 12250 408 996 132130 ?_
 refine jV 13506 406 1016 137886 ?_
 refine jV 14782 404 1037 143961 ?_
 refine jV 16498 401 1067 152551 ?_
 refine jV 16500 398 1114 166034 ?_
 exact unZ
private lemma hW6:ulC 428588 506826 5081217600000000 119:=by
 refine jV 310 429 836 86325 ?_
 refine jV 376 429 837 86519 ?_
 refine jV 792 428 842 87834 ?_
 refine jV 934 428 843 88261 ?_
 refine jV 1376 427 848 89680 ?_
 refine jV 1528 427 850 90140 ?_
 refine jV 1972 426 855 91598 ?_
 refine jV 2124 426 856 92071 ?_
 refine jV 2570 425 861 93555 ?_
 refine jV 3116 424 868 95387 ?_
 refine jV 3696 423 875 97365 ?_
 refine jV 4289 422 882 99418 ?_
 refine jV 4888 421 889 101529 ?_
 refine jV 5488 420 897 103689 ?_
 refine jV 6090 419 904 105895 ?_
 refine jV 6694 418 912 108149 ?_
 refine jV 7300 417 920 110453 ?_
 refine jV 7907 416 928 112807 ?_
 refine jV 8516 415 937 115214 ?_
 refine jV 9128 414 945 117675 ?_
 refine jV 9742 413 954 120192 ?_
 refine jV 10359 412 963 122767 ?_
 refine jV 11382 410 978 127201 ?_
 refine jV 12149 409 990 130543 ?_
 refine jV 13238 407 1007 135507 ?_
 refine jV 14450 405 1027 141196 ?_
 refine jV 15716 403 1049 147359 ?_
 refine jV 16500 401 1075 154800 ?_
 exact unZ
private lemma hW7:ulC 429960 504438 5081217600000000 119:=by
 refine jV 474 430 830 84546 ?_
 refine jV 596 430 831 84899 ?_
 refine jV 1031 429 836 86249 ?_
 refine jV 1180 429 838 86689 ?_
 refine jV 1624 428 842 88093 ?_
 refine jV 1776 428 844 88550 ?_
 refine jV 2221 427 849 89982 ?_
 refine jV 2766 426 855 91751 ?_
 refine jV 3346 425 862 93658 ?_
 refine jV 3938 424 869 95640 ?_
 refine jV 4534 423 876 97675 ?_
 refine jV 5133 422 883 99753 ?_
 refine jV 5733 421 890 101879 ?_
 refine jV 6334 420 898 104050 ?_
 refine jV 6937 419 905 106264 ?_
 refine jV 7541 418 913 108528 ?_
 refine jV 8148 417 921 110842 ?_
 refine jV 8756 416 930 113207 ?_
 refine jV 9366 415 938 115625 ?_
 refine jV 9978 414 947 118097 ?_
 refine jV 10994 412 961 122350 ?_
 refine jV 11754 411 973 125553 ?_
 refine jV 12832 409 989 130307 ?_
 refine jV 14031 407 1008 135748 ?_
 refine jV 15282 405 1029 141636 ?_
 refine jV 16500 403 1051 147994 ?_
 exact unZ
private lemma hW8:ulC 431930 501223 5081217600000000 119:=by
 refine jV 437 432 819 81426 ?_
 refine jV 546 432 820 81734 ?_
 refine jV 977 431 825 83028 ?_
 refine jV 1125 431 826 83448 ?_
 refine jV 1569 430 831 84805 ?_
 refine jV 1721 430 832 85246 ?_
 refine jV 2166 429 837 86635 ?_
 refine jV 2318 429 839 87086 ?_
 refine jV 2763 428 844 88499 ?_
 refine jV 3308 427 850 90241 ?_
 refine jV 3888 426 856 92120 ?_
 refine jV 4480 425 863 94074 ?_
 refine jV 5076 424 870 96079 ?_
 refine jV 5674 423 877 98128 ?_
 refine jV 6273 422 884 100221 ?_
 refine jV 6874 421 892 102357 ?_
 refine jV 7476 420 899 104539 ?_
 refine jV 8079 419 907 106768 ?_
 refine jV 8683 418 915 109045 ?_
 refine jV 9289 417 923 111370 ?_
 refine jV 9897 416 931 113748 ?_
 refine jV 10508 415 940 116180 ?_
 refine jV 11120 414 948 118669 ?_
 refine jV 12138 412 963 122945 ?_
 refine jV 12899 411 975 126169 ?_
 refine jV 13979 409 991 130953 ?_
 refine jV 15180 407 1010 136434 ?_
 refine jV 16434 405 1031 142360 ?_
 refine jV 16500 403 1060 150689 ?_
 exact unZ
lemma nrB {l c:ℕ} (a:119<=c) (d:c<=170) (s:36*l<=c):uvC l c 5081217600000000:=by
 refine⟨⟨_,?_,_,mLR,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(26370),4,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) fA2
 ·exact qg (by exact_mod_cast a) fA2
 ·exact qg (by exact_mod_cast a) fA2
 ·exact qg (by exact_mod_cast a) fA2
 ·exact qg (by exact_mod_cast a) fA2
 ·exact qg (by exact_mod_cast a) hW6
 ·exact qg (by exact_mod_cast a) hW6
 ·exact qg (by exact_mod_cast a) hW6
 ·exact qg (by exact_mod_cast a) hW6
 ·exact qg (by exact_mod_cast a) hW7
 ·exact qg (by exact_mod_cast a) hW7
 ·exact qg (by exact_mod_cast a) hW7
 ·exact qg (by exact_mod_cast a) hW7
 ·exact qg (by exact_mod_cast a) hW8
 ·exact qg (by exact_mod_cast a) hW8
 ·exact qg (by exact_mod_cast a) hW8
 ·exact qg (by exact_mod_cast a) hW8
private lemma bXv:ulC 463252 507710 12000000000000000 171:=by
 refine jV 5354 463 668 39779 ?_
 refine jV 11788 454 700 49259 ?_
 refine jV 16500 443 757 65301 ?_
 exact unZ
lemma nsv {l c:ℕ} (a:171<=c) (d:c<=177) (s:3*l<=c):uvC l c 12000000000000000:=by
 refine⟨⟨_,?_,_,bbY,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(-4952),59,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) bXv
 ·exact qg (by exact_mod_cast a) bXv
 ·exact qg (by exact_mod_cast a) bXv
 ·exact qg (by exact_mod_cast a) bXv
 ·exact qg (by exact_mod_cast a) bXv
 ·exact qg (by exact_mod_cast a) bXv
 ·exact qg (by exact_mod_cast a) bXv
 ·exact qg (by exact_mod_cast a) bXv
 ·exact qg (by exact_mod_cast a) bXv
 ·exact qg (by exact_mod_cast a) bXv
 ·exact qg (by exact_mod_cast a) bXv
 ·exact qg (by exact_mod_cast a) bXv
 ·exact qg (by exact_mod_cast a) bXv
 ·exact qg (by exact_mod_cast a) bXv
 ·exact qg (by exact_mod_cast a) bXv
 ·exact qg (by exact_mod_cast a) bXv
 ·exact qg (by exact_mod_cast a) bXv
private lemma bXw:ulC 433924 507636 6300000000000000 171:=by
 refine jV 3255 434 799 75853 ?_
 refine jV 6369 429 829 84518 ?_
 refine jV 9892 423 867 95426 ?_
 refine jV 13576 417 911 108146 ?_
 refine jV 16500 410 975 126308 ?_
 exact unZ
lemma nsw {l c:ℕ} (a:171<=c) (d:c<=177) (s:8*l<=c):uvC l c 6300000000000000:=by
 refine⟨⟨_,?_,_,fzW,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(24376),22,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) bXw
 ·exact qg (by exact_mod_cast a) bXw
 ·exact qg (by exact_mod_cast a) bXw
 ·exact qg (by exact_mod_cast a) bXw
 ·exact qg (by exact_mod_cast a) bXw
 ·exact qg (by exact_mod_cast a) bXw
 ·exact qg (by exact_mod_cast a) bXw
 ·exact qg (by exact_mod_cast a) bXw
 ·exact qg (by exact_mod_cast a) bXw
 ·exact qg (by exact_mod_cast a) bXw
 ·exact qg (by exact_mod_cast a) bXw
 ·exact qg (by exact_mod_cast a) bXw
 ·exact qg (by exact_mod_cast a) bXw
 ·exact qg (by exact_mod_cast a) bXw
 ·exact qg (by exact_mod_cast a) bXw
 ·exact qg (by exact_mod_cast a) bXw
 ·exact qg (by exact_mod_cast a) bXw
private lemma bW9:ulC 420154 507600 4836610000000000 171:=by
 refine jV 2493 420 883 99744 ?_
 refine jV 4858 416 913 108424 ?_
 refine jV 7255 412 946 117901 ?_
 refine jV 9689 408 982 128267 ?_
 refine jV 12582 403 1029 141672 ?_
 refine jV 15704 398 1084 157462 ?_
 refine jV 16500 392 1178 184332 ?_
 exact unZ
lemma nrC {l c:ℕ} (a:171<=c) (d:c<=177) (s:36*l<=c):uvC l c 4836610000000000:=by
 refine⟨⟨_,?_,_,iBQ,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(38146),4,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) bW9
 ·exact qg (by exact_mod_cast a) bW9
 ·exact qg (by exact_mod_cast a) bW9
 ·exact qg (by exact_mod_cast a) bW9
 ·exact qg (by exact_mod_cast a) bW9
 ·exact qg (by exact_mod_cast a) bW9
 ·exact qg (by exact_mod_cast a) bW9
 ·exact qg (by exact_mod_cast a) bW9
 ·exact qg (by exact_mod_cast a) bW9
 ·exact qg (by exact_mod_cast a) bW9
 ·exact qg (by exact_mod_cast a) bW9
 ·exact qg (by exact_mod_cast a) bW9
 ·exact qg (by exact_mod_cast a) bW9
 ·exact qg (by exact_mod_cast a) bW9
 ·exact qg (by exact_mod_cast a) bW9
 ·exact qg (by exact_mod_cast a) bW9
 ·exact qg (by exact_mod_cast a) bW9
private lemma bXx:ulC 463756 507722 12360000000000000 178:=by
 refine jV 5518 464 664 38730 ?_
 refine jV 12544 454 699 48891 ?_
 refine jV 16500 442 765 67476 ?_
 exact unZ
lemma nsx {l c:ℕ} (a:178<=c) (d:c<=195) (s:3*l<=c):uvC l c 12360000000000000:=by
 refine⟨⟨_,?_,_,bbY,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(-5456),65,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) bXx
 ·exact qg (by exact_mod_cast a) bXx
 ·exact qg (by exact_mod_cast a) bXx
 ·exact qg (by exact_mod_cast a) bXx
 ·exact qg (by exact_mod_cast a) bXx
 ·exact qg (by exact_mod_cast a) bXx
 ·exact qg (by exact_mod_cast a) bXx
 ·exact qg (by exact_mod_cast a) bXx
 ·exact qg (by exact_mod_cast a) bXx
 ·exact qg (by exact_mod_cast a) bXx
 ·exact qg (by exact_mod_cast a) bXx
 ·exact qg (by exact_mod_cast a) bXx
 ·exact qg (by exact_mod_cast a) bXx
 ·exact qg (by exact_mod_cast a) bXx
 ·exact qg (by exact_mod_cast a) bXx
 ·exact qg (by exact_mod_cast a) bXx
 ·exact qg (by exact_mod_cast a) bXx
private lemma fDU:ulC 428679 507640 5407500000000000 178:=by
 refine jV 1622 429 832 85102 ?_
 refine jV 3309 426 850 90337 ?_
 refine jV 5082 423 870 96133 ?_
 refine jV 6888 420 892 102376 ?_
 refine jV 8712 417 915 109050 ?_
 refine jV 10958 413 945 117830 ?_
 refine jV 13376 409 981 127951 ?_
 refine jV 15890 405 1020 139270 ?_
 refine jV 16500 401 1076 155239 ?_
 exact unZ
private lemma fDV:ulC 429989 506866 5407500000000000 178:=by
 refine jV 1406 430 827 83713 ?_
 refine jV 2622 428 840 87393 ?_
 refine jV 3835 426 853 91201 ?_
 refine jV 5046 424 867 95160 ?_
 refine jV 6656 421 886 100692 ?_
 refine jV 8012 419 903 105513 ?_
 refine jV 9684 416 924 111811 ?_
 refine jV 11478 413 949 118911 ?_
 refine jV 13330 410 976 126652 ?_
 refine jV 15636 406 1012 136952 ?_
 refine jV 16500 402 1064 151693 ?_
 exact unZ
private lemma emI:ulC 433040 503802 5407500000000000 178:=by
 refine jV 927 433 812 79501 ?_
 refine jV 1583 432 819 81374 ?_
 refine jV 2206 431 825 83193 ?_
 refine jV 2818 430 831 85014 ?_
 refine jV 3821 428 842 88111 ?_
 refine jV 4564 427 850 90427 ?_
 refine jV 5613 425 862 93843 ?_
 refine jV 6769 423 875 97725 ?_
 refine jV 7964 421 890 101884 ?_
 refine jV 9176 419 905 106258 ?_
 refine jV 10398 417 921 110837 ?_
 refine jV 11629 415 938 115625 ?_
 refine jV 12870 413 955 120637 ?_
 refine jV 14530 410 980 127687 ?_
 refine jV 16356 407 1008 135827 ?_
 refine jV 16500 404 1050 147676 ?_
 exact unZ
lemma nsy {l c:ℕ} (a:178<=c) (d:c<=195) (s:8*l<=c):uvC l c 5407500000000000:=by
 refine⟨⟨_,?_,_,fyA,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(25260),24,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) fDU
 ·exact qg (by exact_mod_cast a) fDU
 ·exact qg (by exact_mod_cast a) fDU
 ·exact qg (by exact_mod_cast a) fDU
 ·exact qg (by exact_mod_cast a) fDU
 ·exact qg (by exact_mod_cast a) fDV
 ·exact qg (by exact_mod_cast a) fDV
 ·exact qg (by exact_mod_cast a) fDV
 ·exact qg (by exact_mod_cast a) fDV
 ·exact qg (by exact_mod_cast a) fDV
 ·exact qg (by exact_mod_cast a) emI
 ·exact qg (by exact_mod_cast a) emI
 ·exact qg (by exact_mod_cast a) emI
 ·exact qg (by exact_mod_cast a) emI
 ·exact qg (by exact_mod_cast a) emI
 ·exact qg (by exact_mod_cast a) emI
 ·exact qg (by exact_mod_cast a) emI
private lemma fA3:ulC 414425 507602 4140600000000000 178:=by
 refine jV 694 415 925 111657 ?_
 refine jV 1256 414 933 113928 ?_
 refine jV 1833 413 941 116305 ?_
 refine jV 2418 412 950 118754 ?_
 refine jV 3006 411 958 121265 ?_
 refine jV 3597 410 967 123834 ?_
 refine jV 4584 408 983 128279 ?_
 refine jV 5318 407 994 131608 ?_
 refine jV 6365 405 1011 136571 ?_
 refine jV 7529 403 1031 142251 ?_
 refine jV 8745 401 1052 148391 ?_
 refine jV 9990 399 1075 154922 ?_
 refine jV 11260 397 1099 161830 ?_
 refine jV 12555 395 1124 169138 ?_
 refine jV 14302 392 1161 179529 ?_
 refine jV 16255 389 1203 191719 ?_
 refine jV 16500 386 1265 209743 ?_
 exact unZ
private lemma fA4:ulC 415735 506828 4140600000000000 178:=by
 refine jV 490 416 919 109862 ?_
 refine jV 982 415 926 111834 ?_
 refine jV 1535 414 933 114075 ?_
 refine jV 2110 413 942 116445 ?_
 refine jV 2693 412 950 118893 ?_
 refine jV 3281 411 959 121405 ?_
 refine jV 3872 410 968 123981 ?_
 refine jV 4466 409 977 126615 ?_
 refine jV 5064 408 986 129311 ?_
 refine jV 5664 407 996 132076 ?_
 refine jV 6268 406 1006 134904 ?_
 refine jV 6875 405 1016 137804 ?_
 refine jV 7486 404 1026 140778 ?_
 refine jV 8102 403 1037 143825 ?_
 refine jV 8721 402 1047 146954 ?_
 refine jV 9345 401 1059 150165 ?_
 refine jV 10384 399 1078 155702 ?_
 refine jV 11167 398 1092 159910 ?_
 refine jV 12280 396 1114 166169 ?_
 refine jV 13527 394 1139 173385 ?_
 refine jV 14840 392 1167 181262 ?_
 refine jV 16196 390 1196 189715 ?_
 refine jV 16500 387 1250 205320 ?_
 exact unZ
private lemma hW9:ulC 417301 503764 4140600000000000 178:=by
 refine jV 827 417 910 107445 ?_
 refine jV 1431 416 919 109802 ?_
 refine jV 2020 415 927 112153 ?_
 refine jV 2606 414 935 114531 ?_
 refine jV 3192 413 943 116956 ?_
 refine jV 3780 412 952 119432 ?_
 refine jV 4370 411 961 121965 ?_
 refine jV 4963 410 970 124554 ?_
 refine jV 5558 409 979 127208 ?_
 refine jV 6156 408 988 129922 ?_
 refine jV 6758 407 998 132701 ?_
 refine jV 7362 406 1008 135551 ?_
 refine jV 7971 405 1018 138467 ?_
 refine jV 8986 403 1035 143509 ?_
 refine jV 9745 402 1049 147314 ?_
 refine jV 10827 400 1068 152981 ?_
 refine jV 12035 398 1091 159494 ?_
 refine jV 13302 396 1116 166574 ?_
 refine jV 14606 394 1142 174138 ?_
 refine jV 15943 392 1170 182183 ?_
 refine jV 16500 389 1219 196389 ?_
 exact unZ
private lemma ic8:ulC 418786 500097 4140600000000000 178:=by
 refine jV 922 419 896 103430 ?_
 refine jV 1556 418 905 105819 ?_
 refine jV 2540 416 918 109672 ?_
 refine jV 3258 415 928 112512 ?_
 refine jV 4276 413 942 116718 ?_
 refine jV 5010 412 953 119788 ?_
 refine jV 6042 410 969 124295 ?_
 refine jV 7182 408 986 129422 ?_
 refine jV 8366 406 1006 134942 ?_
 refine jV 9576 404 1026 140785 ?_
 refine jV 10806 402 1047 146949 ?_
 refine jV 12055 400 1070 153445 ?_
 refine jV 13324 398 1094 160304 ?_
 refine jV 15036 395 1128 170038 ?_
 refine jV 16500 392 1171 182322 ?_
 exact unZ
lemma nrD {l c:ℕ} (a:178<=c) (d:c<=195) (s:36*l<=c):uvC l c 4140600000000000:=by
 refine⟨⟨_,?_,_,ekX,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(39514),5,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) fA3
 ·exact qg (by exact_mod_cast a) fA3
 ·exact qg (by exact_mod_cast a) fA3
 ·exact qg (by exact_mod_cast a) fA3
 ·exact qg (by exact_mod_cast a) fA3
 ·exact qg (by exact_mod_cast a) fA4
 ·exact qg (by exact_mod_cast a) fA4
 ·exact qg (by exact_mod_cast a) fA4
 ·exact qg (by exact_mod_cast a) fA4
 ·exact qg (by exact_mod_cast a) fA4
 ·exact qg (by exact_mod_cast a) hW9
 ·exact qg (by exact_mod_cast a) hW9
 ·exact qg (by exact_mod_cast a) hW9
 ·exact qg (by exact_mod_cast a) hW9
 ·exact qg (by exact_mod_cast a) ic8
 ·exact qg (by exact_mod_cast a) ic8
 ·exact qg (by exact_mod_cast a) ic8
private lemma bXy:ulC 464259 507734 12007200000000000 196:=by
 refine jV 4882 464 666 39125 ?_
 refine jV 10672 456 694 47439 ?_
 refine jV 16500 446 739 60268 ?_
 exact unZ
lemma nsz {l c:ℕ} (a:196<=c) (d:c<=213) (s:3*l<=c):uvC l c 12007200000000000:=by
 refine⟨⟨_,?_,_,bbY,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(-5959),71,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) bXy
 ·exact qg (by exact_mod_cast a) bXy
 ·exact qg (by exact_mod_cast a) bXy
 ·exact qg (by exact_mod_cast a) bXy
 ·exact qg (by exact_mod_cast a) bXy
 ·exact qg (by exact_mod_cast a) bXy
 ·exact qg (by exact_mod_cast a) bXy
 ·exact qg (by exact_mod_cast a) bXy
 ·exact qg (by exact_mod_cast a) bXy
 ·exact qg (by exact_mod_cast a) bXy
 ·exact qg (by exact_mod_cast a) bXy
 ·exact qg (by exact_mod_cast a) bXy
 ·exact qg (by exact_mod_cast a) bXy
 ·exact qg (by exact_mod_cast a) bXy
 ·exact qg (by exact_mod_cast a) bXy
 ·exact qg (by exact_mod_cast a) bXy
 ·exact qg (by exact_mod_cast a) bXy
private lemma hXv:ulC 425849 507644 5253150000000000 196:=by
 refine jV 2121 426 847 89568 ?_
 refine jV 3968 423 868 95586 ?_
 refine jV 6188 419 895 103341 ?_
 refine jV 8551 415 926 112176 ?_
 refine jV 10985 411 960 121966 ?_
 refine jV 13473 407 998 132751 ?_
 refine jV 16439 402 1046 146742 ?_
 refine jV 16500 397 1125 169138 ?_
 exact unZ
private lemma fDW:ulC 426962 507091 5253150000000000 196:=by
 refine jV 1855 427 843 88166 ?_
 refine jV 3610 424 862 93811 ?_
 refine jV 5401 421 883 99893 ?_
 refine jV 7210 418 906 106397 ?_
 refine jV 9436 414 936 114950 ?_
 refine jV 11829 410 970 124793 ?_
 refine jV 14313 406 1008 135778 ?_
 refine jV 16500 402 1053 148580 ?_
 exact unZ
private lemma ejW:ulC 430304 504482 5253150000000000 196:=by
 refine jV 1278 430 827 83861 ?_
 refine jV 2046 429 835 86157 ?_
 refine jV 3099 427 847 89455 ?_
 refine jV 4250 425 860 93176 ?_
 refine jV 5437 423 874 97146 ?_
 refine jV 6638 421 888 101319 ?_
 refine jV 7847 419 903 105678 ?_
 refine jV 9062 417 919 110233 ?_
 refine jV 10686 414 941 116628 ?_
 refine jV 12062 412 961 122233 ?_
 refine jV 13766 409 986 129584 ?_
 refine jV 15606 406 1016 137924 ?_
 refine jV 16500 403 1054 148755 ?_
 exact unZ
lemma nsA {l c:ℕ} (a:196<=c) (d:c<=213) (s:8*l<=c):uvC l c 5253150000000000:=by
 refine⟨⟨_,?_,_,fyA,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(27996),26,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) hXv
 ·exact qg (by exact_mod_cast a) hXv
 ·exact qg (by exact_mod_cast a) hXv
 ·exact qg (by exact_mod_cast a) hXv
 ·exact qg (by exact_mod_cast a) fDW
 ·exact qg (by exact_mod_cast a) fDW
 ·exact qg (by exact_mod_cast a) fDW
 ·exact qg (by exact_mod_cast a) fDW
 ·exact qg (by exact_mod_cast a) fDW
 ·exact qg (by exact_mod_cast a) ejW
 ·exact qg (by exact_mod_cast a) ejW
 ·exact qg (by exact_mod_cast a) ejW
 ·exact qg (by exact_mod_cast a) ejW
 ·exact qg (by exact_mod_cast a) ejW
 ·exact qg (by exact_mod_cast a) ejW
 ·exact qg (by exact_mod_cast a) ejW
 ·exact qg (by exact_mod_cast a) ejW
private lemma fA5:ulC 410553 507602 4022412000000000 196:=by
 refine jV 1549 411 951 119120 ?_
 refine jV 3177 408 976 126264 ?_
 refine jV 4914 405 1003 134280 ?_
 refine jV 6709 402 1034 143018 ?_
 refine jV 8548 399 1067 152488 ?_
 refine jV 10433 396 1102 162740 ?_
 refine jV 12792 392 1150 176474 ?_
 refine jV 15389 388 1206 192685 ?_
 refine jV 16500 383 1300 219864 ?_
 exact unZ
private lemma fA6:ulC 411863 506828 4022412000000000 196:=by
 refine jV 1344 412 944 117206 ?_
 refine jV 2509 410 962 122188 ?_
 refine jV 3686 408 980 127415 ?_
 refine jV 4875 406 999 132890 ?_
 refine jV 6078 404 1019 138637 ?_
 refine jV 7698 401 1047 146773 ?_
 refine jV 9078 399 1072 153951 ?_
 refine jV 10802 396 1105 163436 ?_
 refine jV 12682 393 1142 174304 ?_
 refine jV 14656 390 1184 186377 ?_
 refine jV 16500 386 1247 204253 ?_
 exact unZ
private lemma elL:ulC 414914 503764 4022412000000000 196:=by
 refine jV 909 415 924 111420 ?_
 refine jV 1534 414 933 113950 ?_
 refine jV 2131 413 942 116414 ?_
 refine jV 2720 412 950 118896 ?_
 refine jV 3308 411 959 121420 ?_
 refine jV 4287 409 974 125774 ?_
 refine jV 5013 408 985 129028 ?_
 refine jV 6050 406 1002 133884 ?_
 refine jV 6803 405 1014 137451 ?_
 refine jV 7862 403 1033 142692 ?_
 refine jV 9037 401 1053 148679 ?_
 refine jV 10264 399 1076 155160 ?_
 refine jV 11523 397 1100 162054 ?_
 refine jV 12809 395 1125 169366 ?_
 refine jV 14548 392 1161 179769 ?_
 refine jV 16490 389 1204 191981 ?_
 refine jV 16500 386 1268 210564 ?_
 exact unZ
lemma nrE {l c:ℕ} (a:196<=c) (d:c<=213) (s:36*l<=c):uvC l c 4022412000000000:=by
 refine⟨⟨_,?_,_,ekX,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(43386),5,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) fA5
 ·exact qg (by exact_mod_cast a) fA5
 ·exact qg (by exact_mod_cast a) fA5
 ·exact qg (by exact_mod_cast a) fA5
 ·exact qg (by exact_mod_cast a) fA5
 ·exact qg (by exact_mod_cast a) fA6
 ·exact qg (by exact_mod_cast a) fA6
 ·exact qg (by exact_mod_cast a) fA6
 ·exact qg (by exact_mod_cast a) fA6
 ·exact qg (by exact_mod_cast a) fA6
 ·exact qg (by exact_mod_cast a) elL
 ·exact qg (by exact_mod_cast a) elL
 ·exact qg (by exact_mod_cast a) elL
 ·exact qg (by exact_mod_cast a) elL
 ·exact qg (by exact_mod_cast a) elL
 ·exact qg (by exact_mod_cast a) elL
 ·exact qg (by exact_mod_cast a) elL
private lemma bXz:ulC 464427 507738 12000000000000000 214:=by
 refine jV 4382 465 664 38487 ?_
 refine jV 9982 457 690 46402 ?_
 refine jV 16500 447 732 58332 ?_
 exact unZ
lemma nsB {l c:ℕ} (a:214<=c) (d:c<=221) (s:3*l<=c):uvC l c 12000000000000000:=by
 refine⟨⟨_,?_,_,bbY,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(-6127),73,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) bXz
 ·exact qg (by exact_mod_cast a) bXz
 ·exact qg (by exact_mod_cast a) bXz
 ·exact qg (by exact_mod_cast a) bXz
 ·exact qg (by exact_mod_cast a) bXz
 ·exact qg (by exact_mod_cast a) bXz
 ·exact qg (by exact_mod_cast a) bXz
 ·exact qg (by exact_mod_cast a) bXz
 ·exact qg (by exact_mod_cast a) bXz
 ·exact qg (by exact_mod_cast a) bXz
 ·exact qg (by exact_mod_cast a) bXz
 ·exact qg (by exact_mod_cast a) bXz
 ·exact qg (by exact_mod_cast a) bXz
 ·exact qg (by exact_mod_cast a) bXz
 ·exact qg (by exact_mod_cast a) bXz
 ·exact qg (by exact_mod_cast a) bXz
 ·exact qg (by exact_mod_cast a) bXz
private lemma bXA:ulC 427893 507646 5250000000000000 214:=by
 refine jV 1324 428 839 87076 ?_
 refine jV 2495 426 852 90763 ?_
 refine jV 3688 424 865 94660 ?_
 refine jV 4889 422 879 98735 ?_
 refine jV 6096 420 894 102986 ?_
 refine jV 7706 417 915 108950 ?_
 refine jV 9065 415 933 114161 ?_
 refine jV 10746 412 957 120983 ?_
 refine jV 12556 409 983 128696 ?_
 refine jV 14430 406 1013 137135 ?_
 refine jV 16500 402 1054 148851 ?_
 exact unZ
lemma nsC {l c:ℕ} (a:214<=c) (d:c<=221) (s:8*l<=c):uvC l c 5250000000000000:=by
 refine⟨⟨_,?_,_,fyA,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(30407),27,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) bXA
 ·exact qg (by exact_mod_cast a) bXA
 ·exact qg (by exact_mod_cast a) bXA
 ·exact qg (by exact_mod_cast a) bXA
 ·exact qg (by exact_mod_cast a) bXA
 ·exact qg (by exact_mod_cast a) bXA
 ·exact qg (by exact_mod_cast a) bXA
 ·exact qg (by exact_mod_cast a) bXA
 ·exact qg (by exact_mod_cast a) bXA
 ·exact qg (by exact_mod_cast a) bXA
 ·exact qg (by exact_mod_cast a) bXA
 ·exact qg (by exact_mod_cast a) bXA
 ·exact qg (by exact_mod_cast a) bXA
 ·exact qg (by exact_mod_cast a) bXA
 ·exact qg (by exact_mod_cast a) bXA
 ·exact qg (by exact_mod_cast a) bXA
 ·exact qg (by exact_mod_cast a) bXA
private lemma bXa:ulC 410883 507604 3850530000000000 214:=by
 refine jV 500 411 956 120534 ?_
 refine jV 984 410 963 122664 ?_
 refine jV 1147 410 966 123349 ?_
 refine jV 1590 409 973 125352 ?_
 refine jV 1740 409 975 125993 ?_
 refine jV 2180 408 982 128022 ?_
 refine jV 2719 407 991 130519 ?_
 refine jV 3294 406 1000 133223 ?_
 refine jV 3884 405 1010 136041 ?_
 refine jV 4481 404 1020 138946 ?_
 refine jV 5083 403 1030 141930 ?_
 refine jV 5690 402 1041 144994 ?_
 refine jV 6302 401 1052 148137 ?_
 refine jV 6917 400 1063 151363 ?_
 refine jV 7537 399 1074 154675 ?_
 refine jV 8163 398 1086 158076 ?_
 refine jV 8794 397 1098 161577 ?_
 refine jV 9430 396 1111 165174 ?_
 refine jV 10489 394 1132 171370 ?_
 refine jV 11292 393 1149 176112 ?_
 refine jV 12434 391 1173 183159 ?_
 refine jV 13716 389 1201 191324 ?_
 refine jV 15071 387 1233 200269 ?_
 refine jV 16500 384 1281 214211 ?_
 exact unZ
lemma nrF {l c:ℕ} (a:214<=c) (d:c<=221) (s:36*l<=c):uvC l c 3850530000000000:=by
 refine⟨⟨_,?_,_,iBR,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(47417),6,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) bXa
 ·exact qg (by exact_mod_cast a) bXa
 ·exact qg (by exact_mod_cast a) bXa
 ·exact qg (by exact_mod_cast a) bXa
 ·exact qg (by exact_mod_cast a) bXa
 ·exact qg (by exact_mod_cast a) bXa
 ·exact qg (by exact_mod_cast a) bXa
 ·exact qg (by exact_mod_cast a) bXa
 ·exact qg (by exact_mod_cast a) bXa
 ·exact qg (by exact_mod_cast a) bXa
 ·exact qg (by exact_mod_cast a) bXa
 ·exact qg (by exact_mod_cast a) bXa
 ·exact qg (by exact_mod_cast a) bXa
 ·exact qg (by exact_mod_cast a) bXa
 ·exact qg (by exact_mod_cast a) bXa
 ·exact qg (by exact_mod_cast a) bXa
 ·exact qg (by exact_mod_cast a) bXa
private lemma bXB:ulC 464595 507742 12015600000000000 222:=by
 refine jV 4413 465 664 38474 ?_
 refine jV 10024 457 690 46402 ?_
 refine jV 16500 447 732 58375 ?_
 exact unZ
lemma nsD {l c:ℕ} (a:222<=c) (d:c<=226) (s:3*l<=c):uvC l c 12015600000000000:=by
 refine⟨⟨_,?_,_,bbY,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(-6295),75,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) bXB
 ·exact qg (by exact_mod_cast a) bXB
 ·exact qg (by exact_mod_cast a) bXB
 ·exact qg (by exact_mod_cast a) bXB
 ·exact qg (by exact_mod_cast a) bXB
 ·exact qg (by exact_mod_cast a) bXB
 ·exact qg (by exact_mod_cast a) bXB
 ·exact qg (by exact_mod_cast a) bXB
 ·exact qg (by exact_mod_cast a) bXB
 ·exact qg (by exact_mod_cast a) bXB
 ·exact qg (by exact_mod_cast a) bXB
 ·exact qg (by exact_mod_cast a) bXB
 ·exact qg (by exact_mod_cast a) bXB
 ·exact qg (by exact_mod_cast a) bXB
 ·exact qg (by exact_mod_cast a) bXB
 ·exact qg (by exact_mod_cast a) bXB
 ·exact qg (by exact_mod_cast a) bXB
private lemma bXC:ulC 426767 507648 5256825000000000 222:=by
 refine jV 1751 427 843 88308 ?_
 refine jV 3462 424 862 93817 ?_
 refine jV 5238 421 883 99851 ?_
 refine jV 7042 418 906 106332 ?_
 refine jV 8865 415 930 113257 ?_
 refine jV 11112 411 961 122384 ?_
 refine jV 13536 407 998 132920 ?_
 refine jV 16061 403 1039 144726 ?_
 refine jV 16500 398 1110 164900 ?_
 exact unZ
lemma nsE {l c:ℕ} (a:222<=c) (d:c<=226) (s:8*l<=c):uvC l c 5256825000000000:=by
 refine⟨⟨_,?_,_,fyA,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(31533),28,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) bXC
 ·exact qg (by exact_mod_cast a) bXC
 ·exact qg (by exact_mod_cast a) bXC
 ·exact qg (by exact_mod_cast a) bXC
 ·exact qg (by exact_mod_cast a) bXC
 ·exact qg (by exact_mod_cast a) bXC
 ·exact qg (by exact_mod_cast a) bXC
 ·exact qg (by exact_mod_cast a) bXC
 ·exact qg (by exact_mod_cast a) bXC
 ·exact qg (by exact_mod_cast a) bXC
 ·exact qg (by exact_mod_cast a) bXC
 ·exact qg (by exact_mod_cast a) bXC
 ·exact qg (by exact_mod_cast a) bXC
 ·exact qg (by exact_mod_cast a) bXC
 ·exact qg (by exact_mod_cast a) bXC
 ·exact qg (by exact_mod_cast a) bXC
 ·exact qg (by exact_mod_cast a) bXC
private lemma fA7:ulC 405070 507604 3747865900000000 222:=by
 refine jV 2177 405 997 132243 ?_
 refine jV 4024 402 1028 141208 ?_
 refine jV 6260 398 1068 152834 ?_
 refine jV 8678 394 1114 166303 ?_
 refine jV 11222 390 1167 181547 ?_
 refine jV 14326 385 1238 201817 ?_
 refine jV 16500 380 1335 229840 ?_
 exact unZ
private lemma fA8:ulC 406380 506830 3747865900000000 222:=by
 refine jV 1970 406 989 130110 ?_
 refine jV 3740 403 1019 138588 ?_
 refine jV 5540 400 1050 147698 ?_
 refine jV 7376 397 1084 157529 ?_
 refine jV 9257 394 1121 168171 ?_
 refine jV 11613 390 1171 182445 ?_
 refine jV 14212 386 1229 199325 ?_
 refine jV 16500 381 1317 224650 ?_
 exact unZ
private lemma elM:ulC 409431 503766 3747865900000000 222:=by
 refine jV 1145 410 961 121926 ?_
 refine jV 2229 408 978 126796 ?_
 refine jV 3374 406 996 132114 ?_
 refine jV 4548 404 1016 137764 ?_
 refine jV 5742 402 1036 143723 ?_
 refine jV 6953 400 1058 149999 ?_
 refine jV 8590 397 1089 158908 ?_
 refine jV 10404 394 1125 169273 ?_
 refine jV 12316 391 1165 180810 ?_
 refine jV 14307 388 1209 193513 ?_
 refine jV 16500 384 1272 211499 ?_
 exact unZ
lemma nrG {l c:ℕ} (a:222<=c) (d:c<=226) (s:36*l<=c):uvC l c 3747865900000000:=by
 refine⟨⟨_,?_,_,ekX,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(48869),6,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) fA7
 ·exact qg (by exact_mod_cast a) fA7
 ·exact qg (by exact_mod_cast a) fA7
 ·exact qg (by exact_mod_cast a) fA7
 ·exact qg (by exact_mod_cast a) fA7
 ·exact qg (by exact_mod_cast a) fA8
 ·exact qg (by exact_mod_cast a) fA8
 ·exact qg (by exact_mod_cast a) fA8
 ·exact qg (by exact_mod_cast a) fA8
 ·exact qg (by exact_mod_cast a) fA8
 ·exact qg (by exact_mod_cast a) elM
 ·exact qg (by exact_mod_cast a) elM
 ·exact qg (by exact_mod_cast a) elM
 ·exact qg (by exact_mod_cast a) elM
 ·exact qg (by exact_mod_cast a) elM
 ·exact qg (by exact_mod_cast a) elM
 ·exact qg (by exact_mod_cast a) elM
private lemma bXD:ulC 464847 507748 12000000000000000 227:=by
 refine jV 4386 465 664 38495 ?_
 refine jV 9982 457 691 46406 ?_
 refine jV 16500 447 732 58332 ?_
 exact unZ
lemma nsF {l c:ℕ} (a:227<=c) (d:c<=235) (s:3*l<=c):uvC l c 12000000000000000:=by
 refine⟨⟨_,?_,_,bbY,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(-6547),78,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) bXD
 ·exact qg (by exact_mod_cast a) bXD
 ·exact qg (by exact_mod_cast a) bXD
 ·exact qg (by exact_mod_cast a) bXD
 ·exact qg (by exact_mod_cast a) bXD
 ·exact qg (by exact_mod_cast a) bXD
 ·exact qg (by exact_mod_cast a) bXD
 ·exact qg (by exact_mod_cast a) bXD
 ·exact qg (by exact_mod_cast a) bXD
 ·exact qg (by exact_mod_cast a) bXD
 ·exact qg (by exact_mod_cast a) bXD
 ·exact qg (by exact_mod_cast a) bXD
 ·exact qg (by exact_mod_cast a) bXD
 ·exact qg (by exact_mod_cast a) bXD
 ·exact qg (by exact_mod_cast a) bXD
 ·exact qg (by exact_mod_cast a) bXD
 ·exact qg (by exact_mod_cast a) bXD
private lemma bXE:ulC 426041 507650 5250000000000000 227:=by
 refine jV 2116 426 848 89617 ?_
 refine jV 3951 423 868 95597 ?_
 refine jV 6167 419 895 103337 ?_
 refine jV 8528 415 926 112169 ?_
 refine jV 10960 411 960 121958 ?_
 refine jV 13448 407 998 132738 ?_
 refine jV 16414 402 1046 146727 ?_
 refine jV 16500 397 1124 169069 ?_
 exact unZ
lemma nsG {l c:ℕ} (a:227<=c) (d:c<=235) (s:8*l<=c):uvC l c 5250000000000000:=by
 refine⟨⟨_,?_,_,fyA,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(32259),29,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) bXE
 ·exact qg (by exact_mod_cast a) bXE
 ·exact qg (by exact_mod_cast a) bXE
 ·exact qg (by exact_mod_cast a) bXE
 ·exact qg (by exact_mod_cast a) bXE
 ·exact qg (by exact_mod_cast a) bXE
 ·exact qg (by exact_mod_cast a) bXE
 ·exact qg (by exact_mod_cast a) bXE
 ·exact qg (by exact_mod_cast a) bXE
 ·exact qg (by exact_mod_cast a) bXE
 ·exact qg (by exact_mod_cast a) bXE
 ·exact qg (by exact_mod_cast a) bXE
 ·exact qg (by exact_mod_cast a) bXE
 ·exact qg (by exact_mod_cast a) bXE
 ·exact qg (by exact_mod_cast a) bXE
 ·exact qg (by exact_mod_cast a) bXE
 ·exact qg (by exact_mod_cast a) bXE
private lemma fA9:ulC 403860 507604 3581000000000000 227:=by
 refine jV 1463 404 1009 135781 ?_
 refine jV 2667 402 1030 141747 ?_
 refine jV 3870 400 1051 147943 ?_
 refine jV 5486 397 1081 156693 ?_
 refine jV 7274 394 1116 166838 ?_
 refine jV 9155 391 1155 178112 ?_
 refine jV 11109 388 1198 190507 ?_
 refine jV 13578 384 1257 207272 ?_
 refine jV 16328 380 1326 227356 ?_
 refine jV 16500 375 1456 264968 ?_
 exact unZ
private lemma fBa:ulC 405170 506830 3581000000000000 227:=by
 refine jV 1257 405 1001 133585 ?_
 refine jV 2387 403 1020 139117 ?_
 refine jV 3560 401 1041 145064 ?_
 refine jV 4758 399 1063 151365 ?_
 refine jV 5978 397 1086 158017 ?_
 refine jV 7219 395 1110 165041 ?_
 refine jV 8483 393 1136 172470 ?_
 refine jV 10192 390 1172 183046 ?_
 refine jV 12102 387 1215 195445 ?_
 refine jV 14132 384 1264 209394 ?_
 refine jV 16500 380 1332 229060 ?_
 exact unZ
private lemma elN:ulC 408221 503766 3581000000000000 227:=by
 refine jV 822 408 978 126973 ?_
 refine jV 1408 407 988 129688 ?_
 refine jV 1992 406 997 132451 ?_
 refine jV 2578 405 1007 135271 ?_
 refine jV 3168 404 1017 138159 ?_
 refine jV 3761 403 1027 141118 ?_
 refine jV 4358 402 1038 144152 ?_
 refine jV 4958 401 1049 147266 ?_
 refine jV 5563 400 1060 150455 ?_
 refine jV 6172 399 1071 153736 ?_
 refine jV 6787 398 1083 157098 ?_
 refine jV 7406 397 1095 160560 ?_
 refine jV 8440 395 1115 166535 ?_
 refine jV 9219 394 1131 171079 ?_
 refine jV 10330 392 1154 177851 ?_
 refine jV 11576 390 1182 185679 ?_
 refine jV 12890 388 1211 194237 ?_
 refine jV 14250 386 1243 203446 ?_
 refine jV 16100 383 1289 216640 ?_
 refine jV 16500 380 1359 236915 ?_
 exact unZ
lemma nrH {l c:ℕ} (a:227<=c) (d:c<=235) (s:36*l<=c):uvC l c 3581000000000000:=by
 refine⟨⟨_,?_,_,iBS,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro b
 refine⟨(50079),6,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact qg (by exact_mod_cast a) fA9
 ·exact qg (by exact_mod_cast a) fA9
 ·exact qg (by exact_mod_cast a) fA9
 ·exact qg (by exact_mod_cast a) fA9
 ·exact qg (by exact_mod_cast a) fA9
 ·exact qg (by exact_mod_cast a) fBa
 ·exact qg (by exact_mod_cast a) fBa
 ·exact qg (by exact_mod_cast a) fBa
 ·exact qg (by exact_mod_cast a) fBa
 ·exact qg (by exact_mod_cast a) fBa
 ·exact qg (by exact_mod_cast a) elN
 ·exact qg (by exact_mod_cast a) elN
 ·exact qg (by exact_mod_cast a) elN
 ·exact qg (by exact_mod_cast a) elN
 ·exact qg (by exact_mod_cast a) elN
 ·exact qg (by exact_mod_cast a) elN
 ·exact qg (by exact_mod_cast a) elN
