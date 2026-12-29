import ProximityPrize.SubmissionBinaryLower.AuxBill70
import ProximityPrize.SubmissionBinaryLower.FourthColorCount48
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ucP ucB
open uu7 ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "jK" =>(algebraMap K L)
local notation "ext" =>(extend jK)
noncomputable section
theorem uAkK (t:K[X]) (tn:t≠0) (V:Finset L):
 (∑ x∈V,25*max (2*ord x (ext (planeMap t))-2) 0)<=(ukG t:ℤ):=by
 let p:=t.map jK
 have pn:p≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr tn
 let S:=p.roots.toFinset
 have one (x:L):25*max (2*ord x (ext (planeMap t))-2) 0=
     50*((p.rootMultiplicity x:ℤ)-if x∈S then 1 else 0):=by
  rw[ucj]
  change 25*max (2*(p.rootMultiplicity x:ℤ)-2) 0=_
  simp only[S,Multiset.mem_toFinset,Polynomial.mem_roots pn,<-rootMultiplicity_pos pn]
  split<;>omega
 simp_rw[one]
 rw[<-Finset.mul_sum]
 have sub:(∑x∈V,((p.rootMultiplicity x:ℤ)-if x∈S then 1 else 0))<=
     ∑x∈S,((p.rootMultiplicity x:ℤ)-if x∈S then 1 else 0):=by
  apply le_trans (b:=∑x∈V∪S,((p.rootMultiplicity x:ℤ)-if x∈S then 1 else 0))
  ·apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
   intro x hx _
   simp only[S,Multiset.mem_toFinset,Polynomial.mem_roots pn,<-rootMultiplicity_pos pn]
   split<;>omega
  apply le_of_eq
  symm
  apply Finset.sum_subset (Finset.subset_union_right)
  intro x hx hn
  simp only[S,Multiset.mem_toFinset,Polynomial.mem_roots pn,<-rootMultiplicity_pos pn] at hn ⊢
  split<;>omega
 have s:(∑x∈S,p.rootMultiplicity x)=t.natDegree:=by
  simp only[<-count_roots,S,Multiset.toFinset_sum_count_eq,<-(IsAlgClosed.splits p).natDegree_eq_card_roots]
  exact natDegree_map _
 have value:(∑x∈S,((p.rootMultiplicity x:ℤ)-if x∈S then 1 else 0))=(t.natDegree:ℤ)-S.card:=by
  rw[Finset.sum_sub_distrib,<-Nat.cast_sum,s]
  simp[Finset.sum_ite_mem]
 rw[value] at sub
 change _<=(↑(50*(t.natDegree-S.card):ℕ):ℤ)
 omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucD ube ubw N47 ucD.uc3 ubr
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
namespace ugW
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "jK" =>(algebraMap K L)
variable {D:ubN} {t:K[X]}
theorem uBVz (ct:ChartNative47 D) (tp:uh7 D t):
    ukG t<=50*udI.Ledger.zbu D t:=by
 let r:=EuclideanDomain.gcd t (D.gj 0)
 have rt:r∣t:=EuclideanDomain.gcd_dvd_left _ _
 have rc:r∣D.gj 0:=EuclideanDomain.gcd_dvd_right _ _
 obtain ⟨m2,m1,a,b,ea,eb,_⟩:=tp.charges
 have sep:r.Separable:=by
  apply (zcop _ _).mpr
  intro x
  by_cases h:zmap x r=0
  ·right
   have van {p:K[X]} (rp:r∣p):zmap x p=0:=by obtain ⟨w,rfl⟩:=rp;rw[map_mul,h,zero_mul]
   have ht:=van rt
   have n:zmap x (D.gj 0).derivative≠0:=by
    refine Fgc ct x ?_ ?_ (van rc) ?_ ?_ (van (rt.trans m1))
     (van (rt.trans ((dvd_pow_self _ (by decide:3≠0)).trans m2)))
    ·rw[ea,map_mul,map_pow,ht];simp
    ·rw[eb,map_mul,map_pow,ht];simp
    ·rw[ea,derivative_mul,ufG,zero_mul,zero_add,map_mul,map_pow,ht];simp
    ·rw[eb,derivative_mul,uc9,zero_mul,zero_add,map_mul,map_pow,ht];simp
   obtain ⟨c,hc⟩:=rc
   rw[hc,derivative_mul,map_add,map_mul,map_mul,h,zero_mul,add_zero] at n
   exact left_ne_zero_of_mul n
  exact .inl h
 have sub:(r.map jK).roots.toFinset⊆(t.map jK).roots.toFinset:=by
  intro x hx
  obtain ⟨q,hq⟩:=rt
  have rn:r≠0:=ne_zero_of_dvd_ne_zero tp.tn ⟨q,hq⟩
  rw[Multiset.mem_toFinset,mem_roots ((Polynomial.map_ne_zero_iff (jK).injective).mpr rn),IsRoot.def] at hx
  rw[Multiset.mem_toFinset,mem_roots ((Polynomial.map_ne_zero_iff (jK).injective).mpr tp.tn),IsRoot.def,
   hq,Polynomial.map_mul,eval_mul,hx,zero_mul]
 have bd:=Finset.card_le_card sub
 rw[Multiset.toFinset_card_of_nodup (nodup_roots sep.map),
   <-(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map] at bd
 change 50*(t.natDegree-(t.map jK).roots.toFinset.card)<=50*(t.natDegree-r.natDegree)
 omega
end ugW
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "jK" =>(algebraMap K L)
theorem Fbw {g t:K[X]} (sep:g.Separable) (gt:g∣t) (tn:t≠0):
   50*g.natDegree+ukG t<=50*t.natDegree:=by
 have sub:(g.map jK).roots.toFinset⊆(t.map jK).roots.toFinset:=by
  intro x hx
  have gn:g≠0:=ne_zero_of_dvd_ne_zero tn gt
  obtain ⟨q,hq⟩:=gt
  rw[Multiset.mem_toFinset,mem_roots ((Polynomial.map_ne_zero_iff (jK).injective).mpr gn),IsRoot.def] at hx
  rw[Multiset.mem_toFinset,mem_roots ((Polynomial.map_ne_zero_iff (jK).injective).mpr tn),IsRoot.def,
   hq,Polynomial.map_mul,eval_mul,hx,zero_mul]
 have bd:=Finset.card_le_card sub
 rw[Multiset.toFinset_card_of_nodup (nodup_roots sep.map),
   <-(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map] at bd
 have gd:=natDegree_le_of_dvd gt tn
 unfold ukG
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
section ProofsGapSignal63
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open ubY ubY.ubN ubl udD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
local notation "I" =>BinaryIRSProfile.Index
noncomputable def u0P (D:ubN):=
 min D.n0 ((317461 + 2*D.n3 - (D.W_F + 1 - 5*wY))/4)
theorem uAe6 (D:ubN):u0P D <= D.n0:=min_le_left _ _
theorem uCHw (D:ubN):
  u0P D=0\/4*u0P D + (D.W_F + 1 - 5*wY) <= 317461 + 2*D.n3:=by
 unfold u0P
 omega
def uzw (D:ubN) (F:Finset I):Prop:=
 1476820<=(F \ (Finset.univ.filter fun i=>D.k i=0)).card+u0P D/\
 ∃A:Finset I,1476820<=A.card/\G_val D.W_F D.k A<81301/\
  ∀i∈A,D.k i≠0->i∈F
theorem uAe8 (D:ubN) (A F:Finset I)
  (many:1476820<=A.card)
  (gap:G_val D.W_F D.k A<81301)
  (covers:∀i∈A,D.k i≠0->i∈F):
  uzw D F:=by
 refine ⟨?_,A,many,gap,covers⟩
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
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
  exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨covers i hi h,fun g=>h (Finset.mem_filter.mp g).2⟩)
 have n:=many.trans ((Finset.card_le_card whole).trans (Finset.card_union_le _ _))
 change (D.W_F:ℤ)-((1048574:ℕ):ℤ)-((A₁.card+3*A₂.card+5*A₃.card:ℕ):ℤ)+(A₀.card:ℤ)<81301 at gap
 change 1476820<=(F\Z₀).card + min D.n0 ((317461 + 2*D.n3 - (D.W_F+1-5*1048575))/4)
 have hw:D.W_F+1>=5*1048575:=D.hWF_lo
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end ProofsGapSignal63
section ProofsUnitTickets72x0
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
private theorem uDza:ulC 458037 505127 0x2aa1efb94e0000 0:=by
 refine udZ 2097152 8000 459 432397 527394 4590000 673 41565 267458 (by decide +kernel) ?_
 refine udZ 2089151 16500 444 428147 550550 4383993 736 59563 263230 (by decide +kernel) ?_
 exact unZ
private theorem uDzb:ulC 459207 503037 0x2aa1efb94e0000 0:=by
 refine udZ 2097152 7957 460 432418 525188 4600000 669 40510 267484 (by decide +kernel) ?_
 refine udZ 2089194 16500 445 428147 548461 4394294 731 58218 263225 (by decide +kernel) ?_
 exact unZ
private theorem uDzc:ulC 460422 500673 0x2aa1efb94e0000 0:=by
 refine udZ 2097152 7971 461 432411 522863 4610000 666 39647 267475 (by decide +kernel) ?_
 refine udZ 2089180 16500 447 428147 546099 4414196 722 55771 263227 (by decide +kernel) ?_
 exact unZ
private theorem uDzcr:ulC 461602 498218 0x2aa1efb94e0000 0:=by
 refine udZ 2097152 8001 462 432396 520491 4620000 662 38594 267457 (by decide +kernel) ?_
 refine udZ 2089150 16500 448 428147 543645 4423986 718 54661 263230 (by decide +kernel) ?_
 exact unZ
theorem uDzV {l c:ℕ} (lo:0<=c) (hi:c<=118) (s:3*l<=c):uvC l c 0x2aa1efb94e0000:=by
 refine ⟨⟨_,?_,_,qVp,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-3302),39,by omega,by omega,?_,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDza
 ·exact una (by exact_mod_cast lo) uDzb
 ·exact una (by exact_mod_cast lo) uDzc
 ·exact una (by exact_mod_cast lo) uDzcr
private theorem uDzd:ulC 454735 505077 8000000000000000 0:=by
 refine udZ 2097152 471 455 436161 506816 4550000 709 50639 272135 (by decide +kernel) ?_
 refine udZ 2096680 1115 454 435839 508571 4536696 713 51788 271794 (by decide +kernel) ?_
 refine udZ 2096036 1824 453 435485 510503 4522188 717 52976 271436 (by decide +kernel) ?_
 refine udZ 2095327 2555 452 435119 512494 4507225 721 54183 271072 (by decide +kernel) ?_
 refine udZ 2094596 3292 451 434751 514502 4492108 726 55600 270708 (by decide +kernel) ?_
 refine udZ 2093859 4475 449 434159 517725 4466949 733 57698 270066 (by decide +kernel) ?_
 refine udZ 2092676 5823 447 433485 521398 4438668 742 60311 269381 (by decide +kernel) ?_
 refine udZ 2091328 7226 445 432784 525221 4409232 752 63186 268683 (by decide +kernel) ?_
 refine udZ 2089925 9079 442 431857 530269 4369411 766 67204 267713 (by decide +kernel) ?_
 refine udZ 2088072 11092 439 430851 535753 4326440 782 71787 266704 (by decide +kernel) ?_
 refine udZ 2086059 13588 435 429603 542553 4272349 803 77813 265417 (by decide +kernel) ?_
 refine udZ 2083563 16256 431 428269 549822 4214877 827 84692 264087 (by decide +kernel) ?_
 refine udZ 2080895 16500 426 428147 550482 4146201 870 96751 264275 (by decide +kernel) ?_
 exact unZ
private theorem uDze:ulC 455905 502987 8000000000000000 0:=by
 refine udZ 2097152 493 456 436150 504787 4560000 705 49530 272121 (by decide +kernel) ?_
 refine udZ 2096658 690 456 436052 505324 4556542 706 49825 272063 (by decide +kernel) ?_
 refine udZ 2096461 1227 455 435783 506787 4545163 709 50718 271753 (by decide +kernel) ?_
 refine udZ 2095924 1896 454 435449 508610 4531404 713 51880 271406 (by decide +kernel) ?_
 refine udZ 2095255 2614 453 435090 510566 4516721 717 53073 271045 (by decide +kernel) ?_
 refine udZ 2094537 3348 452 434723 512566 4501695 722 54482 270681 (by decide +kernel) ?_
 refine udZ 2093803 4534 450 434130 515797 4476557 729 56571 270037 (by decide +kernel) ?_
 refine udZ 2092617 5887 448 433453 519483 4448255 738 59173 269348 (by decide +kernel) ?_
 refine udZ 2091264 7296 446 432749 523322 4418784 748 62037 268648 (by decide +kernel) ?_
 refine udZ 2089855 9155 443 431819 528387 4378921 761 65836 267675 (by decide +kernel) ?_
 refine udZ 2087996 11173 440 430810 533885 4335908 777 70400 266662 (by decide +kernel) ?_
 refine udZ 2085978 13674 436 429560 540699 4281782 797 76195 265374 (by decide +kernel) ?_
 refine udZ 2083477 16345 432 428224 547976 4224275 821 83043 264042 (by decide +kernel) ?_
 refine udZ 2080806 16500 427 428147 548393 4155578 864 95066 264286 (by decide +kernel) ?_
 exact unZ
private theorem uDzf:ulC 457120 500623 8000000000000000 0:=by
 refine udZ 2097152 113 458 436340 501390 4580000 698 47573 272358 (by decide +kernel) ?_
 refine udZ 2097038 622 457 436086 502776 4569202 701 48442 272056 (by decide +kernel) ?_
 refine udZ 2096529 1286 456 435754 504585 4555639 705 49589 271708 (by decide +kernel) ?_
 refine udZ 2095865 2008 455 435393 506552 4540991 709 50771 271344 (by decide +kernel) ?_
 refine udZ 2095143 2750 454 435022 508574 4525937 713 51969 270975 (by decide +kernel) ?_
 refine udZ 2094401 3496 453 434649 510607 4510743 718 53377 270606 (by decide +kernel) ?_
 refine udZ 2093655 4690 451 434052 513859 4485521 725 55459 269959 (by decide +kernel) ?_
 refine udZ 2092461 6051 449 433371 517568 4457163 734 58052 269267 (by decide +kernel) ?_
 refine udZ 2091100 7466 447 432664 521423 4427636 743 60704 268563 (by decide +kernel) ?_
 refine udZ 2089685 9332 444 431731 526507 4387731 757 64690 267587 (by decide +kernel) ?_
 refine udZ 2087819 11356 441 430719 532021 4344669 772 69032 266572 (by decide +kernel) ?_
 refine udZ 2085795 13862 437 429466 538848 4290501 792 74803 265281 (by decide +kernel) ?_
 refine udZ 2083289 16500 433 428147 546035 4232959 816 81631 263971 (by decide +kernel) ?_
 exact unZ
private theorem uDzfr:ulC 458300 498168 8000000000000000 0:=by
 refine udZ 2097152 211 459 436291 499203 4590000 694 46470 272297 (by decide +kernel) ?_
 refine udZ 2096940 761 458 436016 500701 4578516 697 47354 271981 (by decide +kernel) ?_
 refine udZ 2096390 1444 457 435675 502562 4564666 701 48504 271627 (by decide +kernel) ?_
 refine udZ 2095707 2178 456 435308 504562 4549885 705 49684 271258 (by decide +kernel) ?_
 refine udZ 2094973 2928 455 434933 506605 4534747 709 50879 270886 (by decide +kernel) ?_
 refine udZ 2094223 3680 454 434557 508654 4519497 714 52283 270515 (by decide +kernel) ?_
 refine udZ 2093471 4881 452 433956 511926 4494233 721 54357 269864 (by decide +kernel) ?_
 refine udZ 2092270 6248 450 433273 515651 4465826 730 56941 269169 (by decide +kernel) ?_
 refine udZ 2090903 7669 448 432562 519522 4436257 739 59582 268462 (by decide +kernel) ?_
 refine udZ 2089482 9542 445 431626 524625 4396310 752 63351 267483 (by decide +kernel) ?_
 refine udZ 2087609 11572 442 430611 530156 4353199 767 67675 266466 (by decide +kernel) ?_
 refine udZ 2085579 14084 438 429355 536999 4298989 787 73422 265171 (by decide +kernel) ?_
 refine udZ 2083067 16500 433 428147 543580 4231405 817 81910 263999 (by decide +kernel) ?_
 exact unZ
theorem uAnC {l c:ℕ} (lo:0<=c) (hi:c<=118) (s:8*l<=c):uvC l c 8000000000000000:=by
 refine ⟨⟨_,?_,_,uBPJ,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(0),14,by omega,by omega,?_,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDzd
 ·exact una (by exact_mod_cast lo) uDze
 ·exact una (by exact_mod_cast lo) uDzf
 ·exact una (by exact_mod_cast lo) uDzfr
private theorem uDzX:ulC 454735 505055 8000000000000000 0:=by
 refine udZ 2097152 476 455 436159 506808 4550000 709 50638 272132 (by decide +kernel) ?_
 refine udZ 2096675 1122 454 435836 508568 4536661 713 51789 271791 (by decide +kernel) ?_
 refine udZ 2096029 1832 453 435481 510503 4522139 717 52977 271432 (by decide +kernel) ?_
 refine udZ 2095319 2564 452 435115 512497 4507169 721 54184 271068 (by decide +kernel) ?_
 refine udZ 2094587 3300 451 434747 514502 4492045 726 55601 270704 (by decide +kernel) ?_
 refine udZ 2093851 4483 449 434155 517725 4466893 733 57699 270062 (by decide +kernel) ?_
 refine udZ 2092668 5831 447 433481 521398 4438612 743 60515 269377 (by decide +kernel) ?_
 refine udZ 2091320 7234 445 432780 525220 4409176 752 63187 268679 (by decide +kernel) ?_
 refine udZ 2089917 9087 442 431853 530269 4369355 766 67205 267709 (by decide +kernel) ?_
 refine udZ 2088064 11100 439 430847 535753 4326384 782 71788 266700 (by decide +kernel) ?_
 refine udZ 2086051 13596 435 429599 542553 4272293 803 77814 265413 (by decide +kernel) ?_
 refine udZ 2083555 16264 431 428265 549822 4214821 827 84693 264083 (by decide +kernel) ?_
 refine udZ 2080887 16500 426 428147 550460 4146145 870 96754 264276 (by decide +kernel) ?_
 exact unZ
private theorem uDzY:ulC 455905 502965 8000000000000000 0:=by
 refine udZ 2097152 498 456 436148 504779 4560000 705 49530 272118 (by decide +kernel) ?_
 refine udZ 2096653 697 456 436048 505322 4556507 706 49826 272058 (by decide +kernel) ?_
 refine udZ 2096454 1235 455 435779 506787 4545114 709 50718 271749 (by decide +kernel) ?_
 refine udZ 2095916 1904 454 435445 508610 4531348 713 51881 271402 (by decide +kernel) ?_
 refine udZ 2095247 2622 453 435086 510566 4516665 717 53074 271041 (by decide +kernel) ?_
 refine udZ 2094529 3356 452 434719 512566 4501639 722 54483 270677 (by decide +kernel) ?_
 refine udZ 2093795 4542 450 434126 515797 4476501 729 56572 270033 (by decide +kernel) ?_
 refine udZ 2092609 5895 448 433449 519483 4448199 738 59174 269344 (by decide +kernel) ?_
 refine udZ 2091256 7304 446 432745 523322 4418728 748 62038 268644 (by decide +kernel) ?_
 refine udZ 2089847 9163 443 431815 528387 4378865 761 65837 267671 (by decide +kernel) ?_
 refine udZ 2087988 11182 440 430806 533888 4335852 777 70401 266659 (by decide +kernel) ?_
 refine udZ 2085969 13682 436 429556 540699 4281719 797 76196 265370 (by decide +kernel) ?_
 refine udZ 2083469 16353 432 428220 547976 4224219 821 83045 264038 (by decide +kernel) ?_
 refine udZ 2080798 16500 427 428147 548371 4155522 864 95069 264287 (by decide +kernel) ?_
 exact unZ
private theorem uDzZ:ulC 457120 500601 8000000000000000 0:=by
 refine udZ 2097152 118 458 436338 501381 4580000 698 47573 272356 (by decide +kernel) ?_
 refine udZ 2097033 628 457 436083 502770 4569167 701 48443 272053 (by decide +kernel) ?_
 refine udZ 2096523 1292 456 435751 504579 4555597 705 49590 271705 (by decide +kernel) ?_
 refine udZ 2095859 2015 455 435389 506549 4540949 709 50772 271339 (by decide +kernel) ?_
 refine udZ 2095136 2758 454 435018 508574 4525888 713 51970 270971 (by decide +kernel) ?_
 refine udZ 2094393 3504 453 434645 510606 4510687 718 53378 270602 (by decide +kernel) ?_
 refine udZ 2093647 4699 451 434047 513862 4485465 725 55460 269954 (by decide +kernel) ?_
 refine udZ 2092452 6060 449 433367 517570 4457100 734 58054 269263 (by decide +kernel) ?_
 refine udZ 2091091 7474 447 432660 521423 4427573 743 60705 268560 (by decide +kernel) ?_
 refine udZ 2089677 9340 444 431727 526506 4387675 757 64691 267583 (by decide +kernel) ?_
 refine udZ 2087811 11364 441 430715 532021 4344613 772 69033 266569 (by decide +kernel) ?_
 refine udZ 2085787 13870 437 429462 538848 4290445 792 74804 265277 (by decide +kernel) ?_
 refine udZ 2083281 16500 433 428147 546013 4232903 816 81633 263972 (by decide +kernel) ?_
 exact unZ
private theorem uDzZr:ulC 458300 498146 8000000000000000 0:=by
 refine udZ 2097152 216 459 436289 499194 4590000 694 46470 272294 (by decide +kernel) ?_
 refine udZ 2096935 768 458 436013 500698 4578481 697 47355 271978 (by decide +kernel) ?_
 refine udZ 2096383 1452 457 435671 502562 4564617 701 48505 271623 (by decide +kernel) ?_
 refine udZ 2095699 2186 456 435304 504562 4549829 705 49685 271254 (by decide +kernel) ?_
 refine udZ 2094965 2936 455 434929 506605 4534691 709 50880 270882 (by decide +kernel) ?_
 refine udZ 2094215 3688 454 434553 508654 4519441 714 52284 270511 (by decide +kernel) ?_
 refine udZ 2093463 4889 452 433952 511926 4494177 721 54358 269860 (by decide +kernel) ?_
 refine udZ 2092262 6256 450 433269 515650 4465770 730 56942 269165 (by decide +kernel) ?_
 refine udZ 2090895 7677 448 432558 519522 4436201 739 59583 268458 (by decide +kernel) ?_
 refine udZ 2089474 9550 445 431622 524625 4396254 752 63352 267479 (by decide +kernel) ?_
 refine udZ 2087601 11580 442 430607 530156 4353143 767 67676 266462 (by decide +kernel) ?_
 refine udZ 2085571 14092 438 429351 536999 4298933 787 73423 265167 (by decide +kernel) ?_
 refine udZ 2083059 16500 433 428147 543558 4231349 817 81912 264000 (by decide +kernel) ?_
 exact unZ
theorem uDzW {l c:ℕ} (lo:0<=c) (hi:c<=118) (s:36*l<=c):uvC l c 8000000000000000:=by
 refine ⟨⟨_,?_,_,uBPJ,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(0),3,by omega,by omega,?_,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDzX
 ·exact una (by exact_mod_cast lo) uDzY
 ·exact una (by exact_mod_cast lo) uDzZ
 ·exact una (by exact_mod_cast lo) uDzZr
private theorem uDzl:ulC 459687 505167 0x2aa1efb94e0000 119:=by
 refine udZ 2097033 7540 460 432627 526182 4599167 671 40963 267758 (by decide +kernel) ?_
 refine udZ 2089611 16500 447 428147 550593 4417213 721 55463 263172 (by decide +kernel) ?_
 exact unZ
private theorem uDzm:ulC 460857 503077 0x2aa1efb94e0000 119:=by
 refine udZ 2097033 7496 461 432649 523973 4609167 667 39910 267785 (by decide +kernel) ?_
 refine udZ 2089655 16500 448 428147 548504 4427521 716 54138 263167 (by decide +kernel) ?_
 exact unZ
private theorem uDzn:ulC 462072 500713 0x2aa1efb94e0000 119:=by
 refine udZ 2097033 7508 462 432643 521642 4619167 664 39049 267778 (by decide +kernel) ?_
 refine udZ 2089643 16500 449 428147 546141 4437437 712 53031 263168 (by decide +kernel) ?_
 exact unZ
private theorem uDznr:ulC 463252 498258 0x2aa1efb94e0000 119:=by
 refine udZ 2097033 7020 464 432887 517859 4639167 658 37384 268080 (by decide +kernel) ?_
 refine udZ 2090131 16403 451 428195 543424 4460853 703 50521 263166 (by decide +kernel) ?_
 refine udZ 2080748 16500 434 428147 543671 4225172 822 83295 264293 (by decide +kernel) ?_
 exact unZ
theorem uDzg {l c:ℕ} (lo:119<=c) (hi:c<=177) (s:3*l<=c):uvC l c 0x2aa1efb94e0000:=by
 refine ⟨⟨_,?_,_,qVp,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-4952),59,by omega,by omega,?_,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDzl
 ·exact una (by exact_mod_cast lo) uDzm
 ·exact una (by exact_mod_cast lo) uDzn
 ·exact una (by exact_mod_cast lo) uDznr
private theorem uDzp:ulC 437842 505093 6300000000000000 119:=by
 refine udZ 2097033 2267 438 435263 511711 4379167 779 70366 271031 (by decide +kernel) ?_
 refine udZ 2094884 4744 434 434025 518460 4324124 800 76441 269767 (by decide +kernel) ?_
 refine udZ 2092407 7330 430 432732 525505 4266785 824 83336 268480 (by decide +kernel) ?_
 refine udZ 2089821 10371 425 431211 533790 4198683 855 92209 266926 (by decide +kernel) ?_
 refine udZ 2086780 13585 420 429604 542546 4127396 890 102267 265326 (by decide +kernel) ?_
 refine udZ 2083566 16500 414 428147 550486 4044898 940 116476 263936 (by decide +kernel) ?_
 exact unZ
private theorem uDzq:ulC 439012 503003 6300000000000000 119:=by
 refine udZ 2097033 2340 439 435227 509821 4389167 774 68959 270986 (by decide +kernel) ?_
 refine udZ 2094811 4848 435 433973 516654 4333613 795 75024 269712 (by decide +kernel) ?_
 refine udZ 2092303 7447 431 432673 523735 4276057 818 81687 268420 (by decide +kernel) ?_
 refine udZ 2089704 10492 426 431151 532031 4207864 849 90525 266866 (by decide +kernel) ?_
 refine udZ 2086659 13705 421 429544 540784 4136549 883 100326 265267 (by decide +kernel) ?_
 refine udZ 2083446 16500 415 428147 548397 4054058 933 114502 263951 (by decide +kernel) ?_
 exact unZ
private theorem uDzr:ulC 440227 500639 6300000000000000 119:=by
 refine udZ 2097033 2052 441 435371 506674 4409167 765 66437 271165 (by decide +kernel) ?_
 refine udZ 2095099 4461 437 434166 513237 4355629 785 72181 269915 (by decide +kernel) ?_
 refine udZ 2092690 7029 433 432882 520234 4298766 807 78554 268630 (by decide +kernel) ?_
 refine udZ 2090122 10064 428 431365 528502 4230790 836 86888 267078 (by decide +kernel) ?_
 refine udZ 2087087 13270 423 429762 537237 4159545 870 96598 265482 (by decide +kernel) ?_
 refine udZ 2083881 16500 417 428147 546035 4077103 915 109450 263896 (by decide +kernel) ?_
 exact unZ
private theorem uDzrr:ulC 441407 498184 6300000000000000 119:=by
 refine udZ 2097033 2208 442 435293 504646 4419167 760 65036 271068 (by decide +kernel) ?_
 refine udZ 2094943 4680 438 434057 511380 4364537 780 70789 269800 (by decide +kernel) ?_
 refine udZ 2092471 7694 433 432550 519591 4297233 806 78294 268246 (by decide +kernel) ?_
 refine udZ 2089457 10891 428 430951 528301 4226135 836 86943 266650 (by decide +kernel) ?_
 refine udZ 2086260 14576 422 429109 538341 4143756 875 98111 264781 (by decide +kernel) ?_
 refine udZ 2082575 16500 416 428147 543579 4057961 931 113921 264062 (by decide +kernel) ?_
 exact unZ
theorem uDzo {l c:ℕ} (lo:119<=c) (hi:c<=177) (s:8*l<=c):uvC l c 6300000000000000:=by
 refine ⟨⟨_,?_,_,uDim,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(16893),22,by omega,by omega,?_,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDzp
 ·exact una (by exact_mod_cast lo) uDzq
 ·exact una (by exact_mod_cast lo) uDzr
 ·exact una (by exact_mod_cast lo) uDzrr
private theorem uDzi:ulC 428365 505057 5064000000000000 119:=by
 refine udZ 2097033 668 429 436063 507307 4289167 833 85426 272028 (by decide +kernel) ?_
 refine udZ 2096483 1271 428 435761 508950 4275317 839 87171 271722 (by decide +kernel) ?_
 refine udZ 2095880 1893 427 435450 510645 4261096 845 88938 271413 (by decide +kernel) ?_
 refine udZ 2095258 2929 425 434932 513467 4236742 856 92126 270848 (by decide +kernel) ?_
 refine udZ 2094222 3705 424 434544 515581 4219490 865 94675 270498 (by decide +kernel) ?_
 refine udZ 2093446 4797 422 433998 518556 4194058 877 98165 269919 (by decide +kernel) ?_
 refine udZ 2092354 6004 420 433395 521844 4166414 891 102206 269310 (by decide +kernel) ?_
 refine udZ 2091147 7256 418 432769 525255 4137965 906 106533 268688 (by decide +kernel) ?_
 refine udZ 2089895 8528 416 432133 528721 4109201 922 111132 268059 (by decide +kernel) ?_
 refine udZ 2088623 9812 414 431491 532219 4080297 939 116000 267426 (by decide +kernel) ?_
 refine udZ 2087339 11525 411 430634 536886 4041309 963 122860 266529 (by decide +kernel) ?_
 refine udZ 2085626 13410 408 429692 542021 3999318 990 130615 265582 (by decide +kernel) ?_
 refine udZ 2083741 15379 405 428707 547386 3956123 1020 139207 264605 (by decide +kernel) ?_
 refine udZ 2081772 16500 401 428147 550437 3902340 1068 152935 264163 (by decide +kernel) ?_
 exact unZ
private theorem uDzj:ulC 429535 502967 5064000000000000 119:=by
 refine udZ 2097033 766 430 436014 505486 4299167 827 83732 271967 (by decide +kernel) ?_
 refine udZ 2096385 1404 429 435695 507224 4284631 833 85494 271653 (by decide +kernel) ?_
 refine udZ 2095747 2038 428 435378 508951 4270165 839 87262 271340 (by decide +kernel) ?_
 refine udZ 2095113 3078 426 434858 511784 4245727 850 90439 270774 (by decide +kernel) ?_
 refine udZ 2094073 4263 424 434265 515012 4218447 863 94179 270170 (by decide +kernel) ?_
 refine udZ 2092888 5501 422 433646 518385 4190152 877 98207 269553 (by decide +kernel) ?_
 refine udZ 2091650 6760 420 433017 521815 4161486 892 102504 268931 (by decide +kernel) ?_
 refine udZ 2090391 8030 418 432382 525275 4132673 907 106848 268304 (by decide +kernel) ?_
 refine udZ 2089121 9309 416 431742 528760 4103783 923 111454 267673 (by decide +kernel) ?_
 refine udZ 2087842 11012 413 430891 533399 4064830 946 118031 266782 (by decide +kernel) ?_
 refine udZ 2086139 12882 410 429956 538494 4022909 972 125492 265843 (by decide +kernel) ?_
 refine udZ 2084269 14831 407 428981 543804 3979819 1001 133779 264876 (by decide +kernel) ?_
 refine udZ 2082320 16500 403 428147 548349 3926176 1044 146050 264094 (by decide +kernel) ?_
 exact unZ
private theorem uDzk:ulC 430750 500603 5064000000000000 119:=by
 refine udZ 2097033 930 431 435932 503570 4309167 820 81824 271864 (by decide +kernel) ?_
 refine udZ 2096221 1626 430 435584 505466 4293483 827 83830 271536 (by decide +kernel) ?_
 refine udZ 2095525 2689 428 435052 508362 4268611 838 86994 270963 (by decide +kernel) ?_
 refine udZ 2094462 3882 426 434456 511612 4241170 850 90494 270358 (by decide +kernel) ?_
 refine udZ 2093269 5121 424 433836 514987 4212819 864 94488 269741 (by decide +kernel) ?_
 refine udZ 2092030 6378 422 433208 518412 4184146 878 98533 269119 (by decide +kernel) ?_
 refine udZ 2090773 7644 420 432575 521861 4155347 893 102837 268495 (by decide +kernel) ?_
 refine udZ 2089507 9328 417 431733 526449 4116485 914 108859 267613 (by decide +kernel) ?_
 refine udZ 2087823 11172 414 430811 531472 4074697 938 115742 266686 (by decide +kernel) ?_
 refine udZ 2085979 13088 411 429853 536692 4031789 964 123212 265736 (by decide +kernel) ?_
 refine udZ 2084063 15049 408 428872 542035 3988377 993 131478 264767 (by decide +kernel) ?_
 refine udZ 2082102 16500 404 428147 545986 3934650 1036 143771 264122 (by decide +kernel) ?_
 exact unZ
private theorem uDzkr:ulC 431930 498148 5064000000000000 119:=by
 refine udZ 2097033 1116 432 435839 501623 4319167 814 80131 271748 (by decide +kernel) ?_
 refine udZ 2096035 2286 430 435254 504810 4292181 826 83552 271148 (by decide +kernel) ?_
 refine udZ 2094865 3517 428 434638 508164 4263991 838 87048 270532 (by decide +kernel) ?_
 refine udZ 2093634 4769 426 434012 511575 4235374 851 90804 269912 (by decide +kernel) ?_
 refine udZ 2092382 6030 424 433382 515010 4206610 865 94816 269290 (by decide +kernel) ?_
 refine udZ 2091121 7294 422 432750 518454 4177783 879 98868 268667 (by decide +kernel) ?_
 refine udZ 2089857 8973 419 431910 523028 4138935 899 104620 267787 (by decide +kernel) ?_
 refine udZ 2088178 10809 416 430992 528030 4097182 922 111222 266865 (by decide +kernel) ?_
 refine udZ 2086342 12713 413 430040 533217 4054330 948 118622 265921 (by decide +kernel) ?_
 refine udZ 2084438 14658 410 429068 538516 4011002 975 126370 264962 (by decide +kernel) ?_
 refine udZ 2082493 16500 406 428147 543533 3957387 1014 137519 264072 (by decide +kernel) ?_
 exact unZ
theorem uDzh {l c:ℕ} (lo:119<=c) (hi:c<=177) (s:36*l<=c):uvC l c 5064000000000000:=by
 refine ⟨⟨_,?_,_,uDio,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(26370),4,by omega,by omega,?_,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDzi
 ·exact una (by exact_mod_cast lo) uDzj
 ·exact una (by exact_mod_cast lo) uDzk
 ·exact una (by exact_mod_cast lo) uDzkr
private theorem uDzx:ulC 460918 505195 0x2aa1efb94e0000 178:=by
 refine udZ 2096974 7057 461 432868 524894 4608754 669 40351 268064 (by decide +kernel) ?_
 refine udZ 2090094 15818 449 428488 548764 4440594 713 53201 263531 (by decide +kernel) ?_
 refine udZ 2081333 16500 433 428147 550607 4219267 825 84137 264219 (by decide +kernel) ?_
 exact unZ
private theorem uDzy:ulC 462088 503105 0x2aa1efb94e0000 178:=by
 refine udZ 2096974 7009 462 432892 522674 4618754 665 39300 268093 (by decide +kernel) ?_
 refine udZ 2090142 15792 450 428501 546604 4450930 708 51889 263541 (by decide +kernel) ?_
 refine udZ 2081359 16500 434 428147 548518 4229449 819 82472 264216 (by decide +kernel) ?_
 exact unZ
private theorem uDzz:ulC 463303 500741 0x2aa1efb94e0000 178:=by
 refine udZ 2096974 7017 463 432888 520333 4628754 662 38443 268088 (by decide +kernel) ?_
 refine udZ 2090134 15847 451 428473 544391 4460874 704 50783 263507 (by decide +kernel) ?_
 refine udZ 2081304 16500 435 428147 546155 4239064 814 81049 264223 (by decide +kernel) ?_
 exact unZ
private theorem uDzzr:ulC 464483 498286 0x2aa1efb94e0000 178:=by
 refine udZ 2096974 6526 465 433134 516541 4648754 656 36781 268393 (by decide +kernel) ?_
 refine udZ 2090625 15232 453 428781 540262 4484311 696 48550 263824 (by decide +kernel) ?_
 refine udZ 2081919 16500 438 428147 543703 4273369 795 75753 264145 (by decide +kernel) ?_
 exact unZ
theorem uDzs {l c:ℕ} (lo:178<=c) (hi:c<=221) (s:3*l<=c):uvC l c 0x2aa1efb94e0000:=by
 refine ⟨⟨_,?_,_,qVp,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-6183),73,by omega,by omega,?_,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDzx
 ·exact una (by exact_mod_cast lo) uDzy
 ·exact una (by exact_mod_cast lo) uDzz
 ·exact una (by exact_mod_cast lo) uDzzr
private theorem uDz1:ulC 429475 505103 5250000000000000 178:=by
 refine udZ 2096974 1156 430 435819 508685 4298754 825 83255 271731 (by decide +kernel) ?_
 refine udZ 2095995 2324 428 435235 511867 4271901 837 86699 271130 (by decide +kernel) ?_
 refine udZ 2094827 3560 426 434617 515234 4243725 850 90437 270511 (by decide +kernel) ?_
 refine udZ 2093591 4820 424 433987 518667 4215073 863 94227 269887 (by decide +kernel) ?_
 refine udZ 2092331 6502 421 433146 523249 4176253 883 99920 269004 (by decide +kernel) ?_
 refine udZ 2090649 8340 418 432227 528256 4134479 904 106024 268079 (by decide +kernel) ?_
 refine udZ 2088811 10243 415 431275 533441 4091613 928 112913 267134 (by decide +kernel) ?_
 refine udZ 2086908 12184 412 430305 538729 4048292 954 120360 266176 (by decide +kernel) ?_
 refine udZ 2084967 14579 408 429107 545254 3994705 989 130332 264943 (by decide +kernel) ?_
 refine udZ 2082572 16500 404 428147 550486 3937940 1032 142651 264062 (by decide +kernel) ?_
 exact unZ
private theorem uDz2:ulC 430645 503013 5250000000000000 178:=by
 refine udZ 2096974 1250 431 435772 506852 4308754 819 81572 271672 (by decide +kernel) ?_
 refine udZ 2095901 2452 429 435171 510127 4281243 831 85025 271062 (by decide +kernel) ?_
 refine udZ 2094699 3700 427 434547 513527 4252829 844 88755 270441 (by decide +kernel) ?_
 refine udZ 2093451 5374 424 433710 518087 4214093 862 93943 269560 (by decide +kernel) ?_
 refine udZ 2091777 7203 421 432795 523070 4172375 883 99960 268639 (by decide +kernel) ?_
 refine udZ 2089948 9094 418 431850 528222 4129572 905 106323 267701 (by decide +kernel) ?_
 refine udZ 2088057 11018 415 430888 533464 4086335 929 113230 266751 (by decide +kernel) ?_
 refine udZ 2086133 13386 411 429704 539915 4032867 962 122622 265532 (by decide +kernel) ?_
 refine udZ 2083765 15946 407 428424 546889 3976291 999 133217 264252 (by decide +kernel) ?_
 refine udZ 2081205 16500 402 428147 548394 3908371 1063 151477 264235 (by decide +kernel) ?_
 exact unZ
private theorem uDz3:ulC 431860 500649 5250000000000000 178:=by
 refine udZ 2096974 1410 432 435692 504925 4318754 813 79886 271573 (by decide +kernel) ?_
 refine udZ 2095741 2670 430 435062 508358 4290123 826 83574 270947 (by decide +kernel) ?_
 refine udZ 2094481 3939 428 434427 511815 4261303 838 87091 270319 (by decide +kernel) ?_
 refine udZ 2093212 5620 425 433587 516395 4222420 856 92262 269438 (by decide +kernel) ?_
 refine udZ 2091531 7450 422 432672 521380 4180653 876 98042 268518 (by decide +kernel) ?_
 refine udZ 2089701 9340 419 431727 526529 4137843 899 104591 267580 (by decide +kernel) ?_
 refine udZ 2087811 11260 416 430767 531760 4094613 922 111251 266633 (by decide +kernel) ?_
 refine udZ 2085891 13622 412 429586 538195 4041173 954 120384 265417 (by decide +kernel) ?_
 refine udZ 2083529 16173 408 428310 545145 3984639 991 130930 264142 (by decide +kernel) ?_
 refine udZ 2080978 16500 403 428147 546031 3916782 1055 149180 264264 (by decide +kernel) ?_
 exact unZ
private theorem uDz3r:ulC 433040 498194 5250000000000000 178:=by
 refine udZ 2096974 1592 433 435601 502967 4328754 807 78205 271459 (by decide +kernel) ?_
 refine udZ 2095559 2918 431 434938 506580 4298849 820 81920 270816 (by decide +kernel) ?_
 refine udZ 2094233 4620 428 434087 511217 4259567 837 86826 269928 (by decide +kernel) ?_
 refine udZ 2092531 6456 425 433169 516219 4217653 856 92320 269007 (by decide +kernel) ?_
 refine udZ 2090695 8341 422 432226 521354 4174801 877 98355 268072 (by decide +kernel) ?_
 refine udZ 2088810 10250 419 431272 526555 4131606 900 104922 267131 (by decide +kernel) ?_
 refine udZ 2086901 12593 415 430100 532938 4078243 929 113278 265924 (by decide +kernel) ?_
 refine udZ 2084558 15115 411 428839 539809 4021842 964 123237 264664 (by decide +kernel) ?_
 refine udZ 2082036 16500 406 428147 543579 3954188 1018 138623 264130 (by decide +kernel) ?_
 exact unZ
theorem uDz0 {l c:ℕ} (lo:178<=c) (hi:c<=221) (s:8*l<=c):uvC l c 5250000000000000:=by
 refine ⟨⟨_,?_,_,uDin,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(25260),27,by omega,by omega,?_,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDz1
 ·exact una (by exact_mod_cast lo) uDz2
 ·exact una (by exact_mod_cast lo) uDz3
 ·exact una (by exact_mod_cast lo) uDz3r
private theorem uDzu:ulC 415221 505061 0xe482b2fff4000 178:=by
 refine udZ 2096974 614 415 436090 507150 4148754 923 111073 272069 (by decide +kernel) ?_
 refine udZ 2096537 766 415 436014 507565 4145695 925 111644 272031 (by decide +kernel) ?_
 refine udZ 2096385 1219 414 435787 508798 4134631 931 113391 271768 (by decide +kernel) ?_
 refine udZ 2095932 1377 414 435708 509229 4131460 933 113970 271728 (by decide +kernel) ?_
 refine udZ 2095774 1833 413 435480 510471 4120354 939 115728 271464 (by decide +kernel) ?_
 refine udZ 2095318 2395 412 435199 512002 4107162 947 118026 271173 (by decide +kernel) ?_
 refine udZ 2094756 2995 411 434899 513637 4093228 955 120368 270872 (by decide +kernel) ?_
 refine udZ 2094156 3610 410 434592 515312 4079028 964 122955 270567 (by decide +kernel) ?_
 refine udZ 2093541 4232 409 434281 517007 4064723 973 125559 270259 (by decide +kernel) ?_
 refine udZ 2092919 4859 408 433967 518715 4050369 982 128178 269949 (by decide +kernel) ?_
 refine udZ 2092292 5490 407 433652 520434 4035980 992 131034 269638 (by decide +kernel) ?_
 refine udZ 2091661 6124 406 433335 522162 4021563 1002 133905 269325 (by decide +kernel) ?_
 refine udZ 2091027 6762 405 433016 523900 4007125 1012 136791 269010 (by decide +kernel) ?_
 refine udZ 2090389 7404 404 432695 525649 3992659 1022 139693 268693 (by decide +kernel) ?_
 refine udZ 2089747 8466 402 432164 528542 3968165 1040 144859 268116 (by decide +kernel) ?_
 refine udZ 2088685 9691 400 431551 531879 3940731 1061 150901 267492 (by decide +kernel) ?_
 refine udZ 2087460 10988 398 430903 535413 3912156 1084 157515 266846 (by decide +kernel) ?_
 refine udZ 2086163 12326 396 430234 539058 3883077 1108 164449 266184 (by decide +kernel) ?_
 refine udZ 2084825 13697 394 429548 542794 3853711 1135 172155 265506 (by decide +kernel) ?_
 refine udZ 2083454 15543 391 428625 547823 3814114 1172 182779 264540 (by decide +kernel) ?_
 refine udZ 2081608 16500 388 428147 550428 3771192 1224 197756 264184 (by decide +kernel) ?_
 exact unZ
private theorem uDzv:ulC 416391 502971 0xe482b2fff4000 178:=by
 refine udZ 2096974 328 417 436233 504283 4168754 910 107348 272248 (by decide +kernel) ?_
 refine udZ 2096823 779 416 436007 505511 4157697 916 109079 271985 (by decide +kernel) ?_
 refine udZ 2096372 1336 415 435729 507028 4144540 923 111126 271697 (by decide +kernel) ?_
 refine udZ 2095815 1930 414 435432 508647 4130641 931 113434 271399 (by decide +kernel) ?_
 refine udZ 2095221 2538 413 435128 510303 4116483 939 115765 271097 (by decide +kernel) ?_
 refine udZ 2094613 3153 412 434820 511979 4102227 948 118330 270792 (by decide +kernel) ?_
 refine udZ 2093998 3772 411 434511 513665 4087922 956 120690 270486 (by decide +kernel) ?_
 refine udZ 2093379 4394 410 434200 515360 4073589 965 123284 270179 (by decide +kernel) ?_
 refine udZ 2092757 5019 409 433887 517062 4059235 975 126113 269870 (by decide +kernel) ?_
 refine udZ 2092132 5647 408 433573 518773 4044860 984 128734 269560 (by decide +kernel) ?_
 refine udZ 2091504 6278 407 433258 520492 4030464 994 131592 269249 (by decide +kernel) ?_
 refine udZ 2090873 6913 406 432940 522222 4016047 1003 134242 268935 (by decide +kernel) ?_
 refine udZ 2090238 7965 404 432414 525088 3991602 1020 139134 268364 (by decide +kernel) ?_
 refine udZ 2089186 8759 403 432017 527252 3974238 1033 142869 268006 (by decide +kernel) ?_
 refine udZ 2088392 9883 401 431455 530314 3948680 1052 148340 267411 (by decide +kernel) ?_
 refine udZ 2087268 11138 399 430828 533733 3920812 1074 154662 266778 (by decide +kernel) ?_
 refine udZ 2086013 12454 397 430170 537318 3892027 1098 161550 266124 (by decide +kernel) ?_
 refine udZ 2084697 14246 394 429274 542200 3852815 1132 171318 265183 (by decide +kernel) ?_
 refine udZ 2082905 16252 391 428271 547665 3810271 1173 183029 264173 (by decide +kernel) ?_
 refine udZ 2080899 16500 388 428147 548338 3766229 1232 200071 264274 (by decide +kernel) ?_
 exact unZ
private theorem uDzw:ulC 417606 500607 0xe482b2fff4000 178:=by
 refine udZ 2096974 510 418 436142 502416 4178754 902 105092 272134 (by decide +kernel) ?_
 refine udZ 2096641 1024 417 435885 503816 4166423 909 107087 271857 (by decide +kernel) ?_
 refine udZ 2096127 1601 416 435596 505388 4152825 917 109361 271563 (by decide +kernel) ?_
 refine udZ 2095550 2201 415 435296 507022 4138786 924 111447 271264 (by decide +kernel) ?_
 refine udZ 2094950 2810 414 434992 508682 4124586 932 113770 270962 (by decide +kernel) ?_
 refine udZ 2094341 3424 413 434685 510354 4110323 941 116325 270659 (by decide +kernel) ?_
 refine udZ 2093727 4041 412 434376 512035 4096025 949 118674 270353 (by decide +kernel) ?_
 refine udZ 2093110 4661 411 434066 513724 4081706 958 121256 270047 (by decide +kernel) ?_
 refine udZ 2092490 5284 410 433755 515422 4067366 967 123852 269740 (by decide +kernel) ?_
 refine udZ 2091867 5910 409 433442 517127 4053005 976 126461 269431 (by decide +kernel) ?_
 refine udZ 2091241 6948 407 432923 519955 4028623 992 131062 268867 (by decide +kernel) ?_
 refine udZ 2090203 7728 406 432533 522080 4011357 1004 134517 268516 (by decide +kernel) ?_
 refine udZ 2089423 8832 404 431981 525088 3985897 1022 139685 267931 (by decide +kernel) ?_
 refine udZ 2088319 10063 402 431365 528441 3958169 1042 145463 267309 (by decide +kernel) ?_
 refine udZ 2087088 11351 400 430721 531950 3929552 1064 151795 266668 (by decide +kernel) ?_
 refine udZ 2085800 12674 398 430060 535555 3900536 1088 158665 266015 (by decide +kernel) ?_
 refine udZ 2084477 14460 395 429167 540420 3861275 1122 168394 265079 (by decide +kernel) ?_
 refine udZ 2082691 16452 392 428171 545848 3818773 1161 179593 264076 (by decide +kernel) ?_
 refine udZ 2080699 16500 388 428147 545974 3764829 1234 200666 264300 (by decide +kernel) ?_
 exact unZ
private theorem uDzwr:ulC 418786 498152 0xe482b2fff4000 178:=by
 refine udZ 2096974 715 419 436039 500521 4188754 895 103060 272005 (by decide +kernel) ?_
 refine udZ 2096436 1298 418 435748 502109 4174988 902 105106 271712 (by decide +kernel) ?_
 refine udZ 2095853 1899 417 435447 503746 4160907 909 107173 271412 (by decide +kernel) ?_
 refine udZ 2095252 2506 416 435144 505400 4146700 917 109475 271113 (by decide +kernel) ?_
 refine udZ 2094645 3118 415 434838 507067 4132451 925 111788 270810 (by decide +kernel) ?_
 refine udZ 2094033 3732 414 434531 508740 4118167 934 114334 270507 (by decide +kernel) ?_
 refine udZ 2093419 4348 413 434223 510418 4103869 942 116673 270203 (by decide +kernel) ?_
 refine udZ 2092803 5369 411 433712 513199 4079557 957 120967 269646 (by decide +kernel) ?_
 refine udZ 2091782 6133 410 433330 515281 4062410 967 123911 269303 (by decide +kernel) ?_
 refine udZ 2091018 7216 408 432789 518231 4037062 984 128758 268729 (by decide +kernel) ?_
 refine udZ 2089935 8420 406 432187 521511 4009481 1002 133978 268121 (by decide +kernel) ?_
 refine udZ 2088731 9677 404 431558 524936 3981053 1023 139960 267495 (by decide +kernel) ?_
 refine udZ 2087474 10964 402 430915 528442 3952254 1044 146019 266859 (by decide +kernel) ?_
 refine udZ 2086187 12274 400 430260 532011 3923245 1066 152375 266213 (by decide +kernel) ?_
 refine udZ 2084877 14035 397 429379 536809 3884075 1098 161555 265290 (by decide +kernel) ?_
 refine udZ 2083116 15996 394 428399 542152 3841748 1136 172413 264304 (by decide +kernel) ?_
 refine udZ 2081155 16500 390 428147 543521 3788021 1202 191413 264242 (by decide +kernel) ?_
 exact unZ
theorem uDzt {l c:ℕ} (lo:178<=c) (hi:c<=221) (s:36*l<=c):uvC l c 0xe482b2fff4000:=by
 refine ⟨⟨_,?_,_,uDip,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(39514),6,by omega,by omega,?_,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDzu
 ·exact una (by exact_mod_cast lo) uDzv
 ·exact una (by exact_mod_cast lo) uDzw
 ·exact una (by exact_mod_cast lo) uDzwr
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end ProofsUnitTickets72x0
end
