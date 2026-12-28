import ProximityPrize.SubmissionBinaryLower.FastF73
import ProximityPrize.SubmissionBinaryLower.BinPack52
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ucP ucB
open uu7 ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
noncomputable section

theorem uAkK (t:K[X]) (tn:t≠0) (V:Finset L) :
 (∑ x∈V,25*max (2*ord x (ext (planeMap t))-2) 0)≤(ukG t:ℤ):=by
 let p:=t.map jK
 have pn:p≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr tn
 let S:=p.roots.toFinset
 have one (x:L):25*max (2*ord x (ext (planeMap t))-2) 0=
     50*((p.rootMultiplicity x:ℤ)-if x∈S then 1 else 0):=by
  rw[ucj]
  change 25*max (2*(p.rootMultiplicity x:ℤ)-2) 0=_
  simp only[S,Multiset.mem_toFinset,Polynomial.mem_roots pn,←rootMultiplicity_pos pn]
  split <;> omega
 simp_rw[one]
 rw[←Finset.mul_sum]
 have sub:(∑x∈V,((p.rootMultiplicity x:ℤ)-if x∈S then 1 else 0))≤
     ∑x∈S,((p.rootMultiplicity x:ℤ)-if x∈S then 1 else 0):=by
  apply le_trans (b:=∑x∈V∪S,((p.rootMultiplicity x:ℤ)-if x∈S then 1 else 0))
  ·apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
   intro x hx _
   simp only[S,Multiset.mem_toFinset,Polynomial.mem_roots pn,←rootMultiplicity_pos pn]
   split <;> omega
  apply le_of_eq
  symm
  apply Finset.sum_subset (Finset.subset_union_right)
  intro x hx hn
  simp only[S,Multiset.mem_toFinset,Polynomial.mem_roots pn,←rootMultiplicity_pos pn] at hn ⊢
  split <;> omega
 have s:(∑x∈S,p.rootMultiplicity x)=t.natDegree:=by
  simp only[←count_roots,S,Multiset.toFinset_sum_count_eq,←(IsAlgClosed.splits p).natDegree_eq_card_roots]
  exact natDegree_map _
 have value:(∑x∈S,((p.rootMultiplicity x:ℤ)-if x∈S then 1 else 0))=(t.natDegree:ℤ)-S.card:=by
  rw[Finset.sum_sub_distrib,←Nat.cast_sum,s]
  simp[Finset.sum_ite_mem]
 rw[value] at sub
 change _≤(↑(50*(t.natDegree-S.card):ℕ):ℤ)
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
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {D:ubN} {t:K[X]}
theorem uBVz (ct:ChartNative47 D) (tp:uh7 D t) :
    ukG t≤50*udI.Ledger.tCut50 D t:=by
 let r:=EuclideanDomain.gcd t (D.gj 0)
 have rt:r∣t:=EuclideanDomain.gcd_dvd_left _ _
 have rc:r∣D.gj 0:=EuclideanDomain.gcd_dvd_right _ _
 obtain ⟨m2,m1,a,b,ea,eb,_⟩:=tp.charges
 have sep:r.Separable:=by
  apply (zcop _ _).mpr
  intro x
  by_cases h:zmap x r=0
  ·right
   have van {p:K[X]} (rp:r∣p):zmap x p=0:=by obtain ⟨w,rfl⟩:=rp; rw[map_mul,h,zero_mul]
   have ht:=van rt
   have n:zmap x (D.gj 0).derivative≠0:=by
    refine uAHS ct x ?_ ?_ (van rc) ?_ ?_ (van (rt.trans m1))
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
   ←(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map] at bd
 change 50*(t.natDegree-(t.map jK).roots.toFinset.card)≤50*(t.natDegree-r.natDegree)
 omega
end ugW
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2

namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
theorem uAp3 {g t:K[X]} (sep:g.Separable) (gt:g∣t) (tn:t≠0):
   50*g.natDegree+ukG t≤50*t.natDegree:=by
 have sub:(g.map jK).roots.toFinset⊆(t.map jK).roots.toFinset:=by
  intro x hx
  have gn:g≠0:=ne_zero_of_dvd_ne_zero tn gt
  obtain ⟨q,hq⟩:=gt
  rw[Multiset.mem_toFinset,mem_roots ((Polynomial.map_ne_zero_iff (jK).injective).mpr gn),IsRoot.def] at hx
  rw[Multiset.mem_toFinset,mem_roots ((Polynomial.map_ne_zero_iff (jK).injective).mpr tn),IsRoot.def,
   hq,Polynomial.map_mul,eval_mul,hx,zero_mul]
 have bd:=Finset.card_le_card sub
 rw[Multiset.toFinset_card_of_nodup (nodup_roots sep.map),
   ←(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map] at bd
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
local notation "I" => BinaryIRSProfile.Index

/-- Upper bound on the number of missing agreements after removing the locations of order zero. -/
noncomputable def u0P (D:ubN) :=
 min D.n0 ((317141 + 2*D.n3 - (D.W_F + 1 - 5*wY))/4)

theorem uAe6 (D:ubN) : u0P D ≤ D.n0 := min_le_left _ _

theorem uCHw (D:ubN) :
  u0P D=0 ∨ 4*u0P D + (D.W_F + 1 - 5*wY) ≤ 317141 + 2*D.n3 := by
 unfold u0P
 omega

/-- Keep a witness to the original agreements, so the scalar argument
can account for their orders even after the zero-order sites are removed. -/
def uzw (D:ubN) (F:Finset I):Prop:=
 1476980≤(F \ (Finset.univ.filter fun i=>D.k i=0)).card+u0P D ∧
 ∃A:Finset I,1476980≤A.card ∧ G_val D.W_F D.k A<80501 ∧
  ∀i∈A,D.k i≠0→i∈F

theorem uAe8 (D:ubN) (A F:Finset I)
  (many:1476980≤A.card)
  (gap:G_val D.W_F D.k A<80501)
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
 change (D.W_F:ℤ)-((1048574:ℕ):ℤ)-((A₁.card+3*A₂.card+5*A₃.card:ℕ):ℤ)+(A₀.card:ℤ)<80501 at gap
 change 1476980≤(F\Z₀).card + min D.n0 ((317141 + 2*D.n3 - (D.W_F+1-5*1048575))/4)
 have hw:D.W_F+1≥5*1048575:=D.hWF_lo
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end ProofsGapSignal63

section ProofsUnitTickets72x0
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
private theorem uDza : ulC 458532 503629 12000000000000000 0:=by
 refine udZ 2097152 8329 459 432232 526793 4590000 672 41340 267254 (by decide +kernel) ?_
 refine udZ 2088822 16500 444 428147 549052 4381690 737 59850 263272 (by decide +kernel) ?_
 exact unZ
private theorem uDzb : ulC 460062 500538 12000000000000000 0:=by
 refine udZ 2097152 8001 461 432396 522810 4610000 666 39644 267457 (by decide +kernel) ?_
 refine udZ 2089150 16500 446 428147 545963 4403986 727 57101 263230 (by decide +kernel) ?_
 exact unZ
private theorem uDzc : ulC 461602 497447 12000000000000000 0:=by
 refine udZ 2097152 8170 462 432312 520181 4620000 662 38579 267353 (by decide +kernel) ?_
 refine udZ 2088981 16500 447 428147 542873 4412803 723 56021 263252 (by decide +kernel) ?_
 exact unZ
theorem uDzV {l c:ℕ} (lo:0≤c) (hi:c≤118) (s:3*l≤c):uvC l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,uAmr,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-3302),39,by omega,by omega,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDza
 ·exact una (by exact_mod_cast lo) uDzb
 ·exact una (by exact_mod_cast lo) uDzc
private theorem uDzd : ulC 455230 503579 8000000000000000 0:=by
 refine udZ 2097152 357 456 436218 505009 4560000 705 49546 272206 (by decide +kernel) ?_
 refine udZ 2096794 958 455 435918 506646 4547494 709 50669 271878 (by decide +kernel) ?_
 refine udZ 2096193 1653 454 435570 508540 4533287 713 51843 271522 (by decide +kernel) ?_
 refine udZ 2095498 2382 453 435206 510526 4518422 717 53041 271158 (by decide +kernel) ?_
 refine udZ 2094769 3571 451 434611 513765 4493319 724 55119 270511 (by decide +kernel) ?_
 refine udZ 2093580 4931 449 433931 517470 4464996 733 57710 269819 (by decide +kernel) ?_
 refine udZ 2092220 6347 447 433223 521328 4435476 743 60562 269114 (by decide +kernel) ?_
 refine udZ 2090804 8216 444 432289 526420 4395564 756 64345 268136 (by decide +kernel) ?_
 refine udZ 2088935 10242 441 431276 531940 4352481 771 68685 267120 (by decide +kernel) ?_
 refine udZ 2086909 12750 437 430022 538773 4298299 791 74454 265826 (by decide +kernel) ?_
 refine udZ 2084401 15427 433 428683 546067 4240743 815 81272 264491 (by decide +kernel) ?_
 refine udZ 2081724 16500 428 428147 548986 4172004 853 91982 264170 (by decide +kernel) ?_
 exact unZ
private theorem uDze : ulC 456760 500488 8000000000000000 0:=by
 refine udZ 2097152 607 457 436093 502600 4570000 701 48417 272050 (by decide +kernel) ?_
 refine udZ 2096544 1311 456 435741 504518 4555744 705 49583 271690 (by decide +kernel) ?_
 refine udZ 2095840 2049 455 435372 506529 4540816 709 50772 271321 (by decide +kernel) ?_
 refine udZ 2095102 2797 454 434998 508567 4525650 713 51974 270950 (by decide +kernel) ?_
 refine udZ 2094354 3998 452 434398 511839 4500414 720 54046 270300 (by decide +kernel) ?_
 refine udZ 2093153 5366 450 433714 515566 4472007 729 56629 269604 (by decide +kernel) ?_
 refine udZ 2091785 6789 448 433002 519443 4442431 738 59269 268895 (by decide +kernel) ?_
 refine udZ 2090362 8664 445 432065 524552 4402470 751 63036 267915 (by decide +kernel) ?_
 refine udZ 2088487 10697 442 431048 530091 4359345 766 67359 266894 (by decide +kernel) ?_
 refine udZ 2086454 13211 438 429791 536940 4305114 787 73310 265599 (by decide +kernel) ?_
 refine udZ 2083940 16324 433 428235 545421 4237516 813 80834 263997 (by decide +kernel) ?_
 refine udZ 2080827 16500 428 428147 545895 4165725 858 93350 264283 (by decide +kernel) ?_
 exact unZ
private theorem uDzf : ulC 458300 497397 8000000000000000 0:=by
 refine udZ 2097152 388 459 436203 498914 4590000 694 46451 272187 (by decide +kernel) ?_
 refine udZ 2096763 1009 458 435892 500606 4577277 697 47368 271849 (by decide +kernel) ?_
 refine udZ 2096142 1721 457 435536 502546 4562930 701 48532 271486 (by decide +kernel) ?_
 refine udZ 2095430 2466 456 435164 504576 4547946 705 49718 271115 (by decide +kernel) ?_
 refine udZ 2094685 3675 454 434559 507870 4522731 712 51771 270457 (by decide +kernel) ?_
 refine udZ 2093476 5057 452 433868 511635 4494268 720 54134 269754 (by decide +kernel) ?_
 refine udZ 2092094 6495 450 433149 515553 4464594 729 56753 269038 (by decide +kernel) ?_
 refine udZ 2090656 8387 447 432203 520707 4424528 742 60491 268048 (by decide +kernel) ?_
 refine udZ 2088764 10436 444 431179 526290 4381284 757 64779 267021 (by decide +kernel) ?_
 refine udZ 2086715 12964 440 429915 533177 4326941 776 70275 265719 (by decide +kernel) ?_
 refine udZ 2084187 16089 435 428352 541691 4259245 802 77733 264110 (by decide +kernel) ?_
 refine udZ 2081062 16500 430 428147 542806 4187370 844 89457 264254 (by decide +kernel) ?_
 exact unZ
theorem uAnC {l c:ℕ} (lo:0≤c) (hi:c≤118) (s:8*l≤c):uvC l c 8000000000000000:=by
 refine ⟨⟨_,?_,_,uBPJ,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(0),14,by omega,by omega,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDzd
 ·exact una (by exact_mod_cast lo) uDze
 ·exact una (by exact_mod_cast lo) uDzf
private theorem uDzX : ulC 455230 503557 8000000000000000 0:=by
 refine udZ 2097152 362 456 436216 505000 4560000 705 49545 272203 (by decide +kernel) ?_
 refine udZ 2096789 966 455 435914 506646 4547459 709 50669 271874 (by decide +kernel) ?_
 refine udZ 2096185 1662 454 435566 508542 4533231 713 51844 271518 (by decide +kernel) ?_
 refine udZ 2095489 2390 453 435202 510526 4518359 717 53043 271154 (by decide +kernel) ?_
 refine udZ 2094761 3579 451 434607 513765 4493263 724 55120 270507 (by decide +kernel) ?_
 refine udZ 2093572 4939 449 433927 517470 4464940 733 57711 269815 (by decide +kernel) ?_
 refine udZ 2092212 6355 447 433219 521328 4435420 743 60563 269110 (by decide +kernel) ?_
 refine udZ 2090796 8224 444 432285 526420 4395508 756 64346 268132 (by decide +kernel) ?_
 refine udZ 2088927 10250 441 431272 531940 4352425 771 68686 267116 (by decide +kernel) ?_
 refine udZ 2086901 12758 437 430018 538773 4298243 791 74455 265822 (by decide +kernel) ?_
 refine udZ 2084393 15435 433 428679 546066 4240687 815 81273 264487 (by decide +kernel) ?_
 refine udZ 2081716 16500 428 428147 548964 4171948 853 91985 264171 (by decide +kernel) ?_
 exact unZ
private theorem uDzY : ulC 456760 500466 8000000000000000 0:=by
 refine udZ 2097152 612 457 436091 502592 4570000 701 48416 272047 (by decide +kernel) ?_
 refine udZ 2096539 1318 456 435738 504515 4555709 705 49583 271686 (by decide +kernel) ?_
 refine udZ 2095833 2057 455 435368 506529 4540767 709 50773 271317 (by decide +kernel) ?_
 refine udZ 2095094 2806 454 434994 508570 4525594 713 51975 270946 (by decide +kernel) ?_
 refine udZ 2094345 4006 452 434394 511839 4500351 720 54048 270296 (by decide +kernel) ?_
 refine udZ 2093145 5374 450 433710 515566 4471951 729 56630 269600 (by decide +kernel) ?_
 refine udZ 2091777 6798 448 432998 519446 4442375 739 59472 268891 (by decide +kernel) ?_
 refine udZ 2090353 8673 445 432060 524554 4402407 751 63037 267910 (by decide +kernel) ?_
 refine udZ 2088478 10706 442 431044 530093 4359282 766 67360 266891 (by decide +kernel) ?_
 refine udZ 2086445 13219 438 429787 536939 4305051 786 73106 265595 (by decide +kernel) ?_
 refine udZ 2083932 16332 433 428231 545421 4237460 813 80835 263993 (by decide +kernel) ?_
 refine udZ 2080819 16500 428 428147 545873 4165669 858 93353 264284 (by decide +kernel) ?_
 exact unZ
private theorem uDzZ : ulC 458300 497375 8000000000000000 0:=by
 refine udZ 2097152 392 459 436201 498903 4590000 694 46451 272185 (by decide +kernel) ?_
 refine udZ 2096759 1016 458 435889 500603 4577249 697 47369 271846 (by decide +kernel) ?_
 refine udZ 2096135 1729 457 435532 502546 4562881 701 48532 271482 (by decide +kernel) ?_
 refine udZ 2095422 2474 456 435160 504576 4547890 705 49719 271111 (by decide +kernel) ?_
 refine udZ 2094677 3683 454 434555 507869 4522675 712 51772 270453 (by decide +kernel) ?_
 refine udZ 2093468 5066 452 433864 511637 4494212 720 54135 269750 (by decide +kernel) ?_
 refine udZ 2092085 6504 450 433145 515555 4464531 729 56754 269034 (by decide +kernel) ?_
 refine udZ 2090647 8395 447 432199 520707 4424465 742 60492 268044 (by decide +kernel) ?_
 refine udZ 2088756 10444 444 431175 526290 4381228 757 64780 267017 (by decide +kernel) ?_
 refine udZ 2086707 12972 440 429911 533177 4326885 776 70276 265715 (by decide +kernel) ?_
 refine udZ 2084179 16097 435 428348 541691 4259189 802 77734 264106 (by decide +kernel) ?_
 refine udZ 2081054 16500 430 428147 542784 4187314 844 89460 264255 (by decide +kernel) ?_
 exact unZ
theorem uDzW {l c:ℕ} (lo:0≤c) (hi:c≤118) (s:36*l≤c):uvC l c 8000000000000000:=by
 refine ⟨⟨_,?_,_,uBPJ,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(0),3,by omega,by omega,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDzX
 ·exact una (by exact_mod_cast lo) uDzY
 ·exact una (by exact_mod_cast lo) uDzZ
private theorem uDzl : ulC 460182 503669 12000000000000000 119:=by
 refine udZ 2097033 7870 460 432462 525583 4599167 670 40738 267554 (by decide +kernel) ?_
 refine udZ 2089281 16500 447 428147 549095 4414903 722 55746 263214 (by decide +kernel) ?_
 exact unZ
private theorem uDzm : ulC 461712 500578 12000000000000000 119:=by
 refine udZ 2097033 7537 462 432628 521586 4619167 664 39047 267759 (by decide +kernel) ?_
 refine udZ 2089614 16500 449 428147 546006 4437234 712 53038 263172 (by decide +kernel) ?_
 exact unZ
private theorem uDzn : ulC 463252 497487 12000000000000000 119:=by
 refine udZ 2097033 7188 464 432803 517546 4639167 658 37370 267976 (by decide +kernel) ?_
 refine udZ 2089963 16500 451 428147 542917 4459677 703 50551 263128 (by decide +kernel) ?_
 exact unZ
theorem uDzg {l c:ℕ} (lo:119≤c) (hi:c≤177) (s:3*l≤c):uvC l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,uAmr,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-4952),59,by omega,by omega,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDzl
 ·exact una (by exact_mod_cast lo) uDzm
 ·exact una (by exact_mod_cast lo) uDzn
private theorem uDzp : ulC 438337 503595 6300000000000000 119:=by
 refine udZ 2097033 2199 439 435297 510029 4389167 774 68982 271073 (by decide +kernel) ?_
 refine udZ 2094952 4655 435 434069 516720 4334600 795 75015 269813 (by decide +kernel) ?_
 refine udZ 2092496 7654 430 432570 524890 4267408 822 82825 268268 (by decide +kernel) ?_
 refine udZ 2089497 10846 425 430974 533587 4196415 854 92008 266674 (by decide +kernel) ?_
 refine udZ 2086305 14537 419 429128 543642 4114071 895 103753 264799 (by decide +kernel) ?_
 refine udZ 2082614 16500 413 428147 548987 4028234 954 120435 264057 (by decide +kernel) ?_
 exact unZ
private theorem uDzq : ulC 439867 500504 6300000000000000 119:=by
 refine udZ 2097033 2509 440 435142 507784 4399167 769 67544 270880 (by decide +kernel) ?_
 refine udZ 2094642 5083 436 433855 514797 4342430 790 73620 269587 (by decide +kernel) ?_
 refine udZ 2092068 8128 431 432333 523092 4274412 817 81424 268029 (by decide +kernel) ?_
 refine udZ 2089023 11336 426 430729 531832 4203097 849 90581 266431 (by decide +kernel) ?_
 refine udZ 2085815 15030 420 428882 541896 4120641 889 102069 264557 (by decide +kernel) ?_
 refine udZ 2082121 16500 413 428147 545896 4024783 957 121298 264119 (by decide +kernel) ?_
 exact unZ
private theorem uDzr : ulC 441407 497413 6300000000000000 119:=by
 refine udZ 2097033 2390 442 435202 504371 4419167 759 64805 270955 (by decide +kernel) ?_
 refine udZ 2094761 4930 438 433932 511291 4363263 780 70801 269668 (by decide +kernel) ?_
 refine udZ 2092221 7968 433 432413 519567 4295483 806 78322 268108 (by decide +kernel) ?_
 refine udZ 2089183 11175 428 430809 528305 4224217 836 86976 266510 (by decide +kernel) ?_
 refine udZ 2085976 14864 422 428965 538355 4141768 876 98361 264639 (by decide +kernel) ?_
 refine udZ 2082287 16500 415 428147 542807 4045945 940 116495 264098 (by decide +kernel) ?_
 exact unZ
theorem uDzo {l c:ℕ} (lo:119≤c) (hi:c≤177) (s:8*l≤c):uvC l c 6300000000000000:=by
 refine ⟨⟨_,?_,_,uDim,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(16893),22,by omega,by omega,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDzp
 ·exact una (by exact_mod_cast lo) uDzq
 ·exact una (by exact_mod_cast lo) uDzr
private theorem uDzi : ulC 428860 503559 5064000000000000 119:=by
 refine udZ 2097033 1030 429 435882 506796 4289167 831 84932 271802 (by decide +kernel) ?_
 refine udZ 2096121 1762 428 435516 508791 4272783 839 87193 271464 (by decide +kernel) ?_
 refine udZ 2095389 2837 426 434978 511719 4247659 850 90395 270888 (by decide +kernel) ?_
 refine udZ 2094314 4034 424 434380 514980 4220134 863 94144 270282 (by decide +kernel) ?_
 refine udZ 2093117 5276 422 433759 518364 4191755 877 98176 269664 (by decide +kernel) ?_
 refine udZ 2091875 6537 420 433128 521799 4163061 892 102473 269040 (by decide +kernel) ?_
 refine udZ 2090614 7808 418 432493 525262 4134234 907 106817 268413 (by decide +kernel) ?_
 refine udZ 2089343 9500 415 431647 529871 4095337 929 113113 267527 (by decide +kernel) ?_
 refine udZ 2087651 11354 412 430720 534923 4053493 953 120062 266595 (by decide +kernel) ?_
 refine udZ 2085797 13284 409 429755 540181 4010515 981 128043 265638 (by decide +kernel) ?_
 refine udZ 2083867 15690 405 428552 546735 3957005 1017 138379 264397 (by decide +kernel) ?_
 refine udZ 2081461 16500 401 428147 548939 3900163 1071 153769 264203 (by decide +kernel) ?_
 exact unZ
private theorem uDzj : ulC 430390 500468 5064000000000000 119:=by
 refine udZ 2097033 963 431 435915 503525 4309167 820 81817 271843 (by decide +kernel) ?_
 refine udZ 2096188 2078 429 435358 506562 4283252 831 85004 271258 (by decide +kernel) ?_
 refine udZ 2095073 3290 427 434752 509864 4255447 844 88713 270648 (by decide +kernel) ?_
 refine udZ 2093861 4535 425 434129 513256 4226963 857 92481 270029 (by decide +kernel) ?_
 refine udZ 2092616 5794 423 433500 516686 4198248 871 96508 269407 (by decide +kernel) ?_
 refine udZ 2091357 7468 420 432663 521246 4159435 890 102015 268529 (by decide +kernel) ?_
 refine udZ 2089683 9298 417 431748 526232 4117717 913 108582 267609 (by decide +kernel) ?_
 refine udZ 2087853 11194 414 430800 531397 4074907 937 115506 266668 (by decide +kernel) ?_
 refine udZ 2085957 13129 411 429832 536669 4031635 964 123210 265713 (by decide +kernel) ?_
 refine udZ 2084022 15520 407 428637 543183 3978090 999 133233 264483 (by decide +kernel) ?_
 refine udZ 2081631 16500 403 428147 545850 3921353 1049 147510 264181 (by decide +kernel) ?_
 exact unZ
private theorem uDzk : ulC 431930 497377 5064000000000000 119:=by
 refine udZ 2097033 1302 432 435746 501359 4319167 814 80097 271632 (by decide +kernel) ?_
 refine udZ 2095849 2539 430 435127 504729 4290879 826 83564 271014 (by decide +kernel) ?_
 refine udZ 2094612 3794 428 434500 508148 4262220 838 87076 270393 (by decide +kernel) ?_
 refine udZ 2093357 5054 426 433870 511581 4233435 851 90840 269771 (by decide +kernel) ?_
 refine udZ 2092097 6725 423 433034 516133 4194615 870 96272 268895 (by decide +kernel) ?_
 refine udZ 2090426 8546 420 432124 521094 4152918 891 102321 267980 (by decide +kernel) ?_
 refine udZ 2088605 10429 417 431182 526224 4110171 914 108932 267045 (by decide +kernel) ?_
 refine udZ 2086722 12346 414 430224 531447 4066990 939 116093 266100 (by decide +kernel) ?_
 refine udZ 2084805 14708 410 429043 537882 4013571 972 125536 264884 (by decide +kernel) ?_
 refine udZ 2082443 16500 406 428147 542762 3957037 1015 137765 264078 (by decide +kernel) ?_
 exact unZ
theorem uDzh {l c:ℕ} (lo:119≤c) (hi:c≤177) (s:36*l≤c):uvC l c 5064000000000000:=by
 refine ⟨⟨_,?_,_,uDio,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(26370),4,by omega,by omega,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDzi
 ·exact una (by exact_mod_cast lo) uDzj
 ·exact una (by exact_mod_cast lo) uDzk
private theorem uDzx : ulC 461413 503697 12000000000000000 178:=by
 refine udZ 2096974 6880 462 432957 522914 4618754 666 39506 268174 (by decide +kernel) ?_
 refine udZ 2090271 15606 450 428594 546689 4451833 708 51880 263639 (by decide +kernel) ?_
 refine udZ 2081545 16500 434 428147 549110 4230751 819 82412 264192 (by decide +kernel) ?_
 exact unZ
private theorem uDzy : ulC 462943 500606 12000000000000000 178:=by
 refine udZ 2096974 7047 463 432873 520280 4628754 662 38440 268070 (by decide +kernel) ?_
 refine udZ 2090104 15889 451 428452 544371 4460664 704 50786 263485 (by decide +kernel) ?_
 refine udZ 2081262 16500 435 428147 546020 4238770 814 81062 264228 (by decide +kernel) ?_
 exact unZ
private theorem uDzz : ulC 464483 497515 12000000000000000 178:=by
 refine udZ 2096974 6693 465 433050 516226 4648754 656 36767 268289 (by decide +kernel) ?_
 refine udZ 2090458 15474 453 428660 540151 4483142 696 48562 263697 (by decide +kernel) ?_
 refine udZ 2081677 16500 437 428147 542931 4261675 801 77451 264175 (by decide +kernel) ?_
 exact unZ
theorem uDzs {l c:ℕ} (lo:178≤c) (hi:c≤221) (s:3*l≤c):uvC l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,uAmr,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-6183),73,by omega,by omega,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDzx
 ·exact una (by exact_mod_cast lo) uDzy
 ·exact una (by exact_mod_cast lo) uDzz
private theorem uDz1 : ulC 429970 503605 5250000000000000 178:=by
 refine udZ 2096974 1516 430 435639 508168 4298754 824 82975 271507 (by decide +kernel) ?_
 refine udZ 2095635 2814 428 434990 511704 4269381 837 86721 270871 (by decide +kernel) ?_
 refine udZ 2094337 4505 425 434144 516311 4230295 855 91897 269986 (by decide +kernel) ?_
 refine udZ 2092646 6339 422 433227 521308 4188458 875 97677 269064 (by decide +kernel) ?_
 refine udZ 2090812 8229 419 432282 526457 4145620 897 104009 268126 (by decide +kernel) ?_
 refine udZ 2088922 10148 416 431323 531685 4102390 921 110882 267179 (by decide +kernel) ?_
 refine udZ 2087003 12508 412 430143 538114 4048957 952 119792 265964 (by decide +kernel) ?_
 refine udZ 2084643 15056 408 428869 545056 3992437 988 130111 264690 (by decide +kernel) ?_
 refine udZ 2082095 16500 403 428147 548987 3924601 1046 146609 264122 (by decide +kernel) ?_
 exact unZ
private theorem uDz2 : ulC 431500 500514 5250000000000000 178:=by
 refine udZ 2096974 1443 432 435675 504880 4318754 813 79880 271552 (by decide +kernel) ?_
 refine udZ 2095708 3124 429 434835 509460 4279892 830 84746 270669 (by decide +kernel) ?_
 refine udZ 2094027 4952 426 433921 514440 4238125 848 89995 269749 (by decide +kernel) ?_
 refine udZ 2092199 6834 423 432980 519567 4195329 869 95998 268815 (by decide +kernel) ?_
 refine udZ 2090317 8739 420 432027 524757 4152155 891 102316 267873 (by decide +kernel) ?_
 refine udZ 2088412 11075 416 430859 531121 4098820 920 110628 266670 (by decide +kernel) ?_
 refine udZ 2086076 13586 412 429604 537962 4042468 953 120098 265416 (by decide +kernel) ?_
 refine udZ 2083565 16192 408 428301 545062 3984891 990 130688 264126 (by decide +kernel) ?_
 refine udZ 2080959 16500 403 428147 545896 3916649 1055 149190 264267 (by decide +kernel) ?_
 exact unZ
private theorem uDz3 : ulC 433040 497423 5250000000000000 178:=by
 refine udZ 2096974 1778 433 435508 502703 4328754 807 78172 271343 (by decide +kernel) ?_
 refine udZ 2095373 3580 430 434607 507613 4287547 824 83097 270428 (by decide +kernel) ?_
 refine udZ 2093571 5451 427 433671 512710 4244933 843 88565 269496 (by decide +kernel) ?_
 refine udZ 2091700 7348 424 432723 517878 4201836 863 94341 268560 (by decide +kernel) ?_
 refine udZ 2089803 9668 420 431563 524198 4148557 890 102073 267364 (by decide +kernel) ?_
 refine udZ 2087483 12153 416 430320 530969 4092317 920 110717 266122 (by decide +kernel) ?_
 refine udZ 2084998 14720 412 429037 537962 4034922 955 120670 264852 (by decide +kernel) ?_
 refine udZ 2082431 16500 407 428147 542809 3966953 1006 135204 264080 (by decide +kernel) ?_
 exact unZ
theorem uDz0 {l c:ℕ} (lo:178≤c) (hi:c≤221) (s:8*l≤c):uvC l c 5250000000000000:=by
 refine ⟨⟨_,?_,_,uDin,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(25260),27,by omega,by omega,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDz1
 ·exact una (by exact_mod_cast lo) uDz2
 ·exact una (by exact_mod_cast lo) uDz3
private theorem uDzu : ulC 415716 503563 4020000000000000 178:=by
 refine udZ 2096974 582 416 436106 505566 4158754 916 109070 272089 (by decide +kernel) ?_
 refine udZ 2096569 1122 415 435836 507037 4145919 923 111103 271805 (by decide +kernel) ?_
 refine udZ 2096029 1710 414 435542 508639 4132139 931 113406 271508 (by decide +kernel) ?_
 refine udZ 2095441 2316 413 435239 510290 4118023 939 115734 271207 (by decide +kernel) ?_
 refine udZ 2094835 2930 412 434932 511963 4103781 947 118080 270902 (by decide +kernel) ?_
 refine udZ 2094221 3549 411 434622 513649 4089483 956 120659 270596 (by decide +kernel) ?_
 refine udZ 2093602 4171 410 434311 515344 4075150 965 123252 270289 (by decide +kernel) ?_
 refine udZ 2092980 4796 409 433999 517046 4060796 974 125860 269981 (by decide +kernel) ?_
 refine udZ 2092355 5424 408 433685 518757 4046421 984 128703 269671 (by decide +kernel) ?_
 refine udZ 2091727 6464 406 433165 521590 4022025 1000 133324 269105 (by decide +kernel) ?_
 refine udZ 2090687 7247 405 432773 523724 4004745 1012 136795 268752 (by decide +kernel) ?_
 refine udZ 2089904 8356 403 432219 526745 3979264 1030 141986 268165 (by decide +kernel) ?_
 refine udZ 2088795 9593 401 431600 530115 3951501 1051 148016 267539 (by decide +kernel) ?_
 refine udZ 2087558 10888 399 430953 533643 3922842 1073 154378 266896 (by decide +kernel) ?_
 refine udZ 2086263 12219 397 430287 537269 3893777 1097 161278 266236 (by decide +kernel) ?_
 refine udZ 2084932 14016 394 429389 542165 3854460 1132 171280 265296 (by decide +kernel) ?_
 refine udZ 2083135 16022 391 428386 547630 3811881 1172 182762 264285 (by decide +kernel) ?_
 refine udZ 2081129 16500 387 428147 548929 3757839 1244 203505 264245 (by decide +kernel) ?_
 exact unZ
private theorem uDzv : ulC 417246 500472 4020000000000000 178:=by
 refine udZ 2096974 941 417 435926 503455 4168754 907 106544 271865 (by decide +kernel) ?_
 refine udZ 2096210 1605 416 435594 505264 4153406 916 109110 271550 (by decide +kernel) ?_
 refine udZ 2095546 2235 415 435279 506980 4138758 924 111440 271243 (by decide +kernel) ?_
 refine udZ 2094916 2855 414 434969 508669 4124348 932 113771 270938 (by decide +kernel) ?_
 refine udZ 2094296 3473 413 434660 510353 4110008 941 116330 270633 (by decide +kernel) ?_
 refine udZ 2093678 4494 411 434150 513134 4085682 955 120403 270078 (by decide +kernel) ?_
 refine udZ 2092657 5258 410 433768 515216 4068535 966 123567 269735 (by decide +kernel) ?_
 refine udZ 2091893 6340 408 433227 518163 4043187 982 128190 269161 (by decide +kernel) ?_
 refine udZ 2090811 7543 406 432625 521441 4015613 1001 133629 268552 (by decide +kernel) ?_
 refine udZ 2089608 8798 404 431998 524860 3987192 1021 139385 267928 (by decide +kernel) ?_
 refine udZ 2088353 10083 402 431355 528361 3958407 1042 145440 267292 (by decide +kernel) ?_
 refine udZ 2087068 11391 400 430701 531924 3929412 1064 151791 266646 (by decide +kernel) ?_
 refine udZ 2085760 13150 397 429822 536716 3890256 1096 160967 265725 (by decide +kernel) ?_
 refine udZ 2084001 15107 394 428843 542048 3847943 1133 171589 264740 (by decide +kernel) ?_
 refine udZ 2082044 16500 391 428147 545842 3804244 1180 185049 264129 (by decide +kernel) ?_
 exact unZ
private theorem uDzw : ulC 418786 497381 4020000000000000 178:=by
 refine udZ 2096974 904 419 435945 500265 4188754 894 102799 271888 (by decide +kernel) ?_
 refine udZ 2096247 1553 418 435620 502033 4173665 902 105115 271577 (by decide +kernel) ?_
 refine udZ 2095598 2575 416 435109 504817 4149122 915 108887 271024 (by decide +kernel) ?_
 refine udZ 2094576 3330 415 434732 506874 4131968 925 111761 270687 (by decide +kernel) ?_
 refine udZ 2093821 4395 413 434199 509775 4106683 939 115838 270121 (by decide +kernel) ?_
 refine udZ 2092756 5574 411 433610 512987 4079228 956 120710 269526 (by decide +kernel) ?_
 refine udZ 2091577 6800 409 432997 516327 4050975 974 125884 268916 (by decide +kernel) ?_
 refine udZ 2090351 8049 407 432372 519730 4022393 993 131347 268297 (by decide +kernel) ?_
 refine udZ 2089102 9318 405 431738 523187 3993650 1013 137094 267671 (by decide +kernel) ?_
 refine udZ 2087833 10603 403 431095 526688 3964767 1033 142904 267036 (by decide +kernel) ?_
 refine udZ 2086548 12328 400 430233 531388 3925772 1063 151496 266133 (by decide +kernel) ?_
 refine udZ 2084823 14241 397 429276 536599 3883697 1098 161506 265170 (by decide +kernel) ?_
 refine udZ 2082910 16258 394 428268 542095 3840306 1136 172422 264168 (by decide +kernel) ?_
 refine udZ 2080893 16500 390 428147 542750 3786187 1205 192271 264275 (by decide +kernel) ?_
 exact unZ
theorem uDzt {l c:ℕ} (lo:178≤c) (hi:c≤221) (s:36*l≤c):uvC l c 4020000000000000:=by
 refine ⟨⟨_,?_,_,uDip,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(39514),6,by omega,by omega,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDzu
 ·exact una (by exact_mod_cast lo) uDzv
 ·exact una (by exact_mod_cast lo) uDzw
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end ProofsUnitTickets72x0
end
