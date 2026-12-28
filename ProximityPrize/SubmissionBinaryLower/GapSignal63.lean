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
 min D.n0 ((316901 + 2*D.n3 - (D.W_F + 1 - 5*wY))/4)

theorem uAe6 (D:ubN) : u0P D ≤ D.n0 := min_le_left _ _

theorem uCHw (D:ubN) :
  u0P D=0 ∨ 4*u0P D + (D.W_F + 1 - 5*wY) ≤ 316901 + 2*D.n3 := by
 unfold u0P
 omega

/-- Keep a witness to the original agreements, so the scalar argument
can account for their orders even after the zero-order sites are removed. -/
def uzw (D:ubN) (F:Finset I):Prop:=
 1476900≤(F \ (Finset.univ.filter fun i=>D.k i=0)).card+u0P D ∧
 ∃A:Finset I,1476900≤A.card ∧ G_val D.W_F D.k A<80501 ∧
  ∀i∈A,D.k i≠0→i∈F

theorem uAe8 (D:ubN) (A F:Finset I)
  (many:1476900≤A.card)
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
 change 1476900≤(F\Z₀).card + min D.n0 ((316901 + 2*D.n3 - (D.W_F+1-5*1048575))/4)
 have hw:D.W_F+1≥5*1048575:=D.hWF_lo
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end ProofsGapSignal63

section ProofsUnitTickets72x0
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
private theorem uDza : ulC 458532 504378 12000000000000000 0:=by
 refine udZ 2097152 8164 459 432315 527093 4590000 672 41355 267356 (by decide +kernel) ?_
 refine udZ 2088987 16500 444 428147 549801 4382845 736 59606 263251 (by decide +kernel) ?_
 exact unZ
private theorem uDzb : ulC 460062 501287 12000000000000000 0:=by
 refine udZ 2097152 7836 461 432479 523109 4610000 666 39660 267559 (by decide +kernel) ?_
 refine udZ 2089315 16500 446 428147 546712 4405141 726 56859 263210 (by decide +kernel) ?_
 exact unZ
private theorem uDzc : ulC 461602 498196 12000000000000000 0:=by
 refine udZ 2097152 8006 462 432394 520483 4620000 662 38593 267454 (by decide +kernel) ?_
 refine udZ 2089145 16500 448 428147 543623 4423951 718 54663 263231 (by decide +kernel) ?_
 exact unZ
theorem uDzV {l c:ℕ} (lo:0≤c) (hi:c≤118) (s:3*l≤c):uvC l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,uAmr,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-3302),39,by omega,by omega,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDza
 ·exact una (by exact_mod_cast lo) uDzb
 ·exact una (by exact_mod_cast lo) uDzc
private theorem uDzd : ulC 455230 504328 8000000000000000 0:=by
 refine udZ 2097152 185 456 436304 505289 4560000 706 49764 272313 (by decide +kernel) ?_
 refine udZ 2096966 717 455 436038 506738 4548698 709 50655 272005 (by decide +kernel) ?_
 refine udZ 2096434 1385 454 435704 508558 4534974 713 51816 271658 (by decide +kernel) ?_
 refine udZ 2095766 2103 453 435345 510514 4520298 717 53009 271297 (by decide +kernel) ?_
 refine udZ 2095048 2838 452 434978 512517 4505272 721 54217 270932 (by decide +kernel) ?_
 refine udZ 2094313 3576 451 434609 514528 4490127 726 55636 270568 (by decide +kernel) ?_
 refine udZ 2093575 4759 449 434017 517751 4464961 734 57936 269926 (by decide +kernel) ?_
 refine udZ 2092392 6107 447 433343 521423 4436680 743 60550 269241 (by decide +kernel) ?_
 refine udZ 2091044 7509 445 432642 525243 4407244 753 63425 268543 (by decide +kernel) ?_
 refine udZ 2089642 9362 442 431716 530291 4367430 766 67240 267574 (by decide +kernel) ?_
 refine udZ 2087789 11374 439 430710 535773 4324459 782 71823 266565 (by decide +kernel) ?_
 refine udZ 2085777 13868 435 429463 542568 4270375 803 77850 265279 (by decide +kernel) ?_
 refine udZ 2083283 16500 431 428147 549738 4212917 827 84736 263972 (by decide +kernel) ?_
 exact unZ
private theorem uDze : ulC 456760 501237 8000000000000000 0:=by
 refine udZ 2097152 434 457 436180 502878 4570000 701 48436 272158 (by decide +kernel) ?_
 refine udZ 2096717 1069 456 435862 504608 4556955 705 49569 271818 (by decide +kernel) ?_
 refine udZ 2096082 1780 455 435507 506545 4542510 709 50745 271458 (by decide +kernel) ?_
 refine udZ 2095371 2518 454 435138 508556 4527533 713 51941 271090 (by decide +kernel) ?_
 refine udZ 2094633 3264 453 434765 510588 4512367 717 53148 270721 (by decide +kernel) ?_
 refine udZ 2093887 4458 451 434168 513841 4487145 725 55430 270074 (by decide +kernel) ?_
 refine udZ 2092693 5818 449 433488 517546 4458787 734 58023 269382 (by decide +kernel) ?_
 refine udZ 2091333 7233 447 432780 521402 4429267 743 60674 268677 (by decide +kernel) ?_
 refine udZ 2089918 9100 444 431847 526488 4389362 756 64457 267701 (by decide +kernel) ?_
 refine udZ 2088051 11125 441 430834 532005 4346293 772 69002 266685 (by decide +kernel) ?_
 refine udZ 2086026 13632 437 429581 538835 4292118 792 74774 265394 (by decide +kernel) ?_
 refine udZ 2083519 16307 433 428243 546123 4234569 815 81386 264060 (by decide +kernel) ?_
 refine udZ 2080844 16500 428 428147 546644 4165844 858 93344 264281 (by decide +kernel) ?_
 exact unZ
private theorem uDzf : ulC 458300 498146 8000000000000000 0:=by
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
theorem uAnC {l c:ℕ} (lo:0≤c) (hi:c≤118) (s:8*l≤c):uvC l c 8000000000000000:=by
 refine ⟨⟨_,?_,_,uBPJ,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(0),14,by omega,by omega,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDzd
 ·exact una (by exact_mod_cast lo) uDze
 ·exact una (by exact_mod_cast lo) uDzf
private theorem uDzX : ulC 455230 504306 8000000000000000 0:=by
 refine udZ 2097152 190 456 436302 505280 4560000 706 49764 272311 (by decide +kernel) ?_
 refine udZ 2096961 724 455 436035 506735 4548663 709 50655 272002 (by decide +kernel) ?_
 refine udZ 2096427 1393 454 435700 508558 4534925 713 51817 271654 (by decide +kernel) ?_
 refine udZ 2095758 2112 453 435341 510517 4520242 717 53010 271293 (by decide +kernel) ?_
 refine udZ 2095039 2846 452 434974 512517 4505209 721 54219 270928 (by decide +kernel) ?_
 refine udZ 2094305 3584 451 434605 514527 4490071 726 55637 270564 (by decide +kernel) ?_
 refine udZ 2093567 4767 449 434013 517750 4464905 734 57937 269922 (by decide +kernel) ?_
 refine udZ 2092384 6115 447 433339 521423 4436624 743 60551 269237 (by decide +kernel) ?_
 refine udZ 2091036 7517 445 432638 525243 4407188 752 63223 268539 (by decide +kernel) ?_
 refine udZ 2089634 9370 442 431712 530291 4367374 766 67241 267570 (by decide +kernel) ?_
 refine udZ 2087781 11382 439 430706 535773 4324403 782 71824 266561 (by decide +kernel) ?_
 refine udZ 2085769 13877 435 429458 542570 4270319 803 77851 265274 (by decide +kernel) ?_
 refine udZ 2083274 16500 431 428147 549716 4212854 827 84739 263973 (by decide +kernel) ?_
 exact unZ
private theorem uDzY : ulC 456760 501215 8000000000000000 0:=by
 refine udZ 2097152 440 457 436177 502872 4570000 701 48436 272155 (by decide +kernel) ?_
 refine udZ 2096711 1077 456 435858 504607 4556913 705 49569 271814 (by decide +kernel) ?_
 refine udZ 2096074 1788 455 435503 506545 4542454 709 50746 271454 (by decide +kernel) ?_
 refine udZ 2095363 2526 454 435134 508555 4527477 713 51942 271086 (by decide +kernel) ?_
 refine udZ 2094625 3272 453 434761 510588 4512311 717 53149 270717 (by decide +kernel) ?_
 refine udZ 2093879 4466 451 434164 513841 4487089 725 55431 270070 (by decide +kernel) ?_
 refine udZ 2092685 5826 449 433484 517546 4458731 734 58024 269378 (by decide +kernel) ?_
 refine udZ 2091325 7242 447 432776 521404 4429211 743 60675 268674 (by decide +kernel) ?_
 refine udZ 2089909 9108 444 431843 526488 4389299 756 64459 267698 (by decide +kernel) ?_
 refine udZ 2088043 11133 441 430830 532005 4346237 772 69003 266681 (by decide +kernel) ?_
 refine udZ 2086018 13640 437 429577 538835 4292062 792 74775 265390 (by decide +kernel) ?_
 refine udZ 2083511 16315 433 428239 546123 4234513 815 81387 264056 (by decide +kernel) ?_
 refine udZ 2080836 16500 428 428147 546622 4165788 858 93347 264282 (by decide +kernel) ?_
 exact unZ
private theorem uDzZ : ulC 458300 498124 8000000000000000 0:=by
 refine udZ 2097152 221 459 436286 499186 4590000 694 46469 272291 (by decide +kernel) ?_
 refine udZ 2096930 776 458 436009 500698 4578446 697 47355 271974 (by decide +kernel) ?_
 refine udZ 2096375 1461 457 435666 502564 4564561 701 48506 271618 (by decide +kernel) ?_
 refine udZ 2095690 2194 456 435300 504561 4549766 705 49686 271250 (by decide +kernel) ?_
 refine udZ 2094957 2944 455 434925 506605 4534635 709 50881 270878 (by decide +kernel) ?_
 refine udZ 2094207 4150 453 434322 509890 4509385 716 52945 270224 (by decide +kernel) ?_
 refine udZ 2093001 5525 451 433634 513637 4480943 725 55518 269524 (by decide +kernel) ?_
 refine udZ 2091626 6954 449 432920 517530 4451318 734 58148 268814 (by decide +kernel) ?_
 refine udZ 2090197 8837 446 431978 522660 4411315 747 61901 267828 (by decide +kernel) ?_
 refine udZ 2088314 10877 443 430958 528218 4368134 762 66208 266805 (by decide +kernel) ?_
 refine udZ 2086274 13397 439 429698 535084 4313854 781 71726 265507 (by decide +kernel) ?_
 refine udZ 2083754 16082 435 428356 542399 4256214 804 78282 264170 (by decide +kernel) ?_
 refine udZ 2081069 16500 430 428147 543533 4187419 844 89455 264253 (by decide +kernel) ?_
 exact unZ
theorem uDzW {l c:ℕ} (lo:0≤c) (hi:c≤118) (s:36*l≤c):uvC l c 8000000000000000:=by
 refine ⟨⟨_,?_,_,uBPJ,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(0),3,by omega,by omega,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDzX
 ·exact una (by exact_mod_cast lo) uDzY
 ·exact una (by exact_mod_cast lo) uDzZ
private theorem uDzl : ulC 460182 504418 12000000000000000 119:=by
 refine udZ 2097033 7706 460 432544 525885 4599167 670 40753 267655 (by decide +kernel) ?_
 refine udZ 2089445 16500 447 428147 549844 4416051 721 55505 263193 (by decide +kernel) ?_
 exact unZ
private theorem uDzm : ulC 461712 501327 12000000000000000 119:=by
 refine udZ 2097033 7372 462 432711 521886 4619167 664 39062 267862 (by decide +kernel) ?_
 refine udZ 2089779 16500 449 428147 546755 4438389 712 52997 263151 (by decide +kernel) ?_
 exact unZ
private theorem uDzn : ulC 463252 498236 12000000000000000 119:=by
 refine udZ 2097033 7026 464 432884 517853 4639167 658 37383 268076 (by decide +kernel) ?_
 refine udZ 2090125 16411 451 428191 543424 4460811 703 50522 263162 (by decide +kernel) ?_
 refine udZ 2080740 16500 434 428147 543649 4225116 822 83297 264294 (by decide +kernel) ?_
 exact unZ
theorem uDzg {l c:ℕ} (lo:119≤c) (hi:c≤177) (s:3*l≤c):uvC l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,uAmr,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-4952),59,by omega,by omega,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDzl
 ·exact una (by exact_mod_cast lo) uDzm
 ·exact una (by exact_mod_cast lo) uDzn
private theorem uDzp : ulC 438337 504344 6300000000000000 119:=by
 refine udZ 2097033 2022 439 435386 510295 4389167 775 69216 271184 (by decide +kernel) ?_
 refine udZ 2095129 4412 435 434191 516807 4335839 795 75004 269942 (by decide +kernel) ?_
 refine udZ 2092739 6968 431 432913 523770 4279109 818 81638 268662 (by decide +kernel) ?_
 refine udZ 2090183 9998 426 431398 532025 4211217 848 90254 267111 (by decide +kernel) ?_
 refine udZ 2087153 13205 421 429794 540762 4140007 883 100262 265513 (by decide +kernel) ?_
 refine udZ 2083946 16500 415 428147 549738 4057558 930 113649 263888 (by decide +kernel) ?_
 exact unZ
private theorem uDzq : ulC 439867 501253 6300000000000000 119:=by
 refine udZ 2097033 2331 440 435231 508048 4399167 769 67572 270991 (by decide +kernel) ?_
 refine udZ 2094820 4840 436 433977 514883 4343676 790 73608 269716 (by decide +kernel) ?_
 refine udZ 2092311 7442 432 432676 521972 4286113 813 80242 268423 (by decide +kernel) ?_
 refine udZ 2089709 10488 427 431153 530271 4217899 842 88623 266868 (by decide +kernel) ?_
 refine udZ 2086663 14120 421 429337 540166 4136577 882 100015 265011 (by decide +kernel) ?_
 refine udZ 2083031 16500 415 428147 546647 4051153 935 115104 264004 (by decide +kernel) ?_
 exact unZ
private theorem uDzr : ulC 441407 498162 6300000000000000 119:=by
 refine udZ 2097033 2213 442 435290 504637 4419167 760 65035 271064 (by decide +kernel) ?_
 refine udZ 2094938 4686 438 434054 511375 4364502 780 70789 269797 (by decide +kernel) ?_
 refine udZ 2092465 7701 433 432546 519588 4297191 806 78294 268242 (by decide +kernel) ?_
 refine udZ 2089450 10899 428 430947 528301 4226086 836 86943 266646 (by decide +kernel) ?_
 refine udZ 2086252 14584 422 429105 538340 4143700 875 98112 264777 (by decide +kernel) ?_
 refine udZ 2082567 16500 416 428147 543557 4057905 931 113924 264063 (by decide +kernel) ?_
 exact unZ
theorem uDzo {l c:ℕ} (lo:119≤c) (hi:c≤177) (s:8*l≤c):uvC l c 6300000000000000:=by
 refine ⟨⟨_,?_,_,uDim,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(16893),22,by omega,by omega,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDzp
 ·exact una (by exact_mod_cast lo) uDzq
 ·exact una (by exact_mod_cast lo) uDzr
private theorem uDzi : ulC 428860 504308 5064000000000000 119:=by
 refine udZ 2097033 849 429 435972 507052 4289167 832 85179 271914 (by decide +kernel) ?_
 refine udZ 2096302 1516 428 435639 508869 4274050 839 87182 271594 (by decide +kernel) ?_
 refine udZ 2095635 2161 427 435316 510626 4259381 845 88966 271277 (by decide +kernel) ?_
 refine udZ 2094990 3206 425 434794 513473 4234866 857 92373 270711 (by decide +kernel) ?_
 refine udZ 2093945 3984 424 434405 515593 4217551 865 94712 270361 (by decide +kernel) ?_
 refine udZ 2093167 5078 422 433858 518573 4192105 877 98202 269781 (by decide +kernel) ?_
 refine udZ 2092073 6286 420 433254 521864 4164447 891 102243 269171 (by decide +kernel) ?_
 refine udZ 2090865 7538 418 432628 525275 4135991 907 106788 268549 (by decide +kernel) ?_
 refine udZ 2089613 8809 416 431992 528738 4107227 923 111388 267920 (by decide +kernel) ?_
 refine udZ 2088342 10094 414 431350 532239 4078330 940 116258 267287 (by decide +kernel) ?_
 refine udZ 2087057 11807 411 430493 536905 4039335 963 122899 266390 (by decide +kernel) ?_
 refine udZ 2085344 13692 408 429551 542041 3997344 990 130655 265443 (by decide +kernel) ?_
 refine udZ 2083459 15662 405 428566 547408 3954149 1021 139470 264466 (by decide +kernel) ?_
 refine udZ 2081489 16500 401 428147 549688 3900359 1071 153755 264199 (by decide +kernel) ?_
 exact unZ
private theorem uDzj : ulC 430390 501217 5064000000000000 119:=by
 refine udZ 2097033 782 431 436006 503780 4309167 821 82062 271957 (by decide +kernel) ?_
 refine udZ 2096369 1833 429 435480 506643 4284519 831 84993 271387 (by decide +kernel) ?_
 refine udZ 2095318 2614 428 435090 508771 4267162 839 87290 271037 (by decide +kernel) ?_
 refine udZ 2094537 3706 426 434544 511746 4241695 851 90718 270458 (by decide +kernel) ?_
 refine udZ 2093445 4910 424 433942 515026 4214051 864 94473 269850 (by decide +kernel) ?_
 refine udZ 2092241 6154 422 433320 518415 4185623 878 98508 269231 (by decide +kernel) ?_
 refine udZ 2090997 7416 420 432689 521854 4156915 893 102807 268608 (by decide +kernel) ?_
 refine udZ 2089735 8687 418 432053 525316 4128081 908 107153 267980 (by decide +kernel) ?_
 refine udZ 2088464 10380 415 431207 529928 4089184 930 113452 267094 (by decide +kernel) ?_
 refine udZ 2086771 12236 412 430279 534985 4047333 955 120622 266162 (by decide +kernel) ?_
 refine udZ 2084915 14168 409 429313 540248 4004341 982 128388 265204 (by decide +kernel) ?_
 refine udZ 2082983 16500 405 428147 546601 3950817 1020 139199 264010 (by decide +kernel) ?_
 exact unZ
private theorem uDzk : ulC 431930 498126 5064000000000000 119:=by
 refine udZ 2097033 1122 432 435836 501617 4319167 815 80340 271745 (by decide +kernel) ?_
 refine udZ 2096029 2294 430 435250 504810 4292139 826 83553 271144 (by decide +kernel) ?_
 refine udZ 2094857 3526 428 434634 508166 4263935 838 87049 270529 (by decide +kernel) ?_
 refine udZ 2093625 4778 426 434008 511577 4235311 851 90806 269909 (by decide +kernel) ?_
 refine udZ 2092373 6038 424 433378 515010 4206547 865 94817 269287 (by decide +kernel) ?_
 refine udZ 2091113 7303 422 432745 518456 4177727 879 98869 268662 (by decide +kernel) ?_
 refine udZ 2089848 8982 419 431906 523030 4138872 899 104622 267783 (by decide +kernel) ?_
 refine udZ 2088169 10818 416 430988 528032 4097119 922 111224 266861 (by decide +kernel) ?_
 refine udZ 2086333 12721 413 430036 533217 4054267 948 118623 265917 (by decide +kernel) ?_
 refine udZ 2084430 14666 410 429064 538516 4010946 975 126371 264958 (by decide +kernel) ?_
 refine udZ 2082485 16500 406 428147 543511 3957331 1014 137523 264073 (by decide +kernel) ?_
 exact unZ
theorem uDzh {l c:ℕ} (lo:119≤c) (hi:c≤177) (s:36*l≤c):uvC l c 5064000000000000:=by
 refine ⟨⟨_,?_,_,uDio,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(26370),4,by omega,by omega,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDzi
 ·exact una (by exact_mod_cast lo) uDzj
 ·exact una (by exact_mod_cast lo) uDzk
private theorem uDzx : ulC 461413 504446 12000000000000000 178:=by
 refine udZ 2096974 6715 462 433039 523214 4618754 666 39521 268275 (by decide +kernel) ?_
 refine udZ 2090436 15370 450 428712 546795 4452988 709 52066 263763 (by decide +kernel) ?_
 refine udZ 2081781 16500 434 428147 549859 4232403 817 81920 264162 (by decide +kernel) ?_
 exact unZ
private theorem uDzy : ulC 462943 501355 12000000000000000 178:=by
 refine udZ 2096974 6883 463 432955 520582 4628754 662 38455 268171 (by decide +kernel) ?_
 refine udZ 2090268 15654 451 428570 544479 4461812 704 50774 263610 (by decide +kernel) ?_
 refine udZ 2081497 16500 435 428147 546769 4240415 813 80780 264198 (by decide +kernel) ?_
 exact unZ
private theorem uDzz : ulC 464483 498264 12000000000000000 178:=by
 refine udZ 2096974 6530 465 433132 516530 4648754 656 36781 268391 (by decide +kernel) ?_
 refine udZ 2090621 15238 453 428778 540256 4484283 696 48550 263821 (by decide +kernel) ?_
 refine udZ 2081913 16500 438 428147 543681 4273327 795 75755 264146 (by decide +kernel) ?_
 exact unZ
theorem uDzs {l c:ℕ} (lo:178≤c) (hi:c≤221) (s:3*l≤c):uvC l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,uAmr,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-6183),73,by omega,by omega,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDzx
 ·exact una (by exact_mod_cast lo) uDzy
 ·exact una (by exact_mod_cast lo) uDzz
private theorem uDz1 : ulC 429970 504354 5250000000000000 178:=by
 refine udZ 2096974 1336 430 435729 508426 4298754 825 83220 271619 (by decide +kernel) ?_
 refine udZ 2095815 2569 428 435112 511786 4270641 837 86710 271000 (by decide +kernel) ?_
 refine udZ 2094582 3828 426 434483 515216 4242010 850 90465 270376 (by decide +kernel) ?_
 refine udZ 2093323 5096 424 433849 518670 4213197 864 94475 269750 (by decide +kernel) ?_
 refine udZ 2092055 6780 421 433007 523258 4174321 883 99957 268867 (by decide +kernel) ?_
 refine udZ 2090371 8620 418 432087 528271 4132533 905 106278 267941 (by decide +kernel) ?_
 refine udZ 2088531 10524 415 431135 533458 4089653 929 113169 266997 (by decide +kernel) ?_
 refine udZ 2086627 12466 412 430164 538749 4046325 955 120618 266038 (by decide +kernel) ?_
 refine udZ 2084685 14862 408 428966 545276 3992731 989 130372 264804 (by decide +kernel) ?_
 refine udZ 2082289 16500 404 428147 549737 3935959 1034 143234 264098 (by decide +kernel) ?_
 exact unZ
private theorem uDz2 : ulC 431500 501263 5250000000000000 178:=by
 refine udZ 2096974 1262 432 435766 505136 4318754 814 80123 271665 (by decide +kernel) ?_
 refine udZ 2095889 2470 430 435162 508427 4291159 826 83564 271053 (by decide +kernel) ?_
 refine udZ 2094681 3720 428 434537 511832 4262703 838 87068 270430 (by decide +kernel) ?_
 refine udZ 2093431 5394 425 433700 516393 4223953 856 92234 269551 (by decide +kernel) ?_
 refine udZ 2091757 7221 422 432786 521370 4182235 876 98012 268630 (by decide +kernel) ?_
 refine udZ 2089930 9110 419 431842 526516 4139446 898 104344 267694 (by decide +kernel) ?_
 refine udZ 2088041 11029 416 430882 531745 4096223 922 111220 266746 (by decide +kernel) ?_
 refine udZ 2086122 13390 412 429702 538177 4042790 954 120352 265531 (by decide +kernel) ?_
 refine udZ 2083761 15940 408 428427 545124 3986263 990 130677 264257 (by decide +kernel) ?_
 refine udZ 2081211 16500 403 428147 546645 3918413 1053 148615 264235 (by decide +kernel) ?_
 exact unZ
private theorem uDz3 : ulC 433040 498172 5250000000000000 178:=by
 refine udZ 2096974 1598 433 435598 502962 4328754 808 78413 271456 (by decide +kernel) ?_
 refine udZ 2095553 2926 431 434934 506580 4298807 820 81921 270812 (by decide +kernel) ?_
 refine udZ 2094225 4628 428 434083 511216 4259511 837 86827 269924 (by decide +kernel) ?_
 refine udZ 2092523 6464 425 433165 516218 4217597 856 92321 269003 (by decide +kernel) ?_
 refine udZ 2090687 8349 422 432222 521354 4174745 877 98356 268068 (by decide +kernel) ?_
 refine udZ 2088802 10258 419 431268 526555 4131550 900 104923 267127 (by decide +kernel) ?_
 refine udZ 2086893 12601 415 430096 532938 4078187 929 113279 265920 (by decide +kernel) ?_
 refine udZ 2084550 15123 411 428835 539809 4021786 964 123238 264660 (by decide +kernel) ?_
 refine udZ 2082028 16500 406 428147 543557 3954132 1018 138626 264131 (by decide +kernel) ?_
 exact unZ
theorem uDz0 {l c:ℕ} (lo:178≤c) (hi:c≤221) (s:8*l≤c):uvC l c 5250000000000000:=by
 refine ⟨⟨_,?_,_,uDin,by unfold uxU;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(25260),27,by omega,by omega,?_,?_,?_⟩
 ·exact una (by exact_mod_cast lo) uDz1
 ·exact una (by exact_mod_cast lo) uDz2
 ·exact una (by exact_mod_cast lo) uDz3
private theorem uDzu : ulC 415716 504312 4020000000000000 178:=by
 refine udZ 2096974 398 416 436198 505813 4158754 917 109334 272204 (by decide +kernel) ?_
 refine udZ 2096753 874 415 435960 507110 4147207 923 111094 271936 (by decide +kernel) ?_
 refine udZ 2096277 1040 415 435877 507563 4143875 925 111676 271894 (by decide +kernel) ?_
 refine udZ 2096111 1498 414 435648 508810 4132713 931 113428 271630 (by decide +kernel) ?_
 refine udZ 2095653 1658 414 435568 509246 4129507 933 114008 271589 (by decide +kernel) ?_
 refine udZ 2095493 2114 413 435340 510488 4118387 939 115767 271326 (by decide +kernel) ?_
 refine udZ 2095037 2676 412 435059 512019 4105195 947 118065 271035 (by decide +kernel) ?_
 refine udZ 2094475 3276 411 434759 513654 4091261 956 120628 270734 (by decide +kernel) ?_
 refine udZ 2093875 3892 410 434451 515332 4077061 965 123216 270428 (by decide +kernel) ?_
 refine udZ 2093259 4514 409 434140 517027 4062749 974 125821 270120 (by decide +kernel) ?_
 refine udZ 2092637 5141 408 433826 518735 4048395 983 128440 269810 (by decide +kernel) ?_
 refine udZ 2092010 5772 407 433511 520454 4034006 993 131297 269499 (by decide +kernel) ?_
 refine udZ 2091379 6406 406 433194 522181 4019589 1002 133946 269186 (by decide +kernel) ?_
 refine udZ 2090745 7045 405 432874 523922 4005151 1013 137056 268870 (by decide +kernel) ?_
 refine udZ 2090106 7687 404 432553 525671 3990678 1023 139958 268553 (by decide +kernel) ?_
 refine udZ 2089464 8750 402 432022 528567 3966184 1041 145126 267977 (by decide +kernel) ?_
 refine udZ 2088401 9976 400 431409 531907 3938743 1062 151169 267353 (by decide +kernel) ?_
 refine udZ 2087175 11274 398 430760 535443 3910161 1085 157785 266705 (by decide +kernel) ?_
 refine udZ 2085877 12613 396 430090 539092 3881075 1109 164720 266042 (by decide +kernel) ?_
 refine udZ 2084538 13984 394 429405 542827 3851702 1135 172200 265365 (by decide +kernel) ?_
 refine udZ 2083167 15832 391 428481 547862 3812105 1173 183055 264399 (by decide +kernel) ?_
 refine udZ 2081319 16500 388 428147 549679 3769169 1227 198638 264221 (by decide +kernel) ?_
 exact unZ
private theorem uDzv : ulC 417246 501221 4020000000000000 178:=by
 refine udZ 2096974 757 417 436018 503702 4168754 908 106807 271979 (by decide +kernel) ?_
 refine udZ 2096394 1357 416 435718 505337 4154694 916 109101 271680 (by decide +kernel) ?_
 refine udZ 2095794 1965 415 435414 506993 4140494 924 111411 271379 (by decide +kernel) ?_
 refine udZ 2095186 2578 414 435108 508663 4126238 932 113736 271076 (by decide +kernel) ?_
 refine udZ 2094573 3193 413 434800 510339 4111947 940 116073 270772 (by decide +kernel) ?_
 refine udZ 2093958 3810 412 434492 512020 4097642 949 118642 270468 (by decide +kernel) ?_
 refine udZ 2093341 4430 411 434182 513709 4083323 958 121224 270162 (by decide +kernel) ?_
 refine udZ 2092721 5053 410 433870 515406 4068983 967 123819 269853 (by decide +kernel) ?_
 refine udZ 2092098 5678 409 433558 517109 4054622 976 126428 269546 (by decide +kernel) ?_
 refine udZ 2091473 6307 408 433243 518822 4040247 985 129050 269235 (by decide +kernel) ?_
 refine udZ 2090844 7349 406 432722 521661 4015844 1001 133674 268668 (by decide +kernel) ?_
 refine udZ 2089802 8133 405 432330 523797 3998550 1014 137370 268315 (by decide +kernel) ?_
 refine udZ 2089018 9244 403 431775 526824 3973062 1032 142564 267727 (by decide +kernel) ?_
 refine udZ 2087907 10483 401 431155 530199 3945285 1053 148598 267101 (by decide +kernel) ?_
 refine udZ 2086668 11780 399 430507 533733 3916612 1075 154964 266457 (by decide +kernel) ?_
 refine udZ 2085371 13114 397 429840 537367 3887533 1100 162097 265797 (by decide +kernel) ?_
 refine udZ 2084037 14914 394 428940 542271 3848195 1134 171876 264855 (by decide +kernel) ?_
 refine udZ 2082237 16500 391 428147 546591 3805595 1178 184472 264104 (by decide +kernel) ?_
 exact unZ
private theorem uDzw : ulC 418786 498130 4020000000000000 178:=by
 refine udZ 2096974 720 419 436037 500512 4188754 894 102843 272003 (by decide +kernel) ?_
 refine udZ 2096431 1306 418 435744 502109 4174953 902 105106 271708 (by decide +kernel) ?_
 refine udZ 2095845 1907 417 435443 503746 4160851 909 107174 271409 (by decide +kernel) ?_
 refine udZ 2095244 2515 416 435139 505402 4146644 917 109475 271107 (by decide +kernel) ?_
 refine udZ 2094636 3126 415 434834 507067 4132388 925 111790 270806 (by decide +kernel) ?_
 refine udZ 2094025 3740 414 434527 508740 4118111 934 114335 270503 (by decide +kernel) ?_
 refine udZ 2093411 4356 413 434219 510418 4103813 942 116674 270199 (by decide +kernel) ?_
 refine udZ 2092795 5377 411 433708 513199 4079501 957 120968 269642 (by decide +kernel) ?_
 refine udZ 2091774 6141 410 433326 515281 4062354 968 124134 269299 (by decide +kernel) ?_
 refine udZ 2091010 7224 408 432785 518231 4037006 984 128759 268725 (by decide +kernel) ?_
 refine udZ 2089927 8428 406 432183 521511 4009425 1002 133979 268117 (by decide +kernel) ?_
 refine udZ 2088723 9685 404 431554 524936 3980997 1022 139737 267491 (by decide +kernel) ?_
 refine udZ 2087466 10972 402 430911 528442 3952198 1044 146020 266855 (by decide +kernel) ?_
 refine udZ 2086179 12282 400 430256 532011 3923189 1066 152376 266209 (by decide +kernel) ?_
 refine udZ 2084869 14044 397 429375 536811 3884019 1098 161556 265286 (by decide +kernel) ?_
 refine udZ 2083107 16005 394 428394 542154 3841685 1136 172414 264299 (by decide +kernel) ?_
 refine udZ 2081146 16500 390 428147 543499 3787958 1202 191419 264243 (by decide +kernel) ?_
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
