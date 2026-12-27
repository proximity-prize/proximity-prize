import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.UnitChain72
set_option linter.all false
set_option Elab.async false
section ProofsGapSignal63
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open B6407Table4Common B6407Table4Common.KerD45Data B6401Params B6401FactorBound
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
local notation "I" => BinaryIRSProfile.Index

/-- Upper bound on the number of missing agreements after removing the locations of order zero. -/
noncomputable def gapLoss63 (D:KerD45Data) :=
 min D.n0 ((317381 + 2*D.n3 - (D.W_F + 1 - 5*wY))/4)

theorem gapLoss63_le (D:KerD45Data) : gapLoss63 D ≤ D.n0 := min_le_left _ _

theorem gapLoss63_or (D:KerD45Data) :
  gapLoss63 D=0 ∨ 4*gapLoss63 D + (D.W_F + 1 - 5*wY) ≤ 317381 + 2*D.n3 := by
 unfold gapLoss63
 omega

/-- Keep a witness to the original agreements, so the scalar argument
can account for their orders even after the zero-order sites are removed. -/
def FullSignal67 (D:KerD45Data) (F:Finset I):Prop:=
 1477060≤(F \ (Finset.univ.filter fun i=>D.k i=0)).card+gapLoss63 D ∧
 ∃A:Finset I,1477060≤A.card ∧ G_val D.W_F D.k A<80501 ∧
  ∀i∈A,D.k i≠0→i∈F

theorem gapSignal63 (D:KerD45Data) (A F:Finset I)
  (many:1477060≤A.card)
  (gap:G_val D.W_F D.k A<80501)
  (covers:∀i∈A,D.k i≠0→i∈F):
  FullSignal67 D F:=by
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
 change 1477060≤(F\Z₀).card + min D.n0 ((317381 + 2*D.n3 - (D.W_F+1-5*1048575))/4)
 have hw:D.W_F+1≥5*1048575:=D.hWF_lo
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end ProofsGapSignal63

section ProofsUnitTickets72x0
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
private theorem unitBuy0x3row0 : UnitChain72 459302 502880 12000000000000000 0:=by
 refine unitStep72 2097152 7992 460 432401 525127 4600000 669 40507 267463 (by decide +kernel) ?_
 refine unitStep72 2089159 16500 445 428147 548304 4394049 730 58028 263229 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy0x3row1 : UnitChain72 461602 498234 12000000000000000 0:=by
 refine unitStep72 2097152 7997 462 432398 520496 4620000 661 38402 267459 (by decide +kernel) ?_
 refine unitStep72 2089154 16500 448 428147 543661 4424014 717 54462 263230 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy0x3 {l c:ℕ} (lo:0≤c) (hi:c≤118) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-3302),39,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy0x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy0x3row1
private theorem unitBuy0x8row0 : UnitChain72 456000 502830 8000000000000000 0:=by
 refine unitStep72 2097152 529 456 436132 504729 4560000 704 49328 272098 (by decide +kernel) ?_
 refine unitStep72 2096622 741 456 436026 505306 4556290 706 49828 272035 (by decide +kernel) ?_
 refine unitStep72 2096410 1283 455 435755 506783 4544806 708 50525 271724 (by decide +kernel) ?_
 refine unitStep72 2095868 1954 454 435420 508611 4531012 712 51688 271377 (by decide +kernel) ?_
 refine unitStep72 2095197 2673 453 435060 510570 4516315 716 52881 271015 (by decide +kernel) ?_
 refine unitStep72 2094478 3408 452 434693 512573 4501282 721 54290 270651 (by decide +kernel) ?_
 refine unitStep72 2093743 4594 450 434100 515804 4476137 728 56378 270008 (by decide +kernel) ?_
 refine unitStep72 2092557 5947 448 433423 519490 4447835 738 59182 269319 (by decide +kernel) ?_
 refine unitStep72 2091204 7355 446 432719 523326 4418364 748 62045 268618 (by decide +kernel) ?_
 refine unitStep72 2089796 9214 443 431790 528391 4378508 760 65641 267646 (by decide +kernel) ?_
 refine unitStep72 2087937 11232 440 430781 533889 4335495 776 70203 266634 (by decide +kernel) ?_
 refine unitStep72 2085919 13732 436 429531 540700 4281369 796 75997 265345 (by decide +kernel) ?_
 refine unitStep72 2083419 16404 432 428195 547980 4223869 820 82843 264014 (by decide +kernel) ?_
 refine unitStep72 2080747 16500 427 428147 548236 4155165 864 95088 264294 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy0x8row1 : UnitChain72 458300 498184 8000000000000000 0:=by
 refine unitStep72 2097152 207 459 436293 499208 4590000 694 46471 272299 (by decide +kernel) ?_
 refine unitStep72 2096944 756 458 436019 500703 4578544 696 47156 271984 (by decide +kernel) ?_
 refine unitStep72 2096395 1439 457 435677 502564 4564701 700 48305 271629 (by decide +kernel) ?_
 refine unitStep72 2095712 2172 456 435311 504561 4549920 704 49485 271261 (by decide +kernel) ?_
 refine unitStep72 2094979 2922 455 434936 506605 4534789 709 50879 270889 (by decide +kernel) ?_
 refine unitStep72 2094229 3674 454 434560 508654 4519539 714 52283 270517 (by decide +kernel) ?_
 refine unitStep72 2093477 4874 452 433960 511923 4494275 720 54157 269868 (by decide +kernel) ?_
 refine unitStep72 2092277 6241 450 433276 515647 4465875 729 56740 269172 (by decide +kernel) ?_
 refine unitStep72 2090910 7662 448 432566 519519 4436306 738 59380 268466 (by decide +kernel) ?_
 refine unitStep72 2089489 9535 445 431629 524622 4396359 751 63148 267486 (by decide +kernel) ?_
 refine unitStep72 2087616 11566 442 430614 530155 4353248 766 67470 266468 (by decide +kernel) ?_
 refine unitStep72 2085585 14078 438 429358 536999 4299031 786 73216 265174 (by decide +kernel) ?_
 refine unitStep72 2083073 16500 433 428147 543596 4231447 816 81701 263998 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy0x8 {l c:ℕ} (lo:0≤c) (hi:c≤118) (s:8*l≤c):UnitCoupon72 l c 8000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_0,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(0),14,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy0x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy0x8row1
private theorem unitBuy0x36row0 : UnitChain72 456000 502808 8000000000000000 0:=by
 refine unitStep72 2097152 534 456 436130 504720 4560000 704 49327 272096 (by decide +kernel) ?_
 refine unitStep72 2096617 748 456 436023 505304 4556255 705 49630 272032 (by decide +kernel) ?_
 refine unitStep72 2096403 1291 455 435751 506783 4544757 709 50725 271720 (by decide +kernel) ?_
 refine unitStep72 2095860 1962 454 435416 508611 4530956 712 51689 271373 (by decide +kernel) ?_
 refine unitStep72 2095189 2681 453 435056 510570 4516259 716 52882 271011 (by decide +kernel) ?_
 refine unitStep72 2094470 3416 452 434689 512573 4501226 721 54291 270647 (by decide +kernel) ?_
 refine unitStep72 2093735 4602 450 434096 515804 4476081 728 56379 270004 (by decide +kernel) ?_
 refine unitStep72 2092549 5955 448 433419 519490 4447779 737 58981 269315 (by decide +kernel) ?_
 refine unitStep72 2091196 7363 446 432715 523326 4418308 747 61843 268614 (by decide +kernel) ?_
 refine unitStep72 2089788 9222 443 431786 528391 4378452 760 65642 267642 (by decide +kernel) ?_
 refine unitStep72 2087929 11240 440 430777 533889 4335439 776 70204 266630 (by decide +kernel) ?_
 refine unitStep72 2085911 13740 436 429527 540700 4281313 796 75998 265342 (by decide +kernel) ?_
 refine unitStep72 2083411 16412 432 428191 547980 4223813 820 82844 264010 (by decide +kernel) ?_
 refine unitStep72 2080739 16500 427 428147 548214 4155109 864 95091 264295 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy0x36row1 : UnitChain72 458300 498162 8000000000000000 0:=by
 refine unitStep72 2097152 212 459 436291 499199 4590000 693 46273 272297 (by decide +kernel) ?_
 refine unitStep72 2096939 763 458 436015 500700 4578509 696 47157 271980 (by decide +kernel) ?_
 refine unitStep72 2096388 1447 457 435673 502564 4564652 701 48505 271625 (by decide +kernel) ?_
 refine unitStep72 2095704 2180 456 435307 504561 4549864 704 49486 271257 (by decide +kernel) ?_
 refine unitStep72 2094971 2930 455 434932 506605 4534733 709 50880 270885 (by decide +kernel) ?_
 refine unitStep72 2094221 3682 454 434556 508654 4519483 713 52084 270514 (by decide +kernel) ?_
 refine unitStep72 2093469 4883 452 433955 511926 4494219 721 54358 269863 (by decide +kernel) ?_
 refine unitStep72 2092268 6250 450 433272 515650 4465812 729 56741 269168 (by decide +kernel) ?_
 refine unitStep72 2090901 7671 448 432561 519522 4436243 738 59381 268461 (by decide +kernel) ?_
 refine unitStep72 2089480 9544 445 431625 524624 4396296 751 63149 267482 (by decide +kernel) ?_
 refine unitStep72 2087607 11574 442 430610 530155 4353185 766 67472 266465 (by decide +kernel) ?_
 refine unitStep72 2085577 14086 438 429354 536999 4298975 786 73217 265170 (by decide +kernel) ?_
 refine unitStep72 2083065 16500 433 428147 543574 4231391 816 81703 263999 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy0x36 {l c:ℕ} (lo:0≤c) (hi:c≤118) (s:36*l≤c):UnitCoupon72 l c 8000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_0,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(0),3,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy0x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy0x36row1
private theorem unitBuy119x3row0 : UnitChain72 460952 502920 12000000000000000 119:=by
 refine unitStep72 2097033 7530 461 432632 523908 4609167 666 39714 267764 (by decide +kernel) ?_
 refine unitStep72 2089621 16500 448 428147 548347 4427283 715 53949 263171 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy119x3row1 : UnitChain72 463252 498274 12000000000000000 119:=by
 refine unitStep72 2097033 7017 464 432888 517867 4639167 657 37192 268081 (by decide +kernel) ?_
 refine unitStep72 2090134 16398 451 428198 543426 4460874 702 50325 263169 (by decide +kernel) ?_
 refine unitStep72 2080753 16500 434 428147 543687 4225207 821 83085 264293 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy119x3 {l c:ℕ} (lo:119≤c) (hi:c≤177) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-4952),59,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy119x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy119x3row1
private theorem unitBuy119x8row0 : UnitChain72 439107 502846 6300000000000000 119:=by
 refine unitStep72 2097033 2377 439 435208 509765 4389167 773 68748 270962 (by decide +kernel) ?_
 refine unitStep72 2094774 4899 435 433947 516636 4333354 794 74820 269685 (by decide +kernel) ?_
 refine unitStep72 2092252 7503 431 432645 523731 4275700 818 81693 268392 (by decide +kernel) ?_
 refine unitStep72 2089648 10550 426 431122 532032 4207472 848 90321 266838 (by decide +kernel) ?_
 refine unitStep72 2086601 13764 421 429515 540788 4136143 882 100121 265239 (by decide +kernel) ?_
 refine unitStep72 2083387 16500 415 428147 548240 4053645 932 114309 263959 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy119x8row1 : UnitChain72 441407 498200 6300000000000000 119:=by
 refine unitStep72 2097033 2204 442 435295 504651 4419167 759 64833 271070 (by decide +kernel) ?_
 refine unitStep72 2094947 4674 438 434060 511380 4364565 779 70583 269803 (by decide +kernel) ?_
 refine unitStep72 2092477 7688 433 432553 519591 4297275 806 78294 268249 (by decide +kernel) ?_
 refine unitStep72 2089463 10885 428 430954 528301 4226177 835 86732 266653 (by decide +kernel) ?_
 refine unitStep72 2086266 14570 422 429112 538340 4143798 874 97898 264784 (by decide +kernel) ?_
 refine unitStep72 2082581 16500 416 428147 543595 4058003 930 113702 264061 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy119x8 {l c:ℕ} (lo:119≤c) (hi:c≤177) (s:8*l≤c):UnitCoupon72 l c 6300000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_16329,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(16893),22,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy119x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy119x8row1
private theorem unitBuy119x36row0 : UnitChain72 429630 502810 5064000000000000 119:=by
 refine unitStep72 2097033 804 430 435995 505432 4299167 825 83303 271943 (by decide +kernel) ?_
 refine unitStep72 2096347 1456 429 435669 507209 4284365 832 85286 271625 (by decide +kernel) ?_
 refine unitStep72 2095695 2095 428 435349 508949 4269801 838 87057 271311 (by decide +kernel) ?_
 refine unitStep72 2095056 3136 426 434829 511785 4245328 849 90235 270746 (by decide +kernel) ?_
 refine unitStep72 2094015 4322 424 434236 515016 4218041 862 93974 270142 (by decide +kernel) ?_
 refine unitStep72 2092829 5560 422 433617 518389 4189739 876 98001 269525 (by decide +kernel) ?_
 refine unitStep72 2091591 6819 420 432987 521819 4161073 891 102297 268901 (by decide +kernel) ?_
 refine unitStep72 2090332 8090 418 432352 525282 4132260 907 106856 268275 (by decide +kernel) ?_
 refine unitStep72 2089061 9368 416 431713 528764 4103363 923 111463 267645 (by decide +kernel) ?_
 refine unitStep72 2087783 11071 413 430861 533403 4064417 946 118040 266753 (by decide +kernel) ?_
 refine unitStep72 2086080 12940 410 429927 538495 4022496 971 125281 265814 (by decide +kernel) ?_
 refine unitStep72 2084211 14890 407 428952 543808 3979413 1000 133566 264847 (by decide +kernel) ?_
 refine unitStep72 2082261 16500 403 428147 548192 3925763 1043 145855 264101 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy119x36row1 : UnitChain72 431930 498164 5064000000000000 119:=by
 refine unitStep72 2097033 1112 432 435841 501628 4319167 813 79923 271751 (by decide +kernel) ?_
 refine unitStep72 2096039 2281 430 435256 504813 4292209 825 83342 271150 (by decide +kernel) ?_
 refine unitStep72 2094870 3512 428 434641 508166 4264026 837 86836 270536 (by decide +kernel) ?_
 refine unitStep72 2093639 4764 426 434015 511577 4235409 850 90592 269915 (by decide +kernel) ?_
 refine unitStep72 2092387 6024 424 433385 515010 4206645 864 94602 269293 (by decide +kernel) ?_
 refine unitStep72 2091127 7289 422 432752 518456 4177825 879 98867 268669 (by decide +kernel) ?_
 refine unitStep72 2089862 8968 419 431913 523030 4138970 898 104405 267790 (by decide +kernel) ?_
 refine unitStep72 2088183 10803 416 430995 528029 4097217 921 111005 266868 (by decide +kernel) ?_
 refine unitStep72 2086348 12707 413 430043 533217 4054372 948 118621 265924 (by decide +kernel) ?_
 refine unitStep72 2084444 14652 410 429071 538516 4011044 974 126150 264965 (by decide +kernel) ?_
 refine unitStep72 2082499 16500 406 428147 543549 3957429 1013 137295 264071 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy119x36 {l c:ℕ} (lo:119≤c) (hi:c≤177) (s:36*l≤c):UnitCoupon72 l c 5064000000000000:=by
 refine ⟨⟨_,?_,_,ticket72_25644,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(26370),4,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy119x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy119x36row1
private theorem unitBuy178x3row0 : UnitChain72 462183 502948 12000000000000000 178:=by
 refine unitStep72 2096974 7044 462 432875 522612 4618754 665 39298 268072 (by decide +kernel) ?_
 refine unitStep72 2090107 15841 450 428476 546581 4450685 709 52089 263514 (by decide +kernel) ?_
 refine unitStep72 2081310 16500 434 428147 548361 4229106 819 82489 264222 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy178x3row1 : UnitChain72 464483 498302 12000000000000000 178:=by
 refine unitStep72 2096974 6522 465 433136 516546 4648754 655 36590 268396 (by decide +kernel) ?_
 refine unitStep72 2090629 15226 453 428784 540262 4484339 695 48354 263828 (by decide +kernel) ?_
 refine unitStep72 2081925 16500 438 428147 543719 4273411 794 75545 264144 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy178x3 {l c:ℕ} (lo:178≤c) (hi:c≤221) (s:3*l≤c):UnitCoupon72 l c 12000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_neg,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(-6183),73,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy178x3row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy178x3row1
private theorem unitBuy178x8row0 : UnitChain72 430740 502856 5250000000000000 178:=by
 refine unitStep72 2096974 1288 431 435753 506799 4308754 818 81355 271649 (by decide +kernel) ?_
 refine unitStep72 2095863 2504 429 435145 510111 4280977 830 84817 271035 (by decide +kernel) ?_
 refine unitStep72 2094647 3757 427 434518 513525 4252465 844 88761 270411 (by decide +kernel) ?_
 refine unitStep72 2093394 5432 424 433681 518088 4213694 861 93738 269532 (by decide +kernel) ?_
 refine unitStep72 2091719 7262 421 432766 523074 4171969 882 99754 268610 (by decide +kernel) ?_
 refine unitStep72 2089889 9154 418 431820 528228 4129159 905 106331 267672 (by decide +kernel) ?_
 refine unitStep72 2087997 11077 415 430858 533467 4085915 929 113238 266722 (by decide +kernel) ?_
 refine unitStep72 2086074 13445 411 429674 539919 4032454 961 122411 265502 (by decide +kernel) ?_
 refine unitStep72 2083706 16006 407 428394 546896 3975878 998 133005 264223 (by decide +kernel) ?_
 refine unitStep72 2081145 16500 402 428147 548237 3907951 1062 151283 264243 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy178x8row1 : UnitChain72 433040 498210 5250000000000000 178:=by
 refine unitStep72 2096974 1588 433 435603 502972 4328754 806 77997 271462 (by decide +kernel) ?_
 refine unitStep72 2095563 2913 431 434940 506582 4298877 819 81710 270818 (by decide +kernel) ?_
 refine unitStep72 2094238 4614 428 434090 511216 4259602 836 86614 269931 (by decide +kernel) ?_
 refine unitStep72 2092537 6450 425 433172 516218 4217695 855 92107 269010 (by decide +kernel) ?_
 refine unitStep72 2090701 8336 422 432229 521356 4174843 878 98569 268075 (by decide +kernel) ?_
 refine unitStep72 2088815 10245 419 431274 526557 4131641 900 104922 267132 (by decide +kernel) ?_
 refine unitStep72 2086906 12588 415 430103 532940 4078278 929 113278 265927 (by decide +kernel) ?_
 refine unitStep72 2084563 15110 411 428842 539811 4021877 963 123018 264667 (by decide +kernel) ?_
 refine unitStep72 2082041 16500 406 428147 543595 3954223 1017 138398 264129 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy178x8 {l c:ℕ} (lo:178≤c) (hi:c≤221) (s:8*l≤c):UnitCoupon72 l c 5250000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_25057,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(25260),27,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy178x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy178x8row1
private theorem unitBuy178x36row0 : UnitChain72 416486 502814 4020000000000000 178:=by
 refine unitStep72 2096974 367 417 436213 504232 4168754 909 107121 272223 (by decide +kernel) ?_
 refine unitStep72 2096784 831 416 435981 505496 4157424 915 108863 271958 (by decide +kernel) ?_
 refine unitStep72 2096320 1392 415 435701 507024 4144176 922 110914 271669 (by decide +kernel) ?_
 refine unitStep72 2095759 1988 414 435403 508648 4130249 930 113223 271370 (by decide +kernel) ?_
 refine unitStep72 2095163 2597 413 435098 510307 4116077 940 115992 271067 (by decide +kernel) ?_
 refine unitStep72 2094554 3212 412 434791 511982 4101814 947 118119 270763 (by decide +kernel) ?_
 refine unitStep72 2093939 3831 411 434481 513669 4087509 956 120699 270457 (by decide +kernel) ?_
 refine unitStep72 2093320 4453 410 434170 515363 4073176 965 123293 270149 (by decide +kernel) ?_
 refine unitStep72 2092698 5078 409 433858 517066 4058822 974 125900 269841 (by decide +kernel) ?_
 refine unitStep72 2092073 5706 408 433544 518777 4044447 983 128521 269532 (by decide +kernel) ?_
 refine unitStep72 2091445 6338 407 433228 520499 4030051 993 131378 269220 (by decide +kernel) ?_
 refine unitStep72 2090813 6973 406 432910 522229 4015627 1003 134251 268906 (by decide +kernel) ?_
 refine unitStep72 2090178 8025 404 432384 525095 3991182 1020 139144 268334 (by decide +kernel) ?_
 refine unitStep72 2089126 8819 403 431987 527258 3973818 1032 142653 267977 (by decide +kernel) ?_
 refine unitStep72 2088332 9942 401 431426 530317 3948260 1051 148124 267383 (by decide +kernel) ?_
 refine unitStep72 2087209 11198 399 430798 533739 3920399 1075 154898 266748 (by decide +kernel) ?_
 refine unitStep72 2085953 12515 397 430139 537327 3891607 1097 161331 266093 (by decide +kernel) ?_
 refine unitStep72 2084636 14306 394 429244 542207 3852388 1131 171099 265154 (by decide +kernel) ?_
 refine unitStep72 2082845 16312 391 428241 547672 3809851 1172 182808 264143 (by decide +kernel) ?_
 refine unitStep72 2080839 16500 388 428147 548181 3765809 1232 200110 264282 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy178x36row1 : UnitChain72 418786 498168 4020000000000000 178:=by
 refine unitStep72 2096974 711 419 436041 500526 4188754 894 102845 272008 (by decide +kernel) ?_
 refine unitStep72 2096440 1293 418 435750 502111 4175016 901 104889 271714 (by decide +kernel) ?_
 refine unitStep72 2095858 1894 417 435450 503749 4160942 909 107173 271416 (by decide +kernel) ?_
 refine unitStep72 2095257 2501 416 435146 505402 4146735 917 109474 271114 (by decide +kernel) ?_
 refine unitStep72 2094650 3112 415 434841 507067 4132486 924 111570 270813 (by decide +kernel) ?_
 refine unitStep72 2094039 3726 414 434534 508740 4118209 934 114334 270510 (by decide +kernel) ?_
 refine unitStep72 2093425 4342 413 434226 510418 4103911 942 116672 270206 (by decide +kernel) ?_
 refine unitStep72 2092809 5363 411 433715 513199 4079599 956 120746 269649 (by decide +kernel) ?_
 refine unitStep72 2091788 6127 410 433333 515281 4062452 966 123690 269306 (by decide +kernel) ?_
 refine unitStep72 2091024 7210 408 432792 518231 4037104 983 128536 268732 (by decide +kernel) ?_
 refine unitStep72 2089941 8414 406 432190 521511 4009523 1001 133754 268124 (by decide +kernel) ?_
 refine unitStep72 2088737 9670 404 431562 524933 3981095 1021 139512 267499 (by decide +kernel) ?_
 refine unitStep72 2087481 10957 402 430918 528439 3952303 1043 145793 266862 (by decide +kernel) ?_
 refine unitStep72 2086194 12267 400 430263 532008 3923294 1065 152147 266215 (by decide +kernel) ?_
 refine unitStep72 2084884 14029 397 429382 536809 3884124 1097 161327 265293 (by decide +kernel) ?_
 refine unitStep72 2083122 15990 394 428402 542151 3841790 1135 172183 264307 (by decide +kernel) ?_
 refine unitStep72 2081161 16500 391 428147 543538 3798063 1188 187427 264241 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy178x36 {l c:ℕ} (lo:178≤c) (hi:c≤221) (s:36*l≤c):UnitCoupon72 l c 4020000000000000:=by
 refine ⟨⟨_,?_,_,ticket72_39514,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(39514),6,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy178x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy178x36row1
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end ProofsUnitTickets72x0
