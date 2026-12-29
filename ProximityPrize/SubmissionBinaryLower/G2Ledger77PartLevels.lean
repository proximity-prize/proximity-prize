import ProximityPrize.SubmissionBinaryLower.G2Ledger77PartBase
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ledger77
abbrev feasible (B N:ℕ) (d m e a b p:ℤ):Prop:=
 0<d/\0<=e/\0<=m/\0<=a/\0<=b/\(N+2:ℤ)*p<=3*d^2/\
 0<=2*a*10000-e/\0<=(a^2+2*b+p)*10000-2*a*e/\
 0<=2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e)/\
 0<=b^2*10000-2*a*b*e+p*((a^2+2*b+p)*10000-2*a*e)/\
 (N:ℤ)*(m*(m^2+a*m+b)^2)*10000<(B:ℤ)*
  ((2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e))*d^2-N*e*b^2)
def Witness (z x y:ℕ) (ce rate h:ℤ):Prop:=
 ∃ (N:ℕ) (d m e a b p:ℤ),y ≤ N/\m ≤ 800000/\
  100000000000000*d<=(7050000-h)^2*(2097152-(z:ℤ))-(4100000-2*h)*10000000*1477517/\
  100000*(x:ℤ)+1000*ce+(-rate)*(z:ℤ)<=100000*(m+2*1478981+1048575)/\
  1000*ce+(-rate)*(z:ℤ)<=10*e/\
  feasible 0x2985b825ce58f60 N d m e a b p
def Window (width:ℕ) (ce rate h:ℤ) (lo hi:ℕ):Prop:=
 ∀ z x y:ℕ,y+z ≤ 2097152->100*x ≤ 100*width+268*z->
  lo<=z->z<=hi->Witness z x y ce rate h
theorem rowOr {x:ℚ} {P:Prop} (h:0 < x->P):x<=0\/P:=
 or_iff_not_imp_left.mpr fun no => h (lt_of_not_ge no)
theorem join {w:ℕ} {ce r h:ℤ} {i k:ℕ} (j:ℕ)
 (a:Window w ce r h i j) (b:Window w ce r h (j+1) k):Window w ce r h i k:=by
 intro z x y num width lo hi
 rcases Nat.lt_or_ge j z with hj | hj
 ·exact b z x y num width hj hi
 exact a z x y num width lo hj
theorem cell {w:ℕ} {ce r h:ℤ} {i k:ℕ} (d m e a b p:ℤ)
 (ok:m<=800000/\0<=r/\r<=268000/\
  100000000000000*d<=(7050000-h)^2*(2097152-(k:ℤ))-(4100000-2*h)*10000000*1477517/\
  100000*(w:ℤ)+1000*ce+(268000-r)*k<=100000*(m+2*1478981+1048575)/\
  1000*ce-r*i<=10*e/\feasible 0x2985b825ce58f60 (2097152-i) d m e a b p:=by decide +kernel) :
 Window w ce r h i k:=by
 intro z x y count bound lo hi
 obtain ⟨cm,r0,r1,cd,cw,ce',cert⟩:=ok
 refine ⟨2097152-i,d,m,e,a,b,p,by omega,cm,?_,?_,?_,cert⟩
 ·have step:=mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hi) (sq_nonneg (7050000-h))
  linear_combination cd+step
 ·have step:=mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hi) (sub_nonneg.mpr r1)
  have bw:100*(x:ℤ)<=100*w+268*z:=by exact_mod_cast bound
  linear_combination cw+step+1000*bw
 ·have step:=mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr lo) r0
  linear_combination ce' + step
private theorem window2_0_0:Window 4520000 51800 65 0 0 5813:=
 join 2309
  (join 1010
   (join 336
    (cell 436388 514882 5180168 530 2059 272418)
    (join 673
     (cell 436220 515785 5177978 530 2079 272252)
     (cell 436053 516688 5175787 530 2099 272087)))
   (join 1347
    (cell 435885 517591 5173597 530 2120 271921)
    (join 1828
     (cell 435646 518880 5171478 529 2150 271667)
     (cell 435407 520168 5168352 529 2179 271431))))
  (join 3752
   (join 2790
    (cell 435168 521457 5165225 529 2210 271196)
    (join 3271
     (cell 434929 522746 5162099 529 2240 270960)
     (cell 434690 524035 5158972 529 2271 270724)))
   (join 4439
    (cell 434348 525876 5155949 529 2317 270361)
    (join 5126
     (cell 434007 527716 5151483 529 2362 270025)
     (cell 433665 529557 5147018 529 2409 269688))))
private theorem window2_0_1:Window 4520000 51800 65 0 5814 16115:=
 join 10229
  (join 7874
   (join 6500
    (cell 433324 531398 5142552 528 2456 269353)
    (join 7187
     (cell 432982 533238 5138087 528 2504 269016)
     (cell 432641 535079 5133621 528 2553 268681)))
   (join 8561
    (cell 432299 536920 5129156 528 2602 268344)
    (join 9248
     (cell 431958 538761 5124690 528 2652 268009)
     (cell 431470 541389 5120372 528 2726 267492))))
  (join 13172
   (join 11210
    (cell 430983 544018 5113995 528 2802 267014)
    (join 12191
     (cell 430495 546646 5107619 527 2878 266535)
     (cell 430008 549275 5101242 527 2957 266057)))
   (join 14153
    (cell 429520 551903 5094866 527 3038 265579)
    (join 15134
     (cell 429033 554531 5088489 527 3120 265102)
     (cell 428545 557160 5082113 527 3204 264624))))
private theorem window2_0_2:Window 4520000 51800 65 0 16116 24100:=
 join 20039
  (join 18077
   (join 17096
    (cell 428057 559788 5075736 527 3291 264146)
    (cell 427570 562417 5069360 527 3379 263669))
   (join 19058
    (cell 427082 565045 5062983 526 3469 263192)
    (cell 426595 567674 5056607 526 3562 262716)))
  (join 22001
   (join 21020
    (cell 426107 570302 5050230 526 3656 262239)
    (cell 425619 572931 5043854 526 3753 261762))
   (join 22982
    (cell 425132 575559 5037477 526 3852 261287)
    (cell 424576 578555 5031169 526 3967 260727)))
theorem tier2_0:Window 4520000 51800 65 0 0 24100:=
 (join 5813 window2_0_0 (join 16115 window2_0_1 window2_0_2))
end ProximityPrize.SubmissionBinaryLower.Ledger77
end
