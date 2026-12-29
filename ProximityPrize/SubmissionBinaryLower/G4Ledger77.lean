import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.G2Ledger77PartLevels
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ledger77
namespace Mark
theorem oneSlope (r second:ℕ) (hr:r=20000) (hs:second<=20000) :
 (24000:ℕ)^2+16500^2+2*(r*24000+second*16500)<=2450250000+18000000/\
 44000<=r+24000/\24000+16500=40500/\5 ∣ (24000:ℕ)/\5 ∣ (16500:ℕ):=by omega
theorem twoSlopes (r s:ℕ) (hr:r=20000) (h:2*r+s<=50000) :
 (27000:ℕ)^2+2*13500^2+2*(27000*r+13500*s)<=2450250000/\44000<=r+27000:=by omega
theorem threeSlopes (r count:ℕ) (hr:r=20000) (hc:count<=3) :
 (27000:ℕ)^2+count*13500^2+2*20000*27000<=2450250000/\44000<=r+27000:=by omega
theorem smallHead (r:ℕ) (hr:r=0\/r=10000) :
 let a:=if r=0 then 44000 else 40500
 a^2+2*r*a<=2450250000/\44000<=r+a/\40500<=a/\5 ∣ a:=by
 rcases hr with rfl | rfl <;> decide +kernel
theorem heavyHead (n:ℕ) (hn:1<=n):44000<=10000*n+40500:=by omega
theorem dropPilot (m j:ℤ) (hj:j<=m) :
 1420000000*m+2580250000*j-18000000*(m-j)=
 1402000000*m+2598250000*j:=by ring
theorem priceImproves (p:ℤ) (lo:5<=p) (hi:p<=22) :
 0<=2*(100+p)*(70500*p+8000)*3500-18000000*(100+p)^2:=by
 have hp:0<=(100+p)*(475500000*p-1744000000):=mul_nonneg (by omega) (by omega)
 linear_combination hp
theorem highSavings (p h n m v yy l j xx:ℤ)
 (pc:p<=22) (hc:h<=8000) (nn:0<=n) (mn:0<=m) (vn:0<=v)
 (ln:0<=l) (jn:0<=j) (hy:1477517 < yy)
 (hb:xx+(81000000000000-600000000000*p-20000000*h)*(yy-1476740+l+j)<=
  10000*(520*10000000000-6000000*(n+m+v))) :
 xx<=-100000000000000:=by
 have h0:(67640000000000:ℤ)*778<=
  (81000000000000-600000000000*p-20000000*h)*(yy-1476740+l+j):=
  mul_le_mul (by omega) (by omega) (by decide) (by omega)
 omega
theorem cutRebate (k c:ℤ) (hk:k<=50*c) :
 20000*k+400000*c<=1400000*c/\28000*k<=1400000*c:=by omega
theorem intercept (A:ℤ) :
 (4*5242874+5*4194300-20*1048575)*100000000+3870250000*2097152+
 1048575*10000000000-200000*10000*4194300-8100000000*(A+2241)=
 331056028000000-8100000000*(A-1476740):=by ring
end Mark
section
variable {t n m v db dt du ix back j l g boost cut q h ds yy F E : ℚ}
variable (c : Cost t n m v db dt du ix back j l g boost cut q h ds yy F E 18000000)
include c
theorem g4C0p30 :
 -6943071784256+529000*back+602600*boost-147100000*db-184636000*dt-22724000*du+216000000*g-157680000*ix-94251427*j-143680000*l+22195000*t+69960528*n+23970455*m-27014472*v<=0\/
 Under n m v db dt ix j l ds yy F E 44000 51820 62 2:=by
 refine rowOr fun bad => ?_
 refine ⟨15,1065500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 500000*bad+13225*c.spend+2300000000*c.earn+108000000000000*c.sDeg+15065000000000*c.qDeg+11097500000000*c.sl+301300000000*c.bt
theorem g4C2p40 :
 -865249928032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-11097139*j-17210000*l+2760000*t+8421941*n+2777080*m-3348059*v<=0\/
 Under n m v db dt ix j l ds yy F E 44000 51858 62 2:=by
 refine rowOr fun bad => ?_
 refine ⟨20,1418000,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 4000000*bad+14400*c.spend+2400000000*c.earn+104000000000000*c.sDeg+15360000000000*c.qDeg+11040000000000*c.sl+307200000000*c.bt
theorem g4C2p42 :
 -6915283541056+585640*back+616616*boost-141436000*db-180465760*dt-22631840*du+206400000*g-153148800*ix-87665875*j-136480000*l+22046200*t+66845328*n+21837863*m-26716872*v<=0\/
 Under n m v db dt ix j l ds yy F E 44000 51858 62 2:=by
 refine rowOr fun bad => ?_
 refine ⟨21,1488500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 500000*bad+14641*c.spend+2420000000*c.earn+103200000000000*c.sDeg+15415400000000*c.qDeg+11023100000000*c.sl+308308000000*c.bt
theorem g4C3p34 :
 -6937073851456+547560*back+607464*boost-145244000*db-183283040*dt-22707360*du+212800000*g-156195200*ix-92078075*j-141280000*l+22159800*t+68939728*n+23296943*m-26944072*v<=0\/
 Under n m v db dt ix j l ds yy F E 44000 51878 62 2:=by
 refine rowOr fun bad => ?_
 refine ⟨17,1206500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 500000*bad+13689*c.spend+2340000000*c.earn+106400000000000*c.sDeg+15186600000000*c.qDeg+11079900000000*c.sl+303732000000*c.bt
theorem g4C3p38 :
 -6927836437056+566440*back+612136*boost-143356000*db-181892960*dt-22676640*du+209600000*g-154684800*ix-89882891*j-138880000*l+22110200*t+67901328*n+22586079*m-26844872*v<=0\/
 Under n m v db dt ix j l ds yy F E 44000 51878 62 2:=by
 refine rowOr fun bad => ?_
 refine ⟨19,1347500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 500000*bad+14161*c.spend+2380000000*c.earn+104800000000000*c.sDeg+15303400000000*c.qDeg+11055100000000*c.sl+306068000000*c.bt
theorem g4C3p40 :
 -865244928032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-11097139*j-17210000*l+2760000*t+8421941*n+2777080*m-3348059*v<=0\/
 Under n m v db dt ix j l ds yy F E 44000 51878 62 2:=by
 refine rowOr fun bad => ?_
 refine ⟨20,1418000,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 4000000*bad+14400*c.spend+2400000000*c.earn+104000000000000*c.sDeg+15360000000000*c.qDeg+11040000000000*c.sl+307200000000*c.bt
theorem g4C3p42 :
 -6915243541056+585640*back+616616*boost-141436000*db-180465760*dt-22631840*du+206400000*g-153148800*ix-87665875*j-136480000*l+22046200*t+66845328*n+21837863*m-26716872*v<=0\/
 Under n m v db dt ix j l ds yy F E 44000 51878 62 2:=by
 refine rowOr fun bad => ?_
 refine ⟨21,1488500,by norm_num,by norm_num,by norm_num,?_⟩
 unfold Below bill
 rw [if_neg (by decide)]
 linear_combination 500000*bad+14641*c.spend+2420000000*c.earn+103200000000000*c.sDeg+15415400000000*c.qDeg+11023100000000*c.sl+308308000000*c.bt
end
section
variable {t n m v db dt du ix back j l g boost cut q h ds yy F E : ℚ} (c : Cost t n m v db dt du ix back j l g boost cut q h ds yy F E 18000000)
include c
theorem g5D69 :
 (-6943071784256+529000*back+602600*boost-147100000*db-184636000*dt-22724000*du+216000000*g-157680000*ix-94251427*j-143680000*l+22195000*t+69960528*n+23970455*m-27014472*v<=0\/(8030450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))\/
 (100*(t+4194300+4*(n+m)+3*(db+dt+ix)+2*(2241+n+j))<=452000000+268*(n+m+v)/\
  n+m+v<=24100/\Under n m v db dt ix j l ds yy F E 44000 51820 62 2):=by
 by_cases wide:8030450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0
 ·exact .inl (.inr (.inl wide))
 by_cases high:24100-n-m-v < 0
 ·exact .inl (.inr (.inr high))
 rcases (g4C0p30 c) with rows | paid
 ·exact .inl (.inl rows)
 exact .inr ⟨by linear_combination 4*le_of_not_gt wide,by linear_combination le_of_not_gt high,paid⟩
theorem g5D70 :
 (-865249928032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-11097139*j-17210000*l+2760000*t+8421941*n+2777080*m-3348059*v<=0\/(7805450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))\/
 (100*(t+4194300+4*(n+m)+3*(db+dt+ix)+2*(2241+n+j))<=451100000+268*(n+m+v)/\
  n+m+v<=24100/\Under n m v db dt ix j l ds yy F E 44000 51858 62 2):=by
 by_cases wide:7805450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0
 ·exact .inl (.inr (.inl wide))
 by_cases high:24100-n-m-v < 0
 ·exact .inl (.inr (.inr high))
 rcases (g4C2p40 c) with rows | paid
 ·exact .inl (.inl rows)
 exact .inr ⟨by linear_combination 4*le_of_not_gt wide,by linear_combination le_of_not_gt high,paid⟩
theorem g5D71 :
 (-6915283541056+585640*back+616616*boost-141436000*db-180465760*dt-22631840*du+206400000*g-153148800*ix-87665875*j-136480000*l+22046200*t+66845328*n+21837863*m-26716872*v<=0\/(7805450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))\/
 (100*(t+4194300+4*(n+m)+3*(db+dt+ix)+2*(2241+n+j))<=451100000+268*(n+m+v)/\
  n+m+v<=24100/\Under n m v db dt ix j l ds yy F E 44000 51858 62 2):=by
 by_cases wide:7805450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0
 ·exact .inl (.inr (.inl wide))
 by_cases high:24100-n-m-v < 0
 ·exact .inl (.inr (.inr high))
 rcases (g4C2p42 c) with rows | paid
 ·exact .inl (.inl rows)
 exact .inr ⟨by linear_combination 4*le_of_not_gt wide,by linear_combination le_of_not_gt high,paid⟩
theorem g5D72 :
 ((-6937073851456+547560*back+607464*boost-145244000*db-183283040*dt-22707360*du+212800000*g-156195200*ix-92078075*j-141280000*l+22159800*t+68939728*n+23296943*m-26944072*v<=0/\
  -865244928032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-11097139*j-17210000*l+2760000*t+8421941*n+2777080*m-3348059*v<=0)\/(7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))\/
 (100*(t+4194300+4*(n+m)+3*(db+dt+ix)+2*(2241+n+j))<=450500000+268*(n+m+v)/\
  n+m+v<=24100/\Under n m v db dt ix j l ds yy F E 44000 51878 62 2):=by
 by_cases wide:7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0
 ·exact .inl (.inr (.inl wide))
 by_cases high:24100-n-m-v < 0
 ·exact .inl (.inr (.inr high))
 rcases (both (g4C3p34 c) (g4C3p40 c)) with rows | paid
 ·exact .inl (.inl rows)
 exact .inr ⟨by linear_combination 4*le_of_not_gt wide,by linear_combination le_of_not_gt high,paid⟩
theorem g5D73 :
 ((-6927836437056+566440*back+612136*boost-143356000*db-181892960*dt-22676640*du+209600000*g-154684800*ix-89882891*j-138880000*l+22110200*t+67901328*n+22586079*m-26844872*v<=0/\
  -865244928032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-11097139*j-17210000*l+2760000*t+8421941*n+2777080*m-3348059*v<=0)\/(7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))\/
 (100*(t+4194300+4*(n+m)+3*(db+dt+ix)+2*(2241+n+j))<=450500000+268*(n+m+v)/\
  n+m+v<=24100/\Under n m v db dt ix j l ds yy F E 44000 51878 62 2):=by
 by_cases wide:7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0
 ·exact .inl (.inr (.inl wide))
 by_cases high:24100-n-m-v < 0
 ·exact .inl (.inr (.inr high))
 rcases (both (g4C3p38 c) (g4C3p40 c)) with rows | paid
 ·exact .inl (.inl rows)
 exact .inr ⟨by linear_combination 4*le_of_not_gt wide,by linear_combination le_of_not_gt high,paid⟩
theorem g5D74 :
 (-865244928032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-11097139*j-17210000*l+2760000*t+8421941*n+2777080*m-3348059*v<=0\/(7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))\/
 (100*(t+4194300+4*(n+m)+3*(db+dt+ix)+2*(2241+n+j))<=450500000+268*(n+m+v)/\
  n+m+v<=24100/\Under n m v db dt ix j l ds yy F E 44000 51878 62 2):=by
 by_cases wide:7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0
 ·exact .inl (.inr (.inl wide))
 by_cases high:24100-n-m-v < 0
 ·exact .inl (.inr (.inr high))
 rcases (g4C3p40 c) with rows | paid
 ·exact .inl (.inl rows)
 exact .inr ⟨by linear_combination 4*le_of_not_gt wide,by linear_combination le_of_not_gt high,paid⟩
theorem g5D75 :
 (-6915243541056+585640*back+616616*boost-141436000*db-180465760*dt-22631840*du+206400000*g-153148800*ix-87665875*j-136480000*l+22046200*t+66845328*n+21837863*m-26716872*v<=0\/(7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))\/
 (100*(t+4194300+4*(n+m)+3*(db+dt+ix)+2*(2241+n+j))<=450500000+268*(n+m+v)/\
  n+m+v<=24100/\Under n m v db dt ix j l ds yy F E 44000 51878 62 2):=by
 by_cases wide:7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0
 ·exact .inl (.inr (.inl wide))
 by_cases high:24100-n-m-v < 0
 ·exact .inl (.inr (.inr high))
 rcases (g4C3p42 c) with rows | paid
 ·exact .inl (.inl rows)
 exact .inr ⟨by linear_combination 4*le_of_not_gt wide,by linear_combination le_of_not_gt high,paid⟩
end
private theorem window4_0_0:Window 4520000 51820 62 8000 0 1835:=
 join 827
  (join 413
   (join 137
    (cell 436486 514349 5182000 530 2047 272540)
    (join 275
     (cell 436418 514719 5181145 530 2055 272473)
     (cell 436349 515088 5180289 530 2063 272405)))
   (join 551
    (cell 436281 515458 5179434 530 2071 272338)
    (join 689
     (cell 436213 515828 5178578 530 2080 272271)
     (cell 436144 516198 5177722 530 2088 272203))))
  (join 1241
   (join 965
    (cell 436076 516567 5176867 530 2096 272136)
    (join 1103
     (cell 436007 516937 5176011 530 2105 272068)
     (cell 435939 517307 5175156 530 2113 272001)))
   (join 1439
    (cell 435841 517837 5174300 530 2125 271896)
    (join 1637
     (cell 435743 518368 5173072 530 2137 271800)
     (cell 435644 518898 5171845 529 2150 271702))))
private theorem window4_0_1:Window 4520000 51820 62 8000 1836 4721:=
 join 3023
  (join 2429
   (join 2033
    (cell 435546 519429 5170617 529 2162 271606)
    (join 2231
     (cell 435448 519959 5169390 529 2174 271509)
     (cell 435350 520490 5168162 529 2187 271412)))
   (join 2627
    (cell 435252 521020 5166934 529 2199 271316)
    (join 2825
     (cell 435153 521551 5165707 529 2211 271218)
     (cell 435055 522081 5164479 529 2224 271122))))
  (join 3872
   (join 3306
    (cell 434915 522840 5163252 529 2242 270973)
    (join 3589
     (cell 434775 523598 5161497 529 2260 270835)
     (cell 434634 524356 5159742 529 2279 270696)))
   (join 4155
    (cell 434494 525115 5157988 529 2297 270558)
    (join 4438
     (cell 434353 525873 5156233 529 2316 270419)
     (cell 434213 526631 5154479 529 2334 270281))))
private theorem window4_0_2:Window 4520000 51820 62 8000 4722 8601:=
 join 6419
  (join 5570
   (join 5004
    (cell 434073 527389 5152724 529 2353 270144)
    (join 5287
     (cell 433932 528148 5150969 529 2372 270005)
     (cell 433792 528906 5149215 529 2391 269867)))
   (join 5853
    (cell 433652 529664 5147460 529 2411 269729)
    (join 6136
     (cell 433511 530422 5145706 529 2430 269590)
     (cell 433371 531181 5143951 529 2449 269453))))
  (join 7389
   (join 6702
    (cell 433231 531939 5142196 528 2469 269315)
    (join 6985
     (cell 433090 532697 5140442 528 2489 269176)
     (cell 432890 533780 5138687 528 2517 268964)))
   (join 7793
    (cell 432690 534862 5136182 528 2546 268768)
    (join 8197
     (cell 432489 535945 5133678 528 2575 268570)
     (cell 432289 537027 5131173 528 2604 268373))))
private theorem window4_0_3:Window 4520000 51820 62 8000 8602 13449:=
 join 11025
  (join 9813
   (join 9005
    (cell 432089 538110 5128668 528 2634 268177)
    (join 9409
     (cell 431888 539192 5126163 528 2664 267979)
     (cell 431688 540274 5123658 528 2694 267783)))
   (join 10217
    (cell 431488 541357 5121154 528 2724 267587)
    (join 10621
     (cell 431287 542439 5118649 528 2755 267389)
     (cell 431087 543522 5116144 528 2786 267193))))
  (join 12237
   (join 11429
    (cell 430887 544604 5113639 528 2817 266997)
    (join 11833
     (cell 430686 545687 5111134 528 2849 266800)
     (cell 430486 546769 5108630 527 2881 266603)))
   (join 12641
    (cell 430286 547852 5106125 527 2913 266407)
    (join 13045
     (cell 430085 548934 5103620 527 2945 266210)
     (cell 429885 550017 5101115 527 2978 266014))))
private theorem window4_0_4:Window 4520000 51820 62 8000 13450 17692:=
 join 15873
  (join 14661
   (join 13853
    (cell 429685 551099 5098610 527 3011 265818)
    (join 14257
     (cell 429484 552182 5096106 527 3045 265621)
     (cell 429284 553264 5093601 527 3079 265425)))
   (join 15065
    (cell 429084 554347 5091096 527 3113 265229)
    (join 15469
     (cell 428883 555429 5088591 527 3147 265032)
     (cell 428683 556511 5086086 527 3182 264837))))
  (join 16843
   (join 16277
    (cell 428483 557594 5083582 527 3217 264641)
    (join 16560
     (cell 428342 558352 5081077 527 3241 264518)
     (cell 428202 559110 5079322 527 3266 264381)))
   (join 17126
    (cell 428062 559869 5077568 527 3291 264244)
    (join 17409
     (cell 427921 560627 5075813 527 3317 264106)
     (cell 427781 561385 5074058 527 3342 263969))))
private theorem window4_0_5:Window 4520000 51820 62 8000 17693 20748:=
 join 19390
  (join 18541
   (join 17975
    (cell 427641 562144 5072304 527 3368 263833)
    (join 18258
     (cell 427500 562902 5070549 527 3393 263694)
     (cell 427360 563660 5068795 527 3419 263558)))
   (join 18824
    (cell 427220 564418 5067040 527 3445 263421)
    (join 19107
     (cell 427079 565177 5065285 527 3472 263283)
     (cell 426939 565935 5063531 527 3498 263146))))
  (join 20154
   (join 19673
    (cell 426798 566693 5061776 527 3525 263008)
    (join 19956
     (cell 426658 567451 5060022 527 3551 262871)
     (cell 426560 567982 5058267 527 3570 262786)))
   (join 20352
    (cell 426462 568512 5057039 526 3589 262691)
    (join 20550
     (cell 426364 569043 5055812 526 3608 262595)
     (cell 426265 569573 5054584 526 3627 262498))))
private theorem window4_0_6:Window 4520000 51820 62 8000 20749 22704:=
 join 21876
  (join 21342
   (join 20946
    (cell 426167 570104 5053357 526 3646 262403)
    (join 21144
     (cell 426069 570635 5052129 526 3666 262307)
     (cell 425971 571165 5050901 526 3685 262211)))
   (join 21540
    (cell 425873 571696 5049674 526 3704 262116)
    (join 21738
     (cell 425774 572226 5048446 526 3724 262019)
     (cell 425706 572596 5047219 526 3737 261960))))
  (join 22290
   (join 22014
    (cell 425638 572966 5046363 526 3751 261894)
    (join 22152
     (cell 425569 573335 5045507 526 3765 261826)
     (cell 425501 573705 5044652 526 3779 261760)))
   (join 22428
    (cell 425432 574075 5043796 526 3792 261693)
    (join 22566
     (cell 425364 574445 5042941 526 3806 261626)
     (cell 425295 574814 5042085 526 3820 261559))))
private theorem window4_0_7:Window 4520000 51820 62 8000 22705 23782:=
 join 23322
  (join 23034
   (join 22842
    (cell 425227 575184 5041229 526 3834 261493)
    (join 22938
     (cell 425179 575441 5040374 526 3844 261451)
     (cell 425132 575699 5039779 526 3854 261405)))
   (join 23130
    (cell 425084 575956 5039183 526 3864 261358)
    (join 23226
     (cell 425037 576213 5038588 526 3873 261313)
     (cell 424989 576470 5037993 526 3883 261266))))
  (join 23581
   (join 23418
    (cell 424941 576727 5037398 526 3893 261219)
    (join 23514
     (cell 424894 576985 5036803 526 3903 261173)
     (cell 424861 577164 5036207 526 3910 261145)))
   (join 23648
    (cell 424827 577344 5035792 526 3917 261111)
    (join 23715
     (cell 424794 577523 5035377 526 3924 261079)
     (cell 424761 577703 5034961 526 3930 261047))))
private theorem window4_0_8:Window 4520000 51820 62 8000 23783 24100:=
 join 23983
  (join 23849
   (cell 424728 577882 5034546 526 3937 261015)
   (join 23916
    (cell 424694 578062 5034130 526 3944 260981)
    (cell 424661 578241 5033715 526 3951 260949)))
  (join 24030
   (cell 424638 578367 5033300 526 3956 260930)
   (join 24077
    (cell 424615 578493 5033008 526 3961 260907)
    (cell 424603 578555 5032717 526 3963 260898)))
theorem tier4_0:Window 4520000 51820 62 8000 0 24100:=
 (join 13449 (join 4721 (join 1835 window4_0_0 window4_0_1) (join 8601 window4_0_2 window4_0_3)) (join 20748 (join 17692 window4_0_4 window4_0_5) (join 22704 window4_0_6 (join 23782 window4_0_7 window4_0_8))))
private theorem window4_2_0:Window 4511000 51858 62 8000 0 801:=
 join 341
  (join 140
   (join 46
    (cell 436531 505105 5185800 529 1868 272597)
    (join 93
     (cell 436508 505231 5185509 529 1870 272574)
     (cell 436485 505357 5185218 529 1873 272551)))
   (join 207
    (cell 436452 505537 5184926 529 1876 272516)
    (join 274
     (cell 436418 505716 5184511 529 1880 272482)
     (cell 436385 505896 5184095 529 1884 272450))))
  (join 542
   (join 408
    (cell 436352 506075 5183680 529 1888 272417)
    (join 475
     (cell 436319 506255 5183265 529 1891 272385)
     (cell 436286 506434 5182849 529 1895 272352)))
   (join 609
    (cell 436252 506614 5182434 529 1899 272319)
    (join 705
     (cell 436205 506871 5182018 529 1904 272269)
     (cell 436157 507128 5181423 529 1909 272221))))
private theorem window4_2_1:Window 4511000 51858 62 8000 802 2247:=
 join 1419
  (join 1089
   (join 897
    (cell 436109 507385 5180828 529 1915 272174)
    (join 993
     (cell 436062 507643 5180233 529 1920 272128)
     (cell 436014 507900 5179638 529 1926 272080)))
   (join 1185
    (cell 435967 508157 5179042 529 1931 272034)
    (join 1281
     (cell 435919 508414 5178447 529 1937 271987)
     (cell 435851 508784 5177852 529 1944 271914))))
  (join 1833
   (join 1557
    (cell 435782 509154 5176996 529 1952 271846)
    (join 1695
     (cell 435714 509524 5176141 529 1960 271779)
     (cell 435645 509893 5175285 529 1968 271711)))
   (join 1971
    (cell 435577 510263 5174430 529 1976 271644)
    (join 2109
     (cell 435508 510633 5173574 529 1984 271576)
     (cell 435440 511003 5172718 529 1992 271509))))
private theorem window4_2_2:Window 4511000 51858 62 8000 2248 4818:=
 join 3375
  (join 2781
   (join 2385
    (cell 435372 511372 5171863 529 2000 271442)
    (join 2583
     (cell 435273 511903 5171007 529 2012 271336)
     (cell 435175 512433 5169780 529 2023 271240)))
   (join 2979
    (cell 435077 512964 5168552 529 2035 271143)
    (join 3177
     (cell 434979 513494 5167324 528 2047 271047)
     (cell 434881 514025 5166097 528 2058 270950))))
  (join 3969
   (join 3573
    (cell 434782 514556 5164869 528 2070 270853)
    (join 3771
     (cell 434684 515086 5163642 528 2082 270756)
     (cell 434586 515617 5162414 528 2094 270660)))
   (join 4252
    (cell 434446 516375 5161186 528 2111 270511)
    (join 4535
     (cell 434305 517133 5159432 528 2129 270372)
     (cell 434165 517891 5157677 528 2146 270234))))
private theorem window4_2_3:Window 4511000 51858 62 8000 4819 8698:=
 join 6516
  (join 5667
   (join 5101
    (cell 434025 518650 5155923 528 2164 270096)
    (join 5384
     (cell 433884 519408 5154168 528 2181 269957)
     (cell 433744 520166 5152413 528 2199 269820)))
   (join 5950
    (cell 433604 520924 5150659 528 2217 269682)
    (join 6233
     (cell 433463 521683 5148904 528 2235 269543)
     (cell 433323 522441 5147150 528 2253 269406))))
  (join 7486
   (join 6799
    (cell 433183 523199 5145395 528 2272 269268)
    (join 7082
     (cell 433042 523957 5143640 528 2290 269129)
     (cell 432842 525040 5141886 527 2317 268917)))
   (join 7890
    (cell 432642 526122 5139381 527 2344 268720)
    (join 8294
     (cell 432441 527205 5136876 527 2371 268523)
     (cell 432241 528287 5134371 527 2398 268326))))
private theorem window4_2_4:Window 4511000 51858 62 8000 8699 13546:=
 join 11122
  (join 9910
   (join 9102
    (cell 432041 529370 5131867 527 2426 268130)
    (join 9506
     (cell 431840 530452 5129362 527 2453 267932)
     (cell 431640 531535 5126857 527 2482 267736)))
   (join 10314
    (cell 431440 532617 5124352 527 2510 267540)
    (join 10718
     (cell 431239 533700 5121847 527 2539 267342)
     (cell 431039 534782 5119343 527 2568 267146))))
  (join 12334
   (join 11526
    (cell 430839 535865 5116838 527 2597 266950)
    (join 11930
     (cell 430638 536947 5114333 527 2626 266753)
     (cell 430438 538030 5111828 527 2656 266556)))
   (join 12738
    (cell 430238 539112 5109323 526 2686 266360)
    (join 13142
     (cell 430037 540194 5106819 526 2717 266163)
     (cell 429837 541277 5104314 526 2747 265967))))
private theorem window4_2_5:Window 4511000 51858 62 8000 13547 18394:=
 join 15970
  (join 14758
   (join 13950
    (cell 429637 542359 5101809 526 2778 265771)
    (join 14354
     (cell 429436 543442 5099304 526 2810 265574)
     (cell 429236 544524 5096799 526 2841 265378)))
   (join 15162
    (cell 429035 545607 5094295 526 2873 265181)
    (join 15566
     (cell 428835 546689 5091790 526 2905 264985)
     (cell 428635 547772 5089285 526 2938 264790))))
  (join 17182
   (join 16374
    (cell 428434 548854 5086780 526 2971 264593)
    (join 16778
     (cell 428234 549937 5084275 526 3004 264397)
     (cell 428034 551019 5081771 526 3037 264202)))
   (join 17586
    (cell 427833 552102 5079266 526 3071 264005)
    (join 17990
     (cell 427633 553184 5076761 526 3105 263809)
     (cell 427433 554267 5074256 526 3140 263614))))
private theorem window4_2_6:Window 4511000 51858 62 8000 18395 22637:=
 join 20818
  (join 19606
   (join 18798
    (cell 427232 555349 5071751 526 3174 263417)
    (join 19202
     (cell 427032 556432 5069247 526 3209 263222)
     (cell 426832 557514 5066742 525 3245 263026)))
   (join 20010
    (cell 426631 558596 5064237 525 3280 262830)
    (join 20414
     (cell 426431 559679 5061732 525 3317 262634)
     (cell 426231 560761 5059227 525 3353 262439))))
  (join 21788
   (join 21222
    (cell 426030 561844 5056723 525 3390 262243)
    (join 21505
     (cell 425890 562602 5054218 525 3415 262121)
     (cell 425750 563360 5052463 525 3441 261985)))
   (join 22071
    (cell 425609 564119 5050709 525 3468 261847)
    (join 22354
     (cell 425469 564877 5048954 525 3494 261710)
     (cell 425329 565635 5047199 525 3521 261574))))
private theorem window4_2_7:Window 4511000 51858 62 8000 22638 24100:=
 join 23486
  (join 22920
   (cell 425188 566393 5045445 525 3548 261436)
   (join 23203
    (cell 425048 567152 5043690 525 3575 261300)
    (cell 424908 567910 5041936 525 3602 261163)))
  (join 23769
   (cell 424767 568668 5040181 525 3629 261026)
   (join 24052
    (cell 424627 569427 5038426 525 3657 260889)
    (cell 424603 569555 5036672 525 3661 260895)))
theorem tier4_2:Window 4511000 51858 62 8000 0 24100:=
 (join 8698 (join 2247 (join 801 window4_2_0 window4_2_1) (join 4818 window4_2_2 window4_2_3)) (join 18394 (join 13546 window4_2_4 window4_2_5) (join 22637 window4_2_6 window4_2_7)))
private theorem window4_3_0:Window 4505000 51878 62 8000 0 879:=
 join 361
  (join 160
   (join 46
    (cell 436531 499106 5187800 529 1759 272597)
    (join 93
     (cell 436508 499231 5187509 529 1761 272574)
     (cell 436475 499411 5187218 529 1765 272539)))
   (join 227
    (cell 436442 499590 5186802 529 1768 272506)
    (join 294
     (cell 436408 499770 5186387 529 1772 272473)
     (cell 436375 499950 5185971 529 1775 272440))))
  (join 591
   (join 428
    (cell 436342 500129 5185556 529 1779 272408)
    (join 495
     (cell 436309 500309 5185141 529 1782 272375)
     (cell 436261 500566 5184725 529 1787 272324)))
   (join 687
    (cell 436214 500823 5184130 529 1792 272278)
    (join 783
     (cell 436166 501080 5183535 529 1798 272230)
     (cell 436118 501337 5182940 529 1803 272183))))
private theorem window4_3_1:Window 4505000 51878 62 8000 880 2631:=
 join 1623
  (join 1209
   (join 975
    (cell 436071 501595 5182344 529 1808 272137)
    (join 1071
     (cell 436023 501852 5181749 529 1813 272089)
     (cell 435955 502222 5181154 529 1820 272017)))
   (join 1347
    (cell 435886 502591 5180298 528 1828 271948)
    (join 1485
     (cell 435818 502961 5179443 528 1835 271882)
     (cell 435749 503331 5178587 528 1843 271813))))
  (join 2037
   (join 1761
    (cell 435681 503701 5177732 528 1850 271746)
    (join 1899
     (cell 435613 504070 5176876 528 1858 271679)
     (cell 435544 504440 5176020 528 1865 271611)))
   (join 2235
    (cell 435446 504971 5175165 528 1876 271507)
    (join 2433
     (cell 435348 505501 5173937 528 1887 271410)
     (cell 435250 506032 5172710 528 1898 271314))))
private theorem window4_3_2:Window 4505000 51878 62 8000 2632 5687:=
 join 3989
  (join 3225
   (join 2829
    (cell 435151 506562 5171482 528 1909 271216)
    (join 3027
     (cell 435053 507093 5170254 528 1921 271120)
     (cell 434955 507623 5169027 528 1932 271023)))
   (join 3423
    (cell 434857 508154 5167799 528 1943 270927)
    (join 3706
     (cell 434716 508912 5166572 528 1959 270777)
     (cell 434576 509670 5164817 528 1976 270639))))
  (join 4838
   (join 4272
    (cell 434436 510429 5163062 528 1992 270501)
    (join 4555
     (cell 434295 511187 5161308 528 2008 270362)
     (cell 434155 511945 5159553 528 2025 270224)))
   (join 5121
    (cell 434015 512703 5157799 528 2042 270086)
    (join 5404
     (cell 433874 513462 5156044 527 2059 269948)
     (cell 433734 514220 5154289 527 2076 269810))))
private theorem window4_3_3:Window 4505000 51878 62 8000 5688 10535:=
 join 8111
  (join 6899
   (join 6091
    (cell 433534 515302 5152535 527 2100 269598)
    (join 6495
     (cell 433333 516385 5150030 527 2125 269400)
     (cell 433133 517467 5147525 527 2150 269203)))
   (join 7303
    (cell 432933 518550 5145020 527 2175 269006)
    (join 7707
     (cell 432732 519632 5142516 527 2200 268809)
     (cell 432532 520715 5140011 527 2226 268612))))
  (join 9323
   (join 8515
    (cell 432332 521797 5137506 527 2252 268416)
    (join 8919
     (cell 432131 522880 5135001 527 2278 268218)
     (cell 431931 523962 5132496 527 2305 268022)))
   (join 9727
    (cell 431731 525045 5129992 527 2331 267825)
    (join 10131
     (cell 431530 526127 5127487 526 2358 267628)
     (cell 431330 527210 5124982 526 2386 267432))))
private theorem window4_3_4:Window 4505000 51878 62 8000 10536 17459:=
 join 13997
  (join 12266
   (join 11112
    (cell 431044 528756 5122477 526 2425 267129)
    (join 11689
     (cell 430758 530302 5118900 526 2465 266848)
     (cell 430472 531848 5115322 526 2506 266568)))
   (join 12843
    (cell 430185 533394 5111745 526 2547 266286)
    (join 13420
     (cell 429899 534940 5108168 526 2588 266006)
     (cell 429613 536486 5104590 526 2630 265725))))
  (join 15728
   (join 14574
    (cell 429327 538032 5101013 526 2673 265445)
    (join 15151
     (cell 429041 539578 5097435 525 2717 265165)
     (cell 428755 541124 5093858 525 2761 264885)))
   (join 16305
    (cell 428469 542670 5090281 525 2805 264605)
    (join 16882
     (cell 428183 544216 5086703 525 2850 264325)
     (cell 427896 545762 5083126 525 2896 264044))))
private theorem window4_3_5:Window 4505000 51878 62 8000 17460 23345:=
 join 20921
  (join 19190
   (join 18036
    (cell 427610 547308 5079548 525 2943 263765)
    (join 18613
     (cell 427324 548854 5075971 525 2990 263485)
     (cell 427038 550400 5072394 525 3037 263206)))
   (join 19767
    (cell 426752 551946 5068816 525 3086 262926)
    (join 20344
     (cell 426466 553492 5065239 525 3135 262647)
     (cell 426180 555038 5061661 525 3185 262367))))
  (join 22133
   (join 21325
    (cell 425979 556120 5058084 525 3219 262193)
    (join 21729
     (cell 425779 557203 5055579 525 3255 261998)
     (cell 425579 558285 5053074 524 3291 261803)))
   (join 22537
    (cell 425378 559367 5050570 524 3327 261606)
    (join 22941
     (cell 425178 560450 5048065 524 3364 261411)
     (cell 424978 561532 5045560 524 3401 261216))))
private theorem window4_3_6:Window 4505000 51878 62 8000 23346 24100:=
 join 23749
  (cell 424777 562615 5043055 524 3438 261020)
  (cell 424603 563555 5040550 524 3470 260857)
theorem tier4_3:Window 4505000 51878 62 8000 0 24100:=
 (join 5687 (join 879 window4_3_0 (join 2631 window4_3_1 window4_3_2)) (join 17459 (join 10535 window4_3_3 window4_3_4) (join 23345 window4_3_5 window4_3_6)))
open ube.ubf
theorem evenSite128 (C G T a b e i k p r u v w:ℤ)
 (he:0<=e) (he1:e<=1) (hv:0<=v) (hi:i+v<=1)
 (ha:0<=a) (hb:0<=b) (hb1:b<=i) (hs:4*v-3*i+b<=2*k-w)
 (limit:a<=2*r+i+1) (pos:0<=p) (ht:0<=T)
 (pole:u=0\/(u=1/\a>=3/\k+i>=1/\r+i>=2))
 (floor:8*k-4*w-34-31*i+a+e<=p) (tight:G=0->2*w-2*i<=a)
 (q:128 ∣ 2*(k-r+w)) (ii:0<=i) (cn:0<=C) (hg:128 ∣ G)
 (cg:G-128<=C)
 (er:e<=r) (tu:2*u<=T)
 (fixed:0 < T->5*(8*k-4*w+a+e)-4*T+10*u+48*i-28<=p)
 (dry:0 < G->r < w->w=2*G+a-r->T=0->
  5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*max (2*r-w+1+e-a) (3*e+v-2*i)
   +(if a≠1 then 10 else 0)<=2*p/\
  (2*r-w+e-a<0->3*e+v-2*i<=1->5*(8*k-4*w+a+e)+35*e-25-21*i<=p)/\
  (e=1->i=0->1<a->2*r-w<a->80*k+5*w+40*a<=4*p+90*r+152))
 (cases:(G=0/\w<=r+i)\/
  (128<=G/\i+v<=e/\(w<=r+i\/(r<w/\w=2*G+a-r/\w<=2*r+i-4*v/\5*w<=4*G+4*r-2*e+5*i+2)))) :
 0<=0+(-28)*k+65*(r-u)+(-28)*(w-u)+28*C+6*p+12*T:=by
 have u1:u<=1:=by omega
 rcases cases with ⟨g0,small⟩ | ⟨big,bit,small | ⟨rw0,we,w2,w5⟩⟩
 ·have hh:=tight g0
  clear * - ii he hv hi limit pos pole floor hh q cn tu er small
  by_cases h:k-r+w<=0 <;> omega
 ·clear * - ii he he1 hv hi ha pos ht pole floor q cn bit small er tu
  by_cases h:k-r+w<=0 <;> omega
 by_cases eq:G=128
 ·by_cases wt:0<T
  ·have fw:=fixed wt
   clear * - he hv hi ha hb hs pos q cn eq we w5 u1 fw floor
   by_cases h:k-r+w<=128 <;> omega
  have tt:T=0:=by omega
  have uu:u=0:=by omega
  obtain ⟨cost,low,side⟩:=dry (by omega) rw0 we tt
  clear * - cost low side ii he he1 hv hi ha hb hb1 hs pos floor q cn eq bit we w5 uu tt
  subst G T u
  by_cases h:3*e+v-2*i<=2*r-w+1+e-a
  ·rw [max_eq_left h] at cost
   by_cases hv0:v=0 <;> by_cases he0:e=0 <;> by_cases hi0:i=0 <;>
    by_cases hq:k-r+w<=128 <;> omega
  ·rw [max_eq_right (le_of_not_ge h)] at cost
   by_cases hv0:v=0 <;> by_cases he0:e=0 <;> by_cases hi0:i=0 <;>
    by_cases hq:k-r+w<=128 <;> omega
 ·have multi:G>=256:=by omega
  clear * - he hv hi pos floor cg multi we w2 w5 tu u1 hb hs
  omega
theorem evenSite1024 (C G T a b e i k p r u v w:ℤ)
 (he:0<=e) (he1:e<=1) (hv:0<=v) (hi:i+v<=1)
 (ha:0<=a) (hb:0<=b) (hb1:b<=i) (hs:4*v-3*i+b<=2*k-w)
 (limit:a<=2*r+i+1) (pos:0<=p) (ht:0<=T)
 (pole:u=0\/(u=1/\a>=3/\k+i>=1/\r+i>=2))
 (floor:8*k-4*w-34-31*i+a+e<=p) (tight:G=0->2*w-2*i<=a)
 (q:1024 ∣ 2*(k-r+w)) (ii:0<=i) (cn:0<=C) (hg:1024 ∣ G)
 (cg:G-1024<=C)
 (er:e<=r) (tu:2*u<=T)
 (fixed:0 < T->5*(8*k-4*w+a+e)-4*T+10*u+48*i-28<=p)
 (dry:0 < G->r < w->w=2*G+a-r->T=0->
  5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*max (2*r-w+1+e-a) (3*e+v-2*i)
   +(if a≠1 then 10 else 0)<=2*p/\
  (2*r-w+e-a<0->3*e+v-2*i<=1->5*(8*k-4*w+a+e)+35*e-25-21*i<=p)/\
  (e=1->i=0->1<a->2*r-w<a->80*k+5*w+40*a<=4*p+90*r+152))
 (cases:(G=0/\w<=r+i)\/
  (1024<=G/\i+v<=e/\(w<=r+i\/(r<w/\w=2*G+a-r/\w<=2*r+i-4*v/\5*w<=4*G+4*r-2*e+5*i+2)))) :
 0<=0+(-14)*k+32*(r-u)+(-14)*(w-u)+14*C+3*p+4*T:=by
 have u1:u<=1:=by omega
 rcases cases with ⟨g0,small⟩ | ⟨big,bit,small | ⟨rw0,we,w2,w5⟩⟩
 ·have hh:=tight g0
  clear * - ii he hv hi limit pos pole floor hh q cn tu er small
  by_cases h:k-r+w<=0 <;> omega
 ·clear * - ii he he1 hv hi ha pos ht pole floor q cn bit small er tu
  by_cases h:k-r+w<=0 <;> omega
 by_cases eq:G=1024
 ·by_cases wt:0<T
  ·have fw:=fixed wt
   clear * - he hv hi ha hb hs pos q cn eq we w5 u1 fw floor
   by_cases h:k-r+w<=1024 <;> omega
  have tt:T=0:=by omega
  have uu:u=0:=by omega
  obtain ⟨cost,low,side⟩:=dry (by omega) rw0 we tt
  clear * - cost low side ii he he1 hv hi ha hb hb1 hs pos floor q cn eq bit we w5 uu tt
  subst G T u
  by_cases h:3*e+v-2*i<=2*r-w+1+e-a
  ·rw [max_eq_left h] at cost
   by_cases hv0:v=0 <;> by_cases he0:e=0 <;> by_cases hi0:i=0 <;>
    by_cases hq:k-r+w<=1024 <;> omega
  ·rw [max_eq_right (le_of_not_ge h)] at cost
   by_cases hv0:v=0 <;> by_cases he0:e=0 <;> by_cases hi0:i=0 <;>
    by_cases hq:k-r+w<=1024 <;> omega
 ·have multi:G>=2048:=by omega
  clear * - he hv hi pos floor cg multi we w2 w5 tu u1 hb hs
  omega
private def d_gp128x2:Line53:=⟨0,0,0,-28,65,0,-28,0,28,0,6,12,0,0,0,0,0⟩
private theorem rules_gp128x2:ub6 .even 128 d_gp128x2:=by
 refine ⟨le_rfl,by decide,le_rfl,?_⟩
 rw [if_pos rfl]
 refine ⟨rfl,rfl,?_⟩
 have site {k r e w a H G c b v i p T u:ℤ}
  (h:uba k r e w a H G c b v i p T u 0 0 0) (lev:ubJ 128 H)
  (hq:H ∣ 2*(k-r+w))
  (hs:G=0/\w<=r+i\/H<=G/\i+v<=e/\(w<=r+i\/r<w/\w=2*G+a-r/\
   w<=2*r+i-4*v/\5*w<=4*G+4*r-2*e+5*i+2)) (j:ℤ) :
  0<=d_gp128x2.price k r e w a G c b v i p T u 0 0 0 0 j:=by
  have hh:H=128:=lev
  subst H
  obtain ⟨ht,_,_,hp,h1,_⟩:=h.pay.pole
  have er:e<=r:=by have:=h.q.he;have:=h.q.hp;have:=h.q.hr;omega
  have tu:2*u<=T:=by rcases hp with h0|⟨hu,_⟩;omega;have:=h1 hu;omega
  have cg:G-128<=c:=by have:=h.hc;omega
  have y:=evenSite128 c G T a b e i k p r u v w h.q.he.1 h.q.he.2 h.q.hv.1 h.q.hv.2
   h.q.ha h.b0 h.bi h.so h.limit h.pay.pos ht hp h.pay.floor (fun z => (h.pay.tight z).1)
   hq h.q.hi h.q.hc h.hg cg er tu h.pay.fixed67 h.pay.litH hs
  simpa [d_gp128x2,Line53.price,Line53.val] using y
 constructor
 ·intro k r e w a H c b v i p T u h lev q g _
  exact site h lev q (.inl ⟨rfl,g.hw⟩) 0
 ·intro k r e w a H G c b v i p T u h lev q hg he hw
  exact site h lev q (.inr ⟨hg,he,.inl hw⟩) e
 ·intro k r e w a H G c b v i p T u h lev q g
  exact site h lev q (.inr ⟨g.hi,g.src,.inr ⟨g.hw,g.eq,g.w2,g.w5⟩⟩) e
theorem gp128x2 {x:ℕ->ℚ} {db dt du back z joint cr xr sr:ℚ}
 (prices : ∀ d:Line53,ub6 .even 128 d->
  0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr) :
 14680064-6*back-28*cr+37*db+87*dt+37*du+14*(x 10)-28*(x 14)-65*(x 15)-65*(x 17)+14*(x 18)+51*(x 19)<=0:=by
 have h:=prices _ rules_gp128x2
 norm_num [d_gp128x2,Line53.total,Line53.offset] at h
 linear_combination h
private def d_gp1024x0:Line53:=⟨0,0,0,-14,32,0,-14,0,14,0,3,4,0,0,0,0,0⟩
private theorem rules_gp1024x0:ub6 .even 1024 d_gp1024x0:=by
 refine ⟨le_rfl,by decide,le_rfl,?_⟩
 rw [if_pos rfl]
 refine ⟨rfl,rfl,?_⟩
 have site {k r e w a H G c b v i p T u:ℤ}
  (h:uba k r e w a H G c b v i p T u 0 0 0) (lev:ubJ 1024 H)
  (hq:H ∣ 2*(k-r+w))
  (hs:G=0/\w<=r+i\/H<=G/\i+v<=e/\(w<=r+i\/r<w/\w=2*G+a-r/\
   w<=2*r+i-4*v/\5*w<=4*G+4*r-2*e+5*i+2)) (j:ℤ) :
  0<=d_gp1024x0.price k r e w a G c b v i p T u 0 0 0 0 j:=by
  have hh:H=1024:=lev
  subst H
  obtain ⟨ht,_,_,hp,h1,_⟩:=h.pay.pole
  have er:e<=r:=by have:=h.q.he;have:=h.q.hp;have:=h.q.hr;omega
  have tu:2*u<=T:=by rcases hp with h0|⟨hu,_⟩;omega;have:=h1 hu;omega
  have cg:G-1024<=c:=by have:=h.hc;omega
  have y:=evenSite1024 c G T a b e i k p r u v w h.q.he.1 h.q.he.2 h.q.hv.1 h.q.hv.2
   h.q.ha h.b0 h.bi h.so h.limit h.pay.pos ht hp h.pay.floor (fun z => (h.pay.tight z).1)
   hq h.q.hi h.q.hc h.hg cg er tu h.pay.fixed67 h.pay.litH hs
  simpa [d_gp1024x0,Line53.price,Line53.val] using y
 constructor
 ·intro k r e w a H c b v i p T u h lev q g _
  exact site h lev q (.inl ⟨rfl,g.hw⟩) 0
 ·intro k r e w a H G c b v i p T u h lev q hg he hw
  exact site h lev q (.inr ⟨hg,he,.inl hw⟩) e
 ·intro k r e w a H G c b v i p T u h lev q g
  exact site h lev q (.inr ⟨g.hi,g.src,.inr ⟨g.hw,g.eq,g.w2,g.w5⟩⟩) e
theorem gp1024x0 {x:ℕ->ℚ} {db dt du back z joint cr xr sr:ℚ}
 (prices : ∀ d:Line53,ub6 .even 1024 d->
  0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr) :
 7340032-3*back-14*cr+18*db+46*dt+18*du+7*(x 10)-14*(x 14)-32*(x 15)-32*(x 17)+7*(x 18)+25*(x 19)<=0:=by
 have h:=prices _ rules_gp1024x0
 norm_num [d_gp1024x0,Line53.total,Line53.offset] at h
 linear_combination h
section
/-! These projections expose the precise local license still required by each
    joint cut. They preserve the caller's choice of trial, branch and totals. -/
variable {x : ℕ → ℚ} {db dt du back z joint cr xr sr boost mix JB : ℚ}
def book_j4g128x0:Line53:=⟨3157248,0,0,-160356,3032420,-2872064,-180580,0,104043,0,142592,0,-1610774,0,161605,0,107168⟩
theorem j4g128x0 (paid : ∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E->
 0<=d.total 128 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+E*JB) :
 939206091392-142592*back-142592*boost-104043*cr+2892288*db+8595968*dt+2872064*du-107168*sr+80178*(x 10)-180580*(x 14)-160356*(x 15)-3032420*(x 17)+895677*(x 18)-3607385*(x 19)-3157248*(x 4)<=0\/
 ¬ JRulesB72 .e .psi 128 book_j4g128x0 0 0:=by
 by_cases site:JRulesB72 .e .psi 128 book_j4g128x0 0 0
 ·left
  have h:=paid book_j4g128x0 0 0 ⟨by decide,by decide,by decide,site⟩
  norm_num [book_j4g128x0,Line53.total,Line53.offset] at h
  linear_combination 1*h
 exact .inr site
def book_j4g64x2:Line53:=⟨364800,364800,0,-16508,166652,-150144,-16508,0,14202,233088,9600,0,-80630,0,5601,0,5562⟩
theorem j4g64x2 (paid : ∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E->
 0<=d.total 64 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+E*JB) :
 50928646208-2042*JB-9600*back-9600*boost-14202*cr+150144*db+450432*dt+150144*du-233088*joint-5562*sr+8254*(x 10)-16508*(x 14)-16508*(x 15)-166652*(x 17)+48569*(x 18)-182205*(x 19)-364800*(x 4)-364800*(x 5)<=0\/
 ¬ JRulesB72 .e .psi 64 book_j4g64x2 0 2042:=by
 by_cases site:JRulesB72 .e .psi 64 book_j4g64x2 0 2042
 ·left
  have h:=paid book_j4g64x2 0 2042 ⟨by decide,by decide,by decide,site⟩
  norm_num [book_j4g64x2,Line53.total,Line53.offset] at h
  linear_combination 1*h
 exact .inr site
end
end ProximityPrize.SubmissionBinaryLower.Ledger77
end
