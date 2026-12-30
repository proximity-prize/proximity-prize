import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
local notation "OB" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
section ProofsBeta9bOne69
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
set_option maxHeartbeats 3000000 in
theorem OhD {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:4∣τ) (K2:l=1) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=440159*(8*a+20*ρ-8*τ)+780952*H-302224*a+244764*y-809167*τ+757229*max 0 (τ-4)+409441*φ+8990289:=by
 have e76:τ=4→a=0->H= -1->ρ=1->y=1→t=0->5<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=AWy.ZI (by unfold uiu ufA;omega)
  have v:=e.second K2 (by decide)
  norm_num [AT2,ufA,zz,AIO] at v<;>lia
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.ADk
 have mh:=s.low (by decide)
 have base:=s.z rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<=φ:=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear * - hy;split_ifs at hy <;> lia
 have yh:y<=1:=by clear * - hy;split_ifs at hy <;> lia
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s K2
 have MO:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  E12 s K2 (OB base) (OB mh) yl yh pl
 subst l
 clear floor s
 obtain ⟨dl,OJ⟩:=base
 have ez:0<=max 0 (τ-4):=by clear * - ht;lia
 have eb:τ-4<=max 0 (τ-4):=by clear * - ht;lia
 generalize he:max 0 (τ-4)=ew at ez eb ⊢
 clear he
 by_cases h0:τ/4<=0
 .clear * - ht dv mh dl pl OJ yl ez h0;lia
 .by_cases h1:t/2<= -1
  .clear * - ha tt mh yl h1;lia
  .by_cases h2:ρ<=0
   .clear * - mh dl fp hy OJ eb ez h0 h2;lia
   .by_cases h3:a/2<= -1
    .clear * - ha h3;lia
    .by_cases h4:τ/4<=1
     .clear * - e76 dv tt dl fp yh eb h1 h2 h3 h4 ha ht mh pl hy ez h0
      by_contra! bad76
      have eu:=e76 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      lia
     .clear * - tt mh dl OJ MO yh eb h2 h4;lia
set_option maxHeartbeats 3000000 in
theorem OhF {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (dv:4∣τ) (K2:l=1):
 441041*(a%2)<=440159*(8*a+20*ρ-8*τ)+780952*H-302224*a+244764*y-809167*τ+757229*(if τ=8 then τ else max 0 (τ-4))+409441*φ+4494195+242886*i:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.ADk
 have mh:=s.low (by decide)
 have base:=s.o rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<=φ:=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear * - hy;split_ifs at hy <;> omega
 have yh:y<=1:=by clear * - hy;split_ifs at hy <;> omega
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s K2
 have MO:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  E12 s K2 (OB base) (OB mh) yl yh pl
 have KX:=s.one rfl
 have AP9:=s.C6l rfl
 subst l
 clear floor s
 obtain ⟨dl,OJ,po,mi,_⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have e8:τ=8->τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:t/2<= -1
 .clear * - ha tt mh yl h0;omega
 .by_cases h1:a/2<=0
  .by_cases h2:τ/4<=0
   .by_cases h3:H<= -1
    .by_cases h4:ρ<= -1
     .clear * - ht dl h1 h4;omega
     .clear * - ha dv hn mh fp yl ez h0 h2 h4;omega
    .clear * - dv hn tt dl fp yl ez h0 h1 h2 h3;omega
   .by_cases h3:t/2<=0
    .by_cases h4:ρ<=0
     .clear * - dl h1 h2 h4;omega
     .by_cases h5:a<=0
      .by_cases h6:ρ<=1
       .clear * - dl h2 h5 h6;omega
       .by_cases h7:τ/4<=1
        .clear * - ha dv hn tt fp yh eb h0 h6 h7;omega
        .clear * - hn tt dl MO yh eb h0 h5 h7;omega
      .by_cases h6:τ/4<=1
       .by_cases h7:ρ<=1
        .clear * - dv tt hy mi h1 h2 h3 h4 h5 h6 h7;omega
        .clear * - dv hn mh pl yl ez h5 h6 h7;omega
       .clear * - hn mh dl MO yh eb h1 h3 h5 h6;omega
    .by_cases h4:τ/4<=1
     .by_cases h5:ρ<=0
      .clear * - dl h1 h2 h5;omega
      .by_cases h6:a/2<= -1
       .clear * - ha h6;omega
       .by_cases h7:a<=0
        .clear * - hn tt dl fp yh eb h3 h4 h6 h7;omega
        .clear * - dv hn tt fp yh eb h3 h4 h5 h6 h7;omega
     .clear * - hn tt dl MO yh eb h1 h3 h4;omega
  .by_cases h2:τ/4<=1
   .by_cases h3:t/2<=1
    .by_cases h4:ρ<=0
     .by_cases h5:τ/4<=0
      .by_cases h6:a/2<=2
       .by_cases h7:t/2<=0
        .by_cases h8:ρ<= -2
         .clear * - ht hn tt mh dl pl yl ez h1 h3 h4 h7 h8;omega
         .clear * - dv hn mh pl yl ez h1 h5 h8;omega
        .by_cases h8:a/2<=1
         .clear * - ht ha dv hn tt dl fp az OJ hy ez h1 h3 h4 h5 h7 h8;omega
         .by_cases h9:ρ<= -3
          .clear * - ht hn dl pl ez h1 h3 h4 h6 h9;omega
          .clear * - ht dv hn tt fp hy OJ ez h5 h7 h8 h9;omega
       .by_cases h7:t/2<=0
        .clear * - tt mh yl h6 h7;omega
        .by_cases h8:a<=6
         .by_cases h9:H<= -1
          .by_cases TD:ρ<= -3
           .clear * - ht hn dl pl ez h1 h3 h4 h8 TD;omega
           .clear * - dv hn mh fp yl ez h5 h6 h7 TD;omega
          .clear * - ht dv hn pl OJ yl ez h5 h6 h8 h9;omega
         .by_cases h9:ρ<= -3
          .clear * - ht dv tt mh OJ mi yl h3 h5 h8 h9;omega
          .clear * - dv hn mh pl yl ez h5 h8 h9;omega
      .by_cases h6:a/2<=1
       .clear * - hn tt dl pl hy po ez h1 h3 h4 h5 h6;omega
       .clear * - dv hn tt mh pl hy OJ ez h2 h3 h5 h6;omega
     .clear * - dv hn mh pl yl ez h1 h2 h4;omega
    .by_cases h4:τ/4<=0
     .by_cases h5:a/2<=3
      .clear * - ht dv hn tt fp OJ yh ez h3 h4 h5;omega
      .by_cases h6:t/2<=2
       .by_cases h7:ρ<= -4
        .by_cases h8:a/2<=4
         .clear * - ht dl OJ h7 h8;omega
         .by_cases h9:ρ<= -5
          .clear * - ht tt mh dl yl h6 h9;omega
          .clear * - dv hn mh fp yl ez h4 h8 h9;omega
        .clear * - dv hn mh fp yl ez h4 h5 h7;omega
       .clear * - ht dv hn tt mh fp OJ yl ez h4 h6;omega
     .by_cases h5:a/2<=1
      .clear * - dv tt dl fp KX yh ez h1 h2 h3 h4 h5;omega
      .by_cases h6:t/2<=2
       .by_cases h7:ρ<= -1
        .clear * - dv hn tt mh fp hy OJ ez h2 h3 h4 h6 h7;omega
        .clear * - dv hn tt fp yh ez h2 h3 h5 h7;omega
       .by_cases h7:a/2<=2
        .clear * - dv hn tt dl fp yh ez h2 h6 h7;omega
        .by_cases h8:a<=6
         .clear * - dv hn tt dl fp yh ez h2 h6 h7 h8;omega
         .by_cases h9:t/2<=3
          .by_cases TD:H<=5
           .clear * - dv hn mh pl OJ yl ez h2 h4 h6 h7 h8 TD;omega
           .by_cases Qr:ρ<= -2
            .clear * - tt dl hy h4 h9 TD Qr;omega
            .clear * - dv hn fp yl ez h2 h8 TD Qr;omega
          .clear * - dv hn tt mh dl fp hy OJ yh ez h2 h4 h9;omega
   .clear * - ha ht dv hn tt mh dl fp hy OJ MO yh eb e8 po az h2 h1
    by_cases low:8*a+20*ρ-8*τ= -8
    .have up:=(po low).2
     omega
    omega
set_option maxHeartbeats 3000000 in
theorem OhH {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:4∣τ) (K2:l=1):
 441041*(a%2)<=440159*(8*a+20*ρ-8*τ)+780952*H-302224*a+244764*y-809167*τ+757229*(if τ=8 then τ else max 0 (τ-4))+409441*φ+242886*i:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.ADk
 have mh:=s.mid (by decide)
 have base:=s.d rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<=φ:=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear * - hy;split_ifs at hy <;> lia
 have yh:y<=1:=by clear * - hy;split_ifs at hy <;> lia
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s K2
 have MO:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  E12 s K2 (OB base) (OB mh) yl yh pl
 have KX:=s.two rfl
 have WW:=s.umi
 have AP9:=s.AP9 rfl
 subst l
 clear floor s
 obtain ⟨dl,OJ,po,mi,_,no4⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have e8:τ=8->τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2<= -1
 .clear * - ha h0;lia
 .by_cases h1:t/2<= -1
  .clear * - ha tt mh yl h1;lia
  .by_cases h2:τ/4<=0
   .by_cases h3:a<=0
    .clear * - dv hn tt mh dl fp yl ez h0 h1 h2 h3;lia
    .by_cases h4:t/2<=0
     .by_cases h5:ρ<= -1
      .clear * - ht tt mh dl yl h4 h5;lia
      .clear * - dv hn mh pl yl ez h2 h3 h5;lia
     .by_cases h5:a/2<=2
      .clear * - ht dv hn tt mh fp OJ yl ez h2 h4 h5;lia
      .clear * - ht dv hn mh fp OJ yl ez h2 h5;lia
   .by_cases h3:t/2<=1
    .by_cases h4:t/2<=0
     .by_cases h5:ρ<=1
      .clear * - tt mh dl hy h2 h4 h5;lia
      .by_cases h6:τ/4<=1
       .clear * - ha dv hn tt mh fp yl eb h0 h1 h5 h6;lia
       .clear * - hn tt mh dl WW MO yh eb h0 h4 h6;lia
     .by_cases h5:τ/4<=1
      .by_cases h6:ρ<=1
       .by_cases h7:a/2<=0
        .clear * - dl h2 h6 h7;lia
        .by_cases h8:t<=2
         .clear * - tt mh hy WW h2 h6 h8;lia
         .by_cases h9:a<=2
          .by_cases TD:ρ<=0
           .clear * - dl h2 h9 TD;lia
           .clear * - dv hn tt fp yh eb h4 h5 h7 h8 TD;lia
          .clear * - hn tt mh fp hy WW yh eb ez h2 h3 h4 h5 h7 h8 h9;lia
       .clear * - ha dv hn tt fp yh eb h0 h4 h5 h6;lia
      .clear * - hn tt mh dl WW MO yh eb ez h2 h3 h4 h5;lia
    .by_cases h4:τ/4<=1
     .by_cases h5:t/2<=3
      .by_cases h6:a/2<=2
       .by_cases h7:t/2<=2
        .by_cases h8:a/2<=0
         .clear * - hn tt dl fp yh eb h3 h4 h8;lia
         .by_cases h9:ρ<=0
          .by_cases TD:a/2<=1
           .clear * - dl h2 h9 TD;lia
           .by_cases Qr:a<=4
            .clear * - dl no4 h2 h4 h9 TD Qr;lia
            .clear * - ha hn tt mh fp WW yl yh eb ez h2 h3 h4 h7 h9 TD Qr;lia
          .clear * - dv hn tt fp yh eb h3 h4 h8 h9;lia
        .by_cases h8:a<=4
         .clear * - hn tt dl fp yh eb h4 h7 h8;lia
         .by_cases h9:ρ<= -1
          .clear * - dl h2 h6 h9;lia
          .clear * - dv hn tt fp yh eb h4 h7 h8 h9;lia
       .clear * - hn tt mh fp hy WW yh eb ez h2 h3 h4 h5 h6;lia
      .clear * - hn tt mh dl fp hy WW yh eb ez h2 h4 h5;lia
     .clear * - hn tt mh dl pl hy WW MO yh eb ez h2 h3 h4;lia
theorem OhJ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:4∣τ) (K2:l=1):
 441041*(a%2)<=440159*(8*a+20*ρ-8*τ)+780952*H-302224*a+244764*y-809167*τ+757229*max 0 (τ-4)+409441*φ-4447079:=by
 have jl:1<=l/\l<=2:=by rw[K2];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have AqY:=f.az j.1
 have K6:=f.s K2
 obtain ⟨pl,par⟩:=f.pair68 jl
 subst a
 by_cases h0:τ=0
 . subst τ;lia
 have yp:y=1:=hy.trans (if_pos (by omega))
 by_cases he:τ=4
 . by_cases ed:8*1+20*ρ-8*τ=16
   . have nz:=tr he ed;lia
   lia
 by_cases he8:τ=8
 . subst τ;lia
 have UJ:12<=τ:=by lia
 by_cases Qm:24<=τ
 . have MO:=u2z s j (by omega) mh (by omega) (by omega) pl (by omega)
   rw[max_eq_right (by omega)]
   clear * - MO yp tt d Qm mh
   lia
 rcases (show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl<;>first | lia | lia
set_option maxHeartbeats 3000000 in
theorem OhL {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:4∣τ) (K2:l=1) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=440159*(8*a+20*ρ-8*τ)+780952*H-302224*a+244764*y-809167*τ+757229*(if τ=8 then τ else max 0 (τ-4))+409441*φ:=by
 have e76:τ=4→a=4->H=4->ρ=0->y=0→t=4->4<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=AWy.ZI (by unfold uiu ufA;omega)
  have v:=e.second K2 (by decide)
  norm_num [AT2,ufA,zz,AIO] at v<;>lia
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.ADk
 have mh:=s.mid (by decide)
 have base:=s.out rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<=φ:=(floor.pair68 (by subst l;decide)).1
 have yl:=base.1.1
 have yh:=base.1.2
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s K2
 have MO:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  E12 s K2 (OB base) (OB mh) yl yh pl
 have ex0:=(s.extra rfl).2.2.1
 have APy:=s.Ov rfl
 have Da9:=s.uAeF
 have Apr:=s.uuO
 have K5:=s.LPx rfl K2
 subst l
 clear floor s
 obtain ⟨_,p1,dl,p2,p3,p4,_,p6,p7⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have e8:τ=8->τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2<= -1
 .clear * - ha h0;lia
 .by_cases h1:t/2<= -1
  .clear * - ha tt mh yl h1;lia
  .by_cases h2:τ/4<=0
   .by_cases h3:a<=0
    .clear * - dv tt mh dl fp yl ez h0 h1 h2 h3;lia
    .by_cases h4:t/2<=0
     .by_cases h5:a/2<=0
      .by_cases h6:H<=0
       .by_cases h7:ρ<= -1
        .clear * - ht dl h5 h7;lia
        .clear * - dv mh fp yl ez h0 h1 h2 h3 h7;lia
       .clear * - ht dv pl yl p2 ez h2 h3 h5 h6;lia
      .by_cases h6:ρ<= -1
       .clear * - ht tt mh dl yl h4 h6;lia
       .clear * - dv mh pl yl ez h2 h5 h6;lia
     .by_cases h5:a/2<=0
      .clear * - dv tt dl fp yh ez h2 h4 h5;lia
      .by_cases h6:t/2<=1
       .by_cases h7:H<=0
        .by_cases h8:ρ<= -2
         .by_cases h9:a/2<=2
          .clear * - ht tt mh p3 h6 h7 h8 h9;lia
          .clear * - dv tt mh fp p3 ez h2 h4 h6 h7 h9;lia
         .clear * - dv tt fp yh ez h2 h4 h5 h7 h8;lia
        .clear * - ht dv dl fp yl yh Apr ez h2 h3 h4 h5 h6 h7;lia
       .by_cases h7:a/2<=3
        .by_cases h8:ρ<= -3
         .clear * - ht dl h7 h8;lia
         .clear * - ht dv tt dl fp yh p3 ez h2 h3 h5 h6 h8;lia
        .by_cases h8:t/2<=2
         .by_cases h9:ρ<= -4
          .clear * - ht tt mh dl yl ex0 h3 h8 h9;lia
          .by_cases TD:ρ<= -3
           .by_cases Qr:a<=8
            .clear * - ht tt mh yl yh Apr ez h6 h7 h8 TD Qr;lia
            .clear * - dv mh pl yl ez h2 h7 h9 Qr;lia
           .clear * - dv mh pl yl ez h2 h7 TD;lia
         .by_cases h9:a/2<=5
          .clear * - dv tt mh dl fp yl yh p3 ez h2 h7 h8 h9;lia
          .by_cases TD:t/2<=3
           .by_cases Qr:ρ<= -5
            .clear * - ht tt mh pl yl yh Apr ez h2 h6 h7 h9 TD Qr;lia
            .clear * - dv mh pl yl ez h2 h9 Qr;lia
           .clear * - ht tt mh dl fp yl yh Apr ez h2 h3 h6 h7 h9 TD;lia
   .by_cases h3:ρ<=1
    .by_cases h4:t/2<=0
     .clear * - tt mh yl Apr h2 h3 h4;lia
     .by_cases h5:a/2<=1
      .by_cases h6:ρ<=0
       .clear * - dl h2 h5 h6;lia
       .by_cases h7:a/2<=0
        .clear * - dl h2 h3 h7;lia
        .by_cases h8:a<=2
         .by_cases h9:t/2<=1
          .by_cases TD:H<=2
           .by_cases Qr:τ/4<=1
            .clear * - dv tt p1 Da9 h2 h3 h4 h6 h7 h8 TD Qr;exfalso;apply Da9 <;> lia
            .clear * - dl h3 h8 Qr;lia
           .by_cases Qr:τ/4<=1
            .clear * - dv tt fp yl eb h4 h6 h7 TD Qr;lia
            .clear * - dl h3 h8 Qr;lia
          .clear * - ha ht dv hn tt mh pl yl yh az fp MO ex0 APy p1 dl p2 p3 p4 p6 p7 ez eb e8 h3 h7 h8 h9;lia
         .by_cases h9:τ/4<=1
          .clear * - dv tt fp yh eb h4 h6 h7 h8 h9;lia
          .clear * - dl h3 h5 h9;lia
      .by_cases h6:τ/4<=1
       .by_cases h7:t/2<=2
        .by_cases h8:ρ<=0
         .by_cases h9:H<=4
          .by_cases TD:a<=4
           .clear * - e76 dl yl p4 APy eb h2 h5 h6 h8 h9 TD ha dv tt mh yh p1 ez fp
            by_contra! bad76
            have eu:=e76 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            lia
           .by_cases Qr:t/2<=1
            .clear * - tt mh yl Apr ez h2 h3 h4 h8 Qr;lia
            .by_cases UJ:ρ<= -1
             .clear * - tt mh yl Apr ez h2 h3 h7 UJ;lia
             .clear * - dv tt fp yh ez h6 TD Qr UJ;lia
          .by_cases TD:ρ<= -1
           .clear * - tt dl yl h2 h7 h9 TD;lia
           .by_cases Qr:t/2<=1
            .clear * - tt dl yl h2 h8 h9 Qr;lia
            .by_cases UJ:H<=5
             .by_cases yR:t<=4
              .clear * - tt dl yl h2 h8 h9 yR;lia
              .clear * - dv tt fp p1 ez h2 h5 h6 TD Qr UJ yR;lia
             .clear * - dv tt yl p7 h2 h5 h6 h7 h8 TD UJ;lia
         .clear * - dv tt fp yh ez h4 h5 h6 h8;lia
        .by_cases h8:a/2<=2
         .clear * - dv tt dl fp p1 ez h2 h6 h7 h8;lia
         .by_cases h9:t/2<=3
          .by_cases TD:a/2<=3
           .by_cases Qr:a<=6
            .by_cases UJ:ρ<= -1
             .clear * - dl h2 Qr UJ;lia
             .clear * - dv tt fp yh ez h6 h7 h8 UJ;lia
            .by_cases UJ:ρ<= -2
             .clear * - dl h2 TD UJ;lia
             .clear * - dv tt fp yl p1 p3 ez h2 h6 h7 TD Qr UJ;lia
           .clear * - dv tt mh fp yl Apr ez h2 h3 h6 h7 h9 TD;lia
          .clear * - dv tt mh dl fp yl yh Apr ez h2 h6 h9;lia
       .by_cases h7:τ/4<=2
        .clear * - dv mh dl pl yl p1 Apr ez e8 h2 h3 h6 h7;lia
        .clear * - mh dl pl yl p1 Apr eb ez h2 h3 h7;lia
    .by_cases h4:τ/4<=1
     .clear * - ha dv tt mh fp eb h0 h1 h3 h4;lia
     .clear * - ha tt mh dl pl yl Apr MO eb h0 h3 h4;lia
theorem Oum {h:ℤ} {l:ℕ} (level:h=4) (K2:l=1):
 CPR ⟨440159,780952,-302224,244764,-809167,757229,409441⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv AWy
 have hi:=row.nn
 have hm:=row.mn
 have Kw:=row.kind
 subst h;have dw:=dv
 have Ab1:max 0 (τ-4)<=W5 4 τ:=by unfold W5;split_ifs<;>omega
 interval_cases k
 .have c:=OhD row dw K2 AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=OhF row dw K2;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=OhH row dw K2;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=OhJ row dw K2;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=OhL row dw K2 AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
theorem OhE {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:4∣τ) (K2:l=1):
 441041*(a%2)<=439365*(8*a+20*ρ-8*τ)+786023*H-300943*a+244022*y-773827*τ+760225*max 0 (τ-4)+396449*φ+8990289:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.ADk
 have mh:=s.low (by decide)
 have base:=s.z rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<=φ:=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear * - hy;split_ifs at hy <;> lia
 have yh:y<=1:=by clear * - hy;split_ifs at hy <;> lia
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s K2
 have MO:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  E12 s K2 (OB base) (OB mh) yl yh pl
 subst l
 clear floor s
 obtain ⟨dl,OJ⟩:=base
 have ez:0<=max 0 (τ-4):=by clear * - ht;lia
 have eb:τ-4<=max 0 (τ-4):=by clear * - ht;lia
 generalize he:max 0 (τ-4)=ew at ez eb ⊢
 clear he
 by_cases h0:τ/4<=0
 .clear * - ht dv mh dl pl OJ yl ez h0;lia
 .by_cases h1:t/2<= -1
  .clear * - ha tt mh yl h1;lia
  .by_cases h2:ρ<=0
   .clear * - mh dl fp hy OJ eb ez h0 h2;lia
   .by_cases h3:a/2<= -1
    .clear * - ha h3;lia
    .by_cases h4:τ/4<=1
     .clear * - dv tt dl fp yh eb h1 h2 h3 h4;lia
     .clear * - tt mh dl OJ MO yh eb h2 h4;lia
set_option maxHeartbeats 3000000 in
theorem OhG {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (dv:4∣τ) (K2:l=1) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=439365*(8*a+20*ρ-8*τ)+786023*H-300943*a+244022*y-773827*τ+760225*(if τ=8 then τ else max 0 (τ-4))+396449*φ+4494195:=by
 have e76:τ=4→a=3->H=4->ρ=0->y=1→t=4->4<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=AWy.ZI (by unfold uiu ufA;omega)
  have v:=e.second K2 (by decide)
  norm_num [AT2,ufA,zz,AIO] at v<;>omega
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.ADk
 have mh:=s.low (by decide)
 have base:=s.o rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<=φ:=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear * - hy;split_ifs at hy <;> omega
 have yh:y<=1:=by clear * - hy;split_ifs at hy <;> omega
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s K2
 have MO:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  E12 s K2 (OB base) (OB mh) yl yh pl
 have KX:=s.one rfl
 have AP9:=s.C6l rfl
 subst l
 clear floor s
 obtain ⟨dl,OJ,po,mi,_⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have e8:τ=8->τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:t/2<= -1
 .clear * - ha tt mh yl h0;omega
 .by_cases h1:a/2<=0
  .by_cases h2:τ/4<=0
   .by_cases h3:H<= -1
    .by_cases h4:ρ<= -1
     .clear * - ht dl h1 h4;omega
     .clear * - ha dv hn mh fp yl ez h0 h2 h4;omega
    .clear * - dv hn tt dl fp yl ez h0 h1 h2 h3;omega
   .by_cases h3:t/2<=0
    .by_cases h4:ρ<=0
     .clear * - dl h1 h2 h4;omega
     .by_cases h5:a<=0
      .by_cases h6:ρ<=1
       .clear * - dl h2 h5 h6;omega
       .by_cases h7:τ/4<=1
        .clear * - ha dv hn tt fp yh eb h0 h6 h7;omega
        .clear * - hn tt dl MO yh eb h0 h5 h7;omega
      .by_cases h6:τ/4<=1
       .by_cases h7:ρ<=1
        .clear * - dv tt hy mi h1 h2 h3 h4 h5 h6 h7;omega
        .clear * - dv hn mh pl yl ez h5 h6 h7;omega
       .clear * - hn mh dl MO yh eb h1 h3 h5 h6;omega
    .by_cases h4:τ/4<=1
     .by_cases h5:ρ<=0
      .clear * - dl h1 h2 h5;omega
      .by_cases h6:a/2<= -1
       .clear * - ha h6;omega
       .by_cases h7:a<=0
        .clear * - MO pl OJ hy mh dv ht ha hn tt dl fp yh eb h3 h4 h6 h7;omega
        .clear * - dv hn tt fp yh eb h3 h4 h5 h6 h7;omega
     .clear * - hn tt dl MO yh eb h1 h3 h4;omega
  .by_cases h2:τ/4<=1
   .by_cases h3:t/2<=1
    .by_cases h4:ρ<=0
     .by_cases h5:τ/4<=0
      .by_cases h6:a/2<=2
       .by_cases h7:t/2<=0
        .by_cases h8:ρ<= -2
         .clear * - ht hn tt mh dl pl yl ez h1 h3 h4 h7 h8;omega
         .clear * - dv hn mh pl yl ez h1 h5 h8;omega
        .by_cases h8:a/2<=1
         .clear * - dv hn tt dl pl hy ez h1 h3 h4 h5 h7 h8;omega
         .by_cases h9:ρ<= -3
          .clear * - ht hn dl pl ez h1 h3 h4 h6 h9;omega
          .clear * - ht dv hn tt fp hy OJ ez h5 h7 h8 h9;omega
       .by_cases h7:t/2<=0
        .clear * - tt mh yl h6 h7;omega
        .by_cases h8:a<=6
         .by_cases h9:H<= -1
          .by_cases TD:ρ<= -3
           .clear * - ht hn dl pl ez h1 h3 h4 h8 TD;omega
           .clear * - dv hn mh fp yl ez h5 h6 h7 TD;omega
          .clear * - ht dv hn pl OJ yl ez h5 h6 h8 h9;omega
         .by_cases h9:ρ<= -3
          .clear * - ht dv tt mh OJ mi yl h3 h5 h8 h9;omega
          .clear * - dv hn mh pl yl ez h5 h8 h9;omega
      .by_cases h6:a/2<=1
       .clear * - hn tt dl pl hy po ez h1 h3 h4 h5 h6;omega
       .clear * - dv hn tt mh pl hy OJ ez h2 h3 h5 h6;omega
     .clear * - dv hn mh pl yl ez h1 h2 h4;omega
    .by_cases h4:τ/4<=0
     .by_cases h5:a/2<=3
      .clear * - ht dv hn tt fp OJ yh ez h3 h4 h5;omega
      .by_cases h6:t/2<=2
       .by_cases h7:ρ<= -4
        .by_cases h8:a/2<=4
         .clear * - ht dl OJ h7 h8;omega
         .by_cases h9:ρ<= -5
          .clear * - ht tt mh dl yl h6 h9;omega
          .clear * - dv hn mh fp yl ez h4 h8 h9;omega
        .clear * - dv hn mh fp yl ez h4 h5 h7;omega
       .clear * - ht dv hn tt mh fp OJ yl ez h4 h6;omega
     .by_cases h5:a/2<=1
      .clear * - e76 dv tt dl fp KX yh ez h1 h2 h3 h4 h5 ha ht mh pl hy eb
       by_contra! bad76
       have eu:=e76 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
       omega
      .by_cases h6:t/2<=2
       .by_cases h7:ρ<= -1
        .clear * - dv hn tt mh fp hy OJ ez h2 h3 h4 h6 h7;omega
        .clear * - dv hn tt fp yh ez h2 h3 h5 h7;omega
       .by_cases h7:a/2<=2
        .clear * - dv hn tt dl fp yh ez h2 h6 h7;omega
        .by_cases h8:a<=6
         .clear * - dv hn tt dl fp yh ez h2 h6 h7 h8;omega
         .by_cases h9:t/2<=3
          .by_cases TD:H<=5
           .clear * - dv hn mh pl OJ yl ez h2 h4 h6 h7 h8 TD;omega
           .by_cases Qr:ρ<= -2
            .clear * - tt dl hy h4 h9 TD Qr;omega
            .clear * - dv hn fp yl ez h2 h8 TD Qr;omega
          .clear * - dv hn tt mh dl fp hy OJ yh ez h2 h4 h9;omega
   .clear * - hn tt mh dl fp hy OJ MO yh eb h2;omega
set_option maxHeartbeats 3000000 in
theorem OhI {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:4∣τ) (K2:l=1):
 441041*(a%2)<=439365*(8*a+20*ρ-8*τ)+786023*H-300943*a+244022*y-773827*τ+760225*(if τ=8 then τ else max 0 (τ-4))+396449*φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.ADk
 have mh:=s.mid (by decide)
 have base:=s.d rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<=φ:=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear * - hy;split_ifs at hy <;> lia
 have yh:y<=1:=by clear * - hy;split_ifs at hy <;> lia
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s K2
 have MO:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  E12 s K2 (OB base) (OB mh) yl yh pl
 have KX:=s.two rfl
 have WW:=s.umi
 have AP9:=s.AP9 rfl
 subst l
 clear floor s
 obtain ⟨dl,OJ,po,mi,_,no4⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have e8:τ=8->τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2<= -1
 .clear * - ha h0;lia
 .by_cases h1:t/2<= -1
  .clear * - ha tt mh yl h1;lia
  .by_cases h2:τ/4<=0
   .by_cases h3:a<=0
    .clear * - dv hn tt mh dl fp yl ez h0 h1 h2 h3;lia
    .by_cases h4:t/2<=0
     .by_cases h5:ρ<= -1
      .clear * - ht tt mh dl yl h4 h5;lia
      .clear * - dv hn mh pl yl ez h2 h3 h5;lia
     .by_cases h5:a/2<=2
      .clear * - ht dv hn tt mh fp OJ yl ez h2 h4 h5;lia
      .clear * - ht dv hn mh fp OJ yl ez h2 h5;lia
   .by_cases h3:t/2<=1
    .by_cases h4:t/2<=0
     .by_cases h5:ρ<=1
      .clear * - tt mh dl hy h2 h4 h5;lia
      .by_cases h6:τ/4<=1
       .clear * - ha dv hn tt mh fp yl eb h0 h1 h5 h6;lia
       .clear * - hn tt mh dl WW MO yh eb h0 h4 h6;lia
     .by_cases h5:τ/4<=1
      .by_cases h6:ρ<=1
       .by_cases h7:a/2<=0
        .clear * - dl h2 h6 h7;lia
        .by_cases h8:t<=2
         .clear * - tt mh hy WW h2 h6 h8;lia
         .by_cases h9:a<=2
          .by_cases TD:ρ<=0
           .clear * - dl h2 h9 TD;lia
           .clear * - dv hn tt fp yh eb h4 h5 h7 h8 TD;lia
          .clear * - hn tt mh fp hy WW yh eb ez h2 h3 h4 h5 h7 h8 h9;lia
       .clear * - ha dv hn tt fp yh eb h0 h4 h5 h6;lia
      .clear * - hn tt mh dl WW MO yh eb ez h2 h3 h4 h5;lia
    .by_cases h4:τ/4<=1
     .by_cases h5:t/2<=3
      .by_cases h6:a/2<=2
       .by_cases h7:t/2<=2
        .by_cases h8:a/2<=0
         .clear * - MO pl OJ hy mh dv ht ha hn tt dl fp yh eb h3 h4 h8;lia
         .by_cases h9:ρ<=0
          .by_cases TD:a/2<=1
           .clear * - dl h2 h9 TD;lia
           .by_cases Qr:a<=4
            .clear * - dl no4 h2 h4 h9 TD Qr;lia
            .clear * - ha hn tt mh fp WW yl yh eb ez h2 h3 h4 h7 h9 TD Qr;lia
          .clear * - dv hn tt fp yh eb h3 h4 h8 h9;lia
        .by_cases h8:a<=4
         .clear * - MO pl OJ hy mh dv ht ha hn tt dl fp yh eb h4 h7 h8;lia
         .by_cases h9:ρ<= -1
          .clear * - dl h2 h6 h9;lia
          .clear * - dv hn tt fp yh eb h4 h7 h8 h9;lia
       .clear * - hn tt mh fp hy WW yh eb ez h2 h3 h4 h5 h6;lia
      .clear * - hn tt mh dl fp hy WW yh eb ez h2 h4 h5;lia
     .clear * - hn tt mh dl pl hy WW MO yh eb ez h2 h3 h4;lia
theorem OhK {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:4∣τ) (K2:l=1):
 441041*(a%2)<=439365*(8*a+20*ρ-8*τ)+786023*H-300943*a+244022*y-773827*τ+760225*max 0 (τ-4)+396449*φ-4447079:=by
 have jl:1<=l/\l<=2:=by rw[K2];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have AqY:=f.az j.1
 have K6:=f.s K2
 obtain ⟨pl,par⟩:=f.pair68 jl
 subst a
 by_cases h0:τ=0
 . subst τ;lia
 have yp:y=1:=hy.trans (if_pos (by omega))
 by_cases he:τ=4
 . by_cases ed:8*1+20*ρ-8*τ=16
   . have nz:=tr he ed;lia
   lia
 by_cases he8:τ=8
 . subst τ;lia
 have UJ:12<=τ:=by lia
 by_cases Qm:24<=τ
 . have MO:=u2z s j (by omega) mh (by omega) (by omega) pl (by omega)
   rw[max_eq_right (by omega)]
   clear * - MO yp tt d Qm mh
   lia
 rcases (show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl<;>first | lia | lia
set_option maxHeartbeats 3000000 in
theorem OhM {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:4∣τ) (K2:l=1):
 441041*(a%2)<=439365*(8*a+20*ρ-8*τ)+786023*H-300943*a+244022*y-773827*τ+760225*(if τ=8 then τ else max 0 (τ-4))+396449*φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.ADk
 have mh:=s.mid (by decide)
 have base:=s.out rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<=φ:=(floor.pair68 (by subst l;decide)).1
 have yl:=base.1.1
 have yh:=base.1.2
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s K2
 have MO:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  E12 s K2 (OB base) (OB mh) yl yh pl
 have ex0:=(s.extra rfl).2.2.1
 have APy:=s.Ov rfl
 have Da9:=s.uAeF
 have Apr:=s.uuO
 have K5:=s.LPx rfl K2
 subst l
 clear floor s
 obtain ⟨_,p1,dl,p2,p3,p4,_,p6,p7⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have e8:τ=8->τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2<= -1
 .clear * - ha h0;lia
 .by_cases h1:t/2<= -1
  .clear * - ha tt mh yl h1;lia
  .by_cases h2:τ/4<=0
   .by_cases h3:a<=0
    .clear * - dv tt mh dl fp yl ez h0 h1 h2 h3;lia
    .by_cases h4:t/2<=0
     .by_cases h5:a/2<=0
      .by_cases h6:H<=0
       .by_cases h7:ρ<= -1
        .clear * - ht dl h5 h7;lia
        .clear * - dv mh fp yl ez h0 h1 h2 h3 h7;lia
       .clear * - ht dv pl yl p2 ez h2 h3 h5 h6;lia
      .by_cases h6:ρ<= -1
       .clear * - ht tt mh dl yl h4 h6;lia
       .clear * - dv mh pl yl ez h2 h5 h6;lia
     .by_cases h5:a/2<=0
      .clear * - dv tt dl fp yh ez h2 h4 h5;lia
      .by_cases h6:t/2<=1
       .by_cases h7:H<=0
        .by_cases h8:ρ<= -2
         .by_cases h9:a/2<=2
          .clear * - ht tt mh p3 h6 h7 h8 h9;lia
          .clear * - dv tt mh fp p3 ez h2 h4 h6 h7 h9;lia
         .clear * - dv tt fp yh ez h2 h4 h5 h7 h8;lia
        .clear * - ht dv dl fp yl yh Apr ez h2 h3 h4 h5 h6 h7;lia
       .by_cases h7:a/2<=3
        .by_cases h8:ρ<= -3
         .clear * - ht dl h7 h8;lia
         .clear * - ht dv tt dl fp yh p3 ez h2 h3 h5 h6 h8;lia
        .by_cases h8:t/2<=2
         .by_cases h9:ρ<= -4
          .clear * - ht tt mh dl yl ex0 h3 h8 h9;lia
          .by_cases TD:ρ<= -3
           .by_cases Qr:a<=8
            .clear * - ht tt mh yl yh Apr ez h6 h7 h8 TD Qr;lia
            .clear * - dv mh pl yl ez h2 h7 h9 Qr;lia
           .clear * - dv mh pl yl ez h2 h7 TD;lia
         .by_cases h9:a/2<=5
          .clear * - dv tt mh dl fp yl yh p3 ez h2 h7 h8 h9;lia
          .by_cases TD:t/2<=3
           .by_cases Qr:ρ<= -5
            .clear * - ht tt mh pl yl yh Apr ez h2 h6 h7 h9 TD Qr;lia
            .clear * - dv mh pl yl ez h2 h9 Qr;lia
           .clear * - ht tt mh dl fp yl yh Apr ez h2 h3 h6 h7 h9 TD;lia
   .by_cases h3:ρ<=1
    .by_cases h4:t/2<=0
     .clear * - tt mh yl Apr h2 h3 h4;lia
     .by_cases h5:a/2<=1
      .by_cases h6:ρ<=0
       .clear * - dl h2 h5 h6;lia
       .by_cases h7:a/2<=0
        .clear * - dl h2 h3 h7;lia
        .by_cases h8:a<=2
         .by_cases h9:t/2<=1
          .by_cases TD:H<=2
           .by_cases Qr:τ/4<=1
            .clear * - dv tt p1 Da9 h2 h3 h4 h6 h7 h8 TD Qr;exfalso;apply Da9 <;> lia
            .clear * - dl h3 h8 Qr;lia
           .by_cases Qr:τ/4<=1
            .clear * - dv tt fp yl eb h4 h6 h7 TD Qr;lia
            .clear * - dl h3 h8 Qr;lia
          .clear * - ha ht dv hn tt mh pl yl yh az fp MO ex0 APy p1 dl p2 p3 p4 p6 p7 ez eb e8 h3 h7 h8 h9;lia
         .by_cases h9:τ/4<=1
          .clear * - dv tt fp yh eb h4 h6 h7 h8 h9;lia
          .clear * - dl h3 h5 h9;lia
      .by_cases h6:τ/4<=1
       .by_cases h7:t/2<=2
        .by_cases h8:ρ<=0
         .by_cases h9:H<=4
          .by_cases TD:a<=4
           .clear * - dl yl p4 APy eb h2 h5 h6 h8 h9 TD;lia
           .by_cases Qr:t/2<=1
            .clear * - tt mh yl Apr ez h2 h3 h4 h8 Qr;lia
            .by_cases UJ:ρ<= -1
             .clear * - tt mh yl Apr ez h2 h3 h7 UJ;lia
             .clear * - dv tt fp yh ez h6 TD Qr UJ;lia
          .by_cases TD:ρ<= -1
           .clear * - tt dl yl h2 h7 h9 TD;lia
           .by_cases Qr:t/2<=1
            .clear * - tt dl yl h2 h8 h9 Qr;lia
            .by_cases UJ:H<=5
             .by_cases yR:t<=4
              .clear * - tt dl yl h2 h8 h9 yR;lia
              .clear * - dv tt fp p1 ez h2 h5 h6 TD Qr UJ yR;lia
             .clear * - dv tt yl p7 h2 h5 h6 h7 h8 TD UJ;lia
         .clear * - dv tt fp yh ez h4 h5 h6 h8;lia
        .by_cases h8:a/2<=2
         .clear * - dv tt dl fp p1 ez h2 h6 h7 h8;lia
         .by_cases h9:t/2<=3
          .by_cases TD:a/2<=3
           .by_cases Qr:a<=6
            .by_cases UJ:ρ<= -1
             .clear * - dl h2 Qr UJ;lia
             .clear * - dv tt fp yh ez h6 h7 h8 UJ;lia
            .by_cases UJ:ρ<= -2
             .clear * - dl h2 TD UJ;lia
             .clear * - dv tt fp yl p1 p3 ez h2 h6 h7 TD Qr UJ;lia
           .clear * - dv tt mh fp yl Apr ez h2 h3 h6 h7 h9 TD;lia
          .clear * - dv tt mh dl fp yl yh Apr ez h2 h6 h9;lia
       .by_cases h7:τ/4<=2
        .clear * - dv mh dl pl yl p1 Apr ez e8 h2 h3 h6 h7;lia
        .clear * - mh dl pl yl p1 Apr eb ez h2 h3 h7;lia
    .by_cases h4:τ/4<=1
     .clear * - ha dv tt mh fp eb h0 h1 h3 h4;lia
     .clear * - ha tt mh dl pl yl Apr MO eb h0 h3 h4;lia
theorem Oun {h:ℤ} {l:ℕ} (level:h=4) (K2:l=1):
 CPR ⟨439365,786023,-300943,244022,-773827,760225,396449⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv AWy
 have hi:=row.nn
 have hm:=row.mn
 have Kw:=row.kind
 subst h;have dw:=dv
 have Ab1:max 0 (τ-4)<=W5 4 τ:=by unfold W5;split_ifs<;>omega
 interval_cases k
 .have c:=OhE row dw K2;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=OhG row dw K2 AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=OhI row dw K2;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=OhK row dw K2;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=OhM row dw K2;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
theorem O2r {W A R H Ws S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Ws S U C B)
 (AcM:∀ (p:lK) (r:SK),CPR p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (K2:l=1) (infty:A+4*R<=W-4):
 C6t W n0 n1 v den E i m:=by
 apply C6t.pair
 . have data:=AcM _ _ (Oum level K2)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold SK.RA;simp only[SK.total,lK.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 . have data:=AcM _ _ (Oun level K2)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold SK.RA;simp only[SK.total,lK.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end ProofsBeta9bOne69
section ProofsBeta9bTwo69
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem RkK {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:4∣τ) (K2:l=2) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=431503*(8*a+20*ρ-8*τ)+838703*H-290727*a+187015*y-878415*τ+1180629*max 0 (τ-4)+8990289:=by
 have e76:τ=4→a=0->H= -1->ρ=1->y=1→t=0->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=AWy.ZI (by unfold uiu ufA;omega)
  have v:=(e.AHX (by omega)).1 (by decide)
  norm_num [AT2,ufA,zz,AIO] at v<;>lia
 have jl:1<=l/\l<=2:=by rw[K2];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,OJ⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 . rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;lia
   by_cases hτ:τ=0
   . subst τ;lia
   have yp:y=1:=hy.trans (if_pos (by omega))
   have EOT:=s.uv5 (by decide) (by omega)
   norm_num [ubQ.uhx,ubQ.ufX] at EOT
   have ap:a%2=0:=by have:=f.az j.1;lia
   by_cases z76:τ=4
   . by_contra! no
     refine e76 z76 ?_ ?_ ?_ yp ?_<;>clear e76<;>lia
   lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 . rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;lia
   subst a;lia
 have Qm:-4<=8*a+20*ρ-8*τ:=by clear * - d de0 de1;lia
 clear * - Qm ha ht mh hy OJ pl;lia
theorem RkL {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (dv:4∣τ) (K2:l=2):
 441041*(a%2)<=431503*(8*a+20*ρ-8*τ)+838703*H-290727*a+187015*y-878415*τ+1180629*(if τ=8 then τ else max 0 (τ-4))+4494195+242886*i:=by
 have jl:1<=l/\l<=2:=by rw[K2];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have KX:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de1:8*a+20*ρ-8*τ= -8
 . rw[de1]
   obtain ⟨AGG,hh⟩:=pos de1
   by_cases small:τ=4
   . subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn KX de1;lia
     subst ρ;have ea:a=4-5*z-1:=by clear * - hn KX de1;lia
     subst a;clear * - hn KX ha tt AGG hh dv pl par hy;lia
   have hi:8<=τ:=by clear * - hn KX ht dv AGG small;lia
   have b:=s.AJO (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left AGG] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn KX de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - hn KX de1;lia
   subst a
   subst l
   have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
   have BZO:=b.par (by decide);have b2:=b.second rfl;unfold AIO at b2
   clear * - hn KX ha hi tt hh dv faz fsz fr BZO b2;omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 . rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn KX de2;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear * - hn KX de2;lia
   subst a;have f1:=first de2
   have AP9:=s.C6l rfl
   have az:=f.az j.1
   clear * - hn KX ha ht tt mh dv pl hy OJ f1 de2 AP9 az par
   by_cases small:τ=4
   . subst τ;lia
   by_cases eight:τ=8
   . subst τ;lia
   lia
 by_cases de3:8*a+20*ρ-8*τ=0
 . rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn KX de3;lia
   subst ρ;have ea:a=τ-5*z:=by clear * - hn KX de3;lia
   subst a;lia
 have Qm:4<=8*a+20*ρ-8*τ:=by clear * - hn KX d de1 de2 de3;lia
 clear * - hn KX Qm ha ht mh hy OJ pl;lia
theorem RkM {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:4∣τ) (K2:l=2):
 441041*(a%2)<=431503*(8*a+20*ρ-8*τ)+838703*H-290727*a+187015*y-878415*τ+1180629*(if τ=8 then τ else max 0 (τ-4))+242886*i:=by
 have jl:1<=l/\l<=2:=by rw[K2];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,OJ,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have KX:=s.two rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ=0
 . rw[de3]
   by_cases hτ0:τ=0
   . subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;lia
   by_cases hτ4:τ=4
   . subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn KX de3;lia
     subst ρ;have ea:a=4-5*z:=by clear * - hn KX de3;lia
     subst a;have:=pos de3;have:=no4 de3 rfl;lia
   have hi:8<=τ:=by clear * - hn KX ht dv hτ0 hτ4;lia
   have b:=s.AJO (by omega) hi (Or.inr ⟨rfl,de3⟩)
   have hgt:0<τ:=by lia
   rw[ite_eq_left hgt] at hy;subst y
   have AGG:a+1<=H:=(pos de3).1 hgt
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn KX de3;lia
   subst ρ;have ea:a=τ-5*z:=by clear * - hn KX de3;lia
   subst a
   subst l
   have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
   have BZO:=b.par (by decide);have b2:=b.second rfl;unfold AIO at b2
   clear * - hn KX ha hi tt AGG dv faz fsz fr BZO b2;lia
 by_cases de4:8*a+20*ρ-8*τ=4
 . rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn KX de4;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - hn KX de4;lia
   subst a
   by_cases hτ0:τ=0
   . subst τ;simp at hy;subst y;lia
   have small:=s.umi (by omega)
   have bound:τ-5*z-2+1<=H:=by clear * - hn KX small ha ht mh dv hτ0 tt hy;lia
   have az:=f.az j.1
   have K3:=u2z s j (by omega) mh (by split_ifs at hy<;>omega) (by split_ifs at hy<;>omega) pl
   clear * - hn KX bound ht ha dv hτ0 hy pl az par tt K3
   by_cases h4:τ=4
   . subst τ;lia
   have hi:8<=τ:=by lia
   have hy1:y=1:=hy.trans (if_pos (by omega))
   by_cases h8:τ=8
   . rw[if_pos h8];lia
   have UJ:12<=τ:=by lia
   have MO:=K3 (by omega)
   clear * - hn KX bound UJ ha hy1 MO tt
   rw[ite_eq_right (by omega),max_eq_right (by omega)]
   lia
 by_cases de5:8*a+20*ρ-8*τ=8
 . rw[de5]
   by_cases zero:τ=0
   . have aa:a<=8:=(OJ.resolve_right (by omega)).2.trans de5.le
     subst τ;lia
   have node:=s.umi (by omega)
   have hy1:y=1:=hy.trans (if_pos (by omega))
   have lower:4<=τ:=by lia
   have ah:a<=H+1:=by lia
   by_cases h4:τ=4
   . have hH:1<=H:=by
       by_contra! he
       have a1:a=1:=by lia
       clear * - hn KX de5 h4 a1
       first | lia | lia
     lia
   have hi:8<=τ:=by lia
   split_ifs<;>lia
 by_cases de6:8*a+20*ρ-8*τ=12
 . rw[de6]
   have CxN:=F9f s dv de6
   clear * - hn KX mh pl CxN
   rcases CxN with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   .norm_num;lia
   rw[max_eq_right (by omega)]
   lia
 have Qm:16<=8*a+20*ρ-8*τ:=by clear * - hn KX d de3 de4 de5 de6;lia
 have WW:=s.umi
 clear * - hn KX Qm ha ht mh hy OJ pl tt dv WW
 by_cases hp:τ=0<;>lia
theorem RkN {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:4∣τ) (K2:l=2):
 441041*(a%2)<=431503*(8*a+20*ρ-8*τ)+838703*H-290727*a+187015*y-878415*τ+1180629*max 0 (τ-4)-4447079:=by
 have jl:1<=l/\l<=2:=by rw[K2];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 subst a
 by_cases h0:τ=0
 . subst τ;lia
 have yp:y=1:=hy.trans (if_pos (by omega))
 by_cases he:τ=4
 . by_cases ed:8*1+20*ρ-8*τ=16
   . have nz:=tr he ed;lia
   lia
 by_cases he8:τ=8
 . subst τ;lia
 have UJ:12<=τ:=by lia
 by_cases Qm:24<=τ
 . have MO:=u2z s j (by omega) mh (by omega) (by omega) pl (by omega)
   rw[max_eq_right (by omega)]
   clear * - MO yp tt d Qm mh
   lia
 rcases (show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl<;>first | lia | lia
theorem RkO {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:4∣τ) (K2:l=2) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=431503*(8*a+20*ρ-8*τ)+838703*H-290727*a+187015*y-878415*τ+1180629*(if τ=8 then τ else max 0 (τ-4)):=by
 have EXG:τ=4→a=0->H=0->ρ=2->y=0→t=0->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=AWy.ZI (by unfold uiu ufA;omega)
  have v:=(e.AHX (by omega)).1 (by decide)
  norm_num [zz,AIO] at v
 have jl:1<=l/\l<=2:=by rw[K2];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 have Apr:=s.uuO
 have exclusion (hτ:τ=4) (ha:a=4) (hr:ρ=0) (hh:H=4):False:=
  (s.Ov rfl hτ ha hr hh jl).2 K2
 have APy:=s.Ov rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have AB3:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ=0
 . rw[de3]
   by_cases hi:12<=τ
   . have eq:=yu (by omega)
     have ah:=(pos (by omega) de3).1
     have ZI:=s.A9G (by omega) (by omega)
     have Qm:12<=τ:=hi
     by_cases e:8<=H
     . clear * - Qm ah e pl eq ha
       first | lia | lia
     have even:a%2=0:=by have oh:=(pos (by omega) de3).2;lia
     have hh:0<=ρ:=by lia
     have neg:a+y+ρ-2*τ<0:=by lia
     have ht0:0<=t:=by lia
     have MG:a=0->13<=τ:=by intro h0;lia
     have bp:0<=ufA a ρ τ y t:=by
       unfold ufA
       clear * - ha tt hh eq mh Qm
       first | lia | lia
     have bound:2*τ-a-ρ-t-4<=4*φ:=by
       have MO:=ZI.two K2
       unfold AT2 AIO at MO
       clear * - Qm ah e eq ha de3 tt bp MO ht0
       first | lia | lia
     rw[even]
     rw[ite_eq_right (by omega),max_eq_right (by omega)]
     clear * - Qm ah MG eq ha de3 tt bound dv ZI j bp neg even K2
     by_cases zero:a=0
     .have K4:20<=τ:=by lia
      clear * - Qm ah eq ha de3 tt bound K4 zero
      first | lia | lia
     by_cases sml:a=2/\τ=12
     .have MO:=ZI.two K2
      unfold AT2 AIO at MO
      clear * - MO bp sml de3 tt eq ah
      first | lia | lia
     have split:20<=τ\/τ=16\/τ=12:=by omega
     rcases split with hi|rfl|rfl
     .clear * - hi ah eq ha de3 tt bound;lia
     .have p:6<=a:=by lia
      clear * - p ah eq de3 tt bound;lia
     .have p:7<=a:=by lia
      clear * - p ah eq de3 tt bound;lia
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;lia
   subst ρ
   have ea:a=τ-5*z:=by clear * - de3;lia
   subst a
   grind -ring
 by_cases de4:8*a+20*ρ-8*τ=4
 . rw[de4]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;lia
   have rr:ρ=2*z+1:=by lia
   clear hz
   subst ρ
   have ea:a=τ-5*z-2:=by clear * - de4;lia
   subst a
   have ff:=u2z s j (by omega) mh yl yh pl
   by_cases ZU:12<=τ
   .have MO:=ff (by omega)
    have y0:=yu (by omega)
    rw[ite_eq_right (by omega),max_eq_right (by omega)]
    clear * - MO tt mh ha ZU y0 OJ az dv
    first | lia | lia
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ=8
 . rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;lia
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;lia
   rw [de5] at OJ
   clear * - ea mh yl yh OJ az ht yu tt dv ha EXG
   by_cases small:τ=4
   .subst τ
    have hz0:=yu (by decide)
    by_cases p:a=0
    .have x:H≠0:=by
      intro hh
      exact EXG rfl p hh (by omega) hz0 (by omega)
     omega
    omega
   clear EXG
   by_cases none:τ=0
   .subst τ;omega
   by_cases eight:τ=8
   .subst τ;omega
   have ZU:12<=τ:=by omega
   rw[if_neg eight,max_eq_right (by omega)]
   have hy:=yu (by omega)
   omega
 by_cases de6:8*a+20*ρ-8*τ=12
 . rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;lia
   rw [de6] at OJ
   have ff:=u2z s j (by omega) mh yl yh pl
   clear * - ea mh yl yh pl dv yu ht ha OJ az tt par ff
   by_cases nullOrder:τ=0
   .subst τ;lia
   have y0:=yu (by omega);subst y
   by_cases AYf:τ=4
   .subst τ;lia
   have ZU:8<=τ:=by lia
   have MO:=ff ZU
   by_cases eight:τ=8
   .rw[ite_eq_left eight];lia
   rw[ite_eq_right eight,max_eq_right (by omega)]
   have DKT:12<=τ:=by lia
   have support:a<=12+H:=by omega
   clear * - MO tt mh ha DKT support ea pl dv
   by_cases X4:24<=τ
   .lia
   rcases (show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl<;>
    by_cases AKg:4<=H<;>try first | lia | lia
   all_goals have zl:-2<=z:=by lia
   all_goals have zu:z<=4:=by lia
   all_goals interval_cases z<;>lia
 have Qm:16<=8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;lia
 clear * - Qm ha ht mh yl yh yu OJ pl tt dv az Apr
 by_cases e:τ=4
 . subst τ;lia
 by_cases hp:τ=0
 . subst τ;lia
 have h8:8<=τ:=by lia
 lia
theorem Rlw {h:ℤ} {l:ℕ} (level:h=4) (K2:l=2):
 CPR ⟨431503,838703,-290727,187015,-878415,1180629,0⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv AWy
 have hi:=row.nn
 have hm:=row.mn
 have Kw:=row.kind
 subst h;have dw:=dv
 have Ab1:max 0 (τ-4)<=W5 4 τ:=by unfold W5;split_ifs<;>omega
 interval_cases k
 .have c:=RkK row dw K2 AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=RkL row dw K2;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=RkM row dw K2;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=RkN row dw K2;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=RkO row dw K2 AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
theorem SYD {W A R H Ws S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Ws S U C B)
 (AcM:∀ (p:lK) (r:SK),CPR p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (K2:l=2) (infty:A+4*R<=W-4):
 SK.RA un9 4330437 W n0 n1 v den E i m:=by
 have data:=AcM _ _ (Rlw level K2)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold SK.RA;simp only[SK.total,lK.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
theorem RkP {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:4∣τ) (K2:l=2) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=416861*(8*a+20*ρ-8*τ)+942659*H-277547*a+159170*y-953857*τ+1321402*max 0 (τ-4)+8990289:=by
 have e76:τ=4→a=0->H= -1->ρ=1->y=1→t=0->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=AWy.ZI (by unfold uiu ufA;omega)
  have v:=(e.AHX (by omega)).1 (by decide)
  norm_num [AT2,ufA,zz,AIO] at v<;>lia
 have jl:1<=l/\l<=2:=by rw[K2];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,OJ⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 . rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;lia
   by_cases hτ:τ=0
   . subst τ;lia
   have yp:y=1:=hy.trans (if_pos (by omega))
   have EOT:=s.uv5 (by decide) (by omega)
   norm_num [ubQ.uhx,ubQ.ufX] at EOT
   have ap:a%2=0:=by have:=f.az j.1;lia
   by_cases z76:τ=4
   . by_contra! no
     refine e76 z76 ?_ ?_ ?_ yp ?_<;>clear e76<;>lia
   lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 . rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;lia
   subst a;lia
 have Qm:-4<=8*a+20*ρ-8*τ:=by clear * - d de0 de1;lia
 clear * - Qm ha ht mh hy OJ pl;lia
theorem RkQ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (dv:4∣τ) (K2:l=2):
 441041*(a%2)<=416861*(8*a+20*ρ-8*τ)+942659*H-277547*a+159170*y-953857*τ+1321402*(if τ=8 then τ else max 0 (τ-4))+4494195+0*i:=by
 have jl:1<=l/\l<=2:=by rw[K2];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have KX:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de1:8*a+20*ρ-8*τ= -8
 . rw[de1]
   obtain ⟨AGG,hh⟩:=pos de1
   by_cases small:τ=4
   . subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn KX de1;lia
     subst ρ;have ea:a=4-5*z-1:=by clear * - hn KX de1;lia
     subst a;clear * - hn KX ha tt AGG hh dv pl par hy;lia
   have hi:8<=τ:=by clear * - hn KX ht dv AGG small;lia
   have b:=s.AJO (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left AGG] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn KX de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - hn KX de1;lia
   subst a
   subst l
   have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
   have BZO:=b.par (by decide);have b2:=b.second rfl;unfold AIO at b2
   clear * - hn KX ha hi tt hh dv faz fsz fr BZO b2;lia
 by_cases de2:8*a+20*ρ-8*τ= -4
 . rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn KX de2;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear * - hn KX de2;lia
   subst a;have f1:=first de2
   have AP9:=s.C6l rfl
   have az:=f.az j.1
   clear * - hn KX ha ht tt mh dv pl hy OJ f1 de2 AP9 az par
   by_cases small:τ=4
   . subst τ;lia
   by_cases eight:τ=8
   . subst τ;lia
   lia
 by_cases de3:8*a+20*ρ-8*τ=0
 . rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn KX de3;lia
   subst ρ;have ea:a=τ-5*z:=by clear * - hn KX de3;lia
   subst a;lia
 have Qm:4<=8*a+20*ρ-8*τ:=by clear * - hn KX d de1 de2 de3;lia
 clear * - hn KX Qm ha ht mh hy OJ pl;lia
theorem RkR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:4∣τ) (K2:l=2):
 441041*(a%2)<=416861*(8*a+20*ρ-8*τ)+942659*H-277547*a+159170*y-953857*τ+1321402*(if τ=8 then τ else max 0 (τ-4))+0*i:=by
 have jl:1<=l/\l<=2:=by rw[K2];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,OJ,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have KX:=s.two rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ=0
 . rw[de3]
   by_cases hτ0:τ=0
   . subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;lia
   by_cases hτ4:τ=4
   . subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn KX de3;lia
     subst ρ;have ea:a=4-5*z:=by clear * - hn KX de3;lia
     subst a;have:=pos de3;have:=no4 de3 rfl;lia
   have hi:8<=τ:=by clear * - hn KX ht dv hτ0 hτ4;lia
   have b:=s.AJO (by omega) hi (Or.inr ⟨rfl,de3⟩)
   have hgt:0<τ:=by lia
   rw[ite_eq_left hgt] at hy;subst y
   have AGG:a+1<=H:=(pos de3).1 hgt
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn KX de3;lia
   subst ρ;have ea:a=τ-5*z:=by clear * - hn KX de3;lia
   subst a
   subst l
   have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
   have BZO:=b.par (by decide);have b2:=b.second rfl;unfold AIO at b2
   clear * - hn KX ha hi tt AGG dv faz fsz fr BZO b2;lia
 by_cases de4:8*a+20*ρ-8*τ=4
 . rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn KX de4;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - hn KX de4;lia
   subst a
   by_cases hτ0:τ=0
   . subst τ;simp at hy;subst y;lia
   have small:=s.umi (by omega)
   have bound:τ-5*z-2+1<=H:=by clear * - hn KX small ha ht mh dv hτ0 tt hy;lia
   have az:=f.az j.1
   have K3:=u2z s j (by omega) mh (by split_ifs at hy<;>omega) (by split_ifs at hy<;>omega) pl
   clear * - hn KX bound ht ha dv hτ0 hy pl az par tt K3
   by_cases h4:τ=4
   . subst τ;lia
   have hi:8<=τ:=by lia
   have hy1:y=1:=hy.trans (if_pos (by omega))
   by_cases h8:τ=8
   . rw[if_pos h8];lia
   have UJ:12<=τ:=by lia
   have MO:=K3 (by omega)
   clear * - hn KX bound UJ ha hy1 MO tt
   rw[ite_eq_right (by omega),max_eq_right (by omega)]
   lia
 by_cases de5:8*a+20*ρ-8*τ=8
 . rw[de5]
   by_cases zero:τ=0
   . have aa:a<=8:=(OJ.resolve_right (by omega)).2.trans de5.le
     subst τ;lia
   have node:=s.umi (by omega)
   have hy1:y=1:=hy.trans (if_pos (by omega))
   have lower:4<=τ:=by lia
   have ah:a<=H+1:=by lia
   by_cases h4:τ=4
   . have hH:1<=H:=by
       by_contra! he
       have a1:a=1:=by lia
       clear * - hn KX de5 h4 a1
       first | lia | lia
     lia
   have hi:8<=τ:=by lia
   split_ifs<;>lia
 by_cases de6:8*a+20*ρ-8*τ=12
 . rw[de6]
   have CxN:=F9f s dv de6
   clear * - hn KX mh pl CxN
   rcases CxN with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   .norm_num;lia
   rw[max_eq_right (by omega)]
   lia
 have Qm:16<=8*a+20*ρ-8*τ:=by clear * - hn KX d de3 de4 de5 de6;lia
 have WW:=s.umi
 clear * - hn KX Qm ha ht mh hy OJ pl tt dv WW
 by_cases hp:τ=0<;>lia
theorem RkS {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:4∣τ) (K2:l=2) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=416861*(8*a+20*ρ-8*τ)+942659*H-277547*a+159170*y-953857*τ+1321402*max 0 (τ-4)-4447079:=by
 have EXG:τ=4→a=1->H=2->ρ=2->y=1→t=2->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=AWy.ZI (by unfold uiu ufA;omega)
  have v:=(e.AHX (by omega)).1 (by decide)
  norm_num [zz,AIO] at v
 have jl:1<=l/\l<=2:=by rw[K2];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 subst a
 by_cases h0:τ=0
 . subst τ;lia
 have yp:y=1:=hy.trans (if_pos (by omega))
 by_cases he:τ=4
 . by_cases ed:8*1+20*ρ-8*τ=16
   . have nz:=tr he ed;lia
   lia
 by_cases he8:τ=8
 . subst τ;lia
 have UJ:12<=τ:=by lia
 by_cases Qm:24<=τ
 . have MO:=u2z s j (by omega) mh (by omega) (by omega) pl (by omega)
   rw[max_eq_right (by omega)]
   clear * - MO yp tt d Qm mh
   lia
 rcases (show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl<;>first | lia | lia
theorem RkT {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:4∣τ) (K2:l=2) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=416861*(8*a+20*ρ-8*τ)+942659*H-277547*a+159170*y-953857*τ+1321402*(if τ=8 then τ else max 0 (τ-4)):=by
 have EXG:τ=4→a=0->H=0->ρ=2->y=0→t=0->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=AWy.ZI (by unfold uiu ufA;omega)
  have v:=(e.AHX (by omega)).1 (by decide)
  norm_num [zz,AIO] at v
 have jl:1<=l/\l<=2:=by rw[K2];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 have Apr:=s.uuO
 have exclusion (hτ:τ=4) (ha:a=4) (hr:ρ=0) (hh:H=4):False:=
  (s.Ov rfl hτ ha hr hh jl).2 K2
 have APy:=s.Ov rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have AB3:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ=0
 . rw[de3]
   by_cases hi:12<=τ
   . have eq:=yu (by omega)
     have ah:=(pos (by omega) de3).1
     have ZI:=s.A9G (by omega) (by omega)
     have Qm:12<=τ:=hi
     by_cases e:8<=H
     . clear * - Qm ah e pl eq ha
       first | lia | lia
     have even:a%2=0:=by have oh:=(pos (by omega) de3).2;lia
     have hh:0<=ρ:=by lia
     have neg:a+y+ρ-2*τ<0:=by lia
     have ht0:0<=t:=by lia
     have MG:a=0->13<=τ:=by intro h0;lia
     have bp:0<=ufA a ρ τ y t:=by
       unfold ufA
       clear * - ha tt hh eq mh Qm
       first | lia | lia
     have bound:2*τ-a-ρ-t-4<=4*φ:=by
       have MO:=ZI.two K2
       unfold AT2 AIO at MO
       clear * - Qm ah e eq ha de3 tt bp MO ht0
       first | lia | lia
     rw[even]
     rw[ite_eq_right (by omega),max_eq_right (by omega)]
     clear * - Qm ah MG eq ha de3 tt bound dv ZI j bp neg even K2
     by_cases zero:a=0
     .have K4:20<=τ:=by lia
      clear * - Qm ah eq ha de3 tt bound K4 zero
      first | lia | lia
     by_cases sml:a=2/\τ=12
     .have MO:=ZI.two K2
      unfold AT2 AIO at MO
      clear * - MO bp sml de3 tt eq ah
      first | lia | lia
     have split:20<=τ\/τ=16\/τ=12:=by omega
     rcases split with hi|rfl|rfl
     .clear * - hi ah eq ha de3 tt bound;lia
     .have p:6<=a:=by lia
      clear * - p ah eq de3 tt bound;lia
     .have p:7<=a:=by lia
      clear * - p ah eq de3 tt bound;lia
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;lia
   subst ρ
   have ea:a=τ-5*z:=by clear * - de3;lia
   subst a
   grind -ring
 by_cases de4:8*a+20*ρ-8*τ=4
 . rw[de4]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;lia
   have rr:ρ=2*z+1:=by lia
   clear hz
   subst ρ
   have ea:a=τ-5*z-2:=by clear * - de4;lia
   subst a
   have ff:=u2z s j (by omega) mh yl yh pl
   by_cases ZU:12<=τ
   .have MO:=ff (by omega)
    have y0:=yu (by omega)
    rw[ite_eq_right (by omega),max_eq_right (by omega)]
    clear * - MO tt mh ha ZU y0 OJ az dv
    first | lia | lia
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ=8
 . rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;lia
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;lia
   rw [de5] at OJ
   clear * - ea mh yl yh OJ az ht yu tt dv ha EXG
   by_cases small:τ=4
   .subst τ
    have hz0:=yu (by decide)
    by_cases p:a=0
    .have x:H≠0:=by
      intro hh
      exact EXG rfl p hh (by omega) hz0 (by omega)
     omega
    omega
   clear EXG
   by_cases none:τ=0
   .subst τ;omega
   by_cases eight:τ=8
   .subst τ;omega
   have ZU:12<=τ:=by omega
   rw[if_neg eight,max_eq_right (by omega)]
   have hy:=yu (by omega)
   omega
 by_cases de6:8*a+20*ρ-8*τ=12
 . rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;lia
   rw [de6] at OJ
   have ff:=u2z s j (by omega) mh yl yh pl
   clear * - ea mh yl yh pl dv yu ht ha OJ az tt par ff
   by_cases nullOrder:τ=0
   .subst τ;lia
   have y0:=yu (by omega);subst y
   by_cases AYf:τ=4
   .subst τ;lia
   have ZU:8<=τ:=by lia
   have MO:=ff ZU
   by_cases eight:τ=8
   .rw[ite_eq_left eight];lia
   rw[ite_eq_right eight,max_eq_right (by omega)]
   have DKT:12<=τ:=by lia
   have support:a<=12+H:=by omega
   clear * - MO tt mh ha DKT support ea pl dv
   by_cases X4:24<=τ
   .lia
   rcases (show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl<;>
    by_cases AKg:4<=H<;>try first | lia | lia
   all_goals have zl:-2<=z:=by lia
   all_goals have zu:z<=4:=by lia
   all_goals interval_cases z<;>lia
 have Qm:16<=8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;lia
 clear * - Qm ha ht mh yl yh yu OJ pl tt dv az Apr
 by_cases e:τ=4
 . subst τ;lia
 by_cases hp:τ=0
 . subst τ;lia
 have h8:8<=τ:=by lia
 lia
theorem Rlx {h:ℤ} {l:ℕ} (level:h=4) (K2:l=2):
 CPR ⟨416861,942659,-277547,159170,-953857,1321402,0⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv AWy
 have hi:=row.nn
 have hm:=row.mn
 have Kw:=row.kind
 subst h;have dw:=dv
 have Ab1:max 0 (τ-4)<=W5 4 τ:=by unfold W5;split_ifs<;>omega
 interval_cases k
 .have c:=RkP row dw K2 AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=RkQ row dw K2;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=RkR row dw K2;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=RkS row dw K2 AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=RkT row dw K2 AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
theorem SYE {W A R H Ws S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Ws S U C B)
 (AcM:∀ (p:lK) (r:SK),CPR p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (K2:l=2) (infty:A+4*R<=W-4):
 SK.RA upR 4288743 W n0 n1 v den E i m:=by
 have data:=AcM _ _ (Rlx level K2)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold SK.RA;simp only[SK.total,lK.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
theorem O2s {W A R H Ws S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Ws S U C B)
 (AcM:∀ (p:lK) (r:SK),CPR p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (K2:l=2) (infty:A+4*R<=W-4):
 C6t W n0 n1 v den E i m:=by
 exact C6t.pair (SYD b AcM level K2 infty) (SYE b AcM level K2 infty)
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end ProofsBeta9bTwo69
