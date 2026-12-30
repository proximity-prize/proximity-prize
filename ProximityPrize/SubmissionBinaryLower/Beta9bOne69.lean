import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
import ProximityPrize.SubmissionBinaryLower.BetaFifteen62
set_option Elab.async false
set_option linter.all false
section ProofsBeta9bOne69
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
set_option maxHeartbeats 3000000 in
theorem c9b1_0_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)<=440297*(8*a+20*ρ-8*τ)+780093*H-302469*a+245843*y-808118*τ+749048*max 0 (τ-4)+417623*φ+8990289:=by
 have e76:τ=4→a=0->H= -1->ρ=1->y=1→t=0->5<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;omega)
  have v:=e.second lev69 (by decide)
  norm_num [fee64,ufA,zz,root1] at v <;> lia
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.low (by decide)
 have base:=s.z rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<= φ :=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear * - hy;split_ifs at hy <;> lia
 have yh:y<=1:=by clear * - hy;split_ifs at hy <;> lia
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have fee:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  uAW1 s lev69 (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 subst l
 clear floor s
 obtain ⟨dl,pol⟩:=base
 have ez:0<=max 0 (τ-4):=by clear * - ht;lia
 have eb:τ-4<=max 0 (τ-4):=by clear * - ht;lia
 generalize he:max 0 (τ-4)=ew at ez eb ⊢
 clear he
 by_cases h0:τ/4<= 0
 .clear * - ht dv mh dl pl pol yl ez h0;lia
 .by_cases h1:t/2<= -1
  .clear * - ha tt mh yl h1;lia
  .by_cases h2:ρ<= 0
   .clear * - mh dl fp hy pol eb ez h0 h2;lia
   .by_cases h3:a/2<= -1
    .clear * - ha h3;lia
    .by_cases h4:τ/4<= 1
     .clear * - e76 dv tt dl fp yh eb h1 h2 h3 h4 ha ht mh pl hy ez h0
      by_contra! bad76
      have eu:=e76 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      lia
     .clear * - tt mh dl pol fee yh eb h2 h4;lia
set_option maxHeartbeats 3000000 in
theorem c9b1_1_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1):
 441041*(a%2)<=440297*(8*a+20*ρ-8*τ)+780093*H-302469*a+245843*y-808118*τ+749048*(if τ=8 then τ else max 0 (τ-4))+417623*φ+4494195+242886*i:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.low (by decide)
 have base:=s.o rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<= φ :=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear * - hy;split_ifs at hy <;> omega
 have yh:y<=1:=by clear * - hy;split_ifs at hy <;> omega
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have fee:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  uAW1 s lev69 (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 have pay:=s.one rfl
 have fresh:=s.fresh1 rfl
 subst l
 clear floor s
 obtain ⟨dl,pol,po,mi,_⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have e8:τ=8->τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:t/2<= -1
 .clear * - ha tt mh yl h0;omega
 .by_cases h1:a/2<= 0
  .by_cases h2:τ/4<= 0
   .by_cases h3:H<= -1
    .by_cases h4:ρ<= -1
     .clear * - ht dl h1 h4;omega
     .clear * - ha dv hn mh fp yl ez h0 h2 h4;omega
    .clear * - dv hn tt dl fp yl ez h0 h1 h2 h3;omega
   .by_cases h3:t/2<= 0
    .by_cases h4:ρ<= 0
     .clear * - dl h1 h2 h4;omega
     .by_cases h5:a<= 0
      .by_cases h6:ρ<= 1
       .clear * - dl h2 h5 h6;omega
       .by_cases h7:τ/4<= 1
        .clear * - ha dv hn tt fp yh eb h0 h6 h7;omega
        .clear * - hn tt dl fee yh eb h0 h5 h7;omega
      .by_cases h6:τ/4<= 1
       .by_cases h7:ρ<= 1
        .clear * - dv tt hy mi h1 h2 h3 h4 h5 h6 h7;omega
        .clear * - dv hn mh pl yl ez h5 h6 h7;omega
       .clear * - hn mh dl fee yh eb h1 h3 h5 h6;omega
    .by_cases h4:τ/4<= 1
     .by_cases h5:ρ<= 0
      .clear * - dl h1 h2 h5;omega
      .by_cases h6:a/2<= -1
       .clear * - ha h6;omega
       .by_cases h7:a<= 0
        .clear * - hn tt dl fp yh eb h3 h4 h6 h7;omega
        .clear * - dv hn tt fp yh eb h3 h4 h5 h6 h7;omega
     .clear * - hn tt dl fee yh eb h1 h3 h4;omega
  .by_cases h2:τ/4<= 1
   .by_cases h3:t/2<= 1
    .by_cases h4:ρ<= 0
     .by_cases h5:τ/4<= 0
      .by_cases h6:a/2<= 2
       .by_cases h7:t/2<= 0
        .by_cases h8:ρ<= -2
         .clear * - ht hn tt mh dl pl yl ez h1 h3 h4 h7 h8;omega
         .clear * - dv hn mh pl yl ez h1 h5 h8;omega
        .by_cases h8:a/2<= 1
         .clear * - ht ha dv hn tt dl fp az pol hy ez h1 h3 h4 h5 h7 h8;omega
         .by_cases h9:ρ<= -3
          .clear * - ht hn dl pl ez h1 h3 h4 h6 h9;omega
          .clear * - ht dv hn tt fp hy pol ez h5 h7 h8 h9;omega
       .by_cases h7:t/2<= 0
        .clear * - tt mh yl h6 h7;omega
        .by_cases h8:a<= 6
         .by_cases h9:H<= -1
          .by_cases h10:ρ<= -3
           .clear * - ht hn dl pl ez h1 h3 h4 h8 h10;omega
           .clear * - dv hn mh fp yl ez h5 h6 h7 h10;omega
          .clear * - ht dv hn pl pol yl ez h5 h6 h8 h9;omega
         .by_cases h9:ρ<= -3
          .clear * - ht dv tt mh pol mi yl h3 h5 h8 h9;omega
          .clear * - dv hn mh pl yl ez h5 h8 h9;omega
      .by_cases h6:a/2<= 1
       .clear * - hn tt dl pl hy po ez h1 h3 h4 h5 h6;omega
       .clear * - dv hn tt mh pl hy pol ez h2 h3 h5 h6;omega
     .clear * - dv hn mh pl yl ez h1 h2 h4;omega
    .by_cases h4:τ/4<= 0
     .by_cases h5:a/2<= 3
      .clear * - ht dv hn tt fp pol yh ez h3 h4 h5;omega
      .by_cases h6:t/2<= 2
       .by_cases h7:ρ<= -4
        .by_cases h8:a/2<= 4
         .clear * - ht dl pol h7 h8;omega
         .by_cases h9:ρ<= -5
          .clear * - ht tt mh dl yl h6 h9;omega
          .clear * - dv hn mh fp yl ez h4 h8 h9;omega
        .clear * - dv hn mh fp yl ez h4 h5 h7;omega
       .clear * - ht dv hn tt mh fp pol yl ez h4 h6;omega
     .by_cases h5:a/2<= 1
      .clear * - dv tt ht mh hn hy az eb pl dl fp pay yh ez h1 h2 h3 h4 h5;omega
      .by_cases h6:t/2<= 2
       .by_cases h7:ρ<= -1
        .clear * - dv hn tt mh fp hy pol ez h2 h3 h4 h6 h7;omega
        .clear * - dv hn tt fp yh ez h2 h3 h5 h7;omega
       .by_cases h7:a/2<= 2
        .clear * - dv hn tt dl fp yh ez h2 h6 h7;omega
        .by_cases h8:a<= 6
         .clear * - dv hn tt dl fp yh ez h2 h6 h7 h8;omega
         .by_cases h9:t/2<= 3
          .by_cases h10:H<= 5
           .clear * - dv hn mh pl pol yl ez h2 h4 h6 h7 h8 h10;omega
           .by_cases h11:ρ<= -2
            .clear * - tt dl hy h4 h9 h10 h11;omega
            .clear * - dv hn fp yl ez h2 h8 h10 h11;omega
          .clear * - dv hn tt mh dl fp hy pol yh ez h2 h4 h9;omega
   .clear * - ha ht dv hn tt mh dl fp hy pol fee yh eb e8 po az h2 h1
    by_cases low:8*a+20*ρ-8*τ= -8
    .have up:=(po low).2
     omega
    omega
set_option maxHeartbeats 3000000 in
theorem c9b1_2_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1):
 441041*(a%2)<=440297*(8*a+20*ρ-8*τ)+780093*H-302469*a+245843*y-808118*τ+749048*(if τ=8 then τ else max 0 (τ-4))+417623*φ+242886*i:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.d rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<= φ :=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear * - hy;split_ifs at hy <;> lia
 have yh:y<=1:=by clear * - hy;split_ifs at hy <;> lia
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have fee:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  uAW1 s lev69 (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 have pay:=s.two rfl
 have sharp:=s.umi
 have fresh:=s.fresh rfl
 subst l
 clear floor s
 obtain ⟨dl,pol,po,mi,_,no4⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have e8:τ=8->τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2<= -1
 .clear * - ha h0;lia
 .by_cases h1:t/2<= -1
  .clear * - ha tt mh yl h1;lia
  .by_cases h2:τ/4<= 0
   .by_cases h3:a<= 0
    .clear * - dv hn tt mh dl fp yl ez h0 h1 h2 h3;lia
    .by_cases h4:t/2<= 0
     .by_cases h5:ρ<= -1
      .clear * - ht tt mh dl yl h4 h5;lia
      .clear * - dv hn mh pl yl ez h2 h3 h5;lia
     .by_cases h5:a/2<= 2
      .clear * - ht dv hn tt mh fp pol yl ez h2 h4 h5;lia
      .clear * - ht dv hn mh fp pol yl ez h2 h5;lia
   .by_cases h3:t/2<= 1
    .by_cases h4:t/2<= 0
     .by_cases h5:ρ<= 1
      .clear * - tt mh dl hy h2 h4 h5;lia
      .by_cases h6:τ/4<= 1
       .clear * - ha dv hn tt mh fp yl eb h0 h1 h5 h6;lia
       .clear * - hn tt mh dl sharp fee yh eb h0 h4 h6;lia
     .by_cases h5:τ/4<= 1
      .by_cases h6:ρ<= 1
       .by_cases h7:a/2<= 0
        .clear * - dl h2 h6 h7;lia
        .by_cases h8:t<= 2
         .clear * - tt mh hy sharp h2 h6 h8;lia
         .by_cases h9:a<= 2
          .by_cases h10:ρ<= 0
           .clear * - dl h2 h9 h10;lia
           .clear * - dv hn tt fp yh eb h4 h5 h7 h8 h10;lia
          .clear * - hn tt mh fp hy sharp yh eb ez h2 h3 h4 h5 h7 h8 h9;lia
       .clear * - ha dv hn tt fp yh eb h0 h4 h5 h6;lia
      .clear * - hn tt mh dl sharp fee yh eb ez h2 h3 h4 h5;lia
    .by_cases h4:τ/4<= 1
     .by_cases h5:t/2<= 3
      .by_cases h6:a/2<= 2
       .by_cases h7:t/2<= 2
        .by_cases h8:a/2<= 0
         .clear * - hn tt dl fp yh eb h3 h4 h8;lia
         .by_cases h9:ρ<= 0
          .by_cases h10:a/2<= 1
           .clear * - dl h2 h9 h10;lia
           .by_cases h11:a<= 4
            .clear * - dl no4 h2 h4 h9 h10 h11;lia
            .clear * - ha hn tt mh fp sharp yl yh eb ez h2 h3 h4 h7 h9 h10 h11;lia
          .clear * - dv hn tt fp yh eb h3 h4 h8 h9;lia
        .by_cases h8:a<= 4
         .clear * - hn tt dl fp yh eb h4 h7 h8;lia
         .by_cases h9:ρ<= -1
          .clear * - dl h2 h6 h9;lia
          .clear * - dv hn tt fp yh eb h4 h7 h8 h9;lia
       .clear * - hn tt mh fp hy sharp yh eb ez h2 h3 h4 h5 h6;lia
      .clear * - hn tt mh dl fp hy sharp yh eb ez h2 h4 h5;lia
     .clear * - hn tt mh dl pl hy sharp fee yh eb ez h2 h3 h4;lia
theorem c9b1_3_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1):
 441041*(a%2)<=440297*(8*a+20*ρ-8*τ)+780093*H-302469*a+245843*y-808118*τ+749048*max 0 (τ-4)+417623*φ-4447079:=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have even70:=f.az j.1
 have fs70:=f.s lev69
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
 have h12:12<=τ:=by lia
 by_cases big:24<=τ
 . have fee:=u2z s j (by omega) mh (by omega) (by omega) pl (by omega)
   rw[max_eq_right (by omega)]
   clear * - fee yp tt d big mh
   lia
 rcases (show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl <;> first | lia | lia
set_option maxHeartbeats 3000000 in
theorem c9b1_4_u9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)<=440297*(8*a+20*ρ-8*τ)+780093*H-302469*a+245843*y-808118*τ+749048*(if τ=8 then τ else max 0 (τ-4))+417623*φ:=by
 have e76:τ=4→a=4->H= 4->ρ=0->y=0→t=4->4<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;omega)
  have v:=e.second lev69 (by decide)
  norm_num [fee64,ufA,zz,root1] at v <;> lia
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.out rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<= φ :=(floor.pair68 (by subst l;decide)).1
 have yl:=base.1.1
 have yh:=base.1.2
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have fee:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  uAW1 s lev69 (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 have ex0:= (s.extra rfl).2.2.1
 have gain:=s.boost rfl
 have noFour:=s.uAeF
 have exterior:=s.uuO
 have gain8:=s.boost63 rfl lev69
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
  .by_cases h2:τ/4<= 0
   .by_cases h3:a<= 0
    .clear * - dv tt mh dl fp yl ez h0 h1 h2 h3;lia
    .by_cases h4:t/2<= 0
     .by_cases h5:a/2<= 0
      .by_cases h6:H<= 0
       .by_cases h7:ρ<= -1
        .clear * - ht dl h5 h7;lia
        .clear * - dv mh fp yl ez h0 h1 h2 h3 h7;lia
       .clear * - ht dv pl yl p2 ez h2 h3 h5 h6;lia
      .by_cases h6:ρ<= -1
       .clear * - ht tt mh dl yl h4 h6;lia
       .clear * - dv mh pl yl ez h2 h5 h6;lia
     .by_cases h5:a/2<= 0
      .clear * - dv tt dl fp yh ez h2 h4 h5;lia
      .by_cases h6:t/2<= 1
       .by_cases h7:H<= 0
        .by_cases h8:ρ<= -2
         .by_cases h9:a/2<= 2
          .clear * - ht tt mh p3 h6 h7 h8 h9;lia
          .clear * - dv tt mh fp p3 ez h2 h4 h6 h7 h9;lia
         .clear * - dv tt fp yh ez h2 h4 h5 h7 h8;lia
        .clear * - ht dv dl fp yl yh exterior ez h2 h3 h4 h5 h6 h7;lia
       .by_cases h7:a/2<= 3
        .by_cases h8:ρ<= -3
         .clear * - ht dl h7 h8;lia
         .clear * - ht dv tt dl fp yh p3 ez h2 h3 h5 h6 h8;lia
        .by_cases h8:t/2<= 2
         .by_cases h9:ρ<= -4
          .clear * - ht tt mh dl yl ex0 h3 h8 h9;lia
          .by_cases h10:ρ<= -3
           .by_cases h11:a<= 8
            .clear * - ht tt mh yl yh exterior ez h6 h7 h8 h10 h11;lia
            .clear * - dv mh pl yl ez h2 h7 h9 h11;lia
           .clear * - dv mh pl yl ez h2 h7 h10;lia
         .by_cases h9:a/2<= 5
          .clear * - dv tt mh dl fp yl yh p3 ez h2 h7 h8 h9;lia
          .by_cases h10:t/2<= 3
           .by_cases h11:ρ<= -5
            .clear * - ht tt mh pl yl yh exterior ez h2 h6 h7 h9 h10 h11;lia
            .clear * - dv mh pl yl ez h2 h9 h11;lia
           .clear * - ht tt mh dl fp yl yh exterior ez h2 h3 h6 h7 h9 h10;lia
   .by_cases h3:ρ<= 1
    .by_cases h4:t/2<= 0
     .clear * - tt mh yl exterior h2 h3 h4;lia
     .by_cases h5:a/2<= 1
      .by_cases h6:ρ<= 0
       .clear * - dl h2 h5 h6;lia
       .by_cases h7:a/2<= 0
        .clear * - dl h2 h3 h7;lia
        .by_cases h8:a<= 2
         .by_cases h9:t/2<= 1
          .by_cases h10:H<= 2
           .by_cases h11:τ/4<= 1
            .clear * - dv tt p1 noFour h2 h3 h4 h6 h7 h8 h10 h11;exfalso;apply noFour <;> lia
            .clear * - dl h3 h8 h11;lia
           .by_cases h11:τ/4<= 1
            .clear * - dv tt fp yl eb h4 h6 h7 h10 h11;lia
            .clear * - dl h3 h8 h11;lia
          .clear * - ha ht dv hn tt mh pl yl yh az fp fee ex0 gain p1 dl p2 p3 p4 p6 p7 ez eb e8 h3 h7 h8 h9;lia
         .by_cases h9:τ/4<= 1
          .clear * - dv tt fp yh eb h4 h6 h7 h8 h9;lia
          .clear * - dl h3 h5 h9;lia
      .by_cases h6:τ/4<= 1
       .by_cases h7:t/2<= 2
        .by_cases h8:ρ<= 0
         .by_cases h9:H<= 4
          .by_cases h10:a<= 4
           .clear * - e76 dl yl p4 gain eb h2 h5 h6 h8 h9 h10 ha dv tt mh yh p1 ez fp
            by_contra! bad76
            have eu:=e76 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            lia
           .by_cases h11:t/2<= 1
            .clear * - tt mh yl exterior ez h2 h3 h4 h8 h11;lia
            .by_cases h12:ρ<= -1
             .clear * - tt mh yl exterior ez h2 h3 h7 h12;lia
             .clear * - dv tt fp yh ez h6 h10 h11 h12;lia
          .by_cases h10:ρ<= -1
           .clear * - tt dl yl h2 h7 h9 h10;lia
           .by_cases h11:t/2<= 1
            .clear * - tt dl yl h2 h8 h9 h11;lia
            .by_cases h12:H<= 5
             .by_cases h13:t<= 4
              .clear * - tt dl yl h2 h8 h9 h13;lia
              .clear * - dv tt fp p1 ez h2 h5 h6 h10 h11 h12 h13;lia
             .clear * - dv tt yl p7 h2 h5 h6 h7 h8 h10 h12;lia
         .clear * - dv tt fp yh ez h4 h5 h6 h8;lia
        .by_cases h8:a/2<= 2
         .clear * - dv tt dl fp p1 ez h2 h6 h7 h8;lia
         .by_cases h9:t/2<= 3
          .by_cases h10:a/2<= 3
           .by_cases h11:a<= 6
            .by_cases h12:ρ<= -1
             .clear * - dl h2 h11 h12;lia
             .clear * - dv tt fp yh ez h6 h7 h8 h12;lia
            .by_cases h12:ρ<= -2
             .clear * - dl h2 h10 h12;lia
             .clear * - dv tt fp yl p1 p3 ez h2 h6 h7 h10 h11 h12;lia
           .clear * - dv tt mh fp yl exterior ez h2 h3 h6 h7 h9 h10;lia
          .clear * - dv tt mh dl fp yl yh exterior ez h2 h6 h9;lia
       .by_cases h7:τ/4<= 2
        .clear * - dv mh dl pl yl p1 exterior ez e8 h2 h3 h6 h7;lia
        .clear * - mh dl pl yl p1 exterior eb ez h2 h3 h7;lia
    .by_cases h4:τ/4<= 1
     .clear * - ha dv tt mh fp eb h0 h1 h3 h4;lia
     .clear * - ha tt mh dl pl yl exterior fee eb h0 h3 h4;lia
theorem uBYT_u9 {h:ℤ} {l:ℕ} (level:h=4) (lev69:l=1):
 uik9 ⟨440297,780093,-302469,245843,-808118,749048,417623⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=ucQ 4 τ:=by unfold ucQ;split_ifs <;> omega
 interval_cases k
 .have c:=c9b1_0_u9 row dw lev69 early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 .have c:=c9b1_1_u9 row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 .have c:=c9b1_2_u9 row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 .have c:=c9b1_3_u9 row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 .have c:=c9b1_4_u9 row dw lev69 early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
theorem c9b1_0_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1):
 441041*(a%2)<=439876*(8*a+20*ρ-8*τ)+783038*H-302046*a+244539*y-769792*τ+757240*max 0 (τ-4)+393464*φ+8990289:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.low (by decide)
 have base:=s.z rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<= φ :=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear * - hy;split_ifs at hy <;> lia
 have yh:y<=1:=by clear * - hy;split_ifs at hy <;> lia
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have fee:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  uAW1 s lev69 (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 subst l
 clear floor s
 obtain ⟨dl,pol⟩:=base
 have ez:0<=max 0 (τ-4):=by clear * - ht;lia
 have eb:τ-4<=max 0 (τ-4):=by clear * - ht;lia
 generalize he:max 0 (τ-4)=ew at ez eb ⊢
 clear he
 by_cases h0:τ/4<= 0
 .clear * - ht dv mh dl pl pol yl ez h0;lia
 .by_cases h1:t/2<= -1
  .clear * - ha tt mh yl h1;lia
  .by_cases h2:ρ<= 0
   .clear * - mh dl fp hy pol eb ez h0 h2;lia
   .by_cases h3:a/2<= -1
    .clear * - ha h3;lia
    .by_cases h4:τ/4<= 1
     .clear * - dv tt dl fp yh eb h1 h2 h3 h4;lia
     .clear * - tt mh dl pol fee yh eb h2 h4;lia
set_option maxHeartbeats 3000000 in
theorem c9b1_1_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)<=439876*(8*a+20*ρ-8*τ)+783038*H-302046*a+244539*y-769792*τ+757240*(if τ=8 then τ else max 0 (τ-4))+393464*φ+4494195:=by
 have e76:τ=4→a=3->H= 4->ρ=0->y=1→t=4->4<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;omega)
  have v:=e.second lev69 (by decide)
  norm_num [fee64,ufA,zz,root1] at v <;> omega
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.low (by decide)
 have base:=s.o rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<= φ :=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear * - hy;split_ifs at hy <;> omega
 have yh:y<=1:=by clear * - hy;split_ifs at hy <;> omega
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have fee:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  uAW1 s lev69 (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 have pay:=s.one rfl
 have fresh:=s.fresh1 rfl
 subst l
 clear floor s
 obtain ⟨dl,pol,po,mi,_⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> omega
 have e8:τ=8->τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:t/2<= -1
 .clear * - ha tt mh yl h0;omega
 .by_cases h1:a/2<= 0
  .by_cases h2:τ/4<= 0
   .by_cases h3:H<= -1
    .by_cases h4:ρ<= -1
     .clear * - ht dl h1 h4;omega
     .clear * - ha dv hn mh fp yl ez h0 h2 h4;omega
    .clear * - dv hn tt dl fp yl ez h0 h1 h2 h3;omega
   .by_cases h3:t/2<= 0
    .by_cases h4:ρ<= 0
     .clear * - dl h1 h2 h4;omega
     .by_cases h5:a<= 0
      .by_cases h6:ρ<= 1
       .clear * - dl h2 h5 h6;omega
       .by_cases h7:τ/4<= 1
        .clear * - ha dv hn tt fp yh eb h0 h6 h7;omega
        .clear * - hn tt dl fee yh eb h0 h5 h7;omega
      .by_cases h6:τ/4<= 1
       .by_cases h7:ρ<= 1
        .clear * - dv tt hy mi h1 h2 h3 h4 h5 h6 h7;omega
        .clear * - dv hn mh pl yl ez h5 h6 h7;omega
       .clear * - hn mh dl fee yh eb h1 h3 h5 h6;omega
    .by_cases h4:τ/4<= 1
     .by_cases h5:ρ<= 0
      .clear * - dl h1 h2 h5;omega
      .by_cases h6:a/2<= -1
       .clear * - ha h6;omega
       .by_cases h7:a<= 0
        .clear * - fee pl pol hy mh dv ht ha hn tt dl fp yh eb h3 h4 h6 h7;omega
        .clear * - dv hn tt fp yh eb h3 h4 h5 h6 h7;omega
     .clear * - hn tt dl fee yh eb h1 h3 h4;omega
  .by_cases h2:τ/4<= 1
   .by_cases h3:t/2<= 1
    .by_cases h4:ρ<= 0
     .by_cases h5:τ/4<= 0
      .by_cases h6:a/2<= 2
       .by_cases h7:t/2<= 0
        .by_cases h8:ρ<= -2
         .clear * - ht hn tt mh dl pl yl ez h1 h3 h4 h7 h8;omega
         .clear * - dv hn mh pl yl ez h1 h5 h8;omega
        .by_cases h8:a/2<= 1
         .clear * - dv hn tt dl pl hy ez h1 h3 h4 h5 h7 h8;omega
         .by_cases h9:ρ<= -3
          .clear * - ht hn dl pl ez h1 h3 h4 h6 h9;omega
          .clear * - ht dv hn tt fp hy pol ez h5 h7 h8 h9;omega
       .by_cases h7:t/2<= 0
        .clear * - tt mh yl h6 h7;omega
        .by_cases h8:a<= 6
         .by_cases h9:H<= -1
          .by_cases h10:ρ<= -3
           .clear * - ht hn dl pl ez h1 h3 h4 h8 h10;omega
           .clear * - dv hn mh fp yl ez h5 h6 h7 h10;omega
          .clear * - ht dv hn pl pol yl ez h5 h6 h8 h9;omega
         .by_cases h9:ρ<= -3
          .clear * - ht dv tt mh pol mi yl h3 h5 h8 h9;omega
          .clear * - dv hn mh pl yl ez h5 h8 h9;omega
      .by_cases h6:a/2<= 1
       .clear * - hn tt dl pl hy po ez h1 h3 h4 h5 h6;omega
       .clear * - dv hn tt mh pl hy pol ez h2 h3 h5 h6;omega
     .clear * - dv hn mh pl yl ez h1 h2 h4;omega
    .by_cases h4:τ/4<= 0
     .by_cases h5:a/2<= 3
      .clear * - ht dv hn tt fp pol yh ez h3 h4 h5;omega
      .by_cases h6:t/2<= 2
       .by_cases h7:ρ<= -4
        .by_cases h8:a/2<= 4
         .clear * - ht dl pol h7 h8;omega
         .by_cases h9:ρ<= -5
          .clear * - ht tt mh dl yl h6 h9;omega
          .clear * - dv hn mh fp yl ez h4 h8 h9;omega
        .clear * - dv hn mh fp yl ez h4 h5 h7;omega
       .clear * - ht dv hn tt mh fp pol yl ez h4 h6;omega
     .by_cases h5:a/2<= 1
      .clear * - e76 dv tt dl fp pay yh ez h1 h2 h3 h4 h5 ha ht mh pl hy eb
       by_contra! bad76
       have eu:=e76 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
       omega
      .by_cases h6:t/2<= 2
       .by_cases h7:ρ<= -1
        .clear * - dv hn tt mh fp hy pol ez h2 h3 h4 h6 h7;omega
        .clear * - dv hn tt fp yh ez h2 h3 h5 h7;omega
       .by_cases h7:a/2<= 2
        .clear * - dv hn tt dl fp yh ez h2 h6 h7;omega
        .by_cases h8:a<= 6
         .clear * - dv hn tt dl fp yh ez h2 h6 h7 h8;omega
         .by_cases h9:t/2<= 3
          .by_cases h10:H<= 5
           .clear * - dv hn mh pl pol yl ez h2 h4 h6 h7 h8 h10;omega
           .by_cases h11:ρ<= -2
            .clear * - tt dl hy h4 h9 h10 h11;omega
            .clear * - dv hn fp yl ez h2 h8 h10 h11;omega
          .clear * - dv hn tt mh dl fp hy pol yh ez h2 h4 h9;omega
   .clear * - hn tt mh dl fp hy pol fee yh eb h2;omega
set_option maxHeartbeats 3000000 in
theorem c9b1_2_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1):
 441041*(a%2)<=439876*(8*a+20*ρ-8*τ)+783038*H-302046*a+244539*y-769792*τ+757240*(if τ=8 then τ else max 0 (τ-4))+393464*φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.d rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<= φ :=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear * - hy;split_ifs at hy <;> lia
 have yh:y<=1:=by clear * - hy;split_ifs at hy <;> lia
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have fee:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  uAW1 s lev69 (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 have pay:=s.two rfl
 have sharp:=s.umi
 have fresh:=s.fresh rfl
 subst l
 clear floor s
 obtain ⟨dl,pol,po,mi,_,no4⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have e8:τ=8->τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2<= -1
 .clear * - ha h0;lia
 .by_cases h1:t/2<= -1
  .clear * - ha tt mh yl h1;lia
  .by_cases h2:τ/4<= 0
   .by_cases h3:a<= 0
    .clear * - dv hn tt mh dl fp yl ez h0 h1 h2 h3;lia
    .by_cases h4:t/2<= 0
     .by_cases h5:ρ<= -1
      .clear * - ht tt mh dl yl h4 h5;lia
      .clear * - dv hn mh pl yl ez h2 h3 h5;lia
     .by_cases h5:a/2<= 2
      .clear * - ht dv hn tt mh fp pol yl ez h2 h4 h5;lia
      .clear * - ht dv hn mh fp pol yl ez h2 h5;lia
   .by_cases h3:t/2<= 1
    .by_cases h4:t/2<= 0
     .by_cases h5:ρ<= 1
      .clear * - tt mh dl hy h2 h4 h5;lia
      .by_cases h6:τ/4<= 1
       .clear * - ha dv hn tt mh fp yl eb h0 h1 h5 h6;lia
       .clear * - hn tt mh dl sharp fee yh eb h0 h4 h6;lia
     .by_cases h5:τ/4<= 1
      .by_cases h6:ρ<= 1
       .by_cases h7:a/2<= 0
        .clear * - dl h2 h6 h7;lia
        .by_cases h8:t<= 2
         .clear * - tt mh hy sharp h2 h6 h8;lia
         .by_cases h9:a<= 2
          .by_cases h10:ρ<= 0
           .clear * - dl h2 h9 h10;lia
           .clear * - dv hn tt fp yh eb h4 h5 h7 h8 h10;lia
          .clear * - hn tt mh fp hy sharp yh eb ez h2 h3 h4 h5 h7 h8 h9;lia
       .clear * - ha dv hn tt fp yh eb h0 h4 h5 h6;lia
      .clear * - hn tt mh dl sharp fee yh eb ez h2 h3 h4 h5;lia
    .by_cases h4:τ/4<= 1
     .by_cases h5:t/2<= 3
      .by_cases h6:a/2<= 2
       .by_cases h7:t/2<= 2
        .by_cases h8:a/2<= 0
         .clear * - fee pl pol hy mh dv ht ha hn tt dl fp yh eb h3 h4 h8;lia
         .by_cases h9:ρ<= 0
          .by_cases h10:a/2<= 1
           .clear * - dl h2 h9 h10;lia
           .by_cases h11:a<= 4
            .clear * - dl no4 h2 h4 h9 h10 h11;lia
            .clear * - ha hn tt mh fp sharp yl yh eb ez h2 h3 h4 h7 h9 h10 h11;lia
          .clear * - dv hn tt fp yh eb h3 h4 h8 h9;lia
        .by_cases h8:a<= 4
         .clear * - fee pl pol hy mh dv ht ha hn tt dl fp yh eb h4 h7 h8;lia
         .by_cases h9:ρ<= -1
          .clear * - dl h2 h6 h9;lia
          .clear * - dv hn tt fp yh eb h4 h7 h8 h9;lia
       .clear * - hn tt mh fp hy sharp yh eb ez h2 h3 h4 h5 h6;lia
      .clear * - hn tt mh dl fp hy sharp yh eb ez h2 h4 h5;lia
     .clear * - hn tt mh dl pl hy sharp fee yh eb ez h2 h3 h4;lia
theorem c9b1_3_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1):
 441041*(a%2)<=439876*(8*a+20*ρ-8*τ)+783038*H-302046*a+244539*y-769792*τ+757240*max 0 (τ-4)+393464*φ-4447079:=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have even70:=f.az j.1
 have fs70:=f.s lev69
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
 have h12:12<=τ:=by lia
 by_cases big:24<=τ
 . have fee:=u2z s j (by omega) mh (by omega) (by omega) pl (by omega)
   rw[max_eq_right (by omega)]
   clear * - fee yp tt d big mh
   lia
 rcases (show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl <;> first | lia | lia
set_option maxHeartbeats 3000000 in
theorem c9b1_4_uR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1):
 441041*(a%2)<=439876*(8*a+20*ρ-8*τ)+783038*H-302046*a+244539*y-769792*τ+757240*(if τ=8 then τ else max 0 (τ-4))+393464*φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.out rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<= φ :=(floor.pair68 (by subst l;decide)).1
 have yl:=base.1.1
 have yh:=base.1.2
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have fee:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  uAW1 s lev69 (by clear * - base;omega) (by clear * - mh;omega) yl yh pl
 have ex0:= (s.extra rfl).2.2.1
 have gain:=s.boost rfl
 have noFour:=s.uAeF
 have exterior:=s.uuO
 have gain8:=s.boost63 rfl lev69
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
  .by_cases h2:τ/4<= 0
   .by_cases h3:a<= 0
    .clear * - dv tt mh dl fp yl ez h0 h1 h2 h3;lia
    .by_cases h4:t/2<= 0
     .by_cases h5:a/2<= 0
      .by_cases h6:H<= 0
       .by_cases h7:ρ<= -1
        .clear * - ht dl h5 h7;lia
        .clear * - dv mh fp yl ez h0 h1 h2 h3 h7;lia
       .clear * - ht dv pl yl p2 ez h2 h3 h5 h6;lia
      .by_cases h6:ρ<= -1
       .clear * - ht tt mh dl yl h4 h6;lia
       .clear * - dv mh pl yl ez h2 h5 h6;lia
     .by_cases h5:a/2<= 0
      .clear * - dv tt dl fp yh ez h2 h4 h5;lia
      .by_cases h6:t/2<= 1
       .by_cases h7:H<= 0
        .by_cases h8:ρ<= -2
         .by_cases h9:a/2<= 2
          .clear * - ht tt mh p3 h6 h7 h8 h9;lia
          .clear * - dv tt mh fp p3 ez h2 h4 h6 h7 h9;lia
         .clear * - dv tt fp yh ez h2 h4 h5 h7 h8;lia
        .clear * - ht dv dl fp yl yh exterior ez h2 h3 h4 h5 h6 h7;lia
       .by_cases h7:a/2<= 3
        .by_cases h8:ρ<= -3
         .clear * - ht dl h7 h8;lia
         .clear * - ht dv tt dl fp yh p3 ez h2 h3 h5 h6 h8;lia
        .by_cases h8:t/2<= 2
         .by_cases h9:ρ<= -4
          .clear * - ht tt mh dl yl ex0 h3 h8 h9;lia
          .by_cases h10:ρ<= -3
           .by_cases h11:a<= 8
            .clear * - ht tt mh yl yh exterior ez h6 h7 h8 h10 h11;lia
            .clear * - dv mh pl yl ez h2 h7 h9 h11;lia
           .clear * - dv mh pl yl ez h2 h7 h10;lia
         .by_cases h9:a/2<= 5
          .clear * - dv tt mh dl fp yl yh p3 ez h2 h7 h8 h9;lia
          .by_cases h10:t/2<= 3
           .by_cases h11:ρ<= -5
            .clear * - ht tt mh pl yl yh exterior ez h2 h6 h7 h9 h10 h11;lia
            .clear * - dv mh pl yl ez h2 h9 h11;lia
           .clear * - ht tt mh dl fp yl yh exterior ez h2 h3 h6 h7 h9 h10;lia
   .by_cases h3:ρ<= 1
    .by_cases h4:t/2<= 0
     .clear * - tt mh yl exterior h2 h3 h4;lia
     .by_cases h5:a/2<= 1
      .by_cases h6:ρ<= 0
       .clear * - dl h2 h5 h6;lia
       .by_cases h7:a/2<= 0
        .clear * - dl h2 h3 h7;lia
        .by_cases h8:a<= 2
         .by_cases h9:t/2<= 1
          .by_cases h10:H<= 2
           .by_cases h11:τ/4<= 1
            .clear * - dv tt p1 noFour h2 h3 h4 h6 h7 h8 h10 h11;exfalso;apply noFour <;> lia
            .clear * - dl h3 h8 h11;lia
           .by_cases h11:τ/4<= 1
            .clear * - dv tt fp yl eb h4 h6 h7 h10 h11;lia
            .clear * - dl h3 h8 h11;lia
          .clear * - ha ht dv hn tt mh pl yl yh az fp fee ex0 gain p1 dl p2 p3 p4 p6 p7 ez eb e8 h3 h7 h8 h9;lia
         .by_cases h9:τ/4<= 1
          .clear * - dv tt fp yh eb h4 h6 h7 h8 h9;lia
          .clear * - dl h3 h5 h9;lia
      .by_cases h6:τ/4<= 1
       .by_cases h7:t/2<= 2
        .by_cases h8:ρ<= 0
         .by_cases h9:H<= 4
          .by_cases h10:a<= 4
           .clear * - dl yl p4 gain eb h2 h5 h6 h8 h9 h10;lia
           .by_cases h11:t/2<= 1
            .clear * - tt mh yl exterior ez h2 h3 h4 h8 h11;lia
            .by_cases h12:ρ<= -1
             .clear * - tt mh yl exterior ez h2 h3 h7 h12;lia
             .clear * - dv tt fp yh ez h6 h10 h11 h12;lia
          .by_cases h10:ρ<= -1
           .clear * - tt dl yl h2 h7 h9 h10;lia
           .by_cases h11:t/2<= 1
            .clear * - tt dl yl h2 h8 h9 h11;lia
            .by_cases h12:H<= 5
             .by_cases h13:t<= 4
              .clear * - tt dl yl h2 h8 h9 h13;lia
              .clear * - dv tt fp p1 ez h2 h5 h6 h10 h11 h12 h13;lia
             .clear * - dv tt yl p7 h2 h5 h6 h7 h8 h10 h12;lia
         .clear * - dv tt fp yh ez h4 h5 h6 h8;lia
        .by_cases h8:a/2<= 2
         .clear * - dv tt dl fp p1 ez h2 h6 h7 h8;lia
         .by_cases h9:t/2<= 3
          .by_cases h10:a/2<= 3
           .by_cases h11:a<= 6
            .by_cases h12:ρ<= -1
             .clear * - dl h2 h11 h12;lia
             .clear * - dv tt fp yh ez h6 h7 h8 h12;lia
            .by_cases h12:ρ<= -2
             .clear * - dl h2 h10 h12;lia
             .clear * - dv tt fp yl p1 p3 ez h2 h6 h7 h10 h11 h12;lia
           .clear * - dv tt mh fp yl exterior ez h2 h3 h6 h7 h9 h10;lia
          .clear * - dv tt mh dl fp yl yh exterior ez h2 h6 h9;lia
       .by_cases h7:τ/4<= 2
        .clear * - dv mh dl pl yl p1 exterior ez e8 h2 h3 h6 h7;lia
        .clear * - mh dl pl yl p1 exterior eb ez h2 h3 h7;lia
    .by_cases h4:τ/4<= 1
     .clear * - ha dv tt mh fp eb h0 h1 h3 h4;lia
     .clear * - ha tt mh dl pl yl exterior fee eb h0 h3 h4;lia
theorem uBYT_uR {h:ℤ} {l:ℕ} (level:h=4) (lev69:l=1):
 uik9 ⟨439876,783038,-302046,244539,-769792,757240,393464⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=ucQ 4 τ:=by unfold ucQ;split_ifs <;> omega
 interval_cases k
 .have c:=c9b1_0_uR row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 .have c:=c9b1_1_uR row dw lev69 early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 .have c:=c9b1_2_uR row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 .have c:=c9b1_3_uR row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 .have c:=c9b1_4_uR row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
theorem pay9b1 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),uik9 p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (lev69:l=1) (infty:A+4*R<=W-4):
 paid74 W n0 n1 v den E i m:=by
 apply paid74.pair
 . have data:=invoice _ _ (uBYT_u9 level lev69)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 . have data:=invoice _ _ (uBYT_uR level lev69)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBeta9bOne69
section ProofsBeta9bTwo69
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem uBWb {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)<=431458*(8*a+20*ρ-8*τ)+839021*H-290685*a+186915*y-878830*τ+1181183*max 0 (τ-4)+8990289:=by
 have e76:τ=4→a=0->H= -1->ρ=1->y=1→t=0->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;omega)
  have v:=(e.shifted (by omega)).1 (by decide)
  norm_num [fee64,ufA,zz,root1] at v <;> lia
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 . rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;lia
   by_cases hτ:τ=0
   . subst τ; lia
   have yp:y=1:=hy.trans (if_pos (by omega))
   have pol0:=s.uv5 (by decide) (by omega)
   norm_num [ubQ.uhx,ubQ.ufX] at pol0
   have ap:a%2=0:=by have:=f.az j.1;lia
   by_cases z76:τ=4
   . by_contra! no
     refine e76 z76 ?_ ?_ ?_ yp ?_<;>clear e76<;>lia
   lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 . rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;lia
   subst a;lia
 have big:-4<=8*a+20*ρ-8*τ:=by clear * - d de0 de1;lia
 clear * - big ha ht mh hy pol pl;lia
theorem uBWc {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2):
 441041*(a%2)<=431458*(8*a+20*ρ-8*τ)+839021*H-290685*a+186915*y-878830*τ+1181183*(if τ=8 then τ else max 0 (τ-4))+4494195+242886*i:=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de1:8*a+20*ρ-8*τ= -8
 . rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   . subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de1;lia
     subst ρ;have ea:a=4-5*z-1:=by clear * - hn pay de1;lia
     subst a;clear * - hn pay ha tt hpos hh dv pl par hy;lia
   have hi:8<=τ:=by clear * - hn pay ht dv hpos small;lia
   have b:=s.hard (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - hn pay de1;lia
   subst a
   subst l
   have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
   have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
   clear * - hn pay ha hi tt hh dv faz fsz fr bpar b2;omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 . rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn pay de2;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear * - hn pay de2;lia
   subst a;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.az j.1
   clear * - hn pay ha ht tt mh dv pl hy pol f1 de2 fresh az par
   by_cases small:τ=4
   . subst τ;lia
   by_cases eight:τ=8
   . subst τ;lia
   lia
 by_cases de3:8*a+20*ρ-8*τ= 0
 . rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de3;lia
   subst ρ;have ea:a=τ-5*z:=by clear * - hn pay de3;lia
   subst a;lia
 have big:4<=8*a+20*ρ-8*τ:=by clear * - hn pay d de1 de2 de3;lia
 clear * - hn pay big ha ht mh hy pol pl;lia
theorem uBWd {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2):
 441041*(a%2)<=431458*(8*a+20*ρ-8*τ)+839021*H-290685*a+186915*y-878830*τ+1181183*(if τ=8 then τ else max 0 (τ-4))+242886*i:=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 . rw[de3]
   by_cases hτ0:τ=0
   . subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;lia
   by_cases hτ4:τ=4
   . subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de3;lia
     subst ρ;have ea:a=4-5*z:=by clear * - hn pay de3;lia
     subst a;have :=pos de3;have :=no4 de3 rfl;lia
   have hi:8<=τ:=by clear * - hn pay ht dv hτ0 hτ4;lia
   have b:=s.hard (by omega) hi (Or.inr ⟨rfl,de3⟩)
   have hgt:0<τ:=by lia
   rw[ite_eq_left hgt] at hy;subst y
   have hpos:a+1<=H:=(pos de3).1 hgt
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de3;lia
   subst ρ;have ea:a=τ-5*z:=by clear * - hn pay de3;lia
   subst a
   subst l
   have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
   have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
   clear * - hn pay ha hi tt hpos dv faz fsz fr bpar b2;lia
 by_cases de4:8*a+20*ρ-8*τ= 4
 . rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn pay de4;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - hn pay de4;lia
   subst a
   by_cases hτ0:τ=0
   . subst τ;simp at hy;subst y;lia
   have small:=s.umi (by omega)
   have bound:τ-5*z-2+1<=H:=by clear * - hn pay small ha ht mh dv hτ0 tt hy;lia
   have az:=f.az j.1
   have hiFee:=u2z s j (by omega) mh (by split_ifs at hy<;>omega) (by split_ifs at hy<;>omega) pl
   clear * - hn pay bound ht ha dv hτ0 hy pl az par tt hiFee
   by_cases h4:τ=4
   . subst τ;lia
   have hi:8<=τ:=by lia
   have hy1:y=1:=hy.trans (if_pos (by omega))
   by_cases h8:τ=8
   . rw[if_pos h8];lia
   have h12:12<=τ:=by lia
   have fee:=hiFee (by omega)
   clear * - hn pay bound h12 ha hy1 fee tt
   rw[ite_eq_right (by omega),max_eq_right (by omega)]
   lia
 by_cases de5:8*a+20*ρ-8*τ= 8
 . rw[de5]
   by_cases zero:τ=0
   . have aa:a<=8:=(pol.resolve_right (by omega)).2.trans de5.le
     subst τ;lia
   have node:=s.umi (by omega)
   have hy1:y=1:=hy.trans (if_pos (by omega))
   have lower:4<=τ:=by lia
   have ah:a<=H+1:=by lia
   by_cases h4:τ=4
   . have hH:1<=H:=by
       by_contra! he
       have a1:a=1:=by lia
       clear * - hn pay de5 h4 a1
       first | lia | lia
     lia
   have hi:8<=τ:=by lia
   split_ifs <;> lia
 by_cases de6:8*a+20*ρ-8*τ= 12
 . rw[de6]
   have cases70:=uAAb s dv de6
   clear * - hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   .norm_num;lia
   rw[max_eq_right (by omega)]
   lia
 have big:16<=8*a+20*ρ-8*τ:=by clear * - hn pay d de3 de4 de5 de6;lia
 have sharp:=s.umi
 clear * - hn pay big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0 <;> lia
theorem uBWe {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2):
 441041*(a%2)<=431458*(8*a+20*ρ-8*τ)+839021*H-290685*a+186915*y-878830*τ+1181183*max 0 (τ-4)-4447079:=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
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
 have h12:12<=τ:=by lia
 by_cases big:24<=τ
 . have fee:=u2z s j (by omega) mh (by omega) (by omega) pl (by omega)
   rw[max_eq_right (by omega)]
   clear * - fee yp tt d big mh
   lia
 rcases (show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl <;> first | lia | lia
theorem uBWf {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)<=431458*(8*a+20*ρ-8*τ)+839021*H-290685*a+186915*y-878830*τ+1181183*(if τ=8 then τ else max 0 (τ-4)):=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.uuO
 have exclusion (hτ:τ=4) (ha:a=4) (hr:ρ=0) (hh:H=4):False:=
  (s.boost rfl hτ ha hr hh jl).2 lev69
 have gain:=s.boost rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 . rw[de3]
   by_cases hi:12<=τ
   . have eq:=yu (by omega)
     have ah:=(pos (by omega) de3).1
     have law:=s.law64 (by omega) (by omega)
     have big:12<=τ:=hi
     by_cases e:8<=H
     . clear * - big ah e pl eq ha
       first | lia | lia
     have even:a%2=0:=by have oh:=(pos (by omega) de3).2;lia
     have hh:0<=ρ:=by lia
     have neg:a+y+ρ-2*τ<0:=by lia
     have ht0:0<=t:=by lia
     have cut:a=0->13<=τ:=by intro h0;lia
     have bp:0<=ufA a ρ τ y t:=by
       unfold ufA
       clear * - ha tt hh eq mh big
       first | lia | lia
     have bound:2*τ-a-ρ-t-4<=4*φ:=by
       have fee:=law.two lev69
       unfold fee64 root1 at fee
       clear * - big ah e eq ha de3 tt bp fee ht0
       first | lia | lia
     rw[even]
     rw[ite_eq_right (by omega),max_eq_right (by omega)]
     clear * - big ah cut eq ha de3 tt bound dv law j bp neg even lev69
     by_cases zero:a=0
     .have hi20:20<=τ:=by lia
      clear * - big ah eq ha de3 tt bound hi20 zero
      first | lia | lia
     by_cases sml:a=2/\τ=12
     .have fee:=law.two lev69
      unfold fee64 root1 at fee
      clear * - fee bp sml de3 tt eq ah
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
 by_cases de4:8*a+20*ρ-8*τ= 4
 . rw[de4]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;lia
   have rr:ρ=2*z+1:=by lia
   clear hz
   subst ρ
   have ea:a=τ-5*z-2:=by clear * - de4;lia
   subst a
   have ff:=u2z s j (by omega) mh yl yh pl
   by_cases large:12<=τ
   .have fee:=ff (by omega)
    have y0:=yu (by omega)
    rw[ite_eq_right (by omega),max_eq_right (by omega)]
    clear * - fee tt mh ha large y0 pol az dv
    first | lia | lia
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ= 8
 . rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;lia
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;lia
   have cut:τ=4→a=0→H=0→False:=by
    intro hτ ha0 hh
    have hy:=yu (by omega)
    have ht0:t=0:=by omega
    have hz:z=1:=by omega
    subst τ a H y t z
    have hx78:=(early.law (by unfold uiu ufA;norm_num)).shifted (by omega)
    norm_num [zz,root1] at hx78
   have ts:=f.sz (by omega)
   clear * - cut ts ea mh ha ht dv tt yu yl yh pol de5
   by_cases ht0:τ=0
   . subst τ;omega
   have yz:=yu (by omega)
   subst y
   by_cases ht4:τ=4
   . have c:=cut ht4
     subst τ
     by_cases hz:z=1
     . have eq:a=0:=by omega
       have hh:H≠0:=c eq
       omega
     omega
   by_cases ht8:τ=8
   . subst τ;omega
   have high:12<=τ:=by omega
   rw [if_neg ht8,max_eq_right (by omega)]
   by_cases large:16<=τ
   . omega
   have τ12:τ=12:=by omega
   subst τ
   by_cases hz:z<=1 <;> omega
 by_cases de6:8*a+20*ρ-8*τ= 12
 . rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;lia
   rw [de6] at pol
   have ff:=u2z s j (by omega) mh yl yh pl
   clear * - ea mh yl yh pl dv yu ht ha pol az tt par ff
   by_cases nullOrder:τ=0
   .subst τ;lia
   have y0:=yu (by omega);subst y
   by_cases tiny:τ=4
   .subst τ;lia
   have large:8<=τ:=by lia
   have fee:=ff large
   by_cases eight:τ=8
   .rw[ite_eq_left eight];lia
   rw[ite_eq_right eight,max_eq_right (by omega)]
   have very:12<=τ:=by lia
   have support:a<=12+H:=by omega
   clear * - fee tt mh ha very support ea pl dv
   by_cases far:24<=τ
   .lia
   rcases (show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl <;>
    by_cases excess:4<=H <;> try first | lia | lia
   all_goals have zl:-2<=z:=by lia
   all_goals have zu:z<=4:=by lia
   all_goals interval_cases z <;> lia
 have big:16<=8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;lia
 clear * - big ha ht mh yl yh yu pol pl tt dv az exterior
 by_cases e:τ=4
 . subst τ;lia
 by_cases hp:τ=0
 . subst τ;lia
 have h8:8<=τ:=by lia
 lia
theorem uBYU {h:ℤ} {l:ℕ} (level:h=4) (lev69:l=2):
 uik9 ⟨431458,839021,-290685,186915,-878830,1181183,0⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=ucQ 4 τ:=by unfold ucQ;split_ifs <;> omega
 interval_cases k
 .have c:=uBWb row dw lev69 early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 .have c:=uBWc row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 .have c:=uBWd row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 .have c:=uBWe row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 .have c:=uBWf row dw lev69 early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
theorem uChF {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),uik9 p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (lev69:l=2) (infty:A+4*R<=W-4):
 Rate.paid un9 4330500 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (uBYU level lev69)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
theorem uBWg {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)<=417472*(8*a+20*ρ-8*τ)+938603*H-278379*a+163447*y-949025*τ+1289856*max 0 (τ-4)+8990289:=by
 have e76:τ=4→a=0->H= -1->ρ=1->y=1→t=0->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;omega)
  have v:=(e.shifted (by omega)).1 (by decide)
  norm_num [fee64,ufA,zz,root1] at v <;> lia
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 . rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;lia
   by_cases hτ:τ=0
   . subst τ; lia
   have yp:y=1:=hy.trans (if_pos (by omega))
   have pol0:=s.uv5 (by decide) (by omega)
   norm_num [ubQ.uhx,ubQ.ufX] at pol0
   have ap:a%2=0:=by have:=f.az j.1;lia
   by_cases z76:τ=4
   . by_contra! no
     refine e76 z76 ?_ ?_ ?_ yp ?_<;>clear e76<;>lia
   lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 . rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;lia
   subst a;lia
 have big:-4<=8*a+20*ρ-8*τ:=by clear * - d de0 de1;lia
 clear * - big ha ht mh hy pol pl;lia
theorem uBWh {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2):
 441041*(a%2)<=417472*(8*a+20*ρ-8*τ)+938603*H-278379*a+163447*y-949025*τ+1289856*(if τ=8 then τ else max 0 (τ-4))+4494195+0*i:=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de1:8*a+20*ρ-8*τ= -8
 . rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   . subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de1;lia
     subst ρ;have ea:a=4-5*z-1:=by clear * - hn pay de1;lia
     subst a;clear * - hn pay ha tt hpos hh dv pl par hy;lia
   have hi:8<=τ:=by clear * - hn pay ht dv hpos small;lia
   have b:=s.hard (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - hn pay de1;lia
   subst a
   subst l
   have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
   have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
   clear * - hn pay ha hi tt hh dv faz fsz fr bpar b2;lia
 by_cases de2:8*a+20*ρ-8*τ= -4
 . rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn pay de2;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear * - hn pay de2;lia
   subst a;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.az j.1
   clear * - hn pay ha ht tt mh dv pl hy pol f1 de2 fresh az par
   by_cases small:τ=4
   . subst τ;lia
   by_cases eight:τ=8
   . subst τ;lia
   lia
 by_cases de3:8*a+20*ρ-8*τ= 0
 . rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de3;lia
   subst ρ;have ea:a=τ-5*z:=by clear * - hn pay de3;lia
   subst a;lia
 have big:4<=8*a+20*ρ-8*τ:=by clear * - hn pay d de1 de2 de3;lia
 clear * - hn pay big ha ht mh hy pol pl;lia
theorem uBWi {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2):
 441041*(a%2)<=417472*(8*a+20*ρ-8*τ)+938603*H-278379*a+163447*y-949025*τ+1289856*(if τ=8 then τ else max 0 (τ-4))+0*i:=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 . rw[de3]
   by_cases hτ0:τ=0
   . subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;lia
   by_cases hτ4:τ=4
   . subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de3;lia
     subst ρ;have ea:a=4-5*z:=by clear * - hn pay de3;lia
     subst a;have :=pos de3;have :=no4 de3 rfl;lia
   have hi:8<=τ:=by clear * - hn pay ht dv hτ0 hτ4;lia
   have b:=s.hard (by omega) hi (Or.inr ⟨rfl,de3⟩)
   have hgt:0<τ:=by lia
   rw[ite_eq_left hgt] at hy;subst y
   have hpos:a+1<=H:=(pos de3).1 hgt
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn pay de3;lia
   subst ρ;have ea:a=τ-5*z:=by clear * - hn pay de3;lia
   subst a
   subst l
   have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
   have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
   clear * - hn pay ha hi tt hpos dv faz fsz fr bpar b2;lia
 by_cases de4:8*a+20*ρ-8*τ= 4
 . rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn pay de4;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - hn pay de4;lia
   subst a
   by_cases hτ0:τ=0
   . subst τ;simp at hy;subst y;lia
   have small:=s.umi (by omega)
   have bound:τ-5*z-2+1<=H:=by clear * - hn pay small ha ht mh dv hτ0 tt hy;lia
   have az:=f.az j.1
   have hiFee:=u2z s j (by omega) mh (by split_ifs at hy<;>omega) (by split_ifs at hy<;>omega) pl
   clear * - hn pay bound ht ha dv hτ0 hy pl az par tt hiFee
   by_cases h4:τ=4
   . subst τ;lia
   have hi:8<=τ:=by lia
   have hy1:y=1:=hy.trans (if_pos (by omega))
   by_cases h8:τ=8
   . rw[if_pos h8];lia
   have h12:12<=τ:=by lia
   have fee:=hiFee (by omega)
   clear * - hn pay bound h12 ha hy1 fee tt
   rw[ite_eq_right (by omega),max_eq_right (by omega)]
   lia
 by_cases de5:8*a+20*ρ-8*τ= 8
 . rw[de5]
   by_cases zero:τ=0
   . have aa:a<=8:=(pol.resolve_right (by omega)).2.trans de5.le
     subst τ;lia
   have node:=s.umi (by omega)
   have hy1:y=1:=hy.trans (if_pos (by omega))
   have lower:4<=τ:=by lia
   have ah:a<=H+1:=by lia
   by_cases h4:τ=4
   . have hH:1<=H:=by
       by_contra! he
       have a1:a=1:=by lia
       clear * - hn pay de5 h4 a1
       first | lia | lia
     lia
   have hi:8<=τ:=by lia
   split_ifs <;> lia
 by_cases de6:8*a+20*ρ-8*τ= 12
 . rw[de6]
   have cases70:=uAAb s dv de6
   clear * - hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   .norm_num;lia
   rw[max_eq_right (by omega)]
   lia
 have big:16<=8*a+20*ρ-8*τ:=by clear * - hn pay d de3 de4 de5 de6;lia
 have sharp:=s.umi
 clear * - hn pay big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0 <;> lia
theorem uBWj {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)<=417472*(8*a+20*ρ-8*τ)+938603*H-278379*a+163447*y-949025*τ+1289856*max 0 (τ-4)-4447079:=by
 have parity77:τ=4→a=1->H=2->ρ=2->y=1→t=2->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;omega)
  have v:=(e.shifted (by omega)).1 (by decide)
  norm_num [zz,root1] at v
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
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
 have h12:12<=τ:=by lia
 by_cases big:24<=τ
 . have fee:=u2z s j (by omega) mh (by omega) (by omega) pl (by omega)
   rw[max_eq_right (by omega)]
   clear * - fee yp tt d big mh
   lia
 rcases (show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl <;> first | lia | lia
theorem uBWk {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2) (early:EarlyInfo68 l a ρ τ y t φ):
 441041*(a%2)<=417472*(8*a+20*ρ-8*τ)+938603*H-278379*a+163447*y-949025*τ+1289856*(if τ=8 then τ else max 0 (τ-4)):=by
 have parity77:τ=4→a=0->H=0->ρ=2->y=0→t=0->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;omega)
  have v:=(e.shifted (by omega)).1 (by decide)
  norm_num [zz,root1] at v
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.uuO
 have exclusion (hτ:τ=4) (ha:a=4) (hr:ρ=0) (hh:H=4):False:=
  (s.boost rfl hτ ha hr hh jl).2 lev69
 have gain:=s.boost rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 . rw[de3]
   by_cases hi:12<=τ
   . have eq:=yu (by omega)
     have ah:=(pos (by omega) de3).1
     have law:=s.law64 (by omega) (by omega)
     have big:12<=τ:=hi
     by_cases e:8<=H
     . clear * - big ah e pl eq ha
       first | lia | lia
     have even:a%2=0:=by have oh:=(pos (by omega) de3).2;lia
     have hh:0<=ρ:=by lia
     have neg:a+y+ρ-2*τ<0:=by lia
     have ht0:0<=t:=by lia
     have cut:a=0->13<=τ:=by intro h0;lia
     have bp:0<=ufA a ρ τ y t:=by
       unfold ufA
       clear * - ha tt hh eq mh big
       first | lia | lia
     have bound:2*τ-a-ρ-t-4<=4*φ:=by
       have fee:=law.two lev69
       unfold fee64 root1 at fee
       clear * - big ah e eq ha de3 tt bp fee ht0
       first | lia | lia
     rw[even]
     rw[ite_eq_right (by omega),max_eq_right (by omega)]
     clear * - big ah cut eq ha de3 tt bound dv law j bp neg even lev69
     by_cases zero:a=0
     .have hi20:20<=τ:=by lia
      clear * - big ah eq ha de3 tt bound hi20 zero
      first | lia | lia
     by_cases sml:a=2/\τ=12
     .have fee:=law.two lev69
      unfold fee64 root1 at fee
      clear * - fee bp sml de3 tt eq ah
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
 by_cases de4:8*a+20*ρ-8*τ= 4
 . rw[de4]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;lia
   have rr:ρ=2*z+1:=by lia
   clear hz
   subst ρ
   have ea:a=τ-5*z-2:=by clear * - de4;lia
   subst a
   have ff:=u2z s j (by omega) mh yl yh pl
   by_cases large:12<=τ
   .have fee:=ff (by omega)
    have y0:=yu (by omega)
    rw[ite_eq_right (by omega),max_eq_right (by omega)]
    clear * - fee tt mh ha large y0 pol az dv
    first | lia | lia
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ= 8
 . rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;lia
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;lia
   rw [de5] at pol
   clear * - ea mh yl yh pol az ht yu tt dv ha parity77
   by_cases small:τ=4
   .subst τ
    have hz0:=yu (by decide)
    by_cases p:a=0
    .have x:H≠0:=by
      intro hh
      exact parity77 rfl p hh (by omega) hz0 (by omega)
     omega
    omega
   clear parity77
   by_cases none:τ=0
   .subst τ;omega
   by_cases eight:τ=8
   .subst τ;omega
   have large:12<=τ:=by omega
   rw[if_neg eight,max_eq_right (by omega)]
   have hy:=yu (by omega)
   omega
 by_cases de6:8*a+20*ρ-8*τ= 12
 . rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;lia
   rw [de6] at pol
   have ff:=u2z s j (by omega) mh yl yh pl
   clear * - ea mh yl yh pl dv yu ht ha pol az tt par ff
   by_cases nullOrder:τ=0
   .subst τ;lia
   have y0:=yu (by omega);subst y
   by_cases tiny:τ=4
   .subst τ;lia
   have large:8<=τ:=by lia
   have fee:=ff large
   by_cases eight:τ=8
   .rw[ite_eq_left eight];lia
   rw[ite_eq_right eight,max_eq_right (by omega)]
   have very:12<=τ:=by lia
   have support:a<=12+H:=by omega
   clear * - fee tt mh ha very support ea pl dv
   by_cases far:24<=τ
   .lia
   rcases (show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl <;>
    by_cases excess:4<=H <;> try first | lia | lia
   all_goals have zl:-2<=z:=by lia
   all_goals have zu:z<=4:=by lia
   all_goals interval_cases z <;> lia
 have big:16<=8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;lia
 clear * - big ha ht mh yl yh yu pol pl tt dv az exterior
 by_cases e:τ=4
 . subst τ;lia
 by_cases hp:τ=0
 . subst τ;lia
 have h8:8<=τ:=by lia
 lia
theorem uBYV {h:ℤ} {l:ℕ} (level:h=4) (lev69:l=2):
 uik9 ⟨417472,938603,-278379,163447,-949025,1289856,0⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=ucQ 4 τ:=by unfold ucQ;split_ifs <;> omega
 interval_cases k
 .have c:=uBWg row dw lev69 early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 .have c:=uBWh row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 .have c:=uBWi row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 .have c:=uBWj row dw lev69 early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
 .have c:=uBWk row dw lev69 early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;omega
theorem uChG {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),uik9 p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (lev69:l=2) (infty:A+4*R<=W-4):
 Rate.paid upR 4288806 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (uBYV level lev69)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
theorem pay9b2 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),uik9 p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (lev69:l=2) (infty:A+4*R<=W-4):
 paid74 W n0 n1 v den E i m:=by
 exact paid74.pair (uChF b invoice level lev69 infty) (uChG b invoice level lev69 infty)
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBeta9bTwo69
