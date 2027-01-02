import ProximityPrize.SubmissionBinaryLower.BetaFifteen62
import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
set_option Elab.async false
set_option linter.all false
section ProofsBeta9bOne69
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
set_option maxHeartbeats 3000000 in
theorem iEj{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m)(dv:4∣τ)(lev69:l=1)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=441334*(8*a+20*ρ-8*τ)+770828*H-301500*a+247046*y-813629*τ+745383*max 0 (τ-4)+406168*φ+8952820:=by
 have e76:τ=4->a=0->H= -1→ρ=1->y=1->t=0->5<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=aot.law (by unfold uiu Sk;omega)
  have v:=e.second lev69 (by decide)
  norm_num [afN,Sk,zz,XB] at v<;>lia
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.low (by decide)
 have base:=s.z rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<=φ:=(floor.auk (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear*-hy;split_ifs at hy<;>lia
 have yh:y<=1:=by clear*-hy;split_ifs at hy<;>lia
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have kO:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  b94 s lev69 (by clear*-base;omega) (by clear*-mh;omega) yl yh pl
 subst l
 clear floor s
 obtain⟨dl,Bk⟩:=base
 have ez:0<=max 0 (τ-4):=by clear*-ht;lia
 have eb:τ-4<=max 0 (τ-4):=by clear*-ht;lia
 generalize he:max 0 (τ-4)=ew at ez eb ⊢
 clear he
 by_cases h0:τ/4<=0
 ·clear*-ht dv mh dl pl Bk yl ez h0;lia
 ·by_cases h1:t/2<=-1
  ·clear*-ha tt mh yl h1;lia
  ·by_cases h2:ρ<=0
   ·clear*-mh dl fp hy Bk eb ez h0 h2;lia
   ·by_cases h3:a/2<=-1
    ·clear*-ha h3;lia
    ·by_cases h4:τ/4<=1
     ·clear*-e76 dv tt dl fp yh eb h1 h2 h3 h4 ha ht mh pl hy ez h0
      by_contra! bad76
      have eu:=e76 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      lia
     ·clear*-tt mh dl Bk kO yh eb h2 h4;lia
set_option maxHeartbeats 3000000 in
theorem iEl{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m)(dv:4∣τ)(lev69:l=1)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=441334*(8*a+20*ρ-8*τ)+770828*H-301500*a+247046*y-813629*τ+745383*(if τ=8 then τ else max 0 (τ-4))+406168*φ+4475430+239696*i:=by
 have first78:τ=4->a=3->H=4→ρ=0->y=1->t=4->2<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=aot.law (by unfold uiu Sk;omega)
  have v:=e.second lev69 (by decide)
  norm_num [afN,Sk,zz,XB] at v<;>lia
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.low (by decide)
 have base:=s.o rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<=φ:=(floor.auk (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear*-hy;split_ifs at hy<;>omega
 have yh:y<=1:=by clear*-hy;split_ifs at hy<;>omega
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have kO:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  b94 s lev69 (by clear*-base;omega) (by clear*-mh;omega) yl yh pl
 have pay:=s.one rfl
 have fresh:=s.fresh1 rfl
 subst l
 clear floor s
 obtain⟨dl,Bk,po,mi,_⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>omega
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>omega
 have e8:τ=8→τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:t/2<=-1
 ·clear*-ha tt mh yl h0;omega
 ·by_cases h1:a/2<=0
  ·by_cases h2:τ/4<=0
   ·by_cases h3:H<=-1
    ·by_cases h4:ρ<=-1
     ·clear*-ht dl h1 h4;omega
     ·clear*-ha dv hn mh fp yl ez h0 h2 h4;omega
    ·clear*-ha ht dv hn tt dl fp yl ez h0 h1 h2 h3;omega
   ·by_cases h3:t/2<=0
    ·by_cases h4:ρ<=0
     ·clear*-dl h1 h2 h4;omega
     ·by_cases h5:a<=0
      ·by_cases h6:ρ<=1
       ·clear*-dl h2 h5 h6;omega
       ·by_cases h7:τ/4<=1
        ·clear*-ha dv hn tt fp yh eb h0 h6 h7;omega
        ·clear*-hn tt dl kO yh eb h0 h5 h7;omega
      ·by_cases h6:τ/4<=1
       ·by_cases h7:ρ<=1
        ·clear*-dv tt hy mi h1 h2 h3 h4 h5 h6 h7;omega
        ·clear*-dv hn mh pl yl ez h5 h6 h7;omega
       ·clear*-hn mh dl kO yh eb h1 h3 h5 h6;omega
    ·by_cases h4:τ/4<=1
     ·by_cases h5:ρ<=0
      ·clear*-dl h1 h2 h5;omega
      ·by_cases h6:a/2<=-1
       ·clear*-ha h6;omega
       ·by_cases h7:a<=0
        ·clear*-hn tt dl fp yh eb h3 h4 h6 h7;omega
        ·clear*-dv hn tt fp yh eb h3 h4 h5 h6 h7;omega
     ·clear*-hn tt dl kO yh eb h1 h3 h4;omega
  ·by_cases h2:τ/4<=1
   ·by_cases h3:t/2<=1
    ·by_cases h4:ρ<=0
     ·by_cases h5:τ/4<=0
      ·by_cases h6:a/2<=2
       ·by_cases h7:t/2<=0
        ·by_cases h8:ρ<=-2
         ·clear*-ht hn tt mh dl pl yl ez h1 h3 h4 h7 h8;omega
         ·clear*-dv hn mh pl yl ez h1 h5 h8;omega
        ·by_cases h8:a/2<=1
         ·clear*-ht ha dv hn tt dl fp az Bk hy ez h1 h3 h4 h5 h7 h8;omega
         ·by_cases h9:ρ<=-3
          ·clear*-ht hn dl pl ez h1 h3 h4 h6 h9;omega
          ·clear*-ht dv hn tt fp hy Bk ez h5 h7 h8 h9;omega
       ·by_cases h7:t/2<=0
        ·clear*-tt mh yl h6 h7;omega
        ·by_cases h8:a<=6
         ·by_cases h9:H<=-1
          ·by_cases rR:ρ<=-3
           ·clear*-ht hn dl pl ez h1 h3 h4 h8 rR;omega
           ·clear*-dv hn mh fp yl ez h5 h6 h7 rR;omega
          ·clear*-ht dv hn pl Bk yl ez h5 h6 h8 h9;omega
         ·by_cases h9:ρ<=-3
          ·clear*-ht dv tt mh Bk mi yl h3 h5 h8 h9;omega
          ·clear*-dv hn mh pl yl ez h5 h8 h9;omega
      ·by_cases h6:a/2<=1
       ·clear*-hn tt dl pl hy po ez h1 h3 h4 h5 h6;omega
       ·clear*-dv hn tt mh pl hy Bk ez h2 h3 h5 h6;omega
     ·clear*-dv hn mh pl yl ez h1 h2 h4;omega
    ·by_cases h4:τ/4<=0
     ·by_cases h5:a/2<=3
      ·clear*-ht dv hn tt fp Bk yh ez h3 h4 h5;omega
      ·by_cases h6:t/2<=2
       ·by_cases h7:ρ<=-4
        ·by_cases h8:a/2<=4
         ·clear*-ht dl Bk h7 h8;omega
         ·by_cases h9:ρ<=-5
          ·clear*-ht tt mh dl yl h6 h9;omega
          ·clear*-dv hn mh fp yl ez h4 h8 h9;omega
        ·clear*-dv hn mh fp yl ez h4 h5 h7;omega
       ·clear*-ht dv hn tt mh fp Bk yl ez h4 h6;omega
     ·by_cases h5:a/2<=1
      ·clear*-first78 hy eb az po dv tt dl fp pay yh ez h1 h2 h3 h4 h5;omega
      ·by_cases h6:t/2<=2
       ·by_cases h7:ρ<=-1
        ·clear*-dv hn tt mh fp hy Bk ez h2 h3 h4 h6 h7;omega
        ·clear*-dv hn tt fp yh ez h2 h3 h5 h7;omega
       ·by_cases h7:a/2<=2
        ·clear*-dv hn tt dl fp yh ez h2 h6 h7;omega
        ·by_cases h8:a<=6
         ·clear*-mh hy az dv hn tt dl fp yh ez h2 h6 h7 h8;omega
         ·by_cases h9:t/2<=3
          ·by_cases rR:H<=5
           ·clear*-dv hn mh pl Bk yl ez h2 h4 h6 h7 h8 rR;omega
           ·by_cases lW:ρ<=-2
            ·clear*-tt dl hy h4 h9 rR lW;omega
            ·clear*-dv hn fp yl ez h2 h8 rR lW;omega
          ·clear*-dv hn tt mh dl fp hy Bk yh ez h2 h4 h9;omega
   ·clear*-ha ht dv hn tt mh dl fp hy Bk kO yh eb e8 po az h2 h1
    by_cases low:8*a+20*ρ-8*τ= -8
    ·have up:=(po low).2
     omega
    omega
set_option maxHeartbeats 3000000 in
theorem iEn{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(dv:4∣τ)(lev69:l=1):
 448826*(a%2)<=441334*(8*a+20*ρ-8*τ)+770828*H-301500*a+247046*y-813629*τ+745383*(if τ=8 then τ else max 0 (τ-4))+406168*φ+239696*i:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.d rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<=φ:=(floor.auk (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear*-hy;split_ifs at hy<;>lia
 have yh:y<=1:=by clear*-hy;split_ifs at hy<;>lia
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have kO:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  b94 s lev69 (by clear*-base;omega) (by clear*-mh;omega) yl yh pl
 have pay:=s.two rfl
 have sharp:=s.umi
 have fresh:=s.fresh rfl
 subst l
 clear floor s
 obtain⟨dl,Bk,po,mi,_,no4⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>lia
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>lia
 have e8:τ=8→τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2<=-1
 ·clear*-ha h0;lia
 ·by_cases h1:t/2<=-1
  ·clear*-ha tt mh yl h1;lia
  ·by_cases h2:τ/4<=0
   ·by_cases h3:a<=0
    ·clear*-dv hn tt mh dl fp yl ez h0 h1 h2 h3;lia
    ·by_cases h4:t/2<=0
     ·by_cases h5:ρ<=-1
      ·clear*-ht tt mh dl yl h4 h5;lia
      ·clear*-dv hn mh pl yl ez h2 h3 h5;lia
     ·by_cases h5:a/2<=2
      ·clear*-ht dv hn tt mh fp Bk yl ez h2 h4 h5;lia
      ·clear*-ht dv hn mh fp Bk yl ez h2 h5;lia
   ·by_cases h3:t/2<=1
    ·by_cases h4:t/2<=0
     ·by_cases h5:ρ<=1
      ·clear*-tt mh dl hy h2 h4 h5;lia
      ·by_cases h6:τ/4<=1
       ·clear*-ha dv hn tt mh fp yl eb h0 h1 h5 h6;lia
       ·clear*-hn tt mh dl sharp kO yh eb h0 h4 h6;lia
     ·by_cases h5:τ/4<=1
      ·by_cases h6:ρ<=1
       ·by_cases h7:a/2<=0
        ·clear*-dl h2 h6 h7;lia
        ·by_cases h8:t<=2
         ·clear*-tt mh hy sharp h2 h6 h8;lia
         ·by_cases h9:a<=2
          ·by_cases rR:ρ<=0
           ·clear*-dl h2 h9 rR;lia
           ·clear*-dv hn tt fp yh eb h4 h5 h7 h8 rR;lia
          ·clear*-hn tt mh fp hy sharp yh eb ez h2 h3 h4 h5 h7 h8 h9;lia
       ·clear*-ha dv hn tt fp yh eb h0 h4 h5 h6;lia
      ·clear*-hn tt mh dl sharp kO yh eb ez h2 h3 h4 h5;lia
    ·by_cases h4:τ/4<=1
     ·by_cases h5:t/2<=3
      ·by_cases h6:a/2<=2
       ·by_cases h7:t/2<=2
        ·by_cases h8:a/2<=0
         ·clear*-hn tt dl fp yh eb h3 h4 h8;lia
         ·by_cases h9:ρ<=0
          ·by_cases rR:a/2<=1
           ·clear*-dl h2 h9 rR;lia
           ·by_cases lW:a<=4
            ·clear*-dl no4 h2 h4 h9 rR lW;lia
            ·clear*-ha az pay dv dl hn tt mh fp sharp yl yh eb ez h2 h3 h4 h7 h9 rR lW;omega
          ·clear*-dv hn tt fp yh eb h3 h4 h8 h9;lia
        ·by_cases h8:a<=4
         ·clear*-hn tt dl fp yh eb h4 h7 h8;lia
         ·by_cases h9:ρ<=-1
          ·clear*-dl h2 h6 h9;lia
          ·clear*-dv hn tt fp yh eb h4 h7 h8 h9;lia
       ·clear*-az pay dv dl hn tt mh fp hy sharp yh eb ez h2 h3 h4 h5 h6;omega
      ·clear*-hn tt mh dl fp hy sharp yh eb ez h2 h4 h5;lia
     ·clear*-hn tt mh dl pl hy sharp kO yh eb ez h2 h3 h4;lia
theorem iEp{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(dv:4∣τ)(lev69:l=1):
 448826*(a%2)<=441334*(8*a+20*ρ-8*τ)+770828*H-301500*a+247046*y-813629*τ+745383*max 0 (τ-4)+406168*φ-4446075:=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have adL:=f.az j.1
 have fs70:=f.s lev69
 obtain⟨pl,par⟩:=f.auk jl
 subst a
 by_cases h0:τ=0
 ·subst τ;lia
 have yp:y=1:=hy.trans (if_pos (by omega))
 by_cases he:τ=4
 · by_cases ed:8*1+20*ρ-8*τ=16
   ·have nz:=tr he ed;lia
   lia
 by_cases he8:τ=8
 ·subst τ;lia
 have qG:12<=τ:=by lia
 by_cases EV:24<=τ
 · have kO:=u2z s j (by omega) mh (by omega) (by omega) pl (by omega)
   rw[max_eq_right (by omega)]
   clear*-kO yp tt d EV mh
   lia
 rcases(show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl<;>first | lia | lia
set_option maxHeartbeats 3000000 in
theorem iEr{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(dv:4∣τ)(lev69:l=1)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=441334*(8*a+20*ρ-8*τ)+770828*H-301500*a+247046*y-813629*τ+745383*(if τ=8 then τ else max 0 (τ-4))+406168*φ:=by
 have e76:τ=4->a=4->H=4→ρ=0->y=0->t=4->4<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=aot.law (by unfold uiu Sk;omega)
  have v:=e.second lev69 (by decide)
  norm_num [afN,Sk,zz,XB] at v<;>lia
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.out rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<=φ:=(floor.auk (by subst l;decide)).1
 have yl:=base.1.1
 have yh:=base.1.2
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have kO:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  b94 s lev69 (by clear*-base;omega) (by clear*-mh;omega) yl yh pl
 have ex0:=(s.extra rfl).2.2.1
 have axe:=s.lI rfl
 have noFour:=s.fqY
 have exterior:=s.uuO
 have gain8:=s.boost63 rfl lev69
 subst l
 clear floor s
 obtain⟨_,p1,dl,p2,p3,p4,_,p6,p7⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>lia
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>lia
 have e8:τ=8→τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2<=-1
 ·clear*-ha h0;lia
 ·by_cases h1:t/2<=-1
  ·clear*-ha tt mh yl h1;lia
  ·by_cases h2:τ/4<=0
   ·by_cases h3:a<=0
    ·clear*-dv tt mh dl fp yl ez h0 h1 h2 h3;lia
    ·by_cases h4:t/2<=0
     ·by_cases h5:a/2<=0
      ·by_cases h6:H<=0
       ·by_cases h7:ρ<=-1
        ·clear*-ht dl h5 h7;lia
        ·clear*-dv mh fp yl ez h0 h1 h2 h3 h7;lia
       ·clear*-ht dv pl yl p2 ez h2 h3 h5 h6;lia
      ·by_cases h6:ρ<=-1
       ·clear*-ht tt mh dl yl h4 h6;lia
       ·clear*-dv mh pl yl ez h2 h5 h6;lia
     ·by_cases h5:a/2<=0
      ·clear*-dv tt dl fp yh ez h2 h4 h5;lia
      ·by_cases h6:t/2<=1
       ·by_cases h7:H<=0
        ·by_cases h8:ρ<=-2
         ·by_cases h9:a/2<=2
          ·clear*-ht tt mh p3 h6 h7 h8 h9;lia
          ·clear*-dv tt mh fp p3 ez h2 h4 h6 h7 h9;lia
         ·clear*-dv tt fp yh ez h2 h4 h5 h7 h8;lia
        ·clear*-ht dv dl fp yl yh exterior ez h2 h3 h4 h5 h6 h7;lia
       ·by_cases h7:a/2<=3
        ·by_cases h8:ρ<=-3
         ·clear*-ht dl h7 h8;lia
         ·clear*-ht dv tt dl fp yh p3 ez h2 h3 h5 h6 h8;lia
        ·by_cases h8:t/2<=2
         ·by_cases h9:ρ<=-4
          ·clear*-ht tt mh dl yl ex0 h3 h8 h9;lia
          ·by_cases rR:ρ<=-3
           ·by_cases lW:a<=8
            ·clear*-ht tt mh yl yh exterior ez h6 h7 h8 rR lW;lia
            ·clear*-dv mh pl yl ez h2 h7 h9 lW;lia
           ·clear*-dv mh pl yl ez h2 h7 rR;lia
         ·by_cases h9:a/2<=5
          ·clear*-dv tt mh dl fp yl yh p3 ez h2 h7 h8 h9;lia
          ·by_cases rR:t/2<=3
           ·by_cases lW:ρ<=-5
            ·clear*-ht tt mh pl yl yh exterior ez h2 h6 h7 h9 rR lW;lia
            ·clear*-dv mh pl yl ez h2 h9 lW;lia
           ·clear*-ht tt mh dl fp yl yh exterior ez h2 h3 h6 h7 h9 rR;lia
   ·by_cases h3:ρ<=1
    ·by_cases h4:t/2<=0
     ·clear*-tt mh yl exterior h2 h3 h4;lia
     ·by_cases h5:a/2<=1
      ·by_cases h6:ρ<=0
       ·clear*-dl h2 h5 h6;lia
       ·by_cases h7:a/2<=0
        ·clear*-dl h2 h3 h7;lia
        ·by_cases h8:a<=2
         ·by_cases h9:t/2<=1
          ·by_cases rR:H<=2
           ·by_cases lW:τ/4<=1
            ·clear*-dv tt p1 noFour h2 h3 h4 h6 h7 h8 rR lW;exfalso;apply noFour<;>lia
            ·clear*-dl h3 h8 lW;lia
           ·by_cases lW:τ/4<=1
            ·clear*-dv tt fp yl eb h4 h6 h7 rR lW;lia
            ·clear*-dl h3 h8 lW;lia
          ·clear*-ha ht dv hn tt mh pl yl yh az fp kO ex0 axe p1 dl p2 p3 p4 p6 p7 ez eb e8 h3 h7 h8 h9;lia
         ·by_cases h9:τ/4<=1
          ·clear*-dv tt fp yh eb h4 h6 h7 h8 h9;lia
          ·clear*-dl h3 h5 h9;lia
      ·by_cases h6:τ/4<=1
       ·by_cases h7:t/2<=2
        ·by_cases h8:ρ<=0
         ·by_cases h9:H<=4
          ·by_cases rR:a<=4
           ·clear*-e76 dl yl p4 axe eb h2 h5 h6 h8 h9 rR ha dv tt mh yh p1 ez fp
            by_contra! bad76
            have eu:=e76 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            lia
           ·by_cases lW:t/2<=1
            ·clear*-tt mh yl exterior ez h2 h3 h4 h8 lW;lia
            ·by_cases qG:ρ<=-1
             ·clear*-tt mh yl exterior ez h2 h3 h7 qG;lia
             ·clear*-dv tt fp yh ez h6 rR lW qG;lia
          ·by_cases rR:ρ<=-1
           ·clear*-tt dl yl h2 h7 h9 rR;lia
           ·by_cases lW:t/2<=1
            ·clear*-tt dl yl h2 h8 h9 lW;lia
            ·by_cases qG:H<=5
             ·by_cases DW:t<=4
              ·clear*-tt dl yl h2 h8 h9 DW;lia
              ·clear*-dv tt fp p1 ez h2 h5 h6 rR lW qG DW;lia
             ·clear*-dv tt yl p7 h2 h5 h6 h7 h8 rR qG;lia
         ·clear*-dv tt fp yh ez h4 h5 h6 h8;lia
        ·by_cases h8:a/2<=2
         ·clear*-dv tt dl fp p1 ez h2 h6 h7 h8;lia
         ·by_cases h9:t/2<=3
          ·by_cases rR:a/2<=3
           ·by_cases lW:a<=6
            ·by_cases qG:ρ<=-1
             ·clear*-dl h2 lW qG;lia
             ·clear*-dv tt fp yh ez h6 h7 h8 qG;lia
            ·by_cases qG:ρ<=-2
             ·clear*-dl h2 rR qG;lia
             ·clear*-dv tt fp yl p1 p3 ez h2 h6 h7 rR lW qG;lia
           ·clear*-dv tt mh fp yl exterior ez h2 h3 h6 h7 h9 rR;lia
          ·clear*-dv tt mh dl fp yl yh exterior ez h2 h6 h9;lia
       ·by_cases h7:τ/4<=2
        ·clear*-dv mh dl pl yl p1 exterior ez e8 h2 h3 h6 h7;lia
        ·clear*-mh dl pl yl p1 exterior eb ez h2 h3 h7;lia
    ·by_cases h4:τ/4<=1
     ·clear*-ha dv tt mh fp eb h0 h1 h3 h4;lia
     ·clear*-ha tt mh dl pl yl exterior kO eb h0 h3 h4;lia
theorem iZz{h:ℤ}{l:ℕ}(level:h=4)(lev69:l=1):
 aSs ⟨441334,770828,-301500,247046,-813629,745383,406168⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv aot
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=BG 4 τ:=by unfold BG;split_ifs<;>omega
 interval_cases k
 ·have c:=iEj row dw lev69 aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iEl row dw lev69 aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iEn row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iEp row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iEr row dw lev69 aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
theorem iEk{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m)(dv:4∣τ)(lev69:l=1):
 448826*(a%2)<=440100*(8*a+20*ρ-8*τ)+779600*H-300400*a+245318*y-776808*τ+749658*max 0 (τ-4)+390940*φ+8952820:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.low (by decide)
 have base:=s.z rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<=φ:=(floor.auk (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear*-hy;split_ifs at hy<;>lia
 have yh:y<=1:=by clear*-hy;split_ifs at hy<;>lia
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have kO:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  b94 s lev69 (by clear*-base;omega) (by clear*-mh;omega) yl yh pl
 subst l
 clear floor s
 obtain⟨dl,Bk⟩:=base
 have ez:0<=max 0 (τ-4):=by clear*-ht;lia
 have eb:τ-4<=max 0 (τ-4):=by clear*-ht;lia
 generalize he:max 0 (τ-4)=ew at ez eb ⊢
 clear he
 by_cases h0:τ/4<=0
 ·clear*-ht dv mh dl pl Bk yl ez h0;lia
 ·by_cases h1:t/2<=-1
  ·clear*-ha tt mh yl h1;lia
  ·by_cases h2:ρ<=0
   ·clear*-mh dl fp hy Bk eb ez h0 h2;lia
   ·by_cases h3:a/2<=-1
    ·clear*-ha h3;lia
    ·by_cases h4:τ/4<=1
     ·clear*-dv tt dl fp yh eb h1 h2 h3 h4;lia
     ·clear*-tt mh dl Bk kO yh eb h2 h4;lia
set_option maxHeartbeats 3000000 in
theorem iEm{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m)(dv:4∣τ)(lev69:l=1)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=440100*(8*a+20*ρ-8*τ)+779600*H-300400*a+245318*y-776808*τ+749658*(if τ=8 then τ else max 0 (τ-4))+390940*φ+4475430:=by
 have e76:τ=4->a=3->H=4→ρ=0->y=1->t=4->4<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=aot.law (by unfold uiu Sk;omega)
  have v:=e.second lev69 (by decide)
  norm_num [afN,Sk,zz,XB] at v<;>omega
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.low (by decide)
 have base:=s.o rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<=φ:=(floor.auk (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear*-hy;split_ifs at hy<;>omega
 have yh:y<=1:=by clear*-hy;split_ifs at hy<;>omega
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have kO:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  b94 s lev69 (by clear*-base;omega) (by clear*-mh;omega) yl yh pl
 have pay:=s.one rfl
 have fresh:=s.fresh1 rfl
 subst l
 clear floor s
 obtain⟨dl,Bk,po,mi,_⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>omega
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>omega
 have e8:τ=8→τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:t/2<=-1
 ·clear*-ha tt mh yl h0;omega
 ·by_cases h1:a/2<=0
  ·by_cases h2:τ/4<=0
   ·by_cases h3:H<=-1
    ·by_cases h4:ρ<=-1
     ·clear*-ht dl h1 h4;omega
     ·clear*-ha dv hn mh fp yl ez h0 h2 h4;omega
    ·clear*-dv hn tt dl fp yl ez h0 h1 h2 h3;omega
   ·by_cases h3:t/2<=0
    ·by_cases h4:ρ<=0
     ·clear*-dl h1 h2 h4;omega
     ·by_cases h5:a<=0
      ·by_cases h6:ρ<=1
       ·clear*-dl h2 h5 h6;omega
       ·by_cases h7:τ/4<=1
        ·clear*-ha dv hn tt fp yh eb h0 h6 h7;omega
        ·clear*-hn tt dl kO yh eb h0 h5 h7;omega
      ·by_cases h6:τ/4<=1
       ·by_cases h7:ρ<=1
        ·clear*-dv tt hy mi h1 h2 h3 h4 h5 h6 h7;omega
        ·clear*-dv hn mh pl yl ez h5 h6 h7;omega
       ·clear*-hn mh dl kO yh eb h1 h3 h5 h6;omega
    ·by_cases h4:τ/4<=1
     ·by_cases h5:ρ<=0
      ·clear*-dl h1 h2 h5;omega
      ·by_cases h6:a/2<=-1
       ·clear*-ha h6;omega
       ·by_cases h7:a<=0
        ·clear*-kO pl Bk hy mh dv ht ha hn tt dl fp yh eb h3 h4 h6 h7;omega
        ·clear*-dv hn tt fp yh eb h3 h4 h5 h6 h7;omega
     ·clear*-hn tt dl kO yh eb h1 h3 h4;omega
  ·by_cases h2:τ/4<=1
   ·by_cases h3:t/2<=1
    ·by_cases h4:ρ<=0
     ·by_cases h5:τ/4<=0
      ·by_cases h6:a/2<=2
       ·by_cases h7:t/2<=0
        ·by_cases h8:ρ<=-2
         ·clear*-ht hn tt mh dl pl yl ez h1 h3 h4 h7 h8;omega
         ·clear*-dv hn mh pl yl ez h1 h5 h8;omega
        ·by_cases h8:a/2<=1
         ·clear*-ha ht dv hn tt dl pl hy ez h1 h3 h4 h5 h7 h8;lia
         ·by_cases h9:ρ<=-3
          ·clear*-ht hn dl pl ez h1 h3 h4 h6 h9;omega
          ·clear*-ht dv hn tt fp hy Bk ez h5 h7 h8 h9;omega
       ·by_cases h7:t/2<=0
        ·clear*-tt mh yl h6 h7;omega
        ·by_cases h8:a<=6
         ·by_cases h9:H<=-1
          ·by_cases rR:ρ<=-3
           ·clear*-ht hn dl pl ez h1 h3 h4 h8 rR;omega
           ·clear*-dv hn mh fp yl ez h5 h6 h7 rR;omega
          ·clear*-ht dv hn pl Bk yl ez h5 h6 h8 h9;omega
         ·by_cases h9:ρ<=-3
          ·clear*-ht dv tt mh Bk mi yl h3 h5 h8 h9;omega
          ·clear*-dv hn mh pl yl ez h5 h8 h9;omega
      ·by_cases h6:a/2<=1
       ·clear*-hn tt dl pl hy po ez h1 h3 h4 h5 h6;omega
       ·clear*-dv hn tt mh pl hy Bk ez h2 h3 h5 h6;omega
     ·clear*-dv hn mh pl yl ez h1 h2 h4;omega
    ·by_cases h4:τ/4<=0
     ·by_cases h5:a/2<=3
      ·clear*-ht dv hn tt fp Bk yh ez h3 h4 h5;omega
      ·by_cases h6:t/2<=2
       ·by_cases h7:ρ<=-4
        ·by_cases h8:a/2<=4
         ·clear*-ht dl Bk h7 h8;omega
         ·by_cases h9:ρ<=-5
          ·clear*-ht tt mh dl yl h6 h9;omega
          ·clear*-dv hn mh fp yl ez h4 h8 h9;omega
        ·clear*-dv hn mh fp yl ez h4 h5 h7;omega
       ·clear*-ht dv hn tt mh fp Bk yl ez h4 h6;omega
     ·by_cases h5:a/2<=1
      ·clear*-e76 dv tt dl fp pay yh ez h1 h2 h3 h4 h5 ha ht mh pl hy eb
       by_contra! bad76
       have eu:=e76 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
       omega
      ·by_cases h6:t/2<=2
       ·by_cases h7:ρ<=-1
        ·clear*-dv hn tt mh fp hy Bk ez h2 h3 h4 h6 h7;omega
        ·clear*-dv hn tt fp yh ez h2 h3 h5 h7;omega
       ·by_cases h7:a/2<=2
        ·clear*-dv hn tt dl fp yh ez h2 h6 h7;omega
        ·by_cases h8:a<=6
         ·clear*-dv hn tt dl fp yh ez h2 h6 h7 h8;omega
         ·by_cases h9:t/2<=3
          ·by_cases rR:H<=5
           ·clear*-dv hn mh pl Bk yl ez h2 h4 h6 h7 h8 rR;omega
           ·by_cases lW:ρ<=-2
            ·clear*-tt dl hy h4 h9 rR lW;omega
            ·clear*-dv hn fp yl ez h2 h8 rR lW;omega
          ·clear*-dv hn tt mh dl fp hy Bk yh ez h2 h4 h9;omega
   ·clear*-ha ht hn tt mh dl fp hy Bk kO yh eb h2;omega
set_option maxHeartbeats 3000000 in
theorem iEo{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(dv:4∣τ)(lev69:l=1):
 448826*(a%2)<=440100*(8*a+20*ρ-8*τ)+779600*H-300400*a+245318*y-776808*τ+749658*(if τ=8 then τ else max 0 (τ-4))+390940*φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.d rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<=φ:=(floor.auk (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear*-hy;split_ifs at hy<;>lia
 have yh:y<=1:=by clear*-hy;split_ifs at hy<;>lia
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have kO:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  b94 s lev69 (by clear*-base;omega) (by clear*-mh;omega) yl yh pl
 have pay:=s.two rfl
 have sharp:=s.umi
 have fresh:=s.fresh rfl
 subst l
 clear floor s
 obtain⟨dl,Bk,po,mi,_,no4⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>lia
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>lia
 have e8:τ=8→τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2<=-1
 ·clear*-ha h0;lia
 ·by_cases h1:t/2<=-1
  ·clear*-ha tt mh yl h1;lia
  ·by_cases h2:τ/4<=0
   ·by_cases h3:a<=0
    ·clear*-dv hn tt mh dl fp yl ez h0 h1 h2 h3;lia
    ·by_cases h4:t/2<=0
     ·by_cases h5:ρ<=-1
      ·clear*-ht tt mh dl yl h4 h5;lia
      ·clear*-dv hn mh pl yl ez h2 h3 h5;lia
     ·by_cases h5:a/2<=2
      ·clear*-ht dv hn tt mh fp Bk yl ez h2 h4 h5;lia
      ·clear*-ht dv hn mh fp Bk yl ez h2 h5;lia
   ·by_cases h3:t/2<=1
    ·by_cases h4:t/2<=0
     ·by_cases h5:ρ<=1
      ·clear*-tt mh dl hy h2 h4 h5;lia
      ·by_cases h6:τ/4<=1
       ·clear*-ha dv hn tt mh fp yl eb h0 h1 h5 h6;lia
       ·clear*-hn tt mh dl sharp kO yh eb h0 h4 h6;lia
     ·by_cases h5:τ/4<=1
      ·by_cases h6:ρ<=1
       ·by_cases h7:a/2<=0
        ·clear*-dl h2 h6 h7;lia
        ·by_cases h8:t<=2
         ·clear*-tt mh hy sharp h2 h6 h8;lia
         ·by_cases h9:a<=2
          ·by_cases rR:ρ<=0
           ·clear*-dl h2 h9 rR;lia
           ·clear*-dv hn tt fp yh eb h4 h5 h7 h8 rR;lia
          ·clear*-hn tt mh fp hy sharp yh eb ez h2 h3 h4 h5 h7 h8 h9;lia
       ·clear*-ha dv hn tt fp yh eb h0 h4 h5 h6;lia
      ·clear*-hn tt mh dl sharp kO yh eb ez h2 h3 h4 h5;lia
    ·by_cases h4:τ/4<=1
     ·by_cases h5:t/2<=3
      ·by_cases h6:a/2<=2
       ·by_cases h7:t/2<=2
        ·by_cases h8:a/2<=0
         ·clear*-kO pl Bk hy mh dv ht ha hn tt dl fp yh eb h3 h4 h8;lia
         ·by_cases h9:ρ<=0
          ·by_cases rR:a/2<=1
           ·clear*-dl h2 h9 rR;lia
           ·by_cases lW:a<=4
            ·clear*-dl no4 h2 h4 h9 rR lW;lia
            ·clear*-ha hn tt mh fp sharp yl yh eb ez h2 h3 h4 h7 h9 rR lW;lia
          ·clear*-dv hn tt fp yh eb h3 h4 h8 h9;lia
        ·by_cases h8:a<=4
         ·clear*-kO pl Bk hy mh dv ht ha hn tt dl fp yh eb h4 h7 h8;lia
         ·by_cases h9:ρ<=-1
          ·clear*-dl h2 h6 h9;lia
          ·clear*-dv hn tt fp yh eb h4 h7 h8 h9;lia
       ·clear*-hn tt mh fp hy sharp yh eb ez h2 h3 h4 h5 h6;lia
      ·clear*-hn tt mh dl fp hy sharp yh eb ez h2 h4 h5;lia
     ·clear*-hn tt mh dl pl hy sharp kO yh eb ez h2 h3 h4;lia
theorem iEq{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(dv:4∣τ)(lev69:l=1):
 448826*(a%2)<=440100*(8*a+20*ρ-8*τ)+779600*H-300400*a+245318*y-776808*τ+749658*max 0 (τ-4)+390940*φ-4446075:=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have adL:=f.az j.1
 have fs70:=f.s lev69
 obtain⟨pl,par⟩:=f.auk jl
 subst a
 by_cases h0:τ=0
 ·subst τ;lia
 have yp:y=1:=hy.trans (if_pos (by omega))
 by_cases he:τ=4
 · by_cases ed:8*1+20*ρ-8*τ=16
   ·have nz:=tr he ed;lia
   lia
 by_cases he8:τ=8
 ·subst τ;lia
 have qG:12<=τ:=by lia
 by_cases EV:24<=τ
 · have kO:=u2z s j (by omega) mh (by omega) (by omega) pl (by omega)
   rw[max_eq_right (by omega)]
   clear*-kO yp tt d EV mh
   lia
 rcases(show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl<;>first | lia | lia
set_option maxHeartbeats 3000000 in
theorem iEs{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(dv:4∣τ)(lev69:l=1)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=440100*(8*a+20*ρ-8*τ)+779600*H-300400*a+245318*y-776808*τ+749658*(if τ=8 then τ else max 0 (τ-4))+390940*φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.out rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<=φ:=(floor.auk (by subst l;decide)).1
 have yl:=base.1.1
 have yh:=base.1.2
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have kO:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  b94 s lev69 (by clear*-base;omega) (by clear*-mh;omega) yl yh pl
 have ex0:=(s.extra rfl).2.2.1
 have axe:=s.lI rfl
 have noFour:=s.fqY
 have exterior:=s.uuO
 have gain8:=s.boost63 rfl lev69
 subst l
 clear floor s
 obtain⟨_,p1,dl,p2,p3,p4,_,p6,p7⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>lia
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>lia
 have e8:τ=8→τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2<=-1
 ·clear*-ha h0;lia
 ·by_cases h1:t/2<=-1
  ·clear*-ha tt mh yl h1;lia
  ·by_cases h2:τ/4<=0
   ·by_cases h3:a<=0
    ·clear*-dv tt mh dl fp yl ez h0 h1 h2 h3;lia
    ·by_cases h4:t/2<=0
     ·by_cases h5:a/2<=0
      ·by_cases h6:H<=0
       ·by_cases h7:ρ<=-1
        ·clear*-ht dl h5 h7;lia
        ·clear*-dv mh fp yl ez h0 h1 h2 h3 h7;lia
       ·clear*-ht dv pl yl p2 ez h2 h3 h5 h6;lia
      ·by_cases h6:ρ<=-1
       ·clear*-ht tt mh dl yl h4 h6;lia
       ·clear*-dv mh pl yl ez h2 h5 h6;lia
     ·by_cases h5:a/2<=0
      ·clear*-dv tt dl fp yh ez h2 h4 h5;lia
      ·by_cases h6:t/2<=1
       ·by_cases h7:H<=0
        ·by_cases h8:ρ<=-2
         ·by_cases h9:a/2<=2
          ·clear*-ht tt mh p3 h6 h7 h8 h9;lia
          ·clear*-dv tt mh fp p3 ez h2 h4 h6 h7 h9;lia
         ·clear*-dv tt fp yh ez h2 h4 h5 h7 h8;lia
        ·clear*-ht dv dl fp yl yh exterior ez h2 h3 h4 h5 h6 h7;lia
       ·by_cases h7:a/2<=3
        ·by_cases h8:ρ<=-3
         ·clear*-ht dl h7 h8;lia
         ·clear*-ht dv tt dl fp yh p3 ez h2 h3 h5 h6 h8;lia
        ·by_cases h8:t/2<=2
         ·by_cases h9:ρ<=-4
          ·clear*-ht tt mh dl yl ex0 h3 h8 h9;lia
          ·by_cases rR:ρ<=-3
           ·by_cases lW:a<=8
            ·clear*-ht tt mh yl yh exterior ez h6 h7 h8 rR lW;lia
            ·clear*-dv mh pl yl ez h2 h7 h9 lW;lia
           ·clear*-dv mh pl yl ez h2 h7 rR;lia
         ·by_cases h9:a/2<=5
          ·clear*-dv tt mh dl fp yl yh p3 ez h2 h7 h8 h9;lia
          ·by_cases rR:t/2<=3
           ·by_cases lW:ρ<=-5
            ·clear*-ht tt mh pl yl yh exterior ez h2 h6 h7 h9 rR lW;lia
            ·clear*-dv mh pl yl ez h2 h9 lW;lia
           ·clear*-ht tt mh dl fp yl yh exterior ez h2 h3 h6 h7 h9 rR;lia
   ·by_cases h3:ρ<=1
    ·by_cases h4:t/2<=0
     ·clear*-tt mh yl exterior h2 h3 h4;lia
     ·by_cases h5:a/2<=1
      ·by_cases h6:ρ<=0
       ·clear*-dl h2 h5 h6;lia
       ·by_cases h7:a/2<=0
        ·clear*-dl h2 h3 h7;lia
        ·by_cases h8:a<=2
         ·by_cases h9:t/2<=1
          ·by_cases rR:H<=2
           ·by_cases lW:τ/4<=1
            ·clear*-dv tt p1 noFour h2 h3 h4 h6 h7 h8 rR lW;exfalso;apply noFour<;>lia
            ·clear*-dl h3 h8 lW;lia
           ·by_cases lW:τ/4<=1
            ·clear*-dv tt fp yl eb h4 h6 h7 rR lW;lia
            ·clear*-dl h3 h8 lW;lia
          ·clear*-ha ht dv hn tt mh pl yl yh az fp kO ex0 axe p1 dl p2 p3 p4 p6 p7 ez eb e8 h3 h7 h8 h9;lia
         ·by_cases h9:τ/4<=1
          ·clear*-dv tt fp yh eb h4 h6 h7 h8 h9;lia
          ·clear*-dl h3 h5 h9;lia
      ·by_cases h6:τ/4<=1
       ·by_cases h7:t/2<=2
        ·by_cases h8:ρ<=0
         ·by_cases h9:H<=4
          ·by_cases rR:a<=4
           ·have bQv:τ=4->a=4→ρ=0->H=4->4<=φ:=by
             intro rfl rfl rfl rfl
             have ny:=p1 (by decide)
             have tv:t=4:=by clear*-ny tt;omega
             subst y t
             have q:=aot.law (by unfold uiu Sk;omega)
             have h:=q.second rfl (by decide)
             norm_num [Sk,zz] at h
             omega
            clear*-dl yl p4 bQv eb h2 h5 h6 h8 h9 rR;lia
           ·by_cases lW:t/2<=1
            ·clear*-tt mh yl exterior ez h2 h3 h4 h8 lW;lia
            ·by_cases qG:ρ<=-1
             ·clear*-tt mh yl exterior ez h2 h3 h7 qG;lia
             ·clear*-dv tt fp yh ez h6 rR lW qG;lia
          ·by_cases rR:ρ<=-1
           ·clear*-tt dl yl h2 h7 h9 rR;lia
           ·by_cases lW:t/2<=1
            ·clear*-tt dl yl h2 h8 h9 lW;lia
            ·by_cases qG:H<=5
             ·by_cases DW:t<=4
              ·clear*-tt dl yl h2 h8 h9 DW;lia
              ·clear*-dv tt fp p1 ez h2 h5 h6 rR lW qG DW;lia
             ·clear*-dv tt yl p7 h2 h5 h6 h7 h8 rR qG;lia
         ·clear*-dv tt fp yh ez h4 h5 h6 h8;lia
        ·by_cases h8:a/2<=2
         ·clear*-dv tt dl fp p1 ez h2 h6 h7 h8;lia
         ·by_cases h9:t/2<=3
          ·by_cases rR:a/2<=3
           ·by_cases lW:a<=6
            ·by_cases qG:ρ<=-1
             ·clear*-dl h2 lW qG;lia
             ·clear*-dv tt fp yh ez h6 h7 h8 qG;lia
            ·by_cases qG:ρ<=-2
             ·clear*-dl h2 rR qG;lia
             ·clear*-dv tt fp yl p1 p3 ez h2 h6 h7 rR lW qG;lia
           ·clear*-dv tt mh fp yl exterior ez h2 h3 h6 h7 h9 rR;lia
          ·clear*-dv tt mh dl fp yl yh exterior ez h2 h6 h9;lia
       ·by_cases h7:τ/4<=2
        ·clear*-dv mh dl pl yl p1 exterior ez e8 h2 h3 h6 h7;lia
        ·clear*-mh dl pl yl p1 exterior eb ez h2 h3 h7;lia
    ·by_cases h4:τ/4<=1
     ·clear*-ha dv tt mh fp eb h0 h1 h3 h4;lia
     ·clear*-ha tt mh dl pl yl exterior kO eb h0 h3 h4;lia
theorem iZA{h:ℤ}{l:ℕ}(level:h=4)(lev69:l=1):
 aSs ⟨440100,779600,-300400,245318,-776808,749658,390940⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv aot
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=BG 4 τ:=by unfold BG;split_ifs<;>omega
 interval_cases k
 ·have c:=iEk row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iEm row dw lev69 aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iEo row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iEq row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iEs row dw lev69 aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
theorem jar{W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ}{l:ℕ}
 (b:Pl W A R H Y₀ S U C B)
 (invoice:∀ (p:KP)(r:tK),aSs p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4)(lev69:l=1)(infty:A+4*R<=W-4):
 a9z W n0 n1 v den E i m:=by
 apply a9z.pair
 · have data:=invoice _ _ (iZz level lev69)
   obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold tK.paid;simp only[tK.total,KP.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 · have data:=invoice _ _ (iZA level lev69)
   obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold tK.paid;simp only[tK.total,KP.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
end ProofsBeta9bOne69
section ProofsBeta9bTwo69
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem ljY{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m)(dv:4∣τ)(lev69:l=2)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=413431*(8*a+20*ρ-8*τ)+965485*H-272933*a+145639*y-1036604*τ+1414457*max 0 (τ-4)+8952820:=by
 have e76:τ=4->a=0->H= -1→ρ=1->y=1->t=0->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=aot.law (by unfold uiu Sk;omega)
  have v:=(e.Xd (by omega)).1 (by decide)
  norm_num [afN,Sk,zz,XB] at v<;>lia
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain⟨d,Bk⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain⟨pl,par⟩:=f.auk jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain⟨z,hz⟩:2∣ρ-1:=by clear*-de0;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear*-de0;lia
   by_cases hτ:τ=0
   ·subst τ;lia
   have yp:y=1:=hy.trans (if_pos (by omega))
   have pol0:=s.uv5 (by decide) (by omega)
   norm_num [ubQ.uhx,ubQ.ufX] at pol0
   have ap:a%2=0:=by have:=f.az j.1;lia
   by_cases z76:τ=4
   · by_contra! no
     refine e76 z76 ?_ ?_ ?_ yp ?_<;>clear e76<;>lia
   lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain⟨z,hz⟩:2∣ρ:=by clear*-de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear*-de1;lia
   subst a;lia
 have EV:-4<=8*a+20*ρ-8*τ:=by clear*-d de0 de1;lia
 clear*-EV ha ht mh hy Bk pl;lia
theorem ljZ{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m)(dv:4∣τ)(lev69:l=2):
 448826*(a%2)<=413431*(8*a+20*ρ-8*τ)+965485*H-272933*a+145639*y-1036604*τ+1414457*(if τ=8 then τ else max 0 (τ-4))+4475430+239696*i:=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain⟨d,Bk,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 obtain⟨pl,par⟩:=f.auk jl
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   · subst τ;obtain⟨z,hz⟩:2∣ρ:=by clear*-hn pay de1;lia
     subst ρ;have ea:a=4-5*z-1:=by clear*-hn pay de1;lia
     subst a;clear*-hn pay ha tt hpos hh dv pl par hy;lia
   have hi:8<=τ:=by clear*-hn pay ht dv hpos small;lia
   have b:=s.afX (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain⟨z,hz⟩:2∣ρ:=by clear*-hn pay de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear*-hn pay de1;lia
   subst a
   subst l
   have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
   have bpar:=b.par (by decide);have b2:=b.second rfl;unfold XB at b2
   clear*-hn pay ha hi tt hh dv faz fsz fr bpar b2;omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain⟨z,hz⟩:2∣ρ-1:=by clear*-hn pay de2;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear*-hn pay de2;lia
   subst a;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.az j.1
   clear*-hn pay ha ht tt mh dv pl hy Bk f1 de2 fresh az par
   by_cases small:τ=4
   ·subst τ;lia
   by_cases aaD:τ=8
   ·subst τ;lia
   lia
 by_cases de3:8*a+20*ρ-8*τ=0
 · rw[de3];obtain⟨z,hz⟩:2∣ρ:=by clear*-hn pay de3;lia
   subst ρ;have ea:a=τ-5*z:=by clear*-hn pay de3;lia
   subst a;by_cases hτ:τ<=8;· rcases(show τ=0\/τ=4\/τ=8 by omega) with rfl|rfl|rfl<;>lia
   lia
 have EV:4<=8*a+20*ρ-8*τ:=by clear*-hn pay d de1 de2 de3;lia
 clear*-hn pay EV ha ht mh hy Bk pl;lia
theorem lj0{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(dv:4∣τ)(lev69:l=2):
 448826*(a%2)<=413431*(8*a+20*ρ-8*τ)+965485*H-272933*a+145639*y-1036604*τ+1414457*(if τ=8 then τ else max 0 (τ-4))+239696*i:=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain⟨d,Bk,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (jl.trans (by decide))
 obtain⟨pl,par⟩:=f.auk jl
 by_cases de3:8*a+20*ρ-8*τ=0
 · rw[de3]
   by_cases hτ0:τ=0
   ·subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;lia
   by_cases hτ4:τ=4
   · subst τ;obtain⟨z,hz⟩:2∣ρ:=by clear*-hn pay de3;lia
     subst ρ;have ea:a=4-5*z:=by clear*-hn pay de3;lia
     subst a;have:=pos de3;have:=no4 de3 rfl;lia
   have hi:8<=τ:=by clear*-hn pay ht dv hτ0 hτ4;lia
   have b:=s.afX (by omega) hi (Or.inr ⟨rfl,de3⟩)
   have hgt:0<τ:=by lia
   rw[ite_eq_left hgt] at hy;subst y
   have hpos:a+1<=H:=(pos de3).1 hgt
   obtain⟨z,hz⟩:2∣ρ:=by clear*-hn pay de3;lia
   subst ρ;have ea:a=τ-5*z:=by clear*-hn pay de3;lia
   subst a
   subst l
   have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
   have bpar:=b.par (by decide);have b2:=b.second rfl;unfold XB at b2
   clear*-hn pay ha hi tt hpos dv faz fsz fr bpar b2;lia
 by_cases de4:8*a+20*ρ-8*τ=4
 · rw[de4];obtain⟨z,hz⟩:2∣ρ-1:=by clear*-hn pay de4;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear*-hn pay de4;lia
   subst a
   by_cases hτ0:τ=0
   ·subst τ;simp at hy;subst y;lia
   have small:=s.umi (by omega)
   have bound:τ-5*z-2+1<=H:=by clear*-hn pay small ha ht mh dv hτ0 tt hy;lia
   have az:=f.az j.1
   have hiFee:=u2z s j (by omega) mh (by split_ifs at hy<;>omega) (by split_ifs at hy<;>omega) pl
   clear*-hn pay bound ht ha dv hτ0 hy pl az par tt hiFee
   by_cases h4:τ=4
   ·subst τ;lia
   have hi:8<=τ:=by lia
   have hy1:y=1:=hy.trans (if_pos (by omega))
   by_cases h8:τ=8
   ·rw[if_pos h8];lia
   have qG:12<=τ:=by lia
   have kO:=hiFee (by omega)
   clear*-hn pay bound qG ha hy1 kO tt
   rw[ite_eq_right (by omega),max_eq_right (by omega)]
   lia
 by_cases de5:8*a+20*ρ-8*τ=8
 · rw[de5]
   by_cases zero:τ=0
   · have aa:a<=8:=(Bk.resolve_right (by omega)).2.trans de5.le
     subst τ;lia
   have node:=s.umi (by omega)
   have hy1:y=1:=hy.trans (if_pos (by omega))
   have lower:4<=τ:=by lia
   have ah:a<=H+1:=by lia
   by_cases h4:τ=4
   · have hH:1<=H:=by
       by_contra! he
       have a1:a=1:=by lia
       clear*-hn pay de5 h4 a1
       first | lia | lia
     lia
   have hi:8<=τ:=by lia
   split_ifs<;>lia
 by_cases de6:8*a+20*ρ-8*τ=12
 · rw[de6]
   have cases70:=dgM s dv de6
   clear*-hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   ·norm_num;lia
   rw[max_eq_right (by omega)]
   lia
 have EV:16<=8*a+20*ρ-8*τ:=by clear*-hn pay d de3 de4 de5 de6;lia
 have sharp:=s.umi
 clear*-hn pay EV ha ht mh hy Bk pl tt dv sharp
 by_cases hp:τ=0<;>lia
theorem lj1{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(dv:4∣τ)(lev69:l=2)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=413431*(8*a+20*ρ-8*τ)+965485*H-272933*a+145639*y-1036604*τ+1414457*max 0 (τ-4)-4446075:=by
 have parity77:τ=4->a=1->H=2→ρ=2->y=1->t=2->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=aot.law (by unfold uiu Sk;omega)
  have v:=(e.Xd (by omega)).1 (by decide)
  norm_num [zz,XB] at v
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain⟨pl,par⟩:=f.auk jl
 subst a
 by_cases h0:τ=0
 ·subst τ;lia
 have yp:y=1:=hy.trans (if_pos (by omega))
 by_cases he:τ=4
 · by_cases ed:8*1+20*ρ-8*τ=16
   ·have nz:=tr he ed;lia
   lia
 by_cases he8:τ=8
 ·subst τ;lia
 have qG:12<=τ:=by lia
 by_cases EV:24<=τ
 · have kO:=u2z s j (by omega) mh (by omega) (by omega) pl (by omega)
   rw[max_eq_right (by omega)]
   clear*-kO yp tt d EV mh
   lia
 rcases(show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl<;>first | lia | lia
theorem lj2{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(dv:4∣τ)(lev69:l=2)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=413431*(8*a+20*ρ-8*τ)+965485*H-272933*a+145639*y-1036604*τ+1414457*(if τ=8 then τ else max 0 (τ-4)):=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain⟨⟨yl,yh⟩,yu,d,do0,Bk,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.uuO
 have exclusion (hτ:τ=4)(ha:a=4)(hr:ρ=0)(hh:H=4):False:=
  (s.lI rfl hτ ha hr hh jl).2 lev69
 have axe:=s.lI rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.az j.1
 obtain⟨pl,par⟩:=f.auk jl
 by_cases de3:8*a+20*ρ-8*τ=0
 · rw[de3]
   by_cases hi:12<=τ
   · have eq:=yu (by omega)
     have ah:=(pos (by omega) de3).1
     have law:=s.aoP (by omega) (by omega)
     have EV:12<=τ:=hi
     by_cases e:8<=H
     · clear*-EV ah e pl eq ha
       first | lia | lia
     have even:a%2=0:=by have oh:=(pos (by omega) de3).2;lia
     have hh:0<=ρ:=by lia
     have neg:a+y+ρ-2*τ<0:=by lia
     have ht0:0<=t:=by lia
     have jS:a=0->13<=τ:=by intro h0;lia
     have bp:0<=Sk a ρ τ y t:=by
       unfold Sk
       clear*-ha tt hh eq mh EV
       first | lia | lia
     have bound:2*τ-a-ρ-t-4<=4*φ:=by
       have kO:=law.two lev69
       unfold afN XB at kO
       clear*-EV ah e eq ha de3 tt bp kO ht0
       first | lia | lia
     rw[even]
     rw[ite_eq_right (by omega),max_eq_right (by omega)]
     clear*-EV ah jS eq ha de3 tt bound dv law j bp neg even lev69
     by_cases zero:a=0
     ·have hi20:20<=τ:=by lia
      clear*-EV ah eq ha de3 tt bound hi20 zero
      first | lia | lia
     by_cases sml:a=2/\τ=12
     ·have kO:=law.two lev69
      unfold afN XB at kO
      clear*-kO bp sml de3 tt eq ah
      first | lia | lia
     have split:20<=τ\/τ=16\/τ=12:=by omega
     rcases split with hi|rfl|rfl
     ·clear*-hi ah eq ha de3 tt bound;lia
     ·have p:6<=a:=by lia
      clear*-p ah eq de3 tt bound;lia
     ·have p:7<=a:=by lia
      clear*-p ah eq de3 tt bound;lia
   obtain⟨z,hz⟩:2∣ρ:=by clear*-de3;lia
   subst ρ
   have ea:a=τ-5*z:=by clear*-de3;lia
   subst a
   grind -ring
 by_cases de4:8*a+20*ρ-8*τ=4
 · rw[de4]
   obtain⟨z,hz⟩:2∣ρ-1:=by clear*-de4;lia
   have rr:ρ=2*z+1:=by lia
   clear hz
   subst ρ
   have ea:a=τ-5*z-2:=by clear*-de4;lia
   subst a
   have ff:=u2z s j (by omega) mh yl yh pl
   by_cases large:12<=τ
   ·have kO:=ff (by omega)
    have y0:=yu (by omega)
    rw[ite_eq_right (by omega),max_eq_right (by omega)]
    clear*-kO tt mh ha large y0 Bk az dv
    first | lia | lia
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ=8
 · rw[de5];obtain⟨z,hz⟩:2∣ρ:=by clear*-de5;lia
   subst ρ;have ea:a=τ-5*z+1:=by clear*-de5;lia
   have ex76:τ=4->a=0->H=0->z=1->y=0->t=0->False:=by
    intro rfl rfl rfl rfl rfl rfl
    have e:=aot.law (by unfold uiu Sk;omega)
    have jR:=(e.Xd (by omega)).1 (by decide)
    norm_num [zz,XB] at jR
   clear*-dv ht ha mh yl yh pl tt az yu ea ex76 Bk
   by_cases ce7:τ=4
   · by_contra! bad76
     refine ex76 ce7 ?_ ?_ ?_ ?_ ?_<;>clear ex76<;>lia
   lia
 by_cases de6:8*a+20*ρ-8*τ=12
 · rw[de6];obtain⟨z,hz⟩:2∣ρ-1:=by clear*-de6;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear*-de6;lia
   rw [de6] at Bk
   have ff:=u2z s j (by omega) mh yl yh pl
   clear*-ea mh yl yh pl dv yu ht ha Bk az tt par ff
   by_cases nullOrder:τ=0
   ·subst τ;lia
   have y0:=yu (by omega);subst y
   by_cases a4M:τ=4
   ·subst τ;lia
   have large:8<=τ:=by lia
   have kO:=ff large
   by_cases aaD:τ=8
   ·rw[ite_eq_left aaD];lia
   rw[ite_eq_right aaD,max_eq_right (by omega)]
   have very:12<=τ:=by lia
   have support:a<=12+H:=by omega
   clear*-kO tt mh ha very support ea pl dv
   by_cases HZ:24<=τ
   ·lia
   rcases(show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl<;>
    by_cases SK:4<=H<;>try first | lia | lia
   all_goals have zl:-2<=z:=by lia
   all_goals have zu:z<=4:=by lia
   all_goals interval_cases z<;>lia
 have EV:16<=8*a+20*ρ-8*τ:=by clear*-d de3 de4 de5 de6;lia
 clear*-EV ha ht mh yl yh yu Bk pl tt dv az exterior
 by_cases e:τ=4
 ·subst τ;lia
 by_cases hp:τ=0
 ·subst τ;lia
 have h8:8<=τ:=by lia
 lia
theorem llv{h:ℤ}{l:ℕ}(level:h=4)(lev69:l=2):
 aSs ⟨413431,965485,-272933,145639,-1036604,1414457,0⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv aot
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=BG 4 τ:=by unfold BG;split_ifs<;>omega
 interval_cases k
 ·have c:=ljY row dw lev69 aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=ljZ row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=lj0 row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=lj1 row dw lev69 aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=lj2 row dw lev69 aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
theorem mah{W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ}{l:ℕ}
 (b:Pl W A R H Y₀ S U C B)
 (invoice:∀ (p:KP)(r:tK),aSs p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4)(lev69:l=2)(infty:A+4*R<=W-4):
 tK.paid un9 4344041 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (llv level lev69)
 obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold tK.paid;simp only[tK.total,KP.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
theorem lj3{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m)(dv:4∣τ)(lev69:l=2)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=404876*(8*a+20*ρ-8*τ)+1026508*H-265516*a+135495*y-1056896*τ+1446846*max 0 (τ-4)+8952820:=by
 have e76:τ=4->a=0->H= -1→ρ=1->y=1->t=0->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=aot.law (by unfold uiu Sk;omega)
  have v:=(e.Xd (by omega)).1 (by decide)
  norm_num [afN,Sk,zz,XB] at v<;>lia
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain⟨d,Bk⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain⟨pl,par⟩:=f.auk jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain⟨z,hz⟩:2∣ρ-1:=by clear*-de0;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear*-de0;lia
   by_cases hτ:τ=0
   ·subst τ;lia
   have yp:y=1:=hy.trans (if_pos (by omega))
   have pol0:=s.uv5 (by decide) (by omega)
   norm_num [ubQ.uhx,ubQ.ufX] at pol0
   have ap:a%2=0:=by have:=f.az j.1;lia
   by_cases z76:τ=4
   · by_contra! no
     refine e76 z76 ?_ ?_ ?_ yp ?_<;>clear e76<;>lia
   lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain⟨z,hz⟩:2∣ρ:=by clear*-de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear*-de1;lia
   subst a;lia
 have EV:-4<=8*a+20*ρ-8*τ:=by clear*-d de0 de1;lia
 clear*-EV ha ht mh hy Bk pl;lia
theorem lj4{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m)(dv:4∣τ)(lev69:l=2):
 448826*(a%2)<=404876*(8*a+20*ρ-8*τ)+1026508*H-265516*a+135495*y-1056896*τ+1446846*(if τ=8 then τ else max 0 (τ-4))+4475430+0*i:=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain⟨d,Bk,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 obtain⟨pl,par⟩:=f.auk jl
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   · subst τ;obtain⟨z,hz⟩:2∣ρ:=by clear*-hn pay de1;lia
     subst ρ;have ea:a=4-5*z-1:=by clear*-hn pay de1;lia
     subst a;clear*-hn pay ha tt hpos hh dv pl par hy;lia
   have hi:8<=τ:=by clear*-hn pay ht dv hpos small;lia
   have b:=s.afX (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain⟨z,hz⟩:2∣ρ:=by clear*-hn pay de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear*-hn pay de1;lia
   subst a
   subst l
   have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
   have bpar:=b.par (by decide);have b2:=b.second rfl;unfold XB at b2
   clear*-hn pay ha hi tt hh dv faz fsz fr bpar b2;lia
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain⟨z,hz⟩:2∣ρ-1:=by clear*-hn pay de2;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear*-hn pay de2;lia
   subst a;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.az j.1
   clear*-hn pay ha ht tt mh dv pl hy Bk f1 de2 fresh az par
   by_cases small:τ=4
   ·subst τ;lia
   by_cases aaD:τ=8
   ·subst τ;lia
   lia
 by_cases de3:8*a+20*ρ-8*τ=0
 · rw[de3];obtain⟨z,hz⟩:2∣ρ:=by clear*-hn pay de3;lia
   subst ρ;have ea:a=τ-5*z:=by clear*-hn pay de3;lia
   subst a;lia
 have EV:4<=8*a+20*ρ-8*τ:=by clear*-hn pay d de1 de2 de3;lia
 clear*-hn pay EV ha ht mh hy Bk pl;lia
theorem lj5{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(dv:4∣τ)(lev69:l=2):
 448826*(a%2)<=404876*(8*a+20*ρ-8*τ)+1026508*H-265516*a+135495*y-1056896*τ+1446846*(if τ=8 then τ else max 0 (τ-4))+0*i:=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain⟨d,Bk,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (jl.trans (by decide))
 obtain⟨pl,par⟩:=f.auk jl
 by_cases de3:8*a+20*ρ-8*τ=0
 · rw[de3]
   by_cases hτ0:τ=0
   ·subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;lia
   by_cases hτ4:τ=4
   · subst τ;obtain⟨z,hz⟩:2∣ρ:=by clear*-hn pay de3;lia
     subst ρ;have ea:a=4-5*z:=by clear*-hn pay de3;lia
     subst a;have:=pos de3;have:=no4 de3 rfl;lia
   have hi:8<=τ:=by clear*-hn pay ht dv hτ0 hτ4;lia
   have b:=s.afX (by omega) hi (Or.inr ⟨rfl,de3⟩)
   have hgt:0<τ:=by lia
   rw[ite_eq_left hgt] at hy;subst y
   have hpos:a+1<=H:=(pos de3).1 hgt
   obtain⟨z,hz⟩:2∣ρ:=by clear*-hn pay de3;lia
   subst ρ;have ea:a=τ-5*z:=by clear*-hn pay de3;lia
   subst a
   subst l
   have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
   have bpar:=b.par (by decide);have b2:=b.second rfl;unfold XB at b2
   clear*-hn pay ha hi tt hpos dv faz fsz fr bpar b2;lia
 by_cases de4:8*a+20*ρ-8*τ=4
 · rw[de4];obtain⟨z,hz⟩:2∣ρ-1:=by clear*-hn pay de4;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear*-hn pay de4;lia
   subst a
   by_cases hτ0:τ=0
   ·subst τ;simp at hy;subst y;lia
   have small:=s.umi (by omega)
   have bound:τ-5*z-2+1<=H:=by clear*-hn pay small ha ht mh dv hτ0 tt hy;lia
   have az:=f.az j.1
   have hiFee:=u2z s j (by omega) mh (by split_ifs at hy<;>omega) (by split_ifs at hy<;>omega) pl
   clear*-hn pay bound ht ha dv hτ0 hy pl az par tt hiFee
   by_cases h4:τ=4
   ·subst τ;lia
   have hi:8<=τ:=by lia
   have hy1:y=1:=hy.trans (if_pos (by omega))
   by_cases h8:τ=8
   ·rw[if_pos h8];lia
   have qG:12<=τ:=by lia
   have kO:=hiFee (by omega)
   clear*-hn pay bound qG ha hy1 kO tt
   rw[ite_eq_right (by omega),max_eq_right (by omega)]
   lia
 by_cases de5:8*a+20*ρ-8*τ=8
 · rw[de5]
   by_cases zero:τ=0
   · have aa:a<=8:=(Bk.resolve_right (by omega)).2.trans de5.le
     subst τ;lia
   have node:=s.umi (by omega)
   have hy1:y=1:=hy.trans (if_pos (by omega))
   have lower:4<=τ:=by lia
   have ah:a<=H+1:=by lia
   by_cases h4:τ=4
   · have hH:1<=H:=by
       by_contra! he
       have a1:a=1:=by lia
       clear*-hn pay de5 h4 a1
       first | lia | lia
     lia
   have hi:8<=τ:=by lia
   split_ifs<;>lia
 by_cases de6:8*a+20*ρ-8*τ=12
 · rw[de6]
   have cases70:=dgM s dv de6
   clear*-hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   ·norm_num;lia
   rw[max_eq_right (by omega)]
   lia
 have EV:16<=8*a+20*ρ-8*τ:=by clear*-hn pay d de3 de4 de5 de6;lia
 have sharp:=s.umi
 clear*-hn pay EV ha ht mh hy Bk pl tt dv sharp
 by_cases hp:τ=0<;>lia
theorem lj6{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(dv:4∣τ)(lev69:l=2)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=404876*(8*a+20*ρ-8*τ)+1026508*H-265516*a+135495*y-1056896*τ+1446846*max 0 (τ-4)-4446075:=by
 have parity77:τ=4->a=1->H=2→ρ=2->y=1->t=2->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=aot.law (by unfold uiu Sk;omega)
  have v:=(e.Xd (by omega)).1 (by decide)
  norm_num [zz,XB] at v
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain⟨pl,par⟩:=f.auk jl
 subst a
 by_cases h0:τ=0
 ·subst τ;lia
 have yp:y=1:=hy.trans (if_pos (by omega))
 by_cases he:τ=4
 · by_cases ed:8*1+20*ρ-8*τ=16
   ·have nz:=tr he ed;lia
   lia
 by_cases he8:τ=8
 ·subst τ;lia
 have qG:12<=τ:=by lia
 by_cases EV:24<=τ
 · have kO:=u2z s j (by omega) mh (by omega) (by omega) pl (by omega)
   rw[max_eq_right (by omega)]
   clear*-kO yp tt d EV mh
   lia
 rcases(show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl<;>first | lia | lia
theorem lj7{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(dv:4∣τ)(lev69:l=2)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=404876*(8*a+20*ρ-8*τ)+1026508*H-265516*a+135495*y-1056896*τ+1446846*(if τ=8 then τ else max 0 (τ-4)):=by
 have parity77:τ=4->a=0->H=0→ρ=2->y=0->t=0->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=aot.law (by unfold uiu Sk;omega)
  have v:=(e.Xd (by omega)).1 (by decide)
  norm_num [zz,XB] at v
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain⟨⟨yl,yh⟩,yu,d,do0,Bk,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.uuO
 have exclusion (hτ:τ=4)(ha:a=4)(hr:ρ=0)(hh:H=4):False:=
  (s.lI rfl hτ ha hr hh jl).2 lev69
 have axe:=s.lI rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.az j.1
 obtain⟨pl,par⟩:=f.auk jl
 by_cases de3:8*a+20*ρ-8*τ=0
 · rw[de3]
   by_cases hi:12<=τ
   · have eq:=yu (by omega)
     have ah:=(pos (by omega) de3).1
     have law:=s.aoP (by omega) (by omega)
     have EV:12<=τ:=hi
     by_cases e:8<=H
     · clear*-EV ah e pl eq ha
       first | lia | lia
     have even:a%2=0:=by have oh:=(pos (by omega) de3).2;lia
     have hh:0<=ρ:=by lia
     have neg:a+y+ρ-2*τ<0:=by lia
     have ht0:0<=t:=by lia
     have jS:a=0->13<=τ:=by intro h0;lia
     have bp:0<=Sk a ρ τ y t:=by
       unfold Sk
       clear*-ha tt hh eq mh EV
       first | lia | lia
     have bound:2*τ-a-ρ-t-4<=4*φ:=by
       have kO:=law.two lev69
       unfold afN XB at kO
       clear*-EV ah e eq ha de3 tt bp kO ht0
       first | lia | lia
     rw[even]
     rw[ite_eq_right (by omega),max_eq_right (by omega)]
     clear*-EV ah jS eq ha de3 tt bound dv law j bp neg even lev69
     by_cases zero:a=0
     ·have hi20:20<=τ:=by lia
      clear*-EV ah eq ha de3 tt bound hi20 zero
      first | lia | lia
     by_cases sml:a=2/\τ=12
     ·have kO:=law.two lev69
      unfold afN XB at kO
      clear*-kO bp sml de3 tt eq ah
      first | lia | lia
     have split:20<=τ\/τ=16\/τ=12:=by omega
     rcases split with hi|rfl|rfl
     ·clear*-hi ah eq ha de3 tt bound;lia
     ·have p:6<=a:=by lia
      clear*-p ah eq de3 tt bound;lia
     ·have p:7<=a:=by lia
      clear*-p ah eq de3 tt bound;lia
   obtain⟨z,hz⟩:2∣ρ:=by clear*-de3;lia
   subst ρ
   have ea:a=τ-5*z:=by clear*-de3;lia
   subst a
   grind -ring
 by_cases de4:8*a+20*ρ-8*τ=4
 · rw[de4]
   obtain⟨z,hz⟩:2∣ρ-1:=by clear*-de4;lia
   have rr:ρ=2*z+1:=by lia
   clear hz
   subst ρ
   have ea:a=τ-5*z-2:=by clear*-de4;lia
   subst a
   have ff:=u2z s j (by omega) mh yl yh pl
   by_cases large:12<=τ
   ·have kO:=ff (by omega)
    have y0:=yu (by omega)
    rw[ite_eq_right (by omega),max_eq_right (by omega)]
    clear*-kO tt mh ha large y0 Bk az dv
    first | lia | lia
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ=8
 · rw[de5];obtain⟨z,hz⟩:2∣ρ:=by clear*-de5;lia
   subst ρ;have ea:a=τ-5*z+1:=by clear*-de5;lia
   rw [de5] at Bk
   clear*-ea mh yl yh Bk az ht yu tt dv ha parity77
   by_cases small:τ=4
   ·subst τ
    have hz0:=yu (by decide)
    by_cases p:a=0
    ·have x:H≠0:=by
      intro hh
      exact parity77 rfl p hh (by omega) hz0 (by omega)
     omega
    omega
   clear parity77
   by_cases none:τ=0
   ·subst τ;omega
   by_cases aaD:τ=8
   ·subst τ;omega
   have large:12<=τ:=by omega
   rw[if_neg aaD,max_eq_right (by omega)]
   have hy:=yu (by omega)
   omega
 by_cases de6:8*a+20*ρ-8*τ=12
 · rw[de6];obtain⟨z,hz⟩:2∣ρ-1:=by clear*-de6;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear*-de6;lia
   rw [de6] at Bk
   have ff:=u2z s j (by omega) mh yl yh pl
   clear*-ea mh yl yh pl dv yu ht ha Bk az tt par ff
   by_cases nullOrder:τ=0
   ·subst τ;lia
   have y0:=yu (by omega);subst y
   by_cases a4M:τ=4
   ·subst τ;lia
   have large:8<=τ:=by lia
   have kO:=ff large
   by_cases aaD:τ=8
   ·rw[ite_eq_left aaD];lia
   rw[ite_eq_right aaD,max_eq_right (by omega)]
   have very:12<=τ:=by lia
   have support:a<=12+H:=by omega
   clear*-kO tt mh ha very support ea pl dv
   by_cases HZ:24<=τ
   ·lia
   rcases(show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl<;>
    by_cases SK:4<=H<;>try first | lia | lia
   all_goals have zl:-2<=z:=by lia
   all_goals have zu:z<=4:=by lia
   all_goals interval_cases z<;>lia
 have EV:16<=8*a+20*ρ-8*τ:=by clear*-d de3 de4 de5 de6;lia
 clear*-EV ha ht mh yl yh yu Bk pl tt dv az exterior
 by_cases e:τ=4
 ·subst τ;lia
 by_cases hp:τ=0
 ·subst τ;lia
 have h8:8<=τ:=by lia
 lia
theorem llw{h:ℤ}{l:ℕ}(level:h=4)(lev69:l=2):
 aSs ⟨404876,1026508,-265516,135495,-1056896,1446846,0⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv aot
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=BG 4 τ:=by unfold BG;split_ifs<;>omega
 interval_cases k
 ·have c:=lj3 row dw lev69 aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=lj4 row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=lj5 row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=lj6 row dw lev69 aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=lj7 row dw lev69 aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
theorem mai{W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ}{l:ℕ}
 (b:Pl W A R H Y₀ S U C B)
 (invoice:∀ (p:KP)(r:tK),aSs p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4)(lev69:l=2)(infty:A+4*R<=W-4):
 tK.paid upR 4293751 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (llw level lev69)
 obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold tK.paid;simp only[tK.total,KP.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
theorem jas{W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ}{l:ℕ}
 (b:Pl W A R H Y₀ S U C B)
 (invoice:∀ (p:KP)(r:tK),aSs p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4)(lev69:l=2)(infty:A+4*R<=W-4):
 a9z W n0 n1 v den E i m:=by
 exact a9z.pair (mah b invoice level lev69 infty) (mai b invoice level lev69 infty)
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
end ProofsBeta9bTwo69
