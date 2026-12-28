import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
set_option Elab.async false
set_option linter.all false
noncomputable section
section ProofsBeta9bOne69
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
set_option maxHeartbeats 3000000 in
theorem qX6 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1) (early:wdd l a ρ τ y t φ):
 441041*(a%2)<=439873*(8*a+20*ρ-8*τ)+781134*H-300118*a+242954*y-797536*τ+755330*max 0 (τ-4)+410241*φ+8990289:=by
 have e76:τ=4->a=0->H= -1->ρ=1->y=1->t=0->5<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;(first|lia +qlia|omega))
  have v:=e.second lev69 (by decide)
  norm_num [wfi,ufA,zz,wd1] at v<;>(first|lia +qlia|omega)
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.low (by decide)
 have base:=s.z rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<= φ:=(floor.wgB (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have yh:y<=1:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have fee:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  xTG s lev69 (by clear*-base;(first|lia +qlia|omega)) (by clear*-mh;(first|lia +qlia|omega)) yl yh pl
 subst l
 clear floor s
 obtain ⟨dl,pol⟩:=base
 have ez:0<=max 0 (τ-4):=by clear*-ht;(first|lia +qlia|omega)
 have eb:τ-4<=max 0 (τ-4):=by clear*-ht;(first|lia +qlia|omega)
 generalize he:max 0 (τ-4)=ew at ez eb ⊢
 clear he
 by_cases h0:τ/4<= 0
 ·clear*-ht dv mh dl pl pol yl ez h0;(first|lia +qlia|omega)
 ·by_cases h1:t/2<= -1
  ·clear*-ha tt mh yl h1;(first|lia +qlia|omega)
  ·by_cases h2:ρ<= 0
   ·clear*-mh dl fp hy pol eb ez h0 h2;(first|lia +qlia|omega)
   ·by_cases h3:a/2<= -1
    ·clear*-ha h3;(first|lia +qlia|omega)
    ·by_cases h4:τ/4<= 1
     ·clear*-e76 dv tt dl fp yh eb h1 h2 h3 h4 ha ht mh pl hy ez h0
      by_contra! bad76
      have eu:=e76 (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega))
      (first|lia +qlia|omega)
     ·clear*-tt mh dl pol fee yh eb h2 h4;(first|lia +qlia|omega)
set_option maxHeartbeats 3000000 in
theorem xnj {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1):
 441041*(a%2)<=439873*(8*a+20*ρ-8*τ)+781134*H-300118*a+242954*y-797536*τ+755330*(if τ=8 then τ else max 0 (τ-4))+410241*φ+4494195+242886*i:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.low (by decide)
 have base:=s.o rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<= φ:=(floor.wgB (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have yh:y<=1:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have fee:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  xTG s lev69 (by clear*-base;(first|lia +qlia|omega)) (by clear*-mh;(first|lia +qlia|omega)) yl yh pl
 have pay:=s.one rfl
 have fresh:=s.fresh1 rfl
 subst l
 clear floor s
 obtain ⟨dl,pol,po,mi,_⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>(first|lia +qlia|omega)
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>(first|lia +qlia|omega)
 have e8:τ=8->τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:t/2<= -1
 ·clear*-ha tt mh yl h0;(first|lia +qlia|omega)
 ·by_cases h1:a/2<= 0
  ·by_cases h2:τ/4<= 0
   ·by_cases h3:H<= -1
    ·by_cases h4:ρ<= -1
     ·clear*-ht dl h1 h4;(first|lia +qlia|omega)
     ·clear*-ha dv hn mh fp yl ez h0 h2 h4;(first|lia +qlia|omega)
    ·clear*-dv hn tt dl fp yl ez h0 h1 h2 h3;(first|lia +qlia|omega)
   ·by_cases h3:t/2<= 0
    ·by_cases h4:ρ<= 0
     ·clear*-dl h1 h2 h4;(first|lia +qlia|omega)
     ·by_cases h5:a<= 0
      ·by_cases h6:ρ<= 1
       ·clear*-dl h2 h5 h6;(first|lia +qlia|omega)
       ·by_cases h7:τ/4<= 1
        ·clear*-ha dv hn tt fp yh eb h0 h6 h7;(first|lia +qlia|omega)
        ·clear*-hn tt dl fee yh eb h0 h5 h7;(first|lia +qlia|omega)
      ·by_cases h6:τ/4<= 1
       ·by_cases h7:ρ<= 1
        ·clear*-dv tt hy mi h1 h2 h3 h4 h5 h6 h7;(first|lia +qlia|omega)
        ·clear*-dv hn mh pl yl ez h5 h6 h7;(first|lia +qlia|omega)
       ·clear*-hn mh dl fee yh eb h1 h3 h5 h6;(first|lia +qlia|omega)
    ·by_cases h4:τ/4<= 1
     ·by_cases h5:ρ<= 0
      ·clear*-dl h1 h2 h5;(first|lia +qlia|omega)
      ·by_cases h6:a/2<= -1
       ·clear*-ha h6;(first|lia +qlia|omega)
       ·by_cases h7:a<= 0
        ·clear*-hn tt dl fp yh eb h3 h4 h6 h7;(first|lia +qlia|omega)
        ·clear*-dv hn tt fp yh eb h3 h4 h5 h6 h7;(first|lia +qlia|omega)
     ·clear*-hn tt dl fee yh eb h1 h3 h4;(first|lia +qlia|omega)
  ·by_cases h2:τ/4<= 1
   ·by_cases h3:t/2<= 1
    ·by_cases h4:ρ<= 0
     ·by_cases h5:τ/4<= 0
      ·by_cases h6:a/2<= 2
       ·by_cases h7:t/2<= 0
        ·by_cases h8:ρ<= -2
         ·clear*-ht hn tt mh dl pl yl ez h1 h3 h4 h7 h8;(first|lia +qlia|omega)
         ·clear*-dv hn mh pl yl ez h1 h5 h8;(first|lia +qlia|omega)
        ·by_cases h8:a/2<= 1
         ·clear*-dv hn tt dl pl hy ez h1 h3 h4 h5 h7 h8;(first|lia +qlia|omega)
         ·by_cases h9:ρ<= -3
          ·clear*-ht hn dl pl ez h1 h3 h4 h6 h9;(first|lia +qlia|omega)
          ·clear*-ht dv hn tt fp hy pol ez h5 h7 h8 h9;(first|lia +qlia|omega)
       ·by_cases h7:t/2<= 0
        ·clear*-tt mh yl h6 h7;(first|lia +qlia|omega)
        ·by_cases h8:a<= 6
         ·by_cases h9:H<= -1
          ·by_cases h10:ρ<= -3
           ·clear*-ht hn dl pl ez h1 h3 h4 h8 h10;(first|lia +qlia|omega)
           ·clear*-dv hn mh fp yl ez h5 h6 h7 h10;(first|lia +qlia|omega)
          ·clear*-ht dv hn pl pol yl ez h5 h6 h8 h9;(first|lia +qlia|omega)
         ·by_cases h9:ρ<= -3
          ·clear*-ht dv tt mh pol mi yl h3 h5 h8 h9;(first|lia +qlia|omega)
          ·clear*-dv hn mh pl yl ez h5 h8 h9;(first|lia +qlia|omega)
      ·by_cases h6:a/2<= 1
       ·clear*-hn tt dl pl hy po ez h1 h3 h4 h5 h6;(first|lia +qlia|omega)
       ·clear*-dv hn tt mh pl hy pol ez h2 h3 h5 h6;(first|lia +qlia|omega)
     ·clear*-dv hn mh pl yl ez h1 h2 h4;(first|lia +qlia|omega)
    ·by_cases h4:τ/4<= 0
     ·by_cases h5:a/2<= 3
      ·clear*-ht dv hn tt fp pol yh ez h3 h4 h5;(first|lia +qlia|omega)
      ·by_cases h6:t/2<= 2
       ·by_cases h7:ρ<= -4
        ·by_cases h8:a/2<= 4
         ·clear*-ht dl pol h7 h8;(first|lia +qlia|omega)
         ·by_cases h9:ρ<= -5
          ·clear*-ht tt mh dl yl h6 h9;(first|lia +qlia|omega)
          ·clear*-dv hn mh fp yl ez h4 h8 h9;(first|lia +qlia|omega)
        ·clear*-dv hn mh fp yl ez h4 h5 h7;(first|lia +qlia|omega)
       ·clear*-ht dv hn tt mh fp pol yl ez h4 h6;(first|lia +qlia|omega)
     ·by_cases h5:a/2<= 1
      ·clear*-dv tt dl fp pay yh ez h1 h2 h3 h4 h5;(first|lia +qlia|omega)
      ·by_cases h6:t/2<= 2
       ·by_cases h7:ρ<= -1
        ·clear*-dv hn tt mh fp hy pol ez h2 h3 h4 h6 h7;(first|lia +qlia|omega)
        ·clear*-dv hn tt fp yh ez h2 h3 h5 h7;(first|lia +qlia|omega)
       ·by_cases h7:a/2<= 2
        ·clear*-dv hn tt dl fp yh ez h2 h6 h7;(first|lia +qlia|omega)
        ·by_cases h8:a<= 6
         ·clear*-dv hn tt dl fp yh ez h2 h6 h7 h8;(first|lia +qlia|omega)
         ·by_cases h9:t/2<= 3
          ·by_cases h10:H<= 5
           ·clear*-dv hn mh pl pol yl ez h2 h4 h6 h7 h8 h10;(first|lia +qlia|omega)
           ·by_cases h11:ρ<= -2
            ·clear*-tt dl hy h4 h9 h10 h11;(first|lia +qlia|omega)
            ·clear*-dv hn fp yl ez h2 h8 h10 h11;(first|lia +qlia|omega)
          ·clear*-dv hn tt mh dl fp hy pol yh ez h2 h4 h9;(first|lia +qlia|omega)
   ·clear*-ha ht dv hn tt mh dl fp hy pol fee yh eb h2;(first|lia +qlia|omega)
set_option maxHeartbeats 3000000 in
theorem xlD {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1):
 441041*(a%2)<=439873*(8*a+20*ρ-8*τ)+781134*H-300118*a+242954*y-797536*τ+755330*(if τ=8 then τ else max 0 (τ-4))+410241*φ+242886*i:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.d rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<= φ:=(floor.wgB (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have yh:y<=1:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have fee:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  xTG s lev69 (by clear*-base;(first|lia +qlia|omega)) (by clear*-mh;(first|lia +qlia|omega)) yl yh pl
 have pay:=s.two rfl
 have sharp:=s.umi
 have fresh:=s.fresh rfl
 subst l
 clear floor s
 obtain ⟨dl,pol,po,mi,_,no4⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>(first|lia +qlia|omega)
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>(first|lia +qlia|omega)
 have e8:τ=8->τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2<= -1
 ·clear*-ha h0;(first|lia +qlia|omega)
 ·by_cases h1:t/2<= -1
  ·clear*-ha tt mh yl h1;(first|lia +qlia|omega)
  ·by_cases h2:τ/4<= 0
   ·by_cases h3:a<= 0
    ·clear*-dv hn tt mh dl fp yl ez h0 h1 h2 h3;(first|lia +qlia|omega)
    ·by_cases h4:t/2<= 0
     ·by_cases h5:ρ<= -1
      ·clear*-ht tt mh dl yl h4 h5;(first|lia +qlia|omega)
      ·clear*-dv hn mh pl yl ez h2 h3 h5;(first|lia +qlia|omega)
     ·by_cases h5:a/2<= 2
      ·clear*-ht dv hn tt mh fp pol yl ez h2 h4 h5;(first|lia +qlia|omega)
      ·clear*-ht dv hn mh fp pol yl ez h2 h5;(first|lia +qlia|omega)
   ·by_cases h3:t/2<= 1
    ·by_cases h4:t/2<= 0
     ·by_cases h5:ρ<= 1
      ·clear*-tt mh dl hy h2 h4 h5;(first|lia +qlia|omega)
      ·by_cases h6:τ/4<= 1
       ·clear*-ha dv hn tt mh fp yl eb h0 h1 h5 h6;(first|lia +qlia|omega)
       ·clear*-hn tt mh dl sharp fee yh eb h0 h4 h6;(first|lia +qlia|omega)
     ·by_cases h5:τ/4<= 1
      ·by_cases h6:ρ<= 1
       ·by_cases h7:a/2<= 0
        ·clear*-dl h2 h6 h7;(first|lia +qlia|omega)
        ·by_cases h8:t<= 2
         ·clear*-tt mh hy sharp h2 h6 h8;(first|lia +qlia|omega)
         ·by_cases h9:a<= 2
          ·by_cases h10:ρ<= 0
           ·clear*-dl h2 h9 h10;(first|lia +qlia|omega)
           ·clear*-dv hn tt fp yh eb h4 h5 h7 h8 h10;(first|lia +qlia|omega)
          ·clear*-hn tt mh fp hy sharp yh eb ez h2 h3 h4 h5 h7 h8 h9;(first|lia +qlia|omega)
       ·clear*-ha dv hn tt fp yh eb h0 h4 h5 h6;(first|lia +qlia|omega)
      ·clear*-hn tt mh dl sharp fee yh eb ez h2 h3 h4 h5;(first|lia +qlia|omega)
    ·by_cases h4:τ/4<= 1
     ·by_cases h5:t/2<= 3
      ·by_cases h6:a/2<= 2
       ·by_cases h7:t/2<= 2
        ·by_cases h8:a/2<= 0
         ·clear*-hn tt dl fp yh eb h3 h4 h8;(first|lia +qlia|omega)
         ·by_cases h9:ρ<= 0
          ·by_cases h10:a/2<= 1
           ·clear*-dl h2 h9 h10;(first|lia +qlia|omega)
           ·by_cases h11:a<= 4
            ·clear*-dl no4 h2 h4 h9 h10 h11;(first|lia +qlia|omega)
            ·clear*-ha hn tt mh fp sharp yl yh eb ez h2 h3 h4 h7 h9 h10 h11;(first|lia +qlia|omega)
          ·clear*-dv hn tt fp yh eb h3 h4 h8 h9;(first|lia +qlia|omega)
        ·by_cases h8:a<= 4
         ·clear*-hn tt dl fp yh eb h4 h7 h8;(first|lia +qlia|omega)
         ·by_cases h9:ρ<= -1
          ·clear*-dl h2 h6 h9;(first|lia +qlia|omega)
          ·clear*-dv hn tt fp yh eb h4 h7 h8 h9;(first|lia +qlia|omega)
       ·clear*-hn tt mh fp hy sharp yh eb ez h2 h3 h4 h5 h6;(first|lia +qlia|omega)
      ·clear*-hn tt mh dl fp hy sharp yh eb ez h2 h4 h5;(first|lia +qlia|omega)
     ·clear*-hn tt mh dl pl hy sharp fee yh eb ez h2 h3 h4;(first|lia +qlia|omega)
theorem xe8 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1):
 441041*(a%2)<=439873*(8*a+20*ρ-8*τ)+781134*H-300118*a+242954*y-797536*τ+755330*max 0 (τ-4)+410241*φ-4447079:=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have wgE:=f.az j.1
 have fs70:=f.s lev69
 obtain ⟨pl,par⟩:=f.wgB jl
 subst a
 by_cases h0:τ=0
 · subst τ;(first|lia +qlia|omega)
 have yp:y=1:=hy.trans (if_pos (by (first|lia +qlia|omega)))
 by_cases he:τ=4
 · by_cases ed:8*1+20*ρ-8*τ=16
   · have nz:=tr he ed;(first|lia +qlia|omega)
   (first|lia +qlia|omega)
 by_cases he8:τ=8
 · subst τ;(first|lia +qlia|omega)
 have h12:12<=τ:=by (first|lia +qlia|omega)
 by_cases big:24<=τ
 · have fee:=u2z s j (by (first|lia +qlia|omega)) mh (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) pl (by (first|lia +qlia|omega))
   rw[max_eq_right (by (first|lia +qlia|omega))]
   clear*-fee yp tt d big mh
   (first|lia +qlia|omega)
 rcases (show τ=12\/τ=16\/τ=20 by (first|lia +qlia|omega)) with rfl|rfl|rfl<;>first | lia | omega
set_option maxHeartbeats 3000000 in
theorem xol {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1) (early:wdd l a ρ τ y t φ):
 441041*(a%2)<=439873*(8*a+20*ρ-8*τ)+781134*H-300118*a+242954*y-797536*τ+755330*(if τ=8 then τ else max 0 (τ-4))+410241*φ:=by
 have e76:τ=4->a=4->H= 4->ρ=0->y=0->t=4->4<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;(first|lia +qlia|omega))
  have v:=e.second lev69 (by decide)
  norm_num [wfi,ufA,zz,wd1] at v<;>(first|lia +qlia|omega)
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.out rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<= φ:=(floor.wgB (by subst l;decide)).1
 have yl:=base.1.1
 have yh:=base.1.2
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have fee:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  xTG s lev69 (by clear*-base;(first|lia +qlia|omega)) (by clear*-mh;(first|lia +qlia|omega)) yl yh pl
 have ex0:=(s.extra rfl).2.2.1
 have gain:=s.boost rfl
 have noFour:=s.jRJ
 have exterior:=s.uuO
 have gain8:=s.boost63 rfl lev69
 subst l
 clear floor s
 obtain ⟨_,p1,dl,p2,p3,p4,_,p6,p7⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>(first|lia +qlia|omega)
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>(first|lia +qlia|omega)
 have e8:τ=8->τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2<= -1
 ·clear*-ha h0;(first|lia +qlia|omega)
 ·by_cases h1:t/2<= -1
  ·clear*-ha tt mh yl h1;(first|lia +qlia|omega)
  ·by_cases h2:τ/4<= 0
   ·by_cases h3:a<= 0
    ·clear*-dv tt mh dl fp yl ez h0 h1 h2 h3;(first|lia +qlia|omega)
    ·by_cases h4:t/2<= 0
     ·by_cases h5:a/2<= 0
      ·by_cases h6:H<= 0
       ·by_cases h7:ρ<= -1
        ·clear*-ht dl h5 h7;(first|lia +qlia|omega)
        ·clear*-dv mh fp yl ez h0 h1 h2 h3 h7;(first|lia +qlia|omega)
       ·clear*-ht dv pl yl p2 ez h2 h3 h5 h6;(first|lia +qlia|omega)
      ·by_cases h6:ρ<= -1
       ·clear*-ht tt mh dl yl h4 h6;(first|lia +qlia|omega)
       ·clear*-dv mh pl yl ez h2 h5 h6;(first|lia +qlia|omega)
     ·by_cases h5:a/2<= 0
      ·clear*-dv tt dl fp yh ez h2 h4 h5;(first|lia +qlia|omega)
      ·by_cases h6:t/2<= 1
       ·by_cases h7:H<= 0
        ·by_cases h8:ρ<= -2
         ·by_cases h9:a/2<= 2
          ·clear*-ht tt mh p3 h6 h7 h8 h9;(first|lia +qlia|omega)
          ·clear*-dv tt mh fp p3 ez h2 h4 h6 h7 h9;(first|lia +qlia|omega)
         ·clear*-dv tt fp yh ez h2 h4 h5 h7 h8;(first|lia +qlia|omega)
        ·clear*-ht dv dl fp yl yh exterior ez h2 h3 h4 h5 h6 h7;(first|lia +qlia|omega)
       ·by_cases h7:a/2<= 3
        ·by_cases h8:ρ<= -3
         ·clear*-ht dl h7 h8;(first|lia +qlia|omega)
         ·clear*-ht dv tt dl fp yh p3 ez h2 h3 h5 h6 h8;(first|lia +qlia|omega)
        ·by_cases h8:t/2<= 2
         ·by_cases h9:ρ<= -4
          ·clear*-ht tt mh dl yl ex0 h3 h8 h9;(first|lia +qlia|omega)
          ·by_cases h10:ρ<= -3
           ·by_cases h11:a<= 8
            ·clear*-ht tt mh yl yh exterior ez h6 h7 h8 h10 h11;(first|lia +qlia|omega)
            ·clear*-dv mh pl yl ez h2 h7 h9 h11;(first|lia +qlia|omega)
           ·clear*-dv mh pl yl ez h2 h7 h10;(first|lia +qlia|omega)
         ·by_cases h9:a/2<= 5
          ·clear*-dv tt mh dl fp yl yh p3 ez h2 h7 h8 h9;(first|lia +qlia|omega)
          ·by_cases h10:t/2<= 3
           ·by_cases h11:ρ<= -5
            ·clear*-ht tt mh pl yl yh exterior ez h2 h6 h7 h9 h10 h11;(first|lia +qlia|omega)
            ·clear*-dv mh pl yl ez h2 h9 h11;(first|lia +qlia|omega)
           ·clear*-ht tt mh dl fp yl yh exterior ez h2 h3 h6 h7 h9 h10;(first|lia +qlia|omega)
   ·by_cases h3:ρ<= 1
    ·by_cases h4:t/2<= 0
     ·clear*-tt mh yl exterior h2 h3 h4;(first|lia +qlia|omega)
     ·by_cases h5:a/2<= 1
      ·by_cases h6:ρ<= 0
       ·clear*-dl h2 h5 h6;(first|lia +qlia|omega)
       ·by_cases h7:a/2<= 0
        ·clear*-dl h2 h3 h7;(first|lia +qlia|omega)
        ·by_cases h8:a<= 2
         ·by_cases h9:t/2<= 1
          ·by_cases h10:H<= 2
           ·by_cases h11:τ/4<= 1
            ·clear*-dv tt p1 noFour h2 h3 h4 h6 h7 h8 h10 h11;exfalso;apply noFour<;>(first|lia +qlia|omega)
            ·clear*-dl h3 h8 h11;(first|lia +qlia|omega)
           ·by_cases h11:τ/4<= 1
            ·clear*-dv tt fp yl eb h4 h6 h7 h10 h11;(first|lia +qlia|omega)
            ·clear*-dl h3 h8 h11;(first|lia +qlia|omega)
          ·clear*-ha ht dv hn tt mh pl yl yh az fp fee ex0 gain p1 dl p2 p3 p4 p6 p7 ez eb e8 h3 h7 h8 h9;(first|lia +qlia|omega)
         ·by_cases h9:τ/4<= 1
          ·clear*-dv tt fp yh eb h4 h6 h7 h8 h9;(first|lia +qlia|omega)
          ·clear*-dl h3 h5 h9;(first|lia +qlia|omega)
      ·by_cases h6:τ/4<= 1
       ·by_cases h7:t/2<= 2
        ·by_cases h8:ρ<= 0
         ·by_cases h9:H<= 4
          ·by_cases h10:a<= 4
           ·clear*-e76 dl yl p4 gain eb h2 h5 h6 h8 h9 h10 ha dv tt mh yh p1 ez fp
            by_contra! bad76
            have eu:=e76 (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega))
            (first|lia +qlia|omega)
           ·by_cases h11:t/2<= 1
            ·clear*-tt mh yl exterior ez h2 h3 h4 h8 h11;(first|lia +qlia|omega)
            ·by_cases h12:ρ<= -1
             ·clear*-tt mh yl exterior ez h2 h3 h7 h12;(first|lia +qlia|omega)
             ·clear*-dv tt fp yh ez h6 h10 h11 h12;(first|lia +qlia|omega)
          ·by_cases h10:ρ<= -1
           ·clear*-tt dl yl h2 h7 h9 h10;(first|lia +qlia|omega)
           ·by_cases h11:t/2<= 1
            ·clear*-tt dl yl h2 h8 h9 h11;(first|lia +qlia|omega)
            ·by_cases h12:H<= 5
             ·by_cases h13:t<= 4
              ·clear*-tt dl yl h2 h8 h9 h13;(first|lia +qlia|omega)
              ·clear*-dv tt fp p1 ez h2 h5 h6 h10 h11 h12 h13;(first|lia +qlia|omega)
             ·clear*-dv tt yl p7 h2 h5 h6 h7 h8 h10 h12;(first|lia +qlia|omega)
         ·clear*-dv tt fp yh ez h4 h5 h6 h8;(first|lia +qlia|omega)
        ·by_cases h8:a/2<= 2
         ·clear*-dv tt dl fp p1 ez h2 h6 h7 h8;(first|lia +qlia|omega)
         ·by_cases h9:t/2<= 3
          ·by_cases h10:a/2<= 3
           ·by_cases h11:a<= 6
            ·by_cases h12:ρ<= -1
             ·clear*-dl h2 h11 h12;(first|lia +qlia|omega)
             ·clear*-dv tt fp yh ez h6 h7 h8 h12;(first|lia +qlia|omega)
            ·by_cases h12:ρ<= -2
             ·clear*-dl h2 h10 h12;(first|lia +qlia|omega)
             ·clear*-dv tt fp yl p1 p3 ez h2 h6 h7 h10 h11 h12;(first|lia +qlia|omega)
           ·clear*-dv tt mh fp yl exterior ez h2 h3 h6 h7 h9 h10;(first|lia +qlia|omega)
          ·clear*-dv tt mh dl fp yl yh exterior ez h2 h6 h9;(first|lia +qlia|omega)
       ·by_cases h7:τ/4<= 2
        ·clear*-dv mh dl pl yl p1 exterior ez e8 h2 h3 h6 h7;(first|lia +qlia|omega)
        ·clear*-mh dl pl yl p1 exterior eb ez h2 h3 h7;(first|lia +qlia|omega)
    ·by_cases h4:τ/4<= 1
     ·clear*-ha dv tt mh fp eb h0 h1 h3 h4;(first|lia +qlia|omega)
     ·clear*-ha tt mh dl pl yl exterior fee eb h0 h3 h4;(first|lia +qlia|omega)
theorem jHL {h:ℤ} {l:ℕ} (level:h=4) (lev69:l=1):
 zHW ⟨439873,781134,-300118,242954,-797536,755330,410241⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=ucQ 4 τ:=by unfold ucQ;split_ifs<;>(first|lia +qlia|omega)
 interval_cases k
 ·have c:=qX6 row dw lev69 early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xnj row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xlD row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xe8 row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xol row dw lev69 early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
theorem xcT {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1):
 441041*(a%2)<=438952*(8*a+20*ρ-8*τ)+789623*H-301239*a+243060*y-763207*τ+763825*max 0 (τ-4)+400049*φ+8990289:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.low (by decide)
 have base:=s.z rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<= φ:=(floor.wgB (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have yh:y<=1:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have fee:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  xTG s lev69 (by clear*-base;(first|lia +qlia|omega)) (by clear*-mh;(first|lia +qlia|omega)) yl yh pl
 subst l
 clear floor s
 obtain ⟨dl,pol⟩:=base
 have ez:0<=max 0 (τ-4):=by clear*-ht;(first|lia +qlia|omega)
 have eb:τ-4<=max 0 (τ-4):=by clear*-ht;(first|lia +qlia|omega)
 generalize he:max 0 (τ-4)=ew at ez eb ⊢
 clear he
 by_cases h0:τ/4<= 0
 ·clear*-ht dv mh dl pl pol yl ez h0;(first|lia +qlia|omega)
 ·by_cases h1:t/2<= -1
  ·clear*-ha tt mh yl h1;(first|lia +qlia|omega)
  ·by_cases h2:ρ<= 0
   ·clear*-mh dl fp hy pol eb ez h0 h2;(first|lia +qlia|omega)
   ·by_cases h3:a/2<= -1
    ·clear*-ha h3;(first|lia +qlia|omega)
    ·by_cases h4:τ/4<= 1
     ·clear*-dv tt dl fp yh eb h1 h2 h3 h4;(first|lia +qlia|omega)
     ·clear*-tt mh dl pol fee yh eb h2 h4;(first|lia +qlia|omega)
set_option maxHeartbeats 3000000 in
theorem xci {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1) (early:wdd l a ρ τ y t φ):
 441041*(a%2)<=438952*(8*a+20*ρ-8*τ)+789623*H-301239*a+243060*y-763207*τ+763825*(if τ=8 then τ else max 0 (τ-4))+400049*φ+4494195:=by
 have e76:τ=4->a=3->H= 4->ρ=0->y=1->t=4->4<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;(first|lia +qlia|omega))
  have v:=e.second lev69 (by decide)
  norm_num [wfi,ufA,zz,wd1] at v<;>(first|lia +qlia|omega)
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.low (by decide)
 have base:=s.o rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<= φ:=(floor.wgB (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have yh:y<=1:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have fee:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  xTG s lev69 (by clear*-base;(first|lia +qlia|omega)) (by clear*-mh;(first|lia +qlia|omega)) yl yh pl
 have pay:=s.one rfl
 have fresh:=s.fresh1 rfl
 subst l
 clear floor s
 obtain ⟨dl,pol,po,mi,_⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>(first|lia +qlia|omega)
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>(first|lia +qlia|omega)
 have e8:τ=8->τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:t/2<= -1
 ·clear*-ha tt mh yl h0;(first|lia +qlia|omega)
 ·by_cases h1:a/2<= 0
  ·by_cases h2:τ/4<= 0
   ·by_cases h3:H<= -1
    ·by_cases h4:ρ<= -1
     ·clear*-ht dl h1 h4;(first|lia +qlia|omega)
     ·clear*-ha dv hn mh fp yl ez h0 h2 h4;(first|lia +qlia|omega)
    ·clear*-dv hn tt dl fp yl ez h0 h1 h2 h3;(first|lia +qlia|omega)
   ·by_cases h3:t/2<= 0
    ·by_cases h4:ρ<= 0
     ·clear*-dl h1 h2 h4;(first|lia +qlia|omega)
     ·by_cases h5:a<= 0
      ·by_cases h6:ρ<= 1
       ·clear*-dl h2 h5 h6;(first|lia +qlia|omega)
       ·by_cases h7:τ/4<= 1
        ·clear*-ha dv hn tt fp yh eb h0 h6 h7;(first|lia +qlia|omega)
        ·clear*-hn tt dl fee yh eb h0 h5 h7;(first|lia +qlia|omega)
      ·by_cases h6:τ/4<= 1
       ·by_cases h7:ρ<= 1
        ·clear*-dv tt hy mi h1 h2 h3 h4 h5 h6 h7;(first|lia +qlia|omega)
        ·clear*-dv hn mh pl yl ez h5 h6 h7;(first|lia +qlia|omega)
       ·clear*-hn mh dl fee yh eb h1 h3 h5 h6;(first|lia +qlia|omega)
    ·by_cases h4:τ/4<= 1
     ·by_cases h5:ρ<= 0
      ·clear*-dl h1 h2 h5;(first|lia +qlia|omega)
      ·by_cases h6:a/2<= -1
       ·clear*-ha h6;(first|lia +qlia|omega)
       ·by_cases h7:a<= 0
        ·clear*-fee pl pol hy mh dv ht ha hn tt dl fp yh eb h3 h4 h6 h7;(first|lia +qlia|omega)
        ·clear*-dv hn tt fp yh eb h3 h4 h5 h6 h7;(first|lia +qlia|omega)
     ·clear*-hn tt dl fee yh eb h1 h3 h4;(first|lia +qlia|omega)
  ·by_cases h2:τ/4<= 1
   ·by_cases h3:t/2<= 1
    ·by_cases h4:ρ<= 0
     ·by_cases h5:τ/4<= 0
      ·by_cases h6:a/2<= 2
       ·by_cases h7:t/2<= 0
        ·by_cases h8:ρ<= -2
         ·clear*-ht hn tt mh dl pl yl ez h1 h3 h4 h7 h8;(first|lia +qlia|omega)
         ·clear*-dv hn mh pl yl ez h1 h5 h8;(first|lia +qlia|omega)
        ·by_cases h8:a/2<= 1
         ·clear*-dv hn tt dl pl hy ez h1 h3 h4 h5 h7 h8;(first|lia +qlia|omega)
         ·by_cases h9:ρ<= -3
          ·clear*-ht hn dl pl ez h1 h3 h4 h6 h9;(first|lia +qlia|omega)
          ·clear*-ht dv hn tt fp hy pol ez h5 h7 h8 h9;(first|lia +qlia|omega)
       ·by_cases h7:t/2<= 0
        ·clear*-tt mh yl h6 h7;(first|lia +qlia|omega)
        ·by_cases h8:a<= 6
         ·by_cases h9:H<= -1
          ·by_cases h10:ρ<= -3
           ·clear*-ht hn dl pl ez h1 h3 h4 h8 h10;(first|lia +qlia|omega)
           ·clear*-dv hn mh fp yl ez h5 h6 h7 h10;(first|lia +qlia|omega)
          ·clear*-ht dv hn pl pol yl ez h5 h6 h8 h9;(first|lia +qlia|omega)
         ·by_cases h9:ρ<= -3
          ·clear*-ht dv tt mh pol mi yl h3 h5 h8 h9;(first|lia +qlia|omega)
          ·clear*-dv hn mh pl yl ez h5 h8 h9;(first|lia +qlia|omega)
      ·by_cases h6:a/2<= 1
       ·clear*-hn tt dl pl hy po ez h1 h3 h4 h5 h6;(first|lia +qlia|omega)
       ·clear*-dv hn tt mh pl hy pol ez h2 h3 h5 h6;(first|lia +qlia|omega)
     ·clear*-dv hn mh pl yl ez h1 h2 h4;(first|lia +qlia|omega)
    ·by_cases h4:τ/4<= 0
     ·by_cases h5:a/2<= 3
      ·clear*-ht dv hn tt fp pol yh ez h3 h4 h5;(first|lia +qlia|omega)
      ·by_cases h6:t/2<= 2
       ·by_cases h7:ρ<= -4
        ·by_cases h8:a/2<= 4
         ·clear*-ht dl pol h7 h8;(first|lia +qlia|omega)
         ·by_cases h9:ρ<= -5
          ·clear*-ht tt mh dl yl h6 h9;(first|lia +qlia|omega)
          ·clear*-dv hn mh fp yl ez h4 h8 h9;(first|lia +qlia|omega)
        ·clear*-dv hn mh fp yl ez h4 h5 h7;(first|lia +qlia|omega)
       ·clear*-ht dv hn tt mh fp pol yl ez h4 h6;(first|lia +qlia|omega)
     ·by_cases h5:a/2<= 1
      ·clear*-e76 dv tt dl fp pay yh ez h1 h2 h3 h4 h5 ha ht mh pl hy eb
       by_contra! bad76
       have eu:=e76 (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega))
       (first|lia +qlia|omega)
      ·by_cases h6:t/2<= 2
       ·by_cases h7:ρ<= -1
        ·clear*-dv hn tt mh fp hy pol ez h2 h3 h4 h6 h7;(first|lia +qlia|omega)
        ·clear*-dv hn tt fp yh ez h2 h3 h5 h7;(first|lia +qlia|omega)
       ·by_cases h7:a/2<= 2
        ·clear*-dv hn tt dl fp yh ez h2 h6 h7;(first|lia +qlia|omega)
        ·by_cases h8:a<= 6
         ·clear*-dv hn tt dl fp yh ez h2 h6 h7 h8;(first|lia +qlia|omega)
         ·by_cases h9:t/2<= 3
          ·by_cases h10:H<= 5
           ·clear*-dv hn mh pl pol yl ez h2 h4 h6 h7 h8 h10;(first|lia +qlia|omega)
           ·by_cases h11:ρ<= -2
            ·clear*-tt dl hy h4 h9 h10 h11;(first|lia +qlia|omega)
            ·clear*-dv hn fp yl ez h2 h8 h10 h11;(first|lia +qlia|omega)
          ·clear*-dv hn tt mh dl fp hy pol yh ez h2 h4 h9;(first|lia +qlia|omega)
   ·clear*-hn tt mh dl fp hy pol fee yh eb h2;(first|lia +qlia|omega)
set_option maxHeartbeats 3000000 in
theorem xlr {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1):
 441041*(a%2)<=438952*(8*a+20*ρ-8*τ)+789623*H-301239*a+243060*y-763207*τ+763825*(if τ=8 then τ else max 0 (τ-4))+400049*φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.d rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<= φ:=(floor.wgB (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have yh:y<=1:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have fee:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  xTG s lev69 (by clear*-base;(first|lia +qlia|omega)) (by clear*-mh;(first|lia +qlia|omega)) yl yh pl
 have pay:=s.two rfl
 have sharp:=s.umi
 have fresh:=s.fresh rfl
 subst l
 clear floor s
 obtain ⟨dl,pol,po,mi,_,no4⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>(first|lia +qlia|omega)
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>(first|lia +qlia|omega)
 have e8:τ=8->τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2<= -1
 ·clear*-ha h0;(first|lia +qlia|omega)
 ·by_cases h1:t/2<= -1
  ·clear*-ha tt mh yl h1;(first|lia +qlia|omega)
  ·by_cases h2:τ/4<= 0
   ·by_cases h3:a<= 0
    ·clear*-dv hn tt mh dl fp yl ez h0 h1 h2 h3;(first|lia +qlia|omega)
    ·by_cases h4:t/2<= 0
     ·by_cases h5:ρ<= -1
      ·clear*-ht tt mh dl yl h4 h5;(first|lia +qlia|omega)
      ·clear*-dv hn mh pl yl ez h2 h3 h5;(first|lia +qlia|omega)
     ·by_cases h5:a/2<= 2
      ·clear*-ht dv hn tt mh fp pol yl ez h2 h4 h5;(first|lia +qlia|omega)
      ·clear*-ht dv hn mh fp pol yl ez h2 h5;(first|lia +qlia|omega)
   ·by_cases h3:t/2<= 1
    ·by_cases h4:t/2<= 0
     ·by_cases h5:ρ<= 1
      ·clear*-tt mh dl hy h2 h4 h5;(first|lia +qlia|omega)
      ·by_cases h6:τ/4<= 1
       ·clear*-ha dv hn tt mh fp yl eb h0 h1 h5 h6;(first|lia +qlia|omega)
       ·clear*-hn tt mh dl sharp fee yh eb h0 h4 h6;(first|lia +qlia|omega)
     ·by_cases h5:τ/4<= 1
      ·by_cases h6:ρ<= 1
       ·by_cases h7:a/2<= 0
        ·clear*-dl h2 h6 h7;(first|lia +qlia|omega)
        ·by_cases h8:t<= 2
         ·clear*-tt mh hy sharp h2 h6 h8;(first|lia +qlia|omega)
         ·by_cases h9:a<= 2
          ·by_cases h10:ρ<= 0
           ·clear*-dl h2 h9 h10;(first|lia +qlia|omega)
           ·clear*-dv hn tt fp yh eb h4 h5 h7 h8 h10;(first|lia +qlia|omega)
          ·clear*-hn tt mh fp hy sharp yh eb ez h2 h3 h4 h5 h7 h8 h9;(first|lia +qlia|omega)
       ·clear*-ha dv hn tt fp yh eb h0 h4 h5 h6;(first|lia +qlia|omega)
      ·clear*-hn tt mh dl sharp fee yh eb ez h2 h3 h4 h5;(first|lia +qlia|omega)
    ·by_cases h4:τ/4<= 1
     ·by_cases h5:t/2<= 3
      ·by_cases h6:a/2<= 2
       ·by_cases h7:t/2<= 2
        ·by_cases h8:a/2<= 0
         ·clear*-fee pl pol hy mh dv ht ha hn tt dl fp yh eb h3 h4 h8;(first|lia +qlia|omega)
         ·by_cases h9:ρ<= 0
          ·by_cases h10:a/2<= 1
           ·clear*-dl h2 h9 h10;(first|lia +qlia|omega)
           ·by_cases h11:a<= 4
            ·clear*-dl no4 h2 h4 h9 h10 h11;(first|lia +qlia|omega)
            ·clear*-ha hn tt mh fp sharp yl yh eb ez h2 h3 h4 h7 h9 h10 h11;(first|lia +qlia|omega)
          ·clear*-dv hn tt fp yh eb h3 h4 h8 h9;(first|lia +qlia|omega)
        ·by_cases h8:a<= 4
         ·clear*-fee pl pol hy mh dv ht ha hn tt dl fp yh eb h4 h7 h8;(first|lia +qlia|omega)
         ·by_cases h9:ρ<= -1
          ·clear*-dl h2 h6 h9;(first|lia +qlia|omega)
          ·clear*-dv hn tt fp yh eb h4 h7 h8 h9;(first|lia +qlia|omega)
       ·clear*-hn tt mh fp hy sharp yh eb ez h2 h3 h4 h5 h6;(first|lia +qlia|omega)
      ·clear*-hn tt mh dl fp hy sharp yh eb ez h2 h4 h5;(first|lia +qlia|omega)
     ·clear*-hn tt mh dl pl hy sharp fee yh eb ez h2 h3 h4;(first|lia +qlia|omega)
theorem xas {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1):
 441041*(a%2)<=438952*(8*a+20*ρ-8*τ)+789623*H-301239*a+243060*y-763207*τ+763825*max 0 (τ-4)+400049*φ-4447079:=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have wgE:=f.az j.1
 have fs70:=f.s lev69
 obtain ⟨pl,par⟩:=f.wgB jl
 subst a
 by_cases h0:τ=0
 · subst τ;(first|lia +qlia|omega)
 have yp:y=1:=hy.trans (if_pos (by (first|lia +qlia|omega)))
 by_cases he:τ=4
 · by_cases ed:8*1+20*ρ-8*τ=16
   · have nz:=tr he ed;(first|lia +qlia|omega)
   (first|lia +qlia|omega)
 by_cases he8:τ=8
 · subst τ;(first|lia +qlia|omega)
 have h12:12<=τ:=by (first|lia +qlia|omega)
 by_cases big:24<=τ
 · have fee:=u2z s j (by (first|lia +qlia|omega)) mh (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) pl (by (first|lia +qlia|omega))
   rw[max_eq_right (by (first|lia +qlia|omega))]
   clear*-fee yp tt d big mh
   (first|lia +qlia|omega)
 rcases (show τ=12\/τ=16\/τ=20 by (first|lia +qlia|omega)) with rfl|rfl|rfl<;>first | lia | omega
set_option maxHeartbeats 3000000 in
theorem xea {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=1):
 441041*(a%2)<=438952*(8*a+20*ρ-8*τ)+789623*H-301239*a+243060*y-763207*τ+763825*(if τ=8 then τ else max 0 (τ-4))+400049*φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.out rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<= φ:=(floor.wgB (by subst l;decide)).1
 have yl:=base.1.1
 have yh:=base.1.2
 have az:=floor.az (by subst l;decide)
 have fp:=floor.s lev69
 have fee:8<=τ->2*τ-a-y-ρ-t-1<=φ:=
  xTG s lev69 (by clear*-base;(first|lia +qlia|omega)) (by clear*-mh;(first|lia +qlia|omega)) yl yh pl
 have ex0:=(s.extra rfl).2.2.1
 have gain:=s.boost rfl
 have noFour:=s.jRJ
 have exterior:=s.uuO
 have gain8:=s.boost63 rfl lev69
 subst l
 clear floor s
 obtain ⟨_,p1,dl,p2,p3,p4,_,p6,p7⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>(first|lia +qlia|omega)
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear*-ht;split_ifs<;>(first|lia +qlia|omega)
 have e8:τ=8->τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:a/2<= -1
 ·clear*-ha h0;(first|lia +qlia|omega)
 ·by_cases h1:t/2<= -1
  ·clear*-ha tt mh yl h1;(first|lia +qlia|omega)
  ·by_cases h2:τ/4<= 0
   ·by_cases h3:a<= 0
    ·clear*-dv tt mh dl fp yl ez h0 h1 h2 h3;(first|lia +qlia|omega)
    ·by_cases h4:t/2<= 0
     ·by_cases h5:a/2<= 0
      ·by_cases h6:H<= 0
       ·by_cases h7:ρ<= -1
        ·clear*-ht dl h5 h7;(first|lia +qlia|omega)
        ·clear*-dv mh fp yl ez h0 h1 h2 h3 h7;(first|lia +qlia|omega)
       ·clear*-ht dv pl yl p2 ez h2 h3 h5 h6;(first|lia +qlia|omega)
      ·by_cases h6:ρ<= -1
       ·clear*-ht tt mh dl yl h4 h6;(first|lia +qlia|omega)
       ·clear*-dv mh pl yl ez h2 h5 h6;(first|lia +qlia|omega)
     ·by_cases h5:a/2<= 0
      ·clear*-dv tt dl fp yh ez h2 h4 h5;(first|lia +qlia|omega)
      ·by_cases h6:t/2<= 1
       ·by_cases h7:H<= 0
        ·by_cases h8:ρ<= -2
         ·by_cases h9:a/2<= 2
          ·clear*-ht tt mh p3 h6 h7 h8 h9;(first|lia +qlia|omega)
          ·clear*-dv tt mh fp p3 ez h2 h4 h6 h7 h9;(first|lia +qlia|omega)
         ·clear*-dv tt fp yh ez h2 h4 h5 h7 h8;(first|lia +qlia|omega)
        ·clear*-ht dv dl fp yl yh exterior ez h2 h3 h4 h5 h6 h7;(first|lia +qlia|omega)
       ·by_cases h7:a/2<= 3
        ·by_cases h8:ρ<= -3
         ·clear*-ht dl h7 h8;(first|lia +qlia|omega)
         ·clear*-ht dv tt dl fp yh p3 ez h2 h3 h5 h6 h8;(first|lia +qlia|omega)
        ·by_cases h8:t/2<= 2
         ·by_cases h9:ρ<= -4
          ·clear*-ht tt mh dl yl ex0 h3 h8 h9;(first|lia +qlia|omega)
          ·by_cases h10:ρ<= -3
           ·by_cases h11:a<= 8
            ·clear*-ht tt mh yl yh exterior ez h6 h7 h8 h10 h11;(first|lia +qlia|omega)
            ·clear*-dv mh pl yl ez h2 h7 h9 h11;(first|lia +qlia|omega)
           ·clear*-dv mh pl yl ez h2 h7 h10;(first|lia +qlia|omega)
         ·by_cases h9:a/2<= 5
          ·clear*-dv tt mh dl fp yl yh p3 ez h2 h7 h8 h9;(first|lia +qlia|omega)
          ·by_cases h10:t/2<= 3
           ·by_cases h11:ρ<= -5
            ·clear*-ht tt mh pl yl yh exterior ez h2 h6 h7 h9 h10 h11;(first|lia +qlia|omega)
            ·clear*-dv mh pl yl ez h2 h9 h11;(first|lia +qlia|omega)
           ·clear*-ht tt mh dl fp yl yh exterior ez h2 h3 h6 h7 h9 h10;(first|lia +qlia|omega)
   ·by_cases h3:ρ<= 1
    ·by_cases h4:t/2<= 0
     ·clear*-tt mh yl exterior h2 h3 h4;(first|lia +qlia|omega)
     ·by_cases h5:a/2<= 1
      ·by_cases h6:ρ<= 0
       ·clear*-dl h2 h5 h6;(first|lia +qlia|omega)
       ·by_cases h7:a/2<= 0
        ·clear*-dl h2 h3 h7;(first|lia +qlia|omega)
        ·by_cases h8:a<= 2
         ·by_cases h9:t/2<= 1
          ·by_cases h10:H<= 2
           ·by_cases h11:τ/4<= 1
            ·clear*-dv tt p1 noFour h2 h3 h4 h6 h7 h8 h10 h11;exfalso;apply noFour<;>(first|lia +qlia|omega)
            ·clear*-dl h3 h8 h11;(first|lia +qlia|omega)
           ·by_cases h11:τ/4<= 1
            ·clear*-dv tt fp yl eb h4 h6 h7 h10 h11;(first|lia +qlia|omega)
            ·clear*-dl h3 h8 h11;(first|lia +qlia|omega)
          ·clear*-ha ht dv hn tt mh pl yl yh az fp fee ex0 gain p1 dl p2 p3 p4 p6 p7 ez eb e8 h3 h7 h8 h9;(first|lia +qlia|omega)
         ·by_cases h9:τ/4<= 1
          ·clear*-dv tt fp yh eb h4 h6 h7 h8 h9;(first|lia +qlia|omega)
          ·clear*-dl h3 h5 h9;(first|lia +qlia|omega)
      ·by_cases h6:τ/4<= 1
       ·by_cases h7:t/2<= 2
        ·by_cases h8:ρ<= 0
         ·by_cases h9:H<= 4
          ·by_cases h10:a<= 4
           ·clear*-dl yl p4 gain eb h2 h5 h6 h8 h9 h10;(first|lia +qlia|omega)
           ·by_cases h11:t/2<= 1
            ·clear*-tt mh yl exterior ez h2 h3 h4 h8 h11;(first|lia +qlia|omega)
            ·by_cases h12:ρ<= -1
             ·clear*-tt mh yl exterior ez h2 h3 h7 h12;(first|lia +qlia|omega)
             ·clear*-dv tt fp yh ez h6 h10 h11 h12;(first|lia +qlia|omega)
          ·by_cases h10:ρ<= -1
           ·clear*-tt dl yl h2 h7 h9 h10;(first|lia +qlia|omega)
           ·by_cases h11:t/2<= 1
            ·clear*-tt dl yl h2 h8 h9 h11;(first|lia +qlia|omega)
            ·by_cases h12:H<= 5
             ·by_cases h13:t<= 4
              ·clear*-tt dl yl h2 h8 h9 h13;(first|lia +qlia|omega)
              ·clear*-dv tt fp p1 ez h2 h5 h6 h10 h11 h12 h13;(first|lia +qlia|omega)
             ·clear*-dv tt yl p7 h2 h5 h6 h7 h8 h10 h12;(first|lia +qlia|omega)
         ·clear*-dv tt fp yh ez h4 h5 h6 h8;(first|lia +qlia|omega)
        ·by_cases h8:a/2<= 2
         ·clear*-dv tt dl fp p1 ez h2 h6 h7 h8;(first|lia +qlia|omega)
         ·by_cases h9:t/2<= 3
          ·by_cases h10:a/2<= 3
           ·by_cases h11:a<= 6
            ·by_cases h12:ρ<= -1
             ·clear*-dl h2 h11 h12;(first|lia +qlia|omega)
             ·clear*-dv tt fp yh ez h6 h7 h8 h12;(first|lia +qlia|omega)
            ·by_cases h12:ρ<= -2
             ·clear*-dl h2 h10 h12;(first|lia +qlia|omega)
             ·clear*-dv tt fp yl p1 p3 ez h2 h6 h7 h10 h11 h12;(first|lia +qlia|omega)
           ·clear*-dv tt mh fp yl exterior ez h2 h3 h6 h7 h9 h10;(first|lia +qlia|omega)
          ·clear*-dv tt mh dl fp yl yh exterior ez h2 h6 h9;(first|lia +qlia|omega)
       ·by_cases h7:τ/4<= 2
        ·clear*-dv mh dl pl yl p1 exterior ez e8 h2 h3 h6 h7;(first|lia +qlia|omega)
        ·clear*-mh dl pl yl p1 exterior eb ez h2 h3 h7;(first|lia +qlia|omega)
    ·by_cases h4:τ/4<= 1
     ·clear*-ha dv tt mh fp eb h0 h1 h3 h4;(first|lia +qlia|omega)
     ·clear*-ha tt mh dl pl yl exterior fee eb h0 h3 h4;(first|lia +qlia|omega)
theorem joD {h:ℤ} {l:ℕ} (level:h=4) (lev69:l=1):
 zHW ⟨438952,789623,-301239,243060,-763207,763825,400049⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=ucQ 4 τ:=by unfold ucQ;split_ifs<;>(first|lia +qlia|omega)
 interval_cases k
 ·have c:=xcT row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xci row dw lev69 early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xlr row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xas row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xea row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
theorem FBA {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),zHW p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (lev69:l=1) (infty:A+4*R<=W-4):
 wzl W n0 n1 v den E i m:=by
 apply wzl.pair
 · have data:=invoice _ _ (jHL level lev69)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 · have data:=invoice _ _ (joD level lev69)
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
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2) (early:wdd l a ρ τ y t φ):
 441041*(a%2)<=440763*(8*a+20*ρ-8*τ)+772330*H-298434*a+197711*y-790416*τ+1067150*max 0 (τ-4)+8990289:=by
 have e76:τ=4->a=0->H= -1->ρ=1->y=1->t=0->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;(first|lia +qlia|omega))
  have v:=(e.shifted (by (first|lia +qlia|omega))).1 (by decide)
  norm_num [wfi,ufA,zz,wd1] at v<;>(first|lia +qlia|omega)
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-de0;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear*-de0;(first|lia +qlia|omega)
   by_cases hτ:τ=0
   · subst τ;(first|lia +qlia|omega)
   have yp:y=1:=hy.trans (if_pos (by (first|lia +qlia|omega)))
   have pol0:=s.uv5 (by decide) (by (first|lia +qlia|omega))
   norm_num [ubQ.uhx,ubQ.ufX] at pol0
   have ap:a%2=0:=by have:=f.az j.1;(first|lia +qlia|omega)
   by_cases z76:τ=4
   · by_contra! no
     exact e76 z76 (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) yp (by (first|lia +qlia|omega))
   (first|lia +qlia|omega)
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear*-de1;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z-1:=by clear*-de1;(first|lia +qlia|omega)
   subst a;grind -ring
 have big:-4<=8*a+20*ρ-8*τ:=by clear*-d de0 de1;(first|lia +qlia|omega)
 clear*-big ha ht mh hy pol pl;(first|lia +qlia|omega)
theorem uBWc {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2):
 441041*(a%2)<=440763*(8*a+20*ρ-8*τ)+772330*H-298434*a+197711*y-790416*τ+1067150*(if τ=8 then τ else max 0 (τ-4))+4494195+242886*i:=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear*-hn pay de1;(first|lia +qlia|omega)
     subst ρ;have ea:a=4-5*z-1:=by clear*-hn pay de1;(first|lia +qlia|omega)
     subst a;clear*-hn pay ha tt hpos hh dv pl par hy;(first|lia +qlia|omega)
   have hi:8<=τ:=by clear*-hn pay ht dv hpos small;(first|lia +qlia|omega)
   have b:=s.hard (by (first|lia +qlia|omega)) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear*-hn pay de1;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z-1:=by clear*-hn pay de1;(first|lia +qlia|omega)
   subst a
   subst l
   have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
   have bpar:=b.par (by decide);have b2:=b.second rfl;unfold wd1 at b2
   clear*-hn pay ha hi tt hh dv faz fsz fr bpar b2;(first|lia +qlia|omega)
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-hn pay de2;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear*-hn pay de2;(first|lia +qlia|omega)
   subst a;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.az j.1
   clear*-hn pay ha ht tt mh dv pl hy pol f1 de2 fresh az par
   by_cases small:τ=4
   · subst τ;grind -ring
   by_cases eight:τ=8
   · subst τ;grind -ring
   grind -ring
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear*-hn pay de3;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z:=by clear*-hn pay de3;(first|lia +qlia|omega)
   subst a;grind -ring
 have big:4<=8*a+20*ρ-8*τ:=by clear*-hn pay d de1 de2 de3;(first|lia +qlia|omega)
 clear*-hn pay big ha ht mh hy pol pl;(first|lia +qlia|omega)
theorem uBWd {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2):
 441041*(a%2)<=440763*(8*a+20*ρ-8*τ)+772330*H-298434*a+197711*y-790416*τ+1067150*(if τ=8 then τ else max 0 (τ-4))+242886*i:=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases hτ0:τ=0
   · subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;(first|lia +qlia|omega)
   by_cases hτ4:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear*-hn pay de3;(first|lia +qlia|omega)
     subst ρ;have ea:a=4-5*z:=by clear*-hn pay de3;(first|lia +qlia|omega)
     subst a;have:=pos de3;have:=no4 de3 rfl;grind -ring
   have hi:8<=τ:=by clear*-hn pay ht dv hτ0 hτ4;(first|lia +qlia|omega)
   have b:=s.hard (by (first|lia +qlia|omega)) hi (Or.inr ⟨rfl,de3⟩)
   have hgt:0<τ:=by (first|lia +qlia|omega)
   rw[ite_eq_left hgt] at hy;subst y
   have hpos:a+1<=H:=(pos de3).1 hgt
   obtain ⟨z,hz⟩:2∣ρ:=by clear*-hn pay de3;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z:=by clear*-hn pay de3;(first|lia +qlia|omega)
   subst a
   subst l
   have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
   have bpar:=b.par (by decide);have b2:=b.second rfl;unfold wd1 at b2
   clear*-hn pay ha hi tt hpos dv faz fsz fr bpar b2;(first|lia +qlia|omega)
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-hn pay de4;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear*-hn pay de4;(first|lia +qlia|omega)
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;(first|lia +qlia|omega)
   have small:=s.umi (by (first|lia +qlia|omega))
   have bound:τ-5*z-2+1<=H:=by clear*-hn pay small ha ht mh dv hτ0 tt hy;(first|lia +qlia|omega)
   have az:=f.az j.1
   have hiFee:=u2z s j (by (first|lia +qlia|omega)) mh (by split_ifs at hy<;>(first|lia +qlia|omega)) (by split_ifs at hy<;>(first|lia +qlia|omega)) pl
   clear*-hn pay bound ht ha dv hτ0 hy pl az par tt hiFee
   by_cases h4:τ=4
   · subst τ;grind -ring
   have hi:8<=τ:=by (first|lia +qlia|omega)
   have hy1:y=1:=hy.trans (if_pos (by (first|lia +qlia|omega)))
   by_cases h8:τ=8
   · rw[if_pos h8];(first|lia +qlia|omega)
   have h12:12<=τ:=by (first|lia +qlia|omega)
   have fee:=hiFee (by (first|lia +qlia|omega))
   clear*-hn pay bound h12 ha hy1 fee tt
   rw[ite_eq_right (by (first|lia +qlia|omega)),max_eq_right (by (first|lia +qlia|omega))]
   (first|lia +qlia|omega)
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5]
   by_cases zero:τ=0
   · have aa:a<=8:=(pol.resolve_right (by (first|lia +qlia|omega))).2.trans de5.le
     subst τ;(first|lia +qlia|omega)
   have node:=s.umi (by (first|lia +qlia|omega))
   have hy1:y=1:=hy.trans (if_pos (by (first|lia +qlia|omega)))
   have lower:4<=τ:=by (first|lia +qlia|omega)
   have ah:a<=H+1:=by (first|lia +qlia|omega)
   by_cases h4:τ=4
   · have hH:1<=H:=by
       by_contra! he
       have a1:a=1:=by (first|lia +qlia|omega)
       clear*-hn pay de5 h4 a1
       first | lia | omega
     (first|lia +qlia|omega)
   have hi:8<=τ:=by (first|lia +qlia|omega)
   split_ifs<;>(first|lia +qlia|omega)
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6]
   have cases70:=jRl s dv de6
   clear*-hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   ·norm_num;(first|lia +qlia|omega)
   rw[max_eq_right (by (first|lia +qlia|omega))]
   (first|lia +qlia|omega)
 have big:16<=8*a+20*ρ-8*τ:=by clear*-hn pay d de3 de4 de5 de6;(first|lia +qlia|omega)
 have sharp:=s.umi
 clear*-hn pay big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0<;>grind -ring
theorem uBWe {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2):
 441041*(a%2)<=440763*(8*a+20*ρ-8*τ)+772330*H-298434*a+197711*y-790416*τ+1067150*max 0 (τ-4)-4447079:=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.wgB jl
 subst a
 by_cases h0:τ=0
 · subst τ;(first|lia +qlia|omega)
 have yp:y=1:=hy.trans (if_pos (by (first|lia +qlia|omega)))
 by_cases he:τ=4
 · by_cases ed:8*1+20*ρ-8*τ=16
   · have nz:=tr he ed;(first|lia +qlia|omega)
   (first|lia +qlia|omega)
 by_cases he8:τ=8
 · subst τ;(first|lia +qlia|omega)
 have h12:12<=τ:=by (first|lia +qlia|omega)
 by_cases big:24<=τ
 · have fee:=u2z s j (by (first|lia +qlia|omega)) mh (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) pl (by (first|lia +qlia|omega))
   rw[max_eq_right (by (first|lia +qlia|omega))]
   clear*-fee yp tt d big mh
   (first|lia +qlia|omega)
 rcases (show τ=12\/τ=16\/τ=20 by (first|lia +qlia|omega)) with rfl|rfl|rfl<;>first | lia | omega
theorem uBWf {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2):
 441041*(a%2)<=440763*(8*a+20*ρ-8*τ)+772330*H-298434*a+197711*y-790416*τ+1067150*(if τ=8 then τ else max 0 (τ-4)):=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.uuO
 have exclusion (hτ:τ=4) (ha:a=4) (hr:ρ=0) (hh:H=4):False:=
  (s.boost rfl hτ ha hr hh jl).2 lev69
 have gain:=s.boost rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases hi:12<=τ
   · have eq:=yu (by (first|lia +qlia|omega))
     have ah:=(pos (by (first|lia +qlia|omega)) de3).1
     have law:=s.wj0 (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega))
     have big:12<=τ:=hi
     by_cases e:8<=H
     · clear*-big ah e pl eq ha
       first | lia | omega
     have even:a%2=0:=by have oh:=(pos (by (first|lia +qlia|omega)) de3).2;(first|lia +qlia|omega)
     have hh:0<=ρ:=by (first|lia +qlia|omega)
     have neg:a+y+ρ-2*τ<0:=by (first|lia +qlia|omega)
     have ht0:0<=t:=by (first|lia +qlia|omega)
     have cut:a=0->13<=τ:=by intro h0;(first|lia +qlia|omega)
     have bp:0<=ufA a ρ τ y t:=by
       unfold ufA
       clear*-ha tt hh eq mh big
       first | lia | omega
     have bound:2*τ-a-ρ-t-4<=4*φ:=by
       have fee:=law.two lev69
       unfold wfi wd1 at fee
       clear*-big ah e eq ha de3 tt bp fee ht0
       first | lia | omega
     rw[even]
     rw[ite_eq_right (by (first|lia +qlia|omega)),max_eq_right (by (first|lia +qlia|omega))]
     clear*-big ah cut eq ha de3 tt bound dv law j bp neg even lev69
     by_cases zero:a=0
     ·have hi20:20<=τ:=by (first|lia +qlia|omega)
      clear*-big ah eq ha de3 tt bound hi20 zero
      first | lia | omega
     by_cases sml:a=2/\τ=12
     ·have fee:=law.two lev69
      unfold wfi wd1 at fee
      clear*-fee bp sml de3 tt eq ah
      first | lia | omega
     have split:20<=τ\/τ=16\/τ=12:=by (first|lia +qlia|omega)
     rcases split with hi|rfl|rfl
     ·clear*-hi ah eq ha de3 tt bound;(first|lia +qlia|omega)
     ·have p:6<=a:=by (first|lia +qlia|omega)
      clear*-p ah eq de3 tt bound;(first|lia +qlia|omega)
     ·have p:7<=a:=by (first|lia +qlia|omega)
      clear*-p ah eq de3 tt bound;(first|lia +qlia|omega)
   obtain ⟨z,hz⟩:2∣ρ:=by clear*-de3;(first|lia +qlia|omega)
   subst ρ
   have ea:a=τ-5*z:=by clear*-de3;(first|lia +qlia|omega)
   subst a
   grind -ring
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-de4;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz
   subst ρ
   have ea:a=τ-5*z-2:=by clear*-de4;(first|lia +qlia|omega)
   subst a
   have ff:=u2z s j (by (first|lia +qlia|omega)) mh yl yh pl
   by_cases large:12<=τ
   ·have fee:=ff (by (first|lia +qlia|omega))
    have y0:=yu (by (first|lia +qlia|omega))
    rw[ite_eq_right (by (first|lia +qlia|omega)),max_eq_right (by (first|lia +qlia|omega))]
    clear*-fee tt mh ha large y0 pol az dv
    first | lia | omega
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear*-de5;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z+1:=by clear*-de5;(first|lia +qlia|omega)
   subst a;grind -ring
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-de6;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear*-de6;(first|lia +qlia|omega)
   rw [de6] at pol
   have ff:=u2z s j (by (first|lia +qlia|omega)) mh yl yh pl
   clear*-ea mh yl yh pl dv yu ht ha pol az tt par ff
   by_cases nullOrder:τ=0
   ·subst τ;(first|lia +qlia|omega)
   have y0:=yu (by (first|lia +qlia|omega));subst y
   by_cases tiny:τ=4
   ·subst τ;grind -ring
   have large:8<=τ:=by (first|lia +qlia|omega)
   have fee:=ff large
   by_cases eight:τ=8
   ·rw[ite_eq_left eight];(first|lia +qlia|omega)
   rw[ite_eq_right eight,max_eq_right (by (first|lia +qlia|omega))]
   have very:12<=τ:=by (first|lia +qlia|omega)
   have support:a<=12+H:=by (first|lia +qlia|omega)
   clear*-fee tt mh ha very support ea pl dv
   by_cases far:24<=τ
   ·(first|lia +qlia|omega)
   rcases (show τ=12\/τ=16\/τ=20 by (first|lia +qlia|omega)) with rfl|rfl|rfl <;>
    by_cases excess:4<=H<;>try first | lia | omega
   all_goals have zl:-2<=z:=by (first|lia +qlia|omega)
   all_goals have zu:z<=4:=by (first|lia +qlia|omega)
   all_goals interval_cases z<;>(first|lia +qlia|omega)
 have big:16<=8*a+20*ρ-8*τ:=by clear*-d de3 de4 de5 de6;(first|lia +qlia|omega)
 clear*-big ha ht mh yl yh yu pol pl tt dv az exterior
 by_cases e:τ=4
 · subst τ;grind -ring
 by_cases hp:τ=0
 · subst τ;(first|lia +qlia|omega)
 have h8:8<=τ:=by (first|lia +qlia|omega)
 (first|lia +qlia|omega)
theorem uBYU {h:ℤ} {l:ℕ} (level:h=4) (lev69:l=2):
 zHW ⟨440763,772330,-298434,197711,-790416,1067150,0⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=ucQ 4 τ:=by unfold ucQ;split_ifs<;>(first|lia +qlia|omega)
 interval_cases k
 ·have c:=uBWb row dw lev69 early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWc row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWd row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWe row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWf row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
theorem uChF {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),zHW p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (lev69:l=2) (infty:A+4*R<=W-4):
 Rate.paid un9 4316500 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (uBYU level lev69)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
theorem uBWg {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2) (early:wdd l a ρ τ y t φ):
 441041*(a%2)<=429683*(8*a+20*ρ-8*τ)+852534*H-289998*a+193592*y-837356*τ+1115400*max 0 (τ-4)+8990289:=by
 have e76:τ=4->a=0->H= -1->ρ=1->y=1->t=0->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;(first|lia +qlia|omega))
  have v:=(e.shifted (by (first|lia +qlia|omega))).1 (by decide)
  norm_num [wfi,ufA,zz,wd1] at v<;>(first|lia +qlia|omega)
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-de0;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear*-de0;(first|lia +qlia|omega)
   by_cases hτ:τ=0
   · subst τ;(first|lia +qlia|omega)
   have yp:y=1:=hy.trans (if_pos (by (first|lia +qlia|omega)))
   have pol0:=s.uv5 (by decide) (by (first|lia +qlia|omega))
   norm_num [ubQ.uhx,ubQ.ufX] at pol0
   have ap:a%2=0:=by have:=f.az j.1;(first|lia +qlia|omega)
   by_cases z76:τ=4
   · by_contra! no
     exact e76 z76 (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) yp (by (first|lia +qlia|omega))
   (first|lia +qlia|omega)
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear*-de1;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z-1:=by clear*-de1;(first|lia +qlia|omega)
   subst a;grind -ring
 have big:-4<=8*a+20*ρ-8*τ:=by clear*-d de0 de1;(first|lia +qlia|omega)
 clear*-big ha ht mh hy pol pl;(first|lia +qlia|omega)
theorem uBWh {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2):
 441041*(a%2)<=429683*(8*a+20*ρ-8*τ)+852534*H-289998*a+193592*y-837356*τ+1115400*(if τ=8 then τ else max 0 (τ-4))+4494195+0*i:=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear*-hn pay de1;(first|lia +qlia|omega)
     subst ρ;have ea:a=4-5*z-1:=by clear*-hn pay de1;(first|lia +qlia|omega)
     subst a;clear*-hn pay ha tt hpos hh dv pl par hy;(first|lia +qlia|omega)
   have hi:8<=τ:=by clear*-hn pay ht dv hpos small;(first|lia +qlia|omega)
   have b:=s.hard (by (first|lia +qlia|omega)) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear*-hn pay de1;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z-1:=by clear*-hn pay de1;(first|lia +qlia|omega)
   subst a
   subst l
   have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
   have bpar:=b.par (by decide);have b2:=b.second rfl;unfold wd1 at b2
   clear*-hn pay ha hi tt hh dv faz fsz fr bpar b2;(first|lia +qlia|omega)
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-hn pay de2;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear*-hn pay de2;(first|lia +qlia|omega)
   subst a;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.az j.1
   clear*-hn pay ha ht tt mh dv pl hy pol f1 de2 fresh az par
   by_cases small:τ=4
   · subst τ;grind -ring
   by_cases eight:τ=8
   · subst τ;grind -ring
   grind -ring
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear*-hn pay de3;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z:=by clear*-hn pay de3;(first|lia +qlia|omega)
   subst a;grind -ring
 have big:4<=8*a+20*ρ-8*τ:=by clear*-hn pay d de1 de2 de3;(first|lia +qlia|omega)
 clear*-hn pay big ha ht mh hy pol pl;(first|lia +qlia|omega)
theorem uBWi {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2):
 441041*(a%2)<=429683*(8*a+20*ρ-8*τ)+852534*H-289998*a+193592*y-837356*τ+1115400*(if τ=8 then τ else max 0 (τ-4))+0*i:=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases hτ0:τ=0
   · subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;(first|lia +qlia|omega)
   by_cases hτ4:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear*-hn pay de3;(first|lia +qlia|omega)
     subst ρ;have ea:a=4-5*z:=by clear*-hn pay de3;(first|lia +qlia|omega)
     subst a;have:=pos de3;have:=no4 de3 rfl;grind -ring
   have hi:8<=τ:=by clear*-hn pay ht dv hτ0 hτ4;(first|lia +qlia|omega)
   have b:=s.hard (by (first|lia +qlia|omega)) hi (Or.inr ⟨rfl,de3⟩)
   have hgt:0<τ:=by (first|lia +qlia|omega)
   rw[ite_eq_left hgt] at hy;subst y
   have hpos:a+1<=H:=(pos de3).1 hgt
   obtain ⟨z,hz⟩:2∣ρ:=by clear*-hn pay de3;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z:=by clear*-hn pay de3;(first|lia +qlia|omega)
   subst a
   subst l
   have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
   have bpar:=b.par (by decide);have b2:=b.second rfl;unfold wd1 at b2
   clear*-hn pay ha hi tt hpos dv faz fsz fr bpar b2;(first|lia +qlia|omega)
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-hn pay de4;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear*-hn pay de4;(first|lia +qlia|omega)
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;(first|lia +qlia|omega)
   have small:=s.umi (by (first|lia +qlia|omega))
   have bound:τ-5*z-2+1<=H:=by clear*-hn pay small ha ht mh dv hτ0 tt hy;(first|lia +qlia|omega)
   have az:=f.az j.1
   have hiFee:=u2z s j (by (first|lia +qlia|omega)) mh (by split_ifs at hy<;>(first|lia +qlia|omega)) (by split_ifs at hy<;>(first|lia +qlia|omega)) pl
   clear*-hn pay bound ht ha dv hτ0 hy pl az par tt hiFee
   by_cases h4:τ=4
   · subst τ;grind -ring
   have hi:8<=τ:=by (first|lia +qlia|omega)
   have hy1:y=1:=hy.trans (if_pos (by (first|lia +qlia|omega)))
   by_cases h8:τ=8
   · rw[if_pos h8];(first|lia +qlia|omega)
   have h12:12<=τ:=by (first|lia +qlia|omega)
   have fee:=hiFee (by (first|lia +qlia|omega))
   clear*-hn pay bound h12 ha hy1 fee tt
   rw[ite_eq_right (by (first|lia +qlia|omega)),max_eq_right (by (first|lia +qlia|omega))]
   (first|lia +qlia|omega)
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5]
   by_cases zero:τ=0
   · have aa:a<=8:=(pol.resolve_right (by (first|lia +qlia|omega))).2.trans de5.le
     subst τ;(first|lia +qlia|omega)
   have node:=s.umi (by (first|lia +qlia|omega))
   have hy1:y=1:=hy.trans (if_pos (by (first|lia +qlia|omega)))
   have lower:4<=τ:=by (first|lia +qlia|omega)
   have ah:a<=H+1:=by (first|lia +qlia|omega)
   by_cases h4:τ=4
   · have hH:1<=H:=by
       by_contra! he
       have a1:a=1:=by (first|lia +qlia|omega)
       clear*-hn pay de5 h4 a1
       first | lia | omega
     (first|lia +qlia|omega)
   have hi:8<=τ:=by (first|lia +qlia|omega)
   split_ifs<;>(first|lia +qlia|omega)
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6]
   have cases70:=jRl s dv de6
   clear*-hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   ·norm_num;(first|lia +qlia|omega)
   rw[max_eq_right (by (first|lia +qlia|omega))]
   (first|lia +qlia|omega)
 have big:16<=8*a+20*ρ-8*τ:=by clear*-hn pay d de3 de4 de5 de6;(first|lia +qlia|omega)
 have sharp:=s.umi
 clear*-hn pay big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0<;>grind -ring
theorem uBWj {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2):
 441041*(a%2)<=429683*(8*a+20*ρ-8*τ)+852534*H-289998*a+193592*y-837356*τ+1115400*max 0 (τ-4)-4447079:=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.wgB jl
 subst a
 by_cases h0:τ=0
 · subst τ;(first|lia +qlia|omega)
 have yp:y=1:=hy.trans (if_pos (by (first|lia +qlia|omega)))
 by_cases he:τ=4
 · by_cases ed:8*1+20*ρ-8*τ=16
   · have nz:=tr he ed;(first|lia +qlia|omega)
   (first|lia +qlia|omega)
 by_cases he8:τ=8
 · subst τ;(first|lia +qlia|omega)
 have h12:12<=τ:=by (first|lia +qlia|omega)
 by_cases big:24<=τ
 · have fee:=u2z s j (by (first|lia +qlia|omega)) mh (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) pl (by (first|lia +qlia|omega))
   rw[max_eq_right (by (first|lia +qlia|omega))]
   clear*-fee yp tt d big mh
   (first|lia +qlia|omega)
 rcases (show τ=12\/τ=16\/τ=20 by (first|lia +qlia|omega)) with rfl|rfl|rfl<;>first | lia | omega
theorem uBWk {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (lev69:l=2):
 441041*(a%2)<=429683*(8*a+20*ρ-8*τ)+852534*H-289998*a+193592*y-837356*τ+1115400*(if τ=8 then τ else max 0 (τ-4)):=by
 have jl:1<=l/\l<=2:=by rw[lev69];decide
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.uuO
 have exclusion (hτ:τ=4) (ha:a=4) (hr:ρ=0) (hh:H=4):False:=
  (s.boost rfl hτ ha hr hh jl).2 lev69
 have gain:=s.boost rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases hi:12<=τ
   · have eq:=yu (by (first|lia +qlia|omega))
     have ah:=(pos (by (first|lia +qlia|omega)) de3).1
     have law:=s.wj0 (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega))
     have big:12<=τ:=hi
     by_cases e:8<=H
     · clear*-big ah e pl eq ha
       first | lia | omega
     have even:a%2=0:=by have oh:=(pos (by (first|lia +qlia|omega)) de3).2;(first|lia +qlia|omega)
     have hh:0<=ρ:=by (first|lia +qlia|omega)
     have neg:a+y+ρ-2*τ<0:=by (first|lia +qlia|omega)
     have ht0:0<=t:=by (first|lia +qlia|omega)
     have cut:a=0->13<=τ:=by intro h0;(first|lia +qlia|omega)
     have bp:0<=ufA a ρ τ y t:=by
       unfold ufA
       clear*-ha tt hh eq mh big
       first | lia | omega
     have bound:2*τ-a-ρ-t-4<=4*φ:=by
       have fee:=law.two lev69
       unfold wfi wd1 at fee
       clear*-big ah e eq ha de3 tt bp fee ht0
       first | lia | omega
     rw[even]
     rw[ite_eq_right (by (first|lia +qlia|omega)),max_eq_right (by (first|lia +qlia|omega))]
     clear*-big ah cut eq ha de3 tt bound dv law j bp neg even lev69
     by_cases zero:a=0
     ·have hi20:20<=τ:=by (first|lia +qlia|omega)
      clear*-big ah eq ha de3 tt bound hi20 zero
      first | lia | omega
     by_cases sml:a=2/\τ=12
     ·have fee:=law.two lev69
      unfold wfi wd1 at fee
      clear*-fee bp sml de3 tt eq ah
      first | lia | omega
     have split:20<=τ\/τ=16\/τ=12:=by (first|lia +qlia|omega)
     rcases split with hi|rfl|rfl
     ·clear*-hi ah eq ha de3 tt bound;(first|lia +qlia|omega)
     ·have p:6<=a:=by (first|lia +qlia|omega)
      clear*-p ah eq de3 tt bound;(first|lia +qlia|omega)
     ·have p:7<=a:=by (first|lia +qlia|omega)
      clear*-p ah eq de3 tt bound;(first|lia +qlia|omega)
   obtain ⟨z,hz⟩:2∣ρ:=by clear*-de3;(first|lia +qlia|omega)
   subst ρ
   have ea:a=τ-5*z:=by clear*-de3;(first|lia +qlia|omega)
   subst a
   grind -ring
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-de4;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz
   subst ρ
   have ea:a=τ-5*z-2:=by clear*-de4;(first|lia +qlia|omega)
   subst a
   have ff:=u2z s j (by (first|lia +qlia|omega)) mh yl yh pl
   by_cases large:12<=τ
   ·have fee:=ff (by (first|lia +qlia|omega))
    have y0:=yu (by (first|lia +qlia|omega))
    rw[ite_eq_right (by (first|lia +qlia|omega)),max_eq_right (by (first|lia +qlia|omega))]
    clear*-fee tt mh ha large y0 pol az dv
    first | lia | omega
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear*-de5;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z+1:=by clear*-de5;(first|lia +qlia|omega)
   subst a;grind -ring
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-de6;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear*-de6;(first|lia +qlia|omega)
   rw [de6] at pol
   have ff:=u2z s j (by (first|lia +qlia|omega)) mh yl yh pl
   clear*-ea mh yl yh pl dv yu ht ha pol az tt par ff
   by_cases nullOrder:τ=0
   ·subst τ;(first|lia +qlia|omega)
   have y0:=yu (by (first|lia +qlia|omega));subst y
   by_cases tiny:τ=4
   ·subst τ;grind -ring
   have large:8<=τ:=by (first|lia +qlia|omega)
   have fee:=ff large
   by_cases eight:τ=8
   ·rw[ite_eq_left eight];(first|lia +qlia|omega)
   rw[ite_eq_right eight,max_eq_right (by (first|lia +qlia|omega))]
   have very:12<=τ:=by (first|lia +qlia|omega)
   have support:a<=12+H:=by (first|lia +qlia|omega)
   clear*-fee tt mh ha very support ea pl dv
   by_cases far:24<=τ
   ·(first|lia +qlia|omega)
   rcases (show τ=12\/τ=16\/τ=20 by (first|lia +qlia|omega)) with rfl|rfl|rfl <;>
    by_cases excess:4<=H<;>try first | lia | omega
   all_goals have zl:-2<=z:=by (first|lia +qlia|omega)
   all_goals have zu:z<=4:=by (first|lia +qlia|omega)
   all_goals interval_cases z<;>(first|lia +qlia|omega)
 have big:16<=8*a+20*ρ-8*τ:=by clear*-d de3 de4 de5 de6;(first|lia +qlia|omega)
 clear*-big ha ht mh yl yh yu pol pl tt dv az exterior
 by_cases e:τ=4
 · subst τ;grind -ring
 by_cases hp:τ=0
 · subst τ;(first|lia +qlia|omega)
 have h8:8<=τ:=by (first|lia +qlia|omega)
 (first|lia +qlia|omega)
theorem uBYV {h:ℤ} {l:ℕ} (level:h=4) (lev69:l=2):
 zHW ⟨429683,852534,-289998,193592,-837356,1115400,0⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=ucQ 4 τ:=by unfold ucQ;split_ifs<;>(first|lia +qlia|omega)
 interval_cases k
 ·have c:=uBWg row dw lev69 early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWh row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWi row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWj row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWk row dw lev69;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
theorem uChG {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),zHW p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (lev69:l=2) (infty:A+4*R<=W-4):
 Rate.paid upR 4274806 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (uBYV level lev69)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
theorem Fzl {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),zHW p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (lev69:l=2) (infty:A+4*R<=W-4):
 wzl W n0 n1 v den E i m:=by
 exact wzl.pair (uChF b invoice level lev69 infty) (uChG b invoice level lev69 infty)
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBeta9bTwo69
