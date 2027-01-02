import ProximityPrize.SubmissionBinaryLower.BPSplitDeep78
import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
set_option Elab.async false
set_option linter.all false
section ProofsBetaLocal10Step63
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
private theorem cgQ{a ρ τ:ℤ}(h:8*a+20*ρ-8*τ=0) :
 ∃ z,ρ=2*z/\a=τ-5*z:=⟨ρ/2,by omega,by omega⟩
private theorem bCI{a ρ τ k:ℤ}(h:8*a+20*ρ-8*τ=8*k) :
 ∃ z,ρ=2*z/\a=τ-5*z+k:=⟨ρ/2,by omega,by omega⟩
private theorem eJ7{a ρ τ:ℤ}(h:8*a+20*ρ-8*τ=4) :
 ∃ z,ρ=2*z+1/\a=τ-5*z-2:=⟨(ρ-1)/2,by omega,by omega⟩
private theorem b6y{a ρ τ k:ℤ}(h:8*a+20*ρ-8*τ=8*k+4) :
 ∃ z,ρ=2*z+1/\a=τ-5*z+k-2:=⟨(ρ-1)/2,by omega,by omega⟩
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
private theorem bWo{k l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site k l a H ρ τ y t φ i m)(lev:l=0)(dv:4∣τ)
 (lo:-12<=8*a+20*ρ-8*τ)(mh:-1<=H)(yl:0<=y)(yh:y<=1)(pl:-1<=φ):
 τ<=4\/2*τ-a-y-ρ-2<=2*φ:=by
 by_cases h:τ<=4
 ·exact .inl h
 right
 have EV:8<=τ:=by omega
 have ha:=s.ha
 have tt:=s.intt
 have nt:0<=t:=by omega
 have bp:0<=Sk a ρ τ y t:=by
  unfold Sk
  clear*-ha lo EV tt mh yl yh
  lia
 have z:=(s.aoP (by omega) EV).zero lev
 unfold afN at z
 clear*-pl nt bp z
 omega
theorem iLy{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=436460*(8*a+20*ρ-8*τ)+698468*H-190148*a+319141*y-852621*τ+895576*max 0 (τ-4)+459069*φ+8952820:=by
 have e76:τ=4->a=0->H= -1→ρ=1->y=1->t=0->2<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=aot.law (by unfold uiu Sk;omega)
  have v:=e.first jl
  norm_num [afN,Sk,zz,XB] at v<;>lia
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain⟨d,Bk⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain⟨pl,par⟩:=f.auk jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 ·rw[de0];obtain⟨z,rfl,rfl⟩:=b6y (k:=(-2)) de0;lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 ·rw[de1];obtain⟨z,rfl,rfl⟩:=bCI (k:=(-1)) de1;lia
 have EV:-4<=8*a+20*ρ-8*τ:=by clear*-d de0 de1;lia
 clear*-EV ha ht mh hy Bk pl;lia
private theorem dwO{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0)(aot:aa8 l a ρ τ y t φ):
 (448826*(a%2)<=436460*(8*a+20*ρ-8*τ)+698468*H-190148*a+319141*y-852621*τ+895576*(if τ=8 then τ else max 0 (τ-4))+459069*φ+4475430+239696*i) /\
 (448826*(a%2)<=435002*(8*a+20*ρ-8*τ)+728123*H-208139*a+302988*y-822592*τ+913868*(if τ=8 then τ else max 0 (τ-4))+417289*φ+4475430) /\
 (448826*(a%2)<=442036*(8*a+20*ρ-8*τ)+766433*H-302721*a+247471*y-808013*τ+746155*(if τ=8 then τ else max 0 (τ-4))+542212*φ+4475430+239696*i) /\
 (448826*(a%2)<=440100*(8*a+20*ρ-8*τ)+780270*H-301070*a+245231*y-781808*τ+752870*(if τ=8 then τ else max 0 (τ-4))+556089*φ+4475430):=by
 have first78:τ=4->a=3->H=4→ρ=0->y=1->t=4->3<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=aot.law (by unfold uiu Sk;omega)
  have v:=e.first jl
  norm_num [afN,Sk,zz,XB] at v<;>lia
 have second78:τ=4->a=1->H=2→ρ=1->y=1->t=2->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=aot.law (by unfold uiu Sk;omega)
  have v:=e.agX.1 (by decide)
  norm_num [zz] at v
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have hn:=s.nn
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain⟨d,Bk,neg,first,tr⟩:=s.o rfl
 have fl:=s.fl (by omega)
 have fp:=fl.a jl
 have pl:=(fl.auk (by omega)).1
 have pay:=s.one rfl
 have kO:=bWo s jl dv (by omega) mh (by split_ifs at hy<;>omega) (by split_ifs at hy<;>omega) pl
 generalize hd:8*a+20*ρ-8*τ=D at d Bk neg first ⊢
 by_cases hi:8<=τ
 ·have y1:y=1:=hy.trans (if_pos (by omega))
  subst y
  have bound:a<=D+H+3\/4*a<=D+4*H+12:=by clear*-Bk mh hi;omega
  have fw:=kO.resolve_left (by omega)
  have jS:32*τ-12*a-D-60<=40*φ:=by clear*-fw hd;omega
  have ev:τ=8\/12<=τ:=by clear*-hi dv;omega
  have common:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by split_ifs<;>omega
  by_cases pos:0<=D
  ·have bd:a<=D+H+3:=by clear*-bound pos;omega
   clear*-pos bd mh jS hi pl hn common
   generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at common ⊢
   lia
  by_cases minus:D= -8
  ·have ah:=(neg minus).2
   rw[minus] at jS ⊢
   clear*-ah ha hi jS hn common
   generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at common ⊢
   lia
  have eq:D= -4:=by clear*-hd d pos minus;omega
  rw[eq] at bound jS ⊢
  have ah:a<=H+1:=by clear*-tt bound hi ha mh;omega
  clear*-ah mh ha hi jS ev hn
  rcases ev with e|e
  ·rw[if_pos e];lia
  rw[if_neg (by omega:τ≠8),max_eq_right (by omega:0<=τ-4)]
  lia
 have small:τ=0\/τ=4:=by clear*-dv ht hi;omega
 rw[if_neg (by omega:τ≠8),max_eq_left (by omega)]
 rcases small with rfl|rfl
 ·rw[if_neg (by decide)] at hy
  subst y
  have bd:a<=D+11:=by clear*-Bk;omega
  have pos: -4<=D:=by clear*-d neg hd;omega
  by_cases EV:8<=D
  ·clear*-EV mh pl bd hn;lia
  by_cases minus:D= -4
  ·have lim:=(first minus).1 rfl
   have alt:a=2\/a=7:=by clear*-minus hd bd ha;omega
   rw[minus]
   clear*-tt mh pl lim alt hn
   lia
  by_cases eq:D=0
  ·have alt:a<=5\/a=10:=by clear*-eq hd bd;omega
   rw[eq]
   clear*-tt mh pl alt hn;lia
  have eq:D=4:=by clear*-pos minus eq hd EV;omega
  have alt:a<=13:=by clear*-hd eq bd;omega
  rw[eq]
  clear*-mh pl alt hn;lia
 rw[if_pos (by decide)] at hy
 subst y
 have bd:a<=D\/4*a<=D+4*H+12:=by clear*-Bk;omega
 by_cases EV:4<=D
 ·clear*-bd EV mh pl hn;lia
 by_cases minus:D= -8
 ·have ah:=(neg minus).2
  have alt:a=3\/8<=a:=by clear*-minus hd ha;omega
  rw[minus]
  rcases alt with eq|ge
  ·have r:ρ=0:=by clear*-minus hd eq;omega
   have bonus:H=4->3<=φ:=fun h=>first78 rfl eq h r rfl (by omega)
   have even:0<=φ:=by clear*-fp eq r;omega
   have hp:=pay (by omega) (by omega) (by decide)
   clear*-bonus hp tt eq ah even;lia
  clear*-ah ge pl hn;lia
 by_cases z:D=0
 ·have alt:4<=a:=by clear*-hd ha z;omega
  rw[z] at bd ⊢
  clear*-bd alt pl hn;lia
 have eq:D= -4:=by clear*-hd d minus EV z;omega
 rw[eq] at bd ⊢
 have alt:a=1\/a=6\/11<=a:=by clear*-eq hd ha;omega
 have ah:a<=H+1:=by clear*-tt bd ha;omega
 rcases alt with eq1|eq6|ge
 ·have r:ρ=1:=by clear*-eq1 hd eq;omega
  have low:=(first eq).2 rfl eq1
  have h:H≠2:=fun hh=>second78 rfl eq1 hh r rfl (by omega)
  clear*-eq1 tt h low pl hn;lia
 ·have r:ρ= -1:=by clear*-eq6 hd eq;omega
  have even:0<=φ:=by clear*-eq6 r fp;omega
  have hp:=pay (by omega) (by omega) (by decide)
  clear*-even hp eq6 ah;lia
 clear*-ah ge pl hn;lia
theorem iLA{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=436460*(8*a+20*ρ-8*τ)+698468*H-190148*a+319141*y-852621*τ+895576*(if τ=8 then τ else max 0 (τ-4))+459069*φ+4475430+239696*i:=(dwO s dv jl aot).1
set_option maxHeartbeats 3000000 in
theorem iLC{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=436460*(8*a+20*ρ-8*τ)+698468*H-190148*a+319141*y-852621*τ+895576*(if τ=8 then τ else max 0 (τ-4))+459069*φ+239696*i:=by
 have e76:τ=4->a=2->H=3→ρ=1->y=1->t=3->3<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=aot.law (by unfold uiu Sk;omega)
  have v:=e.first jl
  norm_num [afN,Sk,zz,XB] at v<;>lia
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
 have fp:=floor.a jl
 have kO:=bWo s jl dv (by clear*-base;omega) (by clear*-mh;omega) yl yh pl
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
 ·by_cases h1:(a+y+ρ-2*τ)/2<=-1
  ·by_cases h2:τ/4<=0
   ·clear*-ha dv dl yl h1 h2;lia
   ·by_cases h3:(a+y+ρ-2*τ)/2<=-3
    ·by_cases h4:ρ<=1
     ·by_cases h5:τ/4<=1
      ·clear*-dv dl hy h2 h3 h4 h5;lia
      ·clear*-hn mh dl hy sharp kO eb h3 h4 h5;lia
     ·by_cases h5:τ/4<=1
      ·by_cases h6:t<=0
       ·clear*-ha tt mh hy h2 h6;lia
       ·clear*-ha dv hn tt pl yh eb h0 h4 h5 h6;lia
      ·clear*-ha ht dv hn tt mh dl hy sharp kO pl yl yh eb ez e8 h0 h3 h4 h5;lia
    ·by_cases h4:a/2<=1
     ·by_cases h5:H<=2
      ·by_cases h6:a/2<=0
       ·clear*-hn mh pl yh eb h2 h3 h6;lia
       ·by_cases h7:a<=2
        ·by_cases h8:t<=2
         ·have yn:y=1:=by clear*-hy h2;rw[hy,if_pos (by omega)]
          have ah:a=2/\H=1:=by clear*-tt mh yn h6 h7 h8;omega
          have sp:=sharp (by omega)
          clear*-hn ah yn sp eb pl h2
          rcases sp with h|h|h<;>omega
         ·clear*-tt yh h5 h7 h8;lia
        ·clear*-hn mh fp sharp yh eb h2 h3 h4 h5 h6 h7;lia
      ·by_cases h6:ρ<=0
       ·clear*-dl h2 h4 h6;lia
       ·clear*-ha dv hn tt mh dl hy fp sharp fresh e76 yl yh pl eb h2 h3 h5 h6;by_cases z76:τ=4<;>lia
     ·by_cases h5:(a+y+ρ-2*τ)/2<=-2
      ·by_cases h6:τ/4<=1
       ·clear*-dv dl hy no4 h2 h4 h5 h6;lia
       ·clear*-ha ht dv fp hy tt hn mh dl Bk kO yh eb h3 h6;omega
      ·clear*-hn mh dl pl fp sharp yh eb h1 h2 h4 h5;lia
  ·by_cases h2:τ/4<=0
   ·by_cases h3:a/2<=0
    ·by_cases h4:ρ<=-1
     ·clear*-ht dl h3 h4;lia
     ·clear*-ha dv hn mh fp hy ez h0 h1 h2 h4;lia
    ·by_cases h4:(a+y+ρ-2*τ)/2<=0
     ·clear*-dv dl yl h2 h3 h4;lia
     ·clear*-ht dv hn mh fp hy Bk ez h2 h4;lia
   ·clear*-ha hn mh dl fp sharp yh eb h1 h2;lia
theorem iLE{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0):
 448826*(a%2)<=436460*(8*a+20*ρ-8*τ)+698468*H-190148*a+319141*y-852621*τ+895576*max 0 (τ-4)+459069*φ-4446075:=by
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain⟨pl,par⟩:=f.auk jl
 have dLP:=bWo s j dv (by omega) (by omega) (by split_ifs at hy<;>omega) (by split_ifs at hy<;>omega) pl
 lia
private theorem dw8{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0):
 ((448826*(a%2)<=436460*(8*a+20*ρ-8*τ)+698468*H-190148*a+319141*y-852621*τ+895576*(if τ=8 then τ else max 0 (τ-4))+459069*φ) /\
 (448826*(a%2)<=435002*(8*a+20*ρ-8*τ)+728123*H-208139*a+302988*y-822592*τ+913868*(if τ=8 then τ else max 0 (τ-4))+417289*φ)) /\
 ((448826*(a%2)<=442036*(8*a+20*ρ-8*τ)+766433*H-302721*a+247471*y-808013*τ+746155*(if τ=8 then τ else max 0 (τ-4))+542212*φ) /\
 (448826*(a%2)<=440100*(8*a+20*ρ-8*τ)+780270*H-301070*a+245231*y-781808*τ+752870*(if τ=8 then τ else max 0 (τ-4))+556089*φ)):=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have mh:=s.mid (by decide)
 obtain⟨⟨yl,yh⟩,yu,d,_,Bk,_,_,_,_⟩:=s.out rfl
 have ext:=s.uuO
 have fl:=s.fl (by subst l;decide)
 have pk:=fl.a jl
 have pl:-1<=φ:=by clear*-pk;omega
 have lo:a<=8*a+20*ρ-8*τ+3*y+H:=by clear*-d Bk mh yl;omega
 by_cases high:8<=τ
 · have kO:=bWo s jl dv (by omega) (by omega) yl yh pl
   have y0:=yu (by omega)
   subst y
   rw[max_eq_right (by omega:0<=τ-4)]
   have alt:3*a<=8*a+20*ρ-8*τ+3*H\/a+16*τ<=8*a+20*ρ-8*τ:=by clear*-ext mh d;omega
   clear*-high dv mh ha d lo kO pl alt
   by_cases e:τ=8
   ·rw[if_pos e]
    have paid:=kO.resolve_left (by omega)
    rcases alt with h|h
    ·clear*-h paid d e mh
     constructor<;>lia
    clear*-h e mh pl ha
    constructor<;>lia
   have next:12<=τ:=by omega
   rw[if_neg e]
   have paid:=kO.resolve_left (by omega)
   rcases alt with h|h
   ·clear*-h paid d next mh
    constructor<;>lia
   clear*-h next mh pl ha
   constructor<;>lia
 have ht0:τ=0 \/ τ=4:=by clear*-high ht dv;omega
 rw[if_neg (by omega:τ≠8),max_eq_left (by omega)]
 rcases ht0 with rfl|rfl
 · obtain⟨ez,aq⟩ :(8*a+20*ρ-8*0=0->a=0)/\(8*a+20*ρ-8*0=4->a<=3\/8<=a):=by
    exact⟨fun e=>(s.extra rfl).2.2.1 e rfl,by clear*-ha;omega⟩
   clear*-ez aq d mh ha yl yh tt lo pl pk Bk
   by_cases sm:8*a+20*ρ-8*0<12
   ·by_cases z:8*a+20*ρ-8*0=0
    ·have az:=ez z
     have sz:y<=H/\-y<=φ:=by clear*-az z tt yl yh pk mh;omega
     rw[z,az]
     clear*-sz mh yl
     lia
    by_cases h4:8*a+20*ρ-8*0=4
    ·have alt:=aq h4
     rw[h4] at Bk ⊢
     have bd:a<=2+H+y:=by clear*-alt tt Bk mh yl yh;omega
     clear*-bd mh yl yh pl
     lia
    have h8:8*a+20*ρ-8*0=8:=by clear*-sm h4 z d;omega
    have alt:a<=6\/a=11\/16<=a:=by clear*-h8;omega
    have bd:a<=6+H\/a=11 /\ ρ= -4/\y=1:=by clear*-mh alt h8 Bk yh;omega
    rw[h8]
    clear*-bd mh yl yh pl pk
    lia
   clear*-sm mh ha yl yh lo pl
   lia
 have y0:=yu (by decide)
 subst y
 have two:=s.fqY rfl
 have axe (a4:a=4)(r:ρ=0)(h:H=4):3<=φ:=(s.lI rfl rfl a4 r h (by omega)).1
 have parity80:=(s.out rfl).2.2.2.2.2.1 (by decide)
 clear*-d mh ha tt pk pl ext two axe parity80
 by_cases sm:8*a+20*ρ-8*4<12
 · have bound:4*a<=8*a+20*ρ-8*4+4*H:=by clear*-ext ha mh sm;omega
   clear ext
   by_cases aaD:8*a+20*ρ-8*4=8
   ·have:a=0\/5<=a:=by clear*-aaD ha;omega
    lia
   by_cases four:8*a+20*ρ-8*4=4
   ·have:a=2\/7<=a:=by clear*-four ha;omega
    have:=two four
    lia
   have zero:8*a+20*ρ-8*4=0:=by clear*-sm aaD four d;omega
   have:a=4\/9<=a:=by clear*-zero ha;omega
   have clean:=(parity80 zero).2;omega
 clear*-sm ha mh ext pl
 lia
theorem iLG{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0):
 448826*(a%2)<=436460*(8*a+20*ρ-8*τ)+698468*H-190148*a+319141*y-852621*τ+895576*(if τ=8 then τ else max 0 (τ-4))+459069*φ:=(dw8 s dv jl).1.1
theorem iEM{h:ℤ}{l:ℕ}(level:h=4)(jl:l=0):
 aSs ⟨436460,698468,-190148,319141,-852621,895576,459069⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv aot
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=BG 4 τ:=by unfold BG;split_ifs<;>omega
 interval_cases k
 ·have c:=iLy row dw jl aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iLA row dw jl aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iLC row dw jl aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iLE row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iLG row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
theorem iLz{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0):
 448826*(a%2)<=435002*(8*a+20*ρ-8*τ)+728123*H-208139*a+302988*y-822592*τ+913868*max 0 (τ-4)+417289*φ+8952820:=by
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain⟨d,Bk⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain⟨pl,par⟩:=f.auk jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 ·rw[de0];obtain⟨z,rfl,rfl⟩:=b6y (k:=(-2)) de0;lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 ·rw[de1];obtain⟨z,rfl,rfl⟩:=bCI (k:=(-1)) de1;lia
 have EV:-4<=8*a+20*ρ-8*τ:=by clear*-d de0 de1;lia
 clear*-EV ha ht mh hy Bk pl;lia
theorem iLB{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=435002*(8*a+20*ρ-8*τ)+728123*H-208139*a+302988*y-822592*τ+913868*(if τ=8 then τ else max 0 (τ-4))+417289*φ+4475430:=(dwO s dv jl aot).2.1
set_option maxHeartbeats 3000000 in
theorem iLD{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0):
 448826*(a%2)<=435002*(8*a+20*ρ-8*τ)+728123*H-208139*a+302988*y-822592*τ+913868*(if τ=8 then τ else max 0 (τ-4))+417289*φ:=by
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
 have fp:=floor.a jl
 have kO:=bWo s jl dv (by clear*-base;omega) (by clear*-mh;omega) yl yh pl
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
 ·by_cases h1:(a+y+ρ-2*τ)/2<=-1
  ·by_cases h2:τ/4<=0
   ·clear*-ha dv dl yl h1 h2;lia
   ·by_cases h3:(a+y+ρ-2*τ)/2<=-3
    ·by_cases h4:ρ<=1
     ·by_cases h5:τ/4<=1
      ·clear*-dv dl hy h2 h3 h4 h5;lia
      ·clear*-hn mh dl hy sharp kO eb h3 h4 h5;lia
     ·by_cases h5:τ/4<=1
      ·by_cases h6:t<=0
       ·clear*-ha tt mh hy h2 h6;lia
       ·clear*-ha dv hn tt pl yh eb h0 h4 h5 h6;lia
      ·clear*-ha hn mh dl hy sharp kO yl eb h0 h3 h4 h5;lia
    ·by_cases h4:a/2<=1
     ·by_cases h5:H<=2
      ·by_cases h6:a/2<=0
       ·clear*-hn mh pl yh eb h2 h3 h6;lia
       ·by_cases h7:a<=2
        ·by_cases h8:t<=2
         ·clear*-hn tt mh pl sharp eb h1 h2 h3 h6 h7 h8;lia
         ·clear*-tt yh h5 h7 h8;lia
        ·clear*-hn mh fp sharp yh eb h2 h3 h4 h5 h6 h7;lia
      ·by_cases h6:ρ<=0
       ·clear*-dl h2 h4 h6;lia
       ·clear*-hn fp yh eb h2 h3 h5 h6;lia
     ·by_cases h5:(a+y+ρ-2*τ)/2<=-2
      ·by_cases h6:τ/4<=1
       ·clear*-dv dl hy no4 h2 h4 h5 h6;lia
       ·clear*-ha ht dv fp hy tt hn mh dl Bk kO yh eb h3 h6;omega
      ·clear*-hn mh dl pl fp sharp yh eb h1 h2 h4 h5;lia
  ·by_cases h2:τ/4<=0
   ·by_cases h3:a/2<=0
    ·by_cases h4:ρ<=-1
     ·clear*-ht dl h3 h4;lia
     ·clear*-ha dv hn mh fp hy ez h0 h1 h2 h4;lia
    ·by_cases h4:(a+y+ρ-2*τ)/2<=0
     ·clear*-dv dl yl h2 h3 h4;lia
     ·clear*-ht dv hn mh fp hy Bk ez h2 h4;lia
   ·clear*-ha hn mh dl fp sharp yh eb h1 h2;lia
theorem iLF{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0):
 448826*(a%2)<=435002*(8*a+20*ρ-8*τ)+728123*H-208139*a+302988*y-822592*τ+913868*max 0 (τ-4)+417289*φ-4446075:=by
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain⟨pl,par⟩:=f.auk jl
 lia
theorem iLH{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0):
 448826*(a%2)<=435002*(8*a+20*ρ-8*τ)+728123*H-208139*a+302988*y-822592*τ+913868*(if τ=8 then τ else max 0 (τ-4))+417289*φ:=(dw8 s dv jl).1.2
theorem iEN{h:ℤ}{l:ℕ}(level:h=4)(jl:l=0):
 aSs ⟨435002,728123,-208139,302988,-822592,913868,417289⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv aot
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=BG 4 τ:=by unfold BG;split_ifs<;>omega
 interval_cases k
 ·have c:=iLz row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iLB row dw jl aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iLD row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iLF row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iLH row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
theorem jR2{W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ}{l:ℕ}
 (b:Pl W A R H Y₀ S U C B)
 (invoice:∀ (p:KP)(r:tK),aSs p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4)(jl:l=0)(infty:3*A+8*R+S-8*U<=3*W-8):
 a9z W n0 n1 v den E i m:=by
 apply a9z.pair
 · have data:=invoice _ _ (iEM level jl)
   obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold tK.paid;simp only[tK.total,KP.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 · have data:=invoice _ _ (iEN level jl)
   obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold tK.paid;simp only[tK.total,KP.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
end ProofsBetaLocal10Step63
section ProofsBetaCross9a69
section UnitBetaLocal9aStep63
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem iLI{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=442036*(8*a+20*ρ-8*τ)+766433*H-302721*a+247471*y-808013*τ+746155*max 0 (τ-4)+542212*φ+8952820:=by
 have e76:τ=4->a=0->H= -1→ρ=1->y=1->t=0->2<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=aot.law (by unfold uiu Sk;omega)
  have v:=e.first jl
  norm_num [afN,Sk,zz,XB] at v<;>lia
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain⟨d,Bk⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain⟨pl,par⟩:=f.auk jl
 have fee74:=bWo s j dv (by omega) (by omega) (by split_ifs at hy<;>omega) (by split_ifs at hy<;>omega) pl
 by_cases de0:8*a+20*ρ-8*τ= -12
 ·rw[de0];obtain⟨z,rfl,rfl⟩:=b6y (k:=(-2)) de0;lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 ·rw[de1];obtain⟨z,rfl,rfl⟩:=bCI (k:=(-1)) de1;lia
 have EV:-4<=8*a+20*ρ-8*τ:=by clear*-d de0 de1;lia
 clear*-fee74 EV ha ht mh hy Bk pl;lia
set_option maxHeartbeats 3000000 in
theorem iLK{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=442036*(8*a+20*ρ-8*τ)+766433*H-302721*a+247471*y-808013*τ+746155*(if τ=8 then τ else max 0 (τ-4))+542212*φ+4475430+239696*i:=(dwO s dv jl aot).2.2.1
set_option maxHeartbeats 4000000 in
private theorem f7i{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0):
 (448826*(a%2)<=442036*(8*a+20*ρ-8*τ)+766433*H-302721*a+247471*y-808013*τ+746155*(if τ=8 then τ else max 0 (τ-4))+542212*φ+239696*i) /\
 (448826*(a%2)<=440100*(8*a+20*ρ-8*τ)+780270*H-301070*a+245231*y-781808*τ+752870*(if τ=8 then τ else max 0 (τ-4))+556089*φ):=by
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
 have fp:=floor.a jl
 have kO:=bWo s jl dv (by clear*-base;omega) (by clear*-mh;omega) yl yh pl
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
 ·clear*-ha h0;constructor<;>lia
 ·by_cases h1:(a+y+ρ-2*τ)/2<=-1
  ·by_cases h2:τ/4<=0
   ·clear*-ha dv dl yl h1 h2;constructor<;>lia
   ·by_cases h3:(a+y+ρ-2*τ)/2<=-3
    ·by_cases h4:ρ<=1
     ·by_cases h5:τ/4<=1
      ·clear*-dv dl hy h2 h3 h4 h5;constructor<;>lia
      ·clear*-hn mh dl hy sharp kO yh eb ez h3 h4 h5;constructor<;>lia
     ·by_cases h5:τ/4<=1
      ·clear*-ha dv hn mh pl hy eb h0 h2 h4 h5;constructor<;>lia
      ·clear*-ha hn mh dl sharp kO yh eb h0 h4 h5;constructor<;>lia
    ·by_cases h4:τ/4<=1
     ·by_cases h5:(a+y+ρ-2*τ)/2<=-2
      ·by_cases h6:a/2<=1
       ·by_cases h7:ρ<=0
        ·clear*-dl h2 h6 h7;constructor<;>lia
        ·by_cases h8:H<=1
         ·by_cases h9:a/2<=0
          ·clear*-hn mh fp yh eb h2 h3 h9;constructor<;>lia
          ·clear*-hn mh fp sharp eb h2 h3 h5 h7 h8 h9;constructor<;>lia
         ·by_cases h9:a/2<=0
          ·clear*-hn fp yh eb h2 h3 h8 h9;constructor<;>lia
          ·by_cases rR:t<=2
           ·clear*-hn tt fp eb h2 h3 h8 h9 rR;constructor<;>lia
           ·clear*-hn tt fp yh eb h3 h4 h7 h9 rR;constructor<;>lia
       ·clear*-dv dl hy no4 h2 h4 h5 h6;constructor<;>lia
      ·clear*-dv tt ha pay hn mh dl fp hy sharp yh eb h2 h5;constructor<;>omega
     ·clear*-hn mh dl fp sharp yl yh eb h2 h3 h4;constructor<;>lia
  ·by_cases h2:τ/4<=0
   ·by_cases h3:a/2<=0
    ·by_cases h4:ρ<=-1
     ·clear*-ht dl h3 h4;constructor<;>lia
     ·clear*-ha dv hn mh fp hy ez h0 h1 h2 h4;constructor<;>lia
    ·by_cases h4:(a+y+ρ-2*τ)/2<=0
     ·clear*-dv dl yl h2 h3 h4;constructor<;>lia
     ·by_cases h5:a/2<=1
      ·clear*-ht hn mh fp hy ez h2 h4 h5;constructor<;>lia
      ·by_cases h6:(a+y+ρ-2*τ)/2<=1
       ·by_cases h7:a<=4
        ·clear*-ht dv hn mh fp Bk ez h2 h4 h5 h7;constructor<;>lia
        ·clear*-ht dv Bk yl h2 h6 h7;constructor<;>lia
       ·clear*-ht dv hn mh fp hy Bk ez h2 h6;constructor<;>lia
   ·clear*-hn mh dl fp hy sharp yh eb ez h1 h2;constructor<;>lia
theorem iLM{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0):
 448826*(a%2)<=442036*(8*a+20*ρ-8*τ)+766433*H-302721*a+247471*y-808013*τ+746155*(if τ=8 then τ else max 0 (τ-4))+542212*φ+239696*i:=(f7i s dv jl).1
set_option maxHeartbeats 4000000 in
private theorem f7j{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0):
 (448826*(a%2)<=442036*(8*a+20*ρ-8*τ)+766433*H-302721*a+247471*y-808013*τ+746155*max 0 (τ-4)+542212*φ-4446075) /\
 (448826*(a%2)<=440100*(8*a+20*ρ-8*τ)+780270*H-301070*a+245231*y-781808*τ+752870*max 0 (τ-4)+556089*φ-4446075):=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.tri rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<=φ:=(floor.auk (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear*-hy;split_ifs at hy<;>lia
 have yh:y<=1:=by clear*-hy;split_ifs at hy<;>lia
 have fp:=floor.a jl
 have kO:=bWo s jl dv (by clear*-base;omega) (by clear*-mh;omega) yl yh pl
 subst l
 clear floor s
 obtain⟨dl,tr,tx⟩:=base
 have ez:0<=max 0 (τ-4):=by clear*-ht;lia
 have eb:τ-4<=max 0 (τ-4):=by clear*-ht;lia
 generalize he:max 0 (τ-4)=ew at ez eb ⊢
 clear he
 by_cases h0:τ/4<=0
 ·clear*-dv mh dl pl tr yl ez h0;constructor<;>lia
 ·by_cases h1:(a+y+ρ-2*τ)/2<=-3
  ·by_cases h2:τ/4<=1
   ·clear*-dv dl hy tr h0 h1 h2;constructor<;>lia
   ·clear*-mh dl tr kO yh eb h2;constructor<;>lia
  ·by_cases h2:ρ<=2
   ·by_cases h3:t<=1
    ·clear*-tt mh dl tr tx yh h0 h1 h2 h3;constructor<;>lia
    ·clear*-tt fp tr yh eb h0 h1 h3;constructor<;>lia
   ·clear*-mh fp tr yh eb h1 h2;constructor<;>lia
theorem iLO{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0):
 448826*(a%2)<=442036*(8*a+20*ρ-8*τ)+766433*H-302721*a+247471*y-808013*τ+746155*max 0 (τ-4)+542212*φ-4446075:=(f7j s dv jl).1
set_option maxHeartbeats 4000000 in
theorem iLQ{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0):
 448826*(a%2)<=442036*(8*a+20*ρ-8*τ)+766433*H-302721*a+247471*y-808013*τ+746155*(if τ=8 then τ else max 0 (τ-4))+542212*φ:=(dw8 s dv jl).2.1
theorem iEO{h:ℤ}{l:ℕ}(level:h=4)(jl:l=0):
 aSs ⟨442036,766433,-302721,247471,-808013,746155,542212⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv aot
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=BG 4 τ:=by unfold BG;split_ifs<;>omega
 interval_cases k
 ·have c:=iLI row dw jl aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iLK row dw jl aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iLM row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iLO row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iLQ row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
set_option maxHeartbeats 3800000
theorem iLJ{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0):
 448826*(a%2)<=440100*(8*a+20*ρ-8*τ)+780270*H-301070*a+245231*y-781808*τ+752870*max 0 (τ-4)+556089*φ+8952820:=by
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain⟨d,Bk⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain⟨pl,par⟩:=f.auk jl
 have fee74:=bWo s j dv (by omega) (by omega) (by split_ifs at hy<;>omega) (by split_ifs at hy<;>omega) pl
 by_cases de0:8*a+20*ρ-8*τ= -12
 ·rw[de0];obtain⟨z,rfl,rfl⟩:=b6y (k:=(-2)) de0;lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 ·rw[de1];obtain⟨z,rfl,rfl⟩:=bCI (k:=(-1)) de1;lia
 have EV:-4<=8*a+20*ρ-8*τ:=by clear*-d de0 de1;lia
 clear*-fee74 EV ha ht mh hy Bk pl;lia
set_option maxHeartbeats 3000000 in
theorem iLL{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=440100*(8*a+20*ρ-8*τ)+780270*H-301070*a+245231*y-781808*τ+752870*(if τ=8 then τ else max 0 (τ-4))+556089*φ+4475430:=(dwO s dv jl aot).2.2.2
theorem iLN{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0):
 448826*(a%2)<=440100*(8*a+20*ρ-8*τ)+780270*H-301070*a+245231*y-781808*τ+752870*(if τ=8 then τ else max 0 (τ-4))+556089*φ:=(f7i s dv jl).2
theorem iLP{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0):
 448826*(a%2)<=440100*(8*a+20*ρ-8*τ)+780270*H-301070*a+245231*y-781808*τ+752870*max 0 (τ-4)+556089*φ-4446075:=(f7j s dv jl).2
theorem iLR{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:l=0):
 448826*(a%2)<=440100*(8*a+20*ρ-8*τ)+780270*H-301070*a+245231*y-781808*τ+752870*(if τ=8 then τ else max 0 (τ-4))+556089*φ:=(dw8 s dv jl).2.2
theorem iEP{h:ℤ}{l:ℕ}(level:h=4)(jl:l=0):
 aSs ⟨440100,780270,-301070,245231,-781808,752870,556089⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv aot
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=BG 4 τ:=by unfold BG;split_ifs<;>omega
 interval_cases k
 ·have c:=iLJ row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iLL row dw jl aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iLN row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iLP row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=iLR row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
theorem jR6{W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ}{l:ℕ}
 (b:Pl W A R H Y₀ S U C B)
 (invoice:∀ (p:KP)(r:tK),aSs p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4)(jl:l=0)(infty:A+4*R<=W-4):
 a9z W n0 n1 v den E i m:=by
 apply a9z.pair
 · have data:=invoice _ _ (iEO level jl)
   obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold tK.paid;simp only[tK.total,KP.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 · have data:=invoice _ _ (iEP level jl)
   obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold tK.paid;simp only[tK.total,KP.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
end UnitBetaLocal9aStep63
end ProofsBetaCross9a69
section ProofsBetaLocal10bStep63
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
private theorem usw{l k:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site k l a H ρ τ y t φ i m)(j:1<=l/\l<=2)
 (dy:8*a+20*ρ-8*τ>=0)(h:0<=H)(lo:0<=y)(hi:y<=1)
 (pl:-1<=φ)(EV:8<=τ) :
 2*τ-a-y-ρ-t-4<=4*φ:=by
 have ha:=s.ha
 have tt:=s.intt
 have nt:0<=t:=by omega
 have law:=s.aoP (by omega) EV
 have bp:0<=Sk a ρ τ y t:=by
  unfold Sk
  clear*-ha dy tt EV h lo hi
  omega
 by_cases neg:a+y+ρ-2*τ<0
 ·rcases(show l=1\/l=2 by omega) with ll|ll
  ·have kO:=law.one ll neg
   clear*-kO nt bp pl
   omega
  ·have kO:=law.two ll
   unfold afN XB at kO
   clear*-kO nt bp pl
   omega
 clear*-pl neg nt
 omega
private theorem f7k{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=1):
 (448826*(a%2)<=449574*(8*a+20*ρ-8*τ)+628192*H-224784*a+332348*y-747709*τ+776419*max 0 (τ-4)+404208*φ+8952820) /\
 (448826*(a%2)<=443160*(8*a+20*ρ-8*τ)+676297*H-221577*a+328533*y-757328*τ+796313*max 0 (τ-4)+403744*φ+8952820):=by
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain⟨d,Bk⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain⟨pl,par⟩:=f.auk jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain⟨z,hz⟩:2∣ρ-1:=by clear*-de0;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear*-de0;lia
   have az:=f.az j.1
   subst a
   have fee73:=f.s step
   clear*-tt ha dv pl par mh Bk az ht hy fee73
   by_cases zz:τ=0
   ·subst τ;lia
   by_cases sm:τ=4
   ·subst τ;lia
   have hi:8<=τ:=by lia
   constructor<;>lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 ·rw[de1];obtain⟨z,rfl,rfl⟩:=bCI (k:=(-1)) de1;constructor<;>lia
 have EV:-4<=8*a+20*ρ-8*τ:=by clear*-d de0 de1;lia
 clear*-EV ha ht mh hy Bk pl;constructor<;>lia
theorem ljC{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=1):
 448826*(a%2)<=449574*(8*a+20*ρ-8*τ)+628192*H-224784*a+332348*y-747709*τ+776419*max 0 (τ-4)+404208*φ+8952820:=(f7k s dv jl step).1
theorem ljD{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=1)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=449574*(8*a+20*ρ-8*τ)+628192*H-224784*a+332348*y-747709*τ+776419*(if τ=8 then τ else max 0 (τ-4))+404208*φ+4475430+239696*i:=by
 have charge77:τ=4->a=3->H=4→ρ=0->y=1->t=4->4<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=aot.law (by unfold uiu Sk;omega)
  have v:=e.second step (by decide)
  norm_num [zz,Sk] at v
  exact v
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
     subst a
     have fp:=f.s step
     clear*-hn pay ha tt hpos hh dv pl par hy fp charge77
     lia
   have hi:8<=τ:=by clear*-hn pay ht dv hpos small;lia
   have b:=s.afX (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain⟨z,rfl,rfl⟩:=bCI (k:=(-1)) de1
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear*-hn pay ha hi tt hh dv faz fs bpar bsl;lia
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold XB at b2
     clear*-hn pay ha hi tt hh dv faz fsz fr bpar b2;omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain⟨z,rfl,rfl⟩:=b6y (k:=(-1)) de2;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.az j.1
   clear*-hn pay ha ht tt mh dv pl hy Bk f1 de2 fresh az par
   by_cases small:τ=4
   ·subst τ;lia
   by_cases aaD:τ=8
   ·subst τ;lia
   lia
 by_cases de3:8*a+20*ρ-8*τ=0
 ·rw[de3];obtain⟨z,rfl,rfl⟩:=cgQ de3;lia
 have EV:4<=8*a+20*ρ-8*τ:=by clear*-hn pay d de1 de2 de3;lia
 clear*-hn pay EV ha ht mh hy Bk pl;lia
private theorem f7l{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=1):
 (448826*(a%2)<=449574*(8*a+20*ρ-8*τ)+628192*H-224784*a+332348*y-747709*τ+776419*(if τ=8 then τ else max 0 (τ-4))+404208*φ+239696*i) /\
 (448826*(a%2)<=443160*(8*a+20*ρ-8*τ)+676297*H-221577*a+328533*y-757328*τ+796313*(if τ=8 then τ else max 0 (τ-4))+403744*φ+0*i):=by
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
   obtain⟨z,rfl,rfl⟩:=cgQ de3
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear*-hn pay ha hi tt hpos dv faz fs bpar bsl;constructor<;>lia
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold XB at b2
     clear*-hn pay ha hi tt hpos dv faz fsz fr bpar b2;constructor<;>lia
 by_cases de4:8*a+20*ρ-8*τ=4
 · rw[de4];obtain⟨z,rfl,rfl⟩:=eJ7 de4
   by_cases hτ0:τ=0
   ·subst τ;simp at hy;subst y;lia
   have small:=s.umi (by omega)
   have bound:τ-5*z-2+1<=H:=by clear*-hn pay small ha ht mh dv hτ0 tt hy;lia
   have az:=f.az j.1
   have fee71 (hi:8<=τ):2*τ-(τ-5*z-2)-y-(2*z+1)-t-4<=4*φ:=
    usw s j d mh (by rw[hy];split<;>omega) (by rw[hy];split<;>omega) pl hi
   clear*-hn pay bound ht ha dv hτ0 hy pl az par tt fee71
   by_cases h4:τ=4
   ·subst τ;lia
   have hi:8<=τ:=by lia
   have y1:y=1:=hy.trans (if_pos (by omega))
   rw[max_eq_right (by omega)]
   have even:(τ-5*z-2)%2=0:=by clear*-hn pay az y1;lia
   have fe:=fee71 hi
   clear*-hn pay hi bound pl ha dv y1 even fe tt
   by_cases a0:τ-5*z-2=0
   · have high:12<=τ:=by clear*-hn pay hi dv a0;lia
     constructor<;>lia
   constructor<;>omega
 by_cases de5:8*a+20*ρ-8*τ=8
 · rw[de5];obtain⟨z,hz⟩:2∣ρ:=by clear*-hn pay de5;lia
   subst ρ;have ea:a=τ-5*z+1:=by clear*-hn pay de5;lia
   have more:=s.umi
   subst a;by_cases pos70:0<τ
   · have bd:=more pos70
     have adL:=f.az j.1
     have y1:y=1:=hy.trans (if_pos pos70)
     have bound:τ-5*z+1<=H+1:=by clear*-bd ha mh dv pos70;lia
     clear*-bound ha y1 adL dv mh pl tt hn pos70
     by_cases h4:τ=4
     ·subst τ;lia
     by_cases h8:τ=8
     ·subst τ;lia
     have hi:12<=τ:=by lia
     rw[if_neg h8,max_eq_right (by omega)]
     constructor<;>lia
   clear*-ha ht hy pos70 mh hn pl Bk
   have zero:τ=0:=by lia
   subst τ;lia
 by_cases de6:8*a+20*ρ-8*τ=12
 · rw[de6]
   have cases70:=dgM s dv de6
   clear*-hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   ·norm_num;lia
   rw[max_eq_right (by omega)]
   constructor<;>lia
 have EV:16<=8*a+20*ρ-8*τ:=by clear*-hn pay d de3 de4 de5 de6;lia
 have sharp:=s.umi
 clear*-hn pay EV ha ht mh hy Bk pl tt dv sharp
 by_cases hp:τ=0<;>lia
theorem ljE{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=1):
 448826*(a%2)<=449574*(8*a+20*ρ-8*τ)+628192*H-224784*a+332348*y-747709*τ+776419*(if τ=8 then τ else max 0 (τ-4))+404208*φ+239696*i:=(f7l s dv jl step).1
private theorem f7m{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=1):
 (448826*(a%2)<=449574*(8*a+20*ρ-8*τ)+628192*H-224784*a+332348*y-747709*τ+776419*max 0 (τ-4)+404208*φ-4446075) /\
 (448826*(a%2)<=443160*(8*a+20*ρ-8*τ)+676297*H-221577*a+328533*y-757328*τ+796313*max 0 (τ-4)+403744*φ-4446075):=by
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
   constructor<;>lia
 by_cases he8:τ=8
 ·subst τ;lia
 have qG:12<=τ:=by lia
 have adL:=f.az j.1
 have fe:=usw s j (by omega) mh (by omega) (by omega) pl (by omega)
 clear*-qG adL d yp tt mh pl dv par fe
 by_cases hi70:24<=τ
 ·constructor<;>lia
 rcases(show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl<;>lia
theorem ljF{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=1):
 448826*(a%2)<=449574*(8*a+20*ρ-8*τ)+628192*H-224784*a+332348*y-747709*τ+776419*max 0 (τ-4)+404208*φ-4446075:=(f7m s dv jl step).1
private theorem duX{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(hi:8<=τ) :
 (l=1->(448826*(a%2)<=449574*(8*a+20*ρ-8*τ)+628192*H-224784*a+332348*y-747709*τ+776419*(if τ=8 then τ else max 0 (τ-4))+404208*φ) /\
 (448826*(a%2)<=443160*(8*a+20*ρ-8*τ)+676297*H-221577*a+328533*y-757328*τ+796313*(if τ=8 then τ else max 0 (τ-4))+403744*φ)) /\
 (l=2->(448826*(a%2)<=424885*(8*a+20*ρ-8*τ)+813360*H-212440*a+297516*y-945001*τ+981954*(if τ=8 then τ else max 0 (τ-4))+572000*φ) /\
 (448826*(a%2)<=418072*(8*a+20*ρ-8*τ)+864458*H-209034*a+292822*y-950832*τ+976405*(if τ=8 then τ else max 0 (τ-4))+586374*φ)):=by
 have ha:=s.ha
 have tt:=s.intt
 have mh:=s.mid (by decide)
 obtain⟨⟨yl,yh⟩,yu,d,_,_,_,_,_,_⟩:=s.out rfl
 have ext:=s.uuO
 have fl:=s.fl (by omega)
 have az:=fl.az jl.1
 have pl:=(fl.auk jl.2).1
 have kO:=usw s jl d mh yl yh pl hi
 have y0:=yu (by omega)
 subst y
 have alt:3*a<=8*a+20*ρ-8*τ+3*H\/a+16*τ<=8*a+20*ρ-8*τ:=by clear*-ext mh d;omega
 rw[max_eq_right (by omega:0<=τ-4)]
 by_cases ei:τ=8
 ·rw[if_pos ei]
  clear*-alt d mh ha tt kO pl ei
  rcases alt with h|h<;>constructor<;>intro step<;>lia
 rw[if_neg ei]
 have next:12<=τ:=by clear*-hi dv ei;omega
 by_cases EV:8<=8*a+20*ρ-8*τ
 ·clear*-alt EV mh ha tt kO pl next
  rcases alt with h|h<;>constructor<;>intro step<;>lia
 have ah:a<=H+1:=by clear*-ext ha mh EV next;omega
 by_cases four:8*a+20*ρ-8*τ=4
 ·have p:16<=τ \/ 5<=a:=by clear*-next dv ha az four;omega
  rw[four]
  clear*-four p next ah tt ha mh kO
  rcases p with h|h<;>constructor<;>intro step<;>lia
 have zero:8*a+20*ρ-8*τ=0:=by clear*-d EV four;omega
 have ah:a<=H:=by clear*-ext ha mh next zero;omega
 have ev:a%2=0:=by clear*-zero az;omega
 rw[zero,ev]
 have tie1 (hl:l=1)(e:τ=12)(p:a=2)(v:t=2):18<=φ:=by
  have c:=(s.aoP (by omega) hi).one hl (by clear*-zero e p;omega)
  unfold Sk at c
  clear*-c p v zero e
  omega
 have tie2 (hl:l=2)(e:τ=12)(p:a=2)(v:t=2):4<=φ:=by
  have c:=(s.aoP (by omega) hi).two hl
  unfold afN Sk XB at c
  clear*-c p v zero e
  omega
 clear*-tie1 tie2 zero tt kO next ev ah ha dv
 have pay:16*τ-11*a-5*H-40<=40*φ:=by clear*-zero tt kO;omega
 by_cases EV:20<=τ
 ·clear*-pay ah EV ha
  constructor<;>intro step<;>lia
 have p:6<=a\/(τ=12/\a=2):=by clear*-EV next zero ha dv ev;omega
 rcases p with p|⟨e,p⟩
 ·clear*-pay ah next p
  constructor<;>intro step<;>lia
 by_cases v:t=2
 ·constructor
  ·intro h;have:=tie1 h e p v;lia
  ·intro h;have:=tie2 h e p v;lia
 constructor<;>intro step<;>lia
private theorem dvX{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(lo:τ<8) :
 (l=1->(aa8 l a ρ τ y t φ->(448826*(a%2)<=449574*(8*a+20*ρ-8*τ)+628192*H-224784*a+332348*y-747709*τ+776419*(if τ=8 then τ else max 0 (τ-4))+404208*φ)) /\
 (448826*(a%2)<=443160*(8*a+20*ρ-8*τ)+676297*H-221577*a+328533*y-757328*τ+796313*(if τ=8 then τ else max 0 (τ-4))+403744*φ)) /\
 (l=2->aa8 l a ρ τ y t φ->(448826*(a%2)<=424885*(8*a+20*ρ-8*τ)+813360*H-212440*a+297516*y-945001*τ+981954*(if τ=8 then τ else max 0 (τ-4))+572000*φ) /\
 (448826*(a%2)<=418072*(8*a+20*ρ-8*τ)+864458*H-209034*a+292822*y-950832*τ+976405*(if τ=8 then τ else max 0 (τ-4))+586374*φ)):=by
 have ha:=s.ha
 have ht:=s.ht
 have tt:=s.intt
 have mh:=s.mid (by decide)
 obtain⟨⟨yl,yh⟩,yu,d,_,Bk,_,_,_,tr2⟩:=s.out rfl
 have ext:=s.uuO
 have fl:=s.fl (by omega)
 have az:=fl.az jl.1
 obtain⟨pl,par⟩:=fl.auk jl.2
 have ht0:τ=0 \/ τ=4:=by clear*-ht dv lo;omega
 rw[if_neg (by omega:τ≠8),max_eq_left (by omega)]
 rcases ht0 with rfl|rfl
 · by_cases z:8*a+20*ρ-8*0=0
   ·have ea:=(s.extra rfl).2.2.1 z rfl
    have ey:y=0:=by clear*-ea z az yl yh;omega
    have good:H=0->0<=φ:=by
     intro h
     exact par az (by clear*-h ey ea z tt;omega)
    rw[z,ea,ey]
    clear*-mh pl good
    constructor<;>intro step<;>lia
   by_cases four:8*a+20*ρ-8*0=4
   ·have alt:a<=3\/8<=a:=by clear*-four;omega
    rw[four] at Bk ⊢
    have bd:a<=2+H+y:=by clear*-alt tt Bk mh yl yh;omega
    clear*-bd mh yl yh pl
    constructor<;>intro step<;>lia
   have EV:8<=8*a+20*ρ-8*0:=by clear*-z four d;omega
   have bd:a<=8*a+20*ρ-8*0+3*y+H:=by clear*-Bk EV yl mh;omega
   clear*-bd EV mh yl yh pl
   constructor<;>intro step<;>lia
 have y0:=yu (by decide)
 subst y
 by_cases sm:8*a+20*ρ-8*4<12
 · have bound:4*a<=8*a+20*ρ-8*4+4*H:=by clear*-ext ha mh sm;omega
   by_cases aaD:8*a+20*ρ-8*4=8
   ·have alt:a=0\/10<=a:=by clear*-ha az aaD;omega
    rw[aaD] at bound ⊢
    rcases alt with eq|large
    ·rw[eq]
     constructor
     ·intro step;clear*-mh pl;lia
     intro step aot
     have both:H≠0:=by
      intro h
      have r:ρ=2:=by clear*-eq aaD;omega
      have v:t=0:=by clear*-eq h tt;omega
      subst a H ρ t
      have e:=aot.law (by unfold uiu Sk;omega)
      have jR:=(e.Xd (by omega)).1 (by decide)
      norm_num [zz,XB] at jR
     clear*-mh both pl tt eq
     lia
    clear*-bound large pl
    constructor<;>intro step<;>lia
   by_cases four:8*a+20*ρ-8*4=4
   ·have alt:7<=a:=by clear*-ha az four;omega
    rw[four] at bound ⊢
    have high:a<=H:=by clear*-tt bound;omega
    clear*-high alt pl
    constructor<;>intro step<;>lia
   have zero:8*a+20*ρ-8*4=0:=by clear*-sm aaD four d;omega
   have alt:a=4\/14<=a:=by clear*-ha az zero;omega
   rw[zero] at bound ⊢
   rcases alt with eq|large
   ·have r:ρ=0:=by clear*-eq zero;omega
    have lim:=tr2 rfl eq r
    rw[eq]
    by_cases h:H=4
    ·obtain⟨axe,ne⟩:=s.lI rfl rfl eq r h jl.2
     constructor
     ·intro step
      constructor
      ·intro aot
       have v:t=4:=by clear*-eq h tt;omega
       subst a H ρ t
       have e:=aot.law (by unfold uiu Sk;omega)
       have cp:=e.second step (by decide)
       norm_num [afN,Sk,zz,XB] at cp<;>lia
      clear*-h axe
      lia
     intro step
     exact False.elim (ne step)
    have EV:8<=H:=by clear*-eq lim tt bound h;omega
    clear*-EV pl
    constructor<;>intro step<;>lia
   clear*-large bound pl
   constructor<;>intro step<;>lia
 clear*-sm ha mh ext pl tt
 constructor<;>intro step<;>lia
theorem ljG{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=1)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=449574*(8*a+20*ρ-8*τ)+628192*H-224784*a+332348*y-747709*τ+776419*(if τ=8 then τ else max 0 (τ-4))+404208*φ:=by
 by_cases hi:8<=τ
 ·exact((duX s dv jl hi).1 step).1
 exact((dvX s dv jl (lt_of_not_ge hi)).1 step).1 aot
theorem llr{h:ℤ}{l:ℕ}(level:h=4)(jl:1<=l/\l<=2)(step:l=1):
 aSs ⟨449574,628192,-224784,332348,-747709,776419,404208⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv aot
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=BG 4 τ:=by unfold BG;split_ifs<;>omega
 interval_cases k
 ·have c:=ljC row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=ljD row dw jl step aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=ljE row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=ljF row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=ljG row dw jl step aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
theorem ljH{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=1):
 448826*(a%2)<=443160*(8*a+20*ρ-8*τ)+676297*H-221577*a+328533*y-757328*τ+796313*max 0 (τ-4)+403744*φ+8952820:=(f7k s dv jl step).2
theorem ljI{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=1)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=443160*(8*a+20*ρ-8*τ)+676297*H-221577*a+328533*y-757328*τ+796313*(if τ=8 then τ else max 0 (τ-4))+403744*φ+4475430+0*i:=by
 have e76:τ=4->a=3->H=4→ρ=0->y=1->t=4->4<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=aot.law (by unfold uiu Sk;omega)
  have v:=e.second step (by decide)
  norm_num [afN,Sk,zz,XB] at v<;>lia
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
     subst a;clear*-hn pay ha tt hh pl par hy e76;by_cases z76:z=0<;>lia
   have hi:8<=τ:=by clear*-hn pay ht dv hpos small;lia
   have b:=s.afX (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain⟨z,rfl,rfl⟩:=bCI (k:=(-1)) de1
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear*-hn pay ha hi tt hh dv faz fs bpar bsl;lia
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold XB at b2
     clear*-hn pay ha hi tt hh dv faz fsz fr bpar b2;lia
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain⟨z,rfl,rfl⟩:=b6y (k:=(-1)) de2;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.az j.1
   clear*-hn pay ha ht tt mh dv pl hy Bk f1 de2 fresh az par
   by_cases small:τ=4
   ·subst τ;lia
   by_cases aaD:τ=8
   ·subst τ;lia
   lia
 by_cases de3:8*a+20*ρ-8*τ=0
 ·rw[de3];obtain⟨z,rfl,rfl⟩:=cgQ de3;lia
 have EV:4<=8*a+20*ρ-8*τ:=by clear*-hn pay d de1 de2 de3;lia
 clear*-hn pay EV ha ht mh hy Bk pl;lia
theorem ljJ{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=1):
 448826*(a%2)<=443160*(8*a+20*ρ-8*τ)+676297*H-221577*a+328533*y-757328*τ+796313*(if τ=8 then τ else max 0 (τ-4))+403744*φ+0*i:=(f7l s dv jl step).2
theorem ljK{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=1):
 448826*(a%2)<=443160*(8*a+20*ρ-8*τ)+676297*H-221577*a+328533*y-757328*τ+796313*max 0 (τ-4)+403744*φ-4446075:=(f7m s dv jl step).2
theorem ljL{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=1):
 448826*(a%2)<=443160*(8*a+20*ρ-8*τ)+676297*H-221577*a+328533*y-757328*τ+796313*(if τ=8 then τ else max 0 (τ-4))+403744*φ:=by
 by_cases hi:8<=τ
 ·exact((duX s dv jl hi).1 step).2
 exact((dvX s dv jl (lt_of_not_ge hi)).1 step).2
theorem lls{h:ℤ}{l:ℕ}(level:h=4)(jl:1<=l/\l<=2)(step:l=1):
 aSs ⟨443160,676297,-221577,328533,-757328,796313,403744⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv aot
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=BG 4 τ:=by unfold BG;split_ifs<;>omega
 interval_cases k
 ·have c:=ljH row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=ljI row dw jl step aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=ljJ row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=ljK row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=ljL row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
private theorem dGT{l k:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site k l a H ρ τ y t φ i m)(step:l=2)
 (dy:-12<=8*a+20*ρ-8*τ)(h:-1<=H)(node:y=if 0<τ then 1 else 0)
 (pl:-1<=φ)(EV:8<=τ) :
 2*τ-a-y-ρ-t-4<=4*φ:=by
 have ha:=s.ha
 have tt:=s.intt
 have hy:y=1:=node.trans (if_pos (by omega))
 have nt:0<=t:=by omega
 have bp:0<=Sk a ρ τ y t:=by
  unfold Sk
  clear*-ha dy tt EV h hy
  omega
 have kO:=(s.aoP (by omega) EV).two step
 unfold afN XB at kO
 clear*-kO nt bp pl
 omega
theorem ljM{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=2)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=424885*(8*a+20*ρ-8*τ)+813360*H-212440*a+297516*y-945001*τ+981954*max 0 (τ-4)+572000*φ+8952820:=by
 have e76:τ=4->a=0->H= -1→ρ=1->y=1->t=0->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=aot.law (by unfold uiu Sk;omega)
  have v:=(e.Xd (by omega)).1 (by decide)
  norm_num [afN,Sk,zz,XB] at v<;>lia
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain⟨d,Bk⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain⟨pl,par⟩:=f.auk jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain⟨z,hz⟩:2∣ρ-1:=by clear*-de0;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear*-de0;lia
   have az:=f.az j.1
   subst a
   clear*-s f step e76 tt ha dv pl par mh Bk az ht hy
   by_cases zz:τ=0
   ·subst τ;lia
   by_cases sm:τ=4
   ·subst τ;lia
   have hi:8<=τ:=by lia
   have sz:=f.sz (by omega)
   have pay80:=dGT s step (by omega) mh hy pl hi
   clear*-dv tt ha pl mh Bk az ht hy hi sz pay80
   omega
 by_cases de1:8*a+20*ρ-8*τ= -8
 ·rw[de1];obtain⟨z,rfl,rfl⟩:=bCI (k:=(-1)) de1;lia
 have EV:-4<=8*a+20*ρ-8*τ:=by clear*-d de0 de1;lia
 clear*-EV ha ht mh hy Bk pl;lia
theorem ljN{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=2):
 448826*(a%2)<=424885*(8*a+20*ρ-8*τ)+813360*H-212440*a+297516*y-945001*τ+981954*(if τ=8 then τ else max 0 (τ-4))+572000*φ+4475430+239696*i:=by
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain⟨d,Bk,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 obtain⟨pl,par⟩:=f.auk jl
 have aDB:8<=τ->afN (XB (a+y+ρ-2*τ) t) t (Sk a ρ τ y t)<=φ:=fun h=>(s.aoP (by omega) h).two step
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
   obtain⟨z,rfl,rfl⟩:=bCI (k:=(-1)) de1
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear*-hn pay ha hi tt hh dv faz fs bpar bsl;lia
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold XB at b2
     clear*-hn pay ha hi tt hh dv faz fsz fr bpar b2;omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain⟨z,rfl,rfl⟩:=b6y (k:=(-1)) de2;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.az j.1
   clear*-aDB hn pay ha ht tt mh dv pl hy Bk f1 de2 fresh az par
   by_cases small:τ=4
   ·subst τ;lia
   by_cases aaD:τ=8
   ·subst τ;lia
   by_cases z78:τ=0
   ·subst τ;lia
   have fe:=aDB (by omega)
   unfold afN XB Sk at fe
   lia
 by_cases de3:8*a+20*ρ-8*τ=0
 · rw[de3];obtain⟨z,rfl,rfl⟩:=cgQ de3
   have sz:=f.sz (by omega)
   have az:=f.az (by omega)
   clear*-dv hn tt pay ha pl mh Bk az ht hy sz par
   lia
 have EV:4<=8*a+20*ρ-8*τ:=by clear*-hn pay d de1 de2 de3;lia
 clear*-hn pay EV ha ht mh hy Bk pl;lia
theorem ljO{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=2):
 448826*(a%2)<=424885*(8*a+20*ρ-8*τ)+813360*H-212440*a+297516*y-945001*τ+981954*(if τ=8 then τ else max 0 (τ-4))+572000*φ+239696*i:=by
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
   obtain⟨z,rfl,rfl⟩:=cgQ de3
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear*-hn pay ha hi tt hpos dv faz fs bpar bsl;lia
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold XB at b2
     clear*-hn pay ha hi tt hpos dv faz fsz fr bpar b2;lia
 by_cases de4:8*a+20*ρ-8*τ=4
 · rw[de4];obtain⟨z,rfl,rfl⟩:=eJ7 de4
   by_cases hτ0:τ=0
   ·subst τ;simp at hy;subst y;lia
   have small:=s.umi (by omega)
   have bound:τ-5*z-2+1<=H:=by clear*-hn pay small ha ht mh dv hτ0 tt hy;lia
   have az:=f.az j.1
   have fee71 (hi:8<=τ):2*τ-(τ-5*z-2)-y-(2*z+1)-t-4<=4*φ:=
    usw s j d mh (by rw[hy];split<;>omega) (by rw[hy];split<;>omega) pl hi
   have evenT73:=f.sz (by omega)
   clear*-hn pay bound ht ha dv hτ0 hy pl az par tt fee71 evenT73
   by_cases h4:τ=4
   ·subst τ;lia
   have hi:8<=τ:=by lia
   have y1:y=1:=hy.trans (if_pos (by omega))
   rw[max_eq_right (by omega)]
   have even:(τ-5*z-2)%2=0:=by clear*-hn pay az y1;lia
   have fe:=fee71 hi
   clear*-hn pay hi bound pl ha dv y1 even fe tt evenT73
   by_cases a0:τ-5*z-2=0
   · have high:12<=τ:=by clear*-hn pay hi dv a0;lia
     lia
   omega
 by_cases de5:8*a+20*ρ-8*τ=8
 · rw[de5];obtain⟨z,hz⟩:2∣ρ:=by clear*-hn pay de5;lia
   subst ρ;have ea:a=τ-5*z+1:=by clear*-hn pay de5;lia
   have more:=s.umi
   subst a;by_cases pos70:0<τ
   · have bd:=more pos70
     have adL:=f.az j.1
     have y1:y=1:=hy.trans (if_pos pos70)
     have bound:τ-5*z+1<=H+1:=by clear*-bd ha mh dv pos70;lia
     clear*-s step bound ha y1 adL dv mh pl tt hn pos70
     by_cases h4:τ=4
     ·subst τ;lia
     by_cases h8:τ=8
     ·subst τ;lia
     have hi:12<=τ:=by lia
     rw[if_neg h8,max_eq_right (by omega)]
     have fe:=(s.aoP (by omega) (by omega)).two step
     unfold afN XB Sk at fe
     lia
   clear*-ha ht hy pos70 mh hn pl Bk
   have zero:τ=0:=by lia
   subst τ;lia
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
private theorem f7n{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=2)(aot:aa8 l a ρ τ y t φ):
 (448826*(a%2)<=424885*(8*a+20*ρ-8*τ)+813360*H-212440*a+297516*y-945001*τ+981954*max 0 (τ-4)+572000*φ-4446075) /\
 (448826*(a%2)<=418072*(8*a+20*ρ-8*τ)+864458*H-209034*a+292822*y-950832*τ+976405*max 0 (τ-4)+586374*φ-4446075):=by
 have parity77:τ=4->a=1->H=2→ρ=2->y=1->t=2->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=aot.law (by unfold uiu Sk;omega)
  have v:=(e.Xd (by omega)).1 (by decide)
  norm_num [zz,XB] at v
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
   constructor<;>lia
 by_cases he8:τ=8
 ·subst τ;lia
 have qG:12<=τ:=by lia
 have adL:=f.az j.1
 have fe:=usw s j (by omega) mh (by omega) (by omega) pl (by omega)
 clear*-qG adL d yp tt mh pl dv par fe
 by_cases hi70:24<=τ
 ·constructor<;>lia
 rcases(show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl<;>lia
theorem ljP{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=2)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=424885*(8*a+20*ρ-8*τ)+813360*H-212440*a+297516*y-945001*τ+981954*max 0 (τ-4)+572000*φ-4446075:=(f7n s dv jl step aot).1
theorem ljQ{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=2)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=424885*(8*a+20*ρ-8*τ)+813360*H-212440*a+297516*y-945001*τ+981954*(if τ=8 then τ else max 0 (τ-4))+572000*φ:=by
 by_cases hi:8<=τ
 ·exact((duX s dv jl hi).2 step).1
 exact((dvX s dv jl (lt_of_not_ge hi)).2 step aot).1
theorem llt{h:ℤ}{l:ℕ}(level:h=4)(jl:1<=l/\l<=2)(step:l=2):
 aSs ⟨424885,813360,-212440,297516,-945001,981954,572000⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv aot
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=BG 4 τ:=by unfold BG;split_ifs<;>omega
 interval_cases k
 ·have c:=ljM row dw jl step aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=ljN row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=ljO row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=ljP row dw jl step aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=ljQ row dw jl step aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
theorem ljR{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=2)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=418072*(8*a+20*ρ-8*τ)+864458*H-209034*a+292822*y-950832*τ+976405*max 0 (τ-4)+586374*φ+8952820:=by
 have e76:τ=4->a=0->H= -1→ρ=1->y=1->t=0->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=aot.law (by unfold uiu Sk;omega)
  have v:=(e.Xd (by omega)).1 (by decide)
  norm_num [afN,Sk,zz,XB] at v<;>lia
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain⟨d,Bk⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain⟨pl,par⟩:=f.auk jl
 have gain77:=dGT s step (by omega) (by omega) hy pl
 have ts77:=f.sz (by omega)
 by_cases large:8<=τ
 · have one:y=1:=hy.trans (if_pos (by omega))
   have ej9:=gain77 (by omega)
   have sharp77:=s.uv5 (by decide) (by omega)
   norm_num [ubQ.uhx,ubQ.ufX] at sharp77
   have odd77:a%2<=1:=by omega
   have charge77:τ-4<=max 0 (τ-4):=le_max_right _ _
   rcases sharp77 with q|q|q<;>
    linarith only[mh,ha,large,q,ej9,tt,odd77,charge77,one,d]
 have short:τ=0\/τ=4:=by clear*-large dv ht;omega
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain⟨z,hz⟩:2∣ρ-1:=by clear*-de0;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear*-de0;lia
   have az:=f.az j.1
   subst a
   clear*-e76 tt ha dv pl par mh Bk az ht hy short
   by_cases zz:τ=0
   ·subst τ;lia
   by_cases sm:τ=4
   ·subst τ;lia
   clear*-dv ht zz sm short
   omega
 by_cases de1:8*a+20*ρ-8*τ= -8
 ·rw[de1];obtain⟨z,rfl,rfl⟩:=bCI (k:=(-1)) de1;rcases short with rfl|rfl<;>lia
 have EV:-4<=8*a+20*ρ-8*τ:=by clear*-d de0 de1;lia
 clear*-EV ha ht mh hy Bk pl;lia
theorem ljS{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=2):
 448826*(a%2)<=418072*(8*a+20*ρ-8*τ)+864458*H-209034*a+292822*y-950832*τ+976405*(if τ=8 then τ else max 0 (τ-4))+586374*φ+4475430+0*i:=by
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain⟨d,Bk,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 obtain⟨pl,par⟩:=f.auk jl
 have gain77:=dGT s step (by omega) (by omega) hy pl
 have ts77:=f.sz (by omega)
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
   obtain⟨z,rfl,rfl⟩:=bCI (k:=(-1)) de1
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear*-hn pay ha hi tt hh dv faz fs bpar bsl;lia
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold XB at b2
     clear*-hn pay ha hi tt hh dv faz fsz fr bpar b2;lia
 have dlo: -4<=8*a+20*ρ-8*τ:=by clear*-d de1;omega
 by_cases large:12<=τ
 · have one:y=1:=hy.trans (if_pos (by omega))
   have ej9:=gain77 (by omega)
   have sharp77:=s.uv5 (by decide) (by omega)
   norm_num [ubQ.uhx,ubQ.ufX] at sharp77
   have odd77:a%2<=1:=by omega
   have charge77:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by split<;>omega
   have az:=f.az (by omega)
   clear*-mh ha large sharp77 ej9 tt odd77 charge77 one dlo dv ts77 pl az
   by_cases sm:τ=12
   ·rcases sharp77 with q|q|q<;>omega
   have high:16<=τ:=by clear*-dv large sm;omega
   rcases sharp77 with q|q|q<;>omega
 have short:τ=0\/τ=4\/τ=8:=by clear*-large dv ht;omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain⟨z,rfl,rfl⟩:=b6y (k:=(-1)) de2;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.az j.1
   clear*-hn pay ha ht tt mh dv pl hy Bk f1 de2 fresh az par short
   by_cases small:τ=4
   ·subst τ;lia
   by_cases aaD:τ=8
   ·subst τ;lia
   have zero:τ=0:=by clear*-small aaD short;omega
   subst τ;lia
 by_cases de3:8*a+20*ρ-8*τ=0
 ·rw[de3];obtain⟨z,rfl,rfl⟩:=cgQ de3;rcases short with rfl|rfl|rfl<;>lia
 have EV:4<=8*a+20*ρ-8*τ:=by clear*-hn pay d de1 de2 de3;lia
 clear*-hn pay EV ha ht mh hy Bk pl tt ts77 short;rcases short with rfl|rfl|rfl<;>omega
theorem ljT{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=2):
 448826*(a%2)<=418072*(8*a+20*ρ-8*τ)+864458*H-209034*a+292822*y-950832*τ+976405*(if τ=8 then τ else max 0 (τ-4))+586374*φ+0*i:=by
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain⟨d,Bk,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (jl.trans (by decide))
 obtain⟨pl,par⟩:=f.auk jl
 have gain77:=dGT s step (by omega) (by omega) hy pl
 have ts77:=f.sz (by omega)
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
   obtain⟨z,rfl,rfl⟩:=cgQ de3
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear*-hn pay ha hi tt hpos dv faz fs bpar bsl;lia
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold XB at b2
     clear*-hn pay ha hi tt hpos dv faz fsz fr bpar b2;lia
 by_cases de4:8*a+20*ρ-8*τ=4
 · rw[de4];obtain⟨z,rfl,rfl⟩:=eJ7 de4
   by_cases hτ0:τ=0
   ·subst τ;simp at hy;subst y;lia
   have small:=s.umi (by omega)
   have bound:τ-5*z-2+1<=H:=by clear*-hn pay small ha ht mh dv hτ0 tt hy;lia
   have az:=f.az j.1
   have fee71 (hi:8<=τ):2*τ-(τ-5*z-2)-y-(2*z+1)-t-4<=4*φ:=
    usw s j d mh (by rw[hy];split<;>omega) (by rw[hy];split<;>omega) pl hi
   have evenT73:=f.sz (by omega)
   clear*-hn pay bound ht ha dv hτ0 hy pl az par tt fee71 evenT73
   by_cases h4:τ=4
   ·subst τ;lia
   have hi:8<=τ:=by lia
   have y1:y=1:=hy.trans (if_pos (by omega))
   rw[max_eq_right (by omega)]
   have even:(τ-5*z-2)%2=0:=by clear*-hn pay az y1;lia
   have fe:=fee71 hi
   clear*-hn pay hi bound pl ha dv y1 even fe tt evenT73
   by_cases a0:τ-5*z-2=0
   · have high:12<=τ:=by clear*-hn pay hi dv a0;lia
     lia
   omega
 by_cases de5:8*a+20*ρ-8*τ=8
 · rw[de5];obtain⟨z,hz⟩:2∣ρ:=by clear*-hn pay de5;lia
   subst ρ;have ea:a=τ-5*z+1:=by clear*-hn pay de5;lia
   have more:=s.umi
   subst a;by_cases pos70:0<τ
   · have bd:=more pos70
     have adL:=f.az j.1
     have y1:y=1:=hy.trans (if_pos pos70)
     have bound:τ-5*z+1<=H+1:=by clear*-bd ha mh dv pos70;lia
     clear*-bound ha y1 adL dv mh pl tt hn pos70 gain77 ts77
     by_cases h4:τ=4
     ·subst τ;lia
     by_cases h8:τ=8
     ·subst τ;lia
     have hi:12<=τ:=by clear*-h4 h8 pos70 dv;omega
     rw[if_neg h8,max_eq_right (by omega)]
     have ej9:=gain77 (by omega)
     have odd77:(τ-5*z+1)%2<=1:=by omega
     linarith only[ej9,tt,y1,bound,hi,mh,odd77]
   clear*-ha ht hy pos70 mh hn pl Bk
   have zero:τ=0:=by lia
   subst τ;lia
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
theorem ljU{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=2)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=418072*(8*a+20*ρ-8*τ)+864458*H-209034*a+292822*y-950832*τ+976405*max 0 (τ-4)+586374*φ-4446075:=(f7n s dv jl step aot).2
theorem ljV{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(dv:4∣τ)(jl:1<=l/\l<=2)(step:l=2)(aot:aa8 l a ρ τ y t φ):
 448826*(a%2)<=418072*(8*a+20*ρ-8*τ)+864458*H-209034*a+292822*y-950832*τ+976405*(if τ=8 then τ else max 0 (τ-4))+586374*φ:=by
 by_cases hi:8<=τ
 ·exact((duX s dv jl hi).2 step).2
 exact((dvX s dv jl (lt_of_not_ge hi)).2 step aot).2
theorem llu{h:ℤ}{l:ℕ}(level:h=4)(jl:1<=l/\l<=2)(step:l=2):
 aSs ⟨418072,864458,-209034,292822,-950832,976405,586374⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv aot
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=BG 4 τ:=by unfold BG;split_ifs<;>omega
 interval_cases k
 ·have c:=ljR row dw jl step aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=ljS row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=ljT row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=ljU row dw jl step aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
 ·have c:=ljV row dw jl step aot;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,tK.Qi,tK.node,KP.eval];unfold BG at *;omega
theorem l9X{W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ}{l:ℕ}
 (b:Pl W A R H Y₀ S U C B)
 (invoice:∀ (p:KP)(r:tK),aSs p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4)(jl:1<=l/\l<=2)(infty:3*A+8*R+S-8*U<=3*W-8):
 tK.paid un9 4344041 W n0 n1 v den E i m:=by
 rcases uuP jl with step|step
 · have data:=invoice _ _ (llr level jl step)
   obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold tK.paid;simp only[tK.total,KP.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 · have data:=invoice _ _ (llt level jl step)
   obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold tK.paid;simp only[tK.total,KP.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
theorem l9Y{W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ}{l:ℕ}
 (b:Pl W A R H Y₀ S U C B)
 (invoice:∀ (p:KP)(r:tK),aSs p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4)(jl:1<=l/\l<=2)(infty:3*A+8*R+S-8*U<=3*W-8):
 tK.paid upR 4293751 W n0 n1 v den E i m:=by
 rcases uuP jl with step|step
 · have data:=invoice _ _ (lls level jl step)
   obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold tK.paid;simp only[tK.total,KP.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 · have data:=invoice _ _ (llu level jl step)
   obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold tK.paid;simp only[tK.total,KP.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
theorem jaq{W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ}{l:ℕ}
 (b:Pl W A R H Y₀ S U C B)
 (invoice:∀ (p:KP)(r:tK),aSs p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4)(jl:1<=l/\l<=2)(infty:3*A+8*R+S-8*U<=3*W-8):
 a9z W n0 n1 v den E i m:=by
 exact a9z.pair (l9X b invoice level jl infty) (l9Y b invoice level jl infty)
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
end ProofsBetaLocal10bStep63
