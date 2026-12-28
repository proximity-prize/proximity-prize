import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
import ProximityPrize.SubmissionBinaryLower.BetaLocal9aStep63
set_option Elab.async false
set_option linter.all false
noncomputable section
section ProofsBetaLocal10Step63
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
private theorem qDl {k l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site k l a H ρ τ y t φ i m) (lev:l=0) (dv:4∣τ)
 (lo:-12<=8*a+20*ρ-8*τ) (mh:-1<=H) (yl:0<=y) (yh:y<=1) (pl:-1<=φ):
 τ<=4\/2*τ-a-y-ρ-2<=2*φ:=by
 by_cases h:τ<=4
 ·exact .inl h
 right
 have big:8<=τ:=by (first|lia +qlia|omega)
 have ha:=s.ha
 have tt:=s.intt
 have nt:0<=t:=by (first|lia +qlia|omega)
 have bp:0<=ufA a ρ τ y t:=by
  unfold ufA
  clear*-ha lo big tt mh yl yh
  first | lia | omega
 have z:=(s.wj0 (by (first|lia +qlia|omega)) big).zero lev
 unfold wfi at z
 clear*-pl nt bp z
 (first|lia +qlia|omega)
theorem xA1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0) (early:wdd l a ρ τ y t φ):
 441041*(a%2)<=433571*(8*a+20*ρ-8*τ)+727405*H-195973*a+302316*y-847952*τ+908423*max 0 (τ-4)+422027*φ+8990289:=by
 have e76:τ=4->a=0->H= -1->ρ=1->y=1->t=0->2<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;(first|lia +qlia|omega))
  have v:=e.first jl
  norm_num [wfi,ufA,zz,wd1] at v<;>(first|lia +qlia|omega)
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-de0;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear*-de0;(first|lia +qlia|omega)
   subst a;grind -ring
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear*-de1;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z-1:=by clear*-de1;(first|lia +qlia|omega)
   subst a;grind -ring
 have big:-4<=8*a+20*ρ-8*τ:=by clear*-d de0 de1;(first|lia +qlia|omega)
 clear*-big ha ht mh hy pol pl;first | lia | omega
theorem xH3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=433571*(8*a+20*ρ-8*τ)+727405*H-195973*a+302316*y-847952*τ+908423*(if τ=8 then τ else max 0 (τ-4))+422027*φ+4494195+242886*i:=by
 have qsx:=qDl s jl dv (by have:=(s.o rfl).1;(first|lia +qlia|omega)) (s.low (by decide)) (by have:=s.node (by decide);split_ifs at this<;>(first|lia +qlia|omega)) (by have:=s.node (by decide);split_ifs at this<;>(first|lia +qlia|omega)) ((s.fl (by (first|lia +qlia|omega))).wgB (by (first|lia +qlia|omega))).1
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases local70:8*a+20*ρ-8*τ= -8/\τ=4
 · obtain ⟨de1,rfl⟩:=local70
   have hh:=(pos de1).2
   have hp:=pay
   rw[de1]
   obtain ⟨z,hz⟩:2∣ρ:=by clear*-de1;(first|lia +qlia|omega)
   subst ρ;have ea:a=4-5*z-1:=by clear*-de1;(first|lia +qlia|omega)
   subst a;clear*-hn hp ha tt hh pl par hy;(first|lia +qlia|omega)
 suffices aux:441041*(a%2)<=433571*(8*a+20*ρ-8*τ)+727405*H-195973*a+302316*y-847952*τ+908423*(if τ=8 then τ else max 0 (τ-4))+422027*φ+4494195 by (first|lia +qlia|omega)
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   ·exact (local70 ⟨de1,small⟩).elim
   have hi:8<=τ:=by clear*-ht dv hpos small;(first|lia +qlia|omega)
   have b:=s.hard (by (first|lia +qlia|omega)) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear*-de1;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z-1:=by clear*-de1;(first|lia +qlia|omega)
   subst a
   subst l
   have fa:=f.a rfl;have bA:=b.A rfl
   by_cases hneg:τ-5*z-1+1+2*z-2*τ<0
   · by_cases htz:1<=τ-5*z-1\/t+(τ-5*z-1+1+2*z-2*τ)<0
     · have bA':=bA hneg htz
       clear*-ha hi tt hh dv fa bA';(first|lia +qlia|omega)
     · clear*-ha hi tt hh dv fa hneg htz;first | lia | omega
   clear*-ha hi tt hh dv fa hneg
   by_cases hae:(τ-5*z-1)%2=0<;>by_cases hze:(τ-5*z-1+1+2*z-2*τ)%2=0<;>first | lia | omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-de2;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear*-de2;(first|lia +qlia|omega)
   subst a;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.a j
   clear*-qsx ha ht tt mh dv pl hy pol f1 de2 fresh az par
   by_cases small:τ=4
   · subst τ;grind -ring
   by_cases eight:τ=8
   · subst τ;grind -ring
   by_cases null70:τ=0
   ·subst τ;grind -ring
   have hi70:12<=τ:=by (first|lia +qlia|omega)
   rw[if_neg eight,max_eq_right (by (first|lia +qlia|omega))]
   clear*-qsx hi70 ha tt mh dv pl hy pol az par
   by_cases far70:36<=τ
   ·(first|lia +qlia|omega)
   rcases (show τ=12\/τ=16\/τ=20\/τ=24\/τ=28\/τ=32 by clear*-hi70 far70 dv;(first|lia +qlia|omega)) with rfl|rfl|rfl|rfl|rfl|rfl<;>grind -ring
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear*-de3;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z:=by clear*-de3;(first|lia +qlia|omega)
   subst a
   clear*-ha ht tt mh hy pol fa dv pl par
   by_cases wj9:τ=0
   ·subst τ;grind -ring
   by_cases few70:τ=4
   ·subst τ;grind -ring
   by_cases eq70:τ=8
   ·subst τ;grind -ring
   have lo70:12<=τ:=by (first|lia +qlia|omega)
   rw[if_neg eq70,max_eq_right (by (first|lia +qlia|omega))]
   by_cases far70:16<=τ
   ·(first|lia +qlia|omega)
   have u70:τ=12:=by clear*-lo70 far70 dv;(first|lia +qlia|omega)
   subst τ;grind -ring
 have big:4<=8*a+20*ρ-8*τ:=by clear*-d de1 de2 de3;(first|lia +qlia|omega)
 by_cases eq:8*a+20*ρ-8*τ=4
 · rw[eq];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-eq;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear*-eq;(first|lia +qlia|omega)
   subst a;grind -ring
 by_cases eq2:8*a+20*ρ-8*τ=8
 · rw[eq2];clear*-eq2 ha ht tt mh hy pol fa dv pl;by_cases hot70:τ=0<;>first | lia | omega
 have h12:12<=8*a+20*ρ-8*τ:=by clear*-eq eq2 big;(first|lia +qlia|omega)
 clear*-h12 ha ht mh hy pol pl;first | lia | omega
set_option maxHeartbeats 3000000 in
theorem xEV {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0) (early:wdd l a ρ τ y t φ):
 441041*(a%2)<=433571*(8*a+20*ρ-8*τ)+727405*H-195973*a+302316*y-847952*τ+908423*(if τ=8 then τ else max 0 (τ-4))+422027*φ+242886*i:=by
 have e76:τ=4->a=2->H= 3->ρ=1->y=1->t=3->3<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;(first|lia +qlia|omega))
  have v:=e.first jl
  norm_num [wfi,ufA,zz,wd1] at v<;>(first|lia +qlia|omega)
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
 have fp:=floor.a jl
 have fee:=qDl s jl dv (by clear*-base;(first|lia +qlia|omega)) (by clear*-mh;(first|lia +qlia|omega)) yl yh pl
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
 ·by_cases h1:(a+y+ρ-2*τ)/2<= -1
  ·by_cases h2:τ/4<= 0
   ·clear*-ha dv dl yl h1 h2;(first|lia +qlia|omega)
   ·by_cases h3:(a+y+ρ-2*τ)/2<= -3
    ·by_cases h4:ρ<= 1
     ·by_cases h5:τ/4<= 1
      ·clear*-dv dl hy h2 h3 h4 h5;(first|lia +qlia|omega)
      ·clear*-hn mh dl hy sharp fee eb h3 h4 h5;first | lia | omega
     ·by_cases h5:τ/4<= 1
      ·by_cases h6:t<= 0
       ·clear*-ha tt mh hy h2 h6;(first|lia +qlia|omega)
       ·clear*-ha dv hn tt pl yh eb h0 h4 h5 h6;first | lia | omega
      ·clear*-ha ht dv hn tt mh dl hy sharp fee pl yl yh eb ez e8 h0 h3 h4 h5;first | lia | omega
    ·by_cases h4:a/2<= 1
     ·by_cases h5:H<= 2
      ·by_cases h6:a/2<= 0
       ·clear*-hn mh pl yh eb h2 h3 h6;first | lia | omega
       ·by_cases h7:a<= 2
        ·by_cases h8:t<= 2
         ·clear*-hn tt mh pl sharp eb h1 h2 h3 h6 h7 h8;first | lia | omega
         ·clear*-tt yh h5 h7 h8;(first|lia +qlia|omega)
        ·clear*-hn mh fp sharp yh eb h2 h3 h4 h5 h6 h7;first | lia | omega
      ·by_cases h6:ρ<= 0
       ·clear*-dl h2 h4 h6;(first|lia +qlia|omega)
       ·clear*-ha dv hn tt mh dl hy fp sharp fresh e76 yl yh pl eb h2 h3 h5 h6;by_cases z76:τ=4<;>(first|lia +qlia|omega)
     ·by_cases h5:(a+y+ρ-2*τ)/2<= -2
      ·by_cases h6:τ/4<= 1
       ·clear*-dv dl hy no4 h2 h4 h5 h6;first | lia | omega
       ·clear*-ha ht dv fp hy tt hn mh dl pol fee yh eb h3 h6;first | lia | omega
      ·clear*-hn mh dl pl fp sharp yh eb h1 h2 h4 h5;first | lia | omega
  ·by_cases h2:τ/4<= 0
   ·by_cases h3:a/2<= 0
    ·by_cases h4:ρ<= -1
     ·clear*-ht dl h3 h4;(first|lia +qlia|omega)
     ·clear*-ha dv hn mh fp hy ez h0 h1 h2 h4;first | lia | omega
    ·by_cases h4:(a+y+ρ-2*τ)/2<= 0
     ·clear*-dv dl yl h2 h3 h4;(first|lia +qlia|omega)
     ·clear*-ht dv hn mh fp hy pol ez h2 h4;first | lia | omega
   ·clear*-ha hn mh dl fp sharp yh eb h1 h2;first | lia | omega
theorem xuD {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=433571*(8*a+20*ρ-8*τ)+727405*H-195973*a+302316*y-847952*τ+908423*max 0 (τ-4)+422027*φ-4447079:=by
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.wgB jl
 have qsx:=qDl s j dv (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by split_ifs at hy<;>(first|lia +qlia|omega)) (by split_ifs at hy<;>(first|lia +qlia|omega)) pl
 grind -ring
theorem xD4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=433571*(8*a+20*ρ-8*τ)+727405*H-195973*a+302316*y-847952*τ+908423*(if τ=8 then τ else max 0 (τ-4))+422027*φ:=by
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.uuO
 have noFour:=s.jRJ
 have law (hτ:8<=τ):min 0 ((min (min ((3*a+1)/2) (min ((4*a+3*y+4*ρ+1)/2) (t+4*τ-y-max 0 (-(a+y+ρ-2*τ))))) (t+min (a+y+ρ-2*τ) 0)+1)/2-1)-(a+y+ρ-2*τ)<=φ:=
  (s.wj0 (by (first|lia +qlia|omega)) hτ).zero j
 have four:=s.outsideFour64 rfl j
 have gain:=s.boost rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.a j
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases hτ:8<=τ
 · have v:=law hτ
   have y0:=yu (by (first|lia +qlia|omega))
   subst y
   rw[max_eq_right (by (first|lia +qlia|omega):0<=τ-4)]
   have lo:a<=8*a+20*ρ-8*τ+H:=by clear*-d pol mh;(first|lia +qlia|omega)
   have easy (neg:a+0+ρ-2*τ<=0): -(a+0+ρ-2*τ)-2 <= 2*φ:=by
    clear*-v neg ha d tt mh hτ
    first | lia | omega
   clear*-d lo hτ easy pl mh ha dv
   by_cases exact8:τ=8
   · (first|lia +qlia|omega)
   have next:12<=τ:=by (first|lia +qlia|omega)
   by_cases neg:a+0+ρ-2*τ<=0
   · have:=easy neg
     by_cases z:H=0<;>first | lia | omega
   (first|lia +qlia|omega)
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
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
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear*-de5;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z+1:=by clear*-de5;(first|lia +qlia|omega)
   subst a;grind -ring
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-de6;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear*-de6;(first|lia +qlia|omega)
   subst a;grind -ring
 have big:16<=8*a+20*ρ-8*τ:=by clear*-d de3 de4 de5 de6;(first|lia +qlia|omega)
 by_cases eq:8*a+20*ρ-8*τ=16
 · rw[eq];obtain ⟨z,hz⟩:2∣ρ:=by clear*-eq;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z+2:=by clear*-eq;(first|lia +qlia|omega)
   subst a;grind -ring
 have h20:20<=8*a+20*ρ-8*τ:=by clear*-big eq;(first|lia +qlia|omega)
 clear*-h20 ha ht mh yl yh yu pol pl exterior dv;first | lia | omega
theorem qWe {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 zHW ⟨433571,727405,-195973,302316,-847952,908423,422027⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=ucQ 4 τ:=by unfold ucQ;split_ifs<;>(first|lia +qlia|omega)
 interval_cases k
 ·have c:=xA1 row dw jl early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xH3 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xEV row dw jl early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xuD row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xD4 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
theorem xDA {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=433324*(8*a+20*ρ-8*τ)+735633*H-202225*a+301474*y-808228*τ+916982*max 0 (τ-4)+415775*φ+8990289:=by
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-de0;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear*-de0;(first|lia +qlia|omega)
   subst a;grind -ring
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear*-de1;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z-1:=by clear*-de1;(first|lia +qlia|omega)
   subst a;grind -ring
 have big:-4<=8*a+20*ρ-8*τ:=by clear*-d de0 de1;(first|lia +qlia|omega)
 clear*-big ha ht mh hy pol pl;first | lia | omega
theorem xzp {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0) (early:wdd l a ρ τ y t φ):
 441041*(a%2)<=433324*(8*a+20*ρ-8*τ)+735633*H-202225*a+301474*y-808228*τ+916982*(if τ=8 then τ else max 0 (τ-4))+415775*φ+4494195:=by
 have e76:τ=4->a=3->H= 4->ρ=0->y=1->t=4->3<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;(first|lia +qlia|omega))
  have v:=e.first jl
  norm_num [wfi,ufA,zz,wd1] at v<;>(first|lia +qlia|omega)
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases local70:8*a+20*ρ-8*τ= -8/\τ=4
 · obtain ⟨de1,rfl⟩:=local70
   have hh:=(pos de1).2
   have hp:=pay
   rw[de1]
   obtain ⟨z,hz⟩:2∣ρ:=by clear*-de1;(first|lia +qlia|omega)
   subst ρ;have ea:a=4-5*z-1:=by clear*-de1;(first|lia +qlia|omega)
   subst a;clear*-hn hp ha tt hh pl par hy e76;by_cases z76:z=0<;>(first|lia +qlia|omega)
 suffices aux:441041*(a%2)<=433324*(8*a+20*ρ-8*τ)+735633*H-202225*a+301474*y-808228*τ+916982*(if τ=8 then τ else max 0 (τ-4))+415775*φ+4494195 by (first|lia +qlia|omega)
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   ·exact (local70 ⟨de1,small⟩).elim
   have hi:8<=τ:=by clear*-ht dv hpos small;(first|lia +qlia|omega)
   have b:=s.hard (by (first|lia +qlia|omega)) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear*-de1;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z-1:=by clear*-de1;(first|lia +qlia|omega)
   subst a
   subst l
   have fa:=f.a rfl;have bA:=b.A rfl
   by_cases hneg:τ-5*z-1+1+2*z-2*τ<0
   · by_cases htz:1<=τ-5*z-1\/t+(τ-5*z-1+1+2*z-2*τ)<0
     · have bA':=bA hneg htz
       clear*-ha hi tt hh dv fa bA';(first|lia +qlia|omega)
     · clear*-ha hi tt hh dv fa hneg htz;first | lia | omega
   clear*-ha hi tt hh dv fa hneg
   by_cases hae:(τ-5*z-1)%2=0<;>by_cases hze:(τ-5*z-1+1+2*z-2*τ)%2=0<;>first | lia | omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-de2;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear*-de2;(first|lia +qlia|omega)
   subst a;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.a j
   clear*-ha ht tt mh dv pl hy pol f1 de2 fresh az par
   by_cases small:τ=4
   · subst τ;grind -ring
   by_cases eight:τ=8
   · subst τ;grind -ring
   by_cases null70:τ=0
   ·subst τ;grind -ring
   have hi70:12<=τ:=by (first|lia +qlia|omega)
   rw[if_neg eight,max_eq_right (by (first|lia +qlia|omega))]
   clear*-hi70 ha tt mh dv pl hy pol az par
   by_cases far70:36<=τ
   ·(first|lia +qlia|omega)
   rcases (show τ=12\/τ=16\/τ=20\/τ=24\/τ=28\/τ=32 by clear*-hi70 far70 dv;(first|lia +qlia|omega)) with rfl|rfl|rfl|rfl|rfl|rfl<;>grind -ring
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear*-de3;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z:=by clear*-de3;(first|lia +qlia|omega)
   subst a
   clear*-ha ht tt mh hy pol fa dv pl par
   by_cases wj9:τ=0
   ·subst τ;grind -ring
   by_cases few70:τ=4
   ·subst τ;grind -ring
   by_cases eq70:τ=8
   ·subst τ;grind -ring
   have lo70:12<=τ:=by (first|lia +qlia|omega)
   rw[if_neg eq70,max_eq_right (by (first|lia +qlia|omega))]
   by_cases far70:16<=τ
   ·(first|lia +qlia|omega)
   have u70:τ=12:=by clear*-lo70 far70 dv;(first|lia +qlia|omega)
   subst τ;grind -ring
 have big:4<=8*a+20*ρ-8*τ:=by clear*-d de1 de2 de3;(first|lia +qlia|omega)
 by_cases eq:8*a+20*ρ-8*τ=4
 · rw[eq];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-eq;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear*-eq;(first|lia +qlia|omega)
   subst a;grind -ring
 by_cases eq2:8*a+20*ρ-8*τ=8
 · rw[eq2];clear*-eq2 ha ht tt mh hy pol fa dv pl;by_cases hot70:τ=0<;>first | lia | omega
 have h12:12<=8*a+20*ρ-8*τ:=by clear*-eq eq2 big;(first|lia +qlia|omega)
 clear*-h12 ha ht mh hy pol pl;first | lia | omega
set_option maxHeartbeats 3000000 in
theorem xKH {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=433324*(8*a+20*ρ-8*τ)+735633*H-202225*a+301474*y-808228*τ+916982*(if τ=8 then τ else max 0 (τ-4))+415775*φ:=by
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
 have fp:=floor.a jl
 have fee:=qDl s jl dv (by clear*-base;(first|lia +qlia|omega)) (by clear*-mh;(first|lia +qlia|omega)) yl yh pl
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
 ·by_cases h1:(a+y+ρ-2*τ)/2<= -1
  ·by_cases h2:τ/4<= 0
   ·clear*-ha dv dl yl h1 h2;(first|lia +qlia|omega)
   ·by_cases h3:(a+y+ρ-2*τ)/2<= -3
    ·by_cases h4:ρ<= 1
     ·by_cases h5:τ/4<= 1
      ·clear*-dv dl hy h2 h3 h4 h5;(first|lia +qlia|omega)
      ·clear*-hn mh dl hy sharp fee eb h3 h4 h5;first | lia | omega
     ·by_cases h5:τ/4<= 1
      ·by_cases h6:t<= 0
       ·clear*-ha tt mh hy h2 h6;(first|lia +qlia|omega)
       ·clear*-ha dv hn tt pl yh eb h0 h4 h5 h6;first | lia | omega
      ·clear*-ha hn mh dl hy sharp fee yl eb h0 h3 h4 h5;first | lia | omega
    ·by_cases h4:a/2<= 1
     ·by_cases h5:H<= 2
      ·by_cases h6:a/2<= 0
       ·clear*-hn mh pl yh eb h2 h3 h6;first | lia | omega
       ·by_cases h7:a<= 2
        ·by_cases h8:t<= 2
         ·clear*-hn tt mh pl sharp eb h1 h2 h3 h6 h7 h8;first | lia | omega
         ·clear*-tt yh h5 h7 h8;(first|lia +qlia|omega)
        ·clear*-hn mh fp sharp yh eb h2 h3 h4 h5 h6 h7;first | lia | omega
      ·by_cases h6:ρ<= 0
       ·clear*-dl h2 h4 h6;(first|lia +qlia|omega)
       ·clear*-hn fp yh eb h2 h3 h5 h6;first | lia | omega
     ·by_cases h5:(a+y+ρ-2*τ)/2<= -2
      ·by_cases h6:τ/4<= 1
       ·clear*-dv dl hy no4 h2 h4 h5 h6;first | lia | omega
       ·clear*-ha ht dv fp hy tt hn mh dl pol fee yh eb h3 h6;first | lia | omega
      ·clear*-hn mh dl pl fp sharp yh eb h1 h2 h4 h5;first | lia | omega
  ·by_cases h2:τ/4<= 0
   ·by_cases h3:a/2<= 0
    ·by_cases h4:ρ<= -1
     ·clear*-ht dl h3 h4;(first|lia +qlia|omega)
     ·clear*-ha dv hn mh fp hy ez h0 h1 h2 h4;first | lia | omega
    ·by_cases h4:(a+y+ρ-2*τ)/2<= 0
     ·clear*-dv dl yl h2 h3 h4;(first|lia +qlia|omega)
     ·clear*-ht dv hn mh fp hy pol ez h2 h4;first | lia | omega
   ·clear*-ha hn mh dl fp sharp yh eb h1 h2;first | lia | omega
theorem xBt {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=433324*(8*a+20*ρ-8*τ)+735633*H-202225*a+301474*y-808228*τ+916982*max 0 (τ-4)+415775*φ-4447079:=by
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.wgB jl
 grind -ring
theorem xI2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=433324*(8*a+20*ρ-8*τ)+735633*H-202225*a+301474*y-808228*τ+916982*(if τ=8 then τ else max 0 (τ-4))+415775*φ:=by
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.uuO
 have noFour:=s.jRJ
 have law (hτ:8<=τ):min 0 ((min (min ((3*a+1)/2) (min ((4*a+3*y+4*ρ+1)/2) (t+4*τ-y-max 0 (-(a+y+ρ-2*τ))))) (t+min (a+y+ρ-2*τ) 0)+1)/2-1)-(a+y+ρ-2*τ)<=φ:=
  (s.wj0 (by (first|lia +qlia|omega)) hτ).zero j
 have four:=s.outsideFour64 rfl j
 have gain:=s.boost rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.a j
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases hτ:8<=τ
 · have v:=law hτ
   have y0:=yu (by (first|lia +qlia|omega))
   subst y
   rw[max_eq_right (by (first|lia +qlia|omega):0<=τ-4)]
   have lo:a<=8*a+20*ρ-8*τ+H:=by clear*-d pol mh;(first|lia +qlia|omega)
   have easy (neg:a+0+ρ-2*τ<=0): -(a+0+ρ-2*τ)-2 <= 2*φ:=by
    clear*-v neg ha d tt mh hτ
    first | lia | omega
   clear*-d lo hτ easy pl mh ha dv
   by_cases exact8:τ=8
   · (first|lia +qlia|omega)
   have next:12<=τ:=by (first|lia +qlia|omega)
   by_cases neg:a+0+ρ-2*τ<=0
   · have:=easy neg
     by_cases z:H=0<;>first | lia | omega
   (first|lia +qlia|omega)
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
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
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear*-de5;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z+1:=by clear*-de5;(first|lia +qlia|omega)
   subst a;grind -ring
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-de6;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear*-de6;(first|lia +qlia|omega)
   subst a;grind -ring
 have big:16<=8*a+20*ρ-8*τ:=by clear*-d de3 de4 de5 de6;(first|lia +qlia|omega)
 by_cases eq:8*a+20*ρ-8*τ=16
 · rw[eq];obtain ⟨z,hz⟩:2∣ρ:=by clear*-eq;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z+2:=by clear*-eq;(first|lia +qlia|omega)
   subst a;grind -ring
 have h20:20<=8*a+20*ρ-8*τ:=by clear*-big eq;(first|lia +qlia|omega)
 clear*-h20 ha ht mh yl yh yu pol pl exterior dv;first | lia | omega
theorem xjZ {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 zHW ⟨433324,735633,-202225,301474,-808228,916982,415775⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=ucQ 4 τ:=by unfold ucQ;split_ifs<;>(first|lia +qlia|omega)
 interval_cases k
 ·have c:=xDA row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xzp row dw jl early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xKH row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xBt row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xI2 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
theorem pay10 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),zHW p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:l=0) (infty:3*A+8*R+S-8*U<=3*W-8):
 wzl W n0 n1 v den E i m:=by
 apply wzl.pair
 · have data:=invoice _ _ (qWe level jl)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 · have data:=invoice _ _ (xjZ level jl)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaLocal10Step63
section ProofsBetaCross9a69
section UnitBetaLocal9aStep63
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem xzs {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0) (early:wdd l a ρ τ y t φ):
 441041*(a%2)<=439945*(8*a+20*ρ-8*τ)+782532*H-302092*a+244493*y-796960*τ+757447*max 0 (τ-4)+547695*φ+8990289:=by
 have e76:τ=4->a=0->H= -1->ρ=1->y=1->t=0->2<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;(first|lia +qlia|omega))
  have v:=e.first jl
  norm_num [wfi,ufA,zz,wd1] at v<;>(first|lia +qlia|omega)
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.wgB jl
 have fee74:=qDl s j dv (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by split_ifs at hy <;>(first|lia +qlia|omega)) (by split_ifs at hy <;>(first|lia +qlia|omega)) pl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-de0;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear*-de0;(first|lia +qlia|omega)
   subst a;grind -ring
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear*-de1;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z-1:=by clear*-de1;(first|lia +qlia|omega)
   subst a;grind -ring
 have big:-4<=8*a+20*ρ-8*τ:=by clear*-d de0 de1;(first|lia +qlia|omega)
 clear*-fee74 big ha ht mh hy pol pl;first | lia | omega
set_option maxHeartbeats 3000000 in
theorem xE8 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=439945*(8*a+20*ρ-8*τ)+782532*H-302092*a+244493*y-796960*τ+757447*(if τ=8 then τ else max 0 (τ-4))+547695*φ+4494195+242886*i:=by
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
 have fp:=floor.a jl
 have fee:=qDl s jl dv (by clear*-base;(first|lia +qlia|omega)) (by clear*-mh;(first|lia +qlia|omega)) yl yh pl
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
 by_cases h0:(a+y+ρ-2*τ)/2<= -1
 ·by_cases h1:τ/4<= 0
  ·clear*-ha dv dl yl h0 h1;(first|lia +qlia|omega)
  ·by_cases h2:(a+y+ρ-2*τ)/2<= -3
   ·by_cases h3:a/2<= -1
    ·clear*-ha h3;(first|lia +qlia|omega)
    ·by_cases h4:ρ<= 1
     ·by_cases h5:a<= 0
      ·clear*-dl h1 h4 h5;(first|lia +qlia|omega)
      ·by_cases h6:τ/4<= 1
       ·by_cases h7:t<= 1
        ·by_cases h8:ρ<= 0
         ·clear*-dv dl hy h1 h2 h6 h8;(first|lia +qlia|omega)
         ·clear*-dv tt hy mi yl h2 h4 h5 h6 h7 h8;first | lia | omega
        ·by_cases h8:(a+y+ρ-2*τ)/2<= -4
         ·clear*-dv dl yl h5 h6 h8;(first|lia +qlia|omega)
         ·by_cases h9:a/2<= 0
          ·by_cases h10:ρ<= 0
           ·clear*-dl h1 h9 h10;(first|lia +qlia|omega)
           ·clear*-dv hn tt fp yh eb h5 h6 h7 h10;first | lia | omega
          ·clear*-dv dl hy h1 h2 h6 h9;(first|lia +qlia|omega)
       ·clear*-hn mh dl hy pol fee yh eb h2 h4 h6;first | lia | omega
     ·by_cases h5:τ/4<= 1
      ·clear*-ha dv hn mh pl yl eb h3 h4 h5;first | lia | omega
      ·by_cases h6:τ/4<= 2
       ·clear*-dv hn mh dl fee yh e8 h4 h5 h6;first | lia | omega
       ·clear*-ha hn mh dl pl hy pol fee yh eb h6;first | lia | omega
   ·by_cases h3:τ/4<= 1
    ·by_cases h4:a/2<= 0
     ·clear*-hn mh fp yh eb h1 h2 h4;first | lia | omega
     ·by_cases h5:a<= 2
      ·clear*-hn mh pl yh eb h1 h2 h4 h5;first | lia | omega
      ·by_cases h6:H<= 1
       ·by_cases h7:ρ<= 0
        ·clear*-hn mh pl fp pol yl yh eb h1 h2 h6 h7;first | lia | omega
        ·clear*-dv hn mh pl yl eb h3 h5 h7;first | lia | omega
       ·by_cases h7:ρ<= 0
        ·by_cases h8:a/2<= 1
         ·clear*-dl fp po pay yh eb h1 h2 h5 h6 h7 h8;first | lia | omega
         ·by_cases h9:(a+y+ρ-2*τ)/2<= -2
          ·by_cases h10:a<= 4
           ·by_cases h11:ρ<= -1
            ·clear*-dl h1 h10 h11;(first|lia +qlia|omega)
            ·clear*-hn fp yh eb h2 h3 h6 h8 h11;first | lia | omega
           ·clear*-dv dl hy h1 h3 h9 h10;(first|lia +qlia|omega)
          ·clear*-hn dl fp pol pay yl yh eb h1 h5 h6 h9;first | lia | omega
        ·clear*-dv hn pl yl eb h3 h5 h6 h7;first | lia | omega
    ·clear*-hn mh dl fp pol yl yh eb h2 h3;first | lia | omega
 ·by_cases h1:τ/4<= 0
  ·by_cases h2:a/2<= -1
   ·clear*-ha h2;(first|lia +qlia|omega)
   ·by_cases h3:(a+y+ρ-2*τ)/2<= 0
    ·by_cases h4:ρ<= -1
     ·by_cases h5:a/2<= 0
      ·clear*-ht dl h4 h5;(first|lia +qlia|omega)
      ·by_cases h6:a<= 2
       ·by_cases h7:ρ<= -2
        ·clear*-ht dl h6 h7;(first|lia +qlia|omega)
        ·clear*-dv hn mh fp yh ez h0 h1 h5 h7;first | lia | omega
       ·clear*-dv dl yl h1 h3 h6;(first|lia +qlia|omega)
     ·clear*-ha dv hn mh fp ez h0 h1 h2 h4;first | lia | omega
    ·by_cases h4:a/2<= 1
     ·clear*-ht hn mh fp hy ez h1 h3 h4;first | lia | omega
     ·by_cases h5:(a+y+ρ-2*τ)/2<= 1
      ·by_cases h6:ρ<= -3
       ·clear*-dv dl yl h1 h5 h6;(first|lia +qlia|omega)
       ·by_cases h7:a<= 4
        ·by_cases h8:ρ<= -2
         ·clear*-ht dl pol h7 h8;(first|lia +qlia|omega)
         ·clear*-hn mh fp yh ez h3 h4 h8;first | lia | omega
        ·clear*-dv hn mh pl yl ez h1 h4 h6 h7;first | lia | omega
      ·by_cases h6:a/2<= 3
       ·by_cases h7:ρ<= -3
        ·clear*-ht hn pl hy mi ez h1 h5 h6 h7;first | lia | omega
        ·clear*-hn mh pl yh ez h4 h5 h7;first | lia | omega
       ·by_cases h7:ρ<= -4
        ·by_cases h8:(a+y+ρ-2*τ)/2<= 2
         ·clear*-dv dl po yl h1 h7 h8;(first|lia +qlia|omega)
         ·by_cases h9:a/2<= 5
          ·by_cases h10:ρ<= -5
           ·clear*-ht dl h9 h10;(first|lia +qlia|omega)
           ·clear*-ht dv hn mh fp hy ez h1 h8 h10;first | lia | omega
          ·by_cases h10:(a+y+ρ-2*τ)/2<= 3
           ·clear*-ht dv pol yl h1 h9 h10;first | lia | omega
           ·by_cases h11:a/2<= 6
            ·clear*-ht hn mh fp hy ez h1 h10 h11;first | lia | omega
            ·by_cases h12:(a+y+ρ-2*τ)/2<= 4
             ·clear*-ht dv hn mh pl pol yl ez h1 h11 h12;first | lia | omega
             ·clear*-ht dv hn mh fp pol yl ez h1 h12;first | lia | omega
        ·clear*-dv hn mh fp yh ez h1 h5 h6 h7;first | lia | omega
  ·clear*-ha hn mh dl fp hy pol yh eb ez h0 h1;first | lia | omega
set_option maxHeartbeats 3000000 in
theorem xGs {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=439945*(8*a+20*ρ-8*τ)+782532*H-302092*a+244493*y-796960*τ+757447*(if τ=8 then τ else max 0 (τ-4))+547695*φ+242886*i:=by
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
 have fp:=floor.a jl
 have fee:=qDl s jl dv (by clear*-base;(first|lia +qlia|omega)) (by clear*-mh;(first|lia +qlia|omega)) yl yh pl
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
 ·by_cases h1:(a+y+ρ-2*τ)/2<= -1
  ·by_cases h2:τ/4<= 0
   ·clear*-ha dv dl yl h1 h2;(first|lia +qlia|omega)
   ·by_cases h3:(a+y+ρ-2*τ)/2<= -3
    ·by_cases h4:ρ<= 1
     ·by_cases h5:τ/4<= 1
      ·clear*-dv dl hy h2 h3 h4 h5;(first|lia +qlia|omega)
      ·clear*-hn mh dl hy sharp fee yh eb ez h3 h4 h5;first | lia | omega
     ·by_cases h5:τ/4<= 1
      ·clear*-ha dv hn mh pl hy eb h0 h2 h4 h5;first | lia | omega
      ·clear*-ha hn mh dl sharp fee yh eb h0 h4 h5;first | lia | omega
    ·by_cases h4:τ/4<= 1
     ·by_cases h5:(a+y+ρ-2*τ)/2<= -2
      ·by_cases h6:a/2<= 1
       ·by_cases h7:ρ<= 0
        ·clear*-dl h2 h6 h7;(first|lia +qlia|omega)
        ·by_cases h8:H<= 1
         ·by_cases h9:a/2<= 0
          ·clear*-hn mh fp yh eb h2 h3 h9;first | lia | omega
          ·clear*-hn mh fp sharp eb h2 h3 h5 h7 h8 h9;first | lia | omega
         ·by_cases h9:a/2<= 0
          ·clear*-hn fp yh eb h2 h3 h8 h9;first | lia | omega
          ·by_cases h10:t<= 2
           ·clear*-hn tt fp eb h2 h3 h8 h9 h10;first | lia | omega
           ·clear*-hn tt fp yh eb h3 h4 h7 h9 h10;first | lia | omega
       ·clear*-dv dl hy no4 h2 h4 h5 h6;first | lia | omega
      ·clear*-hn mh dl fp hy sharp yh eb h2 h5;first | lia | omega
     ·clear*-hn mh dl fp sharp yl yh eb h2 h3 h4;first | lia | omega
  ·by_cases h2:τ/4<= 0
   ·by_cases h3:a/2<= 0
    ·by_cases h4:ρ<= -1
     ·clear*-ht dl h3 h4;(first|lia +qlia|omega)
     ·clear*-ha dv hn mh fp hy ez h0 h1 h2 h4;first | lia | omega
    ·by_cases h4:(a+y+ρ-2*τ)/2<= 0
     ·clear*-dv dl yl h2 h3 h4;(first|lia +qlia|omega)
     ·by_cases h5:a/2<= 1
      ·clear*-ht hn mh fp hy ez h2 h4 h5;first | lia | omega
      ·by_cases h6:(a+y+ρ-2*τ)/2<= 1
       ·by_cases h7:a<= 4
        ·clear*-ht dv hn mh fp pol ez h2 h4 h5 h7;first | lia | omega
        ·clear*-ht dv pol yl h2 h6 h7;(first|lia +qlia|omega)
       ·clear*-ht dv hn mh fp hy pol ez h2 h6;first | lia | omega
   ·clear*-hn mh dl fp hy sharp yh eb ez h1 h2;first | lia | omega
set_option maxHeartbeats 3000000 in
theorem xLQ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=439945*(8*a+20*ρ-8*τ)+782532*H-302092*a+244493*y-796960*τ+757447*max 0 (τ-4)+547695*φ-4447079:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.tri rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<= φ:=(floor.wgB (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have yh:y<=1:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have fp:=floor.a jl
 have fee:=qDl s jl dv (by clear*-base;(first|lia +qlia|omega)) (by clear*-mh;(first|lia +qlia|omega)) yl yh pl
 subst l
 clear floor s
 obtain ⟨dl,tr,tx⟩:=base
 have ez:0<=max 0 (τ-4):=by clear*-ht;(first|lia +qlia|omega)
 have eb:τ-4<=max 0 (τ-4):=by clear*-ht;(first|lia +qlia|omega)
 generalize he:max 0 (τ-4)=ew at ez eb ⊢
 clear he
 by_cases h0:τ/4<= 0
 ·clear*-dv mh dl pl tr yl ez h0;first | lia | omega
 ·by_cases h1:(a+y+ρ-2*τ)/2<= -3
  ·by_cases h2:τ/4<= 1
   ·clear*-dv dl hy tr h0 h1 h2;(first|lia +qlia|omega)
   ·clear*-mh dl tr fee yh eb h2;(first|lia +qlia|omega)
  ·by_cases h2:ρ<= 2
   ·by_cases h3:t<= 1
    ·clear*-tt mh dl tr tx yh h0 h1 h2 h3;first | lia | omega
    ·clear*-tt fp tr yh eb h0 h1 h3;first | lia | omega
   ·clear*-mh fp tr yh eb h1 h2;(first|lia +qlia|omega)
set_option maxHeartbeats 3000000 in
theorem xC6 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=439945*(8*a+20*ρ-8*τ)+782532*H-302092*a+244493*y-796960*τ+757447*(if τ=8 then τ else max 0 (τ-4))+547695*φ:=by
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
 have fp:=floor.a jl
 have fee:=qDl s jl dv (by clear*-base;(first|lia +qlia|omega)) (by clear*-mh;(first|lia +qlia|omega)) yl yh pl
 have ex0:=(s.extra rfl).2.2.1
 have gain:=s.boost rfl
 have noFour:=s.jRJ
 have exterior:=s.uuO
 have bonus:=s.deep rfl
 have four:=s.outsideFour64 rfl jl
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
 ·by_cases h1:(a+y+ρ-2*τ)/2<= -1
  ·by_cases h2:τ/4<= 0
   ·clear*-ha dv dl yl h1 h2;(first|lia +qlia|omega)
   ·by_cases h3:(a+y+ρ-2*τ)/2<= -4
    ·by_cases h4:τ/4<= 1
     ·clear*-ha dv dl yl h3 h4;(first|lia +qlia|omega)
     ·by_cases h5:τ/4<= 2
      ·clear*-dv mh dl p1 p3 fee e8 h3 h4 h5;first | lia | omega
      ·clear*-mh dl p1 p3 fee eb h3 h5;first | lia | omega
    ·by_cases h4:τ/4<= 1
     ·by_cases h5:(a+y+ρ-2*τ)/2<= -3
      ·by_cases h6:H<= 0
       ·by_cases h7:a<= 0
        ·clear*-mh fp p1 ez h0 h2 h3 h7;first | lia | omega
        ·by_cases h8:a/2<= 0
         ·by_cases h9:ρ<= 1
          ·clear*-dl h2 h8 h9;(first|lia +qlia|omega)
          ·clear*-dv mh pl yl ez h4 h7 h9;first | lia | omega
         ·clear*-ha dv mh yl exterior h2 h4 h5 h6 h8;first | lia | omega
       ·by_cases h7:t<= 1
        ·by_cases h8:ρ<= 1
         ·clear*-tt dl yl h2 h6 h7 h8;(first|lia +qlia|omega)
         ·clear*-ha dv fp yh ez h0 h3 h4 h6 h8;first | lia | omega
        ·by_cases h8:a<= 0
         ·clear*-tt fp p1 ez h0 h2 h3 h7 h8;first | lia | omega
         ·by_cases h9:H<= 5
          ·by_cases h10:ρ<= 1
           ·by_cases h11:a/2<= 0
            ·clear*-dl h2 h10 h11;(first|lia +qlia|omega)
            ·by_cases h12:a<= 2
             ·by_cases h13:H<= 3
              ·by_cases h14:t<= 2
               ·by_cases h15:ρ<= 0
                ·clear*-dl h2 h12 h15;(first|lia +qlia|omega)
                ·clear*-dv tt yl p1 noFour h2 h4 h7 h10 h11 h12 h14 h15;exfalso;apply noFour<;>(first|lia +qlia|omega)
               ·clear*-dv tt dl h4 h5 h12 h13 h14;first | lia | omega
              ·by_cases h14:ρ<= 0
               ·clear*-dl h2 h12 h14;(first|lia +qlia|omega)
               ·clear*-dv fp yh ez h3 h4 h11 h13 h14;first | lia | omega
             ·clear*-dv dl yl h4 h5 h12;(first|lia +qlia|omega)
           ·clear*-dv tt fp ez h0 h4 h5 h7 h8 h10;first | lia | omega
          ·by_cases h10:a/2<= 0
           ·clear*-dv dl fp ez h3 h4 h9 h10;first | lia | omega
           ·clear*-dv dl fp yl ez h4 h5 h9 h10;first | lia | omega
      ·by_cases h6:a/2<= 2
       ·by_cases h7:H<= 3
        ·by_cases h8:a<= 4
         ·by_cases h9:H<= 2
          ·by_cases h10:a/2<= 1
           ·clear*-mh fp p1 ez h2 h5 h10;(first|lia +qlia|omega)
           ·clear*-ha dv mh pl yl exterior ez h1 h4 h9 h10;first | lia | omega
          ·by_cases h10:ρ<= 0
           ·clear*-yh p3 h2 h7 h8 h10;(first|lia +qlia|omega)
           ·clear*-fp yh ez h2 h5 h9 h10;(first|lia +qlia|omega)
         ·clear*-dv mh pl yl yh exterior ez h2 h4 h7 h8;first | lia | omega
        ·by_cases h8:ρ<= -1
         ·clear*-dl h2 h6 h8;(first|lia +qlia|omega)
         ·by_cases h9:a/2<= 1
          ·clear*-fp p1 ez h2 h5 h7 h9;(first|lia +qlia|omega)
          ·by_cases h10:a<= 4
           ·by_cases h11:H<= 4
            ·by_cases h12:ρ<= 0
             ·clear*-dl yl gain ez h2 h4 h7 h8 h9 h10 h11 h12;first | lia | omega
             ·clear*-dv pl yl ez h4 h7 h9 h12;first | lia | omega
            ·by_cases h12:t<= 4
             ·clear*-tt yl h9 h11 h12;(first|lia +qlia|omega)
             ·clear*-tt fp p1 ez h2 h4 h5 h8 h9 h12;first | lia | omega
           ·clear*-dv fp yh ez h4 h5 h7 h8 h9 h10;first | lia | omega
       ·by_cases h7:(a+y+ρ-2*τ)/2<= -2
        ·clear*-dv dl yl h4 h6 h7;(first|lia +qlia|omega)
        ·by_cases h8:a/2<= 3
         ·clear*-mh fp yl p1 exterior ez h1 h2 h4 h6 h7 h8;first | lia | omega
         ·clear*-mh dl fp yl exterior ez h1 h2 h4 h7 h8;first | lia | omega
     ·clear*-mh dl fp yl yh exterior eb h0 h1 h3 h4;first | lia | omega
  ·by_cases h2:τ/4<= 0
   ·by_cases h3:y<= 0
    ·by_cases h4:a<= 0
     ·clear*-ht mh fp ez h0 h1 h3 h4;first | lia | omega
     ·by_cases h5:ρ<= -1
      ·by_cases h6:(a+y+ρ-2*τ)/2<= 0
       ·clear*-dv dl yl h2 h5 h6;(first|lia +qlia|omega)
       ·by_cases h7:a/2<= 1
        ·clear*-ht mh fp ez h3 h6 h7;(first|lia +qlia|omega)
        ·by_cases h8:(a+y+ρ-2*τ)/2<= 1
         ·by_cases h9:a<= 4
          ·clear*-ha ht dv hn tt mh dl fp pl yl yh p3 ez eb e8 h3 h6 h7 h9;first | lia | omega
          ·clear*-ht dv dl yl ex0 h2 h4 h8 h9;first | lia | omega
         ·clear*-ht dv mh dl fp p3 ez h2 h3 h4 h7 h8;first | lia | omega
      ·clear*-mh fp ez h1 h3 h4 h5;(first|lia +qlia|omega)
    ·by_cases h4:(a+y+ρ-2*τ)/2<= 0
     ·by_cases h5:t<= 0
      ·clear*-ha tt mh h3 h5;(first|lia +qlia|omega)
      ·clear*-dv tt dl pl ez h0 h2 h3 h4 h5;first | lia | omega
     ·by_cases h5:a/2<= 1
      ·by_cases h6:ρ<= -2
       ·clear*-ht dl h5 h6;(first|lia +qlia|omega)
       ·by_cases h7:a<= 2
        ·by_cases h8:(a+y+ρ-2*τ)/2<= 1
         ·by_cases h9:ρ<= -1
          ·clear*-ht dl h7 h9;(first|lia +qlia|omega)
          ·clear*-ht mh pl yh ez h0 h4 h9;first | lia | omega
         ·clear*-ht mh pl yh ez h0 h7 h8;first | lia | omega
        ·clear*-dv mh pl ez h2 h3 h6 h7;first | lia | omega
      ·by_cases h6:(a+y+ρ-2*τ)/2<= 1
       ·clear*-dv dl h2 h3 h5 h6;(first|lia +qlia|omega)
       ·by_cases h7:a/2<= 2
        ·by_cases h8:ρ<= -2
         ·clear*-ht dl p2 h7 h8;(first|lia +qlia|omega)
         ·clear*-mh pl yh ez h5 h6 h8;(first|lia +qlia|omega)
        ·by_cases h8:ρ<= -3
         ·by_cases h9:(a+y+ρ-2*τ)/2<= 3
          ·by_cases h10:a/2<= 3
           ·clear*-ht dl h8 h10;(first|lia +qlia|omega)
           ·by_cases h11:(a+y+ρ-2*τ)/2<= 2
            ·clear*-dv dl h2 h3 h10 h11;(first|lia +qlia|omega)
            ·by_cases h12:a<= 8
             ·clear*-ht fp yh p3 ez h8 h10 h11 h12;first | lia | omega
             ·by_cases h13:ρ<= -4
              ·clear*-ht dv dl ex0 h2 h3 h9 h12 h13;first | lia | omega
              ·clear*-mh fp yh ez h2 h11 h12 h13;first | lia | omega
          ·by_cases h10:a/2<= 5
           ·clear*-ht mh fp yh ez h9 h10;(first|lia +qlia|omega)
           ·by_cases h11:(a+y+ρ-2*τ)/2<= 4
            ·by_cases h12:a<= 12
             ·clear*-ht mh dl fp yh p3 ez h2 h9 h10 h12;first | lia | omega
             ·clear*-ht dv dl fp yh p3 ez h2 h3 h9 h11 h12;first | lia | omega
            ·clear*-ht dv mh dl fp yh p3 ez h2 h9 h11;first | lia | omega
         ·clear*-dv mh fp yh ez h2 h6 h7 h8;first | lia | omega
   ·clear*-mh dl fp yl yh exterior ez h1 h2;first | lia | omega
theorem xjp {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 zHW ⟨439945,782532,-302092,244493,-796960,757447,547695⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=ucQ 4 τ:=by unfold ucQ;split_ifs<;>(first|lia +qlia|omega)
 interval_cases k
 ·have c:=xzs row dw jl early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xE8 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xGs row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xLQ row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xC6 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
set_option maxHeartbeats 3800000
theorem xJ8 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=438951*(8*a+20*ρ-8*τ)+789622*H-301230*a+242973*y-763212*τ+764537*max 0 (τ-4)+561215*φ+8990289:=by
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.wgB jl
 have fee74:=qDl s j dv (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by split_ifs at hy <;>(first|lia +qlia|omega)) (by split_ifs at hy <;>(first|lia +qlia|omega)) pl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-de0;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear*-de0;(first|lia +qlia|omega)
   subst a;grind -ring
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear*-de1;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z-1:=by clear*-de1;(first|lia +qlia|omega)
   subst a;grind -ring
 have big:-4<=8*a+20*ρ-8*τ:=by clear*-d de0 de1;(first|lia +qlia|omega)
 clear*-fee74 big ha ht mh hy pol pl;first | lia | omega
set_option maxHeartbeats 3000000 in
theorem xLP {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0) (early:wdd l a ρ τ y t φ):
 441041*(a%2)<=438951*(8*a+20*ρ-8*τ)+789622*H-301230*a+242973*y-763212*τ+764537*(if τ=8 then τ else max 0 (τ-4))+561215*φ+4494195:=by
 have e76:τ=4->a=3->H= 4->ρ=0->y=1->t=4->3<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;(first|lia +qlia|omega))
  have v:=e.first jl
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
 have fp:=floor.a jl
 have fee:=qDl s jl dv (by clear*-base;(first|lia +qlia|omega)) (by clear*-mh;(first|lia +qlia|omega)) yl yh pl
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
 by_cases h0:(a+y+ρ-2*τ)/2<= -1
 ·by_cases h1:τ/4<= 0
  ·clear*-ha dv dl yl h0 h1;(first|lia +qlia|omega)
  ·by_cases h2:(a+y+ρ-2*τ)/2<= -3
   ·by_cases h3:a/2<= -1
    ·clear*-ha h3;(first|lia +qlia|omega)
    ·by_cases h4:ρ<= 1
     ·by_cases h5:a<= 0
      ·clear*-dl h1 h4 h5;(first|lia +qlia|omega)
      ·by_cases h6:τ/4<= 1
       ·by_cases h7:t<= 1
        ·by_cases h8:ρ<= 0
         ·clear*-dv dl hy h1 h2 h6 h8;(first|lia +qlia|omega)
         ·clear*-dv tt hy mi yl h2 h4 h5 h6 h7 h8;first | lia | omega
        ·by_cases h8:(a+y+ρ-2*τ)/2<= -4
         ·clear*-dv dl yl h5 h6 h8;(first|lia +qlia|omega)
         ·by_cases h9:a/2<= 0
          ·by_cases h10:ρ<= 0
           ·clear*-dl h1 h9 h10;(first|lia +qlia|omega)
           ·clear*-dv hn tt fp yh eb h5 h6 h7 h10;first | lia | omega
          ·clear*-dv dl hy h1 h2 h6 h9;(first|lia +qlia|omega)
       ·clear*-hn mh dl hy pol fee yh eb h2 h4 h6;first | lia | omega
     ·by_cases h5:τ/4<= 1
      ·clear*-ha dv hn mh pl yl eb h3 h4 h5;first | lia | omega
      ·by_cases h6:τ/4<= 2
       ·clear*-dv hn mh dl fee yh e8 h4 h5 h6;first | lia | omega
       ·clear*-ha hn mh dl pl hy pol fee yh eb h6;first | lia | omega
   ·by_cases h3:τ/4<= 1
    ·by_cases h4:a/2<= 0
     ·clear*-hn mh fp yh eb h1 h2 h4;first | lia | omega
     ·by_cases h5:a<= 2
      ·clear*-hn mh pl yh eb h1 h2 h4 h5;first | lia | omega
      ·by_cases h6:H<= 1
       ·by_cases h7:ρ<= 0
        ·clear*-hn mh pl fp pol yl yh eb h1 h2 h6 h7;first | lia | omega
        ·clear*-dv hn mh pl yl eb h3 h5 h7;first | lia | omega
       ·by_cases h7:ρ<= 0
        ·by_cases h8:a/2<= 1
         ·clear*-e76 dl fp po pay yh eb h1 h2 h5 h6 h7 h8 ha dv tt mh pl hy ez
          by_contra! bad76
          have eu:=e76 (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega))
          (first|lia +qlia|omega)
         ·by_cases h9:(a+y+ρ-2*τ)/2<= -2
          ·by_cases h10:a<= 4
           ·by_cases h11:ρ<= -1
            ·clear*-dl h1 h10 h11;(first|lia +qlia|omega)
            ·clear*-hn fp yh eb h2 h3 h6 h8 h11;first | lia | omega
           ·clear*-dv dl hy h1 h3 h9 h10;(first|lia +qlia|omega)
          ·clear*-hn dl fp pol pay yl yh eb h1 h5 h6 h9;first | lia | omega
        ·clear*-dv hn pl yl eb h3 h5 h6 h7;first | lia | omega
    ·clear*-hn mh dl fp pol yl yh eb h2 h3;first | lia | omega
 ·by_cases h1:τ/4<= 0
  ·by_cases h2:a/2<= -1
   ·clear*-ha h2;(first|lia +qlia|omega)
   ·by_cases h3:(a+y+ρ-2*τ)/2<= 0
    ·by_cases h4:ρ<= -1
     ·by_cases h5:a/2<= 0
      ·clear*-ht dl h4 h5;(first|lia +qlia|omega)
      ·by_cases h6:a<= 2
       ·by_cases h7:ρ<= -2
        ·clear*-ht dl h6 h7;(first|lia +qlia|omega)
        ·clear*-dv hn mh fp yh ez h0 h1 h5 h7;first | lia | omega
       ·clear*-dv dl yl h1 h3 h6;(first|lia +qlia|omega)
     ·clear*-ha dv hn mh fp ez h0 h1 h2 h4;first | lia | omega
    ·by_cases h4:a/2<= 1
     ·clear*-ht hn mh fp hy ez h1 h3 h4;first | lia | omega
     ·by_cases h5:(a+y+ρ-2*τ)/2<= 1
      ·by_cases h6:ρ<= -3
       ·clear*-dv dl yl h1 h5 h6;(first|lia +qlia|omega)
       ·by_cases h7:a<= 4
        ·by_cases h8:ρ<= -2
         ·clear*-ht dl pol h7 h8;(first|lia +qlia|omega)
         ·clear*-hn mh fp yh ez h3 h4 h8;first | lia | omega
        ·clear*-dv hn mh pl yl ez h1 h4 h6 h7;first | lia | omega
      ·by_cases h6:a/2<= 3
       ·by_cases h7:ρ<= -3
        ·clear*-ht hn pl hy mi ez h1 h5 h6 h7;first | lia | omega
        ·clear*-hn mh pl yh ez h4 h5 h7;first | lia | omega
       ·by_cases h7:ρ<= -4
        ·by_cases h8:(a+y+ρ-2*τ)/2<= 2
         ·clear*-dv dl po yl h1 h7 h8;(first|lia +qlia|omega)
         ·by_cases h9:a/2<= 5
          ·by_cases h10:ρ<= -5
           ·clear*-ht dl h9 h10;(first|lia +qlia|omega)
           ·clear*-ht dv hn mh fp hy ez h1 h8 h10;first | lia | omega
          ·by_cases h10:(a+y+ρ-2*τ)/2<= 3
           ·clear*-ht dv pol yl h1 h9 h10;first | lia | omega
           ·by_cases h11:a/2<= 6
            ·clear*-ht hn mh fp hy ez h1 h10 h11;first | lia | omega
            ·by_cases h12:(a+y+ρ-2*τ)/2<= 4
             ·clear*-ht dv hn mh pl pol yl ez h1 h11 h12;first | lia | omega
             ·clear*-ht dv hn mh fp pol yl ez h1 h12;first | lia | omega
        ·clear*-dv hn mh fp yh ez h1 h5 h6 h7;first | lia | omega
  ·clear*-ha hn mh dl fp hy pol yh eb ez h0 h1;first | lia | omega
set_option maxHeartbeats 3000000 in
theorem xxD {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=438951*(8*a+20*ρ-8*τ)+789622*H-301230*a+242973*y-763212*τ+764537*(if τ=8 then τ else max 0 (τ-4))+561215*φ:=by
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
 have fp:=floor.a jl
 have fee:=qDl s jl dv (by clear*-base;(first|lia +qlia|omega)) (by clear*-mh;(first|lia +qlia|omega)) yl yh pl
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
 ·by_cases h1:(a+y+ρ-2*τ)/2<= -1
  ·by_cases h2:τ/4<= 0
   ·clear*-ha dv dl yl h1 h2;(first|lia +qlia|omega)
   ·by_cases h3:(a+y+ρ-2*τ)/2<= -3
    ·by_cases h4:ρ<= 1
     ·by_cases h5:τ/4<= 1
      ·clear*-dv dl hy h2 h3 h4 h5;(first|lia +qlia|omega)
      ·clear*-hn mh dl hy sharp fee yh eb ez h3 h4 h5;first | lia | omega
     ·by_cases h5:τ/4<= 1
      ·clear*-ha dv hn mh pl hy eb h0 h2 h4 h5;first | lia | omega
      ·clear*-ha hn mh dl sharp fee yh eb h0 h4 h5;first | lia | omega
    ·by_cases h4:τ/4<= 1
     ·by_cases h5:(a+y+ρ-2*τ)/2<= -2
      ·by_cases h6:a/2<= 1
       ·by_cases h7:ρ<= 0
        ·clear*-dl h2 h6 h7;(first|lia +qlia|omega)
        ·by_cases h8:H<= 1
         ·by_cases h9:a/2<= 0
          ·clear*-hn mh fp yh eb h2 h3 h9;first | lia | omega
          ·clear*-hn mh fp sharp eb h2 h3 h5 h7 h8 h9;first | lia | omega
         ·by_cases h9:a/2<= 0
          ·clear*-hn fp yh eb h2 h3 h8 h9;first | lia | omega
          ·by_cases h10:t<= 2
           ·clear*-hn tt fp eb h2 h3 h8 h9 h10;first | lia | omega
           ·clear*-hn tt fp yh eb h3 h4 h7 h9 h10;first | lia | omega
       ·clear*-dv dl hy no4 h2 h4 h5 h6;first | lia | omega
      ·clear*-hn mh dl fp hy sharp yh eb h2 h5;first | lia | omega
     ·clear*-hn mh dl fp sharp yl yh eb h2 h3 h4;first | lia | omega
  ·by_cases h2:τ/4<= 0
   ·by_cases h3:a/2<= 0
    ·by_cases h4:ρ<= -1
     ·clear*-ht dl h3 h4;(first|lia +qlia|omega)
     ·clear*-ha dv hn mh fp hy ez h0 h1 h2 h4;first | lia | omega
    ·by_cases h4:(a+y+ρ-2*τ)/2<= 0
     ·clear*-dv dl yl h2 h3 h4;(first|lia +qlia|omega)
     ·by_cases h5:a/2<= 1
      ·clear*-ht hn mh fp hy ez h2 h4 h5;first | lia | omega
      ·by_cases h6:(a+y+ρ-2*τ)/2<= 1
       ·by_cases h7:a<= 4
        ·clear*-ht dv hn mh fp pol ez h2 h4 h5 h7;first | lia | omega
        ·clear*-ht dv pol yl h2 h6 h7;(first|lia +qlia|omega)
       ·clear*-ht dv hn mh fp hy pol ez h2 h6;first | lia | omega
   ·clear*-hn mh dl fp hy sharp yh eb ez h1 h2;first | lia | omega
set_option maxHeartbeats 3000000 in
theorem xGw {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=438951*(8*a+20*ρ-8*τ)+789622*H-301230*a+242973*y-763212*τ+764537*max 0 (τ-4)+561215*φ-4447079:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.intt
 have mh:=s.mid (by decide)
 have base:=s.tri rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<= φ:=(floor.wgB (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have yh:y<=1:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have fp:=floor.a jl
 have fee:=qDl s jl dv (by clear*-base;(first|lia +qlia|omega)) (by clear*-mh;(first|lia +qlia|omega)) yl yh pl
 subst l
 clear floor s
 obtain ⟨dl,tr,tx⟩:=base
 have ez:0<=max 0 (τ-4):=by clear*-ht;(first|lia +qlia|omega)
 have eb:τ-4<=max 0 (τ-4):=by clear*-ht;(first|lia +qlia|omega)
 generalize he:max 0 (τ-4)=ew at ez eb ⊢
 clear he
 by_cases h0:τ/4<= 0
 ·clear*-dv mh dl pl tr yl ez h0;first | lia | omega
 ·by_cases h1:(a+y+ρ-2*τ)/2<= -3
  ·by_cases h2:τ/4<= 1
   ·clear*-dv dl hy tr h0 h1 h2;(first|lia +qlia|omega)
   ·clear*-mh dl tr fee yh eb h2;(first|lia +qlia|omega)
  ·by_cases h2:ρ<= 2
   ·by_cases h3:t<= 1
    ·clear*-tt mh dl tr tx yh h0 h1 h2 h3;first | lia | omega
    ·clear*-tt fp tr yh eb h0 h1 h3;first | lia | omega
   ·clear*-mh fp tr yh eb h1 h2;(first|lia +qlia|omega)
set_option maxHeartbeats 3000000 in
theorem xBL {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=438951*(8*a+20*ρ-8*τ)+789622*H-301230*a+242973*y-763212*τ+764537*(if τ=8 then τ else max 0 (τ-4))+561215*φ:=by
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
 have fp:=floor.a jl
 have fee:=qDl s jl dv (by clear*-base;(first|lia +qlia|omega)) (by clear*-mh;(first|lia +qlia|omega)) yl yh pl
 have ex0:=(s.extra rfl).2.2.1
 have gain:=s.boost rfl
 have noFour:=s.jRJ
 have exterior:=s.uuO
 have bonus:=s.deep rfl
 have four:=s.outsideFour64 rfl jl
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
 ·by_cases h1:(a+y+ρ-2*τ)/2<= -1
  ·by_cases h2:τ/4<= 0
   ·clear*-ha dv dl yl h1 h2;(first|lia +qlia|omega)
   ·by_cases h3:(a+y+ρ-2*τ)/2<= -4
    ·by_cases h4:τ/4<= 1
     ·clear*-ha dv dl yl h3 h4;(first|lia +qlia|omega)
     ·by_cases h5:τ/4<= 2
      ·clear*-dv mh dl p1 p3 fee e8 h3 h4 h5;first | lia | omega
      ·clear*-mh dl p1 p3 fee eb h3 h5;first | lia | omega
    ·by_cases h4:τ/4<= 1
     ·by_cases h5:(a+y+ρ-2*τ)/2<= -3
      ·by_cases h6:H<= 0
       ·by_cases h7:a<= 0
        ·clear*-mh fp p1 ez h0 h2 h3 h7;first | lia | omega
        ·by_cases h8:a/2<= 0
         ·by_cases h9:ρ<= 1
          ·clear*-dl h2 h8 h9;(first|lia +qlia|omega)
          ·clear*-dv mh pl yl ez h4 h7 h9;first | lia | omega
         ·clear*-ha dv mh yl exterior h2 h4 h5 h6 h8;first | lia | omega
       ·by_cases h7:t<= 1
        ·by_cases h8:ρ<= 1
         ·clear*-tt dl yl h2 h6 h7 h8;(first|lia +qlia|omega)
         ·clear*-ha dv fp yh ez h0 h3 h4 h6 h8;first | lia | omega
        ·by_cases h8:a<= 0
         ·clear*-tt fp p1 ez h0 h2 h3 h7 h8;first | lia | omega
         ·by_cases h9:H<= 5
          ·by_cases h10:ρ<= 1
           ·by_cases h11:a/2<= 0
            ·clear*-dl h2 h10 h11;(first|lia +qlia|omega)
            ·by_cases h12:a<= 2
             ·by_cases h13:H<= 3
              ·by_cases h14:t<= 2
               ·by_cases h15:ρ<= 0
                ·clear*-dl h2 h12 h15;(first|lia +qlia|omega)
                ·clear*-dv tt yl p1 noFour h2 h4 h7 h10 h11 h12 h14 h15;exfalso;apply noFour<;>(first|lia +qlia|omega)
               ·clear*-dv tt dl h4 h5 h12 h13 h14;first | lia | omega
              ·by_cases h14:ρ<= 0
               ·clear*-dl h2 h12 h14;(first|lia +qlia|omega)
               ·clear*-dv fp yh ez h3 h4 h11 h13 h14;first | lia | omega
             ·clear*-dv dl yl h4 h5 h12;(first|lia +qlia|omega)
           ·clear*-dv tt fp ez h0 h4 h5 h7 h8 h10;first | lia | omega
          ·by_cases h10:a/2<= 0
           ·clear*-dv dl fp ez h3 h4 h9 h10;first | lia | omega
           ·clear*-dv dl fp yl ez h4 h5 h9 h10;first | lia | omega
      ·by_cases h6:a/2<= 2
       ·by_cases h7:H<= 3
        ·by_cases h8:a<= 4
         ·by_cases h9:H<= 2
          ·by_cases h10:a/2<= 1
           ·clear*-mh fp p1 ez h2 h5 h10;(first|lia +qlia|omega)
           ·clear*-ha dv mh pl yl exterior ez h1 h4 h9 h10;first | lia | omega
          ·by_cases h10:ρ<= 0
           ·clear*-yh p3 h2 h7 h8 h10;(first|lia +qlia|omega)
           ·clear*-fp yh ez h2 h5 h9 h10;(first|lia +qlia|omega)
         ·clear*-dv mh pl yl yh exterior ez h2 h4 h7 h8;first | lia | omega
        ·by_cases h8:ρ<= -1
         ·clear*-dl h2 h6 h8;(first|lia +qlia|omega)
         ·by_cases h9:a/2<= 1
          ·clear*-fp p1 ez h2 h5 h7 h9;(first|lia +qlia|omega)
          ·by_cases h10:a<= 4
           ·by_cases h11:H<= 4
            ·by_cases h12:ρ<= 0
             ·clear*-dl yl gain ez h2 h4 h7 h8 h9 h10 h11 h12;first | lia | omega
             ·clear*-dv pl yl ez h4 h7 h9 h12;first | lia | omega
            ·by_cases h12:t<= 4
             ·clear*-tt yl h9 h11 h12;(first|lia +qlia|omega)
             ·clear*-tt fp p1 ez h2 h4 h5 h8 h9 h12;first | lia | omega
           ·clear*-dv fp yh ez h4 h5 h7 h8 h9 h10;first | lia | omega
       ·by_cases h7:(a+y+ρ-2*τ)/2<= -2
        ·clear*-dv dl yl h4 h6 h7;(first|lia +qlia|omega)
        ·by_cases h8:a/2<= 3
         ·clear*-mh fp yl p1 exterior ez h1 h2 h4 h6 h7 h8;first | lia | omega
         ·clear*-mh dl fp yl exterior ez h1 h2 h4 h7 h8;first | lia | omega
     ·clear*-mh dl fp yl yh exterior eb h0 h1 h3 h4;first | lia | omega
  ·by_cases h2:τ/4<= 0
   ·by_cases h3:y<= 0
    ·by_cases h4:a<= 0
     ·clear*-ht mh fp ez h0 h1 h3 h4;first | lia | omega
     ·by_cases h5:ρ<= -1
      ·by_cases h6:(a+y+ρ-2*τ)/2<= 0
       ·clear*-dv dl yl h2 h5 h6;(first|lia +qlia|omega)
       ·by_cases h7:a/2<= 1
        ·clear*-ht mh fp ez h3 h6 h7;(first|lia +qlia|omega)
        ·by_cases h8:(a+y+ρ-2*τ)/2<= 1
         ·by_cases h9:a<= 4
          ·clear*-ht mh fp p3 ez h3 h6 h7 h9;first | lia | omega
          ·clear*-ht dv dl yl ex0 h2 h4 h8 h9;first | lia | omega
         ·clear*-ht dv mh dl fp p3 ez h2 h3 h4 h7 h8;first | lia | omega
      ·clear*-mh fp ez h1 h3 h4 h5;(first|lia +qlia|omega)
    ·by_cases h4:(a+y+ρ-2*τ)/2<= 0
     ·by_cases h5:t<= 0
      ·clear*-ha tt mh h3 h5;(first|lia +qlia|omega)
      ·clear*-dv tt dl pl ez h0 h2 h3 h4 h5;first | lia | omega
     ·by_cases h5:a/2<= 1
      ·by_cases h6:ρ<= -2
       ·clear*-ht dl h5 h6;(first|lia +qlia|omega)
       ·by_cases h7:a<= 2
        ·by_cases h8:(a+y+ρ-2*τ)/2<= 1
         ·by_cases h9:ρ<= -1
          ·clear*-ht dl h7 h9;(first|lia +qlia|omega)
          ·clear*-ht mh pl yh ez h0 h4 h9;first | lia | omega
         ·clear*-ht mh pl yh ez h0 h7 h8;first | lia | omega
        ·clear*-dv mh pl ez h2 h3 h6 h7;first | lia | omega
      ·by_cases h6:(a+y+ρ-2*τ)/2<= 1
       ·clear*-dv dl h2 h3 h5 h6;(first|lia +qlia|omega)
       ·by_cases h7:a/2<= 2
        ·by_cases h8:ρ<= -2
         ·clear*-ht dl p2 h7 h8;(first|lia +qlia|omega)
         ·clear*-mh pl yh ez h5 h6 h8;(first|lia +qlia|omega)
        ·by_cases h8:ρ<= -3
         ·by_cases h9:(a+y+ρ-2*τ)/2<= 3
          ·by_cases h10:a/2<= 3
           ·clear*-ht dl h8 h10;(first|lia +qlia|omega)
           ·by_cases h11:(a+y+ρ-2*τ)/2<= 2
            ·clear*-dv dl h2 h3 h10 h11;(first|lia +qlia|omega)
            ·by_cases h12:a<= 8
             ·clear*-ht fp yh p3 ez h8 h10 h11 h12;first | lia | omega
             ·by_cases h13:ρ<= -4
              ·clear*-ht dv dl ex0 h2 h3 h9 h12 h13;first | lia | omega
              ·clear*-mh fp yh ez h2 h11 h12 h13;first | lia | omega
          ·by_cases h10:a/2<= 5
           ·clear*-ht mh fp yh ez h9 h10;(first|lia +qlia|omega)
           ·by_cases h11:(a+y+ρ-2*τ)/2<= 4
            ·by_cases h12:a<= 12
             ·clear*-ht mh dl fp yh p3 ez h2 h9 h10 h12;first | lia | omega
             ·clear*-ht dv dl fp yh p3 ez h2 h3 h9 h11 h12;first | lia | omega
            ·clear*-ht dv mh dl fp yh p3 ez h2 h9 h11;first | lia | omega
         ·clear*-dv mh fp yh ez h2 h6 h7 h8;first | lia | omega
   ·clear*-mh dl fp yl yh exterior ez h1 h2;first | lia | omega
theorem xkh {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 zHW ⟨438951,789622,-301230,242973,-763212,764537,561215⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=ucQ 4 τ:=by unfold ucQ;split_ifs<;>(first|lia +qlia|omega)
 interval_cases k
 ·have c:=xJ8 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xLP row dw jl early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xxD row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xGw row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=xBL row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
theorem pay9a {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),zHW p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:l=0) (infty:A+4*R<=W-4):
 wzl W n0 n1 v den E i m:=by
 apply wzl.pair
 · have data:=invoice _ _ (xjp level jl)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 · have data:=invoice _ _ (xkh level jl)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaLocal9aStep63
end ProofsBetaCross9a69
section ProofsBetaLocal10bStep63
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
private theorem usw {l k:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site k l a H ρ τ y t φ i m) (j:1<=l/\l<=2)
 (dy:8*a+20*ρ-8*τ>=0) (h:0<=H) (lo:0<=y) (hi:y<=1)
 (pl:-1<=φ) (big:8<=τ):
 2*τ-a-y-ρ-t-4<=4*φ:=by
 have ha:=s.ha
 have tt:=s.intt
 have nt:0<=t:=by (first|lia +qlia|omega)
 have law:=s.wj0 (by (first|lia +qlia|omega)) big
 have bp:0<=ufA a ρ τ y t:=by
  unfold ufA
  clear*-ha dy tt big h lo hi
  (first|lia +qlia|omega)
 by_cases neg:a+y+ρ-2*τ<0
 ·rcases (show l=1\/l=2 by (first|lia +qlia|omega)) with ll|ll
  ·have fee:=law.one ll neg
   clear*-fee nt bp pl
   (first|lia +qlia|omega)
  ·have fee:=law.two ll
   unfold wfi wd1 at fee
   clear*-fee nt bp pl
   (first|lia +qlia|omega)
 clear*-pl neg nt
 (first|lia +qlia|omega)
theorem uBWF {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=1):
 441041*(a%2)<=448437*(8*a+20*ρ-8*τ)+636722*H-224218*a+337388*y-729029*τ+788176*max 0 (τ-4)+409248*φ+8990289:=by
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-de0;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear*-de0;(first|lia +qlia|omega)
   have az:=f.az j.1
   subst a
   have fee73:=f.s step
   clear*-tt ha dv pl par mh pol az ht hy fee73
   by_cases zz:τ=0
   · subst τ;(first|lia +qlia|omega)
   by_cases sm:τ=4
   · subst τ;grind -ring
   have hi:8<=τ:=by (first|lia +qlia|omega)
   (first|lia +qlia|omega)
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear*-de1;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z-1:=by clear*-de1;(first|lia +qlia|omega)
   subst a;grind -ring
 have big:-4<=8*a+20*ρ-8*τ:=by clear*-d de0 de1;(first|lia +qlia|omega)
 clear*-big ha ht mh hy pol pl;first | lia | omega
theorem uBWG {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=1):
 441041*(a%2)<=448437*(8*a+20*ρ-8*τ)+636722*H-224218*a+337388*y-729029*τ+788176*(if τ=8 then τ else max 0 (τ-4))+409248*φ+4494195+242886*i:=by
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
     subst a;clear*-hn pay ha tt hpos hh dv pl par hy;first | lia | omega
   have hi:8<=τ:=by clear*-hn pay ht dv hpos small;first | lia | omega
   have b:=s.hard (by (first|lia +qlia|omega)) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear*-hn pay de1;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z-1:=by clear*-hn pay de1;(first|lia +qlia|omega)
   subst a
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear*-hn pay ha hi tt hh dv faz fs bpar bsl;first | lia | omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold wd1 at b2
     clear*-hn pay ha hi tt hh dv faz fsz fr bpar b2;first | lia | omega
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
 clear*-hn pay big ha ht mh hy pol pl;first | lia | omega
theorem uBWH {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=1):
 441041*(a%2)<=448437*(8*a+20*ρ-8*τ)+636722*H-224218*a+337388*y-729029*τ+788176*(if τ=8 then τ else max 0 (τ-4))+409248*φ+242886*i:=by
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
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear*-hn pay ha hi tt hpos dv faz fs bpar bsl;first | lia | omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold wd1 at b2
     clear*-hn pay ha hi tt hpos dv faz fsz fr bpar b2;first | lia | omega
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-hn pay de4;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear*-hn pay de4;(first|lia +qlia|omega)
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;(first|lia +qlia|omega)
   have small:=s.umi (by (first|lia +qlia|omega))
   have bound:τ-5*z-2+1<=H:=by clear*-hn pay small ha ht mh dv hτ0 tt hy;first | lia | omega
   have az:=f.az j.1
   have fee71 (hi:8<=τ):2*τ-(τ-5*z-2)-y-(2*z+1)-t-4<=4*φ:=
    usw s j d mh (by rw[hy];split<;>(first|lia +qlia|omega)) (by rw[hy];split<;>(first|lia +qlia|omega)) pl hi
   clear*-hn pay bound ht ha dv hτ0 hy pl az par tt fee71
   by_cases h4:τ=4
   · subst τ;grind -ring
   have hi:8<=τ:=by (first|lia +qlia|omega)
   have y1:y=1:=hy.trans (if_pos (by (first|lia +qlia|omega)))
   rw[max_eq_right (by (first|lia +qlia|omega))]
   have even:(τ-5*z-2)%2=0:=by clear*-hn pay az y1;(first|lia +qlia|omega)
   have fe:=fee71 hi
   clear*-hn pay hi bound pl ha dv y1 even fe tt
   by_cases a0:τ-5*z-2=0
   · have high:12<=τ:=by clear*-hn pay hi dv a0;(first|lia +qlia|omega)
     first | lia | omega
   (first|lia +qlia|omega)
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear*-hn pay de5;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z+1:=by clear*-hn pay de5;(first|lia +qlia|omega)
   have more:=s.umi
   subst a;by_cases pos70:0<τ
   · have bd:=more pos70
     have wgE:=f.az j.1
     have y1:y=1:=hy.trans (if_pos pos70)
     have bound:τ-5*z+1<=H+1:=by clear*-bd ha mh dv pos70;(first|lia +qlia|omega)
     clear*-bound ha y1 wgE dv mh pl tt hn pos70
     by_cases h4:τ=4
     ·subst τ;grind -ring
     by_cases h8:τ=8
     ·subst τ;(first|lia +qlia|omega)
     have hi:12<=τ:=by (first|lia +qlia|omega)
     rw[if_neg h8,max_eq_right (by (first|lia +qlia|omega))]
     (first|lia +qlia|omega)
   clear*-ha ht hy pos70 mh hn pl pol
   have zero:τ=0:=by (first|lia +qlia|omega)
   subst τ;(first|lia +qlia|omega)
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6]
   have cases70:=jRl s dv de6
   clear*-hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   ·norm_num;(first|lia +qlia|omega)
   rw[max_eq_right (by (first|lia +qlia|omega))]
   (first|lia +qlia|omega)
 have big:16<=8*a+20*ρ-8*τ:=by clear*-hn pay d de3 de4 de5 de6;first | lia | omega
 have sharp:=s.umi
 clear*-hn pay big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0<;>grind -ring
theorem uBWI {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=1):
 441041*(a%2)<=448437*(8*a+20*ρ-8*τ)+636722*H-224218*a+337388*y-729029*τ+788176*max 0 (τ-4)+409248*φ-4447079:=by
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
 have wgE:=f.az j.1
 have fe:=usw s j (by (first|lia +qlia|omega)) mh (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) pl (by (first|lia +qlia|omega))
 clear*-h12 wgE d yp tt mh pl dv par fe
 by_cases hi70:24<=τ
 ·(first|lia +qlia|omega)
 rcases (show τ=12\/τ=16\/τ=20 by (first|lia +qlia|omega)) with rfl|rfl|rfl<;>first | lia | omega
theorem uBWJ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=1) (early:wdd l a ρ τ y t φ):
 441041*(a%2)<=448437*(8*a+20*ρ-8*τ)+636722*H-224218*a+337388*y-729029*τ+788176*(if τ=8 then τ else max 0 (τ-4))+409248*φ:=by
 have e76:τ=4->a=4->H= 4->ρ=0->y=0->t=4->4<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;(first|lia +qlia|omega))
  have v:=e.second step (by decide)
  norm_num [wfi,ufA,zz,wd1] at v<;>(first|lia +qlia|omega)
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.uuO
 have gain:=s.boost rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases h:12<=τ
   ·have fee:=usw s j d mh yl yh pl (by (first|lia +qlia|omega))
    have ah:=(pos (by (first|lia +qlia|omega)) de3).1
    have zero:=yu (by (first|lia +qlia|omega))
    have even:a%2=0:=by have oh:=(pos (by (first|lia +qlia|omega)) de3).2;(first|lia +qlia|omega)
    rw[ite_eq_right (by (first|lia +qlia|omega)),max_eq_right (by (first|lia +qlia|omega)),even]
    have tie71:τ=12->a=2->t=2->4<=φ:=by
     intro e p v
     have law:=s.wj0 (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega))
     rcases uuP j with h1|h2
     ·have c:=law.one h1 (by (first|lia +qlia|omega))
      unfold ufA at c
      (first|lia +qlia|omega)
     ·have c:=law.two h2
      unfold wfi ufA wd1 at c
      (first|lia +qlia|omega)
    clear*-fee de3 ah zero h tt ha even dv az pl mh tie71
    by_cases big:24<=τ
    ·(first|lia +qlia|omega)
    rcases (show τ=12\/τ=16\/τ=20 by clear*-h big dv;(first|lia +qlia|omega)) with rfl|rfl|rfl <;>
     by_cases too:6<=a<;>first | lia | omega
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
   by_cases huge:8<=τ
   ·have fe:=usw s j d mh yl yh pl huge
    have yy:=yu (by (first|lia +qlia|omega))
    by_cases eight71:τ=8
    ·subst τ;grind -ring
    have dozen71:12<=τ:=by (first|lia +qlia|omega)
    rw[ite_eq_right eight71,max_eq_right (by (first|lia +qlia|omega))]
    clear*-fe ha mh dv dozen71 tt yy pl az pol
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
   clear*-ea mh yl yh pl dv yu ht ha pol az tt par
   by_cases z:τ=0
   ·subst τ;(first|lia +qlia|omega)
   have y0:=yu (by (first|lia +qlia|omega));subst y
   by_cases tiny:τ=4
   ·subst τ;grind -ring
   have large:8<=τ:=by (first|lia +qlia|omega)
   (first|lia +qlia|omega)
 have big:16<=8*a+20*ρ-8*τ:=by clear*-d de3 de4 de5 de6;(first|lia +qlia|omega)
 clear*-big ha ht mh yl yh yu pol pl tt dv az exterior
 by_cases e:τ=4
 · subst τ;grind -ring
 by_cases hp:τ=0
 · subst τ;(first|lia +qlia|omega)
 have h8:8<=τ:=by (first|lia +qlia|omega)
 (first|lia +qlia|omega)
theorem uBYP {h:ℤ} {l:ℕ} (level:h=4) (jl:1<=l/\l<=2) (step:l=1):
 zHW ⟨448437,636722,-224218,337388,-729029,788176,409248⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=ucQ 4 τ:=by unfold ucQ;split_ifs<;>(first|lia +qlia|omega)
 interval_cases k
 ·have c:=uBWF row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWG row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWH row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWI row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWJ row dw jl step early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
theorem uBWK {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=1):
 441041*(a%2)<=442492*(8*a+20*ρ-8*τ)+681310*H-221246*a+329813*y-734889*τ+797589*max 0 (τ-4)+405024*φ+8990289:=by
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-de0;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear*-de0;(first|lia +qlia|omega)
   have az:=f.az j.1
   subst a
   have fee73:=f.s step
   clear*-tt ha dv pl par mh pol az ht hy fee73
   by_cases zz:τ=0
   · subst τ;(first|lia +qlia|omega)
   by_cases sm:τ=4
   · subst τ;grind -ring
   have hi:8<=τ:=by (first|lia +qlia|omega)
   (first|lia +qlia|omega)
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear*-de1;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z-1:=by clear*-de1;(first|lia +qlia|omega)
   subst a;grind -ring
 have big:-4<=8*a+20*ρ-8*τ:=by clear*-d de0 de1;(first|lia +qlia|omega)
 clear*-big ha ht mh hy pol pl;first | lia | omega
theorem uBWL {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=1) (early:wdd l a ρ τ y t φ):
 441041*(a%2)<=442492*(8*a+20*ρ-8*τ)+681310*H-221246*a+329813*y-734889*τ+797589*(if τ=8 then τ else max 0 (τ-4))+405024*φ+4494195+0*i:=by
 have e76:τ=4->a=3->H= 4->ρ=0->y=1->t=4->4<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;(first|lia +qlia|omega))
  have v:=e.second step (by decide)
  norm_num [wfi,ufA,zz,wd1] at v<;>(first|lia +qlia|omega)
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
     subst a;clear*-hn pay ha tt hh pl par hy e76;by_cases z76:z=0<;>(first|lia +qlia|omega)
   have hi:8<=τ:=by clear*-hn pay ht dv hpos small;(first|lia +qlia|omega)
   have b:=s.hard (by (first|lia +qlia|omega)) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear*-hn pay de1;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z-1:=by clear*-hn pay de1;(first|lia +qlia|omega)
   subst a
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear*-hn pay ha hi tt hh dv faz fs bpar bsl;first | lia | omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold wd1 at b2
     clear*-hn pay ha hi tt hh dv faz fsz fr bpar b2;first | lia | omega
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
 clear*-hn pay big ha ht mh hy pol pl;first | lia | omega
theorem uBWM {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=1):
 441041*(a%2)<=442492*(8*a+20*ρ-8*τ)+681310*H-221246*a+329813*y-734889*τ+797589*(if τ=8 then τ else max 0 (τ-4))+405024*φ+0*i:=by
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
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear*-hn pay ha hi tt hpos dv faz fs bpar bsl;first | lia | omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold wd1 at b2
     clear*-hn pay ha hi tt hpos dv faz fsz fr bpar b2;first | lia | omega
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-hn pay de4;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear*-hn pay de4;(first|lia +qlia|omega)
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;(first|lia +qlia|omega)
   have small:=s.umi (by (first|lia +qlia|omega))
   have bound:τ-5*z-2+1<=H:=by clear*-hn pay small ha ht mh dv hτ0 tt hy;first | lia | omega
   have az:=f.az j.1
   have fee71 (hi:8<=τ):2*τ-(τ-5*z-2)-y-(2*z+1)-t-4<=4*φ:=
    usw s j d mh (by rw[hy];split<;>(first|lia +qlia|omega)) (by rw[hy];split<;>(first|lia +qlia|omega)) pl hi
   clear*-hn pay bound ht ha dv hτ0 hy pl az par tt fee71
   by_cases h4:τ=4
   · subst τ;grind -ring
   have hi:8<=τ:=by (first|lia +qlia|omega)
   have y1:y=1:=hy.trans (if_pos (by (first|lia +qlia|omega)))
   rw[max_eq_right (by (first|lia +qlia|omega))]
   have even:(τ-5*z-2)%2=0:=by clear*-hn pay az y1;(first|lia +qlia|omega)
   have fe:=fee71 hi
   clear*-hn pay hi bound pl ha dv y1 even fe tt
   by_cases a0:τ-5*z-2=0
   · have high:12<=τ:=by clear*-hn pay hi dv a0;(first|lia +qlia|omega)
     first | lia | omega
   (first|lia +qlia|omega)
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear*-hn pay de5;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z+1:=by clear*-hn pay de5;(first|lia +qlia|omega)
   have more:=s.umi
   subst a;by_cases pos70:0<τ
   · have bd:=more pos70
     have wgE:=f.az j.1
     have y1:y=1:=hy.trans (if_pos pos70)
     have bound:τ-5*z+1<=H+1:=by clear*-bd ha mh dv pos70;(first|lia +qlia|omega)
     clear*-bound ha y1 wgE dv mh pl tt hn pos70
     by_cases h4:τ=4
     ·subst τ;grind -ring
     by_cases h8:τ=8
     ·subst τ;(first|lia +qlia|omega)
     have hi:12<=τ:=by (first|lia +qlia|omega)
     rw[if_neg h8,max_eq_right (by (first|lia +qlia|omega))]
     (first|lia +qlia|omega)
   clear*-ha ht hy pos70 mh hn pl pol
   have zero:τ=0:=by (first|lia +qlia|omega)
   subst τ;(first|lia +qlia|omega)
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6]
   have cases70:=jRl s dv de6
   clear*-hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   ·norm_num;(first|lia +qlia|omega)
   rw[max_eq_right (by (first|lia +qlia|omega))]
   (first|lia +qlia|omega)
 have big:16<=8*a+20*ρ-8*τ:=by clear*-hn pay d de3 de4 de5 de6;first | lia | omega
 have sharp:=s.umi
 clear*-hn pay big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0<;>grind -ring
theorem uBWN {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=1):
 441041*(a%2)<=442492*(8*a+20*ρ-8*τ)+681310*H-221246*a+329813*y-734889*τ+797589*max 0 (τ-4)+405024*φ-4447079:=by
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
 have wgE:=f.az j.1
 have fe:=usw s j (by (first|lia +qlia|omega)) mh (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) pl (by (first|lia +qlia|omega))
 clear*-h12 wgE d yp tt mh pl dv par fe
 by_cases hi70:24<=τ
 ·(first|lia +qlia|omega)
 rcases (show τ=12\/τ=16\/τ=20 by (first|lia +qlia|omega)) with rfl|rfl|rfl<;>first | lia | omega
theorem uBWO {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=1):
 441041*(a%2)<=442492*(8*a+20*ρ-8*τ)+681310*H-221246*a+329813*y-734889*τ+797589*(if τ=8 then τ else max 0 (τ-4))+405024*φ:=by
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.uuO
 have gain:=s.boost rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases h:12<=τ
   ·have fee:=usw s j d mh yl yh pl (by (first|lia +qlia|omega))
    have ah:=(pos (by (first|lia +qlia|omega)) de3).1
    have zero:=yu (by (first|lia +qlia|omega))
    have even:a%2=0:=by have oh:=(pos (by (first|lia +qlia|omega)) de3).2;(first|lia +qlia|omega)
    rw[ite_eq_right (by (first|lia +qlia|omega)),max_eq_right (by (first|lia +qlia|omega)),even]
    have tie71:τ=12->a=2->t=2->4<=φ:=by
     intro e p v
     have law:=s.wj0 (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega))
     rcases uuP j with h1|h2
     ·have c:=law.one h1 (by (first|lia +qlia|omega))
      unfold ufA at c
      (first|lia +qlia|omega)
     ·have c:=law.two h2
      unfold wfi ufA wd1 at c
      (first|lia +qlia|omega)
    clear*-fee de3 ah zero h tt ha even dv az pl mh tie71
    by_cases big:24<=τ
    ·(first|lia +qlia|omega)
    rcases (show τ=12\/τ=16\/τ=20 by clear*-h big dv;(first|lia +qlia|omega)) with rfl|rfl|rfl <;>
     by_cases too:6<=a<;>first | lia | omega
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
   by_cases huge:8<=τ
   ·have fe:=usw s j d mh yl yh pl huge
    have yy:=yu (by (first|lia +qlia|omega))
    by_cases eight71:τ=8
    ·subst τ;grind -ring
    have dozen71:12<=τ:=by (first|lia +qlia|omega)
    rw[ite_eq_right eight71,max_eq_right (by (first|lia +qlia|omega))]
    clear*-fe ha mh dv dozen71 tt yy pl az pol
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
   clear*-ea mh yl yh pl dv yu ht ha pol az tt par
   by_cases z:τ=0
   ·subst τ;(first|lia +qlia|omega)
   have y0:=yu (by (first|lia +qlia|omega));subst y
   by_cases tiny:τ=4
   ·subst τ;grind -ring
   have large:8<=τ:=by (first|lia +qlia|omega)
   (first|lia +qlia|omega)
 have big:16<=8*a+20*ρ-8*τ:=by clear*-d de3 de4 de5 de6;(first|lia +qlia|omega)
 clear*-big ha ht mh yl yh yu pol pl tt dv az exterior
 by_cases e:τ=4
 · subst τ;grind -ring
 by_cases hp:τ=0
 · subst τ;(first|lia +qlia|omega)
 have h8:8<=τ:=by (first|lia +qlia|omega)
 (first|lia +qlia|omega)
theorem uBYQ {h:ℤ} {l:ℕ} (level:h=4) (jl:1<=l/\l<=2) (step:l=1):
 zHW ⟨442492,681310,-221246,329813,-734889,797589,405024⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=ucQ 4 τ:=by unfold ucQ;split_ifs<;>(first|lia +qlia|omega)
 interval_cases k
 ·have c:=uBWK row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWL row dw jl step early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWM row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWN row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWO row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
theorem uBWP {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=2) (early:wdd l a ρ τ y t φ):
 441041*(a%2)<=448437*(8*a+20*ρ-8*τ)+636722*H-224218*a+337388*y-729029*τ+788176*max 0 (τ-4)+409248*φ+8990289:=by
 have e76:τ=4->a=0->H= -1->ρ=1->y=1->t=0->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;(first|lia +qlia|omega))
  have v:=(e.shifted (by (first|lia +qlia|omega))).1 (by decide)
  norm_num [wfi,ufA,zz,wd1] at v<;>(first|lia +qlia|omega)
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-de0;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear*-de0;(first|lia +qlia|omega)
   have az:=f.az j.1
   subst a
   clear*-e76 tt ha dv pl par mh pol az ht hy
   by_cases zz:τ=0
   · subst τ;(first|lia +qlia|omega)
   by_cases sm:τ=4
   · subst τ;grind -ring
   have hi:8<=τ:=by (first|lia +qlia|omega)
   (first|lia +qlia|omega)
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear*-de1;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z-1:=by clear*-de1;(first|lia +qlia|omega)
   subst a;grind -ring
 have big:-4<=8*a+20*ρ-8*τ:=by clear*-d de0 de1;(first|lia +qlia|omega)
 clear*-big ha ht mh hy pol pl;first | lia | omega
theorem uBWQ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=2):
 441041*(a%2)<=448437*(8*a+20*ρ-8*τ)+636722*H-224218*a+337388*y-729029*τ+788176*(if τ=8 then τ else max 0 (τ-4))+409248*φ+4494195+242886*i:=by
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
     subst a;clear*-hn pay ha tt hpos hh dv pl par hy;first | lia | omega
   have hi:8<=τ:=by clear*-hn pay ht dv hpos small;first | lia | omega
   have b:=s.hard (by (first|lia +qlia|omega)) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear*-hn pay de1;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z-1:=by clear*-hn pay de1;(first|lia +qlia|omega)
   subst a
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear*-hn pay ha hi tt hh dv faz fs bpar bsl;first | lia | omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold wd1 at b2
     clear*-hn pay ha hi tt hh dv faz fsz fr bpar b2;first | lia | omega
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
 clear*-hn pay big ha ht mh hy pol pl;first | lia | omega
theorem uBWR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=2):
 441041*(a%2)<=448437*(8*a+20*ρ-8*τ)+636722*H-224218*a+337388*y-729029*τ+788176*(if τ=8 then τ else max 0 (τ-4))+409248*φ+242886*i:=by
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
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear*-hn pay ha hi tt hpos dv faz fs bpar bsl;first | lia | omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold wd1 at b2
     clear*-hn pay ha hi tt hpos dv faz fsz fr bpar b2;first | lia | omega
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-hn pay de4;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear*-hn pay de4;(first|lia +qlia|omega)
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;(first|lia +qlia|omega)
   have small:=s.umi (by (first|lia +qlia|omega))
   have bound:τ-5*z-2+1<=H:=by clear*-hn pay small ha ht mh dv hτ0 tt hy;first | lia | omega
   have az:=f.az j.1
   have fee71 (hi:8<=τ):2*τ-(τ-5*z-2)-y-(2*z+1)-t-4<=4*φ:=
    usw s j d mh (by rw[hy];split<;>(first|lia +qlia|omega)) (by rw[hy];split<;>(first|lia +qlia|omega)) pl hi
   have evenT73:=f.sz (by (first|lia +qlia|omega))
   clear*-hn pay bound ht ha dv hτ0 hy pl az par tt fee71 evenT73
   by_cases h4:τ=4
   · subst τ;grind -ring
   have hi:8<=τ:=by (first|lia +qlia|omega)
   have y1:y=1:=hy.trans (if_pos (by (first|lia +qlia|omega)))
   rw[max_eq_right (by (first|lia +qlia|omega))]
   have even:(τ-5*z-2)%2=0:=by clear*-hn pay az y1;(first|lia +qlia|omega)
   have fe:=fee71 hi
   clear*-hn pay hi bound pl ha dv y1 even fe tt evenT73
   by_cases a0:τ-5*z-2=0
   · have high:12<=τ:=by clear*-hn pay hi dv a0;(first|lia +qlia|omega)
     first | lia | omega
   (first|lia +qlia|omega)
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear*-hn pay de5;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z+1:=by clear*-hn pay de5;(first|lia +qlia|omega)
   have more:=s.umi
   subst a;by_cases pos70:0<τ
   · have bd:=more pos70
     have wgE:=f.az j.1
     have y1:y=1:=hy.trans (if_pos pos70)
     have bound:τ-5*z+1<=H+1:=by clear*-bd ha mh dv pos70;(first|lia +qlia|omega)
     clear*-bound ha y1 wgE dv mh pl tt hn pos70
     by_cases h4:τ=4
     ·subst τ;grind -ring
     by_cases h8:τ=8
     ·subst τ;(first|lia +qlia|omega)
     have hi:12<=τ:=by (first|lia +qlia|omega)
     rw[if_neg h8,max_eq_right (by (first|lia +qlia|omega))]
     (first|lia +qlia|omega)
   clear*-ha ht hy pos70 mh hn pl pol
   have zero:τ=0:=by (first|lia +qlia|omega)
   subst τ;(first|lia +qlia|omega)
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6]
   have cases70:=jRl s dv de6
   clear*-hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   ·norm_num;(first|lia +qlia|omega)
   rw[max_eq_right (by (first|lia +qlia|omega))]
   (first|lia +qlia|omega)
 have big:16<=8*a+20*ρ-8*τ:=by clear*-hn pay d de3 de4 de5 de6;first | lia | omega
 have sharp:=s.umi
 clear*-hn pay big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0<;>grind -ring
theorem uBWS {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=2):
 441041*(a%2)<=448437*(8*a+20*ρ-8*τ)+636722*H-224218*a+337388*y-729029*τ+788176*max 0 (τ-4)+409248*φ-4447079:=by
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
 have wgE:=f.az j.1
 have fe:=usw s j (by (first|lia +qlia|omega)) mh (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) pl (by (first|lia +qlia|omega))
 clear*-h12 wgE d yp tt mh pl dv par fe
 by_cases hi70:24<=τ
 ·(first|lia +qlia|omega)
 rcases (show τ=12\/τ=16\/τ=20 by (first|lia +qlia|omega)) with rfl|rfl|rfl<;>first | lia | omega
theorem uBWT {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=2):
 441041*(a%2)<=448437*(8*a+20*ρ-8*τ)+636722*H-224218*a+337388*y-729029*τ+788176*(if τ=8 then τ else max 0 (τ-4))+409248*φ:=by
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.uuO
 have gain:=s.boost rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases h:12<=τ
   ·have fee:=usw s j d mh yl yh pl (by (first|lia +qlia|omega))
    have ah:=(pos (by (first|lia +qlia|omega)) de3).1
    have zero:=yu (by (first|lia +qlia|omega))
    have even:a%2=0:=by have oh:=(pos (by (first|lia +qlia|omega)) de3).2;(first|lia +qlia|omega)
    rw[ite_eq_right (by (first|lia +qlia|omega)),max_eq_right (by (first|lia +qlia|omega)),even]
    have tie71:τ=12->a=2->t=2->4<=φ:=by
     intro e p v
     have law:=s.wj0 (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega))
     rcases uuP j with h1|h2
     ·have c:=law.one h1 (by (first|lia +qlia|omega))
      unfold ufA at c
      (first|lia +qlia|omega)
     ·have c:=law.two h2
      unfold wfi ufA wd1 at c
      (first|lia +qlia|omega)
    clear*-fee de3 ah zero h tt ha even dv az pl mh tie71
    by_cases big:24<=τ
    ·(first|lia +qlia|omega)
    rcases (show τ=12\/τ=16\/τ=20 by clear*-h big dv;(first|lia +qlia|omega)) with rfl|rfl|rfl <;>
     by_cases too:6<=a<;>first | lia | omega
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
   by_cases huge:8<=τ
   ·have fe:=usw s j d mh yl yh pl huge
    have yy:=yu (by (first|lia +qlia|omega))
    by_cases eight71:τ=8
    ·subst τ;grind -ring
    have dozen71:12<=τ:=by (first|lia +qlia|omega)
    rw[ite_eq_right eight71,max_eq_right (by (first|lia +qlia|omega))]
    clear*-fe ha mh dv dozen71 tt yy pl az pol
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
   clear*-ea mh yl yh pl dv yu ht ha pol az tt par
   by_cases z:τ=0
   ·subst τ;(first|lia +qlia|omega)
   have y0:=yu (by (first|lia +qlia|omega));subst y
   by_cases tiny:τ=4
   ·subst τ;grind -ring
   have large:8<=τ:=by (first|lia +qlia|omega)
   (first|lia +qlia|omega)
 have big:16<=8*a+20*ρ-8*τ:=by clear*-d de3 de4 de5 de6;(first|lia +qlia|omega)
 clear*-big ha ht mh yl yh yu pol pl tt dv az exterior
 by_cases e:τ=4
 · subst τ;grind -ring
 by_cases hp:τ=0
 · subst τ;(first|lia +qlia|omega)
 have h8:8<=τ:=by (first|lia +qlia|omega)
 (first|lia +qlia|omega)
theorem uBYR {h:ℤ} {l:ℕ} (level:h=4) (jl:1<=l/\l<=2) (step:l=2):
 zHW ⟨448437,636722,-224218,337388,-729029,788176,409248⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=ucQ 4 τ:=by unfold ucQ;split_ifs<;>(first|lia +qlia|omega)
 interval_cases k
 ·have c:=uBWP row dw jl step early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWQ row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWR row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWS row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWT row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
theorem uBWU {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=2) (early:wdd l a ρ τ y t φ):
 441041*(a%2)<=438190*(8*a+20*ρ-8*τ)+713575*H-219095*a+332551*y-769300*τ+807206*max 0 (τ-4)+446248*φ+8990289:=by
 have e76:τ=4->a=0->H= -1->ρ=1->y=1->t=0->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=early.law (by unfold uiu ufA;(first|lia +qlia|omega))
  have v:=(e.shifted (by (first|lia +qlia|omega))).1 (by decide)
  norm_num [wfi,ufA,zz,wd1] at v<;>(first|lia +qlia|omega)
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-de0;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear*-de0;(first|lia +qlia|omega)
   have az:=f.az j.1
   subst a
   clear*-e76 tt ha dv pl par mh pol az ht hy
   by_cases zz:τ=0
   · subst τ;(first|lia +qlia|omega)
   by_cases sm:τ=4
   · subst τ;grind -ring
   have hi:8<=τ:=by (first|lia +qlia|omega)
   (first|lia +qlia|omega)
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear*-de1;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z-1:=by clear*-de1;(first|lia +qlia|omega)
   subst a;grind -ring
 have big:-4<=8*a+20*ρ-8*τ:=by clear*-d de0 de1;(first|lia +qlia|omega)
 clear*-big ha ht mh hy pol pl;first | lia | omega
theorem uBWV {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=2):
 441041*(a%2)<=438190*(8*a+20*ρ-8*τ)+713575*H-219095*a+332551*y-769300*τ+807206*(if τ=8 then τ else max 0 (τ-4))+446248*φ+4494195+0*i:=by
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
     subst a;clear*-hn pay ha tt hpos hh dv pl par hy;first | lia | omega
   have hi:8<=τ:=by clear*-hn pay ht dv hpos small;first | lia | omega
   have b:=s.hard (by (first|lia +qlia|omega)) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear*-hn pay de1;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z-1:=by clear*-hn pay de1;(first|lia +qlia|omega)
   subst a
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear*-hn pay ha hi tt hh dv faz fs bpar bsl;first | lia | omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold wd1 at b2
     clear*-hn pay ha hi tt hh dv faz fsz fr bpar b2;first | lia | omega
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
 clear*-hn pay big ha ht mh hy pol pl;first | lia | omega
theorem uBWW {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=2):
 441041*(a%2)<=438190*(8*a+20*ρ-8*τ)+713575*H-219095*a+332551*y-769300*τ+807206*(if τ=8 then τ else max 0 (τ-4))+446248*φ+0*i:=by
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
   rcases uuP j with rfl | rfl
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear*-hn pay ha hi tt hpos dv faz fs bpar bsl;first | lia | omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold wd1 at b2
     clear*-hn pay ha hi tt hpos dv faz fsz fr bpar b2;first | lia | omega
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-hn pay de4;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear*-hn pay de4;(first|lia +qlia|omega)
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;(first|lia +qlia|omega)
   have small:=s.umi (by (first|lia +qlia|omega))
   have bound:τ-5*z-2+1<=H:=by clear*-hn pay small ha ht mh dv hτ0 tt hy;first | lia | omega
   have az:=f.az j.1
   have fee71 (hi:8<=τ):2*τ-(τ-5*z-2)-y-(2*z+1)-t-4<=4*φ:=
    usw s j d mh (by rw[hy];split<;>(first|lia +qlia|omega)) (by rw[hy];split<;>(first|lia +qlia|omega)) pl hi
   have evenT73:=f.sz (by (first|lia +qlia|omega))
   clear*-hn pay bound ht ha dv hτ0 hy pl az par tt fee71 evenT73
   by_cases h4:τ=4
   · subst τ;grind -ring
   have hi:8<=τ:=by (first|lia +qlia|omega)
   have y1:y=1:=hy.trans (if_pos (by (first|lia +qlia|omega)))
   rw[max_eq_right (by (first|lia +qlia|omega))]
   have even:(τ-5*z-2)%2=0:=by clear*-hn pay az y1;(first|lia +qlia|omega)
   have fe:=fee71 hi
   clear*-hn pay hi bound pl ha dv y1 even fe tt evenT73
   by_cases a0:τ-5*z-2=0
   · have high:12<=τ:=by clear*-hn pay hi dv a0;(first|lia +qlia|omega)
     first | lia | omega
   (first|lia +qlia|omega)
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear*-hn pay de5;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z+1:=by clear*-hn pay de5;(first|lia +qlia|omega)
   have more:=s.umi
   subst a;by_cases pos70:0<τ
   · have bd:=more pos70
     have wgE:=f.az j.1
     have y1:y=1:=hy.trans (if_pos pos70)
     have bound:τ-5*z+1<=H+1:=by clear*-bd ha mh dv pos70;(first|lia +qlia|omega)
     clear*-bound ha y1 wgE dv mh pl tt hn pos70
     by_cases h4:τ=4
     ·subst τ;grind -ring
     by_cases h8:τ=8
     ·subst τ;(first|lia +qlia|omega)
     have hi:12<=τ:=by (first|lia +qlia|omega)
     rw[if_neg h8,max_eq_right (by (first|lia +qlia|omega))]
     (first|lia +qlia|omega)
   clear*-ha ht hy pos70 mh hn pl pol
   have zero:τ=0:=by (first|lia +qlia|omega)
   subst τ;(first|lia +qlia|omega)
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6]
   have cases70:=jRl s dv de6
   clear*-hn pay mh pl cases70
   rcases cases70 with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   ·norm_num;(first|lia +qlia|omega)
   rw[max_eq_right (by (first|lia +qlia|omega))]
   (first|lia +qlia|omega)
 have big:16<=8*a+20*ρ-8*τ:=by clear*-hn pay d de3 de4 de5 de6;first | lia | omega
 have sharp:=s.umi
 clear*-hn pay big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0<;>grind -ring
theorem uBWX {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=2):
 441041*(a%2)<=438190*(8*a+20*ρ-8*τ)+713575*H-219095*a+332551*y-769300*τ+807206*max 0 (τ-4)+446248*φ-4447079:=by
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
 have wgE:=f.az j.1
 have fe:=usw s j (by (first|lia +qlia|omega)) mh (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) pl (by (first|lia +qlia|omega))
 clear*-h12 wgE d yp tt mh pl dv par fe
 by_cases hi70:24<=τ
 ·(first|lia +qlia|omega)
 rcases (show τ=12\/τ=16\/τ=20 by (first|lia +qlia|omega)) with rfl|rfl|rfl<;>first | lia | omega
theorem uBWY {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=2) (early:wdd l a ρ τ y t φ):
 441041*(a%2)<=438190*(8*a+20*ρ-8*τ)+713575*H-219095*a+332551*y-769300*τ+807206*(if τ=8 then τ else max 0 (τ-4))+446248*φ:=by
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.uuO
 have gain:=s.boost rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.wgB jl
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases h:12<=τ
   ·have fee:=usw s j d mh yl yh pl (by (first|lia +qlia|omega))
    have ah:=(pos (by (first|lia +qlia|omega)) de3).1
    have zero:=yu (by (first|lia +qlia|omega))
    have even:a%2=0:=by have oh:=(pos (by (first|lia +qlia|omega)) de3).2;(first|lia +qlia|omega)
    rw[ite_eq_right (by (first|lia +qlia|omega)),max_eq_right (by (first|lia +qlia|omega)),even]
    have tie71:τ=12->a=2->t=2->4<=φ:=by
     intro e p v
     have law:=s.wj0 (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega))
     rcases uuP j with h1|h2
     ·have c:=law.one h1 (by (first|lia +qlia|omega))
      unfold ufA at c
      (first|lia +qlia|omega)
     ·have c:=law.two h2
      unfold wfi ufA wd1 at c
      (first|lia +qlia|omega)
    clear*-fee de3 ah zero h tt ha even dv az pl mh tie71
    by_cases big:24<=τ
    ·(first|lia +qlia|omega)
    rcases (show τ=12\/τ=16\/τ=20 by clear*-h big dv;(first|lia +qlia|omega)) with rfl|rfl|rfl <;>
     by_cases too:6<=a<;>first | lia | omega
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
   by_cases huge:8<=τ
   ·have fe:=usw s j d mh yl yh pl huge
    have yy:=yu (by (first|lia +qlia|omega))
    by_cases eight71:τ=8
    ·subst τ;grind -ring
    have dozen71:12<=τ:=by (first|lia +qlia|omega)
    rw[ite_eq_right eight71,max_eq_right (by (first|lia +qlia|omega))]
    clear*-fe ha mh dv dozen71 tt yy pl az pol
    first | lia | omega
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear*-de5;(first|lia +qlia|omega)
   subst ρ;have ea:a=τ-5*z+1:=by clear*-de5;(first|lia +qlia|omega)
   by_cases big76:8<=τ
   · have fe:=usw s j d mh yl yh pl big76
     have fee:=(s.wj0 (by (first|lia +qlia|omega)) big76).two step
     unfold ufA wfi wd1 at fee
     have yy:=yu (by (first|lia +qlia|omega))
     subst a;clear*-fe yy pl dv ht tt ha mh pol az big76 fee
     by_cases hi:24<=τ
     ·clear fee;(first|lia +qlia|omega)
     rcases (show τ=8\/τ=12\/τ=16\/τ=20 by clear*-big76 hi dv;(first|lia +qlia|omega)) with rfl|rfl|rfl|rfl<;>(first|lia +qlia|omega)
   have ex76:τ=4->a=0->H=0->z=1->y=0->t=0->False:=by
    intro rfl rfl rfl rfl rfl rfl
    have e:=early.law (by unfold uiu ufA;(first|lia +qlia|omega))
    have bad:=(e.shifted (by (first|lia +qlia|omega))).1 (by decide)
    norm_num [zz,wd1] at bad
   clear*-big76 dv ht ha mh yl yh pl tt az yu ea ex76 pol
   by_cases zCW:τ=4
   · by_contra! bad76
     exact ex76 zCW (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega)) (by (first|lia +qlia|omega))
   (first|lia +qlia|omega)
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear*-de6;(first|lia +qlia|omega)
   have rr:ρ=2*z+1:=by (first|lia +qlia|omega)
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear*-de6;(first|lia +qlia|omega)
   rw [de6] at pol
   clear*-s d j ea mh yl yh pl dv yu ht ha pol az tt par
   by_cases z:τ=0
   ·subst τ;(first|lia +qlia|omega)
   have y0:=yu (by (first|lia +qlia|omega));subst y
   by_cases tiny:τ=4
   ·subst τ;grind -ring
   have large:8<=τ:=by (first|lia +qlia|omega)
   have fe:=usw s j d mh yl (by (first|lia +qlia|omega)) pl large
   (first|lia +qlia|omega)
 have big:16<=8*a+20*ρ-8*τ:=by clear*-d de3 de4 de5 de6;(first|lia +qlia|omega)
 clear*-big ha ht mh yl yh yu pol pl tt dv az exterior
 by_cases e:τ=4
 · subst τ;grind -ring
 by_cases hp:τ=0
 · subst τ;(first|lia +qlia|omega)
 have h8:8<=τ:=by (first|lia +qlia|omega)
 (first|lia +qlia|omega)
theorem uBYS {h:ℤ} {l:ℕ} (level:h=4) (jl:1<=l/\l<=2) (step:l=2):
 zHW ⟨438190,713575,-219095,332551,-769300,807206,446248⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv early
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)<=ucQ 4 τ:=by unfold ucQ;split_ifs<;>(first|lia +qlia|omega)
 interval_cases k
 ·have c:=uBWU row dw jl step early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWV row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWW row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWX row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
 ·have c:=uBWY row dw jl step early;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,Rate.pen,Rate.node,Mix.eval];unfold ucQ at *;(first|lia +qlia|omega)
theorem uCgM {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),zHW p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:1<=l/\l<=2) (infty:3*A+8*R+S-8*U<=3*W-8):
 Rate.paid un9 4316500 W n0 n1 v den E i m:=by
 rcases uuP jl with step|step
 · have data:=invoice _ _ (uBYP level jl step)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 · have data:=invoice _ _ (uBYR level jl step)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
theorem uCgN {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),zHW p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:1<=l/\l<=2) (infty:3*A+8*R+S-8*U<=3*W-8):
 Rate.paid upR 4274806 W n0 n1 v den E i m:=by
 rcases uuP jl with step|step
 · have data:=invoice _ _ (uBYQ level jl step)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 · have data:=invoice _ _ (uBYS level jl step)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
theorem FRd {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),zHW p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:1<=l/\l<=2) (infty:3*A+8*R+S-8*U<=3*W-8):
 wzl W n0 n1 v den E i m:=by
 exact wzl.pair (uCgM b invoice level jl infty) (uCgN b invoice level jl infty)
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaLocal10bStep63
