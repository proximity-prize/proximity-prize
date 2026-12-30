import ProximityPrize.SubmissionBinaryLower.BetaMarkedRate70
import ProximityPrize.SubmissionBinaryLower.BetaLocal9aStep63
import ProximityPrize.SubmissionBinaryLower.BPFix77c
local notation "OC" a:arg => (by clear * - a;omega)
local notation "OD" a:arg b:arg => (by clear * - a b;omega)
local notation "OE" a:arg b:arg c:arg => (by clear * - a b c;omega)
set_option Elab.async false
set_option linter.all false
section ProofsBetaLocal10Step63
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
private theorem K4 {k l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC k l a H ρ τ y t φ i m) (OA:l=0) (dv:4∣τ)
 (lo:-12<=8*a+20*ρ-8*τ) (mh:-1<=H) (yl:0<=y) (yh:y<=1) (pl:-1<=φ):
 τ<=4 \/2*τ-a-y-ρ-2<=2*φ:=by
 by_cases h:τ<=4
 .exact .inl h
 right
 have Qm:8<=τ:=by omega
 have ha:=s.ha
 have tt:=s.ADk
 have nt:0<=t:=by omega
 have bp:0<=ufA a ρ τ y t:=by
  unfold ufA
  clear * - ha lo Qm tt mh yl yh
  lia
 have z:=(s.A9G (by omega) Qm).zero OA
 unfold AT2 at z
 clear * - pl nt bp z
 omega
theorem OmQ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=434174*(8*a+20*ρ-8*τ)+714413*H-187805*a+311303*y-857047*τ+895423*max 0 (τ-4)+440586*φ+8990289:=by
 have e76:τ=4→a=0->H= -1->ρ=1->y=1→t=0->2<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=AWy.ZI (by unfold uiu ufA;omega)
  have v:=e.first jl
  norm_num [AT2,ufA,zz,AIO] at v<;>lia
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,OJ⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 . rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;lia
   subst a;lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 . rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;lia
   subst a;lia
 have Qm:-4<=8*a+20*ρ-8*τ:=by clear * - d de0 de1;lia
 clear * - Qm ha ht mh hy OJ pl; lia
theorem OmS {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=434174*(8*a+20*ρ-8*τ)+714413*H-187805*a+311303*y-857047*τ+895423*(if τ=8 then τ else max 0 (τ-4))+440586*φ+4494195+242886*i:=by
 have FJ3:=K4 s jl dv (by have:=(s.o rfl).1;omega) (s.low (by decide)) (by have:=s.node (by decide);split_ifs at this<;>omega) (by have:=s.node (by decide);split_ifs at this<;>omega) ((s.fl (by omega)).pair68 (by omega)).1
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have KX:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases local70:8*a+20*ρ-8*τ= -8/\ τ=4
 . obtain ⟨de1,rfl⟩:=local70
   have hh:=(pos de1).2
   have hp:=KX
   rw[de1]
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;lia
   subst ρ;have ea:a=4-5*z-1:=by clear * - de1;lia
   subst a;clear * - hn hp ha tt hh pl par hy;lia
 suffices aux:441041*(a%2)<=434174*(8*a+20*ρ-8*τ)+714413*H-187805*a+311303*y-857047*τ+895423*(if τ=8 then τ else max 0 (τ-4))+440586*φ+4494195 by lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 . rw[de1]
   obtain ⟨AGG,hh⟩:=pos de1
   by_cases small:τ=4
   .exact (local70 ⟨de1,small⟩).elim
   have hi:8<=τ:=by clear * - ht dv AGG small;lia
   have b:=s.AJO (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left AGG] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;lia
   subst a
   subst l
   have fa:=f.a rfl;have bA:=b.A rfl
   by_cases Aum:τ-5*z-1+1+2*z-2*τ<0
   . by_cases htz:1<=τ-5*z-1 \/t+(τ-5*z-1+1+2*z-2*τ)<0
     . have Ln:=bA Aum htz
       clear * - ha hi tt hh dv fa Ln;lia
     . clear * - ha hi tt hh dv fa Aum htz; lia
   clear * - ha hi tt hh dv fa Aum
   by_cases hae:(τ-5*z-1)%2=0<;>by_cases hze:(τ-5*z-1+1+2*z-2*τ)%2=0<;>lia
 by_cases de2:8*a+20*ρ-8*τ= -4
 . rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de2;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear * - de2;lia
   subst a;have f1:=first de2
   have AP9:=s.C6l rfl
   have az:=f.a j
   clear * - FJ3 ha ht tt mh dv pl hy OJ f1 de2 AP9 az par
   by_cases small:τ=4
   . subst τ;lia
   by_cases eight:τ=8
   . subst τ;lia
   by_cases null70:τ=0
   .subst τ;lia
   have K5:12<=τ:=by lia
   rw[if_neg eight,max_eq_right (by omega)]
   clear * - FJ3 K5 ha tt mh dv pl hy OJ az par
   by_cases far70:36<=τ
   .lia
   rcases (show τ=12\/τ=16\/τ=20\/τ=24\/τ=28\/τ=32 by clear * - K5 far70 dv;omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> lia
 by_cases de3:8*a+20*ρ-8*τ=0
 . rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;lia
   subst ρ;have ea:a=τ-5*z:=by clear * - de3;lia
   subst a
   clear * - ha ht tt mh hy OJ fa dv pl par
   by_cases Bhb:τ=0
   .subst τ;lia
   by_cases few70:τ=4
   .subst τ;lia
   by_cases eq70:τ=8
   .subst τ;lia
   have LP:12<=τ:=by lia
   rw[if_neg eq70,max_eq_right (by omega)]
   by_cases far70:16<=τ
   .lia
   have u70:τ=12:=by clear * - LP far70 dv;lia
   subst τ;lia
 have Qm:4<=8*a+20*ρ-8*τ:=by clear * - d de1 de2 de3;lia
 by_cases eq:8*a+20*ρ-8*τ=4
 . rw[eq];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - eq;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - eq;lia
   subst a;lia
 by_cases eq2:8*a+20*ρ-8*τ=8
 . rw[eq2];clear * - eq2 ha ht tt mh hy OJ fa dv pl;by_cases hot70:τ=0 <;> lia
 have UJ:12<=8*a+20*ρ-8*τ:=by clear * - eq eq2 Qm;lia
 clear * - UJ ha ht mh hy OJ pl; lia
set_option maxHeartbeats 3000000 in
theorem OmU {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=434174*(8*a+20*ρ-8*τ)+714413*H-187805*a+311303*y-857047*τ+895423*(if τ=8 then τ else max 0 (τ-4))+440586*φ+242886*i:=by
 have e76:τ=4→a=2->H=3->ρ=1->y=1→t=3->3<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=AWy.ZI (by unfold uiu ufA;omega)
  have v:=e.first jl
  norm_num [AT2,ufA,zz,AIO] at v<;>lia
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
 have fp:=floor.a jl
 have MO:=K4 s jl dv (OC base) (OC mh) yl yh pl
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
 .by_cases h1:(a+y+ρ-2*τ)/2<= -1
  .by_cases h2:τ/4<=0
   .clear * - ha dv dl yl h1 h2;lia
   .by_cases h3:(a+y+ρ-2*τ)/2<= -3
    .by_cases h4:ρ<=1
     .by_cases h5:τ/4<=1
      .clear * - dv dl hy h2 h3 h4 h5;lia
      .clear * - hn mh dl hy WW MO eb h3 h4 h5; lia
     .by_cases h5:τ/4<=1
      .by_cases h6:t<=0
       .clear * - ha tt mh hy h2 h6;lia
       .clear * - ha dv hn tt pl yh eb h0 h4 h5 h6; lia
      .clear * - ha ht dv hn tt mh dl hy WW MO pl yl yh eb ez e8 h0 h3 h4 h5; lia
    .by_cases h4:a/2<=1
     .by_cases h5:H<=2
      .by_cases h6:a/2<=0
       .clear * - hn mh pl yh eb h2 h3 h6; lia
       .by_cases h7:a<=2
        .by_cases h8:t<=2
         .clear * - hn tt mh pl WW eb h1 h2 h3 h6 h7 h8; lia
         .clear * - tt yh h5 h7 h8;lia
        .clear * - hn mh fp WW yh eb h2 h3 h4 h5 h6 h7; lia
      .by_cases h6:ρ<=0
       .clear * - dl h2 h4 h6;lia
       .clear * - ha dv hn tt mh dl hy fp WW AP9 e76 yl yh pl eb h2 h3 h5 h6;by_cases z76:τ=4 <;> lia
     .by_cases h5:(a+y+ρ-2*τ)/2<= -2
      .by_cases h6:τ/4<=1
       .clear * - dv dl hy no4 h2 h4 h5 h6; lia
       .clear * - ha ht dv fp hy tt hn mh dl OJ MO yh eb h3 h6; omega
      .clear * - hn mh dl pl fp WW yh eb h1 h2 h4 h5; lia
  .by_cases h2:τ/4<=0
   .by_cases h3:a/2<=0
    .by_cases h4:ρ<= -1
     .clear * - ht dl h3 h4;lia
     .clear * - ha dv hn mh fp hy ez h0 h1 h2 h4; lia
    .by_cases h4:(a+y+ρ-2*τ)/2<=0
     .clear * - dv dl yl h2 h3 h4;lia
     .clear * - ht dv hn mh fp hy OJ ez h2 h4; lia
   .clear * - ha hn mh dl fp WW yh eb h1 h2; lia
theorem OmW {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=434174*(8*a+20*ρ-8*τ)+714413*H-187805*a+311303*y-857047*τ+895423*max 0 (τ-4)+440586*φ-4447079:=by
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 have FJ3:=K4 s j dv (by omega) (by omega) (by split_ifs at hy<;>omega) (by split_ifs at hy<;>omega) pl
 lia
theorem OmY {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=434174*(8*a+20*ρ-8*τ)+714413*H-187805*a+311303*y-857047*τ+895423*(if τ=8 then τ else max 0 (τ-4))+440586*φ:=by
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 have Apr:=s.uuO
 have Da9:=s.uAeF
 have ZI (hτ:8<=τ):min 0 ((min (min ((3*a+1)/2) (min ((4*a+3*y+4*ρ+1)/2) (t+4*τ-y-max 0 (-(a+y+ρ-2*τ))))) (t+min (a+y+ρ-2*τ) 0)+1)/2-1)-(a+y+ρ-2*τ)<=φ:=
  (s.A9G (by omega) hτ).zero j
 have four:=s.HR7 rfl j
 have APy:=s.Ov rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have AB3:=s.deep rfl;have az:=f.a j
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases hτ:8<=τ
 . have v:=ZI hτ
   have y0:=yu (by omega)
   subst y
   rw[max_eq_right (by lia:0<=τ-4)]
   have lo:a<=8*a+20*ρ-8*τ+H:=by clear * - d OJ mh;lia
   have BKK (neg:a+0+ρ-2*τ<=0): -(a+0+ρ-2*τ)-2<=2*φ:=by
    clear * - v neg ha d tt mh hτ
    lia
   clear * - d lo hτ BKK pl mh ha dv
   by_cases exact8:τ=8
   . lia
   have next:12<=τ:=by lia
   by_cases neg:a+0+ρ-2*τ<=0
   . have:=BKK neg
     by_cases z:H=0<;>lia
   lia
 by_cases de3:8*a+20*ρ-8*τ=0
 . rw[de3]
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
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ=8
 . rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;lia
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;lia
   subst a;grind -ring
 by_cases de6:8*a+20*ρ-8*τ=12
 . rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;lia
   subst a;grind -ring
 have Qm:16<=8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;lia
 by_cases eq:8*a+20*ρ-8*τ=16
 . rw[eq];obtain ⟨z,hz⟩:2∣ρ:=by clear * - eq;lia
   subst ρ;have ea:a=τ-5*z+2:=by clear * - eq;lia
   subst a;grind -ring
 have W3:20<=8*a+20*ρ-8*τ:=by clear * - Qm eq;lia
 clear * - W3 ha ht mh yl yh yu OJ pl Apr dv; lia
theorem Ohe {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 CPR ⟨434174,714413,-187805,311303,-857047,895423,440586⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv AWy
 have hi:=row.nn
 have hm:=row.mn
 have Kw:=row.kind
 subst h;have dw:=dv
 have Ab1:max 0 (τ-4)<=W5 4 τ:=by unfold W5;split_ifs<;>omega
 interval_cases k
 .have c:=OmQ row dw jl AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=OmS row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=OmU row dw jl AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=OmW row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=OmY row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
theorem OmR {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=433888*(8*a+20*ρ-8*τ)+733521*H-204625*a+300674*y-817643*τ+923197*max 0 (τ-4)+414975*φ+8990289:=by
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,OJ⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 . rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;lia
   subst a;lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 . rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;lia
   subst a;lia
 have Qm:-4<=8*a+20*ρ-8*τ:=by clear * - d de0 de1;lia
 clear * - Qm ha ht mh hy OJ pl; lia
theorem OmT {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=433888*(8*a+20*ρ-8*τ)+733521*H-204625*a+300674*y-817643*τ+923197*(if τ=8 then τ else max 0 (τ-4))+414975*φ+4494195:=by
 have e76:τ=4→a=3->H=4->ρ=0->y=1→t=4->3<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=AWy.ZI (by unfold uiu ufA;omega)
  have v:=e.first jl
  norm_num [AT2,ufA,zz,AIO] at v<;>lia
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have KX:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases local70:8*a+20*ρ-8*τ= -8/\ τ=4
 . obtain ⟨de1,rfl⟩:=local70
   have hh:=(pos de1).2
   have hp:=KX
   rw[de1]
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;lia
   subst ρ;have ea:a=4-5*z-1:=by clear * - de1;lia
   subst a;clear * - hn hp ha tt hh pl par hy e76;by_cases z76:z=0 <;> lia
 suffices aux:441041*(a%2)<=433888*(8*a+20*ρ-8*τ)+733521*H-204625*a+300674*y-817643*τ+923197*(if τ=8 then τ else max 0 (τ-4))+414975*φ+4494195 by lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 . rw[de1]
   obtain ⟨AGG,hh⟩:=pos de1
   by_cases small:τ=4
   .exact (local70 ⟨de1,small⟩).elim
   have hi:8<=τ:=by clear * - ht dv AGG small;lia
   have b:=s.AJO (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left AGG] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;lia
   subst a
   subst l
   have fa:=f.a rfl;have bA:=b.A rfl
   by_cases Aum:τ-5*z-1+1+2*z-2*τ<0
   . by_cases htz:1<=τ-5*z-1 \/t+(τ-5*z-1+1+2*z-2*τ)<0
     . have Ln:=bA Aum htz
       clear * - ha hi tt hh dv fa Ln;lia
     . clear * - ha hi tt hh dv fa Aum htz; lia
   clear * - ha hi tt hh dv fa Aum
   by_cases hae:(τ-5*z-1)%2=0<;>by_cases hze:(τ-5*z-1+1+2*z-2*τ)%2=0<;>lia
 by_cases de2:8*a+20*ρ-8*τ= -4
 . rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de2;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear * - de2;lia
   subst a;have f1:=first de2
   have AP9:=s.C6l rfl
   have az:=f.a j
   clear * - ha ht tt mh dv pl hy OJ f1 de2 AP9 az par
   by_cases small:τ=4
   . subst τ;lia
   by_cases eight:τ=8
   . subst τ;lia
   by_cases null70:τ=0
   .subst τ;lia
   have K5:12<=τ:=by lia
   rw[if_neg eight,max_eq_right (by omega)]
   clear * - K5 ha tt mh dv pl hy OJ az par
   by_cases far70:36<=τ
   .lia
   rcases (show τ=12\/τ=16\/τ=20\/τ=24\/τ=28\/τ=32 by clear * - K5 far70 dv;omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> lia
 by_cases de3:8*a+20*ρ-8*τ=0
 . rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;lia
   subst ρ;have ea:a=τ-5*z:=by clear * - de3;lia
   subst a
   clear * - ha ht tt mh hy OJ fa dv pl par
   by_cases Bhb:τ=0
   .subst τ;lia
   by_cases few70:τ=4
   .subst τ;lia
   by_cases eq70:τ=8
   .subst τ;lia
   have LP:12<=τ:=by lia
   rw[if_neg eq70,max_eq_right (by omega)]
   by_cases far70:16<=τ
   .lia
   have u70:τ=12:=by clear * - LP far70 dv;lia
   subst τ;lia
 have Qm:4<=8*a+20*ρ-8*τ:=by clear * - d de1 de2 de3;lia
 by_cases eq:8*a+20*ρ-8*τ=4
 . rw[eq];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - eq;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - eq;lia
   subst a;lia
 by_cases eq2:8*a+20*ρ-8*τ=8
 . rw[eq2];clear * - eq2 ha ht tt mh hy OJ fa dv pl;by_cases hot70:τ=0 <;> lia
 have UJ:12<=8*a+20*ρ-8*τ:=by clear * - eq eq2 Qm;lia
 clear * - UJ ha ht mh hy OJ pl; lia
set_option maxHeartbeats 3000000 in
theorem OmV {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=433888*(8*a+20*ρ-8*τ)+733521*H-204625*a+300674*y-817643*τ+923197*(if τ=8 then τ else max 0 (τ-4))+414975*φ:=by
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
 have fp:=floor.a jl
 have MO:=K4 s jl dv (OC base) (OC mh) yl yh pl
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
 .by_cases h1:(a+y+ρ-2*τ)/2<= -1
  .by_cases h2:τ/4<=0
   .clear * - ha dv dl yl h1 h2;lia
   .by_cases h3:(a+y+ρ-2*τ)/2<= -3
    .by_cases h4:ρ<=1
     .by_cases h5:τ/4<=1
      .clear * - dv dl hy h2 h3 h4 h5;lia
      .clear * - hn mh dl hy WW MO eb h3 h4 h5; lia
     .by_cases h5:τ/4<=1
      .by_cases h6:t<=0
       .clear * - ha tt mh hy h2 h6;lia
       .clear * - ha dv hn tt pl yh eb h0 h4 h5 h6; lia
      .clear * - ha hn mh dl hy WW MO yl eb h0 h3 h4 h5; lia
    .by_cases h4:a/2<=1
     .by_cases h5:H<=2
      .by_cases h6:a/2<=0
       .clear * - hn mh pl yh eb h2 h3 h6; lia
       .by_cases h7:a<=2
        .by_cases h8:t<=2
         .clear * - hn tt mh pl WW eb h1 h2 h3 h6 h7 h8; lia
         .clear * - tt yh h5 h7 h8;lia
        .clear * - hn mh fp WW yh eb h2 h3 h4 h5 h6 h7; lia
      .by_cases h6:ρ<=0
       .clear * - dl h2 h4 h6;lia
       .clear * - hn fp yh eb h2 h3 h5 h6; lia
     .by_cases h5:(a+y+ρ-2*τ)/2<= -2
      .by_cases h6:τ/4<=1
       .clear * - dv dl hy no4 h2 h4 h5 h6; lia
       .clear * - ha ht dv fp hy tt hn mh dl OJ MO yh eb h3 h6; omega
      .clear * - hn mh dl pl fp WW yh eb h1 h2 h4 h5; lia
  .by_cases h2:τ/4<=0
   .by_cases h3:a/2<=0
    .by_cases h4:ρ<= -1
     .clear * - ht dl h3 h4;lia
     .clear * - ha dv hn mh fp hy ez h0 h1 h2 h4; lia
    .by_cases h4:(a+y+ρ-2*τ)/2<=0
     .clear * - dv dl yl h2 h3 h4;lia
     .clear * - ht dv hn mh fp hy OJ ez h2 h4; lia
   .clear * - ha hn mh dl fp WW yh eb h1 h2; lia
theorem OmX {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=433888*(8*a+20*ρ-8*τ)+733521*H-204625*a+300674*y-817643*τ+923197*max 0 (τ-4)+414975*φ-4447079:=by
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 lia
theorem OmZ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=433888*(8*a+20*ρ-8*τ)+733521*H-204625*a+300674*y-817643*τ+923197*(if τ=8 then τ else max 0 (τ-4))+414975*φ:=by
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 have Apr:=s.uuO
 have Da9:=s.uAeF
 have ZI (hτ:8<=τ):min 0 ((min (min ((3*a+1)/2) (min ((4*a+3*y+4*ρ+1)/2) (t+4*τ-y-max 0 (-(a+y+ρ-2*τ))))) (t+min (a+y+ρ-2*τ) 0)+1)/2-1)-(a+y+ρ-2*τ)<=φ:=
  (s.A9G (by omega) hτ).zero j
 have four:=s.HR7 rfl j
 have APy:=s.Ov rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have AB3:=s.deep rfl;have az:=f.a j
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases hτ:8<=τ
 . have v:=ZI hτ
   have y0:=yu (by omega)
   subst y
   rw[max_eq_right (by lia:0<=τ-4)]
   have lo:a<=8*a+20*ρ-8*τ+H:=by clear * - d OJ mh;lia
   have BKK (neg:a+0+ρ-2*τ<=0): -(a+0+ρ-2*τ)-2<=2*φ:=by
    clear * - v neg ha d tt mh hτ
    lia
   clear * - d lo hτ BKK pl mh ha dv
   by_cases exact8:τ=8
   . lia
   have next:12<=τ:=by lia
   by_cases neg:a+0+ρ-2*τ<=0
   . have:=BKK neg
     by_cases z:H=0<;>lia
   lia
 by_cases de3:8*a+20*ρ-8*τ=0
 . rw[de3]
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
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ=8
 . rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;lia
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;lia
   subst a;grind -ring
 by_cases de6:8*a+20*ρ-8*τ=12
 . rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;lia
   subst a;grind -ring
 have Qm:16<=8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;lia
 by_cases eq:8*a+20*ρ-8*τ=16
 . rw[eq];obtain ⟨z,hz⟩:2∣ρ:=by clear * - eq;lia
   subst ρ;have ea:a=τ-5*z+2:=by clear * - eq;lia
   subst a;grind -ring
 have W3:20<=8*a+20*ρ-8*τ:=by clear * - Qm eq;lia
 clear * - W3 ha ht mh yl yh yu OJ pl Apr dv; lia
theorem Ohf {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 CPR ⟨433888,733521,-204625,300674,-817643,923197,414975⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv AWy
 have hi:=row.nn
 have hm:=row.mn
 have Kw:=row.kind
 subst h;have dw:=dv
 have Ab1:max 0 (τ-4)<=W5 4 τ:=by unfold W5;split_ifs<;>omega
 interval_cases k
 .have c:=OmR row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=OmT row dw jl AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=OmV row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=OmX row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=OmZ row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
theorem PdG {W A R H Ws S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Ws S U C B)
 (AcM:∀ (p:lK) (r:SK),CPR p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:l=0) (infty:3*A+8*R+S-8*U<=3*W-8):
 C6t W n0 n1 v den E i m:=by
 apply C6t.pair
 . have data:=AcM _ _ (Ohe level jl)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold SK.RA;simp only[SK.total,lK.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 . have data:=AcM _ _ (Ohf level jl)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold SK.RA;simp only[SK.total,lK.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end ProofsBetaLocal10Step63
section ProofsBetaCross9a69
section UnitBetaLocal9aStep63
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem Oma {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=440423*(8*a+20*ρ-8*τ)+779236*H-302620*a+246480*y-807055*τ+744557*max 0 (τ-4)+541644*φ+8990289:=by
 have e76:τ=4→a=0->H= -1->ρ=1->y=1→t=0->2<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=AWy.ZI (by unfold uiu ufA;omega)
  have v:=e.first jl
  norm_num [AT2,ufA,zz,AIO] at v<;>lia
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,OJ⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 have FJ2:=K4 s j dv (by omega) (by omega) (by split_ifs at hy<;>omega) (by split_ifs at hy<;>omega) pl
 by_cases de0:8*a+20*ρ-8*τ= -12
 . rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;lia
   subst a;lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 . rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;lia
   subst a;lia
 have Qm:-4<=8*a+20*ρ-8*τ:=by clear * - d de0 de1;lia
 clear * - FJ2 Qm ha ht mh hy OJ pl; lia
set_option maxHeartbeats 3000000 in
theorem Omc {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=440423*(8*a+20*ρ-8*τ)+779236*H-302620*a+246480*y-807055*τ+744557*(if τ=8 then τ else max 0 (τ-4))+541644*φ+4494195+242886*i:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.ADk
 have mh:=s.low (by decide)
 have base:=s.o rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<=φ:=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear * - hy;split_ifs at hy <;> lia
 have yh:y<=1:=by clear * - hy;split_ifs at hy <;> lia
 have fp:=floor.a jl
 have MO:=K4 s jl dv (OC base) (OC mh) yl yh pl
 have KX:=s.one rfl
 have AP9:=s.C6l rfl
 subst l
 clear floor s
 obtain ⟨dl,OJ,po,mi,_⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have e8:τ=8->τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:(a+y+ρ-2*τ)/2<= -1
 .by_cases h1:τ/4<=0
  .clear * - ha dv dl yl h0 h1;lia
  .by_cases h2:(a+y+ρ-2*τ)/2<= -3
   .by_cases h3:a/2<= -1
    .clear * - ha h3;lia
    .by_cases h4:ρ<=1
     .by_cases h5:a<=0
      .clear * - dl h1 h4 h5;lia
      .by_cases h6:τ/4<=1
       .by_cases h7:t<=1
        .by_cases h8:ρ<=0
         .clear * - dv dl hy h1 h2 h6 h8;lia
         .clear * - dv tt hy mi yl h2 h4 h5 h6 h7 h8; lia
        .by_cases h8:(a+y+ρ-2*τ)/2<= -4
         .clear * - dv dl yl h5 h6 h8;lia
         .by_cases h9:a/2<=0
          .by_cases TD:ρ<=0
           .clear * - dl h1 h9 TD;lia
           .clear * - dv hn tt fp yh eb h5 h6 h7 TD; lia
          .clear * - dv dl hy h1 h2 h6 h9;lia
       .clear * - hn mh dl hy OJ MO yh eb h2 h4 h6; lia
     .by_cases h5:τ/4<=1
      .clear * - ha dv hn mh pl yl eb h3 h4 h5; lia
      .by_cases h6:τ/4<=2
       .clear * - dv hn mh dl MO yh e8 h4 h5 h6; lia
       .clear * - ha hn mh dl pl hy OJ MO yh eb h6; lia
   .by_cases h3:τ/4<=1
    .by_cases h4:a/2<=0
     .clear * - hn mh fp yh eb h1 h2 h4; lia
     .by_cases h5:a<=2
      .clear * - hn mh pl yh eb h1 h2 h4 h5; lia
      .by_cases h6:H<=1
       .by_cases h7:ρ<=0
        .clear * - hn mh pl fp OJ yl yh eb h1 h2 h6 h7; lia
        .clear * - dv hn mh pl yl eb h3 h5 h7; lia
       .by_cases h7:ρ<=0
        .by_cases h8:a/2<=1
         .clear * - dl fp po KX yh eb h1 h2 h5 h6 h7 h8; lia
         .by_cases h9:(a+y+ρ-2*τ)/2<= -2
          .by_cases TD:a<=4
           .by_cases Qr:ρ<= -1
            .clear * - dl h1 TD Qr;lia
            .clear * - hn fp yh eb h2 h3 h6 h8 Qr; lia
           .clear * - dv dl hy h1 h3 h9 TD;lia
          .clear * - hn dl fp OJ KX yl yh eb h1 h5 h6 h9; omega
        .clear * - dv hn pl yl eb h3 h5 h6 h7; lia
    .clear * - hn mh dl fp OJ yl yh eb h2 h3; lia
 .by_cases h1:τ/4<=0
  .by_cases h2:a/2<= -1
   .clear * - ha h2;lia
   .by_cases h3:(a+y+ρ-2*τ)/2<=0
    .by_cases h4:ρ<= -1
     .by_cases h5:a/2<=0
      .clear * - ht dl h4 h5;lia
      .by_cases h6:a<=2
       .by_cases h7:ρ<= -2
        .clear * - ht dl h6 h7;lia
        .clear * - dv hn mh fp yh ez h0 h1 h5 h7; lia
       .clear * - dv dl yl h1 h3 h6;lia
     .clear * - ha dv hn mh fp ez h0 h1 h2 h4; lia
    .by_cases h4:a/2<=1
     .clear * - ht hn mh fp hy ez h1 h3 h4; lia
     .by_cases h5:(a+y+ρ-2*τ)/2<=1
      .by_cases h6:ρ<= -3
       .clear * - dv dl yl h1 h5 h6;lia
       .by_cases h7:a<=4
        .by_cases h8:ρ<= -2
         .clear * - ht dl OJ h7 h8;lia
         .clear * - hn mh fp yh ez h3 h4 h8; lia
        .clear * - dv hn mh pl yl ez h1 h4 h6 h7; lia
      .by_cases h6:a/2<=3
       .by_cases h7:ρ<= -3
        .clear * - ht hn pl hy mi ez h1 h5 h6 h7; lia
        .clear * - hn mh pl yh ez h4 h5 h7; lia
       .by_cases h7:ρ<= -4
        .by_cases h8:(a+y+ρ-2*τ)/2<=2
         .clear * - dv dl po yl h1 h7 h8;lia
         .by_cases h9:a/2<=5
          .by_cases TD:ρ<= -5
           .clear * - ht dl h9 TD;lia
           .clear * - ht dv hn mh fp hy ez h1 h8 TD; lia
          .by_cases TD:(a+y+ρ-2*τ)/2<=3
           .clear * - ht dv OJ yl h1 h9 TD; lia
           .by_cases Qr:a/2<=6
            .clear * - ht hn mh fp hy ez h1 TD Qr; lia
            .by_cases UJ:(a+y+ρ-2*τ)/2<=4
             .clear * - ht dv hn mh pl OJ yl ez h1 Qr UJ; lia
             .clear * - ht dv hn mh fp OJ yl ez h1 UJ; lia
        .clear * - dv hn mh fp yh ez h1 h5 h6 h7; lia
  .clear * - ha hn mh dl fp hy OJ yh eb ez h0 h1; lia
set_option maxHeartbeats 3000000 in
theorem Ome {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=440423*(8*a+20*ρ-8*τ)+779236*H-302620*a+246480*y-807055*τ+744557*(if τ=8 then τ else max 0 (τ-4))+541644*φ+242886*i:=by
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
 have fp:=floor.a jl
 have MO:=K4 s jl dv (OC base) (OC mh) yl yh pl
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
 .by_cases h1:(a+y+ρ-2*τ)/2<= -1
  .by_cases h2:τ/4<=0
   .clear * - ha dv dl yl h1 h2;lia
   .by_cases h3:(a+y+ρ-2*τ)/2<= -3
    .by_cases h4:ρ<=1
     .by_cases h5:τ/4<=1
      .clear * - dv dl hy h2 h3 h4 h5;lia
      .clear * - hn mh dl hy WW MO yh eb ez h3 h4 h5; lia
     .by_cases h5:τ/4<=1
      .clear * - ha dv hn mh pl hy eb h0 h2 h4 h5; lia
      .clear * - ha hn mh dl WW MO yh eb h0 h4 h5; lia
    .by_cases h4:τ/4<=1
     .by_cases h5:(a+y+ρ-2*τ)/2<= -2
      .by_cases h6:a/2<=1
       .by_cases h7:ρ<=0
        .clear * - dl h2 h6 h7;lia
        .by_cases h8:H<=1
         .by_cases h9:a/2<=0
          .clear * - hn mh fp yh eb h2 h3 h9; lia
          .clear * - hn mh fp WW eb h2 h3 h5 h7 h8 h9; lia
         .by_cases h9:a/2<=0
          .clear * - hn fp yh eb h2 h3 h8 h9; lia
          .by_cases TD:t<=2
           .clear * - hn tt fp eb h2 h3 h8 h9 TD; lia
           .clear * - hn tt fp yh eb h3 h4 h7 h9 TD; lia
       .clear * - dv dl hy no4 h2 h4 h5 h6; lia
      .clear * - hn mh dl fp hy WW yh eb h2 h5; lia
     .clear * - hn mh dl fp WW yl yh eb h2 h3 h4; lia
  .by_cases h2:τ/4<=0
   .by_cases h3:a/2<=0
    .by_cases h4:ρ<= -1
     .clear * - ht dl h3 h4;lia
     .clear * - ha dv hn mh fp hy ez h0 h1 h2 h4; lia
    .by_cases h4:(a+y+ρ-2*τ)/2<=0
     .clear * - dv dl yl h2 h3 h4;lia
     .by_cases h5:a/2<=1
      .clear * - ht hn mh fp hy ez h2 h4 h5; lia
      .by_cases h6:(a+y+ρ-2*τ)/2<=1
       .by_cases h7:a<=4
        .clear * - ht dv hn mh fp OJ ez h2 h4 h5 h7; lia
        .clear * - ht dv OJ yl h2 h6 h7;lia
       .clear * - ht dv hn mh fp hy OJ ez h2 h6; lia
   .clear * - hn mh dl fp hy WW yh eb ez h1 h2; lia
set_option maxHeartbeats 3000000 in
theorem Omg {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=440423*(8*a+20*ρ-8*τ)+779236*H-302620*a+246480*y-807055*τ+744557*max 0 (τ-4)+541644*φ-4447079:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.ADk
 have mh:=s.mid (by decide)
 have base:=s.tri rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<=φ:=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear * - hy;split_ifs at hy <;> lia
 have yh:y<=1:=by clear * - hy;split_ifs at hy <;> lia
 have fp:=floor.a jl
 have MO:=K4 s jl dv (OC base) (OC mh) yl yh pl
 subst l
 clear floor s
 obtain ⟨dl,tr,tx⟩:=base
 have ez:0<=max 0 (τ-4):=by clear * - ht;lia
 have eb:τ-4<=max 0 (τ-4):=by clear * - ht;lia
 generalize he:max 0 (τ-4)=ew at ez eb ⊢
 clear he
 by_cases h0:τ/4<=0
 .clear * - dv mh dl pl tr yl ez h0; lia
 .by_cases h1:(a+y+ρ-2*τ)/2<= -3
  .by_cases h2:τ/4<=1
   .clear * - dv dl hy tr h0 h1 h2;lia
   .clear * - mh dl tr MO yh eb h2;lia
  .by_cases h2:ρ<=2
   .by_cases h3:t<=1
    .clear * - tt mh dl tr tx yh h0 h1 h2 h3; lia
    .clear * - tt fp tr yh eb h0 h1 h3; lia
   .clear * - mh fp tr yh eb h1 h2;lia
set_option maxHeartbeats 3000000 in
theorem Omi {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=440423*(8*a+20*ρ-8*τ)+779236*H-302620*a+246480*y-807055*τ+744557*(if τ=8 then τ else max 0 (τ-4))+541644*φ:=by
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
 have fp:=floor.a jl
 have MO:=K4 s jl dv (OC base) (OC mh) yl yh pl
 have ex0:=(s.extra rfl).2.2.1
 have APy:=s.Ov rfl
 have Da9:=s.uAeF
 have Apr:=s.uuO
 have AB3:=s.deep rfl
 have four:=s.HR7 rfl jl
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
 .by_cases h1:(a+y+ρ-2*τ)/2<= -1
  .by_cases h2:τ/4<=0
   .clear * - ha dv dl yl h1 h2;lia
   .by_cases h3:(a+y+ρ-2*τ)/2<= -4
    .by_cases h4:τ/4<=1
     .clear * - ha dv dl yl h3 h4;lia
     .by_cases h5:τ/4<=2
      .clear * - dv mh dl p1 p3 MO e8 h3 h4 h5; lia
      .clear * - mh dl p1 p3 MO eb h3 h5; lia
    .by_cases h4:τ/4<=1
     .by_cases h5:(a+y+ρ-2*τ)/2<= -3
      .by_cases h6:H<=0
       .by_cases h7:a<=0
        .clear * - mh fp p1 ez h0 h2 h3 h7; lia
        .by_cases h8:a/2<=0
         .by_cases h9:ρ<=1
          .clear * - dl h2 h8 h9;lia
          .clear * - dv mh pl yl ez h4 h7 h9; lia
         .clear * - ha dv mh yl Apr h2 h4 h5 h6 h8; lia
       .by_cases h7:t<=1
        .by_cases h8:ρ<=1
         .clear * - tt dl yl h2 h6 h7 h8;lia
         .clear * - ha dv fp yh ez h0 h3 h4 h6 h8; lia
        .by_cases h8:a<=0
         .clear * - tt fp p1 ez h0 h2 h3 h7 h8; lia
         .by_cases h9:H<=5
          .by_cases TD:ρ<=1
           .by_cases Qr:a/2<=0
            .clear * - dl h2 TD Qr;lia
            .by_cases UJ:a<=2
             .by_cases yR:H<=3
              .by_cases Zl:t<=2
               .by_cases vX:ρ<=0
                .clear * - dl h2 UJ vX;lia
                .clear * - dv tt yl p1 Da9 h2 h4 h7 TD Qr UJ Zl vX;exfalso;apply Da9 <;> lia
               .clear * - dv tt dl h4 h5 UJ yR Zl; lia
              .by_cases Zl:ρ<=0
               .clear * - dl h2 UJ Zl;lia
               .clear * - dv fp yh ez h3 h4 Qr yR Zl; lia
             .clear * - dv dl yl h4 h5 UJ;lia
           .clear * - dv tt fp ez h0 h4 h5 h7 h8 TD; lia
          .by_cases TD:a/2<=0
           .clear * - dv dl fp ez h3 h4 h9 TD; lia
           .clear * - dv dl fp yl ez h4 h5 h9 TD; lia
      .by_cases h6:a/2<=2
       .by_cases h7:H<=3
        .by_cases h8:a<=4
         .by_cases h9:H<=2
          .by_cases TD:a/2<=1
           .clear * - mh fp p1 ez h2 h5 TD;lia
           .clear * - ha dv mh pl yl Apr ez h1 h4 h9 TD; lia
          .by_cases TD:ρ<=0
           .clear * - yh p3 h2 h7 h8 TD;lia
           .clear * - fp yh ez h2 h5 h9 TD;lia
         .clear * - dv mh pl yl yh Apr ez h2 h4 h7 h8; lia
        .by_cases h8:ρ<= -1
         .clear * - dl h2 h6 h8;lia
         .by_cases h9:a/2<=1
          .clear * - fp p1 ez h2 h5 h7 h9;lia
          .by_cases TD:a<=4
           .by_cases Qr:H<=4
            .by_cases UJ:ρ<=0
             .clear * - dl yl APy ez h2 h4 h7 h8 h9 TD Qr UJ; lia
             .clear * - dv pl yl ez h4 h7 h9 UJ; lia
            .by_cases UJ:t<=4
             .clear * - tt yl h9 Qr UJ;lia
             .clear * - tt fp p1 ez h2 h4 h5 h8 h9 UJ; lia
           .clear * - dv fp yh ez h4 h5 h7 h8 h9 TD; lia
       .by_cases h7:(a+y+ρ-2*τ)/2<= -2
        .clear * - dv dl yl h4 h6 h7;lia
        .by_cases h8:a/2<=3
         .clear * - mh fp yl p1 Apr ez h1 h2 h4 h6 h7 h8; lia
         .clear * - mh dl fp yl Apr ez h1 h2 h4 h7 h8; lia
     .clear * - mh dl fp yl yh Apr eb h0 h1 h3 h4; lia
  .by_cases h2:τ/4<=0
   .by_cases h3:y<=0
    .by_cases h4:a<=0
     .clear * - ht mh fp ez h0 h1 h3 h4; lia
     .by_cases h5:ρ<= -1
      .by_cases h6:(a+y+ρ-2*τ)/2<=0
       .clear * - dv dl yl h2 h5 h6;lia
       .by_cases h7:a/2<=1
        .clear * - ht mh fp ez h3 h6 h7;lia
        .by_cases h8:(a+y+ρ-2*τ)/2<=1
         .by_cases h9:a<=4
          .clear * - ha ht dv hn tt mh dl fp pl yl yh p3 ez eb e8 h3 h6 h7 h9; lia
          .clear * - ht dv dl yl ex0 h2 h4 h8 h9; lia
         .clear * - ht dv mh dl fp p3 ez h2 h3 h4 h7 h8; lia
      .clear * - mh fp ez h1 h3 h4 h5;lia
    .by_cases h4:(a+y+ρ-2*τ)/2<=0
     .by_cases h5:t<=0
      .clear * - ha tt mh h3 h5;lia
      .clear * - dv tt dl pl ez h0 h2 h3 h4 h5; lia
     .by_cases h5:a/2<=1
      .by_cases h6:ρ<= -2
       .clear * - ht dl h5 h6;lia
       .by_cases h7:a<=2
        .by_cases h8:(a+y+ρ-2*τ)/2<=1
         .by_cases h9:ρ<= -1
          .clear * - ht dl h7 h9;lia
          .clear * - ht mh pl yh ez h0 h4 h9; lia
         .clear * - ht mh pl yh ez h0 h7 h8; lia
        .clear * - dv mh pl ez h2 h3 h6 h7; lia
      .by_cases h6:(a+y+ρ-2*τ)/2<=1
       .clear * - dv dl h2 h3 h5 h6;lia
       .by_cases h7:a/2<=2
        .by_cases h8:ρ<= -2
         .clear * - ht dl p2 h7 h8;lia
         .clear * - mh pl yh ez h5 h6 h8;lia
        .by_cases h8:ρ<= -3
         .by_cases h9:(a+y+ρ-2*τ)/2<=3
          .by_cases TD:a/2<=3
           .clear * - ht dl h8 TD;lia
           .by_cases Qr:(a+y+ρ-2*τ)/2<=2
            .clear * - dv dl h2 h3 TD Qr;lia
            .by_cases UJ:a<=8
             .clear * - ht fp yh p3 ez h8 TD Qr UJ; lia
             .by_cases yR:ρ<= -4
              .clear * - ht dv dl ex0 h2 h3 h9 UJ yR; lia
              .clear * - mh fp yh ez h2 Qr UJ yR; lia
          .by_cases TD:a/2<=5
           .clear * - ht mh fp yh ez h9 TD;lia
           .by_cases Qr:(a+y+ρ-2*τ)/2<=4
            .by_cases UJ:a<=12
             .clear * - ht mh dl fp yh p3 ez h2 h9 TD UJ; lia
             .clear * - ht dv dl fp yh p3 ez h2 h3 h9 Qr UJ; lia
            .clear * - ht dv mh dl fp yh p3 ez h2 h9 Qr; lia
         .clear * - dv mh fp yh ez h2 h6 h7 h8; lia
   .clear * - mh dl fp yl yh Apr ez h1 h2; lia
theorem Ohg {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 CPR ⟨440423,779236,-302620,246480,-807055,744557,541644⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv AWy
 have hi:=row.nn
 have hm:=row.mn
 have Kw:=row.kind
 subst h;have dw:=dv
 have Ab1:max 0 (τ-4)<=W5 4 τ:=by unfold W5;split_ifs<;>omega
 interval_cases k
 .have c:=Oma row dw jl AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=Omc row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=Ome row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=Omg row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=Omi row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
set_option maxHeartbeats 3800000
theorem Omb {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=439371*(8*a+20*ρ-8*τ)+786635*H-301603*a+243718*y-773779*τ+760937*max 0 (τ-4)+560415*φ+8990289:=by
 have j:=jl;have jl:l<=2:=by rw [j];decide
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,OJ⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 have fa:=f.a j
 obtain ⟨pl,par⟩:=f.pair68 jl
 have FJ2:=K4 s j dv (by omega) (by omega) (by split_ifs at hy<;>omega) (by split_ifs at hy<;>omega) pl
 by_cases de0:8*a+20*ρ-8*τ= -12
 . rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;lia
   subst a;lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 . rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;lia
   subst a;lia
 have Qm:-4<=8*a+20*ρ-8*τ:=by clear * - d de0 de1;lia
 clear * - FJ2 Qm ha ht mh hy OJ pl; lia
set_option maxHeartbeats 3000000 in
theorem Omd {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=439371*(8*a+20*ρ-8*τ)+786635*H-301603*a+243718*y-773779*τ+760937*(if τ=8 then τ else max 0 (τ-4))+560415*φ+4494195:=by
 have e76:τ=4→a=3->H=4->ρ=0->y=1→t=4->3<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=AWy.ZI (by unfold uiu ufA;omega)
  have v:=e.first jl
  norm_num [AT2,ufA,zz,AIO] at v<;>lia
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.ADk
 have mh:=s.low (by decide)
 have base:=s.o rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<=φ:=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear * - hy;split_ifs at hy <;> lia
 have yh:y<=1:=by clear * - hy;split_ifs at hy <;> lia
 have fp:=floor.a jl
 have MO:=K4 s jl dv (OC base) (OC mh) yl yh pl
 have KX:=s.one rfl
 have AP9:=s.C6l rfl
 subst l
 clear floor s
 obtain ⟨dl,OJ,po,mi,_⟩:=base
 have ez:0<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have eb:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by clear * - ht;split_ifs <;> lia
 have e8:τ=8->τ<=(if τ=8 then τ else max 0 (τ-4)):=by intro u8;rw [if_pos u8]
 generalize he:(if τ=8 then τ else max 0 (τ-4))=ew at ez eb e8 ⊢
 clear he
 by_cases h0:(a+y+ρ-2*τ)/2<= -1
 .by_cases h1:τ/4<=0
  .clear * - ha dv dl yl h0 h1;lia
  .by_cases h2:(a+y+ρ-2*τ)/2<= -3
   .by_cases h3:a/2<= -1
    .clear * - ha h3;lia
    .by_cases h4:ρ<=1
     .by_cases h5:a<=0
      .clear * - dl h1 h4 h5;lia
      .by_cases h6:τ/4<=1
       .by_cases h7:t<=1
        .by_cases h8:ρ<=0
         .clear * - dv dl hy h1 h2 h6 h8;lia
         .clear * - dv tt hy mi yl h2 h4 h5 h6 h7 h8; lia
        .by_cases h8:(a+y+ρ-2*τ)/2<= -4
         .clear * - dv dl yl h5 h6 h8;lia
         .by_cases h9:a/2<=0
          .by_cases TD:ρ<=0
           .clear * - dl h1 h9 TD;lia
           .clear * - dv hn tt fp yh eb h5 h6 h7 TD; lia
          .clear * - dv dl hy h1 h2 h6 h9;lia
       .clear * - hn mh dl hy OJ MO yh eb h2 h4 h6; lia
     .by_cases h5:τ/4<=1
      .clear * - ha dv hn mh pl yl eb h3 h4 h5; lia
      .by_cases h6:τ/4<=2
       .clear * - dv hn mh dl MO yh e8 h4 h5 h6; lia
       .clear * - ha hn mh dl pl hy OJ MO yh eb h6; omega
   .by_cases h3:τ/4<=1
    .by_cases h4:a/2<=0
     .clear * - hn mh fp yh eb h1 h2 h4; lia
     .by_cases h5:a<=2
      .clear * - hn mh pl yh eb h1 h2 h4 h5; lia
      .by_cases h6:H<=1
       .by_cases h7:ρ<=0
        .clear * - hn mh pl fp OJ yl yh eb h1 h2 h6 h7; lia
        .clear * - dv hn mh pl yl eb h3 h5 h7; lia
       .by_cases h7:ρ<=0
        .by_cases h8:a/2<=1
         .clear * - e76 dl fp po KX yh eb h1 h2 h5 h6 h7 h8 ha dv tt mh pl hy ez
          by_contra! bad76
          have eu:=e76 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          lia
         .by_cases h9:(a+y+ρ-2*τ)/2<= -2
          .by_cases TD:a<=4
           .by_cases Qr:ρ<= -1
            .clear * - dl h1 TD Qr;lia
            .clear * - hn fp yh eb h2 h3 h6 h8 Qr; lia
           .clear * - dv dl hy h1 h3 h9 TD;lia
          .clear * - hn dl fp OJ KX yl yh eb h1 h5 h6 h9; lia
        .clear * - dv hn pl yl eb h3 h5 h6 h7; lia
    .clear * - hn mh dl fp OJ yl yh eb h2 h3; lia
 .by_cases h1:τ/4<=0
  .by_cases h2:a/2<= -1
   .clear * - ha h2;lia
   .by_cases h3:(a+y+ρ-2*τ)/2<=0
    .by_cases h4:ρ<= -1
     .by_cases h5:a/2<=0
      .clear * - ht dl h4 h5;lia
      .by_cases h6:a<=2
       .by_cases h7:ρ<= -2
        .clear * - ht dl h6 h7;lia
        .clear * - dv hn mh fp yh ez h0 h1 h5 h7; lia
       .clear * - dv dl yl h1 h3 h6;lia
     .clear * - ha dv hn mh fp ez h0 h1 h2 h4; lia
    .by_cases h4:a/2<=1
     .clear * - ht hn mh fp hy ez h1 h3 h4; lia
     .by_cases h5:(a+y+ρ-2*τ)/2<=1
      .by_cases h6:ρ<= -3
       .clear * - dv dl yl h1 h5 h6;lia
       .by_cases h7:a<=4
        .by_cases h8:ρ<= -2
         .clear * - ht dl OJ h7 h8;lia
         .clear * - hn mh fp yh ez h3 h4 h8; lia
        .clear * - dv hn mh pl yl ez h1 h4 h6 h7; lia
      .by_cases h6:a/2<=3
       .by_cases h7:ρ<= -3
        .clear * - ht hn pl hy mi ez h1 h5 h6 h7; lia
        .clear * - hn mh pl yh ez h4 h5 h7; lia
       .by_cases h7:ρ<= -4
        .by_cases h8:(a+y+ρ-2*τ)/2<=2
         .clear * - dv dl po yl h1 h7 h8;lia
         .by_cases h9:a/2<=5
          .by_cases TD:ρ<= -5
           .clear * - ht dl h9 TD;lia
           .clear * - ht dv hn mh fp hy ez h1 h8 TD; lia
          .by_cases TD:(a+y+ρ-2*τ)/2<=3
           .clear * - ht dv OJ yl h1 h9 TD; lia
           .by_cases Qr:a/2<=6
            .clear * - ht hn mh fp hy ez h1 TD Qr; lia
            .by_cases UJ:(a+y+ρ-2*τ)/2<=4
             .clear * - ht dv hn mh pl OJ yl ez h1 Qr UJ; lia
             .clear * - ht dv hn mh fp OJ yl ez h1 UJ; lia
        .clear * - dv hn mh fp yh ez h1 h5 h6 h7; lia
  .clear * - ha hn mh dl fp hy OJ yh eb ez h0 h1; lia
set_option maxHeartbeats 3000000 in
theorem Omf {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=439371*(8*a+20*ρ-8*τ)+786635*H-301603*a+243718*y-773779*τ+760937*(if τ=8 then τ else max 0 (τ-4))+560415*φ:=by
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
 have fp:=floor.a jl
 have MO:=K4 s jl dv (OC base) (OC mh) yl yh pl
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
 .by_cases h1:(a+y+ρ-2*τ)/2<= -1
  .by_cases h2:τ/4<=0
   .clear * - ha dv dl yl h1 h2;lia
   .by_cases h3:(a+y+ρ-2*τ)/2<= -3
    .by_cases h4:ρ<=1
     .by_cases h5:τ/4<=1
      .clear * - dv dl hy h2 h3 h4 h5;lia
      .clear * - hn mh dl hy WW MO yh eb ez h3 h4 h5; lia
     .by_cases h5:τ/4<=1
      .clear * - ha dv hn mh pl hy eb h0 h2 h4 h5; lia
      .clear * - ha hn mh dl WW MO yh eb h0 h4 h5; lia
    .by_cases h4:τ/4<=1
     .by_cases h5:(a+y+ρ-2*τ)/2<= -2
      .by_cases h6:a/2<=1
       .by_cases h7:ρ<=0
        .clear * - dl h2 h6 h7;lia
        .by_cases h8:H<=1
         .by_cases h9:a/2<=0
          .clear * - hn mh fp yh eb h2 h3 h9; lia
          .clear * - hn mh fp WW eb h2 h3 h5 h7 h8 h9; lia
         .by_cases h9:a/2<=0
          .clear * - hn fp yh eb h2 h3 h8 h9; lia
          .by_cases TD:t<=2
           .clear * - hn tt fp eb h2 h3 h8 h9 TD; lia
           .clear * - hn tt fp yh eb h3 h4 h7 h9 TD; lia
       .clear * - dv dl hy no4 h2 h4 h5 h6; lia
      .clear * - hn mh dl fp hy WW yh eb h2 h5; lia
     .clear * - hn mh dl fp WW yl yh eb h2 h3 h4; lia
  .by_cases h2:τ/4<=0
   .by_cases h3:a/2<=0
    .by_cases h4:ρ<= -1
     .clear * - ht dl h3 h4;lia
     .clear * - ha dv hn mh fp hy ez h0 h1 h2 h4; lia
    .by_cases h4:(a+y+ρ-2*τ)/2<=0
     .clear * - dv dl yl h2 h3 h4;lia
     .by_cases h5:a/2<=1
      .clear * - ht hn mh fp hy ez h2 h4 h5; lia
      .by_cases h6:(a+y+ρ-2*τ)/2<=1
       .by_cases h7:a<=4
        .clear * - ht dv hn mh fp OJ ez h2 h4 h5 h7; lia
        .clear * - ht dv OJ yl h2 h6 h7;lia
       .clear * - ht dv hn mh fp hy OJ ez h2 h6; lia
   .clear * - hn mh dl fp hy WW yh eb ez h1 h2; lia
set_option maxHeartbeats 3000000 in
theorem Omh {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=439371*(8*a+20*ρ-8*τ)+786635*H-301603*a+243718*y-773779*τ+760937*max 0 (τ-4)+560415*φ-4447079:=by
 have ha:=s.ha
 have ht:=s.ht
 have hn:=s.nn
 have tt:=s.ADk
 have mh:=s.mid (by decide)
 have base:=s.tri rfl
 have floor:=s.fl (by subst l;decide)
 have pl: -1<=φ:=(floor.pair68 (by subst l;decide)).1
 have hy:=s.node (by decide)
 have yl:0<=y:=by clear * - hy;split_ifs at hy <;> lia
 have yh:y<=1:=by clear * - hy;split_ifs at hy <;> lia
 have fp:=floor.a jl
 have MO:=K4 s jl dv (OC base) (OC mh) yl yh pl
 subst l
 clear floor s
 obtain ⟨dl,tr,tx⟩:=base
 have ez:0<=max 0 (τ-4):=by clear * - ht;lia
 have eb:τ-4<=max 0 (τ-4):=by clear * - ht;lia
 generalize he:max 0 (τ-4)=ew at ez eb ⊢
 clear he
 by_cases h0:τ/4<=0
 .clear * - dv mh dl pl tr yl ez h0; lia
 .by_cases h1:(a+y+ρ-2*τ)/2<= -3
  .by_cases h2:τ/4<=1
   .clear * - dv dl hy tr h0 h1 h2;lia
   .clear * - mh dl tr MO yh eb h2;lia
  .by_cases h2:ρ<=2
   .by_cases h3:t<=1
    .clear * - tt mh dl tr tx yh h0 h1 h2 h3; lia
    .clear * - tt fp tr yh eb h0 h1 h3; lia
   .clear * - mh fp tr yh eb h1 h2;lia
set_option maxHeartbeats 3000000 in
theorem Omj {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 441041*(a%2)<=439371*(8*a+20*ρ-8*τ)+786635*H-301603*a+243718*y-773779*τ+760937*(if τ=8 then τ else max 0 (τ-4))+560415*φ:=by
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
 have fp:=floor.a jl
 have MO:=K4 s jl dv (OC base) (OC mh) yl yh pl
 have ex0:=(s.extra rfl).2.2.1
 have APy:=s.Ov rfl
 have Da9:=s.uAeF
 have Apr:=s.uuO
 have AB3:=s.deep rfl
 have four:=s.HR7 rfl jl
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
 .by_cases h1:(a+y+ρ-2*τ)/2<= -1
  .by_cases h2:τ/4<=0
   .clear * - ha dv dl yl h1 h2;lia
   .by_cases h3:(a+y+ρ-2*τ)/2<= -4
    .by_cases h4:τ/4<=1
     .clear * - ha dv dl yl h3 h4;lia
     .by_cases h5:τ/4<=2
      .clear * - dv mh dl p1 p3 MO e8 h3 h4 h5; lia
      .clear * - mh dl p1 p3 MO eb h3 h5; lia
    .by_cases h4:τ/4<=1
     .by_cases h5:(a+y+ρ-2*τ)/2<= -3
      .by_cases h6:H<=0
       .by_cases h7:a<=0
        .clear * - mh fp p1 ez h0 h2 h3 h7; lia
        .by_cases h8:a/2<=0
         .by_cases h9:ρ<=1
          .clear * - dl h2 h8 h9;lia
          .clear * - dv mh pl yl ez h4 h7 h9; lia
         .clear * - ha dv mh yl Apr h2 h4 h5 h6 h8; lia
       .by_cases h7:t<=1
        .by_cases h8:ρ<=1
         .clear * - tt dl yl h2 h6 h7 h8;lia
         .clear * - ha dv fp yh ez h0 h3 h4 h6 h8; lia
        .by_cases h8:a<=0
         .clear * - tt fp p1 ez h0 h2 h3 h7 h8; lia
         .by_cases h9:H<=5
          .by_cases TD:ρ<=1
           .by_cases Qr:a/2<=0
            .clear * - dl h2 TD Qr;lia
            .by_cases UJ:a<=2
             .by_cases yR:H<=3
              .by_cases Zl:t<=2
               .by_cases vX:ρ<=0
                .clear * - dl h2 UJ vX;lia
                .clear * - dv tt yl p1 Da9 h2 h4 h7 TD Qr UJ Zl vX;exfalso;apply Da9 <;> lia
               .clear * - dv tt dl h4 h5 UJ yR Zl; lia
              .by_cases Zl:ρ<=0
               .clear * - dl h2 UJ Zl;lia
               .clear * - dv fp yh ez h3 h4 Qr yR Zl; lia
             .clear * - dv dl yl h4 h5 UJ;lia
           .clear * - dv tt fp ez h0 h4 h5 h7 h8 TD; lia
          .by_cases TD:a/2<=0
           .clear * - dv dl fp ez h3 h4 h9 TD; lia
           .clear * - dv dl fp yl ez h4 h5 h9 TD; lia
      .by_cases h6:a/2<=2
       .by_cases h7:H<=3
        .by_cases h8:a<=4
         .by_cases h9:H<=2
          .by_cases TD:a/2<=1
           .clear * - mh fp p1 ez h2 h5 TD;lia
           .clear * - ha dv mh pl yl Apr ez h1 h4 h9 TD; lia
          .by_cases TD:ρ<=0
           .clear * - yh p3 h2 h7 h8 TD;lia
           .clear * - fp yh ez h2 h5 h9 TD;lia
         .clear * - dv mh pl yl yh Apr ez h2 h4 h7 h8; lia
        .by_cases h8:ρ<= -1
         .clear * - dl h2 h6 h8;lia
         .by_cases h9:a/2<=1
          .clear * - fp p1 ez h2 h5 h7 h9;lia
          .by_cases TD:a<=4
           .by_cases Qr:H<=4
            .by_cases UJ:ρ<=0
             .clear * - dl yl APy ez h2 h4 h7 h8 h9 TD Qr UJ; lia
             .clear * - dv pl yl ez h4 h7 h9 UJ; lia
            .by_cases UJ:t<=4
             .clear * - tt yl h9 Qr UJ;lia
             .clear * - tt fp p1 ez h2 h4 h5 h8 h9 UJ; lia
           .clear * - dv fp yh ez h4 h5 h7 h8 h9 TD; lia
       .by_cases h7:(a+y+ρ-2*τ)/2<= -2
        .clear * - dv dl yl h4 h6 h7;lia
        .by_cases h8:a/2<=3
         .clear * - mh fp yl p1 Apr ez h1 h2 h4 h6 h7 h8; lia
         .clear * - mh dl fp yl Apr ez h1 h2 h4 h7 h8; lia
     .clear * - mh dl fp yl yh Apr eb h0 h1 h3 h4; lia
  .by_cases h2:τ/4<=0
   .by_cases h3:y<=0
    .by_cases h4:a<=0
     .clear * - ht mh fp ez h0 h1 h3 h4; lia
     .by_cases h5:ρ<= -1
      .by_cases h6:(a+y+ρ-2*τ)/2<=0
       .clear * - dv dl yl h2 h5 h6;lia
       .by_cases h7:a/2<=1
        .clear * - ht mh fp ez h3 h6 h7;lia
        .by_cases h8:(a+y+ρ-2*τ)/2<=1
         .by_cases h9:a<=4
          .clear * - ht mh fp dl p3 ez h3 h6 h7 h9; lia
          .clear * - ht dv dl yl ex0 h2 h4 h8 h9; lia
         .clear * - ht dv mh dl fp p3 ez h2 h3 h4 h7 h8; lia
      .clear * - mh fp ez h1 h3 h4 h5;lia
    .by_cases h4:(a+y+ρ-2*τ)/2<=0
     .by_cases h5:t<=0
      .clear * - ha tt mh h3 h5;lia
      .clear * - dv tt dl pl ez h0 h2 h3 h4 h5; lia
     .by_cases h5:a/2<=1
      .by_cases h6:ρ<= -2
       .clear * - ht dl h5 h6;lia
       .by_cases h7:a<=2
        .by_cases h8:(a+y+ρ-2*τ)/2<=1
         .by_cases h9:ρ<= -1
          .clear * - ht dl h7 h9;lia
          .clear * - ht mh pl yh ez h0 h4 h9; lia
         .clear * - ht mh pl yh ez h0 h7 h8; lia
        .clear * - dv mh pl ez h2 h3 h6 h7; lia
      .by_cases h6:(a+y+ρ-2*τ)/2<=1
       .clear * - dv dl h2 h3 h5 h6;lia
       .by_cases h7:a/2<=2
        .by_cases h8:ρ<= -2
         .clear * - ht dl p2 h7 h8;lia
         .clear * - mh pl yh ez h5 h6 h8;lia
        .by_cases h8:ρ<= -3
         .by_cases h9:(a+y+ρ-2*τ)/2<=3
          .by_cases TD:a/2<=3
           .clear * - ht dl h8 TD;lia
           .by_cases Qr:(a+y+ρ-2*τ)/2<=2
            .clear * - dv dl h2 h3 TD Qr;lia
            .by_cases UJ:a<=8
             .clear * - ht fp yh p3 ez h8 TD Qr UJ; lia
             .by_cases yR:ρ<= -4
              .clear * - ht dv dl ex0 h2 h3 h9 UJ yR; lia
              .clear * - mh fp yh ez h2 Qr UJ yR; lia
          .by_cases TD:a/2<=5
           .clear * - ht mh fp yh ez h9 TD;lia
           .by_cases Qr:(a+y+ρ-2*τ)/2<=4
            .by_cases UJ:a<=12
             .clear * - ht mh dl fp yh p3 ez h2 h9 TD UJ; lia
             .clear * - ht dv dl fp yh p3 ez h2 h3 h9 Qr UJ; lia
            .clear * - ht dv mh dl fp yh p3 ez h2 h9 Qr; lia
         .clear * - dv mh fp yh ez h2 h6 h7 h8; lia
   .clear * - mh dl fp yl yh Apr ez h1 h2; lia
theorem Ohh {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 CPR ⟨439371,786635,-301603,243718,-773779,760937,560415⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv AWy
 have hi:=row.nn
 have hm:=row.mn
 have Kw:=row.kind
 subst h;have dw:=dv
 have Ab1:max 0 (τ-4)<=W5 4 τ:=by unfold W5;split_ifs<;>omega
 interval_cases k
 .have c:=Omb row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=Omd row dw jl AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=Omf row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=Omh row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=Omj row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
theorem PdK {W A R H Ws S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Ws S U C B)
 (AcM:∀ (p:lK) (r:SK),CPR p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:l=0) (infty:A+4*R<=W-4):
 C6t W n0 n1 v den E i m:=by
 apply C6t.pair
 . have data:=AcM _ _ (Ohg level jl)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold SK.RA;simp only[SK.total,lK.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 . have data:=AcM _ _ (Ohh level jl)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold SK.RA;simp only[SK.total,lK.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end UnitBetaLocal9aStep63
end ProofsBetaCross9a69
section ProofsBetaLocal10bStep63
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
private theorem K2 {l k:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC k l a H ρ τ y t φ i m) (j:1<=l/\l<=2)
 (dy:8*a+20*ρ-8*τ>=0) (h:0<=H) (lo:0<=y) (hi:y<=1)
 (pl:-1<=φ) (Qm:8<=τ):
 2*τ-a-y-ρ-t-4<=4*φ:=by
 have ha:=s.ha
 have tt:=s.ADk
 have nt:0<=t:=by omega
 have ZI:=s.A9G (by omega) Qm
 have bp:0<=ufA a ρ τ y t:=by
  unfold ufA
  clear * - ha dy tt Qm h lo hi
  omega
 by_cases neg:a+y+ρ-2*τ<0
 .rcases (show l=1\/l=2 by omega) with ll|ll
  .have MO:=ZI.one ll neg
   clear * - MO nt bp pl
   omega
  .have MO:=ZI.two ll
   unfold AT2 AIO at MO
   clear * - MO nt bp pl
   omega
 clear * - pl neg nt
 omega
theorem Rjy {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=1):
 441041*(a%2)<=448917*(8*a+20*ρ-8*τ)+633122*H-224458*a+336588*y-739105*τ+794391*max 0 (τ-4)+408448*φ+8990289:=by
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,OJ⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 . rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;lia
   have az:=f.az j.1
   subst a
   have LI:=f.s step
   clear * - tt ha dv pl par mh OJ az ht hy LI
   by_cases zz:τ=0
   . subst τ;lia
   by_cases sm:τ=4
   . subst τ;lia
   have hi:8<=τ:=by lia
   lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 . rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;lia
   subst a;lia
 have Qm:-4<=8*a+20*ρ-8*τ:=by clear * - d de0 de1;lia
 clear * - Qm ha ht mh hy OJ pl; lia
theorem Rjz {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=1) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=448917*(8*a+20*ρ-8*τ)+633122*H-224458*a+336588*y-739105*τ+794391*(if τ=8 then τ else max 0 (τ-4))+408448*φ+4494195+242886*i:=by
 have Kj:τ=4→a=3->H=4->ρ=0->y=1→t=4->4<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=AWy.ZI (by unfold uiu ufA;omega)
  have v:=e.second step (by decide)
  norm_num [zz,ufA] at v
  exact v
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
     subst a
     have fp:=f.s step
     clear * - hn KX ha tt AGG hh dv pl par hy fp Kj
     lia
   have hi:8<=τ:=by clear * - hn KX ht dv AGG small; lia
   have b:=s.AJO (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left AGG] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn KX de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - hn KX de1;lia
   subst a
   rcases uuP j with rfl | rfl
   . have faz:=f.az (by decide);have fs:=f.s rfl;have BZO:=b.par (by decide);have K3:=b.C2e rfl
     clear * - hn KX ha hi tt hh dv faz fs BZO K3; lia
   . have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have BZO:=b.par (by decide);have b2:=b.second rfl;unfold AIO at b2
     clear * - hn KX ha hi tt hh dv faz fsz fr BZO b2; omega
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
 clear * - hn KX Qm ha ht mh hy OJ pl; lia
theorem Rj0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=1):
 441041*(a%2)<=448917*(8*a+20*ρ-8*τ)+633122*H-224458*a+336588*y-739105*τ+794391*(if τ=8 then τ else max 0 (τ-4))+408448*φ+242886*i:=by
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
   rcases uuP j with rfl | rfl
   . have faz:=f.az (by decide);have fs:=f.s rfl;have BZO:=b.par (by decide);have K3:=b.C2e rfl
     clear * - hn KX ha hi tt AGG dv faz fs BZO K3; lia
   . have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have BZO:=b.par (by decide);have b2:=b.second rfl;unfold AIO at b2
     clear * - hn KX ha hi tt AGG dv faz fsz fr BZO b2; lia
 by_cases de4:8*a+20*ρ-8*τ=4
 . rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn KX de4;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - hn KX de4;lia
   subst a
   by_cases hτ0:τ=0
   . subst τ;simp at hy;subst y;lia
   have small:=s.umi (by omega)
   have bound:τ-5*z-2+1<=H:=by clear * - hn KX small ha ht mh dv hτ0 tt hy; lia
   have az:=f.az j.1
   have fee71 (hi:8<=τ):2*τ-(τ-5*z-2)-y-(2*z+1)-t-4<=4*φ:=
    K2 s j d mh (by rw[hy];split<;>omega) (by rw[hy];split<;>omega) pl hi
   clear * - hn KX bound ht ha dv hτ0 hy pl az par tt fee71
   by_cases h4:τ=4
   . subst τ;lia
   have hi:8<=τ:=by lia
   have y1:y=1:=hy.trans (if_pos (by omega))
   rw[max_eq_right (by omega)]
   have even:(τ-5*z-2)%2=0:=by clear * - hn KX az y1;lia
   have fe:=fee71 hi
   clear * - hn KX hi bound pl ha dv y1 even fe tt
   by_cases a0:τ-5*z-2=0
   . have high:12<=τ:=by clear * - hn KX hi dv a0;lia
     lia
   omega
 by_cases de5:8*a+20*ρ-8*τ=8
 . rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn KX de5;lia
   subst ρ;have ea:a=τ-5*z+1:=by clear * - hn KX de5;lia
   have ABc:=s.umi
   subst a;by_cases pos70:0<τ
   . have bd:=ABc pos70
     have AqY:=f.az j.1
     have y1:y=1:=hy.trans (if_pos pos70)
     have bound:τ-5*z+1<=H+1:=by clear * - bd ha mh dv pos70;lia
     clear * - bound ha y1 AqY dv mh pl tt hn pos70
     by_cases h4:τ=4
     .subst τ;lia
     by_cases h8:τ=8
     .subst τ;lia
     have hi:12<=τ:=by lia
     rw[if_neg h8,max_eq_right (by omega)]
     lia
   clear * - ha ht hy pos70 mh hn pl OJ
   have zero:τ=0:=by lia
   subst τ;lia
 by_cases de6:8*a+20*ρ-8*τ=12
 . rw[de6]
   have CxN:=F9f s dv de6
   clear * - hn KX mh pl CxN
   rcases CxN with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   .norm_num;lia
   rw[max_eq_right (by omega)]
   lia
 have Qm:16<=8*a+20*ρ-8*τ:=by clear * - hn KX d de3 de4 de5 de6; lia
 have WW:=s.umi
 clear * - hn KX Qm ha ht mh hy OJ pl tt dv WW
 by_cases hp:τ=0<;>lia
theorem Rj1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=1):
 441041*(a%2)<=448917*(8*a+20*ρ-8*τ)+633122*H-224458*a+336588*y-739105*τ+794391*max 0 (τ-4)+408448*φ-4447079:=by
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
 have AqY:=f.az j.1
 have fe:=K2 s j (by omega) mh (by omega) (by omega) pl (by omega)
 clear * - UJ AqY d yp tt mh pl dv par fe
 by_cases K5:24<=τ
 .lia
 rcases (show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl<;>lia
theorem Rj2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=1) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=448917*(8*a+20*ρ-8*τ)+633122*H-224458*a+336588*y-739105*τ+794391*(if τ=8 then τ else max 0 (τ-4))+408448*φ:=by
 have e76:τ=4→a=4->H=4->ρ=0->y=0→t=4->4<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=AWy.ZI (by unfold uiu ufA;omega)
  have v:=e.second step (by decide)
  norm_num [AT2,ufA,zz,AIO] at v<;>lia
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 have Apr:=s.uuO
 have APy:=s.Ov rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have AB3:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ=0
 . rw[de3]
   by_cases h:12<=τ
   .have MO:=K2 s j d mh yl yh pl (by omega)
    have ah:=(pos (by omega) de3).1
    have zero:=yu (by omega)
    have even:a%2=0:=by have oh:=(pos (by omega) de3).2;lia
    rw[ite_eq_right (by omega),max_eq_right (by omega),even]
    have K7:τ=12→a=2→t=2->18<=φ:=by
     intro e p v
     have ZI:=s.A9G (by omega) (by omega)
     have c:=ZI.one step (by omega)
     unfold ufA at c
     omega
    clear * - MO de3 ah zero h tt ha even dv az pl mh K7
    by_cases Qm:24<=τ
    .lia
    rcases (show τ=12\/τ=16\/τ=20 by clear * - h Qm dv;omega) with rfl|rfl|rfl <;>
     by_cases too:6<=a<;>lia
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;lia
   subst ρ
   have ea:a=τ-5*z:=by clear * - de3;lia
   subst a
   lia
 by_cases de4:8*a+20*ρ-8*τ=4
 . rw[de4]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;lia
   have rr:ρ=2*z+1:=by lia
   clear hz
   subst ρ
   have ea:a=τ-5*z-2:=by clear * - de4;lia
   subst a
   by_cases huge:8<=τ
   .have fe:=K2 s j d mh yl yh pl huge
    have yy:=yu (by omega)
    by_cases eight71:τ=8
    .subst τ;lia
    have K6:12<=τ:=by lia
    rw[ite_eq_right eight71,max_eq_right (by omega)]
    clear * - fe ha mh dv K6 tt yy pl az OJ
    omega
   lia
 by_cases de5:8*a+20*ρ-8*τ=8
 . rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;lia
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;lia
   subst a;grind -ring
 by_cases de6:8*a+20*ρ-8*τ=12
 . rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;lia
   rw [de6] at OJ
   clear * - ea mh yl yh pl dv yu ht ha OJ az tt par Apr de6
   by_cases zero:τ=0
   .subst τ;lia
   have y0:=yu (by omega)
   by_cases AYf:τ=4
   .subst τ;lia
   have ZU:8<=τ:=by clear * - dv ht zero AYf;omega
   have bd:a<=H+3:=by clear * - Apr de6 y0 ZU ha mh;omega
   have AB3:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by split<;>omega
   clear * - y0 ZU bd mh pl AB3
   omega
 have Qm:16<=8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;lia
 clear * - Qm ha ht mh yl yh yu OJ pl tt dv az Apr
 by_cases e:τ=4
 . subst τ;lia
 by_cases hp:τ=0
 . subst τ;lia
 have h8:8<=τ:=by lia
 lia
theorem Rls {h:ℤ} {l:ℕ} (level:h=4) (jl:1<=l/\l<=2) (step:l=1):
 CPR ⟨448917,633122,-224458,336588,-739105,794391,408448⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv AWy
 have hi:=row.nn
 have hm:=row.mn
 have Kw:=row.kind
 subst h;have dw:=dv
 have Ab1:max 0 (τ-4)<=W5 4 τ:=by unfold W5;split_ifs<;>omega
 interval_cases k
 .have c:=Rjy row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=Rjz row dw jl step AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=Rj0 row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=Rj1 row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=Rj2 row dw jl step AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
theorem Rj3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=1):
 441041*(a%2)<=443848*(8*a+20*ρ-8*τ)+670702*H-221486*a+329013*y-737961*τ+796789*max 0 (τ-4)+404224*φ+8990289:=by
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,OJ⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 . rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;lia
   have az:=f.az j.1
   subst a
   have LI:=f.s step
   clear * - tt ha dv pl par mh OJ az ht hy LI
   by_cases zz:τ=0
   . subst τ;lia
   by_cases sm:τ=4
   . subst τ;lia
   have hi:8<=τ:=by lia
   lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 . rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;lia
   subst a;lia
 have Qm:-4<=8*a+20*ρ-8*τ:=by clear * - d de0 de1;lia
 clear * - Qm ha ht mh hy OJ pl; lia
theorem Rj4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=1) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=443848*(8*a+20*ρ-8*τ)+670702*H-221486*a+329013*y-737961*τ+796789*(if τ=8 then τ else max 0 (τ-4))+404224*φ+4494195+0*i:=by
 have e76:τ=4→a=3->H=4->ρ=0->y=1→t=4->4<=φ:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=AWy.ZI (by unfold uiu ufA;omega)
  have v:=e.second step (by decide)
  norm_num [AT2,ufA,zz,AIO] at v<;>lia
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
     subst a;clear * - hn KX ha tt hh pl par hy e76;by_cases z76:z=0 <;> lia
   have hi:8<=τ:=by clear * - hn KX ht dv AGG small;lia
   have b:=s.AJO (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left AGG] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn KX de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - hn KX de1;lia
   subst a
   rcases uuP j with rfl | rfl
   . have faz:=f.az (by decide);have fs:=f.s rfl;have BZO:=b.par (by decide);have K3:=b.C2e rfl
     clear * - hn KX ha hi tt hh dv faz fs BZO K3; lia
   . have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have BZO:=b.par (by decide);have b2:=b.second rfl;unfold AIO at b2
     clear * - hn KX ha hi tt hh dv faz fsz fr BZO b2; lia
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
 clear * - hn KX Qm ha ht mh hy OJ pl; lia
theorem Rj5 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=1):
 441041*(a%2)<=443848*(8*a+20*ρ-8*τ)+670702*H-221486*a+329013*y-737961*τ+796789*(if τ=8 then τ else max 0 (τ-4))+404224*φ+0*i:=by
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
   rcases uuP j with rfl | rfl
   . have faz:=f.az (by decide);have fs:=f.s rfl;have BZO:=b.par (by decide);have K3:=b.C2e rfl
     clear * - hn KX ha hi tt AGG dv faz fs BZO K3; lia
   . have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have BZO:=b.par (by decide);have b2:=b.second rfl;unfold AIO at b2
     clear * - hn KX ha hi tt AGG dv faz fsz fr BZO b2; lia
 by_cases de4:8*a+20*ρ-8*τ=4
 . rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn KX de4;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - hn KX de4;lia
   subst a
   by_cases hτ0:τ=0
   . subst τ;simp at hy;subst y;lia
   have small:=s.umi (by omega)
   have bound:τ-5*z-2+1<=H:=by clear * - hn KX small ha ht mh dv hτ0 tt hy; lia
   have az:=f.az j.1
   have fee71 (hi:8<=τ):2*τ-(τ-5*z-2)-y-(2*z+1)-t-4<=4*φ:=
    K2 s j d mh (by rw[hy];split<;>omega) (by rw[hy];split<;>omega) pl hi
   clear * - hn KX bound ht ha dv hτ0 hy pl az par tt fee71
   by_cases h4:τ=4
   . subst τ;lia
   have hi:8<=τ:=by lia
   have y1:y=1:=hy.trans (if_pos (by omega))
   rw[max_eq_right (by omega)]
   have even:(τ-5*z-2)%2=0:=by clear * - hn KX az y1;lia
   have fe:=fee71 hi
   clear * - hn KX hi bound pl ha dv y1 even fe tt
   by_cases a0:τ-5*z-2=0
   . have high:12<=τ:=by clear * - hn KX hi dv a0;lia
     lia
   omega
 by_cases de5:8*a+20*ρ-8*τ=8
 . rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn KX de5;lia
   subst ρ;have ea:a=τ-5*z+1:=by clear * - hn KX de5;lia
   have ABc:=s.umi
   subst a;by_cases pos70:0<τ
   . have bd:=ABc pos70
     have AqY:=f.az j.1
     have y1:y=1:=hy.trans (if_pos pos70)
     have bound:τ-5*z+1<=H+1:=by clear * - bd ha mh dv pos70;lia
     clear * - bound ha y1 AqY dv mh pl tt hn pos70
     by_cases h4:τ=4
     .subst τ;lia
     by_cases h8:τ=8
     .subst τ;lia
     have hi:12<=τ:=by lia
     rw[if_neg h8,max_eq_right (by omega)]
     lia
   clear * - ha ht hy pos70 mh hn pl OJ
   have zero:τ=0:=by lia
   subst τ;lia
 by_cases de6:8*a+20*ρ-8*τ=12
 . rw[de6]
   have CxN:=F9f s dv de6
   clear * - hn KX mh pl CxN
   rcases CxN with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   .norm_num;lia
   rw[max_eq_right (by omega)]
   lia
 have Qm:16<=8*a+20*ρ-8*τ:=by clear * - hn KX d de3 de4 de5 de6; lia
 have WW:=s.umi
 clear * - hn KX Qm ha ht mh hy OJ pl tt dv WW
 by_cases hp:τ=0<;>lia
theorem Rj6 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=1):
 441041*(a%2)<=443848*(8*a+20*ρ-8*τ)+670702*H-221486*a+329013*y-737961*τ+796789*max 0 (τ-4)+404224*φ-4447079:=by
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
 have AqY:=f.az j.1
 have fe:=K2 s j (by omega) mh (by omega) (by omega) pl (by omega)
 clear * - UJ AqY d yp tt mh pl dv par fe
 by_cases K5:24<=τ
 .lia
 rcases (show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl<;>lia
theorem Rj7 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=1):
 441041*(a%2)<=443848*(8*a+20*ρ-8*τ)+670702*H-221486*a+329013*y-737961*τ+796789*(if τ=8 then τ else max 0 (τ-4))+404224*φ:=by
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 have Apr:=s.uuO
 have APy:=s.Ov rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have AB3:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ=0
 . rw[de3]
   by_cases h:12<=τ
   .have MO:=K2 s j d mh yl yh pl (by omega)
    have ah:=(pos (by omega) de3).1
    have zero:=yu (by omega)
    have even:a%2=0:=by have oh:=(pos (by omega) de3).2;lia
    rw[ite_eq_right (by omega),max_eq_right (by omega),even]
    have K7:τ=12→a=2→t=2->4<=φ:=by
     intro e p v
     have ZI:=s.A9G (by omega) (by omega)
     rcases uuP j with h1|h2
     .have c:=ZI.one h1 (by omega)
      unfold ufA at c
      omega
     .have c:=ZI.two h2
      unfold AT2 ufA AIO at c
      lia
    clear * - MO de3 ah zero h tt ha even dv az pl mh K7
    by_cases Qm:24<=τ
    .lia
    rcases (show τ=12\/τ=16\/τ=20 by clear * - h Qm dv;omega) with rfl|rfl|rfl <;>
     by_cases too:6<=a<;>lia
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;lia
   subst ρ
   have ea:a=τ-5*z:=by clear * - de3;lia
   subst a
   lia
 by_cases de4:8*a+20*ρ-8*τ=4
 . rw[de4]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;lia
   have rr:ρ=2*z+1:=by lia
   clear hz
   subst ρ
   have ea:a=τ-5*z-2:=by clear * - de4;lia
   subst a
   by_cases huge:8<=τ
   .have fe:=K2 s j d mh yl yh pl huge
    have yy:=yu (by omega)
    by_cases eight71:τ=8
    .subst τ;lia
    have K6:12<=τ:=by lia
    rw[ite_eq_right eight71,max_eq_right (by omega)]
    clear * - fe ha mh dv K6 tt yy pl az OJ
    omega
   lia
 by_cases de5:8*a+20*ρ-8*τ=8
 . rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;lia
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;lia
   subst a;grind -ring
 by_cases de6:8*a+20*ρ-8*τ=12
 . rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;lia
   rw [de6] at OJ
   clear * - ea mh yl yh pl dv yu ht ha OJ az tt par
   by_cases z:τ=0
   .subst τ;lia
   have y0:=yu (by omega);subst y
   by_cases AYf:τ=4
   .subst τ;lia
   have ZU:8<=τ:=by lia
   lia
 have Qm:16<=8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;lia
 clear * - Qm ha ht mh yl yh yu OJ pl tt dv az Apr
 by_cases e:τ=4
 . subst τ;lia
 by_cases hp:τ=0
 . subst τ;lia
 have h8:8<=τ:=by lia
 lia
theorem Rlt {h:ℤ} {l:ℕ} (level:h=4) (jl:1<=l/\l<=2) (step:l=1):
 CPR ⟨443848,670702,-221486,329013,-737961,796789,404224⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv AWy
 have hi:=row.nn
 have hm:=row.mn
 have Kw:=row.kind
 subst h;have dw:=dv
 have Ab1:max 0 (τ-4)<=W5 4 τ:=by unfold W5;split_ifs<;>omega
 interval_cases k
 .have c:=Rj3 row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=Rj4 row dw jl step AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=Rj5 row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=Rj6 row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=Rj7 row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
theorem Rj8 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=2) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=439043*(8*a+20*ρ-8*τ)+707177*H-219521*a+318541*y-818095*τ+891054*max 0 (τ-4)+431213*φ+8990289:=by
 have e76:τ=4→a=0->H= -1->ρ=1->y=1→t=0->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=AWy.ZI (by unfold uiu ufA;omega)
  have v:=(e.AHX (by omega)).1 (by decide)
  norm_num [AT2,ufA,zz,AIO] at v<;>lia
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,OJ⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de0:8*a+20*ρ-8*τ= -12
 . rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;lia
   have az:=f.az j.1
   subst a
   clear * - e76 tt ha dv pl par mh OJ az ht hy
   by_cases zz:τ=0
   . subst τ;lia
   by_cases sm:τ=4
   . subst τ;lia
   have hi:8<=τ:=by lia
   lia
 by_cases de1:8*a+20*ρ-8*τ= -8
 . rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;lia
   subst a;lia
 have Qm:-4<=8*a+20*ρ-8*τ:=by clear * - d de0 de1;lia
 clear * - Qm ha ht mh hy OJ pl; lia
theorem Rj9 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=2):
 441041*(a%2)<=439043*(8*a+20*ρ-8*τ)+707177*H-219521*a+318541*y-818095*τ+891054*(if τ=8 then τ else max 0 (τ-4))+431213*φ+4494195+242886*i:=by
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
     subst a;clear * - hn KX ha tt AGG hh dv pl par hy; lia
   have hi:8<=τ:=by clear * - hn KX ht dv AGG small; lia
   have b:=s.AJO (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left AGG] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn KX de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - hn KX de1;lia
   subst a
   rcases uuP j with rfl | rfl
   . have faz:=f.az (by decide);have fs:=f.s rfl;have BZO:=b.par (by decide);have K3:=b.C2e rfl
     clear * - hn KX ha hi tt hh dv faz fs BZO K3; lia
   . have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have BZO:=b.par (by decide);have b2:=b.second rfl;unfold AIO at b2
     clear * - hn KX ha hi tt hh dv faz fsz fr BZO b2; omega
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
 clear * - hn KX Qm ha ht mh hy OJ pl; lia
theorem RkA {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=2):
 441041*(a%2)<=439043*(8*a+20*ρ-8*τ)+707177*H-219521*a+318541*y-818095*τ+891054*(if τ=8 then τ else max 0 (τ-4))+431213*φ+242886*i:=by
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
   rcases uuP j with rfl | rfl
   . have faz:=f.az (by decide);have fs:=f.s rfl;have BZO:=b.par (by decide);have K3:=b.C2e rfl
     clear * - hn KX ha hi tt AGG dv faz fs BZO K3; lia
   . have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have BZO:=b.par (by decide);have b2:=b.second rfl;unfold AIO at b2
     clear * - hn KX ha hi tt AGG dv faz fsz fr BZO b2; lia
 by_cases de4:8*a+20*ρ-8*τ=4
 . rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn KX de4;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - hn KX de4;lia
   subst a
   by_cases hτ0:τ=0
   . subst τ;simp at hy;subst y;lia
   have small:=s.umi (by omega)
   have bound:τ-5*z-2+1<=H:=by clear * - hn KX small ha ht mh dv hτ0 tt hy; lia
   have az:=f.az j.1
   have fee71 (hi:8<=τ):2*τ-(τ-5*z-2)-y-(2*z+1)-t-4<=4*φ:=
    K2 s j d mh (by rw[hy];split<;>omega) (by rw[hy];split<;>omega) pl hi
   have L5:=f.sz (by omega)
   clear * - hn KX bound ht ha dv hτ0 hy pl az par tt fee71 L5
   by_cases h4:τ=4
   . subst τ;lia
   have hi:8<=τ:=by lia
   have y1:y=1:=hy.trans (if_pos (by omega))
   rw[max_eq_right (by omega)]
   have even:(τ-5*z-2)%2=0:=by clear * - hn KX az y1;lia
   have fe:=fee71 hi
   clear * - hn KX hi bound pl ha dv y1 even fe tt L5
   by_cases a0:τ-5*z-2=0
   . have high:12<=τ:=by clear * - hn KX hi dv a0;lia
     lia
   omega
 by_cases de5:8*a+20*ρ-8*τ=8
 . rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn KX de5;lia
   subst ρ;have ea:a=τ-5*z+1:=by clear * - hn KX de5;lia
   have ABc:=s.umi
   subst a;by_cases pos70:0<τ
   . have bd:=ABc pos70
     have AqY:=f.az j.1
     have y1:y=1:=hy.trans (if_pos pos70)
     have bound:τ-5*z+1<=H+1:=by clear * - bd ha mh dv pos70;lia
     clear * - bound ha y1 AqY dv mh pl tt hn pos70
     by_cases h4:τ=4
     .subst τ;lia
     by_cases h8:τ=8
     .subst τ;lia
     have hi:12<=τ:=by lia
     rw[if_neg h8,max_eq_right (by omega)]
     lia
   clear * - ha ht hy pos70 mh hn pl OJ
   have zero:τ=0:=by lia
   subst τ;lia
 by_cases de6:8*a+20*ρ-8*τ=12
 . rw[de6]
   have CxN:=F9f s dv de6
   clear * - hn KX mh pl CxN
   rcases CxN with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   .norm_num;lia
   rw[max_eq_right (by omega)]
   lia
 have Qm:16<=8*a+20*ρ-8*τ:=by clear * - hn KX d de3 de4 de5 de6; lia
 have WW:=s.umi
 clear * - hn KX Qm ha ht mh hy OJ pl tt dv WW
 by_cases hp:τ=0<;>lia
theorem RkB {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=2) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=439043*(8*a+20*ρ-8*τ)+707177*H-219521*a+318541*y-818095*τ+891054*max 0 (τ-4)+431213*φ-4447079:=by
 have LR:a=1→ρ=2→τ=4→y=1→t=2→False:=by
  intro rfl rfl rfl rfl rfl
  have g:=AWy.ZI (by unfold uiu ufA;omega)
  have L9:=(g.AHX (by omega)).1 (by decide)
  norm_num [zz,AIO] at L9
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
   . have nz:=tr he ed;have ng:=LR rfl (OD ed he) he yp;lia
   lia
 by_cases he8:τ=8
 . subst τ;lia
 have UJ:12<=τ:=by lia
 have AqY:=f.az j.1
 have fe:=K2 s j (by omega) mh (by omega) (by omega) pl (by omega)
 clear * - UJ AqY d yp tt mh pl dv par fe
 by_cases K5:24<=τ
 .lia
 rcases (show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl<;>lia
theorem RkC {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=2) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=439043*(8*a+20*ρ-8*τ)+707177*H-219521*a+318541*y-818095*τ+891054*(if τ=8 then τ else max 0 (τ-4))+431213*φ:=by
 have LR:a=0→ρ=2→τ=4→y=0→t=0→False:=by
  intro rfl rfl rfl rfl rfl
  have g:=AWy.ZI (by unfold uiu ufA;omega)
  have L9:=(g.AHX (by omega)).1 (by decide)
  norm_num [zz,AIO] at L9
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 have Apr:=s.uuO
 have APy:=s.Ov rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have AB3:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ=0
 . rw[de3]
   by_cases h:12<=τ
   .have MO:=K2 s j d mh yl yh pl (by omega)
    have ah:=(pos (by omega) de3).1
    have zero:=yu (by omega)
    have even:a%2=0:=by have oh:=(pos (by omega) de3).2;lia
    rw[ite_eq_right (by omega),max_eq_right (by omega),even]
    have K7:τ=12→a=2→t=2->4<=φ:=by
     intro e p v
     have ZI:=s.A9G (by omega) (by omega)
     rcases uuP j with h1|h2
     .have c:=ZI.one h1 (by omega)
      unfold ufA at c
      lia
     .have c:=ZI.two h2
      unfold AT2 ufA AIO at c
      omega
    clear * - MO de3 ah zero h tt ha even dv az pl mh K7
    by_cases Qm:24<=τ
    .lia
    rcases (show τ=12\/τ=16\/τ=20 by clear * - h Qm dv;omega) with rfl|rfl|rfl <;>
     by_cases too:6<=a<;>lia
   have K9:=f.sz (by omega)
   by_cases zero78:τ=0
   . subst τ
     have a0:=ep.2.2.1 de3 rfl
     subst a
     clear * - tt de3 ha yl yh K9 az par mh pl
     norm_num
     omega
   have now:0<τ:=OD zero78 ht
   have y0:=yu now
   have ah:=(pos now de3).1
   subst y
   have A4W:τ=4\/τ=8:=OE h now dv
   rcases A4W with rfl|rfl
   . have Lo:a=4→H=4→False:=by
      intro hi hh
      exact (APy rfl hi (OD de3 hi) hh jl).2 step
     clear * - ha de3 tt az pl K9 ah Lo
     norm_num
     have L8:a=4∨14<=a:=OE ha de3 az
     rcases L8 with rfl|great
     . by_cases e:H=4
       . exact False.elim (Lo rfl e)
       omega
     . omega
   . clear * - ha de3 tt az pl K9 ah
     norm_num
     omega
 by_cases de4:8*a+20*ρ-8*τ=4
 . rw[de4]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;lia
   have rr:ρ=2*z+1:=by lia
   clear hz
   subst ρ
   have ea:a=τ-5*z-2:=by clear * - de4;lia
   subst a
   by_cases huge:8<=τ
   .have fe:=K2 s j d mh yl yh pl huge
    have yy:=yu (by omega)
    by_cases eight71:τ=8
    .subst τ;lia
    have K6:12<=τ:=by lia
    rw[ite_eq_right eight71,max_eq_right (by omega)]
    clear * - fe ha mh dv K6 tt yy pl az OJ
    omega
   lia
 by_cases de5:8*a+20*ρ-8*τ=8
 . rw[de5]
   have K9:=f.sz (by omega)
   by_cases zero78:τ=0
   . subst τ
     clear * - ha pl OJ de5 mh yl yh tt
     norm_num
     omega
   have now:0<τ:=OD zero78 ht
   have y0:=yu now
   subst y
   have ap:a%2=0:=OD az de5
   have Lq:a<=H+2:=by clear * - Apr de5 ha mh now;omega
   rw[ap]
   by_cases tiny78:τ=4
   . subst τ
     have nonzero:a=0→t=0→False:=fun h=>LR h (OD de5 h) rfl rfl
     have L8:a=0∨10<=a:=OE ha de5 ap
     clear * - ha pl Lq mh tt nonzero L8 K9
     norm_num
     rcases L8 with rfl|great
     . by_cases e:t=0
       . exact False.elim (nonzero rfl e)
       omega
     . omega
   have Qm:8<=τ:=OE tiny78 dv now
   clear * - Qm pl ha Lq mh tt K9 ap
   by_cases e:τ=8
   . subst τ;norm_num;omega
   rw[ite_eq_right e,max_eq_right (by omega)]
   omega
 by_cases de6:8*a+20*ρ-8*τ=12
 . rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;lia
   rw [de6] at OJ
   clear * - ea mh yl yh pl dv yu ht ha OJ az tt par
   by_cases z:τ=0
   .subst τ;lia
   have y0:=yu (by omega);subst y
   by_cases AYf:τ=4
   .subst τ;lia
   have ZU:8<=τ:=by lia
   lia
 have Qm:16<=8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;lia
 clear * - Qm ha ht mh yl yh yu OJ pl tt dv az Apr
 by_cases e:τ=4
 . subst τ;lia
 by_cases hp:τ=0
 . subst τ;lia
 have h8:8<=τ:=by lia
 lia
theorem Rlu {h:ℤ} {l:ℕ} (level:h=4) (jl:1<=l/\l<=2) (step:l=2):
 CPR ⟨439043,707177,-219521,318541,-818095,891054,431213⟩ un9 h l:=by
 intro k a H ρ τ y t φ i m row dv AWy
 have hi:=row.nn
 have hm:=row.mn
 have Kw:=row.kind
 subst h;have dw:=dv
 have Ab1:max 0 (τ-4)<=W5 4 τ:=by unfold W5;split_ifs<;>omega
 interval_cases k
 .have c:=Rj8 row dw jl step AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=Rj9 row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=RkA row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=RkB row dw jl step AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=RkC row dw jl step AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[un9,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
private theorem LC {l k:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC k l a H ρ τ y t φ i m) (step:l=2)
 (dy:-12<=8*a+20*ρ-8*τ) (h:-1<=H) (node:y=if 0<τ then 1 else 0)
 (pl:-1<=φ) (Qm:8<=τ):
 2*τ-a-y-ρ-t-4<=4*φ:=by
 have ha:=s.ha
 have tt:=s.ADk
 have hy:y=1:=node.trans (if_pos (by omega))
 have nt:0<=t:=by omega
 have bp:0<=ufA a ρ τ y t:=by
  unfold ufA
  clear * - ha dy tt Qm h hy
  omega
 have MO:=(s.A9G (by omega) Qm).two step
 unfold AT2 AIO at MO
 clear * - MO nt bp pl
 omega
theorem RkD {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=2) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=423788*(8*a+20*ρ-8*τ)+821590*H-211894*a+280239*y-898441*τ+1023416*max 0 (τ-4)+541207*φ+8990289:=by
 have e76:τ=4→a=0->H= -1->ρ=1->y=1→t=0->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=AWy.ZI (by unfold uiu ufA;omega)
  have v:=(e.AHX (by omega)).1 (by decide)
  norm_num [AT2,ufA,zz,AIO] at v<;>lia
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,OJ⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 have K8:=LC s step (by omega) (by omega) hy pl
 have Lg:=f.sz (by omega)
 by_cases ZU:8<=τ
 . have one:y=1:=hy.trans (if_pos (by omega))
   have DP4:=K8 (by omega)
   have L6:=s.uv5 (by decide) (by omega)
   norm_num [ubQ.uhx,ubQ.ufX] at L6
   have L7:a%2<=1:=by omega
   have Kj:τ-4<=max 0 (τ-4):=le_max_right _ _
   rcases L6 with q|q|q<;>
    linarith only [mh,ha,ZU,q,DP4,tt,L7,Kj,one,d]
 have short:τ=0\/τ=4:=OE ZU dv ht
 by_cases de0:8*a+20*ρ-8*τ= -12
 . rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;lia
   have az:=f.az j.1
   subst a
   clear * - e76 tt ha dv pl par mh OJ az ht hy short
   by_cases zz:τ=0
   . subst τ;lia
   by_cases sm:τ=4
   . subst τ;lia
   clear * - dv ht zz sm short
   omega
 by_cases de1:8*a+20*ρ-8*τ= -8
 . rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;lia
   subst a;rcases short with rfl|rfl<;>lia
 have Qm:-4<=8*a+20*ρ-8*τ:=by clear * - d de0 de1;lia
 clear * - Qm ha ht mh hy OJ pl; lia
theorem RkE {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=2):
 441041*(a%2)<=423788*(8*a+20*ρ-8*τ)+821590*H-211894*a+280239*y-898441*τ+1023416*(if τ=8 then τ else max 0 (τ-4))+541207*φ+4494195+0*i:=by
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have KX:=s.one rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 have K8:=LC s step (by omega) (by omega) hy pl
 have Lg:=f.sz (by omega)
 by_cases de1:8*a+20*ρ-8*τ= -8
 . rw[de1]
   obtain ⟨AGG,hh⟩:=pos de1
   by_cases small:τ=4
   . subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn KX de1;lia
     subst ρ;have ea:a=4-5*z-1:=by clear * - hn KX de1;lia
     subst a;clear * - hn KX ha tt AGG hh dv pl par hy; lia
   have hi:8<=τ:=by clear * - hn KX ht dv AGG small; lia
   have b:=s.AJO (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left AGG] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn KX de1;lia
   subst ρ;have ea:a=τ-5*z-1:=by clear * - hn KX de1;lia
   subst a
   rcases uuP j with rfl | rfl
   . have faz:=f.az (by decide);have fs:=f.s rfl;have BZO:=b.par (by decide);have K3:=b.C2e rfl
     clear * - hn KX ha hi tt hh dv faz fs BZO K3; lia
   . have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have BZO:=b.par (by decide);have b2:=b.second rfl;unfold AIO at b2
     clear * - hn KX ha hi tt hh dv faz fsz fr BZO b2; lia
 have dlo: -4<=8*a+20*ρ-8*τ:=OD d de1
 by_cases ZU:12<=τ
 . have one:y=1:=hy.trans (if_pos (by omega))
   have DP4:=K8 (by omega)
   have L6:=s.uv5 (by decide) (by omega)
   norm_num [ubQ.uhx,ubQ.ufX] at L6
   have L7:a%2<=1:=by omega
   have Kj:τ-4<=(if τ=8 then τ else max 0 (τ-4)):=by split<;>omega
   rcases L6 with q|q|q<;>
    linarith only [mh,ha,ZU,q,DP4,tt,L7,Kj,one,dlo]
 have short:τ=0\/τ=4\/τ=8:=OE ZU dv ht
 by_cases de2:8*a+20*ρ-8*τ= -4
 . rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn KX de2;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear * - hn KX de2;lia
   subst a;have f1:=first de2
   have AP9:=s.C6l rfl
   have az:=f.az j.1
   clear * - hn KX ha ht tt mh dv pl hy OJ f1 de2 AP9 az par short
   by_cases small:τ=4
   . subst τ;lia
   by_cases eight:τ=8
   . subst τ;lia
   have zero:τ=0:=OE small eight short
   subst τ;lia
 by_cases de3:8*a+20*ρ-8*τ=0
 . rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn KX de3;lia
   subst ρ;have ea:a=τ-5*z:=by clear * - hn KX de3;lia
   subst a;rcases short with rfl|rfl|rfl<;>lia
 have Qm:4<=8*a+20*ρ-8*τ:=by clear * - hn KX d de1 de2 de3;lia
 clear * - hn KX Qm ha ht mh hy OJ pl; lia
theorem RkF {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=2):
 441041*(a%2)<=423788*(8*a+20*ρ-8*τ)+821590*H-211894*a+280239*y-898441*τ+1023416*(if τ=8 then τ else max 0 (τ-4))+541207*φ+0*i:=by
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,OJ,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have KX:=s.two rfl;have f:=s.fl (jl.trans (by decide))
 obtain ⟨pl,par⟩:=f.pair68 jl
 have K8:=LC s step (by omega) (by omega) hy pl
 have Lg:=f.sz (by omega)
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
   rcases uuP j with rfl | rfl
   . have faz:=f.az (by decide);have fs:=f.s rfl;have BZO:=b.par (by decide);have K3:=b.C2e rfl
     clear * - hn KX ha hi tt AGG dv faz fs BZO K3; lia
   . have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have BZO:=b.par (by decide);have b2:=b.second rfl;unfold AIO at b2
     clear * - hn KX ha hi tt AGG dv faz fsz fr BZO b2; lia
 by_cases de4:8*a+20*ρ-8*τ=4
 . rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - hn KX de4;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - hn KX de4;lia
   subst a
   by_cases hτ0:τ=0
   . subst τ;simp at hy;subst y;lia
   have small:=s.umi (by omega)
   have bound:τ-5*z-2+1<=H:=by clear * - hn KX small ha ht mh dv hτ0 tt hy; lia
   have az:=f.az j.1
   have fee71 (hi:8<=τ):2*τ-(τ-5*z-2)-y-(2*z+1)-t-4<=4*φ:=
    K2 s j d mh (by rw[hy];split<;>omega) (by rw[hy];split<;>omega) pl hi
   have L5:=f.sz (by omega)
   clear * - hn KX bound ht ha dv hτ0 hy pl az par tt fee71 L5
   by_cases h4:τ=4
   . subst τ;lia
   have hi:8<=τ:=by lia
   have y1:y=1:=hy.trans (if_pos (by omega))
   rw[max_eq_right (by omega)]
   have even:(τ-5*z-2)%2=0:=by clear * - hn KX az y1;lia
   have fe:=fee71 hi
   clear * - hn KX hi bound pl ha dv y1 even fe tt L5
   by_cases a0:τ-5*z-2=0
   . have high:12<=τ:=by clear * - hn KX hi dv a0;lia
     lia
   omega
 by_cases de5:8*a+20*ρ-8*τ=8
 . rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - hn KX de5;lia
   subst ρ;have ea:a=τ-5*z+1:=by clear * - hn KX de5;lia
   have ABc:=s.umi
   subst a;by_cases pos70:0<τ
   . have bd:=ABc pos70
     have AqY:=f.az j.1
     have y1:y=1:=hy.trans (if_pos pos70)
     have bound:τ-5*z+1<=H+1:=by clear * - bd ha mh dv pos70;lia
     clear * - bound ha y1 AqY dv mh pl tt hn pos70 K8 Lg
     by_cases h4:τ=4
     .subst τ;lia
     by_cases h8:τ=8
     .subst τ;lia
     have hi:12<=τ:=by clear * - h4 h8 pos70 dv;omega
     rw[if_neg h8,max_eq_right (by omega)]
     have DP4:=K8 (by omega)
     have L7:(τ-5*z+1)%2<=1:=by omega
     linarith only [DP4,tt,y1,bound,hi,mh,L7]
   clear * - ha ht hy pos70 mh hn pl OJ
   have zero:τ=0:=by lia
   subst τ;lia
 by_cases de6:8*a+20*ρ-8*τ=12
 . rw[de6]
   have CxN:=F9f s dv de6
   clear * - hn KX mh pl CxN
   rcases CxN with ⟨rfl,rfl,h⟩|⟨lo,rfl,h⟩
   .norm_num;lia
   rw[max_eq_right (by omega)]
   lia
 have Qm:16<=8*a+20*ρ-8*τ:=by clear * - hn KX d de3 de4 de5 de6; lia
 have WW:=s.umi
 clear * - hn KX Qm ha ht mh hy OJ pl tt dv WW
 by_cases hp:τ=0<;>lia
theorem RkG {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=2) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=423788*(8*a+20*ρ-8*τ)+821590*H-211894*a+280239*y-898441*τ+1023416*max 0 (τ-4)+541207*φ-4447079:=by
 have EXG:τ=4→a=1->H=2->ρ=2->y=1→t=2->False:=by
  intro rfl rfl rfl rfl rfl rfl
  have e:=AWy.ZI (by unfold uiu ufA;omega)
  have v:=(e.AHX (by omega)).1 (by decide)
  norm_num [zz,AIO] at v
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
 have AqY:=f.az j.1
 have fe:=K2 s j (by omega) mh (by omega) (by omega) pl (by omega)
 clear * - UJ AqY d yp tt mh pl dv par fe
 by_cases K5:24<=τ
 .lia
 rcases (show τ=12\/τ=16\/τ=20 by omega) with rfl|rfl|rfl<;>lia
theorem RkH {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:1<=l/\l<=2) (step:l=2) (AWy:AJC l a ρ τ y t φ):
 441041*(a%2)<=423788*(8*a+20*ρ-8*τ)+821590*H-211894*a+280239*y-898441*τ+1023416*(if τ=8 then τ else max 0 (τ-4))+541207*φ:=by
 have j:=jl;have jl:l<=2:=j.2
 have ha:=s.ha;have ht:=s.ht;have tt:=s.ADk;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 have Apr:=s.uuO
 have APy:=s.Ov rfl;have f:=s.fl (jl.trans (by decide))
 have ep:=s.extra rfl;have AB3:=s.deep rfl;have az:=f.az j.1
 obtain ⟨pl,par⟩:=f.pair68 jl
 by_cases de3:8*a+20*ρ-8*τ=0
 . rw[de3]
   by_cases h:12<=τ
   .have MO:=K2 s j d mh yl yh pl (by omega)
    have ah:=(pos (by omega) de3).1
    have zero:=yu (by omega)
    have even:a%2=0:=by have oh:=(pos (by omega) de3).2;lia
    rw[ite_eq_right (by omega),max_eq_right (by omega),even]
    have K7:τ=12→a=2→t=2->4<=φ:=by
     intro e p v
     have ZI:=s.A9G (by omega) (by omega)
     rcases uuP j with h1|h2
     .have c:=ZI.one h1 (by omega)
      unfold ufA at c
      lia
     .have c:=ZI.two h2
      unfold AT2 ufA AIO at c
      omega
    clear * - MO de3 ah zero h tt ha even dv az pl mh K7
    by_cases Qm:24<=τ
    .lia
    rcases (show τ=12\/τ=16\/τ=20 by clear * - h Qm dv;omega) with rfl|rfl|rfl <;>
     by_cases too:6<=a<;>lia
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;lia
   subst ρ
   have ea:a=τ-5*z:=by clear * - de3;lia
   subst a
   lia
 by_cases de4:8*a+20*ρ-8*τ=4
 . rw[de4]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;lia
   have rr:ρ=2*z+1:=by lia
   clear hz
   subst ρ
   have ea:a=τ-5*z-2:=by clear * - de4;lia
   subst a
   by_cases huge:8<=τ
   .have fe:=K2 s j d mh yl yh pl huge
    have yy:=yu (by omega)
    by_cases eight71:τ=8
    .subst τ;lia
    have K6:12<=τ:=by lia
    rw[ite_eq_right eight71,max_eq_right (by omega)]
    clear * - fe ha mh dv K6 tt yy pl az OJ
    omega
   lia
 by_cases de5:8*a+20*ρ-8*τ=8
 . rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;lia
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;lia
   by_cases big76:8<=τ
   . have fe:=K2 s j d mh yl yh pl big76
     have MO:=(s.A9G (by omega) big76).two step
     unfold ufA AT2 AIO at MO
     have yy:=yu (by omega)
     subst a;clear * - fe yy pl dv ht tt ha mh OJ az big76 MO
     by_cases hi:24<=τ
     .clear MO;omega
     rcases (show τ=8\/τ=12\/τ=16\/τ=20 by clear * - big76 hi dv;omega) with rfl|rfl|rfl|rfl <;> lia
   have LL:τ=4→a=0->H=0->z=1->y=0→t=0->False:=by
    intro rfl rfl rfl rfl rfl rfl
    have e:=AWy.ZI (by unfold uiu ufA;omega)
    have KG:=(e.AHX (by omega)).1 (by decide)
    norm_num [zz,AIO] at KG
   clear * - big76 dv ht ha mh yl yh pl tt az yu ea LL OJ
   by_cases EsN:τ=4
   . by_contra! bad76
     refine LL EsN ?_ ?_ ?_ ?_ ?_<;>clear LL<;>lia
   lia
 by_cases de6:8*a+20*ρ-8*τ=12
 . rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;lia
   have rr:ρ=2*z+1:=by lia
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;lia
   rw [de6] at OJ
   clear * - s d j ea mh yl yh pl dv yu ht ha OJ az tt par
   by_cases z:τ=0
   .subst τ;lia
   have y0:=yu (by omega);subst y
   by_cases AYf:τ=4
   .subst τ;lia
   have ZU:8<=τ:=by lia
   have fe:=K2 s j d mh yl (by omega) pl ZU
   lia
 have Qm:16<=8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;lia
 clear * - Qm ha ht mh yl yh yu OJ pl tt dv az Apr
 by_cases e:τ=4
 . subst τ;lia
 by_cases hp:τ=0
 . subst τ;lia
 have h8:8<=τ:=by lia
 lia
theorem Rlv {h:ℤ} {l:ℕ} (level:h=4) (jl:1<=l/\l<=2) (step:l=2):
 CPR ⟨423788,821590,-211894,280239,-898441,1023416,541207⟩ upR h l:=by
 intro k a H ρ τ y t φ i m row dv AWy
 have hi:=row.nn
 have hm:=row.mn
 have Kw:=row.kind
 subst h;have dw:=dv
 have Ab1:max 0 (τ-4)<=W5 4 τ:=by unfold W5;split_ifs<;>omega
 interval_cases k
 .have c:=RkD row dw jl step AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=RkE row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=RkF row dw jl step;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=RkG row dw jl step AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
 .have c:=RkH row dw jl step AWy;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)<=1);simp[upR,SK.pen,SK.node,lK.eval];unfold W5 at*;omega
theorem SXS {W A R H Ws S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Ws S U C B)
 (AcM:∀ (p:lK) (r:SK),CPR p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:1<=l/\l<=2) (infty:3*A+8*R+S-8*U<=3*W-8):
 SK.RA un9 4330437 W n0 n1 v den E i m:=by
 rcases uuP jl with step|step
 . have data:=AcM _ _ (Rls level jl step)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold SK.RA;simp only[SK.total,lK.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 . have data:=AcM _ _ (Rlu level jl step)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold SK.RA;simp only[SK.total,lK.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
theorem SXT {W A R H Ws S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Ws S U C B)
 (AcM:∀ (p:lK) (r:SK),CPR p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:1<=l/\l<=2) (infty:3*A+8*R+S-8*U<=3*W-8):
 SK.RA upR 4288743 W n0 n1 v den E i m:=by
 rcases uuP jl with step|step
 . have data:=AcM _ _ (Rlt level jl step)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold SK.RA;simp only[SK.total,lK.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
 . have data:=AcM _ _ (Rlv level jl step)
   obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
   unfold SK.RA;simp only[SK.total,lK.eval] at data
   linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
theorem O2q {W A R H Ws S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Ws S U C B)
 (AcM:∀ (p:lK) (r:SK),CPR p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:1<=l/\l<=2) (infty:3*A+8*R+S-8*U<=3*W-8):
 C6t W n0 n1 v den E i m:=by
 exact C6t.pair (SXS b AcM level jl infty) (SXT b AcM level jl infty)
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end ProofsBetaLocal10bStep63
