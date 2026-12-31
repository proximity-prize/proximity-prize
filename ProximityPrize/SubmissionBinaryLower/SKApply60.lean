import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.TDich60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
open Polynomial ubQ ufC
set_option maxHeartbeats 2500000
set_option maxRecDepth 4500
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
private theorem uDjX(d:Hasse F)(s:Coeff F)(J e P Q u z:F)
  (he:e*u=J)(hp:P*z=Q)(hg:g s u=u*z) :
  let A:=e*d.d1 J+J*d.d1 e
  let B:=e*d.d2 J+J*d.d2 e
  let W:=P*d.d1 Q+Q*d.d1 P
  let T:=P*d.d2 Q+Q*d.d2 P
  A^3*g2 s u*P^3 =
   e^3*(A*(T*J*P+W*(d.d1 J*P+J*d.d1 P))+B*W*J*P):=by
 intro A B W T
 have c:=(uATT s u d J e he).2.1
 rw[hg,d.m1,d.m2] at c
 have d2u:e^3*d.d2 u=e*B+d.d1 e*A:=(uzI d J e u he).2.1
 have d1u:e^2*d.d1 u=A:=(uzI d J e u he).1
 have k:A^3*g2 s u=e^3*(J*A*d.d2 z+(A*d.d1 J+J*B)*d.d1 z):=by
  change A^3*g2 s u=A*e^4*_+e^3*(e*B+d.d1 e*A)*_ at c
  rw[c,<- he]
  have a:A=e*d.d1 (e*u)+e*u*d.d1 e:=by unfold A;rw[<-he]
  linear_combination e*A*z*d2u+(e*(e*B+d.d1 e*A)*z+e^2*A*d.d1 z)*d1u +
   e^2*A*d.d1 z*a+CharTwo.two_eq_zero (R:=F)*(e*A*(e*B+d.d1 e*A)*z+e^3*A*u*d.d1 e*d.d1 z)
 have d1z:P^2*d.d1 z=W:=(uzI d Q P z hp).1
 have d2z:P^3*d.d2 z=P*T+d.d1 P*W:=(uzI d Q P z hp).2.1
 rw[k]
 linear_combination e^3*J*A*d2z+e^3*(A*d.d1 J+J*B)*P*d1z
omit [CharP F 2] in
private theorem uBB7{p:Place F}{u v w:F}{m:ℤ}(hu:u≠0)(us:p.ord u=1)
  (h:p.lb (v^8+u^4*w^8) m)(lo:-4 < m):p.lb (v^8+u^4*w^8) 0:=by
 obtain⟨v0,w0⟩:=(p.u1s u hu (Or.inl us) v w m).2 h
 have hv:=improve p (b:=0) v0 (by omega)
 have hw:=improve p (b:=0) w0 (by omega)
 exact hv.add (((p.power_lb hu 4).mul hw).weaken (by omega))
private theorem five60(p:Place F)(s:Coeff F)(u:F){f:F}(hu:u≠0)
  (us:p.ord u=1)(fn:f≠0)(fp:f+1≠0)(hf:g s u=u/f)(b:p.ord f=5)
  (alt0:alt s u=0)(raw0:raw s u=0)(gn:g2 s u≠0):0<=p.ord (g2 s u):=by
 have hg:g s u≠0:=hf.symm ▸ div_ne_zero hu fn
 have go:p.ord (g s u)=-4:=by rw[hf,p.div hu fn,us,b];norm_num
 have z1:p.lb u 1:=Or.inr us.ge
 have tw:t2 s u 1≠0:=div_ne_zero (mul_ne_zero (pow_ne_zero 3 one_ne_zero) gn) hg
 have h:=((uBGI p s u hu us hg one_ne_zero (one_zero p) fn fp hf alt0 tw).2.2 rfl).2.1 b
 rw[t2,one_pow,one_mul,p.div gn hg,go] at h
 have lo:p.lb (g2 s u) (-3):=Or.inr (by omega)
 obtain⟨a₀,b₀,c₀,d₀,_⟩:=p.uqY s u hu (Or.inl us) (-4) (Or.inr go.ge)
 have l:p.lb (lowPart s u+u) 0:=by
  have av:=improve p (b:=0) a₀ (by omega)
  have bv:=improve p (b:=0) b₀ (by omega)
  have cv:=improve p (b:=0) c₀ (by omega)
  have dv:=improve p (b:=0) d₀ (by omega)
  exact(((av.add ((z1.mul bv).weaken (by omega))).add
   (((p.power_lb hu 2).mul cv).weaken (by omega))).add
    (((p.power_lb hu 3).mul dv).weaken (by omega))).add (z1.weaken (by omega))
 have ld:p.lb (c3 s u) (-3):=by
  by_cases n:c3 s u=0
  ·exact Or.inl n
  have ll:=lo.mul l
  have eq:g2 s u*(lowPart s u+u)=u^4*(c3 s u)^2:=by
   unfold raw at raw0
   exact(eq_neg_of_add_eq_zero_right raw0).trans (CharTwo.neg_eq _)
  rw[eq] at ll
  have v:=ll.resolve_left (mul_ne_zero (pow_ne_zero 4 hu) (pow_ne_zero 2 n))
  rw[p.mul (pow_ne_zero 4 hu) (pow_ne_zero 2 n),p.pow hu,p.pow n,us] at v
  right;omega
 have ud:=z1.mul (uBB7 (v:=s.d) (w:=s.j) hu us ld (by omega))
 have lc:=lo.add (ud.weaken (by omega))
 have eq:g2 s u+u*c3 s u=c2 s u:=by
  unfold g2
  linear_combination CharTwo.two_eq_zero (R:=F)*(u*c3 s u)
 change p.lb (g2 s u+u*c3 s u) (-3) at lc
 rw[eq] at lc
 exact((uBB7 (v:=s.c) (w:=s.i) hu us lc (by omega)).add
  (ud.weaken (by omega))).resolve_left gn
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
def Flat60(J e:F[X])(f:E):Prop :=
 ∃ s:Coeff E,g s (φ J/φ e)=(φ J/φ e)/f /\
  raw s (φ J/φ e)=0/\alt s (φ J/φ e)=0
theorem earn60[PerfectRing F 2]{J e:F[X]}(jn:J≠0)(en:e≠0)
  {f:E}(fn:f≠0)(fp:f+1≠0)(hf:Flat60 J e f)
  (nr:hasseR J e (ratModel f).num (ratModel f).denom≠0)
  (x:F)(jx:(J.rootMultiplicity x:ℤ)=1)(ex:(e.rootMultiplicity x:ℤ)=0)
  (b:ord x f=5):4<=ord x (hasseR J e (ratModel f).num (ratModel f).denom)-|ord x f|:=by
 obtain⟨d,N⟩:=us7 F
 obtain⟨s,hg,raw0,alt0⟩:=hf
 let P:=(ratModel f).num
 let Q:=(ratModel f).denom
 let u:=φ J/φ e
 let p:=finite x
 have eq:f=φ P/φ Q:=by
  apply ratModel.injective
  rw[map_div₀,AlgEquiv.commutes,AlgEquiv.commutes]
  exact(ratModel f).num_div_denom.symm
 obtain⟨np,nq,_,ho,_⟩:=utr f fn
 have nz (w:F[X])(n:w≠0):φ w≠0 :=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr n
 have ne:=nz _ en
 have nj:=nz _ jn
 have pn:=nz P np
 have un:=div_ne_zero nj ne
 have ht:=uDjX d s (φ J) (φ e) (φ P) (φ Q) u (φ Q/φ P) (mul_div_cancel₀ _ ne)
   (mul_div_cancel₀ _ pn) (by rw[hg,eq,div_eq_mul_inv _ (_/_),inv_div])
 dsimp only at ht
 let A:=(J*e).derivative
 have iden:(φ A)^3*g2 s u*(φ P)^3=(φ e)^3*φ (hasseRNum J e P Q):=by
  rw[N.Wronskian J e,N.Wronskian Q P] at ht
  simp only[N.map1,N.map2,hasseDeriv_one] at ht
  unfold A hasseRNum hasseD hasseW hasseT
  rw[mul_comm P Q]
  simp only[hasseDeriv_one,derivative_mul,map_add,map_mul] at ht ⊢
  convert ht using 1<;>ring
 have nn:=nz _ ((uw1 J e P Q jn np).mp nr)
 have nzprod:=mul_ne_zero (pow_ne_zero 3 ne) nn
 rw[<- iden] at nzprod
 have w:=(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp nzprod).1)
 have us:p.ord u=1:=by rw[show u=φ J/φ e from rfl,p.div nj ne];change ord x (φ J) -ord x (φ e)=1;rw[ord_algebraMap,ord_algebraMap,jx,ex,sub_zero]
 have gain:=five60 p s u un us fn fp hg b alt0 raw0 w.2
 have step:=congrArg p.ord iden
 have an:φ A≠0:=fun h=>w.1 (by rw[h,zero_pow (by decide:3≠0)])
 rw[p.mul (mul_ne_zero w.1 w.2) (pow_ne_zero 3 pn),p.mul w.1 w.2,p.pow an,p.pow pn,
  p.mul (pow_ne_zero 3 ne) nn,p.pow ne] at step
 have ep (z:F[X]):p.ord (φ z)=(z.rootMultiplicity x:ℤ):=ord_algebraMap x z
 rw[ep,ep,ep,ex] at step
 rw[b,abs_of_pos (by decide:(0:ℤ)<5)]
 change 4<=p.ord (φ (hasseRNum J e P Q)/(φ J*φ P))-5
 rw[p.div nn (mul_ne_zero nj pn),p.mul nj pn,ep J,ep P,jx]
 have hx:=ho x
 rw[b] at hx
 change 5=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ) at hx
 omega
end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
namespace ProximityPrize.SubmissionBinaryLower.ube
section
set_option maxHeartbeats 4300000
set_option maxRecDepth 5300
variable {K r w e v i a H G c L U V:ℤ}
def payBase80(K r w G e c L U v i:ℤ) :=
 9440*K+12160*r-6080*e-6080*w-7060*G+1408*L+26880*i-25600*v+2440*c+476*U
def part60(G H c:ℤ):=G=H\/(2*H<=G/\2*G<=3*c/\2*H<=c/\G<=c+H)
theorem Point6435.zBase80(q:Point6435 K r w e v i a H 0 c L U)
  (so:4*v-3*i<=2*K-w)(hw:w<=r+i)(hn:w<0-> -w<=K)
  (hh:v=1->2<=r/\w<=0/\(w<0->1-w<=K))
  (gz:4*(K-r+w) <=-H\/H<=4*(K-r+w)\/0<=L/\0<=U) :
  0<=payBase80 K r w 0 e c L U v i:=by
 unfold payBase80
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=q
 omega
theorem Point6435.fBase80(q:Point6435 K r w e v i a H G c L U)(d:16∣H)
  (so:4*v-3*i<=2*K-w)(cc:part60 G H c)(hw:w<=r)(g:2*G-i<=r\/2*G+a<=w+r) :
  0<=payBase80 K r w G e c L U v i:=by
 have hh:=q.hH
 have ge:H<=G:=by unfold part60 at cc;omega
 have gr:G<=r:=by have:=q.hv;have:=q.ha;omega
 unfold payBase80
 linarith only[so,hw,hh,ge,gr,q.hL,q.hX,q.he.2,q.hi,q.hv.2,q.hc]
theorem Point6435.nBase80(q:Point6435 K r w e v i a H G c L U)(d:16∣H)
  (so:4*v-3*i<=2*K-w)(cc:part60 G H c)(kw:K=r-w)
  (win:4*(a+2*G-w-r)<=V\/4*G-2*(r+i)<=V)(vn:V-H<=L)(vt:V-2*H<=U)
  (case1:V=H\/V=3*H\/5*H<=V\/V<=L)(case2:V<=3*H\/(4*H<=V/\3*H<=U)) :
  0<=payBase80 K r w G e c L U v i:=by
 have hh:=q.hH
 have hi:=q.hi
 have he:=q.he.2
 have hv:=q.hv
 have hr:=q.hr
 have ha:=q.ha
 have hc:=q.hc
 have upper:3*w<=2*r+3*i-4*v:=by linarith only[kw,so]
 have ge:H<=G:=by unfold part60 at cc;omega
 unfold payBase80
 rcases win with first|second
 ·linarith only[first,vn,vt,q.hL,q.hX,kw,upper,ge,hi,hh,he,hv,hr,ha,hc]
 rcases cc with eq|big
 ·by_cases zz:V<=3*H
  ·linarith only[second,vn,vt,kw,upper,eq,hi,hh,he,hv,hr,hc,zz]
  obtain⟨xl1,xl⟩:=case2.resolve_left zz
  have ll:4*H<=L:=by omega
  have re:e<=r:=by have:=q.hp;have:=q.he;omega
  have rv:v<=r:=by have:=q.hv1;omega
  linarith only[ll,xl,kw,upper,eq,hi,hr,hc,re,rv]
 ·linarith only[big.1,big.2.1,second,vn,vt,kw,upper,hi,hh,he,hv,hr]
theorem Point6435.mBase80(q:Point6435 K r w e v i a H G c L U)(d:16∣H)
  (so:4*v-3*i<=2*K-w)(cc:part60 G H c)(hw:w=2*G+a-r)(w2:w<=2*r+i-4*v)
  (w5:5*w<=4*G+4*r-2*e+5*i+2)
  (q1:G=H->4*(K-r+w)<=3*H\/(4*(K-r+w)=4*H/\0<=L/\-H<=U) \/
   (4*(K-r+w)=5*H/\4*H<=U)\/7*H<=4*(K-r+w)) :
  0<=payBase80 K r w G e c L U v i:=by
 let D:=2*K-w+3*i-4*v
 have ds:0<=D:=by unfold D;linarith only[so]
 have pp:(D-e+a-i)%2=0:=by have:=q.hp;unfold D;clear*-this hw;omega
 have hh:=q.hH
 have hi:=q.hi
 have he:=q.he
 have hv:=q.hv
 have hr:=q.hr
 have ha:=q.ha
 have hc:=q.hc
 have hv1:=q.hv1
 have hl:=q.hL
 have hu:=q.hX
 have va:v<=a:=by omega
 have hd:D=2*K-w+3*i-4*v:=rfl
 unfold payBase80
 rcases cc with eq|⟨gg,g2,cc,_⟩
 ·rcases q1 eq with sm|⟨four,ll,uu⟩|⟨five,xx⟩|big
  ·let W:=10*r-9*H-6*a+6*i-8*v
   have ws:2*D<=W:=by unfold W;linarith only[sm,hw,hd,eq]
   have cut:1520*e<=7*H+1688*a+1152*i+1024*v+338*W+1180*D:=by
    have hW:W=10*r-9*H-6*a+6*i-8*v:=rfl
    clear*-ds pp hh hi he hv ha va ws hW d
    clear_value D W
    by_cases az:a=0
    ·by_cases ix:i=1
     ·by_cases wz:W=0
      ·have h64:64<=H:=by omega
       omega
      omega
     omega
    omega
   unfold W at cut
   linarith only[eq,hw,hd,hl,hu,hc,cut]
  ·linarith only[eq,hw,four,ll,uu,hh,ha,he.2,hi,hv.1,hc,so]
  ·have cut:1520*e<=45*H+1688*a+1152*i+1024*v+1856*D:=by
    clear*-ds pp hh hi he hv ha
    clear_value D
    by_cases az:a=0<;>omega
   linarith only[eq,hw,hd,five,xx,hl,hc,cut]
  ·by_cases vv:v=0
   ·linarith only[eq,hw,w5,big,hh,hc,hi,ha,he.1,vv,hl,hu]
   have v1:v=1:=by omega
   linarith only[eq,hw,w2,big,hh,hc,hi,he.2,v1,(hv1 v1).1,hl,hu]
 ·have paid:456*e<=338*(3*r-2*G)-102*a+954*i-504*v+15*H:=by
   have yy:a-i+4*v<=3*r-2*G:=by linarith only[hw,w2]
   have py:(3*r-2*G-e)%2=0:=by have:=q.hp;omega
   generalize 3*r-2*G=y at py yy ⊢
   clear*-hh hi he hv ha yy py
   by_cases az:a=0<;>by_cases ix:i=0<;>omega
  linarith only[paid,hw,so,cc,g2,hl,hu,hh]
def pay60(K r w G e c L U v i:ℤ) :=
 10720*K+14000*r-6080*e-7120*w-7940*G+1568*L+29200*i-29360*v+2920*c+556*U
theorem combine80(old:0<=payBase80 K r w G e c L U v i)
 (bonus:0<=16*K+23*r-13*w-11*G+6*c+2*L+U-47*v+29*i):
 0<=pay60 K r w G e c L U v i:=by
 unfold payBase80 at old
 unfold pay60
 linarith only[old,bonus]
theorem Point6435.zt60(q:Point6435 K r w e v i a H 0 c L U)
  (so:4*v-3*i<=2*K-w)(hw:w<=r+i)(hn:w<0-> -w<=K)
  (hh:v=1->2<=r/\w<=0/\(w<0->1-w<=K))
  (gz:4*(K-r+w) <=-H\/H<=4*(K-r+w)\/0<=L/\0<=U) :
  0<=pay60 K r w 0 e c L U v i:=by
 apply combine80 (q.zBase80 so hw hn hh gz)
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=q
 rcases gz with gz|gz|gz
 all_goals by_cases vv:v=1<;>by_cases ii:i=0<;>omega
theorem Point6435.ft60(q:Point6435 K r w e v i a H G c L U)(d:16∣H)
  (so:4*v-3*i<=2*K-w)(cc:part60 G H c)(hw:w<=r)(g:2*G-i<=r\/2*G+a<=w+r) :
  0<=pay60 K r w G e c L U v i:=by
 apply combine80 (q.fBase80 d so cc hw g)
 have hh:=q.hH
 have ge:H<=G:=by unfold part60 at cc;omega
 have gr:G<=r:=by have:=q.hv;have:=q.ha;omega
 linarith only[so,hw,ge,gr,q.hL,q.hX,q.hH,q.hi,q.hv.2,q.hc]
theorem Point6435.nt60(q:Point6435 K r w e v i a H G c L U)(d:16∣H)
  (so:4*v-3*i<=2*K-w)(cc:part60 G H c)(kw:K=r-w)
  (win:4*(a+2*G-w-r)<=V\/4*G-2*(r+i)<=V)(vn:V-H<=L)(vt:V-2*H<=U)
  (case1:V=H\/V=3*H\/5*H<=V\/V<=L)(case2:V<=3*H\/(4*H<=V/\3*H<=U)) :
  0<=pay60 K r w G e c L U v i:=by
 apply combine80 (q.nBase80 d so cc kw win vn vt case1 case2)
 have hh:=q.hH;have hi:=q.hi;have hv:=q.hv;have hr:=q.hr;have ha:=q.ha;have hc:=q.hc
 have upper:3*w<=2*r+3*i-4*v:=by linarith only[kw,so]
 have ge:H<=G:=by unfold part60 at cc;omega
 rcases win with first|second
 ·linarith only[first,vn,vt,q.hL,q.hX,kw,upper,ge,hi,hh,hv,hr,ha,hc]
 rcases cc with eq|big
 ·by_cases zz:V<=3*H
  ·linarith only[second,vn,vt,kw,upper,eq,hi,hh,hv,hr,hc,zz]
  obtain⟨xl1,xl⟩:=case2.resolve_left zz
  have ll:4*H<=L:=by omega
  have rv:v<=r:=by have:=q.hv1;omega
  linarith only[ll,xl,kw,upper,eq,hi,hr,hc,rv]
 ·linarith only[big.1,big.2.1,second,vn,vt,kw,upper,hi,hh,hv,hr]
theorem Point6435.mt60(q:Point6435 K r w e v i a H G c L U)(d:16∣H)
  (so:4*v-3*i<=2*K-w)(cc:part60 G H c)(hw:w=2*G+a-r)(w2:w<=2*r+i-4*v)
  (w5:5*w<=4*G+4*r-2*e+5*i+2)
  (q1:G=H->4*(K-r+w)<=3*H\/(4*(K-r+w)=4*H/\0<=L/\-H<=U) \/
   (4*(K-r+w)=5*H/\4*H<=U)\/7*H<=4*(K-r+w)) :
  0<=pay60 K r w G e c L U v i:=by
 apply combine80 (q.mBase80 d so cc hw w2 w5 q1)
 have hh:=q.hH;have hi:=q.hi;have he:=q.he;have hv:=q.hv;have hr:=q.hr
 have ha:=q.ha;have hc:=q.hc;have hv1:=q.hv1;have hl:=q.hL;have hu:=q.hX;have hp:=q.hp
 have va:v<=a:=by omega
 have hs:=q.hs;have hK:=q.hK;have he1:=q.he1
 clear q hv1
 rcases cc with eq|⟨gg,g2,cc,_⟩
 ·rcases q1 eq with sm|⟨four,ll,uu⟩|⟨five,xx⟩|big
  ·clear q1;by_cases vv:v=1<;>by_cases ii:i=0<;>first | linarith | lia
  ·clear q1;by_cases vv:v=1<;>by_cases ii:i=0<;>first | linarith | lia
  ·have tight:7*H+6*a+8*v<=10*r+6*i:=by linarith only[five,eq,so,hw]
   rcases(show 32<=H\/H=16 by omega) with wide|narrow
   ·linarith only[wide,five,eq,xx,tight,hv,ha,hc,hl,hw]
   by_cases az:a=0
   ·have r11:11<=r:=by omega
    have zv:v=0:=by omega
    linarith only[five,eq,xx,tight,hv,hi,hc,hl,hw,az,r11,zv,narrow]
   have ap:1<=a:=by omega
   linarith only[narrow,five,eq,xx,tight,hv,ap,hc,hl,hw]
  ·clear q1;by_cases vv:v=1<;>by_cases ii:i=0<;>first | linarith | lia
 ·clear q1;first | linarith | omega
end
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
theorem uBTx{kind:TerminalSiteKind}{n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)(j:ℕ)(hj:4<=j)
  (b Λ h c bc:ℤ)(bc0:0<=bc)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.resultantDirection):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G/H=1->b≠6)->(G=H->b=5->4<=h) ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h)) ->
  0<=pay60 K r w G e c Λ (H*h) v δ:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 no five hnear
 obtain⟨hH,h16,_,_⟩:=H_properties j hj
 obtain⟨hc0,hGcase,hG2⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 obtain⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩:=uod pr
 have he:e=0\/e=1:=pr.second_source_simple
 have hi':0<=δ:=by clear*-hi;omega
 have hz:0<=n.secondDenominator:=pr.second_denominator_nonneg
 have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have hr0:0<=r:=by
  by_cases h:n.secondNumerator=0
  ·exact(ul6 pr h).2.1
  have hgp:0<n.secondNumerator:=by have:=pr.second_numerator_nonneg;clear*-this h;omega
  by_cases hd:n.secondNumerator<=n.crossPolynomial
  ·have:=(unb pr hgp hd).2.1
   clear*-this hgp hi;omega
  exact(ukb pr hgp (lt_of_not_ge hd)).2.2.1
 have hv':v+δ<=1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1;clear*-this h;omega
  clear*-h hv hi;omega
 have q:Point6435 K r w e v δ n.leading H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear*-he;omega,hi',by clear*-hv hv';omega,hr0,pr.leading_nonneg,hK,hs,
   fun h=>⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h=>by
    rcases he with h'|h'
    ·rw[h'];exact hr0
    rw[h'];exact he1 h h',
   by unfold r e;clear*-hj;omega⟩
 have so':4*v-3*δ<=2*K-w:=by
  unfold v δ K w
  linarith only[so,pr.S_eq,pr.det_eq,bc0]
 rcases hGcase with h0|hg
 ·obtain⟨_,_,_,hw,hn,hv3⟩:=ul6 pr h0
  rw[h0] at q ⊢
  refine q.zt60 so' hw hn hv3 ?_
  obtain⟨z,hz'⟩:=hzdiv
  have ht:H*(b-4*z)=4*(K-r+w):=by linarith only[hb,hz']
  rcases lt_trichotomy (b-4*z) 0 with lo|eq|hi
  ·left;nlinarith only[hH,lo,ht]
  ·right;right
   have hd:4∣b:=⟨z,by omega⟩
   exact⟨hL0 (by omega),mul_nonneg (by omega) (hh0 h0 hd)⟩
  ·right;left;nlinarith only[hH,hi,ht]
 have gp:0<G:=by clear*-hH hg;omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear*-h gp<;>omega
 have hgh:H<=G:=by clear*-hH hg;omega
 have hm:=upk hH hGdiv hc hgh
 have cc:part60 G H c:=by
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by omega
   nlinarith only[hc,hH,m0]
  unfold part60
  clear*-hm ch hH
  rcases hm with h|h|h|h<;>omega
 have far:w<=r->(2*G-δ<=r\/2*G+n.leading<=w+r)->0<=pay60 K r w G e c Λ (H*h) v δ:=
  fun hw ca=>q.ft60 h16 so' cc hw ca
 by_cases hcG:n.secondNumerator<=n.crossPolynomial
 ·obtain⟨_,h2g,hw⟩:=unb pr gp hcG
  exact far hw (Or.inl h2g)
 obtain⟨_,hθ,_,hLs,hv3⟩:=ukb pr gp (lt_of_not_ge hcG)
 by_cases hLf:0<n.leading+2*G-w-r
 ·obtain⟨hb0,ν,hν,hMin,hΛ,hx,hx4⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have hwit:4*(n.leading+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=pr.uiX
   rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[pr.uiX,pr.first_denominator_nonneg,hr,hMin]
  apply q.nt60 h16 so' cc hkw hwit
  ·have r2:ν%2<=1:=by omega
   nlinarith only[hH,hΛ,r2]
  ·nlinarith only[hH,hx]
  ·by_cases heven:ν%2=0
   ·right;right;right;rw[heven,sub_zero] at hΛ;exact hΛ
   have hc:ν=1\/ν=3\/5<=ν:=by omega
   rcases hc with he|he|he
   ·left;rw[he,mul_one]
   ·right;left;rw[he,mul_comm]
   ·right;right;left;nlinarith only[hH,he]
  ·obtain h|h:=lt_or_ge ν 4
   ·left;nlinarith only[hH,h]
   right;constructor<;>nlinarith only[hH,h,hx4 h]
 by_cases hw:w<=r
 ·exact far hw (Or.inr (by clear*-hLf;omega))
 obtain⟨_,_,_,_,hcase⟩:=uwK pr (by clear*-hH hgh;omega) (lt_of_not_ge hw)
 rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|bad
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  refine q.mt60 h16 so' cc hwr h2r h5 ?_
  intro eq
  have m:G/H=1:=by rw[eq];exact Int.ediv_self (by omega)
  have parts:b<=3\/b=4\/b=5\/7<=b:=by have:=no m;omega
  rcases parts with lt|eq4|eq5|ge
  ·left;nlinarith only[ht,lt,hH]
  ·have hb4:=hh4 (by rw[eq4])
   exact .inr (.inl ⟨by linarith only[ht,congrArg (H*·) eq4],hL0 (by rw[eq4];decide),by nlinarith only[hH,hb4]⟩)
  ·exact .inr (.inr (.inl ⟨by linarith only[ht,congrArg (H*·) eq5],by nlinarith only[hH,five eq eq5]⟩))
  ·right;right;right;nlinarith only[ht,hH,ge]
 exact False.elim (hLf bad.2.2.2.2.2.1)
