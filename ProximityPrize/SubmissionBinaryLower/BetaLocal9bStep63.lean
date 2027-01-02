import ProximityPrize.SubmissionBinaryLower.Beta9bOne69
import ProximityPrize.SubmissionBinaryLower.BetaTapeOne70
import ProximityPrize.SubmissionBinaryLower.BetaTapeSecond70
import ProximityPrize.SubmissionBinaryLower.BetaUniformSecond69
import ProximityPrize.SubmissionBinaryLower.PointExtension68
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
section ProofsBetaLocal9bStep63
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem jR7{W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ}{l:ℕ}
 (b:Pl W A R H Y₀ S U C B)
 (invoice:∀ (p:KP)(r:tK),aSs p r h l->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4)(jl:1<=l/\l<=2)(infty:A+4*R<=W-4):
 a9z W n0 n1 v den E i m:=by
 rcases(show l=1\/l=2 by omega) with h₁|h₂
 ·exact jar b invoice level h₁ infty
 exact jas b invoice level h₂ infty
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
end ProofsBetaLocal9bStep63
section ProofsBetaLocal2Step63
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
set_option maxHeartbeats 3000000
theorem mar{W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ}{l j:ℕ}
 (b:Pl W A R H Y₀ S U C B)
 (invoice:∀ (p:KP)(r:tK),dgR p r h l j->
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=1\/h=2)(jl:l=5):
 tK.paid ulU 3997610 W n0 n1 v den E i m:=by
 subst l
 obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold tK.paid
 rcases level with rfl|rfl
 ·have data:=invoice _ _ (llG (j:=j) trivial)
  simp only[tK.total,KP.eval] at data
  rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
 rcases(show j=0\/j=1\/2<=j by omega) with sj|sj|sj
 ·have data:=invoice _ _ (lly sj)
  simp only[tK.total,KP.eval] at data
  rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
 ·have data:=invoice _ _ (llH sj)
  simp only[tK.total,KP.eval] at data
  rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
 ·have data:=invoice _ _ (llF sj)
  simp only[tK.total,KP.eval] at data
  rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
end ProofsBetaLocal2Step63
section ProofsBetaUniform69
section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
section SteepReceipt76
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
def aSQ(k:ℕ)(a H ρ τ y:ℤ):Prop:=
 8<=τ->a<4*(2*τ-ρ-y)->a-H-y<2*(2*τ-ρ-y)->8*a+20*ρ-8*τ+12*y<4*a->
 let j:=min a (-a-4*ρ-2+(if k=4 then 0 else ubQ.ufX k))-1
 4*j<=8*a+20*ρ-8*τ+12*y/\(1<=j->8<=8*a+20*ρ-8*τ+12*y)
private theorem epU{k:ℕ}{a H ρ τ y D B:ℤ}(de:D=8*a+20*ρ-8*τ)
 (ht:8<=τ)(g:aSQ k a H ρ τ y)
 (hb:B=if D+12*y<8 then 4 else D+12*y+4) :
 4*a<=B\/3*a<=D+20*y-32*τ \/ 32*τ<=2*a+D+10*y-10*H \/
   12*a<=32*τ+4*D+40+5*B:=by
 by_cases h₁:a<4*(2*τ-ρ-y)
 ·by_cases h₂:a-H-y<2*(2*τ-ρ-y)
  ·by_cases h₃:D+12*y<4*a
   ·have z:0<=(if k=4 then 0 else ubQ.ufX k):=by unfold ubQ.ufX;split_ifs<;>decide
    have h:=g ht h₁ h₂ (de ▸ h₃)
    rw[<-de] at h
    have hh:4*min a (-a-4*ρ-2+(if k=4 then 0 else ubQ.ufX k))<=B:=by
     rcases h with ⟨lo,hi⟩
     split_ifs at hb<;>lia
    clear*-z hh de
    by_cases hg:a<=-a-4*ρ-2+(if k=4 then 0 else ubQ.ufX k)
    ·rw[min_eq_left hg] at hh;lia
    ·rw[min_eq_right (by lia)] at hh;lia
   ·split_ifs at hb<;>lia
  ·lia
 ·lia
def atA:tK:=⟨7350181,3654511,3964635,768867,153221,38674,934651⟩
def ckh:KP:=⟨516128,129040,-258064,-3359800,1100,0,0⟩
theorem iHT{W n0 n1 v den E i m:ℤ}(hn:0<=n0)(ho:0<=n1)(hv:0<=v)(hd:0<=den)(he:0<=E)(hi:0<=i)(hm:0<=m)
 (no:¬286390*1000000<=1000000*W+2284487*n0+1142110*n1-1125920*v-108072*den)
 (paid:tK.paid atA 4133743 W n0 n1 v den E i m):
 tK.paid uka 4131756 W n0 n1 v den E i m:=by
 simp only[tK.paid,uka,atA] at paid ⊢
 omega
theorem iMi{W A R H Y₀ S U C B n0 n1 v den E i m Yn:ℤ}
 (b:Pl W A R H Y₀ S U C B)(narrow:2*Yn<=S)(source:8*U+1024<=S)
 (data:atA.den*den+atA.e*E<=
 ckh.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B+
 (atA.z*n0+atA.o*n1-atA.v*v)+(atA.i*i+atA.m*m)+4599800*Yn):
 tK.paid atA 4133743 W n0 n1 v den E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold tK.paid
 simp only[ckh,KP.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha,narrow,source]
private theorem nvZ{k l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site k l a H ρ τ y t φ i m)(jl:3<=l/\l<=4)(OY:aAa a H ρ τ)(zero:τ=0):
 atA.den*(a%2)+atA.Qi k a<=
 516128*(8*a+20*ρ)+129040*H-258064*a-780000*y+
 atA.node k+(atA.i*i+atA.m*m):=by
 subst τ
 have ha:=s.ha;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have f:=s.fl jl.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz jl.1
 have cap:=s.kind
 by_cases nd:k<=3
 ·have hy:=s.node nd
  simp only[lt_irrefl,if_false] at hy
  subst y
  interval_cases k<;>simp only[atA,tK.node,tK.Qi]<;>norm_num
  ·have h:=(s.z rfl);have mh:=s.low (by decide)
   clear*-h ha mh hn mn
   omega
  ·obtain⟨d,p,n,g,_⟩:=s.o rfl
   have mh:=s.low (by decide)
   have lo: -4<=8*a+20*ρ:=by clear*-d n;omega
   clear*-p g lo ha tt mh hn mn az sz rz
   by_cases h:8*a+20*ρ= -4
   ·have ca:a=2\/a=7:=by omega
    rcases ca with rfl|rfl<;>omega
   omega
  ·have h:=s.d rfl;have mh:=s.mid (by decide)
   clear*-h ha mh hn mn
   omega
  ·have h:=s.tri rfl;have mh:=s.mid (by decide)
   clear*-h mh hn mn
   omega
 have ek:k=4:=by omega
 subst k
 obtain⟨⟨yl,yh⟩,_,d,_,Bk,_⟩:=s.out rfl
 have zero:=(s.extra rfl).2.2.1
 have mh:=s.mid (by decide)
 have px:=OY.2
 simp [atA,tK.node,tK.Qi]
 have b:4*a<=4*(8*a+20*ρ)+45:=by clear*-px mh d;omega
 by_cases high:12<=8*a+20*ρ
 ·clear*-high b mh Bk yh hn mn
  omega
 have ch:8*a+20*ρ=0\/8*a+20*ρ=4\/8*a+20*ρ=8:=by clear*-d high;omega
 rcases ch with e|e|e
 ·have aa:=zero (by omega) rfl
  clear*-e aa az yh yl mh hn mn
  omega
 ·have ch:a=3\/a=8\/a=13:=by clear*-e b ha;omega
  clear*-ch e b ha tt mh hn mn az sz yh yl Bk rz px
  rcases ch with rfl|rfl|rfl<;>omega
 ·clear*-e b ha tt mh hn mn az sz yh yl Bk rz px
  omega
private theorem m6m{k:ℕ}{a H ρ τ y D:ℤ}
 (EV:64<=τ)(ha:0<=a)(ym:0<=y/\y<=1)(lo:0<=D+12*y)
 (de:D=8*a+20*ρ-8*τ)(Bk:a<=D\/4*a<=D+4*H+16)
 (mh:-1<=H)(slope:aSQ k a H ρ τ y)
 (cc:a<=D\/4*a<=D+12*y\/4*a<=2*H+D+14*y+4 \/
   (14*a<=10*H+3*D+40*y+20-16*τ /\ 4*a<=3*D+24*τ+45)\/(492<=D/\2*a<=5*D+100)):
  (4<=D->885000<=516128*D+129040*H-258064*a+1240000*y) /\
  (-12<=D->0<=D+12*y -> -6600000<=516128*D+129040*H-258064*a+1240000*y) /\
  (8<=D->y=0 -> 1800000<=516128*D+129040*H-258064*a) /\
  (-4<=D->y=1 -> -2700000<=516128*D+129040*H-258064*a+1240000*y):=by
 let B:ℤ:=if D+12*y<8 then 4 else D+12*y+4
 have jS:=epU de (by omega) slope (rfl:B=(if D+12*y<8 then 4 else D+12*y+4))
 rcases Bk with pe|pe
 ·clear*-pe mh ha lo ym;omega
 have top:12*a<=32*τ+9*D+60*y+60:=by
  clear*-pe lo EV ym jS B mh ha
  dsimp[B] at jS
  split_ifs at jS<;>rcases jS with h|h|h|h<;>omega
 clear*-cc pe top lo ym ha mh
 rcases cc with h|h|h|h|h<;>omega
private theorem m6n{k l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site k l a H ρ τ y t φ i m)(jl:3<=l/\l<=4)(EV:64<=τ)
 (hy:y=1)(hH:a+1<=H)
 (de:k=1/\8*a+20*ρ-8*τ= -8\/k=2/\8*a+20*ρ-8*τ=0):
 2*a<=H+3\/(k=1/\1<=m/\2*a<=H+9):=by
 have ha:=s.ha;have tt:=s.intt
 have afX:=s.afX jl.2 (by omega) de
 by_cases good:2*a<=H+3
 ·exact Or.inl good
 have aa:5<=a:=by omega
 have mk:k=1/\1<=m:=by
  by_cases low:a+y+ρ-2*τ<=-5
  ·exact(afX.tip (by omega) aa (by omega) low).resolve_left (by omega)
  exact(afX.stand (by omega) (by omega) (by omega) (by omega)).resolve_left (by omega)
 right
 refine⟨mk.1,mk.2,?_⟩
 have defn:8*a+20*ρ-8*τ= -8:=(de.resolve_right (by omega)).2
 have steps:=s.aoP jl.2 (by omega)
 have st:t+(a+y+ρ-2*τ+t)/2<=2:=by
  by_contra! n
  apply steps.stop3 jl.1 (by omega) (by omega) (by omega) (by omega) _ (by omega) n
  unfold Sk
  omega
 have b:=steps.cap (by omega) (by omega) (by omega) (by omega)
 unfold Sk at b
 clear*-defn aa b EV hy st tt hH
 omega
private theorem nwp{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(jl:3<=l/\l<=4)(EV:64<=τ)
 (hy:y=0)(de:8*a+20*ρ-8*τ=0):
 a%2=0/\2*a<=H+2:=by
 have ha:=s.ha;have tt:=s.intt
 have steps:=s.aoP jl.2 (by omega)
 obtain⟨hH,ho⟩:=s.out rfl |>.2.2.2.2.2.1 (by omega) de
 have a4M:2*a<=τ:=by
  by_contra! large
  have aa:3<=a:=by omega
  have th:3<=t:=by omega
  apply steps.stop3 jl.1 (by omega) (by omega) (by omega) (by omega) _ th _
  ·unfold Sk;omega
  ·unfold XB;omega
 have ev:a%2=0:=by omega
 refine⟨ev,?_⟩
 by_cases small:a=0
 ·omega
 have h:=steps.cap (by omega) (by omega) (by omega) (by omega)
 unfold Sk at h
 clear*-tt de hy hH h EV ha a4M ev
 omega
private theorem nvY{k l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site k l a H ρ τ y t φ i m)(cap:k<=3)(jl:3<=l/\l<=4)(EV:64<=τ)
 (OY:aAa a H ρ τ)(slope:aSQ k a H ρ τ y):
 atA.den*(a%2)+atA.Qi k a<=
 516128*(8*a+20*ρ-8*τ)+129040*H-258064*a+1500000*y+
 atA.node k+(atA.i*i+atA.m*m):=by
 have ha:=s.ha;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have hy:=s.node cap
 rw[if_pos (by omega:0<τ)] at hy
 have lo:-12<=8*a+20*ρ-8*τ /\ -1<=H /\
  (a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16)\/k=3:=by
  interval_cases k
  ·have u:=s.z rfl;have v:=s.low (by decide);clear*-u v EV;omega
  ·have u:=s.o rfl;have v:=s.low (by decide);clear*-u v EV;omega
  ·have u:=s.d rfl;have v:=s.mid (by decide);clear*-u v EV;omega
  ·exact Or.inr rfl
 rcases lo with ⟨lo,mh,Bk⟩|rfl
 ·have cc:=a2t s jl (by omega) rfl (by omega) (by omega) Bk OY lo
  have q:=m6m (by omega) ha (by omega) (by omega) rfl Bk mh slope cc
  interval_cases k<;>simp [tK.node,tK.Qi,atA]
  ·have g:=q.2.1 lo (by omega)
   clear*-g hy EV hn mn
   omega
  ·obtain⟨d,_,pos,_⟩:=s.o rfl
   by_cases h:8*a+20*ρ-8*τ= -8
   ·have p:=(pos h).2
    have hax:=m6n s jl EV hy p (Or.inl ⟨rfl,h⟩)
    have pay:=s.one rfl
    clear*-pay ha h p hax hy EV hn mn
    omega
   have g:=q.2.2.2 (by omega) hy
   clear*-g hy EV hn mn
   omega
  ·obtain⟨d,_,pos,_⟩:=s.d rfl
   by_cases h:8*a+20*ρ-8*τ=0
   ·have p:=(pos h).1 (by omega)
    have hax:=m6n s jl EV hy p (Or.inr ⟨rfl,h⟩)
    clear*-ha h hax hy EV hn mn
    omega
   have g:=q.1 (by omega)
   clear*-g hy EV hn mn
   omega
  ·have u:=s.tri rfl;clear*-u hy EV hn mn mh;omega
 ·have u:=s.tri rfl;have mh:=s.mid (by decide)
  simp [atA,tK.node,tK.Qi]
  clear*-u hy EV hn mn mh
  omega
private theorem yGain81{a H ρ t:ℤ}(tt:2*t=a+H+1)(ts:t%2=0)(rz:(a+1+ρ+t)%4=0)(az:(a+1+ρ)%2=0)
 (mh:0<=H)(ha:0<=a)(d:0<=8*a+20*ρ)(OY:ρ<0->ubQ.cN8 a H ρ 1):
 768867*(a%2)+3359800<=516128*(8*a+20*ρ)+129040*H-258064*a:=by
 have b:3*(-ρ)<=a\/20*(-ρ)+3*H-3<=7*a:=by
  by_cases q:ρ<0
  ·exact OY q
  left;omega
 by_cases top:20<=8*a+20*ρ
 ·omega
 have pick:8*a+20*ρ=0\/8*a+20*ρ=4\/8*a+20*ρ=8\/8*a+20*ρ=12\/8*a+20*ρ=16:=by omega
 have rx: -8<=ρ:=by omega
 have rh:ρ<=0:=by omega
 interval_cases ρ <;> omega
theorem fN6{k l:ℕ}{a H ρ τ y t φ i m h:ℤ}
 (s:Site k l a H ρ τ y t φ i m)(jl:3<=l/\l<=4)(large:256<=h)(dv:h∣τ)
 (OY:aAa a H ρ τ)(slope:aSQ k a H ρ τ y)
 (ext:k=4->τ=0->ρ<0->ubQ.cN8 a H ρ y):
 atA.den*(a%2)+atA.Qi k a<=
 ckh.eval (8*a+20*ρ-8*τ) H a y τ (BG h τ) φ+
 atA.node k+(atA.i*i+atA.m*m)+(if k<=3 then 4599800*y else 0):=by
 by_cases zero:τ=0
 ·have q:=nvZ s jl OY zero
  have yh:0<=y:=by
   by_cases sm:k<=3
   ·have h:=s.node sm;split_ifs at h<;>omega
   have h:=(s.out (by have:=s.kind;omega)).1;omega
  by_cases high:0<y
  · have ek:k=4:=by
     by_contra h
     have hx:=s.node (by have:=s.kind;omega)
     split_ifs at hx<;>omega
    subst k
    subst τ
    have hy:y=1:=by have:= (s.out rfl).1;omega
    subst y
    have az:=(s.fl jl.2).az (by omega)
    have axe:=yGain81 s.intt ((s.fl jl.2).sz (by omega)) (by have:= (s.fl jl.2).rz jl.1;have st:=(s.fl jl.2).sz (by omega);clear*-az this st;omega) (by clear*-az;omega) (s.mid (by decide)) s.ha
      (by have:=(s.out rfl).2.2.1;omega) (ext rfl rfl)
    have hi:=s.nn;have hm:=s.mn
    simp [ckh,KP.eval,atA,tK.Qi,tK.node]
    omega
  simp only[ckh,KP.eval]
  split_ifs<;>omega
 have EV:256<=τ:=large.trans (Int.le_of_dvd (by have:=s.ht;omega) dv)
 by_cases nd:k<=3
 ·have q:=nvY s nd jl (by omega) OY slope
  have hy:=s.node nd;rw[if_pos (by omega:0<τ)] at hy
  simp only[ckh,KP.eval,if_pos nd]
  omega
 have ek:k=4:=by have:=s.kind;omega
 subst k
 obtain⟨_,yu,d,_,Bk,_⟩:=s.out rfl
 have hy:=yu (by omega)
 have hn:=s.nn;have mn:=s.mn;have ha:=s.ha
 simp [ckh,KP.eval,tK.node,tK.Qi,atA]
 by_cases de:8*a+20*ρ-8*τ=0
 ·have⟨e,v⟩:=nwp s jl (by omega) hy de
  clear*-e v de hy hn mn ha EV
  omega
 have pol':a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear*-Bk hy;omega
 have cc:=a2t s jl (by omega) rfl (by omega) (by omega) pol' OY (by omega)
 have mh:=s.mid (by decide)
 have q:=(m6m (by omega) ha (by omega) (by omega) rfl pol' (by omega) slope cc).1 (by omega)
 clear*-q hy EV hn mn
 omega
set_option maxHeartbeats 1500000
private theorem hjZero81{k l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site k l a H ρ τ y t φ i m)(jl:3<=l/\l<=4)(OY:aAa a H ρ τ)(zero:τ=0)(hy0:y=0):
 atA.den*(a%2)+atA.Qi k a<=
 516128*(8*a+20*ρ)+129040*H-258064*a-2400000*y+78500*φ+
 atA.node k+(atA.i*i+atA.m*m):=by
 subst τ
 have ha:=s.ha;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have f:=s.fl jl.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz jl.1
 have low: -((((a+y+ρ-2*0+t)/2+t)/2)%2)<=φ:=by
  rcases (show l=3\/l=4 by omega) with e|e
  ·exact f.u e
  have w:=f.end0 e;omega
 have fk:-1<=φ:=by omega
 have cap:=s.kind
 by_cases nd:k<=3
 ·have hy:=s.node nd
  simp only[lt_irrefl,if_false] at hy
  subst y
  interval_cases k<;>simp only[atA,tK.node,tK.Qi]<;>norm_num
  ·have h:=(s.z rfl);have mh:=s.low (by decide)
   have oo:a=1->ρ= -1->H= -1->0<=φ:=by
    rintro rfl rfl rfl;have tz:t=0:=(by omega);subst t;norm_num at low;exact low
   clear*-h ha mh hn mn fk oo
   omega
  ·obtain⟨d,p,n,g,_⟩:=s.o rfl
   have mh:=s.low (by decide)
   have lo: -4<=8*a+20*ρ:=by clear*-d n;omega
   clear*-p g lo ha tt mh hn mn az sz rz low
   by_cases h:8*a+20*ρ= -4
   ·have ca:a=2\/a=7:=by omega
    rcases ca with rfl|rfl<;>omega
   omega
  ·have h:=s.d rfl;have mh:=s.mid (by decide)
   have oo:a=0->ρ=0->H=0->0<=φ:=by
    rintro rfl rfl rfl;have tz:t=0:=(by omega);subst t;norm_num at low;exact low
   clear*-h ha mh hn mn fk oo
   omega
  ·have h:=s.tri rfl;have mh:=s.mid (by decide)
   clear*-h mh hn mn fk
   omega
 have ek:k=4:=by omega
 subst k
 obtain⟨⟨yl,yh⟩,_,d,_,Bk,_⟩:=s.out rfl
 have zero:=(s.extra rfl).2.2.1
 have mh:=s.mid (by decide)
 have px:=OY.2
 simp [atA,tK.node,tK.Qi]
 have b:4*a<=4*(8*a+20*ρ)+45:=by clear*-px mh d;omega
 by_cases high:12<=8*a+20*ρ
 ·clear*-high b mh Bk yh hn mn fk hy0
  omega
 have ch:8*a+20*ρ=0\/8*a+20*ρ=4\/8*a+20*ρ=8:=by clear*-d high;omega
 rcases ch with e|e|e
 ·have aa:=zero (by omega) rfl
  have oo:H=0->0<=φ:=by
   have r0:ρ=0:=by omega
   intro e0;have tz:t=0:=by omega
   norm_num[aa,hy0,r0,tz] at low;exact low
  clear*-e aa az yh yl mh hn mn oo fk hy0
  omega
 ·have ch:a=3\/a=8\/a=13:=by clear*-e b ha;omega
  clear*-ch e b ha tt mh hn mn az sz yh yl Bk rz px low hy0
  rcases ch with rfl|rfl|rfl<;>omega
 ·clear*-e b ha tt mh hn mn az sz yh yl Bk rz px low hy0
  omega
private theorem yGain82{a H ρ t φ:ℤ}(fl: -((((a+1+ρ-2*0+t)/2+t)/2)%2)<=φ)(tt:2*t=a+H+1)(ts:t%2=0)(rz:(a+1+ρ+t)%4=0)(az:(a+1+ρ)%2=0)
 (mh:0<=H)(ha:0<=a)(d:0<=8*a+20*ρ)(OY:ρ<0->ubQ.cN8 a H ρ 1):
 768867*(a%2)+3359800<=516128*(8*a+20*ρ)+129040*H-258064*a+78500*φ:=by
 have oo:a=1->ρ=0->H=2->0<=φ:=by
  rintro rfl rfl rfl;have tz:t=2:=(by omega);subst t;norm_num at fl;exact fl
 have wk:-1<=φ:=by omega
 clear fl
 have b:3*(-ρ)<=a\/20*(-ρ)+3*H-3<=7*a:=by
  by_cases q:ρ<0
  ·exact OY q
  left;omega
 by_cases top:20<=8*a+20*ρ
 ·omega
 have pick:8*a+20*ρ=0\/8*a+20*ρ=4\/8*a+20*ρ=8\/8*a+20*ρ=12\/8*a+20*ρ=16:=by omega
 have rx: -8<=ρ:=by omega
 have rh:ρ<=0:=by omega
 interval_cases ρ <;> omega
def mid81(h:ℤ):KP:=if h=64 then ⟨516128,129040,-258064,-2400000,-12600,36000,78500⟩
 else ⟨516128,129040,-258064,-3359800,-1000,30000,78500⟩
def nodeMid81(h:ℤ):ℤ:=if h=64 then 4785000 else 5070000
def midCut81(h Yn S:ℤ):Prop:=if h=64 then 100*Yn<=43000+59*S else 5070000*Yn+1000000000<=3780000*S
theorem costMid81{h:ℤ}{W A R H Y₀ S U C B n0 n1 v den E i m Yn:ℤ}
 (b:Pl W A R H Y₀ S U C B)(narrow:midCut81 h Yn S)(source:8*U+256<=S)
 (data:atA.den*den+atA.e*E<=
 (mid81 h).eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B+
 (atA.z*n0+atA.o*n1-atA.v*v)+(atA.i*i+atA.m*m)+nodeMid81 h*Yn):
 tK.paid atA 4133743 W n0 n1 v den E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold tK.paid
 simp only[mid81,nodeMid81,midCut81,KP.eval] at data narrow
 split_ifs at data narrow<;>rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha,narrow,source]
private theorem midZeroD81{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(jl:3<=l/\l<=4)(EV:64<=τ)
 (hy:y=0)(de:8*a+20*ρ-8*τ=0)(eq:τ=64\/τ=128):
 (if τ=64 then 806400 else 128000)<=129040*H-258064*a+78500*φ:=by
 have ha:=s.ha;have tt:=s.intt
 have steps:=s.aoP jl.2 (by omega)
 have hH:=((s.out rfl).2.2.2.2.2.1 (by omega) de).1
 have a4M:2*a<=τ:=by
  by_contra! large
  have aa:3<=a:=by omega
  have th:3<=t:=by omega
  apply steps.stop3 jl.1 (by omega) (by omega) (by omega) (by omega) _ th _
  ·unfold Sk;clear*-aa de hy tt hH EV;omega
  ·unfold XB;omega
 have fl:=s.fl jl.2
 have az:=fl.az (by omega);have sz:=fl.sz (by omega);have rz:=fl.rz jl.1
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 have ev:a%2=0:=by clear*-de hy az;omega
 have mid:2*a<=H+2:=(nwp s jl EV hy de).2
 have st:a=H->3<=a->False:=fun e high=>(s.extra rfl).2.2.2.1 de e (by omega) jl.2 (by omega) high
 have pat:(τ-a)%10=0:=by clear*-az hy de eq;omega
 rcases (show l=3\/l=4 by omega) with u|u
 ·have pay:=steps.three u
  have low:=fl.u u
  have wk:-1<=φ:=by clear*-low;omega
  unfold afN ayq XB Sk at pay
  have low:a<=2\/t+XB (a+y+ρ-2*τ) t<=2:=by
   by_contra! jR
   obtain⟨aa,w⟩:=jR
   apply steps.stop3 jl.1 (by omega) (by omega) (by omega) (by omega) _ (by omega) w
   unfold Sk;omega
  unfold XB at low
  clear*-pay ha tt hy hH de a4M hrz eq mid st pat wk low
  rcases eq with rfl|rfl
  ·have opts:a=4\/a=14\/a=24:=by clear*-pat a4M ha;omega
   rcases opts with rfl|rfl|rfl<;>omega
  ·have opts:a=8\/a=18\/a=28\/a=38\/a=48\/a=58:=by clear*-pat a4M ha;omega
   rcases opts with rfl|rfl|rfl|rfl|rfl|rfl<;>omega
 have zero:=fl.end0 u
 have hv:=fl.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear*-az sz rz hv;omega
 have low:a<=2\/t+ayq (a+y+ρ-2*τ) t<=2:=by
  by_contra! jR
  obtain⟨aa,w⟩:=jR
  apply steps.stop (by omega) (by omega) (by omega) (by omega) (by omega) _ (by omega) w
  unfold Sk;clear*-aa de hy hH tt EV;omega
 unfold ayq XB at low
 clear*-ha tt hy hH de a4M hru eq mid st pat zero low
 rcases eq with rfl|rfl
 ·have opts:a=4\/a=14\/a=24:=by clear*-pat a4M ha;omega
  rcases opts with rfl|rfl|rfl<;>omega
 ·have opts:a=8\/a=18\/a=28\/a=38\/a=48\/a=58:=by clear*-pat a4M ha;omega
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl<;>omega
private theorem midFourD81{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(jl:3<=l/\l<=4)(EV:64<=τ)
 (hy:y=0)(de:8*a+20*ρ-8*τ=4)(eq:τ=64\/τ=128):2*a<=H+3:=by
 have ha:=s.ha;have tt:=s.intt
 have mh:=s.mid (by decide)
 have az:=(s.fl jl.2).az (by omega)
 have Bk:=(s.out rfl).2.2.2.2.1
 have steps:=s.aoP jl.2 (by omega)
 by_cases aa:a<=4
 ·clear*-aa eq mh ha de az hy;rcases eq with rfl|rfl<;>omega
 have hH:a<=H+1:=by clear*-aa Bk de hy;omega
 have a4M:2*a<=τ:=by
  by_contra! large
  apply steps.stop3 jl.1 (by omega) (by omega) (by omega) (by omega) _ (by omega) _
  ·unfold Sk;clear*-aa de hy tt hH EV;omega
  ·unfold XB;omega
 have w:=steps.cap (by omega) (by omega) (by omega) (by omega)
 unfold Sk at w
 clear*-a4M w tt de hH EV hy az
 omega
theorem midSite81{k l:ℕ}{a H ρ τ y t φ i m h:ℤ}
 (s:Site k l a H ρ τ y t φ i m)(jl:3<=l/\l<=4)(large:h=64\/h=128)(dv:h∣τ)
 (OY:aAa a H ρ τ)(slope:aSQ k a H ρ τ y)
 (ext:k=4->τ=0->ρ<0->ubQ.cN8 a H ρ y):
 atA.den*(a%2)+atA.Qi k a<=
 (mid81 h).eval (8*a+20*ρ-8*τ) H a y τ (BG h τ) φ+
 atA.node k+(atA.i*i+atA.m*m)+(if k<=3 then nodeMid81 h*y else 0):=by
 have fl:=s.fl jl.2
 have z: -((((a+y+ρ-2*τ+t)/2+t)/2)%2)<=φ:=by
  rcases (show l=3\/l=4 by omega) with e|e
  ·exact fl.u e
  have w:=fl.end0 e;omega
 have wk:-1<=φ:=by clear*-z;omega
 by_cases zero:τ=0
 ·by_cases low:y=0
  ·have q:=hjZero81 s jl OY zero low
   subst y;subst τ
   rcases large with rfl|rfl<;>norm_num[mid81,KP.eval,BG,nodeMid81] <;>omega
  have ek:k=4:=by
   by_contra h
   have hx:=s.node (by have:=s.kind;omega)
   split_ifs at hx<;>omega
  subst k
  subst τ
  have hy:y=1:=by have:=(s.out rfl).1;omega
  subst y
  have az:=fl.az (by omega)
  have axe:=yGain82 z s.intt (fl.sz (by omega)) (by have:=fl.rz jl.1;have st:=fl.sz (by omega);clear*-az this st;omega)
    (by clear*-az;omega) (s.mid (by decide)) s.ha (by have:=(s.out rfl).2.2.1;omega) (ext rfl rfl)
  have hi:=s.nn;have hm:=s.mn
  clear*-axe large hi hm
  rcases large with rfl|rfl<;>norm_num[mid81,KP.eval,atA,tK.Qi,tK.node,BG]<;>omega
 have EV:64<=τ:=by have hi:=Int.le_of_dvd (by have:=s.ht;omega:0<τ) dv;omega
 have top:τ=h\/2*h<=τ:=by
  clear*-large EV dv
  rcases large with rfl|rfl<;>omega
 by_cases nd:k<=3
 ·have q:=nvY s nd jl EV OY slope
  have hy:=s.node nd;rw[if_pos (by omega:0<τ)] at hy
  clear*-q hy wk nd large top
  rw[if_pos nd]
  rcases large with rfl|rfl<;>simp [mid81,KP.eval,nodeMid81,BG]<;>split_ifs<;>omega
 have ek:k=4:=by have:=s.kind;omega
 subst k
 obtain⟨_,yu,d,_,Bk,_⟩:=s.out rfl
 have hy:=yu (by omega)
 have hn:=s.nn;have mn:=s.mn;have ha:=s.ha
 have OT:-806400<= (mid81 h).t*τ+(mid81 h).e*BG h τ:=by
  clear*-large top
  rcases large with rfl|rfl<;>simp [mid81,BG]<;>split_ifs<;>omega
 suffices u:768867*(a%2)<=516128*(8*a+20*ρ-8*τ)+129040*H-258064*a+(mid81 h).t*τ+(mid81 h).e*BG h τ+78500*φ by
  clear*-u hn mn hy large
  rcases large with rfl|rfl<;>simp [mid81,KP.eval,tK.node,tK.Qi,atA] at u ⊢<;>omega
 by_cases hit:τ=h
 ·have eq:τ=64\/τ=128:=by clear*-hit large;omega
  by_cases de:8*a+20*ρ-8*τ=0
  ·have w:=midZeroD81 s jl EV hy de eq
   have ev:=(nwp s jl EV hy de).1
   subst h
   clear*-de eq ev w;rcases eq with rfl|rfl<;>norm_num[mid81,BG] at w ⊢<;>omega
  by_cases four:8*a+20*ρ-8*τ=4
  ·have mh:=midFourD81 s jl EV hy four eq
   clear*-four mh ha wk OT
   omega
  have pol':a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear*-Bk hy;omega
  have cc:=a2t s jl (by omega) rfl (by omega) (by omega) pol' OY (by omega)
  have mh:=s.mid (by decide)
  have q:=(m6m (by omega) ha (by omega) (by omega) rfl pol' (by omega) slope cc).2.2.1 (by omega) hy
  clear*-q wk OT;omega
 have huge:1000000<= (mid81 h).t*τ+(mid81 h).e*BG h τ:=by
  clear*-large top hit dv
  rcases large with rfl|rfl<;>simp [mid81,BG]<;>split_ifs<;>omega
 by_cases de:8*a+20*ρ-8*τ=0
 ·have⟨e,v⟩:=nwp s jl EV hy de
  clear*-e v de huge wk ha;omega
 have pol':a<=8*a+20*ρ-8*τ\/4*a<=8*a+20*ρ-8*τ+4*H+16:=by clear*-Bk hy;omega
 have cc:=a2t s jl (by omega) rfl (by omega) (by omega) pol' OY (by omega)
 have mh:=s.mid (by decide)
 have q:=(m6m (by omega) ha (by omega) (by omega) rfl pol' (by omega) slope cc).1 (by omega)
 clear*-q huge hy wk;omega
end SteepReceipt76
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
end UnitBetaHigh65
end ProofsBetaUniform69
section ProofsBetaMarkedPayer70
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ubl (wY jF)
open ubi ubw ucZ ucK
open udD (G_val)
open lY ubQ sY ujF
open LG BE
open udj (three regular)
open ucg (count ueQ)
open Ef (tM)
open Fl (ji Ec)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
theorem uASc55(f:Model u₀ u₁ q):
  ∃ S⊆umK f,S.card=min 55000 (umK f).card /\
   min 55000 (utI f).card<=(S∩utI f).card:=by
 have h:utI f⊆umK f:=by
  intro i hi
  exact Finset.mem_union_right _ (Finset.mem_filter.mp hi).1
 obtain⟨T,sub,eq⟩:=Finset.le_card_iff_exists_subset_card.mp (min_le_right 55000 (utI f).card)
 obtain⟨S,ss,su,size⟩:=Finset.exists_subsuperset_card_eq (sub.trans h)
   (show T.card<=min 55000 (umK f).card by rw[eq];exact min_le_min le_rfl (Finset.card_le_card h))
   (min_le_right _ _)
 exact⟨S,su,size,eq.ge.trans (Finset.card_le_card (Finset.subset_inter ss sub))⟩
noncomputable def uhD55 {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):Finset I:=
 (uASc55 f).choose
theorem u2y55:uhD55 f⊆umK f:=(uASc55 f).choose_spec.1
theorem u2x55:(uhD55 f).card=min 55000 (umK f).card:=
 (uASc55 f).choose_spec.2.1
noncomputable def uh655 {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):Finset I:=
 uhD55 f∩utI f
theorem uDit55:min 55000 (utI f).card<=(uh655 f).card:=
 (uASc55 f).choose_spec.2.2
noncomputable def uno55 {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):Finset I:=
 uhD55 f∩aWN f
noncomputable def uiB55 {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):Finset I:=
 uhD55 f∩PB f
noncomputable def ukc55 {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):Finset I:=
 uno55 f \ uh655 f
theorem uDiv55:uh655 f⊆uno55 f:=by
 intro i hi
 obtain⟨x,y⟩:=Finset.mem_inter.mp hi
 exact Finset.mem_inter.mpr ⟨x,(Finset.mem_filter.mp y).1⟩
theorem uAX755:(uno55 f).card=(ukc55 f).card+(uh655 f).card:=
 (Finset.card_sdiff_add_card_eq_card uDiv55).symm
theorem ur555:
  uhD55 f=uiB55 f∪uno55 f:=by
 rw[uiB55,uno55,<-Finset.inter_union_distrib_left]
 exact(Finset.inter_eq_left.mpr u2y55).symm
theorem uASu55:
  (uhD55 f).card=(uiB55 f).card+(uno55 f).card:=by
 rw[ur555]
 apply Finset.card_union_of_disjoint
 refine Finset.disjoint_left.mpr ?_
 intro i hi hj
 have two:=(ukj.mp (Finset.mem_inter.mp hi).2).1
 have one:=(uir.mp (Finset.mem_inter.mp hj).2).1
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucb
namespace ProximityPrize.SubmissionBinaryLower.ufn.ecf
open ubl (wY N)
open Og (aax)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx Fa Fe.Gl
open ucZ
open LG
open BE (jS)
open KW (qJ)
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
private theorem nVt:
  oN 1048575 1830 8160 1831 =
   ![1677196,2046179120,0,2145571247664440,2945332930231360010,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem nWg:
  oN 1048575 1830 8160 8161 =
   ![13264261,59929363910,0,62840421139570190,346715912497585240535,0,0,0]:=by
 apply Iq 1048575 1830 8160 1831 3165 0 1830 0 1831 0 0 (by decide) _ _ nVt
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem nVz:
  oN 1048575 1830 8160 9991 =
   ![14938711,74615128245,1022252335,78239544434313510,482100593113453401370,9727834530762669635,9277196131585,935617077985]:=by
 apply Iq 1048575 1830 8160 8161 915 1 1829 2 1829 2 (-2) (by decide) _ _ nWg
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem Vi:
  oN 1048575 1830 8160 9991 =
   ![14938711,74615128245,1022252335,78239544434313510,482100593113453401370,9727834530762669635,9277196131585,935617077985]:=
 nVz
private theorem nSR:
  oN 1048575 1829 8156 1830 =
   ![1675365,2042828390,0,2142057757630055,2938903243468435460,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem nTh:
  oN 1048575 1829 8156 8156 =
   ![13248782,59823114344,0,62729010520848322,345889740463250469269,0,0,0]:=by
 apply Iq 1048575 1829 8156 1830 3163 0 1829 0 1830 0 0 (by decide) _ _ nSR
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem nTi:
  oN 1048575 1829 8156 8157 =
   ![13250611,59838031668,0,62744652452189916,346017316055272509933,0,0,0]:=by
 rw[show (8157:ℕ)=8156+1 by decide,Xp,nTh]
 decide+kernel
private theorem nSk:
  oN 1048575 1829 8156 9985 =
   ![14923231,74500496444,1020576056,78119344415202796,481120369202149494404,9707065496543935191,9257389215260,933570902524]:=by
 apply Iq 1048575 1829 8156 8157 914 1 1829 2 1827 2 (-2) (by decide) _ _ nTi
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem nSl:
  oN 1048575 1829 8156 9986 =
   ![14923232,74500506429,1020577885,78119354885222342,481120473745294661214,9707084646209684825,9257407477825,933574247765]:=by
 rw[show (9986:ℕ)=9985+1 by decide,Xp,nSk]
 decide+kernel
theorem VA:
  oN 1048575 1829 8156 9986 =
   ![14923232,74500506429,1020577885,78119354885222342,481120473745294661214,9707084646209684825,9257407477825,933574247765]:=
 nSl
open Fe.Gl Og
abbrev base:ℕ:=2740
abbrev ai1:ℕ:=1830
abbrev ae2:ℕ:=826
abbrev ajA:ℕ:=786
abbrev agw:ℕ:=318
abbrev aZk:ℕ:=8160
abbrev byH:ℕ:=15480
abbrev aQY:ℕ:=16753877719
abbrev aQ7:ℕ:=192359999
abbrev ad0(q:ℕ):=965676790*q
abbrev azc(q:ℕ):=965753650*q
abbrev axv(q:ℕ):=5939900000000000000*q
def usQ(q:ℕ):aax:=
 ⟨true,598,11054109813,97,195,427651,6150079612,(if q=1 then 17202092273 else 31330225271),0,0⟩
theorem uzE(q:ℕ)(hq:q=1\/q=2):
  uhe.ail base byH aQY aQ7 q (azc q)
   (axv q) (usQ q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem uyx(q H:ℕ)(height:H<=42*q):
  ad0 q+ai1*H<=azc q:=by
 simp only[ad0,ai1,azc]
 omega
def acP(nReg nThree nFinite:ℕ):ℕ:=
 2*(base*GJ+(ae2*nReg+ajA*nThree)+agw*nFinite)-1
theorem ufw{W WF nReg nThree nFinite:ℕ}
  (wf:WF<=5677590)(three:nFinite<=55000)(hv:nThree<=99880)
  (raw:W+2*ae2*nReg<=acP nReg nThree nFinite+ai1*(WF-1048574)):
  W<=aQY:=by
 have k2Q:=raw.trans (Nat.add_le_add_left
  (Nat.mul_le_mul_left ai1 (Nat.sub_le_sub_right wf 1048574))
  (acP nReg nThree nFinite))
 have pos:1<=2*(base*GJ+(ae2*nReg+ajA*nThree)+agw*nFinite):=
  (by decide:1<=2*(base*GJ)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold acP at k2Q
 zify [pos] at k2Q three hv ⊢
 norm_num[base,GJ,ae2,ajA,agw,ai1,aQY] at k2Q ⊢
 lia
theorem ufv(W WF nReg nThree nFinite fits fitFinite:ℕ)
  (G lineSum charge:ℤ)
  (raw:W+2*ae2*nReg<=acP nReg nThree nFinite+ai1*(WF-1048574))
  (full:nFinite<=fitFinite+55000)(wf:1048574<=WF)
  (gap:G<86001)(rootGap:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*fits+2*ajA*nThree+2*agw*fitFinite+ai1*charge<=lineSum):
  (W:ℤ)-lineSum+2*base*(fits-(GJ:ℤ))<=aQ7:=by
 have sp:1<=2*(base*GJ+(ae2*nReg+ajA*nThree)+agw*nFinite):=by
  simp only[base,GJ,ae2,ajA,agw]
  lia
 unfold acP at raw
 zify [sp,wf] at raw
 simp only[base,GJ,ajA,agw,ai1,aQ7] at raw order ⊢
 lia
open uld (avd co7)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucz uck uf8 ucK
open LA Sc
open ucb BE sY
open MX
open udj (regular three)
open ueK (exceptional)
open ubx (linePow)
open udD (G_val)
open ucg (count)
open Ef (tM)
open KW (TB)
open Sf Fa
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
noncomputable def primary {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I)(marks:Bool:=true):=
 base+(if i∈regular f then ae2 else 0)+(if i∈three f then ajA else 0) +
  (if i∈uhD55 f then agw else 0)
noncomputable def abw {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I)(marks:Bool:=true):=
 (if i∈regular f then ae2 else 0)+(if i∈uhD55 f then agw else 0)
noncomputable def W {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(marks:Bool:=true):ℕ:=
 acP (regular f).card (three f).card (uhD55 f).card
private theorem uxb{J:Type} [Fintype J] [DecidableEq J]
  (R F B A M:Finset J)(all:B⊆A)(full: ∀ i,i ∉ A->(i∈F↔i∈M))(many:GJ<=A.card):
  acP R.card B.card F.card <
   ∑ i,if i∈A then 2*(base+(if i∈R then ae2 else 0) +
     (if i∈B then ajA else 0)+(if i∈F then agw else 0))
    else 2*((if i∈R then ae2 else 0)+(if i∈M then agw else 0)):=by
 have h (i:J):
   (if i∈A then 2*(base+(if i∈R then ae2 else 0) +
     (if i∈B then ajA else 0)+(if i∈F then agw else 0))
    else 2*((if i∈R then ae2 else 0)+(if i∈M then agw else 0))) =
   ((if i∈A then 2*base else 0)+(if i∈R then 2*ae2 else 0) +
    (if i∈B then 2*ajA else 0)+(if i∈F then 2*agw else 0)):=by
  by_cases hi:i∈A
  ·simp only[ite_eq_left hi];split_ifs<;>rfl
  ·have nb:i ∉ B:=fun h=>hi (all h)
   have nf:=full i hi
   simp only[ite_eq_right hi,ite_eq_right nb,nf,zero_add,add_zero]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
  Finset.sum_const,smul_eq_mul,acP,base,GJ,ae2,ajA,agw]
 dsimp only[GJ] at many
 lia
theorem upI{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az):
  three f⊆Az:=by
 intro i hi
 rw[<- d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem a5z{u₀ u₁:I->K}{q:ℕ}{marks:Bool}{f:Model u₀ u₁ q}
  {z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az)(many:GJ<=Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*abw f i marks:=
 uxb (regular f) (uhD55 f) (three f) Az (uhD55 f) (upI d)
  (fun _ _=>Iff.rfl) many
theorem aHh(k r t b l:ℕ)(hk:k<=3)
  (eq:UL (2740+r+t+b) k ai1<=l+2*r):
  (2*2740:ℤ)+2*t+2*b+ai1*(2*(k:ℤ)-1)<=l:=by
 interval_cases k<;>simp[UL,ai1] at eq ⊢<;>lia
theorem bGd{u₀ u₁:I->K}{q:ℕ}{marks:Bool}{f:Model u₀ u₁ q}
  {Az:Finset I}(forced:three f⊆Az)(cap: ∀ i,f.k i<=3)
  (L:I→ℕ)(low: ∀ i,UL (primary f i marks) (f.k i) ai1 <=
   L i+(if i∈regular f then 2*ae2 else 0)):
  (2*base:ℤ)*Az.card+2*ajA*(three f).card +
   2*agw*(Az∩uhD55 f).card+ai1*(∑ i∈Az,(2*(f.k i:ℤ)-1)) <=
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*ajA:ℤ) else 0) +
    (if i∈uhD55 f then (2*agw:ℤ) else 0)+ai1*(2*(f.k i:ℤ)-1)<=L i:=by
  have h:=aHh (f.k i) (if i∈regular f then ae2 else 0)
   (if i∈three f then ajA else 0) (if i∈uhD55 f then agw else 0)
   (L i) (cap i) (by simpa only [primary,base,ai1,mul_ite,mul_zero] using low i)
  push_cast at h
  norm_num[base,ai1,ae2,ajA,agw,mul_ite,mul_zero] at h ⊢
  exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
 rw[<- Finset.sum_filter,<- Finset.sum_filter] at h
 rw[Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
  Finset.inter_eq_right.mpr forced,Finset.sum_const,Finset.sum_const,Finset.sum_const,
  <- Finset.mul_sum] at h
 simpa only [nsmul_eq_mul,mul_comm] using h
abbrev akX(n₁ n₂ n₄:ℕ):=Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄
def ui7{n₁ n₂ n₄:ℕ}:akX n₁ n₂ n₄→ℕ:=Sum.elim (fun _=>3) (fun _=>1)
def aQ2{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(d:K[X][X])
  (s J T H:ℕ)(marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (FC (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (DG.acV 3566 s 826 J (T+s*H)) +
  Fintype.card (ud2 (akX (ukc55 f).card (uiB55 f).card (uh655 f).card) s (J+s) T H (fun _=>318)) +
  Fintype.card (SU wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (TS d)) <
 Fintype.card (SU wY (W f marks) s q T J d.natDegree (TS d)) +
  (∑ i,Fintype.card (FC (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (akX (ukc55 f).card (uiB55 f).card (uh655 f).card) s (J+s) T H (fun _=>318) ui7)
def ajm{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(d:K[X][X])(marks:Bool:=true):Prop:=
 aQ2 f d ai1 aZk (ad0 q) (mixed q f.F) marks
private theorem enum{J:Type} [DecidableEq J](S:Finset J):
  ∃ reg:Fin S.card->J,(∀ r,reg r∈S)/\∀ i∈S,∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine⟨fun r=>(e r).val,fun r=>(e r).property, ?_⟩
 intro i hi
 exact⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(f:Model u₀ u₁ q)
  (i:I)(hit:i∈regular f):f.k i=2 /\
   GU (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primary f i marks=3566/\abw f i marks=826:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=>(by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ uhD55 f:=by
  intro hi
  rcases Finset.mem_union.mp (u2y55 hi) with ht | h₁
  ·exact h.2 (ukj.mp ht).2.1
  ·exact(by decide:(2:ℕ)≠1) (h.1.symm.trans (uir.mp h₁).1)
 exact⟨h.1,h.2,by simp[primary,base,ae2,hit,hn,hs],
  by simp[abw,ae2,hit,hs]⟩
private theorem uyf{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(f:Model u₀ u₁ q)
  (i:I)(hit:i∈uhD55 f):abw f i marks=318:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y55 hit) with ht | h₁
  ·exact(ukj.mp ht).2.1
  ·exact(uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=>(Finset.mem_filter.mp m).2.2 ex
 simp[abw,hr,hit,agw]
private theorem uzc{R:Type} [Fintype R](m:R→ℕ)(s J T:ℕ)
  (h: ∀ i,m i=3566):
  (∑ i,Fintype.card (DG.acV (m i) s 826 J T)) =
   Fintype.card R*Fintype.card (DG.acV 3566 s 826 J T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem uyg{u₀ u₁:I->K}{q H:ℕ}(f:Model u₀ u₁ q)
  (height:mixed q f.F<=H)(i:I)(hi:i∈aWN f):
  ∃ L:Nu K,L≠0/\Pl L 0 3 H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Nu K)^1*L:=by
 have k:=(uir.mp hi).1
 obtain⟨L,n,b,e⟩:=cMd f height i hi
 rw[k] at e
 exact⟨L,n,b,e⟩
theorem uy5{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(f:Model u₀ u₁ q)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ)(hs:1<=s)(hH:H<=T)(room:4<=J+s)
  (height:mixed q f.F<=H)(wf:wY-1<=f.WF)(fy8:aQ2 f d s J T H marks):
  ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=(regular f).card*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q wY+2*ae2*(regular f).card<=W f marks+s*(f.WF-(wY-1)) /\
   (∀ i,UL (primary f i marks) (f.k i) s<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
    (if i∈regular f then 2*ae2 else 0)) /\
   ∀ z ∉ E,∀ (P:K[X])(fits:Finset I),P.natDegree<=wY->evalContact (ubu f.F z) P=0 ->
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
    W f marks<(∑ i,if i∈fits then 2*primary f i marks else 2*abw f i marks) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 obtain⟨r,rmem,ronto⟩:=enum (regular f)
 obtain⟨e₁,mem₁,onto₁⟩:=enum (ukc55 f)
 obtain⟨e₄,mem₄,onto₄⟩:=enum (uh655 f)
 obtain⟨e₂,mem₂,onto₂⟩:=enum (uiB55 f)
 let e:akX (ukc55 f).card (uiB55 f).card (uh655 f).card->I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:akX (ukc55 f).card (uiB55 f).card (uh655 f).card):
   ∃ r:ℕ,r<=5/\∃ L:Nu K,L≠0/\Pl L 0 (ui7 i) H /\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 =
     (X:Nu K)^r*L:=by
  cases i with
  | inl a=>exact⟨1,by decide,uyg f height (e₁ a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
  | inr t=>cases t with
   | inr c=>
    have hi:=(Finset.mem_inter.mp (mem₄ c)).2
    obtain⟨L,n,b,h⟩:=cpe f height (e₄ c) hi
    rw[(uir.mp (Finset.mem_filter.mp hi).1).1] at h
    exact⟨1,by decide,L,n,b,h⟩
   | inl b=>exact uxN f height (e₂ b) (Finset.mem_inter.mp (mem₂ b)).2
 choose er erle L Ln Lb Lf using tails
 have budget:
   (∑ i,Fintype.card (FC (primary f i marks) s q T)) +
    (∑ j,Fintype.card (DG.acV (primary f (r j) marks) s 826 J (T+s*H))) +
    Fintype.card (ud2 (akX (ukc55 f).card (uiB55 f).card (uh655 f).card) s (J+s) T H (fun _=>318)) +
    Fintype.card (SU wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU wY (W f marks) s q T J d.natDegree (TS d)) +
    (∑ i,Fintype.card (FC (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ud7 (akX (ukc55 f).card (uiB55 f).card (uh655 f).card) s (J+s) T H (fun _=>318) ui7):=by
  rw[uzc _ s J _ (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact fy8
 have cover (i:I)(hi:i∈regular f): ∃ j,r j=i/\(826:ℕ)=ae2:=by
  obtain⟨j,hj⟩:=ronto i hi
  exact⟨j,hj,rfl⟩
 have HO (i:I)(non:abw f i marks≠0):
   (∃ j,r j=i/\826=abw f i marks)\/(∃ j,e j=i/\318=abw f i marks):=by
  by_cases hr:i∈regular f
  ·obtain⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(ueH (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈uhD55 f
  ·have hmiss:=(uyf (marks:=marks) f i hf).symm
   rw[ur555] at hf
   rcases Finset.mem_union.mp hf with h₂ | h₁
   ·obtain⟨j,hj⟩:=onto₂ i h₂
    exact Or.inr ⟨Sum.inr (Sum.inl j),hj,hmiss⟩
   ·by_cases t:i∈uh655 f
    ·obtain⟨j,hj⟩:=onto₄ i t
     exact Or.inr ⟨Sum.inr (Sum.inr j),hj,hmiss⟩
    obtain⟨j,hj⟩:=onto₁ i (Finset.mem_sdiff.mpr ⟨h₁,t⟩)
    exact Or.inr ⟨Sum.inl j,hj,hmiss⟩
  ·simp[abw,hr,hf] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain⟨Q,E,qn,qd,Di,seed,wt,ord,van⟩:=uti
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) ae2 f.k
  (fun i=>primary f i marks) (fun i=>abw f i marks)
  (fun _=>826) (fun _=>318) er cover HO f.fc f.F f.eq height f.irreducible f.slope f.invariant
  f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun i=>(ueH (marks:=marks) f _ (rmem i)).1)
  (fun i=>(ueH (marks:=marks) f _ (rmem i)).2.1)
  L ui7 (fun i=>by cases i<;>simp[ui7]<;>omega) Ln erle Lb Lf (by
   intro i
   cases i with
   | inl a=>exact(uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
   | inr t=>cases t with
    | inr c=>exact(uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ c)).2).1).2.1
    | inl b=>exact(ukj.mp (Finset.mem_inter.mp (mem₂ b)).2).2.1) budget
 rw[Fintype.card_fin] at Di
 exact⟨Q,E,qn,qd,Di,seed,wt,ord,van⟩
noncomputable def uo2 {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(tau h J T:ℕ)(marks:Bool:=true):ℤ:=
 let s:=ai1
 let H:=mixed q f.F
 let lhs:=
  (∑ i,Fintype.card (FC (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (DG.acV 3566 s 826 J (T+s*H)) +
  Fintype.card (ud2 (akX (ukc55 f).card (uiB55 f).card (uh655 f).card) s (J+s) T H (fun _=>318)) +
  a1X wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=a1X wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (FC (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (akX (ukc55 f).card (uiB55 f).card (uh655 f).card) s (J+s) T H (fun _=>318) ui7)
 (rhs:ℤ)-lhs
theorem uzW{u₀ u₁:I->K}{q:ℕ}{marks:Bool}
  (f:Model u₀ u₁ q)(d:K[X][X]):
  ajm f d marks ↔
   0 < uo2 f d.natDegree (TS d) aZk (ad0 q) marks:=by
 unfold ajm aQ2 uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def XK(q T H m k:ℕ):ℤ:=
 (rankKerD m 1830:ℤ)*(T+1)-q*tH m 1830 -
  ((rankKerD (m-k) 1829:ℤ)*((T:ℤ)-H+1)-q*tH (m-k) 1829)
def aZe(q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=XK q T H 2740 2
 let a:=XK q T H 2740 1
 2097152*c+(n₀:ℤ)*(XK q T H 2740 0-c)+n₁*(a-c) +
  n₃*(XK q T H 3526 3-c)+nReg*(XK q T H 3566 2-c) +
  nFin*(XK q T H 3058 2-c)+nSh*(XK q T H 3058 1-a)
theorem uzF{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(f:Model u₀ u₁ q)(T H:ℕ)
  (cap: ∀ i,f.k i<=3):
  (∑ i,XK q T H (primary f i marks) (f.k i)) =
   aZe q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB55 f).card (uno55 f).card:=by
 let c:=XK q T H 2740 2
 let a:=XK q T H 2740 1
 have term (i:I):
   XK q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then XK q T H 2740 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then XK q T H 3526 3-c else 0) +
    (if i∈regular f then XK q T H 3566 2-c else 0) +
    (if i∈uiB55 f then XK q T H 3058 2-c else 0) +
    (if i∈uno55 f then XK q T H 3058 1-a else 0):=by
  have hi:=cap i
  by_cases deep:i∈uiB55 f
  ·obtain⟨kd,ex,_⟩:=ukj.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=>(Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ uno55 f:=fun h=>(by decide:(2:ℕ)≠1)
    (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
   simp[primary,ur555,three,kd,nr,deep,ns,c,base,agw]
  by_cases sh:i∈uno55 f
  ·obtain⟨kd,ex,_⟩:=uir.mp (Finset.mem_inter.mp sh).2
   simp[primary,ur555,three,regular,kd,deep,sh,c,a,base,agw]<;>ring
  interval_cases k:f.k i<;>
   simp[primary,ur555,regular,three,deep,sh,k,c,a,base,ae2,ajA]<;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,<- Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  ahk.ahW,count,aZe]
 rfl
private theorem dxY(q T H m k:ℕ)(height:H<=T)
  (p:q*(1830+2*m)<=T+1)(c:q*(1829+2*(m-k))<=T-H+1):
  (Fintype.card (FC m 1830 q T):ℤ)-Fintype.card (FC (m-k) 1829 q (T-H)) =
   XK q T H m k:=by
 have a:=TB m 1830 q T p
 have b:=TB (m-k) 1829 q (T-H) c
 unfold XK
 zify [height] at a b
 omega
theorem uzG{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(H:ℕ)(height:H<=42*q)(cap: ∀ i,f.k i<=3):
  let T:=ad0 q
  ((∑ i,Fintype.card (FC (primary f i marks) 1830 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (FC (primary f i marks-f.k i) 1829 q (T-H)):ℕ):ℤ) =
   aZe q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB55 f).card (uno55 f).card:=by
 intro T
 have aIp:30000*q<=T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ)(hm:m<=12000):
   H<=T/\q*(1830+2*m)<=T+1/\q*(1829+2*(m-k))<=T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>lia
 have eq (i:I):(Fintype.card (FC (primary f i marks) 1830 q T):ℤ) -
   Fintype.card (FC (primary f i marks-f.k i) 1829 q (T-H)) =
   XK q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks<=12000:=by unfold primary;split_ifs<;>decide
  obtain⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact dxY q T H _ _ h p c
 rw[<- uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,<- Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1))=683064:=by
 decide+kernel
private theorem uf7:
  (∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(3*(i:ℤ)+9990+5*i+1))=7733493728:=by
 decide+kernel
private theorem uzZ(n T H:ℕ)(ht:H<=T):
  (Fintype.card (ud2 (Fin n) 1830 9990 T H (fun _=>318)):ℤ) -
   Fintype.card (ud7 (Fin n) 1830 9990 T H (fun _=>318) (fun _=>3)) <=
   n*(2049192*((T:ℤ)+1)+7733493728*H):=by
 have single:
   (∑ i:Fin 318,(((ugH 1830 9990 T H i.val).card:ℤ)-(ugN 1830 9990 T H 3 i.val).card)) <=
    2049192*((T:ℤ)+1)+7733493728*H:=by
  have hsum:(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(9990+5*(i:ℤ)+1)*H)) =
    2049192*((T:ℤ)+1)+7733493728*H:=by
   have hsplit:(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(9990+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(3*(i:ℤ)+9990+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[ar8,ar8]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=9990+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((1830:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 1830 9990 T H (fun _=>318)):ℤ) =
   (n:ℤ)*(∑ i:Fin 318,((ugH 1830 9990 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 1830 9990 T H (fun _=>318) (fun _=>3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 318,((ugN 1830 9990 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(1*(i:ℤ)+9990+5*i+1))=7506243402:=by
 decide+kernel
private theorem usb(n T H:ℕ)(ht:H<=T):
  (Fintype.card (ud2 (Fin n) 1830 9990 T H (fun _=>318)):ℤ) -
   Fintype.card (ud7 (Fin n) 1830 9990 T H (fun _=>318) (fun _=>1)) <=
   n*(683064*((T:ℤ)+1)+7506243402*H):=by
 have single:
   (∑ i:Fin 318,(((ugH 1830 9990 T H i.val).card:ℤ)-(ugN 1830 9990 T H 1 i.val).card)) <=
    683064*((T:ℤ)+1)+7506243402*H:=by
  have hsum:(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(9990+5*(i:ℤ)+1)*H)) =
    683064*((T:ℤ)+1)+7506243402*H:=by
   have hsplit:(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(9990+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 318,((1830:ℤ)+2*i+1)*(1*(i:ℤ)+9990+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uza];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[ar8,ar8]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=9990+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((1830:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 1830 9990 T H (fun _=>318)):ℤ) =
   (n:ℤ)*(∑ i:Fin 318,((ugH 1830 9990 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 1830 9990 T H (fun _=>318) (fun _=>1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 318,((ugN 1830 9990 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem aO0(n₁ n₂ n₄ T H:ℕ)(ht:H<=T):
  (Fintype.card (ud2 (akX n₁ n₂ n₄) 1830 9990 T H (fun _=>318)):ℤ) -
   Fintype.card (ud7 (akX n₁ n₂ n₄) 1830 9990 T H (fun _=>318) ui7) <=
   n₁*(2049192*((T:ℤ)+1)+7733493728*H) +
   n₂*(683064*((T:ℤ)+1)+7506243402*H) +
   n₄*(683064*((T:ℤ)+1)+7506243402*H):=by
 have a:=uzZ n₁ T H ht
 have b:=usb n₂ T H ht
 have c:=usb n₄ T H ht
 conv_lhs=>rhs;rw[Fintype.card_sigma]
 conv_lhs=>lhs;rw[Fintype.card_sigma]
 rw[Fintype.card_sigma,Fintype.card_sigma] at a b c
 simp only[akX,Fintype.sum_sum_type,ui7,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b c ⊢
 rw[add_sub_add_comm,add_sub_add_comm]
 rw[<-add_assoc];exact add_le_add (add_le_add a b) c
def OO(n₀ n₁ n₃ E f:ℤ):ℤ:=
 11555282183-1652*(n₀+n₁+E)-80*n₃+636*f
def afL(q h:ℕ)(W tau:ℤ):ℤ:=
 let T:ℤ:=965676790*q
 (W+1)*((T+1)*14938711-q*74615128245-h*1022252335) -
  (T+1)*78239544434313510+q*482100593113453401370+h*9727834530762669635 -
  tau*((T+1)*1022252335-q*9277196131585-h*935617077985)
def afK(q H h:ℕ)(W WF tau:ℤ):ℤ:=
 let T:ℤ:=965676790*q
 (W-WF+2)*((T-H+1)*14923232-q*74500506429-h*1020577885) -
  (T-H+1)*78119354885222342+q*481120473745294661214+h*9707084646209684825 -
  tau*((T-H+1)*1020577885-q*9257407477825-h*933574247765)
def aQZ(q H:ℕ)(n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=965676790*q
 let c:=XK q T H 2740 2
 let a:=XK q T H 2740 1
 2097152*c+n₀*(XK q T H 2740 0-c)+n₁*(a-c) +
  n₃*(XK q T H 3526 3-c)+nReg*(XK q T H 3566 2-c) +
  f*(XK q T H 3058 1-a) +
  nReg*3042984*((T:ℤ)+1830*H+1)+f*(2049192*((T:ℤ)+1)+7733493728*H)-r₄*(1366128*((T:ℤ)+1))
def KX(q H h:ℕ)(t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=OO n₀ n₁ n₃ E f
 afL q h W tau-afK q H h W (t+5242874) tau -
  2*aQZ q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def ai0(q:ℕ)(t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(8160+1830)+1830*tau<=OO n₀ n₁ n₃ E f) /\
 (1048575*(8160+1830-5)+1829*tau<=OO n₀ n₁ n₃ E f-(t+5242874)) /\
 0 < KX q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau /\
 0 < KX q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau /\
 0 < KX q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem uzJ(q H h:ℕ)(hq:q=1\/q=2)
  (_lo:5*q<=H)(hi:H<=42*q)(seed:h+5*q<=H)
  (t n₀ n₁ n₃ E f r₄ tau:ℤ)(positive:ai0 q t n₀ n₁ n₃ E f r₄ tau):
  0 < KX q H h t n₀ n₁ n₃ E f r₄ tau:=by
 obtain⟨_,_,p₀,p₁,p₂⟩:=positive
 have eq:37*(q:ℤ)*KX q H h t n₀ n₁ n₃ E f r₄ tau =
   (42*(q:ℤ)-H)*KX q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   ((H:ℤ)-5*q-h)*KX q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   h*KX q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau:=by
  unfold KX afL afK aQZ XK
  push_cast
  ring
 have qp:0<q:=by omega
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! jR
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) jR
 rcases(show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p₀;have bp:=mul_nonneg b p₁.le;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_pos e p₁;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_nonneg b p₁.le;have cp:=mul_pos e p₂;omega
def an8{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(tau:ℕ)(marks:Bool:=true):Prop:=
 ai0 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (tM f) (uhD55 f).card (uh655 f).card tau
private theorem uf1(r n₀ n₁ n₃ E f:ℕ)(part:n₀+n₁+n₃+r+E=2097152):
  (acP r n₃ f:ℤ)=OO n₀ n₁ n₃ E f:=by
 have nz:1<=2*(base*GJ+(ae2*r+ajA*n₃)+agw*f):=
  (by decide:1<=2*(base*GJ)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold acP OO
 push_cast [Nat.cast_sub nz]
 norm_num[base,GJ,ae2,ajA,agw]
 lia
private theorem uzg(q W WF tau:ℕ)(n₀ n₁ n₃ E f r₄:ℤ)
  (w:(W:ℤ)=OO n₀ n₁ n₃ E f)
  (pass:ai0 q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f r₄ tau):
  1048575*(8160+1830)+1830*tau<=W/\1048575*(8156+1829)+1829*tau<=W-WF/\WF<=W:=by
 obtain⟨sr,cr,_,_,_⟩:=pass
 rw[<- w] at sr cr
 exact⟨by omega,by omega,by omega⟩
private theorem dyU(q H h:ℕ)(hq:q=1\/q=2)(height:H<=42*q)(bound:h+5*q<=H):
  q*(8160+1830)+h*1830<=ad0 q+1/\q*(8160+1830-5)+h*1829<=ad0 q-H+1/\H<=ad0 q:=by
 rcases hq with rfl | rfl<;>simp only[ad0]<;>omega
private theorem upv(q h W tau:ℕ):
  ag4 1048575 W 1830 q (ad0 q) 8160 tau h 1=afL q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[Vi]
 norm_num[afL,ad0]
private theorem upn(q H h W WF tau:ℕ)(hWF:WF<=W)(hH:H<=ad0 q):
  ag4 1048575 (W-WF) 1829 q (ad0 q-H) 8156 tau h 2 =
   afK q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[VA]
 norm_num[afK,ad0,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem uzH{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  (cap: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+tM f=2097152:=by
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain⟨hu,hok⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
 have part:=ucg.aUN (Finset.univ:Finset I) f.k cap (fun _=>1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,ahk.ahW,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 unfold tM
 omega
private theorem uzd(W WF:ℤ)(q H h:ℕ)
  (t n₀ n₁ n₃ nReg E f r₄ tau:ℤ)(part:n₀+n₁+n₃+nReg+E=2097152)
  (ww:W=OO n₀ n₁ n₃ E f)(tw:WF=t+5242874):
  afL q h W tau-afK q H h W WF tau-2*aQZ q H n₀ n₁ n₃ nReg f r₄ =
   KX q H h t n₀ n₁ n₃ E f r₄ tau:=by
 unfold KX
 have rr:nReg=2097152-n₀-n₁-n₃-E:=by omega
 rw[ww,tw,rr]
private theorem umo:
  rankKerD 2738 1829=10157721199/\tH 2738 1829=25504993160587:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem umn:
  rankKerD 2739 1829=10166069665/\tH 2739 1829=25532435072860:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem cqh:
  rankKerD 2740 1829=10174421790/\tH 2740 1829=25559897029135:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem bxV:
  rankKerD 2740 1830=10178591465/\tH 2740 1830=25574635664835:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem usM:
  rankKerD 3564 1829=18300266890/\tH 3564 1829=55686366163935:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem cqi:
  rankKerD 3566 1830=18330879826/\tH 3566 1830=55810632900615:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem usO:
  rankKerD 3526 1830=17878544966/\tH 3526 1830=53969192862455:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem usN:
  rankKerD 3523 1829=17837214489/\tH 3523 1829=53802579174892:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem umq:
  rankKerD 3058 1830=13021417496/\tH 3058 1830=35369132735183:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem usL:
  rankKerD 3056 1829=12996957964/\tH 3056 1829=35280651207095:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem umr:
  rankKerD 3057 1829=13006469992/\tH 3057 1829=35314835961158:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
attribute [local irreducible] rankKerD tH in
private theorem uzh(q H:ℕ)(hq:q=1\/q=2)(height:H<=42*q):
  let T:=ad0 q
  XK q T H 3058 2-XK q T H 2740 2 +
   (683064*((T:ℤ)+1)+7506243402*H) <=
  XK q T H 3058 1-XK q T H 2740 1 +
   (2049192*((T:ℤ)+1)+7733493728*H):=by
 rcases hq with rfl | rfl<;>
  norm_num[ad0,XK,umq.1,umq.2,usL.1,usL.2,
   umo.1,umo.2,umn.1,umn.2,bxV.1,bxV.2,
   umr.1,umr.2]<;>omega
theorem uzX{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)(f:Model u₀ u₁ q)
  (wfLo:5242874<=f.WF)(height:mixed q f.F<=42*q)
  (cap: ∀ i,f.k i<=3)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:an8 f d.natDegree marks):ajm f d marks:=by
 let H:=mixed q f.F
 let h:=TS d
 let T:=ad0 q
 let tau:=d.natDegree
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:=count f.k 0
 let n₁:=count f.k 1
 let n₃:=count f.k 3
 let nR:=(regular f).card
 let n₄:=(uh655 f).card
 let nF:=(uhD55 f).card
 let nE:=tM f
 let wt:=W f marks
 have part:n₀+n₁+n₃+nR+nE=2097152:=uzH cap
 have intPart:(n₀:ℤ)+n₁+n₃+nR+nE=2097152:=by exact_mod_cast part
 have weight:(wt:ℤ)=OO n₀ n₁ n₃ nE nF:=
  uf1 nR n₀ n₁ n₃ nE nF part
 obtain⟨sr,cr,hW⟩:=uzg q wt f.WF tau n₀ n₁ n₃ nE nF n₄ weight pass
 have seed:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have Hhi:H<=42*q:=height
 obtain⟨sT,cT,hT⟩:=dyU q H h hq Hhi seed
 have src:=(ufl 1048575 wt 1830 q T 8160 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 1829 q (T-H) 8156 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=aO0 (ukc55 f).card (uiB55 f).card (uh655 f).card T H hT
 have rr:(Fintype.card (DG.acV 3566 1830 826 8160 (T+1830*H)):ℤ)
   = 3042984*((T:ℤ)+1830*H+1):=by
  rw[DG.aUG 3566 1830 826 8160 _ (by decide) (by decide)]
  norm_num[uf4.cbS,Nat.cast_mul,Nat.cast_add]
 have zt:0<=t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[<- uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply(uzW f d).mpr
 unfold uo2
 simp only[ai1,aZk,show wY=1048575 from rfl,
  show 1830-1=1829 by decide,show 8160-4=8156 by decide,
  show 8160+1830=9990 by decide,Nat.cast_add,Nat.cast_mul]
 unfold aQZ at positive
 unfold aZe at p
 dsimp only[T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,ad0] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (uzh q H hq Hhi)
  (Int.natCast_nonneg (uiB55 f).card)
 dsimp only[H,ad0] at deepBound
 rw[uASu55,Nat.cast_add] at positive
 rw[rr]
 rw[uAX755,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (uh655 f).card) (Int.natCast_nonneg (mixed q f.F))
 linarith only[src,cof,p,ex,positive,deepBound,hn]
def uos(q:ℕ)(corner:Fin 3)(t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 KX q (![5*q,42*q,42*q] corner) (![0,0,37*q] corner) t n₀ n₁ n₃ E f r₄ tau
attribute [local irreducible] rankKerD tH in
theorem ux3(q:ℕ)(hq:q=1\/q=2)(corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hn0:0<=n₀)(hn1:0<=n₁)(hn3:0<=n₃)(hE:0<=E)(htau:0<=tau)
  (hf:0<=f)(hr:0<=r₄)(hfail:uos q corner t n₀ n₁ n₃ E f r₄ tau<=0):
  -1138774283903+4000000*t+8952820*n₀+4475430*n₁-4446075*n₃-448826*tau+239696*f+732352*r₄+0*E<=0:=by
 rcases hq with rfl | rfl<;>fin_cases corner<;>
  norm_num[KX,afL,afK,OO,aQZ,XK,uos,
   umq.1,umq.2,umr.1,umr.2,
   umo.1,umo.2,umn.1,umn.2,cqh.1,cqh.2,
   bxV.1,bxV.2,usM.1,usM.2,cqi.1,cqi.2,
   usO.1,usO.2,usN.1,usN.2] at hfail<;>
  linarith only[hfail,hn0,hn1,hn3,hE,htau,hf,hr]
private theorem bQC(q:ℕ)(hq:q=1\/q=2)(corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}(hn0:0<=n₀)(hn1:0<=n₁)(hn3:0<=n₃)(hE:0<=E)
  (htau:0<=tau)(hf:0<=f)(hr:0<=r₄)
  (tauCap:tau<=434716)(fCap:f<=55000)
  (sumCap:n₀+n₁<=268840)(extCap:E+3*n₃<=299640)
  (hh:4344041*262144+10000000+448826*tau<=4000000*t+8952820*n₀+4475430*n₁-4446075*n₃+239696*f+732352*r₄-0*E):0<uos q corner t n₀ n₁ n₃ E f r₄ tau:=by
 by_contra! jR
 have hc:=ux3 q hq corner hn0 hn1 hn3 hE htau hf hr jR
 linarith only[hc,hh,htau,hf,hr,hE,hn0,hn1,hn3,tauCap,fCap,sumCap,extCap]
theorem uxc(q:ℕ)(hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0<=t)(hthi:t<=434716)
  (hn0:0<=n₀)(hn1:0<=n₁)(hn3:0<=n₃)(hE:0<=E)(htau0:0<=tau)
  (h01:t+2*(n₀+n₁)<=537680)(hEn3:E+n₃<=299640)(htau_le:tau<=t)
  (hf:0<=f)(hr:0<=r₄)(hr_le:r₄<=f)
  (nzc:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(ev47:E+3*n₃<=299640)
  (sh69:1000*t+1278*(2*n₀+n₁)<=319555000+1210*n₃)(fCap:f<=55000)
  (hineq:4344041*262144+10000000+448826*tau<=4000000*t+8952820*n₀+4475430*n₁-4446075*n₃+239696*f+732352*r₄-0*E):
  ai0 q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold ai0
 refine⟨?_,?_,?_⟩
 ·unfold OO;linarith only[hn0,hn1,hn3,hf,htau_le,sh69,ev47]
 ·unfold OO;linarith only[hn0,hn1,hn3,hf,htau_le,sh69,ev47]
 ·have sx:n₀+n₁<=268840:=by clear*-ht0 h01;omega
  exact⟨bQC q hq 0 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) fCap sx ev47 hineq,
   bQC q hq 1 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) fCap sx ev47 hineq,
   bQC q hq 2 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) fCap sx ev47 hineq⟩
private theorem uzL{u₀ u₁:I->K}{q:ℕ}(_f:Model u₀ u₁ q):
  2097152*(42*q)+axv q <=
   5940000000000000000*q-500000000*q-acI q-acH q:=by
 unfold acI acH
 simp only[axv]
 omega
private theorem uxt{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):
  (regular f).card<=2097152:=
 (Finset.card_le_univ _).trans (le_of_eq ahk.ahW)
theorem uzB{u₀ u₁:I->K}{q:ℕ}{marks:Bool}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5677590)
  (height:mixed q f.F<=42*q)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3)(ev:tM f+3*(three f).card<=299640)
  (smallOnes:count f.k 1<=262535)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (fy8:ajm f den marks):
  PC u₀ u₁ q S P Az
   (5940000000000000000*q-500000000*q-acI q-acH q):=by
 have many: ∀ z∈S,GJ<=(Az z).card:=by
  intro z hz
  obtain⟨d⟩:=native z hz
  exact(by decide:GJ<=ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H<=ad0 q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 f den red
  ai1 aZk (ad0 q) H (by decide) hT (by decide) le_rfl wf fy8
 have comb:(uhD55 f).card<=55000:=by
  rw[u2x55]
  exact min_le_left _ _
 have qw':tG Q' wY<=aQY:=ufw wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree<=azc q:=
  (zcap' j a).trans (uyx q H height)
 have van' (z:K)(hz:z∈S)(he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain⟨d⟩:=native z hz
  have pd:(P z).natDegree<=wY:=d.message ▸ d.D.hPdeg
  have onF:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- d.message,<- d.aed]
   unfold lY.kA.F
   exact d.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- d.fitSet,d.fullFits,d.message,d.received]
  exact root' z he (P z) (Az z) pd onF fit (a5z (marks:=marks) d (many z hz))
 have deficit' (z:K)(hz:z∈S):
   (tG Q' wY:ℤ) -
    (∑ i∈Az z,(Da Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(base:ℤ)*((Az z).card-(ubx.A:ℤ))<=aQ7:=by
  obtain⟨d⟩:=native z hz
  have ch:G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574 - ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   uld.uz9 d cap
  have forced:three f⊆Az z:=upI d
  have eq:(uhD55 f).card<=(Az z∩uhD55 f).card+55000:=by omega
  have hdef:=ufv _ f.WF _ _ _ _ _ _ _ _ weight' eq wf (gap z hz) ch
   (bGd (marks:=marks) forced cap
    (fun i=>Da Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
  have hA:(GJ:ℤ)<=(ubx.A:ℤ):=by decide
  have dLU:(0:ℤ)<=2*(base:ℤ):=by decide
  nlinarith only[hdef,hA,dLU]
 have ticket:adN u₀ u₁ q (S \ E') P Az (axv q):=
  adN.lineOrder Q' base byH (azc q) aQY aQ7 (usQ q)
   (uzE q hq) qn' qd' zc' qw'
   (fun z hz=>van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>deficit' z (Finset.mem_sdiff.mp hz).1)
 refine⟨E',1,fun _=>S \ E',fun _=>axv q,fun _=>Finset.sdiff_subset, ?_,fun _=>ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E'
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one]
  exact(Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (uxt f) height)) _).trans (uzL f)
end ProximityPrize.SubmissionBinaryLower.ufn.ecf
end
end ProofsBetaMarkedPayer70
