import ProximityPrize.SubmissionBinaryLower.Mid72
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
section ProofsTFrame70
set_option maxHeartbeats 1200000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh jZ
lemma bWx{j l:ℕ}(W:l+2<=j)(hl:4<=j){i b k r e w g a z u n D t y F c m h d₁:ℤ}
  (s:uuC i a h t y F g e c m k w r)
  (OT:0<=b/\b<=i)
  (so:b-3*i<=2*k-w)
  (A:(2:ℤ)^j∣g)(zd:(2:ℤ)^j∣z)(S:0<=g)(zn:0<=z)
  (C:0<g->z=0)(R:0<=d₁)
  (G:(2:ℤ)^l*u=z+k-r+w)(H:-(u%2)<=D)
  (q:0<g->c<g->0<a+2*g-w-r ->
    u=0/\n-n%2<=D/\min (a+2*g-w-r) (g+d₁-c)<=(2:ℤ)^l*n):
  Frame j l i b 0 k r e w g a z u n D /\
  (g=0->i=1\/(0:ℤ)=1->e=0)/\(g=0->r=1->w=1->k<=1):=by
 have il:=s.low
 have el:=s.src
 have⟨rn,kn,_⟩:=s.basic S
 have st:Site i b 0 k r e w:=⟨by omega,OT.2,OT.1,le_rfl,by omega,
  by omega,by omega,s.agX,rn,kn,by omega⟩
 have sh (hg:g=0)(hr:r=1)(hw:w=1):k<=1:=by
  have:=(s.aW6 hg).2.1
  have:=s.agX
  omega
 have v (hg:g=0)(hv:i=1\/(0:ℤ)=1):e=0:=s.zero hg (hv.resolve_right oQ)
 refine⟨?_,v,sh⟩
 have p:0<(2:ℤ)^l:=by positivity
 have J:(2:ℤ)*2^l∣2^j:=by
  rw[mul_comm,<-pow_succ]
  exact pow_dvd_pow _ oT
 refine⟨st,s.alW,zn,A,zd,G,H,?_⟩
 simp only[cond_true,show (0:ℤ)≠1 by decide,false_implies,true_and,and_true,mul_zero,sub_zero]
 by_cases I:g=0
 ·obtain⟨wi,_,ww⟩:=s.aW6 I
  exact Or.inl ⟨I,wi,ww,edc p (J.trans zd)
    (by linarith only[G]:(2:ℤ)^l*u=z+(k-r+w)) H⟩
 have o:0<g:=by omega
 have g8:4*(2:ℤ)^l<=g:=by
  apply Int.le_of_dvd o
  have Q:(4:ℤ)*2^l=2^(l+2):=by rw[pow_add];ring
  rw[Q]
  exact dvd_trans (pow_dvd_pow _ W) A
 have gg:16<=g:=Int.le_of_dvd o ((pow_dvd_pow (2:ℤ) (show 4<=j by omega)).trans A)
 have z0:=C o
 right
 refine⟨by omega,z0,?_⟩
 by_cases E:g<=c
 ·have⟨fr,fw⟩:=s.bab o E
  left
  exact⟨by omega,.inr oT,.inl oT,.inl oT,by omega⟩
 have B:c<g:=by omega
 have M:=s.alW
 by_cases L:0<a+2*g-w-r
 ·have⟨un,nd,pm⟩:=q o B L
  rw[un,mul_zero] at G
  have K:k=r-w:=by omega
  have O:=s.poly
  have P:2*c<=r+i:=by have:=s.pay;have:=s.first;omega
  by_cases d:2*g<=w+r
  ·by_cases lr:w<=r
   ·left
    exact⟨by omega,.inl d,.inr d,.inl oT,by omega⟩
   have m1:=s.bAx o B K
   have T:w<=r+i:=by omega
   left
   exact⟨by omega,.inl d,.inr d,.inl T,by omega⟩
  have N:g-(2:ℤ)^l*D<=r+i:=by
   by_cases ok:g<=r+i
   ·have V:0<=D:=by rw[un] at H;omega
    have:=mul_nonneg p.le V
    omega
   have f:w-g+(2:ℤ)^l<=i:=by omega
   exact eg3 p (J.trans A) P O R M f
    (mul_le_mul_of_nonneg_left nd p.le) pm
  have pn:0<n:=by
   by_contra! U
   exact(not_le_of_gt (lt_min L oT)) (pm.trans (mul_nonpos_of_nonneg_of_nonpos p.le U))
  right;left
  refine⟨K,N,un,pn,?_⟩
  rcases min_le_iff.mp pm with x|x
  ·exact .inl oT
  ·exact .inr oT
 by_cases rw:r<w
 ·right;right
  simpa only[show (0:ℤ)≠1 by decide,false_implies,and_true,mul_zero,sub_zero] using s.bQo oT B oT rw
 left
 exact⟨by omega,.inl oT,.inr oT,.inl oT,by omega⟩
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTFrame70
section ProofsTMoveShape69
set_option maxHeartbeats 1200000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh jZ
lemma l4m{i b k r e w g a z u n D t y F c m h d₁:ℤ}
  (s:uuC i a h t y F g e c m k w r)
  (OT:0<=b/\b<=i)
  (so:b-3*i<=2*k-w)
  (B:(2:ℤ)^9∣g)(zd:(2:ℤ)^9∣z)(O:0<=g)(U:0<=z)
  (v:0<g->z=0)(M:0<=d₁)
  (G:64*u=z+k-r+w)(I:-(u%2)<=D)
  (o:0<g->c<g->0<a+2*g-w-r ->
    u=0/\n-n%2<=D/\min (a+2*g-w-r) (g+d₁-c)<=64*n):
  0<=53*k+53*r-106*e-10*w-53*g+63*i+0*b+53*(64*D)+142*(if 0<g then e else 0):=by
 have il:=s.low
 have W:=s.src
 have⟨rn,kn,_⟩:=s.basic O
 have S:Site i b 0 k r e w:=⟨by omega,OT.2,OT.1,le_rfl,by omega,
  by omega,by omega,s.agX,rn,kn,by omega⟩
 have R (hg:g=0)(hr:r=1)(hw:w=1):k<=1:=by
  have:=(s.aW6 hg).2.1
  have:=s.agX
  omega
 have p (hg:g=0)(hv:i=1\/(0:ℤ)=1):e=0:=s.zero hg (hv.resolve_right oQ)
 suffices N:Frame 9 6 i b 0 k r e w g a z u n D by
  have pay:=hKR p R N oQ oQ oQ oQ rfl
  norm_num at pay
  simpa using pay
 refine⟨S,s.alW,U,B,zd,by norm_num;exact G,I,?_⟩
 norm_num
 by_cases E:g=0
 ·obtain⟨wi,_,ww⟩:=s.aW6 E
  left
  refine⟨E,wi,ww,?_⟩
  have j:=edc (show (0:ℤ)<64 by decide) (show 2*64∣z from dvd_trans (by decide:(2:ℤ)*64∣2^9) zd)
   (by linarith only[G]:64*u=z+(k-r+w)) I
  clear*-j
  omega
 have l:0<g:=by omega
 have C:512<=g:=Int.le_of_dvd l B
 have T:=v l
 right
 refine⟨by omega,T,?_⟩
 by_cases A:g<=c
 ·have⟨fr,fw⟩:=s.bab l A
  left
  exact⟨by omega,.inr oT,.inl oT,.inl oT,by omega⟩
 have q:c<g:=by omega
 have J:=s.alW
 by_cases Q:0<a+2*g-w-r
 ·have⟨un,nd,pm⟩:=o l q Q
  have H:k=r-w:=by omega
  have K:=s.poly
  have L:2*c<=r+i:=by have:=s.pay;have:=s.first;omega
  by_cases d:2*g<=w+r
  ·by_cases lr:w<=r
   ·left
    exact⟨by omega,.inl d,.inr d,.inl oT,by omega⟩
   have m1:=s.bAx l q H
   have P:w<=r+i:=by omega
   left
   exact⟨by omega,.inl d,.inr d,.inl P,by omega⟩
  have f:w-g+64<=i:=by omega
  have V:=eg3 (show (0:ℤ)<64 by decide)
   (dvd_trans (show (2:ℤ)*64∣2^9 by decide) B) L K M J f
   (mul_le_mul_of_nonneg_left nd (show (0:ℤ)<=64 by decide)) pm
  right;left
  refine⟨H,by omega,un,by omega,?_⟩
  rcases min_le_iff.mp pm with x|x
  ·exact .inl oT
  ·exact .inr oT
 by_cases rw:r<w
 ·right;right
  exact s.bQo oT q oT rw
 left
 exact⟨by omega,.inl oT,.inr oT,.inl oT,by omega⟩
lemma l4n{i b k r e w g a z u n D t y F c m h d₁:ℤ}
  (s:uuC i a h t y F g e c m k w r)
  (OT:0<=b/\b<=i)
  (so:b-3*i<=2*k-w)
  (C:(2:ℤ)^9∣g)(zd:(2:ℤ)^9∣z)(Q:0<=g)(W:0<=z)
  (A:0<g->z=0)(O:0<=d₁)
  (I:64*u=z+k-r+w)(K:-(u%2)<=D)
  (p:0<g->c<g->0<a+2*g-w-r ->
    u=0/\n-n%2<=D/\min (a+2*g-w-r) (g+d₁-c)<=64*n){cash:ℤ}(E:0<=cash)(j:8*k-4*w-34-31*i+a+e<=cash):
  0<=52*k+52*r-104*e-10*w-52*g+92*i+0*b+52*(64*D)+320*(if 0<g then e else 0)+cash:=by
 have il:=s.low
 have el:=s.src
 have⟨rn,kn,_⟩:=s.basic Q
 have U:Site i b 0 k r e w:=⟨by omega,OT.2,OT.1,le_rfl,by omega,
  by omega,by omega,s.agX,rn,kn,by omega⟩
 have T (hg:g=0)(hr:r=1)(hw:w=1):k<=1:=by
  have:=(s.aW6 hg).2.1
  have:=s.agX
  omega
 have q (hg:g=0)(hv:i=1\/(0:ℤ)=1):e=0:=s.zero hg (hv.resolve_right oQ)
 suffices P:Frame 9 6 i b 0 k r e w g a z u n D by
  have pay:=hKS q T P oQ oQ oQ oQ rfl E j
  norm_num at pay
  simpa using pay
 refine⟨U,s.alW,W,C,zd,by norm_num;exact I,K,?_⟩
 norm_num
 by_cases H:g=0
 ·obtain⟨wi,_,ww⟩:=s.aW6 H
  left
  refine⟨H,wi,ww,?_⟩
  have l:=edc (show (0:ℤ)<64 by decide) (show 2*64∣z from dvd_trans (by decide:(2:ℤ)*64∣2^9) zd)
   (by linarith only[I]:64*u=z+(k-r+w)) K
  clear*-l
  omega
 have o:0<g:=by omega
 have G:512<=g:=Int.le_of_dvd o C
 have V:=A o
 right
 refine⟨by omega,V,?_⟩
 by_cases B:g<=c
 ·have⟨fr,fw⟩:=s.bab o B
  left
  exact⟨by omega,.inr oT,.inl oT,.inl oT,by omega⟩
 have v:c<g:=by omega
 have L:=s.alW
 by_cases S:0<a+2*g-w-r
 ·have⟨un,nd,pm⟩:=p o v S
  have J:k=r-w:=by omega
  have M:=s.poly
  have N:2*c<=r+i:=by have:=s.pay;have:=s.first;omega
  by_cases d:2*g<=w+r
  ·by_cases lr:w<=r
   ·left
    exact⟨by omega,.inl d,.inr d,.inl oT,by omega⟩
   have m1:=s.bAx o v J
   have R:w<=r+i:=by omega
   left
   exact⟨by omega,.inl d,.inr d,.inl R,by omega⟩
  have f:w-g+64<=i:=by omega
  have bd:=eg3 (show (0:ℤ)<64 by decide)
   (dvd_trans (show (2:ℤ)*64∣2^9 by decide) C) N M O L f
   (mul_le_mul_of_nonneg_left nd (show (0:ℤ)<=64 by decide)) pm
  right;left
  refine⟨J,by omega,un,by omega,?_⟩
  rcases min_le_iff.mp pm with x|x
  ·exact .inl oT
  ·exact .inr oT
 by_cases rw:r<w
 ·right;right
  exact s.bQo oT v oT rw
 left
 exact⟨by omega,.inl oT,.inr oT,.inl oT,by omega⟩
