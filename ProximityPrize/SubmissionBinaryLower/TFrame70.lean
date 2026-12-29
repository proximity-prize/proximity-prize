import ProximityPrize.SubmissionBinaryLower.SiteCuts77
import ProximityPrize.SubmissionBinaryLower.PayD53
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.RatioBill69
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.ThinSite69
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" =>BinaryIRSProfile.Field
local notation "E" =>FractionRing K[X]
def uAYz (x:ℕ->ℚ) (z db dp dt cash:ℚ):Prop:=
 uwU x z db dp dt cash\/XiA x z db dp dt\/up6 x db dp cash
theorem moveErase {x:ℕ->ℚ} {z db dp dt cash:ℚ}
 (h:MovePlus x z db dp dt cash):uAYz x z db dp dt cash:=
 h.imp longErase (Or.imp ratioErase edgeErase)
def uoJ {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (r:K[X]):Prop:=
 ∀ (cut pole T₀:K[X]),T₀≠0->cut≠0->pole≠0->
  (∀ data:A.TerminalData B r,um0 data cut pole T₀)->
  MovePlus (terminalCoordinates A B r)
   ((uby.denominator (D.gj 2)).natDegree:ℚ)
   cut.natDegree pole.natDegree T₀.natDegree (ujD D cut pole)
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
theorem uDF3 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D y:ℤ}
 (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
 (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.determinantRoot
  (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
  s.secondNumerator s.leading s.secondDenominator u n D)
 (bz:kind=.zero->b=0) (dbn:0<=db)
 (tw:(s.finalSource+u)%4<=1) (yl: -2*((s.finalSource+u)%2)<=y)
 (ny:u=0->0<n->0<s.secondNumerator->n-n%2<=D/\D-8<=y/\
  (s.secondNumerator-2*s.finalSource<=y\/2*D-s.secondNumerator+2*s.finalSource<=y))
 (no:0<s.secondNumerator->kind.lowAllowance<=s.finalSource):
 let k:=s.determinantRoot
 let e:=s.finalSource
 let r:=2*s.terminalDenominator+e
 let g:=s.secondNumerator
 let w:=g-s.firstDirection
 let i:=kind.lowAllowance
 let v:=kind.threeCredit
 721*db+373*dp<=443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D+132*y/\
 0<=1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y/\
 0<=1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y:=by
 have ki:=ft.st.k
 have si:=ft.st.so
 have rn:=ft.st.rn
 have ii:=ft.st.ii
 have an:=ft.an
 have ha:4*(0:ℤ)<=s.leading:=by clear*-an;omega
 have hk:2*(0:ℤ)<=s.determinantRoot+kind.lowAllowance:=by clear*-ki;omega
 have hw:3*(0:ℤ)<=2*s.determinantRoot-(s.secondNumerator-s.firstDirection)+
  3*kind.lowAllowance-b-4*kind.threeCredit:=by clear*-si;omega
 have hr:3*(0:ℤ)<=2*s.terminalDenominator+s.finalSource+kind.lowAllowance:=by clear*-rn ii;omega
 refine ⟨?_,uDFw ft tw yl ny no ha hk hw hr (.inl rfl),uDFx ft tw yl ny no ha hk hw hr (.inl rfl)⟩
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 ·have p:=uBDc ft tw yl ny no ha hk hw hr (.inl rfl)
  simpa only [mul_zero,add_zero] using p
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have ord:=ft.ord
  have zd:=ft.zd
  norm_num at ord zd
  have hu:u%2=0:=by clear*-ord k r w zd;omega
  have hd:=ft.lo
  have bi:=ft.st.bi
  have lo:=raw.low
  have three:=raw.three
  have gg:=raw.noG
  clear*-hu hd k r w e gg lo three bi dbn an yl
  omega
 have so:=raw.so pr b ft.st.bi bz
 have ca:=raw.a
 have ck:=raw.det
 have cr:3*dt<=2*s.terminalDenominator+s.finalSource+kind.lowAllowance:=by
  have cb:=raw.b
  have a:=pr.first_factor
  have b1:=pr.first_source_simple
  have c:=pr.second_factor
  have cp:=pr.cross_polynomial_nonneg
  have q:=pr.D_eq
  clear*-ca cb a b1 c cp q ii
  omega
 have p:=uBDc ft tw yl ny no (c:=dt) (by clear*-ca;omega)
  (by clear*-ck;omega) (by clear*-so;omega) cr (.inr raw.three)
 clear*-p
 omega
end ProximityPrize.SubmissionBinaryLower.T60
end
section
section ProofsTFrame70
set_option maxHeartbeats 1200000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube
theorem FIj {j l:ℕ} (lj:l+2<=j) (hl:4<=j) {i b k r e w g a z u n D t y F c m h d₁:ℤ}
 (s:uuC i a h t y F g e c m k w r)
 (credit:0<=b/\b<=i)
 (so:b-3*i<=2*k-w)
 (gd:(2:ℤ)^j∣g) (zd:(2:ℤ)^j∣z) (gn:0<=g) (zn:0<=z)
 (cop:0<g->z=0) (fd:0<=d₁)
 (ho:(2:ℤ)^l*u=z+k-r+w) (lo:-(u%2)<=D)
 (near:0<g->c<g->0<a+2*g-w-r->
  u=0/\n-n%2<=D/\min (a+2*g-w-r) (g+d₁-c)<=(2:ℤ)^l*n):
 Frame j l i b 0 k r e w g a z u n D/\
 (g=0->i=1\/(0:ℤ)=1->e=0)/\(g=0->r=1->w=1->k<=1):=by
 have il:=s.low
 have el:=s.src
 have ⟨rn,kn,_⟩:=s.basic gn
 have st:Site i b 0 k r e w:=⟨by omega,credit.2,credit.1,le_rfl,by omega,
  by omega,by omega,s.parity,rn,kn,by omega⟩
 have sh (hg:g=0) (hr:r=1) (hw:w=1):k<=1:=by
  have:=(s.atZero hg).2.1
  have:=s.parity
  omega
 have node (hg:g=0) (hv:i=1\/(0:ℤ)=1):e=0:=s.zero hg (hv.resolve_right (by decide))
 refine ⟨?_,node,sh⟩
 have hh:0<(2:ℤ)^l:=by positivity
 have h2:(2:ℤ)*2^l∣2^j:=by
  rw[mul_comm,<-pow_succ]
  exact pow_dvd_pow _ (by omega)
 refine ⟨st,s.lead,zn,gd,zd,ho,lo,?_⟩
 simp only[cond_true,show (0:ℤ)≠1 by decide,false_implies,true_and,and_true,mul_zero,sub_zero]
 by_cases gz:g=0
 ·obtain ⟨wi,_,ww⟩:=s.atZero gz
  exact Or.inl ⟨gz,wi,ww,uAR7 hh (h2.trans zd)
   (by linarith only[ho]:(2:ℤ)^l*u=z+(k-r+w)) lo⟩
 have gp:0<g:=by omega
 have g8:4*(2:ℤ)^l<=g:=by
  apply Int.le_of_dvd gp
  have eq:(4:ℤ)*2^l=2^(l+2):=by rw[pow_add];ring
  rw[eq]
  exact dvd_trans (pow_dvd_pow _ lj) gd
 have gg:16<=g:=Int.le_of_dvd gp ((pow_dvd_pow (2:ℤ) (show 4<=j by omega)).trans gd)
 have z0:=cop gp
 right
 refine ⟨by omega,z0,?_⟩
 by_cases far:g<=c
 ·have ⟨fr,fw⟩:=s.atFar gp far
  left
  exact ⟨by omega,.inr (by omega),.inl (by omega),.inl (by omega),by omega⟩
 have cg:c<g:=by omega
 have al:=s.lead
 by_cases lf:0<a+2*g-w-r
 ·have ⟨un,nd,pm⟩:=near gp cg lf
  rw[un,mul_zero] at ho
  have kw:k=r-w:=by omega
  have cp:=s.poly
  have cr:2*c<=r+i:=by have:=s.pay;have:=s.first;omega
  by_cases wide:2*g<=w+r
  ·by_cases lr:w<=r
   ·left
    exact ⟨by omega,.inl wide,.inr wide,.inl (by omega),by omega⟩
   have m1:=s.atNear gp cg kw
   have h1:w<=r+i:=by omega
   left
   exact ⟨by omega,.inl wide,.inr wide,.inl h1,by omega⟩
  have bd:g-(2:ℤ)^l*D<=r+i:=by
   by_cases ok:g<=r+i
   ·have hz:0<=D:=by rw[un] at lo;omega
    have:=mul_nonneg hh.le hz
    omega
   have bound:w-g+(2:ℤ)^l<=i:=by omega
   exact uAVj hh (h2.trans gd) cr cp fd al bound
    (mul_le_mul_of_nonneg_left nd hh.le) pm
  have pn:0<n:=by
   by_contra! hn
   exact (not_le_of_gt (lt_min lf (by omega))) (pm.trans (mul_nonpos_of_nonneg_of_nonpos hh.le hn))
  right;left
  refine ⟨kw,bd,un,pn,?_⟩
  rcases min_le_iff.mp pm with x|x
  ·exact .inl (by omega)
  ·exact .inr (by omega)
 by_cases rw:r<w
 ·right;right
  simpa only[show (0:ℤ)≠1 by decide,false_implies,and_true,mul_zero,sub_zero] using s.atMain (by omega) cg (by omega) rw
 left
 exact ⟨by omega,.inl (by omega),.inr (by omega),.inl (by omega),by omega⟩
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTFrame70
section ProofsTMoveShape69
set_option maxHeartbeats 1200000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube
theorem uCYq {i b k r e w g a z u n D t y F c m h d₁:ℤ}
 (s:uuC i a h t y F g e c m k w r)
 (credit:0<=b/\b<=i)
 (so:b-3*i<=2*k-w)
 (gd:(2:ℤ)^9∣g) (zd:(2:ℤ)^9∣z) (gn:0<=g) (zn:0<=z)
 (cop:0<g->z=0) (fd:0<=d₁)
 (ho:64*u=z+k-r+w) (lo:-(u%2)<=D)
 (near:0<g->c<g->0<a+2*g-w-r->
  u=0/\n-n%2<=D/\min (a+2*g-w-r) (g+d₁-c)<=64*n):
 0<=53*k+53*r-106*e-10*w-53*g+63*i+0*b+53*(64*D)+142*(if 0<g then e else 0):=by
 have il:=s.low
 have el:=s.src
 have ⟨rn,kn,_⟩:=s.basic gn
 have st:Site i b 0 k r e w:=⟨by omega,credit.2,credit.1,le_rfl,by omega,
  by omega,by omega,s.parity,rn,kn,by omega⟩
 have sh (hg:g=0) (hr:r=1) (hw:w=1):k<=1:=by
  have:=(s.atZero hg).2.1
  have:=s.parity
  omega
 have node (hg:g=0) (hv:i=1\/(0:ℤ)=1):e=0:=s.zero hg (hv.resolve_right (by decide))
 suffices fm:Frame 9 6 i b 0 k r e w g a z u n D by
  have pay:=uAvy node sh fm (by decide) (by decide) (by decide) (by decide) rfl
  norm_num at pay
  simpa using pay
 refine ⟨st,s.lead,zn,gd,zd,by norm_num;exact ho,lo,?_⟩
 norm_num
 by_cases gz:g=0
 ·obtain ⟨wi,_,ww⟩:=s.atZero gz
  left
  refine ⟨gz,wi,ww,?_⟩
  have away:=uAR7 (show (0:ℤ)<64 by decide) (show 2*64∣z from dvd_trans (by decide:(2:ℤ)*64∣2^9) zd)
   (by linarith only[ho]:64*u=z+(k-r+w)) lo
  clear*-away
  omega
 have gp:0<g:=by omega
 have g512:512<=g:=Int.le_of_dvd gp gd
 have z0:=cop gp
 right
 refine ⟨by omega,z0,?_⟩
 by_cases far:g<=c
 ·have ⟨fr,fw⟩:=s.atFar gp far
  left
  exact ⟨by omega,.inr (by omega),.inl (by omega),.inl (by omega),by omega⟩
 have cg:c<g:=by omega
 have al:=s.lead
 by_cases lf:0<a+2*g-w-r
 ·have ⟨un,nd,pm⟩:=near gp cg lf
  have kw:k=r-w:=by omega
  have cp:=s.poly
  have cr:2*c<=r+i:=by have:=s.pay;have:=s.first;omega
  by_cases wide:2*g<=w+r
  ·by_cases lr:w<=r
   ·left
    exact ⟨by omega,.inl wide,.inr wide,.inl (by omega),by omega⟩
   have m1:=s.atNear gp cg kw
   have h1:w<=r+i:=by omega
   left
   exact ⟨by omega,.inl wide,.inr wide,.inl h1,by omega⟩
  have bound:w-g+64<=i:=by omega
  have bd:=uAVj (show (0:ℤ)<64 by decide)
   (dvd_trans (show (2:ℤ)*64∣2^9 by decide) gd) cr cp fd al bound
   (mul_le_mul_of_nonneg_left nd (show (0:ℤ)<=64 by decide)) pm
  right;left
  refine ⟨kw,by omega,un,by omega,?_⟩
  rcases min_le_iff.mp pm with x|x
  ·exact .inl (by omega)
  ·exact .inr (by omega)
 by_cases rw:r<w
 ·right;right
  exact s.atMain (by omega) cg (by omega) rw
 left
 exact ⟨by omega,.inl (by omega),.inr (by omega),.inl (by omega),by omega⟩
theorem uCYr {i b k r e w g a z u n D t y F c m h d₁:ℤ}
 (s:uuC i a h t y F g e c m k w r)
 (credit:0<=b/\b<=i)
 (so:b-3*i<=2*k-w)
 (gd:(2:ℤ)^9∣g) (zd:(2:ℤ)^9∣z) (gn:0<=g) (zn:0<=z)
 (cop:0<g->z=0) (fd:0<=d₁)
 (ho:64*u=z+k-r+w) (lo:-(u%2)<=D)
 (near:0<g->c<g->0<a+2*g-w-r->
  u=0/\n-n%2<=D/\min (a+2*g-w-r) (g+d₁-c)<=64*n) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i+a+e<=cash):
 0<=52*k+52*r-104*e-10*w-52*g+92*i+0*b+52*(64*D)+320*(if 0<g then e else 0)+cash:=by
 have il:=s.low
 have el:=s.src
 have ⟨rn,kn,_⟩:=s.basic gn
 have st:Site i b 0 k r e w:=⟨by omega,credit.2,credit.1,le_rfl,by omega,
  by omega,by omega,s.parity,rn,kn,by omega⟩
 have sh (hg:g=0) (hr:r=1) (hw:w=1):k<=1:=by
  have:=(s.atZero hg).2.1
  have:=s.parity
  omega
 have node (hg:g=0) (hv:i=1\/(0:ℤ)=1):e=0:=s.zero hg (hv.resolve_right (by decide))
 suffices fm:Frame 9 6 i b 0 k r e w g a z u n D by
  have pay:=uAvz node sh fm (by decide) (by decide) (by decide) (by decide) rfl pos floor
  norm_num at pay
  simpa using pay
 refine ⟨st,s.lead,zn,gd,zd,by norm_num;exact ho,lo,?_⟩
 norm_num
 by_cases gz:g=0
 ·obtain ⟨wi,_,ww⟩:=s.atZero gz
  left
  refine ⟨gz,wi,ww,?_⟩
  have away:=uAR7 (show (0:ℤ)<64 by decide) (show 2*64∣z from dvd_trans (by decide:(2:ℤ)*64∣2^9) zd)
   (by linarith only[ho]:64*u=z+(k-r+w)) lo
  clear*-away
  omega
 have gp:0<g:=by omega
 have g512:512<=g:=Int.le_of_dvd gp gd
 have z0:=cop gp
 right
 refine ⟨by omega,z0,?_⟩
 by_cases far:g<=c
 ·have ⟨fr,fw⟩:=s.atFar gp far
  left
  exact ⟨by omega,.inr (by omega),.inl (by omega),.inl (by omega),by omega⟩
 have cg:c<g:=by omega
 have al:=s.lead
 by_cases lf:0<a+2*g-w-r
 ·have ⟨un,nd,pm⟩:=near gp cg lf
  have kw:k=r-w:=by omega
  have cp:=s.poly
  have cr:2*c<=r+i:=by have:=s.pay;have:=s.first;omega
  by_cases wide:2*g<=w+r
  ·by_cases lr:w<=r
   ·left
    exact ⟨by omega,.inl wide,.inr wide,.inl (by omega),by omega⟩
   have m1:=s.atNear gp cg kw
   have h1:w<=r+i:=by omega
   left
   exact ⟨by omega,.inl wide,.inr wide,.inl h1,by omega⟩
  have bound:w-g+64<=i:=by omega
  have bd:=uAVj (show (0:ℤ)<64 by decide)
   (dvd_trans (show (2:ℤ)*64∣2^9 by decide) gd) cr cp fd al bound
   (mul_le_mul_of_nonneg_left nd (show (0:ℤ)<=64 by decide)) pm
  right;left
  refine ⟨kw,by omega,un,by omega,?_⟩
  rcases min_le_iff.mp pm with x|x
  ·exact .inl (by omega)
  ·exact .inr (by omega)
 by_cases rw:r<w
 ·right;right
  exact s.atMain (by omega) cg (by omega) rw
 left
 exact ⟨by omega,.inl (by omega),.inr (by omega),.inl (by omega),by omega⟩
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTMoveShape69
end
