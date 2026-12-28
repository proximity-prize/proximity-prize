import ProximityPrize.SubmissionBinaryLower.PayD53
import ProximityPrize.SubmissionBinaryLower.BinPack07
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.RatioBill69
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.RatioLocal069
import ProximityPrize.SubmissionBinaryLower.Mid72
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
def uAYz (x:ℕ→ℚ) (z db dp dt cash:ℚ) : Prop :=
 uwU x z db dp dt cash ∨ uARB x z db dp dt ∨ up6 x db dp cash
def uoJ {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
    (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r:K[X]) : Prop :=
 ∀ (cut pole T₀:K[X]), T₀≠0 → cut≠0 → pole≠0 →
  (∀ data:A.TerminalData B r,um0 data cut pole T₀) →
  uAYz (terminalCoordinates A B r)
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
  (bz:kind=.zero → b=0) (dbn:0≤db)
  (tw:(s.finalSource+u)%4 ≤ 1) (yl: -2*((s.finalSource+u)%2) ≤ y)
  (ny:u=0 → 0<n → 0<s.secondNumerator → n-n%2 ≤ D ∧ D-8 ≤ y ∧
    (s.secondNumerator-2*s.finalSource ≤ y ∨ 2*D-s.secondNumerator+2*s.finalSource ≤ y))
  (no:0<s.secondNumerator → kind.lowAllowance≤s.finalSource) :
  let k:=s.determinantRoot
  let e:=s.finalSource
  let r:=2*s.terminalDenominator+e
  let g:=s.secondNumerator
  let w:=g-s.firstDirection
  let i:=kind.lowAllowance
  let v:=kind.threeCredit
  721*db+373*dp ≤ 443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D+132*y ∧
  0 ≤ 1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y ∧
  0 ≤ 1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y:=by
 have ki:=ft.st.k
 have si:=ft.st.so
 have rn:=ft.st.rn
 have ii:=ft.st.ii
 have an:=ft.an
 have ha:4*(0:ℤ)≤s.leading:=by clear * - an;omega
 have hk:2*(0:ℤ)≤s.determinantRoot+kind.lowAllowance:=by clear * - ki;omega
 have hw:3*(0:ℤ)≤2*s.determinantRoot-(s.secondNumerator-s.firstDirection)+
     3*kind.lowAllowance-b-4*kind.threeCredit:=by clear * - si;omega
 have hr:3*(0:ℤ)≤2*s.terminalDenominator+s.finalSource+kind.lowAllowance:=by clear * - rn ii;omega
 refine ⟨?_,uDFw ft tw yl ny no ha hk hw hr (.inl rfl),uDFx ft tw yl ny no ha hk hw hr (.inl rfl)⟩
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 ·have p:=uBDc ft tw yl ny no ha hk hw hr (.inl rfl)
  simpa only [mul_zero,add_zero] using p
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have ord:=ft.ord
  have zd:=ft.zd
  norm_num at ord zd
  have hu:u%2=0:=by clear * - ord k r w zd;omega
  have hd:=ft.lo
  have bi:=ft.st.bi
  have lo:=raw.low
  have three:=raw.three
  have gg:=raw.noG
  clear * - hu hd k r w e gg lo three bi dbn an yl
  omega
 have so:=raw.so pr b ft.st.bi bz
 have ca:=raw.a
 have ck:=raw.det
 have cr:3*dt≤2*s.terminalDenominator+s.finalSource+kind.lowAllowance:=by
  have cb:=raw.b
  have a:=pr.first_factor
  have b1:=pr.first_source_simple
  have c:=pr.second_factor
  have cp:=pr.cross_polynomial_nonneg
  have q:=pr.D_eq
  clear * - ca cb a b1 c cp q ii
  omega
 have p:=uBDc ft tw yl ny no (c:=dt) (by clear * - ca;omega)
   (by clear * - ck;omega) (by clear * - so;omega) cr (.inr raw.three)
 clear * - p
 omega
end ProximityPrize.SubmissionBinaryLower.T60
end
section
section ProofsTFrame70
set_option maxHeartbeats 1200000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube

theorem uAW6 {j l:ℕ} (lj:l+2≤j) (hl:4≤j) {i b k r e w g a z u n D t y F c m h d₁:ℤ}
  (s:uuC i a h t y F g e c m k w r)
  (credit:0≤b ∧ b≤ i)
  (so:b-3*i≤2*k-w)
  (gd:(2:ℤ)^j∣g) (zd:(2:ℤ)^j∣z) (gn:0≤g) (zn:0≤z)
  (cop:0<g → z=0) (fd:0≤d₁)
  (ho:(2:ℤ)^l*u=z+k-r+w) (lo:-(u%2)≤D)
  (near:0<g → c<g → 0<a+2*g-w-r →
    u=0 ∧ n-n%2≤D ∧ min (a+2*g-w-r) (g+d₁-c)≤(2:ℤ)^l*n) :
  Frame j l i b 0 k r e w g a z u n D ∧
  (g=0 → i=1∨(0:ℤ)=1 → e=0) ∧ (g=0 → r=1 → w=1 → k≤1):=by
 have il:=s.low
 have el:=s.src
 have ⟨rn,kn,_⟩:=s.basic gn
 have st:Site i b 0 k r e w:=⟨by omega,credit.2,credit.1,le_rfl,by omega,
  by omega,by omega,s.parity,rn,kn,by omega⟩
 have sh (hg:g=0) (hr:r=1) (hw:w=1) : k≤1:=by
  have := (s.atZero hg).2.1
  have := s.parity
  omega
 have node (hg:g=0) (hv:i=1∨(0:ℤ)=1) : e=0:=s.zero hg (hv.resolve_right (by decide))
 refine ⟨?_,node,sh⟩
 have hh:0<(2:ℤ)^l:=by positivity
 have h2:(2:ℤ)*2^l∣2^j:=by
  rw[mul_comm,←pow_succ]
  exact pow_dvd_pow _ (by omega)
 refine ⟨st,s.lead,zn,gd,zd,ho,lo,?_⟩
 simp only[cond_true,show (0:ℤ)≠1 by decide,false_implies,true_and,and_true,mul_zero,sub_zero]
 by_cases gz:g=0
 ·obtain ⟨wi,_,ww⟩:=s.atZero gz
  exact Or.inl ⟨gz,wi,ww,uAR7 hh (h2.trans zd)
    (by linarith only[ho] : (2:ℤ)^l*u=z+(k-r+w)) lo⟩
 have gp:0<g:=by omega
 have g8:4*(2:ℤ)^l≤g:=by
  apply Int.le_of_dvd gp
  have eq:(4:ℤ)*2^l=2^(l+2):=by rw[pow_add];ring
  rw[eq]
  exact dvd_trans (pow_dvd_pow _ lj) gd
 have gg:16≤g:=Int.le_of_dvd gp ((pow_dvd_pow (2:ℤ) (show 4≤j by omega)).trans gd)
 have z0:=cop gp
 right
 refine ⟨by omega,z0,?_⟩
 by_cases far:g≤c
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
  have cr:2*c≤r+i:=by have:=s.pay; have:=s.first; omega
  by_cases wide:2*g≤w+r
  ·by_cases lr:w≤r
   ·left
    exact ⟨by omega,.inl wide,.inr wide,.inl (by omega),by omega⟩
   have m1:=s.atNear gp cg kw
   have h1:w≤r+i:=by omega
   left
   exact ⟨by omega,.inl wide,.inr wide,.inl h1,by omega⟩
  have bd:g-(2:ℤ)^l*D≤r+i:=by
   by_cases ok:g≤r+i
   ·have hz:0≤D:=by rw[un] at lo;omega
    have :=mul_nonneg hh.le hz
    omega
   have bound:w-g+(2:ℤ)^l≤ i:=by omega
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
  (credit:0≤b ∧ b≤ i)
  (so:b-3*i≤2*k-w)
  (gd:(2:ℤ)^9∣g) (zd:(2:ℤ)^9∣z) (gn:0≤g) (zn:0≤z)
  (cop:0<g → z=0) (fd:0≤d₁)
  (ho:64*u=z+k-r+w) (lo:-(u%2)≤D)
  (near:0<g → c<g → 0<a+2*g-w-r →
    u=0 ∧ n-n%2≤D ∧ min (a+2*g-w-r) (g+d₁-c)≤64*n) :
  0≤53*k+53*r-106*e-10*w-53*g+63*i+0*b+53*(64*D)+142*(if 0<g then e else 0):=by
 have il:=s.low
 have el:=s.src
 have ⟨rn,kn,_⟩:=s.basic gn
 have st:Site i b 0 k r e w:=⟨by omega,credit.2,credit.1,le_rfl,by omega,
  by omega,by omega,s.parity,rn,kn,by omega⟩
 have sh (hg:g=0) (hr:r=1) (hw:w=1) : k≤1:=by
  have := (s.atZero hg).2.1
  have := s.parity
  omega
 have node (hg:g=0) (hv:i=1∨(0:ℤ)=1) : e=0:=s.zero hg (hv.resolve_right (by decide))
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
   (by linarith only[ho] : 64*u=z+(k-r+w)) lo
  clear * - away
  omega
 have gp:0<g:=by omega
 have g512:512≤g:=Int.le_of_dvd gp gd
 have z0:=cop gp
 right
 refine ⟨by omega,z0,?_⟩
 by_cases far:g≤c
 ·have ⟨fr,fw⟩:=s.atFar gp far
  left
  exact ⟨by omega,.inr (by omega),.inl (by omega),.inl (by omega),by omega⟩
 have cg:c<g:=by omega
 have al:=s.lead
 by_cases lf:0<a+2*g-w-r
 ·have ⟨un,nd,pm⟩:=near gp cg lf
  have kw:k=r-w:=by omega
  have cp:=s.poly
  have cr:2*c≤r+i:=by have:=s.pay; have:=s.first; omega
  by_cases wide:2*g≤w+r
  ·by_cases lr:w≤r
   ·left
    exact ⟨by omega,.inl wide,.inr wide,.inl (by omega),by omega⟩
   have m1:=s.atNear gp cg kw
   have h1:w≤r+i:=by omega
   left
   exact ⟨by omega,.inl wide,.inr wide,.inl h1,by omega⟩
  have bound:w-g+64≤ i:=by omega
  have bd:=uAVj (show (0:ℤ)<64 by decide)
   (dvd_trans (show (2:ℤ)*64∣2^9 by decide) gd) cr cp fd al bound
   (mul_le_mul_of_nonneg_left nd (show (0:ℤ)≤64 by decide)) pm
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
  (credit:0≤b ∧ b≤ i)
  (so:b-3*i≤2*k-w)
  (gd:(2:ℤ)^9∣g) (zd:(2:ℤ)^9∣z) (gn:0≤g) (zn:0≤z)
  (cop:0<g → z=0) (fd:0≤d₁)
  (ho:64*u=z+k-r+w) (lo:-(u%2)≤D)
  (near:0<g → c<g → 0<a+2*g-w-r →
    u=0 ∧ n-n%2≤D ∧ min (a+2*g-w-r) (g+d₁-c)≤64*n) {cash:ℤ} (pos:0≤cash) (floor:8*k-4*w-34-31*i+a+e≤cash) :
  0≤52*k+52*r-104*e-10*w-52*g+92*i+0*b+52*(64*D)+320*(if 0<g then e else 0)+cash:=by
 have il:=s.low
 have el:=s.src
 have ⟨rn,kn,_⟩:=s.basic gn
 have st:Site i b 0 k r e w:=⟨by omega,credit.2,credit.1,le_rfl,by omega,
  by omega,by omega,s.parity,rn,kn,by omega⟩
 have sh (hg:g=0) (hr:r=1) (hw:w=1) : k≤1:=by
  have := (s.atZero hg).2.1
  have := s.parity
  omega
 have node (hg:g=0) (hv:i=1∨(0:ℤ)=1) : e=0:=s.zero hg (hv.resolve_right (by decide))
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
   (by linarith only[ho] : 64*u=z+(k-r+w)) lo
  clear * - away
  omega
 have gp:0<g:=by omega
 have g512:512≤g:=Int.le_of_dvd gp gd
 have z0:=cop gp
 right
 refine ⟨by omega,z0,?_⟩
 by_cases far:g≤c
 ·have ⟨fr,fw⟩:=s.atFar gp far
  left
  exact ⟨by omega,.inr (by omega),.inl (by omega),.inl (by omega),by omega⟩
 have cg:c<g:=by omega
 have al:=s.lead
 by_cases lf:0<a+2*g-w-r
 ·have ⟨un,nd,pm⟩:=near gp cg lf
  have kw:k=r-w:=by omega
  have cp:=s.poly
  have cr:2*c≤r+i:=by have:=s.pay; have:=s.first; omega
  by_cases wide:2*g≤w+r
  ·by_cases lr:w≤r
   ·left
    exact ⟨by omega,.inl wide,.inr wide,.inl (by omega),by omega⟩
   have m1:=s.atNear gp cg kw
   have h1:w≤r+i:=by omega
   left
   exact ⟨by omega,.inl wide,.inr wide,.inl h1,by omega⟩
  have bound:w-g+64≤ i:=by omega
  have bd:=uAVj (show (0:ℤ)<64 by decide)
   (dvd_trans (show (2:ℤ)*64∣2^9 by decide) gd) cr cp fd al bound
   (mul_le_mul_of_nonneg_left nd (show (0:ℤ)≤64 by decide)) pm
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
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ubQ
set_option maxHeartbeats 3000000
set_option autoImplicit false
theorem apB {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w)(gap:3*w≤2*r+3*i-4*v)(vv:v=1 → 2≤r):3*w+(-2)*r+(-3)*i+4*v≤0:=by have h_3:=h.q.hv;have h_4:=h.q.hr;have h_5:=h.q.hi;clear * - gap eq vv h_3 h_4 h_5;omega
theorem apC {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(hw:w≤r)(edge:2*G-i≤r∨2*G+a≤w+r):(-2)*r+2*G+(-1)*i≤0:=by have h_2:=h.q.hr;have h_3:=h.q.ha;have h_4:=h.q.hi;clear * - edge hw h_2 h_3 h_4;omega
theorem apD {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT):(-34)+8*k+(-4)*w+(-31)*i+a+e+(-1)*p≤0:=by have h_0:=h.pay.floor;clear * - h_0;omega
theorem apE {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w)(gap:3*w≤2*r+3*i-4*v)(vv:v=1 → 2≤r):(-3)*k+r+(-3)*i+4*v≤0:=by have h_3:=h.q.hv;have h_4:=h.q.hr;have h_5:=h.q.hi;clear * - gap eq vv h_3 h_4 h_5;omega
theorem apG {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(vv:v=1 → 2≤r):(-1)*r+2*v≤0:=by have h_1:=h.q.hv;have h_2:=h.q.hr;have h_3:=h.q.hi;clear * - vv h_1 h_2 h_3;omega
theorem apH (a:ℤ):let a2:=a/2;(-1)+a+(-2)*a2≤0:=by clear * - ;omega
theorem apI (r e w a:ℤ):let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);((a+(-2)*w+(-1)*r≤0∧((-3)+aux4+(-1)*a+2*e+4*w≤0∧3+(-1)*aux4+a+(-2)*e+(-4)*w≤0))∨(1+(-1)*a+2*w+r≤0∧((-3)+aux4+2*e+(-1)*r+2*w≤0∧3+(-1)*aux4+(-2)*e+r+(-2)*w≤0))):=by clear * - ;omega
theorem apK (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux5:=max q6 q12;let aux6:=max (3*r-2*a+2*(1-e)-e+1) aux5;(((-3)+(-3)*r+2*a+3*e+aux5≤0∧((-3)+aux6+(-3)*r+2*a+3*e≤0∧3+(-1)*aux6+3*r+(-2)*a+(-3)*e≤0))∨(4+3*r+(-2)*a+(-3)*e+(-1)*aux5≤0∧(aux6+(-1)*aux5≤0∧(-1)*aux6+aux5≤0))):=by clear * - ;omega
theorem apL (k r e w a H G b v i:ℤ)(hi:High53 k r e w a H G b v i):(-2)+5*w+(-4)*G+(-4)*r+2*e+(-5)*i≤0:=by have src:=hi.src;have hw:=hi.hw;have hw1:=hi.eq;have hw2:=hi.w2;have hw5:=hi.w5;clear * - hw hw1 hw2 hw5 src;omega
theorem apM (a:ℤ):let a2:=a/2;(1+a2≤0∨(-1)*a2≤0):=by clear * - ;omega
theorem apN {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT):(T≤0∨(-28)+40*k+(-20)*w+5*a+5*e+(-4)*T+10*u+48*i+(-1)*p≤0):=by have h_0:=h.pay.fixed67;clear * - h_0;omega
theorem apO (r w a G i:ℤ)(edge:2*G-i≤r∨2*G+a≤w+r):(2*G+(-1)*i+(-1)*r≤0∨2*G+a+(-1)*w+(-1)*r≤0):=by clear * - edge;omega
theorem apP {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):((1+(-1)*T≤0∨(1+T≤0∨k+(-1)*a+2*w≤0))∨(((-2)*a+2*w+r≤0∧2+(-1)*e≤0)∨(((-2)*a+2*w+r≤0∧e≤0)∨((-2)*a+2*w+r≤0∧a+(-2)*r≤0)))):=by have h_0:=h.pay.litZ;clear * - h_0;unfold uct.SZ uct.Cost uct.ZeroLimit at h_0;omega
theorem apQ (r e w a v i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);let aux5:=max q6 q12;let aux6:=max (3*r-2*a+2*(1-e)-e+1) aux5;let aux7:=max aux4 aux6;let aux8:=max (3*(1-e)+v-2*i) aux7;(((-3)+3*e+(-1)*v+2*i+aux7≤0∧(-3)+aux8+3*e+(-1)*v+2*i≤0)∨(4+(-3)*e+v+(-2)*i+(-1)*aux7≤0∧aux8+(-1)*aux7≤0)):=by clear * - ;omega
theorem apR (r e w a v i:ℤ):let aux0:=max (2*r-w+1+e-a) (3*e+v-2*i);(((-1)+(-2)*r+w+2*e+a+v+(-2)*i≤0∧((-1)+aux0+(-2)*r+w+(-1)*e+a≤0∧1+(-1)*aux0+2*r+(-1)*w+e+(-1)*a≤0))∨(2+2*r+(-1)*w+(-2)*e+(-1)*a+(-1)*v+2*i≤0∧aux0+(-3)*e+(-1)*v+2*i≤0)):=by clear * - ;omega
theorem apS (k r e w v i:ℤ)(hz:Zero53 k r e w v i):((2+(-1)*v≤0∨v≤0)∨(((e≤0∧2+(-1)*r≤0)∧(w≤0∧(-1)*w≤0))∨((e≤0∧2+(-1)*r≤0)∧(w≤0∧1+(-1)*w+(-1)*k≤0)))):=by have h_0:=hz.hv;clear * - h_0;omega
theorem apT (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);let aux5:=max q6 q12;let aux6:=max (3*r-2*a+2*(1-e)-e+1) aux5;let aux7:=max aux4 aux6;(((-1)*aux4+aux6≤0∧(aux7+(-1)*aux4≤0∧(-1)*aux7+aux4≤0))∨(1+aux4+(-1)*aux6≤0∧(aux7+(-1)*aux6≤0∧(-1)*aux7+aux6≤0))):=by clear * - ;omega
theorem apU {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):(T≤0∨(-28)+40*k+(-20)*w+5*a+5*e+(-4)*T+10*u+48*i+(-1)*p≤0):=by have h_0:=h.pay.fixed67;clear * - h_0;omega
theorem apV {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):(1+(-1)*(0:ℤ)≤0∨(1+(0:ℤ)≤0∨2*w+(-2)*i+(-1)*a≤0)):=by have h_0:=h.pay.tight;clear * - h_0;omega
theorem apW (k r e w a H G b v i:ℤ)(hi:High53 k r e w a H G b v i):(-1)*w+2*G+a+(-1)*r≤0:=by have src:=hi.src;have hw:=hi.hw;have hw1:=hi.eq;have hw2:=hi.w2;have hw5:=hi.w5;clear * - hw hw1 hw2 hw5 src;omega
theorem apX (k r e w a H G b v i:ℤ)(hi:High53 k r e w a H G b v i):w+(-2)*r+(-1)*i+4*v≤0:=by have src:=hi.src;have hw:=hi.hw;have hw1:=hi.eq;have hw2:=hi.w2;have hw5:=hi.w5;clear * - hw hw1 hw2 hw5 src;omega
theorem apY (e v i:ℤ)(src:i+v≤e):i+v+(-1)*e≤0:=by clear * - src;omega
theorem apa :(0:ℤ)≤0:=by clear * - ;omega
theorem apd {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):(-34)+8*k+(-4)*w+(-31)*i+a+e+(-1)*p≤0:=by have h_0:=h.pay.floor;clear * - h_0;omega
theorem ape (k r e w a H G b v i:ℤ)(hi:High53 k r e w a H G b v i):w+(-2)*G+(-1)*a+r≤0:=by have src:=hi.src;have hw:=hi.hw;have hw1:=hi.eq;have hw2:=hi.w2;have hw5:=hi.w5;clear * - hw hw1 hw2 hw5 src;omega
theorem apg (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;13+(-1)*a+(-12)*w+8*r+(-13)*e+i+(-6)*q6≤0:=by clear * - ;omega
theorem aph (k r e w a H G b v i:ℤ)(hi:High53 k r e w a H G b v i):1+r+(-1)*w≤0:=by have src:=hi.src;have hw:=hi.hw;have hw1:=hi.eq;have hw2:=hi.w2;have hw5:=hi.w5;clear * - hw hw1 hw2 hw5 src;omega
theorem api (a:ℤ):let a2:=a/2;(-1)*a+2*a2≤0:=by clear * - ;omega
theorem apj (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;(-18)+6*q6+a+12*w+(-8)*r+13*e+(-1)*i≤0:=by clear * - ;omega
theorem apk (r e w a v i:ℤ):let aux0:=max (2*r-w+1+e-a) (3*e+v-2*i);(((-1)+(-2)*r+w+2*e+a+v+(-2)*i≤0∧(-1)+aux0+(-2)*r+w+(-1)*e+a≤0)∨(2+2*r+(-1)*w+(-2)*e+(-1)*a+(-1)*v+2*i≤0∧aux0+(-3)*e+(-1)*v+2*i≤0)):=by clear * - ;omega
theorem apl (r w:ℤ)(hw:w≤r):w+(-1)*r≤0:=by clear * - hw;omega
theorem apm (r e w a:ℤ):let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;(-17)+6*q12+2*a+10*w+(-8)*r+13*e≤0:=by clear * - ;omega
theorem apn (k r w:ℤ)(eq:k=r-w):(-1)*k+r+(-1)*w≤0:=by clear * - eq;omega
theorem apo (k r w:ℤ)(eq:k=r-w):k+(-1)*r+w≤0:=by clear * - eq;omega
theorem app {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w)(gap:3*w≤2*r+3*i-4*v)(vv:v=1 → 2≤r):(-1)*r+(-1)*i+w≤0:=by have h_3:=h.q.hv;have h_4:=h.q.hr;have h_5:=h.q.hi;clear * - gap eq vv h_3 h_4 h_5;omega
theorem apq (r e w a:ℤ):let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;12+(-2)*a+(-10)*w+8*r+(-13)*e+(-6)*q12≤0:=by clear * - ;omega
theorem apr (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux5:=max q6 q12;(((-1)*q6+q12≤0∧(aux5+(-1)*q6≤0∧(-1)*aux5+q6≤0))∨(1+q6+(-1)*q12≤0∧aux5+(-1)*q12≤0)):=by clear * - ;omega
theorem aps (k r e w a H G b v i:ℤ)(hi:High53 k r e w a H G b v i):i+v+(-1)*e≤0:=by have src:=hi.src;clear * - src;omega
theorem apu :(-1)*(0:ℤ)≤0:=by clear * - ;omega
theorem apz {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT):((-34)+8*k+(-4)*w+(-31)*i≤0∨(-104)+40*k+(-20)*w+(-155)*i+(-40)*r+(-3)*p+(-24)*T+(-12)*u≤0):=by have h_0:=h.pay.large;clear * - h_0;omega
theorem ap0 (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux5:=max q6 q12;((aux5+(-1)*q6≤0∧(-1)*aux5+q6≤0)∨(1+q6+(-1)*q12≤0∧aux5+(-1)*q12≤0)):=by clear * - ;omega
theorem ap1 (L:ℤ)(hl:0≤L):(-1)*L≤0:=by clear * - hl;omega
theorem ap2 (k r w:ℤ):let aux0:=min 0 (4*(k-r+w));(((-1)*k+r+(-1)*w≤0∧(-1)*aux0≤0)∨(1+k+(-1)*r+w≤0∧(-1)*aux0+4*k+(-4)*r+4*w≤0)):=by clear * - ;omega
theorem ap3 (k:ℤ):(1+k≤0∨(-1)*k≤0):=by clear * - ;omega
theorem ap4 (k r w:ℤ):let aux0:=min 0 (4*(k-r+w));((-1)*aux0≤0∨(1+k+(-1)*r+w≤0∧(-1)*aux0+4*k+(-4)*r+4*w≤0)):=by clear * - ;omega
theorem apAB {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):((1+(-1)*T≤0∨(1+T≤0∨k+(-1)*a+2*w≤0))∨(((-2)*a+2*w+r≤0∧2+(-1)*e≤0)∨((-2)*a+2*w+r≤0∨((-2)*a+2*w+r≤0∧a+(-2)*r≤0)))):=by have h_0:=h.pay.litZ;clear * - h_0;unfold uct.SZ uct.Cost uct.ZeroLimit at h_0;omega
theorem apAE {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT):(T≤0∨40*k+(-20)*w+5*a+5*e+(-18)*T+10*u+(-1)*p≤0):=by have h_0:=h.pay.fixed;clear * - h_0;omega
theorem apAK (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux5:=max q6 q12;let aux6:=max (3*r-2*a+2*(1-e)-e+1) aux5;(((-3)+(-3)*r+2*a+3*e+aux5≤0∧((-3)+aux6+(-3)*r+2*a+3*e≤0∧3+(-1)*aux6+3*r+(-2)*a+(-3)*e≤0))∨(4+3*r+(-2)*a+(-3)*e+(-1)*aux5≤0∧aux6+(-1)*aux5≤0)):=by clear * - ;omega
theorem apAS (T:ℤ):let aux0:=max (T-2) 0;((2+(-1)*T≤0∧(-2)+(-1)*aux0+T≤0)∨((-1)+T≤0∧(-1)*aux0≤0)):=by clear * - ;omega
theorem apAT (T:ℤ):let aux2:=max (T-2) 0;((2+(-1)*T≤0∧(-2)+(-1)*aux2+T≤0)∨((-1)+T≤0∧(-1)*aux2≤0)):=by clear * - ;omega
theorem apAX (T:ℤ):let aux10:=max (T-2) 0;((2+(-1)*T≤0∧(-2)+(-1)*aux10+T≤0)∨((-1)+T≤0∧(-1)*aux10≤0)):=by clear * - ;omega
theorem apAb (T:ℤ):let aux1:=max (T-2) 0;((2+(-1)*T≤0∧(-2)+(-1)*aux1+T≤0)∨((-1)+T≤0∧(-1)*aux1≤0)):=by clear * - ;omega
theorem apAn {k r e w a H G c b v i p T u:ℤ}(h:uba k r e w a H G c b v i p T u 0 0 0):(-34)+8*k+(-4)*w+(-31)*i+a+e+(-1)*p≤0:=by have h_0:=h.pay.floor;clear * - h_0;omega
theorem apBE (k r e w a H G b v i T:ℤ)(hi:EvenHigh66 k r e w a H G b v i T):(-2)+5*w+(-4)*G+(-4)*r+2*e+(-5)*i≤0:=by have src:=hi.src;have hw:=hi.hw;have hw1:=hi.eq;have hw2:=hi.w2;have hw5:=hi.w5;clear * - hw hw1 hw2 hw5 src;omega
theorem apBI (k r w H:ℤ)(hb:H∣4*(k-r+w)):let q_div:=4*(k-r+w)/32;(-1)*k+r+(-1)*w+8*q_div≤0:=by clear * - hb;omega
theorem apBQ (k r w H:ℤ)(hb:H∣4*(k-r+w)):let q_div:=4*(k-r+w)/128;(-1)*k+r+(-1)*w+32*q_div≤0:=by clear * - hb;omega
theorem apBU (r w v i u:ℤ):let aux1:=max (2*r-w+2*i-4*v-u) 0;((-1)*aux1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v≤0∨1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v≤0):=by clear * - ;omega
theorem apBh {k r e w a H c b v i p T u:ℤ}(h:uba k r e w a H 0 c b v i p T u 0 0 0):(1+(-1)*(0:ℤ)≤0∨(1+(0:ℤ)≤0∨2*w+(-2)*i+(-1)*a≤0)):=by have h_0:=h.pay.tight;clear * - h_0;omega
theorem apBj {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):v+(-1)*a≤0:=by have h_0:=h.q.hv.1;have h_1:=h.q.hv.2;have h_2:=h.q.hi;have h_3:=h.q.hv1;have h_4:=h.q.ha;have h_5:=h.q.hr;clear * - h_0 h_1 h_2 h_3 h_4 h_5 eq;omega
theorem apBq (r w v i u:ℤ):let aux2:=max (2*r-w+2*i-4*v-u) 0;(((-2)*r+u+w+(-2)*i+4*v≤0∧(aux2+(-2)*r+u+w+(-2)*i+4*v≤0∧(-1)*aux2+2*r+(-1)*u+(-1)*w+2*i+(-4)*v≤0))∨1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v≤0):=by clear * - ;omega
theorem apBv (k r e w a H G b v i T:ℤ)(hi:EvenHigh66 k r e w a H G b v i T):(-1)*w+2*G+a+(-1)*r≤0:=by have src:=hi.src;have hw:=hi.hw;have hw1:=hi.eq;have hw2:=hi.w2;have hw5:=hi.w5;clear * - hw hw1 hw2 hw5 src;omega
theorem apBw (k r e w a H G b v i T:ℤ)(hi:EvenHigh66 k r e w a H G b v i T):w+(-2)*r+(-1)*i+4*v≤0:=by have src:=hi.src;have hw:=hi.hw;have hw1:=hi.eq;have hw2:=hi.w2;have hw5:=hi.w5;clear * - hw hw1 hw2 hw5 src;omega
theorem apB0 (r w a:ℤ):let q_sz:=(7*a-12*w-4*r+3)/2;2+7*a+(-12)*w+(-4)*r+(-2)*q_sz≤0:=by clear * - ;omega
theorem apB2 (r w v i u:ℤ):let aux2:=max (2*r-w+2*i-4*v-u) 0;((aux2+(-2)*r+u+w+(-2)*i+4*v≤0∧(-1)*aux2+2*r+(-1)*u+(-1)*w+2*i+(-4)*v≤0)∨1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v≤0):=by clear * - ;omega
theorem apB3 (k r w H:ℤ)(hb:H∣4*(k-r+w)):let q_div:=4*(k-r+w)/64;(-1)*k+r+(-1)*w+16*q_div≤0:=by clear * - hb;omega
theorem apB5 (r w a:ℤ):let q_sz:=(7*a-12*w-4*r+3)/2;(-3)+2*q_sz+(-7)*a+12*w+4*r≤0:=by clear * - ;omega
theorem apB6 {k r e w a H G c b v i p T u:ℤ}(h:uba k r e w a H G c b v i p T u 0 0 0):(T≤0∨(-28)+40*k+(-20)*w+5*a+5*e+(-4)*T+10*u+48*i+(-1)*p≤0):=by have h_0:=h.pay.fixed67;clear * - h_0;omega
theorem apB7 {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):(T≤0∨40*k+(-20)*w+5*a+5*e+(-18)*T+10*u+(-1)*p≤0):=by have h_0:=h.pay.fixed;clear * - h_0;omega
theorem apCA (k r e w a H G b v i T:ℤ)(hi:EvenHigh66 k r e w a H G b v i T):w+(-2)*G+(-1)*a+r≤0:=by have src:=hi.src;have hw:=hi.hw;have hw1:=hi.eq;have hw2:=hi.w2;have hw5:=hi.w5;clear * - hw hw1 hw2 hw5 src;omega
theorem apCK (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);let aux5:=max q6 q12;let aux6:=max (3*r-2*a+2*(1-e)-e+1) aux5;let aux7:=max aux4 aux6;(((-1)*aux4+aux6≤0∧aux7+(-1)*aux4≤0)∨(1+aux4+(-1)*aux6≤0∧(aux7+(-1)*aux6≤0∧(-1)*aux7+aux6≤0))):=by clear * - ;omega
theorem apC0 (k r w H:ℤ)(hb:H∣4*(k-r+w)):let q_div:=4*(k-r+w)/16;(-1)*k+r+(-1)*w+4*q_div≤0:=by clear * - hb;omega
theorem apD6 (r w v i u:ℤ):let aux0:=max (2*r-w+2*i-4*v-u) 0;(((-2)*r+u+w+(-2)*i+4*v≤0∧(-1)*aux0+2*r+(-1)*u+(-1)*w+2*i+(-4)*v≤0)∨1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v≤0):=by clear * - ;omega
theorem apEE (k r e w v i:ℤ)(hz:Zero53 k r e w v i):((2+(-1)*v≤0∨v≤0)∨((e≤0∧(2+(-1)*r≤0∧w≤0))∨(e≤0∧(2+(-1)*r≤0∧w≤0)))):=by have h_0:=hz.hv;clear * - h_0;omega
theorem apEH (k r e w H G v i:ℤ)(hb:H∣2*(k-r+w))(hg:H≤G)(src:i+v≤e)(hw:w≤r+i):(-1)*r+(-1)*i+w≤0:=by clear * - hb hw hg src;omega
theorem apEP (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux5:=max q6 q12;(aux5+(-1)*q6≤0∨(1+q6+(-1)*q12≤0∧aux5+(-1)*q12≤0)):=by clear * - ;omega
theorem apEU {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):((1+(-1)*(0:ℤ)≤0∨(1+(0:ℤ)≤0∨1+(-1)*T≤0))∨(1+T≤0∨((-33)+8*k+(-4)*w+(-31)*i+a+e≤0∨(-104)+40*k+(-20)*w+15*a+5*e+(-40)*r+(-3)*p+(-93)*i≤0))):=by have h_0:=h.pay.zero;clear * - h_0;omega
theorem apEa (r e w a v i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);let aux5:=max q6 q12;let aux6:=max (3*r-2*a+2*(1-e)-e+1) aux5;let aux7:=max aux4 aux6;let aux8:=max (3*(1-e)+v-2*i) aux7;((-3)+aux8+3*e+(-1)*v+2*i≤0∨(4+(-3)*e+v+(-2)*i+(-1)*aux7≤0∧aux8+(-1)*aux7≤0)):=by clear * - ;omega
theorem apEf (T:ℤ):let aux10:=max (T-2) 0;(1+aux10≤0∨(-1)*aux10≤0):=by clear * - ;omega
theorem apEp (a:ℤ):let a2:=a/2;((-1)*a2≤0∨1+a2≤0):=by clear * - ;omega
theorem apEs (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux5:=max q6 q12;let aux6:=max (3*r-2*a+2*(1-e)-e+1) aux5;((-3)+aux6+(-3)*r+2*a+3*e≤0∨(4+3*r+(-2)*a+(-3)*e+(-1)*aux5≤0∧aux6+(-1)*aux5≤0)):=by clear * - ;omega
theorem apEv (k r e w v i:ℤ)(hz:Zero53 k r e w v i):(2+(-1)*e≤0∨(e≤0∨1+w+(-1)*r≤0)):=by have h_0:=hz.gap;clear * - h_0;omega
theorem apE0 (r w v i u:ℤ):let aux0:=max (2*r-w+2*i-4*v-u) 0;(((-2)*r+u+w+(-2)*i+4*v≤0∧(-1)*aux0+2*r+(-1)*u+(-1)*w+2*i+(-4)*v≤0)∨(1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v≤0∧(-1)*aux0≤0)):=by clear * - ;omega
theorem apFC (k r w H:ℤ)(hb:H∣2*(k-r+w)):let q_div:=2*(k-r+w)/1024;(-1)*k+r+(-1)*w+512*q_div≤0:=by clear * - hb;omega
theorem apFD (w:ℤ):(1+w≤0∨(-1)*w≤0):=by clear * - ;omega
theorem apFM (k r e w v i:ℤ)(hz:Zero53 k r e w v i):(2+(-1)*i≤0∨(i≤0∨e≤0)):=by have h_0:=hz.src;clear * - h_0;omega
theorem apFP (r e w a:ℤ):let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;(1+q12≤0∨(-1)*q12≤0):=by clear * - ;omega
theorem apFU {k r e w a H c b v i p T u:ℤ}(h:uba k r e w a H 0 c b v i p T u 0 0 0):(-34)+8*k+(-4)*w+(-31)*i+a+e+(-1)*p≤0:=by have h_0:=h.pay.floor;clear * - h_0;omega
theorem apFc (k r e w v i:ℤ)(hz:Zero53 k r e w v i):((-1)*w≤0∨(-1)*w+(-1)*k≤0):=by have h_0:=hz.neg;clear * - h_0;omega
theorem apFd {k r e w a H c b v i p T u z L xT:ℤ}(h:uba k r e w a H 0 c b v i p T u z L xT):((-34)+8*k+(-4)*w+(-31)*i≤0∨(-104)+40*k+(-20)*w+(-155)*i+(-40)*r+(-3)*p+(-24)*T+(-12)*u≤0):=by have h_0:=h.pay.large;clear * - h_0;omega
theorem apFe (k r e w v i:ℤ)(hz:Zero53 k r e w v i):((2+(-1)*v≤0∨v≤0)∨((2+(-1)*r≤0∧(w≤0∧(-1)*w≤0))∨(2+(-1)*r≤0∧(w≤0∧1+(-1)*w+(-1)*k≤0)))):=by have h_0:=hz.hv;clear * - h_0;omega
theorem apFi (k r w H:ℤ)(hb:H∣2*(k-r+w)):let q_div:=2*(k-r+w)/256;(-1)*k+r+(-1)*w+128*q_div≤0:=by clear * - hb;omega
theorem apFj (k r w H:ℤ)(hb:H∣4*(k-r+w)):let q_div:=4*(k-r+w)/256;(-1)*k+r+(-1)*w+64*q_div≤0:=by clear * - hb;omega
theorem apFl (T:ℤ):let aux0:=max (T-2) 0;((2+(-1)*T≤0∧(-2)+(-1)*aux0+T≤0)∨(-1)*aux0≤0):=by clear * - ;omega
theorem apGK (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);let aux5:=max q6 q12;let aux6:=max (3*r-2*a+2*(1-e)-e+1) aux5;let aux7:=max aux4 aux6;(aux7+(-1)*aux4≤0∨(1+aux4+(-1)*aux6≤0∧aux7+(-1)*aux6≤0)):=by clear * - ;omega
theorem apGM (k r e w a H G b v i T:ℤ)(hi:EvenHigh66 k r e w a H G b v i T):i+v+(-1)*e≤0:=by have src:=hi.src;clear * - src;omega
theorem apGN {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):4*v+(-3)*i+b+(-2)*r+3*w≤0:=by have h_0:=h.so;clear * - h_0 eq;omega
theorem apGO (T:ℤ):let aux10:=max (T-2) 0;((2+(-1)*T≤0∧(-2)+(-1)*aux10+T≤0)∨(-1)*aux10≤0):=by clear * - ;omega
theorem apGU (k r e w v i:ℤ)(hz:Zero53 k r e w v i):((2+(-1)*v≤0∨v≤0)∨((e≤0∧(2+(-1)*r≤0∧(-1)*w≤0))∨(e≤0∧2+(-1)*r≤0))):=by have h_0:=hz.hv;clear * - h_0;omega
theorem apGV (r e w a:ℤ):let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);((a+(-2)*w+(-1)*r≤0∧((-3)+aux4+(-1)*a+2*e+4*w≤0∧3+(-1)*aux4+a+(-2)*e+(-4)*w≤0))∨(1+(-1)*a+2*w+r≤0∧(-3)+aux4+2*e+(-1)*r+2*w≤0)):=by clear * - ;omega
theorem apGX (T:ℤ):let aux1:=max (T-2) 0;((2+(-1)*T≤0∧(-2)+(-1)*aux1+T≤0)∨(-1)*aux1≤0):=by clear * - ;omega
theorem apGY (T:ℤ):let aux2:=max (T-2) 0;((2+(-1)*T≤0∧(-2)+(-1)*aux2+T≤0)∨(-1)*aux2≤0):=by clear * - ;omega
theorem apGu (r w v i u:ℤ):let aux0:=max (2*r-w+2*i-4*v-u) 0;((-1)*aux0+2*r+(-1)*u+(-1)*w+2*i+(-4)*v≤0∨(1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v≤0∧(-1)*aux0≤0)):=by clear * - ;omega
theorem apHI (r e:ℤ):let r_half:=(r-e)/2;(1+r_half≤0∨(-1)*r_half≤0):=by clear * - ;omega
theorem apHJ {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):(-1)*i≤0:=by have h_0:=h.q.hi;clear * - h_0 eq;omega
theorem apHj {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT):((G≤0∨(-1)*r+(-1)*i+w≤0)∨((-1)*r+e+2*w+(-2)*G+(-2)*i≤0∨((-33)+8*k+(-4)*w+(-31)*i+a+e≤0∨(-104)+40*k+(-10)*w+(-155)*i+(-20)*r+(-5)*a+(-3)*p+(-24)*T≤0))):=by have h_0:=h.pay.mid;clear * - h_0;omega
theorem apHr {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT):(((G≤0∨(-1)*r+(-1)*i+w≤0)∨(1+(-1)*T≤0∨1+T≤0))∨((1+(-1)*e≤0∨1+e≤0)∨((-33)+8*k+(-4)*w+a+e≤0∨(-104)+40*k+(-5)*a+5*e+(-40)*r+(-3)*p≤0))):=by have h_0:=h.pay.direct;clear * - h_0;omega
theorem apHz (k r w:ℤ):let q_div:=2*(k-r+w)/1024;(1+q_div≤0∨(-1)*q_div≤0):=by clear * - ;omega
theorem apH0 (r e w a i:ℤ):let q6:=(-a-12*w+8*r+10*(1-e)-3*e+i+8)/6;let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;let aux5:=max q6 q12;let aux6:=max (3*r-2*a+2*(1-e)-e+1) aux5;(((-3)+(-3)*r+2*a+3*e+aux5≤0∧(-3)+aux6+(-3)*r+2*a+3*e≤0)∨(4+3*r+(-2)*a+(-3)*e+(-1)*aux5≤0∧aux6+(-1)*aux5≤0)):=by clear * - ;omega
theorem apH9 {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):(-1)*v≤0:=by have h_0:=h.q.hv.1;clear * - h_0 eq;omega
theorem apIB (r e G:ℤ):let r_half:=(r-e)/2;let mG:=G/16;(2+(-1)*r_half+(-1)*e+5*mG≤0∨(-1)+r_half+e+(-5)*mG≤0):=by clear * - ;omega
theorem apIC (r e G:ℤ):let r_half:=(r-e)/2;let mG:=G/16;((-2)+(-1)*r+9*mG+r_half≤0∨3+r+(-9)*mG+(-1)*r_half≤0):=by clear * - ;omega
theorem apIL (r w v i u:ℤ):let aux0:=max (2*r-w+2*i-4*v-u) 0;((-1)*aux0+2*r+(-1)*u+(-1)*w+2*i+(-4)*v≤0∨1+2*r+(-1)*u+(-1)*w+2*i+(-4)*v≤0):=by clear * - ;omega
theorem apIM (a u:ℤ):(1+u+(-1)*a≤0∨(-1)*u+a≤0):=by clear * - ;omega
theorem apIN (r e w a:ℤ):let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);((a+(-2)*w+(-1)*r≤0∧(-3)+aux4+(-1)*a+2*e+4*w≤0)∨(1+(-1)*a+2*w+r≤0∧(-3)+aux4+2*e+(-1)*r+2*w≤0)):=by clear * - ;omega
theorem apIO (k r w H:ℤ)(hb:H∣2*(k-r+w)):let q_div:=2*(k-r+w)/128;(-1)*k+r+(-1)*w+64*q_div≤0:=by clear * - hb;omega
theorem apIS (G:ℤ):let mG:=G/128;let mG2:=mG/2;(1+(-1)*mG2≤0∨mG2≤0):=by clear * - ;omega
theorem apIW {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):(-34)+8*r+(-12)*w+(-31)*i+a+e+(-1)*p≤0:=by have h_0:=h.pay.floor;clear * - h_0 eq;omega
theorem apIa (a:ℤ):let a2:=a/2;(1+(-1)*a+a2≤0∨a+(-1)*a2≤0):=by clear * - ;omega
theorem apIe (T u:ℤ):let qT:=T/4;(1+(-1)*u+(-1)*qT≤0∨u+qT≤0):=by clear * - ;omega
theorem apIw (r G v i:ℤ):let mG:=G/64;((-31)+(-1)*i+v+(-1)*r+76*mG≤0∨32+i+(-1)*v+r+(-76)*mG≤0):=by clear * - ;omega
theorem apIx (r e w a:ℤ):let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);((a+(-2)*w+(-1)*r≤0∧(-3)+aux4+(-1)*a+2*e+4*w≤0)∨(1+(-1)*a+2*w+r≤0∧((-3)+aux4+2*e+(-1)*r+2*w≤0∧3+(-1)*aux4+(-2)*e+r+(-2)*w≤0))):=by clear * - ;omega
theorem apI1 (r e G:ℤ):let r_half:=(r-e)/2;let mG:=G/16;((-1)+(-1)*r+9*mG+r_half≤0∨2+r+(-9)*mG+(-1)*r_half≤0):=by clear * - ;omega
theorem apI5 (G:ℤ):let mG:=G/16;let mG2:=mG/2;(1+(-1)*mG2≤0∨mG2≤0):=by clear * - ;omega
theorem apJA {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):(-1)+i+v≤0:=by have h_0:=h.q.hv.2;clear * - h_0 eq;omega
theorem apJB {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):(-1)*p≤0:=by have h_0:=h.pay.pos;clear * - h_0 eq;omega
theorem apJF {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):(-1)+e≤0:=by have h_0:=h.q.he.2;clear * - h_0 eq;omega
theorem apJH (k r w H:ℤ)(hb:H∣2*(k-r+w)):let q_div:=2*(k-r+w)/512;(-1)*k+r+(-1)*w+256*q_div≤0:=by clear * - hb;omega
theorem apJJ (a u:ℤ):let a2:=a/2;((-1)*a2+u≤0∨1+a2+(-1)*u≤0):=by clear * - ;omega
theorem apJL (k r w H:ℤ)(hb:H∣2*(k-r+w)):let q_div:=2*(k-r+w)/64;(-1)*k+r+(-1)*w+32*q_div≤0:=by clear * - hb;omega
theorem apJN (k r w H:ℤ)(hb:H∣2*(k-r+w)):let q_div:=2*(k-r+w)/32;(-1)*k+r+(-1)*w+16*q_div≤0:=by clear * - hb;omega
theorem apJV (r e G v:ℤ):let r_half:=(r-e)/2;let mG:=G/64;((-15)+(-1)*r+r_half+v+38*mG≤0∨16+r+(-1)*r_half+(-1)*v+(-38)*mG≤0):=by clear * - ;omega
theorem apJZ (r e w a:ℤ):let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);(2+aux4≤0∨(-1)+(-1)*aux4≤0):=by clear * - ;omega
theorem apJe (r e:ℤ):let r_half:=(r-e)/2;(1+(-1)*r_half+(-1)*e≤0∨r_half+e≤0):=by clear * - ;omega
theorem apJk (r w a:ℤ):let q_sz:=(7*a-12*w-4*r+3)/2;(1+q_sz≤0∨(-1)*q_sz≤0):=by clear * - ;omega
theorem apJl (T:ℤ):let qT:=T/4;(1+(-1)*qT≤0∨qT≤0):=by clear * - ;omega
theorem apJm (T:ℤ):let qT:=T/4;(1+qT≤0∨(-1)*qT≤0):=by clear * - ;omega
theorem apJn (T:ℤ):let qT:=T/4;((-1)*qT≤0∨1+qT≤0):=by clear * - ;omega
theorem apJt (r G:ℤ):let mG:=G/16;(1+(-1)*r+11*mG≤0∨r+(-11)*mG≤0):=by clear * - ;omega
theorem apJv (k r w H:ℤ)(hb:H∣4*(k-r+w)):let q_div:=4*(k-r+w)/512;(-1)*k+r+(-1)*w+128*q_div≤0:=by clear * - hb;omega
theorem apJz (k r e w a G b v i:ℤ):let r_half:=(r-e)/2;(2*v+r+(-1)*r_half+b+(-2)*i+(-1)*k+w+(-1)*G+(-1)*a≤0∨1+(-2)*v+(-1)*r+r_half+(-1)*b+2*i+k+(-1)*w+G+a≤0):=by clear * - ;omega
theorem apJ3 {k r e w a H G c b v i p T u z L xT:ℤ}(h:uba k r e w a H G c b v i p T u z L xT)(eq:k=r-w):b+(-1)*i≤0:=by have h_0:=h.bi;clear * - h_0 eq;omega
theorem apJ7 (w a:ℤ):(1+(-1)*a+w≤0∨a+(-1)*w≤0):=by clear * - ;omega
theorem apKB (r e:ℤ):let r_half:=(r-e)/2;(12+(-1)*r_half+(-1)*e≤0∨(-11)+r_half+e≤0):=by clear * - ;omega
theorem apKD (r e w a:ℤ):let aux4:=min (a+3*(1-e)+e-4*w) (2*(1-e)+r+1-2*w);(3+aux4≤0∨(-2)+(-1)*aux4≤0):=by clear * - ;omega
theorem apKK (k r w:ℤ):let q_div:=2*(k-r+w)/128;(1+q_div≤0∨(-1)*q_div≤0):=by clear * - ;omega
theorem apKL (k r w:ℤ):let q_div:=2*(k-r+w)/512;(1+q_div≤0∨(-1)*q_div≤0):=by clear * - ;omega
theorem apKO (k r w:ℤ):let q_div:=2*(k-r+w)/32;(1+q_div≤0∨(-1)*q_div≤0):=by clear * - ;omega
theorem apKQ (k r w:ℤ):let q_div:=2*(k-r+w)/256;(1+q_div≤0∨(-1)*q_div≤0):=by clear * - ;omega
theorem apKU (r e w a:ℤ):let q12:=(-4*a-20*w+16*r+19*(1-e)-7*e+16)/12;(2+q12≤0∨(-1)+(-1)*q12≤0):=by clear * - ;omega
theorem apKc (r e:ℤ):let r_half:=(r-e)/2;(1+(-1)*e+(-1)*r_half≤0∨e+r_half≤0):=by clear * - ;omega
theorem apKd (k r w H:ℤ)(hb:H∣4*(k-r+w)):let q_div:=4*(k-r+w)/1024;(-1)*k+r+(-1)*w+256*q_div≤0:=by clear * - hb;omega
theorem apLJ (G:ℤ):let mG:=G/64;let mG2:=mG/2;(1+(-1)*mG2≤0∨mG2≤0):=by clear * - ;omega
theorem apLW (k r e w v i:ℤ)(src:i+v≤e)(eq:k=r-w):i+v+(-1)*e≤0:=by clear * - src eq;omega
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
