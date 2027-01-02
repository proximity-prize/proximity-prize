import ProximityPrize.SubmissionBinaryLower.ProbeClaim72
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
import ProximityPrize.SubmissionBinaryLower.WallMass12868
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.jZ
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
open jY ubQ
open ubl lY Fl
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
structure jY.cc9 (k r w a e G C v i b p T u:ℤ):Prop where
 basic:0<=r/\-i<=k/\2*w-r-6*i<=4*k
 alW:0<=a
 src:e=0\/e=1
 par:(r-e)%2=0
 low:0<=i/\0<=v/\i+v<=1
 three:v=1->a=1/\w+4<=2*k/\1<=r
 so:4*v-3*i+b<=2*k-w
 zero:G=0->aUU k r e w v i
 pos:0<G->i+v<=e/\2*C<=r+i
 HZ:0<G->G<=C->2*G-i<=r/\w<=r
 KI:0<G->C<G->k=r-w->3*w<=2*r+3*i-4*v/\(v=1->2<=r)
 amH:16<=G->r<w->(a+2*G-w-r<=0\/r+i<w) ->
  w=2*G+a-r/\w<=2*r+i-4*v/\5*w<=4*G+4*r-2*e+5*i+2
 pay:bOz k r w e v i a G p T u
theorem jY.cc9.frame{k r w a e G C v i b p T u H c z L xT:ℤ}
  (q:cc9 k r w a e G C v i b p T u)
  (hH:16<=H)(Cl:16∣H)(hg:H∣G)(hc:c=G-H*((G/H)%2))(cn:0<=c)
  (b0:0<=b)(bi:b<=i)(zn:0<=z)(ln: -H<=L)(xn: -2*H<=xT)(lim:a<=2*r+i+1):
  uba k r e w a H G c b v i p T u z L xT:=by
 have he:=q.src
 obtain⟨hr,hk,hs⟩:=q.basic
 have hp:=q.par
 exact⟨⟨hH,cn,ln,xn,by omega,q.low.1,q.low.2,hr,q.alW,hk,hs,q.three,
  fun _=>by omega,hp⟩,b0,bi,q.so,zn,hg,hc,Cl,q.pay,lim⟩
private theorem niZ{i a h o y g G e C m k w r v b p T u:ℤ}
  (s:uuC i a h o y g G e C m k w r)(gn:0<=G)
  (vl:0<=v/\i+v<=1)
  (three:v=1->a=1/\w+4<=2*k/\1<=r)
  (so:4*v-3*i+b<=2*k-w)
  (z:G=0->v=1->e=0/\2<=r/\w<=0/\(w<0->1-w<=k))
  (pos:0<G->v=1->e=1)
  (nr:0<G->C<G->v=1->2<=r)
  (main:16<=G->r<w->a+2*G-w-r<=0->v=1->w<=2*r+i-4*v)
  (pay:bOz k r w e v i a G p T u):cc9 k r w a e G C v i b p T u:=by
 have lo:=s.low
 refine⟨s.basic gn,s.alW,s.src,s.agX,⟨by lia,vl⟩,three,so,?_,?_,s.bab,?_,?_,pay⟩
 ·intro eq
  obtain⟨l,gg,n⟩:=s.aW6 eq
  exact⟨s.zero eq,l,gg,n,z eq⟩
 ·intro gp
  have cc:=s.pay
  have f:=s.first
  have ep:=s.src
  have ei:=s.pos gp
  have ev:=pos gp
  clear*-vl cc f ep ei ev lo
  by_cases h:i=1
  ·have:=ei h;lia
  by_cases h:v=1
  ·have:=ev h;lia
  lia
 ·intro gp ce kw
  refine⟨?_,nr gp ce⟩
  have t:=s.bAx gp ce kw
  by_cases y:v=1
  ·have:=three y;lia
  lia
 intro hg hw jS
 have gp:0<G:=by lia
 have pg:C<G:=by
  by_contra! ge
  exact(not_le.mpr hw) (s.bab gp ge).2
 have lf:a+2*G-w-r<=0:=by
  rcases jS with act|up
  ·exact act
  have hk:=(s.basic gn).2.1
  have eq:=s.pay
  have gg:=(s.ab7 gp).1 pg
  have tri:=s.triS
  clear*-hk up eq gg tri
  lia
 obtain⟨eq,h2,h5⟩:=s.bQo hg pg lf hw
 refine⟨eq,?_,h5⟩
 by_cases u:v=1
 ·exact main hg hw lf u
 lia
theorem eBF{kind:oY}{n:TerminalPointNumbers}{b p:ℤ}
  (pr:aaH kind n)
  (so:4*kind.RO-3*kind.qW+b<=n.resultantDirection)
  (ticket:up7 kind n 0 0 p):
  cc9 n.determinantRoot (2*n.terminalDenominator+n.finalSource) (n.secondNumerator-n.firstDirection)
   n.leading n.finalSource n.secondNumerator n.crossPolynomial kind.RO kind.qW b p 0 0:=by
 obtain⟨_,_,_,_,_,_,hi,hv,hv1,_⟩:=uod pr
 have oo (v:kind.RO=1):n.finalSource=(if 0<n.secondNumerator then 1 else 0):=by
  apply pr.originY1
  cases kind<;>simp[oY.RO,oY.isNode] at v ⊢
 apply niZ (b9P pr) pr.second_numerator_nonneg _ _ _ _ _ _ _ (ticket.free pr)
 ·by_cases v:kind.RO=1
  ·have:=(hv1 v).1;lia
  lia
 ·exact fun h=>⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩
 ·linarith only[so,pr.det_eq,pr.S_eq]
 ·intro eq v
  exact⟨by simpa [eq] using oo v,(ul6 pr eq).2.2.2.2.2 v⟩
 ·intro gp v
  simpa [gp] using oo v
 ·exact fun gp pg=>(ukb pr gp pg).2.2.2.2
 intro hg hw lf _
 obtain⟨_,_,_,_,hcase⟩:=uwK pr (by omega) hw
 rcases hcase with ⟨_,_,t,_⟩|jR
 ·exact t
 exact(not_lt.mpr lf jR.2.2.2.2.2.1).elim
theorem ukf.u2f{db dt d b p:ℤ}{kind:oY}{n:TerminalPointNumbers}
  (mv:ukf db dt d kind n)(pr:aaH kind n)
  (b0:0<=b)(bi:b<=kind.qW)(bcz:kind=.zero->b=0)
  (so:4*kind.RO-3*kind.qW+b<=n.resultantDirection)
  (pn:0<=p)(ticket:up7 kind n db dt p):
  let k:=n.determinantRoot-2*db-dt
  let r:=2*n.terminalDenominator+n.finalSource-db-dt-d+d%2
  let w:=n.secondNumerator-n.firstDirection+db-d+d%2
  ∃a:ℤ,cc9 k r w a n.finalSource n.secondNumerator n.crossPolynomial
    kind.RO kind.qW b p (2*d) (d%2) /\
   a-a%2+2*(2*d)-2*(d%2)<=n.leading-n.leading%2 /\
   n.leading-n.leading%2-dt<=a-a%2+2*(2*d)-2*(d%2) /\
   a<=2*r+kind.qW+1 /\
   (0<n.secondNumerator ->
    n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-
     (2*n.terminalDenominator+n.finalSource)=a+2*n.secondNumerator-w-r /\
    n.leading-(n.determinantRoot+2*(n.secondNumerator-n.firstDirection))=a-(k+2*w)):=by
 dsimp only
 have h:n.leading<=2*(2*n.terminalDenominator+n.finalSource)+kind.qW+1:=by
  have:=pr.first_factor
  have:=pr.second_factor
  have:=pr.D_eq
  have:=pr.middle_lower
  have:=pr.cross_polynomial_nonneg
  have:=pr.first_source_simple
  lia
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 ·refine⟨n.leading,?_,by lia,by lia,by lia,by intro;constructor<;>lia⟩
  simpa using eBF pr so ticket
 ·obtain⟨dk,dr,dw,de⟩:=raw.paid pr
  have z:=raw.noG
  have bn:b=0:=by have:=raw.low;lia
  refine⟨0,?_,by have:=pr.leading_nonneg;lia,by lia,by lia,by intro g;lia⟩
  rw[dk,dr,dw,de,z,raw.low,raw.three,bn]
  simp only[sub_self,Int.zero_emod,add_zero,mul_zero]
  refine⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
   fun _=>⟨by decide,by decide,by decide,by decide,by decide⟩,?_,?_,?_,?_,bOz.raw pn⟩
  all_goals intro z;lia
 ·refine⟨n.leading-4*d+2*(d%2),?_,by lia,by have:=raw.pos;lia,by
   have:=raw.b
   have:=pr.first_factor
   have:=pr.second_factor
   have:=pr.D_eq
   have:=pr.cross_polynomial_nonneg
   have:=pr.first_source_simple
   lia,by intro;constructor<;>lia⟩
  rw[mul_zero,sub_zero,sub_zero,add_zero,show
   2*n.terminalDenominator+n.finalSource-2*d-d=2*n.terminalDenominator+n.finalSource-3*d by ring]
  have h:=raw.three
  have lo:=raw.normalize pr |>.low
  apply niZ (raw.normalize pr) pr.second_numerator_nonneg (by omega) _
   (raw.so pr b bi bcz) _ _ _ _ (ticket.fixed pr raw)
  all_goals intros;lia
end ProximityPrize.SubmissionBinaryLower.jZ
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
open ubQ
set_option maxHeartbeats 1900000
set_option maxRecDepth 5300
def TU.aOn(m:TU)(b:ℤ):ℤ :=
 match m with
 | .g | .f=>min 0 b
 | _=>0
def TU.afp(m:TU)(H G z b ν S:ℤ):Prop :=
 match m with
 | .g=>Gj.KO.un2 (G/H) (z/H) b ν S
 | .f=>Gj.KO.utW (G/H) (z/H) b ν S
 | .even=>False
 | _=>Info m.spec (G/H) b ν S z
theorem TU.afp.info{m:TU}{H G z b ν S:ℤ}
  (a:m.afp H G z b ν S)(mg:1<=G/H)(bp:0<=b)(np:0<=ν):
  ∃z0:ℤ,Info m.spec (G/H) b ν S z0:=by
 cases m with
 | g=>exact⟨_,uys mg bp np a⟩
 | f=>exact⟨_,diQ mg bp np a⟩
 | p|a=>exact⟨z,a⟩
 | even=>exact False.elim a
variable {m:TU}{H G z b h S L k r w a i t:ℤ}
theorem TU.afp.zero(afp:m.afp H 0 z b (m.aOn b) S)
  (hH:16<=H)(hz:0<=z)(hzdiv:H∣z)(hb:H*b=4*(z+t))(hl:b%2=0->0<=L)
  (hx:4∣b->0<=h)(OY:m=.p\/m=.a->b= -1 -> -1<=h):
  m.zero H t z L (H*h) (H*S):=by
 cases m with
 | g=>exact cfi t hH hz hzdiv hb hl hx afp
 | f=>exact eiu t hH hz hzdiv hb hl hx afp
 | p=>exact bsS t hH hz hzdiv hb hl hx (OY (.inl rfl)) afp
 | a=>exact bsS t hH hz hzdiv hb hl hx (OY (.inr rfl)) afp
 | even=>exact False.elim afp
theorem TU.afp.HZ(afp:m.afp H G z b (m.aOn b) S)
  (hH:16<=H)(hb:H*b=4*(k-r+w))(mg:1<=G/H)
  (hx:G=H->0<b->b%4=1->0<=h)
  (neg:m=.f\/m=.g->k-r+w<0->a+2*G<=k+2*w\/2*G+r-i<=2*k+2*w):
  m.HZ H (k-r+w) G a k r w i (H*h) (H*S):=by
 cases m with
 | g=>
  refine⟨cYY hH hb mg afp,?_,neg (.inr rfl)⟩
  intro eq one
  have eb:b=1:=mul_left_cancel₀ (show H≠0 by omega) (by rw[hb,one,mul_one])
  exact mul_nonneg (by omega) (hx eq (by omega) (by omega))
 | f=>exact⟨eBA hH hb mg afp,neg (.inl rfl)⟩
 | p|a=>exact bG8 (K:=k) (w:=w) (r:=r) hH hb afp
 | even=>exact False.elim afp
private theorem nVe(afp:m.afp H G z b (m.aOn b) S)(hH:16<=H)(hb:H*b=4*t)
  (eq:G=H)(b4Z:7*H<=4*t):
  (4*t=7*H/\-(match m with | .g=>8 | .f=>9 | _=>6)*H<=H*S)\/8*H<=4*t:=by
 have bg:7<=b:=by by_contra! h';nlinarith only[hb,h',hH,b4Z]
 rcases eq_or_lt_of_le bg with b7|b8
 ·have hp:G/H=1:=by rw[eq,Int.ediv_self (by omega:H≠0)]
  refine .inl ⟨by rw[<-b7] at hb;omega,?_⟩
  have val: -(match m with | .g=>8 | .f=>9 | _=>6)<=S:=by
   cases m with
   | g=>
    change Gj.KO.un2 _ _ _ _ _ at afp
    exact(afp.2.2.1 hp).2.2.2.2.2.2.1 b7.symm
   | f=>
    change Gj.KO.utW _ _ _ _ _ at afp
    exact(afp.2.2.1 hp).2.2.2.2.2.2.2.2.1 b7.symm
   | p=>exact(show Info TU.p.spec _ _ _ _ _ from afp).m7 hp bg
   | a=>exact(show Info TU.a.spec _ _ _ _ _ from afp).m7 hp bg
   | even=>exact False.elim afp
  exact(mul_le_mul_of_nonneg_right val (show 0<=H by omega)).trans_eq (mul_comm _ _)
 exact .inr (by nlinarith only[hb,hH,show 8<=b by omega])
theorem TU.afp.main(afp:m.afp H G z b (m.aOn b) S)
  (hH:16<=H)(hb:H*b=4*t)(mg:1<=G/H)(ht:0<=t)
  (hL0:b%2=0->0<=L)(hh4:4∣b-> -1<=h)(hh1:G=H->0<b->b%4=1->0<=h):
  m.main H t G L (H*h) (H*S):=by
 have tm:=uve hH hb hL0 hh4
 have bt:0<=b:=by by_contra! h';nlinarith only[hb,ht,h',hH]
 have z0:m.aOn b=0:=by cases m<;>simp[TU.aOn,min_eq_left bt]
 obtain⟨_,lp⟩:=(show m.afp H G z b 0 S from z0 ▸ afp).info mg bt le_rfl
 refine⟨?_,fun _=>tm.1,fun _=>tm.2,fun e=>a2j hH hb ht hL0 hh4 (hh1 e) lp e,
  by cases m<;>exact nVe afp hH hb⟩
 intro ge
 have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
 nlinarith only[lp.mult mt bt,hH]
theorem u4U(hz:H∣z)(hb:H*b=4*(z+k-r+w)):H∣4*(k-r+w):=by
 obtain⟨s,rfl⟩:=hz
 exact⟨b-4*s,by linarith only[hb]⟩
end ProximityPrize.SubmissionBinaryLower.jZ.jY
namespace ProximityPrize.SubmissionBinaryLower.jZ
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
open jY ubQ
open ubl lY Fl
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
def jY.jA.offset(d:jA):ℤ:=if d.a<0 then 1 else 0
def jY.jA.Sp(d:jA)(n:TerminalPointNumbers)
  (db dt δ b v i p c L xT yT:ℤ):ℤ :=
 d.val (n.determinantRoot-2*db-dt) (2*n.terminalDenominator+n.finalSource-db-dt-δ)
  n.finalSource (n.secondNumerator-n.firstDirection+db-δ) (n.leading-n.leading%2-d.offset*dt) n.secondNumerator
  c b v i p (2*δ) n.secondDenominator L xT yT (if 0<n.secondNumerator then n.finalSource else 0)
theorem jY.jA.i9t{cr79:ℤ}{n:TerminalPointNumbers}{d:jA}
  {db dt δ b v i p c L xT yT a:ℤ}
  (lo:n.leading-n.leading%2-dt<=a-a%2+2*(2*δ)-2*(δ%2))
  (le:a-a%2+2*(2*δ)-2*(δ%2)<=n.leading-n.leading%2)
  (pr:0<=d.MS (n.determinantRoot-2*db-dt) (2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2)
  n.finalSource (n.secondNumerator-n.firstDirection+db-δ+δ%2) a n.secondNumerator
  c b v i p (2*δ) (δ%2) n.secondDenominator L xT yT (if 0<n.secondNumerator then n.finalSource else 0)+cr79):
  0<=d.Sp n db dt δ b v i p c L xT yT+cr79:=by
 unfold jA.Sp
 rw[jA.MS,add_sub_cancel_right,add_sub_cancel_right] at pr
 unfold jA.val at pr ⊢
 unfold jA.offset
 split
 ·rename_i an
  rw[one_mul]
  linarith only[pr,mul_le_mul_of_nonpos_left lo an.le]
 ·rename_i an
  rw[zero_mul,sub_zero]
  linarith only[pr,mul_le_mul_of_nonneg_left le (le_of_not_gt an)]
theorem jY.jA.lift{n:TerminalPointNumbers}{d:jA}
  {db dt δ b v i p c L xT yT a:ℤ}
  (lo:n.leading-n.leading%2-dt<=a-a%2+2*(2*δ)-2*(δ%2))
  (le:a-a%2+2*(2*δ)-2*(δ%2)<=n.leading-n.leading%2)
  (pr:0<=d.MS (n.determinantRoot-2*db-dt) (2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2)
  n.finalSource (n.secondNumerator-n.firstDirection+db-δ+δ%2) a n.secondNumerator
  c b v i p (2*δ) (δ%2) n.secondDenominator L xT yT (if 0<n.secondNumerator then n.finalSource else 0)):
  0<=d.Sp n db dt δ b v i p c L xT yT:=by
 unfold jA.Sp
 rw[jA.MS,add_sub_cancel_right,add_sub_cancel_right] at pr
 unfold jA.val at pr ⊢
 unfold jA.offset
 split
 ·rename_i an
  rw[one_mul]
  linarith only[pr,mul_le_mul_of_nonpos_left lo an.le]
 ·rename_i an
  rw[zero_mul,sub_zero]
  linarith only[pr,mul_le_mul_of_nonneg_left le (le_of_not_gt an)]
namespace jY
def a87(b p T:ℤ):ℤ:=if 0<b/\0<p/\T=0 then 1 else 0
theorem dxB(b p T:ℤ):0<=a87 b p T:=by unfold a87;split<;>omega
theorem dwB{b p T:ℤ}(hT:0<=T):b<=0\/p<=0\/1<=T\/1<=a87 b p T:=by
 unfold a87;split<;>omega
structure bdv (m:TU)(P:ℤ)(d:jA)(S:ℤ):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  aUU k r e w v i->m.zero H (k-r+w) z L xT yT ->
  0<=d.MS k r e w a 0 c b v i p T u z L xT yT 0+S*a87 b p T
 HZ:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  H<=G->i+v<=e->w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  m.HZ H (k-r+w) G a k r w i xT yT ->
  0<=d.MS k r e w a G c b v i p T u z L xT yT e+S*a87 b p T
 KI:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H ->
  H<=G->i+v<=e->k=r-w->3*w<=2*r+3*i-4*v->(v=1->2<=r)->0<=L -> -H<=xT ->
  aqf m.spec G H a r w i L xT yT->0<=d.MS k r e w a G c b v i p T u z L xT yT e+S*a87 b p T
 main:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  High53 k r e w a H G b v i->m.main H (k-r+w) G L xT yT ->
  0<=d.MS k r e w a G c b v i p T u z L xT yT e+S*a87 b p T
def aSr(m:TU)(P:ℤ)(d:jA)(S:ℤ):Prop :=
 0<=d.n/\0<=d.p/\0<=d.l/\0<=S/\bdv m P d S
def ubq:Gj.KO->Spec
 | .psi=>a5I
 | .aux=>bh7
 | .skip=>a80
def ujE:Spec:=⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,false,0,0⟩
def urn(mode:Gj.Branch):Spec:=
 match mode with
 | .e=>cg8
 | .d=>b4j
 | .z=>ujE
def fmp(mode:Gj.Branch)(H t z V:ℤ):Prop:=
 mode=.d->z=0->(4*t= -H->2*H<=V)/\(4*t= -2*H->4*H<=V)
def cd4(mode:Gj.Branch)(H G L:ℤ):Prop:=
 mode=.z->G=H->(0<=L->2*H<=L)/\(4*H<=L->6*H<=L)
structure euS (sel:Gj.KO)(P:ℤ)(d:jA)(C S:ℤ):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT yW:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  aUU k r e w v i->TU.g.zero H (k-r+w) z L xT yT ->
  Zero (ubq sel) H (k-r+w) z L xT yW ->
  0<=d.MS k r e w a 0 c b v i p T u z L xT yT 0+C*yW
 HZ:∀ {k r e w a H G c b v i p T u z L xT yT yW sp:ℤ},
  0<=sp->2*r-w+2*i-4*v-u<=sp ->
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  H<=G->i+v<=e->w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  TU.g.HZ H (k-r+w) G a k r w i xT yT ->
  (ubq sel).low*H+(ubq sel).penalty*min 0 (4*(k-r+w))<=yW ->
  0<=d.MS k r e w a G c b v i p T u z L xT yT e+C*yW+S*sp
 KI:∀ {k r e w a H G c b v i p T u z L xT yT yW sp:ℤ},
  0<=sp->2*r-w+2*i-4*v-u<=sp ->
  uba k r e w a H G c b v i p T u z L xT->ubJ P H ->
  H<=G->i+v<=e->k=r-w->3*w<=2*r+3*i-4*v->(v=1->2<=r)->0<=L -> -H<=xT ->
  aqf TU.g.spec G H a r w i L xT yT->aqf (ubq sel) G H a r w i L xT yW ->
  0<=d.MS k r e w a G c b v i p T u z L xT yT e+C*yW+S*sp
 main:∀ {k r e w a H G c b v i p T u z L xT yT yW sp:ℤ},
  0<=sp->2*r-w+2*i-4*v-u<=sp ->
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  High53 k r e w a H G b v i->TU.g.main H (k-r+w) G L xT yT ->
  (2*H<=G->(ubq sel).Tj*H<=yW)->(G=H->ase (ubq sel) H (k-r+w) L xT yW) ->
  0<=d.MS k r e w a G c b v i p T u z L xT yT e+C*yW+S*sp
theorem ef3{mode:Gj.Branch}{m b ν l y z:ℤ}
 (h:Gj.Local mode m b ν l y)(p:0<z->0<=y):
 Info (urn mode) m b ν y z:=by
 cases mode
 ·exact jmb h p
 ·exact jlP h p
 ·have hy:y=0:=h.1
  subst y
  constructor<;>simp [urn,ujE]
theorem hyQ{mode:Gj.Branch}{m b ν y z:ℤ}
 (h:Info (urn mode) m b ν y z):Info (urn mode) m b 0 y z:=by
 refine⟨h.floor,h.mult,h.plain,h.OY,h.left,h.right,?_,?_,?_,h.m0,h.m1,h.m2,h.m3,h.m4,h.m5,h.m6,h.m7,h.pos,?_,?_⟩
 all_goals intros;omega
theorem gac{mode:Gj.Branch}{H G b ν L J:ℤ}
 (hp:16<=H)(LS:Gj.Local mode (G/H) b ν (L/H) J):cd4 mode H G L:=by
 intro hm eq
 subst mode G
 have ho:0<H:=by omega
 have e:=LS.2 (Int.ediv_self ho.ne')
 constructor
 ·intro h
  have a:=e.1 (Int.ediv_nonneg h ho.le)
  exact(Int.le_ediv_iff_mul_le ho).mp a
 ·intro h
  have a:=e.2 ((Int.le_ediv_iff_mul_le ho).mpr h)
  exact(Int.le_ediv_iff_mul_le ho).mp a
theorem hyR{mode:Gj.Branch}{H b t z V:ℤ}(hp:16<=H)(hb:H*b=4*(z+t))
  (inf:Info (urn mode) (0/H) b 0 V z)
  (div:mode=.d->z=0->(V+2*b)%8=0):fmp mode H t z (H*V):=by
 intro d e
 have lo:=inf.floor
 have md:=div d e
 rw[d] at lo
 simp only[urn,b4j] at lo
 rw[e,zero_add] at hb
 have ne:H≠0:=by omega
 constructor
 ·intro q
  have bb:b= -1:=mul_left_cancel₀ ne (by rw[hb,q,mul_neg_one])
  rw[mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by omega) (by omega)
 ·intro q
  have bb:b= -2:=mul_left_cancel₀ ne (by rw[hb,q];ring)
  rw[mul_comm 4]
  exact mul_le_mul_of_nonneg_left (by omega) (by omega)
structure fSn (m:TU)(P:ℤ)(d:jA):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  aUU k r e w v i->m.zero H (k-r+w) z L xT yT ->
  0<=d.MS k r e w a 0 c b v i (p+25*max (T-2) 0) T u z L xT yT 0
 HZ:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  H<=G->i+v<=e->w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  m.HZ H (k-r+w) G a k r w i xT yT ->
  0<=d.MS k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e
 KI:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H ->
  H<=G->i+v<=e->k=r-w->3*w<=2*r+3*i-4*v->(v=1->2<=r)->0<=L -> -H<=xT ->
  aqf m.spec G H a r w i L xT yT->0<=d.MS k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e
 main:∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  High53 k r e w a H G b v i->m.main H (k-r+w) G L xT yT ->
  0<=d.MS k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e
def urj:Spec:=⟨-2,0,-2,-2,-2,-2,0,3,-2,-2,-2,-2,-1,1,-2,-2,-2,false,0,0⟩
theorem hTZ{m b ν V z:ℤ}(h:Gj.KO.bAo m b ν V) :
   Info urj m b ν V z:=by
 refine⟨?_,fun _ _=>h.1,h.2.1,?_,fun _ _=>h.1,fun _ _=>h.1,fun _ _ _=>h.1,
  fun a c g=>((h.2.2 a).2.2 c).1 g,fun a c g=>((h.2.2 a).2.2 c).2 g,
  fun _ _=>h.1,fun _ _=>h.1,fun _ _=>h.1,fun _ _=>h.1,
  fun a=>(h.2.2 a).1,fun a=>(h.2.2 a).2.1,fun _ _=>⟨h.1,rfl⟩,
  fun _ _=>h.1,Or.inl rfl,?_,fun a c g=>((h.2.2 a).2.2 c).1 (by omega)⟩
 ·simpa [urj] using h.1
 ·intro _ _;simpa [urj] using h.1
 ·intro _ _ _;simpa [urj] using h.1
theorem m0T{m b ν V z:ℤ}(h:Gj.KO.bAo m b ν V) :
  Info urj m b 0 V z:=by
 apply hTZ (show Gj.KO.bAo m b 0 V from ?_)
 refine⟨h.1,h.2.1,fun a=>⟨(h.2.2 a).1,(h.2.2 a).2.1,?_⟩⟩
 intro _
 constructor<;>intro g<;>omega
structure eoX (profile73:Spec)(mode:Gj.Branch)(sel:Gj.KO)(P:ℤ)(d:jA)(C E:ℤ):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  aUU k r e w v i->TU.g.zero H (k-r+w) z L xT yT ->
  Zero (ubq sel) H (k-r+w) z L xT yW ->
  Zero profile73 H (k-r+w) z L xT yJ->fmp mode H (k-r+w) z yJ ->
  0<=d.MS k r e w a 0 c b v i p T u z L xT yT 0+C*yW+E*yJ
 HZ:∀ {k r e w a H G c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  H<=G->i+v<=e->w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  TU.g.HZ H (k-r+w) G a k r w i xT yT ->
  (ubq sel).low*H+(ubq sel).penalty*min 0 (4*(k-r+w))<=yW ->
  profile73.low*H<=yJ ->
  0<=d.MS k r e w a G c b v i p T u z L xT yT e+C*yW+E*yJ
 KI:∀ {k r e w a H G c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H ->
  H<=G->i+v<=e->k=r-w->3*w<=2*r+3*i-4*v->(v=1->2<=r)->0<=L -> -H<=xT ->
  aqf TU.g.spec G H a r w i L xT yT->aqf (ubq sel) G H a r w i L xT yW ->
  aqf profile73 G H a r w i L xT yJ->cd4 mode H G L ->
  0<=d.MS k r e w a G c b v i p T u z L xT yT e+C*yW+E*yJ
 main:∀ {k r e w a H G c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  High53 k r e w a H G b v i->TU.g.main H (k-r+w) G L xT yT ->
  (2*H<=G->(ubq sel).Tj*H<=yW)->(G=H->ase (ubq sel) H (k-r+w) L xT yW) ->
  (2*H<=G->profile73.Tj*H<=yJ)->(G=H->ase profile73 H (k-r+w) L xT yJ)->cd4 mode H G L ->
  0<=d.MS k r e w a G c b v i p T u z L xT yT e+C*yW+E*yJ
abbrev lf1(mode:Gj.Branch):=eoX (urn mode) mode
abbrev a4N:=eoX urj .e
structure adp (mode:Gj.Branch)(sel:Gj.KO)(P:ℤ)(d:jA)(C E:ℤ):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  aUU k r e w v i->TU.g.zero H (k-r+w) z L xT yT ->
  Zero (ubq sel) H (k-r+w) z L xT yW ->
  Zero (urn mode) H (k-r+w) z L xT yJ->fmp mode H (k-r+w) z yJ->H∣z ->
  (sel=.psi->z=0->4*(k-r+w)= -2*H -> -4*H<=yW) ->
  0<=d.MS k r e w a 0 c b v i (p+25*max (T-2) 0) T u z L xT yT 0+C*yW+E*yJ
 HZ:∀ {k r e w a H G c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  H<=G->i+v<=e->w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  TU.g.HZ H (k-r+w) G a k r w i xT yT ->
  (ubq sel).low*H+(ubq sel).penalty*min 0 (4*(k-r+w))<=yW ->
  (urn mode).low*H<=yJ ->
  0<=d.MS k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e+C*yW+E*yJ
 KI:∀ {k r e w a H G c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H ->
  H<=G->i+v<=e->k=r-w->3*w<=2*r+3*i-4*v->(v=1->2<=r)->0<=L -> -H<=xT ->
  aqf TU.g.spec G H a r w i L xT yT->aqf (ubq sel) G H a r w i L xT yW ->
  aqf (urn mode) G H a r w i L xT yJ->cd4 mode H G L ->
  0<=d.MS k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e+C*yW+E*yJ
 main:∀ {k r e w a H G c b v i p T u z L xT yT yW yJ:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  High53 k r e w a H G b v i->TU.g.main H (k-r+w) G L xT yT ->
  (2*H<=G->(ubq sel).Tj*H<=yW)->(G=H->ase (ubq sel) H (k-r+w) L xT yW) ->
  (2*H<=G->(urn mode).Tj*H<=yJ)->(G=H->ase (urn mode) H (k-r+w) L xT yJ)->cd4 mode H G L ->
  (sel=.psi->mode=.d->G=H->4*(k-r+w)=3*H -> -3*H<=yW) ->
  0<=d.MS k r e w a G c b v i (p+25*max (T-2) 0) T u z L xT yT e+C*yW+E*yJ
structure aeg (sel:Gj.KO)(P:ℤ)(d:jA)(C:ℤ):Prop where
 zero:∀ {k r e w a H c b v i p T u z L xT yT yW:ℤ},
  uba k r e w a H 0 c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  aUU k r e w v i->TU.g.zero H (k-r+w) z L xT yT ->
  Zero (ubq sel) H (k-r+w) z L xT yW ->
  0<=d.MS k r e w a 0 c b v i p T u z L xT yT 0+C*yW
 HZ:∀ {k r e w a H G c b v i p T u z L xT yT yW:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  H<=G->i+v<=e->w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
  (4*(k-r+w)<=H\/(4*(k-r+w)=2*H/\0<=L)\/3*H<=4*(k-r+w)) ->
  TU.g.HZ H (k-r+w) G a k r w i xT yT ->
  (ubq sel).low*H+(ubq sel).penalty*min 0 (4*(k-r+w))<=yW ->
  0<=d.MS k r e w a G c b v i p T u z L xT yT e+C*yW
 KI:∀ {k r e w a H G c b v i p T u z L xT yT yW:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H ->
  H<=G->i+v<=e->k=r-w->3*w<=2*r+3*i-4*v->(v=1->2<=r)->0<=L -> -H<=xT ->
  aqf TU.g.spec G H a r w i L xT yT->aqf (ubq sel) G H a r w i L xT yW ->
  0<=d.MS k r e w a G c b v i p T u z L xT yT e+C*yW
 main:∀ {k r e w a H G c b v i p T u z L xT yT yW:ℤ},
  uba k r e w a H G c b v i p T u z L xT->ubJ P H->H∣4*(k-r+w) ->
  High53 k r e w a H G b v i->TU.g.main H (k-r+w) G L xT yT ->
  (2*H<=G->(ubq sel).Tj*H<=yW)->(G=H->ase (ubq sel) H (k-r+w) L xT yW) ->
  (P=2048->H<=2048\/4096<=H) ->
  0<=d.MS k r e w a G c b v i p T u z L xT yT e+C*yW
end jY
theorem jY.u0R{sel:Gj.KO}{m b ν y z:ℤ}
 (h:Gj.KO.upE sel m b ν y)
 (hp:sel=.psi->m=0->0<z->min 0 b<=y):
 Info (ubq sel) m b ν y z:=by
 cases sel
 ·exact cvO h (hp rfl)
 ·exact dCR h
 ·exact cNH h
theorem jY.jA.die{n:TerminalPointNumbers}{d:jA}
  {db dt δ b v i p c L xT yT a add:ℤ}
  (lo:n.leading-n.leading%2-dt<=a-a%2+2*(2*δ)-2*(δ%2))
  (le:a-a%2+2*(2*δ)-2*(δ%2)<=n.leading-n.leading%2)
  (pr:0<=d.MS (n.determinantRoot-2*db-dt) (2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2)
  n.finalSource (n.secondNumerator-n.firstDirection+db-δ+δ%2) a n.secondNumerator
  c b v i p (2*δ) (δ%2) n.secondDenominator L xT yT (if 0<n.secondNumerator then n.finalSource else 0)+add):
  0<=d.Sp n db dt δ b v i p c L xT yT+add:=by
 unfold jA.Sp
 rw[jA.MS,add_sub_cancel_right,add_sub_cancel_right] at pr
 unfold jA.val at pr ⊢
 unfold jA.offset
 split
 ·rename_i an
  rw[one_mul]
  linarith only[pr,mul_le_mul_of_nonpos_left lo an.le]
 ·rename_i an
  rw[zero_mul,sub_zero]
  linarith only[pr,mul_le_mul_of_nonneg_left le (le_of_not_gt an)]
theorem ukf.l04{db dt δ bc cash:ℤ}{kind:oY}{n:TerminalPointNumbers}
  (mv:ukf db dt δ kind n)(pr:aaH kind n)
  (hn:0<n.secondNumerator ->
   n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)<0 ->
   n.leading+2*n.secondNumerator<=n.determinantRoot+2*(n.secondNumerator-n.firstDirection) \/
   n.secondNumerator+n.firstDenominator-n.crossPolynomial<=
    n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
  (bc0:0<=bc)(bci:bc<=kind.qW)(bcz:kind=.zero->bc=0)
  (so:4*kind.RO-3*kind.qW+bc<=n.resultantDirection)
  (pn:0<=cash)(ticket:up7 kind n db dt cash)
  {H b L h c S:ℤ}{sel:Gj.KO}{C W:ℤ}
  (hH:16<=H)(Cl:16∣H)(pwr:H<=2048\/4096<=H)
  (hGdiv:H∣n.secondNumerator)(hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H<=L)(hL0:b%2=0->0<=L)(hh: -2<=h)(hh0:n.secondNumerator=0->4∣b->0<=h)
  (hh4:4∣b-> -1<=h)(hh1:n.secondNumerator=H->0<b->b%4=1->0<=h)
  (afp:TU.g.afp H n.secondNumerator n.secondDenominator b (TU.g.aOn b) S)
  (OY:n.secondNumerator=0->b= -1 -> -1<=h)
  (aux:Info (ubq sel) (n.secondNumerator/H) b 0 W n.secondDenominator)
  (hnear:0<n.secondNumerator ->
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) ->
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ν:ℤ,0<ν /\
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\TU.g.afp H n.secondNumerator n.secondDenominator b ν S/\
    Info (ubq sel) (n.secondNumerator/H) b ν W n.secondDenominator)
  {P:ℤ}{d:jA}(lev:ubJ P H)(valid:aeg sel P d C):
  0<=d.Sp n db dt δ bc kind.RO kind.qW cash c L (H*h) (H*S)+C*(H*W):=by
 obtain⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn ticket
 apply jA.die ll le
 let G:=n.secondNumerator
 let e:=n.finalSource
 let i:=kind.qW
 let v:=kind.RO
 let k:=n.determinantRoot-2*db-dt
 let r:=2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2
 let w:=n.secondNumerator-n.firstDirection+db-δ+δ%2
 have kt:k-r+w=n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection):=by
  unfold k r w G
  ring
 have bet:H*b=4*(n.secondDenominator+k-r+w):=by
  unfold k r w
  linarith only[hb]
 have hd:=u4U hzdiv bet
 have zn:=pr.second_denominator_nonneg
 obtain⟨cn,hcases,_⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 have fr:uba k r e w a H G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h):=
  pl.frame hH Cl hGdiv hc cn bc0 bci zn hL (by nlinarith only[hH,hh]) lim
 change 0<=d.MS k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)+C*(H*W)
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change TU.g.afp H G _ _ _ _ at afp
  change Info _ (G/H) _ _ _ _ at aux
  rw[gz] at fr afp aux ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (afp.zero hH zn hzdiv (by linarith only[bet])
   hL0 (hh0 gz) (fun _=>OY gz)) (bsS _ hH zn hzdiv (by linarith only[bet]) hL0 (hh0 gz) (OY gz) aux)
 have hg:H<=G:=by clear*-ge hH;omega
 have gp:0<G:=by omega
 have gz:n.secondDenominator=0:=by
  rcases pr.coprime_second with t|t
  ·exact(gp.ne' t).elim
  exact t
 have ht:H*b=4*(k-r+w):=by linarith only[bet,gz]
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw[one_mul];exact hg)
 have ie:i+v<=e:=(pl.pos gp).1
 have cp:2*n.crossPolynomial<=r+i:=(pl.pos gp).2
 obtain⟨eq1,eq2⟩:=eq gp
 rw[ite_eq_left gp]
 have HZ:w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
   0<=d.MS k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e+C*(H*W):=by
  intro up ca
  refine valid.HZ fr lev hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (afp.HZ hH ht mg hh1 ?_) (bG8 hH ht aux)
  intro mf neg
  rcases hn gp (kt ▸ neg) with h1|h1
  ·left
   change n.leading-(n.determinantRoot+2*(G-n.firstDirection))=a-(k+2*w) at eq2
   change n.leading+2*G<=n.determinantRoot+2*(G-n.firstDirection) at h1
   linarith only[h1,eq2]
  right
  change G+n.firstDenominator-n.crossPolynomial<=n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection) at h1
  linarith only[h1,kt,cp,pr.first_denominator_nonneg]
 by_cases gc:G<=n.crossPolynomial
 ·exact HZ (pl.HZ gp gc).2 (Or.inl (pl.HZ gp gc).1)
 have ps:=(ukb pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases KI:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)->_ at nq
  obtain⟨zero,ν,np,nm,ll,xx,xx4,extra,aux1⟩:=nq (eq1.symm ▸ KI) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;linarith only[ht]
  obtain⟨w3,v3⟩:=pl.KI gp (lt_of_not_ge gc) kw
  have mx:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+i)<=H*ν:=by
   change 4*min (n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
    (G+n.firstDenominator-n.crossPolynomial)<=H*ν at nm
   rw[eq1] at nm
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with hq|hq
   ·rw[hq.1] at nm
    exact .inl nm
   rw[hq.1] at nm
   right
   linarith only[cp,pr.first_denominator_nonneg,nm]
  have xl: -H<=H*h:=by nlinarith only[hH,hh4 (by rw[zero];exact dvd_zero 4)]
  obtain⟨_,info⟩:=extra.info mg zero.ge np.le
  have hs:G=H\/2*H<=G:=by
   rcases upk hH hGdiv hc hg with q|q|q|q<;>clear*-q hH<;>omega
  exact valid.KI fr lev hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (aNd hH hGdiv hs info zero np mx ll xx xx4) (aNd hH hGdiv hs aux1 zero np mx ll xx xx4)
 by_cases wr:w<=r
 ·exact HZ wr (Or.inr (by clear*-KI;omega))
 obtain⟨wq,w2,w5⟩:=pl.amH (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt KI))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear*-hk il vn wr
  omega
 refine valid.main fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (afp.main hH ht mg ht0 hL0 hh4 hh1)
  ?_ (fun eq=>a2j hH ht ht0 hL0 hh4 (hh1 eq) aux eq) (fun _=>pwr)
 intro ge
 have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
 have bt:0<=b:=by by_contra! neg;nlinarith only[ht,ht0,neg,hH]
 nlinarith only[aux.mult mt bt,hH]
open ucl (Oy)
theorem ukf.l05{db dt δ bc cash:ℤ}{kind:oY}{n:TerminalPointNumbers}
  (mv:ukf db dt δ kind n)(pr:aaH kind n)
  (hn:0<n.secondNumerator ->
   n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)<0 ->
   n.leading+2*n.secondNumerator<=n.determinantRoot+2*(n.secondNumerator-n.firstDirection) \/
   n.secondNumerator+n.firstDenominator-n.crossPolynomial<=
    n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
  (bc0:0<=bc)(bci:bc<=kind.qW)(bcz:kind=.zero->bc=0)
  (so:4*kind.RO-3*kind.qW+bc<=n.resultantDirection)
  (pn:0<=cash)(ticket:up7 kind n db dt cash)
  {H b L h c S:ℤ}{sel:Gj.KO}{C W:ℤ}
  (hH:16<=H)(Cl:16∣H)
  (hGdiv:H∣n.secondNumerator)(hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H<=L)(hL0:b%2=0->0<=L)(hh: -2<=h)(hh0:n.secondNumerator=0->4∣b->0<=h)
  (hh4:4∣b-> -1<=h)(hh1:n.secondNumerator=H->0<b->b%4=1->0<=h)
  (afp:TU.g.afp H n.secondNumerator n.secondDenominator b (TU.g.aOn b) S)
  (OY:n.secondNumerator=0->b= -1 -> -1<=h)
  (aux:Info (ubq sel) (n.secondNumerator/H) b 0 W n.secondDenominator)
  (hnear:0<n.secondNumerator ->
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) ->
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ν:ℤ,0<ν /\
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\TU.g.afp H n.secondNumerator n.secondDenominator b ν S/\
    Info (ubq sel) (n.secondNumerator/H) b ν W n.secondDenominator)
  {P:ℤ}{d:jA}{u73:ℤ}(db0:0<=db)(dt0:0<=dt)(ds0:0<=δ)(lev:ubJ P H)(valid:euS sel P d C u73):
  0<=d.Sp n db dt δ bc kind.RO kind.qW cash c L (H*h) (H*S)+C*(H*W)+u73*Oy kind.qW kind.RO (2*n.terminalDenominator+n.finalSource) (n.secondNumerator-n.firstDirection) n.secondNumerator:=by
 obtain⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn ticket
 rw[add_assoc]
 apply jA.die ll le
 rw[<-add_assoc]
 let G:=n.secondNumerator
 let e:=n.finalSource
 let i:=kind.qW
 let v:=kind.RO
 let k:=n.determinantRoot-2*db-dt
 let r:=2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2
 let w:=n.secondNumerator-n.firstDirection+db-δ+δ%2
 have kt:k-r+w=n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection):=by
  unfold k r w G
  ring
 have bet:H*b=4*(n.secondDenominator+k-r+w):=by
  unfold k r w
  linarith only[hb]
 have hd:=u4U hzdiv bet
 have zn:=pr.second_denominator_nonneg
 obtain⟨cn,hcases,_⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 have fr:uba k r e w a H G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h):=
  pl.frame hH Cl hGdiv hc cn bc0 bci zn hL (by nlinarith only[hH,hh]) lim
 let sp:=Oy i v (2*n.terminalDenominator+n.finalSource) (G-n.firstDirection) G
 change 0<=d.MS k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)+C*(H*W)+u73*sp
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change TU.g.afp H G _ _ _ _ at afp
  change Info _ (G/H) _ _ _ _ at aux
  have sz:sp=0:=by unfold sp Oy;rw[if_pos gz]
  rw[sz,mul_zero,add_zero]
  rw[gz] at fr afp aux ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (afp.zero hH zn hzdiv (by linarith only[bet])
   hL0 (hh0 gz) (fun _=>OY gz)) (bsS _ hH zn hzdiv (by linarith only[bet]) hL0 (hh0 gz) (OY gz) aux)
 have hg:H<=G:=by clear*-ge hH;omega
 have gp:0<G:=by omega
 have sp0:0<=sp:=by unfold sp Oy;rw[if_neg gp.ne'];exact le_max_left _ _
 have sp1:2*r-w+2*i-4*v-δ%2<=sp:=by
  unfold sp Oy
  rw[if_neg gp.ne']
  apply le_trans _ (le_max_right _ _)
  unfold r w
  linarith only[db0,dt0,ds0]
 have gz:n.secondDenominator=0:=by
  rcases pr.coprime_second with t|t
  ·exact(gp.ne' t).elim
  exact t
 have ht:H*b=4*(k-r+w):=by linarith only[bet,gz]
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw[one_mul];exact hg)
 have ie:i+v<=e:=(pl.pos gp).1
 have cp:2*n.crossPolynomial<=r+i:=(pl.pos gp).2
 obtain⟨eq1,eq2⟩:=eq gp
 rw[ite_eq_left gp]
 have HZ:w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
   0<=d.MS k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e+C*(H*W)+u73*Oy kind.qW kind.RO (2*n.terminalDenominator+n.finalSource) (n.secondNumerator-n.firstDirection) n.secondNumerator:=by
  intro up ca
  refine valid.HZ sp0 sp1 fr lev hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (afp.HZ hH ht mg hh1 ?_) (bG8 hH ht aux)
  intro mf neg
  rcases hn gp (kt ▸ neg) with h1|h1
  ·left
   change n.leading-(n.determinantRoot+2*(G-n.firstDirection))=a-(k+2*w) at eq2
   change n.leading+2*G<=n.determinantRoot+2*(G-n.firstDirection) at h1
   linarith only[h1,eq2]
  right
  change G+n.firstDenominator-n.crossPolynomial<=n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection) at h1
  linarith only[h1,kt,cp,pr.first_denominator_nonneg]
 by_cases gc:G<=n.crossPolynomial
 ·exact HZ (pl.HZ gp gc).2 (Or.inl (pl.HZ gp gc).1)
 have ps:=(ukb pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases KI:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)->_ at nq
  obtain⟨zero,ν,np,nm,ll,xx,xx4,extra,aux1⟩:=nq (eq1.symm ▸ KI) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;linarith only[ht]
  obtain⟨w3,v3⟩:=pl.KI gp (lt_of_not_ge gc) kw
  have mx:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+i)<=H*ν:=by
   change 4*min (n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
    (G+n.firstDenominator-n.crossPolynomial)<=H*ν at nm
   rw[eq1] at nm
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with hq|hq
   ·rw[hq.1] at nm
    exact .inl nm
   rw[hq.1] at nm
   right
   linarith only[cp,pr.first_denominator_nonneg,nm]
  have xl: -H<=H*h:=by nlinarith only[hH,hh4 (by rw[zero];exact dvd_zero 4)]
  obtain⟨_,info⟩:=extra.info mg zero.ge np.le
  have hs:G=H\/2*H<=G:=by
   rcases upk hH hGdiv hc hg with q|q|q|q<;>clear*-q hH<;>omega
  exact valid.KI sp0 sp1 fr lev hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (aNd hH hGdiv hs info zero np mx ll xx xx4) (aNd hH hGdiv hs aux1 zero np mx ll xx xx4)
 by_cases wr:w<=r
 ·exact HZ wr (Or.inr (by clear*-KI;omega))
 obtain⟨wq,w2,w5⟩:=pl.amH (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt KI))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear*-hk il vn wr
  omega
 refine valid.main sp0 sp1 fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (afp.main hH ht mg ht0 hL0 hh4 hh1)
  ?_ (fun eq=>a2j hH ht ht0 hL0 hh4 (hh1 eq) aux eq)
 intro ge
 have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
 have bt:0<=b:=by by_contra! neg;nlinarith only[ht,ht0,neg,hH]
 nlinarith only[aux.mult mt bt,hH]
theorem ukf.hzA{db dt δ bc cash:ℤ}{kind:oY}{n:TerminalPointNumbers}
  (mv:ukf db dt δ kind n)(pr:aaH kind n)
  (hn:0<n.secondNumerator ->
   n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)<0 ->
   n.leading+2*n.secondNumerator<=n.determinantRoot+2*(n.secondNumerator-n.firstDirection) \/
   n.secondNumerator+n.firstDenominator-n.crossPolynomial<=
    n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
  (bc0:0<=bc)(bci:bc<=kind.qW)(bcz:kind=.zero->bc=0)
  (so:4*kind.RO-3*kind.qW+bc<=n.resultantDirection)
  (pn:0<=cash)(ticket:up7 kind n db dt cash)
  {H b L h c S:ℤ}{sel:Gj.KO}{C W E J:ℤ}{mode:Gj.Branch}{profile73:Spec}
  (hH:16<=H)(Cl:16∣H)
  (hGdiv:H∣n.secondNumerator)(hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H<=L)(hL0:b%2=0->0<=L)(hh: -2<=h)(hh0:n.secondNumerator=0->4∣b->0<=h)
  (hh4:4∣b-> -1<=h)(hh1:n.secondNumerator=H->0<b->b%4=1->0<=h)
  (afp:TU.g.afp H n.secondNumerator n.secondDenominator b (TU.g.aOn b) S)
  (OY:n.secondNumerator=0->b= -1 -> -1<=h)
  (aux:Info (ubq sel) (n.secondNumerator/H) b 0 W n.secondDenominator)
  (eq73:mode=.d->profile73=urn mode)(pen73:profile73.penalty=0)
  (LS:Info profile73 (n.secondNumerator/H) b 0 J n.secondDenominator)
  (je:mode=.d->n.secondNumerator=0->n.secondDenominator=0->(J+2*b)%8=0)
  (jL:cd4 mode H n.secondNumerator L)
  (hnear:0<n.secondNumerator ->
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) ->
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ν:ℤ,0<ν /\
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\TU.g.afp H n.secondNumerator n.secondDenominator b ν S/\
    Info (ubq sel) (n.secondNumerator/H) b ν W n.secondDenominator/\
    Info profile73 (n.secondNumerator/H) b ν J n.secondDenominator)
  {P:ℤ}{d:jA}(lev:ubJ P H)(valid:eoX profile73 mode sel P d C E):
  0<=d.Sp n db dt δ bc kind.RO kind.qW cash c L (H*h) (H*S)+C*(H*W)+E*(H*J):=by
 obtain⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn ticket
 rw[add_assoc]
 apply jA.die ll le
 let G:=n.secondNumerator
 let e:=n.finalSource
 let i:=kind.qW
 let v:=kind.RO
 let k:=n.determinantRoot-2*db-dt
 let r:=2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2
 let w:=n.secondNumerator-n.firstDirection+db-δ+δ%2
 have kt:k-r+w=n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection):=by
  unfold k r w G
  ring
 have bet:H*b=4*(n.secondDenominator+k-r+w):=by
  unfold k r w
  linarith only[hb]
 have hd:=u4U hzdiv bet
 have zn:=pr.second_denominator_nonneg
 obtain⟨cn,hcases,_⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 have fr:uba k r e w a H G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h):=
  pl.frame hH Cl hGdiv hc cn bc0 bci zn hL (by nlinarith only[hH,hh]) lim
 rw[<- add_assoc]
 change 0<=d.MS k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)+C*(H*W)+E*(H*J)
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change TU.g.afp H G _ _ _ _ at afp
  change Info _ (G/H) _ _ _ _ at aux
  change Info _ (G/H) _ _ _ _ at LS
  rw[gz] at fr afp aux LS ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (afp.zero hH zn hzdiv (by linarith only[bet])
   hL0 (hh0 gz) (fun _=>OY gz)) (bsS _ hH zn hzdiv (by linarith only[bet]) hL0 (hh0 gz) (OY gz) aux)
   (bsS _ hH zn hzdiv (by linarith only[bet]) hL0 (hh0 gz) (OY gz) LS)
   (by
    by_cases ed:mode=.d
    ·rw [eq73 ed] at LS
     exact hyR hH (by linarith only[bet]) LS (fun hm=>je hm gz)
    exact fun hx=>(ed hx).elim)
 have hg:H<=G:=by clear*-ge hH;omega
 have gp:0<G:=by omega
 have gz:n.secondDenominator=0:=by
  rcases pr.coprime_second with t|t
  ·exact(gp.ne' t).elim
  exact t
 have ht:H*b=4*(k-r+w):=by linarith only[bet,gz]
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw[one_mul];exact hg)
 have ie:i+v<=e:=(pl.pos gp).1
 have cp:2*n.crossPolynomial<=r+i:=(pl.pos gp).2
 obtain⟨eq1,eq2⟩:=eq gp
 rw[ite_eq_left gp]
 have HZ:w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
   0<=d.MS k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e+C*(H*W)+E*(H*J):=by
  intro up ca
  refine valid.HZ fr lev hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (afp.HZ hH ht mg hh1 ?_) (bG8 hH ht aux) (by
    have v:=bG8 hH ht LS
    simpa only [pen73,zero_mul,add_zero] using v)
  intro mf neg
  rcases hn gp (kt ▸ neg) with h1|h1
  ·left
   change n.leading-(n.determinantRoot+2*(G-n.firstDirection))=a-(k+2*w) at eq2
   change n.leading+2*G<=n.determinantRoot+2*(G-n.firstDirection) at h1
   linarith only[h1,eq2]
  right
  change G+n.firstDenominator-n.crossPolynomial<=n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection) at h1
  linarith only[h1,kt,cp,pr.first_denominator_nonneg]
 by_cases gc:G<=n.crossPolynomial
 ·exact HZ (pl.HZ gp gc).2 (Or.inl (pl.HZ gp gc).1)
 have ps:=(ukb pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases KI:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)->_ at nq
  obtain⟨zero,ν,np,nm,ll,xx,xx4,extra,aux1,jet1⟩:=nq (eq1.symm ▸ KI) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;linarith only[ht]
  obtain⟨w3,v3⟩:=pl.KI gp (lt_of_not_ge gc) kw
  have mx:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+i)<=H*ν:=by
   change 4*min (n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
    (G+n.firstDenominator-n.crossPolynomial)<=H*ν at nm
   rw[eq1] at nm
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with hq|hq
   ·rw[hq.1] at nm
    exact .inl nm
   rw[hq.1] at nm
   right
   linarith only[cp,pr.first_denominator_nonneg,nm]
  have xl: -H<=H*h:=by nlinarith only[hH,hh4 (by rw[zero];exact dvd_zero 4)]
  obtain⟨_,info⟩:=extra.info mg zero.ge np.le
  have hs:G=H\/2*H<=G:=by
   rcases upk hH hGdiv hc hg with q|q|q|q<;>clear*-q hH<;>omega
  exact valid.KI fr lev hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (aNd hH hGdiv hs info zero np mx ll xx xx4) (aNd hH hGdiv hs aux1 zero np mx ll xx xx4)
   (aNd hH hGdiv hs jet1 zero np mx ll xx xx4) jL
 by_cases wr:w<=r
 ·exact HZ wr (Or.inr (by clear*-KI;omega))
 obtain⟨wq,w2,w5⟩:=pl.amH (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt KI))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear*-hk il vn wr
  omega
 refine valid.main fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (afp.main hH ht mg ht0 hL0 hh4 hh1)
  ?_ (fun eq=>a2j hH ht ht0 hL0 hh4 (hh1 eq) aux eq) ?_ (fun eq=>a2j hH ht ht0 hL0 hh4 (hh1 eq) LS eq) jL
 all_goals
  intro ge
  have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
  have bt:0<=b:=by by_contra! neg;nlinarith only[ht,ht0,neg,hH]
 nlinarith only[aux.mult mt bt,hH]
 nlinarith only[LS.mult mt bt,hH]
theorem ukf.l03{db dt δ bc cash:ℤ}{kind:oY}{n:TerminalPointNumbers}
  (mv:ukf db dt δ kind n)(pr:aaH kind n)
  (hn:0<n.secondNumerator ->
   n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)<0 ->
   n.leading+2*n.secondNumerator<=n.determinantRoot+2*(n.secondNumerator-n.firstDirection) \/
   n.secondNumerator+n.firstDenominator-n.crossPolynomial<=
    n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
  (bc0:0<=bc)(bci:bc<=kind.qW)(bcz:kind=.zero->bc=0)
  (so:4*kind.RO-3*kind.qW+bc<=n.resultantDirection)
  (pn:0<=cash)(ticket:up7 kind n db dt cash)
  {H b L h c S:ℤ}{sel:Gj.KO}{C W E J:ℤ}{mode:Gj.Branch}
  (hH:16<=H)(Cl:16∣H)
  (hGdiv:H∣n.secondNumerator)(hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H<=L)(hL0:b%2=0->0<=L)(hh: -2<=h)(hh0:n.secondNumerator=0->4∣b->0<=h)
  (hh4:4∣b-> -1<=h)(hh1:n.secondNumerator=H->0<b->b%4=1->0<=h)
  (afp:TU.g.afp H n.secondNumerator n.secondDenominator b (TU.g.aOn b) S)
  (OY:n.secondNumerator=0->b= -1 -> -1<=h)
  (aux:Info (ubq sel) (n.secondNumerator/H) b 0 W n.secondDenominator)
  (LS:Info (urn mode) (n.secondNumerator/H) b 0 J n.secondDenominator)
  (je:mode=.d->n.secondNumerator=0->n.secondDenominator=0->(J+2*b)%8=0)
  (negPsi73:sel=.psi->n.secondNumerator=0->n.secondDenominator=0->b= -2 -> -4<=W)
  (mainPsi73:sel=.psi->mode=.d->n.secondNumerator=H->b=3 -> -3<=W)
  (jL:cd4 mode H n.secondNumerator L)
  (hnear:0<n.secondNumerator ->
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) ->
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ν:ℤ,0<ν /\
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\TU.g.afp H n.secondNumerator n.secondDenominator b ν S/\
    Info (ubq sel) (n.secondNumerator/H) b ν W n.secondDenominator/\
    Info (urn mode) (n.secondNumerator/H) b ν J n.secondDenominator)
  {P:ℤ}{d:jA}(lev:ubJ P H)(valid:adp mode sel P d C E):
  0<=d.Sp n db dt δ bc kind.RO kind.qW (cash+25*max (2*δ-2) 0) c L (H*h) (H*S)+C*(H*W)+E*(H*J):=by
 obtain⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn ticket
 rw[add_assoc]
 apply jA.die ll le
 let G:=n.secondNumerator
 let e:=n.finalSource
 let i:=kind.qW
 let v:=kind.RO
 let k:=n.determinantRoot-2*db-dt
 let r:=2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2
 let w:=n.secondNumerator-n.firstDirection+db-δ+δ%2
 have kt:k-r+w=n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection):=by
  unfold k r w G
  ring
 have bet:H*b=4*(n.secondDenominator+k-r+w):=by
  unfold k r w
  linarith only[hb]
 have hd:=u4U hzdiv bet
 have zn:=pr.second_denominator_nonneg
 obtain⟨cn,hcases,_⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 have fr:uba k r e w a H G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h):=
  pl.frame hH Cl hGdiv hc cn bc0 bci zn hL (by nlinarith only[hH,hh]) lim
 rw[<- add_assoc]
 change 0<=d.MS k r e w a G c bc v i (cash+25*max (2*δ-2) 0) (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)+C*(H*W)+E*(H*J)
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change TU.g.afp H G _ _ _ _ at afp
  change Info _ (G/H) _ _ _ _ at aux
  change Info _ (G/H) _ _ _ _ at LS
  rw[gz] at fr afp aux LS ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (afp.zero hH zn hzdiv (by linarith only[bet])
   hL0 (hh0 gz) (fun _=>OY gz)) (bsS _ hH zn hzdiv (by linarith only[bet]) hL0 (hh0 gz) (OY gz) aux)
   (bsS _ hH zn hzdiv (by linarith only[bet]) hL0 (hh0 gz) (OY gz) LS)
   (hyR hH (by linarith only[bet]) LS (fun hm=>je hm gz)) hzdiv (by
    intro ps aQl b73
    have g73:b= -2:=by
     apply mul_left_cancel₀ (show H≠0 by omega)
     linarith only[bet,aQl,b73]
    have w73:=negPsi73 ps gz aQl g73
    nlinarith only[w73,hH])
 have hg:H<=G:=by clear*-ge hH;omega
 have gp:0<G:=by omega
 have gz:n.secondDenominator=0:=by
  rcases pr.coprime_second with t|t
  ·exact(gp.ne' t).elim
  exact t
 have ht:H*b=4*(k-r+w):=by linarith only[bet,gz]
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw[one_mul];exact hg)
 have ie:i+v<=e:=(pl.pos gp).1
 have cp:2*n.crossPolynomial<=r+i:=(pl.pos gp).2
 obtain⟨eq1,eq2⟩:=eq gp
 rw[ite_eq_left gp]
 have HZ:w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
   0<=d.MS k r e w a G c bc v i (cash+25*max (2*δ-2) 0) (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e+C*(H*W)+E*(H*J):=by
  intro up ca
  refine valid.HZ fr lev hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (afp.HZ hH ht mg hh1 ?_) (bG8 hH ht aux) (by
    have v:=bG8 hH ht LS
    cases mode<;>simp only[urn,cg8,b4j,ujE,zero_mul,add_zero] at v ⊢<;>exact v)
  intro mf neg
  rcases hn gp (kt ▸ neg) with h1|h1
  ·left
   change n.leading-(n.determinantRoot+2*(G-n.firstDirection))=a-(k+2*w) at eq2
   change n.leading+2*G<=n.determinantRoot+2*(G-n.firstDirection) at h1
   linarith only[h1,eq2]
  right
  change G+n.firstDenominator-n.crossPolynomial<=n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection) at h1
  linarith only[h1,kt,cp,pr.first_denominator_nonneg]
 by_cases gc:G<=n.crossPolynomial
 ·exact HZ (pl.HZ gp gc).2 (Or.inl (pl.HZ gp gc).1)
 have ps:=(ukb pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases KI:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)->_ at nq
  obtain⟨zero,ν,np,nm,ll,xx,xx4,extra,aux1,jet1⟩:=nq (eq1.symm ▸ KI) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;linarith only[ht]
  obtain⟨w3,v3⟩:=pl.KI gp (lt_of_not_ge gc) kw
  have mx:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+i)<=H*ν:=by
   change 4*min (n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
    (G+n.firstDenominator-n.crossPolynomial)<=H*ν at nm
   rw[eq1] at nm
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with hq|hq
   ·rw[hq.1] at nm
    exact .inl nm
   rw[hq.1] at nm
   right
   linarith only[cp,pr.first_denominator_nonneg,nm]
  have xl: -H<=H*h:=by nlinarith only[hH,hh4 (by rw[zero];exact dvd_zero 4)]
  obtain⟨_,info⟩:=extra.info mg zero.ge np.le
  have hs:G=H\/2*H<=G:=by
   rcases upk hH hGdiv hc hg with q|q|q|q<;>clear*-q hH<;>omega
  exact valid.KI fr lev hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (aNd hH hGdiv hs info zero np mx ll xx xx4) (aNd hH hGdiv hs aux1 zero np mx ll xx xx4)
   (aNd hH hGdiv hs jet1 zero np mx ll xx xx4) jL
 by_cases wr:w<=r
 ·exact HZ wr (Or.inr (by clear*-KI;omega))
 obtain⟨wq,w2,w5⟩:=pl.amH (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt KI))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear*-hk il vn wr
  omega
 refine valid.main fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (afp.main hH ht mg ht0 hL0 hh4 hh1)
  ?_ (fun eq=>a2j hH ht ht0 hL0 hh4 (hh1 eq) aux eq) ?_ (fun eq=>a2j hH ht ht0 hL0 hh4 (hh1 eq) LS eq) jL (by
    intro ps md gh b73
    have g73:b=3:=by
     apply mul_left_cancel₀ (show H≠0 by omega)
     linarith only[ht,b73]
    have w73:=mainPsi73 ps md gh g73
    nlinarith only[w73,hH])
 all_goals
  intro ge
  have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr ge
  have bt:0<=b:=by by_contra! neg;nlinarith only[ht,ht0,neg,hH]
 nlinarith only[aux.mult mt bt,hH]
 nlinarith only[LS.mult mt bt,hH]
theorem ukf.utj{db dt δ bc cash:ℤ}{kind:oY}{n:TerminalPointNumbers}
  (mv:ukf db dt δ kind n)(pr:aaH kind n)
  (bc0:0<=bc)(bci:bc<=kind.qW)(bcz:kind=.zero->bc=0)
  (so:4*kind.RO-3*kind.qW+bc<=n.resultantDirection)
  (pn:0<=cash)(ticket:up7 kind n db dt cash)
  {H b L h c S:ℤ}{m:TU}
  (hH:16<=H)(Cl:16∣H)
  (hGdiv:H∣n.secondNumerator)(hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H<=L)(hL0:b%2=0->0<=L)(hh: -2<=h)(hh0:n.secondNumerator=0->4∣b->0<=h)
  (hh4:4∣b-> -1<=h)(hh1:n.secondNumerator=H->0<b->b%4=1->0<=h)
  (afp:m.afp H n.secondNumerator n.secondDenominator b (m.aOn b) S)
  (OY:m=.p\/m=.a->n.secondNumerator=0->b= -1 -> -1<=h)
  (hn:m=.f\/m=.g->0<n.secondNumerator ->
   n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)<0 ->
   n.leading+2*n.secondNumerator<=n.determinantRoot+2*(n.secondNumerator-n.firstDirection) \/
   n.secondNumerator+n.firstDenominator-n.crossPolynomial<=
    n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
  (hnear:0<n.secondNumerator ->
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) ->
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ν:ℤ,0<ν /\
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\m.afp H n.secondNumerator n.secondDenominator b ν S)
  {P:ℤ}{d:jA}(lev:ubJ P H)(valid:Rules53 m P d):
  0<=d.Sp n db dt δ bc kind.RO kind.qW cash c L (H*h) (H*S):=by
 obtain⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn ticket
 apply jA.lift ll le
 let G:=n.secondNumerator
 let e:=n.finalSource
 let i:=kind.qW
 let v:=kind.RO
 let k:=n.determinantRoot-2*db-dt
 let r:=2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2
 let w:=n.secondNumerator-n.firstDirection+db-δ+δ%2
 have kt:k-r+w=n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection):=by
  unfold k r w G
  ring
 have bet:H*b=4*(n.secondDenominator+k-r+w):=by
  unfold k r w
  linarith only[hb]
 have hd:=u4U hzdiv bet
 have zn:=pr.second_denominator_nonneg
 obtain⟨cn,hcases,_⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 have fr:uba k r e w a H G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h):=
  pl.frame hH Cl hGdiv hc cn bc0 bci zn hL (by nlinarith only[hH,hh]) lim
 change 0<=d.MS k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change m.afp H G _ _ _ _ at afp
  rw[gz] at fr afp ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (afp.zero hH zn hzdiv (by linarith only[bet])
   hL0 (hh0 gz) (fun pm=>OY pm gz))
 have hg:H<=G:=by clear*-ge hH;omega
 have gp:0<G:=by omega
 have gz:n.secondDenominator=0:=by
  rcases pr.coprime_second with t|t
  ·exact(gp.ne' t).elim
  exact t
 have ht:H*b=4*(k-r+w):=by linarith only[bet,gz]
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw[one_mul];exact hg)
 have ie:i+v<=e:=(pl.pos gp).1
 have cp:2*n.crossPolynomial<=r+i:=(pl.pos gp).2
 obtain⟨eq1,eq2⟩:=eq gp
 rw[ite_eq_left gp]
 have HZ:w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
   0<=d.MS k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e:=by
  intro up ca
  refine valid.HZ fr lev hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (afp.HZ hH ht mg hh1 ?_)
  intro mf neg
  rcases hn mf gp (kt ▸ neg) with h1|h1
  ·left
   change n.leading-(n.determinantRoot+2*(G-n.firstDirection))=a-(k+2*w) at eq2
   change n.leading+2*G<=n.determinantRoot+2*(G-n.firstDirection) at h1
   linarith only[h1,eq2]
  right
  change G+n.firstDenominator-n.crossPolynomial<=n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection) at h1
  linarith only[h1,kt,cp,pr.first_denominator_nonneg]
 by_cases gc:G<=n.crossPolynomial
 ·exact HZ (pl.HZ gp gc).2 (Or.inl (pl.HZ gp gc).1)
 have ps:=(ukb pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases KI:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)->_ at nq
  obtain⟨zero,ν,np,nm,ll,xx,xx4,extra⟩:=nq (eq1.symm ▸ KI) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;linarith only[ht]
  obtain⟨w3,v3⟩:=pl.KI gp (lt_of_not_ge gc) kw
  have mx:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+i)<=H*ν:=by
   change 4*min (n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
    (G+n.firstDenominator-n.crossPolynomial)<=H*ν at nm
   rw[eq1] at nm
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with hq|hq
   ·rw[hq.1] at nm
    exact .inl nm
   rw[hq.1] at nm
   right
   linarith only[cp,pr.first_denominator_nonneg,nm]
  have xl: -H<=H*h:=by nlinarith only[hH,hh4 (by rw[zero];exact dvd_zero 4)]
  obtain⟨_,info⟩:=extra.info mg zero.ge np.le
  have hs:G=H\/2*H<=G:=by
   rcases upk hH hGdiv hc hg with q|q|q|q<;>clear*-q hH<;>omega
  exact valid.KI fr lev hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (aNd hH hGdiv hs info zero np mx ll xx xx4)
 by_cases wr:w<=r
 ·exact HZ wr (Or.inr (by clear*-KI;omega))
 obtain⟨wq,w2,w5⟩:=pl.amH (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt KI))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear*-hk il vn wr
  omega
 exact valid.main fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (afp.main hH ht mg ht0 hL0 hh4 hh1)
theorem ukf.eC6{c79:ℤ}{db dt δ bc cash:ℤ}{kind:oY}{n:TerminalPointNumbers}
  (mv:ukf db dt δ kind n)(pr:aaH kind n)
  (bc0:0<=bc)(bci:bc<=kind.qW)(bcz:kind=.zero->bc=0)
  (so:4*kind.RO-3*kind.qW+bc<=n.resultantDirection)
  (pn:0<=cash)(ticket:up7 kind n db dt cash)
  {H b L h c S:ℤ}{m:TU}
  (hH:16<=H)(Cl:16∣H)
  (hGdiv:H∣n.secondNumerator)(hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H<=L)(hL0:b%2=0->0<=L)(hh: -2<=h)(hh0:n.secondNumerator=0->4∣b->0<=h)
  (hh4:4∣b-> -1<=h)(hh1:n.secondNumerator=H->0<b->b%4=1->0<=h)
  (afp:m.afp H n.secondNumerator n.secondDenominator b (m.aOn b) S)
  (OY:m=.p\/m=.a->n.secondNumerator=0->b= -1 -> -1<=h)
  (hn:m=.f\/m=.g->0<n.secondNumerator ->
   n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)<0 ->
   n.leading+2*n.secondNumerator<=n.determinantRoot+2*(n.secondNumerator-n.firstDirection) \/
   n.secondNumerator+n.firstDenominator-n.crossPolynomial<=
    n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
  (hnear:0<n.secondNumerator ->
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) ->
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ν:ℤ,0<ν /\
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\m.afp H n.secondNumerator n.secondDenominator b ν S)
  {P:ℤ}{d:jA}(lev:ubJ P H)(valid:bdv m P d c79):
  0<=d.Sp n db dt δ bc kind.RO kind.qW cash c L (H*h) (H*S)+c79*a87 bc cash (2*δ):=by
 obtain⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn ticket
 apply jA.i9t ll le
 let G:=n.secondNumerator
 let e:=n.finalSource
 let i:=kind.qW
 let v:=kind.RO
 let k:=n.determinantRoot-2*db-dt
 let r:=2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2
 let w:=n.secondNumerator-n.firstDirection+db-δ+δ%2
 have kt:k-r+w=n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection):=by
  unfold k r w G
  ring
 have bet:H*b=4*(n.secondDenominator+k-r+w):=by
  unfold k r w
  linarith only[hb]
 have hd:=u4U hzdiv bet
 have zn:=pr.second_denominator_nonneg
 obtain⟨cn,hcases,_⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 have fr:uba k r e w a H G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h):=
  pl.frame hH Cl hGdiv hc cn bc0 bci zn hL (by nlinarith only[hH,hh]) lim
 change 0<=d.MS k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)+c79*a87 bc cash (2*δ)
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change m.afp H G _ _ _ _ at afp
  rw[gz] at fr afp ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (afp.zero hH zn hzdiv (by linarith only[bet])
   hL0 (hh0 gz) (fun pm=>OY pm gz))
 have hg:H<=G:=by clear*-ge hH;omega
 have gp:0<G:=by omega
 have gz:n.secondDenominator=0:=by
  rcases pr.coprime_second with t|t
  ·exact(gp.ne' t).elim
  exact t
 have ht:H*b=4*(k-r+w):=by linarith only[bet,gz]
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw[one_mul];exact hg)
 have ie:i+v<=e:=(pl.pos gp).1
 have cp:2*n.crossPolynomial<=r+i:=(pl.pos gp).2
 obtain⟨eq1,eq2⟩:=eq gp
 rw[ite_eq_left gp]
 have HZ:w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
   0<=d.MS k r e w a G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e+c79*a87 bc cash (2*δ):=by
  intro up ca
  refine valid.HZ fr lev hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (afp.HZ hH ht mg hh1 ?_)
  intro mf neg
  rcases hn mf gp (kt ▸ neg) with h1|h1
  ·left
   change n.leading-(n.determinantRoot+2*(G-n.firstDirection))=a-(k+2*w) at eq2
   change n.leading+2*G<=n.determinantRoot+2*(G-n.firstDirection) at h1
   linarith only[h1,eq2]
  right
  change G+n.firstDenominator-n.crossPolynomial<=n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection) at h1
  linarith only[h1,kt,cp,pr.first_denominator_nonneg]
 by_cases gc:G<=n.crossPolynomial
 ·exact HZ (pl.HZ gp gc).2 (Or.inl (pl.HZ gp gc).1)
 have ps:=(ukb pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases KI:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)->_ at nq
  obtain⟨zero,ν,np,nm,ll,xx,xx4,extra⟩:=nq (eq1.symm ▸ KI) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;linarith only[ht]
  obtain⟨w3,v3⟩:=pl.KI gp (lt_of_not_ge gc) kw
  have mx:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+i)<=H*ν:=by
   change 4*min (n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
    (G+n.firstDenominator-n.crossPolynomial)<=H*ν at nm
   rw[eq1] at nm
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with hq|hq
   ·rw[hq.1] at nm
    exact .inl nm
   rw[hq.1] at nm
   right
   linarith only[cp,pr.first_denominator_nonneg,nm]
  have xl: -H<=H*h:=by nlinarith only[hH,hh4 (by rw[zero];exact dvd_zero 4)]
  obtain⟨_,info⟩:=extra.info mg zero.ge np.le
  have hs:G=H\/2*H<=G:=by
   rcases upk hH hGdiv hc hg with q|q|q|q<;>clear*-q hH<;>omega
  exact valid.KI fr lev hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (aNd hH hGdiv hs info zero np mx ll xx xx4)
 by_cases wr:w<=r
 ·exact HZ wr (Or.inr (by clear*-KI;omega))
 obtain⟨wq,w2,w5⟩:=pl.amH (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt KI))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear*-hk il vn wr
  omega
 exact valid.main fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (afp.main hH ht mg ht0 hL0 hh4 hh1)
theorem ukf.hzy{db dt δ bc cash:ℤ}{kind:oY}{n:TerminalPointNumbers}
  (mv:ukf db dt δ kind n)(pr:aaH kind n)
  (bc0:0<=bc)(bci:bc<=kind.qW)(bcz:kind=.zero->bc=0)
  (so:4*kind.RO-3*kind.qW+bc<=n.resultantDirection)
  (pn:0<=cash)(ticket:up7 kind n db dt cash)
  {H b L h c S:ℤ}{m:TU}
  (hH:16<=H)(Cl:16∣H)
  (hGdiv:H∣n.secondNumerator)(hzdiv:H∣n.secondDenominator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (hb:H*b=4*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  (hL: -H<=L)(hL0:b%2=0->0<=L)(hh: -2<=h)(hh0:n.secondNumerator=0->4∣b->0<=h)
  (hh4:4∣b-> -1<=h)(hh1:n.secondNumerator=H->0<b->b%4=1->0<=h)
  (afp:m.afp H n.secondNumerator n.secondDenominator b (m.aOn b) S)
  (OY:m=.p\/m=.a->n.secondNumerator=0->b= -1 -> -1<=h)
  (hn:m=.f\/m=.g->0<n.secondNumerator ->
   n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)<0 ->
   n.leading+2*n.secondNumerator<=n.determinantRoot+2*(n.secondNumerator-n.firstDirection) \/
   n.secondNumerator+n.firstDenominator-n.crossPolynomial<=
    n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
  (hnear:0<n.secondNumerator ->
   0<n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) ->
   0<n.secondNumerator+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ν:ℤ,0<ν /\
    4*min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
     (n.secondNumerator+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν%2)<=L/\ν-2<=h/\(4<=ν->3<=h)/\m.afp H n.secondNumerator n.secondDenominator b ν S)
  {P:ℤ}{d:jA}(lev:ubJ P H)(valid:fSn m P d):
  0<=d.Sp n db dt δ bc kind.RO kind.qW (cash+25*max (2*δ-2) 0) c L (H*h) (H*S):=by
 obtain⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn ticket
 apply jA.lift ll le
 let G:=n.secondNumerator
 let e:=n.finalSource
 let i:=kind.qW
 let v:=kind.RO
 let k:=n.determinantRoot-2*db-dt
 let r:=2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2
 let w:=n.secondNumerator-n.firstDirection+db-δ+δ%2
 have kt:k-r+w=n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection):=by
  unfold k r w G
  ring
 have bet:H*b=4*(n.secondDenominator+k-r+w):=by
  unfold k r w
  linarith only[hb]
 have hd:=u4U hzdiv bet
 have zn:=pr.second_denominator_nonneg
 obtain⟨cn,hcases,_⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 have fr:uba k r e w a H G c bc v i cash (2*δ) (δ%2) n.secondDenominator L (H*h):=
  pl.frame hH Cl hGdiv hc cn bc0 bci zn hL (by nlinarith only[hH,hh]) lim
 change 0<=d.MS k r e w a G c bc v i (cash+25*max (2*δ-2) 0) (2*δ) (δ%2) n.secondDenominator L (H*h)
  (H*S) (if 0<G then e else 0)
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  change m.afp H G _ _ _ _ at afp
  rw[gz] at fr afp ⊢
  rw[ite_eq_right (lt_irrefl _)]
  exact valid.zero fr lev hd st (afp.zero hH zn hzdiv (by linarith only[bet])
   hL0 (hh0 gz) (fun pm=>OY pm gz))
 have hg:H<=G:=by clear*-ge hH;omega
 have gp:0<G:=by omega
 have gz:n.secondDenominator=0:=by
  rcases pr.coprime_second with t|t
  ·exact(gp.ne' t).elim
  exact t
 have ht:H*b=4*(k-r+w):=by linarith only[bet,gz]
 have mg:1<=G/H:=(Int.le_ediv_iff_mul_le (by omega:0<H)).mpr (by rw[one_mul];exact hg)
 have ie:i+v<=e:=(pl.pos gp).1
 have cp:2*n.crossPolynomial<=r+i:=(pl.pos gp).2
 obtain⟨eq1,eq2⟩:=eq gp
 rw[ite_eq_left gp]
 have HZ:w<=r->(2*G-i<=r\/2*G+a<=w+r) ->
   0<=d.MS k r e w a G c bc v i (cash+25*max (2*δ-2) 0) (2*δ) (δ%2) n.secondDenominator L (H*h) (H*S) e:=by
  intro up ca
  refine valid.HZ fr lev hd hg ie up ca (uqu (K:=k) (r:=r) (w:=w) hH ht hL0)
   (afp.HZ hH ht mg hh1 ?_)
  intro mf neg
  rcases hn mf gp (kt ▸ neg) with h1|h1
  ·left
   change n.leading-(n.determinantRoot+2*(G-n.firstDirection))=a-(k+2*w) at eq2
   change n.leading+2*G<=n.determinantRoot+2*(G-n.firstDirection) at h1
   linarith only[h1,eq2]
  right
  change G+n.firstDenominator-n.crossPolynomial<=n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection) at h1
  linarith only[h1,kt,cp,pr.first_denominator_nonneg]
 by_cases gc:G<=n.crossPolynomial
 ·exact HZ (pl.HZ gp gc).2 (Or.inl (pl.HZ gp gc).1)
 have ps:=(ukb pr gp (lt_of_not_ge gc)).2.2.2.1
 by_cases KI:0<a+2*G-w-r
 ·have nq:=hnear gp
  change n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)=a+2*G-w-r at eq1
  change 0<n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource)->_ at nq
  obtain⟨zero,ν,np,nm,ll,xx,xx4,extra⟩:=nq (eq1.symm ▸ KI) ps
  have kw:k=r-w:=by rw[zero,mul_zero] at ht;linarith only[ht]
  obtain⟨w3,v3⟩:=pl.KI gp (lt_of_not_ge gc) kw
  have mx:4*(a+2*G-w-r)<=H*ν\/4*G-2*(r+i)<=H*ν:=by
   change 4*min (n.leading+2*G-(G-n.firstDirection)-(2*n.terminalDenominator+n.finalSource))
    (G+n.firstDenominator-n.crossPolynomial)<=H*ν at nm
   rw[eq1] at nm
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with hq|hq
   ·rw[hq.1] at nm
    exact .inl nm
   rw[hq.1] at nm
   right
   linarith only[cp,pr.first_denominator_nonneg,nm]
  have xl: -H<=H*h:=by nlinarith only[hH,hh4 (by rw[zero];exact dvd_zero 4)]
  obtain⟨_,info⟩:=extra.info mg zero.ge np.le
  have hs:G=H\/2*H<=G:=by
   rcases upk hH hGdiv hc hg with q|q|q|q<;>clear*-q hH<;>omega
  exact valid.KI fr lev hg ie kw w3 v3 (hL0 (by rw[zero];decide)) xl
   (aNd hH hGdiv hs info zero np mx ll xx xx4)
 by_cases wr:w<=r
 ·exact HZ wr (Or.inr (by clear*-KI;omega))
 obtain⟨wq,w2,w5⟩:=pl.amH (hH.trans hg) (lt_of_not_ge wr) (.inl (le_of_not_gt KI))
 have ht0:0<=k-r+w:=by
  have hk: -i<=k:=pl.basic.2.1
  have il:i+v<=1:=pl.low.2.2
  have vn:0<=v:=pl.low.2.1
  clear*-hk il vn wr
  omega
 exact valid.main fr lev hd ⟨hg,ie,lt_of_not_ge wr,wq,w2,w5⟩ (afp.main hH ht mg ht0 hL0 hh4 hh1)
private theorem nwY{a h o y g G p m K w r:ℤ}
  (s:uuC 0 a h o y g G 0 p m K w r)
  (src:0<g->y=0)(gp:0<G)(hw:r<w)
  (we:w=2*G+a-r)(up:w<=2*r)(hi:4*G+4*r<5*w):a%4=0:=by
 have pg:p<G:=by
  by_contra! ge
  exact(not_le.mpr hw) (s.bab gp ge).2
 have gg:=(s.ab7 gp).1 pg
 have ur:=s.pay
 have sh:=s.shift
 have he:=s.mid
 have mp:=s.midpay
 have par:=s.agX
 have me:=s.factor
 have yo:=s.org
 have gn:=s.num
 have bound:w<=m:=by lia
 have zero:h=0:=by
  by_contra ne
  have tight:4*((max 0 (o+2*g-(m+1)/2-h-0)+1)/2)<=2*r-w:=by lia
  lia
 have gp0:0<g:=by lia
 have zy:=src gp0
 lia
theorem ukf.i79{db dt δ bc cash:ℤ}{kind:oY}{n:TerminalPointNumbers}
  (mv:ukf db dt δ kind n)(pr:aaH kind n)
  (bc0:0<=bc)(bci:bc<=kind.qW)(bcz:kind=.zero->bc=0)
  (so:4*kind.RO-3*kind.qW+bc<=n.resultantDirection)
  (pn:0<=cash)(ticket:up7 kind n db dt cash)
  {H c:ℤ}(hH:16<=H)(Cl:16∣H)
  (hGdiv:H∣n.secondNumerator)
  (hc:c=n.secondNumerator-H*((n.secondNumerator/H)%2))
  (km:H∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)))
  {P:ℤ}{d:jA}(dz:d.z=0)(lev:ubJ P H)(valid:aeO P d)
  (src:0<n.secondNumerator->n.finalSource=0->0<n.firstNumerator->n.initialSource=0):
  0<=d.Sp n db dt δ bc kind.RO kind.qW cash c 0 0 0:=by
 obtain⟨a,pl,le,ll,lim,eq⟩:=mv.u2f pr bc0 bci bcz so pn ticket
 apply jA.lift ll le
 let G:=n.secondNumerator
 let e:=n.finalSource
 let i:=kind.qW
 let v:=kind.RO
 let k:=n.determinantRoot-2*db-dt
 let r:=2*n.terminalDenominator+n.finalSource-db-dt-δ+δ%2
 let w:=n.secondNumerator-n.firstDirection+db-δ+δ%2
 have kt:k-r+w=n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(G-n.firstDirection):=by
  unfold k r w G
  ring
 have hd:H∣2*(k-r+w):=by rw[kt];exact km
 obtain⟨cn,hcases,_⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 have fr:uba k r e w a H G c bc v i cash (2*δ) (δ%2) 0 0 0:=
  pl.frame hH Cl hGdiv hc cn bc0 bci le_rfl (by omega) (by omega) lim
 suffices vv:0<=d.MS k r e w a G c bc v i cash (2*δ) (δ%2) 0 0 0 0
   (if 0<G then e else 0) by
  simpa only [jA.MS,jA.val,dz,zero_mul] using vv
 rcases hcases with gz|ge
 ·change G=0 at gz
  have st:=pl.zero gz
  rw[gz] at fr ⊢
  rw[ite_eq_right (lt_irrefl _)]
  apply valid.zero fr lev hd st
  change k-r+w=0\/H<=2*(k-r+w)\/2*(k-r+w)<=-H
  obtain⟨s,hs⟩:=hd
  rcases(show s=0\/1<=s\/s<=-1 by omega) with hr|hr|hr
  ·left;rw[hr,mul_zero] at hs;lia
  ·right;left;nlinarith only[hs,hr,hH]
  right;right;nlinarith only[hs,hr,hH]
 have hg:H<=G:=by clear*-ge hH;lia
 have gp:0<G:=by lia
 have ie:i+v<=e:=(pl.pos gp).1
 rw[ite_eq_left gp]
 by_cases up:w<=r+i
 ·exact valid.small fr lev hd hg ie up
 have hw:r<w:=by have t:0<=i:=pl.low.1;clear*-up t;lia
 obtain⟨wq,w2,w5⟩:=pl.amH (hH.trans hg) hw (.inr (lt_of_not_ge up))
 have a1I:i=0->e=0->2*δ=0->4*G+4*r<5*w->a%4=0:=by
  intro il yl tl hi
  have d0:δ=0:=by lia
  have free:db=0/\dt=0:=by
   rcases mv with mv|⟨_,_,raw⟩|⟨_,_,_,_,raw⟩
   ·exact⟨mv.1,mv.2.1⟩
   ·exact(absurd raw.noG (ne_of_gt gp))
   ·have:=raw.pos;lia
  have aa:=(eq gp).2
  have vn:0<=v:=pl.low.2.1
  have up0:w<=2*r:=by clear*-w2 vn il;lia
  have hh:=b9P pr
  change kind.qW=0 at il
  change n.finalSource=0 at yl
  rw[il,yl] at hh
  have a0:a=n.leading:=by clear*-aa free d0;lia
  rw[a0]
  apply nwY hh (src gp yl) gp
  all_goals
   clear*-free d0 yl a0 hi hw up0 wq
   dsimp only[G,w,r] at *
   lia
 exact valid.main fr lev hd ⟨⟨hg,ie,hw,wq,w2,w5⟩,a1I⟩
end ProximityPrize.SubmissionBinaryLower.jZ
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
structure LN (P:ℤ)(z y j c x:ℚ):Prop where
 wide64High:P=64->y<=18432\/19712<=y\/y<=4*z+8192\/4*z+16128<=y\/3*j+352<=y
 gap48:P=64->y<=4*z+12287\/4*z+12289<=y\/y<=12799\/16384<=y\/3*j<=y+500
 lowg:P=64->y<=4*z+127\/4*z+129<=y\/1920*j<=1572864+448*y+45*z
 v813:P=32->y<=21503\/33792<=y\/y<=4*z+1023\/4*z+16384<=y\/1000*j+4050000<=530*y\/(4*z+1152<=y/\704*j<=2097152+203*y)\/(y=4*z+8192/\13*j<=122879+y)
 v812:P=16->65536<=y\/y<=4480\/4096*j<=2097152+2131*y
 v87:P=64->y<=12799\/13568<=y\/4*z+4096<=y\/100*j<=32*y
 gap84:P=32->y<=4*z+8128\/y=4*z+8192\/(4*z+8256<=y/\y<=4*z+16320)\/y=4*z+16384\/4*z+16448<=y
 v83k1:P=128->y<=256\/768<=y\/j<=64
 v83k3:P=128->y<=1280\/2048<=y\/(z<=0/\y<=1536/\j<=316)\/(128<=z/\511*j<=28735+84*y)
 r83p:P=128->y<=4*z\/4*z+512<=y\/(4*c+256<=4*z+y/\4*x+256<=8*z+y)
 r83b:P=128->y<=4*z+256\/4*z+1024<=y\/4*c+512<=4*z+y
 r83s192:P=32->y<=4*z+24448\/4*z+24704<=y\/32768<=y\/127*j<=40959+44*y
 r83s9:P=128->y<=4*z+4096\/4*z+5120<=y\/12800<=y\/510*j<=33279+77*y
 r83s10:P=128->y<=4*z+4608\/4*z+5632<=y\/12800<=y\/489*j<=17407+106*y
 r83s11:P=128->y<=4*z+5120\/4*z+6144<=y\/12800<=y\/509*j<=41471+67*y
 r83s13:P=128->y<=4*z+6144\/4*z+7168<=y\/12800<=y\/507*j<=49663+60*y
 r83s14:P=128->y<=4*z+6656\/4*z+7680<=y\/12800<=y\/497*j<=25599+80*y
 r83s15:P=128->y<=4*z+7168\/4*z+8192<=y\/12800<=y\/507*j<=57855+55*y
 v83k5:P=128->y<=2304\/3072<=y\/(z<=0/\y<=2560/\j<=560)\/(128<=z/\511*j<=28735+98*y)
 r81mid64:P=64->y<=4*z+4095\/4*z+4097<=y\/y<=4096\/6145<=y\/50*j<=23*y
 r81x1024x159:P=32->y<=4*z+1023\/4*z+1025<=y\/20480<=y\/64*j<=132095+15*y
 r81x1024x199:P=32->y<=4*z+1023\/4*z+1025<=y\/25600<=y\/58*j<=148479+15*y
 r81x2048x159:P=32->y<=4*z+2047\/4*z+2049<=y\/20480<=y\/47*j<=149503+7*y
 u81a:P=128->4*z+2048<=y\/16384<=y\/98*j<=90000+15*y\/49*j<=74751+3*y
 u81b:P=128->4*z+2048<=y\/13312<=y\/112*j<=78079+15*y\/58*j<=87039+3*y
 mid64x79:P=64->y<=4*z+4096\/8192<=y\/10*j<=4*y+1500\/(4*z+6144<=y/\44*j<=100351+3*y)
 quadGap128x79:P=128->4*z+2048<=y\/8448<=y\/59*j<=74751+3*y
 wide64x79:P=64->y<=4*z+8192\/4*z+16128<=y\/y<=10752\/18688<=y\/3*j<=y\/(y<=4*z+12288/\4*z+12288<=y/\y<=15872/\19*j<=86015+y)
 pair128x79:P=128->y<=4*z+0\/4*z+512<=y\/8448<=y\/152*j<=86271+15*y
 pair32x79:P=32->y<=4*z+960\/4*z+1088<=y\/19520<=y\/68*j<=148479+15*y
 topGrid79:P=2048->∀n:ℤ,(z<=↑(2048*n) \/ ↑(2048*(n+1))<=z) /\
  (y<=↑(4096*n) \/ ↑(4096*(n+1))<=y)/\(c<=↑(4096*n) \/ ↑(4096*(n+1))<=c)
 rect64x79:P=64->y<=4*z+2047\/4*z+2049<=y\/12544<=y\/38*j<=83967+3*y\/(8448<=y/\38*j<=92159+3*y)
 cube6144x79:P=128->y<=5888\/6400<=y\/128<=z\/j<=1298
 zero128x79:P=128->y<=2816\/4352<=y\/128<=z\/(j<=570/\y<=3072/\3072<=y/\z<=0)\/(j<=596/\y<=3584/\3584<=y/\z<=0)\/(j<=1084/\y<=4096/\4096<=y/\z<=0)
 uv79x128:P=128->∀k:ℕ,0<k->((z<=0/\y<=↑(512*k))\/↑(512*(k+1))<=y\/511*j<=28735+↑(63+7*k)*y)/\((y<=↑(512*k)/\z<=↑(128*(k-1)))\/↑(512*(k+1))<=y\/(↑(128*k)<=z/\↑(512*k+256)<=y/\y<=↑(512*k+256)))
 uv79x256:P=256->∀k:ℕ,0<k->((z<=0/\y<=↑(1024*k))\/↑(1024*(k+1))<=y\/1023*j<=30783+↑(63+15*k)*y)/\((y<=↑(1024*k)/\z<=↑(256*(k-1)))\/↑(1024*(k+1))<=y\/(↑(256*k)<=z/\↑(1024*k+512)<=y/\y<=↑(1024*k+512)))
 uv79x512:P=512->∀k:ℕ,0<k->(z<=0/\y<=↑(2048*k))\/↑(2048*(k+1))<=y\/2047*j<=31807+↑(63+31*k)*y
 contour32x77:P=32->y<=16384\/28672<=y\/64*j<=262144+17*y\/1152*j<=6971392+173*y\/(23296<=y/\7*j<=49151+y)\/(y=4*z+16384/\j+15360<=y)\/(y=4*z+24576/\9*j<=73727+y)\/(y=4*z+8192/\y<=23167/\1408*j<=10091520+183*y)\/(y=4*z+8192/\23168<=y/\1152*j<=8130560+164*y)
 aSX:P=32->y<=16384\/28672<=y\/64*j<=262144+17*y\/4*z+8192<=y
 mid128x77:P=128->y<=6144\/8192<=y\/2*j+2480<=y
 half1024x77:P=1024->6144<=y\/(j<=128/\c<=0)
 cTQ:P=32->y<=21119\/29184<=y\/4*z+32768<=y\/64*j<=262144+17*y\/(y=4*z+8192/\9*j<=73727+y)\/(y=4*z+24576/\9*j<=73727+y)\/(y=4*z+16384/\j+15360<=y)\/(y=4*z+16384/\24*j+2049<=11*y)\/(y=4*z+16384/\7*j<=49151+y)
 cTR:P=32->y<=21119\/31744<=y\/4*z+32768<=y\/64*j<=262144+17*y\/(y=4*z+8192/\7*j<=57343+y)\/(y=4*z+24576/\7*j<=57343+y)\/(y=4*z+16384/\j+15360<=y)\/(y=4*z+16384/\24*j+2049<=11*y)\/(y=4*z+16384/\7*j<=49151+y)
 cTC:P=128->y<=6144\/7680<=y\/y<=4*z+4096\/4*z+5120<=y\/j<=1899
 cdQ:P=32->y<=21119\/31744<=y\/4*z+8192<=y\/64*j<=262144+17*y
 twin32:P=32->y<=18688\/23936<=y\/64*j<=262144+17*y\/1152*j<=8388608+164*y
 joint76x64k0:P=64->4*z+16384<=y\/1408*j<=2097152+395*y\/((y=4*z+4096\/y=4*z+8192)/\12288<=y/\1792*j<=6291456+277*y)\/(16128<y/\y=4*z+8192)
 joint76x32k0:P=32->4*z+4096<=y\/704*j<=2097152+203*y\/(y=4*z+1024/\(32768<y\/896*j<=6291456+149*y))\/y=4*z+2048\/(z=0/\(y=512\/y=1024))
 joint76x256k0:P=256->(z=0\/1536<y\/j<=148)
 joint76x256k1:P=256->(z=0\/2560<y\/1023*j<=30783+93*y)
 joint76x256k2:P=256->(z=0\/3584<y\/1023*j<=30783+108*y)
 joint76x256k3:P=256->(z=0\/4608<y\/1023*j<=30783+123*y)
 zn:0<=z
 fine2048:2048<=P->2048*j<=524288+z
 fine512:512<=P->512*j<=524288+z
 fine256:256<=P->256*j<=524288+z
 aao:128<=P->128*j<=524288+z
 band66:P=32->y<=5504\/7424<y\/(5568<=y/\640*j<=2097152+261*y)
 price32x73:P=32->y<=7040\/32768<=y\/(20*j<=11*y/\(y<=15744\/128*j<=24576+65*y))
 sharp64:P=64->y<=9344\/32768<=y\/25*j<=13*y
 low6471:P=64->2304<y\/2*j<=y+8\/(768<=y/\256*j<=8768+129*y)
 price64:P=64->y<=2304\/32768<=y\/(20*j<=11*y/\(y<=9344\/25*j<=13*y)/\2432<=y/\256*j<=9258+132*y)
 stair64x76:P=64->(y<=2304\/512*j<=18237+257*y)/\(z<=1280\/1344<=z)
 stair32x77:P=32->y<=7040\/(256*j<=36793+129*y/\(y<=12288\/256*j<=33826+129*y))
 rev32:P=32->18624<=y->19200<=y\/3*j<=16834+y
 mn:4*z+2*P<=y
 cap:j<=y
 cc:4*c<=4*z+y
 xx:4*x<=8*z+y
 p32:P=32->
  (64<=y/\y<=12736/\1152*j<=8388608+164*y) \/
  (12800<=y/\y<=14016/\896*j<=6291456+149*y) \/
  (14080<=y/\y<=15104/\640*j<=4194304+138*y/\z<=3744) \/
  (15168<=y/\y<=15744/\384*j<=2097152+131*y/\z<=3904) \/
  (15808<=y/\y<=18560/\3*j<=16819+y/\z<=4608) \/
  (18624<=y)
 p64:P=64->
  (y=128/\z=0/\c<=0/\x<=0) \/
  (y=256/\z=0/\c<=0) \/
  (384<=y/\y<=3072/\z<=704) \/
  (3200<=y/\y<=9344/\256*j<=8319+164*y) \/
  (9472<=y/\y<=10880/\3*j<=8319+y) \/
  (11008<=y)
 p128:P=128->
  (y=256/\j<=1/\z=0/\c<=0/\x<=0) \/
  (y=512/\j<=278/\z=0/\c<=0) \/
  (y=768/\j<=278) \/
  (1024<=y/\y<=3840/\2*j+160<=y) \/
  (4096<=y/\y<=6144/\2*j+z<=y+120/\z<=1408) \/
  (6400<=y)
 p256:P=256->
  (y=512/\j<=1/\z=0/\c<=0/\x<=0) \/
  (y=1024/\j<=64/\z=0/\c<=0) \/
  (y=1536/\j<=172) \/
  (2048<=y/\y<=2560/\j<=266) \/
  (3072<=y/\y<=3584/\j<=698) \/
  (4096<=y/\y<=4608/\j<=698) \/
  (5120<=y)
 p512:P=512->
  (y=1024/\j<=1/\z=0/\c<=0/\x<=0) \/
  (y=2048/\j<=128/\z=0/\c<=0) \/
  (y=3072/\j<=205) \/
  (y=4096/\2*j+z<=2048/\z<=512) \/
  (5120<=y)
 p1024:P=1024->
  (y=2048/\j<=1/\z=0/\c<=0/\x<=0) \/
  (4096<=y)
 pair1671:P=16->(32767<=y\/320*j<=2097152+133*y/\(y<=17248\/576*j<=2097152+265*y))/\(13520<=y\/448*j<=2097152+199*y)
 joint16:P=16->31000<=y\/320*j<=2097152+133*y/\(y<=12032\/576*j<=2097152+265*y)
 extra32x71:P=32->y=2048->z=0->j<=1800\/c<=0
 bNb:P=32->y<=1408\/7104<=y\/(y=2048/\z=0)\/128*j<=17408+68*y
 medium68:P=32->y<=2432\/7040<y\/(2496<=y/\y<=7040/\4*j<=3*y)
 mass2048x69:P=2048->c<=0\/10240<=y
 envelope64:P=64->y<=3072\/(y<=9344/\256*j<=9258+132*y)\/(9472<=y/\255*j<=12867+128*y)\/14336<=y
 unp:P=128->y<=512\/(y=768/\z=128/\j<=161)\/(y=1024/\z<=128/\j<=210)\/(y=1280/\z=256/\j<=249)\/(y=1536/\z<=256/\j<=316)\/(y=1792/\z=384/\j<=350)\/(y=2048/\z<=384/\j<=550/\4*j+z<=2200)\/(2304<=y/\2*j+1370<=y/\(y<=3840\/2*j+1460<=y))\/7936<=y
 middle128:P=128->y<=6144\/8192<=y\/(6400<=y/\2*j+2000<=y)
 envelope128:P=128->(y=512->j<=64)/\(y<=768\/4096<=y\/512*j<=28735+148*y\/(z=0/\((y=1536/\j<=532)\/(y=2048/\j<=834)\/(y=2560/\j<=560)\/(y=3072/\j<=1048)\/(y=3584/\j<=596))))/\(y<=3840\/5*j<=2*y+400\/8704<=y)
 cut64x73:P=64->2*c+128<=y/\4*x+384<=3*y
 cut32x73:P=32->2*c+64<=y/\4*x+192<=3*y
 cutAll73:0<P->2*c+2*P<=y
 pole256x73:P=256->y<=5120->z=0\/1024*j<=30783+139*y
 point128x73:P=128->y=1024->c<=256
 eleven73:P=2048->(y=4096/\z=0/\c<=0/\j<=1)\/(8192<=y/\c<=0)\/10240<=y
 tight32x74:P=32->y<=20928\/32768<=y\/(7552*j<=2097152+3771*y/\(25088<=y\/640*j<=4194304+138*y))
 joint76x16k0:P=16->(65536<=y\/320*j<=2097152+133*y/\(y<=17248\/576*j<=2097152+265*y)) /\
  (17248<=y\/y<=4500\/4096*j<=2097152+2131*y) /\
  (65536<=y\/y<=17248\/1088*j<=2097152+529*y)
 quad76:P=64->((y<=9856\/17280<=y\/(5*j<=17054+y/\1280*j<=4194304+266*y)) /\
  (y<=12416\/14976<=y\/8*j<=17312+2*y\/((y=4*z+2048\/y=4*z+4096)/\7*j<=25794+y)\/y=4*z+8192)) /\
  (3840*j<=6291456+813*y\/(y=4*z+4096/\(y=4096\/8192<=y/\(3072*j<=4194304+786*y\/29184<=y)))\/(4*z+8192<=y/\(2816*j<=4194304+790*y\/(17408<=y/\(22016<=y\/4*z+16384<=y))))) /\
  (5888*j<=4194304+1838*y\/y<=2048\/(y=4*z+2048/\(6400<=y\/(y=6144/\j<=2790)))\/(y=4*z+4096/\(y<=5376\/5632<=y))\/(4352+4*z<=y/\(3840*j<=6291456+813*y\/16384+4*z<=y \/
   (y=4*z+8192/\(y<=9216\/15872<=y\/2816*j+105984<=4194304+790*y)))))
 triple64x73:P=64->3*j<=4550+y
 wedge73:P=128->y<=6144\/512*j<=28735+176*y\/8448<=y
 b1k:P=128->y<=4608\/12032<=y\/1000*j<=899376+246*y-276*z\/(10752<=y/\4*z+4096<=y)\/(10240<=y/\4*z+8192<=y)
 cut75a:P=64->y<=3072\/9472<=y\/65280*j<=2097152+32868*y
 cut75b:P=64->y<=8192\/9984<=y\/4*j<=8496+y
 cut75c:P=64->y<=8192\/12288<=y\/4*j<=8656+y
 cut75d:P=64->y<=12160\/15104<=y\/4*j<=8656+y\/((y=4*z+4096\/y=4*z+8192)/\7*j<=25731+y)\/(14208<=y/\(y=4*z+2048\/y=4*z+4096)/\7*j<=25794+y)\/(14208<=y/\y=4*z+8192)
 cut75e:P=32->y<=8832\/15808<=y\/128*j<=18946+67*y
 cut75f:P=32->y<=9472\/32768<=y\/7552*j<=2097152+3771*y
 cut75g:P=32->y<=20544\/25472<=y\/640*j<=4194304+138*y
 cut75h:P=64->y<=8192\/12288<=y\/128*j<=262144+33*y
 cut75i:P=64->y<=8192\/4*z+16384<=y\/128*j<=262144+33*y\/(y<=14080/\(y=4*z+4096\/y=4*z+8192)/\7*j<=25731+y)\/(14208<=y/\y<=14976/\(y=4*z+2048\/y=4*z+4096)/\7*j<=25794+y)\/(14208<=y/\(y=4*z+2048\/y=4*z+4096\/y=4*z+8192))
 cut75j:P=32->y<=20544\/26240<=y\/640*j<=4194304+138*y
 cut75v0:P=512->y<=3072\/5120<=y\/j<=267
 cut75v1:P=512->y<=3072\/5120<=y\/512<=z\/j<=256
 cut75v2:P=128->z=0\/4864<=y\/512*j<=28735+127*y
 cut75v3:P=128->y<=4096\/4864<=y\/512*j<=28735+127*y
 cut75v4:P=128->y<=4096\/5376<=y\/512*j<=28735+134*y
 cut75v5:P=128->y<=4096\/5888<=y\/512*j<=28735+141*y
 cut75v6:P=128->y<=4096\/6400<=y\/j<=2080
 cut75v7:P=128->z=0\/6656<=y\/512*j<=28735+148*y
 cut75v8:P=64->y<=8192\/4*z+16384<=y\/128*j<=262144+33*y\/((y=4*z+4096\/y=4*z+8192)/\1792*j<=6291456+277*y)\/(16256<=y/\y=4*z+8192)
 cut75v10:P=32->y<=16384\/32768<=y\/4*z+32768<=y\/(y<=21119/\1408*j<=10373120+183*y)\/(21120<=y/\100*j<=245000+37*y)\/(y=4*z+16384/\j<=y-15360)\/(y=4*z+1024/\896*j<=6291456+149*y)
 grid79:P<2048->0<P->∀n:ℤ,(z<=↑(P*n) \/ ↑(P*(n+1))<=z)/\(c<=↑(2*P*n) \/ ↑(2*P*(n+1))<=c)
theorem LN.cdS{P:ℤ}{z y j c x:ℚ}(a:LN P z y j c x)(h:P=128) :
 y<=4608\/12032<=y\/1000*j<=899376+246*y-276*z\/(10240<=y/\4*z+4096<=y):=by
 rcases a.b1k h with h0|h1|h2|⟨h3,h4⟩|⟨h3,h4⟩
 ·exact .inl h0
 ·exact .inr (.inl h1)
 ·exact .inr (.inr (.inl h2))
 ·exact .inr (.inr (.inr ⟨by linarith only[h3,h4],h4⟩))
 ·exact .inr (.inr (.inr ⟨h3,by linarith only[h3,h4]⟩))
theorem LN.fJn{P:ℤ}{z y j c x:ℚ}(band:LN P z y j c x)(he:P=64) :
 (y<=9856\/17280<=y\/(5*j<=17054+y/\1280*j<=4194304+266*y)) /\
  (y<=12416\/14976<=y\/8*j<=17312+2*y\/((y=4*z+2048\/y=4*z+4096)/\7*j<=25794+y)\/y=4*z+8192):=
 (band.quad76 he).1
theorem LN.ctW{P:ℤ}{z y j c x:ℚ}(band:LN P z y j c x)
 (h:P=16):34368<=y\/320*j<=2097152+133*y/\(y<=17248\/576*j<=2097152+265*y):=
 (band.joint76x16k0 h).1.imp_left fun h=>le_trans (by norm_num:(34368:ℚ)<=65536) h
theorem LN.fxV{P:ℤ}{z y j c x:ℚ}(band:LN P z y j c x)
 (h:P=128):y<=512\/(y=768/\z=128/\j<=161)\/(y=1024/\z<=128/\j<=210)\/(y=1280/\z=256/\j<=249)\/(y=1536/\z<=256/\j<=316)\/(y=1792/\z=384/\j<=350)\/(y=2048/\z<=384/\j<=550)\/(2304<=y/\2*j+1370<=y/\(y<=3840\/2*j+1460<=y))\/7936<=y:=by
 rcases band.unp h with a|a|a|a|a|a|⟨r,t,w,_⟩|a|a
 ·exact .inl a
 ·exact .inr (.inl a)
 ·exact .inr (.inr (.inl a))
 ·exact .inr (.inr (.inr (.inl a)))
 ·exact .inr (.inr (.inr (.inr (.inl a))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inl a)))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨r,t,w⟩))))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr a)))))))
theorem LN.u8E{P:ℤ}{z y j c x:ℚ}(band:LN P z y j c x)
 (hh:P=32):y<=7040\/32768<=y\/(20*j<=11*y/\(y<=15744\/128*j<=23082+66*y)):=by
 rcases band.price32x73 hh with low|high|⟨mj,Tj⟩
 ·exact .inl low
 ·exact .inr (.inl high)
 refine .inr (.inr ⟨mj,?_⟩)
 rcases Tj with small|tight
 ·exact .inl small
 by_cases small:y<=15744
 ·exact .inl small
 exact .inr (by linarith only[tight,small])
theorem LN.ftz{P:ℤ}{z y j c x:ℚ}(band:LN P z y j c x)
 (hh:P=32):y<=7040\/32768<=y\/20*j<=11*y:=by
 rcases band.u8E hh with a|a|a
 ·exact .inl a
 ·exact .inr (.inl a)
 ·exact .inr (.inr a.1)
theorem LN.ujm{P:ℤ}{z y j c x:ℚ}(band:LN P z y j c x)
 (hh:P=64):y<=2304\/32768<=y\/20*j<=11*y:=by
 rcases band.price64 hh with a|a|a
 ·exact .inl a
 ·exact .inr (.inl a)
 ·exact .inr (.inr a.1)
def uwV(P:ℤ):Prop:=P=32\/P=64\/P=128\/P=256\/P=512\/P=1024\/P=2048
theorem LN.nyY{z y j c x:ℚ}(band:LN 32 z y j c x):
 y<=5504\/(5568<=y/\640*j<=2097152+261*y)\/20*j<=11*y\/32768<=y:=by
 rcases band.band66 rfl with h|h|h
 ·exact Or.inl h
 ·right;right
  rcases band.ftz rfl with a|a|a
  ·exfalso;linarith only[h,a]
  ·exact Or.inr a
  ·exact Or.inl a
 ·exact Or.inr (.inl h)
theorem eei(j:ℕ)(H:ℤ)(eq:H=((2^j:ℕ):ℤ))(lo:32<=H):
  uwV (min H 2048)/\ubJ (min H 2048) H/\min H 2048<=H:=by
 refine⟨?_,?_,min_le_left _ _⟩
 ·unfold uwV
  by_cases high:11<=j
  ·have a:(2:ℕ)^11<=2^j:=Nat.pow_le_pow_right (by decide) high
   omega
  have low:5<=j:=by
   by_contra h
   have a:(2:ℕ)^j<=2^4:=Nat.pow_le_pow_right (by decide) (by omega)
   omega
  have top:j<=10:=by omega
  interval_cases j<;>norm_num at eq<;>omega
 ·unfold ubJ
  split<;>omega
theorem LN.v84{z y j c x:ℚ}(b:LN 32 z y j c x)(d:ℚ)
 (h:(y=4*z+8192\/(y=4*z+16384/\24576<y))->15744<y->(y<28672\/(y=4*z+16384/\y<30720))->(704*j<=2097152+203*y\/(y=4*z+16384/\64*j<=262144+17*y))\/7168<=d):
 y<=15744\/28672<=y\/y<=4*z+8128\/(4*z+8256<=y/\y<=4*z+16320)\/4*z+16448<=y\/(y=4*z+16384/\y<=24576)\/704*j<=2097152+203*y\/(y=4*z+16384/\64*j<=262144+17*y)\/7168<=d:=by
 rcases le_or_gt y 15744 with a|a
 ·exact .inl a
 right
 rcases le_or_gt 28672 y with l|l
 ·exact .inl l
 right
 have go (q:y=4*z+8192\/(y=4*z+16384/\24576<y)):
     704*j<=2097152+203*y\/(y=4*z+16384/\64*j<=262144+17*y)\/7168<=d:=
  or_assoc.mp (h q a (.inl l))
 rcases b.gap84 rfl with e|e|e|e|e
 ·exact .inl e
 ·exact .inr (.inr (.inr (.inr (go (.inl e)))))
 ·exact .inr (.inl e)
 ·right;right;right
  rcases le_or_gt y 24576 with t|t
  ·exact .inl ⟨e,t⟩
  exact .inr (go (.inr ⟨e,t⟩))
 exact .inr (.inr (.inl e))
theorem eAU{H z y j c x:ℤ}(aKA:DE.bGN H z y j)(extra:H=32->y=2048->z=0->j<=1800\/c<=0)
  (zn:0<=z)(mn:4*z+2*H<=y)(cc:4*c<=4*z+y)(xx:4*x<=8*z+y)
  (dz:H∣z)(dy:2*H∣y)(dc:2*H∣c)(dx:H∣x) :
  LN (min H 2048) z y j c x:=by
 have hle:=min_le_left H 2048
 have mb:4*z+2*min H 2048<=y:=by lia
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by exact_mod_cast zn,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by exact_mod_cast mb,by exact_mod_cast aKA.direct,
  by exact_mod_cast cc,by exact_mod_cast xx,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·intro hh
  exact_mod_cast aKA.wide64High (by omega)
 ·intro hh
  exact_mod_cast aKA.gap48 (by omega)
 ·intro hh
  exact_mod_cast aKA.lowg (by omega)
 ·intro hh
  exact_mod_cast aKA.v813 (by omega)
 ·intro hh
  have h:H=16:=by omega
  rw[h] at dy
  have g:=aKA.v812 h
  exact_mod_cast (show 65536<=y\/y<=4480\/4096*j<=2097152+2131*y by omega)
 ·intro hh
  exact_mod_cast aKA.v87 (by omega)
 ·intro hp
  have h:H=32:=by omega
  rw[h] at dz dy
  have g:y<=4*z+8128\/y=4*z+8192\/(4*z+8256<=y/\y<=4*z+16320)\/y=4*z+16384\/4*z+16448<=y:=by
   obtain⟨a,ha⟩:=dz
   obtain⟨b,hb⟩:=dy
   omega
  exact_mod_cast g
 ·intro hh
  have he:H=128:=by omega
  suffices y<=256\/768<=y\/j<=64 by exact_mod_cast this
  have hh1:=(aKA.envelope128 he).1
  subst H
  omega
 ·intro hh
  have he:H=128:=by omega
  suffices y<=1280\/2048<=y\/(z<=0/\y<=1536/\j<=316)\/(128<=z/\511*j<=28735+84*y) by exact_mod_cast this
  have hh1:=aKA.fxV he
  have hh2:=aKA.uv79x128 he 3 (by decide)
  subst H
  norm_num at hh2
  omega
 ·intro hh
  have he:H=128:=by omega
  suffices y<=4*z\/4*z+512<=y\/(4*c+256<=4*z+y/\4*x+256<=8*z+y) by exact_mod_cast this
  subst H
  omega
 ·intro hh
  have he:H=128:=by omega
  suffices y<=4*z+256\/4*z+1024<=y\/4*c+512<=4*z+y by exact_mod_cast this
  subst H
  omega
 ·intro hh
  exact_mod_cast aKA.r83s192 (by omega)
 ·intro hh
  exact_mod_cast aKA.r83s9 (by omega)
 ·intro hh
  exact_mod_cast aKA.r83s10 (by omega)
 ·intro hh
  exact_mod_cast aKA.r83s11 (by omega)
 ·intro hh
  exact_mod_cast aKA.r83s13 (by omega)
 ·intro hh
  exact_mod_cast aKA.r83s14 (by omega)
 ·intro hh
  exact_mod_cast aKA.r83s15 (by omega)
 ·intro hh
  exact_mod_cast aKA.v83k5 (by omega)
 ·intro hh
  exact_mod_cast aKA.r81mid64 (by omega)
 ·intro hh
  exact_mod_cast aKA.r81x1024x159 (by omega)
 ·intro hh
  exact_mod_cast aKA.r81x1024x199 (by omega)
 ·intro hh
  exact_mod_cast aKA.r81x2048x159 (by omega)
 ·intro hh
  exact_mod_cast aKA.u81a (by omega)
 ·intro hh
  exact_mod_cast aKA.u81b (by omega)
 ·intro hh
  exact_mod_cast aKA.mid64x79 (by omega)
 ·intro hh
  exact_mod_cast aKA.quadGap128x79 (by omega)
 ·intro hh
  exact_mod_cast aKA.wide64x79 (by omega)
 ·intro hh
  exact_mod_cast aKA.pair128x79 (by omega)
 ·intro hh
  exact_mod_cast aKA.pair32x79 (by omega)
 ·intro hh n
  have divH:(2048:ℤ)∣H:=aKA.topDiv79 (by omega)
  have div2:(4096:ℤ)∣2*H:=mul_dvd_mul_left 2 divH
  have step : ∀a b:ℤ,0<=a->a∣b->b<=a*n\/a*(n+1)<=b:=by
   intro a b ha hd
   obtain⟨i,rfl⟩:=hd
   rcases le_or_gt i n with hi|hi
   ·exact Or.inl (mul_le_mul_of_nonneg_left hi ha)
   exact Or.inr (mul_le_mul_of_nonneg_left (show n+1<=i by omega) ha)
  refine⟨?_,?_,?_⟩
  ·exact_mod_cast step 2048 z (by decide) (divH.trans dz)
  ·exact_mod_cast step 4096 y (by decide) (div2.trans dy)
  exact_mod_cast step 4096 c (by decide) (div2.trans dc)
 ·intro hh
  exact_mod_cast aKA.rect64x79 (by omega)
 ·intro hh
  exact_mod_cast aKA.cube6144x79 (by omega)
 ·intro hh
  exact_mod_cast aKA.zero128x79 (by omega)
 ·intro hh k hk
  exact_mod_cast (aKA.uv79x128 (by omega) k hk)
 ·intro hh k hk
  exact_mod_cast (aKA.uv79x256 (by omega) k hk)
 ·intro hh k hk
  exact_mod_cast (aKA.uv79x512 (by omega) k hk)
 ·intro hh
  exact_mod_cast (aKA.contour32x77 (by omega))
 ·intro hh
  exact_mod_cast (aKA.aSX (by omega))
 ·intro hh
  exact_mod_cast (aKA.mid128x77 (by omega))
 ·intro hh
  have eq:H=1024:=by omega
  have v:=aKA.half1024x77 eq
  have w:=aKA.p1024 eq
  have hc:6144<=y\/(j<=128/\c<=0):=by
   subst H
   clear*-mn cc dz dy dc v w
   omega
  exact_mod_cast hc
 ·intro hh
  exact_mod_cast (aKA.cTQ (by omega))
 ·intro hh
  exact_mod_cast (aKA.cTR (by omega))
 ·intro hh
  exact_mod_cast (aKA.cTC (by omega))
 ·intro hh
  exact_mod_cast (aKA.cdQ (by omega))
 ·intro hh
  exact_mod_cast (aKA.twin32 (by omega))
 ·intro hh
  exact_mod_cast (aKA.epp (by omega))
 ·intro hh
  exact_mod_cast (aKA.epo (by omega))
 ·intro hh
  exact_mod_cast (aKA.cti (by omega)).1
 ·intro hh
  exact_mod_cast (aKA.cti (by omega)).2.1
 ·intro hh
  exact_mod_cast (aKA.cti (by omega)).2.2.1
 ·intro hh
  exact_mod_cast (aKA.cti (by omega)).2.2.2
 ·intro hp
  exact_mod_cast aKA.fine2048 (by omega)
 ·intro hp
  exact_mod_cast aKA.fine512 (by omega)
 ·intro hp
  exact_mod_cast aKA.fine256 (by omega)
 ·intro hp
  exact_mod_cast aKA.aao (by omega)
 ·intro hp
  exact_mod_cast aKA.band66 (by omega)
 ·intro hp
  exact_mod_cast aKA.ftz (by omega)
 ·intro hp
  have v:=aKA.refined64x76 (by omega)
  exact_mod_cast (show y<=9344\/32768<=y\/25*j<=13*y from by omega)
 ·intro hp
  exact_mod_cast aKA.low6471 (by omega)
 ·intro hp
  have v:=aKA.refined64x76 (by omega)
  exact_mod_cast (show y<=2304\/32768<=y\/(20*j<=11*y/\(y<=9344\/25*j<=13*y)/\2432<=y/\256*j<=9258+132*y) from by clear*-v;omega)
 ·intro hp
  have eq:H=64:=by omega
  have v:=aKA.refined64x76 eq
  constructor
  ·exact_mod_cast (show y<=2304\/512*j<=18237+257*y from by clear*-v;omega)
  rw[eq] at dz
  exact_mod_cast (show z<=1280\/1344<=z from by clear*-dz;omega)
 ·intro hp
  have v:=aKA.refined32x77 (by omega)
  exact_mod_cast (show y<=7040\/(256*j<=36793+129*y/\(y<=12288\/256*j<=33826+129*y)) from by clear*-v;omega)
 ·intro hp lo
  have eq:H=32:=by lia
  exact_mod_cast aKA.rev32 eq (by exact_mod_cast lo)
 ·intro hp
  have eq:H=32:=by lia
  have h:=aKA.p32 eq
  clear*-h eq mn cc xx dz dy dc dx zn
  subst H
  have utj:
    (64<=y/\y<=12736/\1152*j<=8388608+164*y) \/
    (12800<=y/\y<=14016/\896*j<=6291456+149*y) \/
    (14080<=y/\y<=15104/\640*j<=4194304+138*y/\z<=3744) \/
    (15168<=y/\y<=15744/\384*j<=2097152+131*y/\z<=3904) \/
    (15808<=y/\y<=18560/\3*j<=16819+y/\z<=4608) \/
    (18624<=y):=by
   rcases h with h|h|h|h|h|h<;>omega
  exact_mod_cast utj
 ·intro hp
  have eq:H=64:=by lia
  have h:=aKA.p64 eq
  clear*-h eq mn cc xx dz dy dc dx zn
  subst H
  have utj:
    (y=128/\z=0/\c<=0/\x<=0) \/
    (y=256/\z=0/\c<=0) \/
    (384<=y/\y<=3072/\z<=704) \/
    (3200<=y/\y<=9344/\256*j<=8319+164*y) \/
    (9472<=y/\y<=10880/\3*j<=8319+y) \/
    (11008<=y):=by
   rcases h with h|h|h|h<;>lia
  exact_mod_cast utj
 ·intro hp
  have eq:H=128:=by lia
  have h:=aKA.p128 eq
  clear*-h eq mn cc xx dz dy dc dx zn
  subst H
  have utj:
    (y=256/\j<=1/\z=0/\c<=0/\x<=0) \/
    (y=512/\j<=278/\z=0/\c<=0) \/
    (y=768/\j<=278) \/
    (1024<=y/\y<=3840/\2*j+160<=y) \/
    (4096<=y/\y<=6144/\2*j+z<=y+120/\z<=1408) \/
    (6400<=y):=by
   rcases h with h|h|h|h<;>lia
  exact_mod_cast utj
 ·intro hp
  have eq:H=256:=by lia
  have h:=aKA.p256 eq
  clear*-h eq mn cc xx dz dy dc dx zn
  subst H
  have utj:
    (y=512/\j<=1/\z=0/\c<=0/\x<=0) \/
    (y=1024/\j<=64/\z=0/\c<=0) \/
    (y=1536/\j<=172) \/
    (2048<=y/\y<=2560/\j<=266) \/
    (3072<=y/\y<=3584/\j<=698) \/
    (4096<=y/\y<=4608/\j<=698) \/
    (5120<=y):=by
   rcases h with h|h|h|h|h|h|h<;>lia
  exact_mod_cast utj
 ·intro hp
  have eq:H=512:=by lia
  have h:=aKA.p512 eq
  clear*-h eq mn cc xx dz dy dc dx zn
  subst H
  have utj:
    (y=1024/\j<=1/\z=0/\c<=0/\x<=0) \/
    (y=2048/\j<=128/\z=0/\c<=0) \/
    (y=3072/\j<=205) \/
    (y=4096/\2*j+z<=2048/\z<=512) \/
    (5120<=y):=by
   rcases h with h|h|h|h|h<;>lia
  exact_mod_cast utj
 ·intro hp
  have eq:H=1024:=by lia
  have h:=aKA.p1024 eq
  clear*-h eq mn cc xx dz dy dc dx zn
  subst H
  have utj:
    (y=2048/\j<=1/\z=0/\c<=0/\x<=0) \/
    (4096<=y):=by
   rcases h with h|h<;>lia
  exact_mod_cast utj
 ·intro hp
  exact_mod_cast aKA.pair1671 (by omega)
 ·intro hp
  exact_mod_cast aKA.joint16 (by omega)
 ·intro hp
  have e:H=32:=by lia
  exact_mod_cast extra e
 ·intro hp
  exact_mod_cast aKA.bNb (by omega)
 ·intro hp
  exact_mod_cast aKA.medium68 (by omega)
 ·intro hp
  have h:2048<=H:=by lia
  have local69:c<=0\/10240<=y:=by
   obtain le|pos:=le_or_gt c 0
   ·exact .inl le
   have c0:=Int.le_of_dvd pos dc
   right
   lia
  exact_mod_cast local69
 ·intro hp
  exact_mod_cast aKA.envelope64 (by omega)
 ·intro hp
  exact_mod_cast aKA.fxV (by omega)
 ·intro hp
  exact_mod_cast aKA.middle128 (by omega)
 ·intro hp
  exact_mod_cast aKA.envelope128 (by omega)
 ·intro hp
  have heq:H=64:=by lia
  subst H
  have both:2*c+128<=y/\4*x+384<=3*y:=by
   clear*-mn cc xx dz dy dc dx
   obtain⟨az,az0⟩:=dz
   obtain⟨ay,ay0⟩:=dy
   obtain⟨ac,ac0⟩:=dc
   obtain⟨ax,ax0⟩:=dx
   lia
  exact_mod_cast both
 ·intro hp
  have heq:H=32:=by lia
  subst H
  have both:2*c+64<=y/\4*x+192<=3*y:=by
   clear*-mn cc xx dz dy dc dx
   obtain⟨az,az0⟩:=dz
   obtain⟨ay,ay0⟩:=dy
   obtain⟨ac,ac0⟩:=dc
   obtain⟨ax,ax0⟩:=dx
   lia
  exact_mod_cast both
 ·intro hp
  have hd73:2*H∣y-2*c:=dvd_sub dy (dvd_mul_of_dvd_right dc _)
  have lb73:2*H<=y-2*c:=Int.le_of_dvd (by omega) hd73
  exact_mod_cast (show 2*c+2*min H 2048<=y by omega)
 ·intro hp lim73
  have l:y<=5120:=by exact_mod_cast lim73
  exact_mod_cast aKA.pole256x73 (by omega) l
 ·intro hp hpY
  have hm:H=128:=by lia
  have hl:y=1024:=by exact_mod_cast hpY
  rw[hm] at dc
  obtain⟨u,hu⟩:=dc
  exact_mod_cast (show c<=256 by omega)
 ·intro hp
  have hs:2048<=H:=by lia
  have pos:c<=0\/10240<=y:=by
   obtain h|h:=le_or_gt c 0
   ·exact .inl h
   have low:=Int.le_of_dvd h dc
   right;lia
  have f:=aKA.eleven73 hs
  have proof:(y=4096/\z=0/\c<=0/\j<=1)\/(8192<=y/\c<=0)\/10240<=y:=by lia
  exact_mod_cast proof
 ·intro hp
  exact_mod_cast aKA.tight32x74 (by omega)
 ·intro hp
  exact_mod_cast aKA.ctW (by omega)
 ·intro hp
  exact_mod_cast aKA.quad76 (by omega)
 ·intro hp
  exact_mod_cast aKA.triple64x73 (by omega)
 ·intro hp
  exact_mod_cast aKA.wedge73 (by omega)
 ·intro hp
  exact_mod_cast aKA.b1k (by omega)
 ·intro hp
  have eq:H=64:=by lia
  have h:=(aKA.joint64 eq).1
  have w:y<=3072\/9472<=y\/65280*j<=2097152+32868*y:=by
   clear*-h dy eq
   subst H
   obtain⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=64:=by lia
  have h:=(aKA.joint64 eq).2.1
  have w:y<=8192\/9984<=y\/4*j<=8496+y:=by
   clear*-h dy eq
   subst H
   obtain⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=64:=by lia
  have h:=(aKA.joint64 eq).2.2.1
  have w:y<=8192\/12288<=y\/4*j<=8656+y:=by
   clear*-h dy eq
   subst H
   obtain⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=64:=by lia
  have h:=(aKA.joint64 eq).2.2.2
  have w:y<=12160\/15104<=y\/4*j<=8656+y\/((y=4*z+4096\/y=4*z+8192)/\7*j<=25731+y)\/(14208<=y/\(y=4*z+2048\/y=4*z+4096)/\7*j<=25794+y)\/(14208<=y/\y=4*z+8192):=by
   clear*-h dy eq
   subst H
   obtain⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=32:=by lia
  have h:=(aKA.joint32 eq).1
  have w:y<=8832\/15808<=y\/128*j<=18946+67*y:=by
   clear*-h dy eq
   subst H
   obtain⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=32:=by lia
  have h:=(aKA.joint32 eq).2.1
  have w:y<=9472\/32768<=y\/7552*j<=2097152+3771*y:=by
   clear*-h dy eq
   subst H
   obtain⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=32:=by lia
  have h:=(aKA.joint32 eq).2.2
  have w:y<=20544\/25472<=y\/640*j<=4194304+138*y:=by
   clear*-h dy eq
   subst H
   obtain⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=64:=by lia
  have h:=(aKA.joint64v2 eq).1
  have w:y<=8192\/12288<=y\/128*j<=262144+33*y:=by
   clear*-h dy eq
   subst H
   obtain⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=64:=by lia
  have h:=(aKA.joint64v2 eq).2
  have w:y<=8192\/4*z+16384<=y\/128*j<=262144+33*y\/(y<=14080/\(y=4*z+4096\/y=4*z+8192)/\7*j<=25731+y)\/(14208<=y/\y<=14976/\(y=4*z+2048\/y=4*z+4096)/\7*j<=25794+y)\/(14208<=y/\(y=4*z+2048\/y=4*z+4096\/y=4*z+8192)):=by
   clear*-h dy eq
   subst H
   obtain⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=32:=by lia
  have h:=(aKA.joint32v2 eq)
  have w:y<=20544\/26240<=y\/640*j<=4194304+138*y:=by
   clear*-h dy eq
   subst H
   obtain⟨d,dd⟩:=dy
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=512:=by lia
  have h:=(aKA.joint512v3 eq).1
  have w:y<=3072\/5120<=y\/j<=267:=by
   clear*-h dy dz eq
   subst H
   obtain⟨d,dd⟩:=dy
   obtain⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=512:=by lia
  have h:=(aKA.joint512v3 eq).2
  have w:y<=3072\/5120<=y\/512<=z\/j<=256:=by
   clear*-h dy dz eq
   subst H
   obtain⟨d,dd⟩:=dy
   obtain⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=128:=by lia
  have h:=(aKA.joint128v3 eq).1
  have w:z=0\/4864<=y\/512*j<=28735+127*y:=by
   clear*-h dy dz eq
   subst H
   obtain⟨d,dd⟩:=dy
   obtain⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=128:=by lia
  have h:=(aKA.joint128v3 eq).2.1
  have w:y<=4096\/4864<=y\/512*j<=28735+127*y:=by
   clear*-h dy dz eq
   subst H
   obtain⟨d,dd⟩:=dy
   obtain⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=128:=by lia
  have h:=(aKA.joint128v3 eq).2.2.1
  have w:y<=4096\/5376<=y\/512*j<=28735+134*y:=by
   clear*-h dy dz eq
   subst H
   obtain⟨d,dd⟩:=dy
   obtain⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=128:=by lia
  have h:=(aKA.joint128v3 eq).2.2.2.1
  have w:y<=4096\/5888<=y\/512*j<=28735+141*y:=by
   clear*-h dy dz eq
   subst H
   obtain⟨d,dd⟩:=dy
   obtain⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=128:=by lia
  have h:=(aKA.joint128v3 eq).2.2.2.2.1
  have w:y<=4096\/6400<=y\/j<=2080:=by
   clear*-h dy dz eq
   subst H
   obtain⟨d,dd⟩:=dy
   obtain⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=128:=by lia
  have h:=(aKA.joint128v3 eq).2.2.2.2.2
  have w:z=0\/6656<=y\/512*j<=28735+148*y:=by
   clear*-h dy dz eq
   subst H
   obtain⟨d,dd⟩:=dy
   obtain⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=64:=by lia
  have h:=(aKA.joint64v3 eq)
  have w:y<=8192\/4*z+16384<=y\/128*j<=262144+33*y\/((y=4*z+4096\/y=4*z+8192)/\1792*j<=6291456+277*y)\/(16256<=y/\y=4*z+8192):=by
   clear*-h dy dz eq
   subst H
   obtain⟨d,dd⟩:=dy
   obtain⟨b,db⟩:=dz
   lia
  exact_mod_cast w
 ·intro hp
  have eq:H=32:=by lia
  have h:=aKA.joint32v4 eq
  have w:y<=16384\/32768<=y\/4*z+32768<=y\/(y<=21119/\1408*j<=10373120+183*y)\/(21120<=y/\100*j<=245000+37*y)\/(y=4*z+16384/\j<=y-15360)\/(y=4*z+1024/\896*j<=6291456+149*y):=by
   clear*-h dy dz eq
   subst H
   obtain⟨d,dd⟩:=dy
   obtain⟨b,db⟩:=dz
   omega
  exact_mod_cast w
 ·intro small hp n
  have he:min H 2048=H:=by omega
  rw [he]
  have step : ∀a b:ℤ,0<=a->a∣b->b<=a*n\/a*(n+1)<=b:=by
   intro a b ha hd
   obtain⟨i,rfl⟩:=hd
   rcases le_or_gt i n with hi|hi
   ·exact Or.inl (mul_le_mul_of_nonneg_left hi ha)
   exact Or.inr (mul_le_mul_of_nonneg_left (show n+1<=i by omega) ha)
  constructor
  ·exact_mod_cast step H z (by omega) dz
  exact_mod_cast step (2*H) c (by omega) dc
end ProximityPrize.SubmissionBinaryLower.jZ.jY
namespace ProximityPrize.SubmissionBinaryLower.jZ
open Polynomial ubl lY Fl ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
theorem cashCr81 (j:ℕ) (J e:K[X]) (GA:Finset L)
 (an:J.map (algebraMap K L)≠0) (bn:e.map (algebraMap K L)≠0)
 (dn:((J.map (algebraMap K L))*(e.map (algebraMap K L))).derivative≠0)
 {z y d:ℤ}
 (cost:∀ i:ℕ,4*((2^j:ℕ):ℤ)*(((e.map (algebraMap K L))*hasseDeriv i (J.map (algebraMap K L))+
    (J.map (algebraMap K L))*hasseDeriv i (e.map (algebraMap K L))).natDegree:ℤ)<=8*z+(y-4*z-d)):
 4*(∑ x∈GA,uf0 j J x)+d<=4*z+y:=by
 have u:=cNf _ _ an bn dn GA
 have w:=mul_le_mul_of_nonneg_left u (by positivity:(0:ℤ)<=4*((2^j:ℕ):ℤ))
 have h:=cost 1
 rw[hasseDeriv_one,mul_comm (e.map (algebraMap K L)) _,←derivative_mul] at h
 unfold uf0
 rw[←Finset.mul_sum]
 linarith only[w,h]
theorem grid81(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (bn:D.gj 1≠0)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (j:ℕ)(J e:K[X])(gd:A.tA B=J^(2^j))(ed:B.den=e^(2^j))
  (d:ℤ)(hd:((Kr (C A.eta) B.num B.den).natDegree:ℤ)-4*(B.den.natDegree:ℤ)<=d∨4*min ((2^j:ℕ):ℤ) 2048<=d)
  (h:min ((2^j:ℕ):ℤ) 2048=64):
  let z:ℤ:=B.den.natDegree
  let y:ℤ:=(Kr (C A.eta) B.num B.den).natDegree
  (y<=4*z+128∨256<=d)∧(y<=4*z+8192∨4*z+8448<=y):=by
 intro z y
 let H:=((2^j:ℕ):ℤ)
 have H64:H=64:=by unfold H;omega
 have hj:=A.co3 B bn width j J e gd ed
 obtain⟨low,high,ld,_,split⟩:=cpa j hj
 have deg:=A.u0d B j J e gd ed low high ld split
 have de:z=H*(e.natDegree:ℤ):=by unfold z H;rw[ed,natDegree_pow,Nat.cast_mul]
 have val:y=max (2*H+4*z) (4*H*((J+high*e).natDegree:ℤ)):=by
  unfold y z H
  rw[deg,pow_add]
  push_cast
  ring_nf
 change y-4*z<=d∨4*min H 2048<=d at hd
 rw[H64] at de val hd
 clear *-de val hd
 omega
theorem ehZ(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (bn:D.gj 1≠0)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (j:ℕ)(J e:K[X])(gd:A.tA B=J^(2^j))(ed:B.den=e^(2^j))(GA:Finset L):
  let H:=((2^j:ℕ):ℤ)
  let z:ℤ:=B.den.natDegree
  let y:ℤ:=(Kr (C A.eta) B.num B.den).natDegree
  4*z+2*H<=y/\H∣z/\2*H∣y/\2*H∣∑ x∈GA,uf0 j J x:=by
 intro H z y
 have hj:=A.co3 B bn width j J e gd ed
 obtain⟨low,high,ld,_,split⟩:=cpa j hj
 have deg:=A.u0d B j J e gd ed low high ld split
 have de:z=H*(e.natDegree:ℤ):=by unfold z H;rw[ed,natDegree_pow,Nat.cast_mul]
 have val:y=max (2*H+4*z) (4*H*((J+high*e).natDegree:ℤ)):=by
  unfold y z H
  rw[deg,pow_add]
  push_cast
  ring_nf
 refine⟨?_,⟨_,de⟩,?_,?_⟩
 ·rw[val,add_comm]
  exact le_max_left _ _
 ·rw[val,de]
  rcases le_total (2*H+4*(H*(e.natDegree:ℤ))) (4*H*((J+high*e).natDegree:ℤ)) with le|le
  ·rw[max_eq_right le]
   exact⟨2*((J+high*e).natDegree:ℤ),by ring⟩
  rw[max_eq_left le]
  exact⟨1+2*(e.natDegree:ℤ),by ring⟩
 ·apply Finset.dvd_sum
  intro x _
  let m:ℤ:=(J.map (algebraMap K L)).rootMultiplicity x
  have dvd:2∣m-m%2:=by omega
  obtain⟨k,hk⟩:=dvd
  change 2*H∣H*(m-m%2)
  exact⟨k,by rw[hk];ring⟩
end ProximityPrize.SubmissionBinaryLower.jZ
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5200
def oU(m:TU)(P:ℤ)(d:jA):Prop :=
 0<=d.n/\0<=d.p/\0<=d.l /\
 if m=.even then d.z=0/\d.l=0/\aeO P d
 else Rules53 m P d
def aNE(m:TU)(z y Δ S:ℚ):Prop:=
 match m with
 | .g=>4*S<=21*(8*z+(y-4*z))+12*max 0 Δ
 | .f=>4*S<=24*(8*z+(y-4*z))+8*max 0 Δ
 | .p=>2*S<=28*z+5*(y-4*z)+2*max 0 Δ
 | .a=>2*S<=36*z+5*(y-4*z)
 | .even=>S=0
def jA.total(d:jA)(P:ℤ)(db dt back δ R z K U y low b v a j c x S:ℚ):ℚ:=
 d.n*(low-b)+d.b*b+d.v*v+d.k*(K/2-2*db-dt)+d.r*(U-db-dt-δ)+d.e*y+
 d.w*(524288+z-R+db-δ)+d.a*(a-d.offset*dt)+d.c*c+d.j*j+d.p*back+d.t*(2*δ)+
 d.g*(524288+z)+d.z*z+d.l*(-(P:ℚ))+d.x*x+d.s*S
def upH(m:TU)(P:ℤ)(db dt back δ R z K U y low b v a:ℚ):Prop:=
 ∃j c x S:ℚ,LN P z y j c x/\aNE m z y (8*z+2*K-4*U-4*R) S /\
  ∀ d:jA,oU m P d->0<=d.total P db dt back δ R z K U y low b v a j c x S
theorem fs2{m:TU}{P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K)(hi:i<=low)(hp:p<=back)(hl:L<=-P\/m=.even)
  (lev:ubJ P H)
  (d:jA)(eligible:oU m P d)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j):
  0<=d.total P db dt back δ R z K U y low b v a j c x S:=by
 obtain⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L<=d.l*(-P):=by
  rcases hl with h|h
  ·exact mul_le_mul_of_nonneg_left h hd
  rw[if_pos h] at ok
  rw[ok.2.1,zero_mul,zero_mul]
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j:=by
  unfold jA.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold jA.val at rat
 unfold jA.total
 push_cast at rat
 rw[<- hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
def u9U(m:TU)(P:ℤ)(d:jA):Prop :=
 0<=d.n/\0<=d.p/\0<=d.l/\fSn m P d
def flx(m:TU)(P:ℤ)(db dt back δ R z K U y low b v a lI:ℚ):Prop:=
 ∃j c x S:ℚ,LN P z y j c x/\aNE m z y (8*z+2*K-4*U-4*R) S /\
  (m=.f->4*S+48*P<=24*(8*z+(y-4*z))) /\
  (∀ d:jA,u9U m P d->0<=d.total P db dt (back+lI) δ R z K U y low b v a j c x S) /\
  ∀ d:jA,oU m P d->0<=d.total P db dt back δ R z K U y low b v a j c x S
theorem flx.plain{m:TU}{P:ℤ}{db dt back δ R z K U y low b v a lI:ℚ}
 (w:flx m P db dt back δ R z K U y low b v a lI):
 upH m P db dt back δ R z K U y low b v a:=by
 obtain⟨j,c,x,S,band,kO,_,_,QZ⟩:=w
 exact⟨j,c,x,S,band,kO,QZ⟩
theorem l0x{m:TU}{P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K)(hi:i<=low)(hp:p<=back)(hl:L<=-P)
  (lev:ubJ P H)
  (d:jA)(eligible:u9U m P d)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j):
  0<=d.total P db dt back δ R z K U y low b v a j c x S:=by
 obtain⟨hn,hb,hd,ok⟩:=eligible
 have ll:=mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j:=by
  unfold jA.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold jA.val at rat
 unfold jA.total
 push_cast at rat
 rw[<- hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
def LF(sel:Gj.KO)(P:ℤ)(d:jA)(C:ℤ):Prop :=
 0<=d.n/\0<=d.p/\0<=d.l/\aeg sel P d C
def uiA(sel:Gj.KO)(P:ℤ)(d:jA)(C S74:ℤ):Prop :=
 0<=d.n/\0<=d.p/\0<=d.l/\euS sel P d C S74
def fmr(sel:Gj.KO)(z y Δ W:ℚ):Prop:=
 match sel with
 | .psi=>2*W<=28*z+5*(y-4*z)+2*max 0 Δ
 | .aux=>2*W<=36*z+5*(y-4*z)
 | .skip=>2*W<=0
def ec1(mode:Gj.Branch)(sel:Gj.KO)(P:ℤ)(d:jA)(C E:ℤ):Prop:=
 0<=d.n/\0<=d.p/\0<=d.l/\lf1 mode sel P d C E
def u9u(sel:Gj.KO)(P:ℤ)(d:jA)(C E:ℤ):Prop:=
 0<=d.n/\0<=d.p/\0<=d.l/\a4N sel P d C E
def ule(mode:Gj.Branch)(sel:Gj.KO)(P:ℤ)(d:jA)(C E:ℤ):Prop:=
 0<=d.n/\0<=d.p/\0<=d.l/\adp mode sel P d C E
def dEc(mode:Gj.Branch)(z y J:ℚ):Prop:=
 match mode with
 | .e=>J<=8*z+2*y
 | .d=>J<=4*z+y
 | .z=>J<=0
def lf2(P:ℤ)(sel:Gj.KO)(db dt back δ R z K U y low b v a j c x S W:ℚ):Prop:=
 ∃ (mode:Gj.Branch)(J:ℚ),(dEc mode z y J /\
    (mode≠.z->sel=.skip -> ∃ T:ℚ,4*T<=3*(4*z+y) /\
     ∀ (d:jA)(C E:ℤ),u9u sel P d C E ->
       0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+E*T)) /\
   ∀ (d:jA)(C E:ℤ),ec1 mode sel P d C E ->
   0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+E*J
def fmq(P:ℤ)(mode:Gj.Branch)(sel:Gj.KO)(z y j c Δ S J W:ℚ):Prop:=
 ∃d:ℚ,2*(P:ℚ)<=d/\4*z+d<=y /\
  4*S<=21*(8*z+(y-4*z-d))+12*max 0 Δ /\ (mode=.e->J<=16*z+2*(y-4*z-d))/\(mode=.d->J<=8*z+(y-4*z-d)) /\
  (sel=.psi->2*W<=28*z+5*(y-4*z-d)+2*max 0 Δ) /\
  (P=64->4*c+d<=4*z+y∧(y<=4*z+128∨256<=d)∧(y<=4*z+8192∨4*z+8448<=y)∧(y<=4*z+4095∨4*z+4097<=y∨18688<=y∨y<=9215∨2560<=d∨3*j+256<=y)) ∧
  (P=64->a5L z y j d) /\
  (P=128->(y<=4608\/12032<=y\/1000*j<=899376+194*y-68*z+52*d \/
  (4096<=d/\10752<=y)\/(4096<=d/\10240<=y/\4*z+8192<=y)) /\ ((32768<=y\/4*c+d<=4*z+y) /\
 (32768<=y\/y<=4*z+256\/512<=d) /\
 (32768<=y\/y<=4*z+1536\/4*z+2560<=y\/(y=4*z+2048/\1024<=d)) /\
 (32768<=y\/y<=4*z+5632\/4*z+6656<=y\/(y=4*z+6144/\1024<=d)) /\
 (32768<=y\/y<=4*z+3584\/4*z+4608<=y\/y<=6656\/7680<=y\/2048<=d\/100*j<=30*y) /\
 (y<=4096\/8192<=y\/1024<=d\/4*j<=y))) /\
  (P=32->(y=4*z+8192\/(y=4*z+16384/\24576<y))->15744<y->(y<28672\/(y=4*z+16384/\y<30720))->(704*j<=2097152+203*y\/(y=4*z+16384/\64*j<=262144+17*y))\/7168<=d)
theorem lYU{H z y j c d Δ S J W:ℤ}{mode:Gj.Branch}{sel:Gj.KO}
 (ex:2*H<=d)(lo:4*z+d<=y)
 (cap:4*S<=21*(8*z+(y-4*z-d))+12*max 0 Δ)
 (LS:J<=Gj.a6f mode z (y-4*z-d))
 (OZ:2*W<=sel.umu z (y-4*z-d) Δ)
 (new81:min H 2048=64->4*c+d<=4*z+y∧(y<=4*z+128∨256<=d)∧(y<=4*z+8192∨4*z+8448<=y)∧(y<=4*z+4095∨4*z+4097<=y∨18688<=y∨y<=9215∨2560<=d∨3*j+256<=y))
 (ok64:min H 2048=64->DE.umB.Cases z y j d)
 (ok:min H 2048=128->DE.uxY.Shape z y j d)
 (h88:min H 2048=128->(32768<=y\/4*c+d<=4*z+y) /\
 (32768<=y\/y<=4*z+256\/512<=d) /\
 (32768<=y\/y<=4*z+1536\/4*z+2560<=y\/(y=4*z+2048/\1024<=d)) /\
 (32768<=y\/y<=4*z+5632\/4*z+6656<=y\/(y=4*z+6144/\1024<=d)) /\
 (32768<=y\/y<=4*z+3584\/4*z+4608<=y\/y<=6656\/7680<=y\/2048<=d\/100*j<=30*y) /\
 (y<=4096\/8192<=y\/1024<=d\/4*j<=y))
 (ok32:min H 2048=32->(y=4*z+8192\/(y=4*z+16384/\24576<y))->15744<y->(y<28672\/(y=4*z+16384/\y<30720))->(704*j<=2097152+203*y\/(y=4*z+16384/\64*j<=262144+17*y))\/7168<=d):
 fmq (min H 2048) mode sel z y j c Δ S J W:=by
 refine⟨(d:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·have hh:2*min H 2048<=d:=by omega
  exact_mod_cast hh
 ·exact_mod_cast lo
 ·exact_mod_cast cap
 ·intro he
  subst mode
  simp only[Gj.a6f] at LS
  exact_mod_cast LS
 ·intro he
  subst mode
  simp only[Gj.a6f] at LS
  exact_mod_cast LS
 ·intro he
  subst sel
  simp only[Gj.KO.umu] at OZ
  exact_mod_cast OZ
 ·intro hp
  exact_mod_cast new81 hp
 ·intro hp
  have t:=ok64 hp
  unfold DE.umB.Cases at t
  unfold a5L
  exact_mod_cast t
 ·intro hp
  have e:=ok hp
  unfold DE.uxY.Shape at e
  exact_mod_cast And.intro e (h88 hp)
 ·intro hp
  have t:=ok32 hp
  exact_mod_cast t
def u1Y(P:ℤ)(sel:Gj.KO)(db dt back δ R z K U y low b v a j c x S W dgB:ℚ):Prop:=
 ∃ (mode:Gj.Branch)(J:ℚ),(dEc mode z y J/\fmq P mode sel z y j c (8*z+2*K-4*U-4*R) S J W /\
     (mode≠.z->sel=.skip -> ∃ T:ℚ,4*T<=3*(4*z+y) /\
      ∀ (d:jA)(C E:ℤ),u9u sel P d C E ->
       0<=d.total P db dt dgB δ R z K U y low b v a j c x S+C*W+E*T)) /\
   ∀ (d:jA)(C E:ℤ),ule mode sel P d C E ->
   0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+E*J
def dAZ(z y j c:ℚ):Prop:=
 (y<=15744\/23296<=y\/y<=4*z+1024\/4*z+23168<=y\/24*j<=135167+3*y\/(y<=4*z+17024/\704*j<=2097152+203*y)\/(y=4*z+8192/\((y<=17920/\c<=2*z+256)\/192*j<=502400+67*y))\/(y=4*z+16384/\(j+12288<=y\/1920*j<=11788288+248*y\/(y=16384/\c<=2*z+256))))/\(y<=15744\/(23296<=y/\(24576<=y\/y<=4*z+8192\/4*z+16385<=y))\/y<=4*z+1024\/4*z+23168<=y\/24*j<=135167+3*y\/(y<=4*z+17024/\704*j<=2097152+203*y)\/(y<=4*z+16384/\c<=2*z+256))
def flk(P:ℤ)(db dt back δ R z K U y low b v a:ℚ)(lI:ℚ:=0)(sp:ℚ:=0)(heavy:ℚ:=0):Prop:=
 ∃ (sel:Gj.KO)(j c x S W:ℚ),LN P z y j c x/\aNE .g z y (8*z+2*K-4*U-4*R) S /\
  ((∀ d:jA,oU .g P d->0<=d.total P db dt back δ R z K U y low b v a j c x S) /\
   (∀ (d:jA)(c79:ℤ),aSr .g P d c79->0<=d.total P db dt back δ R z K U y low b v a j c x S+c79*heavy)) /\
  fmr sel z y (8*z+2*K-4*U-4*R) W /\
  ujI P sel z y j (8*z+2*K-4*U-4*R) S W /\
  u1Y P sel db dt (back+lI) δ R z K U y low b v a j c x S W back /\
  (lf2 P sel db dt back δ R z K U y low b v a j c x S W/\(P=32->dAZ z y j c)) /\
  (∀ (d:jA)(C S74:ℤ),uiA sel P d C S74->0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+S74*sp) /\
  ∀ (d:jA)(C:ℤ),LF sel P d C->0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W
theorem l0A{sel:Gj.KO}{C W:ℤ}{P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K)(hi:i<=low)(hp:p<=back)(hl:L<=-P)
  (lev:ubJ P H)
  (d:jA)(eligible:LF sel P d C)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+C*W):
  0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W:=by
 obtain⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L<=d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+C*W:=by
  unfold jA.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold jA.val at rat
 unfold jA.total
 push_cast at rat
 rw[<- hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem l0B{sel:Gj.KO}{C W S74 sp:ℤ}{P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K)(hi:i<=low)(hp:p<=back)(hl:L<=-P)
  (lev:ubJ P H)
  (d:jA)(eligible:uiA sel P d C S74)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+C*W+S74*sp):
  0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+S74*sp:=by
 obtain⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L<=d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+C*W+S74*sp:=by
  unfold jA.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold jA.val at rat
 unfold jA.total
 push_cast at rat
 rw[<- hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem l0y{sel:Gj.KO}{C W E J:ℤ}{mode:Gj.Branch}{P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K)(hi:i<=low)(hp:p<=back)(hl:L<=-P)
  (lev:ubJ P H)
  (d:jA)(eligible:ec1 mode sel P d C E)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+C*W+E*J):
  0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+E*J:=by
 obtain⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L<=d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+C*W+E*J:=by
  unfold jA.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold jA.val at rat
 unfold jA.total
 push_cast at rat
 rw[<- hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem hzF{sel:Gj.KO}{C W E J:ℤ}{P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K)(hi:i<=low)(hp:p<=back)(hl:L<=-P)
  (lev:ubJ P H)
  (d:jA)(eligible:u9u sel P d C E)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+C*W+E*J):
  0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+E*J:=by
 obtain⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L<=d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+C*W+E*J:=by
  unfold jA.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold jA.val at rat
 unfold jA.total
 push_cast at rat
 rw[<- hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem l0z{sel:Gj.KO}{C W E J:ℤ}{mode:Gj.Branch}{P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K)(hi:i<=low)(hp:p<=back)(hl:L<=-P)
  (lev:ubJ P H)
  (d:jA)(eligible:ule mode sel P d C E)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+C*W+E*J):
  0<=d.total P db dt back δ R z K U y low b v a j c x S+C*W+E*J:=by
 obtain⟨hn,hb,hd,ok⟩:=eligible
 have ll:d.l*L<=d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+C*W+E*J:=by
  unfold jA.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold jA.val at rat
 unfold jA.total
 push_cast at rat
 rw[<- hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem f8E{P H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (hk:2*k=K)(hi:i<=low)(hp:p<=back)(hl:L<=-P)
  (lev:ubJ P H)
  (d:jA)(u73 sp:ℤ)(hn:0<=d.n)(hb:0<=d.p)(hd:0<=d.l)
  (sum:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v i p (2*δ) z L x S j+u73*sp):
  0<=d.total P db dt back δ R z K U y low b v a j c x S+(u73:ℚ)*(sp:ℚ):=by
 have ll:d.l*L<=d.l*(-P):=by
  exact mul_le_mul_of_nonneg_left hl hd
 have up:0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
   c b v low back (2*δ) z (-P) x S j+u73*sp:=by
  unfold jA.val at sum ⊢
  linarith only[sum,ll,mul_le_mul_of_nonneg_left hi hn,mul_le_mul_of_nonneg_left hp hb]
 have rat:=Int.cast_le (R:=ℚ) |>.mpr up
 unfold jA.val at rat
 unfold jA.total
 push_cast at rat
 rw[<- hk,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num:(2:ℚ)≠0)]
 exact rat
theorem lhg{sel:Gj.KO}{mode:Gj.Branch}{W J T73 sp heavy:ℤ}{H db dt back δ R z K U y low b v a j c x S k i p L lift paid:ℤ}(inc:paid<=back+lift)
  (aKA:DE.bGN H z y j)(extra:H=32->y=2048->z=0->j<=1800\/c<=0)(zn:0<=z)(mn:4*z+2*H<=y)
  (cc:4*c<=4*z+y)(xx:4*x<=8*z+y)(dz:H∣z)(dy:2*H∣y)(dc:2*H∣c)(dx:H∣x)
  (hk:2*k=K)(hi:i<=low)(hp:p<=back)(hl:L<=-H)
  (kO:aNE .g z y (8*(z:ℚ)+2*K-4*U-4*R) S)
  (sum:∀(P:ℤ)(d:jA),ubJ P H->oU .g P d ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)
  (sum79:∀(P:ℤ)(d:jA)(c79:ℤ),ubJ P H->aSr .g P d c79 ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+c79*heavy)
  (fee2:fmr sel z y (8*(z:ℚ)+2*K-4*U-4*R) W)
  (aeP:ujI (min H 2048) sel z y j (8*(z:ℚ)+2*K-4*U-4*R) S W)
  (feeJ:dEc mode z y J)
  (js73:fmq (min H 2048) mode sel z y j c (8*(z:ℚ)+2*K-4*U-4*R) S J W/\(min H 2048=32->dAZ z y j c))
  (trialCap73:4*T73<=3*(4*z+y))
  (sumTrial73:mode≠.z->sel=.skip->∀(P:ℤ)(d:jA)(C E:ℤ),ubJ P H->u9u sel P d C E ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+C*W+E*T73)
  (sumJ:∀(P:ℤ)(d:jA)(C E:ℤ),ubJ P H->ec1 mode sel P d C E ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+C*W+E*J)
  (sumB:∀(P:ℤ)(d:jA)(C E:ℤ),ubJ P H->ule mode sel P d C E ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i paid (2*δ) z L x S j+C*W+E*J)
  (sum2:∀(P:ℤ)(d:jA)(C:ℤ),ubJ P H->LF sel P d C ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+C*W)
  (sumSp:∀(P:ℤ)(d:jA)(C S74:ℤ),ubJ P H->uiA sel P d C S74 ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j+C*W+S74*sp):
  flk (min H 2048) db dt back δ R z K U y low b v a lift sp heavy:=by
 have lev:ubJ (min H 2048) H:=by unfold ubJ;split<;>omega
 have hh:=le_trans hl (neg_le_neg (min_le_left H 2048))
 have cnv:(↑(back+lift):ℚ)=(back:ℚ)+lift:=by push_cast<;>rfl
 refine⟨sel,j,c,x,S,W,eAU aKA extra zn mn cc xx dz dy dc dx,kO,
  ⟨fun d ok=>fs2 hk hi hp (.inl hh) lev d ok (sum _ d lev ok),
   fun d c79 ok=>f8E hk hi hp hh lev d c79 heavy ok.1 ok.2.1 ok.2.2.1 (sum79 _ d c79 lev ok)⟩,fee2,aeP,
  ⟨mode,J,⟨feeJ,js73.1,fun em sk=>⟨T73,by exact_mod_cast trialCap73,
     fun d C E ok=>hzF hk hi hp hh lev d ok (sumTrial73 em sk _ d C E lev ok)⟩⟩,fun d C E ok=>?_⟩,
  ⟨⟨mode,J,⟨feeJ,fun em sk=>⟨T73,by exact_mod_cast trialCap73,
     fun d C E ok=>hzF hk hi hp hh lev d ok (sumTrial73 em sk _ d C E lev ok)⟩⟩,
   fun d C E ok=>l0y hk hi hp hh lev d ok (sumJ _ d C E lev ok)⟩,js73.2⟩,
  fun d C S74 ok=>l0B (sp:=sp) hk hi hp hh lev d ok (sumSp _ d C S74 lev ok),
  fun d C ok=>l0A hk hi hp hh lev d ok (sum2 _ d C lev ok)⟩
 rw[<-cnv]
 exact l0z hk hi inc hh lev d ok (sumB _ d C E lev ok)
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5400
def hCN(db dt back δ degR zDen degK degU Qk nLow nOne nThree:ℚ):Prop:=
 4*zDen+32<=Qk/\((8*zDen+2*degK-4*degU-4*degR<=0 /\
  3130403323155584+2085270080*zDen+2465798898*Qk+12322240000*nThree+12778571368*nOne<=2086998720*(degK-4*db-2*dt)+5934425140*(degU-db-dt)+2911212888*(degR-db)+25792000000*nLow) \/
  (0<=8*zDen+2*degK-4*degU-4*degR /\
  3130403323155584-1735708000*zDen+2465798898*Qk+12322240000*nThree+12778571368*nOne<=3042243240*(degK-4*db-2*dt)+4023936100*(degU-db-dt)+1000723848*(degR-db)+25792000000*nLow))
def hCR(P:ℤ)(db dt back δ degR zDen degK degU Qk nLow nOne nThree:ℚ):Prop:=
 (P=32->((8*zDen+2*degK-4*degU-4*degR<=0 ->
  967160957345536+397070560*zDen+2965391547*Qk+5507006564*db+3182925452*dt+1073527748*δ+3999999992*nThree+154057772*nOne<=685954954*degK+1954137816*degU+809048932*degR+4000002048*nLow+17890284*back) /\
  (0<=8*zDen+2*degK-4*degU-4*degR ->
  967160957345536-1221866144*zDen+2965391547*Qk+5507006564*db+3182925452*dt+1073527748*δ+3999999992*nThree+154057772*nOne<=1090689130*degK+1144669464*degU-419420*degR+4000002048*nLow+17890284*back))) /\
 (P=64->((8*zDen+2*degK-4*degU-4*degR<=0 ->
  406219801698944+152509744*zDen+1219448469*Qk+2278511324*db+1314132100*dt+439962756*δ+1652782300*nThree+554502292*nOne<=282280080*degK+809711860*degU+339679144*degR+2000001024*nLow+7517490*back) /\
  (0<=8*zDen+2*degK-4*degU-4*degR ->
  406219801698944-528291584*zDen+1219448469*Qk+2278511324*db+1314132100*dt+439962756*δ+1652782300*nThree+554502292*nOne<=452480412*degK+469311196*degU-721520*degR+2000001024*nLow+7517490*back))) /\
 (P=128->((8*zDen+2*degK-4*degU-4*degR<=0 ->
  819739617974784+340692436*zDen+2447370217*Qk+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne<=568298260*degK+1614476876*degU+669871868*degR+4000002048*nLow+15067628*back) /\
  (0<=8*zDen+2*degK-4*degU-4*degR ->
  819739617974784-987934508*zDen+2447370217*Qk+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne<=900454996*degK+950163404*degU+5558396*degR+4000002048*nLow+15067628*back)))
